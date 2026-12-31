import importlib.util
import json
from contextlib import closing
from pathlib import Path
import sqlite3
import subprocess
import tempfile
import unittest
import io
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "publisher", Path(__file__).resolve().parents[1] / "scripts/publish-cache.py")
publisher = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publisher)
spec = importlib.util.spec_from_file_location(
    "watcher", Path(__file__).resolve().parents[1] / "scripts/watch-main-cache.py")
watcher = importlib.util.module_from_spec(spec)
spec.loader.exec_module(watcher)


def output(letter):
    return "/nix/store/" + letter * 32 + "-package"


class PublicationTests(unittest.TestCase):
    real_verify = staticmethod(publisher.verify)

    def test_native_discovery_validates_and_deduplicates_verified_feed(self):
        response = io.BytesIO(json.dumps(dict(watermark=42,paths=[output('b'),output('a'),output('a')])).encode())
        with patch.object(publisher.urllib.request,'urlopen',return_value=response):
            self.assertEqual(publisher.discover_native('http://127.0.0.1:8778/api/outputs'),
                             [output('a'),output('b')])
        for paths in ([output('a')+'.drv'],['/tmp/unrelated'],[None],'not-a-list'):
            with patch.object(publisher.urllib.request,'urlopen',
                              return_value=io.BytesIO(json.dumps(dict(paths=paths)).encode())):
                with self.assertRaisesRegex(ValueError,'invalid output path'):
                    publisher.discover_native('http://127.0.0.1:8778/api/outputs')

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)
        self.db = publisher.connect(self.directory / "publisher.sqlite")
        self.addCleanup(self.db.close)
        # main() checks Cachix; test_verify_* cover that without the network.
        verify = patch.object(publisher, 'verify', return_value=[])
        verify.start()
        self.addCleanup(verify.stop)

    def test_discovery_includes_successful_dependency_of_failed_batch_only(self):
        source = self.directory / "experiment.sqlite"
        with sqlite3.connect(source) as db:
            db.executescript('''
                CREATE TABLE campaigns(id TEXT);
                CREATE TABLE candidates(drv TEXT,campaign TEXT);
                CREATE TABLE derivations(drv TEXT,outputs TEXT,available INTEGER);
                CREATE TABLE activities(drv TEXT,attempt TEXT);
                CREATE TABLE attempts(id TEXT,campaign TEXT,state TEXT);
                INSERT INTO campaigns VALUES('ours');
                INSERT INTO candidates VALUES('root','ours');
                INSERT INTO attempts VALUES('batch','ours','failed');
                INSERT INTO attempts VALUES('other','other','finished');
                INSERT INTO activities VALUES('dependency','batch');
                INSERT INTO activities VALUES('failed','batch');
                INSERT INTO activities VALUES('unrelated','other');
            ''')
            db.executemany("INSERT INTO derivations VALUES(?,?,?)", [
                (drv,json.dumps(dict(out=output(letter))),ready) for drv,letter,ready in [
                    ('root','a',1),('dependency','b',1),('failed','c',0),('unrelated','d',1)]])
        self.assertEqual(publisher.discover(source,'ours'),[output('a'),output('b')])
        with self.assertRaisesRegex(ValueError,'unknown campaign'):
            publisher.discover(source,'wrong')

    def test_duplicate_discovery_and_restart_preserve_receipts(self):
        publisher.enqueue(self.db,[output('a')],1)
        publisher.record(self.db,[output('a')],None,2)
        publisher.enqueue(self.db,[output('a'),output('b')],3)
        with sqlite3.connect(self.directory / 'publisher.sqlite') as restarted:
            self.assertEqual(restarted.execute('select published from outputs where path=?',
                                              (output('a'),)).fetchone()[0],2)
        self.assertEqual(publisher.report(self.db)['pending'],1)

    @patch.dict('os.environ',CREDENTIALS_DIRECTORY='/private/credentials')
    def test_failure_retries_individually_without_blocking_good_roots(self):
        publisher.enqueue(self.db,[output('a'),output('b')],1)
        def run(cmd,**kwargs):
            if output('a') in kwargs['input']:
                raise subprocess.CalledProcessError(1,cmd)
        with patch.object(publisher.time,'time',return_value=10):
            publisher.publish(self.db,dict(cache='filc'),'cachix',64,run=run)
        self.assertEqual(publisher.report(self.db)['published'],0)
        with patch.object(publisher.time,'time',return_value=71):
            publisher.publish(self.db,dict(cache='filc'),'cachix',64,run=run)
            publisher.publish(self.db,dict(cache='filc'),'cachix',64,run=run)
        self.assertEqual(publisher.report(self.db)['published'],1)
        self.assertEqual(publisher.report(self.db)['retrying'],1)

    @patch.dict('os.environ',CREDENTIALS_DIRECTORY='/private/credentials')
    def test_timeout_does_not_record_publication(self):
        publisher.enqueue(self.db,[output('a')],1)
        def timeout(cmd,**kwargs):
            raise subprocess.TimeoutExpired(cmd,10)
        publisher.publish(self.db,dict(cache='filc'),'cachix',64,run=timeout)
        self.assertEqual(publisher.report(self.db)['published'],0)
        self.assertEqual(publisher.report(self.db)['retrying'],1)

    def test_destinations_have_independent_receipts(self):
        publisher.enqueue(self.db,[output('a')],1)
        publisher.record(self.db,[output('a')],None,2)
        other=publisher.connect(self.directory/'other.sqlite')
        self.addCleanup(other.close)
        publisher.enqueue(other,[output('a')],1)
        self.assertEqual(publisher.report(other)['pending'],1)

    @patch.dict('os.environ',CREDENTIALS_DIRECTORY='/private/credentials')
    def test_republish_root_repairs_only_selected_destination_despite_stale_receipt(self):
        state = self.directory / 'state'
        state.mkdir()
        config = self.directory / 'config.json'
        config.write_text(json.dumps(dict(native_outputs_url='http://fixture/outputs',
                                          state=str(state),cachix=dict(cache='filc'))))
        for target in ('local','cachix'):
            with closing(publisher.connect(state / (target + '.sqlite'))) as db, db:
                publisher.enqueue(db,[output('a'),output('b')],1)
                publisher.record(db,[output('a'),output('b')],None,2)
                # A root with a stale receipt and a retry delay still needs repair.
                db.execute('update outputs set retry_after=1e30 where path=?',(output('b'),))
        pushed = []
        original = publisher.publish
        def run(cmd,**kwargs):
            pushed.extend(kwargs['input'].split())
        argv = ['publish','cachix','--config',str(config),'--republish-root',output('b')]
        with patch.object(publisher,'discover_native',return_value=[]), \
             patch.object(publisher,'publish',lambda *a,**k: original(*a,run=run,**k)):
            with patch('sys.argv',argv):
                publisher.main()
            with patch('sys.argv',argv[:-2]+['--extra-root',output('b')]):
                publisher.main()
        self.assertEqual(pushed,[output('b')])
        with closing(sqlite3.connect(state / 'cachix.sqlite')) as db:
            self.assertEqual(db.execute('select published from outputs where path=?',
                                        (output('a'),)).fetchone()[0],2)
            published,retry = db.execute('select published,retry_after from outputs where path=?',
                                         (output('b'),)).fetchone()
            self.assertGreater(published,2)
            self.assertEqual(retry,0)
        with closing(sqlite3.connect(state / 'local.sqlite')) as db:
            self.assertEqual(db.execute('select published,retry_after from outputs where path=?',
                                        (output('b'),)).fetchone(),(2,1e30))

    def test_disk_reserve_prevents_local_copy(self):
        publisher.enqueue(self.db,[output('a')],1)
        calls=[]
        publisher.publish(self.db,dict(directory=str(self.directory),
                          min_free_bytes=10**30,secret_key='/private/key'),
                          'local',64,run=lambda *a,**kw:calls.append(a))
        self.assertEqual(calls,[])
        self.assertEqual(publisher.report(self.db)['published'],0)



    @patch.dict('os.environ',CREDENTIALS_DIRECTORY='/private/credentials')
    def test_extra_roots_are_published_with_campaign_outputs(self):
        experiment=self.directory/'experiment'
        experiment.mkdir()
        with sqlite3.connect(experiment/'experiment.sqlite') as db:
            db.executescript('''
                CREATE TABLE campaigns(id TEXT);
                CREATE TABLE candidates(drv TEXT,campaign TEXT);
                CREATE TABLE derivations(drv TEXT,outputs TEXT,available INTEGER);
                CREATE TABLE activities(drv TEXT,attempt TEXT);
                CREATE TABLE attempts(id TEXT,campaign TEXT,state TEXT);
                INSERT INTO campaigns VALUES('ours');
                INSERT INTO candidates VALUES('root','ours');
            ''')
            db.execute("INSERT INTO derivations VALUES('root',?,1)",
                       (json.dumps(dict(out=output('a'))),))
        config=self.directory/'config.json'
        config.write_text(json.dumps(dict(campaign='ours',experiment=str(experiment),
                                          state=str(self.directory/'state'),
                                          cachix=dict(cache='filc'))))
        pushed=[]
        def run(cmd,**kwargs):
            pushed.extend(kwargs['input'].split())
        argv=['publish','cachix','--config',str(config),'--extra-root',output('t')]
        with patch('sys.argv',argv), \
             patch.object(publisher,'publish',
                          lambda *a,original=publisher.publish,**k: original(*a,run=run,**k)):
            publisher.main()
        self.assertEqual(sorted(pushed),[output('a'),output('t')])
        # Switch observation sources while retaining destination receipts.
        config.write_text(json.dumps(dict(native_outputs_url='http://127.0.0.1:8778/api/outputs',
                                          state=str(self.directory/'state'),
                                          cachix=dict(cache='filc'))))
        with patch('sys.argv',argv), \
             patch.object(publisher,'discover_native',return_value=[output('a'),output('b')]), \
             patch.object(publisher,'publish',
                          lambda *a,original=publisher.publish,**k: original(*a,run=run,**k)):
            publisher.main()
        self.assertEqual(sorted(pushed),[output('a'),output('b'),output('t')])
        # Disk images and container tarballs go to the local cache only.
        image='/nix/store/'+'i'*32+'-filnix-nixos-ami'
        tarball='/nix/store/'+'d'*32+'-filnix-php.tar.gz'
        dist='/nix/store/'+'o'*32+'-optfil-0.687-filnix-x86_64-linux.tar.xz'
        system='/nix/store/'+'s'*32+'-nixos-system-filc'
        with patch('sys.argv',argv), \
             patch.object(publisher,'references',
                          lambda p: [p, system] if p == image else []), \
             patch.object(publisher,'discover_native',return_value=[image,tarball,dist]), \
             patch.object(publisher,'publish',
                          lambda *a,original=publisher.publish,**k: original(*a,run=run,**k)):
            publisher.main()
        # The image stays off Cachix; the system it contains does not.
        self.assertEqual(sorted(pushed),[output('a'),output('b'),dist,system,output('t')])
        with patch('sys.argv',['publish','local','--config',str(config)]), \
             patch.object(publisher,'discover_native',return_value=[image]):
            config.write_text(json.dumps(dict(native_outputs_url='http://x',
                                              state=str(self.directory/'state'),
                                              local=dict(directory=str(self.directory/'cache'),
                                                         secret_key='k',min_free_bytes=0))))
            with patch.object(publisher,'publish',
                              lambda *a,original=publisher.publish,**k: original(*a,run=run,**k)):
                publisher.main()
        self.assertIn(image,pushed)
        # R2 takes the artifacts this host still has, and nothing else.
        commands,pushed[:]=[],[]
        def r2_run(cmd,**kwargs):
            commands.append(cmd)
            run(cmd,**kwargs)
        config.write_text(json.dumps(dict(native_outputs_url='http://x',
                                          state=str(self.directory/'state'),
                                          r2=dict(bucket='b',endpoint='https://r2',secret_key='k'))))
        with patch('sys.argv',['publish','r2','--config',str(config),'--extra-root',output('t')]), \
             patch.object(publisher,'discover_native',return_value=[image,tarball,dist]), \
             patch.object(publisher.os.path,'exists',lambda p: p!=tarball), \
             patch.object(publisher,'publish',
                          lambda *a,original=publisher.publish,**k: original(*a,run=r2_run,**k)):
            publisher.main()
        self.assertEqual(pushed,[image])
        self.assertIn('AWS_SHARED_CREDENTIALS_FILE=/private/credentials/r2-credentials',commands[0])
        with patch('sys.argv',['publish','r2','--config',str(config),'--republish-root',dist]), \
             self.assertRaises(SystemExit):
            publisher.main()
        # Roots that share a name, like filcc and filcc-staging, are both current.
        config.write_text(json.dumps(dict(native_outputs_url='http://x',
                                          state=str(self.directory/'state2'),
                                          cachix=dict(cache='filc'))))
        with patch('sys.argv',argv+['--extra-root',output('u')]), \
             patch.object(publisher,'discover_native',return_value=[]), \
             patch.object(publisher,'verify'), \
             patch.object(publisher,'publish',
                          lambda *a,original=publisher.publish,**k: original(*a,run=run,**k)):
            publisher.main()
        with closing(sqlite3.connect(self.directory/'state2'/'cachix.sqlite')) as db:
            self.assertEqual({r[0] for r in db.execute("SELECT path FROM current_roots")},
                             {output('t'),output('u')})
        with patch('sys.argv',argv[:-1]+['/nix/store/x.drv']), \
             self.assertRaises(SystemExit):
            publisher.main()

    def test_verify_clears_receipts_of_roots_cachix_lost(self):
        real = PublicationTests.real_verify
        kept, lost, image = output('k'), output('l'), '/nix/store/'+'i'*32+'-filnix-nixos-ami'
        pinned, dep_upstream, dep_lost = output('p'), output('u'), output('d')
        # Same name as pinned (filcc and filcc-staging are both
        # filc-cc-wrapper-), and its own dependency goes missing too.
        twin, twin_dep = output('t'), '/nix/store/'+'w'*32+'-twin-dep'
        stale = output('s')
        old, flaky = output('o'), output('f')
        publisher.enqueue(self.db,[kept,lost,image,pinned,twin,stale,old,flaky],1)
        publisher.record(self.db,[kept,lost,image,pinned,twin,stale,flaky],None,2)
        # Lost too, but published long ago: counted, not re-sent.
        publisher.record(self.db,[old],None,2-8*86400)
        with self.db:
            self.db.executemany("INSERT INTO current_roots VALUES(?,?)",
                                [(pinned,5),(twin,5),(stale,5-15*86400)])
        cachix = {kept, pinned, twin, stale}
        upstream = {dep_upstream}
        checked = []
        def exists(cache, path):
            checked.append((cache, path))
            if path == flaky:
                return None  # a 429 or a timeout
            return path in (upstream if cache == publisher.UPSTREAM else cachix)
        closure = lambda root: ([root, twin_dep] if root == twin else
                                [root, dep_upstream] if root == stale else
                                [root, dep_upstream, dep_lost])
        config = dict(cache='filc')
        # One root and two closure paths per run, least recently checked first.
        cleared = set()
        for now in range(10, 70, 10):
            cleared |= set(real(self.db, config, 1, 2, now, exists=exists, requisites=closure))
        # The lost root and the root whose dependency no cache has; not the
        # dependency Cachix leaves to cache.nixos.org, nor the swa-only image.
        self.assertEqual(cleared, {lost, pinned, twin})
        # A root nobody named for two weeks is no longer watched.
        self.assertNotIn(stale, {r[0] for r in self.db.execute("SELECT path FROM current_roots")})
        self.assertNotIn(image, {p for _, p in checked})
        published = {r[0] for r in self.db.execute(
            "SELECT path FROM outputs WHERE published IS NOT NULL")}
        self.assertEqual(published, {kept, image, stale, old, flaky})
        # The rotation went past the unknown root to all the others.
        self.assertTrue({kept, lost, old} <= {p for _, p in checked})

    def test_watcher_keeps_main_current_and_repairs_each_cache(self):
        image = '/nix/store/'+'i'*32+'-filnix-nixos-ami'
        toolchain, staging, gone = output('a'), output('b'), output('g')
        report = [dict(attr='filcc', outputs=[dict(path=toolchain, missing=[])]),
                  # Its dependency was evicted, not the root itself.
                  dict(attr='filcc-staging', outputs=[dict(path=staging, missing=[output('d')])]),
                  dict(attr='nixos-ami', outputs=[dict(path=image, missing=[image])]),
                  dict(attr='php', outputs=[dict(path=gone, missing=[gone])])]
        current, images, cachix, r2, unavailable = watcher.plan(report, exists=lambda p: p != gone)
        self.assertEqual(current, [toolchain, staging])
        self.assertEqual(images, [image])
        self.assertEqual((cachix, r2, unavailable), ([staging], [image], [gone]))
        self.assertTrue(publisher.R2_ONLY.pattern == watcher.R2_ONLY.pattern)

    def test_watcher_covers_every_ship_gated_output(self):
        # The watcher reads ci-outputs.txt; a gated output it misses is never
        # repaired after an eviction, and the next push or Pages run fails.
        scripts = Path(__file__).resolve().parents[1] / "scripts"
        listed = lambda name: {line for line in (scripts / name).read_text().splitlines()
                               if line and not line.startswith("#")}
        self.assertLessEqual(listed("ship-outputs.txt"), listed("ci-outputs.txt"))

    def test_local_prune_and_cumulative_feed(self):
        cache = self.directory / 'cache'
        nar = cache / 'nar'
        nar.mkdir(parents=True)
        (cache / 'cache.pub').touch()
        (nar / 'orphan.nar.zst').touch()
        main, named, recent, old, shared = map(output, 'mnros')
        for letter in 'mnros':
            refs = Path(shared).name if letter in 'mo' else ''
            (cache / (letter*32+'.narinfo')).write_text(
                f'URL: nar/{letter}.nar.zst\nReferences: {refs}\n')
            (nar / (letter+'.nar.zst')).touch()
        links = self.directory / 'main-roots' / 'rev'
        links.mkdir(parents=True)
        (links / 'out').symlink_to(main)
        config = self.directory / 'config.json'
        local = dict(directory=str(cache), secret_key='unused', min_free_bytes=0)
        config.write_text(json.dumps(dict(state=str(self.directory), local=local,
                                          native_outputs_url='http://fixture/outputs')))
        (self.directory / 'local.lock').touch()
        now = 100 * 86400
        cutoff = now - 30 * 86400
        with closing(publisher.connect(self.directory / 'local.sqlite')) as db, db:
            db.execute('INSERT INTO destination VALUES(?)', (json.dumps(local,sort_keys=True),))
            publisher.enqueue(db, [main,named,recent,old], 1)
            publisher.record(db, [main,named,old], None, cutoff-1)
            publisher.record(db, [recent], None, cutoff)
            db.executemany('INSERT INTO current_roots VALUES(?,?)', [(named,cutoff),(old,cutoff-1)])
            db.commit()

            def run(*args):
                with patch('sys.argv', ['publish','local','--config',str(config),*args]), \
                     patch.object(publisher.time,'time',return_value=now):
                    publisher.main()

            prune = publisher.prune_local
            def preview(connection, *args):
                with self.assertRaisesRegex(sqlite3.OperationalError, 'readonly'):
                    connection.execute('DELETE FROM outputs')
                return prune(connection, *args)
            before = set(cache.rglob('*'))
            with patch.object(publisher, 'prune_local', preview):
                run('--prune','--dry-run')
            self.assertEqual(set(cache.rglob('*')), before)
            self.assertEqual(publisher.report(db)['published'], 4)
            # Simulate interruption at the first unlink. The separate reader
            # must already see the receipt gone and the next run must converge.
            with patch.object(Path, 'unlink', side_effect=PermissionError), self.assertRaises(PermissionError):
                run('--prune')
            self.assertFalse(db.execute('SELECT 1 FROM outputs WHERE path=?',(old,)).fetchone())
            run('--prune')
            self.assertEqual(before - set(cache.rglob('*')), {
                cache / ('o'*32+'.narinfo'), nar / 'o.nar.zst', nar / 'orphan.nar.zst'})
            with patch.object(publisher,'discover_native',return_value=[old]):
                run()
                self.assertEqual(publisher.report(db)['pending'], 0)
                with patch.object(publisher, 'publish', return_value=False):
                    run('--extra-root',old)
                self.assertEqual(db.execute('SELECT path FROM outputs WHERE published IS NULL').fetchone()[0],old)

    def test_local_prune_refuses_incomplete_closure_and_symlink(self):
        nar = self.directory / 'nar'
        nar.mkdir()
        (nar / 'm.nar.zst').touch()
        orphan = nar / 'old.nar.zst'
        orphan.touch()
        (self.directory / ('m'*32+'.narinfo')).write_text(
            f"URL: nar/m.nar.zst\nReferences: {Path(output('s')).name}\n")
        def prune():
            publisher.prune_local(self.db, self.directory, {output('m')}, 1, False)
        with self.assertRaisesRegex(RuntimeError, 'referenced narinfo'):
            prune()
        (self.directory / ('s'*32+'.narinfo')).write_text('URL: nar/s.nar.zst\nReferences: \n')
        with self.assertRaisesRegex(RuntimeError, 'incomplete'):
            prune()
        (nar / 's.nar.zst').touch()
        nar.symlink_to(nar.rename(self.directory / 'elsewhere'))
        with self.assertRaisesRegex(RuntimeError, 'nar directory'):
            prune()
        self.assertTrue(orphan.exists())

    def test_prune_keeps_closures_of_main_and_recent_roots_only(self):
        name = lambda c: '/nix/store/'+c*32+'-filnix-nixos-image'
        main, recent, old = name('m'), name('r'), name('o')
        shared, own_old = 's'*32, 'x'*32
        narinfos = {
            'm'*32: f"URL: nar/m.nar.zst\nReferences: {'m'*32}-filnix-nixos-image {shared}-system\n",
            'r'*32: "URL: nar/r.nar.zst\nReferences: \n",
            'o'*32: f"URL: nar/o.nar.zst\nReferences: {shared}-system {own_old}-etc\n",
            shared: "URL: nar/s.nar.zst\nReferences: \n",
            own_old: "URL: nar/x.nar.zst\nReferences: \n",
        }
        publisher.enqueue(self.db,[main,recent,old],1)
        now = 30*86400
        publisher.record(self.db,[main,old],None,now-10*86400)
        publisher.record(self.db,[recent],None,now-3600)
        with self.db:
            # main named just now; the old image was main's a week ago.
            self.db.executemany("INSERT INTO current_roots VALUES(?,?)",
                                [(main,now),(old,now-7*86400)])
        keys = [d+'.narinfo' for d in narinfos] + ['nar/'+c+'.nar.zst' for c in 'mrosx'] + \
               ['nix-cache-info', 'nar/orphan.nar.zst']
        deleted = []
        def call(config, op, *args):
            if op == 'list-objects-v2':
                return keys
            deleted.extend(o['Key'] for o in json.loads(args[-1])['Objects'])
        fetch = lambda config, digest, now: narinfos.get(digest)
        publisher.prune(self.db, dict(bucket='b'), now, fetch=fetch, call=call)
        self.assertEqual(sorted(deleted), sorted(['o'*32+'.narinfo', own_old+'.narinfo',
                                                  'nar/o.nar.zst', 'nar/x.nar.zst',
                                                  'nar/orphan.nar.zst']))
        # A closure the bucket only partly has stops the prune.
        del narinfos[shared]
        deleted.clear()
        with self.assertRaises(RuntimeError):
            publisher.prune(self.db, dict(bucket='b'), now, fetch=fetch, call=call)
        self.assertEqual(deleted, [])


if __name__ == '__main__':
    unittest.main()
