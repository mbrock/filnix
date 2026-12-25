"""Summarize run.sh's logs: compile times, test agreement, runtimes."""
import collections, math, os, re, statistics as st, sys

logs = sys.argv[1]

def path(name):
    p = os.path.join(logs, name)
    return p if os.path.exists(p) else None

# Compile: wall seconds after LIMPLE extraction, and ELN bytes.
comp = {}
for m in ['c1', 'nf', 'nl']:
    p = path(f'compile-{m}.log')
    if not p:
        continue
    d = comp[m] = {}
    for l in open(p):
        r = re.match(r'RESULT \S+ (\S+) ok limple=[\d.]+ backend=([\d.]+) size=(\d+) ?(.*)', l)
        if r:
            d[r[1]] = (float(r[2]), int(r[3]),
                       [float(x) for x in r[4].strip('()').split()] if r[4].startswith('(') else None)
        elif l.startswith('FAIL'):
            print(l.strip()[:300])
if comp:
    names = sorted(set.intersection(*[set(d) for d in comp.values()]) - {'bench-lib'})
    print(f'## Compile: {len(names)} files compiled by every mode\n')
    for m, d in comp.items():
        missing = set().union(*comp.values()) - set(d)
        if missing:
            print(f'{m} missing:', *sorted(missing))
    base = sum(comp['c1'][n][0] for n in names) if 'c1' in comp else None
    for m, d in comp.items():
        t = sum(d[n][0] for n in names)
        line = f'{m}: {t:7.1f} s, ELNs {sum(d[n][1] for n in names) / 1e6:6.1f} MB'
        if base:
            line += f', {t / base:.2f} of c1; per file median {st.median(d[n][0] / comp["c1"][n][0] for n in names):.2f}'
        print(line)
        if m != 'c1':
            parts = [sum(d[n][2][i] for n in names) for i in range(4)]
            print('    IR in Elisp %.1f s, nanofil %.1f s, as %.1f s, link or write %.1f s' % tuple(parts))

# Tests: every test's result in each mode, and the tests where they differ.
res = {}
for m in ['base', 'c1', 'nf', 'nl', 'ref']:
    p = path(f'test-{m}.log')
    if p:
        res[m] = {(t[2], t[3]): t[4] for t in (l.split() for l in open(p)) if t and t[0] == 'TEST'}
if res:
    print('\n## Tests\n')
    for m, d in res.items():
        print(m, len(d), dict(collections.Counter(d.values())))
    keys = set().union(*res.values())
    common = set.intersection(*(set(d) for d in res.values()))
    print(f'{len(common)} tests reported in every mode')
    for m, d in res.items():
        missing = collections.Counter(lib for lib, _ in keys - set(d))
        if missing:
            print(f'{m} missing tests:', dict(sorted(missing.items())))
    diffs = [k for k in sorted(keys) if len({d[k] for d in res.values() if k in d}) > 1]
    same = [k for k in diffs if len({d[k] for m, d in res.items() if m != 'base' and k in d}) == 1]
    print(f'{len(diffs)} tests differ between modes; {len(same)} of them only from base')
    for k in diffs:
        if k not in same:
            print('DIFF', k, {m: d[k] for m, d in res.items() if k in d})

# Runtime: the median of the rounds, and the ratio to c1.
p = path('time.log')
if p:
    t = collections.defaultdict(list)
    for l in open(p):
        x = l.split()
        if len(x) == 4 and x[0] == 'TIME':
            t[(x[1], x[2])].append(float(x[3]))
    modes = list(dict.fromkeys(m for m, _ in t))
    compared = [m for m in modes if m not in ('base', 'c1') and 'c1' in modes]
    works = list(dict.fromkeys(w for _, w in t))
    print('\n## Runtime: median seconds\n')
    print(f"{'workload':14}" + ''.join(f'{m:>8}' for m in modes) + ''.join(f'{m:>5}/c1' for m in compared))
    ratios = collections.defaultdict(list)
    for w in works:
        if len({len(t[m, w]) for m in modes}) != 1:
            print(f'{w}: incomplete rounds, skipping', {m: len(t[m, w]) for m in modes})
            continue
        med = {m: st.median(t[(m, w)]) for m in modes}
        for m in compared:
            ratios[m].append(med[m] / med['c1'])
        print(f'{w:14}' + ''.join(f'{med[m]:8.3f}' for m in modes)
              + ''.join(f'{ratios[m][-1]:8.2f}' for m in compared))
    for m, r in ratios.items():
        print(f'{m}: geometric mean {math.exp(sum(map(math.log, r)) / len(r)):.3f} of c1')
