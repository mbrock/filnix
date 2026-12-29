"""Content-addressed R2 publication verifies the new release before promoting it."""
import io
import json
from pathlib import Path
import tempfile
import unittest

from deploy.site.publish_manifest import publish


class Bucket:
    class exceptions:
        class ClientError(Exception):
            def __init__(self, status):
                self.response = {"ResponseMetadata": {"HTTPStatusCode": status}}

    def __init__(self):
        self.objects = {}
        self.uploads = []
        self.drop_upload = False
        self.missing_status = 404

    def head_object(self, *, Bucket, Key):
        if Key not in self.objects:
            raise self.exceptions.ClientError(self.missing_status)
        return {"ContentLength": len(self.objects[Key])}

    def put_object(self, *, Bucket, Key, Body, **kwargs):
        if Key.startswith("blobs/"):
            if self.drop_upload:
                return
            self.uploads.append(Key)
            Body = Body.read()
        self.objects[Key] = Body

    def get_object(self, *, Bucket, Key):
        return {"Body": io.BytesIO(self.objects[Key])}


class SiteManifestPublish(unittest.TestCase):
    def test_delta_upload_and_missing_blob_protection(self):
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp)
            r2 = Bucket()
            (site / "docs").mkdir()
            (site / "index.html").write_text("<h1>home</h1>")
            (site / "style.css").write_text("body{color:black}")
            (site / "docs/a.html").write_text("<p>unchanged</p>")
            (site / "docs/dup.html").write_text("<p>unchanged</p>")

            def release(sha):
                (site / "commit.txt").write_text(sha + "\n")
                publish(site, sha, "test", r2, skip_live_check=True)
                self.assertEqual(json.loads(r2.objects["current.json"]), {"sha": sha})
                return json.loads(r2.objects[f"releases/{sha}/manifest.json"])["files"]

            files = release("a" * 40)
            self.assertEqual(len(r2.uploads), 4)
            self.assertEqual(files["/docs/a.html"], files["/docs/dup.html"])
            self.assertEqual(files["/style.css"][2], "text/css; charset=utf-8")

            r2.uploads.clear()
            (site / "index.html").write_text("<h1>home v2</h1>")
            files = release("b" * 40)
            self.assertCountEqual(r2.uploads, ["blobs/" + files[p][0] for p in ("/index.html", "/commit.txt")])

            # A truncated object is not reusable even if its key matches.
            css = "blobs/" + files["/style.css"][0]
            r2.objects[css] = b""
            r2.drop_upload = True
            with self.assertRaisesRegex(SystemExit, "Missing or mismatched blob"):
                release("c" * 40)
            self.assertEqual(json.loads(r2.objects["current.json"]), {"sha": "b" * 40})
            r2.drop_upload = False
            release("c" * 40)
            self.assertEqual(r2.objects[css], (site / "style.css").read_bytes())

            # A failed read must not be mistaken for a missing object.
            r2.missing_status = 403
            with self.assertRaises(r2.exceptions.ClientError):
                release("d" * 40)
            self.assertEqual(json.loads(r2.objects["current.json"]), {"sha": "c" * 40})


if __name__ == "__main__":
    unittest.main()
