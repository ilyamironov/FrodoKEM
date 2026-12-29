"""Check the checkout's vector fixtures and the source comparison's failure modes."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

PACKAGE = Path(__file__).resolve().parents[1]
MODEL = PACKAGE / "CRef_to_Lean"


class SourceScope(unittest.TestCase):
    def test_count_zero_records(self):
        records = json.loads((MODEL / "kat/count0.json").read_text())
        expected = {}
        for n, size in [(640, 19888), (976, 31296), (1344, 43088)]:
            for variant, directory in [("standard", "FrodoKEM"), ("ephemeral", "eFrodoKEM")]:
                for generator, suffix in [("aes", ""), ("shake", "_shake")]:
                    name = f"{n}-{variant}-{generator}"
                    expected[name] = f"{directory}/KAT/PQCkemKAT_{size}{suffix}.rsp"
        self.assertEqual({name: record["path"] for name, record in records.items()}, expected)
        for name, path in expected.items():
            with self.subTest(profile=name):
                record = records[name]
                with (PACKAGE.parents[1] / path).open(encoding="ascii") as stream:
                    for field in ("count", "seed", "pk", "sk", "ct", "ss"):
                        line = next(line for line in stream
                                    if line.strip() and not line.startswith("#"))
                        key, value = line.strip().split(" = ", 1)
                        self.assertEqual(key, field)
                        if field == "count":
                            self.assertEqual(value, "0")
                        elif field == "seed":
                            self.assertEqual(value, record["seed"])
                        else:
                            digest = hashlib.sha256(bytes.fromhex(value)).hexdigest()
                            self.assertEqual(digest, record["sha256"][field], field)

    def test_source_comparison(self):
        with tempfile.TemporaryDirectory() as directory:
            checkout = Path(directory) / "checkout"
            shutil.copytree(MODEL / "reference", checkout)
            command = [sys.executable, "-B", MODEL / "check-source.py", "--checkout", checkout]
            # Files outside the manifest do not extend the scope of the comparison.
            (checkout / "extra.c").write_text("/* untracked */")
            subprocess.run([*command, "--require-match"], check=True, stdout=subprocess.PIPE)
            for name, change in [("FrodoKEM/src/kem.c", "changed"), ("LICENSE", "missing")]:
                path = checkout / name
                original = path.read_bytes()
                if change == "changed":
                    path.write_bytes(bytes([original[0] ^ 1]) + original[1:])
                else:
                    path.unlink()
                report = subprocess.run(command, check=True, capture_output=True, text=True)
                self.assertIn(f"1 {change}", report.stdout)
                self.assertIn(path.name, report.stdout)
                strict = subprocess.run([*command, "--require-match"], capture_output=True, text=True)
                self.assertNotEqual(strict.returncode, 0)
                self.assertIn("Checkout differs from the proof snapshot", strict.stderr)
                path.write_bytes(original)


if __name__ == "__main__":
    unittest.main(verbosity=2)
