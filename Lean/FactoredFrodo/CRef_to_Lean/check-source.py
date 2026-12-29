"""Verify the patched proof inputs and report which checkout files differ."""
import argparse
import hashlib
from pathlib import Path
from shutil import copytree
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent

def inventory(directory):
    return {f.relative_to(directory).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest()
            for f in directory.rglob("*") if f.is_file()}

def manifest(name):
    entries = {}
    for line in (ROOT / f"{name}.sha256").read_text().splitlines():
        digest, filename = line.split("  ", 1)
        path = Path(filename).relative_to(name).as_posix()
        if path in entries:
            raise ValueError(f"duplicate file in manifest: {path}")
        entries[path] = digest
    return entries

def compare_checkout(checkout, reference):
    changed, missing = [], []
    for name, digest in sorted(reference.items()):
        path = checkout / name
        if not path.is_file():
            missing.append(name)
        elif hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            changed.append(name)
    total = len(reference)
    same = total - len(changed) - len(missing)
    print(f"Checkout vs proof snapshot: {same}/{total} identical, "
          f"{len(changed)} changed, {len(missing)} missing.")
    for label, paths in [("changed", changed), ("missing", missing)]:
        groups = {}
        for path in paths:
            parent, _, name = path.rpartition("/")
            groups.setdefault(parent or ".", []).append(name)
        for parent, names in groups.items():
            print(f"  {label} under {parent}/: {', '.join(names)}")
    print("This compares bytes at manifest paths only. Lean checks the extracted "
          "scalar callers from CRef_to_Lean/reference/ with modeled helpers.")
    return same == total

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, default=ROOT.parents[2],
                        help="tree to compare with the snapshot (default: repository root)")
    parser.add_argument("--require-match", action="store_true",
                        help="fail if any checkout path in reference.sha256 is missing or differs")
    args = parser.parse_args()
    original = manifest("upstream")
    candidate = manifest("reference")
    if inventory(ROOT / "reference") != candidate:
        raise ValueError("proof snapshot differs from reference.sha256")
    with TemporaryDirectory(prefix="frodo-source-replay-") as tmp:
        fresh = Path(tmp) / "source"
        copytree(ROOT / "reference", fresh)
        # Applying outside a Git repository works for tarball distributions too.
        patch = ROOT / "FrodoKEM-portability.patch"
        subprocess.run(["git", "apply", "--reverse", "--whitespace=nowarn", patch], cwd=fresh, check=True)
        if inventory(fresh) != original:
            raise ValueError("reversing the patch did not reproduce upstream.sha256")
        subprocess.run(["git", "apply", "--whitespace=nowarn", patch], cwd=fresh, check=True)
        if inventory(fresh) != candidate:
            raise ValueError("replaying the patch did not reproduce the candidate")
    changes = sum(original.get(f) != candidate.get(f) for f in original.keys() | candidate.keys())
    print(f"Verified the {len(candidate)}-file proof snapshot against both manifests "
          f"by reversing and reapplying the patch ({changes} files changed).")
    if not compare_checkout(args.checkout, candidate) and args.require_match:
        raise SystemExit("Checkout differs from the proof snapshot.")

if __name__ == "__main__":
    main()
