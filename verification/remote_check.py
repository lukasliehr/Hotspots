#!/usr/bin/env python3
"""Sync implementation sources and run Lean only in the authorized remote project.

Usage: python3 verification/remote_check.py build [Lake targets...]
       python3 verification/remote_check.py lean <project-relative Lean file>

Existing remote files outside this explicit source list are never deleted.
The toolchain and dependency lockfile are checked, never uploaded or updated.
"""

from pathlib import Path
import hashlib
import shlex
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HOST = "lukas@lemma.farm"
REMOTE = "/home/lukas/HotSpots"
MATHLIB = "db584cd6d46c92f209a44c0f1c829460d327499d"


def remote(command, **kwargs):
    return subprocess.run(
        ["ssh", "-o", "BatchMode=yes", HOST,
         "cd " + shlex.quote(REMOTE) + " && " + command],
        check=True, **kwargs,
    )


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in {"build", "lean"}:
        raise SystemExit(__doc__)
    mode, *args = sys.argv[1:]
    if mode == "lean" and (len(args) != 1 or not args[0].endswith(".lean")):
        raise SystemExit("lean mode requires one project-relative .lean file")
    for pin in ["lean-toolchain", "lake-manifest.json"]:
        actual = remote("sha256sum " + shlex.quote(pin), capture_output=True, text=True)
        expected = hashlib.sha256((ROOT / pin).read_bytes()).hexdigest()
        if actual.stdout.split()[0] != expected:
            raise SystemExit("Remote pin differs: " + pin)
    actual = remote("git -C .lake/packages/mathlib rev-parse HEAD", capture_output=True, text=True)
    if actual.stdout.strip() != MATHLIB:
        raise SystemExit("Remote Mathlib checkout differs from the reviewed pin")
    paths = [Path("lakefile.toml"), Path("Showcase.lean"), Path("HotSpots.lean")]
    paths += sorted(p.relative_to(ROOT) for p in (ROOT / "HotSpots").rglob("*.lean"))
    paths += [Path("verification/StatementAudit.lean")]
    paths += sorted(p.relative_to(ROOT) for p in (ROOT / "verification/formalization").rglob("*.lean"))
    with tempfile.TemporaryFile() as archive:
        with tarfile.open(fileobj=archive, mode="w") as tar:
            for p in paths:
                if (ROOT / p).is_file():
                    tar.add(ROOT / p, arcname=str(p))
        archive.seek(0)
        remote("tar -xf -", stdin=archive)
    lake = "/home/lukas/.elan/bin/lake"
    command = [lake, "build", *args] if mode == "build" else [lake, "env", "lean", *args]
    print(HOST + ":" + REMOTE + "$ " + shlex.join(command), flush=True)
    remote(shlex.join(command))


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode)
