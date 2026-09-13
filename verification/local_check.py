#!/usr/bin/env python3
"""Pinned local Lean checks. Usage: local_check.py build [targets] | lean file.lean"""
from contextlib import contextmanager
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

for stream in (sys.stdout, sys.stderr):
    if hasattr(stream, "reconfigure"):
        stream.reconfigure(encoding="utf-8", errors="replace")

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.33.0"

# The full Mathlib import consumes several GB of Windows committed memory
# per compiler process. Bound Lake's worker pool on the recipient PC.
if os.name == "nt":
    os.environ.setdefault("LEAN_NUM_THREADS", "2")


def executable(name):
    found = shutil.which(name)
    if found:
        return found
    candidate = Path.home() / ".elan/bin" / (name + (".exe" if os.name == "nt" else ""))
    if candidate.is_file():
        return str(candidate)
    raise RuntimeError(f"{name} is missing. Read WINDOWS_START_HERE.md and reopen your terminal.")


def git_output(*args, cwd=ROOT):
    return subprocess.check_output([executable("git"), *args], cwd=cwd,
                                   text=True, encoding="utf-8").strip()


def check_pins():
    pins = json.loads((ROOT / "transfer/pins.json").read_text(encoding="utf-8"))
    for name, digest in pins.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Pinned configuration changed: {name}; do not update dependencies.")


def check_packages():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in manifest["packages"]:
        path = ROOT / manifest["packagesDir"] / package["name"]
        if not (path / ".git").exists():
            raise RuntimeError(f"Missing dependency {package['name']}; run handoff_tools/setup_local.py")
        if git_output("rev-parse", "HEAD", cwd=path) != package["rev"]:
            raise RuntimeError(f"Wrong dependency revision: {package['name']}")
        subprocess.run([executable("git"), "diff", "--exit-code", "--quiet", "HEAD", "--"],
                       cwd=path, check=True)


def lake_command(*args):
    return [executable("elan"), "run", TOOLCHAIN, "lake", *args]


def check_environment():
    check_pins()
    check_packages()
    version = subprocess.check_output(
        [executable("elan"), "run", TOOLCHAIN, "lean", "--version"],
        cwd=ROOT, text=True, encoding="utf-8").strip()
    if not re.search(r"\bversion 4\.33\.0(?:,|\s|\))", version):
        raise RuntimeError("Unexpected Lean version: " + version)
    return version


@contextmanager
def check_lock():
    directory = ROOT / ".lake"
    directory.mkdir(exist_ok=True)
    lock = directory / "hotspots-check.lock"
    try:
        fd = os.open(lock, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    except FileExistsError:
        raise RuntimeError(f"A setup/check is already running: {lock}. "
                           "Remove a stale lock only after confirming its process has exited.")
    try:
        with os.fdopen(fd, "w") as stream:
            stream.write(str(os.getpid()))
        yield
    finally:
        lock.unlink()


def run_check(mode, args, log=None):
    if mode not in {"build", "lean"}:
        raise RuntimeError(__doc__)
    if mode == "lean":
        if len(args) != 1 or not args[0].endswith(".lean"):
            raise RuntimeError("lean mode requires one project-relative .lean file")
        path = (ROOT / args[0]).resolve()
        if not path.is_relative_to(ROOT) or not path.is_file():
            raise RuntimeError("Lean file must exist inside this project")
    command = lake_command("build", *args) if mode == "build" else lake_command("env", "lean", *args)
    print("Local check: " + subprocess.list2cmdline(command), flush=True)
    if log is None:
        subprocess.run(command, cwd=ROOT, check=True)
    else:
        with Path(log).open("w", encoding="utf-8", newline="\n") as stream:
            with subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True,
                                  encoding="utf-8", errors="replace") as process:
                for line in process.stdout:
                    stream.write(line)
                    stream.flush()
                    print(line, end="", flush=True)
                result = process.wait()
            if result:
                raise subprocess.CalledProcessError(result, command)
    check_pins()
    check_packages()
    return command


def main():
    if len(sys.argv) < 2:
        raise RuntimeError(__doc__)
    with check_lock():
        print(check_environment(), flush=True)
        run_check(sys.argv[1], sys.argv[2:])


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error))
