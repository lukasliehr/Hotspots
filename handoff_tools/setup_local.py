#!/usr/bin/env python3
"""Install the exact locked Lean toolchain and dependencies for this source archive."""
from pathlib import Path
import argparse
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verification"))
from local_check import (TOOLCHAIN, executable, git_output, check_pins,
                         check_packages, check_environment, lake_command, check_lock)

def run(args, cwd=ROOT):
    print(subprocess.list2cmdline(args), flush=True)
    subprocess.run(args, cwd=cwd, check=True)

def install_packages():
    git = executable("git")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in manifest["packages"]:
        path = ROOT / manifest["packagesDir"] / package["name"]
        if not path.exists():
            path.mkdir(parents=True)
        if not (path / ".git").exists():
            if any(path.iterdir()):
                raise RuntimeError(f"Refusing to overwrite nonempty dependency directory: {path}")
            run([git, "init"], path)
            run([git, "config", "core.autocrlf", "false"], path)
            run([git, "config", "core.longpaths", "true"], path)
            run([git, "remote", "add", "origin", package["url"]], path)
        if git_output("status", "--porcelain", "--untracked-files=no", cwd=path):
            raise RuntimeError(f"Dependency has local changes: {path}")
        actual = subprocess.run([git, "rev-parse", "--verify", "HEAD"], cwd=path,
                                capture_output=True, text=True)
        if actual.returncode == 0:
            if actual.stdout.strip() != package["rev"]:
                raise RuntimeError(f"Existing dependency has a different revision: {path}")
        else:
            run([git, "fetch", "--depth", "1", "origin", package["rev"]], path)
            run([git, "-c", "core.autocrlf=false", "checkout", "--detach", package["rev"]], path)
    check_packages()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-cache", action="store_true",
                        help="Skip optional Mathlib cache download")
    args = parser.parse_args()
    check_pins()
    with check_lock():
        elan = executable("elan")
        installed = subprocess.check_output([elan, "toolchain", "list"],
                                            text=True, encoding="utf-8")
        if not any(line.split()[0] == TOOLCHAIN for line in installed.splitlines()
                   if line.strip()):
            run([elan, "toolchain", "install", TOOLCHAIN])
        install_packages()
        if not args.skip_cache:
            run(lake_command("exe", "cache", "get"))
        print(check_environment())
    print("Setup complete. Run: python verification/local_check.py build Showcase")

if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error))
