"""Replay the curved proofs and audit the axioms of each public local theorem."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

PROJECT = Path(__file__).resolve().parent
BASELINE = PROJECT / "euclidean"
CACHE = Path.home() / ".cache" / "lean-research" / "4.19.0"
MATHLIB = Path(os.environ.get("MATHLIB_DIR", CACHE / "mathlib4"))
MATHLIB_COMMIT = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
PUBLIC = re.compile(r"^theorem\s+(\w+)", re.MULTILINE)
IMPORT = re.compile(r"^import\s+([\w.]+)\s*$", re.MULTILINE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--fresh", action="store_true", help="also rebuild all sourced dependencies")
    parser.add_argument("modules", nargs="*", help="default: every local Lean module")
    args = parser.parse_args()
    if not args.inside_lake:
        commit = subprocess.check_output(["git", "-C", str(MATHLIB), "rev-parse", "HEAD"], text=True).strip()
        if commit != MATHLIB_COMMIT:
            raise SystemExit(f"Expected mathlib {MATHLIB_COMMIT}, found {commit}")
        lake = os.environ.get("LAKE_BIN", str(CACHE / "lean-4.19.0-darwin_aarch64" / "bin" / "lake"))
        os.execvp(lake, [lake, "--dir", str(MATHLIB), "env", sys.executable, str(PROJECT / "replay.py"),
                         "--inside-lake", *sys.argv[1:]])

    build = PROJECT / ".lean-build"
    build.mkdir(exist_ok=True)
    os.environ["LEAN_PATH"] = str(build) + os.pathsep + os.environ.get("LEAN_PATH", "")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.19.0," not in version:
        raise SystemExit(f"Unexpected Lean toolchain: {version}")
    print(version, flush=True)
    print(f"mathlib {MATHLIB_COMMIT}", flush=True)
    modules = set(args.modules or [file.stem for file in PROJECT.glob("*.lean")])
    stamps = {}
    audited = set()
    auxiliary = set()

    def prepare_overlay(directory):
        # Lean resolves a module family at its first matching root. Mirror the
        # cached siblings, replacing only branches that need a locally built object.
        local = build
        cached = MATHLIB / ".lake" / "build" / "lib" / "lean"
        for part in directory.parts:
            local = local / part
            cached = cached / part
            if local.is_symlink():
                if local.resolve() != cached.resolve():
                    raise SystemExit(f"Unexpected library symlink at {local}")
                local.unlink()
            local.mkdir(exist_ok=True)
            if cached.is_dir():
                for sibling in cached.iterdir():
                    link = local / sibling.name
                    if not link.exists() and not link.is_symlink():
                        link.symlink_to(sibling, target_is_directory=sibling.is_dir())

    def mathlib_import(name):
        relative = Path(*name.split("."))
        cached = MATHLIB / ".lake" / "build" / "lib" / "lean" / relative.with_suffix(".olean")
        obj = build / relative.with_suffix(".olean")
        if cached.is_file() or name in auxiliary:
            return
        file = MATHLIB / relative.with_suffix(".lean")
        for dependency in IMPORT.findall(file.read_text()):
            if dependency.startswith("Mathlib."):
                mathlib_import(dependency)
        if args.fresh or not obj.is_file() or obj.stat().st_mtime_ns < file.stat().st_mtime_ns:
            prepare_overlay(relative.parent)
            subprocess.run(["lean", "-o", str(obj), str(file.relative_to(MATHLIB))],
                           cwd=MATHLIB, check=True)
            print(f"[{name}] compiled pinned mathlib source into the project", flush=True)
        auxiliary.add(name)

    def check(name):
        if name in stamps:
            return stamps[name]
        file = PROJECT / f"{name}.lean"
        local = file.is_file()
        if not local:
            file = BASELINE / f"{name}.lean"
        source = file.read_text()
        newest = file.stat().st_mtime_ns
        for dep in IMPORT.findall(source):
            if dep.startswith("Mathlib."):
                mathlib_import(dep)
            elif dep != "Mathlib":
                newest = max(newest, check(dep))
        obj = build / f"{name}.olean"
        if local or args.fresh or not obj.exists() or obj.stat().st_mtime_ns < newest:
            run = subprocess.run(["lean", "-o", str(obj), file.name], cwd=file.parent,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(f"[{name}]\n{run.stdout.rstrip()}", flush=True)
            if run.returncode or "declaration uses 'sorry'" in run.stdout:
                raise SystemExit(f"FAILED {name}")
            checked = set()
            for theorem, axiom_list in AXIOMS.findall(run.stdout):
                found = set(filter(None, axiom_list.split(", ")))
                if found - ALLOWED:
                    raise SystemExit(f"{theorem}: unexpected axioms {found - ALLOWED}")
                checked.add(theorem)
            if local:
                expected = set(PUBLIC.findall(source))
                names = {name.rsplit(".", 1)[-1] for name in checked if name.startswith("CurvedKP.")}
                if expected - names:
                    raise SystemExit(f"Missing axiom audit for {sorted(expected - names)}")
                if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s", source, re.MULTILINE):
                    raise SystemExit(f"Forbidden proof placeholder, declaration, or native tactic in {name}")
                audited.update(checked)
        stamps[name] = obj.stat().st_mtime_ns
        return stamps[name]

    for name in sorted(modules):
        check(name)
    print(f"PASS: {len(audited)} public local theorems, {len(stamps)} local and dependency modules.", flush=True)


if __name__ == "__main__":
    main()
