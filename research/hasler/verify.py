"""Compile archived Lean sources and independently replay their declarations."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="module names and their dependencies (default: all)")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    manifest = json.loads((root / "sources.json").read_text(encoding="utf-8"))
    sources = manifest["modules"]
    object_dir = root / ".lake" / "build" / "lib" / "lean"
    object_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(object_dir), env.get("LEAN_PATH")]))
    selected = set()
    ordered = []

    def visit(name):
        if name not in sources:
            parser.error(f"unknown module {name}")
        if name in selected:
            return
        selected.add(name)
        for dependency in sources[name]["imports"]:
            visit(dependency)
        ordered.append(name)

    for name in args.modules or sorted(sources):
        visit(name)
    version = subprocess.check_output(["lean", "--version"], cwd=root, env=env, text=True)
    if "version 4.36.0," not in version:
        raise SystemExit(f"Expected Lean 4.36.0, found {version.strip()}")
    for name in ordered:
        source = root / (name + ".lean")
        if hashlib.sha256(source.read_bytes()).hexdigest() != sources[name]["sha256"]:
            raise SystemExit(f"Source checksum mismatch in {source.name}")

    with tempfile.TemporaryDirectory() as tmp:
        replay = Path(tmp) / "Replay.lean"
        for i, name in enumerate(ordered, 1):
            print(f"[{i}/{len(ordered)}] {name}", flush=True)
            limits = ["-s", "393216", "--threads=1", "-DmaxRecDepth=100000",
                      "-DmaxHeartbeats=4000000"]
            subprocess.run(["lean", "-M", "11800", *limits, "-o",
                            str(object_dir / (name + ".olean")), name + ".lean"],
                           cwd=root, env=env, check=True)
            replay.write_text(f"import LeanChecker\n#eval replayFromImports `{name}\n",
                              encoding="utf-8")
            subprocess.run(["lean", "-M", "14500", *limits, str(replay)],
                           cwd=root, env=env, check=True)
    print(f"Kernel replay passed for {len(ordered)} modules.")


if __name__ == "__main__":
    main()
