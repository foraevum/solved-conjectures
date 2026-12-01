#!/usr/bin/env python3
"""Run all standalone Python verifiers and static Lean/hygiene audits."""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT / "results"
LEAN_DIR = ROOT / "lean" / "SolvedConjectures"

FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|admit|native_decide|sorryAx)\b|Lean\.ofReduceBool|^\s*axiom\s+",
    re.MULTILINE,
)
PRIVATE_RE = re.compile(r"/Users/|/private/tmp/|—", re.IGNORECASE)


def audit_static() -> None:
    lean_files = sorted(LEAN_DIR.glob("*.lean"))
    assert len(lean_files) == 33, f"Expected 33 Lean modules, found {len(lean_files)}"
    total_lines = 0
    for f in lean_files:
        text = f.read_text(encoding="utf-8")
        total_lines += len(text.splitlines())
        bad = FORBIDDEN_LEAN_RE.findall(text)
        assert not bad, f"Forbidden Lean token(s) in {f.name}: {bad}"
        leaks = PRIVATE_RE.findall(text)
        assert not leaks, f"Hygiene failure in {f.name}: {leaks}"

    for md in [
        ROOT / "README.md",
        ROOT / "CONTENTS.md",
        *(ROOT / "audits").glob("*.md"),
        *RESULTS_DIR.rglob("*.md"),
        *RESULTS_DIR.rglob("*.py"),
    ]:
        text = md.read_text(encoding="utf-8")
        leaks = PRIVATE_RE.findall(text)
        assert not leaks, f"Hygiene failure in {md.relative_to(ROOT)}: {leaks}"

    print(
        f"PASS static audit: {len(lean_files)} Lean modules ({total_lines:,} lines), "
        "0 sorry/admit/native_decide/axiom, 0 em dashes, 0 local path leaks."
    )


def run_python_verifiers() -> None:
    dirs = sorted(p for p in RESULTS_DIR.iterdir() if p.is_dir())
    assert len(dirs) == 33, f"Expected 33 result directories, found {len(dirs)}"
    for d in dirs:
        script = d / "verify.py"
        assert script.is_file(), f"Missing {script}"
        proc = subprocess.run(
            [sys.executable, "-B", str(script)],
            cwd=d,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            sys.stderr.write(f"FAIL {d.name} (exit {proc.returncode})\n{proc.stdout}\n{proc.stderr}\n")
            raise SystemExit(proc.returncode)
        print(f"PASS {d.name}")
    print(f"PASS all {len(dirs)}/33 standalone Python verifiers exited 0.")


def run_lean_build() -> None:
    proc = subprocess.run(["lake", "build"], cwd=ROOT / "lean")
    if proc.returncode != 0:
        raise SystemExit(proc.returncode)
    print("PASS lake build exited 0.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-lean", action="store_true", help="Also run `lake build` in lean/.")
    args = parser.parse_args()
    audit_static()
    run_python_verifiers()
    if args.with_lean:
        run_lean_build()


if __name__ == "__main__":
    main()
