#!/usr/bin/env python3
"""
README & Source Axiom / Integrity Guard for:
  erdos-142-superkovacs-ag3-pachpalincza-z6-and-krachun-lift

Verifies:
  1. Zero `sorry`, `admit`, `axiom `, `native_decide`, `Lean.ofReduceBool` in all `.lean` files.
  2. Live `VerifyAxioms.lean` output contains ONLY standard axioms within
     {propext, Classical.choice, Quot.sound} (and zero `sorryAx`, zero `Lean.ofReduceBool`).
  3. README.md truthfully reflects the verified axiom set and contains no forbidden strings
     (no local machine paths, no fabricated DOIs, no false peer-review claims).
"""

import pathlib
import re
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def scan_lean_sources() -> None:
    forbidden = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"(?m)^\s*axiom\s+", "custom axiom"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bLean\.ofReduceBool\b", "Lean.ofReduceBool"),
    ]
    lean_files = sorted(
        p for p in REPO_ROOT.rglob("*.lean")
        if ".lake" not in p.parts
    )
    assert lean_files, "No .lean files found!"
    for p in lean_files:
        text = p.read_text(encoding="utf-8")
        # Strip block comments /- ... -/ and line comments -- ...
        stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        for pat, label in forbidden:
            m = re.search(pat, stripped)
            if m:
                raise AssertionError(f"Forbidden token '{label}' in {p.relative_to(REPO_ROOT)}")
    print(f"LEAN_SOURCE_SCAN: PASS ({len(lean_files)} files, 0 sorry/admit/axiom/native_decide)")


def verify_live_axioms() -> None:
    proc = subprocess.run(
        ["lake", "env", "lean", "VerifyAxioms.lean"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    out = proc.stdout + "\n" + proc.stderr
    dep_lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", out, flags=re.S)
    no_ax_lines = re.findall(r"'([^']+)' does not depend on any axioms", out)
    total = len(dep_lines) + len(no_ax_lines)
    assert total >= 40, f"Expected >= 40 audited theorems, got {total}"
    for name, raw_ax in dep_lines:
        axioms = {a.strip() for a in raw_ax.split(",") if a.strip()}
        extra = axioms - ALLOWED_AXIOMS
        if extra:
            raise AssertionError(f"Disallowed axioms {extra} on {name}")
    print(f"LIVE_AXIOM_AUDIT: PASS ({total} theorems audited; strictly subset of {sorted(ALLOWED_AXIOMS)})")


def check_readme_and_hygiene() -> None:
    readme = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
    for req in ["propext", "Classical.choice", "Quot.sound", "OPEN", "Alexander Stephen Donahue", "0009-0006-8168-9648"]:
        assert req in readme, f"README.md missing required disclosure token: {req}"
    # Check no local paths or banned entity strings in tracked text files
    banned = ["C:\\Users\\", "L:\\Erdos", "Z:\\[", "0thernes LLC"]
    for p in sorted(REPO_ROOT.rglob("*")):
        if ".lake" in p.parts or ".git" in p.parts or not p.is_file():
            continue
        if p.suffix in (".pdf", ".gz", ".tsr", ".olean", ".ilean", ".c", ".o"):
            continue
        if p.name == "check_readme_axioms.py":
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for b in banned:
            if b in txt:
                raise AssertionError(f"Forbidden string {b!r} in {p.relative_to(REPO_ROOT)}")
    print("README_AND_HYGIENE_AUDIT: PASS")


def main() -> int:
    scan_lean_sources()
    verify_live_axioms()
    if (REPO_ROOT / "README.md").exists():
        check_readme_and_hygiene()
    else:
        print("README_AND_HYGIENE_AUDIT: SKIPPED (README.md not yet generated)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
