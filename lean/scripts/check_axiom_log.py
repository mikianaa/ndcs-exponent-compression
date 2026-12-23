"""Reject nonstandard axioms and require all final theorem audit records."""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "NDCS.Assembly.sixPrimeTheorem",
    "NDCS.Assembly.theorem1_verified",
    "NDCS.Assembly.no_squarefree_NDCS_verified",
}

def check(log: str) -> None:
    seen = set()
    for name, raw in re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
        log, re.MULTILINE,
    ):
        axioms = {a.strip() for a in raw.split(",") if a.strip()}
        unexpected = axioms - ALLOWED
        if unexpected:
            raise ValueError(f"{name}: unexpected axioms {sorted(unexpected)}")
        seen.add(name)
    missing = REQUIRED - seen
    if missing:
        raise ValueError(f"Missing final theorem audit(s): {sorted(missing)}")
    print(f"PASS: {len(seen)} theorem audit(s), all axioms are standard.")

if __name__ == "__main__":
    try:
        check(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
