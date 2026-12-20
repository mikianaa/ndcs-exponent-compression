"""Recompute all published bounds away from the versioned result files."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("run with Python assertions enabled")
    with TemporaryDirectory(prefix="ndcs-") as temp:
        output = Path(temp) / "results"
        output.mkdir()
        for program in ("check_compression", "verify_general", "audit_general",
                        "probe_general13", "check_literature_examples"):
            print("Running", program, flush=True)
            subprocess.run([sys.executable, "-B", str(HERE / (program + ".py"))],
                           cwd=temp, check=True)
        for name in ("general17_certificate.json", "general17_audit.json"):
            expected = json.loads((ROOT / "results" / name).read_text(encoding="utf8"))
            actual = json.loads((output / name).read_text(encoding="utf8"))
            assert len(actual["upper"]) == 36
            assert max(actual["upper"].values()) == actual["maximum"] < actual["scale"]
            assert expected == actual, f"reproduction differs from {name}"
            print("PASS. Exact match for", name)


if __name__ == "__main__":
    main()
