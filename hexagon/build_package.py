"""Build the Hexagon upload archive.

Hexagon accepts pdfLaTeX sources (main file ending in .tex) and supporting data and scripts under
anc/ (.py, .json and a few other text formats; never compiled or executed). Lean files are not
accepted there; link the formalization from the comments field instead.

Usage, from the repository root:
    python hexagon/build_package.py
writes hexagon/dist/ndcs-exponent-compression-hexagon.zip (ignored by git).
"""
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "hexagon" / "dist" / "ndcs-exponent-compression-hexagon.zip"

FILES = {"main.tex": ROOT / "paper" / "main.tex"}
for sub in ("experiments", "results"):
    for path in sorted((ROOT / "verification" / sub).iterdir()):
        if path.suffix in {".py", ".json"}:
            FILES[f"anc/{sub}/{path.name}"] = path


def main():
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(OUT, "w", zipfile.ZIP_DEFLATED) as archive:
        for name, path in FILES.items():
            data = path.read_bytes()
            assert len(data) < 4 * 2**20, f"{name} exceeds the 4 MiB text asset limit"
            archive.writestr(name, data)
    print(f"wrote {OUT.relative_to(ROOT)} with {len(FILES)} files, {OUT.stat().st_size} bytes")


if __name__ == "__main__":
    main()
