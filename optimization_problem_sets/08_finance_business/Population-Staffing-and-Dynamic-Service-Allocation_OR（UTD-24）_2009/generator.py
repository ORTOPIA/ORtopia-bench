"""Regenerate population staffing inputs using published business anchors."""
import argparse
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent / "solver_code"))
from package_io import add_selection, ensure_output, folder, regenerate, select


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_selection(parser)
    parser.add_argument("--out",required=True,type=Path,help="separate output directory")
    args = parser.parse_args()
    cases = select(parser,args)
    out = ensure_output(args.out)
    for row,entry,_ in cases:
        destination = folder(out,row) / "instance.json"
        regenerate(row,entry,destination)
        print(row["id"],entry["sha256"],destination)


if __name__ == "__main__":
    main()

