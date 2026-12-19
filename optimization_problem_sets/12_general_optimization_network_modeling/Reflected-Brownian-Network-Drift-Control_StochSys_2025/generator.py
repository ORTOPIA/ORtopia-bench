"""Regenerate the registered inputs for this model."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/"solver_code"))
from runtime import main

if __name__ == "__main__":
    main("generate")
