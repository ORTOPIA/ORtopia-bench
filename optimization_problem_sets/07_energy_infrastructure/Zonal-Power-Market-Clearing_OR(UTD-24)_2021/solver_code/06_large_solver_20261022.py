from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[3]/'large_scale_solver'
sys.path.insert(0,str(ROOT))
from constraint_complete_large import solve_path, main
if __name__ == '__main__':main()
