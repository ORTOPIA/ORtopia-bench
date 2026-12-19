"""Check a submitted policy or certificate using this problem's mathematical verifier."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def check(instance_path, solution_path):
    with tempfile.TemporaryDirectory() as directory:
        report_path = Path(directory) / "verification.json"
        command = [sys.executable, "-B", str(Path(__file__).with_name('verify_solution.py')),
                   "--instance", str(Path(instance_path).resolve()), "--solution",
                   str(Path(solution_path).resolve()), "--output", str(report_path)]
        result = subprocess.run(command, capture_output=True)
        if not report_path.is_file():
            return {"passed": False, "error": "The mathematical verifier did not produce a report"}
        with report_path.open(encoding="utf-8") as stream:
            report = json.load(stream)
        if result.returncode and report.get("passed") is True:
            return {"passed": False, "error": "The verifier did not complete successfully"}
        return report
