"""Run the independent mathematical verifier for a submitted certificate."""
import importlib.util
import json
from pathlib import Path


def check(instance_path, solution_path):
    spec = importlib.util.spec_from_file_location("_P0488_verification", Path(__file__).with_name("check_feasibility.py"))
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    return verifier.verify_documents(instance_path, solution_path)
