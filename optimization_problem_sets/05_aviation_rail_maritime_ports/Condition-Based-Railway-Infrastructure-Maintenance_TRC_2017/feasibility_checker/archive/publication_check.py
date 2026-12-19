"""Certify all three optimization levels and the two measured-day transitions."""
import json
from pathlib import Path
from check_solution import check as verify

def check(instance_path,solution_path):
    d=json.loads(Path(instance_path).read_bytes())
    s=json.loads(Path(solution_path).read_bytes())
    if s['status']!='certified_two_day_source_execution':
        raise ValueError('Unexpected hierarchy execution status')
    report=verify(d,s)
    if s['lower_call_count']!=sum('low' in day for day in s['days']):
        raise ValueError('Inconsistent lower-level operation count')
    return report
