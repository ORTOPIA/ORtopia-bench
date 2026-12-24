"""Independent original-objective refinements. Never derive a bound from a simulation mean."""
import sys, os, math, time, json, hashlib, importlib
from pathlib import Path
from fractions import Fraction as F

def endpoints(x):
    if isinstance(x,F):
        return math.nextafter(float(x),-math.inf), math.nextafter(float(x), math.inf)
    raise TypeError

def store(name,ref):
    Path(name).write_text(json.dumps(ref,sort_keys=True,separators=(',',':')))

