from __future__ import annotations
from importlib.util import spec_from_file_location as _inline_spec
import importlib.util

def load_module(path):
    spec = _inline_spec("local_native_solver", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
