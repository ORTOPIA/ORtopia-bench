"""Specialized proofs for the early whole-model contracts."""
from . import early187_self, early187_proofs, early187_direct, early187_aux


def alternatives(pid):
    for module in (early187_self, early187_proofs, early187_direct, early187_aux):
        answer = module.alternatives(pid)
        if answer[2]:
            return answer
    return (), "", ""
