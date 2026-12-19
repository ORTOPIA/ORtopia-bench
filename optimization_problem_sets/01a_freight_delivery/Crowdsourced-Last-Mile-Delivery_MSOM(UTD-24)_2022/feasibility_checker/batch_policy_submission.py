"""Reconstruct the service coordinates specified by P0004 equation (14)."""
import math

import numpy as np


def complete_submission(data, candidate, service_model):
    from cli_entry import ProtocolError

    def scalar(name):
        value = candidate[name]
        if type(value) not in (float, int) or not math.isfinite(value):
            raise ProtocolError(f"{name} must be a finite number", category="format_error")
        return value

    share = scalar("P")
    wage = scalar("w")
    cost, _, _, slope, intercept = service_model.service_coefficients(data)
    objective = cost * share * wage + (1 - share) * data["c_T"]
    if "objective" in candidate:
        objective = scalar("objective")
    if "objective_value" in candidate:
        stated = scalar("objective_value")
        if "objective" in candidate and abs(stated - objective) > 1e-7:
            raise ProtocolError("Conflicting objective values", category="format_error")
        objective = stated

    # A zero share violates the original domain. Keep it in the submitted
    # vector so the feasibility checker can report the policy violation.
    service = slope / share + intercept if share != 0 else np.zeros_like(slope)
    return {
        "batch_service_primal": service_model.pack_service(np.r_[share, wage, service]),
        "objective": objective,
    }
