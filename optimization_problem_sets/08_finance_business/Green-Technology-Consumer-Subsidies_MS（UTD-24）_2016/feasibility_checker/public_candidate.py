"""Read a P0473 submission in the repository's solution envelope."""

import json
from pathlib import Path

import replay


class InvalidEnvelope(ValueError):
    category = "format_error"


def _arrays(packet, scratch):
    encoded = packet.get("npz_base64")
    if type(encoded) is not str:
        raise InvalidEnvelope("Expected a base64-encoded NPZ submission")
    # Use the original bounded numeric parser before inspecting any arrays.
    staged = Path(scratch) / "published_arrays.json"
    with staged.open("x", encoding="utf-8") as stream:
        json.dump({"npz_base64": encoded}, stream)
    try:
        return replay.read_candidate(staged)
    except replay.Invalid as exc:
        raise InvalidEnvelope(str(exc)) from exc


def normalize(packet, instance, scratch):
    decisions = _arrays(packet, scratch)
    if set(decisions) == {"cut", "centers", "length", "den", "rad"}:
        raise InvalidEnvelope(
            "This archive identifies continuous roots by intervals. "
            "The registered checker needs explicit integer sales_ticks and optional dual_ticks. "
            "Rounding a root would change the submitted policy."
        )
    return {"npz_base64": packet["npz_base64"]}
