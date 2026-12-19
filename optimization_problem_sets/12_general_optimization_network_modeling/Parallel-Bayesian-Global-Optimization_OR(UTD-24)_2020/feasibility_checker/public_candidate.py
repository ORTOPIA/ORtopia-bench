"""Preserve a P0537 archived design and its scale in the original checker format."""

import base64
import io
import numpy as np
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
    if "design" not in decisions:
        return {"npz_base64": packet["npz_base64"]}
    if set(decisions) != {"design", "scale"}:
        raise InvalidEnvelope("Expected exactly design and scale in the archived submission")
    with Path(instance).open("rb") as stream:
        d = json.load(stream)
    if decisions["design"].shape != (d["pairs"], 2) or decisions["scale"].shape not in ((), (1,)):
        raise InvalidEnvelope("Archived design or scale has the wrong shape")
    # Rename only. Preserve the submitted numeric values, dtypes and scale.
    archive = io.BytesIO()
    np.savez_compressed(archive, x=decisions["design"], scale=decisions["scale"])
    return {"npz_base64": base64.b64encode(archive.getvalue()).decode("ascii")}
