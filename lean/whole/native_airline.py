"""Compatibility entry point for the airline D1 transfer."""

from . import native_pattern


def render(doc):
    return native_pattern.render("P0450", doc)


def check(pid, doc, folder, lean, *, artifact_dir=None):
    if pid != "P0450":
        return None
    return native_pattern.check(pid, doc, folder, lean, artifact_dir=artifact_dir)
