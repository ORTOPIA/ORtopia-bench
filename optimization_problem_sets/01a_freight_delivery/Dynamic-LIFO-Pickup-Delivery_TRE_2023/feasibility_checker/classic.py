"""The small and medium cases use the same P0278 event model as large."""
if __package__:
    from .cli_entry import check
else:
    from cli_entry import check

__all__ = ["check"]
