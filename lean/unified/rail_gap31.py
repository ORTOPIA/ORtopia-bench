"""Prove an observable objective mismatch on the reference's three-station train."""

from whole import formula19


def branch(profile, rows):
    """The candidate must match the entire observed train plan and its value."""
    if profile.coordinate_certificate:
        return ""
    point = formula19.native("P0353", profile, rows)
    if not point:
        return ""
    prefix, marker, _ = point.partition("    · rintro ⟨y,hy,hp,_⟩")
    if not marker:
        return ""
    names = ["actual_objective", "WholeReference.netProfit"]
    names.extend(f"sub{i}" for i, r in enumerate(rows) if r["kind"] == "objective")
    names.extend(f"gold{i}" for i, row in enumerate(profile.rows.values()) if row[0] == "objective")
    names = ", ".join(names)
    return prefix.replace("ortopia_try 2400000", "ortopia_try 10000000") + f"""    · rintro ⟨y,_,hp,hv⟩
      change y = z at hp
      subst y
      change actual_objective q a z = (gradingModel q).value a z at hv
      rw [cover_objective q a z] at hv
      simp only [{names}] at hv
      linarith only [hv]"""
