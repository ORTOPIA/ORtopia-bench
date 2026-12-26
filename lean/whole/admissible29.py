"""Small, typed input witnesses. A sample still needs a Lean admission proof."""

# Each row is parameter, input, raw decision and proof. The seed changes
# dimensions, costs or use of a decision. None changes the reference domain.
_CASES = {
    "P0008": (
        "⟨@p, 1⟩",
        """⟨fun _ _ => 0, fun _ => 1, fun _ => 1, fun _ => @u, @u, @u,
        fun _ _ => 0, fun _ _ => 0, fun _ => @u, fun _ _ _ => 0, fun _ _ _ => 0, @u⟩""",
        """⟨fun _ _ _ => false, fun _ _ => false, fun _ _ => @x, fun _ _ => 0,
        fun _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩""",
        "simp [WholeReference.model, dat, dim]"),
    "P0009": (
        "⟨0, 1, 1, @n⟩",
        """⟨fun _ => none, fun _ => 1, fun _ => @u, fun _ => 1, fun _ => 1,
        fun _ _ => 1, fun _ _ _ => 1, fun _ => 1, fun _ => 1, fun _ _ => @u, fun _ _ => 1⟩""",
        """⟨fun _ _ => 0, fun _ _ => 1, fun _ _ => @x, fun _ _ _ => @u,
        fun _ _ => 0, fun _ _ => false⟩""",
        """exact ⟨rfl, fun i hi => False.elim (hi (Subsingleton.elim (α := Fin 1) i 0)),
    fun i hi => False.elim (by obtain ⟨j,h⟩ := hi; cases h)⟩"""),
    "P0013": (
        "⟨1, 1, 1⟩",
        """⟨fun _ => 0, fun _ => none, fun _ => 1, 1, fun _ => @d, fun _ => @p,
        fun _ => 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, none,
        false, 0, fun i => if i.val = 0 then 0 else 1, fun _ => @u⟩""",
        """⟨fun _ => @x, fun _ => 0, fun _ => false, fun _ => false,
        fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩""",
        """refine ⟨Nat.zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, ?_,
    fun _ => ⟨iff_of_true rfl rfl, zero_le_one⟩, fun _ _ h => (by cases h), ?_,
    fun i hi => False.elim (hi (fun _ h => (by cases h)))⟩
  · intro m
    rw [show m = (0 : Fin 1) from Subsingleton.elim ..]
    exact zero_lt_one
  · simp [dat, dim, WholeReference.N, Fin.sum_univ_one]"""),
    # Without driver/passenger classes no Poisson source is required.
    # The two remaining primitive events still need an independence proof.
    "P0019": (
        "⟨0, 0, Unit, ⊤⟩",
        """⟨MeasureTheory.Measure.dirac (), fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ _ => 0,
        fun _ => @d + @p, 1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
        fun k => (k : ℝ), fun _ _ _ => 0, fun _ _ => 0⟩""",
        """⟨⟨fun _ _ _ => none⟩, fun _ _ _ => 0, fun _ _ _ _ => 0,
        fun _ _ _ => 0, fun _ _ _ _ => 0⟩""",
        """let impossible : WholeReference.Source dim → False :=
    fun s => Sum.elim (fun t => Fin.elim0 t.1) (fun j => Fin.elim0 j) s
  refine ⟨zero_lt_one, Nat.cast_zero, Nat.strictMono_cast, fun t => exists_nat_gt t,
    fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun i => Fin.elim0 i, fun j => Fin.elim0 j,
    ?_, fun _ => le_top, ?_, fun j => Fin.elim0 j, fun s => False.elim (impossible s),
    fun s => False.elim (impossible s)⟩
  · exact inferInstanceAs (MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.dirac ()))
  · intro A events _
    let joint := {ω : dim.Sample | ∀ s ∈ A, ω ∈ events s}
    by_cases h : ∀ s ∈ A, () ∈ events s
    · exact (MeasureTheory.Measure.dirac_apply_of_mem (s := joint) (a := ()) h).trans
        (Finset.prod_eq_one fun s hs => MeasureTheory.Measure.dirac_apply_of_mem (h s hs)).symm
    · push_neg at h
      obtain ⟨s, hs, bad⟩ := h
      have vanishes : ∀ B : Set dim.Sample, () ∉ B → dat.law B = 0 := by
        intro B hb
        simp [dat, MeasureTheory.Measure.dirac_apply, hb]
      exact (vanishes joint (fun a => bad (a s hs))).trans
        (Finset.prod_eq_zero hs (vanishes (events s) bad)).symm"""),
    "P0024": (
        "⟨1, 1, 1, 1, 1, 1, fun _ => 2⟩",
        """⟨fun _ _ => true, fun _ _ => @d, fun _ _ _ => 0, fun _ _ => @p, fun _ _ => @p,
        1, fun _ => 0, 1, fun _ _ => 1, fun _ => 0, 0, 1, fun _ => 1, fun _ _ => true,
        fun _ => 0, fun _ => 1, 0, fun _ _ _ => 0, fun _ _ => 0,
        fun _ _ => 0, fun _ _ => 1, fun _ => 0, 0⟩""",
        """⟨fun _ => @x, fun _ _ _ => 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => false⟩""",
        """refine ⟨(show (0 : Fin 2) ≠ 1 by decide), fun _ _ => zero_le_one, ?_⟩
  intro a _ _ l r
  let z := (∑ q, (0 : ℝ) * a l.castSucc q) + 0
  change 0 ≤ z ∧ z ≤ 1
  simp [z]"""),
    "P0025": (
        "⟨@n, 1⟩",
        """⟨fun _ => true, fun _ _ => true, fun _ _ => false, 1, 1, 1, 0, 1, 1,
        fun _ => 0, fun _ => 1, 0, 0, 0, fun _ => 0, fun _ => 1⟩""",
        "⟨fun _ _ => @b, fun _ => false⟩",
        """refine ⟨zero_le_one, zero_le_one, zero_le_one, le_rfl, zero_le_one, zero_le_one,
    fun _ => ⟨le_rfl, zero_le_one⟩, le_rfl, Nat.cast_nonneg _, ?_, ?_⟩
  · exact ⟨fun _ => 0, fun _ => 0, by simp [dat]⟩
  · intro n _ s
    let z := (0 : ℝ) * (n s : ℝ)
    change 0 ≤ z + 0 ∧ z + 0 ≤ z + 1
    simp [z]"""),
    "P0027": (
        "⟨2, 2, 1, 1, fun _ => 1, fun _ => 1⟩",
        """⟨fun i => i, fun _ => 0, fun _ => 1, fun _ _ => false, fun _ _ => @p,
        fun _ _ _ => @u, fun _ _ _ => 1, fun _ => 1, fun _ _ _ _ => false,
        fun _ _ => @d, fun _ _ => 1, 1, fun _ _ => true, fun _ _ => true⟩""",
        """⟨fun _ _ => false, fun _ _ _ => false, fun _ _ _ => @b,
        fun _ => @x, fun _ _ => true, fun _ _ => false⟩""",
        "exact ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩"),
    "P0035": (
        "⟨@n, 1⟩",
        """⟨fun _ _ => True, fun _ _ => @d, fun _ => 1, fun _ => 1, 1, 0, 1, 0, 1, 0,
        1 / 2, 1, 1, 0, 0, 1, 1, fun _ => 0, fun _ => 0, fun _ => 0⟩""",
        """⟨fun _ => @x, fun _ => 0, fun _ => 0, 0,
        ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩,
        ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩⟩""",
        """exact ⟨zero_lt_one, half_pos zero_lt_one, zero_lt_one,
    sub_pos.mpr (by change (1 : ℝ) / 2 < 1 / 1; rw [div_one]; exact half_lt_self zero_lt_one),
    ⟨1, Nat.zero_lt_one, by simp [dat]⟩, ⟨1, Nat.zero_lt_one, by simp [dat]⟩⟩"""),
    "P0036": (
        "⟨1, 1, 1, 1, @p⟩",
        """⟨fun _ => 0, fun _ _ => 1, fun _ => 1, fun _ _ _ => 0, fun _ _ => 1,
        fun _ _ => 0, fun _ => 1, fun _ _ => @d, fun z => |z 0|, 0, 1 / 2, 0⟩""",
        """⟨fun _ => @x, fun _ _ => @x, fun _ _ => 0,
        fun _ => true, 0, fun _ => 0, fun _ => 0, 0⟩""",
        """refine ⟨le_rfl, half_pos zero_lt_one, half_lt_self zero_lt_one,
    ⟨?_, fun x y => abs_add (x 0) (y 0), fun a x => abs_mul a (x 0)⟩,
    fun _ _ _ => rfl, ?_⟩
  · intro x
    refine ⟨abs_nonneg _, ?_⟩
    change |x 0| = 0 ↔ ∀ i, x i = 0
    rw [abs_eq_zero]
    exact ⟨fun h i => by rw [show i = (0 : Fin 1) from Subsingleton.elim ..]; exact h, fun h => h 0⟩
  · intro x _
    change 0 ≤ ∑ i, (0 : ℝ) * x i
    simp"""),
    "P0053": (
        "⟨1, @p, 1⟩",
        """⟨⟨1, 0, 0, 0, 0, 0⟩, fun _ => 1, fun _ => @u, fun _ _ => 0, fun _ _ => 1,
        0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
        fun _ => 1, fun _ => 1, fun _ => 1⟩""",
        """⟨fun _ => 1, fun _ _ => @x, 0, fun _ => 1, fun _ _ => true, fun _ _ => @x,
        fun _ _ => @x, fun _ => ⟨1, 0, 0, 0, 0, 0⟩⟩""",
        """exact ⟨Nat.zero_lt_one, zero_lt_one, ⟨zero_le_one, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    fun _ _ => zero_le_one⟩"""),
    "P0056": (
        "⟨1, 1, 1, @n⟩",
        """⟨fun _ _ => (0, 0), fun _ _ _ => (0, 0), fun _ _ => (1, 0), fun _ _ => (1, 0),
        fun _ _ => @d, fun _ _ _ => 0, fun _ => 1, 1, 1, 0, 0⟩""",
        """⟨fun _ _ => @x, fun _ _ _ _ => (0, 0), fun _ _ _ _ => (1, 0), fun _ => 0, 0,
        fun _ => 0, 0⟩""",
        """exact ⟨Nat.zero_lt_one, zero_lt_one, fun _ => zero_le_one, zero_add 1,
    zero_lt_one, le_rfl, le_rfl, zero_le_one, le_rfl⟩"""),
    "P0067": (
        "⟨@n, 1, 1⟩",
        """⟨fun _ => 1, 1, 0, fun _ => 1, fun _ _ => 0, 0, 1, 0, fun _ => 0,
        fun _ _ => some (@d), fun _ _ k => (k.val : ℝ)⟩""",
        "⟨∅, fun _ => 0, fun _ => 0⟩",
        """refine ⟨zero_lt_one, fun _ => ⟨Nat.zero_lt_one, by simp [dat]⟩, fun _ => zero_lt_one,
    ?_, le_rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => Nat.cast_nonneg _,
    fun _ _ => rfl, fun _ _ _ => Nat.cast_zero⟩
  intro i j h
  exact False.elim ((ne_of_lt h) (Subsingleton.elim (α := Fin 1) i j))"""),
}


def sample(pid, seed, defaults):
    if pid not in _CASES:
        return "", *defaults, ""
    p, d, x = seed
    values = {"@p": p, "@n": p + 1, "@d": f"({d})", "@u": abs(d), "@x": f"({x})",
              "@b": "true" if x % 2 else "false"}

    def expand(source):
        for key, value in values.items():
            source = source.replace(key, str(value))
        return source

    param, data, decision, proof = map(expand, _CASES[pid])
    helpers = f"""open scoped BigOperators
private abbrev dim : GParam := {param}
private def dat : GInput dim := {data}
private theorem inputOK : (WholeReference.model dim).accepts dat := by
  {proof}
"""
    return helpers, "exact dim", "exact dat", f"exact {decision}", "| exact inputOK "
