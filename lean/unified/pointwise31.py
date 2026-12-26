"""Counterexamples on specified parts of the public decision.

These are pointwise findings. They do not assert separation of optimal values
or rule out quotienting the policies by a different observation convention.
"""

SPECS = {
    "P0470": ("R14result", "terminal-wait", "WholeReference LastStop",
        """(model q).accepts d ∧
    (∃ r, (model q).feasible d r ∧ ((model q).observe d r).waiting 0 0 terminal ≠ 0) ∧
    (∀ y, (submitted q).feasible d y → ((submitted q).observe d y).waiting 0 0 terminal = 0)""",
        """refine ⟨accepted, ⟨x,feasible,?_⟩, ?_⟩
  · change a.waiting 0 0 terminal ≠ 0
    simp [a]
  · intro y hy
    have e := ((hy.1 (0 : Pair q) terminal).2.2 0).1
    simpa [terminal] using e"""),
    "P0486": ("R14result", "negative-time-measurability", "WholeReference StoppedPrices",
        """∃ (p : GParam) (d : GInput p), (model p).accepts d ∧
    (∃ x, (submitted p).feasible d x ∧
      ¬ Measurable (fun z : ℝ × (Fin 0 → Sale) => ((submitted p).observe d x) z.1 (List.ofFn z.2))) ∧
    (∀ y, (model p).feasible d y →
      Measurable (fun z : ℝ × (Fin 0 → Sale) => ((model p).observe d y) z.1 (List.ofFn z.2)))""",
        """obtain ⟨s,ns⟩ := notBorel
  let d := Construct.instanceData Construct.μ
  refine ⟨_,d,Construct.nonemptyDomain,⟨soldOut d s, feasible d Construct.nonemptyDomain s,?_⟩,
    fun _ h => h.2.1 0⟩
  intro h
  have f : Measurable (fun t : NNReal => (-(t:ℝ)-1,fun _ : Fin 0 => ((0:ℝ),(0:ℝ)))) :=
    (measurable_coe_nnreal_real.neg.sub measurable_const).prod_mk measurable_const
  have g : Measurable (fun t : NNReal => quote d s (-(t:ℝ)-1) (List.ofFn (fun _ : Fin 0 => ((0:ℝ),(0:ℝ))))) :=
    h.comp f
  have e : (fun t : NNReal => quote d s (-(t:ℝ)-1) (List.ofFn (fun _ : Fin 0 => ((0:ℝ),(0:ℝ))))) ⁻¹' {1} = s := by
    ext t
    have u : ¬ 0 ≤ -(t:ℝ)-1 := by linarith [t.coe_nonneg]
    have a : -(-(t:ℝ)-1)-1 = t := by ring
    simp only [Set.mem_preimage,Set.mem_singleton_iff,quote,if_neg u,a,Real.toNNReal_coe]
    by_cases z : t ∈ s <;> simp [z]
  exact ns (e ▸ g (measurableSet_singleton 1))"""),
    "P0489": ("R14result", "order-on-null-path", "WholeReference WaterGap",
        """(model ()).accepts d ∧
    (∃ r, (model ()).feasible d r ∧ d.capacity < (act ((model ()).observe d r) (fun _ => 2) 1).2) ∧
    (∀ y, (submitted ()).feasible d y →
      (act ((submitted ()).observe d y) (fun _ => 2) 1).2 ≤ d.capacity)""",
        """refine ⟨accepted, ⟨x,feasible,?_⟩,?_⟩
  · change d.capacity < (act x _ _).2
    norm_num [act,x,d]
  · intro y hy
    have bound := (hy.2.2.2.2.1 (fun _ => 2) (fun _ => by norm_num) 1).2.1
    apply le_trans bound
    apply sub_le_self
    split
    · exact le_rfl
    · exact le_max_right _ _"""),
}
