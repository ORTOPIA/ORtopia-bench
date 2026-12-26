namespace Moments
variable {p : GParam}
abbrev V (p : GParam) := Fin p.nAsset → ℝ
abbrev Law (p : GParam) := (V p → Prop) → ℝ

/-- Here m1 and mj are expected truncated norms at level n, using a
product norm bounded by the sum of the two component norms.
These are properties of the primitive operators on arbitrary laws,
not of a particular transport constraint or submitted policy. -/
structure Laws (d : GInput p) where
  m1 : Law p → Nat → ℝ
  mj : p.Coupling → Nat → ℝ
  normal : ∀ a b μ, d.gaussian a b μ → d.finiteFirst μ
  bounded : ∀ μ, d.finiteFirst μ → ∃ C : ℝ, ∀ n, m1 μ n ≤ C
  marginal : ∀ μ ν : Law p, (∀ e, d.borel e → μ e = ν e) → ∀ n, m1 μ n = m1 ν n
  product : ∀ π, d.jointProbability π → ∀ n,
    mj π n ≤ m1 (fun e => d.jointMass π (fun a _ => e a)) n +
      m1 (fun e => d.jointMass π (fun _ b => e b)) n
  recover : ∀ π, d.jointProbability π → (∃ C : ℝ, ∀ n, mj π n ≤ C) → d.finiteJointFirst π

theorem finite {d : GInput p} (L : Laws d) (π : p.Coupling) (hp : d.jointProbability π)
    (μ ν : Law p) (hμ : d.finiteFirst μ) (hν : d.finiteFirst ν)
    (h : ∀ e, d.borel e → d.jointMass π (fun a _ => e a) = μ e ∧
      d.jointMass π (fun _ b => e b) = ν e) : d.finiteJointFirst π := by
  obtain ⟨A,hA⟩ := L.bounded μ hμ
  obtain ⟨B,hB⟩ := L.bounded ν hν
  refine L.recover π hp ⟨A+B,?_⟩
  intro n
  refine (L.product π hp n).trans ?_
  have a := L.marginal (fun e => d.jointMass π (fun x _ => e x)) μ (fun e he => (h e he).1) n
  have b := L.marginal (fun e => d.jointMass π (fun _ y => e y)) ν (fun e he => (h e he).2) n
  rw [a,b]
  exact add_le_add (hA n) (hB n)
end Moments

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Nonempty (Moments.Laws d)} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro d _ x ⟨⟨pr,m⟩,π,hp,_,marg,cost⟩
    exact ⟨x,⟨pr,m,π,hp,marg,cost⟩,rfl,rfl⟩
  · rintro d ⟨hd,⟨L⟩⟩ x ⟨pr,m,π,hp,marg,cost⟩
    have nom := L.normal d.mean d.covariance d.nominal hd.2.2.2.2
    have fin := Moments.finite L π hp x.mass d.nominal m nom marg
    exact ⟨x,⟨⟨pr,m⟩,π,hp,fin,marg,cost⟩,rfl,rfl⟩
end
#print axioms effective
