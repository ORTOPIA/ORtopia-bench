namespace Moments
variable {p : GParam}
abbrev V (p : GParam) := Fin p.nAsset → ℝ
abbrev Law (p : GParam) := (V p → Prop) → ℝ

abbrev Test (p : GParam) := V p → V p → ℝ
def trunc1 (d : GInput p) (n : Nat) (x : V p) := min (d.groundNorm x) (n : ℝ)
def trunc2 (d : GInput p) (n : Nat) (x y : V p) :=
  min (d.groundNorm x + d.groundNorm y) (n : ℝ)

/-- Only bounded tests from the norm cutoffs are used. No expectation
    law is required for arbitrary unbounded or nonmeasurable functions. -/
inductive BoundedTest (d : GInput p) : Test p → Prop
  | left (n : Nat) : BoundedTest d (fun x _ => trunc1 d n x)
  | right (n : Nat) : BoundedTest d (fun _ y => trunc1 d n y)
  | joint (n : Nat) : BoundedTest d (trunc2 d n)
  | add {f g : Test p} : BoundedTest d f → BoundedTest d g →
      BoundedTest d (fun x y => f x y + g x y)

structure Laws (d : GInput p) where
  marginalIntegral : Law p → Nat → ℝ
  nonneg : d.isNorm d.groundNorm → ∀ x, 0 ≤ d.groundNorm x
  normal : d.gaussian d.mean d.covariance d.nominal → d.finiteFirst d.nominal
  bounded : ∀ μ, d.finiteFirst μ → ∃ C : ℝ, ∀ n, marginalIntegral μ n ≤ C
  left : ∀ π μ, d.jointProbability π →
    (∀ e, d.borel e → d.jointMass π (fun x _ => e x) = μ e) →
    ∀ n, d.jointIntegral π (fun x _ => trunc1 d n x) = marginalIntegral μ n
  right : ∀ π μ, d.jointProbability π →
    (∀ e, d.borel e → d.jointMass π (fun _ y => e y) = μ e) →
    ∀ n, d.jointIntegral π (fun _ y => trunc1 d n y) = marginalIntegral μ n
  mono : ∀ π, d.jointProbability π → ∀ f g, BoundedTest d f → BoundedTest d g →
    (∀ x y, f x y ≤ g x y) → d.jointIntegral π f ≤ d.jointIntegral π g
  add : ∀ π, d.jointProbability π → ∀ f g, BoundedTest d f → BoundedTest d g →
    d.jointIntegral π (fun x y => f x y + g x y) = d.jointIntegral π f + d.jointIntegral π g
  recover : ∀ π, d.jointProbability π →
    (∃ C : ℝ, ∀ n, d.jointIntegral π (trunc2 d n) ≤ C) → d.finiteJointFirst π

theorem subadditive {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min (a+b) c ≤ min a c + min b c := by
  rcases le_total a c with h|h
  · rw [min_eq_left h]
    rcases le_total b c with k|k
    · rw [min_eq_left k]
      exact min_le_left _ _
    · rw [min_eq_right k]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left ha)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hb hc))

theorem finite {d : GInput p} (L : Laws d) (hn : d.isNorm d.groundNorm)
    (π : p.Coupling) (hp : d.jointProbability π)
    (μ ν : Law p) (hμ : d.finiteFirst μ) (hν : d.finiteFirst ν)
    (h : ∀ e, d.borel e → d.jointMass π (fun a _ => e a) = μ e ∧
      d.jointMass π (fun _ b => e b) = ν e) : d.finiteJointFirst π := by
  obtain ⟨A,hA⟩ := L.bounded μ hμ
  obtain ⟨B,hB⟩ := L.bounded ν hν
  refine L.recover π hp ⟨A+B,?_⟩
  intro n
  have lhs := BoundedTest.left (d:=d) n
  have rhs := BoundedTest.right (d:=d) n
  refine (L.mono π hp _ _ (.joint n) (.add lhs rhs) ?_).trans ?_
  · intro x y
    exact subadditive (L.nonneg hn x) (L.nonneg hn y) (Nat.cast_nonneg n)
  · rw [L.add π hp _ _ lhs rhs, L.left π μ hp (fun e he => (h e he).1),
        L.right π ν hp (fun e he => (h e he).2)]
    exact add_le_add (hA n) (hB n)
end Moments

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Nonempty (Moments.Laws d)} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro d _ x ⟨⟨pr,m⟩,π,hp,_,marg,cost⟩
    exact ⟨x,⟨pr,m,π,hp,marg,cost⟩,rfl,rfl⟩
  · rintro d ⟨hd,⟨L⟩⟩ x ⟨pr,m,π,hp,marg,cost⟩
    have nom := L.normal hd.2.2.2.2
    have fin := Moments.finite L hd.1.2.2.2.2 π hp x.mass d.nominal m nom marg
    exact ⟨x,⟨⟨pr,m⟩,π,hp,fin,marg,cost⟩,rfl,rfl⟩
end
#print axioms effective
