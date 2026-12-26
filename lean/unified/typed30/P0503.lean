-- Terminal probability under all admissible jitter magnitudes. The archived
-- deadline theorem is recompiled above against the same Mathlib instance.
theorem terminal (e M : ℕ) (x : ℝ) (h : 0 ≤ x) (hx : x ≤ 1/4) :
    (if (e:ℝ) + x ≤ (M:ℝ) + 1/2 then (1:ℝ) else 0) =
    (if e ≤ M then (1:ℝ) else 0) := by
  simp only [deadline e M x h hx]

-- The Bellman row can replace a max by two upper bounds only if the
-- chosen action is still required to achieve the recorded probability.
theorem bellman (v a b : ℝ) (q : Prop) [Decidable q] :
    ((a ≤ v ∧ b ≤ v) ∧ v = (if q then b else a)) ↔
    (v = max a b ∧ v = (if q then b else a)) := by
  constructor
  · rintro ⟨⟨ha,hb⟩,hv⟩
    refine ⟨le_antisymm ?_ (max_le ha hb),hv⟩
    rw [hv]
    split <;> first | exact le_max_left _ _ | exact le_max_right _ _
  · rintro ⟨rfl,h⟩
    exact ⟨⟨le_max_left _ _,le_max_right _ _⟩,h⟩

-- A legal one-layer network. Both lines spend at least two minutes, so
-- all starting values are zero. The terminal probability at time one
-- must still equal one. We keep all four ride classes on both lines.
def station : Parameter := ⟨Unit⟩
def network : Input station := ⟨1,1,(),fun _ _ _ => (),fun _ _ _ _ => 8⟩
def policy : Plan station :=
  ⟨fun k _ e => if k = 1 ∧ e ≤ 1 then 1 else 0, fun _ _ _ => False⟩

theorem accepted : (model station).accepts network := by
  norm_num [model,network]

theorem feasible : (model station).feasible network policy := by
  constructor
  · intro j e
    simp [network,policy]
  · intro k hk j e
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst k
    have h2 : ¬ e+2 ≤ 1 := by omega
    have h3 : ¬ e+3 ≤ 1 := by omega
    have h4 : ¬ e+4 ≤ 1 := by omega
    have h5 : ¬ e+5 ≤ 1 := by omega
    have h6 : ¬ e+6 ≤ 1 := by omega
    have h7 : ¬ e+7 ≤ 1 := by omega
    have h9 : ¬ e+9 ≤ 1 := by omega
    have h10 : ¬ e+10 ≤ 1 := by omega
    norm_num [network,policy,h2,h3,h4,h5,h6,h7,h9,h10]

def checked : Pilot.Finding (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
  first
  | ortopia_try 1050000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ x hx
      refine ⟨x,?_,rfl,rfl⟩
      simp (disch := norm_num) only [model,submitted,terminal,bellman,true_and,and_true] at hx ⊢
      exact hx
    · intro d _ x hx
      refine ⟨x,?_,rfl,rfl⟩
      simp (disch := norm_num) only [model,submitted,terminal,bellman,true_and,and_true] at hx ⊢
      exact hx
  | ortopia_try 420000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a:=model station) (b:=submitted station)
      network policy accepted feasible ?_ (h station)
    rintro ⟨z,hz,he,_⟩
    change z = policy at he
    subst z
    have hh := hz.1 () 1
    norm_num [network,policy] at hh
  | exact .unknown
end Typed30
end
#reduce Typed30.checked.status
