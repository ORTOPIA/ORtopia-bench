theorem sizesDetermined (p : Parameter) (d : Input p) (n dx dy : ℝ) :
    nativeInputs p d n dx dy ↔ (n = p.samples ∧ dx = p.observationDim ∧ dy = p.allocationDim) ∧
      (0 < p.samples ∧ 0 < p.observationDim ∧ 0 < p.allocationDim) := by
  unfold nativeInputs
  constructor
  · intro h
    have hn : (p.samples : ℝ) = n := by tauto
    have hx : (p.observationDim : ℝ) = dx := by tauto
    have hy : (p.allocationDim : ℝ) = dy := by tauto
    subst n; subst dx; subst dy
    simp at h ⊢
    tauto
  · rintro ⟨⟨rfl,rfl,rfl⟩,h⟩
    simp [h]

private def paperRoot (v : ℝ) : ℝ :=
  if h : ∃ r : ℝ, 0 ≤ r ∧ r*r=v then Classical.choose h else 0

theorem paperRootEq {v : ℝ} (hv : 0 ≤ v) : paperRoot v = Real.sqrt v := by
  have hex : ∃ r : ℝ, 0 ≤ r ∧ r*r=v :=
    ⟨Real.sqrt v, Real.sqrt_nonneg v, by simpa [pow_two] using Real.sq_sqrt hv⟩
  simp only [paperRoot, dif_pos hex]
  obtain ⟨ha,hb⟩ := Classical.choose_spec hex
  have hc := Real.sqrt_nonneg v
  have ht := Real.sq_sqrt hv
  nlinarith [mul_self_inj_of_nonneg ha hc]

theorem totalSum (n : Nat) (f : Fin n → ℝ) : Audit74.total n f = ∑ i, f i := by
  induction n with
  | zero => simp [Audit74.total]
  | succ n ih => rw [Audit74.total,ih,Fin.sum_univ_castSucc]

private theorem squareCone (a b : ℝ) (ha : 0 ≤ a) :
    paperRoot a ≤ b ↔ 0 ≤ b ∧ a ≤ b*b := by
  rw [paperRootEq ha]
  have hs := Real.sqrt_nonneg a
  have he := Real.sq_sqrt ha
  constructor
  · intro h
    exact ⟨le_trans hs h,by nlinarith [mul_self_le_mul_self hs h]⟩
  · rintro ⟨h,hh⟩
    by_contra! bad
    nlinarith [mul_self_lt_mul_self h bad]

private theorem sumSquares {n : Nat} (a : Fin n → ℝ) : 0 ≤ ∑ i, a i*a i :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))

theorem bothFeasible (p : Parameter) (d : Input p) (x : Audit74.Choice ℝ p.samples p.allocationDim) :
    (model p).feasible d x ↔ (candidate p).feasible d x := by
  change Audit74.reference paperRoot d x ↔ nativeFeasible p d p.samples p.observationDim p.allocationDim x
  have norm (v : ℝ) (h : 0 ≤ v) : paperRoot v * paperRoot v = v := by
    rw [paperRootEq h]; simpa [pow_two] using Real.sq_sqrt h
  have alloc (a : Fin p.allocationDim → ℝ) (v : ℝ) : 0 ≤ (∑ i, a i * a i) + v*v :=
    add_nonneg (sumSquares a) (mul_self_nonneg v)
  have sample (u v : ℝ) : 0 ≤ u*u+v*v := add_nonneg (mul_self_nonneg u) (mul_self_nonneg v)
  have rearr (a b c d : ℝ) : a+b+c+d=a+b+(c+d) := by ring
  simp only [Audit74.reference,Audit74.dist2,Audit74.sq,totalSum,nativeFeasible,
    norm _ (sumSquares _),squareCone _ _ (alloc _ _),squareCone _ _ (sample _ _),
    ge_iff_le, forall_and, add_assoc, div_one, one_div]
  have vec (a : Fin p.allocationDim → ℝ) :
      (∃ v : {t // d.allowed t}, ∀ j, a j = v.val j) ↔ d.allowed a := by
    constructor
    · rintro ⟨v,h⟩; have he : a = v.val := funext h; rw [he]; exact v.property
    · intro h; exact ⟨⟨a,h⟩,fun _ => rfl⟩
  have ret (b : ℝ) : (∃ v : {t // d.rangeB t}, b=v.val) ↔ d.rangeB b :=
    ⟨by rintro ⟨v,rfl⟩; exact v.property,fun h => ⟨⟨b,h⟩,rfl⟩⟩
  simp only [vec,ret]
  constructor <;> intro h <;> (casesm* _ ∧ _) <;> (repeat' apply And.intro) <;>
    first | assumption | (intro i; positivity) | (intro i; solve_by_elim [add_nonneg])

theorem wholeVerdict (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x => x) (fun _ x => x) rfl
  · intro d; change _ ↔ nativeInputs p d _ _ _; rw [sizesDetermined]; simp [model]
  · intro d _ x hx
    refine ⟨(bothFeasible p d x).mp hx, rfl, ?_⟩
    simp [candidate,nativeObjective,model,Audit74.referenceCost,totalSum,div_eq_mul_inv,mul_comm]
  · intro d _ x hx
    refine ⟨(bothFeasible p d x).mpr hx, rfl, ?_⟩
    simp [candidate,nativeObjective,model,Audit74.referenceCost,totalSum,div_eq_mul_inv,mul_comm]
