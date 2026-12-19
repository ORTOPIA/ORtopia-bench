theorem independentDomain (p : Parameter) (m : Fin p.groups → Fin p.people → Bool)
    (k : ℝ) (n : Fin p.groups → ℝ) :
    nativeLooseInputs p m k n ↔
      k = p.groups ∧ (∀ g, n g = ∑ i, if m g i = true then (1:ℝ) else 0) ∧
      (∀ g, (∃ j, g ≠ j) → 0 < n g) := by
  simp only [nativeLooseInputs, ge_iff_le] <;> tauto


theorem rosterSum {n k : Nat} (e : Fin k → Fin n) (he : Function.Injective e)
    (f : Fin n → ℝ) :
    (∑ i, if ∃ u, e u = i then f i else 0) = ∑ u, f (e u) := by
  classical
  rw [← Finset.sum_filter]
  have members : Finset.univ.filter (fun i => ∃ u, e u = i) = Finset.univ.image e := by
    ext i
    simp
  rw [members, Finset.sum_image]
  exact fun a _ b _ h => he h

-- Every membership column can also be enumerated without repetitions.
theorem rosterExists {n : Nat} (member : Fin n → Bool) :
    ∃ k : Nat, ∃ e : Fin k ↪ Fin n, ∀ i, member i = true ↔ ∃ u, e u = i := by
  classical
  let S := {i : Fin n // member i = true}
  let h := (Fintype.equivFin S).symm
  let e : Fin (Fintype.card S) ↪ Fin n := h.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨_, e, ?_⟩
  intro i
  constructor
  · intro hi
    exact ⟨h.symm ⟨i,hi⟩, congrArg Subtype.val (h.apply_symm_apply _)⟩
  · rintro ⟨u,rfl⟩
    exact (h u).property

theorem personSum (n : Nat) (f : Fin n → ℝ) : Audit.total n f = ∑ i, f i := by
  induction n with
  | zero => simp [Audit.total]
  | succ n ih => rw [Audit.total, ih, Fin.sum_univ_castSucc]

theorem personCard (n : Nat) : (P0045.scalar n : ℝ) = (n : ℝ) := by
  induction n with
  | zero => simp [P0045.scalar]
  | succ n ih => simp [P0045.scalar,ih]

theorem groupSum (p : Parameter) (d : Input p) (g : Fin p.groups) (f : Fin p.people → ℝ) :
   (∑ i, if ∃ u, d.member g u = i then f i else 0) = ∑ u, f (d.member g u) :=
  rosterSum _ (fun _ _ he => d.noRepeat g _ _ he) _

theorem countMembers (p : Parameter) (d : Input p) (g : Fin p.groups) :
   (∑ i, if ∃ u, d.member g u = i then (1:ℝ) else 0) = (d.size g : ℝ) := by
  simpa using groupSum p d g (fun _ => (1:ℝ))

theorem countsDetermined (p : Parameter) (d : Input p) (k : ℝ) (n : Fin p.groups → ℝ) :
    nativeInputs p d k n ↔ k = p.groups ∧ n = (fun g => (d.size g : ℝ)) := by
  have poss (g h : Fin p.groups) (hg : g ≠ h) : (0 : ℝ) < d.size g := by
    exact_mod_cast d.posCompared g h hg
  simp only [nativeInputs, decide_eq_true_eq, countMembers]
  constructor
  · intro h
    exact ⟨by tauto, funext (by tauto)⟩
  · rintro ⟨rfl,rfl⟩
    have nonemptyCompared : ∀ g : Fin p.groups, (∃ j, g ≠ j) → (0:ℝ) < d.size g := by
      intro g h; obtain ⟨j,hj⟩ := h; exact poss g j hj
    (repeat' apply And.intro) <;> first | exact nonemptyCompared | rfl | (intro; rfl)

theorem wholeVerdict (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  have dom (d : Input p) : (model p).accepts d ↔ (candidate p).accepts d := by
    change True ↔ nativeInputs p d _ _
    rw [countsDetermined]
    simp
  have feas (d : Input p) (x : Plan p) : (model p).feasible d x ↔ (candidate p).feasible d x := by
    have recip (a b : ℝ) : (1/b)*a=a/b := by simp [div_eq_mul_inv,mul_comm]
    simp only [model,candidate,nativeFeasible,P0045.Reference,P0045.contact,P0045.effect,P0045.resource,
      personSum,personCard,decide_eq_true_eq,groupSum,recip,forall_and]
    tauto
  have val (d : Input p) (x : Plan p) : (model p).value d x = (candidate p).value d x := by
    simp [model,candidate,nativeObjective,P0045.value,personSum]
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x => x) (fun _ x => x) rfl dom
  · intro d _ x hx; exact ⟨(feas d x).mp hx,rfl,(val d x).symm⟩
  · intro d _ x hx; exact ⟨(feas d x).mpr hx,rfl,val d x⟩
