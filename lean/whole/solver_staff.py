"""Identify attained extrema in a three-level on-call staffing problem.

The box of bills has a worst corner: at each site a bill above the
scheduled hours only increases the overtime term, and one below the
hours only increases the idle term as it decreases. Admissible demand
lies in a finite integer box and the empty call assignment is feasible.
This justifies replacing each attained extremum by its order bound.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Algebra.Order.BigOperators.Group.Finset",
           "Mathlib.Data.Real.Archimedean", "Mathlib.Data.Fintype.Pi",
           "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Linarith")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all("private def " + t + " " in reference for t in
                    ("admissible", "validCall", "maximumValue", "minimumValue", "worstBill", "bestCall"))
            and all(t in compiled.get("feasible", "") for t in (".regular", ".onCall", ".priority", ".eligible"))
            and all(t in compiled.get("value", "") for t in
                    ("sSup", "sInf", ".calledFee", ".idleCallFee", ".deviation", ".lowOffset", ".highOffset")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private bit admissible low high validCall callCost billCost maximumValue minimumValue worstBill bestCall from WholeReference
namespace NestedRecourse
variable {p : GParam} (d : GInput p) (x : GPlan p)
private theorem upper {A : Set ℝ} (ha : ∃ v ∈ A, ∀ z ∈ A, z ≤ v) :
    maximumValue A = sSup A := by
  have h : IsGreatest A (maximumValue A) :=
    Classical.epsilon_spec (p:=fun v : ℝ => v ∈ A ∧ ∀ z ∈ A, z ≤ v) ha
  exact h.csSup_eq.symm
private theorem lower {A : Set ℝ} (ha : ∃ v ∈ A, ∀ z ∈ A, v ≤ z) :
    minimumValue A = sInf A := by
  have h : IsLeast A (minimumValue A) :=
    Classical.epsilon_spec (p:=fun v : ℝ => v ∈ A ∧ ∀ z ∈ A, v ≤ z) ha
  exact h.csInf_eq.symm
private def penalty (a b w v : ℝ) := a * max (v-w) 0 + b * max (w-v) 0
private theorem endpoints {a b w l v u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : l ≤ v) (hi : v ≤ u) :
    penalty a b w v ≤ max (penalty a b w l) (penalty a b w u) := by
  unfold penalty
  rcases le_total w v with h|h
  · apply le_trans _ (le_max_right _ _)
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans hi))]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right hi w)) ha) _
  · apply le_trans _ (le_max_left _ _)
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (lo.trans h))]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_left lo w)) hb) _
private theorem bill (hd : (gold p).accepts d) (q : Call p) (n : Demand p) (hn : admissible d n) :
    worstBill d x q n =
      sSup {v : ℝ | ∃ b : Bill p, (∀ s, low d n s ≤ b s ∧ b s ≤ high d n s) ∧ v = billCost d x q b} := by
  obtain ⟨_,_,_,_,ha,hb,_,_,_,_,h⟩ := hd
  let hrs := fun s => ∑ i, (d.regularHours * bit (x.regular i s) + d.callHours * bit (q i s))
  let c := fun s => penalty d.overtime d.idleTime (hrs s)
  let b : Bill p := fun s => if c s (low d n s) ≤ c s (high d n s) then high d n s else low d n s
  apply upper
  refine ⟨billCost d x q b,⟨b,?_,rfl⟩,?_⟩
  · intro s
    have hs := (h n hn s).2
    dsimp only [b]
    split <;> simp [hs]
  · rintro _ ⟨u,hu,rfl⟩
    apply Finset.sum_le_sum
    intro s _
    change c s (u s) ≤ c s (b s)
    apply le_trans (endpoints (w:=hrs s) ha hb (hu s).1 (hu s).2)
    dsimp only [b]
    split
    · next e => exact (max_eq_right e).le
    · next e => exact (max_eq_left (le_of_not_ge e)).le

private theorem finiteDemand (hd : (gold p).accepts d) :
    Set.Finite {n : Demand p | admissible d n} := by
  let cap := fun s => Classical.choose (exists_nat_gt (d.forecast s + d.deviation s))
  let decode := fun f : (s : S p) → Fin (cap s) => fun s => (f s).val
  apply (Set.finite_range decode).subset
  rintro n ⟨f,h,_⟩
  have hn (s : S p) : n s < cap s := by
    have lim : d.forecast s + d.deviation s < (cap s:ℝ) :=
      Classical.choose_spec (exists_nat_gt _)
    have hs := (hd.2.2.2.2.2.2.1 s).2
    rw [← Nat.cast_lt (α:=ℝ),(h s).1]
    exact lt_of_le_of_lt (add_le_add_left (mul_le_of_le_one_left hs (abs_le.mp (h s).2).2) _) lim
  exact ⟨fun s => ⟨n s,hn s⟩,rfl⟩

private theorem call (n : Demand p) :
    bestCall d x n = sInf {v : ℝ | ∃ q : Call p, validCall d x q ∧
      v = callCost d x q + worstBill d x q n} := by
  have zero : validCall d x (fun _ _ => false) := by
    refine ⟨fun i s => ?_,fun i j s => ?_,fun i => ?_⟩
    · cases x.onCall i <;> norm_num [bit]
    · cases d.priority i j <;> norm_num [bit]
    · norm_num [bit]
  let Q : Finset (Call p) := Finset.univ.filter (validCall d x)
  obtain ⟨q,hq,h⟩ := Finset.exists_min_image Q
    (fun u => callCost d x u + worstBill d x u n)
    ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero⟩⟩
  apply lower
  refine ⟨_,⟨q,(Finset.mem_filter.mp hq).2,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)

private theorem demand (hd : (gold p).accepts d) :
    (gold p).value d x = sSup {v : ℝ | ∃ n : Demand p, admissible d n ∧ v = bestCall d x n} := by
  obtain ⟨n,hn⟩ := hd.2.2.2.2.2.2.2.2.2.1
  let f := finiteDemand d hd
  obtain ⟨m,hm,h⟩ := Finset.exists_max_image f.toFinset (bestCall d x)
    ⟨n,f.mem_toFinset.mpr hn⟩
  apply upper
  refine ⟨_,⟨m,f.mem_toFinset.mp hm,rfl⟩,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact h r (f.mem_toFinset.mpr hr)

private theorem bitBound (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> norm_num [bit]
private theorem activation (a b : Bool) (v : ℝ) (hv : 0 ≤ v) :
    bit b ≤ bit a * v ↔ bit b ≤ bit a ∧ bit b ≤ v := by
  cases a <;> cases b <;> norm_num [bit,hv]
private theorem splitCall (q : Call p) :
    validCall d x q ↔
      (∀ i, (∑ s, bit (q i s)) ≤ bit (x.onCall i)) ∧
      (∀ i j s, bit (q j s) ≤ bit (q i s) + (1 - bit (d.priority i j))) := by
  constructor
  · rintro ⟨hq,hp,hl⟩
    refine ⟨?_,fun i j s => by rw [← add_sub_assoc]; exact hp i j s⟩
    intro i
    cases e : x.onCall i
    · have off (s : S p) : bit (q i s) = 0 := by
        have h := hq i s
        rw [e] at h
        exact le_antisymm h (bitBound _).1
      simp only [off,Finset.sum_const_zero]
      exact le_rfl
    · exact hl i
  · rintro ⟨h,hp⟩
    exact ⟨fun i s => le_trans (Finset.single_le_sum (f:=fun j => bit (q i j))
        (fun _ _ => (bitBound _).1) (Finset.mem_univ s)) (h i),
      fun i j s => by rw [add_sub_assoc]; exact hp i j s,
      fun i => (h i).trans (bitBound _).2⟩
end NestedRecourse
open NestedRecourse

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2600000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x)
        (cost : ∀ d (x : GPlan p), (gold p).accepts d → (gold p).value d x = (submitted p).value d x) =>
        ?_) ?rows ?cost
    case rows =>
      intro d x
      have e (i : I p) := activation (d.available i) (x.onCall i) (∑ s, bit (d.eligible i s))
        (Finset.sum_nonneg fun _ _ => (bitBound _).1)
      dsimp only [gold,WholeReference.model,submitted]
      simp only [← Finset.mul_sum,e,forall_and]
      simp only [bit,add_sub_assoc,one_mul]
      exact ⟨fun h => ⟨h.1,h.2.1.1,h.2.1.2,fun i => by rw [add_comm]; exact h.2.2.2 i,h.2.2.1⟩,
        fun h => ⟨h.1,⟨h.2.1,h.2.2.1⟩,h.2.2.2.2,fun i => by rw [add_comm]; exact h.2.2.2.1 i⟩⟩
    case cost =>
      intro d x hd
      rw [demand d x hd]
      dsimp only [submitted]
      apply congrArg sSup
      ext v
      simp only [Set.mem_setOf_eq]
      apply exists_congr
      intro n
      have eq : admissible d n ↔ ∃ f : S p → ℝ, (∀ s, (n s:ℝ) =
        d.forecast s + d.deviation s * f s ∧ |f s| ≤ 1) ∧ (∑ s, |f s|) ≤ d.budget := by
        simp only [admissible,mul_comm]
      rw [← eq]
      apply and_congr_right
      intro hn
      rw [call]
      simp only [bill d x hd _ n hn,splitCall,bit,callCost,billCost,low,high,
        Finset.sum_add_distrib,← Finset.mul_sum,one_mul]
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x h => ⟨x,(rows d x).mp h,rfl,(cost d x hd).symm⟩
    · exact fun d hd x h => ⟨x,(rows d x).mpr h,rfl,cost d x hd⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
