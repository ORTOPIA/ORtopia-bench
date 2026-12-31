import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace ReliefEndpoints
open CompleteReliefEpigraph PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {p : Parameter} {d : Input p}
-- Statement paragraph 21 / manuscript §3.5: every possible capacity is
-- nonnegative, even if several disaster levels occur at one endpoint.
def capacityLaw (d : Input p) := ∀ e, 0 ≤ d.nominal e +
  ∑ l, min ((d.available e l).lower-d.nominal e) 0
theorem capacity (h : capacityLaw d) (e : E p) (hit : L p → Bool)
    (k : L p → ℝ) (lo : ∀ l, (d.available e l).lower ≤ k l) :
    0 ≤ (∑ l, bit (hit l)*k l) + d.nominal e * (1-∑ l, bit (hit l)) := by
  have m : (∑ l, min ((d.available e l).lower-d.nominal e) 0) ≤
      ∑ l, (bit (hit l)*k l-d.nominal e*bit (hit l)) := by
    refine Finset.sum_le_sum (fun l _ => ?_)
    cases hit l
    · simp [bit]
    · simp only [bit,if_true,one_mul,mul_one]
      exact (min_le_left _ _).trans (sub_le_sub_right (lo l) _)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at m
  linarith [h e]
-- §8.2 all AND rows. §8.3 all nine binary-continuous product families.
def activation (x y : Bool) (a : ℝ) :=
  0 ≤ a ∧ a ≤ 1 ∧ a ≤ bit x ∧ a ≤ bit y ∧ bit x + bit y - 1 ≤ a
theorem active (x y : Bool) (a : ℝ) :
    activation x y a ↔ a = bit (x && y) := by
  cases x <;> cases y <;> norm_num [activation,bit] <;> constructor
  all_goals intro h
  all_goals repeat' first | constructor | linarith
theorem envelope (b : Bool) (v z lo hi : ℝ) (a : lo ≤ 0) (c : 0 ≤ hi) :
    (productRows b v z lo hi ∧ lo ≤ z ∧ z ≤ hi) ↔ lo ≤ v ∧ v ≤ hi ∧ z = bit b*v := by
  rw [exactBinaryProduct]
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    rw [h.2.2]
    cases b <;> simp [bit,h.1,h.2.1,a,c]
theorem gate (x y : Bool) (v a z lo hi : ℝ) (hl : lo ≤ 0) (hh : 0 ≤ hi) :
    (activation x y a ∧ productRows (x && y) v z lo hi ∧ lo ≤ z ∧ z ≤ hi) ↔
    a = bit (x && y) ∧ lo ≤ v ∧ v ≤ hi ∧ z = bit y * (bit x * v) := by
  rw [active,envelope _ _ _ _ _ hl hh]
  cases x <;> cases y <;> simp [bit]
-- §6.4 imposes the lower bounds even if the level set is empty.
def allowed (d : Input p) (v : Scenario p) :=
  (∀ t e, v.balance t (d.target e) - v.balance t (d.source e) +
    d.volume t * v.origin e + d.volume t * v.destination e ≤ d.transport t e) ∧
  (∀ t i, -d.holding t ≤ v.balance t i ∧ v.balance t i ≤ d.shortage t ∧
    min 0 (d.procurement t - d.shortage t) ≤ v.procurement t i ∧ v.procurement t i ≤ 0 ∧
    v.balance t i + v.procurement t i ≤ d.procurement t) ∧
  (∀ e, d.lowerOrigin e ≤ v.origin e ∧ v.origin e ≤ 0 ∧
    d.lowerDest e ≤ v.destination e ∧ v.destination e ≤ 0)
theorem includeDual (v : Scenario p) (h : allowed d v) : dualOK d v := by
  refine ⟨fun t e => ?_,fun t i => ?_,fun e => ?_⟩
  · linarith [h.1 t e]
  · obtain ⟨a,b,c,f,g⟩ := h.2.1 t i
    exact ⟨a,b,g,f,fun _ => c⟩
  · obtain ⟨a,b,c,f⟩ := h.2.2 e
    exact ⟨b,f,fun _ => ⟨a,c⟩⟩
theorem positiveLevels (levels : 0 < p.levels) (v : Scenario p) (h : dualOK d v) :
    allowed d v := by
  refine ⟨fun t e => ?_,fun t i => ?_,fun e => ?_⟩
  · linarith [h.1 t e]
  · obtain ⟨a,b,c,f,g⟩ := h.2.1 t i
    exact ⟨a,b,g levels,f,c⟩
  · obtain ⟨a,b,c⟩ := h.2.2 e
    exact ⟨(c levels).1,a,(c levels).2,b⟩
def width (r : Support) := r.upper-r.lower
def term (r : Support) (b : Bool) (w l : ℝ) :=
  r.lower*(w-l) + width r*(bit b*w-l*bit b)
theorem collapse (r : Support) (b : Bool) (w l : ℝ) :
    term r b w l = endpoint r b * (w-l) := by
  cases b <;> simp [term,width,bit,endpoint]
  ring
def usage (a : Plan p) (v : Scenario p) (i : I p) (l : L p) :=
  ∑ t, a.stock t i * (bit (v.hit i l)*v.balance t i)
-- §8.4 T1–T8, with the exact gate substitutions above. Coefficients in
-- T3/T4 and T6 factor the shared selector across all corresponding products.
def printed (d : Input p) (a : Plan p) (v : Scenario p) :=
  (∑ t, ∑ i, ∑ l, term (d.demand t i l) (v.demandUpper t i l)
    (bit (v.hit i l)*v.balance t i) (a.demandRate t i l)) +
  (∑ t, ∑ i, a.stock t i * ((∑ l, bit (v.hit i l)*v.balance t i)-v.balance t i)) -
  (∑ i, ∑ l, (d.usability i l).lower * (usage a v i l + a.usageRate i l)) -
  (∑ i, ∑ l, width (d.usability i l) * (bit (v.useUpper i l)*usage a v i l +
                                    bit (v.useUpper i l)*a.usageRate i l)) +
  (∑ t, ∑ i, ∑ l, term (d.supply t i l) (v.supplyUpper t i l)
    (bit (v.hit i l)*v.procurement t i) (a.supplyRate t i l)) +
  (∑ e, ∑ l, term (d.available e l) (v.roadUpper e l)
    (bit (v.hit (d.source e) l)*v.origin e+bit (v.hit (d.target e) l)*v.destination e) (a.roadRate e l)) +
  (∑ e, d.nominal e * (v.origin e - ∑ l, bit (v.hit (d.source e) l)*v.origin e)) +
  (∑ e, d.nominal e * (v.destination e - ∑ l, bit (v.hit (d.target e) l)*v.destination e)) -
  ∑ i, ∑ l, bit (v.hit i l)*a.occurrenceRate i l
theorem combine (r : Support) (b : Bool) (w l : ℝ) :
    r.lower*(w+l) + width r*(bit b*w+bit b*l) = endpoint r b * (w+l) := by
  cases b <;> simp [width,bit,endpoint]
  ring
theorem amount (d : Input p) (a : Plan p) (v : Scenario p) : printed d a v = inner d a v := by
  unfold printed inner
  rw [sub_sub,← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib,combine,collapse,usage,mul_assoc]
  rw [Finset.sum_comm (s := @Finset.univ (T p) _) (t := @Finset.univ (I p) _)]
  rw [Finset.sum_comm (s := @Finset.univ (T p) _) (t := @Finset.univ (I p) _)]
  simp only [mul_add,Finset.sum_add_distrib]
  ring
theorem floorZero (l : List ℝ) (a : ℝ) (h : a ≤ 0) : l.foldl min a ≤ 0 := by
  induction l generalizing a with
  | nil => exact h
  | cons i _l ih => exact ih _ ((min_le_left a i).trans h)
def bounded (d : Input p) (v : Scenario p) : Scenario p :=
  {v with
    balance := fun t _ => -d.holding t
    procurement := fun _ _ => 0
    origin := fun _ => 0
    destination := fun _ => 0}
theorem valid (h : supportOK d) (v : Scenario p) : allowed d (bounded d v) := by
  refine ⟨fun t e => ?_,fun t i => ?_,fun e => ?_⟩
  · simpa [bounded] using h.2.2.2.1 t e
  · obtain ⟨_,_,a,b,c,f⟩ := h.2.1 t
    refine ⟨le_rfl,?_,min_le_left _ _,le_rfl,?_⟩ <;> dsimp only [bounded] <;> linarith
  · have e0 : roadLower d e ≤ 0 := floorZero _ 0 le_rfl
    obtain ⟨_,a,b⟩ := h.2.2.1 e
    exact ⟨a.trans_le e0,le_rfl,b.trans_le e0,le_rfl⟩
theorem emptyLevels (h : supportOK d) (n : p.levels = 0)
    (a : Plan p) (ha : ∀ t i, 0 ≤ a.stock t i) (v : Scenario p) (hv : dualOK d v) :
    inner d a v ≤ inner d a (bounded d v) := by
  have no (f : L p → ℝ) : (∑ l, f l) = 0 := by
    haveI : IsEmpty (L p) := ⟨fun i => by have hi := i.isLt; omega⟩
    simp
  simp only [inner,no,Finset.sum_const_zero,bounded,zero_add,add_zero,sub_zero,
    zero_sub,neg_neg,mul_zero]
  apply le_trans _ (le_refl _)
  rw [← add_zero (∑ i, ∑ t, a.stock t i * d.holding t)]
  apply add_le_add
  · refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun t _ => ?_))
    exact mul_le_mul_of_nonneg_left (neg_le.mp (hv.2.1 t i).1) (ha t i)
  · refine Finset.sum_nonpos (fun e _ => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (h.2.2.1 e).1
      (add_nonpos (hv.2.2 e).1 (hv.2.2 e).2.1)
abbrev refGraph (p : Parameter) := WholeReference.model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => supportOK d
  feasible := fun d a => (∀ t i, 0 ≤ a.stock t i) ∧
    (∀ i, (∑ k, d.storing k * a.stock k i) ≤ d.space i * bit (a.opens i)) ∧
    ∀ v, allowed d v → printed d a v ≤ a.allowance
  observe := fun _ x => x
  value := fun d a => (∑ i, d.openCost i * bit (a.opens i)) +
    (∑ k, ∑ i, d.acquisition k * a.stock k i) +
    (∑ k, ∑ i, ∑ l, ((d.demand k i l).mean*a.demandRate k i l+
                         (d.supply k i l).mean*a.supplyRate k i l)) +
    (∑ i, ∑ l, ((d.usability i l).mean*a.usageRate i l +
                  d.occurrence i l*a.occurrenceRate i l)) +
    (∑ e, ∑ l, (d.available e l).mean * a.roadRate e l) + a.allowance
  sense := .min
theorem constraints (h : supportOK d) (a : Plan p) :
    (refGraph p).feasible d a ↔ (candGraph p).feasible d a := by
  constructor
  · rintro ⟨hn,hw,hc⟩
    refine ⟨hn,hw,fun v hv => ?_⟩
    rw [amount]
    exact hc v (includeDual v hv)
  · rintro ⟨hn,hw,hc⟩
    refine ⟨hn,hw,fun v hv => ?_⟩
    have ok (w : Scenario p) (e : allowed d w) : inner d a w ≤ a.allowance := by
      rw [← amount]
      exact hc w e
    by_cases n : 0 < p.levels
    · exact ok _ (positiveLevels n v hv)
    · exact (emptyLevels h (by omega) a hn v hv).trans (ok _ (valid h v))
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d h a ha
    exact ⟨a,(constraints h a).mp ha,rfl,rfl⟩
  · intro d h a ha
    exact ⟨a,(constraints h a).mpr ha,rfl,rfl⟩
-- Retain the original strict witness. The nominal capacity is one with
-- both lower endpoints zero, which violates statement paragraph 21.
abbrev q : GParam := ⟨2,1,2,1⟩
def zeroRange : Support := ⟨0,0,0⟩
def bad : GInput q := ⟨fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,
  fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,
  fun _ _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,fun _ _ _ => zeroRange,
  fun _ _ _ => zeroRange,fun _ _ => zeroRange,fun _ _ => 0,fun _ _ => zeroRange⟩
def empty : GPlan q := ⟨fun _ => false,fun _ _ => 0,fun _ _ _ => 0,
   fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,0⟩
theorem outside : ¬capacityLaw bad := by
  intro h
  have h0 := h 0
  norm_num [bad,q,L,Fin.sum_univ_succ,zeroRange] at h0
theorem feasible : (WholeReference.model q).feasible bad empty := by
  refine ⟨fun _ _ => le_rfl,?_,?_⟩
  · intro i
    simp [bad,empty,bit]
  · intro v hv
    have orig (e : E q) : v.origin e = 0 :=
      le_antisymm (hv.2.2 e).1 (((hv.2.2 e).2.2 (by decide)).1)
    have dest (e : E q) : v.destination e = 0 :=
      le_antisymm (hv.2.2 e).2.1 (((hv.2.2 e).2.2 (by decide)).2)
    simp [inner,bad,empty,endpoint,zeroRange,orig,dest]
theorem separation : ¬ (∀ w, Equivalent (WholeReference.model w) (submitted w)) := by
  intro h
  have ok : (WholeReference.model q).accepts bad := by
    dsimp only [WholeReference.model,CompleteReliefEpigraph.model]
    norm_num [supportOK,bad,supported,zeroRange,roadLower,q,List.finRange]
  refine PlanGraph.refOnly (a := WholeReference.model q) (b := submitted q)
    bad empty ok feasible ?_ (h q)
  rintro ⟨y,hy,_,_⟩
  dsimp only [submitted] at hy
  have scenario := hy.2.2 (fun _ _ => 1) (fun _ _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => 0)
  obtain ⟨buy,store,miss,f,hf⟩ := scenario (by norm_num [bad,zeroRange])
  have pos := hf.2.1 0 0
  have cap := hf.2.2.1 0 0 (Or.inl rfl)
  norm_num [bad,q,Fin.sum_univ_succ] at cap
  refine (not_lt_of_ge pos) (lt_of_le_of_lt cap ?_)
  norm_num
end
end ReliefEndpoints
#print axioms ReliefEndpoints.capacity
#print axioms ReliefEndpoints.active
#print axioms ReliefEndpoints.envelope
#print axioms ReliefEndpoints.gate
#print axioms ReliefEndpoints.includeDual
#print axioms ReliefEndpoints.positiveLevels
#print axioms ReliefEndpoints.collapse
#print axioms ReliefEndpoints.combine
#print axioms ReliefEndpoints.amount
#print axioms ReliefEndpoints.valid
#print axioms ReliefEndpoints.emptyLevels
#print axioms ReliefEndpoints.constraints
#print axioms ReliefEndpoints.operational
#print axioms ReliefEndpoints.outside
#print axioms ReliefEndpoints.separation
