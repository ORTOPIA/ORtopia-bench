import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Positivity
import PlanGraph
import Submission
import Pilot


set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Topology.MetricSpace.Contracting
open PhysicalFreight
open scoped BigOperators NNReal
namespace Freight
variable {p : GParam}
-- Calendar, inventory and transitions
def dayNum (t : Day p) := if t.val = p.lastDay then 0 else t.val+1
theorem nextNum (t : Day p) : (next t).val = dayNum t := by
  unfold next dayNum
  dsimp
  split
  · rename_i h; rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)
def elapsed (t u : Day p) : ℝ := (t.val : ℝ)-u.val+
    (if (t.val:ℝ) < u.val then (p.lastDay:ℝ)+1 else 0)
theorem clock (t u : Day p) : elapsed t u = age t u := by
  unfold elapsed age
  simp only [Nat.cast_lt]
  split <;> rename_i h
  · rw [Nat.mod_eq_of_lt (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_one]
    ring
  · rw [show t.val+(p.lastDay+1)-u.val=(t.val-u.val)+(p.lastDay+1) by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),Nat.cast_sub (by omega),add_zero]
def delay (d : Input p) (t : Day p) (j : I p) (l : Day p) :=
  elapsed t (d.release j l) - elapsed l (d.release j l)
theorem delay_eq (d : Input p) (t : Day p) (j : I p) (l : Day p) :
    max (delay d t j l) 0 = (late d t j l:ℝ) := by
  unfold delay late
  rw [clock,clock]
  generalize age t (d.release j l) = a
  generalize age l (d.release j l) = b
  rcases le_total a b with l|l
  · rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,max_eq_right (sub_nonpos.2 (by exact_mod_cast l))]
  · rw [Nat.cast_sub l,max_eq_left (sub_nonneg.2 (by exact_mod_cast l))]
theorem out_eq (d : Input p) (t : Day p) (j z : I p) (l : Day p) :
    delay d t z l + d.minDays (next t) j z ≥ (d.threshold:ℝ) ↔ outsourced d t j z l := by
  unfold delay outsourced
  rw [clock,clock]
  constructor
  · intro h
    rw [ge_iff_le] at h
    have q := (le_sub_iff_add_le.mp (show (d.threshold:ℝ) ≤
      (age t (d.release z l):ℝ) + d.minDays (next t) j z - age l (d.release z l) by linarith))
    rw [add_comm] at q
    exact_mod_cast q
  · intro h
    have e : (age l (d.release z l):ℝ) + d.threshold ≤
      (age t (d.release z l):ℝ) + d.minDays (next t) j z := by exact_mod_cast h
    linarith
variable (d : Input p)
-- The submitted loads & capacity clauses are restrictions on each catalog entry.
abbrev Catalog := ∀ t, ∀ a ∈ d.catalog t,
    (∀ i j dest l, 0<a i j dest l → i ≠ dest ∧ i ≠ j ∧
      (j=(d.alt i dest).1 ∨ j=(d.alt i dest).2)) ∧
    ∀ i j, (∑ dest, ∑ l, a i j dest l) ≤ d.capacity t i j
def moved (a : Move p) (i z : I p) (l : Day p) :=
    ∑ j, if j ≠ i then (a i j z l:ℝ) else 0
theorem moved_eq (s : S p) (a : Move p) (cat : Catalog d) (ha : a ∈ d.catalog (d.day s))
    (i z : I p) (l : Day p) : moved a i z l = ((∑ j, a i j z l:ℕ):ℝ) := by
  unfold moved
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=i
  · subst j
    have eq : a i i z l = 0 := Nat.eq_zero_of_not_pos fun h =>
      (cat _ _ ha |>.1 i i z l h).2.1 rfl
    simp [eq]
  · exact if_pos h
def Available (s : S p) (a : Move p) :=
  a ∈ d.catalog (d.day s) ∧ ∀ i z l, moved a i z l ≤ d.stock s i z l
theorem valid (cat : Catalog d) (s : S p) (a : Move p) :
    Available d s a ↔ actionOK d s a := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,(cat _ _ h).1,(cat _ _ h).2,?_⟩
    simpa only [moved_eq d s a cat h,Nat.cast_le] using g
  · rintro ⟨h,_,_,g⟩
    exact ⟨h,by simpa only [moved_eq d s a cat h,Nat.cast_le] using g⟩
def units (s : S p) (a : Move p) (j z : I p) (l : Day p) :=
  ∑ i, if i=j then (d.stock s i z l:ℝ) - moved a i z l else (a i j z l:ℝ)
theorem units_eq (s : S p) (a : Move p) (cat : Catalog d) (ha : actionOK d s a)
    (j z : I p) (l : Day p) :
    units d s a j z l = ∑ i, (flow d s a i j z l:ℝ) := by
  apply Finset.sum_congr rfl
  intro i _
  unfold flow
  split
  · rw [moved_eq d s a cat ha.1,Nat.cast_sub (ha.2.2.2 i z l)]
  · rfl
abbrev succR (s : S p) (a : Move p) (t : Day p) (o : O p) (v : S p) :=
  d.day v=t ∧ ∀ j z l, (d.stock v j z l : ℝ) =
    (if j ≠ z ∧ ¬ (j ≠ z ∧ delay d (d.day s) z l + d.minDays t j z ≥ (d.threshold:ℝ))
      then units d s a j z l else 0) + d.manifest t o j z l
theorem succ_eq (s : S p) (a : Move p) (cat : Catalog d) (ha : actionOK d s a)
    (o : O p) (v : S p) :
    succR d s a (next (d.day s)) o v ↔ successor d s a o v := by
  unfold succR successor
  refine and_congr_right fun hv => ?_
  rw [hv]
  simp only [units_eq d s a cat ha,out_eq]
  refine forall_congr' (fun j => forall_congr' (fun z => forall_congr' (fun l => ?_)))
  by_cases h : j=z <;> by_cases f : outsourced d (d.day s) j z l <;>
    simp only [carry,h,f,or_true,or_false, true_or, false_or, ne_eq,not_true_eq_false,
      not_false_eq_true,true_and,false_and, if_true,if_false,← Nat.cast_sum,← Nat.cast_add,
      Nat.cast_inj,zero_add]
def gain (s : S p) (a : Move p) (t : Day p) :=
    (∑ z, ∑ l, (d.unitRevenue-d.lateCost*(max (delay d (d.day s) z l) 0))*units d s a z z l) -
    d.outCost*(∑ j,∑ z,∑ l, if j≠z ∧ delay d (d.day s) z l +
        d.minDays t j z ≥ (d.threshold:ℝ) then d.shortest j z * units d s a j z l else 0)
theorem gain_eq (s : S p) (a : Move p) (cat : Catalog d) (ha : actionOK d s a) :
    gain d s a (next (d.day s)) = reward d s a := by
  let r := fun z l => d.unitRevenue-d.lateCost*(late d (d.day s) z l:ℝ)
  let q := fun i j z l => (flow d s a i j z l:ℝ)
  let c := fun j z l => j≠z ∧ outsourced d (d.day s) j z l
  have eq (i j z : I p) (l : Day p) :
      q i j z l * (if j=z then r z l else if outsourced d (d.day s) j z l then
        -d.outCost*d.shortest j z else 0) =
      (if j=z then r z l * q i j z l else 0) -
        d.outCost * (if c j z l then d.shortest j z * q i j z l else 0) := by
    by_cases h : j=z <;> by_cases f : outsourced d (d.day s) j z l <;>
      simp only [c,h,f,ne_eq,not_false_eq_true,not_true_eq_false,false_and,
         true_and,if_true,if_false] <;> ring
  unfold gain reward
  simp only [delay_eq,out_eq,units_eq d s a cat ha]
  rw [Finset.sum_comm (f:=fun i j => ∑ z,∑ l,q i j z l *
      (if j=z then r z l else if outsourced d (d.day s) j z l then -d.outCost*d.shortest j z else 0))]
  have swap (j : I p) (f : I p → I p → Day p → ℝ) :
      (∑ i,∑ z,∑ l,f i z l) = ∑ z,∑ l,∑ i,f i z l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have summand (j : I p) :
      (∑ i, ∑ z, ∑ l, q i j z l * (if j=z then r z l else if outsourced d (d.day s) j z l then
        -d.outCost*d.shortest j z else 0)) =
      (∑ l,r j l*(∑ i,q i j j l)) - d.outCost *
        (∑ z,∑ l, if c j z l then d.shortest j z * (∑ i,q i j z l) else 0) := by
    rw [swap j]
    simp only [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_irrel,
      Finset.sum_const_zero,Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [summand,Finset.sum_sub_distrib,←Finset.mul_sum]
def Q (v : S p → ℝ) (s : S p) (a : Move p) := reward d s a + d.discount *
    (∑ o,d.mass (next (d.day s)) o * ∑ z, if successor d s a o z then v z else 0)
def R (v : S p → ℝ) (s : S p) (a : Move p) (t : Day p) := gain d s a t + d.discount *
    (∑ o,∑ z, d.mass t o * if succR d s a t o z then v z else 0)
theorem r_eq (s : S p) (a : Move p) (cat : Catalog d) (ha : actionOK d s a) (v : S p → ℝ) :
    R d v s a (next (d.day s)) = Q d v s a := by
  simp only [R,Q,gain_eq d s a cat ha,succ_eq d s a cat ha,Finset.mul_sum]
abbrev Best (v : S p → ℝ) := ∀ s a, actionOK d s a → Q d v s a ≤ v s
theorem rows (cat : Catalog d) (x : Policy p) :
    (submitted p).feasible d (x.choose,x.worth) ↔ (gold p).feasible d x ∧ Best d x.worth := by
  change ((∀ s, Available d s (x.choose s)) ∧
    (∀ s t, t.val=dayNum (d.day s) → x.worth s = R d x.worth s (x.choose s) t) ∧
    (∀ s t a, (t.val=dayNum (d.day s) ∧ Available d s a) → x.worth s ≥ R d x.worth s a t)) ↔ _
  constructor
  · rintro ⟨h,g,f⟩
    have ha (s : S p) := (valid d cat _ _).1 (h s)
    refine ⟨fun s => ⟨ha s,?_⟩, fun s a hu => ?_⟩
    · change x.worth s = Q d x.worth s (x.choose s)
      rw [←r_eq d _ _ cat (ha s)]
      exact g s _ (nextNum _)
    · rw [←r_eq d _ _ cat hu]
      exact f s _ a ⟨nextNum _,(valid d cat _ _).2 hu⟩
  · rintro ⟨h,g⟩
    refine ⟨fun s => (valid d cat _ _).2 (h s).1,?_,?_⟩
    · intro s t ht
      have eq : t = next (d.day s) := Fin.ext (ht.trans (nextNum _).symm)
      rw [eq,r_eq d _ _ cat (h s).1]; exact (h s).2
    · rintro s t a ⟨ht,ha⟩
      have eq : t = next (d.day s) := Fin.ext (ht.trans (nextNum _).symm)
      have ok := (valid d cat _ _).1 ha
      rw [eq,r_eq d _ _ cat ok]
      exact g s a ok
def Pick (s : S p) : Finset (Move p) := (d.catalog (d.day s)).filter (actionOK d s)
theorem mem (s : S p) (a : Move p) : a ∈ Pick d s ↔ actionOK d s a :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨h.1,h⟩⟩
theorem nonempty (hd : (gold p).accepts d) (s : S p) : (Pick d s).Nonempty := by
  refine ⟨(fun _ _ _ _ => 0),(mem d _ _).mpr ⟨(hd.2.2.2.2.1 _).2.2,?_,?_,?_⟩⟩ <;> simp
theorem optimal (hd : (gold p).accepts d) (v : S p → ℝ) (s : S p) :
    ∃ a : Move p, actionOK d s a ∧ ∀ b, actionOK d s b → Q d v s b ≤ Q d v s a := by
  obtain ⟨a,h,e⟩ := Finset.exists_max_image (Pick d s) (Q d v s) (nonempty d hd s)
  exact ⟨a,(mem d s _).mp h,fun b hb => e b ((mem d s _).mpr hb)⟩
def policy (hd : (gold p).accepts d) (v : S p → ℝ) (s : S p) := Classical.choose (optimal d hd v s)
def B (hd : (gold p).accepts d) (v : S p → ℝ) (s : S p) := Q d v s (policy d hd v s)
theorem Bspec (hd : (gold p).accepts d) (v : S p → ℝ) (s : S p) : actionOK d s (policy d hd v s) ∧
    ∀ b, actionOK d s b → Q d v s b ≤ B d hd v s := Classical.choose_spec (optimal d hd v s)
theorem single (hd : (gold p).accepts d) (s : S p) (a : Move p) (ha : actionOK d s a) (o : O p) :
    ∃ z : S p, ∀ v : S p → ℝ, (∑ w, if successor d s a o w then v w else 0) = v z := by
  have cl : closed d := hd.2.2.2.1
  obtain ⟨z,h⟩ := (cl.2.2.2.1 s a ha).1 o
  refine ⟨z,fun v => ?_⟩
  rw [Finset.sum_eq_single z,if_pos h]
  · intro w _ hw
    refine if_neg fun he => hw (cl.2.1 ?_)
    have e := he.1.trans h.1.symm
    change (d.day w,d.stock w) = (d.day z,d.stock z)
    refine Prod.ext e ?_
    change d.stock w = d.stock z
    funext i j l
    exact ((he.2 i j l).trans (by rw [e]; exact (h.2 i j l).symm))
  · simp
theorem compare (hd : (gold p).accepts d) (s : S p) (a : Move p) (ha : actionOK d s a) (v w : S p → ℝ)
    (r : ℝ) (h : ∀ z, v z - w z ≤ r) : Q d v s a - Q d w s a ≤ d.discount * r := by
  unfold Q
  rw [add_sub_add_left_eq_sub, ←mul_sub, ←Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hd.1.le
  calc
    _ ≤ ∑ o, d.mass (next (d.day s)) o * r := by
      apply Finset.sum_le_sum
      intro o _
      obtain ⟨z,hz⟩ := single d hd s a ha o
      rw [hz v,hz w,←mul_sub]
      exact mul_le_mul_of_nonneg_left (h z) ((hd.2.2.2.2.1 _).2.1 o).le
    _ = r := by rw [← Finset.sum_mul,(hd.2.2.2.2.1 _).1,one_mul]
theorem lip (hd : (gold p).accepts d) (v w : S p → ℝ) (s : S p) :
    B d hd v s - B d hd w s ≤ d.discount * dist v w := by
  obtain ⟨ha,_⟩ := Bspec d hd v s
  apply (sub_le_sub_left ((Bspec d hd w s).2 _ ha) (B d hd v s)).trans
  apply compare d hd s _ ha v w
  intro z
  exact (le_abs_self _).trans (by rw [←Real.dist_eq];exact dist_le_pi_dist v w z)
theorem solution (hd : (gold p).accepts d) : ∃ x : Policy p, (gold p).feasible d x ∧ Best d x.worth := by
  have c : ContractingWith (⟨d.discount,hd.1.le⟩ : ℝ≥0) (B d hd) := by
    refine ⟨hd.2.1,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro v w
    apply (dist_pi_le_iff (mul_nonneg hd.1.le dist_nonneg)).mpr
    intro s
    rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨lip d hd v w s,by rw [dist_comm v w];exact lip d hd w v s⟩
  let v := ContractingWith.fixedPoint _ c
  have e (s : S p) : B d hd v s = v s := congrFun c.fixedPoint_isFixedPt s
  exact ⟨⟨policy d hd v,v⟩,fun s => ⟨(Bspec d hd v s).1,(e s).symm⟩,
    fun s a ha => ((Bspec d hd v s).2 a ha).trans_eq (e s)⟩
theorem dominates (hd : (gold p).accepts d) (v : S p → ℝ) (h : Best d v) (y : Policy p)
    (hy : (gold p).feasible d y) : ∀ s, y.worth s ≤ v s := by
  intro s
  obtain ⟨i,_,e⟩ := Finset.exists_max_image Finset.univ (fun z => y.worth z-v z)
    ⟨s,Finset.mem_univ _⟩
  let r := y.worth i-v i
  have b := compare d hd i (y.choose i) (hy i).1 y.worth v r (fun z => e z (Finset.mem_univ _))
  have f := h i (y.choose i) (hy i).1
  have a : y.worth i = Q d y.worth i (y.choose i) := (hy i).2
  have u : r ≤ d.discount * r := by
    apply le_trans _ b
    exact sub_le_sub a.le f
  have q : r ≤ 0 := le_of_not_gt fun hr => (not_lt_of_ge u)
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hd.2.1 hr)
  exact sub_nonpos.mp ((e s (Finset.mem_univ _)).trans q)
end Freight
open Freight
theorem effective {p : GParam} (d : Input p) (hd : (gold p).accepts d) (cat : Catalog d) :
    (∃ x, (submitted p).feasible d x) ∧
    ∀ x, (submitted p).feasible d x →
      (gold p).feasible d (Policy.mk x.1 x.2) ∧
      (submitted p).observe d x = (gold p).observe d (Policy.mk x.1 x.2) ∧
      (submitted p).value d x = (gold p).value d (Policy.mk x.1 x.2) ∧
      ∀ y, (gold p).feasible d y → (gold p).value d y ≤ (submitted p).value d x := by
  obtain ⟨z,hz⟩ := solution d hd
  refine ⟨⟨_,(rows d cat z).2 hz⟩,?_⟩
  rintro ⟨a,v⟩ h
  obtain ⟨f,g⟩ := (rows d cat (Policy.mk a v)).1 h
  exact ⟨f,rfl,rfl,fun y hy => dominates d hd v g y hy d.start⟩
end
#print axioms Freight.gain_eq
#print axioms Freight.rows
#print axioms Freight.solution
#print axioms Freight.dominates
#print axioms effective

#check effective

#check Freight.gain_eq
#check Freight.rows
#check Freight.solution
#check Freight.dominates
#check effective

-- Directly recover the no-self condition. No record is filtered out of the input.
noncomputable section
open PhysicalFreight Freight
open scoped BigOperators
variable {p : GParam}
def originalRows (d : Input p) := ∀ t, ∀ a ∈ d.catalog t,
    (∀ i j dest l, i=dest → a i j dest l=0) ∧
    (∀ i j dest l, i≠dest → 0<a i j dest l →
      j=(d.alt i dest).1 ∨ j=(d.alt i dest).2) ∧
    ∀ i j, (∑ dest, ∑ l, a i j dest l) ≤ d.capacity t i j
theorem noFilter (d : Input p) (hd : (gold p).accepts d) (h : originalRows d) : Catalog d := by
  intro t a ha
  obtain ⟨empty,loads,cap⟩ := h t a ha
  refine ⟨?_,cap⟩
  intro i j dest l hp
  have ne : i ≠ dest := fun he => (ne_of_gt hp) (empty i j dest l he)
  refine ⟨ne,?_,loads i j dest l ne hp⟩
  intro e
  subst j
  have self : d.capacity t i i=0 := hd.2.2.2.2.2.1 t i
  have b : a i i dest l ≤ ∑ z, ∑ k, a i i z k :=
    le_trans (Finset.single_le_sum (f:=fun k => a i i dest k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (Finset.single_le_sum (f:=fun z => ∑ k, a i i z k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ dest))
  exact (not_le.mpr hp) ((b.trans (cap i i)).trans_eq self)
theorem optimalOperational (d : Input p) (hd : (gold p).accepts d) (h : originalRows d) :
    (∃ x, (submitted p).feasible d x) ∧
    ∀ x, (submitted p).feasible d x →
      (gold p).feasible d (Policy.mk x.1 x.2) ∧
      (submitted p).observe d x = (gold p).observe d (Policy.mk x.1 x.2) ∧
      (submitted p).value d x = (gold p).value d (Policy.mk x.1 x.2) ∧
      ∀ y, (gold p).feasible d y → (gold p).value d y ≤ (submitted p).value d x :=
  effective d hd (noFilter d hd h)
#print axioms optimalOperational
end
-- Boundary test for joint: compare all routes and calendars with at most
-- four new pallets per day. Inventory and revenue are in physical units.
namespace Manifest
noncomputable section
open scoped BigOperators
open Classical
variable {S W : Type} [Fintype S] [Fintype W]
structure Operation (S W : Type) [Fintype S] [Fintype W] where
  root : S
  onHand : S → ℝ
  sent : S → ℝ
  revenue : S → ℝ
  worth : S → ℝ
  tomorrow : S → W → S
  prob : S → W → ℝ
  newOrder : S → W → ℝ
def compatible (d : Operation S W) (cap : ℝ) :=
  d.onHand d.root ≤ cap ∧
  ∀ s, d.sent s ≤ d.onHand s ∧ d.revenue s ≤ d.sent s ∧ (∑ w, d.prob s w)=1 ∧
    (∀ w, 0 ≤ d.prob s w ∧ d.newOrder s w ≤ cap ∧
       d.onHand (d.tomorrow s w) ≤ d.onHand s-d.sent s + d.newOrder s w) ∧
    d.worth s=d.revenue s+(1/2)*(∑ w, d.prob s w*d.worth (d.tomorrow s w))
-- Bellman telescoping with the outstanding stock as a potential. Transfers
-- and waiting never create extra pallets, handoffs can only reduce stock.
theorem universalUpper (d : Operation S W) (cap : ℝ) (ok : compatible d cap) :
    d.worth d.root ≤ 2*cap := by
  obtain ⟨s,_,top⟩ := Finset.exists_max_image Finset.univ
    (fun s => d.worth s-d.onHand s) ⟨d.root,Finset.mem_univ _⟩
  have bound (w : W) :
      d.worth (d.tomorrow s w) ≤ d.worth s-d.sent s+cap := by
    have z := top (d.tomorrow s w) (Finset.mem_univ _)
    have t := (ok.2 s).2.2.2.1 w
    linarith [t.2.1,t.2.2]
  obtain ⟨a,b,c,f,g⟩ := ok.2 s
  have expB : (∑ w, d.prob s w*d.worth (d.tomorrow s w)) ≤ d.worth s-d.sent s+cap := by
    calc
      _ ≤ ∑ w, d.prob s w*(d.worth s-d.sent s+cap) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (bound w) (f w).1
      _ = _ := by rw [← Finset.sum_mul,c,one_mul]
  linarith [top d.root (Finset.mem_univ _),ok.1]
-- Three terminals. From O the alternatives are D and M. The catalogue
-- offers shipping all five directly to D, or nothing. No other cargo.
-- Due day equals release day, threshold one, next-day direct service
-- available. Hence waiting entails immediate outsourced removal.
def witness : Operation Bool Unit :=
  ⟨false,fun _ => 5,fun _ => 5,fun _ => 5,fun _ => 10,fun t _ => !t,
    fun _ _ => 1,fun _ _ => 5⟩
def schedule (day route : Bool) (ship : ℕ) :=
  (route=true ∧ ship=5 ∨ route=false ∧ ship=0) ∧ ship≤5 ∧
  (if day then 1 else 0 : ℕ) ≤ 1
theorem fivePallets :
    (∀ t, schedule t true 5 ∧ schedule t false 0) ∧
    compatible witness 5 ∧ witness.worth witness.root=10 ∧
    ∀ d : Operation S W, compatible d 4 → d.worth d.root < witness.worth witness.root := by
  refine ⟨by intro t; cases t <;> norm_num [schedule],?_,rfl,?_⟩
  · norm_num [compatible,witness]
  · intro d h
    have b := universalUpper d 4 h
    change d.worth d.root < 10
    linarith
#print axioms universalUpper
#print axioms fivePallets
end
end Manifest
namespace FiveManifests
open scoped BigOperators
noncomputable section
-- Two-day cycle. Day zero has no freight. Day one releases 0..4 pallets
-- on a single direct lane with uniform probability 1/5. All residual freight
-- is outsourced that evening. Revenue = fee = distance = 1, discount = 1/2.
abbrev Rule := Fin 5 → Fin 5
def legal (f : Rule) := ∀ w, (f w).val ≤ w.val
def reward (w a : Fin 5) : ℝ := a.val - ((w.val:ℝ) - a.val)
def nextDay (f : Rule) (v : ℝ) := ∑ w : Fin 5, (reward w (f w) + (1/2)*v)/5
def fixed (f : Rule) (v : ℝ) := v = (1/2)*nextDay f v
theorem full : legal id ∧ fixed id (4/3) := by
  constructor
  · exact fun _ => le_rfl
  · norm_num [fixed,nextDay,reward,Fin.sum_univ_succ]
theorem unique (f : Rule) (v : ℝ) (hf : legal f) (hv : fixed f v) (hb : (4:ℝ)/3 ≤ v) :
    f = id := by
  by_contra h
  have ne : ∃ w, f w ≠ w := by
    by_contra! H
    exact h (funext H)
  obtain ⟨w,hw⟩ := ne
  have strict : nextDay f v < nextDay id v := by
    apply Finset.sum_lt_sum
    · intro i _
      have le : ((f i).val:ℝ) ≤ (i.val:ℝ) := by exact_mod_cast hf i
      simp only [reward,id]
      linarith
    · have lt : (f w).val < w.val := lt_of_le_of_ne (hf w) (fun z => hw (Fin.ext z))
      have lt' : ((f w).val:ℝ) < (w.val:ℝ) := by exact_mod_cast lt
      refine ⟨w,Finset.mem_univ _,?_⟩
      simp only [reward,id]
      linarith
  have ev : nextDay id v = 2 + v/2 := by
    norm_num [nextDay,reward,Fin.sum_univ_succ]
    <;> ring
  unfold fixed at hv
  linarith
theorem dispatchLoss (encode : Fin 5 → Fin 4) (actions : Fin 4 → Fin 5)
    (v : ℝ) (hf : legal (actions ∘ encode)) (hv : fixed (actions ∘ encode) v) :
    v < 4/3 := by
  by_contra! h
  have e := unique _ v hf hv h
  have inj : Function.Injective encode := by
    intro i j hij
    have hi := congrFun e i
    have hj := congrFun e j
    simp only [Function.comp_apply,id] at hi hj
    exact hi.symm.trans ((congrArg actions hij).trans hj)
  have bound := Fintype.card_le_of_injective _ inj
  norm_num at bound
#print axioms full
#print axioms unique
#print axioms dispatchLoss
end
end FiveManifests

theorem r29checked (p : GParam) : (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d : GInput p, (WholeReference.model p).accepts d → originalRows d → ∀ b : ℝ,
      (∃ x, (WholeReference.model p).feasible d x ∧ b ≤ (WholeReference.model p).value d x) ↔
       ∃ y, (submitted p).feasible d y ∧ b ≤ (submitted p).value d y := by
  refine ⟨rfl, ?_⟩
  intro d hd h b
  obtain ⟨⟨z,hz⟩,ht⟩ := optimalOperational d hd h
  constructor
  · rintro ⟨x,hx,hb⟩
    exact ⟨z,hz,hb.trans ((ht z hz).2.2.2 x hx)⟩
  · rintro ⟨y,hy,hb⟩
    exact ⟨_,(ht y hy).1,hb.trans_eq (ht y hy).2.2.1⟩

#print axioms r29checked
