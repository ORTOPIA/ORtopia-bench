import Submission
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Basic

namespace Platforms
open WholeReference Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 3500

variable {p : Parameter} (d : Input p) (x : Plan p)
def waitCode : Equiv.Perm Arc := Equiv.swap 1 2
def platform : Equiv.Perm Station := Equiv.swap 1 2
def remap : Plan p :=
  {x with useArc := fun l a s => x.useArc l (waitCode a) s}
def fromCode (a : Arc) : Nat := if a.val < 4 then a.val else if a.val < 8 then a.val-4
  else if a.val < 10 then 4 else 13-a.val
def toCode (a : Arc) : Nat := if a.val < 4 then a.val else if a.val < 6 then a.val-2
  else if a.val < 8 then 7-a.val else if a.val < 10 then a.val-8 else 4

theorem link : ∀ (a : Arc) (n : Station),
    (origin (waitCode a) = (platform n).val ↔ fromCode a = n.val) ∧
    (dest (waitCode a) = (platform n).val ↔ toCode a = n.val) := by decide
theorem unchanged : ∀ a : Arc, waitCode (waitCode a) = a ∧
    (4 ≤ a.val → waitCode a = a) ∧ (a.val < 4 → (waitCode a).val < 4) := by decide

theorem involution : remap (remap x) = x := by simp [remap,waitCode]
theorem elapsed (l : Line) (a : Arc) : duration d l (waitCode a) = duration d l a := by
  by_cases h : 4 ≤ a.val
  · rw [(unchanged a).2.1 h]
  have ht : a.val < 4 := lt_of_not_ge h
  simp [duration,ht,(unchanged a).2.2 ht]

theorem legal (l : Line) (a : Arc) (t : Minute) :
    legalArc d l (waitCode a) t ↔ t.val+duration d l a ≤ 480 ∧
    (a.val < 4 → t.val < 480) ∧
    ((4≤a.val ∧ a.val<6) ∨ (8≤a.val ∧ a.val<10) → t.val < 420) := by
  unfold legalArc
  rw [elapsed]
  by_cases h : 4 ≤ a.val
  · rw [(unchanged a).2.1 h]
    omega
  have ht : a.val < 4 := lt_of_not_ge h
  have hw := (unchanged a).2.2 ht
  rw [show duration d l a = 1 by simp [duration,ht]]
  omega

def balance (l : Line) (n : Station) (t : Minute) :=
    (∑ a : Arc, ((if fromCode a = n.val ∧ x.useArc l a t=true then (1:Int) else 0) -
      ∑ s : Minute, if toCode a = n.val ∧ s.val+duration d l a = t.val ∧ x.useArc l a s=true
        then (1:Int) else 0)) = 0

attribute [local instance] Classical.propDecidable
theorem conserved (l : Line) (n : Station) (t : Minute) :
    count (remap x) l (fun a s => origin a = (platform n).val ∧ s=t) =
    count (remap x) l (fun a s => dest a = (platform n).val ∧ s.val+duration d l a = t.val) ↔
    balance d x l n t := by
  have e1 (a : Arc) := (link a n).1
  have e2 (a : Arc) := (link a n).2
  have e3 (a : Arc) := (unchanged a).1
  unfold count balance
  conv_lhs =>
    lhs
    rw [← Equiv.sum_comp waitCode _]
  conv_lhs =>
    rhs
    rw [← Equiv.sum_comp waitCode _]
  simp only [remap,e1,e2,e3,elapsed,Finset.sum_sub_distrib,sub_eq_zero]
  have single (a : Arc) :
      (∑ s : Minute, if (fromCode a = n.val ∧ s=t) ∧ x.useArc l a s=true then (1:Nat) else 0) =
      if fromCode a = n.val ∧ x.useArc l a t=true then 1 else 0 := by
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · simp
    · intro b _ h
      simp [h]
  simp only [single]
  rw [← Int.ofNat_inj]
  simp only [Int.ofNat_eq_coe,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,and_assoc]

/-- Move all operations except the four waiting arcs through unchanged. -/
theorem select (l : Line) (a : Arc) (ha : 4 ≤ a.val) (f : Arc → Minute → Prop) :
    count (remap x) l (fun i s => i.val = a.val ∧ f i s) =
    ∑ s : Minute, if f a s ∧ x.useArc l a s=true then (1:Nat) else 0 := by
  unfold count
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [remap,(unchanged a).2.1 ha]
  · intro b _ hn
    have ne : b.val ≠ a.val := fun h => hn (Fin.ext h)
    simp [ne]

def op (i : Direction) : Arc := if i.val=0 then 4 else 5
def out (k : Depot) : Arc := if k.val=0 then 8 else 9
def back (k : Depot) : Arc := if k.val=0 then 10 else 11
theorem opId : ∀ i : Direction, (op i).val = 4+i.val ∧ (op i).val ≥ 4 := by decide
theorem depotId : ∀ k : Depot, (out k).val = 8+k.val ∧ (back k).val = 10+k.val ∧
    (out k).val ≥ 8 ∧ (back k).val ≥ 10 := by decide

theorem departedEq (k : Depot) (l : Line) (t : Nat) :
    departed (remap x) k l t = ∑ s : Minute, if s.val ≤ t ∧ x.useArc l (out k) s=true then (1:Nat) else 0 := by
  unfold departed
  rw [← (depotId k).1]
  have h := (depotId k).2.2.1
  rw [select x l (out k) (by omega) (fun _ s => s.val ≤ t)]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> rfl

theorem returnedEq (k : Depot) (l : Line) (t : Nat) :
    returned d (remap x) k l t = ∑ s : Minute, if s.val+d.deadhead l ≤ t ∧ x.useArc l (back k) s=true then (1:Nat) else 0 := by
  unfold returned
  rw [← (depotId k).2.1]
  have hx := (depotId k).2.2.2
  rw [select x l (back k) (by omega) (fun a s => s.val+duration d l a ≤ t)]
  simp only [duration,if_neg (show ¬ (back k).val < 4 by omega),if_neg (show ¬ (back k).val < 6 by omega),
    if_neg (show ¬ (back k).val < 8 by omega)]

theorem spacing (l : Line) (i : Direction) (b : Minute) :
    headway d (remap x) l i b ↔
      (∑ s : Minute, if b.val ≤ s.val ∧ 60*(s.val-b.val)<d.headwaySeconds l ∧
        x.useArc l (op i) s=true then (1:Nat) else 0) ≤ 1 ∧
      (∑ s : Minute, if b.val ≤ s.val+d.running l ∧ s.val+d.running l < 481 ∧
        60*(s.val+d.running l-b.val)<d.headwaySeconds l ∧
        x.useArc l (op i) s=true then (1:Nat) else 0) ≤ 1 := by
  let e := min 481 (b.val+(d.headwaySeconds l+59)/60)
  have rt : duration d l (op i) = d.running l := by
    have h := (opId i).1
    unfold duration
    rw [h]
    split_ifs <;> omega
  have window (n : Nat) : (b.val ≤ n ∧ n < e) ↔
      (b.val ≤ n ∧ n < 481 ∧ 60 * (n-b.val) < d.headwaySeconds l) := by
    dsimp [e]
    omega
  unfold headway
  dsimp only
  rw [← (opId i).1, select x l _ (opId i).2 (fun _ s => b.val ≤ s.val ∧ s.val < e),
    select x l _ (opId i).2 (fun a s => b.val ≤ s.val+duration d l a ∧ s.val+duration d l a < e), rt]
  apply and_congr
  · apply iff_of_eq
    apply congrArg (fun n : Nat => n ≤ 1)
    apply Finset.sum_congr rfl
    intro s _
    simp only [window,s.isLt,true_and,and_assoc]
  · apply iff_of_eq
    apply congrArg (fun n : Nat => n ≤ 1)
    apply Finset.sum_congr rfl
    intro s _
    simp only [window,and_assoc]

theorem actual (l : Line) (i : Direction) (k : Fin p) :
    (count (remap x) l (fun a t => a.val=4+i.val ∧ d.first k ≤ t.val ∧ t.val < d.pastLast k) : ℝ) =
    ∑ t : Minute, if d.first k ≤ t.val ∧ t.val < d.pastLast k ∧ x.useArc l (op i) t=true
      then (1:ℝ) else 0 := by
  rw [← (opId i).1,select x l _ (opId i).2 (fun _ s => d.first k ≤ s.val ∧ s.val < d.pastLast k)]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,and_assoc]

def activeTimes : Prop :=
  ∀ l a t, x.useArc l a t=true → legalArc d l a t

theorem restore (k : Depot) (l : Line) (h : activeTimes d (remap x)) :
    (departed (remap x) k l 480 = returned d (remap x) k l 480) ↔
      (∑ s : Minute, if x.useArc l (out k) s=true then (1:Nat) else 0) =
      (∑ s : Minute, if x.useArc l (back k) s=true then (1:Nat) else 0) := by
  have h1 (s : Minute) : s.val ≤ 480 := Nat.le_of_lt_succ s.isLt
  have h2 (s : Minute) :
      (s.val + d.deadhead l ≤ 480 ∧ x.useArc l (back k) s=true) ↔ x.useArc l (back k) s=true := by
    refine ⟨And.right, fun hs => ⟨?_,hs⟩⟩
    have bh := (depotId k).2.2.2
    have valid := h l (back k) s (by simpa [remap,(unchanged (back k)).2.1 (by omega)] using hs)
    simpa only [duration,if_neg (show ¬ (back k).val < 4 by omega),
      if_neg (show ¬ (back k).val < 6 by omega),if_neg (show ¬ (back k).val < 8 by omega)] using valid.1
  rw [departedEq,returnedEq]
  simp only [h1,true_and,h2]

theorem prefixEq (k : Depot) (l : Line) (t : Fin 480) :
    departed (remap x) k l t.val ≤ x.allocation k l + returned d (remap x) k l t.val ↔
     (∑ s : Minute, if s.val ≤ t.val ∧ x.useArc l (out k) s=true then (1:Int) else 0) -
     (∑ s : Minute, if s.val+d.deadhead l ≤ t.val ∧ x.useArc l (back k) s=true then (1:Int) else 0) ≤
       (x.allocation k l : Int) := by
  rw [departedEq,returnedEq,sub_le_iff_le_add,← Int.ofNat_le]
  simp only [Int.ofNat_eq_coe,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Nat.cast_add]


theorem matchAll : (model p).feasible d (remap x) ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨h,f,tf,pr,re,bal,hw,dv⟩
    refine ⟨?_,?_,fun k => (f k).1,tf,fun k => (f k).2,?_,?_,?_,?_⟩
    · intro l a t _ ha
      exact (legal d l a t).mp (h l (waitCode a) t (by simpa [remap,(unchanged a).1] using ha))
    · exact fun l n t => (conserved d x l n t).mp (bal l (platform n) t)
    · exact fun k l t => (prefixEq d x k l t).mp (pr k l t.val t.isLt)
    · exact fun k l => (restore d x k l h).mp (re k l)
    · exact fun l i b => (spacing d x l i b).mp (hw l i b)
    · intro l k i
      have w := dv l i k
      unfold deviation at w
      rw [actual d x] at w
      exact w
  · rintro ⟨h,bal,f,tf,al,pr,re,hw,dv⟩
    have times : activeTimes d (remap x) := by
      intro l a t ha
      have hh := (legal d l (waitCode a) t).mpr (h l (waitCode a) t ha)
      rwa [(unchanged a).1] at hh
    refine ⟨times,fun k => ⟨f k,al k⟩,tf,?_,?_,?_,?_,?_⟩
    · exact fun k l t ht => (prefixEq d x k l ⟨t,ht⟩).mpr (pr k l ⟨t,ht⟩)
    · exact fun k l => (restore d x k l times).mpr (re k l)
    · intro l n t
      obtain ⟨m,rfl⟩ := platform.surjective n
      exact (conserved d x l m t).mpr (bal l m t)
    · exact fun l i b => (spacing d x l i b).mpr (hw l i b)
    · intro l i k
      unfold deviation
      rw [actual d x]
      exact dv l k i

theorem value : (model p).value d (remap x) = (submitted p).value d x := by
  simp only [model,remap,submitted,Nat.cast_sum,← Finset.mul_sum,mul_assoc]

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  {submitted p with observe := fun _ x => remap x}
theorem operational (p : Parameter) : PlanGraph.Equivalent (refGraph p) (candGraph p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d _ a ha
    have e := involution a
    exact ⟨remap a,(matchAll d (remap a)).mp (by rwa [e]),e,(value d (remap a)).symm.trans (by rw [e])⟩
  · intro d _ a ha
    exact ⟨remap a,(matchAll d a).mpr ha,rfl,value d a⟩

set_option maxHeartbeats 1400000

/- Serialized-label counterexample from the archived auto32/P0409 witness.
   The raw difference disappears after the permutation proved above. -/
def gold := WholeReference.model
namespace Trial0
private abbrev p0 : GParam := 1
private def d0 : GInput p0 := ⟨fun _ => 2,fun _ => 1,1,fun _ => 1,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ _ => 0,1,1⟩
private def active : Finset Arc := {8,4,1,6,5,10}
private def slot (a : Arc) : Minute :=
  if a = 8 then 0 else if a = 4 then 1 else if a = 1 then 2 else if a = 6 then 3 else if a = 5 then 4 else 5
private def x0 : GPlan p0 := ⟨fun _ a s => decide (a ∈ active ∧ s = slot a),fun _ => 2,
  fun _ _ => 1,fun _ _ _ => 0⟩

private theorem sumActive (f : Arc → Nat) : (∑ a ∈ active, f a) =
    f 8 + (f 4 + (f 1 + (f 6 + (f 5 + f 10)))) := by
  unfold active
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem dur (l : Line) (a : Arc) : duration d0 l a = 1 := by
  simp [duration,d0]

private theorem trips (l : Line) (f : Arc → Minute → Prop) :
    WholeReference.count x0 l f =
      ∑ a ∈ active, if f a (slot a) then 1 else 0 := by
  unfold WholeReference.count
  rw [← Finset.sum_subset (Finset.subset_univ active)]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single_of_mem (slot a) (Finset.mem_univ _)]
    · simp [x0,ha]
    · intro s _ ne
      simp [x0,ne]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro t _
    simp [x0,ha]


private theorem admitted : (gold p0).accepts d0 := by
  norm_num [gold,WholeReference.model,d0]
private theorem schedule : (gold p0).feasible d0 x0 := by
  change feasible d0 x0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l a t h
    simp [x0,active] at h
    obtain ⟨ha,rfl⟩ := h
    simp only [legalArc,dur]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro k
    norm_num [d0,x0,Line,Fin.sum_univ_succ]
  · exact le_rfl
  · intro k l t _ht
    rw [departed,returned,trips,trips,sumActive,sumActive]
    simp only [dur,show slot 8 = 0 from rfl,show (8:Arc).val = 8 from rfl,show (0:Minute).val = 0 from rfl,
        show slot 4 = 1 from rfl,show (4:Arc).val = 4 from rfl,show (1:Minute).val = 1 from rfl,
        show slot 1 = 2 from rfl,show (1:Arc).val = 1 from rfl,show (2:Minute).val = 2 from rfl,
        show slot 6 = 3 from rfl,show (6:Arc).val = 6 from rfl,show (3:Minute).val = 3 from rfl,
        show slot 5 = 4 from rfl,show (5:Arc).val = 5 from rfl,show (4:Minute).val = 4 from rfl,
        show slot 10 = 5 from rfl,show (10:Arc).val = 10 from rfl,show (5:Minute).val = 5 from rfl,x0]
    have h : k.val = 0 ∨ k.val = 1 := by omega
    rcases h with h|h <;> norm_num [h]
  · intro k l
    rw [departed,returned,trips,trips,sumActive,sumActive]
    simp only [dur,show slot 8 = 0 from rfl,show (8:Arc).val = 8 from rfl,show (0:Minute).val = 0 from rfl,
        show slot 4 = 1 from rfl,show (4:Arc).val = 4 from rfl,show (1:Minute).val = 1 from rfl,
        show slot 1 = 2 from rfl,show (1:Arc).val = 1 from rfl,show (2:Minute).val = 2 from rfl,
        show slot 6 = 3 from rfl,show (6:Arc).val = 6 from rfl,show (3:Minute).val = 3 from rfl,
        show slot 5 = 4 from rfl,show (5:Arc).val = 5 from rfl,show (4:Minute).val = 4 from rfl,
        show slot 10 = 5 from rfl,show (10:Arc).val = 10 from rfl,show (5:Minute).val = 5 from rfl]
    have h : k.val = 0 ∨ k.val = 1 := by omega
    rcases h with h|h <;> norm_num [h]
  · intro l n t
    rw [trips,trips,sumActive,sumActive]
    simp only [dur,show origin 1 = 1 from rfl, show dest 1 = 1 from rfl, show origin 8 = 4 from rfl,show dest 8 = 0 from rfl,
        show origin 4 = 0 from rfl,show dest 4 = 1 from rfl,
        show origin 6 = 1 from rfl,show dest 6 = 2 from rfl,
        show origin 5 = 2 from rfl,show dest 5 = 3 from rfl,
        show origin 10 = 3 from rfl,show dest 10 = 4 from rfl,
        show slot 8 = 0 from rfl,show (8:Arc).val = 8 from rfl,show (0:Minute).val = 0 from rfl,
        show slot 4 = 1 from rfl,show (4:Arc).val = 4 from rfl,show (1:Minute).val = 1 from rfl,
        show slot 1 = 2 from rfl,show (1:Arc).val = 1 from rfl,show (2:Minute).val = 2 from rfl,
        show slot 6 = 3 from rfl,show (6:Arc).val = 6 from rfl,show (3:Minute).val = 3 from rfl,
        show slot 5 = 4 from rfl,show (5:Arc).val = 5 from rfl,show (4:Minute).val = 4 from rfl,
        show slot 10 = 5 from rfl,show (10:Arc).val = 10 from rfl,show (5:Minute).val = 5 from rfl]
    simp only [Fin.ext_iff,show (5:Minute).val = 5 from rfl,show (0:Minute).val = 0 from rfl,show (1:Minute).val = 1 from rfl,show (2:Minute).val = 2 from rfl,show (3:Minute).val = 3 from rfl,show (4:Minute).val = 4 from rfl]
    have h : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 := by omega
    rcases h with h|h|h|h <;> norm_num [h]
  · intro l i t
    have hn : ∀ a b : Nat, ¬ (a ≤ b ∧ b < a) := by intros; omega
    simp only [headway,trips]
    have hm : min 481 (t.val + (d0.headwaySeconds l + 59) / 60) = t.val :=
      min_eq_right (show t.val + 0 ≤ 481 from Nat.le_of_lt t.isLt)
    simp only [hm,hn,and_false,if_false,Finset.sum_const_zero]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · intro l i k
    simp only [deviation,trips]
    norm_num [d0,x0]

private theorem atOne (B : Prop) [Decidable B] (a : Arc) :
    (∑ s : Minute, if B ∧ s.val + 1 = (2:Minute).val ∧ x0.useArc 0 a s = true then (1:Int) else 0) =
      if B ∧ x0.useArc 0 a 1 = true then 1 else 0 := by
  rw [Finset.sum_eq_single_of_mem (1 : Minute) (Finset.mem_univ _)]
  · simp only [show (1:Minute).val + 1 = (2:Minute).val from rfl,true_and]
  · intro s _ ne
    have hn : s.val + 1 ≠ (2:Minute).val := by
      intro h
      exact ne (Fin.ext (Nat.succ.inj h))
    simp only [hn,false_and,and_false,if_false]


theorem mismatch : ¬ (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  intro h
  refine PlanGraph.refOnly (a := gold p0) (b := submitted p0)
    d0 x0 admitted schedule ?_ (h p0)
  rintro ⟨y,hy,hp,_⟩
  change y = x0 at hp
  subst y
  have balance := hy.2.1 0 1 2
  dsimp only [d0] at balance
  simp only [ite_self, atOne] at balance
  revert balance
  decide

end Trial0

theorem separation : ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := Trial0.mismatch

end
end Platforms
#print axioms Platforms.conserved
#print axioms Platforms.operational
#print axioms Platforms.separation
