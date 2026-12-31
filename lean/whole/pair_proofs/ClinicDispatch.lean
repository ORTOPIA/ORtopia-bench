import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.PushNeg
import Mathlib.Tactic.Tauto
namespace Dispatch
open WholeReference PlanGraph Classical
open private bit inside lab morning processPrev shipPrev from WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
variable {p : Parameter}

def mobile (d : Input p) (t : T p) (i : V p) : Prop :=
  i.val ≠ 0 ∧ d.distance i 0 + d.distance 0 i ≤ d.routeLimit t

def decode (d : Input p) (x : Plan p) : Plan p :=
  { x with
    arc := fun t i j => if i = j then false else x.arc t i j
    rank := fun t i => if mobile d t i then x.rank t i else 0
    routeDistance := fun t i => if mobile d t i then x.routeDistance t i else 0 }

theorem retain (d : Input p) (x : Plan p) :
    (decode d x).stock = x.stock ∧ (decode d x).flow = x.flow ∧
    (decode d x).visited = x.visited ∧ (decode d x).totalDistance = x.totalDistance ∧
    (∀ t i j, i ≠ j → (decode d x).arc t i j = x.arc t i j) ∧
    ∀ t i, mobile d t i → (decode d x).rank t i = x.rank t i ∧
      (decode d x).routeDistance t i = x.routeDistance t i :=
  ⟨rfl,rfl,rfl,rfl,fun t i j h => if_neg h,fun t i h => ⟨if_pos h,if_pos h⟩⟩

theorem ranges {d : Input p} (ok : (model p).accepts d) (t : T p) (i : V p) :
    mobile d t i ↔ i ≠ 0 ∧ inside d t i := by
  have eq := (ok.2.2.1 i 0).2.1
  have iff : i.val = 0 ↔ i = 0 := ⟨fun e => Fin.ext e,fun e => by rw [e];rfl⟩
  simp only [mobile,inside,eq,← two_mul,iff]
  tauto

theorem prev (d : Input p) (x : Plan p) (i : Source p) (k : Stage) (t : T p) :
    (if t.val = 0 then d.initial i k else
      ∑ s : T p, if s.val.succ = t.val then x.stock i k s else 0) = morning d x i k t := by
  unfold morning
  split
  · rfl
  · rename_i h
    let q : T p := ⟨t.val-1,by omega⟩
    rw [Finset.sum_eq_single q]
    · rw [if_pos (show q.val.succ = t.val by dsimp [q];omega)]
    · intro s _ ne
      exact if_neg fun he => ne (Fin.ext (by dsimp [q];omega))
    · simp

theorem firstWeek (x : Plan p) :
    (∑ t : T p, if t.val < min 7 (p.followingDays+1) then x.totalDistance t else 0) =
    ∑ t : T p, if t.val < 7 then x.totalDistance t else 0 := by
  exact Finset.sum_congr rfl fun t _ => by simp [lt_min_iff,t.isLt]

def count {m : Nat} (i : Fin (m+1)) (f : Fin (m+1) → Bool) : Nat :=
  ∑ j, if j ≠ i ∧ f j then 1 else 0

theorem castCount {m : Nat} (i : Fin (m+1)) (f : Fin (m+1) → Bool) :
    (count i f : ℝ) = ∑ j, bit (if i = j then false else f j) := by
  unfold count
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i = j
  · subst j; simp [bit]
  · cases e : f j <;> simp [bit,h,Ne.symm h,e]

theorem countVisit {m : Nat} (f : Fin (m+1) → Bool) (v : Bool) :
    ((if v then (1:Nat) else 0) ≤ count 0 f ∧
      count 0 f ≤ m * (if v then 1 else 0)) ↔
    (v = true ↔ ∃ j, (if (0:Fin (m+1)) = j then false else f j) = true) := by
  have pos : count 0 f ≠ 0 ↔ ∃ j, (if (0:Fin (m+1)) = j then false else f j) = true := by
    rw [← not_iff_not]
    push_neg
    simp only [count,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _),Finset.mem_univ,true_implies]
    apply forall_congr'
    intro j
    by_cases e : j = 0
    · subst j; simp
    · cases h : f j <;> simp [e,Ne.symm e,h]
  have cap : count 0 f ≤ m := by
    unfold count
    calc
      _ ≤ ∑ j : Fin (m+1), if j = 0 then 0 else (1:Nat) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases e : j = 0
        · subst j; simp
        · cases h : f j <;> simp [h,e]
      _ = m := by simp [Fin.sum_univ_succ,Fin.succ_ne_zero]
  rw [← pos]
  cases v <;> simp <;> omega

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : GParam := ⟨1, 0⟩
  let d : GInput p := ⟨fun _ _ => 0, fun _ => 1, fun _ => 1, fun _ => 1, 1, 1, fun _ _ => 0, fun _ _ => 0, fun _ => 1, fun _ _ _ => 0, fun _ _ _ => 0, 1⟩
  let x : (submitted p).Raw d := ⟨fun _ i j => decide (i.val = 0 ∧ j.val = 0), fun _ _ => false, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩
  refine PlanGraph.candOnly (a := model p) (b := submitted p) d x
    ?_ ?_ ?_ (h p)
  · dsimp only [p, d, model]
    norm_num [processPrev,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    all_goals decide
  · dsimp only [p, d, x, submitted]
    all_goals try simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ]
    all_goals decide
  · rintro ⟨y, hy, hp, _⟩
    dsimp only [WholeReference.model, submitted] at hp
    subst y
    dsimp only [WholeReference.model] at hy
    have bad := (hy.1 0 0).1
    cases bad

theorem degree (d : Input p) (x : Plan p) (t : T p) (i : V p) :
    let y := decode d x
    (count i (x.arc t i) : ℝ) = (∑ j, bit (y.arc t i j)) ∧
    (count i (fun j => x.arc t j i) : ℝ) = ∑ j, bit (y.arc t j i) := by
  refine ⟨castCount i _,?_⟩
  rw [castCount]
  exact Finset.sum_congr rfl fun j _ => by simp only [decode, @eq_comm _ i j]

theorem depot (d : Input p) (x : Plan p) (t : T p) :
    let y := decode d x
    let n := ∑ j : V p, if j.val ≠ 0 ∧ x.arc t 0 j then (1:Nat) else 0
    (n = (∑ j : V p, if j.val ≠ 0 ∧ x.arc t j 0 then (1:Nat) else 0) ∧
      n ≤ d.couriers t ∧ (if x.visited t 0 then 1 else 0) ≤ n ∧
      n ≤ (p.clinics+1) * (if x.visited t 0 then 1 else 0)) ↔
    ((∑ j, bit (y.arc t 0 j)) = (∑ j, bit (y.arc t j 0)) ∧
      (∑ j, bit (y.arc t 0 j)) ≤ (d.couriers t : ℝ) ∧
      (y.visited t 0 = true ↔ ∃ j, y.arc t 0 j = true)) := by
  dsimp only
  have iff (i : V p) : i.val = 0 ↔ i = 0 := ⟨fun e => Fin.ext e,fun e => by rw [e];rfl⟩
  rw [← (degree d x t 0).1, ← (degree d x t 0).2, Nat.cast_inj, Nat.cast_le]
  simp only [Ne,iff]
  exact and_congr_right fun _ => and_congr_right fun _ => countVisit (x.arc t 0) (x.visited t 0)

theorem node (d : Input p) (x : Plan p) (t : T p) (i : V p) :
    let y := decode d x
    ((count i (fun j => x.arc t j i)) = (if x.visited t i then 1 else 0) ∧
     count i (x.arc t i) = (if x.visited t i then 1 else 0)) ↔
    ((∑ j, bit (y.arc t i j)) = bit (y.visited t i) ∧
     (∑ j, bit (y.arc t j i)) = bit (y.visited t i)) := by
  dsimp only
  rw [← (degree d x t i).1,← (degree d x t i).2]
  have b : bit ((decode d x).visited t i) =
      (↑(if x.visited t i then 1 else 0 : Nat) : ℝ) := by
    simp [decode,bit]
  rw [b,Nat.cast_inj,Nat.cast_inj,and_comm]

theorem dist (d : Input p) (x : Plan p) (t : T p) :
    (∑ i, ∑ j, if i ≠ j ∧ x.arc t i j then d.distance i j else 0) =
    ∑ i, ∑ j, d.distance i j * bit ((decode d x).arc t i j) := by
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases eq : i = j
    · simp [eq,decode,bit]
    · cases h : x.arc t i j <;> simp [h,eq,decode,bit]

theorem closed {d : Input p} (ok : (model p).accepts d) (y : Plan p)
    (hy : (model p).feasible d y) : decode d y = y := by
  have a : (decode d y).arc = y.arc := by
    funext t i j
    by_cases h : i = j
    · subst j; simp [decode,(hy.1 t i).1]
    · exact if_neg h
  have h := hy.2.2.2.2.2.2.2.1
  have z (t : T p) (i : V p) (n : ¬mobile d t i) :
      y.rank t i = 0 ∧ y.routeDistance t i = 0 := by
    rw [ranges ok] at n
    apply h
    tauto
  have b : (decode d y).rank = y.rank := by
    funext t i
    by_cases m : mobile d t i
    · exact if_pos m
    · simp only [decode,if_neg m,(z t i m).1]
  have c : (decode d y).routeDistance = y.routeDistance := by
    funext t i
    by_cases m : mobile d t i
    · exact if_pos m
    · simp only [decode,if_neg m,(z t i m).2]
  cases y
  simp only [decode] at a b c ⊢
  rw [a,b,c]

theorem project {d : Input p} (ok : (model p).accepts d) (x : Plan p)
    (hx : (submitted p).feasible d x) : (model p).feasible d (decode d x) := by
  rcases hx with ⟨a,b,c,r,g,bud,week,bd,mt,ar,st,sh,pr⟩
  refine ⟨?_,?_,bud,?_,fun t => (depot d x t).mp (a t),?_,?_,?_,?_,?_,ar,?_,?_,?_,?_⟩
  · intro t i
    refine ⟨if_pos rfl,?_⟩
    intro h
    have n : i ≠ 0 := fun e => h (.inl e)
    have outside : d.routeLimit t < d.distance i 0 + d.distance 0 i := by
      have neg : ¬mobile d t i := fun q => h ((ranges ok t i).mp q).2
      exact lt_of_not_ge fun q => neg ⟨fun e => n (Fin.ext e),q⟩
    have z := r t i ⟨fun e => n (Fin.ext e),outside⟩
    refine ⟨z.1,?_⟩
    intro j
    by_cases eq : i = j
    · subst j; simp [decode]
    · simp [decode,eq,Ne.symm eq,(z.2 j eq).1,(z.2 j eq).2]
  · intro t
    exact ⟨(g t).1,(g t).2.trans (dist d x t)⟩
  · exact (firstWeek x).symm.le.trans week
  · intro t i n
    exact (node d x t i).mp (b t i (fun e => n (Fin.ext e)))
  · intro t i n
    have ne : i.castSucc ≠ lab p := by
      intro eq
      have e : i.val = p.clinics+1 := congrArg Fin.val eq
      omega
    have z := c t i.castSucc ⟨fun e => n (Fin.ext e),ne⟩
    simp only [decode,if_neg ne,if_neg (Ne.symm ne)]
    exact z
  · intro t i h
    have neg : ¬mobile d t i := by rw [ranges ok];tauto
    simp only [decode,if_neg neg,and_self]
  · intro t i n insideI
    have m := (ranges ok t i).mpr ⟨n,insideI⟩
    simp only [decode,if_pos m]
    exact bd t i m
  · intro t i j ni nj diff hi hj
    have u := (ranges ok t i).mpr ⟨ni,hi⟩
    have v := (ranges ok t j).mpr ⟨nj,hj⟩
    simp only [decode,if_pos u,if_pos v,if_neg diff]
    exact mt t i j ⟨u,v,diff⟩
  · intro i a t
    have hh := (sh i a (shipPrev a) rfl t).2
    simp only [prev] at hh
    exact hh
  · intro i a t
    exact (pr i a (processPrev a) rfl t).2.trans (add_comm _ _)
  · intro i k t
    have z := st i k t
    simp only [prev] at z
    exact z
  · intro i k t
    change 0 ≤ x.flow i k t
    have z0 : 0 ≤ x.flow i 0 t := (ar i t).symm ▸ ok.2.2.2.2.2.1 i t
    have ev (u : Fin 4) := (sh i u (shipPrev u) rfl t).1
    have od (u : Fin 3) := (pr i u (processPrev u) rfl t).1
    fin_cases k
    · exact z0
    · exact ev 0
    · exact od 0
    · exact ev 1
    · exact od 1
    · exact ev 2
    · exact od 2
    · exact ev 3

theorem recover {d : Input p} (ok : (model p).accepts d) (x : Plan p)
    (hx : (model p).feasible d x) : (submitted p).feasible d x := by
  have eq := closed ok x hx
  rcases hx with ⟨loops,g,bud,week,a,b,c,_,bd,mt,ar,sh,pr,st,nn⟩
  refine ⟨?_,?_,?_,?_,?_,bud,?_,?_,?_,ar,?_,?_,?_⟩
  · intro t
    apply (depot d x t).mpr
    rw [eq]
    exact a t
  · intro t i n
    apply (node d x t i).mpr
    rw [eq]
    exact b t i (fun e => n (congrArg Fin.val e))
  · dsimp only
    rintro t i ⟨n,ne⟩
    have lt : i.val < p.clinics+1 := by
      have z : i.val ≠ p.clinics+1 := fun e => ne (Fin.ext e)
      have h : i.val < p.clinics+2 := i.isLt
      omega
    let j : Source p := ⟨i.val,lt⟩
    have e : j.castSucc = i := Fin.ext rfl
    have z := c t j (fun h => n (congrArg Fin.val h))
    rw [e] at z
    exact z
  · rintro t i ⟨n,far⟩
    have no : ¬inside d t i :=
      fun h => not_le.mpr far (((ranges ok t i).mpr ⟨fun e => n (congrArg Fin.val e),h⟩).2)
    have z := (loops t i).2 no
    exact ⟨z.1,fun j _ => z.2 j⟩
  · intro t
    have ds := dist d x t
    rw [eq] at ds
    exact ⟨(g t).1,(g t).2.trans ds.symm⟩
  · exact (firstWeek x).le.trans week
  · intro t i h
    exact (bd t i ((ranges ok t i).mp h).1 ((ranges ok t i).mp h).2)
  · dsimp only
    rintro t i j ⟨u,v,n⟩
    have ui := (ranges ok t i).mp u
    have vj := (ranges ok t j).mp v
    exact mt t i j ui.1 vj.1 n ui.2 vj.2
  · intro i k t
    simp only [prev]
    exact st i k t
  · intro i u k h t
    have e : k = shipPrev u := Fin.ext h
    subst k
    simp only [prev]
    exact ⟨nn i _ t,sh i u t⟩
  · intro i u k h t
    have e : k = processPrev u := Fin.ext h
    subst k
    exact ⟨nn i _ t,(pr i u t).trans (add_comm _ _)⟩

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun d x => decode d x}

theorem value (d : Input p) (x : Plan p) :
    (model p).value d (decode d x) = (submitted p).value d x := by
  dsimp only [model,decode,submitted]
  simp only [Nat.cast_add,Nat.cast_one]

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    have e := closed ok x hx
    have fee := value d x
    rw [e] at fee
    exact ⟨x,recover ok x hx,e,fee.symm⟩
  · intro d ok x hx
    exact ⟨decode d x,project ok x hx,rfl,value d x⟩
end
end Dispatch
#print axioms Dispatch.separation
#print axioms Dispatch.retain
#print axioms Dispatch.prev
#print axioms Dispatch.countVisit
#print axioms Dispatch.project
#print axioms Dispatch.recover
#print axioms Dispatch.value
#print axioms Dispatch.operational
