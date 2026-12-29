import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open WholeReference
open scoped BigOperators
noncomputable section

def lab (p : Parameter) : V p := Fin.last (p.clinics+1)
def processPrev (a : Fin 3) : Stage := ⟨2*a.val+1,by omega⟩
def shipPrev (a : Fin 4) : Stage := ⟨2*a.val,by omega⟩
def bit (b : Bool) : ℝ := if b then 1 else 0
def inside {p : Parameter} (d : Input p) (t : T p) (i : V p) : Prop :=
  i = 0 ∨ 2 * d.distance 0 i ≤ d.routeLimit t
def morning {p : Parameter} (d : Input p) (x : Plan p) (i : Source p) (k : Stage) (t : T p) : ℝ :=
  if t.val = 0 then d.initial i k else
    x.stock i k ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩


def rows {p : Parameter} (d : Input p) (x : Plan p) : Prop :=

    (∀ t i, x.arc t i i = false ∧ (¬ inside d t i → x.visited t i = false ∧
      ∀ j, x.arc t i j = false ∧ x.arc t j i = false)) ∧
    (∀ t, 0 ≤ x.totalDistance t ∧ x.totalDistance t = ∑ i, ∑ j, d.distance i j * bit (x.arc t i j)) ∧
    (∑ t, x.totalDistance t) ≤ d.budget ∧
    (∑ t : T p, if t.val < 7 then x.totalDistance t else 0) ≤ d.firstWeekBudget ∧
    (∀ t, (∑ j, bit (x.arc t 0 j)) = (∑ j, bit (x.arc t j 0)) ∧
      (∑ j, bit (x.arc t 0 j)) ≤ (d.couriers t : ℝ) ∧
      (x.visited t 0 = true ↔ ∃ j, x.arc t 0 j = true)) ∧
    (∀ t i, i ≠ 0 → (∑ j, bit (x.arc t i j)) = bit (x.visited t i) ∧
      (∑ j, bit (x.arc t j i)) = bit (x.visited t i)) ∧
    (∀ t (i : Source p), i ≠ 0 → x.arc t i.castSucc (lab p) = false ∧ x.arc t (lab p) i.castSucc = false) ∧
    (∀ t i, (i = 0 ∨ ¬ inside d t i) → x.rank t i = 0 ∧ x.routeDistance t i = 0) ∧
    (∀ t i, i ≠ 0 → inside d t i → 0 ≤ x.rank t i ∧ x.rank t i ≤ (d.stops t : ℝ)-1 ∧
      d.distance i 0 ≤ x.routeDistance t i ∧ x.routeDistance t i ≤ d.routeLimit t - d.distance 0 i) ∧
    (∀ t i j, i ≠ 0 → j ≠ 0 → i ≠ j → inside d t i → inside d t j →
      1 - (d.stops t : ℝ)*(1-bit (x.arc t i j)) ≤ x.rank t j - x.rank t i ∧
      d.distance i j - d.routeLimit t*(1-bit (x.arc t i j)) ≤ x.routeDistance t j - x.routeDistance t i) ∧
    (∀ i t, x.flow i 0 t = d.arrivals i t) ∧
    (∀ i (a : Fin 4) t,
      let k := shipPrev a
      let z := bit (x.visited t (if a.val = 0 ∨ a.val = 3 then i.castSucc else lab p))
      x.flow i k.succ t ≤ d.bigM*z ∧ x.flow i k.succ t ≤ morning d x i k t ∧
      morning d x i k t - d.bigM*(1-z) ≤ x.flow i k.succ t) ∧
    (∀ i (a : Fin 3) t, x.flow i (processPrev a).succ t = d.historical i a t +
      ∑ u, if u ≤ t then d.alpha a u t * x.flow i (processPrev a).castSucc u else 0) ∧
    (∀ i k t, 0 ≤ x.stock i k t ∧ x.stock i k t = morning d x i k t + x.flow i k.castSucc t - x.flow i k.succ t) ∧
    (∀ i k t, 0 ≤ x.flow i k t)

def nb (b : Bool) : Nat := if b then 1 else 0
theorem cb (b : Bool) : ((if b then 1 else 0 : Nat) : ℝ) = bit b := by cases b <;> simp [bit]
theorem small (b : Bool) : nb b ≤ 1 := by cases b <;> simp [nb]
theorem scaled {n : Nat} (f : Fin n → Bool) :
    (↑(∑ i, nb (f i)) : ℝ) = ∑ i, bit (f i) := by
  simp only [Nat.cast_sum,nb,cb]
theorem oneBit {n : Nat} (f : Fin n → Bool) (b : Bool) :
    (∑ i, nb (f i)) = nb b ↔ (∑ i, bit (f i)) = bit b := by
  rw [← Nat.cast_inj (R:=ℝ),scaled]
  simp only [nb,cb]
theorem hub {n : Nat} (f : Fin n → Bool) (b : Bool) :
    ((∀ i, nb (f i) ≤ nb b) ∧ nb b ≤ ∑ i, nb (f i)) ↔ (b = true ↔ ∃ i, f i = true) := by
  constructor
  · rintro ⟨h,q⟩
    constructor
    · intro eb
      by_contra h'
      have hz : ∀ i, f i ≠ true := fun i hi => h' ⟨i,hi⟩
      simp [nb,hz,eb] at q
    · rintro ⟨i,hi⟩
      have ht := h i
      cases he : b <;> simp [nb,hi,he] at ht ⊢
  · intro h
    cases he : b
    · have hz : ∀ i, f i ≠ true := fun i hi => Bool.noConfusion (he.symm.trans (h.mpr ⟨i,hi⟩))
      simp [nb,hz]
    · obtain ⟨i,hi⟩ := h.mp he
      refine ⟨fun k => small _,?_⟩
      have hh := Finset.single_le_sum (f:=fun j => nb (f j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      simpa only [hi] using hh

theorem rankEq (n z : ℝ) : n*z-(n-1) = 1-n*(1-z) := by ring
theorem oddK (a : Fin 3) :
    (if a.val = 0 then (1:Fin 7) else if a.val = 1 then 3 else 5) = processPrev a := by
  have h := a.isLt
  rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with e|e|e <;>
    apply Fin.ext <;> norm_num [processPrev,e]
  all_goals decide
theorem toEven (k : Fin 7) (h : k.val=0 ∨ k.val=2 ∨ k.val=4 ∨ k.val=6) :
    ∃ a : Fin 4, shipPrev a = k := by
  rcases h with h|h|h|h
  · exact ⟨0,Fin.ext h.symm⟩
  · exact ⟨1,Fin.ext h.symm⟩
  · exact ⟨2,Fin.ext h.symm⟩
  · exact ⟨3,Fin.ext h.symm⟩
theorem fromEven (a : Fin 4) :
    (shipPrev a).val=0 ∨ (shipPrev a).val=2 ∨ (shipPrev a).val=4 ∨ (shipPrev a).val=6 := by
  change 2*a.val=0 ∨ 2*a.val=2 ∨ 2*a.val=4 ∨ 2*a.val=6
  omega
variable {p : Parameter} (d : Input p) (x : Plan p)
theorem ship (a : Fin 4) (i : Source p) (t : T p) :
    (↑(if (shipPrev a).val=0 ∨ (shipPrev a).val=6 then nb (x.visited t i.castSucc)
      else nb (x.visited t (Fin.last (p.clinics+1)))) : ℝ) =
      bit (x.visited t (if a.val=0 ∨ a.val=3 then i.castSucc else lab p)) := by
  have h : ((shipPrev a).val=0 ∨ (shipPrev a).val=6) ↔ (a.val=0 ∨ a.val=3) := by
    change (2*a.val=0 ∨ 2*a.val=6) ↔ _
    omega
  by_cases he : a.val=0 ∨ a.val=3
  · rw [if_pos (h.mpr he),if_pos he]; exact cb _
  · rw [if_neg (mt h.mp he),if_neg he]; exact cb _

theorem agree (hd : (model p).accepts d)
    (y : Source p → Stage → T p → ℝ) :
    (submitted p).feasible d (x,y) ↔ rows d x ∧ y = morning d x := by
  have sym (i : V p) := (hd.2.2.1 0 i).2.1
  have within (t : T p) (i : Source p) : inside d t i.succ ↔
      2 * d.distance i.succ 0 ≤ d.routeLimit t := by
    unfold inside
    rw [sym]
    simp [Fin.succ_ne_zero]
  have flow (i : Source p) (a : Fin 3) (t : T p) :
      (∑ u, if u ≤ t then d.alpha a u t * x.flow i (processPrev a).castSucc u else 0) =
        ∑ u, d.alpha a u t * x.flow i (processPrev a).castSucc u := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split
    · rfl
    · rename_i h
      rw [(hd.2.2.2.2.2.2.2.1 a u t).2.2 (lt_of_not_ge h),zero_mul]
  have base (t : T p) :
      ((∑ j, nb (x.arc t 0 j)) = ∑ j,nb (x.arc t j 0)) ∧
        (∑ j,nb (x.arc t 0 j)) ≤ d.couriers t ↔
      ((∑ j, bit (x.arc t 0 j)) = ∑ j,bit (x.arc t j 0)) ∧
        (∑ j,bit (x.arc t 0 j)) ≤ (d.couriers t:ℝ) := by
    rw [← Nat.cast_inj (R:=ℝ),← Nat.cast_le (α:=ℝ),scaled,scaled]
  unfold submitted rows
  simp only [div_one,cb,rankEq,oddK,flow]
  constructor
  · rintro ⟨_,diag,labE,h0,h1,deg,out,rank,zero,hub0,r1,r2,dist,⟨bud,wk⟩,init,next,bal,nn,sh,proc⟩
    have hy : y = morning d x := by
      funext i k t
      cases t using Fin.cases with
      | zero => exact (init i k).1
      | succ t => exact next i k t
    subst y
    refine ⟨⟨?_,fun t => (dist t).symm,bud,wk,?_,?_,?_,?_,?_,?_,
      fun i t => (bal i 0 t).2 rfl,?_,proc,
      fun i k t => ⟨(init i k).2 t,(bal i k t).1⟩,nn⟩,rfl⟩
    · intro t i
      refine ⟨diag i t,?_⟩
      intro h
      cases i using Fin.cases with
      | zero => exact (h (Or.inl rfl)).elim
      | succ i => exact out i t (lt_of_not_ge (fun e => h ((within t i).mpr e)))
    · intro t
      have hb := (base t).mp (h0 t)
      exact ⟨hb.1,hb.2,(hub (x.arc t 0) _).mp (h1 t)⟩
    · intro t i hi
      cases i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ i => exact ⟨(oneBit (x.arc t i.succ) _).mp (deg i t).2,
        (oneBit (fun j => x.arc t j i.succ) _).mp (deg i t).1⟩
    · exact fun t i h => labE i t (fun he => h (Fin.ext he))
    · intro t i hi
      cases i using Fin.cases with
      | zero => exact hub0 t
      | succ i =>
        exact zero i t (fun he => hi.elim (Fin.succ_ne_zero i) (fun h => h ((within t i).mpr he)))
    · intro t i hi he
      cases i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ i =>
        rw [sym]
        exact rank i t ((within t i).mp he)
    · intro t i j hi hj hne h g
      cases i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (hj rfl).elim
        | succ j =>
          have hh := And.intro (show i ≠ j from fun e => hne (congrArg Fin.succ e))
            (And.intro ((within t i).mp h) ((within t j).mp g))
          exact ⟨r1 i j t hh,r2 i j t hh⟩
    · intro i a t
      have hs := (sh i (shipPrev a) t (fromEven a)).2
      have e := ship x a i t
      unfold nb at e
      rw [e] at hs
      exact hs
  · rintro ⟨⟨arc,dist,bud,wk,dep,deg,labE,z,rank,bounds,arr,sh,process,stock,nn⟩,rfl⟩
    refine ⟨fun i j t => ⟨small _,small _⟩,fun i t => (arc t i).1,
      fun i t h => labE t i (fun he => h (congrArg Fin.val he)),
      fun t => (base t).mpr ⟨(dep t).1,(dep t).2.1⟩,fun t => (hub _ _).mpr (dep t).2.2,
      ?_,?_,?_,?_,fun t => z t 0 (Or.inl rfl),?_,?_,fun t => (dist t).symm,
      ⟨bud,wk⟩,fun i k => ⟨rfl,fun t => (stock i k t).1⟩,fun _ _ _ => rfl,
      ?_,nn,?_,process⟩
    · intro i t
      have h := deg t i.succ (Fin.succ_ne_zero _)
      exact ⟨(oneBit (fun j => x.arc t j i.succ) _).mpr h.2,(oneBit (x.arc t i.succ) _).mpr h.1⟩
    · intro i t h
      exact (arc t i.succ).2 (fun he => not_lt.mpr ((within t i).mp he) h)
    · intro i t h
      have hh := rank t i.succ (Fin.succ_ne_zero _) ((within t i).mpr h)
      rw [sym] at hh
      exact hh
    · intro i t h
      exact z t i.succ (Or.inr (fun he => h ((within t i).mp he)))
    · rintro i j t ⟨h,ha,hb⟩
      exact (bounds t _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
        (fun he => h (Fin.succ_inj.mp he)) ((within t i).mpr ha) ((within t j).mpr hb)).1
    · rintro i j t ⟨h,ha,hb⟩
      exact (bounds t _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
        (fun he => h (Fin.succ_inj.mp he)) ((within t i).mpr ha) ((within t j).mpr hb)).2
    · exact fun i k t => ⟨(stock i k t).2,fun _ => arr i t⟩
    · intro i k t h
      obtain ⟨a,rfl⟩ := toEven k h
      have hs := ship x a i t
      unfold nb at hs
      rw [hs]
      exact ⟨nn _ _ _,sh i a t⟩

theorem val (y : Source p → Stage → T p → ℝ) :
    (model p).value d x = (submitted p).value d (x,y) := by
  unfold model submitted
  simp only [Nat.cast_add,Nat.cast_one]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d hd x h
    exact ⟨(x,morning d x),(agree d x hd _).mpr ⟨h,rfl⟩,rfl,(val d x _).symm⟩
  · intro d hd x h
    exact ⟨x.1,((agree d x.1 hd x.2).mp h).1,rfl,val d x.1 x.2⟩

#print axioms verified
