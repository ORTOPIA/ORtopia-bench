import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private bit atPosition patientPresent served weightedService scheduledValue from WholeReference
open scoped BigOperators
namespace AppointmentSlots
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


def mark (b : Bool) : Nat := if b then 1 else 0
theorem atMost (b : Bool) : mark b ≤ 1 := by cases b <;> decide
theorem realMark (b : Bool) : (mark b : ℝ) = bit b := by cases b <;> simp [mark,bit]
theorem exactly (a b : Nat) : a = b ↔ (a:ℝ) = (b:ℝ) := by simp
theorem atMostNat (a b : Nat) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := by simp
theorem chooseMark (b : Bool) : (if b then 1 else 0 : Nat) = mark b := rfl
theorem chooseBit (b : Bool) : (if b then 1 else 0 : ℝ) = bit b := rfl
theorem bitNN (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]
theorem bitLe (b : Bool) : bit b ≤ 1 := by cases b <;> norm_num [bit]
theorem castIf (P : Prop) [Decidable P] (a b : Nat) :
    ((if P then a else b : Nat) : ℝ) = if P then (a:ℝ) else (b:ℝ) := by split <;> rfl
theorem castSlot (i : I p) : i.castSucc.val = i.val := rfl
theorem lastSlot (p : Parameter) : (Fin.last p).val = p := rfl

def pad {α : Type} [Zero α] (f : I p → α) (i : B p) : α :=
  if h : i.val < p then f ⟨i.val,h⟩ else 0
theorem padSlot {α : Type} [Zero α] (f : I p → α) (i : I p) :
    pad f i.castSucc = f i := by simp [pad,castSlot]
theorem padLast {α : Type} [Zero α] (f : I p → α) :
    pad f (Fin.last p) = 0 := by simp [pad,lastSlot]
theorem interior {P : B p → Prop} (i : B p) (hi : i.val < p)
    (h : ∀ j : I p, P j.castSucc) : P i := h ⟨i.val,hi⟩

def prev (f : B p → ℝ) (i : B p) : ℝ :=
  ∑ j : B p, if j.val + 1 = i.val then f j else 0
theorem initial (f : B p → ℝ) : prev f 0 = 0 := by simp [prev]
theorem after (f : B p → ℝ) (i : I p) : prev f i.succ = f i.castSucc := by
  have e : ∀ j : B p, j.val+1 = i.succ.val ↔ j = i.castSucc := by
    intro j
    rw [Fin.val_succ,Nat.add_right_cancel_iff,←castSlot i, Fin.val_inj]
  simp only [prev,e,Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem recover (f : B p → ℝ) (h : f 0 = 0) :
    prev (pad (fun i : I p => f i.succ)) = f := by
  funext i
  cases i using Fin.cases with
  | zero => rw [initial,h]
  | succ i => rw [after,padSlot]

-- Reindex only fields read by the problem. Inactive thresholds in the
-- reference are completed canonically and play no role in waiting bounds.
def restore (d : Input p) (x : Plan p) : Plan p :=
  {x with complete := fun b => prev (x.complete b)
          threshold := fun i l => if d.showups ≤ i.val-l.val then x.threshold l i else 0
          remainder := fun i l h => if d.showups ≤ i.val-l.val then x.remainder l i h
            else scheduledValue x h d.duration}

def unshift (x : Plan p) : Plan p :=
  {x with complete := fun b => pad (fun i : I p => x.complete b i.succ)
          threshold := fun i l => x.threshold l i
          remainder := fun i l h => x.remainder l i h}

def pack (d : Input p) (x : Plan p) : (submitted p).Raw d :=
  (unshift x,
   (fun i j => pad (fun i : I p => mark (x.assigned i j)) i),
   (fun b i j => pad (fun i : I p => mark (x.attends b i j)) i),
   (fun b => pad (fun i : I p => mark (x.branch b i))),
   (fun b i l => pad (fun i : I p => mark (x.breakpoint b i l)) i),
   (fun l i => pad (fun l => pad (fun i => x.threshold i l) i) l),
   (fun l i h => pad (fun l => pad (fun i => pad (fun h => x.remainder i l h) h) i) l))

theorem isZero {n : Nat} (f : Fin n → ℝ) (nn : ∀ i, 0 ≤ f i)
    (h : ∑ i, f i = 0) (i : Fin n) : f i = 0 := by
  apply le_antisymm _ (nn i)
  rw [←h]
  exact Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)

theorem ident {n : Nat} (f g : Fin n → ℝ) (hf : ∑ i, f i = 1)
    (hg : ∑ i, g i = 1) (le : ∀ i, f i ≤ g i) (i : Fin n) : g i ≤ f i := by
  have h := isZero (fun j => g j - f j) (fun j => sub_nonneg.mpr (le j))
    (by rw [Finset.sum_sub_distrib,hg,hf,sub_self]) i
  exact (sub_eq_zero.mp h).le

theorem strength (x : Plan p) (b : B p) (i j : I p)
    (early : (∑ l : B p, if l.val < i.val then bit (x.breakpoint b i l) else 0) = 0)
    (late : (∑ l : B p, if i.val ≤ l.val then bit (x.breakpoint b i l) else 0) = 1)
    (pat : ∑ l, bit (x.patientBreak b j l) = 1)
    (lb : ∀ l,-1 + bit (x.assigned i j) + bit (x.breakpoint b i l) ≤ bit (x.patientBreak b j l))
    (l : B p) : bit (x.patientBreak b j l) ≤ 1 - bit (x.assigned i j) + bit (x.breakpoint b i l) := by
  cases a : x.assigned i j with
  | false =>
    have h := bitLe (x.patientBreak b j l)
    have k := bitNN (x.breakpoint b i l)
    rw [show bit false = 0 from rfl]
    linarith
  | true =>
    have e : ∑ l, bit (x.breakpoint b i l) = 1 := by
      rw [← zero_add (1:ℝ), ← early, ← late, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rcases lt_or_ge k.val i.val with h|h
      · simp [h,not_le.mpr h]
      · simp [h,not_lt.mpr h]
    simp only [a,show bit true = 1 from rfl, show (-1:ℝ) + 1 = 0 by norm_num,zero_add] at lb
    rw [show bit true = 1 from rfl,sub_self,zero_add]
    exact ident _ _ e pat lb l

theorem wService (d : Input p) (x : Plan p) (b : B p) (j : I p) :
    d.duration j * (∑ l, d.idleCost l * bit (x.patientBreak b j l)) = weightedService d x b j := by
  rw [mul_comm, Finset.sum_mul]
  rfl
theorem seg {f : B p → ℝ} {g : I p → ℝ} (l i : I p) (h : ∀ j : I p, f j.castSucc = g j) :
    (∑ j : B p, if j.val ≥ l.val ∧ j.val < i.val then f j else 0) =
    (∑ j : I p, if l ≤ j ∧ j < i then g j else 0) := by
  rw [Fin.sum_univ_castSucc]
  simp only [lastSlot,show ¬ p < i.val from not_lt.mpr i.isLt.le,and_false,if_false,add_zero,h]
  rfl

theorem tail {f : B p → ℝ} {g : I p → ℝ} (i : I p) (h : ∀ j : I p, f j.castSucc = g j) :
    (∑ j : B p, if j.val ≥ i.val ∧ j.val < p then f j else 0) =
    (∑ j : I p, if i ≤ j then g j else 0) := by
  rw [Fin.sum_univ_castSucc]
  have ht : ∀ j : I p, j.castSucc.val < p := fun j => j.isLt
  simp only [ht, lastSlot,lt_self_iff_false,and_false,if_false,add_zero,h,and_true]
  rfl

theorem dec (d : Input p) (hd : 1 ≤ d.showups) :
    ((↑(d.showups - 1)) : ℝ) = (d.showups : ℝ) - 1 := by rw [Nat.cast_sub hd,Nat.cast_one]

theorem within (l i : I p) (h : l < i) : l.val < i.val := h
theorem leftSum (a b c : ℝ) : a + b - c = a - c + b := by ring
theorem leftSum2 (a b c d : ℝ) : a + b + c - d = a - d + b + c := by ring

theorem forward (d : Input p) (ok : (model p).accepts d) (hd : 1 ≤ d.showups)
    (r : (submitted p).Raw d) (hr : (submitted p).feasible d r) :
    (model p).feasible d (restore d ((submitted p).observe d r)) := by
  rcases r with ⟨x,A,L,Z,G,T,R⟩
  dsimp only [submitted] at hr
  rcases hr with ⟨ha,hl,hz,hg,ht,hr,_,_,_,_,_,_,ap,a0,an,co,ga,ot,tn,rn,rows,cols,
    aZero,lam,nlam,late,early,c1,c2,c3,c4,gap,over,gl,ge,gz,g1,g2,pb,p1,_,w1,w2,w3,w4,w5,sht,al,lng,cost⟩
  have ae (j : I p) : A (Fin.last p) j = 0 := aZero _ j rfl
  have le (b : B p) (j : I p) : L b (Fin.last p) j = 0 :=
    Nat.eq_zero_of_le_zero ((lam b _ j).trans (ae j).le)
  have serv (b : B p) (i : I p) :
      (∑ j, d.duration j * ↑(L b i.castSucc j)) = served d x b i := by
    simp only [hl,chooseMark,realMark,served,mul_comm]
  have sch (v : I p → ℝ) (i : I p) :
      (∑ j, v j * ↑(A i.castSucc j)) = scheduledValue x i v := by
    simp only [ha,chooseMark,realMark,scheduledValue,mul_comm]
  have present (b : B p) (j : I p) :
      ((↑(∑ i : B p, L b i j)) : ℝ) = patientPresent x b j := by
    simp only [Fin.sum_univ_castSucc,le,add_zero,Nat.cast_sum,hl,chooseMark,realMark,patientPresent]
  have bp (b : B p) (i : I p) (l : B p) : (↑(G b i.castSucc l) : ℝ) = bit (x.breakpoint b i l) := by
    simp only [hg,chooseMark,realMark]
  dsimp only [submitted, model,restore]
  refine ⟨fun b => ⟨cost b,initial _,ot b⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,a0 _ rfl,an _ rfl,ap⟩
  · intro b i
    refine ⟨gap b i,ga b i,?_⟩
    cases i using Fin.cases with
    | zero => rw [initial]
    | succ i => rw [after]; exact co _ _
  · intro b i
    have h1 := c1 b i.castSucc i.isLt
    have h2 := c2 b i.castSucc i.isLt
    have h3 := c3 b i.castSucc i.isLt
    have h4 := c4 b i.castSucc i.isLt
    rw [after]
    simp only [serv,hz,chooseMark,realMark] at h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  · intro b
    have h := over b.castSucc b.isLt
    simp only [castSlot] at h
    rw [tail b (serv b.castSucc)] at h
    exact h
  · intro b i j
    have h := (atMostNat _ _).mp (lam b i.castSucc j)
    simp only [ha,hl,chooseMark,realMark] at h
    exact h
  · intro b
    have h := (exactly _ _).mp (nlam b)
    simp only [Fin.sum_univ_castSucc,le,Finset.sum_const_zero,add_zero,Nat.cast_sum,hl,chooseMark,realMark] at h
    exact h
  · intro b i
    constructor
    · intro hb hi
      have h := (exactly _ _).mp (late b i.castSucc ⟨Nat.sub_le_iff_le_add.mpr hb,i.isLt,hi⟩)
      simp only [Nat.cast_sum,hl,chooseMark,realMark,Nat.cast_one] at h
      exact h
    · intro hb hi
      have h := (exactly _ _).mp (early b i.castSucc ⟨not_le.mp (mt Nat.sub_le_iff_le_add.mp (not_le.mpr hb)),hi⟩)
      simp only [Nat.cast_sum,hl,chooseMark,realMark,Nat.cast_zero] at h
      exact h
  · intro b j k
    have h1 := (atMostNat _ _).mp (w1 b j k)
    have h2 := w2 b j k
    have h3 := w3 b j k
    simp only [chooseMark,realMark,present,chooseBit] at h1 h2 h3
    refine ⟨h3,h2,h1,?_,fun hh => w5 b j k (not_le.mp (mt Nat.sub_le_iff_le_add.mp (not_le.mpr hh)))⟩
    intro hb
    have h := w4 b j k (Nat.sub_le_iff_le_add.mpr hb)
    simp only [chooseBit,wService] at h
    exact h
  · intro b i l
    have h1 := g1 b i.castSucc l.castSucc l.isLt
    have h2 := g2 b i.castSucc l.castSucc l.isLt
    simp only [castSlot,bp] at h1 h2
    rw [seg (g := fun j => x.gap b j.castSucc) i l (fun j => rfl)] at h2
    exact ⟨h1,h2⟩
  · intro b i
    constructor
    · apply Finset.sum_eq_zero
      intro l _
      by_cases h : l.val < i.val
      · rw [if_pos h]
        have hh := ge b i.castSucc l h
        have he := bp b i l
        rw [hh,Nat.cast_zero] at he
        exact he.symm
      · rw [if_neg h]
    · have h := (exactly _ _).mp (gl b i.castSucc i.isLt)
      simp only [Nat.cast_sum,castIf,bp,Nat.cast_zero,Nat.cast_one] at h
      exact h
  · intro b i j l
    have h := p1 b i.castSucc j l
    simp only [chooseBit,ha,chooseMark,realMark,bp] at h
    rwa [show -1 + bit (x.assigned i j) + bit (x.breakpoint b i l) =
      bit (x.assigned i j) + bit (x.breakpoint b i l) - 1 from by ring]
  · intro i l hil
    have hli := within l i hil
    constructor
    · intro dist
      have h := sht l.castSucc i.castSucc (by simp only [castSlot]; exact ⟨by omega,by omega,i.isLt⟩)
      simp only [castSlot,sch] at h
      rw [seg l i (fun j => sch d.duration j), leftSum] at h
      exact h
    · intro dist
      have h := lng l.castSucc i.castSucc (by simp only [castSlot]; exact ⟨by omega,i.isLt⟩)
      have use : d.showups ≤ i.val - l.val := by omega
      simp only [castSlot,sch,ht,dec d hd] at h
      rw [seg (g := x.remainder l i) l i (fun j => hr l i j),leftSum2] at h
      simp only [use,if_true]
      exact h
  · intro i l h
    by_cases use : d.showups ≤ i.val - l.val
    · have e := al l.castSucc i.castSucc h.castSucc ⟨use,i.isLt,h.isLt⟩
      simp only [ht,hr,sch] at e
      simp only [use,if_true]
      exact ⟨e,ht l i ▸ tn l.castSucc i.castSucc,hr l i h ▸ rn l.castSucc i.castSucc h.castSucc⟩
    · simp only [use,if_false,zero_add]
      have nn : 0 ≤ scheduledValue x h d.duration :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (bitNN _) (ok.2.2.2.2.2.2 j).1)
      exact ⟨le_rfl,le_rfl,nn⟩
  · intro i
    have h := (exactly _ _).mp (rows i.castSucc i.isLt)
    simp only [Nat.cast_sum,ha,chooseMark,realMark,Nat.cast_one] at h
    exact h
  · intro j
    have h := (exactly _ _).mp (cols j)
    simp only [Fin.sum_univ_castSucc,ae,add_zero,Nat.cast_sum,ha,chooseMark,realMark,Nat.cast_one] at h
    exact h
  · intro b j
    have h := (exactly _ _).mp (pb b j)
    simp only [Nat.cast_sum,chooseMark,realMark,Nat.cast_one] at h
    exact h
theorem padNN (v : I p → ℝ) (h : ∀ i, 0 ≤ v i) (i : B p) : 0 ≤ pad v i := by
  unfold pad
  split
  · exact h _
  · exact le_rfl
theorem padOne (v : I p → Bool) (i : B p) : pad (fun j => mark (v j)) i ≤ 1 := by
  unfold pad
  split
  · exact atMost _
  · decide

theorem backward (d : Input p) (ok : (model p).accepts d) (hd : 1 ≤ d.showups)
    (x : Plan p) (hx : (model p).feasible d x) :
    (submitted p).feasible d (pack d x) := by
  dsimp only [model] at hx
  rcases hx with ⟨cost,gap,co,ot,lam,ns,tailReq,comp,bp,br,pb,wait,alpha,rows,cols,pbn,a0,an,ap⟩
  have serv (b : B p) (i : I p) :
      (∑ j, d.duration j * ↑(mark (x.attends b i j))) = served d x b i := by
    simp only [realMark,served,mul_comm]
  have sch (v : I p → ℝ) (i : I p) :
      (∑ j, v j * ↑(mark (x.assigned i j))) = scheduledValue x i v := by
    simp only [realMark,scheduledValue,mul_comm]
  have present (b : B p) (j : I p) :
      ((↑(∑ i : B p, pad (fun i : I p => mark (x.attends b i j)) i)) : ℝ) = patientPresent x b j := by
    simp only [Fin.sum_univ_castSucc,padSlot,padLast,add_zero,Nat.cast_sum,realMark,patientPresent]
  have prior (b i : B p) :
      (∑ j : B p, if j.val + 1 = i.val then pad (fun j : I p => x.complete b j.succ) j else 0) =
        x.complete b i := congrFun (recover _ (cost b).2.1) i
  have splitSlot (i : B p) : i.val < p → ∃ j : I p, i = j.castSucc :=
    fun h => ⟨⟨i.val,h⟩,rfl⟩
  have each (i : B p) : i = Fin.last p ∨ ∃ j : I p, i = j.castSucc := by
    by_cases h : i.val < p
    · right; exact splitSlot i h
    · left; exact Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (not_lt.mp h))
  have sign (i l : I p) : 0 ≤ x.threshold i l := (alpha i l i).2.1
  dsimp only [submitted,pack,unshift]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ap,?_,?_,?_,fun b i => (gap b i).2.1,
    fun b => (cost b).2.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun b => (cost b).1⟩
  · simp only [padSlot,chooseMark]; intros; trivial
  · simp only [padSlot,chooseMark]; intros; trivial
  · simp only [padSlot,chooseMark]; intros; trivial
  · simp only [padSlot,chooseMark]; intros; trivial
  · simp only [padSlot]; intros; trivial
  · simp only [padSlot]; intros; trivial
  · exact fun i j => padOne (fun i => x.assigned i j) i
  · exact fun b i j => padOne (fun i => x.attends b i j) i
  · exact fun b i => padOne (x.branch b) i
  · exact fun b i l => padOne (fun i => x.breakpoint b i l) i
  · exact fun b j l => atMost (x.patientBreak b j l)
  · exact fun b j k => atMost (x.compare b j k)
  · intro i h
    rw [show i = 0 from Fin.ext h,a0]
  · intro i h
    rw [show i = Fin.last p from Fin.ext h,an]
  · exact fun b i => padNN _ (fun j => (gap b j.succ).2.2) i
  · intro l i
    exact padNN _ (fun t => padNN _ (fun u => sign u t) i) l
  · intro l i h
    exact padNN _ (fun t => padNN _ (fun u => padNN _ (fun v => (alpha u t v).2.2) h) i) l
  · intro i hi
    obtain ⟨i,rfl⟩ := splitSlot i hi
    rw [exactly]
    simp only [padSlot,Nat.cast_sum,realMark,Nat.cast_one]
    exact rows i
  · intro j
    rw [exactly]
    simp only [Fin.sum_univ_castSucc,padSlot,padLast,add_zero,Nat.cast_sum,realMark,Nat.cast_one]
    exact cols j
  · intro i j hi
    rw [show i = Fin.last p from Fin.ext hi,padLast]
  · intro b i j
    rcases each i with rfl|⟨i,rfl⟩
    · rw [padLast,padLast]
    · rw [atMostNat,padSlot,padSlot,realMark,realMark]
      exact lam b i j
  · intro b
    rw [exactly]
    simp only [Fin.sum_univ_castSucc,padSlot,padLast,Finset.sum_const_zero,add_zero,Nat.cast_sum,realMark]
    exact ns b
  · rintro b i ⟨h,hi,e⟩
    obtain ⟨i,rfl⟩ := splitSlot i hi
    rw [exactly]
    simp only [padSlot,Nat.cast_sum,realMark,Nat.cast_one]
    exact (tailReq b i).1 (Nat.sub_le_iff_le_add.mp h) e
  · rintro b i ⟨h,e⟩
    obtain ⟨i,rfl⟩ := splitSlot i (lt_of_lt_of_le e (Nat.le_of_lt_succ b.isLt))
    rw [exactly]
    simp only [padSlot,Nat.cast_sum,realMark,Nat.cast_zero]
    exact (tailReq b i).2 (not_le.mp (mt Nat.sub_le_iff_le_add.mpr (not_le.mpr h))) e
  · intro b i hi
    obtain ⟨i,rfl⟩ := splitSlot i hi
    simp only [padSlot,serv]
    exact (co b i).1
  · intro b i hi
    obtain ⟨i,rfl⟩ := splitSlot i hi
    simp only [prior,padSlot,serv]
    exact (co b i).2.1
  · intro b i hi
    obtain ⟨i,rfl⟩ := splitSlot i hi
    simp only [padSlot,serv]
    rw [realMark]
    exact (co b i).2.2.1
  · intro b i hi
    obtain ⟨i,rfl⟩ := splitSlot i hi
    simp only [prior,padSlot,serv]
    rw [realMark]
    exact (co b i).2.2.2
  · intro b i
    rw [prior]
    exact (gap b i).1
  · intro b hb
    obtain ⟨b,rfl⟩ := splitSlot b hb
    simp only [castSlot]
    rw [tail (g := served d x b.castSucc) b (by intro j; simp only [padSlot,serv])]
    exact ot b
  · intro b i hi
    obtain ⟨i,rfl⟩ := splitSlot i hi
    rw [exactly]
    simp only [padSlot,Nat.cast_sum,castIf,realMark,Nat.cast_zero,Nat.cast_one]
    exact (br b i).2
  · intro b i l h
    rcases each i with rfl|⟨i,rfl⟩
    · rw [padLast]
    · have he := isZero (fun l : B p => if l.val < i.val then bit (x.breakpoint b i l) else 0)
        (by intro k; dsimp only; split; exact bitNN _; exact le_rfl) (br b i).1 l
      rw [if_pos (show l.val < i.val from h)] at he
      rw [padSlot,exactly,realMark,Nat.cast_zero,he]
  · intro b i l h
    rw [show i = Fin.last p from Fin.ext h,padLast]
  · intro b i l hl
    obtain ⟨l,rfl⟩ := splitSlot l hl
    rcases each i with rfl|⟨i,rfl⟩
    · rw [padLast,Nat.cast_zero]
      exact mul_nonneg ok.2.2.2.1.le (gap b _).2.1
    · rw [padSlot,realMark]
      exact (bp b i l).1
  · intro b i l hl
    obtain ⟨l,rfl⟩ := splitSlot l hl
    rcases each i with rfl|⟨i,rfl⟩
    · have empty : ∀ k : B p, ¬(k.val ≥ p ∧ k.val < l.val) :=
        fun k h => (not_lt.mpr (h.1.trans' l.isLt.le)) h.2
      simp only [lastSlot,castSlot,empty,if_false,Finset.sum_const_zero,padLast,Nat.cast_zero,sub_zero,mul_one]
      exact ok.2.2.1
    · simp only [padSlot,realMark,castSlot]
      rw [seg (g := fun j => x.gap b j.castSucc) i l (fun j => rfl)]
      exact (bp b i l).2
  · intro b j
    rw [exactly]
    simp only [Nat.cast_sum,chooseMark,realMark,Nat.cast_one]
    exact pbn b j
  · intro b i j l
    rcases each i with rfl|⟨i,rfl⟩
    · simp only [padLast,Nat.cast_zero,chooseBit]
      exact le_trans (by norm_num : (0:ℝ)+0-1 ≤ 0) (bitNN _)
    · simp only [padSlot,realMark,chooseBit]
      rw [show bit (x.assigned i j) + bit (x.breakpoint b i l) - 1 =
        -1 + bit (x.assigned i j) + bit (x.breakpoint b i l) from by ring]
      exact pb b i j l
  · intro b i j l
    rcases each i with rfl|⟨i,rfl⟩
    · simp only [padLast,Nat.cast_zero,chooseBit,sub_zero,add_zero]
      exact bitLe _
    · simp only [padSlot,realMark,chooseBit]
      exact strength x b i j (br b i).1 (br b i).2 (pbn b j) (pb b i j) l
  · intro b j k
    rw [atMostNat,chooseMark,realMark,present]
    exact (comp b j k).2.2.1
  · intro b j k
    rw [chooseBit,present]
    exact (comp b j k).2.1
  · intro b j k
    rw [chooseBit,present,present]
    exact (comp b j k).1
  · intro b j k h
    simp only [chooseBit,wService]
    exact (comp b j k).2.2.2.1 (Nat.sub_le_iff_le_add.mp h)
  · intro b j k h
    exact (comp b j k).2.2.2.2 (not_le.mp (mt Nat.sub_le_iff_le_add.mpr (not_le.mpr h)))
  · rintro l i ⟨hdist,short,hi⟩
    obtain ⟨i,rfl⟩ := splitSlot i hi
    rw [castSlot] at hdist short
    have hli : l.val < i.val := by omega
    obtain ⟨l,rfl⟩ := splitSlot l (hli.trans i.isLt)
    simp only [castSlot,padSlot,sch]
    rw [seg (g := fun j => scheduledValue x j d.duration) l i (by intro j; simp only [padSlot,sch]),leftSum]
    exact (wait i l hli).1 (by rw [castSlot] at short; omega)
  · rintro l i h ⟨dist,hi,hh⟩
    obtain ⟨i,rfl⟩ := splitSlot i hi
    obtain ⟨h,rfl⟩ := splitSlot h hh
    rw [castSlot] at dist
    have hli : l.val < i.val := by omega
    obtain ⟨l,rfl⟩ := splitSlot l (hli.trans i.isLt)
    simp only [padSlot,sch]
    exact (alpha i l h).1
  · rintro l i ⟨dist,hi⟩
    obtain ⟨i,rfl⟩ := splitSlot i hi
    rw [castSlot] at dist
    have hli : l.val < i.val := by omega
    obtain ⟨l,rfl⟩ := splitSlot l (hli.trans i.isLt)
    simp only [castSlot,padSlot,sch,dec d hd]
    rw [seg (g := x.remainder i l) l i (by intro j; rw [padSlot]),leftSum2]
    exact (wait i l hli).2 (by rw [castSlot] at dist; omega)
def visible (d : Input p) (x : Plan p) : Plan p :=
  {x with threshold := fun i l => if d.showups ≤ i.val-l.val then x.threshold i l else 0
          remainder := fun i l h => if d.showups ≤ i.val-l.val then x.remainder i l h
            else scheduledValue x h d.duration}

theorem roundTrip (d : Input p) (x : Plan p) (hx : (model p).feasible d x) :
    restore d ((submitted p).observe d (pack d x)) = visible d x := by
  have e : (fun b => prev (pad (fun i : I p => x.complete b i.succ))) = x.complete :=
    funext fun b => recover _ (hx.1 b).2.1
  dsimp only [submitted,pack,restore,unshift,visible,scheduledValue]
  rw [e]

theorem canonical (d : Input p) (x : Plan p) : visible d (restore d x) = restore d x := by
  dsimp only [visible,restore,scheduledValue]
  congr 1
  · funext i l
    split <;> simp_all
  · funext i l h
    split <;> simp_all

-- The original manuscript requires 1 <= k <= n and L > 0. The proof
-- also works for zero horizon, without changing the model in any way.
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ 1 ≤ d.showups
                observe := visible}
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun d x => restore d ((submitted p).observe d x)}

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨pack d x,backward d ok.1 ok.2 x hx,roundTrip d x hx,rfl⟩
  · intro d ok r hr
    exact ⟨restore d ((submitted p).observe d r),forward d ok.1 ok.2 r hr,canonical d _,rfl⟩

theorem pointwise (d : Input p) (ok : (model p).accepts d) (hd : 1 ≤ d.showups)
    (x : Plan p) (v : Value p) :
    Reachable (refGraph p) d x v ↔ Reachable (candGraph p) d x v :=
  (operational p).2 d ⟨ok,hd⟩ x v

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := 1
  let d : Input p := ⟨1, 1, 1, fun _ => 1, 1, fun _ => 1, fun _ => 1⟩
  let x : Plan p := ⟨0, fun _ _ => true, fun i => (i.val : ℝ), fun _ i => (i.val : ℝ),
    fun _ _ => 0, fun _ => 0, fun _ _ => false, fun _ _ _ => true, fun _ _ _ => false,
    fun _ _ l => decide (l.val = 1), fun _ _ l => decide (l.val = 1), fun _ _ => 1, fun _ _ _ => 0⟩
  refine refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · norm_num [p,d,model]
  · dsimp only [p,d,x,model]
    norm_num [bit, atPosition, patientPresent, served, weightedService, scheduledValue,
      Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,castSlot,Fin.val_zero,Fin.val_succ,lastSlot,B,I]
    all_goals decide
  · rintro ⟨⟨y,z⟩,hy,hp,hv⟩
    change y = x at hp
    subst y
    dsimp only [submitted] at hy
    rcases hy with ⟨_,link,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,bound,_⟩
    have bad := bound 0 (Fin.castSucc (0 : Fin p)) (by decide)
    simp only [link] at bad
    norm_num [x,d,p,Fin.sum_univ_succ,Fin.sum_univ_zero,castSlot] at bad
end
end AppointmentSlots
#print axioms AppointmentSlots.initial
#print axioms AppointmentSlots.after
#print axioms AppointmentSlots.recover
#print axioms AppointmentSlots.strength
#print axioms AppointmentSlots.wService
#print axioms AppointmentSlots.seg
#print axioms AppointmentSlots.tail
#print axioms AppointmentSlots.forward
#print axioms AppointmentSlots.backward
#print axioms AppointmentSlots.roundTrip
#print axioms AppointmentSlots.canonical
#print axioms AppointmentSlots.operational
#print axioms AppointmentSlots.pointwise
#print axioms AppointmentSlots.separation
