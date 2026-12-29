import Submission
import PlanGraph
import Mathlib.Data.Set.Finite
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open WholeReference
open scoped BigOperators
noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0
def admissible {p : Parameter} (d : Input p) (n : Demand p) : Prop :=
  ∃ f : S p → ℝ, (∀ s, (n s : ℝ) = d.forecast s + f s * d.deviation s ∧ |f s| ≤ 1) ∧
    (∑ s, |f s|) ≤ d.budget
def low {p : Parameter} (d : Input p) (n : Demand p) (s : S p) : ℝ :=
  d.lowSlope * (n s : ℝ) + d.lowOffset s
def high {p : Parameter} (d : Input p) (n : Demand p) (s : S p) : ℝ :=
  d.highSlope * (n s : ℝ) + d.highOffset s
def validCall {p : Parameter} (d : Input p) (x : Plan p) (q : Call p) : Prop :=
  (∀ i s, bit (q i s) ≤ bit (x.onCall i)) ∧
  (∀ i j s, bit (q j s) ≤ bit (q i s) + 1 - bit (d.priority i j)) ∧
  (∀ i, (∑ s, bit (q i s)) ≤ 1)
def callCost {p : Parameter} (d : Input p) (x : Plan p) (q : Call p) : ℝ :=
  d.calledFee * (∑ i, ∑ s, bit (q i s)) +
  d.idleCallFee * ∑ i, (bit (x.onCall i) - ∑ s, bit (q i s))
def billCost {p : Parameter} (d : Input p) (x : Plan p) (q : Call p) (b : Bill p) : ℝ :=
  ∑ s, let hrs := ∑ i, (d.regularHours * bit (x.regular i s) + d.callHours * bit (q i s))
       d.overtime * max (b s - hrs) 0 + d.idleTime * max (hrs - b s) 0
-- The extrema are attained: the demand and call sets are finite and nonempty;
-- the continuous bill cost is optimized on a nonempty closed bounded box.
def maximumValue (s : Set ℝ) : ℝ :=
  Classical.epsilon (fun v : ℝ => v ∈ s ∧ ∀ z ∈ s, z ≤ v)
def minimumValue (s : Set ℝ) : ℝ :=
  Classical.epsilon (fun v : ℝ => v ∈ s ∧ ∀ z ∈ s, v ≤ z)
def worstBill {p : Parameter} (d : Input p) (x : Plan p) (q : Call p) (n : Demand p) : ℝ :=
  maximumValue {v : ℝ | ∃ b : Bill p, (∀ s, low d n s ≤ b s ∧ b s ≤ high d n s) ∧ v = billCost d x q b}
def bestCall {p : Parameter} (d : Input p) (x : Plan p) (n : Demand p) : ℝ :=
  minimumValue {v : ℝ | ∃ q : Call p, validCall d x q ∧ v = callCost d x q + worstBill d x q n}


theorem maxArg {α : Type} (g : α → Prop) (f : α → ℝ)
    (ha : ∃ i, g i ∧ ∀ j, g j → f j ≤ f i) :
    maximumValue {v | ∃ i, g i ∧ v = f i} = sSup {v | ∃ i, g i ∧ v = f i} := by
  let S := {v | ∃ i, g i ∧ v = f i}
  have ex : ∃ m : ℝ, m ∈ S ∧ ∀ z ∈ S, z ≤ m := by
    obtain ⟨i,hi,h⟩ := ha
    refine ⟨f i,⟨i,hi,rfl⟩,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  have hm : maximumValue S ∈ S ∧ ∀ z ∈ S, z ≤ maximumValue S := Classical.epsilon_spec ex
  exact le_antisymm (le_csSup ⟨_,hm.2⟩ hm.1) (csSup_le ⟨_,hm.1⟩ hm.2)

theorem minArg {α : Type} (g : α → Prop) (f : α → ℝ)
    (ha : ∃ i, g i ∧ ∀ j, g j → f i ≤ f j) :
    minimumValue {v | ∃ i, g i ∧ v = f i} = sInf {v | ∃ i, g i ∧ v = f i} := by
  let S := {v | ∃ i, g i ∧ v = f i}
  have ex : ∃ m : ℝ, m ∈ S ∧ ∀ z ∈ S, m ≤ z := by
    obtain ⟨i,hi,h⟩ := ha
    refine ⟨f i,⟨i,hi,rfl⟩,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  have hm : minimumValue S ∈ S ∧ ∀ z ∈ S, minimumValue S ≤ z := Classical.epsilon_spec ex
  exact le_antisymm (le_csInf ⟨_,hm.1⟩ hm.2) (csInf_le ⟨_,hm.2⟩ hm.1)

theorem bits (a b c : Bool) :
    bit a ≤ bit b * bit c ↔ bit a ≤ bit b ∧ bit a ≤ bit c := by
  cases a <;> cases b <;> cases c <;> simp [bit]
theorem ava {n : Nat} (a b : Bool) (f : Fin n → Bool) :
    bit a ≤ ∑ i,bit b * bit (f i) ↔ bit a ≤ bit b ∧ bit a ≤ ∑ i,bit (f i) := by
  have hn : 0 ≤ ∑ i, bit (f i) := Finset.sum_nonneg (fun i _ => by cases h : f i <;> simp [bit,h])
  rw [← Finset.mul_sum]
  cases a <;> cases b <;> simp [bit] at hn ⊢
theorem prio (a b : ℝ) : a + 1 * (1-b) = a + 1 - b := by ring

variable {p : Parameter} (d : Input p) (x : Plan p)
def altCall (q : Call p) : Prop :=
   ∀ i, (∀ s, bit (q i s) ≤ bit (x.onCall i)) ∧ (∑ s, bit (q i s)) ≤ 1 ∧
     ∀ j s, bit (q j s) ≤ bit (q i s) + 1 * (1 - bit (d.priority i j))
theorem callOK (q : Call p) : altCall d x q ↔ validCall d x q := by
  simp only [altCall,validCall,prio]
  exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2.2,fun i => (h i).2.1⟩,
    fun h i => ⟨h.1 i,h.2.2 i,h.2.1 i⟩⟩
theorem emptyCall : ∃ q, validCall d x q := by
  refine ⟨fun _ _ => false,?_,?_,?_⟩
  · intro i s; cases h : x.onCall i <;> simp [bit]
  · intro i j s; cases h : d.priority i j <;> simp [bit]
  · simp [bit]

def policyOK (v : Plan p) : Prop :=
  ∀ i, (∀ s, bit (v.regular i s) ≤ bit (d.available i) ∧
     bit (v.regular i s) ≤ bit (d.eligible i s)) ∧
    bit (v.onCall i) ≤ bit (d.available i) ∧ bit (v.onCall i) ≤ (∑ s,bit (d.eligible i s)) ∧
    (∑ s,bit (v.regular i s)) + bit (v.onCall i) ≤ 1 ∧
    ∀ j, bit (v.onCall j) ≤ bit (v.onCall i)+1*(1-bit (d.priority i j))
def altDem (n : Demand p) : Prop :=
  ∃ f : S p → ℝ, (∀ s, |f s| ≤ 1 ∧ (n s : ℝ) = d.forecast s + d.deviation s * f s) ∧
    (∑ s, |f s|) ≤ d.budget
theorem demEq (n : Demand p) : altDem d n ↔ admissible d n := by
  apply exists_congr
  intro f
  simp only [mul_comm (d.deviation _),and_comm]
theorem agree : (model p).feasible d x ↔ (submitted p).feasible d x := by
  change _ ↔ ((policyOK d x ∧ ∃ z, policyOK d z) ∧ (∀ n, altDem d n → ∃ q, altCall d x q))
  have haux : ∀ n, altDem d n → ∃ q, altCall d x q := by
    obtain ⟨q,h⟩ := emptyCall d x
    exact fun _ _ => ⟨q,(callOK d x q).mpr h⟩
  have core : (model p).feasible d x ↔ policyOK d x := by
    unfold policyOK
    simp only [prio]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩ i
      have hh := (ava (x.onCall i) _ (d.eligible i)).mp (h2 i)
      refine ⟨fun s => (bits _ _ _).mp (h1 i s),hh.1,hh.2,?_,h3 i⟩
      rw [add_comm]
      exact h4 i
    · intro h
      refine ⟨fun i s => (bits _ _ _).mpr ((h i).1 s),?_,fun i => (h i).2.2.2.2,?_⟩
      · intro i
        exact (ava (x.onCall i) _ (d.eligible i)).mpr ⟨(h i).2.1,(h i).2.2.1⟩
      · intro i
        have hh := (h i).2.2.2.1
        rw [add_comm] at hh
        exact hh
  exact ⟨fun h => ⟨⟨core.mp h,⟨x,core.mp h⟩⟩,haux⟩,fun h => core.mpr h.1.1⟩

def hour (q : Call p) (s : S p) := ∑ i, (d.regularHours * bit (x.regular i s) + d.callHours * bit (q i s))
def fee (a b h t : ℝ) := a*max (t-h) 0 + b*max (h-t) 0
theorem endpoint {a b h t l r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : l ≤ t) (hr : t ≤ r) :
    fee a b h t ≤ max (fee a b h l) (fee a b h r) := by
  rcases le_total h t with ht|ht
  · apply le_trans _ (le_max_right _ _)
    unfold fee
    rw [max_eq_left (sub_nonneg.mpr ht),max_eq_right (sub_nonpos.mpr ht),
      max_eq_left (sub_nonneg.mpr (ht.trans hr)),max_eq_right (sub_nonpos.mpr (ht.trans hr))]
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hr h) ha) le_rfl
  · apply le_trans _ (le_max_left _ _)
    unfold fee
    rw [max_eq_right (sub_nonpos.mpr ht),max_eq_left (sub_nonneg.mpr ht),
      max_eq_right (sub_nonpos.mpr (hl.trans ht)),max_eq_left (sub_nonneg.mpr (hl.trans ht))]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hl h) hb)

theorem billMax (hd : (model p).accepts d) (n : Demand p) (hn : admissible d n) (q : Call p) :
    worstBill d x q n = sSup {v : ℝ | ∃ b : Bill p,
      (∀ s, low d n s ≤ b s ∧ b s ≤ high d n s) ∧ v = billCost d x q b} := by
  apply maxArg (fun b : Bill p => ∀ s, low d n s ≤ b s ∧ b s ≤ high d n s) (billCost d x q)
  rcases hd with ⟨_,_,_,_,hot,hid,_,_,_,_,hbounds⟩
  let f (s : S p) := fee d.overtime d.idleTime (hour d x q s)
  let y : Bill p := fun s => if f s (low d n s) ≤ f s (high d n s) then high d n s else low d n s
  refine ⟨y,?_,?_⟩
  · intro s
    have hh : low d n s ≤ high d n s := (hbounds n hn s).2
    dsimp only [y]
    split
    · exact ⟨hh,le_rfl⟩
    · exact ⟨le_rfl,hh⟩
  · intro b hb
    apply Finset.sum_le_sum
    intro s _
    change f s (b s) ≤ f s (y s)
    have e : f s (b s) ≤ max (f s (low d n s)) (f s (high d n s)) :=
      endpoint hot hid (hb s).1 (hb s).2
    dsimp only [y]
    split
    · rename_i h; rwa [max_eq_right h] at e
    · rename_i h; rwa [max_eq_left (le_of_not_ge h)] at e

theorem finiteDem (hd : (model p).accepts d) : {n | admissible d n}.Finite := by
  rcases hd with ⟨_,_,_,_,_,_,hnn,_⟩
  let m (s : S p) := Classical.choose (exists_nat_gt (d.forecast s + d.deviation s))
  let cvt : ((s : S p) → Fin (m s)) → Demand p := fun a i => (a i).val
  refine (Set.finite_range cvt).subset ?_
  rintro n ⟨f,hf,_⟩
  have hlt (s : S p) : n s < m s := by
    have h1 := (abs_le.mp (hf s).2).2
    have h2 := mul_le_mul_of_nonneg_right h1 (hnn s).2
    have hm : d.forecast s + d.deviation s < (m s : ℝ) :=
      Classical.choose_spec (exists_nat_gt (d.forecast s + d.deviation s))
    have hl : (n s : ℝ) < (m s : ℝ) := by rw [(hf s).1]; linarith
    exact_mod_cast hl
  exact ⟨fun s => ⟨_,hlt s⟩,rfl⟩
def altBill (q : Call p) (b : Bill p) : ℝ :=
  ∑ s, let hrs := d.regularHours * (∑ i, bit (x.regular i s)) + d.callHours * (∑ i, bit (q i s))
       d.overtime * max (b s - hrs) 0 + d.idleTime * max (hrs - b s) 0
def subWorst (q : Call p) (n : Demand p) : ℝ :=
  sSup {v : ℝ | ∃ b : Bill p, (∀ s, low d n s ≤ b s ∧ b s ≤ high d n s) ∧ v = altBill d x q b}
def subBest (n : Demand p) : ℝ :=
  sInf {v : ℝ | ∃ q : Call p, altCall d x q ∧ v = callCost d x q + subWorst d x q n}

theorem worstEq (hd : (model p).accepts d) (n : Demand p) (hn : admissible d n) (q : Call p) :
    worstBill d x q n = subWorst d x q n := by
  rw [billMax d x hd n hn q]
  simp only [subWorst,billCost,altBill,Finset.sum_add_distrib,Finset.mul_sum]
theorem bestEq (hd : (model p).accepts d) (n : Demand p) (hn : admissible d n) :
    bestCall d x n = subBest d x n := by
  let fn := fun q => callCost d x q + worstBill d x q n
  have hh := Set.exists_min_image {q | validCall d x q} fn (Set.toFinite _) (emptyCall d x)
  unfold bestCall
  rw [minArg (validCall d x) fn hh]
  simp only [fn,subBest,callOK,worstEq d x hd n hn]

theorem values (hd : (model p).accepts d) :
    (model p).value d x = (submitted p).value d x := by
  change maximumValue {v : ℝ | ∃ n, admissible d n ∧ v = bestCall d x n} =
    sSup {v : ℝ | ∃ n, altDem d n ∧ v = subBest d x n}
  have hne : ∃ n, admissible d n := hd.2.2.2.2.2.2.2.2.2.1
  have hh := Set.exists_max_image {n | admissible d n} (bestCall d x) (finiteDem d hd) hne
  rw [maxArg (admissible d) (bestCall d x) hh]
  apply congrArg sSup
  ext v
  simp only [Set.mem_setOf_eq,demEq]
  apply exists_congr
  intro n
  apply and_congr_right
  intro hn
  rw [bestEq d x hd n hn]


theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d hd x h
    exact ⟨x,(agree d x).mp h,rfl,(values d x hd).symm⟩
  · intro d hd x h
    exact ⟨x,(agree d x).mpr h,rfl,values d x hd⟩

#print axioms verified
