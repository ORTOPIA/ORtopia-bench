import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p

open scoped BigOperators
namespace StaffCost
open WholeReference
variable {p : Parameter}

def peak (s : Set ℝ) : ℝ := Classical.epsilon (fun a => a ∈ s ∧ ∀ b ∈ s, b ≤ a)
def least (s : Set ℝ) : ℝ := Classical.epsilon (fun a => a ∈ s ∧ ∀ b ∈ s, a ≤ b)

theorem peakSup {s : Set ℝ} (h : ∃ a, a ∈ s ∧ ∀ b ∈ s, b ≤ a) : peak s = sSup s := by
  have hs : IsGreatest s (peak s) := by
    have hx : peak s ∈ s ∧ ∀ b ∈ s, b ≤ peak s := Classical.epsilon_spec h
    exact ⟨hx.1, fun b hb => hx.2 b hb⟩
  exact hs.csSup_eq.symm

def demands (d : Input p) (n : Demand p) :=
  ∃ f : S p → ℝ, (∀ s, (n s : ℝ) = d.forecast s + f s * d.deviation s ∧ |f s| ≤ 1) ∧
    (∑ s, |f s|) ≤ d.budget

def budgets (d : Input p) (n : Demand p) :=
  ∃ f : S p → ℝ, (∀ s, -1 ≤ f s ∧ f s ≤ 1) ∧ (∑ s, |f s|) ≤ d.budget ∧
    ∀ s, (n s : ℝ) = d.forecast s + d.deviation s * f s

theorem sameDemand (d : Input p) (n : Demand p) : demands d n ↔ budgets d n := by
  constructor
  · rintro ⟨f,h,b⟩
    exact ⟨f,fun i => abs_le.mp (h i).2,b,fun i => by rw [mul_comm]; exact (h i).1⟩
  · rintro ⟨f,h,b,e⟩
    exact ⟨f,fun i => ⟨by rw [mul_comm]; exact e i, abs_le.mpr (h i)⟩,b⟩

theorem finiteDemand (d : Input p) (hd : ∀ s, 0 ≤ d.deviation s) :
    {n | demands d n}.Finite := by
  choose m hm using fun i => exists_nat_gt (d.forecast i + d.deviation i)
  let project : ((i : S p) → Fin (m i)) → Demand p := fun z i => (z i).val
  apply (Set.finite_range project).subset
  intro n hn
  obtain ⟨f,h,_⟩ := hn
  have bound (i : S p) : n i < m i := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [(h i).1]
    exact lt_of_le_of_lt (add_le_add_left (mul_le_of_le_one_left (hd i) (abs_le.mp (h i).2).2) _) (hm i)
  exact ⟨fun i => ⟨n i,bound i⟩,rfl⟩

theorem finitePeak {α : Type} {s : Set α} (hs : s.Finite) (ne : s.Nonempty) (f : α → ℝ) :
    peak {a | ∃ n ∈ s, a = f n} = sSup {a | ∃ n ∈ s, a = f n} := by
  apply peakSup
  obtain ⟨n, hn, hm⟩ := hs.toFinset.exists_max_image f (by simpa using ne)
  refine ⟨f n, ⟨n, hs.mem_toFinset.mp hn, rfl⟩, ?_⟩
  rintro _ ⟨m, h, rfl⟩
  exact hm m (hs.mem_toFinset.mpr h)

def low (d : Input p) (n : Demand p) : Bill p := fun i => d.lowSlope * (n i : ℝ) + d.lowOffset i
def high (d : Input p) (n : Demand p) : Bill p := fun i => d.highSlope * (n i : ℝ) + d.highOffset i
def box (d : Input p) (n : Demand p) (b : Bill p) := ∀ i, low d n i ≤ b i ∧ b i ≤ high d n i
def bill (d : Input p) (hours b : Bill p) :=
  ∑ i, (d.overtime * max (b i - hours i) 0 + d.idleTime * max (hours i - b i) 0)

theorem worstBill (d : Input p) (n : Demand p) (hours : Bill p) (h : low d n ≤ high d n) :
    peak {v | ∃ b, box d n b ∧ v = bill d hours b} =
    sSup {v | ∃ b, box d n b ∧ v = bill d hours b} := by
  apply peakSup
  have hc : Continuous (bill d hours) := by
    apply continuous_finset_sum
    intro i _
    exact (continuous_const.mul (((continuous_apply i).sub continuous_const).max continuous_const)).add
      (continuous_const.mul ((continuous_const.sub (continuous_apply i)).max continuous_const))
  have he : (Set.Icc (low d n) (high d n)).Nonempty := ⟨_, le_rfl,h⟩
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn he hc.continuousOn
  refine ⟨bill d hours b, ⟨b,fun i => ⟨hb.1 i,hb.2 i⟩,rfl⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  apply hmax
  exact ⟨fun i => (hz i).1, fun i => (hz i).2⟩

def nb (b : Bool) := if b then (1 : Nat) else 0
def rb (b : Bool) := if b then (1 : ℝ) else 0

theorem convertBit (b : Bool) : (nb b : ℝ) = rb b := by cases b <;> simp [nb,rb]

theorem orderBit (a b c : Bool) : nb a + nb c ≤ nb b + 1 ↔ rb a ≤ rb b + 1 - rb c := by
  rw [le_sub_iff_add_le, ← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_add, Nat.cast_one, convertBit]

def basic (d : Input p) (x : Plan p) :=
  (∀ i s, nb (x.regular i s) ≤ nb (d.available i) ∧ nb (x.regular i s) ≤ nb (d.eligible i s)) ∧
  (∀ i, nb (x.onCall i) ≤ nb (d.available i) ∧
    nb (x.onCall i) ≤ ∑ s, nb (d.eligible i s) ∧
    nb (x.onCall i) + (∑ s, nb (x.regular i s)) ≤ 1) ∧
  ∀ i j, nb (x.onCall j) + nb (d.priority i j) ≤ nb (x.onCall i) + 1

theorem firstStage (d : Input p) (x : Plan p) : (WholeReference.model p).feasible d x ↔ basic d x := by
  have days (i) :
      rb (x.onCall i) ≤ ∑ s, rb (d.available i) * rb (d.eligible i s) ↔
      nb (x.onCall i) ≤ nb (d.available i) ∧ nb (x.onCall i) ≤ ∑ s, nb (d.eligible i s) := by
    rw [← Finset.mul_sum]
    cases a : d.available i <;> cases h : x.onCall i <;> simp [nb, rb]
  have reg (i s) :
      rb (x.regular i s) ≤ rb (d.available i) * rb (d.eligible i s) ↔
      nb (x.regular i s) ≤ nb (d.available i) ∧ nb (x.regular i s) ≤ nb (d.eligible i s) := by
    cases d.available i <;> cases d.eligible i s <;> cases x.regular i s <;> simp [nb,rb]
  have lim (i) : rb (x.onCall i) + (∑ s, rb (x.regular i s)) ≤ 1 ↔
      nb (x.onCall i) + (∑ s, nb (x.regular i s)) ≤ 1 := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_one,convertBit]
  constructor
  · rintro ⟨hr,ha,hp,hl⟩
    exact ⟨fun i s => (reg i s).mp (hr i s),
      fun i => ⟨((days i).mp (ha i)).1, ((days i).mp (ha i)).2, (lim i).mp (hl i)⟩,
      fun i j => (orderBit ..).mpr (hp i j)⟩
  · rintro ⟨hr,h,hp⟩
    exact ⟨fun i s => (reg i s).mpr (hr i s), fun i => (days i).mpr ⟨(h i).1,(h i).2.1⟩,
      fun i j => (orderBit ..).mp (hp i j), fun i => (lim i).mpr (h i).2.2⟩

def can (d : Input p) (x : Plan p) (q : Call p) :=
  (∀ i s, rb (q i s) ≤ rb (x.onCall i)) ∧
  (∀ i j s, rb (q j s) ≤ rb (q i s) + 1 - rb (d.priority i j)) ∧
  ∀ i, (∑ s, rb (q i s)) ≤ 1

def allowed (d : Input p) (x : Plan p) (q : Call p) :=
  (∀ i, (∑ s, nb (q i s)) ≤ nb (x.onCall i)) ∧
  ∀ i j s, nb (q j s) + nb (d.priority i j) ≤ nb (q i s) + 1

theorem sameCall (d : Input p) (x : Plan p) (q : Call p) : can d x q ↔ allowed d x q := by
  have cap (i) : (∑ s, nb (q i s)) ≤ nb (x.onCall i) ↔ (∑ s, rb (q i s)) ≤ rb (x.onCall i) := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_sum,convertBit]
  constructor
  · rintro ⟨h,hp,l⟩
    refine ⟨fun i => (cap i).mpr ?_, fun i j s => (orderBit ..).mpr (hp i j s)⟩
    cases e : x.onCall i
    · have z (s) : rb (q i s) = 0 := by
        have hi := h i s
        rw [e] at hi
        exact le_antisymm hi (by cases q i s <;> simp [rb])
      simp only [z, Finset.sum_const_zero]
      exact le_rfl
    · exact l i
  · rintro ⟨h,hp⟩
    refine ⟨?_, fun i j s => (orderBit ..).mp (hp i j s), ?_⟩
    · intro i s
      exact le_trans (Finset.single_le_sum (f := fun j => rb (q i j))
        (fun j _ => by simp [rb]; split <;> simp) (Finset.mem_univ s)) ((cap i).mp (h i))
    · intro i
      exact le_trans ((cap i).mp (h i)) (by cases x.onCall i <;> simp [rb])

def clinical (d : Input p) (x : Plan p) (q : Call p) : Bill p :=
  fun i => ∑ j, (d.regularHours * rb (x.regular j i) + d.callHours * rb (q j i))

def scheduled (d : Input p) (x : Plan p) (q : Call p) : Bill p :=
  fun i => d.regularHours * ((∑ j, nb (x.regular j i) : Nat) : ℝ) +
           d.callHours * ((∑ j, nb (q j i) : Nat) : ℝ)

def objective (d : Input p) (x : Plan p) (n : Demand p) (q : Call p) :=
  (d.calledFee * (∑ i, ∑ s, rb (q i s)) +
    d.idleCallFee * ∑ i, (rb (x.onCall i) - ∑ s, rb (q i s))) +
  peak {v | ∃ b, box d n b ∧ v = bill d (clinical d x q) b}

def amount (d : Input p) (x : Plan p) (n : Demand p) (q : Call p) :=
  (∑ i, (d.calledFee * ((∑ s, nb (q i s) : Nat) : ℝ) +
    d.idleCallFee * ((nb (x.onCall i) : ℝ) - ((∑ s, nb (q i s) : Nat) : ℝ)))) +
  sSup {v | ∃ b, box d n b ∧ v = bill d (scheduled d x q) b}

theorem sameAmount (d : Input p) (x : Plan p) (n : Demand p) (q : Call p)
    (h : low d n ≤ high d n) : objective d x n q = amount d x n q := by
  have e : clinical d x q = scheduled d x q := by
    funext i
    simp only [clinical, scheduled, Nat.cast_sum, convertBit, Finset.mul_sum, Finset.sum_add_distrib]
  unfold objective amount
  rw [e, worstBill d n _ h]
  simp only [Nat.cast_sum, convertBit, Finset.mul_sum, Finset.sum_add_distrib]

def best (d : Input p) (x : Plan p) (n : Demand p) :=
  least {v | ∃ q, can d x q ∧ v = objective d x n q}

theorem optimizer (d : Input p) (x : Plan p) (n : Demand p) :
    ∃ q, can d x q ∧ best d x n = objective d x n q ∧
      ∀ z, can d x z → best d x n ≤ objective d x n z := by
  let choices := {q | can d x q}
  have nonempty : choices.Nonempty := by
    refine ⟨fun _ _ => false, ?_⟩
    refine ⟨fun i _ => ?_, fun i j _ => ?_, fun _ => by simp [rb]⟩
    · cases x.onCall i <;> simp [rb]
    · cases d.priority i j <;> simp [rb]
  have hf : choices.Finite := Set.toFinite _
  obtain ⟨q,hq,hmin⟩ := hf.toFinset.exists_min_image (objective d x n) (by
    obtain ⟨z,hz⟩ := nonempty
    exact ⟨z,hf.mem_toFinset.mpr hz⟩)
  let vals := {v | ∃ q, can d x q ∧ v = objective d x n q}
  have attained : ∃ a, a ∈ vals ∧ ∀ b ∈ vals, a ≤ b := by
    refine ⟨_, ⟨q,hf.mem_toFinset.mp hq,rfl⟩, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hmin z (hf.mem_toFinset.mpr hz)
  have ok : best d x n ∈ vals ∧ ∀ b ∈ vals, best d x n ≤ b := Classical.epsilon_spec attained
  obtain ⟨z,hz,cost⟩ := ok.1
  exact ⟨z,hz,cost,fun a ha => ok.2 _ ⟨a,ha,rfl⟩⟩

def optimal (d : Input p) (x : Plan p) (policy : Demand p → Call p) :=
  (∀ n, budgets d n → allowed d x (policy n)) ∧
  ∀ n, budgets d n → ∀ q, allowed d x q → amount d x n (policy n) ≤ amount d x n q

def reported (d : Input p) (x : Plan p) (policy : Demand p → Call p) :=
  sSup {v | ∃ n, budgets d n ∧ v = amount d x n (policy n)}

theorem dispatch (d : Input p) (x : Plan p)
    (ranges : ∀ n, demands d n → low d n ≤ high d n) :
    ∃ f, optimal d x f := by
  choose f hf using optimizer d x
  refine ⟨f,fun n _ => (sameCall ..).mp (hf n).1, ?_⟩
  intro n hn q hq
  have e := sameAmount d x n
  have r := ranges n ((sameDemand ..).mpr hn)
  rw [← e _ r, ← e _ r, ← (hf n).2.1]
  exact (hf n).2.2 q ((sameCall ..).mpr hq)

theorem align (d : Input p) (x : Plan p)
    (hd : ∀ i, 0 ≤ d.deviation i) (ne : ∃ n, demands d n)
    (ranges : ∀ n, demands d n → low d n ≤ high d n)
    (f : Demand p → Call p) (hf : optimal d x f) :
    (WholeReference.model p).value d x = reported d x f := by
  have value (n) (hn : demands d n) : best d x n = amount d x n (f n) := by
    obtain ⟨q,hq,eq,hmin⟩ := optimizer d x n
    have h := (sameDemand ..).mp hn
    have e := ranges n hn
    apply le_antisymm
    · rw [← sameAmount _ _ _ _ e]
      exact hmin _ ((sameCall ..).mpr (hf.1 n h))
    · rw [eq, sameAmount _ _ _ _ e]
      exact hf.2 n h q ((sameCall ..).mp hq)
  have sets : {v | ∃ n, demands d n ∧ v = best d x n} =
      {v | ∃ n, budgets d n ∧ v = amount d x n (f n)} := by
    ext v
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact ⟨n,(sameDemand ..).mp hn,value n hn⟩
    · rintro ⟨n,hn,rfl⟩
      have h := (sameDemand ..).mpr hn
      exact ⟨n,h,(value n h).symm⟩
  exact (finitePeak (finiteDemand d hd) ne (best d x)).trans (congrArg sSup sets)
end StaffCost

open StaffCost

open scoped BigOperators
namespace GraphSteps

theorem accumulate {α : Type} [AddCommMonoid α] (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, x (t+1) = x t + inc t) ↔
    ∀ t, x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t
    induction t with
    | zero => simpa using start
    | succ t ih => rw [step, ih, Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0
    · intro t
      rw [h (t+1), h t, Finset.sum_range_succ, add_assoc]

theorem upto {α : Type} [AddCommMonoid α] (n : ℕ) (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, t < n → x (t+1) = x t + inc t) ↔
    ∀ t, t ≤ n → x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t ht
    induction t with
    | zero => simpa using start
    | succ t ih =>
      rw [step t ht, ih (Nat.le_of_succ_le ht), Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0 (Nat.zero_le _)
    · intro t ht
      rw [h (t+1) ht, h t (Nat.le_of_lt ht), Finset.sum_range_succ, add_assoc]

theorem leftSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldl (· + ·) z = z + l.sum := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem rightSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldr (· + ·) z = l.sum + z := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

end GraphSteps


def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 50000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (bad : ∀ q : GParam, (gold q).sense ≠ (submitted q).sense) (p : GParam) =>
      bad p ((h p).1)) ?_ ?_
    · intro q hc
      solve | cases hc
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
  | ortopia_try 5000000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      obtain ⟨_,_,_,_,_,_,dev,_,_,ne,bills⟩ := hd
      have ranges : ∀ n, demands d n → low d n ≤ high d n :=
        fun n hn s => (bills n hn s).2
      obtain ⟨f,hf⟩ := dispatch d x ranges
      refine ⟨(x,f), ?_, rfl, ?_⟩
      · exact And.intro ((firstStage d x).mp hx) hf
      · exact (align d x (fun i => (dev i).2) ne ranges f hf).symm
    · intro d hd y hy
      obtain ⟨_,_,_,_,_,_,dev,_,_,ne,bills⟩ := hd
      have ranges : ∀ n, demands d n → low d n ≤ high d n :=
        fun n hn s => (bills n hn s).2
      change basic d y.1 ∧ optimal d y.1 y.2 at hy
      exact ⟨y.1,(firstStage d y.1).mpr hy.1,rfl,
        align d y.1 (fun i => (dev i).2) ne ranges y.2 hy.2⟩
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      first
      | ortopia_try 250000 => (refine ⟨x, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, 0), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, ()), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, false), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, default), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.1, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.2, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
    · intro d hd x hx
      first
      | ortopia_try 250000 => (refine ⟨x, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.1, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.2, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, 0), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, ()), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, false), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, default), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
  | ortopia_try 120000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    · intro d hd y v
      solve
      | rfl
      | ortopia_try 80000 => (simp only [PlanGraph.Reachable, gold, submitted, WholeReference.model, exists_prop, exists_and_left])
      | simp only [gold, submitted, WholeReference.model] at hd
        simp [PlanGraph.Reachable, gold, submitted, WholeReference.model, hd]
  | ortopia_try 660000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, ?_, ?_⟩
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 140000 =>
          simp only [gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] at hx ⊢
          all_goals first | rfl | assumption | ortopia_from hx | ac_rfl | ring
        | ortopia_try 90000 =>
          simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_comm, Finset.sum_range_succ] at hx hd ⊢
          all_goals
            have facts := And.intro hx hd
            first | ortopia_from facts | rfl | ring | linarith
    · intro d hd x hx
      refine ⟨x, ?_, ?_, ?_⟩
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 140000 =>
          simp only [gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] at hx ⊢
          all_goals first | rfl | assumption | ortopia_from hx | ac_rfl | ring
        | ortopia_try 90000 =>
          simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_comm, Finset.sum_range_succ] at hx hd ⊢
          all_goals
            have facts := And.intro hx hd
            first | ortopia_from facts | rfl | ring | linarith
  | ortopia_try 180000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d hd plan value
    simp only [PlanGraph.Reachable, gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, Prod.exists, and_assoc, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right]
    all_goals
      first
      | rfl
      | (constructor <;> intro h <;> ortopia_from h)
      | (simp only [Classical.skolem, Prod.exists, and_assoc, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] <;>
          first | rfl | (constructor <;> intro h <;> ortopia_from h))
  | ortopia_try 250000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : (gold p).Raw d)
      (hi : (gold p).accepts d) (hx : (gold p).feasible d x)
      (hn : ¬ PlanGraph.Reachable (submitted p) d ((gold p).observe d x) ((gold p).value d x)) =>
      PlanGraph.refOnly (a := gold p) (b := submitted p) d x hi hx hn (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · try dsimp only [gold, submitted, WholeReference.model]
      first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · rintro ⟨y, hy, hplan, hv⟩
      dsimp only [gold, submitted, WholeReference.model] at hplan hv
      try subst y
      solve | contradiction | simp [gold, submitted, WholeReference.model] at hv hy
  | ortopia_try 250000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : (submitted p).Raw d)
      (hi : (gold p).accepts d) (hx : (submitted p).feasible d x)
      (hn : ¬ PlanGraph.Reachable (gold p) d ((submitted p).observe d x) ((submitted p).value d x)) =>
      PlanGraph.candOnly (a := gold p) (b := submitted p) d x hi hx hn (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · try dsimp only [gold, submitted, WholeReference.model]
      first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · rintro ⟨y, hy, hplan, hv⟩
      dsimp only [gold, submitted, WholeReference.model] at hplan hv
      try subst y
      solve | contradiction | simp [gold, submitted, WholeReference.model] at hv hy
  | exact .unknown
end
#print axioms finding
#reduce finding.status

theorem wholeVerified : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := finding.proved rfl
#print axioms wholeVerified

#check wholeVerified

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := wholeVerified
#print axioms R13exact
#check R13exact
#check finding
#check wholeVerified
