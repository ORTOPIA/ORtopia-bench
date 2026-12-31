import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace Assort
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}
def valid (h : List (Obs p)) := h.length < p.horizon ∧ ∀ o ∈ h, compatible o.1 o.2
def decode (a : Plan p) : Plan p := fun h s => if h.length < p.horizon ∧ ∀ o ∈ h, compatible o.1 o.2 then a h s else 0
theorem retain (a : Plan p) (h : List (Obs p)) (ok : valid h) (s : Offer p) :
    decode a h s = a h s := if_pos ok
theorem compat (s : Offer p) (i : Choice p) :
    (i = none ∨ ∃ j ∈ s.val, i = some j) ↔ compatible s i := by
  cases i <;> simp [compatible]
theorem rows (d : Input p) (a : Plan p) :
    (submitted p).feasible d a ↔ (model p).feasible d a := by
  dsimp only [submitted,model]
  simp only [compat]
  constructor
  · intro f h len ok
    obtain ⟨b,s⟩ := f h ⟨len,ok⟩
    exact ⟨s,fun i => (b i).1⟩
  · rintro f h ⟨len,ok⟩
    obtain ⟨s,b⟩ := f h len ok
    refine ⟨fun i => ⟨b i,?_⟩,s⟩
    rw [← s]
    exact Finset.single_le_sum (fun j _ => b j) (Finset.mem_univ i)

def next (f : List (Past p) → ℝ) (h : List (Past p)) (c : Hidden p) (s : Offer p) (i : Choice p) :=
  sSup {v : ℝ | ∃ l : Past p, l.customer = c ∧ l.observed = (s,i) ∧ v = f (h++[l])}
theorem single (f : List (Past p) → ℝ) (h : List (Past p)) (c : Hidden p) (s : Offer p) (i : Choice p) :
    next f h c s i = f (h++[⟨c,(s,i)⟩]) := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨⟨c,(s,i)⟩,rfl,rfl,rfl⟩
  · rintro _ ⟨⟨k,o⟩,hk,ho,rfl⟩
    change k=c at hk
    change o=(s,i) at ho
    subst k o
    exact le_rfl

def best (d : Input p) := sSup {v : ℝ | ∃ s, v=reward d s}
theorem bestPrice (d : Input p) : best d = sSup (Set.range (reward d)) := by
  unfold best
  congr 1
  ext v
  simp [Set.mem_range,eq_comm]

def update (d : Input p) (a : Plan p) (f : List (Past p) → ℝ) (h : List (Past p)) : ℝ :=
  if h.length=p.horizon then 0 else
    let c := d.adversary h
    ∑ s, a (h.map Past.observed) s * ((best d - reward d s) +
     ((if c.outlier then c.law s none else 1/(1 + ∑ j ∈ s.val, d.utility j)) * next f h c s none +
      ∑ j ∈ s.val, (if c.outlier then c.law s (some j) else
         d.utility j / (1 + ∑ k ∈ s.val, d.utility k)) * next f h c s (some j)))
def recurs (d : Input p) (a : Plan p) (f : List (Past p) → ℝ) :=
   ∀ h, h.length ≤ p.horizon → f h = update d a f h
theorem unroll (d : Input p) (a : Plan p) :
    (submitted p).value d a = sSup {v : ℝ | ∃ f, v = f [] ∧ recurs d a f} := by rfl

def run (d : Input p) (a : Plan p) : ℕ → List (Past p) → ℝ
  | 0,_ => 0
  | k+1,h => update d a (run d a k) h

def table (d : Input p) (a : Plan p) (h : List (Past p)) := run d a (p.horizon-h.length) h

theorem constructed (d : Input p) (a : Plan p) : recurs d a (table d a) := by
  intro h hl
  by_cases e : h.length = p.horizon
  · simp [table,e,run,update]
  have l : p.horizon - h.length = p.horizon - (h.length+1)+1 := by omega
  unfold table
  rw [l,run]
  simp only [update,single,List.length_append,List.length_cons,List.length_nil,zero_add]

theorem support (d : Input p) (c : Hidden p) (s : Offer p) (ok : lawOK c.law)
    (f : Choice p → ℝ) :
    (∑ i,choiceProb d c s i*f i) = choiceProb d c s none*f none +
      ∑ j ∈ s.val,choiceProb d c s (some j)*f (some j) := by
  rw [Fintype.sum_option]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have q := ((ok s).2 (some j)).2 (show ¬compatible s (some j) from hj)
  simp [choiceProb,typical,hj,q]

theorem nn (d : Input p) (hd : (model p).accepts d) (c : Hidden p) (hc : lawOK c.law)
    (s : Offer p) (i : Choice p) : 0 ≤ choiceProb d c s i := by
  have u (j : Item p) := (hd.2.2.2.2.2.1 j).2.2.1
  have e : 0 ≤ (1:ℝ) + ∑ j ∈ s.val,d.utility j :=
    add_nonneg zero_le_one (Finset.sum_nonneg (fun j _ => u j))
  unfold choiceProb
  split
  · exact ((hc s).2 i).1
  · apply div_nonneg _ e
    cases i with
    | none => exact zero_le_one
    | some j => simp only; split <;> simp [u]

theorem evaluated (d : Input p) (hd : (model p).accepts d) (a : Plan p)
    (f : List (Past p) → ℝ) (hf : recurs d a f) (k : ℕ)
    (h : List (Past p)) (n : ℕ) (len : h.length+k=p.horizon)
    (ok : validEnvironment d k h n) :
    f h = expectation d a (best d) k h := by
  induction k generalizing h n with
  | zero =>
    simp only [Nat.add_zero] at len
    rw [hf h len.le,update,if_pos len,expectation]
  | succ k ih =>
    rw [hf h (by omega),update,if_neg (by omega),expectation]
    rw [validEnvironment] at ok
    let c := d.adversary h
    dsimp only
    apply Finset.sum_congr rfl
    intro s _
    have aux (i : Choice p) (hi : compatible s i) :
        choiceProb d c s i * next f h c s i =
        choiceProb d c s i * expectation d a (best d) k (h++[⟨c,(s,i)⟩]) := by
      by_cases z : choiceProb d c s i = 0
      · rw [z,zero_mul,zero_mul]
      have hpos := lt_of_le_of_ne (nn d hd c ok.1 s i) (Ne.symm z)
      rw [single, ih _ _ (by simp; omega) (ok.2 s i hi hpos)]
    have eq := support d c s ok.1
      (fun i => expectation d a (best d) k (h++[⟨c,(s,i)⟩]))
    rw [eq]
    congr 2
    apply congrArg₂ (· + ·)
    · exact aux none trivial
    · apply Finset.sum_congr rfl
      intro j hj
      simpa only [choiceProb,typical,if_pos hj] using aux (some j) hj

theorem result (d : Input p) (hd : (model p).accepts d) (a : Plan p) :
    (submitted p).value d a = (model p).value d a := by
  rw [unroll]
  have e (f : List (Past p) → ℝ) (hf : recurs d a f) : f [] = (model p).value d a := by
    rw [evaluated d hd a f hf p.horizon [] 0 (by simp) hd.2.2.2.2.2.2,bestPrice]
    rfl
  apply IsGreatest.csSup_eq
  exact ⟨⟨table d a,(e _ (constructed d a)).symm,constructed d a⟩,
    by rintro _ ⟨f,rfl,hf⟩; exact (e _ hf).le⟩

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun _ a => decode a}
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok a ha
    exact ⟨a,(rows d a).mpr ha,rfl,result d ok a⟩
  · intro d ok a ha
    exact ⟨a,(rows d a).mp ha,rfl,(result d ok a).symm⟩

theorem separation : ¬∀ p, Equivalent (model p) (submitted p) := by
  intro hyp
  let p : Parameter := ⟨1,1,0⟩
  let empty : Offer p := ⟨∅,by simp [p]⟩
  let c : Hidden p := ⟨false,fun _ i => if i=none then 1 else 0⟩
  let d : Input p := ⟨fun _ => 1,fun _ => 1,0,0,fun _ => c⟩
  let a : Plan p := fun _ s => if s = empty then 1 else 0
  refine candOnly (a:=model p) (b:=submitted p) d a ?_ ?_ ?_ (hyp p)
  · refine ⟨by decide,by decide,le_rfl,zero_lt_one,le_rfl,
        fun _ => ⟨zero_le_one,le_rfl,zero_le_one,le_rfl⟩,?_⟩
    change validEnvironment d 1 [] 0
    rw [validEnvironment]
    constructor
    · intro s
      constructor
      · simp [d,c]
      · intro i
        cases i <;> simp [d,c,compatible]
    · intro s i _ _
      simp [validEnvironment,d,c]
  · apply (rows d a).mpr
    intro h _ _
    exact ⟨by simp [a],fun s => by simp [a]; split <;> norm_num⟩
  · rintro ⟨y,hy,ho,_⟩
    let h : List (Obs p) := [(empty,none)]
    have e := congrFun (congrFun ho h) empty
    simp [model,submitted,h,p,a] at e
end
end Assort
#print axioms Assort.retain
#print axioms Assort.rows
#print axioms Assort.single
#print axioms Assort.constructed
#print axioms Assort.support
#print axioms Assort.evaluated
#print axioms Assort.result
#print axioms Assort.operational
#print axioms Assort.separation
