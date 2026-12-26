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
namespace Store
open WholeReference
open scoped BigOperators
variable {p : GParam}
abbrev Family := (q : GParam) → (Item q → ℝ) → ℝ → Plan q
def empty (q : GParam) : Offer q := ⟨∅,by simp⟩
def lift (y : Plan p) : Family := fun q _ _ =>
  if e : p=q then e ▸ y else fun _ s => if s = empty q then 1 else 0
def read (d : GInput p) (x : Family) := x p d.revenue d.knownBound
theorem recover (d : GInput p) (y : Plan p) : read d (lift y) = y := by simp [read,lift]
def available (s : Offer p) (i : Choice p) := Option.elim i True (fun j => j ∈ s.val)
theorem ok (s : Offer p) (i : Choice p) : available s i = compatible s i := by cases i <;> rfl

theorem forward (d : GInput p) (y : Plan p) (hy : (gold p).feasible d y) :
    (submitted p).feasible d (lift y) := by
  intro q sales cap h hp
  unfold lift
  split
  next e =>
    subst q
    have good : ∀ o ∈ h,compatible o.1 o.2 := by
      intro o ho
      rw [← ok]
      exact hp.2.2.2.2 o ho
    obtain ⟨a,b⟩ := hy h hp.2.2.2.1 good
    refine ⟨fun s => ⟨b s,?_⟩,a⟩
    rw [← a]
    exact Finset.single_le_sum (f:=y h) (fun i _ => b i) (Finset.mem_univ _)
  next => simp; intro a b; split <;> norm_num
theorem back (d : GInput p) (hd : (gold p).accepts d) (x : Family)
    (hx : (submitted p).feasible d x) : (gold p).feasible d (read d x) := by
  intro h ht hc
  have ext : ∀ o ∈ h, available o.1 o.2 := fun o ho => (ok _ _).symm ▸ hc o ho
  have pos := hd.2.2.1.trans hd.2.2.2.2.1
  have valid := hx p d.revenue d.knownBound h
    ⟨⟨hd.1,hd.2.1⟩,fun i => ⟨(hd.2.2.2.2.2.1 i).1,(hd.2.2.2.2.2.1 i).2.1⟩,pos,ht,ext⟩
  exact ⟨valid.2,fun s => (valid.1 s).1⟩
theorem visible (d : GInput p) (x : Family) :
   (submitted p).observe d x = (gold p).observe d (read d x) := by
  funext h s
  change (if h.length<p.horizon ∧ ∀ o ∈ h,available o.1 o.2 then read d x h s else 0) =
     (if h.length<p.horizon ∧ ∀ o ∈ h,compatible o.1 o.2 then read d x h s else 0)
  simp only [ok]

def weight (d : GInput p) (c : Hidden p) (s : Offer p) (i : Choice p) :=
  if c.outlier then c.law s i else Option.elim i 1 d.utility / (1+∑ j ∈ s.val,d.utility j)
def total (d : GInput p) (a : Plan p) (best : ℝ) (n : Nat) :=
  Nat.rec (motive:=fun _ => List (Obs p) → List (Past p) → ℝ)
    (fun _ _ => 0) (fun _ step path prior =>
      let c := d.adversary prior
      ∑ s, a path s*((best-reward d s) + ∑ i, if available s i then
        weight d c s i*step (path++[(s,i)]) (prior++[⟨c,(s,i)⟩]) else 0)) n

theorem probabilities (d : GInput p) (hd : (gold p).accepts d) (c : Hidden p) (hc : lawOK c.law)
    (s : Offer p) (i : Choice p) :
    0 ≤ choiceProb d c s i ∧
    (compatible s i → choiceProb d c s i = weight d c s i) ∧
    (¬ compatible s i → choiceProb d c s i=0) := by
  have pos : ∀ j, 0 ≤ d.utility j := fun j => (hd.2.2.2.2.2.1 j).2.2.1
  have den := Finset.sum_nonneg (s:=s.val) (fun j _ => pos j)
  unfold choiceProb weight
  split
  · exact ⟨((hc s).2 i).1,fun _ => rfl,((hc s).2 i).2⟩
  · cases i with
    | none =>
      simp [typical,compatible,Option.elim]
      positivity
    | some j =>
      by_cases h : j ∈ s.val
      · simp [typical,compatible,Option.elim,h]
        exact div_nonneg (pos j) (by positivity)
      · simp [typical,compatible,h]

theorem recurse (d : GInput p) (hd : (gold p).accepts d) (a : Plan p) (best : ℝ) (n : Nat)
    (h : List (Past p)) (count : Nat) (g : validEnvironment d n h count) :
    total d a best n (h.map Past.observed) h = expectation d a best n h := by
  induction n generalizing count h with
  | zero => rfl
  | succ n ih =>
    rw [validEnvironment] at g
    rw [expectation]
    unfold total
    dsimp only [Nat.rec]
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun v => a _ s*((best-reward d s)+v))
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨pos,eq,absent⟩ := probabilities d hd _ g.1 s i
    rw [ok]
    by_cases good : compatible s i
    · rw [if_pos good,← eq good]
      rcases pos.eq_or_lt with e|e
      · rw [← e,zero_mul,zero_mul]
      · have z := ih _ _ (g.2 s i good e)
        simp only [List.map_append,List.map_cons,List.map_nil,total] at z
        rw [z]
    · rw [if_neg good,absent good,zero_mul]

theorem payoff (d : GInput p) (hd : (gold p).accepts d) (x : Family) :
    (submitted p).value d x = (gold p).value d (read d x) :=
  recurse d hd _ _ _ _ _ hd.2.2.2.2.2.2
end Store
open Store
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd y hy
    refine ⟨lift y,forward d y hy,?_,?_⟩
    · rw [visible,recover]
    · rw [payoff d hd,recover]
  · exact fun d hd x h => ⟨read d x,back d hd x h,(visible d x).symm,(payoff d hd x).symm⟩
end
#print axioms Store.forward
#print axioms Store.back
#print axioms Store.recurse
#print axioms Store.payoff
#print axioms effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Store.forward
#check Store.back
#check Store.recurse
#check Store.payoff
#check effective
