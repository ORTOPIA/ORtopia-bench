import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

open WholeReference MeasureTheory
noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000

-- On the public abstract interface a day may be terminal at its initial state.
-- Reference actions at k > 0 are then unconstrained except for measurability.
abbrev small459 : Parameter := ⟨Unit,Unit,Unit,⊤⟩
def sample459 : Input small459 :=
  ⟨(),∅,1,1,fun _ _ => 0,Measure.dirac (),fun _ _ => none,⊤,⊤,
   fun _ s _ => s.pending,fun _ _ => true,.general,false⟩
def policy459 : Plan small459 := fun k _ =>
  if k = 0 then ⟨∅,()⟩ else ⟨{()},()⟩

theorem route459 (t : ℝ) (ht : 0 ≤ t) :
    route sample459 () ∅ t := by
  refine ⟨0,fun _ => (),rfl,rfl,Set.empty_subset _,?_⟩
  simpa using ht

theorem good459 : (model small459).accepts sample459 := by
  change dataValid sample459
  refine ⟨?_,zero_le_one,fun _ _ => le_rfl,route459 1 zero_le_one,?_,?_,?_⟩
  · change IsProbabilityMeasure (Measure.dirac (() : small459.Sample))
    infer_instance
  · intro ω i t v e
    contradiction
  · intro _; rfl
  · intro e; contradiction

theorem usable459 : (model small459).feasible sample459 policy459 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    exact measurable_const
  · intro ω k hk
    cases k with
    | zero =>
      refine ⟨le_rfl,zero_le_one,?_,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
      · refine ⟨?_,Or.inr (Or.inr rfl),?_,?_,?_⟩
        · simp [policy459]
        · intro _
          simp [trace,beginDay,initial,post,policy459,sample459]
        · change route sample459 () (post (initial sample459) (policy459 0 (initial sample459))) _
          have hr := route459 0 le_rfl
          simpa [post,trace,initial,beginDay,sample459,policy459] using hr
        · intro _ _
          simp [trace,beginDay,initial,post,policy459,sample459]
      · intro z
        contradiction
    | succ k =>
      have e := hk 0 (Nat.succ_pos _)
      contradiction
  · exact Filter.eventually_of_forall (fun _ => ⟨0,rfl⟩)
  · intro _ _; trivial

theorem impossible459 (p : Parameter) (d : Input p) (x : (submitted p).Raw d)
    (hf : (submitted p).feasible d x)
    (hit : ((submitted p).observe d x 1 (initial d)).accept = {d.depot}) : False := by
  have inspect := hf.2.2.1 1 (initial d)
  change (x.2.1 1 (initial d)).accept = {d.depot} at hit
  dsimp only at inspect
  split at inspect
  · rename_i hs
    split at inspect
    · have hmem : d.depot ∈ (x.2.1 1 (initial d)).accept := hit.symm ▸ Finset.mem_singleton_self _
      have hb := inspect.2
      change d.depot ∈ ({l | l ∈ (x.2.1 1 (initial d)).accept} : Set p.Location) at hmem
      rw [hb] at hmem
      exact hmem.1
    · have hp := (hf.2.1 1).2 (initial d)
      dsimp only at hp
      rw [if_pos hs] at hp
      obtain ⟨s2,_,hok⟩ := hp.1
      obtain ⟨l,hl,hn⟩ := hok.1.1.2
      rw [inspect] at hit
      rw [hit] at hl
      have he := Finset.mem_singleton.mp hl
      subst l
      exact hn hs.1
  · rw [inspect] at hit
    change (∅ : Finset p.Location) = {d.depot} at hit
    have hmem : d.depot ∈ (∅ : Finset p.Location) := by rw [hit]; simp
    exact Finset.not_mem_empty _ hmem

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro e
  have hr : PlanGraph.Reachable (model small459) sample459 policy459
      ((model small459).value sample459 policy459) := ⟨policy459,usable459,rfl,rfl⟩
  obtain ⟨x,hf,hx,_⟩ := ((e small459).2 sample459 good459 _ _).mp hr
  apply impossible459 small459 sample459 x hf
  rw [hx]
  rfl

#print axioms verified
end
