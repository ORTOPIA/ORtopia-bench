import Parameterized
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- A fixed, admitted one-lot instance. The witness plan depends on M, but
the input does not. No claim is made about a change in the optimum. -/
namespace VisitCut
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option pp.proofs false

abbrev p : Parameter := ⟨2,1,1,0⟩
def data : Input p where
  parent := fun _ => 0
  pickup := fun _ => 0
  dropoff := fun _ => 1
  qty := fun _ => 1
  parentQty := fun _ => 1
  release := fun _ => 0
  deadline := fun _ => 3
  loadTime := fun _ => 1
  unloadTime := fun _ => 1
  origin := fun _ => 0
  available := fun _ => 0
  capacity := fun _ => 1
  docks := fun _ => 1
  travel := fun i j => if i = j then 0 else 1
  distance := fun i j => if i = j then 0 else 1
  setup := 0
  penalty := 1

def first : Visit p := ⟨0,1,0,0,1,[.pickup 0 0]⟩
def lastV (M : ℝ) : Visit p := ⟨1,1,2,M+2,M+3,[.delivery 0]⟩
def plan (M : ℝ) : Decision p := ⟨fun _ => [first, lastV M], fun _ => M+3⟩

theorem admitted : (model p).accepts data := by
  norm_num [model, data, p, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_one]

theorem external (M : ℝ) (pos : 0 < M) :
    externalInputs p data M (fun _ => 0) 0 (fun _ => []) (fun _ _ _ => none)
      (fun _ _ => none) := by
  norm_num [externalInputs, data, p, Fin.forall_fin_succ, Fin.exists_fin_succ,
    Fin.sum_univ_one, pos]

theorem feasible (M : ℝ) (pos : 0 < M) : (model p).feasible data (plan M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    rw [show (plan M).routes t = [first,lastV M] from rfl, processVisits]
    refine ⟨?_, le_rfl, ?_, le_rfl, le_rfl, by simp, [0], ?_, ?_⟩
    · norm_num [first, data]
    · norm_num [first, data, duration]
    · norm_num [first, data, processEvents]
    rw [processVisits]
    refine ⟨?_, ?_, ?_, le_rfl, le_rfl, fun _ => ⟨0, [], rfl⟩, [], ?_, ?_⟩
    · norm_num [first, lastV, data, p]
    · change (2 : ℝ) ≤ M + 2
      linarith
    · norm_num [lastV, data, duration]
    · rw [show (lastV M).events = [.delivery 0] from rfl, processEvents]
      exact ⟨[], rfl, rfl, by norm_num [data], by rw [processEvents]⟩
    · rw [processVisits]
  · intro l
    rw [Subsingleton.elim l (0 : Lot p), Fin.sum_univ_one, Fin.sum_univ_one]
    exact ⟨rfl, rfl⟩
  · intro t u i j v w diff h g site dock
    have ne := diff.resolve_left (not_not.mpr (Subsingleton.elim (α := Fin 1) t u))
    rcases i with _|_|i <;> rcases j with _|_|j <;>
      simp [plan] at h g ne <;> subst v <;> subst w <;>
      norm_num [first, lastV, p] at site
  · intro o
    rw [Subsingleton.elim o (0 : Order p)]
    refine ⟨⟨0, lastV M, 0, by simp [plan], by simp [lastV], rfl, rfl⟩, ?_⟩
    rintro z ⟨t,v,l,h,g,_,rfl⟩
    simp [plan] at h
    rcases h with rfl|rfl
    · simp [first] at g
    · exact le_rfl

theorem separation (M : ℝ) (pos : 0 < M) :
    externalInputs p data M (fun _ => 0) 0 (fun _ => []) (fun _ _ _ => none)
      (fun _ _ => none) ∧
    ¬ samePairs p data M (fun _ => 0) 0 (fun _ => []) (fun _ _ _ => none)
      (fun _ _ => none) := by
  refine ⟨external M pos, ?_⟩
  intro same
  obtain ⟨x, fx, hx, _⟩ :=
    ((same admitted).2 (plan M).routes ((model p).value data (plan M))).mpr
      ⟨plan M, feasible M pos, rfl, rfl⟩
  have rows := (fx.2.2.2.2.2.2.2.1 0 1)
  have bound := rows.2.2.2.2.2.1
  have graph := (fx.2.2.2.2.2.2.2.2.2.2.2.1 0).2.2
  unfold observed at hx
  rw [hx] at graph
  have eq := (graph ⟨1, by change 1 < 2; decide⟩ 1 rfl).2.2.2.2.1
  change M + 3 = _ at eq
  rw [← eq] at bound
  split_ifs at bound <;> linarith only [bound, pos]

end
end VisitCut
#print axioms VisitCut.admitted
#print axioms VisitCut.external
#print axioms VisitCut.feasible
#print axioms VisitCut.separation

theorem checkedFamilySeparation :
    ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧
      ∀ M : ℝ, 0 < M → ∃ a b c e f,
        externalInputs p d M a b c e f ∧ ¬ samePairs p d M a b c e f :=
  ⟨VisitCut.p, VisitCut.data, VisitCut.admitted,
    fun M h => ⟨_, _, _, _, _, VisitCut.separation M h⟩⟩
#print axioms checkedFamilySeparation

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4 aux5, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 ∧ ¬ samePairs p d aux0 aux1 aux2 aux3 aux4 aux5 :=
  by
    obtain ⟨p,d,h,t⟩ := checkedFamilySeparation
    exact ⟨p,d,h,1,t 1 zero_lt_one⟩
#print axioms extensionWitness
