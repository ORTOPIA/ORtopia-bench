import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
-- Audited reusable declarations from the r19 local typed submission.

namespace ModelJudge
set_option autoImplicit false

inductive Sense where
  | min | max
  deriving DecidableEq, Repr

/-- I is the common space of possible inputs, P the business decisions with
    their identities and units, and V the exact reported objective value.
    Each model owns its raw decision type, which may include private auxiliaries. -/
structure Model (I P V : Type) where
  Raw : I → Type
  accepts : I → Prop
  feasible : (i : I) → Raw i → Prop
  observe : (i : I) → Raw i → P
  value : (i : I) → Raw i → V
  sense : Sense

end ModelJudge



namespace AdaptedBookingScopes
open MeasureTheory
open scoped BigOperators Classical
noncomputable section
inductive Information | startingHorizon | printedHorizon
inductive ConditionalLaw | probabilityLaw | literalOnDefinedArguments
inductive DataScope | paper | uniformDescription
structure Parameter where
  legs : Nat
  itineraries : Nat
  decisions : Nat
  knownPeriods : Nat
abbrev I (p : Parameter) := Fin p.legs
abbrev J (p : Parameter) := Fin p.itineraries
abbrev T (p : Parameter) := Fin p.decisions
abbrev K (p : Parameter) := Fin p.knownPeriods
abbrev Request (p : Parameter) := J p → ℝ
abbrev Path (p : Parameter) := K p → Request p
abbrev Action (p : Parameter) := Option (J p)
structure Input (p : Parameter) where
  law : Measure (Path p)
  useSeats : I p → J p → Nat
  capacity : I p → ℝ
structure Rule (p : Parameter) where
  accept : T p → Path p → Action p
def offer {p : Parameter} (w : Path p) (t : Nat) (j : J p) : ℝ :=
  if ht : t < p.knownPeriods then w ⟨t,ht⟩ j else 0
def cdf {p : Parameter} (d : Input p) (t : K p) (j : J p) (z : ℝ) :=
  (d.law {w | w t j ≤ z}).toReal
def regular {p : Parameter} (d : Input p) : Prop :=
  p.decisions ≤ p.knownPeriods ∧ IsProbabilityMeasure d.law ∧ (∀ i, 0 ≤ d.capacity i) ∧
  (∀ j, ∃ group : Nat, ∀ i, d.useSeats i j=0 ∨ d.useSeats i j=group) ∧
  (∀ t : K p, (∀ᵐ w ∂d.law, (∀ j, 0 ≤ w t j) ∧ ∀ i j, 0<w t i → 0<w t j → i=j) ∧
    ∀ j, Integrable (fun w => w t j) d.law ∧ ContinuousOn (cdf d t j) (Set.Ioi 0)) ∧
  ∀ h : K p → Set (Request p), (∀ t, MeasurableSet (h t)) →
    d.law {w | ∀ t, w t ∈ h t} = ∏ t, d.law {w | w t ∈ h t}
def concrete {p : Parameter} (d : Input p) : Prop :=
  0<p.knownPeriods ∧ (∀ i, ∃ n : Nat, d.capacity i=(n : ℝ)) ∧
  ∀ t : K p, ∀ j : J p, ∃ b : ℝ, 0<b ∧ ∀ z : ℝ, 0≤z →
    cdf d t j z = cdf d t j 0 + (1-cdf d t j 0)*min 1 (z/b)
-- A true conditional distribution and the printed ratio can be imposed
-- simultaneously only on a restricted set of laws. No division by zero.
def literal {p : Parameter} (d : Input p) : Prop :=
  ∀ t j, 0 < 1-cdf d t j 0 → ∀ z : ℝ, 0 ≤ z →
     (d.law {w | 0<w t j ∧ w t j≤z}).toReal / (1-cdf d t j 0) =
     cdf d t j z / (1-cdf d t j 0)
def seen {p : Parameter} (info : Information) (t : T p) (w : Path p) : Path p :=
  let upper := match info with | .startingHorizon => p.decisions | .printedHorizon => p.knownPeriods
  fun k j => if t.val ≤ k.val ∧ k.val < upper then w k j else 0

theorem extraFareVisibleOnlyWithPrintedHorizon {p : Parameter} (t : T p) (k : K p)
    (j : J p) (w : Path p) (extra : p.decisions ≤ k.val) (positive : w k j ≠ 0) :
    seen .startingHorizon t w k j = 0 ∧ seen .printedHorizon t w k j ≠ 0 := by
  have past : t.val ≤ k.val := Nat.le_trans (Nat.le_of_lt t.isLt) extra
  simp [seen, Nat.not_lt.mpr extra, k.isLt, past, positive]
def seat {p : Parameter} (d : Input p) (i : I p) : Action p → Nat
  | none => 0
  | some j => d.useSeats i j
def rules {p : Parameter} (info : Information) (d : Input p) (a : Rule p) : Prop :=
  (∀ t, @Measurable _ _ (MeasurableSpace.comap (seen info t) inferInstance) ⊤ (a.accept t)) ∧
  ∀ᵐ w ∂d.law, ∀ i, (∑ t : T p, ((seat d i (a.accept t w)) : ℝ)) ≤ d.capacity i ∧
    ∀ t : T p, (seat d i (a.accept t w) : ℝ) ≤ d.capacity i -
       ∑ u : T p, if t.val < u.val then (seat d i (a.accept u w) : ℝ) else 0
def model (info : Information) (definition : ConditionalLaw) (scope : DataScope) (p : Parameter) :
    ModelJudge.Model (Input p) (Rule p) ℝ where
  Raw := fun _ => Rule p
  accepts := fun d => regular d ∧ (match scope with | .paper => True | .uniformDescription => concrete d) ∧
    (match definition with | .probabilityLaw => True | .literalOnDefinedArguments => literal d)
  feasible := rules info
  observe := fun _ a => a
  value := fun d a => ∫ w, ∑ t : T p, match a.accept t w with
    | none => 0
    | some j => offer w t.val j
    ∂d.law
  sense := .max
end
end AdaptedBookingScopes


namespace WholeReference
/- Numbered control (6), with integer seat capacities, uniform positive fares,
the actual conditional probability law, and the additional pre-decision
observations through the published last known period. -/
abbrev Parameter := AdaptedBookingScopes.Parameter
abbrev Input (p : Parameter) := AdaptedBookingScopes.Input p
abbrev Plan (p : Parameter) := AdaptedBookingScopes.Rule p
abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  let base := AdaptedBookingScopes.model .printedHorizon .probabilityLaw .uniformDescription p
  { base with accepts := fun d => base.accepts d ∧ 0<p.legs ∧ 0<p.itineraries }
end WholeReference

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := WholeReference.Value p
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => (GPlan p)
  accepts := fun _ => True
  feasible := fun d x => ((∀ v3 : (Fin (AdaptedBookingScopes.Parameter.decisions p)), ((∀ v8 : ((Fin (AdaptedBookingScopes.Parameter.knownPeriods p)) → ((Fin (AdaptedBookingScopes.Parameter.itineraries p)) → (ℝ))), (∀ v18 : ((Fin (AdaptedBookingScopes.Parameter.knownPeriods p)) → ((Fin (AdaptedBookingScopes.Parameter.itineraries p)) → (ℝ))), (((∀ v30 : (Fin (AdaptedBookingScopes.Parameter.knownPeriods p)), ((∀ v35 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((v8 v30 v35) ≥ ((0) : (ℝ)))) ∧ (∀ v47 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (∀ v51 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((((v8 v30 v47) > ((0) : (ℝ))) ∧ ((v8 v30 v51) > ((0) : (ℝ)))) → (v47 = v51)))))) ∧ (∀ v76 : (Fin (AdaptedBookingScopes.Parameter.knownPeriods p)), ((∀ v81 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((v18 v76 v81) ≥ ((0) : (ℝ)))) ∧ (∀ v93 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (∀ v97 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((((v18 v76 v93) > ((0) : (ℝ))) ∧ ((v18 v76 v97) > ((0) : (ℝ)))) → (v93 = v97)))))) ∧ (∀ v122 : (Fin (AdaptedBookingScopes.Parameter.knownPeriods p)), (∀ v126 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (((Fin.val v122) ≥ (Fin.val v3)) → ((v8 v122 v126) = (v18 v122 v126)))))) → (((AdaptedBookingScopes.Rule.accept x) v3 v8) = ((AdaptedBookingScopes.Rule.accept x) v3 v18))))) ∧ (∀ v156 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (Measurable (fun v161 : ((Fin (AdaptedBookingScopes.Parameter.knownPeriods p)) → ((Fin (AdaptedBookingScopes.Parameter.itineraries p)) → (ℝ))) => (if ((∀ v173 : (Fin (AdaptedBookingScopes.Parameter.knownPeriods p)), ((∀ v178 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((v161 v173 v178) ≥ ((0) : (ℝ)))) ∧ (∀ v190 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (∀ v194 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((((v161 v173 v190) > ((0) : (ℝ))) ∧ ((v161 v173 v194) > ((0) : (ℝ)))) → (v190 = v194)))))) ∧ (((AdaptedBookingScopes.Rule.accept x) v3 v161) = (Option.some v156))) then ((1) : (ℝ)) else ((0) : (ℝ)))))))) ∧ (∀ v233 : ((Fin (AdaptedBookingScopes.Parameter.knownPeriods p)) → ((Fin (AdaptedBookingScopes.Parameter.itineraries p)) → (ℝ))), (∀ v243 : (Fin (AdaptedBookingScopes.Parameter.decisions p)), (∀ v247 : (Fin (AdaptedBookingScopes.Parameter.legs p)), ((∀ v252 : (Fin (AdaptedBookingScopes.Parameter.knownPeriods p)), ((∀ v257 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((v233 v252 v257) ≥ ((0) : (ℝ)))) ∧ (∀ v269 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (∀ v273 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((((v233 v252 v269) > ((0) : (ℝ))) ∧ ((v233 v252 v273) > ((0) : (ℝ)))) → (v269 = v273)))))) → ((∑ v299 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (if (((AdaptedBookingScopes.Rule.accept x) v243 v233) = (Option.some v299)) then (↑(((AdaptedBookingScopes.Input.useSeats d) v247 v299)) : (ℝ)) else ((0) : (ℝ)))) ≤ (((AdaptedBookingScopes.Input.capacity d) v247) - (∑ v327 : (Fin (AdaptedBookingScopes.Parameter.decisions p)), (if (v327 > v243) then (∑ v335 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (if (((AdaptedBookingScopes.Rule.accept x) v327 v233) = (Option.some v335)) then (↑(((AdaptedBookingScopes.Input.useSeats d) v247 v335)) : (ℝ)) else ((0) : (ℝ)))) else ((0) : (ℝ)))))))))) ∧ (∀ v361 : ((Fin (AdaptedBookingScopes.Parameter.knownPeriods p)) → ((Fin (AdaptedBookingScopes.Parameter.itineraries p)) → (ℝ))), (∀ v371 : (Fin (AdaptedBookingScopes.Parameter.legs p)), ((∀ v376 : (Fin (AdaptedBookingScopes.Parameter.knownPeriods p)), ((∀ v381 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((v361 v376 v381) ≥ ((0) : (ℝ)))) ∧ (∀ v393 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (∀ v397 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), ((((v361 v376 v393) > ((0) : (ℝ))) ∧ ((v361 v376 v397) > ((0) : (ℝ)))) → (v393 = v397)))))) → ((∑ v423 : (Fin (AdaptedBookingScopes.Parameter.decisions p)), (∑ v427 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (if (((AdaptedBookingScopes.Rule.accept x) v423 v361) = (Option.some v427)) then (↑(((AdaptedBookingScopes.Input.useSeats d) v371 v427)) : (ℝ)) else ((0) : (ℝ))))) ≤ ((AdaptedBookingScopes.Input.capacity d) v371))))))
  observe := fun d x => x
  value := fun d x => (∫ v455 : ((Fin (AdaptedBookingScopes.Parameter.knownPeriods p)) → ((Fin (AdaptedBookingScopes.Parameter.itineraries p)) → (ℝ))), (∑ v465 : (Fin (AdaptedBookingScopes.Parameter.decisions p)), (∑ v469 : (Fin (AdaptedBookingScopes.Parameter.itineraries p)), (if (((AdaptedBookingScopes.Rule.accept x) v465 v455) = (Option.some v469)) then (∑ v482 : (Fin (AdaptedBookingScopes.Parameter.knownPeriods p)), (if ((Fin.val v482) = (Fin.val v465)) then (v455 v482 v469) else ((0) : (ℝ)))) else ((0) : (ℝ))))) ∂(AdaptedBookingScopes.Input.law d))
  sense := ModelJudge.Sense.max
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
def airline (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  let base := AdaptedBookingScopes.model .printedHorizon .probabilityLaw .paper p
  {base with accepts := fun d => base.accepts d ∧ 0<p.legs ∧ 0<p.itineraries}
theorem previous (p : GParam) (d : GInput p) (hd : (gold p).accepts d) :
    (airline p).accepts d := ⟨⟨hd.1.1,trivial,trivial⟩,hd.2⟩
#print axioms previous
open AdaptedBookingScopes MeasureTheory Filter
open scoped BigOperators
namespace Booking
variable {p : GParam}
abbrev Valid (w : Path p) : Prop :=
  ∀ t, (∀ j, w t j ≥ 0) ∧ ∀ i j, 0 < w t i ∧ 0 < w t j → i=j
abbrev Seats (d : Input p) (i : I p) (a : Action p) : ℝ := AdaptedBookingScopes.seat d i a
abbrev Fit (d : Input p) (x : Rule p) (w : Path p) : Prop :=
  ∀ i, (∑ t, Seats d i (x.accept t w)) ≤ d.capacity i ∧
    ∀ t, Seats d i (x.accept t w) ≤ d.capacity i -
       ∑ u, if t.val < u.val then Seats d i (x.accept u w) else 0
abbrev Same (d : Input p) (x y : Rule p) : Prop :=
  ∀ᵐ w ∂d.law, ∀ t, x.accept t w = y.accept t w
abbrev Mask (t : T p) : Path p → Path p := AdaptedBookingScopes.seen .printedHorizon t
local instance : MeasurableSpace (Action p) := ⊤
theorem valid_ae (d : Input p) (hd : (airline p).accepts d) :
    ∀ᵐ w ∂d.law, Valid w := by
  apply ae_all_iff.mpr
  intro t
  filter_upwards [(hd.1.1.2.2.2.2.1 t).1] with w hw
  exact ⟨hw.1,fun i j h => hw.2 i j h.1 h.2⟩
theorem selection (d : Input p) (i : I p) (a : Action p) :
    (∑ j, if a=some j then (d.useSeats i j:ℝ) else 0) = Seats d i a := by
  cases a with
  | none => simp [Seats]; exact (Nat.cast_zero (R:=ℝ)).symm
  | some k => simp [Seats]; rfl
theorem fare (w : Path p) (t : T p) (a : Action p) :
    (∑ j, if a=some j then (∑ k, if k.val=t.val then w k j else 0) else 0) =
      (match a with | none => 0 | some j => AdaptedBookingScopes.offer w t.val j) := by
  cases a with
  | none => simp
  | some j =>
    simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : t.val < p.knownPeriods
    · rw [Finset.sum_eq_single (⟨t.val,h⟩:K p)]
      · change (if t.val = t.val then _ else _) = (if e : t.val < p.knownPeriods then w ⟨t.val,e⟩ j else 0)
        rw [if_pos rfl,dif_pos h]
      · exact fun k _ ne => if_neg (fun e => ne (Fin.ext e))
      · simp
    · have ne (k : K p) : k.val ≠ t.val := fun e => h (e ▸ k.isLt)
      change _ = (if e : t.val < p.knownPeriods then w ⟨t.val,e⟩ j else 0)
      simp [ne,h]
theorem val (d : Input p) (x y : Rule p) (h : Same d x y) :
    (airline p).value d x = (submitted p).value d y := by
  apply integral_congr_ae
  filter_upwards [h] with w hw
  apply Finset.sum_congr rfl
  intro t _
  rw [hw t]
  exact (fare w t _).symm
theorem mask_valid (t : T p) (w : Path p) (hw : Valid w) :
    Valid (Mask t w) := by
  intro k
  change (∀ j, (if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k j else 0) ≥ 0) ∧
    ∀ i j, 0 < (if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k i else 0) ∧
      0 < (if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k j else 0) → i=j
  split
  · exact hw k
  · simp
theorem mask_meas (t : T p) : Measurable (Mask t) := by
  refine measurable_pi_lambda _ (fun k => measurable_pi_lambda _ (fun j => ?_))
  change Measurable (fun w : Path p => if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k j else 0)
  split
  · exact (measurable_pi_apply j).comp (measurable_pi_apply k)
  · exact measurable_const
theorem causal (d : Input p) (x : Rule p) (hx : (airline p).feasible d x)
    (t : T p) (w v : Path p) (h : ∀ k j, k.val ≥ t.val → w k j = v k j) :
    x.accept t w = x.accept t v := by
  have eq : Mask t w = Mask t v := by
    funext k j
    change (if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k j else 0) =
       (if t.val ≤ k.val ∧ k.val < p.knownPeriods then v k j else 0)
    split
    · exact h k j (by tauto)
    · rfl
  obtain ⟨s,_,hs⟩ := hx.1 t (show @MeasurableSet (Action p) ⊤ {x.accept t v} by trivial)
  have hv : Mask t v ∈ s := by
    change v ∈ Mask t ⁻¹' s
    rw [hs]; exact rfl
  have hw : w ∈ Mask t ⁻¹' s := by
    change Mask t w ∈ s
    rw [eq]; exact hv
  rw [hs] at hw
  exact hw
def gate (x : Rule p) (t : T p) (w : Path p) : Action p :=
  if Valid w then x.accept t w else none
def clean (x : Rule p) : Rule p := ⟨fun t w => gate x t (Mask t w)⟩
theorem gate_meas (d : Input p) (x : Rule p) (hx : (submitted p).feasible d x)
    (t : T p) : Measurable (gate x t) := by
  have someMeas (j : J p) : MeasurableSet (gate x t ⁻¹' {some j}) := by
    have eq : gate x t ⁻¹' {some j} = (fun w : Path p =>
        if Valid w ∧ x.accept t w = some j then (1:ℝ) else 0) ⁻¹' {1} := by
      ext w
      simp only [Set.mem_preimage,Set.mem_singleton_iff,gate]
      split <;> rename_i h
      · split <;> simp_all only [and_self, true_and, eq_self_iff_true, zero_ne_one, not_true_eq_false, not_false_eq_true] <;> tauto
      · split
        · tauto
        · simp
    rw [eq]
    exact (hx.1 t).2 j (measurableSet_singleton _)
  have single (a : Action p) : MeasurableSet (gate x t ⁻¹' {a}) := by
    cases a with
    | some j => exact someMeas j
    | none =>
      have eq : gate x t ⁻¹' {none} = (⋃ j, gate x t ⁻¹' {some j})ᶜ := by
        ext w
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_compl_iff,Set.mem_iUnion]
        cases gate x t w <;> simp
      rw [eq]
      exact (MeasurableSet.iUnion someMeas).compl
  intro s _
  have eq : gate x t ⁻¹' s = ⋃ a : s, gate x t ⁻¹' {a.val} := by ext; simp
  rw [eq]
  exact MeasurableSet.iUnion (fun a => single a.val)
theorem backwards (d : Input p) (hd : (airline p).accepts d) (x : Rule p)
    (hx : (submitted p).feasible d x) :
    (airline p).feasible d (clean x) ∧ Same d (clean x) x := by
  have eq (w : Path p) (hw : Valid w) (t : T p) : (clean x).accept t w = x.accept t w := by
    change gate x t (Mask t w) = _
    rw [gate,if_pos (mask_valid t w hw)]
    apply (hx.1 t).1
    refine ⟨mask_valid t w hw,hw,?_⟩
    intro k j hk
    exact if_pos ⟨hk,k.isLt⟩
  refine ⟨⟨?_,?_⟩,(valid_ae d hd).mono eq⟩
  · intro t s hs
    exact ⟨gate x t ⁻¹' s,gate_meas d x hx t hs,rfl⟩
  · filter_upwards [valid_ae d hd] with w hw
    intro i
    obtain ⟨_,f,g⟩ := hx
    constructor
    · have h := g w i hw
      simp only [selection] at h
      simpa only [eq w hw] using h
    · intro t
      have h := f w t i hw
      simp only [selection] at h
      simpa only [eq w hw] using h
def fitsNow (d : Input p) (x : Rule p) (t : T p) (w : Path p) : Prop :=
  ∀ i, Seats d i (x.accept t w) ≤ d.capacity i -
       ∑ u, if t.val < u.val then Seats d i (x.accept u w) else 0
def clip (d : Input p) (x : Rule p) : Rule p :=
  ⟨fun t w => if fitsNow d x t w then x.accept t w else none⟩
theorem old_meas (d : Input p) (x : Rule p) (hx : (airline p).feasible d x) (t : T p) :
    Measurable (x.accept t) := by
  intro s _
  obtain ⟨v,hv,eq⟩ := hx.1 t (show @MeasurableSet (Action p) ⊤ s by trivial)
  rw [← eq]
  exact mask_meas t hv
theorem clip_meas (d : Input p) (x : Rule p) (hx : (airline p).feasible d x) (t : T p) :
    Measurable ((clip d x).accept t) := by
  have h (i : I p) (u : T p) : Measurable (fun w => Seats d i (x.accept u w)) :=
    (show Measurable (Seats d i) from fun _ _ => trivial).comp (old_meas d x hx u)
  have m : MeasurableSet {w | fitsNow d x t w} := by
    simp only [fitsNow,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_le (h i t)
    apply Measurable.const_sub
    apply Finset.measurable_sum
    intro u _
    by_cases hu : t.val < u.val
    · simp only [if_pos hu]; exact h i u
    · simp only [if_neg hu]; exact measurable_const
  exact Measurable.ite m (old_meas d x hx t) measurable_const
theorem valid_meas : MeasurableSet {w : Path p | Valid w} := by
  have m (k : K p) (j : J p) : Measurable (fun w : Path p => w k j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply k)
  simp only [Valid,Set.setOf_forall,Set.setOf_and]
  refine MeasurableSet.iInter (fun k => MeasurableSet.inter
    (MeasurableSet.iInter (fun j => measurableSet_le measurable_const (m k j)))
    (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))))
  by_cases h : i=j
  · simp [h]
  · simp only [h, imp_false]
    exact ((measurableSet_lt measurable_const (m k i)).inter
      (measurableSet_lt measurable_const (m k j))).compl
theorem clip_causal (d : Input p) (x : Rule p) (hx : (airline p).feasible d x)
    (t : T p) (w v : Path p) (h : ∀ k j, k.val ≥ t.val → w k j = v k j) :
    (clip d x).accept t w = (clip d x).accept t v := by
  have agree (u : T p) (hu : t.val ≤ u.val) :=
    causal d x hx u w v (fun k j hk => h k j (hu.trans hk))
  have hsum (i : I p) : (∑ u, if t.val < u.val then Seats d i (x.accept u w) else 0) =
      ∑ u, if t.val < u.val then Seats d i (x.accept u v) else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    split
    · rw [agree u (by omega)]
    · rfl
  simp only [clip, fitsNow, agree t le_rfl, hsum]
  split <;> rfl
theorem free (d : Input p) (i : I p) : Seats d i none = 0 := Nat.cast_zero
theorem nn (d : Input p) (i : I p) (a : Action p) : 0 ≤ Seats d i a := Nat.cast_nonneg _
theorem total (d : Input p) (hd : (airline p).accepts d) (x : Rule p) (w : Path p) (i : I p) :
    (∑ u, Seats d i ((clip d x).accept u w)) ≤ d.capacity i := by
  let s := Finset.univ.filter (fun u => (clip d x).accept u w ≠ none)
  by_cases hs : s.Nonempty
  · let t := s.min' hs
    have ht : (clip d x).accept t w ≠ none := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have fit : fitsNow d x t w := by
      by_contra nf
      exact ht (if_neg nf)
    have bound := (le_sub_iff_add_le.mp (fit i))
    apply le_trans _ bound
    calc
      _ ≤ ∑ u, ((if t=u then Seats d i (x.accept t w) else 0) +
        (if t.val < u.val then Seats d i (x.accept u w) else 0)) := by
          apply Finset.sum_le_sum
          intro u _
          rcases lt_trichotomy u t with l|e|g
          · have no : (clip d x).accept u w = none := by
              by_contra h
              have : t ≤ u := Finset.min'_le s _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
              exact (not_le_of_lt l) this
            rw [no,free]
            exact add_nonneg (ite_nonneg (nn _ _ _) le_rfl) (ite_nonneg (nn _ _ _) le_rfl)
          · subst u
            simp only [clip,if_pos fit,if_pos rfl,lt_self_iff_false, if_false,add_zero]
            exact le_rfl
          · rw [if_neg (ne_of_lt g),zero_add,if_pos (show t.val < u.val from g)]
            by_cases f : fitsNow d x u w
            · exact le_of_eq (congrArg (Seats d i) (if_pos f))
            · rw [show (clip d x).accept u w = none from if_neg f,free]; exact nn _ _ _
      _ = _ := by simp [Finset.sum_add_distrib]
  · have no (u : T p) : (clip d x).accept u w = none := by
      by_contra h
      exact hs ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    simpa only [no,free,Finset.sum_const_zero] using (hd.1.1.2.2.1 i)
theorem forward (d : Input p) (hd : (airline p).accepts d) (x : Rule p)
    (hx : (airline p).feasible d x) :
    (submitted p).feasible d (clip d x) ∧ Same d x (clip d x) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t
    refine ⟨fun w v h => clip_causal d x hx t w v h.2.2,?_⟩
    intro j
    exact Measurable.ite (valid_meas.inter (clip_meas d x hx t (show @MeasurableSet
      (Action p) ⊤ {some j} by trivial))) measurable_const measurable_const
  · intro w t i _
    simp only [selection]
    apply le_sub_iff_add_le.mpr
    apply le_trans _ (total d hd x w i)
    let a := fun u => Seats d i ((clip d x).accept u w)
    have eq : a t = ∑ u, if t=u then a u else 0 := by simp
    change a t + (∑ u, if u>t then a u else 0) ≤ ∑ u, a u
    rw [eq, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : t=u
    · subst u; simp
    · rw [if_neg hu,zero_add]
      split
      · exact le_rfl
      · exact nn _ _ _
  · intro w i _
    simp only [selection]
    exact total d hd x w i
  · filter_upwards [hx.2] with w hw
    intro t
    exact (if_pos (show fitsNow d x t w from fun i => (hw i).2 t)).symm
def onPaths (p : GParam) (m : ModelJudge.Model (Input p) (Rule p) ℝ) :
    ModelJudge.Model (Input p) (Rule p → Prop) ℝ where
  Raw := m.Raw
  accepts := m.accepts
  feasible := m.feasible
  observe := fun d x => Same d (m.observe d x)
  value := m.value
  sense := m.sense
theorem obs (d : Input p) (x y : Rule p) (h : Same d x y) :
    Same d x = Same d y := by
  funext z
  apply propext
  constructor
  · intro o
    filter_upwards [h,o] with w hw ow
    exact fun t => (hw t).symm.trans (ow t)
  · intro o
    filter_upwards [h,o] with w hw ow
    exact fun t => (hw t).trans (ow t)
end Booking
open Booking

-- policyClass, current, cumulative and attain on a given joint law.
-- Transport the optimising policy itself, keeping its actions a.s.
theorem implement (p : GParam) (d : GInput p) (hd : (gold p).accepts d) (x : Rule p)
    (hx : (submitted p).feasible d x)
    (opt : ∀ z, (submitted p).feasible d z → (submitted p).value d z ≤ (submitted p).value d x) :
    (gold p).feasible d (clean x) ∧ Same d (clean x) x ∧
    (gold p).value d (clean x) = (submitted p).value d x ∧
    ∀ y, (gold p).feasible d y → (gold p).value d y ≤ (gold p).value d (clean x) := by
  have ha := previous p d hd
  obtain ⟨h,e⟩ := backwards d ha x hx
  refine ⟨h,e,val d _ _ e,?_⟩
  intro y hy
  obtain ⟨g,t⟩ := forward d ha y hy
  exact ((val d _ _ t).trans_le (opt _ g)).trans_eq (val d _ _ e).symm
-- accept, reject, threshold, ruleDomain. All actions including alternatives
-- with zero fare are compared. Bound on continuation comes from values.
def thresholdRule {J : Type} [DecidableEq J] (fit : J → Prop) (C : Option J → ℝ)
    (j : J) (a : ℝ) : Option J :=
  if fit j ∧ 0 < a ∧ C none-C (some j) ≤ a then some j else none
def scoreAt {J : Type} [DecidableEq J] (C : Option J → ℝ)
    (j : J) (a : ℝ) (u : Option J) := (if u=some j then a else 0)+C u
theorem argmax {J : Type} [DecidableEq J] (fit : J → Prop) (C : Option J → ℝ)
    (j : J) (a : ℝ) (mono : ∀ k, fit k → C (some k) ≤ C none)
    (u : Option J) (hu : ∀ k, u=some k → fit k) :
    scoreAt C j a u ≤ scoreAt C j a (thresholdRule fit C j a) := by
  unfold thresholdRule
  split
  · rename_i h
    have h₀ := h.2.2
    cases u with
    | none => simp [scoreAt]; linarith
    | some k =>
      by_cases eq : k=j
      · subst k
        exact le_rfl
      · simp [scoreAt,eq]
        linarith [mono k (hu _ rfl)]
  · rename_i h
    cases u with
    | none => exact le_rfl
    | some k =>
      have f := hu k rfl
      have b := mono k f
      by_cases eq : k=j
      · subst k
        simp [scoreAt]
        by_contra! bad
        exact h ⟨f, by linarith, by linarith⟩
      · simpa [scoreAt,eq] using b
#print axioms implement
#print axioms argmax
end
namespace FareAudit
noncomputable section
open MeasureTheory intervalIntegral
open scoped Interval
-- Exact two-part uniform expectation, before dividing by interval width.
-- Below the cutoff reject and get R; above it get the observed fare plus A.
def splitPay (l u t R A : ℝ) := (t-l)*R + (u^2-t^2)/2 + (u-t)*A
theorem integrate (l u t R A : ℝ) :
    (∫ _r in l..t, R) + (∫ r in t..u, r+A) = splitPay l u t R A := by
  rw [intervalIntegral.integral_add
      ((show Continuous (fun r : ℝ => r) from continuous_id).intervalIntegrable _ _)
      ((show Continuous (fun _ : ℝ => A) from continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id]
  simp only [splitPay,smul_eq_mul]
  ring
-- One leg, two seats. At t=1 a single booking U[0,2]. At t=2 a single
-- booking U[1/2,3/2]. At t=3 one- and two-person bookings each have
-- probability 1/2 with independent conditional fares U[0,3].
-- With two seats remaining at t=2, take both singles (value 2).
-- With one seat remaining reject to earn 1 tomorrow, accept to earn r.
def mid (z : ℝ) := splitPay (1/2) (3/2) z 1 0
def actual (x y z : ℝ) :=
  (splitPay 0 3 x 2 (mid z) + splitPay 0 3 y 2 0)/6
def clipTo (l u x : ℝ) := max l (min u x)
theorem interior (l u x t : ℝ) (h₁ : l<t) (h₂ : t<u) (e : clipTo l u x=t) : x=t := by
  unfold clipTo at e
  rw [max_def] at e
  split at e
  · rw [min_def] at e
    split at e <;> linarith
  · linarith
theorem exactLoss (x y z : ℝ) :
    actual (7/8) 2 1 - actual x y z =
      (x-7/8)^2/12 + (y-2)^2/12 + (3-x)*(z-1)^2/12 := by
  unfold actual mid splitPay
  ring
theorem optimalRequires (x y z : ℝ) (h : x≤3)
    (pay : actual (7/8) 2 1 ≤ actual x y z) : x=7/8 ∧ y=2 ∧ z=1 := by
  have gap := exactLoss x y z
  have nn := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (z-1))
  have e : (x-7/8)^2=0 := by linarith [sq_nonneg (x-7/8),sq_nonneg (y-2)]
  have hx := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  have f : (y-2)^2=0 := by linarith [sq_nonneg (x-7/8),sq_nonneg (y-2)]
  have hy := sub_eq_zero.mp (sq_eq_zero_iff.mp f)
  rw [hx,hy] at gap pay
  have g : (z-1)^2=0 := by linarith [sq_nonneg (z-1)]
  exact ⟨hx,hy,sub_eq_zero.mp (sq_eq_zero_iff.mp g)⟩
-- Manuscript mixture, integral, gain, bellman, threshold, accept.
-- m is any continuation from the final single; allow any new b>0
-- and probability p for the middle single, even p<1. No fictitious
-- two-person requests are introduced when the input has none.
def upside (m b : ℝ) := if m<b then (b-m)^2/(2*b) else 0
def pairValue (m b p : ℝ) := m+p*b/2
def singleValue (m b p : ℝ) := m+p*upside m b
def realizedRevenue (m b p : ℝ) :=
  actual (clipTo 0 3 (pairValue m b p - singleValue m b p))
    (clipTo 0 3 (pairValue m b p)) (clipTo (1/2) (3/2) m)
theorem noUniformPolicy (m b p : ℝ) (hb : 0<b) (hp : p≤1) :
    realizedRevenue m b p < actual (7/8) 2 1 := by
  by_contra! he
  obtain ⟨ex,ey,ez⟩ := optimalRequires _ _ _
    (show clipTo 0 3 (pairValue m b p-singleValue m b p) ≤ 3 from
      max_le (by norm_num) (min_le_left _ _)) he
  have hm := interior _ _ _ _ (by norm_num) (by norm_num) ez
  have hx := interior _ _ _ _ (by norm_num) (by norm_num) ex
  have hy := interior _ _ _ _ (by norm_num) (by norm_num) ey
  subst m
  rw [hy] at hx
  unfold pairValue at hy
  have eq : p*b=2 := by linarith
  have lb : 2 ≤ b := by nlinarith
  unfold singleValue upside at hx
  rw [if_pos (show 1<b by linarith)] at hx
  have g : p*((b-1)^2/(2*b)) = 1/8 := by linarith
  rw [←mul_div_assoc] at g
  have mul := (div_eq_iff (show 2*b≠0 by positivity)).mp g
  have impossible : 2*(b-1)^2 = b^2/4 := by
    calc
      2*(b-1)^2 = (p*(b-1)^2)*b := by calc
        _ = (p*b)*(b-1)^2 := by rw [eq]
        _ = _ := by ring
      _ = b^2/4 := by rw [mul]; ring
  nlinarith [sq_nonneg (b-2)]
#print axioms integrate
#print axioms exactLoss
#print axioms noUniformPolicy
end
end FareAudit