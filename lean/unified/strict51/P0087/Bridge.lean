import Source
import Fragment
import PlanGraph

/- A singleton of each official axis suffices for a whole-graph counterexample.
   Input conversion only uses exact real-to-natural conversions on its domain.
   The manuscript retains its exogenous loss threshold. -/
namespace Strict087
open WholeReference FiniteP0087
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

def ids : Finset ℤ := {0}
def shape : Axes := ⟨ids, ids, ids, ids⟩
abbrev Label := ↥ids
def pt : Label := ⟨0, by simp [ids]⟩

theorem oneSum (f : Label → ℝ) : (∑ i, f i) = f pt := by
  have h : (Finset.univ : Finset Label) = {pt} := by
    ext i
    rw [Finset.mem_singleton]
    have e : i = pt := Subtype.ext (by simpa [ids,pt] using i.property)
    simp [e]
  rw [h, Finset.sum_singleton]

def code (b : Bool) : ℝ := if b then 1 else 0
def asNat (z : ℝ) : ℕ := if h : ∃ n : ℕ, (n : ℝ) = z then h.choose else 0
theorem asOne : asNat 1 = 1 := by
  have ex : ∃ n : ℕ, (n : ℝ) = 1 := ⟨1, Nat.cast_one⟩
  rw [asNat, dif_pos ex]
  exact_mod_cast ex.choose_spec

abbrev RefData := Input p087Size
abbrev RefPlan := Plan p087Size
abbrev Record := Decision shape

def j : Fin 1 := 0

def encode (d : RefData) (τ : ℝ) : Data shape where
  v0 := fun _ _ => code (d.doctorEligible j j)
  v1 := fun _ _ => code (d.roomEligible j j)
  v2 := fun _ => code (d.regular j)
  v3 := fun _ => code (d.callable j)
  v4 := fun _ => d.shiftStart j
  v5 := fun _ => d.shiftEnd j
  v6 := d.mStart
  v7 := d.endTime
  v8 := d.mSeq
  v9 := d.mDoctor
  v10 := d.mRoom
  v11 := fun _ _ => asNat (d.duration j j)
  v12 := fun _ => asNat (d.idleDoctorRate j)
  v13 := fun _ => asNat (d.overtimeDoctorRate j)
  v14 := fun _ => asNat (d.idleRoomRate j)
  v15 := fun _ => asNat (d.overtimeRoomRate j)
  v16 := fun _ => asNat (d.waitRate j)
  v17 := τ
  v18 := fun _ => asNat (d.openFee j)
  v19 := fun _ => asNat (d.summonFee j)
  v20 := d.confidence

def representable (d : RefData) : Prop :=
  (asNat (d.duration j j) : ℝ) = d.duration j j ∧
  (asNat (d.idleDoctorRate j) : ℝ) = d.idleDoctorRate j ∧
  (asNat (d.overtimeDoctorRate j) : ℝ) = d.overtimeDoctorRate j ∧
  (asNat (d.idleRoomRate j) : ℝ) = d.idleRoomRate j ∧
  (asNat (d.overtimeRoomRate j) : ℝ) = d.overtimeRoomRate j ∧
  (asNat (d.waitRate j) : ℝ) = d.waitRate j ∧
  (asNat (d.openFee j) : ℝ) = d.openFee j ∧
  (asNat (d.summonFee j) : ℝ) = d.summonFee j

def project (τ : ℝ) (x : Record) : RefPlan where
  doctor := fun _ _ => decide (x.v21 pt pt = 1)
  room := fun _ _ => decide (x.v22 pt pt = 1)
  opened := fun _ => decide (x.v23 pt = 1)
  summoned := fun _ => decide (x.v24 pt = 1)
  planned := fun _ => x.v25 pt
  before := fun _ _ => decide (x.v26 pt pt = 1)
  doctorOrder := fun _ _ _ => decide (x.v27 pt pt pt = 1)
  roomOrder := fun _ _ _ => decide (x.v28 pt pt pt = 1)
  threshold := τ
  excess := fun _ => x.v35 pt
  actual := fun _ _ => x.v29 pt pt
  wait := fun _ _ => x.v32 pt pt
  overtimeDoctor := fun _ _ => x.v30 pt pt
  overtimeRoom := fun _ _ => x.v31 pt pt
  idleDoctor := fun _ _ => x.v33 pt pt
  idleRoom := fun _ _ => x.v34 pt pt

def candidate (τ : ℝ) : ModelJudge.Model RefData RefPlan ℝ where
  Raw := fun _ => Record
  accepts := fun d => representable d ∧ (realModel shape).accepts (encode d τ)
  feasible := fun d x => (realModel shape).feasible (encode d τ) x
  observe := fun _ => project τ
  value := fun d x => (realModel shape).value (encode d τ) x
  sense := (realModel shape).sense

theorem valid (τ : ℝ) : (candidate τ).accepts p087Data := by
  change representable p087Data ∧ inputs (encode p087Data τ) ∧ defined (encode p087Data τ)
  norm_num [representable, p087Data, asOne, inputs, defined, row000, row001, row002,
    row003, row004, code, encode, shape, ids]

def records (x : Record) : P087Records :=
  ⟨x.v21 pt pt, x.v22 pt pt, x.v23 pt, x.v24 pt, x.v25 pt,
   x.v26 pt pt, x.v27 pt pt pt, x.v28 pt pt pt, x.v29 pt pt,
   x.v30 pt pt, x.v31 pt pt, x.v32 pt pt, x.v33 pt pt, x.v34 pt pt, x.v35 pt⟩

theorem restrictions (τ : ℝ) (x : Record)
    (h : (candidate τ).feasible p087Data x) : p087Rows τ (records x) := by
  change FiniteP0087.feasible (encode p087Data τ) x at h
  rcases h with ⟨_, _, hv, hy, _, _, _, _, _, hx, hz, hzv, hxy, _, _, _, _, _,
    _, _, _, _, _, _, _, hoa, _, _, hga, _, heta⟩
  have hx' := hx pt
  have hz' := hz pt
  have hga' := hga pt pt
  have heta' := heta pt
  change (∑ i : Label, x.v21 pt i) = 1 at hx'
  change (∑ i : Label, x.v22 pt i) = 1 at hz'
  rw [oneSum] at hx' hz'
  refine ⟨hx', hz', hzv pt pt, ?_, hv pt, hy pt, ?_, ?_, ?_⟩
  · simpa [records, encode, p087Data, code] using hxy pt pt
  · have h1 := hoa pt pt pt (by simp [encode, p087Data, code])
    simpa [records, encode, p087Data, asOne] using h1
  · simpa [records,encode,p087Data,asOne,code] using hga'
  · simpa only [records, encode, p087Data, shape, asOne, oneSum, Nat.cast_one] using heta'

theorem valueEq (τ : ℝ) (x : Record) :
    (candidate τ).value p087Data x = p087Objective τ (records x) := by
  change row036 (encode p087Data τ) x = _
  simp only [row036, records, encode, p087Data, p087Objective, shape, asOne, oneSum, Nat.cast_one]
  simp [ids]

theorem fromSource (τ : ℝ) : p087FaithfulFragment (candidate τ) := by
  intro x hx
  exact ⟨τ, records x, restrictions τ x hx, valueEq τ x⟩

theorem allThresholds (τ : ℝ) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p087Size) (candidate τ) := by
  exact PlanGraph.Strict.refuted_iff.mpr ((verified.2.2.2.2.2 _ (fromSource τ)).2)

end
end Strict087

theorem strictResult :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p087Size) (Strict087.candidate 0) :=
  Strict087.allThresholds 0

#print axioms Strict087.valid
#print axioms Strict087.allThresholds
#print axioms strictResult
