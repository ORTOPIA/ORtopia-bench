import Bridge

/-!
P0526.  A direct interpretation of def_record, def_slot, def_state, def_Rset,
def_Xset and con_policy.  The source state space has the actual fleet and
queue arrays.  Standard product Borel structures and subspace measurability
are used.  The completed vehicle is the unique vehicle; an unassigned slot
has its own tag, separate from the waiting status of an occupied slot.
-/

open Ambulance526 WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2048
namespace Record526

abbrev Ambulance := Fin 1
abbrev Slot := Fin 1
abbrev Base := Fin 2
abbrev Event := Fin 7
abbrev Status := Fin 6
abbrev Priority := Fin 1
abbrev Assignment := Fin 2
abbrev AmbulanceRecord := Status × (ℝ × ℝ) × (ℝ × ℝ) × ℝ
abbrev CallRecord := Assignment × (ℝ × ℝ) × ℝ × Priority
abbrev Occupancy := Unit ⊕ CallRecord
abbrev Fleet := Ambulance → AmbulanceRecord
abbrev Calls := Slot → Occupancy
abbrev Raw := ℝ × Event × Fleet × Calls

/-- The two assignment tags encode waiting and assignment to the unique car. -/
def assigned : Assignment → Unit ⊕ Ambulance := fun b =>
  if b = 0 then Sum.inl () else Sum.inr 0

def assignment : Unit ⊕ Ambulance → Assignment
  | Sum.inl _ => 0
  | Sum.inr _ => 1

theorem two (b : Fin 2) : b = 0 ∨ b = 1 := by
  exact Fin.cases (Or.inl rfl) (fun i => Or.inr (by
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]; rfl)) b

theorem assignmentCorrect :
    Function.LeftInverse assignment assigned ∧ Function.RightInverse assignment assigned := by
  constructor
  · intro b
    rcases two b with rfl | rfl <;> decide
  · intro b
    rcases b with u | i
    · cases u; rfl
    · have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]; rfl

def vehicleOK (clock : ℝ) (a : AmbulanceRecord) : Prop :=
  0 ≤ a.2.2.2 ∧ a.2.2.2 ≤ clock ∧
    (a.1 ∈ ({0,2,4} : Set Status) → a.2.1 = a.2.2.1)

def slotOK (clock : ℝ) (v : Occupancy) : Prop :=
  ∀ c : CallRecord, v = Sum.inr c → 0 ≤ c.2.2.1 ∧ c.2.2.1 ≤ clock

def valid (s : Raw) : Prop :=
  0 ≤ s.1 ∧ (∀ i, vehicleOK s.1 (s.2.2.1 i)) ∧
    (∀ j, slotOK s.1 (s.2.2.2 j))

abbrev Full := {s : Raw // valid s}

def expand (s : State) : Full :=
  ⟨(s.val.1,s.val.2.1,fun _ => s.val.2.2.1,fun _ => s.val.2.2.2),
    s.property.1,
    fun _ => ⟨s.property.2.1,s.property.2.2.1,s.property.2.2.2.1⟩,
    fun _ => s.property.2.2.2.2⟩

def compress (s : Full) : State :=
  ⟨(s.val.1,s.val.2.1,s.val.2.2.1 0,s.val.2.2.2 0),
    s.property.1,(s.property.2.1 0).1,(s.property.2.1 0).2.1,
    (s.property.2.1 0).2.2,s.property.2.2 0⟩

theorem restore (s : Full) : expand (compress s) = s := by
  apply Subtype.ext
  change (s.val.1,s.val.2.1,fun _ : Ambulance => s.val.2.2.1 0,
      fun _ : Slot => s.val.2.2.2 0) = s.val
  have hA : (fun _ : Ambulance => s.val.2.2.1 0) = s.val.2.2.1 := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
  have hC : (fun _ : Slot => s.val.2.2.2 0) = s.val.2.2.2 := by
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
  rw [hA,hC]

theorem expandMeasured : Measurable expand := by
  have h : Measurable (fun s : State => s.val) := measurable_subtype_coe
  have hA : Measurable (fun s : State => fun _ : Ambulance => s.val.2.2.1) :=
    measurable_pi_lambda _ (fun _ => h.snd.snd.fst)
  have hC : Measurable (fun s : State => fun _ : Slot => s.val.2.2.2) :=
    measurable_pi_lambda _ (fun _ => h.snd.snd.snd)
  exact (h.fst.prod_mk (h.snd.fst.prod_mk (hA.prod_mk hC))).subtype_mk

theorem compressMeasured : Measurable compress := by
  have h : Measurable (fun s : Full => s.val) := measurable_subtype_coe
  have hA := (measurable_pi_apply (0 : Ambulance)).comp h.snd.snd.fst
  have hC := (measurable_pi_apply (0 : Slot)).comp h.snd.snd.snd
  exact (h.fst.prod_mk (h.snd.fst.prod_mk (hA.prod_mk hC))).subtype_mk

def records : State ≃ᵐ Full where
  toFun := expand
  invFun := compress
  left_inv := fun _ => rfl
  right_inv := restore
  measurable_toFun := expandMeasured
  measurable_invFun := compressMeasured

abbrev Matrix := Ambulance → Base → ℕ

/-- Finishing at the hospital is event 5 (zero-based original ordering). -/
def completeAt (s : Full) (_ : Ambulance) : Prop := s.val.2.1 = 5

def active (s : Full) : Set Ambulance := {i | completeAt s i}

/-- One index per available base only on active rows. The empty action on an
    inactive row has the unique zero-filled public representation. -/
def allowed (s : Full) (x : Matrix) : Prop :=
  (∀ i b, x i b = 0 ∨ x i b = 1) ∧
  (∀ i ∈ active s, ∑ b : Base, x i b = 1) ∧
  (∀ i ∉ active s, ∀ b, x i b = 0)

def originalPolicy (μ : Full → Matrix) : Prop :=
  Measurable μ ∧ ∀ s, allowed s (μ s)

def encode (x : Matrix) : Fin 3 :=
  if x 0 0 = 1 then 1 else if x 0 1 = 1 then 2 else 0

theorem encodeMeasured : Measurable encode := by
  have h (b : Base) : Measurable (fun x : Matrix => x 0 b) :=
    (measurable_pi_apply b).comp (measurable_pi_apply (0 : Ambulance))
  exact Measurable.ite (h 0 (measurableSet_singleton 1)) measurable_const
    (Measurable.ite (h 1 (measurableSet_singleton 1)) measurable_const measurable_const)

theorem recoverAction (s : Full) (x : Matrix) (hx : allowed s x)
    (i : Ambulance) (b : Base) : x i b = publicRow (encode x) b := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have noBoth : x 0 0 = 1 → x 0 1 = 0 := by
    intro h
    by_cases ha : (0 : Ambulance) ∈ active s
    · have hs := hx.2.1 0 ha
      rw [Fin.sum_univ_two, h] at hs
      exact Nat.add_left_cancel (show 1 + x 0 1 = 1 + 0 from hs)
    · exact hx.2.2 0 ha 1
  rcases hx.1 0 0 with h | h
  · rcases hx.1 0 1 with k | k <;> rcases two b with rfl | rfl <;>
      norm_num [encode,h,k,publicRow]
  · have k := noBoth h
    rcases two b with rfl | rfl <;> norm_num [encode,h,k,publicRow]

def observe (μ : Full → Matrix) : Plan param where
  route := fun s => μ (expand s)

theorem derives (μ : Full → Matrix) (hμ : originalPolicy μ) : row (observe μ) := by
  refine ⟨Full, inferInstance, expand, expandMeasured.comp sliceMeasured,
    encode ∘ μ, encodeMeasured.comp hμ.1, ?_⟩
  intro s _ b
  exact recoverAction _ _ (hμ.2 (expand s)) 0 b

/-- Verify the measurable space already used for a slot is exactly its Borel
    space (a disjoint sum of a vacant slot and a marked call). -/
local instance occupancyBorel : BorelSpace (Unit ⊕ CallRecord) := by
  constructor
  apply le_antisymm
  · intro s hs
    obtain ⟨hl, hr⟩ := measurableSet_sum_iff.mp hs
    letI : MeasurableSpace Occupancy := borel Occupancy
    letI : BorelSpace Occupancy := ⟨rfl⟩
    have h1 : MeasurableEmbedding (Sum.inl : Unit → Occupancy) :=
      closedEmbedding_inl.measurableEmbedding
    have h2 : MeasurableEmbedding (Sum.inr : CallRecord → Occupancy) :=
      closedEmbedding_inr.measurableEmbedding
    have hu := (h1.measurableSet_image.mpr hl).union (h2.measurableSet_image.mpr hr)
    rw [Set.image_preimage_eq_inter_range,Set.image_preimage_eq_inter_range,
      ← Set.inter_union_distrib_left] at hu
    have cover : Set.range (Sum.inl : Unit → Occupancy) ∪ Set.range
        (Sum.inr : CallRecord → Occupancy) = Set.univ := by
      apply Set.eq_univ_of_forall
      rintro (u|c)
      · exact Or.inl ⟨u,rfl⟩
      · exact Or.inr ⟨c,rfl⟩
    rw [cover,Set.inter_univ] at hu
    exact hu
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    have hh := isOpen_sum_iff.mp (show IsOpen s from hs)
    exact measurableSet_sum_iff.mpr ⟨hh.1.measurableSet,hh.2.measurableSet⟩

theorem originalBorel : (inferInstance : MeasurableSpace Full) = borel Full := by
  change MeasurableSpace.comap (fun s : Full => s.val) (inferInstance : MeasurableSpace Raw) = _
  rw [BorelSpace.measurable_eq (α := Raw)]
  exact (borel_comap (f := fun s : Full => s.val)).symm

theorem referenceBorel : (inferInstance : MeasurableSpace State) = borel State := by
  change MeasurableSpace.comap (fun s : State => s.val) (inferInstance : MeasurableSpace Record) = _
  rw [BorelSpace.measurable_eq (α := Record)]
  exact (borel_comap (f := fun s : State => s.val)).symm

theorem matrixBorel : (inferInstance : MeasurableSpace Matrix) = borel Matrix :=
  BorelSpace.measurable_eq

/-- Xall is the union of the legal action sets over the state space.
    Using the ambient matrix space loses no measurability condition. -/
abbrev Xall := {m : Matrix // ∃ s : Full, allowed s m}

theorem policyIff (μ : Full → Matrix) :
    originalPolicy μ ↔
    ∃ ν : Full → Xall, Measurable ν ∧
      (∀ s, allowed s (ν s).val) ∧ ∀ s, (ν s).val = μ s := by
  constructor
  · rintro ⟨hm,hx⟩
    exact ⟨fun s => ⟨μ s,s,hx s⟩,hm.subtype_mk,hx,fun _ => rfl⟩
  · rintro ⟨ν,hm,hx,he⟩
    have h : μ = fun s => (ν s).val := funext fun s => (he s).symm
    rw [h]
    exact ⟨measurable_subtype_coe.comp hm,hx⟩

theorem xallBorel : (inferInstance : MeasurableSpace Xall) = borel Xall := by
  change MeasurableSpace.comap (fun x : Xall => x.val) (inferInstance : MeasurableSpace Matrix) = _
  rw [matrixBorel]
  exact (borel_comap (f := fun x : Xall => x.val)).symm

/-- Allow any further queue, event or assignment consistency checks on full
    records. It suffices that a car can finish at the hospital at each positive
    time, with the listed empty slot and unchanged hospital location. -/
theorem anySubdomain (E : Full → Prop)
    (he : ∀ t : ℝ, E (expand (slice t))) (A : Set ℝ) (ha : ¬ MeasurableSet A)
    (μ : {s : Full // E s} → Matrix) (hm : Measurable μ)
    (hx : ∀ s, allowed s.val (μ s)) :
    ¬ (∀ t b, μ ⟨expand (slice t), he t⟩ 0 b = (policy A).route (slice t) 0 b) := by
  intro h
  let line : ℝ → {s : Full // E s} := fun t => ⟨expand (slice t), he t⟩
  have hline : Measurable line := (expandMeasured.comp sliceMeasured).subtype_mk
  let lift : State → {s : Full // E s} := fun s => line (Real.log s.val.1)
  have hl : Measurable (lift ∘ slice) := by
    have heq : lift ∘ slice = line := by
      funext t
      change line (Real.log (Real.exp t)) = _
      rw [Real.log_exp]
    rw [heq]
    exact hline
  refine impossible lift hl ha ⟨encode ∘ μ,encodeMeasured.comp hm,?_⟩
  intro s hs b
  have hq : (policy A).route s 0 b =
      (policy A).route (slice (Real.log s.val.1)) 0 b := by
    have ht : finished (slice (Real.log s.val.1)) := rfl
    have hb : chooseBase A (slice (Real.log s.val.1)) = chooseBase A s := by
      unfold chooseBase
      have hlog : Real.log (slice (Real.log s.val.1)).val.1 = Real.log s.val.1 :=
        Real.log_exp _
      rw [hlog]
    simp only [policy,hs,ht,hb]
  rw [hq, ← h]
  exact recoverAction _ _ (hx (lift s)) 0 b

/- Any private record can carry the state feedback rule. Read that rule
    directly. The interpreted source row now only says that this rule is a
    measurable function taking legal, binary actions at every state. -/
open SourceKernel
variable {X D : Type}
abbrev Reader (X : Type) := Input param → X → Full → Matrix
def physical (k : Sem X D) (read : Reader X) : Sem X D :=
  { k with
    observe := fun d x => observe (read d x)
    holds := fun d x i e => k.holds d x i e ∧ (i = 30 → originalPolicy (read d x)) }

/-- Adding the published slice test cannot change the original contract. -/
theorem redundant (k : Sem X D) (read : Reader X) :
    interpret (physical k read) = physical k read := by
  have h : (interpret (physical k read)).holds = (physical k read).holds := by
    funext d x i e
    apply propext
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx,fun hi _ => derives (read d x) (hx.2 hi)⟩
  unfold interpret
  exact congrArg (fun f => {physical k read with holds := f}) h

theorem fullStrict (k : Sem X D) (read : Reader X) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model param)
      (executable (physical k read) indexedSheet) := by
  have h := strictResult X D (physical k read)
  rw [redundant] at h
  exact h

theorem fullNamed (k : Sem X D) (read : Reader X) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model param)
      (source (physical k read) namedSheet) := by
  have h := fullStrict k read
  rw [← checkedSlots, equivalentModel] at h
  exact h
end Record526
end

#print axioms Record526.records
#print axioms Record526.derives
#print axioms Record526.redundant
#print axioms Record526.fullStrict
#print axioms Record526.fullNamed
