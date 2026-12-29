import Bound
import Fragment
import Mathlib.MeasureTheory.Constructions.Polish
open Set WholeReference MeasureTheory
open scoped BigOperators Cardinal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Ambulance526
open Classical
open Cardinal

abbrev Baire := ℕ → ℕ
def unpack : Option C(Baire, ℝ) → Set ℝ
  | none => ∅
  | some f => Set.range f

theorem nonBorel : ∃ A : Set ℝ, ¬ MeasurableSet A := by
  by_contra! hall
  have code : ∀ A : Set ℝ, ∃ f, unpack f = A := by
    intro A
    have ha := (hall A).analyticSet
    rw [AnalyticSet] at ha
    rcases ha with h | ⟨f,hf,hr⟩
    · exact ⟨none, h.symm⟩
    · exact ⟨some ⟨f,hf⟩, hr⟩
  choose enc henc using code
  have hinj : Function.Injective enc := Function.LeftInverse.injective (show
      Function.LeftInverse unpack enc from henc)
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Baire
  have hcode : #(C(Baire, ℝ)) ≤ #(ℕ → ℝ) := by
    apply mk_le_of_injective (f := fun f : C(Baire, ℝ) => (⇑f) ∘ u)
    intro f g hfg
    apply ContinuousMap.ext
    intro x
    exact congrFun (hu.equalizer f.continuous g.continuous hfg) x
  have hcard : #(ℕ → ℝ) = 𝔠 := by
    simp [mk_arrow, mk_nat, mk_real, continuum_power_aleph0]
  have h := mk_le_of_injective hinj
  rw [mk_set,mk_real,mk_option] at h
  rw [hcard] at hcode
  exact (not_le_of_lt (cantor 𝔠)) (h.trans ((add_le_add hcode (le_refl 1)).trans
    (add_one_eq aleph0_le_continuum).le))

/-- A one-vehicle, one-slot system. The two bases are indexed by Fin 2;
    calls have a single priority and any planar location. -/
abbrev Place := ℝ × ℝ
abbrev Vehicle := Fin 6 × Place × Place × ℝ
abbrev Call := Fin 2 × Place × ℝ × Fin 1
abbrev Record := ℝ × Fin 7 × Vehicle × (Unit ⊕ Call)

def consistent (s : Record) : Prop :=
  0 ≤ s.1 ∧ 0 ≤ s.2.2.1.2.2.2 ∧ s.2.2.1.2.2.2 ≤ s.1 ∧
  (s.2.2.1.1 ∈ ({0,2,4} : Set (Fin 6)) → s.2.2.1.2.1 = s.2.2.1.2.2.1) ∧
  ∀ c : Call, s.2.2.2 = Sum.inr c → 0 ≤ c.2.2.1 ∧ c.2.2.1 ≤ s.1

abbrev State := {s : Record // consistent s}

def finished (s : State) := s.val.2.1 = 5

def hospital : Vehicle := (4, (0,0), (0,0), 0)
def slice (t : ℝ) : State :=
  ⟨(Real.exp t,5,hospital,Sum.inl ()), by
    have h := (Real.exp_pos t).le
    simp [consistent,hospital,h]⟩

theorem sliceMeasured : Measurable slice := by
  have h : Measurable (fun t : ℝ => ((Real.exp t,5,hospital,Sum.inl ()) : Record)) :=
    Real.continuous_exp.measurable.prod_mk measurable_const
  exact h.subtype_mk

def base (b : Fin 2) : Place := if b = 0 then (1,0) else (-1,0)
def idle (b : Fin 2) (s : State) : State :=
  ⟨(s.val.1+1,6,(0,base b,base b,s.val.1+1),Sum.inl ()), by
    have ht := add_nonneg s.property.1 zero_le_one
    simp [consistent,ht]⟩

abbrev param : Parameter where
  World := Unit
  EventState := State
  nAmbulance := 1
  nBase := 2

def data : Input param where
  initial := slice 0
  horizon := 1
  threshold := 1
  discount := 1 / 2
  finishHospital := fun s _ => finished s
  eventTime := fun s => s.val.1
  atScene := fun _ t => t.val.2.1 = 2
  urgent := fun _ _ => True
  callTime := fun _ _ => 0
  step := fun _ _ s x => if finished s then idle (if x 0 0 = 1 then 0 else 1) s else s
  iterateEvent := fun s g => Nat.rec (motive := fun _ => State) s g
  powReal := fun a t => a ^ t
  countSeries := fun c => ∑' k, c k
  expectation := fun z => z ()

theorem accepted : (model param).accepts data := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : ℝ) ≥ 0 ∧ 0 ≤ (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < 1
    norm_num
  · intro s
    exact s.property.1
  · intro g
    exact ⟨rfl,fun _ => rfl⟩
  · intro _ i j _
    exact @Subsingleton.elim (Fin 1) _ i j

def chooseBase (A : Set ℝ) (s : State) : Fin 2 :=
  if Real.log s.val.1 ∈ A then 0 else 1

def policy (A : Set ℝ) : Plan param where
  route := fun s _ b => if finished s ∧ b = chooseBase A s then 1 else 0

theorem feasible (A : Set ℝ) : (model param).feasible data (policy A) := by
  intro s i
  constructor
  · intro b
    simp only [policy]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · by_cases hs : finished s
    · simp [data, param, policy, hs]
    · simp [data, param, policy, hs]

/-- Fin 3 enumerates the empty action and the two one-hot rows. The unused
    row is zero in the public decision on non-completion states. -/
def publicRow (a : Fin 3) (b : Fin 2) : ℕ :=
  if a.val = b.val + 1 then 1 else 0

def represents {S : Type} [MeasurableSpace S] (lift : State → S) (p : Plan param) : Prop :=
  ∃ μ : S → Fin 3, Measurable μ ∧
    ∀ s : State, finished s → ∀ b : Fin 2, p.route s 0 b = publicRow (μ (lift s)) b

theorem impossible {S : Type} [MeasurableSpace S] (lift : State → S)
    (hl : Measurable (lift ∘ slice)) {A : Set ℝ} (ha : ¬MeasurableSet A) :
    ¬ represents lift (policy A) := by
  rintro ⟨μ, hμ, hp⟩
  have h := (hμ.comp hl) (measurableSet_singleton (1 : Fin 3))
  apply ha
  have he : (μ ∘ lift ∘ slice) ⁻¹' {(1 : Fin 3)} = A := by
    ext t
    have ht := hp (slice t) rfl 0
    change μ (lift (slice t)) = 1 ↔ t ∈ A
    have hs : finished (slice t) := rfl
    by_cases htA : t ∈ A
    · simp [policy,hs,chooseBase,slice,Real.log_exp,htA,publicRow,finished] at ht
      split at ht
      · rename_i heq
        exact iff_of_true (Fin.ext heq) htA
      · contradiction
    · simp [policy,hs,chooseBase,slice,Real.log_exp,htA,publicRow,finished] at ht
      split at ht
      · contradiction
      · rename_i hne
        exact iff_of_false (fun h' => hne (congrArg Fin.val h')) htA
  exact he ▸ h

theorem valueZero (p : Plan param) : (model param).value data p = 0 := by
  let g : ℕ → State → State := fun i s => data.step i () s (p.route s)
  let tr := data.iterateEvent data.initial g
  have h : ∀ i, ¬ data.atScene (tr i) (tr (i+1)) := by
    intro i
    have hh : tr (i+1) = g i (tr i) := rfl
    rw [hh]
    have htr : ∀ n, (tr n).val.2.1 = 5 ∨ (tr n).val.2.1 = 6 := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        have hn : tr (n+1) = g n (tr n) := rfl
        rw [hn]
        by_cases hf : finished (tr n)
        · right
          simp [g,data,hf,idle]
        · simpa [g,data,hf] using ih
    change (g i (tr i)).val.2.1 ≠ 2
    rw [← hh]
    rcases htr (i+1) with ht | ht <;> rw [ht] <;> decide
  change (∑' i : ℕ, data.powReal data.discount (data.eventTime (tr i)) *
    (if data.eventTime (tr i) ≤ data.horizon ∧ data.atScene (tr i) (tr (i+1)) ∧
       data.urgent (tr i) (tr (i+1)) ∧ data.eventTime (tr (i+1)) -
       data.callTime (tr i) (tr (i+1)) > data.threshold then (1:ℝ) else 0)) = 0
  simp [h]

theorem ordinaryChoice : represents id (policy Set.univ) := by
  refine ⟨fun _ => 1, measurable_const, ?_⟩
  intro s hs b
  simp only [policy, hs, true_and, chooseBase, Set.mem_univ, if_true, publicRow]
  have hb : b = 0 ∨ b = 1 := by
    exact Fin.cases (Or.inl rfl) (fun i => Or.inr (by
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]; rfl)) b
  rcases hb with rfl | rfl <;> norm_num

/-- A relaxation of con_policy. Permit any extra hidden record, with measurability
    only along the actual clock slice, and inspect the two completion entries only. -/
def row (p : Plan param) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (lift : State → S),
    Measurable (lift ∘ slice) ∧ represents lift p

theorem direct (p : Plan param) (hp : represents id p) : row p :=
  ⟨State, inferInstance, id, sliceMeasured, hp⟩

theorem unavailable (A : Set ℝ) (ha : ¬ MeasurableSet A) : ¬ row (policy A) := by
  rintro ⟨S, ms, lift, hl, hp⟩
  exact impossible lift hl ha hp

open SourceKernel
variable {X D : Type}
abbrev Sem (X D : Type) := Contract (Input param) X (Plan param) (Value param) D

def interpret (k : Sem X D) : Sem X D :=
  { k with holds := fun d x i e =>
      k.holds d x i e ∧ (i = 30 → d.finishHospital = data.finishHospital → row (k.observe d x)) }

theorem occurrence : (30, Role.constraint, c30) ∈ indexedSheet.rows := by
  simp only [indexedSheet, List.cons_append, List.nil_append]
  repeat' first | exact List.Mem.head _ | apply List.Mem.tail

/-- Nothing about the stochastic law, the dynamics, the off-path costs or
    a particular completion of the remaining source formulas is required. -/
theorem generalPair (k : Sem X D) (d : Input param)
    (hf : d.finishHospital = data.finishHospital) :
    ∃ p v, PlanGraph.Reachable (WholeReference.model param) d p v ∧
      ¬ PlanGraph.Reachable (executable (interpret k) indexedSheet) d p v := by
  obtain ⟨A,ha⟩ := nonBorel
  have hx : (WholeReference.model param).feasible d (policy A) := by
    simp only [WholeReference.model,hf]
    exact feasible A
  refine ⟨policy A, (WholeReference.model param).value d (policy A),
    ⟨policy A,hx,rfl,rfl⟩, ?_⟩
  rintro ⟨y,hy,ho,_⟩
  have hm : row (k.observe d y) := (hy.2.2 _ occurrence rfl).2 rfl hf
  change k.observe d y = policy A at ho
  rw [ho] at hm
  exact unavailable A ha hm

theorem interpreted (k : Sem X D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model param)
        (executable (interpret k) indexedSheet) := by
  obtain ⟨A,ha⟩ := nonBorel
  have hp : PlanGraph.Reachable (WholeReference.model param) data (policy A) 0 :=
    ⟨policy A, feasible A, rfl, valueZero _⟩
  intro h
  obtain ⟨y,hy,ho,_⟩ := ((PlanGraph.Strict.allFeasible_iff.mp h).2 data accepted _ _).mp hp
  have hm : row (k.observe data y) := (hy.2.2 _ occurrence rfl).2 rfl rfl
  change k.observe data y = policy A at ho
  rw [ho] at hm
  exact unavailable A ha hm

theorem namedStrict (k : Sem X D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model param)
        (source (interpret k) namedSheet) := by
  have h := interpreted k
  rw [← checkedSlots, equivalentModel] at h
  exact h
end Ambulance526

theorem strictResult :
  ∀ (X D : Type)
    (k : SourceKernel.Contract (WholeReference.Input Ambulance526.param) X
      (WholeReference.Plan Ambulance526.param) (WholeReference.Value Ambulance526.param) D),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model Ambulance526.param)
      (SourceKernel.executable (Ambulance526.interpret k) indexedSheet) :=
  fun _ _ k => Ambulance526.interpreted k

end
#print axioms strictResult
#print axioms Ambulance526.namedStrict
#print axioms Ambulance526.accepted
#print axioms Ambulance526.ordinaryChoice
