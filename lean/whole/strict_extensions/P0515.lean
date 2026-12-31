import Parameterized
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- P0515: the A4 law conditional on posted price does not imply the
same law conditional on all pre-demand information. F₀ is allowed to
reveal the amplitude, but not the sign, of a symmetric shock.
One product, one period; no previous shocks; the posted price depends
only on the single opening inventory. This compares a fixed filtration,
not just an optimal value after forgetting the exogenous signal. -/
namespace Signal515
open WholeReference Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
attribute [local instance] Classical.propDecidable

abbrev V := Fin 1 → ℝ
abbrev Stock := {s : V // ∀ i, 0 ≤ s i}
abbrev W := Option Bool
abbrev p : Parameter := ⟨1,1,Stock,W⟩
abbrev Policy := Stock → V
abbrev Code := Fin 1 → V → Stock
abbrev Info := ℕ → (W → Prop) → Prop
abbrev Kernel := V → (V → ℝ) → ℝ
abbrev Tests := (V → ℝ) → Prop
abbrev L1 := Policy → (W → ℝ) → Prop

def initial : Stock := ⟨fun _ => 2, by intro i; norm_num⟩
def encode : Code := fun _ s => ⟨fun i => max 0 (s i),fun _ => le_max_left _ _⟩
def eps : W → V
  | none => fun _ => 0
  | some false => fun _ => -1
  | some true => fun _ => 1

def E (g : W → ℝ) : ℝ := (2 * g none + g (some false) + g (some true))/4
def F : Info := fun n h => n = 0 → (h (some false) ↔ h (some true))
def Q : Kernel := fun _ g => E (fun w => g (eps w))
def tests : Tests := fun g => Measurable g ∧ ∃ C, ∀ v, |g v| ≤ C
def finiteL1 : L1 := fun _ g => ∃ C, ∀ w, |g w| ≤ C

def data : Input p where
  initial := initial.val
  inMenu := fun v => ∀ i, 0 ≤ v i ∧ v i ≤ 2
  rate := fun v i => 2 - v i
  noise := fun w _ _ => eps w
  observed := fun _ _ _ => initial
  stock := fun m w n i => if n = 0 then 2 else max 0 (2 - ((2 - m initial i) + eps w i))
  almostSure := fun _ h => ∀ w, h w
  expect := fun _ => E

theorem admitted : (model p).accepts data := by
  refine ⟨by decide,by decide,initial.property,?_⟩
  intro v hv i
  exact ⟨(hv i).1,sub_nonneg.mpr (hv i).2⟩

theorem external : externalInputs p data encode F Q tests finiteL1 := by
  refine ⟨⟨by decide,by decide⟩,initial.property,?_⟩
  intro v _ _
  norm_num [Q,E,eps]

theorem publicPolicy (x : Plan p) : (model p).feasible data x ↔
    ∀ s, data.inMenu (x.post s) := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro w
  refine ⟨fun _ => rfl,?_⟩
  intro t i
  have e : t.val = 0 := by have ht : t.val < 1 := t.isLt; omega
  simp [data,e]

def quote : Plan p := ⟨fun _ _ => 1⟩

theorem quoteLegal : (model p).feasible data quote := by
  apply (publicPolicy quote).mpr
  intro s i
  norm_num [data,quote]

theorem revenue : (model p).value data quote = (1:ℝ) := by
  change modelValue p data encode F Q tests finiteL1 quote = _
  norm_num [modelValue,p,data,E,quote,eps,Fin.sum_univ_one,min_def]

theorem regular : ∀ t, Measurable (fun s : V =>
    quote.post (encode t (fun i => max 0 (s i)))) :=
  fun _ => measurable_const

theorem stockPrice (m : Policy) (w : W) (t : Fin 1) :
    m (data.observed m w t) = m (encode t (data.stock m w t.val)) := by
  have e : t.val = 0 := by omega
  apply congrArg m
  apply Subtype.ext
  funext i
  norm_num [data,encode,e,initial]

theorem observedShock (i : Fin 1) (r : ℝ) :
    F 1 (fun w => eps w i ≤ r) := by simp [F]

theorem predictable (m : Policy) (i : Fin 1) (r : ℝ) :
    F 0 (fun w => m (data.observed m w 0) i ≤ r) := fun _ => Iff.rfl

theorem bounded (w : W) (i : Fin 1) : |eps w i| ≤ 1 := by
  rcases w with _ | (_ | _) <;> norm_num [eps]

-- The full A4 conditional law, testing every price event and every
-- real function of the shock. Earlier-shock history is empty.
theorem givenPrice (m : Policy) (A : V → Prop) (g : V → ℝ) :
    E (fun w => if A (m (data.observed m w 0)) then g (eps w) else 0) =
    E (fun w => if A (m (data.observed m w 0)) then Q (m initial) g else 0) := by
  by_cases h : A (m initial)
  · simp [data,h,E,Q]
    ring
  · simp [data,h,E]

theorem predrawMean (h : W → Prop) (i : Fin 1) (prior : F 0 h) :
    E (fun w => if h w then eps w i else 0) = 0 := by
  have e := prior rfl
  by_cases a : h (some false)
  · have c := e.mp a
    norm_num [E,eps,a,c]
  · have c := mt e.mpr a
    norm_num [E,eps,a,c]

def silent : W → Prop := fun w => w = none
def active : W → Prop := fun w => w ≠ none
def test (v : V) : ℝ := if v 0 = 0 then 1 else 0

theorem legalTest : tests test := by
  constructor
  · have h : MeasurableSet {v : V | v 0 = 0} :=
      (measurableSet_singleton (0:ℝ)).preimage (measurable_pi_apply 0)
    exact Measurable.ite h measurable_const measurable_const
  · refine ⟨1,?_⟩
    intro v
    unfold test
    split <;> norm_num

theorem discrepancy :
    E (fun w => if silent w then test (eps w) else 0) = 1/2 ∧
    E (fun w => if silent w then Q (quote.post initial) test else 0) = 1/4 := by
  norm_num [E,silent,Q,test,eps]

-- No price-only kernel can match both observable signal events.
theorem impossible (m : Plan p) (c : Code) (q : Kernel) (l : L1) :
    ¬ feasibleRows p data c F q tests l m := by
  intro hx
  have law := hx.2.2.2.2.2.2.2.2.1
  have h0 := law 0 silent test ⟨by simp [F,silent],legalTest⟩
  have h1 := law 0 active test ⟨by simp [F,active],legalTest⟩
  norm_num [data,E,silent,active,test,eps] at h0 h1
  linarith

theorem separation (c : Code) (q : Kernel) (l : L1) :
    ¬ samePairs p data c F q tests l := by
  intro eq
  obtain ⟨x,hx,_,_⟩ := ((eq admitted).2 quote 1).mpr ⟨quote,quoteLegal,rfl,revenue⟩
  exact impossible x c q l hx

end
end Signal515

#print axioms Signal515.admitted
#print axioms Signal515.external
#print axioms Signal515.publicPolicy
#print axioms Signal515.quoteLegal
#print axioms Signal515.revenue
#print axioms Signal515.regular
#print axioms Signal515.stockPrice
#print axioms Signal515.observedShock
#print axioms Signal515.predictable
#print axioms Signal515.bounded
#print axioms Signal515.givenPrice
#print axioms Signal515.predrawMean
#print axioms Signal515.legalTest
#print axioms Signal515.discrepancy
#print axioms Signal515.impossible
#print axioms Signal515.separation

namespace Signal515
open WholeReference Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
attribute [local instance] Classical.propDecidable

-- For the same physical paths and law, forget only the pre-season
-- amplitude signal. The original inventory-price strategy now passes.
def natural : Info := fun n h => n = 0 → ∀ w, h w ↔ h none

theorem subInfo (n : ℕ) (h : W → Prop) (hh : natural n h) : F n h :=
  fun hn => (hh hn _).trans (hh hn _).symm

theorem strictInfo : F 0 silent ∧ ¬ natural 0 silent := by
  refine ⟨by simp [F,silent],?_⟩
  intro h
  have s := (h rfl (some false)).mpr (show silent none from rfl)
  simp [silent] at s

theorem naturalOutside : externalInputs p data encode natural Q tests finiteL1 := by
  refine ⟨⟨by decide,by decide⟩,initial.property,?_⟩
  intro v _ _
  norm_num [Q,E,eps]

theorem finiteAll (m : Policy) (g : W → ℝ) : finiteL1 m g := by
  refine ⟨max |g none| (max |g (some false)| |g (some true)|),?_⟩
  rintro (_ | (_ | _))
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

def borel (x : Plan p) := ∀ t, Measurable (fun s : V =>
    x.post (encode t (fun i => max 0 (s i))))

theorem reducedRows (x : Plan p) :
    feasibleRows p data encode natural Q tests finiteL1 x ↔
    (model p).feasible data x ∧ borel x := by
  constructor
  · intro h
    refine ⟨(publicPolicy x).mpr ?_,h.2.1⟩
    intro s
    have r : encode 0 s.val = s := by
      apply Subtype.ext
      funext i
      exact max_eq_right (s.property i)
    rw [← r]
    exact h.1 0 s.val s.property
  · rintro ⟨h,regularity⟩
    have menu := (publicPolicy x).mp h
    refine ⟨fun _ _ _ => menu _,regularity,fun _ => rfl,
      fun t w => stockPrice x.post w t,fun _ _ _ _ => rfl,
      fun _ _ => menu _,?_,?_,?_,?_,?_,finiteAll _ _⟩
    · refine ⟨fun _ _ _ _ _ => Iff.rfl,?_⟩
      intro t i r ht w
      simp [data,ht]
    · intro t i r ht
      exact False.elim (Nat.succ_ne_zero t.val ht)
    · rintro t h g ⟨prior,_⟩
      have ht : t.val = 0 := by have e : t.val < 1 := t.isLt; omega
      have a := prior ht (some false)
      have b := prior ht (some true)
      by_cases h0 : h none
      · simp [data,E,Q,h0,a.mpr h0,b.mpr h0]
        ring
      · simp [data,E,h0,mt a.mp h0,mt b.mp h0]
    · intro t h i prior
      have ht : t.val = 0 := by have e : t.val < 1 := t.isLt; omega
      rw [ht] at prior
      exact predrawMean h i (subInfo 0 h prior)
    · intro t w i
      rw [max_comm]
      exact (h.2 w).2 t i

theorem naturalPairs (x : Plan p) (v : ℝ) :
    submittedPairs p data encode natural Q tests finiteL1 x v ↔
    (model p).feasible data x ∧ borel x ∧ (model p).value data x = v := by
  constructor
  · rintro ⟨z,hz,hobs,hv⟩
    change z = x at hobs
    subst z
    obtain ⟨hh,hb⟩ := (reducedRows x).mp hz
    exact ⟨hh,hb,hv⟩
  · rintro ⟨hh,hb,hv⟩
    exact ⟨x,(reducedRows x).mpr ⟨hh,hb⟩,rfl,hv⟩

theorem isolate :
    submittedPairs p data encode natural Q tests finiteL1 quote 1 ∧
    ¬ submittedPairs p data encode F Q tests finiteL1 quote 1 := by
  refine ⟨(naturalPairs quote 1).mpr ⟨quoteLegal,regular,revenue⟩,?_⟩
  rintro ⟨x,hx,_,_⟩
  exact impossible x encode Q finiteL1 hx

end
end Signal515
#print axioms Signal515.subInfo
#print axioms Signal515.strictInfo
#print axioms Signal515.naturalOutside
#print axioms Signal515.finiteAll
#print axioms Signal515.reducedRows
#print axioms Signal515.naturalPairs
#print axioms Signal515.isolate

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4, externalInputs p d aux0 aux1 aux2 aux3 aux4 ∧ ¬ samePairs p d aux0 aux1 aux2 aux3 aux4 :=
  ⟨Signal515.p,Signal515.data,Signal515.admitted,_,_,_,_,_,Signal515.external,Signal515.separation _ _ _⟩
#print axioms extensionWitness
