import Parameterized
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral

/- A single visible history, one product and one selling period.
The first coin is private to the seller. The uniform draw in [0,1] is
available for the subsequent Bernoulli response at every price. -/
namespace Demand518
open WholeReference
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
attribute [local instance] Classical.propDecidable

abbrev p : Parameter := ⟨1,1,0,1,Bool,Bool × ℝ⟩
abbrev Menu := Bool → Fin 1 → ℝ
abbrev Path := Bool × ℝ
abbrev Buy := Menu → Path → Fin 1 → Bool
abbrev Kernel := Menu → Fin 1 → Bool → (Fin 1 → ℝ) → ℝ

def mass (f : Path → ℝ) : ℝ :=
  ((∫ u in (0 : ℝ)..1, f (false,u)) + (∫ u in (0 : ℝ)..1, f (true,u))) / 2

def link (r : ℝ) : ℝ := max 0 (min 1 r)

def data : Input p where
  low := 1
  high := 2
  gap := 1
  bound := 3
  link := link
  viewProb := fun _ => 1
  bias := fun _ => 2
  slope := fun _ => -1
  coeff := fun _ _ => 0
  cluster := fun _ => 0
  openingInfo := fun w _ => w.1
  view := fun _ _ => 0
  context := fun _ _ _ _ => 0
  expect := fun _ => mass

def theta (a : ℝ) (_ : Fin 0 → ℝ) (s : ℝ) := a*a+s*s ≤ 9
def ctxt (_ : Fin 0 → ℝ) := True
def visible (_ : Bool) := false
def buy : Buy := fun m w _ =>
  if m w.1 0 = 1 then true else if m w.1 0 = 2 then false
  else decide (w.2 < link (2 - m w.1 0))
def cond (_ : Menu) (_ : Fin 1) (_ : Bool) := mass
def contextCDF (_ : Fin 1 → Fin 1 → Fin 0 → ℝ) : ℝ := 1
def kernel : Kernel := fun m _ _ b => mass (fun w => if m w.1 0 ≤ b 0 then 1 else 0)
def visibleEvent (_ : Fin 1) (e : Bool → Prop) := ∀ a b, e a ↔ e b
def mix : Plan p := ⟨fun c _ => if c then 2 else 1⟩

theorem admitted : (model p).accepts data := by
  norm_num [model, p, data, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_one]

theorem external (y : Buy) (k : Kernel) :
    externalInputs p data theta ctxt visible y cond contextCDF k visibleEvent := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [p,data]
  · intro a v s h
    norm_num [data,p,theta] at h ⊢
    exact h
  · norm_num [p,data,theta]
  · norm_num [p,data,Fin.forall_fin_succ,Fin.exists_fin_succ]
  · norm_num [p,data,Fin.sum_univ_one]
  · norm_num [p,data,ctxt]
  · exact continuous_const.max (continuous_const.min continuous_id)
  · exact fun r => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem allowed : (model p).feasible data mix := by
  intro h i
  cases h <;> norm_num [mix, data, p]

theorem revenue : (model p).value data mix = (1:ℝ)/2 := by
  change modelValue p data theta ctxt visible buy cond contextCDF kernel visibleEvent mix = _
  norm_num [modelValue, p, data, mix, mass, link, Fin.sum_univ_one,
    intervalIntegral.integral_const, max_def, min_def]

theorem quotedRevenue (y : Buy) (k : Kernel) :
    modelValue p data theta ctxt visible y cond contextCDF k visibleEvent mix =
    (model p).value data mix := rfl

-- The argument is independent of the response realization and the version
-- of the price kernel. D3 and D4 pin the joint law used in I3_C3.
theorem inadmissible (y : Buy) (k : Kernel) :
    ¬ feasibleRows p data theta ctxt visible y cond contextCDF k visibleEvent mix := by
  intro f
  obtain ⟨_,_,_,prices,_,indep,demand⟩ := f
  have quote := prices 0 false (fun _ => 1)
  have factor := indep 0 false (fun _ => 1) 0 true
  have joint := demand 0 0 (fun _ => 0) 1
  have sale := demand 0 0 (fun _ => 0) 2
  rw [← quote] at factor
  norm_num [p, data, mix, cond, mass, link, Fin.forall_fin_succ, max_def, min_def,
    intervalIntegral.integral_const] at joint sale factor
  linarith

theorem separation (y : Buy) (k : Kernel) :
    externalInputs p data theta ctxt visible y cond contextCDF k visibleEvent ∧
    ¬ samePairs p data theta ctxt visible y cond contextCDF k visibleEvent := by
  refine ⟨external y k, ?_⟩
  intro h
  obtain ⟨x,hx,e,_⟩ := ((h admitted).2 mix ((1:ℝ)/2)).mpr ⟨mix,allowed,rfl,revenue⟩
  change x = mix at e
  subst x
  exact inadmissible y k hx

private theorem removeSixth {a b c d e f g : Prop} :
    a → b → c → d → e → g → ((a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g) ↔ f) := by
  intro ha hb hc hd he hg
  exact ⟨fun h => h.2.2.2.2.2.1, fun hf => ⟨ha,hb,hc,hd,he,hf,hg⟩⟩

-- The actual menu obeys every remaining row, including all thresholds in D4.
-- The observable history is constant. Posting precedes the purchase draw.
def independence : Prop :=
  ∀ t : Fin 1, ∀ _ : Bool, ∀ b : Fin 1 → ℝ, ∀ i : Fin 1, ∀ y : Bool,
    mass (fun w => if (∀ j, mix.menu w.1 j ≤ b j) ∧
        (0 = i ∧ buy mix.menu w t = y) then 1/1 else 0/1) =
    kernel mix.menu t false b *
      mass (fun w => if (0 = i ∧ buy mix.menu w t = y) then 1/1 else 0/1)

theorem onlyIndependence :
    feasibleRows p data theta ctxt visible buy cond contextCDF kernel visibleEvent mix ↔
    independence := by
  unfold feasibleRows
  apply removeSixth
  · norm_num [p,data,mass,contextCDF,Fin.forall_fin_succ,intervalIntegral.integral_const]
  · intro path
    have eq : path 0 = 0 := Subsingleton.elim _ _
    norm_num [p,data,mass,Fin.forall_fin_succ,Fin.prod_univ_one,
      intervalIntegral.integral_const] at eq ⊢
    simp [eq, intervalIntegral.integral_const]
  · exact allowed
  · intro t _ b
    norm_num [p,data,cond,kernel,Fin.forall_fin_succ]
  · exact fun _ _ _ _ _ => Iff.rfl
  · intro t i z r
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    norm_num [p, data, mix, mass, link, buy, Fin.forall_fin_succ, max_def, min_def,
      intervalIntegral.integral_const]

theorem jointAndProduct :
    mass (fun w => if mix.menu w.1 0 ≤ 1 ∧ buy mix.menu w 0 = true then 1 else 0) = 1 / 2 ∧
    kernel mix.menu 0 false (fun _ => 1) *
      mass (fun w => if buy mix.menu w 0 = true then 1 else 0) = 1 / 4 := by
  norm_num [mass, kernel, mix, buy, intervalIntegral.integral_const]
end
end Demand518
#print axioms Demand518.jointAndProduct
#print axioms Demand518.onlyIndependence
#print axioms Demand518.separation
#print axioms Demand518.inadmissible
#print axioms Demand518.admitted
#print axioms Demand518.external
#print axioms Demand518.allowed
#print axioms Demand518.revenue
#print axioms Demand518.quotedRevenue

theorem checkedFamilySeparation :
    (WholeReference.model Demand518.p).accepts Demand518.data ∧
    ∀ y : Demand518.Buy, ∀ k : Demand518.Kernel,
      externalInputs Demand518.p Demand518.data Demand518.theta Demand518.ctxt
        Demand518.visible y Demand518.cond Demand518.contextCDF k Demand518.visibleEvent ∧
      ¬ samePairs Demand518.p Demand518.data Demand518.theta Demand518.ctxt
        Demand518.visible y Demand518.cond Demand518.contextCDF k Demand518.visibleEvent :=
  ⟨Demand518.admitted, Demand518.separation⟩
#print axioms checkedFamilySeparation

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 ∧ ¬ samePairs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 :=
  ⟨Demand518.p,Demand518.data,checkedFamilySeparation.1,_,_,_,_,_,_,_,_,checkedFamilySeparation.2 Demand518.buy Demand518.kernel⟩
#print axioms extensionWitness
