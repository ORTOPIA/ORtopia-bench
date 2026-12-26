import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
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
-- import Mathlib.Analysis.SpecialFunctions.Integrals
open Set
-- import Mathlib.Tactic.FieldSimp
set_option maxHeartbeats 2000000
namespace Pricing
variable {p : GParam}
def count (d : GInput p) (x : GPlan p) (c : p.Curve) (w : p.Omega) (t : ℝ) :=
  d.poisson w (d.integral t (fun s =>
    if x.post c w s = 0 then 0 else d.demand c (x.post c w s)))
def revenue (d : GInput p) (x : GPlan p) (c : p.Curve) :=
  d.expect (fun w => d.stieltjes d.horizon (x.post c w) (count d x c w))
def loss (d : GInput p) (x : GPlan p) (c : p.Curve) :=
  1 - revenue d x c / d.benchmark c
def extra (d : GInput p) (x : GPlan p) : Prop :=
  (∀ c w, d.measurable d.horizon (x.post c w)) ∧
  (∀ c, 0 ≤ revenue d x c ∧ revenue d x c ≤ d.benchmark c)

theorem positive (d : GInput p) (hd : (gold p).accepts d) (c : p.Curve) :
    0 < d.benchmark c := (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c).1
theorem hasCurve (d : GInput p) (hd : (gold p).accepts d) : Nonempty p.Curve :=
  ⟨Classical.choose hd.2.2.2.2.2.2.2.2.1⟩

theorem bounds (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
    (he : extra d x) (c : p.Curve) : 0 ≤ loss d x c ∧ loss d x c ≤ 1 := by
  have e := positive d hd c
  have h := he.2 c
  exact ⟨sub_nonneg.mpr ((div_le_one e).mpr h.2),sub_le_self _ (div_nonneg h.1 e.le)⟩

theorem upper (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
    (he : extra d x) (r : ℝ) :
    (gold p).value d x ≤ r ↔ ∀ c, loss d x c ≤ r := by
  change sSup (range (loss d x)) ≤ r ↔ _
  have hs : BddAbove (range (loss d x)) := ⟨1,by rintro _ ⟨c,rfl⟩;exact (bounds d hd x he c).2⟩
  obtain ⟨c⟩ := hasCurve d hd
  constructor
  · exact fun h i => (le_csSup hs ⟨i,rfl⟩).trans h
  · intro h
    have hn : (range (loss d x)).Nonempty := ⟨_,c,rfl⟩
    apply csSup_le hn
    rintro _ ⟨i,rfl⟩
    exact h i

def agrees (a b : ℝ → ℝ) (t : ℝ) := ∀ s, 0 ≤ s ∧ s < t → a s = b s
abbrev Rule := ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ
def acts (φ : Rule) (q z : ℝ → ℝ) (t : ℝ) :=
  ∀ s, 0 ≤ s ∧ s ≤ t → q s = φ s q z

/-- A deterministic rule reads the strict past of prices and sales.
    Implementability means the rule determines prices through t for a
    given observed history. No demand curve or sample id is available. -/
def induced (d : GInput p) (x : GPlan p) :=
  ∃ φ : Rule,
    (∀ t q q' z z', agrees q q' t → agrees z z' t → φ t q z = φ t q' z') ∧
    (∀ c w, acts φ (x.post c w) (count d x c w) d.horizon) ∧
    (∀ t, 0 ≤ t ∧ t ≤ d.horizon → ∀ q q' z,
      acts φ q z t → acts φ q' z t → q t = q' t)

theorem cause (d : GInput p) (x : GPlan p) :
    induced d x ↔ ∀ c w c' w' t,
      (0 ≤ t ∧ t ≤ d.horizon) ∧ agrees (count d x c w) (count d x c' w') t →
        x.post c w t = x.post c' w' t := by
  constructor
  · rintro ⟨φ,causal,run,uniq⟩ c w c' w' t ⟨ht,eq⟩
    apply uniq t ht _ _ (count d x c w)
    · exact fun s h => run c w s ⟨h.1,h.2.trans ht.2⟩
    · intro s h
      refine (run c' w' s ⟨h.1,h.2.trans ht.2⟩).trans (causal s _ _ _ _
        (fun _ _ => rfl) (fun u hu => (eq u ⟨hu.1,hu.2.trans_le h.2⟩).symm))
  · intro h
    let observed := fun (t : ℝ) (z : ℝ → ℝ) =>
      {v : ℝ | ∃ c w, agrees (count d x c w) z t ∧ x.post c w t = v}
    let φ : Rule := fun t _ z => sSup (observed t z)
    refine ⟨φ,?_,?_,?_⟩
    · intro t q q' z z' _ e
      apply congrArg sSup
      ext v
      constructor
      · rintro ⟨c,w,a,m⟩
        exact ⟨c,w,fun s hs => (a s hs).trans (e s hs),m⟩
      · rintro ⟨c,w,a,m⟩
        exact ⟨c,w,fun s hs => (a s hs).trans (e s hs).symm,m⟩
    · intro c w t ht
      have eq : observed t (count d x c w) = {x.post c w t} := by
        ext v
        constructor
        · rintro ⟨a,b,hist,rfl⟩
          exact h a b c w t ⟨ht,hist⟩
        · rintro rfl
          exact ⟨c,w,fun _ _ => rfl,rfl⟩
      change x.post c w t = sSup (observed t (count d x c w))
      rw [eq,csSup_singleton]
    · intro t ht q q' z h1 h2
      exact (h1 t ⟨ht.1,le_rfl⟩).trans (h2 t ⟨ht.1,le_rfl⟩).symm

theorem priceRows (d : GInput p) (hd : (gold p).accepts d)
    (x : GPlan p) (r : ℝ) :
    ((submitted p).feasible d (x,r) ∧ induced d x) ↔
    ((gold p).feasible d x ∧ extra d x ∧ r ≤ 1 ∧ (gold p).value d x ≤ r) := by
  have hb := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [submitted,ne_eq,ite_not]
  constructor
  · rintro ⟨⟨pol,inv,_,_,epi⟩,impl⟩
    have he : extra d x := ⟨fun c w => (pol c w).1.1,fun c => (epi c).1⟩
    obtain ⟨a⟩ := hasCurve d hd
    refine ⟨⟨?_,(cause d x).mp impl,inv⟩,he,(epi a).2.1.2,
      (upper d hd x he r).mpr (fun c => (epi c).2.2)⟩
    exact fun c w => ⟨(pol c w).2.1,fun t ht => ((pol c w).1.2 t ht).symm⟩
  · rintro ⟨⟨pol,na,inv⟩,he,hr,hval⟩
    refine ⟨⟨?_,inv,?_,fun c => (hb c).1,?_⟩,(cause d x).mpr na⟩
    · intro c w
      refine ⟨⟨he.1 c w,fun t ht => ((pol c w).2 t ht).symm⟩,(pol c w).1,?_⟩
      exact fun c' w' t h => na c w c' w' t ⟨h.1,fun s hs => (h.2 s hs).1⟩
    · intro c
      have a := (hb c).2
      simpa only [and_assoc,or_comm] using a
    · intro c
      have h := (upper d hd x he r).mp hval c
      exact ⟨he.2 c,⟨(bounds d hd x he c).1.trans h,hr⟩,h⟩

theorem eliminate (d : GInput p) (hd : (gold p).accepts d)
    (x : GPlan p) (r : ℝ) (h : (submitted p).feasible d (x,r)) :
    (gold p).value d x ≤ r ∧ (submitted p).feasible d (x,(gold p).value d x) := by
  simp only [submitted,ne_eq,ite_not] at h ⊢
  obtain ⟨pol,inv,bm,pos,epi⟩ := h
  have he : extra d x := ⟨fun c w => (pol c w).1.1,fun c => (epi c).1⟩
  have hv := (upper d hd x he _).mp le_rfl
  refine ⟨(upper d hd x he r).mpr (fun c => (epi c).2.2),pol,inv,bm,pos,?_⟩
  intro c
  exact ⟨(epi c).1,⟨(bounds d hd x he c).1.trans (hv c),
    (upper d hd x he 1).mpr (fun j => (bounds d hd x he j).2)⟩,hv c⟩

/-- A continuous-time rule can be causal without determining a unique
    trajectory. Both paths below are continuous, lie in [1,2] on [0,1],
    and can be followed when no sale is observed. -/
def delayed : Rule := fun t q _ => if t = 0 then 2 else 2*q (t/2)-2
theorem ambiguity :
    (∀ t q q' z z', agrees q q' t → agrees z z' t → 0 ≤ t →
      delayed t q z = delayed t q' z') ∧
    (∀ z, acts delayed (fun _ => 2) z 1 ∧ acts delayed (fun s => 2-s) z 1) ∧
    ((fun _ : ℝ => (2:ℝ)) 1 ≠ (fun s => 2-s) 1) := by
  refine ⟨?_,?_,by norm_num⟩
  · intro t q q' z z' h _ ht
    by_cases eq : t = 0
    · simp [delayed,eq]
    have pos := lt_of_le_of_ne ht (Ne.symm eq)
    simp [delayed,eq,h (t/2) ⟨by linarith,by linarith⟩]
  · intro z
    constructor <;> intro s h <;> by_cases eq : s = 0 <;> simp [delayed,eq] <;> ring

end Pricing
namespace SelfHistory
open Pricing MeasureTheory Filter
open scoped Topology
variable {Ω : Type} [MeasurableSpace Ω]
abbrev sys (Ω : Type) : GParam := ⟨Unit,Ω⟩
def quiet (f : ℝ → ℝ) := ∀ t, 0 ≤ t → t ≤ 1 → f t = 0

/-- Any price experiment with two possible realizations of a unit
    Poisson process on [0,1]: at least one arrival versus no arrival.
    No condition is put on arrival paths outside the quiet event.
    Only the zero-integrator property of the Stieltjes integral is used. -/
structure Experiment (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  clock : Ω → ℝ → ℝ
  zero : ∀ w, clock w 0 = 0
  silence : ∃ w, quiet (clock w)
  event : ∃ w, ¬ quiet (clock w)
  st : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ
  noSales : ∀ q f, quiet f → st 1 q f = 0

def I (t : ℝ) (f : ℝ → ℝ) := ∫ s in (0:ℝ)..t, f s
def arrival (q : ℝ → ℝ) (s : ℝ) := if q s = 0 then 0 else 2-q s
def bench (q : ℝ → ℝ) :=
  if (Measurable q ∧ (∀ s, (0:ℝ) ≤ s ∧ s ≤ 1 → (1 ≤ q s ∧ q s ≤ 2) ∨ q s = 0) ∧
        I 1 (arrival q) ≤ 1) then I 1 (fun s => q s * arrival q s) else 0

theorem best : sSup (range bench) = 1 := by
  have one : 1 ∈ range bench := by
    refine ⟨fun _ => 1,?_⟩
    norm_num [bench,arrival,I,measurable_const]
  have ub : ∀ z ∈ range bench, z ≤ (1:ℝ) := by
    rintro _ ⟨q,rfl⟩
    unfold bench
    split
    · unfold I
      rw [intervalIntegral.integral_of_le zero_le_one]
      let g := fun s => q s * arrival q s
      change (∫ t in Ioc (0:ℝ) 1, g t) ≤ 1
      by_cases hg : IntegrableOn g (Ioc (0:ℝ) 1)
      · calc
          _ ≤ ∫ _ in Ioc (0:ℝ) 1, (1:ℝ) := by
            apply setIntegral_mono_on hg (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
              measurableSet_Ioc
            intro s _
            simp only [g,arrival]
            split
            · norm_num
            · nlinarith [sq_nonneg (q s - 1)]
          _ = 1 := by rw [setIntegral_const,Real.volume_Ioc]; norm_num
      · rw [integral_undef hg]
        exact zero_le_one
    · exact zero_le_one
  have hn : (range bench).Nonempty := ⟨_,one⟩
  have ha : BddAbove (range bench) := ⟨1,ub⟩
  exact le_antisymm (csSup_le hn ub) (le_csSup ha one)

def d (m : Experiment Ω) : GInput (sys Ω) where
  horizon := 1
  inventory := 1
  low := 1
  high := 2
  maxRate := 1
  lowerK := 1
  upperK := 1
  minPeak := 1
  demand := fun _ u => 2-u
  poisson := m.clock
  cadlag := fun T q =>
    (∀ t, t ∈ Ico 0 T → ContinuousWithinAt q (Ici t) t) ∧
    (∀ t, t ∈ Ioc 0 T → ∃ a, Tendsto q (𝓝[<] t) (𝓝 a))
  measurable := fun _ q => Measurable q
  integral := I
  stieltjes := m.st
  almostSure := fun f => ∀ᵐ w ∂m.μ, f w
  expect := fun f => ∫ w, f w ∂m.μ
  benchmark := fun _ => 1

theorem ok (m : Experiment Ω) : (gold (sys Ω)).accepts (d m) := by
  obtain ⟨w,_⟩ := m.silence
  refine ⟨zero_lt_one,zero_lt_one,zero_lt_one,one_lt_two,zero_lt_one,zero_lt_one,
    le_rfl,zero_lt_one,⟨(),trivial⟩,⟨w,trivial⟩,?_,?_,?_,?_,m.zero,
    fun _ => ⟨zero_lt_one,best.symm⟩⟩
  · intro _ u h
    change 1 ≤ u ∧ u ≤ 2 at h
    change 0 ≤ 2-u ∧ 2-u ≤ 1
    constructor <;> linarith
  · intro _ u v _
    change 1*(v-u) ≤ (2-u)-(2-v) ∧ (2-u)-(2-v) ≤ 1*(v-u)
    constructor <;> linarith
  · exact fun _ => ⟨1,by norm_num [d]⟩
  · rintro _ u v t ⟨hu,hv,ht,ht'⟩
    change 1 ≤ u ∧ u ≤ 2 at hu
    change 1 ≤ v ∧ v ≤ 2 at hv
    refine ⟨t*u+(1-t)*v,?_,?_,?_⟩
    · change 1 ≤ t*u+(1-t)*v ∧ t*u+(1-t)*v ≤ 2
      constructor
      · nlinarith [mul_nonneg ht (sub_nonneg.mpr hu.1),
          mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hv.1)]
      · nlinarith [mul_nonneg ht (sub_nonneg.mpr hu.2),
          mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hv.2)]
    · simp only [d];ring
    · simp only [d]
      have e := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (u-v))
      nlinarith

def plan (m : Experiment Ω) : GPlan (sys Ω) where
  post := fun _ w t => if quiet (m.clock w) then 2-t else 2

theorem continuousPrice (m : Experiment Ω) (c : Unit) (w : Ω) :
    Continuous ((plan m).post c w) := by
  by_cases h : quiet (m.clock w)
  · simpa only [plan,h,if_true] using
      (continuous_const.sub continuous_id : Continuous (fun s : ℝ => 2-s))
  · simp only [plan,if_neg h]
    exact continuous_const

theorem zeroSales (m : Experiment Ω) (c : Unit) (w : Ω) :
    quiet (count (d m) (plan m) c w) := by
  intro u hu hu'
  change m.clock w (I u (arrival ((plan m).post c w))) = 0
  by_cases h : quiet (m.clock w)
  · have e : I u (arrival ((plan m).post c w)) = u^2/2 := by
      unfold I
      rw [intervalIntegral.integral_congr (g := fun s => s),integral_id]
      · ring
      · intro t ht
        rw [uIcc_of_le hu] at ht
        have neg : (2:ℝ)-t ≠ 0 := by linarith [ht.2]
        simp [arrival,plan,h,neg]
    rw [e]
    exact h _ (by positivity) (by nlinarith)
  · simpa [arrival,plan,h,I] using m.zero w

theorem same (m : Experiment Ω) :
    (submitted (sys Ω)).feasible (d m) (plan m,1) := by
  simp only [submitted,ne_eq,ite_not]
  refine ⟨?_,?_,?_,fun _ => zero_lt_one,?_⟩
  · intro c w
    have cont := continuousPrice m c w
    refine ⟨⟨cont.measurable,?_⟩,⟨fun _ _ => cont.continuousWithinAt,
      fun t _ => ⟨_,cont.continuousWithinAt.tendsto⟩⟩,?_⟩
    · rintro t ⟨ht,ht'⟩
      change t ≤ 1 at ht'
      right
      by_cases h : quiet (m.clock w) <;> norm_num [plan,h,d] <;> constructor <;> linarith
    · rintro c' w' t ⟨⟨ht,_⟩,h⟩
      by_cases eq : t = 0
      · simp [plan,eq]
      have hp := lt_of_le_of_ne ht (Ne.symm eq)
      have a := (h (t/2) ⟨by linarith,by linarith⟩).2
      by_cases q : quiet (m.clock w) <;> by_cases q' : quiet (m.clock w') <;>
        simp [plan,q,q'] at a ⊢ <;> linarith
  · intro c
    exact eventually_of_forall (fun w => (zeroSales m c w 1 zero_le_one le_rfl).le.trans zero_le_one)
  · intro c
    have a := ((ok m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c).2
    simpa only [and_assoc,or_comm] using a
  · intro c
    have h : revenue (d m) (plan m) c = 0 := by
      change (∫ w, m.st 1 ((plan m).post c w) (count (d m) (plan m) c w) ∂m.μ) = 0
      simp_rw [fun w => m.noSales _ _ (zeroSales m c w)]
      simp
    change (0 ≤ revenue (d m) (plan m) c ∧ revenue (d m) (plan m) c ≤ 1) ∧
      (0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1) ∧ 1-revenue (d m) (plan m) c/1 ≤ 1
    rw [h]
    norm_num

theorem separated (m : Experiment Ω) :
    (submitted (sys Ω)).feasible (d m) (plan m,1) ∧
    ¬(gold (sys Ω)).feasible (d m) (plan m) := by
  refine ⟨same m,?_⟩
  intro hg
  obtain ⟨w,hw⟩ := m.silence
  obtain ⟨v,hv⟩ := m.event
  have cl : agrees (count (d m) (plan m) () w) (count (d m) (plan m) () v) 1 :=
    fun t h => (zeroSales m () w t h.1 h.2.le).trans (zeroSales m () v t h.1 h.2.le).symm
  have e := hg.2.1 () w () v 1 ⟨⟨zero_le_one,le_rfl⟩,cl⟩
  norm_num [plan,hw,hv] at e

/-- Non-vacuity on a concrete path space. Right-endpoint sums are
    identically zero on every no-sale path. We need no general theorem
    about convergence on other paths. -/
abbrev Sample := ℝ → ℝ
def rs (t : ℝ) (q f : ℝ → ℝ) :=
  limUnder atTop (fun n : ℕ => ∑ i : Fin (n+1),
    q (t*((i.val:ℝ)+1)/(n+1:ℝ)) *
      (f (t*((i.val:ℝ)+1)/(n+1:ℝ)) - f (t*i.val/(n+1:ℝ))))

theorem rsSilent (q f : ℝ → ℝ) (h : quiet f) : rs 1 q f = 0 := by
  apply Tendsto.limUnder_eq
  have eq (n : ℕ) : (∑ i : Fin (n+1),
      q (1*((i.val:ℝ)+1)/(n+1:ℝ)) *
      (f (1*((i.val:ℝ)+1)/(n+1:ℝ)) - f (1*i.val/(n+1:ℝ)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have den : (0:ℝ) < n+1 := by positivity
    rw [h _ (by positivity) ((div_le_iff den).mpr (by linarith)),
        h _ (by positivity) ((div_le_iff den).mpr (by linarith))]
    ring
  simp_rw [eq]
  exact tendsto_const_nhds

def canonical (μ : Measure Sample) : Experiment Sample where
  μ := μ
  clock := fun w t => w t - w 0
  zero := fun _ => sub_self _
  silence := ⟨fun _ => 0,fun _ _ _ => sub_self _⟩
  event := by
    refine ⟨fun t => if t < 1 then 0 else 1,?_⟩
    intro h
    have e := h 1 zero_le_one le_rfl
    norm_num at e
  st := rs
  noSales := rsSilent

/-- The violation is already present after minimizing out the private
    epigraph variable. It changes the projected set of price paths. -/
theorem afterProjection (μ : Measure Sample) :
    ∃ a : GInput (sys Sample), (gold (sys Sample)).accepts a ∧
      ∃ x : GPlan (sys Sample),
        IsLeast {r : ℝ | (submitted (sys Sample)).feasible a (x,r)}
          ((gold (sys Sample)).value a x) ∧
        ¬ (gold (sys Sample)).feasible a x := by
  let m := canonical μ
  have h := separated m
  refine ⟨d m,ok m,plan m,⟨?_,?_⟩,h.2⟩
  · exact (eliminate _ (ok m) _ _ h.1).2
  · exact fun r hr => (eliminate _ (ok m) _ r hr).1
end SelfHistory

open Pricing
theorem effective (p : GParam) (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    ((gold p).feasible d x ∧ extra d x) ↔
      induced d x ∧ IsLeast {r : ℝ | (submitted p).feasible d (x,r)} ((gold p).value d x) := by
  constructor
  · rintro ⟨h,he⟩
    have impl := (cause d x).mpr h.2.1
    have hu := (upper d hd x he 1).mpr (fun c => (bounds d hd x he c).2)
    exact ⟨impl,((priceRows d hd x _).mpr ⟨h,he,hu,le_rfl⟩).1,
      fun r hr => (eliminate d hd x r hr).1⟩
  · rintro ⟨impl,h⟩
    have e := (priceRows d hd x _).mp ⟨h.1,impl⟩
    exact ⟨e.1,e.2.1⟩
namespace Fluid
variable {p : GParam} (d : GInput p) (c : p.Curve)
def P (y : ℝ) := d.low ≤ y ∧ y ≤ d.high
def slope (a y : ℝ) := (y*d.demand c y - a*d.demand c a)/(d.demand c y-d.demand c a)
theorem reverseOrder (hd : (gold p).accepts d) {a b} (ha : P d a) (hb : P d b)
   (h : a≤b) : d.lowerK * (b-a) ≤ d.demand c a - d.demand c b :=
   (hd.2.2.2.2.2.2.2.2.2.2.2.1 c a b ⟨ha,hb,h⟩).1
theorem strict (hd : (gold p).accepts d) {a b} (ha : P d a) (hb : P d b)
   (h : a<b) : d.demand c b < d.demand c a :=
    sub_pos.mp ((mul_pos hd.2.2.2.2.2.1 (sub_pos.mpr h)).trans_le (reverseOrder d c hd ha hb h.le))
theorem ant (hd : (gold p).accepts d) {a b} (ha : P d a) (hb : P d b)
   (h : d.demand c a ≤ d.demand c b) : b≤a := le_of_not_gt fun e => h.not_lt (strict d c hd ha hb e)
theorem nn (hd : (gold p).accepts d) {a} (ha : P d a) : 0 ≤ d.demand c a ∧ d.demand c a ≤ d.maxRate :=
  hd.2.2.2.2.2.2.2.2.2.2.1 c a ha
theorem chord (hd : (gold p).accepts d) {a b q} (ha : P d a) (hb : P d b)
  (h : d.demand c b < d.demand c a) (y : d.demand c b ≤ q) (z : q ≤ d.demand c a) :
   ∃ u,P d u ∧ d.demand c u=q ∧
     (q-d.demand c b)*(a*d.demand c a)+(d.demand c a-q)*(b*d.demand c b) ≤
       (d.demand c a-d.demand c b)*(u*d.demand c u) := by
  let t := (q-d.demand c b)/(d.demand c a-d.demand c b)
  have hp := sub_pos.mpr h
  have tp : 0≤t := div_nonneg (sub_nonneg.mpr y) hp.le
  have tl : t≤1 := (div_le_one hp).mpr (by linarith)
  obtain ⟨u,hu,e,g⟩ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c a b t ⟨ha,hb,tp,tl⟩
  have te : t*(d.demand c a-d.demand c b)=q-d.demand c b := div_mul_cancel₀ _ hp.ne'
  refine ⟨u,hu,by linarith,?_⟩
  have h2 : (1-t)*(d.demand c a-d.demand c b)=d.demand c a-q := by linarith
  rw [← te,← h2]
  linarith only [mul_le_mul_of_nonneg_left g hp.le]
theorem support (hd : (gold p).accepts d) (q) (hq : P d q) :
  ∃ a : ℝ,∀ y,P d y → y*d.demand c y ≤ a*(d.demand c y-d.demand c q)+q*d.demand c q := by
  let S : Set ℝ := {z | ∃ y,P d y ∧ d.demand c q < d.demand c y ∧ slope d c q y = z}
  let m := -(d.maxRate/d.lowerK)
  have hm : m≤q := (neg_nonpos.mpr (div_nonneg hd.2.2.2.2.1.le hd.2.2.2.2.2.1.le)).trans (hd.2.2.1.le.trans hq.1)
  have bd : BddAbove (insert m S) := by
    refine ⟨q,?_⟩
    rintro z (rfl|⟨y,hy,h,rfl⟩)
    · exact hm
    · apply (div_le_iff (sub_pos.mpr h)).mpr
      linarith only [mul_le_mul_of_nonneg_right (ant d c hd hq hy h.le) (nn d c hd hy).1]
  refine ⟨sSup (insert m S),?_⟩
  intro y hy
  rcases lt_trichotomy (d.demand c q) (d.demand c y) with h|h|h
  · have u := le_csSup bd (show slope d c q y ∈ insert m S from Or.inr ⟨y,hy,h,rfl⟩)
    have v := (div_le_iff (sub_pos.mpr h)).mp u
    linarith
  · have eq := le_antisymm (ant d c hd hq hy h.le) (ant d c hd hy hq h.ge)
    rw [eq,sub_self,mul_zero,zero_add]
  · have hu : sSup (insert m S) ≤ slope d c q y := by
      refine csSup_le ⟨m,Or.inl rfl⟩ ?_
      rintro z (rfl|⟨x,hx,g,rfl⟩)
      · apply (le_div_iff_of_neg (sub_neg.mpr h)).mpr
        have a := ant d c hd hy hq h.le
        have b := reverseOrder d c hd hq hy a
        have k := hd.2.2.2.2.2.1
        have e := mul_le_mul_of_nonneg_right b (div_nonneg hd.2.2.2.2.1.le k.le)
        have e1 : d.maxRate*(y-q) ≤ (d.demand c q-d.demand c y)*(d.maxRate/d.lowerK) := by
          calc
            _ = d.lowerK*(y-q)*(d.maxRate/d.lowerK) := by field_simp [k.ne'];ring
            _ ≤ _ := e
        dsimp only [m]
        linarith only [e1,mul_le_mul_of_nonneg_left (nn d c hd hy).2 (sub_nonneg.mpr a),
          mul_nonneg (hd.2.2.1.le.trans hq.1) (sub_nonneg.mpr h.le)]
      · obtain ⟨u,hp,e,r⟩ := chord d c hd hx hy (h.trans g) h.le g.le
        have uq := le_antisymm (ant d c hd hq hp e.ge) (ant d c hd hp hq e.le)
        subst u
        unfold slope
        rw [div_le_iff (sub_pos.mpr g),div_mul_eq_mul_div,le_div_iff_of_neg (sub_neg.mpr h)]
        linarith
    have v := (le_div_iff_of_neg (sub_neg.mpr h)).mp hu
    linarith
-- Occupation statistics on the regular-price set. The last line is
-- positivity of the time-price occupation integral on affine tests.
structure Occupation (J : ℝ) where
  active : ℝ
  sold : ℝ
  span : 0 ≤ active ∧ active ≤ d.horizon
  capacity : sold ≤ d.inventory
  positive : ∀ a b e : ℝ, (∀ y, P d y → a*(y*d.demand c y)+b*d.demand c y + e ≥ 0) →
    a*J+b*sold+e*active ≥ 0
def rate (y : ℝ) := if y=0 then 0 else d.demand c y
def deterministic (q : ℝ → ℝ) :=
  if d.measurable d.horizon q ∧ (∀ t,0≤t ∧ t≤d.horizon → P d (q t) ∨ q t=0) ∧
    d.integral d.horizon (fun t => rate d c (q t)) ≤ d.inventory
  then d.integral d.horizon (fun t => q t * rate d c (q t)) else 0
def window (a y : ℝ) := fun t : ℝ => if t<a then y else 0
structure Clock : Prop where
  rect : ∀ a y, 0≤a → a≤d.horizon → P d y →
    d.measurable d.horizon (window a y) ∧
    d.integral d.horizon (fun t => rate d c (window a y t))=a*d.demand c y ∧
    d.integral d.horizon (fun t => window a y t*rate d c (window a y t))=a*(y*d.demand c y)
  bounded : BddAbove (Set.range (deterministic d c))
theorem fluidBound (hd : (gold p).accepts d) (h : Clock d c)
    {J : ℝ} (occ : Occupation d c J) : 0≤J ∧ J≤d.benchmark c := by
  have lower := hd.2.2.1
  have hh := hd.2.2.2.1
  have lo : P d d.low := ⟨le_rfl,hh.le⟩
  have hi : P d d.high := ⟨hh.le,le_rfl⟩
  have non : 0≤J := by
    have a := occ.positive 1 0 0 (fun y hy => by simpa using mul_nonneg (lower.le.trans hy.1) (nn d c hd hy).1)
    simpa using a
  refine ⟨non,?_⟩
  have lb : d.demand c d.high * occ.active ≤ occ.sold := by
    have a := occ.positive 0 1 (-(d.demand c d.high)) (fun y hy => by
      have r := reverseOrder d c hd hy hi hy.2
      linarith [mul_nonneg hd.2.2.2.2.2.1.le (sub_nonneg.mpr hy.2)])
    linarith
  have ub : occ.sold ≤ d.demand c d.low * occ.active := by
    have a := occ.positive 0 (-1) (d.demand c d.low) (fun y hy => by
      have r := reverseOrder d c hd lo hy hy.1
      linarith [mul_nonneg hd.2.2.2.2.2.1.le (sub_nonneg.mpr hy.1)])
    linarith
  rcases occ.span.1.eq_or_lt with z|z
  · have a := occ.positive (-1) d.high 0 (fun y hy => by
      linarith only [mul_le_mul_of_nonneg_right hy.2 (nn d c hd hy).1])
    rw [← z,mul_zero] at ub lb
    rw [le_antisymm ub lb] at a
    linarith [Pricing.positive d hd c]
  obtain ⟨y,hy,e,_⟩ := chord d c hd lo hi (strict d c hd lo hi hh)
    ((le_div_iff z).mpr lb) ((div_le_iff z).mpr ub)
  have sell : occ.active*d.demand c y=occ.sold := by rw [mul_comm,e,div_mul_cancel₀ _ z.ne']
  obtain ⟨a,aa⟩ := support d c hd y hy
  have b := occ.positive (-1) a (y*d.demand c y - a*d.demand c y) (fun r hr => by linarith [aa r hr])
  rw [← sell] at b
  have tgt : J ≤ occ.active*(y*d.demand c y) := by linarith only [b]
  have law := h.rect _ y z.le occ.span.2 hy
  have adm : ∀ t,0≤t ∧ t≤d.horizon → P d (window occ.active y t) ∨ window occ.active y t=0 := by
    intro t _;unfold window;split;exact Or.inl hy;exact Or.inr rfl
  have witness : deterministic d c (window occ.active y) = occ.active*(y*d.demand c y) := by
    rw [deterministic,if_pos ⟨law.1,adm,law.2.1.le.trans (sell.le.trans occ.capacity)⟩,law.2.2]
  have size : d.benchmark c = sSup (Set.range (deterministic d c)) :=
     (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c).2
  rw [size]; exact tgt.trans (le_csSup h.bounded ⟨_,witness⟩)
-- Interface to the time-change law. For the regular-price occupation
-- measure, the two compensator identities identify the first moments.
-- The operator below acts only on bounded price tests on [low,high].
structure MeasureData (x : GPlan p) where
  mass : (ℝ → ℝ) → ℝ
  monotone : ∀ a b e : ℝ,
    (∀ y,P d y → 0 ≤ a*(y*d.demand c y)+b*d.demand c y+e) →
    0 ≤ mass (fun y => a*(y*d.demand c y)+b*d.demand c y+e)
  linear : ∀ a b e : ℝ, mass (fun y => a*(y*d.demand c y)+b*d.demand c y+e) =
     a*mass (fun y => y*d.demand c y)+b*mass (d.demand c)+e*mass (fun _ => 1)
  activeTime : 0≤mass (fun _ => 1) ∧ mass (fun _ => 1)≤d.horizon
  saleMoment : mass (d.demand c) = d.expect (fun w => Pricing.count d x c w d.horizon)
  cashMoment : mass (fun y => y*d.demand c y) = Pricing.revenue d x c
  monotoneSales : d.almostSure (fun w => Pricing.count d x c w d.horizon ≤ d.inventory) →
    d.expect (fun w => Pricing.count d x c w d.horizon) ≤ d.inventory
def stats (x : GPlan p) (h : (gold p).feasible d x) (m : MeasureData d c x) :
    Occupation d c (Pricing.revenue d x c) where
  active := m.mass (fun _ => 1)
  sold := m.mass (d.demand c)
  span := m.activeTime
  capacity := m.saleMoment.le.trans (m.monotoneSales (h.2.2 c))
  positive := by
    intro a b e v
    have g := m.monotone a b e v
    rw [m.linear,m.cashMoment] at g
    exact g
structure Laws : Prop where
  time : ∀ c,Clock d c
  comp : ∀ x,(gold p).feasible d x → ∀ c,Nonempty (MeasureData d c x)
  regular : ∀ q,d.cadlag d.horizon q → d.measurable d.horizon q
theorem extraRows (hd : (gold p).accepts d) (hm : Laws d) (x : GPlan p) (h : (gold p).feasible d x) :
    Pricing.extra d x :=
  ⟨fun c w => hm.regular _ (h.1 c w).1,fun c =>
    fluidBound d c hd (hm.time c) (stats d c x h (Classical.choice (hm.comp x h c)))⟩
-- Only the observed demand prefix can be fed into the seller's
-- executable policy. The result consists of its entire quote prefix.
abbrev Past (t : ℝ) := {s : ℝ // 0≤s ∧ s<t} → ℝ
def inputPrefix (z : ℝ → ℝ) (t : ℝ) : Past t := fun s => z s.val
def runnable (x : GPlan p) := ∃ run : ∀ t : ℝ,Past t → ℝ → ℝ,
    ∀ c w t,0≤t → t≤d.horizon → ∀ s,0≤s → s≤t →
     run t (inputPrefix (Pricing.count d x c w) t) s = x.post c w s
theorem replay (x : GPlan p) : runnable d x ↔ Pricing.induced d x := by
  rw [Pricing.cause]
  constructor
  · rintro ⟨run,h⟩ c w c' w' t ⟨ht,hz⟩
    have e : inputPrefix (Pricing.count d x c w) t = inputPrefix (Pricing.count d x c' w') t :=
      funext fun i => hz i.val i.property
    rw [← h c w t ht.1 ht.2 t ht.1 le_rfl,e,h c' w' t ht.1 ht.2 t ht.1 le_rfl]
  · intro h
    let obs := fun t (z : Past t) s =>
      {u : ℝ | ∃ c w,inputPrefix (Pricing.count d x c w) t=z ∧ x.post c w s=u}
    refine ⟨fun t z s => sSup (obs t z s),?_⟩
    intro c w t ht th s hs st
    have singleton : obs t (inputPrefix (Pricing.count d x c w) t) s = {x.post c w s} := by
      ext u
      constructor
      · rintro ⟨a,b,e,rfl⟩
        exact h a b c w s ⟨⟨hs,st.trans th⟩,fun i hi => congrFun e ⟨i,hi.1,hi.2.trans_le st⟩⟩
      · rintro rfl;exact ⟨c,w,rfl,rfl⟩
    change sSup (obs t (inputPrefix (Pricing.count d x c w) t) s) = _
    rw [singleton,csSup_singleton]
theorem attained (hd : (gold p).accepts d) (hm : Laws d) (x : GPlan p) :
     (gold p).feasible d x ↔ runnable d x ∧
      IsLeast {r : ℝ | (submitted p).feasible d (x,r)} ((gold p).value d x) := by
  rw [replay,← effective p d hd x]
  exact ⟨fun h => ⟨h,extraRows d hd hm x h⟩,And.left⟩
theorem infima (hd : (gold p).accepts d) (hm : Laws d) :
    sInf (Set.range (fun y : {x // (gold p).feasible d x} => (gold p).value d y.val)) =
    sInf {r : ℝ | ∃ x,runnable d x ∧ (submitted p).feasible d (x,r)} := by
  let U := Set.range (fun y : {x // (gold p).feasible d x} => (gold p).value d y.val)
  let V := {r : ℝ | ∃ x,runnable d x ∧ (submitted p).feasible d (x,r)}
  have sub : U ⊆ V := by
    rintro _ ⟨⟨x,h⟩,rfl⟩
    have a := (attained d hd hm x).mp h
    exact ⟨x,a.1,a.2.1⟩
  have low (r : ℝ) (h : r ∈ V) : ∃ v ∈ U,v≤r := by
    obtain ⟨x,e,u⟩ := h
    have a := (Pricing.priceRows d hd x r).mp ⟨u,(replay d x).mp e⟩
    exact ⟨_,⟨⟨x,a.1⟩,rfl⟩,a.2.2.2⟩
  have bv : BddBelow V := by
    refine ⟨0,?_⟩
    rintro r ⟨x,e,u⟩
    have q := (Pricing.priceRows d hd x r).mp ⟨u,(replay d x).mp e⟩
    obtain ⟨i⟩ := Pricing.hasCurve d hd
    exact (Pricing.bounds d hd x q.2.1 i).1.trans ((Pricing.upper d hd x q.2.1 r).mp q.2.2.2 i)
  change sInf U=sInf V
  by_cases h : V.Nonempty
  · obtain ⟨r,hr⟩ := h
    have hv : V.Nonempty := ⟨r,hr⟩
    obtain ⟨v,hv',_⟩ := low r hr
    apply le_antisymm
    · apply le_csInf hv
      intro a ha
      obtain ⟨z,hz,g⟩ := low a ha
      exact (csInf_le (bv.mono sub) hz).trans g
    · exact le_csInf ⟨v,hv'⟩ (fun a ha => csInf_le bv (sub ha))
  · have u : ¬U.Nonempty := fun g => h (g.mono sub)
    rw [Set.not_nonempty_iff_eq_empty.mp h,Set.not_nonempty_iff_eq_empty.mp u]
end Fluid
end
#print axioms Pricing.cause
#print axioms Pricing.eliminate
#print axioms Pricing.priceRows
#print axioms Pricing.ambiguity
#print axioms SelfHistory.ok
#print axioms SelfHistory.separated
#print axioms SelfHistory.afterProjection
#print axioms effective

#print axioms Fluid.support

#print axioms Fluid.fluidBound

#print axioms Fluid.replay
#print axioms Fluid.attained
#print axioms Fluid.infima

#check Pricing.cause
#check Pricing.eliminate
#check Pricing.priceRows
#check Pricing.ambiguity
#check SelfHistory.ok
#check SelfHistory.separated
#check SelfHistory.afterProjection
#check effective
#check Fluid.support
#check Fluid.fluidBound
#check Fluid.replay
#check Fluid.attained
#check Fluid.infima
