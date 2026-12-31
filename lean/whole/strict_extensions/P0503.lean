import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
namespace Skip
open MeasureTheory
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
abbrev p : Parameter := ⟨Bool⟩
def d : Input p where
  layers := 1
  deadline := 10
  origin := false
  nextStation := fun _ _ _ => true
  weight := fun _ _ _ i => if i = 0 then 32 else 0

def skip (_ : Bool) (_ : Finset ℕ) (_ : ℕ) (_ : ℝ × ℝ) := false

theorem admitted : (model p).accepts d := by norm_num [model,d]

theorem allWin (x : Plan p) (h : (model p).feasible d x) :
    (model p).value d x = 1 := by
  have recu := (h.2 0 (by decide) false 0).1
  have terminal : ∀ t : ℕ, x.table 1 true t = if t ≤ 10 then 1 else 0 := h.1 true
  change x.table 0 false 0 = 1
  norm_num [p,d,terminal] at recu
  exact recu

abbrev Lines := Finset ℕ
abbrev Wait := ℝ → ℝ → Lines → ℝ
theorem zeroFold (step : ℕ → Wait → Wait)
    (fix : ∀ i, step i (fun _ _ _ => 0) = fun _ _ _ => 0)
    (n : ℕ) (a b : ℝ) (s : Lines) :
    Nat.rec (motive := fun _ => Wait) (fun _ _ _ => 0) step n a b s = 0 := by
  suffices h : Nat.rec (motive := fun _ => Wait) (fun _ _ _ => 0) step n = fun _ _ _ => 0 by
    rw [h]
  induction n with
  | zero => rfl
  | succ i ih => exact congrArg (step i) ih |>.trans (fix i)

theorem rangeZero (f : ℕ → ℝ) (h : ∀ n, f n = 0) : sSup (Set.range f) = 0 := by
  rw [show f = fun _ => 0 from funext h,Set.range_const,csSup_singleton]

abbrev Cdf := Bool → ℕ → ℝ → ℝ
theorem skipped (st : Finset Bool) (l : Lines) (available : Bool → Lines)
    (next : Bool → ℕ → Bool) (T : ℝ) (F G : Cdf) :
    submittedPairs p d st true l available next T F G skip 0 := by
  refine ⟨skip,?_,rfl,?_⟩
  · simp [feasibleRows,skip]
  · unfold modelValue
    dsimp only
    rw [if_neg (show ¬ d.origin = true from Bool.false_ne_true)]
    apply rangeZero
    intro n
    cases n with
    | zero => simp [d]
    | succ i =>
      simp only [Nat.rec,show ¬ d.origin = true from Bool.false_ne_true,if_false]
      apply zeroFold
      intro _
      funext a b u
      simp [skip]

def cdf (x : ℝ) := min (max x 0) 1
def lines : Lines := {0,1}
def stations : Finset Bool := {false,true}
theorem legal : externalInputs p d stations true lines (fun _ => lines)
    (fun _ _ => true) 10 (fun _ _ => cdf) (fun _ _ => cdf) := by
  refine ⟨by simp [stations,d], by norm_num, ?_, ?_⟩
  · simp [stations]
  · intro _ _ _
    have hc : Continuous cdf := (continuous_id.max continuous_const).min continuous_const
    refine ⟨hc,hc,?_,?_⟩
    · intro x
      have lo : 0 ≤ cdf x := le_min (le_max_right _ _) zero_le_one
      have hi : cdf x ≤ 1 := min_le_right _ _
      refine ⟨lo,hi,lo,hi,fun h => ?_,fun t h => ?_⟩
      · simp [cdf,max_eq_right h]
      · exact ⟨min_le_min (max_le_max h le_rfl) le_rfl,min_le_min (max_le_max h le_rfl) le_rfl⟩
    · intro eps h
      have h1 : cdf 1 > 1 - eps := by simpa [cdf] using h
      exact ⟨⟨1,h1⟩,⟨1,h1⟩⟩

theorem noneZero : ¬ ∃ y, PlanGraph.Reachable (model p) d y 0 := by
  rintro ⟨_,x,h,_,hv⟩
  exact one_ne_zero ((allWin x h).symm.trans hv)
/-- Positive continuous clocks. Line 0 rides for 2 to 2+1/16;
    line 1 for 4 to 4+1/16. No wait exceeds 1/16. -/
def duration (t x : ℝ) := cdf (16*(x-t))
def waitLaw (_ : Bool) (_ : ℕ) := duration 0
def length (i : ℕ) : ℝ := if i = 0 then 2 else 4
def rideLaw (_ : Bool) (i : ℕ) := duration (length i)

theorem cdfRule (t : ℝ) (ht : 0 ≤ t) :
    Continuous (duration t) ∧ (∀ x, 0 ≤ duration t x ∧ duration t x ≤ 1) ∧
    (∀ x, x ≤ 0 → duration t x = 0) ∧ Monotone (duration t) ∧ duration t (t+1/16) = 1 := by
  refine ⟨((continuous_const.mul (continuous_id.sub continuous_const)).max continuous_const).min continuous_const,
    fun _ => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩,?_,?_,?_⟩
  · intro x hx
    have h : 16*(x-t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (le_trans hx ht))
    simp [duration,cdf,max_eq_right h]
  · intro x y h
    exact min_le_min (max_le_max (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (by norm_num)) le_rfl) le_rfl
  · norm_num [duration,cdf]

theorem aligned : externalInputs p d stations true lines (fun _ => lines)
    (fun _ _ => true) 10 waitLaw rideLaw := by
  refine ⟨by simp [stations,d], by norm_num, ?_, ?_⟩
  · simp [stations]
  · intro _ i _
    obtain ⟨ct,bt,zt,mt,ft⟩ := cdfRule 0 le_rfl
    obtain ⟨cu,bu,zu,mu,fu⟩ := cdfRule (length i) (by unfold length; split <;> norm_num)
    refine ⟨ct,cu,?_,?_⟩
    · exact fun x => ⟨(bt x).1,(bt x).2,(bu x).1,(bu x).2,
        fun h => ⟨zt x h,zu x h⟩,fun _ h => ⟨mt h,mu h⟩⟩
    · intro eps h
      exact ⟨⟨0+1/16,by rw [waitLaw,ft]; exact sub_lt_self _ h⟩,⟨length i+1/16,by rw [rideLaw,fu]; exact sub_lt_self _ h⟩⟩

theorem different :
    (model p).accepts d ∧ externalInputs p d stations true lines (fun _ => lines)
      (fun _ _ => true) 10 waitLaw rideLaw ∧
    (∃ y, submittedPairs p d stations true lines (fun _ => lines)
      (fun _ _ => true) 10 waitLaw rideLaw y 0) ∧
    ¬ ∃ z, PlanGraph.Reachable (model p) d z 0 :=
  ⟨admitted,aligned,⟨_,skipped _ _ _ _ _ _ _⟩,noneZero⟩
end
end Skip
#print axioms Skip.different
#print axioms Skip.admitted
#print axioms Skip.allWin
#print axioms Skip.skipped
#print axioms Skip.legal
#print axioms Skip.noneZero

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 ∧ ∃ v, (∃ y, submittedPairs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 y v) ∧ ¬ ∃ z, PlanGraph.Reachable (WholeReference.model p) d z v :=
  ⟨Skip.p,Skip.d,Skip.different.1,_,_,_,_,_,_,_,_,Skip.aligned,0,Skip.different.2.2⟩
#print axioms extensionWitness
