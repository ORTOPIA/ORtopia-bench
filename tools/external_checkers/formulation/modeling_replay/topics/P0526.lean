import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Ambulance
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {S B : Type*} [Fintype B] [DecidableEq B]
def FinAct (E B : Type*) [Fintype B] := {x : E → B → ℕ // ∀ i,
  (∀ b,x i b=0 ∨ x i b=1) ∧ ∑ b, x i b=1}
def encode {E : Type*} (u:E→B) : FinAct E B :=
  ⟨fun i b => if u i = b then 1 else 0,by
    intro i; constructor; · intro b; by_cases e:u i=b <;> simp [e]
    · simp⟩
theorem uniqueBase {E : Type*} (x:FinAct E B) (i:E) :
    ∃ b,∀ j,x.val i j=if b=j then 1 else 0 := by
  classical
  let active := Finset.univ.filter (fun a => x.val i a=1)
  have hs : ∑ b, x.val i b = ∑ b∈active, (1:ℕ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl;intro a _
    rcases (x.property i).1 a with e|e <;> simp [e]
  have hc : active.card=1 := by simpa using hs.symm.trans (x.property i).2
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
  refine ⟨k,fun a => ?_⟩
  have hmem : x.val i a=1 ↔ a=k := by
    have e : a∈active ↔ a=k := by rw [hk]; simp
    simpa [active] using e
  by_cases h : a=k
  · simpa [h] using (hmem.mpr h)
  · simpa [Ne.symm h] using ((x.property i).1 a).resolve_right (fun e => h (hmem.mp e))
def decoder {E : Type*} (x:FinAct E B) : E→B := fun i => Classical.choose (uniqueBase x i)
theorem encodeDecode {E : Type*} (x:FinAct E B) : encode (decoder x)=x := by
  apply Subtype.ext
  funext i j
  exact ((Classical.choose_spec (uniqueBase x i)) j).symm
theorem decodeEncode {E : Type*} (x:E→B) : decoder (encode x)=x := by
  funext i
  have h := Classical.choose_spec (uniqueBase (encode x) i) (x i)
  change (if x i=x i then (1:ℕ) else 0) = (if decoder (encode x) i=x i then 1 else 0) at h
  split_ifs at h with eq eq
  · exact eq
  · contradiction
def recode {E : S → Type*} (p : (s:S) → E s → B) (s:S) := encode (p s)
def realise {Ω : Type*} {E:S→Type*} (initial : S) (step : ℕ → Ω → (s:S) → (E s → B) → S)
    (p : (s:S) → E s → B) (w:Ω) : ℕ→S
  | 0 => initial
  | n+1 => let s := realise initial step p w n; step n w s (p s)
def bitsRealise {Ω : Type*} {E:S→Type*} (initial : S) (step : ℕ → Ω → (s:S) → (E s → B) → S)
    (p : (s:S) → FinAct (E s) B) (w:Ω) : ℕ→S
  | 0 => initial
  | n+1 => let s := bitsRealise initial step p w n; step n w s (decoder (p s))
theorem sameEvents {Ω : Type*} {E:S→Type*} (initial : S) (step : ℕ → Ω → (s:S) → (E s → B) → S)
    (p : (s:S) → E s → B) (w:Ω) : bitsRealise initial step (recode p) w = realise initial step p w := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitsRealise,realise,recode,decodeEncode]
    exact congrArg (fun s => step n w s (p s)) ih
def late (T Δ start stop call : ℝ) (scene urgent : Bool) : ℝ≥0∞ :=
  if start ≤ T ∧ scene ∧ urgent ∧ Δ<stop-call then 1 else 0
def value {Ω : Type*} [MeasurableSpace Ω] (p:Measure Ω) (tr:Ω→ℕ→S) (time:S→ℝ)
   (D:ℝ→ℝ≥0∞) (cost:S→S→ℝ≥0∞) :=
  ∫⁻ w, ∑' n:ℕ, D (time (tr w n))*cost (tr w n) (tr w (n+1)) ∂p
theorem whole {Ω : Type*} [MeasurableSpace Ω] {E:S→Type*} (p:Measure Ω)
    (ini:S) (step:ℕ→Ω→(s:S)→(E s→B)→S) (time:S→ℝ) (D:ℝ→ℝ≥0∞) (cost:S→S→ℝ≥0∞)
    (u:(s:S)→E s→B) :
    value p (bitsRealise ini step (recode u)) time D cost =
      value p (realise ini step u) time D cost := by
  have h : bitsRealise ini step (recode u)=realise ini step u := funext (sameEvents ini step u)
  rw [h]
theorem thresholdBoundary (T Δ stop call : ℝ) (he : stop-call=Δ) :
    late T Δ T stop call true true=0 := by simp [late,he]
theorem boundaryCost : late 0 1 0 2 0 true true=1 := by norm_num [late]
def unspecified (a t : ℝ) : Option ℝ := if a=0 ∧ t=0 then none else some (a^t)
def chosenOne (a t : ℝ) : Option ℝ := if a=0 ∧ t=0 then some 1 else some (a^t)
theorem zeroDiff :
    (unspecified 0 0).map (· * (1:ℝ))=none ∧
    (chosenOne 0 0).map (· * (1:ℝ))=some 1 ∧ late 0 1 0 2 0 true true=1 := by
  norm_num [unspecified,chosenOne,late]
#print axioms encodeDecode
#print axioms decodeEncode
#print axioms sameEvents
#print axioms whole
#print axioms thresholdBoundary
#print axioms boundaryCost
#print axioms zeroDiff
theorem attainable {Ω : Type*} [MeasurableSpace Ω] {E:S→Type*} (p:Measure Ω)
    (ini:S) (step:ℕ→Ω→(s:S)→(E s→B)→S) (time:S→ℝ) (D:ℝ→ℝ≥0∞) (cost:S→S→ℝ≥0∞)
    (allowed : ((s:S)→E s→B) → Prop) (v:ℝ≥0∞) :
    (∃ u, allowed u ∧ value p (realise ini step u) time D cost=v) ↔
    (∃ x : (s:S)→FinAct (E s) B, allowed (fun s=>decoder (x s)) ∧ value p (bitsRealise ini step x) time D cost=v) := by
  constructor
  · rintro ⟨u,hu,hv⟩
    have e : (fun s => decoder (recode u s)) = u := funext (fun _ => decodeEncode _)
    exact ⟨recode u,e.symm ▸ hu,(whole p ini step time D cost u).trans hv⟩
  · rintro ⟨x,hx,hv⟩
    let u : (s:S) → E s→B := fun s => decoder (x s)
    have e : recode u=x := funext (fun _ => encodeDecode _)
    exact ⟨u,hx, (whole p ini step time D cost u).symm.trans (e.symm ▸ hv)⟩
theorem expectationDifferent : 0 * Real.exp (-2) ≠ 1*Real.exp (-2) := by
  simpa using (Real.exp_pos (-2)).ne
#print axioms attainable
#print axioms expectationDifferent
end
end Ambulance
