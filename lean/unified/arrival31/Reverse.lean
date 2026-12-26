import Recover
open MeasureTheory Set Classical
open scoped ENNReal Interval
namespace Live491
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

open ArrivalLearning
variable {p : Parameter} (d : Input p) (x : Price p) (f : Flow p) (w : Table p)
def realized (i : Fin p.units) (a t : ℝ) := f i (max a 0) (max t 0)

theorem joint (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units) :
    Measurable (fun z : ℝ × ℝ => realized f i z.1 z.2) := by
  apply measurable_of_Iic
  intro y
  have ma : Measurable (fun z : ℝ × ℝ => max z.1 0) := measurable_fst.max measurable_const
  have mt : Measurable (fun z : ℝ × ℝ => max z.2 0) := measurable_snd.max measurable_const
  have mk : Measurable (wait d x i) := (measurableRate d x f w h i).inv
  have ms := (measurableSet_le ma (measurable_const (a:=y))).inter
    (measurableSet_le mt.ennreal_ofReal ((clockMeasurable mk y).comp ma))
  convert ms using 1
  ext z
  let a := max z.1 0
  let t := max z.2 0
  have ha : 0 ≤ a := le_max_right _ _
  have ht : 0 ≤ t := le_max_right _ _
  have inc := (h.2.2.1 i a t ⟨ht,ha⟩).2
  have inv := inverse d x f w h i a t ha ht
  change f i a t ≤ y ↔ a ≤ y ∧ ENNReal.ofReal t ≤ duration (wait d x i) a y
  rw [← inv]
  have ne : duration (wait d x i) a (f i a t) ≠ ⊤ := by rw [inv];exact ENNReal.ofReal_ne_top
  exact ⟨fun hy => ⟨inc.trans hy,(durationOrder (waitBound d x i) inc (inc.trans hy) ne).mpr hy⟩,
      fun hy => (durationOrder (waitBound d x i) inc hy.1 ne).mp hy.2⟩

theorem semigroup (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units)
    (a t u : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    f i a (t + u) = f i (f i a t) u := by
  have ab := (h.2.2.1 i a t ⟨ht,ha⟩).2
  have bc := (h.2.2.1 i (f i a t) u ⟨hu,ha.trans ab⟩).2
  have ac := (h.2.2.1 i a (t+u) ⟨add_nonneg ht hu, ha⟩).2
  have c := inverse d x f w h i a (t+u) ha (add_nonneg ht hu)
  have r : duration (wait d x i) a (f i (f i a t) u) = ENNReal.ofReal (t+u) := by
    rw [sumDuration ab bc,inverse d x f w h i _ _ ha ht,
      inverse d x f w h i _ _ (ha.trans ab) hu,ENNReal.ofReal_add ht hu]
  apply le_antisymm
  · apply (durationOrder (waitBound d x i) ac (ab.trans bc)
      (by rw [c];exact ENNReal.ofReal_ne_top)).mp
    rw [c,r]
  · apply (durationOrder (waitBound d x i) (ab.trans bc) ac
      (by rw [r];exact ENNReal.ofReal_ne_top)).mp
    rw [c,r]

def realize : Realization p := ⟨atExposure x,realized f⟩
theorem restore (h : (submitted p).feasible d (x,f,w)) :
    (WholeReference.model p).feasible d (realize x f) := by
  intro i
  refine ⟨Measurable.dite (s:=Ici (0:ℝ)) (f:=x i) (g:=fun _ => 0) (h.1 i)
      measurable_const measurableSet_Ici,joint d x f w h i,?_,?_⟩
  · intro a t ha ht
    simpa only [realize,realized,speed,path,max_eq_left ha,max_eq_left ht]
      using equation d x f w h i a ha t
  · intro a t u ha ht hu
    have hb := ha.trans (h.2.2.1 i a t ⟨ht,ha⟩).2
    simpa only [realize,realized,max_eq_left ha,max_eq_left ht,max_eq_left hu,
      max_eq_left hb,max_eq_left (add_nonneg ht hu)] using semigroup d x f w h i a t u ha ht hu

theorem policyBackward (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) :
    ∃ r, (WholeReference.model p).feasible d r ∧
      (WholeReference.model p).observe d r = (submitted p).observe d y := by
  obtain ⟨x,f,w⟩ := y
  refine ⟨_,restore d x f w hy,?_⟩
  funext i v
  exact dif_pos v.property

theorem policyGraph :
    (WholeReference.model p).sense = (submitted p).sense ∧
    (∀ a, (∃ r, (WholeReference.model p).feasible d r ∧ (WholeReference.model p).observe d r = a) ↔
          ∃ y, (submitted p).feasible d y ∧ (submitted p).observe d y = a) := by
  refine ⟨rfl,fun a => ⟨?_,?_⟩⟩
  · rintro ⟨r,hr,rfl⟩;exact policyForward d r hr
  · rintro ⟨y,hy,rfl⟩;exact policyBackward d y hy
#print axioms joint
#print axioms semigroup
#print axioms policyBackward
#print axioms policyGraph
end
end Live491
