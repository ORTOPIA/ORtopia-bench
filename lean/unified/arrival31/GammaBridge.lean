import Gamma31
import Reverse
import PlanGraph
namespace Live491.Gamma
open ArrivalLearning MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
variable {p : Parameter} (d : Input p)
abbrev Future := ℝ → ArrivalLearning.State → ℝ≥0∞

-- A precise first-accepted-arrival identity for the original process.
-- Keeping the elapsed time at zero restarts discounting after each sale.
def gain (r : Realization p) (sign : ℝ) (future : Future) (i : Fin p.units)
    (b h t : ℝ) : ℝ≥0∞ :=
  if t ≥ 0 then
    let u := r.exposure i b t
    let price := r.price i u
    ENNReal.ofReal ((h * Real.exp (-(u-b)*h)) *
      (Real.exp (-d.discount*t) * Real.exp (-d.willingnessRate * max price 0))) *
      (ENNReal.ofReal (sign * price) + future h ⟨i.val+1,0,u,0⟩)
  else 0

structure FirstSale (r : Realization p) (sign : ℝ) (future : Future) : Prop where
  initial : expectedPart d r sign = ∫⁻ h, prior d h * future h ⟨0,0,0,0⟩
  meas : ∀ n : ℕ, Measurable (fun z : ℝ × ℝ => future z.1 ⟨n,0,z.2,0⟩)
  last : ∀ h b : ℝ, 0 < h → 0 ≤ b → future h ⟨p.units,0,b,0⟩ = 0
  step : ∀ i : Fin p.units, ∀ b h : ℝ, 0 ≤ b → 0 < h →
    future h ⟨i.val,0,b,0⟩ = ∫⁻ t, gain d r sign future i b h t

def aggregate (future : Future) (n : ℕ) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ h, posterior d n b h * future h ⟨n,0,b,0⟩

theorem posteriorM (n : ℕ) (b : ℝ) : Measurable (posterior d n b) := by
  have k (a r : ℝ) : Measurable (gammaKernel a r) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((measurable_id.pow_const (a-1)).mul (measurable_const.mul measurable_id).exp)
      measurable_const
  exact ((k _ _).div measurable_const).ennreal_ofReal

theorem gainM (r : Realization p) (hr : admissible d r) (sign : ℝ) (future : Future)
    (law : FirstSale d r sign future) (i : Fin p.units) (b : ℝ) :
    Measurable (Function.uncurry (fun h t => posterior d i.val b h * gain d r sign future i b h t)) := by
  have l : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
  have t : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
  have u : Measurable (fun z : ℝ × ℝ => r.exposure i b z.2) :=
    (hr i).2.1.comp ((measurable_const (a:=b)).prod_mk t)
  have q := (hr i).1.comp u
  have w := (law.meas (i.val+1)).comp (l.prod_mk u)
  have k := l.mul (((u.sub (measurable_const (a:=b))).neg.mul l).exp)
  have c := ((measurable_const (a:=-d.discount)).mul t).exp
  have f := ((measurable_const (a:=-d.willingnessRate)).mul (q.max (measurable_const (a:=(0:ℝ))))).exp
  have v := ((measurable_const (a:=sign)).mul q).ennreal_ofReal.add w
  exact ((posteriorM d i.val b).comp l).mul
    (Measurable.ite (measurableSet_le measurable_const t)
      ((k.mul (c.mul f)).ennreal_ofReal.mul v) measurable_const)

theorem support (n : ℕ) (b h : ℝ) (hh : ¬0 < h) : posterior d n b h = 0 := by
  simp [posterior,gammaKernel,hh]

theorem swap (r : Realization p) (hr : admissible d r) (sign : ℝ) (future : Future)
    (law : FirstSale d r sign future) (i : Fin p.units) (b : ℝ) (hb : 0 ≤ b) :
    aggregate d future i.val b =
      ∫⁻ t, ∫⁻ h, posterior d i.val b h * gain d r sign future i b h t := by
  rw [← lintegral_lintegral_swap (gainM d r hr sign future law i b).aemeasurable]
  apply lintegral_congr
  intro h
  by_cases hh : 0 < h
  · rw [law.step i b h hb hh,lintegral_const_mul' _ _ (by exact ENNReal.ofReal_ne_top)]
  · simp [support d i.val b h hh]

theorem reward (future : Future) (n : ℕ) (u a : ℝ) (hu : 0 ≤ u) :
    (∫⁻ h : ℝ, posterior d n u h *
      (ENNReal.ofReal a + future h ⟨n,0,u,0⟩)) =
       ENNReal.ofReal a + aggregate d future n u := by
  simp only [mul_add]
  rw [lintegral_add_left ((posteriorM d n u).mul (measurable_const (a:=ENNReal.ofReal a))),
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,normalized d n hu,one_mul]
  rfl

theorem transition (r : Realization p) (hr : admissible d r) (sign : ℝ) (future : Future)
    (law : FirstSale d r sign future) (i : Fin p.units) (b : ℝ) (hb : 0 ≤ b) :
    aggregate d future i.val b =
      ∫⁻ t : ℝ, if t ≥ 0 then
        let u := r.exposure i b t
        let price := r.price i u
        ENNReal.ofReal (Real.exp (-d.discount*t) *
          (prediction d i.val b u * Real.exp (-d.willingnessRate * max price 0))) *
          (ENNReal.ofReal (sign * price) + aggregate d future (i.val+1) u)
      else 0 := by
  rw [swap d r hr sign future law i b hb]
  apply lintegral_congr
  intro t
  by_cases ht : t ≥ 0
  · have hu := increasing d r hr i b t hb ht
    simp only [gain,if_pos ht,← mul_assoc (posterior d i.val b _)]
    rw [bayes d i.val hb hu _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (fun h => ENNReal.ofReal (sign * r.price i (r.exposure i b t)) +
        future h ⟨i.val+1,0,r.exposure i b t,0⟩),reward d future _ _ _ (hb.trans hu)]
    congr 2
    ring
  · simp [gain,ht]

-- Match each raw feasible submitted table with the law of its hidden
-- rate. Equality of the exposure flow is required only for reachable times.
def side (s : Bool) : ℝ := if s then 1 else -1

theorem compareRow (r : Realization p) (hr : admissible d r)
    (x : Price p) (f : Flow p) (w : Table p)
    (hy : (submitted p).feasible d (x,f,w))
    (prices : ∀ i a, 0 ≤ a → atExposure x i a = r.price i a)
    (flows : ∀ i b t, 0 ≤ b → 0 ≤ t → f i b t = r.exposure i b t)
    (s : Bool) (future : Future) (law : FirstSale d r (side s) future)
    (n : Nat) (i : Fin (p.units+1)) (hi : p.units-i.val = n)
    (b : ℝ) (hb : 0 ≤ b) : aggregate d future i.val b = w i b s := by
  induction n generalizing i b with
  | zero =>
    have eq : i = Fin.last _ := Fin.ext (by rw [Fin.val_last];omega)
    rw [eq,show w (Fin.last _) b s = 0 from hy.2.2.2.2 b s,aggregate,Fin.val_last]
    refine Eq.trans ?_ (lintegral_zero (μ:=(volume : Measure ℝ)))
    apply lintegral_congr
    intro h
    by_cases hh : 0 < h
    · rw [law.last h b hh hb,mul_zero]
    · rw [support d _ b h hh,zero_mul]
  | succ n ih =>
    let j : Fin p.units := ⟨i.val,by omega⟩
    have eq : i = j.castSucc := Fin.ext rfl
    rw [eq,recurrence d x f w hy j b s hb,show j.castSucc.val = j.val from rfl,
      transition d r hr (side s) future law j b hb,bellman]
    apply lintegral_congr
    intro t
    by_cases ht : t ≥ 0
    · have hu := hb.trans (increasing d r hr j b t hb ht)
      have next := ih j.succ (by rw [Fin.val_succ]; dsimp [j];omega) _ hu
      rw [Fin.val_succ] at next
      simp only [if_pos ht,flows j b t hb ht,prices j _ hu,next,prediction]
      cases s <;> simp [side]
    · simp [ht]

theorem part (r : Realization p) (hr : admissible d r)
    (x : Price p) (f : Flow p) (w : Table p)
    (hy : (submitted p).feasible d (x,f,w))
    (prices : ∀ i a, 0 ≤ a → atExposure x i a = r.price i a)
    (flows : ∀ i b t, 0 ≤ b → 0 ≤ t → f i b t = r.exposure i b t)
    (s : Bool) (future : Future) (law : FirstSale d r (side s) future) :
    expectedPart d r (side s) = w 0 0 s := by
  rw [← compareRow d r hr x f w hy prices flows s future law _ 0 rfl 0 le_rfl,law.initial]
  simp only [aggregate,starts,Fin.val_zero]

def Renewal (r : Realization p) := ∀ s : Bool, ∃ future, FirstSale d r (side s) future

theorem value (r : Realization p) (hr : admissible d r)
    (x : Price p) (f : Flow p) (w : Table p)
    (hy : (submitted p).feasible d (x,f,w))
    (prices : ∀ i a, 0 ≤ a → atExposure x i a = r.price i a)
    (flows : ∀ i b t, 0 ≤ b → 0 ≤ t → f i b t = r.exposure i b t)
    (law : Renewal d r) :
    (WholeReference.model p).value d r = (submitted p).value d (x,f,w) := by
  obtain ⟨u,a⟩ := law true
  obtain ⟨v,b⟩ := law false
  have A := part d r hr x f w hy prices flows true u a
  have B := part d r hr x f w hy prices flows false v b
  change (expectedPart d r (side true) : EReal) - (expectedPart d r (side false) : EReal) =
    (w 0 0 true : EReal) - (w 0 0 false : EReal)
  rw [A,B]

theorem towardSubmission (r : (WholeReference.model p).Raw d)
    (hr : (WholeReference.model p).feasible d r) (law : Renewal d r) :
    ∃ y, (submitted p).feasible d y ∧
      (submitted p).observe d y = (WholeReference.model p).observe d r ∧
      (submitted p).value d y = (WholeReference.model p).value d r := by
  have h := extend d r hr
  refine ⟨_,h,rfl,(value d r hr _ _ _ h ?_ (fun _ _ _ _ _ => rfl) law).symm⟩
  intro i a ha
  exact dif_pos ha

theorem towardReference (y : (submitted p).Raw d) (hy : (submitted p).feasible d y)
    (law : Renewal d (realize y.1 y.2.1)) :
    ∃ r, (WholeReference.model p).feasible d r ∧
      (WholeReference.model p).observe d r = (submitted p).observe d y ∧
      (WholeReference.model p).value d r = (submitted p).value d y := by
  obtain ⟨x,f,w⟩ := y
  have h := restore d x f w hy
  refine ⟨_,h,?_,value d _ h x f w hy (fun _ _ _ => rfl) ?_ law⟩
  · funext i a
    exact dif_pos a.property
  · intro i b t hb ht
    simp only [realize,realized,max_eq_left hb,max_eq_left ht]

theorem equivalent (p : Parameter) (laws :
    ∀ (a : Input p) (r : Realization p), admissible a r → Renewal a r) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro a _ r hr
    exact towardSubmission a r hr (laws a r hr)
  · intro a _ y hy
    exact towardReference a y hy (laws a _ (restore a y.1 y.2.1 y.2.2 hy))

#print axioms towardSubmission
#print axioms towardReference
#print axioms equivalent

end
end Live491.Gamma
