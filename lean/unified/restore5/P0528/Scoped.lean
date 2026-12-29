import Submission
import PlanGraph
import Mathlib.Tactic.Ring
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
def normalized (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => (GPlan p)
  accepts := fun _ => True
  feasible := fun d x => ((((WholeReference.Input.finiteLine d) (WholeReference.Input.lengthRoad d) (WholeReference.Plan.spacing x)) ∧ ((WholeReference.Input.finiteLine d) (WholeReference.Input.lengthRoad d) (WholeReference.Plan.headP x)) ∧ ((WholeReference.Input.finiteLine d) (WholeReference.Input.lengthRoad d) (WholeReference.Plan.headD x)) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (WholeReference.Plan.stopGap x)) ∧ (∀ v197 : (ℝ), ((((0) ≤ v197) ∧ (v197 ≤ (WholeReference.Input.lengthRoad d))) → ((((WholeReference.Plan.spacing x) v197) > (0)) ∧ (((WholeReference.Plan.headP x) v197) > (0)) ∧ (((WholeReference.Plan.headD x) v197) > (0)) ∧ (∀ v227 : (ℝ), ((((0) ≤ v227) ∧ (v227 ≤ (WholeReference.Input.widthRoad d))) → (((WholeReference.Plan.stopGap x) v197 v227) > (0)))))))) ∧ (∀ v245 : (ℝ), ((((0) ≤ v245) ∧ (v245 ≤ (WholeReference.Input.lengthRoad d))) → (((((WholeReference.Input.integral d) (0) (WholeReference.Input.widthRoad d) (fun v265 : (ℝ) => ((WholeReference.Input.pickup d) v245 v265))) * ((WholeReference.Plan.spacing x) v245)) * ((WholeReference.Plan.headP x) v245)) ≤ (WholeReference.Input.capacity d)))) ∧ (∀ v282 : (ℝ), ((((0) ≤ v282) ∧ (v282 ≤ (WholeReference.Input.lengthRoad d))) → (((((WholeReference.Input.integral d) (0) (WholeReference.Input.widthRoad d) (fun v302 : (ℝ) => ((WholeReference.Input.dropoff d) v282 v302))) * ((WholeReference.Plan.spacing x) v282)) * ((WholeReference.Plan.headD x) v282)) ≤ (WholeReference.Input.capacity d)))) ∧ (∀ v319 : (ℝ), ((((0) ≤ v319) ∧ (v319 ≤ (WholeReference.Input.lengthRoad d))) → (((WholeReference.Input.minHead d) ≤ ((WholeReference.Plan.headP x) v319)) ∧ (((WholeReference.Plan.headP x) v319) ≤ (WholeReference.Input.maxHead d))))) ∧ (∀ v345 : (ℝ), ((((0) ≤ v345) ∧ (v345 ≤ (WholeReference.Input.lengthRoad d))) → (((max (WholeReference.Input.minHead d) (WholeReference.Input.trunk d)) ≤ ((WholeReference.Plan.headD x) v345)) ∧ (((WholeReference.Plan.headD x) v345) ≤ (WholeReference.Input.maxHead d))))) ∧ ((((WholeReference.Input.stopRate d) ≠ (0)) ∨ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v387 : (ℝ) => (fun v389 : (ℝ) => ((1) / (((WholeReference.Plan.spacing x) v387) * ((WholeReference.Plan.stopGap x) v387 v389))))))) ∧ (((WholeReference.Input.distanceRate d) ≠ (0)) ∨ ((WholeReference.Input.finiteLine d) (WholeReference.Input.lengthRoad d) (fun v413 : (ℝ) => ((((WholeReference.Input.widthRoad d) + v413) / ((WholeReference.Plan.spacing x) v413)) * (((1) / ((WholeReference.Plan.headP x) v413)) + ((1) / ((WholeReference.Plan.headD x) v413))))))) ∧ (((WholeReference.Input.fleetRate d) ≠ (0)) ∨ (((WholeReference.Input.finiteLine d) (WholeReference.Input.lengthRoad d) (fun v449 : (ℝ) => ((((WholeReference.Input.widthRoad d) + v449) / (((WholeReference.Plan.spacing x) v449) * (WholeReference.Input.busSpeed d))) * (((1) / ((WholeReference.Plan.headP x) v449)) + ((1) / ((WholeReference.Plan.headD x) v449)))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v484 : (ℝ) => (fun v486 : (ℝ) => (((WholeReference.Input.fixedLoss d) / (((WholeReference.Plan.spacing x) v484) * ((WholeReference.Plan.stopGap x) v484 v486))) * (((1) / ((WholeReference.Plan.headP x) v484)) + ((1) / ((WholeReference.Plan.headD x) v484))))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v522 : (ℝ) => (fun v524 : (ℝ) => (((WholeReference.Input.alight d) + (WholeReference.Input.board d)) * (((WholeReference.Input.pickup d) v522 v524) + ((WholeReference.Input.dropoff d) v522 v524)))))))) ∧ (((WholeReference.Input.fixedLoss d) ≠ (0)) ∨ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v555 : (ℝ) => (fun v557 : (ℝ) => ((((WholeReference.Input.integral d) v557 (WholeReference.Input.widthRoad d) (fun v567 : (ℝ) => ((WholeReference.Input.pickup d) v555 v567))) + ((WholeReference.Input.integral d) v557 (WholeReference.Input.widthRoad d) (fun v580 : (ℝ) => ((WholeReference.Input.dropoff d) v555 v580)))) / ((WholeReference.Plan.stopGap x) v555 v557))))))))
  observe := fun d x => x
  value := fun d x => (if (((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v602 : (ℝ) => (fun v604 : (ℝ) => ((1) / (((WholeReference.Plan.spacing x) v602) * ((WholeReference.Plan.stopGap x) v602 v604)))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v625 : (ℝ) => (fun v627 : (ℝ) => (((WholeReference.Input.fixedLoss d) / (((WholeReference.Plan.spacing x) v625) * ((WholeReference.Plan.stopGap x) v625 v627))) * (((1) / ((WholeReference.Plan.headP x) v625)) + ((1) / ((WholeReference.Plan.headD x) v625))))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v663 : (ℝ) => (fun v665 : (ℝ) => (((WholeReference.Input.alight d) + (WholeReference.Input.board d)) * (((WholeReference.Input.pickup d) v663 v665) + ((WholeReference.Input.dropoff d) v663 v665)))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v691 : (ℝ) => (fun v693 : (ℝ) => (((((WholeReference.Plan.spacing x) v691) + ((WholeReference.Plan.stopGap x) v691 v693)) / ((4) * (WholeReference.Input.walkSpeed d))) * (((WholeReference.Input.pickup d) v691 v693) + ((WholeReference.Input.dropoff d) v691 v693)))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v729 : (ℝ) => (fun v731 : (ℝ) => (((((((WholeReference.Plan.headP x) v729) / (2)) + (((((WholeReference.Input.alight d) / (2)) * ((WholeReference.Plan.spacing x) v729)) * ((WholeReference.Plan.headP x) v729)) * ((WholeReference.Input.integral d) (0) (WholeReference.Input.widthRoad d) (fun v764 : (ℝ) => ((WholeReference.Input.pickup d) v729 v764))))) + (WholeReference.Input.toTrunk d)) + ((WholeReference.Input.trunk d) / (2))) * ((WholeReference.Input.pickup d) v729 v731))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v789 : (ℝ) => (fun v791 : (ℝ) => ((((WholeReference.Input.toFeeder d) + (((WholeReference.Plan.headD x) v789) / (2))) + (((((WholeReference.Input.board d) / (2)) * ((WholeReference.Plan.spacing x) v789)) * (WholeReference.Input.trunk d)) * ((WholeReference.Input.integral d) (0) (WholeReference.Input.widthRoad d) (fun v823 : (ℝ) => ((WholeReference.Input.dropoff d) v789 v823))))) * ((WholeReference.Input.dropoff d) v789 v791))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v842 : (ℝ) => (fun v844 : (ℝ) => (((v842 + v844) / (WholeReference.Input.busSpeed d)) * (((WholeReference.Input.pickup d) v842 v844) + ((WholeReference.Input.dropoff d) v842 v844)))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v871 : (ℝ) => (fun v873 : (ℝ) => ((((WholeReference.Input.integral d) v873 (WholeReference.Input.widthRoad d) (fun v883 : (ℝ) => ((WholeReference.Input.pickup d) v871 v883))) + ((WholeReference.Input.integral d) v873 (WholeReference.Input.widthRoad d) (fun v896 : (ℝ) => ((WholeReference.Input.dropoff d) v871 v896)))) / ((WholeReference.Plan.stopGap x) v871 v873))))) ∧ ((WholeReference.Input.finiteArea d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v915 : (ℝ) => (fun v917 : (ℝ) => ((((((WholeReference.Input.board d) * ((WholeReference.Plan.spacing x) v915)) * ((WholeReference.Plan.headP x) v915)) * ((WholeReference.Input.pickup d) v915 v917)) * ((WholeReference.Input.integral d) v917 (WholeReference.Input.widthRoad d) (fun v945 : (ℝ) => ((WholeReference.Input.pickup d) v915 v945)))) + (((((WholeReference.Input.alight d) * ((WholeReference.Plan.spacing x) v915)) * ((WholeReference.Plan.headD x) v915)) * ((WholeReference.Input.dropoff d) v915 v917)) * ((WholeReference.Input.integral d) v917 (WholeReference.Input.widthRoad d) (fun v977 : (ℝ) => ((WholeReference.Input.dropoff d) v915 v977)))))))) ∧ ((WholeReference.Input.finiteLine d) (WholeReference.Input.lengthRoad d) (fun v989 : (ℝ) => ((((WholeReference.Input.widthRoad d) + v989) / ((WholeReference.Plan.spacing x) v989)) * (((1) / ((WholeReference.Plan.headP x) v989)) + ((1) / ((WholeReference.Plan.headD x) v989)))))) ∧ ((WholeReference.Input.finiteLine d) (WholeReference.Input.lengthRoad d) (fun v1019 : (ℝ) => ((((WholeReference.Input.widthRoad d) + v1019) / (((WholeReference.Plan.spacing x) v1019) * (WholeReference.Input.busSpeed d))) * (((1) / ((WholeReference.Plan.headP x) v1019)) + ((1) / ((WholeReference.Plan.headD x) v1019))))))) then (ENNReal.ofReal (((((((((((WholeReference.Input.stopRate d) / (WholeReference.Input.timeValue d)) * ((WholeReference.Input.areaIntegral d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v1069 : (ℝ) => (fun v1071 : (ℝ) => ((1) / (((WholeReference.Plan.spacing x) v1069) * ((WholeReference.Plan.stopGap x) v1069 v1071))))))) + (((WholeReference.Input.distanceRate d) / (WholeReference.Input.timeValue d)) * ((WholeReference.Input.integral d) (0) (WholeReference.Input.lengthRoad d) (fun v1097 : (ℝ) => ((((WholeReference.Input.widthRoad d) + v1097) / ((WholeReference.Plan.spacing x) v1097)) * (((1) / ((WholeReference.Plan.headP x) v1097)) + ((1) / ((WholeReference.Plan.headD x) v1097)))))))) + (((WholeReference.Input.fleetRate d) / (WholeReference.Input.timeValue d)) * ((((WholeReference.Input.integral d) (0) (WholeReference.Input.lengthRoad d) (fun v1136 : (ℝ) => ((((WholeReference.Input.widthRoad d) + v1136) / (((WholeReference.Plan.spacing x) v1136) * (WholeReference.Input.busSpeed d))) * (((1) / ((WholeReference.Plan.headP x) v1136)) + ((1) / ((WholeReference.Plan.headD x) v1136)))))) + ((WholeReference.Input.areaIntegral d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v1171 : (ℝ) => (fun v1173 : (ℝ) => (((WholeReference.Input.fixedLoss d) / (((WholeReference.Plan.spacing x) v1171) * ((WholeReference.Plan.stopGap x) v1171 v1173))) * (((1) / ((WholeReference.Plan.headP x) v1171)) + ((1) / ((WholeReference.Plan.headD x) v1171)))))))) + ((WholeReference.Input.areaIntegral d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v1209 : (ℝ) => (fun v1211 : (ℝ) => (((WholeReference.Input.alight d) + (WholeReference.Input.board d)) * (((WholeReference.Input.pickup d) v1209 v1211) + ((WholeReference.Input.dropoff d) v1209 v1211))))))))) + ((WholeReference.Input.areaIntegral d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v1237 : (ℝ) => (fun v1239 : (ℝ) => (((((WholeReference.Plan.spacing x) v1237) + ((WholeReference.Plan.stopGap x) v1237 v1239)) / ((4) * (WholeReference.Input.walkSpeed d))) * (((WholeReference.Input.pickup d) v1237 v1239) + ((WholeReference.Input.dropoff d) v1237 v1239))))))) + ((WholeReference.Input.areaIntegral d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v1275 : (ℝ) => (fun v1277 : (ℝ) => (((((((WholeReference.Plan.headP x) v1275) / (2)) + (((((WholeReference.Input.alight d) / (2)) * ((WholeReference.Plan.spacing x) v1275)) * ((WholeReference.Plan.headP x) v1275)) * ((WholeReference.Input.integral d) (0) (WholeReference.Input.widthRoad d) (fun v1310 : (ℝ) => ((WholeReference.Input.pickup d) v1275 v1310))))) + (WholeReference.Input.toTrunk d)) + ((WholeReference.Input.trunk d) / (2))) * ((WholeReference.Input.pickup d) v1275 v1277)))))) + ((WholeReference.Input.areaIntegral d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v1335 : (ℝ) => (fun v1337 : (ℝ) => ((((WholeReference.Input.toFeeder d) + (((WholeReference.Plan.headD x) v1335) / (2))) + (((((WholeReference.Input.board d) / (2)) * ((WholeReference.Plan.spacing x) v1335)) * (WholeReference.Input.trunk d)) * ((WholeReference.Input.integral d) (0) (WholeReference.Input.widthRoad d) (fun v1369 : (ℝ) => ((WholeReference.Input.dropoff d) v1335 v1369))))) * ((WholeReference.Input.dropoff d) v1335 v1337)))))) + ((WholeReference.Input.areaIntegral d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v1388 : (ℝ) => (fun v1390 : (ℝ) => (((v1388 + v1390) / (WholeReference.Input.busSpeed d)) * (((WholeReference.Input.pickup d) v1388 v1390) + ((WholeReference.Input.dropoff d) v1388 v1390))))))) + ((WholeReference.Input.fixedLoss d) * ((WholeReference.Input.areaIntegral d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v1420 : (ℝ) => (fun v1422 : (ℝ) => ((((WholeReference.Input.integral d) v1422 (WholeReference.Input.widthRoad d) (fun v1432 : (ℝ) => ((WholeReference.Input.pickup d) v1420 v1432))) + ((WholeReference.Input.integral d) v1422 (WholeReference.Input.widthRoad d) (fun v1445 : (ℝ) => ((WholeReference.Input.dropoff d) v1420 v1445)))) / ((WholeReference.Plan.stopGap x) v1420 v1422))))))) + ((WholeReference.Input.areaIntegral d) (WholeReference.Input.lengthRoad d) (WholeReference.Input.widthRoad d) (fun v1464 : (ℝ) => (fun v1466 : (ℝ) => ((((((WholeReference.Input.board d) * ((WholeReference.Plan.spacing x) v1464)) * ((WholeReference.Plan.headP x) v1464)) * ((WholeReference.Input.pickup d) v1464 v1466)) * ((WholeReference.Input.integral d) v1466 (WholeReference.Input.widthRoad d) (fun v1494 : (ℝ) => ((WholeReference.Input.pickup d) v1464 v1494)))) + (((((WholeReference.Input.alight d) * ((WholeReference.Plan.spacing x) v1464)) * ((WholeReference.Plan.headD x) v1464)) * ((WholeReference.Input.dropoff d) v1464 v1466)) * ((WholeReference.Input.integral d) v1466 (WholeReference.Input.widthRoad d) (fun v1526 : (ℝ) => ((WholeReference.Input.dropoff d) v1464 v1526)))))))))) else (⊤ : ENNReal))
  sense := ModelJudge.Sense.min
end

open WholeReference
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3600000

/-- For continuous inputs on the same rectangle, require the two integral
    operators to be consistent, finite and linear on nonnegative combinations.
    These are mathematical assumptions on the integration dictionary alone. -/
def continuousMoments {p : Parameter} (d : Input p) : Prop :=
  ∀ f g : ℝ → ℝ → ℝ, ∀ c : ℝ,
    d.continuousArea d.lengthRoad d.widthRoad f →
    d.continuousArea d.lengthRoad d.widthRoad g →
    0 ≤ c →
    d.finiteArea d.lengthRoad d.widthRoad (fun x y => c * (f x y + g x y)) ∧
    d.areaIntegral d.lengthRoad d.widthRoad (fun x y => c * (f x y + g x y)) =
      c * (d.integral 0 d.lengthRoad (fun x => d.integral 0 d.widthRoad (f x)) +
        d.integral 0 d.lengthRoad (fun x => d.integral 0 d.widthRoad (g x)))

private theorem halfFactor (a b c t : ℝ) :
    a * b * c * t / 2 = a / 2 * b * c * t := by ring

theorem compareDesigns {p : Parameter} (d : Input p)
    (consistent : continuousMoments d)
    (pick : d.continuousArea d.lengthRoad d.widthRoad d.pickup)
    (drop : d.continuousArea d.lengthRoad d.widthRoad d.dropoff)
    (loss : 0 ≤ d.alight + d.board) (x : Plan p) :
    ((submitted p).feasible d x ↔ (normalized p).feasible d x) ∧
    (submitted p).observe d x = (normalized p).observe d x ∧
    (submitted p).value d x = (normalized p).value d x := by
  obtain ⟨fin, lin⟩ := consistent _ _ _ pick drop loss
  unfold submitted normalized
  simp only [GParam, GInput, GPlan, GValue, halfFactor, fin, lin,
     and_true, true_and, add_assoc, iff_self, eq_self_iff_true]
#print axioms compareDesigns
end

open WholeReference
set_option maxHeartbeats 1500000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

private theorem splitEval {p : Parameter} (d : Input p) (x : Plan p) (v : Value p) :
    evaluateCost d x = some v ↔
      definedProducts d x ∧ (normalized p).value d x = v := by
  have val : (normalized p).value d x =
      if allFinite d x then ENNReal.ofReal (finiteCost d x) else ⊤ := by
    unfold normalized
    simp only [GInput,GPlan,GParam,GValue,allFinite,finiteCost]
  rw [val]
  by_cases hf : allFinite d x
  · obtain ⟨hs, hv2, hv3, _, _, _, _, ht, _, hd, hv1⟩ := id hf
    have h : definedProducts d x :=
      ⟨.inr hs, .inr hd, .inr ⟨hv1, hv2, hv3⟩, .inr ht⟩
    simp [evaluateCost, classify,hf,h]
  · by_cases h : definedProducts d x <;> simp [evaluateCost, classify,hf,h]

theorem wholeModel :
    ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (normalized p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers (a:=model p) (b:=normalized p) rfl
  · rintro d _ ⟨x,v⟩ ⟨dom,pos,cap,hw,cost⟩
    have h := (splitEval d x v).mp cost
    refine ⟨x, ⟨⟨dom.1,dom.2.1,dom.2.2.1,dom.2.2.2,pos⟩, ?_, ?_, ?_, ?_, h.1⟩, rfl, h.2⟩
    · exact fun t ht => (cap t ht).1
    · exact fun t ht => (cap t ht).2
    · exact fun t ht => ⟨(hw t ht).1,(hw t ht).2.1⟩
    · exact fun t ht => (hw t ht).2.2
  · rintro d _ x ⟨⟨dom,db,dc,dd,pos⟩,cp,cd,hp,hd,cost⟩
    let v : Value p := (normalized p).value d x
    refine ⟨(x,v), ⟨⟨dom,db,dc,dd⟩,pos,?_,?_,(splitEval d x v).mpr ⟨cost,rfl⟩⟩,rfl,rfl⟩
    · exact fun t ht => ⟨cp t ht,cd t ht⟩
    · exact fun t ht => ⟨(hp t ht).1,(hp t ht).2,hd t ht⟩
end

open WholeReference
set_option maxHeartbeats 2800000

/-- The directed equivalence statement for the literal transcription needs
    compatibility of the integral operators; the unrestricted graph is different. -/
theorem scopedComparison {p : Parameter} (d : Input p)
    (hd : (model p).accepts d) (hc : continuousMoments d)
    (x : Plan p) (v : Value p) :
    PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (submitted p) d x v := by
  have ha : 0 ≤ d.alight := hd.1.2.2.2.2.2.2.2.2.1
  have hb : 0 ≤ d.board := hd.1.2.2.2.2.2.2.2.2.2.1
  have localEq := compareDesigns d hc hd.2.1.1 hd.2.1.2 (add_nonneg ha hb)
  refine ((wholeModel p).2 d hd x v).trans ?_
  constructor
  · rintro ⟨y, hy, obs, val⟩
    obtain ⟨ok, ho, hv⟩ := localEq y
    exact ⟨y, ok.mpr hy, ho.trans obs, hv.trans val⟩
  · rintro ⟨y, hy, obs, val⟩
    obtain ⟨ok, ho, hv⟩ := localEq y
    exact ⟨y, ok.mp hy, ho.symm.trans obs, hv.symm.trans val⟩
#print axioms scopedComparison
