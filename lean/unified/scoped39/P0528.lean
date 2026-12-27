/- Compare the actual real-valued expressions before changing either
   cost domain. Product integration is supplied by mathlib on the physical
   rectangle. Isolate, rather than silently drop, finiteCharges. -/
namespace Scope39
open Feeder
set_option maxHeartbeats 6000000
theorem ordinaryCost {p : GParam} (d : GInput p) (ha : (gold p).accepts d)
    (law : Laws d) (x : GPlan p) : (gold p).value d x = (submitted p).value d x := by
  obtain ⟨_,⟨hf,hg⟩,_⟩ := ((inputs d).mp ha).1
  have m := law.hom (d.alight + d.board) _ (law.add _ _ hf hg)
  rw [law.sum _ _ hf hg] at m
  rw [← referenceFormula,← submittedFormula]
  simp only [evaluate,Bool.false_eq_true,if_false,if_true,half,ride,ordinary]
  rw [m]
  ring

theorem valid (p : GParam) :
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d : GInput p, (WholeReference.model p).accepts (realize d) → ∀ x : GPlan p,
      ((WholeReference.model p).feasible (realize d) x ↔
        (submitted p).feasible (realize d) x ∧ finiteCharges (realize d) x) ∧
      (WholeReference.model p).value (realize d) x = (submitted p).value (realize d) x := by
  refine ⟨rfl,?_⟩
  intro d hd x
  exact ⟨(publicScope _ _).trans (and_congr (physicalIff _ _) Iff.rfl),
    ordinaryCost _ hd (productRules d) x⟩
end Scope39
#print axioms Scope39.valid

/- The public real-valued reference requires each charge integral to
   exist. Check domain membership by interpreting the same expression
   tree used for real values: even zero coefficients require a defined
   integral. Inner demand integrals are proved separately on every
   admissible slice, including in the capacity constraints. -/
noncomputable section
namespace Charge39
open Feeder MeasureTheory
variable {p : GParam}

def defined (d : GInput p) : Eval Prop where
  plus := And
  scale := fun _ v => v
  labor := fun _ v _ => v
  line := d.finiteLine d.lengthRoad
  area := d.finiteArea d.lengthRoad d.widthRoad
  demand := fun f => d.finiteLine d.lengthRoad (fun i => d.integral 0 d.widthRoad (f i))

def slices (d : GInput p) (f : ℝ → ℝ → ℝ) :=
  ∀ i ∈ Set.Icc (0:ℝ) d.lengthRoad, ∀ j ∈ Set.Icc (0:ℝ) d.widthRoad,
    IntegrableOn (f i) (Set.Icc j d.widthRoad)

theorem demand (d : GInput p) (f : ℝ → ℝ → ℝ)
    (hf : (realize d).continuousArea d.lengthRoad d.widthRoad f) :
    slices d f ∧ (defined (realize d)).demand f := by
  have h : ContinuousOn (surface f) (box d.lengthRoad d.widthRoad) := hf
  refine ⟨?_,(onBox _ _ f h).integral_prod_left⟩
  intro i hi j hj
  have c : ContinuousOn (fun z : ℝ => (i,z)) (Set.Icc j d.widthRoad) :=
    (continuous_const.prod_mk continuous_id).continuousOn
  have m : Set.MapsTo (fun z : ℝ => (i,z)) (Set.Icc j d.widthRoad)
      (box d.lengthRoad d.widthRoad) :=
    fun _ hz => ⟨hi,hj.1.trans hz.1,hz.2⟩
  exact (h.comp c m).integrableOn_compact isCompact_Icc

theorem reference (d : GInput p) (x : GPlan p) :
    evaluate d x (defined d) false ↔ finiteCharges d x := by
  simp only [evaluate,defined,Bool.false_eq_true,if_false,finiteCharges,and_assoc]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l⟩
    exact ⟨a,e,f,g,h,i,j,k,l,b,c⟩
  · rintro ⟨a,e,f,g,h,i,j,k,l,b,c⟩
    exact ⟨a,b,c,e,f,g,h,i,j,k,l⟩

theorem domain (d : GInput p) (ha : (gold p).accepts (realize d)) (x : GPlan p) :
    slices d d.pickup ∧ slices d d.dropoff ∧
    (evaluate (realize d) x (defined (realize d)) false ↔
     evaluate (realize d) x (defined (realize d)) true) := by
  obtain ⟨_,⟨hf,hg⟩,_⟩ := ((inputs _).mp ha).1
  obtain ⟨s,f⟩ := demand d _ hf
  obtain ⟨t,g⟩ := demand d _ hg
  have laws := productRules d
  have load := laws.finite _ (laws.scale (d.alight+d.board) _ (laws.add _ _ hf hg))
  refine ⟨s,t,?_⟩
  simp only [evaluate,Bool.false_eq_true,if_false,if_true,half,ride,defined,and_assoc]
  constructor
  · rintro ⟨a,b,c,e,_,u,v,w,i,j,k⟩
    exact ⟨a,b,c,e,f,g,u,v,w,i,j,k⟩
  · rintro ⟨a,b,c,e,_,_,u,v,w,i,j,k⟩
    exact ⟨a,b,c,e,load,u,v,w,i,j,k⟩

theorem complete (d : GInput p) (ha : (WholeReference.model p).accepts (realize d))
    (x : GPlan p) :
    ((WholeReference.model p).feasible (realize d) x ↔
      (submitted p).feasible (realize d) x ∧
        evaluate (realize d) x (defined (realize d)) true) ∧
    (WholeReference.model p).value (realize d) x = (submitted p).value (realize d) x := by
  have v := (Scope39.valid p).2 d ha x
  have eq := (reference (realize d) x).symm.trans (domain d ha x).2.2
  exact ⟨v.1.trans (and_congr Iff.rfl eq),v.2⟩
end Charge39
end
#print axioms Charge39.demand
#print axioms Charge39.reference
#print axioms Charge39.domain
#print axioms Charge39.complete
