import PlanGraph
import Submission
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace FeederArea
open WholeReference PlanGraph Classical MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
variable {p : Parameter} {d : Input p}
def rectangle (d : Input p) : Set (ℝ × ℝ) :=
  Set.Icc (0:ℝ) d.lengthRoad ×ˢ Set.Icc (0:ℝ) d.widthRoad
def area (d : Input p) : Measure (ℝ × ℝ) :=
  Measure.restrict volume (rectangle d)
structure Law (d : Input p) : Prop where
  continuous : ∀ f, d.continuousArea d.lengthRoad d.widthRoad f →
    Integrable (Function.uncurry f) (area d)
  finite : ∀ f, d.finiteArea d.lengthRoad d.widthRoad f ↔
    Integrable (Function.uncurry f) (area d)
  integral : ∀ f, d.areaIntegral d.lengthRoad d.widthRoad f =
    ∫ z, Function.uncurry f z ∂area d
theorem pickup (ok : (model p).accepts d) (h : Law d) :
    d.finiteArea d.lengthRoad d.widthRoad d.pickup :=
  (h.finite _).mpr (h.continuous _ ok.2.1.1)
theorem dropoff (ok : (model p).accepts d) (h : Law d) :
    d.finiteArea d.lengthRoad d.widthRoad d.dropoff :=
  (h.finite _).mpr (h.continuous _ ok.2.1.2)
def boarding (d : Input p) := fun x y => (d.alight + d.board)*(d.pickup x y+d.dropoff x y)
theorem bounded (ok : (model p).accepts d) (h : Law d) :
    d.finiteArea d.lengthRoad d.widthRoad (boarding d) :=
  (h.finite _).mpr (((h.continuous _ ok.2.1.1).add (h.continuous _ ok.2.1.2)).const_mul _)
theorem combined (ok : (model p).accepts d) (h : Law d) :
    d.areaIntegral d.lengthRoad d.widthRoad (boarding d) = (d.board + d.alight) *
      (d.areaIntegral d.lengthRoad d.widthRoad d.pickup + d.areaIntegral d.lengthRoad d.widthRoad d.dropoff) := by
  rw [h.integral,h.integral,h.integral,add_comm d.board]
  let f := Function.uncurry d.pickup
  let g := Function.uncurry d.dropoff
  change (∫ z, (d.alight + d.board) * (f z + g z) ∂area d) = _
  rw [← integral_add (h.continuous _ ok.2.1.1) (h.continuous _ ok.2.1.2)]
  exact integral_smul (d.alight + d.board) (fun z => f z + g z)
theorem constraints (ok : (model p).accepts d) (h : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [model,submitted]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  constructor
  · rintro ⟨⟨s,a,b,t⟩,pos,cap,hd,stop,loss,_,walk,up,dn,ride,delay,people,dist,move⟩
    exact ⟨fun i hi => (pos i hi).1,
      fun i hi => (pos i hi).2.1,
      fun i hi => (pos i hi).2.2.1,
      fun i j hij => (pos i ⟨hij.1,hij.2.1⟩).2.2.2 j hij.2.2,
      s,a,b,t,fun i hi => (cap i hi).1,fun i hi => (cap i hi).2,
      fun i hi => ⟨(hd i hi).1,(hd i hi).2.1⟩,fun i hi => (hd i hi).2.2,
      stop,dist,loss,delay,move,pickup ok h,dropoff ok h,walk,up,dn,ride,people⟩
  · rintro ⟨ps,pa,pb,pt,s,a,b,t,ca,cb,ha,hb,stop,dist,loss,delay,move,_,_,walk,up,dn,ride,people⟩
    have passengers := bounded ok h
    simp only [boarding,mul_assoc,mul_left_comm,mul_comm] at passengers
    exact ⟨⟨s,a,b,t⟩,fun i hi => ⟨ps i hi,pa i hi,pb i hi,fun j hj => pt i j ⟨hi.1,hi.2,hj⟩⟩,
      fun i hi => ⟨ca i hi,cb i hi⟩,fun i hi => ⟨(ha i hi).1,(ha i hi).2,hb i hi⟩,
      stop,loss,passengers,walk,up,dn,ride,delay,people,dist,move⟩
theorem objective (ok : (model p).accepts d) (h : Law d) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  have e := combined ok h
  unfold boarding at e
  dsimp only [model,submitted]
  rw [e]
  simp only [mul_assoc,mul_left_comm,mul_comm,add_assoc]
theorem full (d : Input p) (ok : (model p).accepts d) (h : Law d) (y : Plan p) (v : Value p) :
    Reachable (model p) d y v ↔ Reachable (submitted p) d y v := by
  constructor
  · rintro ⟨x,hx,hy,hv⟩
    exact ⟨x,(constraints ok h x).mp hx,hy,(objective ok h x).symm.trans hv⟩
  · rintro ⟨x,hx,hy,hv⟩
    exact ⟨x,(constraints ok h x).mpr hx,hy,(objective ok h x).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ()
  let d : Input q := ⟨1,1,1,1,1,1,1,1,0,0,0,0,0,1,0,0,1,fun _ _ => 0,fun _ _ => 0,
    fun _ _ _ => True,fun _ _ _ => 0,fun _ _ _ => 1,fun _ _ => True,fun _ _ _ => True⟩
  let x : Plan q := ⟨fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1⟩
  refine PlanGraph.refOnly (a := model q) (b := submitted q) d x ?_ ?_ ?_ (h q)
  · dsimp only [model,d,q]
    norm_num
  · dsimp only [model,d,q,x]
    norm_num
  · rintro ⟨z,_,hp,hv⟩
    change z = x at hp
    subst z
    dsimp only [submitted,model,d,q,x] at hv
    norm_num at hv
end
end FeederArea
#print axioms FeederArea.pickup
#print axioms FeederArea.dropoff
#print axioms FeederArea.bounded
#print axioms FeederArea.combined
#print axioms FeederArea.constraints
#print axioms FeederArea.objective
#print axioms FeederArea.full
#print axioms FeederArea.separation
