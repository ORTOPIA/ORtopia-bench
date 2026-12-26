import Proof
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped BigOperators

namespace Exact482
open WholeReference
variable {p : GParam}

def slide (d : Input p) (x : Decision p) (t : Date p) : ℝ :=
  error d x t + d.gain*d.dt*((∑ u, d.previous u)+(∑ u : Date p, if u ≤ t then error d x u else 0))

def extension (d : Input p) : Option ℝ :=
  let i := d.vehicle
  let f := d.incoming i
  let a := fun j => d.received j (Fin.last p.horizon)
  let den := d.headway * (∑ j ∈ f, ((i.val:ℝ) - j.val))
  let e := error d ⟨fun _ => 0,d.received i⟩ (Fin.last p.horizon)
  if den = 0 then none else
    some (((∑ j ∈ f, (a j 1 - a i 1)) - (f.card:ℝ)*d.gain*e)/den)

def send (d : Input p) (y : State) (u : Plan p) (b : Date p → State)
    (s : Date p → ℝ) (j : Step p) :=
  (b j.succ, u j + ∑ i, d.feedback i * (y i - d.current i),
   (fun t : Step p => b t.succ), (fun t : Step p => s t.succ), (0 : ℝ),
   (extension d).map (fun v => let a := d.received d.vehicle (Fin.last p.horizon); (a 0 + d.dt * a 1, a 1 + d.dt * v)),
   fun t : Step p => if h : t.val+1 < p.horizon then some (u ⟨t.val+1,h⟩)
                     else extension d)

theorem recover (d : Input p) (x : Decision p) (z : (submitted p).Raw d)
    (hx : (model p).feasible d x) (hz : (submitted p).feasible d z)
    (hu : (model p).observe d x = (submitted p).observe d z) :
    z.2.1 = x.state ∧ z.2.2.1 = error d x ∧ z.2.2.2.1 = slide d x := by
  change x.u = z.1 at hu
  have hs : z.2.1 = x.state := by
    funext i
    induction i using Fin.induction with
    | zero => exact hz.1.trans hx.1.symm
    | succ i hi =>
      funext k
      rcases (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) k with rfl|rfl
      · rw [(hz.2.1 i).1, (hx.2.1 i).1, hi]
      · rw [(hz.2.1 i).2, (hx.2.1 i).2.1, hi, hu]
  have he : z.2.2.1 = error d x := by
    funext i
    rw [hz.2.2.1 i,hs]
    rfl
  refine ⟨hs,he,?_⟩
  funext i
  rw [(hz.2.2.2.1 i).1,he]
  rfl

theorem result (p : GParam) :
    PlanGraph.Equivalent (model p) (submitted p) ∧
    ∀ (d : Input p) (x : Decision p) (z : (submitted p).Raw d),
      (model p).feasible d x → (submitted p).feasible d z →
      (model p).observe d x = (submitted p).observe d z →
      ∀ (y : State) (j : Step p),
        send d y x.u x.state (slide d x) j = send d y z.1 z.2.1 z.2.2.2.1 j := by
  refine ⟨R13exact p,?_⟩
  intro d x z hx hz hu y j
  obtain ⟨h,_,s⟩ := recover d x z hx hz hu
  change x.u = z.1 at hu
  rw [h,s,hu]

end Exact482
end
#print axioms Exact482.recover
#check Exact482.recover
#print axioms Exact482.result
#check Exact482.result
