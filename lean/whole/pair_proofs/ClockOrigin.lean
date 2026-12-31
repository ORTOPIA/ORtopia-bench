import PlanGraph
import Submission
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace ClockOrigin
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Parameter} {d : Input p}
structure Law (d : Input p) : Prop where
  start : ∀ f, d.integral 0 f = 0
  clocks : d.almostSure (fun w => ∀ i, d.clockA w i 0 = 0 ∧
              d.clockS w i 0 = 0 ∧ d.clockH w i 0 = 0)
  inter : ∀ {A B : p.World → Prop}, d.almostSure A → d.almostSure B →
    d.almostSure (fun w => A w ∧ B w)
  mono : ∀ {A B : p.World → Prop}, d.almostSure A → (∀ w, A w → B w) → d.almostSure B
def total (d : Input p) (x : Plan p) (w : p.World) (i : Fin p.nClassIdx) (t : ℝ) :=
  d.clockA w i (d.integral t (d.intensity w i)) -
  d.clockS w i (d.integral t (fun u => ∑ j, if d.classOf j = i then d.mu j * x.allocation w u j else 0)) -
  d.clockH w i (d.integral t (fun u => d.gamma i * d.queueOf x.allocation w i u))
theorem zeroCount (v : Law d) (x : Plan p) (w : p.World) (i : Fin p.nClassIdx)
    (h : d.clockA w i 0 = 0 ∧ d.clockS w i 0 = 0 ∧ d.clockH w i 0 = 0) :
    total d x w i 0 = 0 := by
  simp [total,v.start,h.1,h.2.1,h.2.2]
theorem noActivity (f : Fin p.nActivity → ℝ) (hn : ∀ j, 0 ≤ f j) (q : Fin p.nClassIdx → ℝ)
    (balance : ∀ i, q i = 0 - ∑ j, if d.classOf j = i then f j else 0)
    (nonneg : ∀ i, 0 ≤ q i) : (∀ j, f j = 0) ∧ (∀ i, q i = 0) := by
  have upper (i : Fin p.nClassIdx) : (∑ j, if d.classOf j = i then f j else 0) ≤ 0 := by
    linarith [balance i,nonneg i]
  have all (k : Fin p.nActivity) : f k = 0 := by
    apply le_antisymm _ (hn k)
    refine le_trans ?_ (upper (d.classOf k))
    have b := Finset.single_le_sum (f := fun j => if d.classOf j = d.classOf k then f j else 0)
      (fun j _ => by dsimp only; split; exact hn j; exact le_rfl) (Finset.mem_univ k)
    simpa only [if_pos rfl] using b
  exact ⟨all,fun i => by simp [balance i,all]⟩
theorem constraints (ok : (model p).accepts d) (v : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨staff,paths,hist,rules⟩
    refine ⟨v.mono (v.inter (v.inter paths rules) v.clocks) ?_,staff,hist⟩
    rintro w ⟨⟨regular,valid⟩,clock⟩
    have at0 := valid 0 ⟨le_rfl,ok.1.1⟩
    have z := zeroCount v x w
    have h0 := noActivity (d := d) (x.allocation w 0) at0.1 (fun i => d.queueOf x.allocation w i 0)
      (fun i => ((at0.2.2 i).2.1).trans (congrArg (fun a => a - ∑ j,
          if d.classOf j = i then x.allocation w 0 j else 0) (z i (clock i))))
      (fun i => (at0.2.2 i).2.2)
    refine ⟨regular,?_,h0.1,fun i => ⟨z i (clock i),h0.2 i⟩⟩
    intro t ht
    have ht' := valid t ht
    exact ⟨ht'.1,ht'.2.1,fun i => ⟨(ht'.2.2 i).1,(ht'.2.2 i).2.2,(ht'.2.2 i).2.1⟩⟩
  · rintro ⟨h,staff,hist⟩
    refine ⟨staff,v.mono h (fun _ a => a.1),hist,v.mono h ?_⟩
    intro w hw t ht
    have ht' := hw.2.1 t ht
    exact ⟨ht'.1,ht'.2.1,fun i => ⟨(ht'.2.2 i).1,(ht'.2.2 i).2.2,(ht'.2.2 i).2.1⟩⟩
theorem objective (d : Input p) (x : Plan p) : (model p).value d x = (submitted p).value d x := rfl
theorem full (d : Input p) (ok : (model p).accepts d) (v : Law d) (y : Plan p) (cost : Value p) :
    Reachable (model p) d y cost ↔ Reachable (submitted p) d y cost := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints ok v x).mp h,hy,hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints ok v x).mpr h,hy,hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨Unit,1,1,1⟩
  let data : Input q := ⟨1,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,
    fun _ => 1,fun _ => 1,fun _ _ _ => 0,fun _ _ _ => 1,fun _ _ _ => 0,fun _ _ _ => 0,
    fun _ _ => 0,fun f => f (),fun f => f (),fun _ _ => True,fun _ _ => True,
    fun _ _ => True,fun _ => True,fun _ _ _ _ => True,fun _ _ _ _ => 1,
    fun _ _ _ _ _ _ => True⟩
  let x : Plan q := ⟨fun _ => 0,fun _ _ _ => 0⟩
  refine PlanGraph.refOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,q,data]
  · dsimp only [model,data,x,q]
    norm_num
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    have bad := (hz.1.2.2.2 0).2
    exact one_ne_zero bad
end
end ClockOrigin
#print axioms ClockOrigin.zeroCount
#print axioms ClockOrigin.noActivity
#print axioms ClockOrigin.constraints
#print axioms ClockOrigin.objective
#print axioms ClockOrigin.full
#print axioms ClockOrigin.separation
