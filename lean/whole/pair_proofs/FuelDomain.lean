import PlanGraph
import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
namespace FuelDomain
open WholeReference PlanGraph Classical MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Parameter} {d : Input p}
def box (d : Input p) (t : ℕ) (b x : ℝ) :=
  ((d.lowerPrice t ≤ b) ∧ (b ≤ d.upperPrice t)) ∧ 0 ≤ x ∧ x ≤ d.capacity
def pad (d : Input p) (x : Plan p) : Plan p :=
  ⟨fun t b a => if t+1 < p.nPort ∧ box d t b a then x.purchase t b a else 0⟩
theorem retain (d : Input p) (x : Plan p) (t : ℕ) (ht : t+1 < p.nPort)
    (b a : ℝ) (hb : box d t b a) : (pad d x).purchase t b a = x.purchase t b a := by
  simp [pad,ht,hb]
theorem measurable (d : Input p) (x : Plan p) (t : ℕ) (ht : t+1 < p.nPort)
    (hx : Measurable (Function.uncurry (x.purchase t))) :
    Measurable (Function.uncurry ((pad d x).purchase t)) := by
  let A := Set.Icc (d.lowerPrice t) (d.upperPrice t) ×ˢ Set.Icc 0 d.capacity
  have hm : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
  have eq : Function.uncurry ((pad d x).purchase t) = A.indicator (Function.uncurry (x.purchase t)) := by
    funext z
    by_cases h : box d t z.1 z.2
    · have hz : z ∈ A := h
      simp [Function.uncurry,pad,ht,h,Set.indicator_of_mem hz]
    · have hz : z ∉ A := h
      simp [Function.uncurry,pad,ht,h,Set.indicator_of_not_mem hz]
  rw [eq]
  exact hx.indicator hm
structure Law (d : Input p) : Prop where
  mono : ∀ {A B : p.World → Prop}, d.almostSureAt d.firstPrice d.initialFuel A →
    (∀ w, A w → B w) → d.almostSureAt d.firstPrice d.initialFuel B
def fuel (d : Input p) (x : Plan p) (w : p.World) :=
  d.iterateFuel d.initialFuel (fun t a => a + x.purchase t (d.price w t) a - d.use w t)
def support (d : Input p) (w : p.World) :=
  d.price w 0 = d.firstPrice ∧ ∀ i : Fin p.nPort,
    (d.lowerPrice i ≤ d.price w i ∧ d.price w i ≤ d.upperPrice i) ∧
    (i.val + 1 < p.nPort → d.minUse i ≤ d.use w i ∧ d.use w i ≤ d.maxUse i)
def admissible (d : Input p) (x : Plan p) :=
  ∀ t : ℕ, t+1 < p.nPort → ∀ b a, box d t b a →
    max 0 (d.maxUse t - a) ≤ x.purchase t b a ∧ x.purchase t b a ≤ d.capacity - a
theorem bounds (ok : (model p).accepts d) {x : Plan p} (hx : admissible d x) {w : p.World}
    (hw : support d w) (t : ℕ) (ht : t < p.nPort) : 0 ≤ fuel d x w t ∧ fuel d x w t ≤ d.capacity := by
  induction t with
  | zero =>
    unfold fuel
    rw [(ok.2.2.1 _).1]
    exact ⟨ok.1.2.2.1,ok.1.2.2.2.1⟩
  | succ t ih =>
    let i : Fin p.nPort := ⟨t,by omega⟩
    have ha := hx t ht (d.price w t) (fuel d x w t) ⟨(hw.2 i).1,ih i.isLt⟩
    have hu : d.minUse t ≤ d.use w t ∧ d.use w t ≤ d.maxUse t := (hw.2 i).2 ht
    have hn : 0 ≤ d.minUse t := (ok.2.2.2.1 i ht).1
    have e : fuel d x w (t+1) = fuel d x w t + x.purchase t (d.price w t) (fuel d x w t) - d.use w t :=
      (ok.2.2.1 _).2 t
    rw [e]
    constructor
    · linarith [(le_max_right _ _).trans ha.1]
    · linarith [ha.2]
theorem samePath (ok : (model p).accepts d) {x : Plan p} (hx : admissible d x) {w : p.World}
    (hw : support d w) (t : ℕ) (ht : t < p.nPort) : fuel d (pad d x) w t = fuel d x w t := by
  induction t with
  | zero =>
    unfold fuel
    rw [(ok.2.2.1 _).1,(ok.2.2.1 _).1]
  | succ t ih =>
    have step (y : Plan p) : fuel d y w (t+1) =
        fuel d y w t + y.purchase t (d.price w t) (fuel d y w t) - d.use w t :=
      (ok.2.2.1 _).2 t
    let i : Fin p.nPort := ⟨t,by omega⟩
    rw [step,step,ih i.isLt,retain d x t ht _ _ ⟨(hw.2 i).1,bounds ok hx hw t i.isLt⟩]
def expense (d : Input p) (x : Plan p) (w : p.World) (t : ℕ) :=
  d.price w t * x.purchase t (d.price w t) (fuel d x w t)
theorem unchanged (ok : (model p).accepts d) {x : Plan p} (hx : admissible d x) {w : p.World}
    (hw : support d w) : (∑ i : Fin (p.nPort-1), expense d (pad d x) w i) =
    ∑ i : Fin (p.nPort-1), expense d x w i := by
  refine Finset.sum_congr rfl ?_
  intro i _
  have hi : i.val < p.nPort := by omega
  unfold expense
  rw [samePath ok hx hw i hi,retain d x i (by omega) _ _ ⟨(hw.2 ⟨i,hi⟩).1,bounds ok hx hw i hi⟩]
theorem constraints (ok : (model p).accepts d) (v : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨dec,padding,_⟩
    refine ⟨fun i => (dec ⟨i,by omega⟩ (by dsimp; omega)).1,?_,padding⟩
    rintro i b a ⟨h1,h2,h3,h4⟩
    exact (dec ⟨i,by omega⟩ (by dsimp; omega)).2 b a ⟨⟨h1,h2⟩,h3,h4⟩
  · rintro ⟨meas,dec,padding⟩
    have hx : admissible d x := by
      rintro t ht b a ⟨⟨hb,hb'⟩,ha,ha'⟩
      exact dec ⟨t,by omega⟩ b a ⟨hb,hb',ha,ha'⟩
    refine ⟨fun i hi => ⟨meas ⟨i,by omega⟩,hx i hi⟩,padding,?_⟩
    exact v.mono ok.2.2.2.2 (fun w hw i => bounds ok hx (w := w) hw i i.isLt)
theorem dropLast (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ i : Fin n, if i.val+1 < n then f i else 0) = ∑ i : Fin (n-1), f i := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    have h (i : Fin n) : i.val+1 < n+1 := by omega
    simp [h]
theorem objective (ok : (model p).accepts d) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  exact congrArg (d.expectAt d.firstPrice d.initialFuel)
    (funext fun w => dropLast p.nPort ok.1.1 (expense d x w))
theorem full (d : Input p) (ok : (model p).accepts d) (v : Law d) (y : Plan p) (cost : Value p) :
    Reachable (model p) d y cost ↔ Reachable (submitted p) d y cost := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints ok v x).mp h,hy,(objective ok x).symm.trans hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints ok v x).mpr h,hy,(objective ok x).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨Unit,1⟩
  let data : Input q := ⟨0,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
    fun _ _ => 1,fun _ _ => 0,fun _ => 0,fun _ _ f => f (),fun _ _ E => ¬ E (),
    fun a f n => Nat.rec a f n,fun _ => True⟩
  let x : Plan q := ⟨fun _ _ _ => 0⟩
  refine PlanGraph.candOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,q,data,Fin.forall_fin_succ]
  · dsimp only [submitted,data,x,q]
    norm_num [Fin.forall_fin_succ]
  · rintro ⟨z,hz,_,_⟩
    apply hz.2.2
    intro i
    have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    rw [hi]
    exact ⟨le_rfl,le_rfl⟩
end
end FuelDomain
#print axioms FuelDomain.retain
#print axioms FuelDomain.measurable
#print axioms FuelDomain.bounds
#print axioms FuelDomain.samePath
#print axioms FuelDomain.unchanged
#print axioms FuelDomain.constraints
#print axioms FuelDomain.dropLast
#print axioms FuelDomain.objective
#print axioms FuelDomain.full
#print axioms FuelDomain.separation
