import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace SlowParent
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}

-- Only slow units have a parent block. No energy, reserve, price or
-- transmission coordinate is removed by this operation.
def decode (d : Input p) (x : Plan p) : Plan p :=
  {x with parent := fun g => if d.slow g then x.parent g else false}

theorem retain (d : Input p) (x : Plan p) :
    (∀ g, d.slow g = true → (decode d x).parent g = x.parent g) ∧
    (decode d x).production = x.production ∧ (decode d x).offered = x.offered ∧
    (decode d x).demandResponse = x.demandResponse ∧
    (decode d x).reserveResponse = x.reserveResponse ∧
    (decode d x).netExport = x.netExport ∧ (decode d x).price = x.price ∧
    (decode d x).reservePrice = x.reservePrice :=
  ⟨fun g h => if_pos h,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem closed (d : Input p) (x : Decision p) (h : feasible d x) :
    decode d x.toPlan = x.toPlan := by
  have e : (fun g => if d.slow g then x.parent g else false) = x.parent := by
    funext g
    have a := (h.1 g).2.2.2.2.2
    split
    · rfl
    · rename_i hs
      rw [if_neg hs] at a
      exact a.1.symm
  dsimp only [decode]
  rw [e]

theorem upper (b : Bool) : bit b ≤ 1 := by cases b <;> norm_num [bit]

theorem energy (d : Input p) (x : Plan p) :
    (∑ z, x.price z * ∑ c, if d.zone (d.consumerNode c) = z then d.demand c else 0) =
    ∑ c, x.price (d.zone (d.consumerNode c)) * d.demand c := by
  simp only [Finset.mul_sum,mul_ite_zero]
  rw [Finset.sum_comm]
  simp

theorem cost (d : Input p) (x : Plan p) (y : Decision p)
    (hy : y.toPlan = decode d x) :
    objective d y = (submitted p).value d x := by
  dsimp only [objective,submitted]
  rw [hy]
  dsimp only [decode]
  congr 3
  exact Finset.sum_congr rfl fun g _ => by cases h : d.slow g <;> simp [h,bit]

theorem recover (d : Input p) (x : Decision p) (h : feasible d x) :
    (submitted p).feasible d x.toPlan := by
  obtain ⟨gen,bid,cons,res,zones,tot,fac,pr⟩ := h
  have genBranch (g : Gen p) := (gen g).2.2.2.2.2
  simp only [ite_prop_iff_or] at genBranch
  have slow (g : Gen p) (hs : d.slow g = true) :=
    ((genBranch g).resolve_right fun e => e.1 hs).2
  have fast (g : Gen p) (hs : ¬d.slow g = true) :=
    ((genBranch g).resolve_left fun e => hs e.1).2
  refine ⟨fun i => ⟨(bid i).1, le_trans (bid i).2.1 ?_⟩,
    fun g => ⟨(gen g).1,?_⟩,fun c => ⟨(cons c).1,(cons c).2.1⟩,
    fun r => ⟨(res r).1,(res r).2.1⟩,?_,fun g hs => (slow g hs).1,?_,
    fun r => (res r).2.2.2.2.1,fun z => (zones z).1,tot,fun f => (fac f).2,
    fun r => (res r).2.2.1, x.capacityDual, x.facetDual, x.balanceDual, x.bidSurplus,
    x.offerSurplus, x.genSurplus, x.consumerSurplus, x.reserveSurplus,
    ⟨fun g => (gen g).2.2.1,fun f => (fac f).1,fun i => (bid i).2.2.1,
      fun g => (gen g).2.1,fun g => (gen g).2.2.2.1,fun c => (cons c).2.2.1,
      fun r => (res r).2.2.2.1⟩,fun z => (zones z).2,?_,
    fun g => (gen g).2.2.2.2.1,?_,fun c => (cons c).2.2.2,fun r => (res r).2.2.2.2.2,?_⟩
  · split
    · exact upper _
    · exact le_rfl
  · by_cases hs : d.slow g = true
    · exact le_trans (slow g hs).1 (upper _)
    · exact (fast g hs).2.1
  · intro i hs
    have hi := (bid i).2.1
    rw [if_pos hs] at hi
    exact hi
  · intro g
    by_cases hs : d.slow g = true
    · rw [if_pos hs,add_assoc]
      exact (slow g hs).2.1
    · rw [if_neg hs,zero_add]
      exact (fast g hs).2.2
  · intro i
    rw [mul_comm]
    exact (bid i).2.2.2
  · intro g hs
    rw [← sub_sub,← sub_sub]
    exact (slow g hs).2.2
  · rw [energy,zero_sub,← sub_eq_add_neg]
    exact pr

theorem project (d : Input p) (x : Plan p) (hx : (submitted p).feasible d x) :
    ∃ y : Decision p, feasible d y ∧ y.toPlan = decode d x := by
  obtain ⟨prod,off,cons,res,bp,op,cap,rv,ne,tot,fac,rp,k,f,b,u,w,a,c,r,
    ⟨hk,hf,hu,hw,ha,hc,hr⟩,bal,bu,wo,ag,cc,rr,pr⟩ := hx
  let y : Decision p := ⟨decode d x,a,u,w,k,c,r,f,b⟩
  refine ⟨y,⟨?_,?_,fun i => ⟨(cons i).1,(cons i).2,hc i,cc i⟩,
    fun i => ⟨(res i).1,(res i).2,rp i,hr i,rv i,rr i⟩,
    fun z => ⟨?_,bal z⟩,tot,fun i => ⟨hf i,fac i⟩,?_⟩,rfl⟩
  · intro g
    refine ⟨(off g).1,hw g,hk g,ha g,wo g,?_⟩
    have co := cap g
    by_cases hs : d.slow g = true
    · rw [if_pos hs] at co ⊢
      dsimp only [y,decode]
      rw [if_pos hs]
      rw [add_assoc] at co
      have v := ag g hs
      rw [← sub_sub,← sub_sub] at v
      exact ⟨op g hs,co,v⟩
    · rw [if_neg hs,zero_add] at co
      rw [if_neg hs]
      exact ⟨if_neg hs,(off g).2,co⟩
  · intro i
    refine ⟨(prod i).1,?_,hu i,?_⟩
    · dsimp only [y,decode]
      by_cases hs : d.slow (d.owner i) = true
      · rw [if_pos hs,if_pos hs]
        exact bp i hs
      · rw [if_neg hs]
        exact (prod i).2
    · rw [mul_comm]
      exact bu i
  · dsimp only [y,decode]
    rw [net,ne]
    dsimp only [y,decode]
    congr 2
    exact Finset.sum_congr rfl fun g _ => by cases h : d.slow g <;> simp [h,bit]
  · dsimp only [pricingSupport]
    rw [cost d x y rfl]
    rw [energy,zero_sub,← sub_eq_add_neg] at pr
    exact pr

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { submitted p with observe := fun d x => decode d x }
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    have e := closed d x hx
    exact ⟨x.toPlan,recover d x hx,e,(cost d x.toPlan x e.symm).symm⟩
  · intro d ok x hx
    obtain ⟨y,hy,e⟩ := project d x hx
    exact ⟨y,hy,e,cost d x y e⟩

-- Strict countermodel from the frozen auto32 trial, replayed directly.
private abbrev p0 : GParam := ⟨1,1,1,1,1,1,1⟩
private def d0 : GInput p0 := ⟨fun _ => false,fun _ => 0,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => 2,fun _ => 1,
  fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,fun _ _ => 1,fun _ => 1⟩
private def x0 : GPlan p0 := ⟨fun _ => true,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 0⟩
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model p0) (b := submitted p0) d0 x0 trivial ?_ ?_ (h p0)
  · dsimp only [submitted,d0,p0,x0]
    norm_num [p0,Gen,Bid,Area,Consumer,Zone,Facet,Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    all_goals repeat' first | apply Exists.intro 0 | apply And.intro
    all_goals norm_num
  · rintro ⟨y,hy,hp,_⟩
    change Decision.toPlan y = x0 at hp
    have row : genOk d0 y 0 := hy.1 0
    simp [genOk,d0,hp,x0] at row
end
end SlowParent
#print axioms SlowParent.retain
#print axioms SlowParent.closed
#print axioms SlowParent.energy
#print axioms SlowParent.cost
#print axioms SlowParent.recover
#print axioms SlowParent.project
#print axioms SlowParent.operational
#print axioms SlowParent.separation
