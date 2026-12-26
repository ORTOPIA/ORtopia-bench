import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
open private WholeReference.depot WholeReference.finish WholeReference.arc WholeReference.road WholeReference.air WholeReference.energyM WholeReference.bit WholeReference.truck WholeReference.drone WholeReference.outgoing WholeReference.incoming WholeReference.flight WholeReference.eligibleOut WholeReference.eligibleIn WholeReference.within WholeReference.hoverProduct from WholeReference
set_option maxHeartbeats 20000000
set_option maxRecDepth 14000
variable {p : GParam}
abbrev bit := WholeReference.bit
abbrev arc := @WholeReference.arc p
abbrev U (p : GParam) := K p → N p → ℝ
abbrev Extra (p : GParam) := ℝ × U p × U p × U p × U p × U p × U p × U p × U p
def D (p : GParam) : N p := .inl false
def T (p : GParam) : N p := .inl true
def features (d : GInput p) (x : GPlan p) : Extra p :=
  (WholeReference.energyM d,
   fun k => WholeReference.incoming (WholeReference.truck x k),
   fun k => WholeReference.outgoing (WholeReference.truck x k),
   fun k => WholeReference.incoming (WholeReference.flight x k),
   fun k => WholeReference.outgoing (WholeReference.flight x k),
   WholeReference.eligibleIn d x,WholeReference.eligibleOut d x,
   fun k i => ∑ j,bit (x.together k j i),fun k i => ∑ j,bit (x.together k i j))
def full (d : GInput p) (i j : N p) : ℝ :=
  d.factor*(d.tare+d.droneCap)*WholeReference.air d i j
def bound (d : GInput p) (m : ℝ) : Prop :=
  (∃ i j, arc i j ∧ m = full d i j) ∧ ∀ i j, arc i j → full d i j ≤ m
theorem attained (d : GInput p) : bound d (WholeReference.energyM d) := by
  let A : Finset (N p × N p) := Finset.univ.filter (fun z => arc z.1 z.2)
  have mem z : z ∈ A ↔ arc z.1 z.2 := by simp [A]
  have first : arc (D p) (T p) := by simp [arc,WholeReference.arc,WholeReference.depot,WholeReference.finish,D,T]
  have ne : A.Nonempty := ⟨(D p,T p),(mem _).mpr first⟩
  obtain ⟨z,h,g⟩ := Finset.exists_max_image A (fun z => full d z.1 z.2) ne
  have ex : ∃ m,bound d m := ⟨full d z.1 z.2,⟨z.1,z.2,(mem _).mp h,rfl⟩,
    fun i j e => g (i,j) ((mem _).mpr e)⟩
  exact Classical.epsilon_spec ex
theorem unique (d : GInput p) (m : ℝ) (h : bound d m) : m = WholeReference.energyM d := by
  obtain ⟨i,j,e,a⟩ := h.1
  obtain ⟨r,s,g,b⟩ := (attained d).1
  exact le_antisymm (a.trans_le ((attained d).2 i j e)) (b.trans_le (h.2 r s g))
theorem root (d : GInput p) (i j : N p) :
    Real.sqrt ((d.horizontal i-d.horizontal j)*(d.horizontal i-d.horizontal j) +
      (d.vertical i-d.vertical j)*(d.vertical i-d.vertical j)) = WholeReference.air d i j := by
  let a := (d.horizontal i-d.horizontal j)^2+(d.vertical i-d.vertical j)^2
  have hn : 0 ≤ a := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have e : ∃ z : ℝ,0 ≤ z ∧ z^2=a := ⟨Real.sqrt a,Real.sqrt_nonneg _,Real.sq_sqrt hn⟩
  have b : 0 ≤ WholeReference.air d i j ∧ (WholeReference.air d i j)^2=a := Classical.epsilon_spec e
  rw [← sq,← sq]
  change Real.sqrt a = _
  rw [← b.2, Real.sqrt_sq b.1]
theorem bb (z : Bool) : (if z then (1:ℝ) else 0) = bit z := rfl
theorem bz (z : Bool) : bit z = 0 ↔ z = false := by cases z <;> norm_num [bit,WholeReference.bit]
theorem nn (z : Bool) : 0 ≤ bit z := by cases z <;> norm_num [bit,WholeReference.bit]
theorem small (z : Bool) : bit z ≤ 1 := by cases z <;> norm_num [bit,WholeReference.bit]
theorem solo (x : GPlan p) (k : K p) (i : N p) :
    WholeReference.incoming (WholeReference.truck x k) i - (∑ j, bit (x.together k j i)) =
      ∑ j,bit (x.alone k j i) := by
  simp [WholeReference.incoming,WholeReference.truck,bit,Finset.sum_add_distrib]
theorem airOut (x : GPlan p) (k : K p) (i : N p) :
    WholeReference.outgoing (WholeReference.drone x k) i =
      (∑ j,bit (x.together k i j)) + WholeReference.outgoing (WholeReference.flight x k) i :=
  Finset.sum_add_distrib
theorem airIn (x : GPlan p) (k : K p) (i : N p) :
    WholeReference.incoming (WholeReference.drone x k) i =
      (∑ j,bit (x.together k j i)) + WholeReference.incoming (WholeReference.flight x k) i :=
  Finset.sum_add_distrib
theorem hover (x : GPlan p) (k : K p) (i : N p) :
    Sum.elim (fun _ => (0 : ℝ)) (fun j => x.hover k j*bit (x.truckServes k j)) i =
    WholeReference.hoverProduct x k i := by cases i <;> rfl
theorem monotone {n : Nat} (f : Fin n → ℝ)
    (h : ∀ i j : Fin n,j.val=i.val+1 → f i ≤ f j) (i j : Fin n) (e : i.val ≤ j.val) :
    f i ≤ f j := by
  obtain ⟨m,g⟩ := Nat.exists_eq_add_of_le e
  clear e
  induction m generalizing j with
  | zero =>
    have a : j=i := Fin.ext g
    simp [a]
  | succ m ih =>
    let k : Fin n := ⟨i.val+m,by omega⟩
    exact (ih k rfl).trans (h k j g)
theorem canonical (d : GInput p) (x : GPlan p) (z : Extra p)
    (h : (submitted p).feasible d (x,z)) : z = features d x := by
  dsimp only [submitted] at h
  obtain ⟨a,b,_,_,_,c,_⟩ := h
  simp only [root] at a b
  have e := unique d z.1 ⟨b,a⟩
  exact Prod.ext e (Prod.ext (funext fun k => funext fun i => (c k i).1)
   (Prod.ext (funext fun k => funext fun i => (c k i).2.1)
   (Prod.ext (funext fun k => funext fun i => (c k i).2.2.1)
   (Prod.ext (funext fun k => funext fun i => (c k i).2.2.2.1)
   (Prod.ext (funext fun k => funext fun i => (c k i).2.2.2.2.1)
   (Prod.ext (funext fun k => funext fun i => (c k i).2.2.2.2.2.1)
   (Prod.ext (funext fun k => funext fun i => (c k i).2.2.2.2.2.2.1)
     (funext fun k => funext fun i => (c k i).2.2.2.2.2.2.2))))))))
theorem cost (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) (z : Extra p) :
    (gold p).value d x = (submitted p).value d (x,z) := by
  have road k i j :
      (if (i≠(.inl true:N p) ∧ j≠(.inl false:N p) ∧ i≠j) ∧ ¬ (i=(.inl false:N p) ∧ j=(.inl true:N p)) then
        (|d.horizontal i-d.horizontal j| + |d.vertical i-d.vertical j|) *
        (bit (x.together k i j) + bit (x.alone k i j)) else 0) =
      (if i=(.inl false:N p) ∧ j=(.inl true:N p) then 0 else WholeReference.truck x k i j*WholeReference.road d i j) := by
    by_cases a : i≠(.inl true:N p) ∧ j≠(.inl false:N p) ∧ i≠j
    · by_cases b : i=(.inl false:N p) ∧ j=(.inl true:N p) <;>
        simp [a,b,WholeReference.truck,WholeReference.road,bit,mul_comm]
    · obtain ⟨u,v,_⟩ := h.1 k i j a
      simp [a,WholeReference.truck,bit,u,v,WholeReference.bit]
  have en k i j : (if i≠(.inl true:N p) ∧ j≠(.inl false:N p) ∧ i≠j then x.arcEnergy k i j else 0) = x.arcEnergy k i j := by
    split
    · rfl
    · next e => exact (h.1 k i j e).2.2.2.1.symm
  dsimp only [gold,model,submitted]
  simp only [bb,arc,WholeReference.arc,D,T,WholeReference.finish,WholeReference.depot] at road en ⊢
  simp only [road,en,mul_comm (d.droneService _)]
  simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (submitted p).feasible d (x,features d x) ↔ (gold p).feasible d x := by
  dsimp only [submitted,features]
  simp only [bb,bz,root,solo,hover,mul_comm (d.delivery _),Bool.not_eq_true]
  constructor
  · rintro ⟨_,_,pad,uniq,order,_,beg,last,cov,balance,airservice,visits,one,launch,idle,
      pos,mtz,times,travel,stop,astop,sync1,sync2,sync3,sync4,sync5,energy,arrive,wait,
      cap,reset,acc,ret,load,back,flight,init,basic,send,recover,exchange⟩
    refine ⟨pad,?_,?_,?_,fun j => ⟨(cov j).1,(cov j).2,(one j).2,(one j).1⟩,?_,?_,
      fun k i a => ⟨sync3 k i a,reset k i a,load k i a⟩,
      fun k i j e a => ⟨acc k i j ⟨a,e⟩,flight k i j ⟨a,e⟩⟩,
      fun k i j e a => ⟨ret k i j ⟨e,a⟩,back k i j ⟨e,a⟩⟩,init,
      fun k i j a => ⟨basic k i j a,send k i j a,fun l e b =>
        ⟨recover k i j l ⟨a,e,b⟩,exchange k i j l ⟨a,e,b⟩⟩⟩,?_,mtz,
      fun k l e => order k l (show k.val < l.val by omega)⟩
    · intro k
      rw [airOut,airIn]
      exact ⟨(beg k).1,(last k).1,(beg k).2,(last k).2⟩
    · intro i j a b
      exact uniq i j ⟨a,fun g => b.elim (fun u => u g.1) (fun u => u g.2)⟩
    · intro k j
      refine ⟨(balance k j).1,(balance k j).2.1,?_,airservice k j,(visits k j).2,(visits k j).1,
         fun i => launch k i j,?_,fun _ => ?_⟩
      · rw [airIn,airOut]
        exact (balance k j).2.2
      · dsimp only [WholeReference.depot,WholeReference.finish]
        cases e : x.together k (.inl false) (.inl true)
        · rw [show WholeReference.bit false = 0 from rfl,zero_add]; exact small _
        · have i := (idle k j (by rw [e];rfl)).1
          rw [i,show WholeReference.bit false = 0 from rfl,add_zero];exact small _
      · dsimp only [WholeReference.depot,WholeReference.finish]
        cases e : x.together k (.inl false) (.inl true)
        · rw [show WholeReference.bit false = 0 from rfl,zero_add]; exact small _
        · have i := (idle k j (by rw [e];rfl)).2
          rw [i,show WholeReference.bit false = 0 from rfl,add_zero];exact small _
    · intro k i j a
      have y := energy k i j a
      exact ⟨(travel k i j a).1,(travel k i j a).2,y.2.2.1,y.1.1,y.1.2,y.2.1⟩
    · intro k i
      exact ⟨stop k i,astop k i,sync1 k i,sync2 k i,sync4 k i,sync5 k i,
        (wait k i).1.1,(wait k i).1.2,(arrive k i).1,(arrive k i).2,(wait k i).2,pos k i⟩
    · intro k i
      obtain ⟨a,b,c,w⟩ := times k i
      obtain ⟨⟨u,v⟩,⟨r,s⟩,⟨m,l⟩,⟨z,q⟩⟩ := cap k i
      exact ⟨a,b,c,w,u,v,z,q,r,s,m,l⟩
  · rintro ⟨pad,dep,uniq,flow,serve,road,stop,relax,charge,home,init,load,state,mtz,sym⟩
    refine ⟨(attained d).2,(attained d).1,pad,?_,?_,?_,?_,?_,
      fun i => ⟨(serve i).1,(serve i).2.1⟩,?_,fun k i => (flow k i).2.2.2.1,
      fun k i => ⟨(flow k i).2.2.2.2.2.1,(flow k i).2.2.2.2.1⟩,
      fun i => ⟨(serve i).2.2.2,(serve i).2.2.1⟩,
      fun k i j => (flow k j).2.2.2.2.2.2.1 i,?_,
      fun k i => (stop k i).2.2.2.2.2.2.2.2.2.2.2,mtz,?_,
      fun k i j a => ⟨(road k i j a).1,(road k i j a).2.1⟩,
      fun k i => (stop k i).1,fun k i => (stop k i).2.1,fun k i => (stop k i).2.2.1,
      fun k i => (stop k i).2.2.2.1,fun k i a => (relax k i a).1,
      fun k i => (stop k i).2.2.2.2.1,fun k i => (stop k i).2.2.2.2.2.1,?_,?_,?_,?_,
      fun k i a => (relax k i a).2.1,
      fun k i j a => (charge k i j a.2 a.1).1,
      fun k i j a => (home k i j a.1 a.2).1,
      fun k i a => (relax k i a).2.2,
      fun k i j a => (home k i j a.1 a.2).2,
      fun k i j a => (charge k i j a.2 a.1).2,init,
      fun k i j a => (load k i j a).1,fun k i j a => (load k i j a).2.1,
      fun k i j l a => ((load k i j a.1).2.2 l a.2.1 a.2.2).1,
      fun k i j l a => ((load k i j a.1).2.2 l a.2.1 a.2.2).2⟩
    · rintro i j ⟨a,b⟩
      apply uniq i j a
      by_cases e : i = D p
      · exact Or.inr (fun f => b ⟨e,f⟩)
      · exact Or.inl e
    · intro k l e
      exact monotone (fun k => bit (x.together k (D p) (T p))) sym k l (Nat.le_of_lt e)
    · intro k i
      repeat' first | constructor | rfl
    · intro k
      have a := (dep k).2.2.1
      rw [airOut] at a
      exact ⟨(dep k).1,a⟩
    · intro k
      have a := (dep k).2.2.2
      rw [airIn] at a
      exact ⟨(dep k).2.1,a⟩
    · intro k i
      have a := (flow k i).2.2.1
      rw [airIn,airOut] at a
      exact ⟨(flow k i).1,(flow k i).2.1,a⟩
    · intro k i a
      have e := (flow k i).2.2.2.2.2.2.2
      change WholeReference.bit (x.together k WholeReference.depot WholeReference.finish)=1 at a
      rw [a] at e
      have bz' (z:Bool) : WholeReference.bit z = 0 ↔ z = false := bz z
      refine ⟨(bz' _).mp (le_antisymm ?_ (nn _)),(bz' _).mp (le_antisymm ?_ (nn _))⟩
      · linarith only [a,e.1]
      · cases g : d.eligible i
        · have h := (serve i).1
          rw [Finset.sum_add_distrib,(serve i).2.1 g] at h
          have b := Finset.single_le_sum (fun l _ => nn (x.droneServes l i)) (Finset.mem_univ k)
          linarith only [h,b]
        · linarith only [a,e.2 g]
    · intro k i
      have a := state k i
      exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩
    · intro k i j a
      obtain ⟨_,_,t,n,b,l,r⟩ := road k i j a
      exact ⟨⟨n,b⟩,⟨l,r⟩,t,t.symm ▸ div_nonneg n hd.1.le⟩
    · intro k i
      have a := (stop k i).2.2.2.2.2.2.2.2
      exact ⟨a.1,a.2.1⟩
    · intro k i
      have a := (stop k i).2.2.2.2.2.2
      exact ⟨⟨a.1,a.2.1⟩,a.2.2.2.2.1⟩
    · intro k i
      obtain ⟨_,_,_,_,a,b,c,e,f,g,l,r⟩ := state k i
      exact ⟨⟨a,b⟩,⟨f,g⟩,⟨l,r⟩,c,e⟩
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨(x,features d x),(same d hd x).mpr h,rfl,(cost d x h _).symm⟩
  · intro d hd z h
    obtain ⟨x,u⟩ := z
    have e := canonical d x u h
    rw [e] at h
    have a := (same d hd x).mp h
    exact ⟨x,a,rfl,cost d x a u⟩
end
#print axioms root
#print axioms attained
#print axioms canonical
#print axioms cost
#print axioms same
#print axioms fullClaim



#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check root
#check attained
#check canonical
#check cost
#check same
#check fullClaim
