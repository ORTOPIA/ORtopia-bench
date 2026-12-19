import WholeReference
import NativeTransfer
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
open WholeReference
open private mass bit from WholeReference
open scoped BigOperators Classical
namespace NativeTree
noncomputable section
theorem earlier {p} (d : Input p) (hd : (model p).accepts d) {i j} (h : d.parent i=some j) : j.val<i.val := by
  by_cases z : i=0
  · subst i; simp [hd.1] at h
  · obtain ⟨k,hk,lt,_⟩:=hd.2.1 i z
    rw [h] at hk
    cases hk; exact lt
theorem massStable {p} (d : Input p) (hd : (model p).accepts d) :
    ∀ n,∀ i : N p,i.val≤n → mass d (n+1) i=mass d n i := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have e : i=0 := Fin.ext (by simpa using hi)
    subst i;simp [mass,hd.1]
  | succ n ih =>
    intro i hi
    cases e : d.parent i with
    | none => simp [mass,e]
    | some j =>
      have lt:=earlier d hd e
      change (d.parent i).elim 1 (fun j=>d.conditionalProb i*mass d (n+1) j) =
        (d.parent i).elim 1 (fun j=>d.conditionalProb i*mass d n j)
      rw [e];simp only [Option.elim_some]
      rw [ih j (by omega)]
abbrev wt {p} (d : Input p) := mass d p.descendants
theorem rootMass {p} (d : Input p) (hd : (model p).accepts d) : wt d 0=1 := by
  unfold wt
  have atRoot (n : Nat) : mass d n 0=1 := by cases n <;> simp [mass,hd.1]
  exact atRoot _
theorem edgeMass {p} (d : Input p) (hd : (model p).accepts d) {i j} (h : d.parent i=some j) :
    wt d i=wt d j*d.conditionalProb i := by
  have hi:=i.isLt
  rw [show wt d i=mass d (p.descendants+1) i from (massStable d hd _ i (by omega)).symm]
  simp [mass,h,wt,mul_comm]
def branch {p} (d : Input p) (v : N p→ℝ) (i : N p) :=
  ∑ j, if d.parent j=some i then d.conditionalProb j*v j else 0
def evalCost {p} (d : Input p) (c : N p→ℝ) : Nat → N p → ℝ
  | 0,_=>0
  | n+1,i=>c i + branch d (evalCost d c n) i
theorem valueStable {p} (d : Input p) (hd : (model p).accepts d) (c : N p→ℝ) :
    ∀ n,∀ i : N p,p.descendants-i.val<n → evalCost d c (n+1) i=evalCost d c n i := by
  intro n;induction n with
  | zero => intro i hn;omega
  | succ n ih =>
    intro i hi
    change c i + branch d (evalCost d c (n+1)) i=c i + branch d (evalCost d c n) i
    unfold branch;congr 1;apply Finset.sum_congr rfl
    intro j _
    split
    · rename_i h
      have lt:=earlier d hd h
      rw [ih j (by omega)]
    · rfl
theorem recursiveCosts {p} (d : Input p) (hd : (model p).accepts d) (c : N p→ℝ) :
    ∃ v : N p→ℝ,∀ n,v n=c n+branch d v n := by
  let v:=evalCost d c (p.descendants+1)
  exact ⟨v,fun n=>(valueStable d hd c (p.descendants+1) n (by omega)).symm⟩
theorem incoming {p} (d : Input p) (hd : (model p).accepts d) (v : N p→ℝ) (j : N p) :
    (∑ i,wt d i * (if d.parent j=some i then d.conditionalProb j*v j else 0)) =
    if j=0 then 0 else wt d j*v j := by
  classical
  by_cases z : j=0
  · subst j;simp [hd.1]
  · obtain ⟨i,hi,_,_⟩:=hd.2.1 j z
    simp [hi,z,mul_ite,edgeMass d hd hi,mul_assoc]
theorem telescope {p} (d : Input p) (hd : (model p).accepts d) (c v : N p→ℝ) (hv : ∀ i,v i=c i+branch d v i) :
    v 0=∑ i,wt d i*c i := by
  classical
  have Hb : (∑ i,wt d i*branch d v i) = ∑ j,if j=0 then 0 else wt d j*v j := by
    simp only [branch,Finset.mul_sum]
    rw [Finset.sum_comm];simp_rw [incoming d hd v]
  have Hsum : (∑ i,wt d i*v i)=(∑ i,wt d i*c i)+(∑ i,wt d i*branch d v i) := by
    rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl
    intro i _;rw [←mul_add,←hv]
  have Hsplit : (∑ i,wt d i*v i) = v 0 + (∑ i,if i=0 then 0 else wt d i*v i) := by
    have eqn (i : N p) : wt d i*v i=(if i=0 then v 0 else 0)+(if i=0 then 0 else wt d i*v i) := by
      by_cases z : i=0 <;> simp [z,rootMass d hd]
    calc
      _ = ∑ i : N p, ((if i=0 then v 0 else 0)+(if i=0 then 0 else wt d i*v i)) :=
        Finset.sum_congr rfl (fun i _=>eqn i)
      _ = _ := by rw [Finset.sum_add_distrib];simp
  rw [Hb,Hsplit] at Hsum;exact add_right_cancel Hsum
def depth {p} (d : Input p) : Nat → N p → Nat
  | 0,_=>0
  | n+1,i=>(d.parent i).elim 0 (fun j=>depth d n j+1)
theorem depthStable {p} (d : Input p) (hd : (model p).accepts d) :
    ∀ n,∀ i : N p,i.val≤n → depth d (n+1) i=depth d n i := by
  intro n;induction n with
  | zero =>
    intro i hi
    have e : i=0 := Fin.ext (by simpa using hi)
    subst i;simp [depth,hd.1]
  | succ n ih =>
    intro i hi
    cases e : d.parent i with
    | none => simp [depth,e]
    | some j =>
      have lt:=earlier d hd e
      change (d.parent i).elim 0 (fun j=>depth d (n+1) j+1)=
        (d.parent i).elim 0 (fun j=>depth d n j+1)
      rw [e];simp only [Option.elim_some];rw [ih j (by omega)]
theorem stages {p} (d : Input p) (hd : (model p).accepts d) :
    ∃ t : N p→ℕ,t 0=0 ∧ ∀ i j,d.parent i=some j → t i=t j+1 := by
  refine ⟨depth d p.descendants,?_,?_⟩
  · have base (n : ℕ) : depth d n 0=0 := by cases n <;> simp [depth,hd.1]
    exact base _
  · intro i j h
    have hi:=i.isLt
    rw [←depthStable d hd p.descendants i (by omega)]
    simp [depth,h]
theorem topological {n : Nat} (stage : Fin n→ℝ) :
    ∃ lab : Fin n ≃ Fin n,∀ a b,stage a<stage b → (lab a).val<(lab b).val := by
  classical
  let key (i : Fin n) : Lex (ℝ×Nat) := toLex (stage i,i.val)
  have inj : Function.Injective key := by
    intro a b h
    exact Fin.ext (congrArg Prod.snd (toLex.injective h))
  let labels:=Finset.univ.image key
  have card : labels.card=n := by simp [labels,Finset.card_image_of_injective _ inj]
  let rank:=labels.orderIsoOfFin card
  have mem (i : Fin n) : key i ∈ labels := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let f (i : Fin n) := rank.symm ⟨key i,mem i⟩
  have fi : Function.Injective f := by
    intro a b h;exact inj (congrArg Subtype.val (rank.symm.injective h))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩),?_⟩
  intro a b h
  change f a<f b
  exact (rank.symm.lt_iff_lt).mpr (Prod.Lex.left _ _ h)
theorem rootIsFirst {n : Nat} (root : Fin (n+1)) (lab : Fin (n+1)≃Fin (n+1))
    (incomingEdge : ∀ i,i≠root → ∃ j, lab j<lab i) : lab root=0 := by
  by_contra h
  let z:=lab.symm 0
  have hz : lab z=0 := lab.apply_symm_apply _
  have ne : z≠root := fun e=>h (e ▸ hz)
  obtain ⟨j,hj⟩:=incomingEdge z ne
  rw [hz] at hj
  exact (not_lt_of_ge (Fin.zero_le _)) hj
def price {p} (d : Input p) (x : Plan p) (n : N p) :=
  (∑ j,d.holding j*x.inventory n j) + ((∑ j,d.productionCost n j*x.production n j)+
    ((∑ i,∑ j,d.freight n i j*x.shipment n i j)+
      ((∑ i,d.shortageCost i*x.shortage n i)+∑ l,d.activateCost l*bit (x.activated n l))))
theorem costEq {p} (d : Input p) (x : Plan p) :
    (model p).value d x=∑ i,wt d i*price d x i := by
  change (∑ n : N p, wt d n * (((∑ j : J p,(d.holding j*x.inventory n j+d.productionCost n j*x.production n j+
    ∑ i : I p,d.freight n i j*x.shipment n i j))+(∑ i,d.shortageCost i*x.shortage n i))+
    ∑ l,bit (x.activated n l)*d.activateCost l))=_
  refine Finset.sum_congr rfl ?_
  intro n _
  unfold price
  congr 1
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun j i=>d.freight n i j*x.shipment n i j)]
  simp only [mul_comm (bit _)]
  ring
def balance {p} (d : Input p) (x : Plan p) (n : N p) (j : J p) :=
  ((d.parent n=none → x.inventory n j=d.initialStock j+x.production n j-∑ i,x.shipment n i j) ∧
   (∀ a,d.parent n=some a → x.inventory n j=x.inventory a j+x.production n j-∑ i,x.shipment n i j)) ∧
  ((d.parent n=none → x.capacity n j=d.initialCapacity j) ∧
   (∀ a,d.parent n=some a → x.capacity n j=x.capacity a j+∑ l,d.expansion j l*bit (x.activated a l)))
def rows {p} (d : Input p) (x : Plan p) :=
  (∀ n i,d.demand n i≤(∑ j,x.shipment n i j)+x.shortage n i ∧ 0≤x.shortage n i) ∧
  (∀ n j,balance d x n j ∧ x.production n j≤x.capacity n j ∧
     0≤x.inventory n j ∧ 0≤x.capacity n j ∧ 0≤x.production n j) ∧
  (∀ n i j,0≤x.shipment n i j) ∧ (∀ n,(∑ l,bit (x.activated n l))≤1) ∧
  ∀ n a l,d.parent n=some a → bit (x.activated a l)≤bit (x.activated n l)
theorem planIff {p} (d : Input p) (x : Plan p) : rows d x ↔ (model p).feasible d x := by
  unfold rows model
  apply and_congr_right;intro _
  apply and_congr_left;intro _
  apply forall_congr';intro n
  apply forall_congr';intro j
  unfold balance
  cases h : d.parent n <;> simp [h,sub_add_eq_add_sub,and_assoc,and_left_comm,and_comm]
def native (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Plan p × (N p→ℝ)
  sense := .min
  accepts := fun d=>(model p).accepts d ∧ ∃ t : N p→Nat,t 0=0 ∧ ∀ i j,d.parent i=some j→t i=t j+1
  feasible := fun d x=>rows d x.1 ∧ ∀ n,x.2 n=price d x.1 n+branch d x.2 n
  observe := fun _ x=>x.1
  value := fun _ x=>x.2 0
theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (native p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (native p)
    (fun d x=>(x,evalCost d (price d x) (p.descendants+1))) (fun _ x=>x.1) rfl
  · intro d;exact ⟨fun hd=>⟨hd,stages d hd⟩,And.left⟩
  · intro d hd x hx
    have recs (n : N p) := (valueStable d hd (price d x) (p.descendants+1) n (by omega)).symm
    exact ⟨⟨(planIff d x).mpr hx,recs⟩,rfl,(telescope d hd _ _ recs).trans (costEq d x).symm⟩
  · rintro d hd ⟨x,v⟩ ⟨hx,he⟩
    exact ⟨(planIff d x).mp hx,rfl,(costEq d x).trans (telescope d hd.1 _ _ he).symm⟩
#print axioms wholeCertificate
#print axioms telescope
#print axioms stages
#print axioms topological
#print axioms rootIsFirst
#print axioms recursiveCosts
end
end NativeTree
