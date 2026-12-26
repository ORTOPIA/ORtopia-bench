import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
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
set_option maxHeartbeats 1900000
open WholeReference
open scoped BigOperators
namespace Routes
variable {n : Nat} {p : GParam}

theorem nonterminal (i : Fin n) : actual i ≠ last n := by
  intro e
  have z := congrArg Fin.val e
  change i.val = n+1 at z
  omega
theorem noninitial (i : Fin n) : actual i ≠ first n := by
  intro e
  have z := congrArg Fin.val e
  change i.val = n at z
  omega
theorem different : last n ≠ first n := by
  intro e
  have z := congrArg Fin.val e
  simp [last,first] at z

def total (v : Fin n → Bool) := ∑ j, if v j then (1 : Nat) else 0
theorem castTotal (v : Fin n → Bool) : (total v : ℝ) = ∑ j,bit (v j) := by
  simp [total,bit]
def cap (r : Path n) (v : Fin n → Bool) : Path n :=
  {r with order := fun i => if i = last n then 1 + total v else r.order i}

/-- A direct unpacking of the four route clauses of the submitted term. -/
def degree (r : Path n) (v : Fin n → Bool) :=
  ∀ i : Fin n, (∑ j,bit (r.arc j (actual i))) = bit (v i) ∧ (∑ j,bit (r.arc (actual i) j)) = bit (v i)
def ends (r : Path n) :=
  (∑ j,bit (r.arc (first n) j)) = 1 ∧ (∑ j,bit (r.arc j (last n))) = 1 ∧ (r.order (first n):ℝ) = 0
def levels (r : Path n) (v : Fin n → Bool) :=
  (∀ i : Fin n, (r.order (actual i):ℝ) ≤ ∑ j, bit (v j)) ∧
    (r.order (last n):ℝ) ≤ 1+∑ j,bit (v j)
def arcs (r : Path n) (M : ℝ) :=
  ∀ i j, if i ≠ last n ∧ j ≠ first n ∧ i ≠ j then
    (r.order j:ℝ) ≥ (r.order i:ℝ) + 1 - M*(1-bit (r.arc i j)) else bit (r.arc i j) = 0

theorem bounded {r : Path n} {v : Fin n → Bool} {M : ℝ} (h : pathOk r v M)
    (i : Node n) (hi : i ≠ last n) : (r.order i : ℝ) ≤ ∑ j,bit (v j) := by
  by_cases e : i = first n
  · rw [e,h.1,←castTotal]
    simp
  have k : i.val < n := by
    have a : i.val ≠ n := fun z => e (Fin.ext z)
    have b : i.val ≠ n+1 := fun z => hi (Fin.ext z)
    unfold Node at i
    omega
  have ei : i = actual (⟨i.val,k⟩ : Fin n) := rfl
  rw [ei]
  exact (h.2.2.2.2.1 _).2.2

theorem clip {r : Path n} {v : Fin n → Bool} {M : ℝ} (h : pathOk r v M) (hm : 0 ≤ M) :
    degree (cap r v) v ∧ ends (cap r v) ∧ levels (cap r v) v ∧ arcs (cap r v) M := by
  obtain ⟨first0,ds,de,zeros,edges,mtz⟩ := h
  refine ⟨fun i => ⟨(edges i).2.1,(edges i).1⟩,⟨ds,de,?_⟩,⟨?_,?_⟩,?_⟩
  · simp [cap,Ne.symm different,first0]
  · intro i
    simpa only [cap,if_neg (nonterminal i)] using (edges i).2.2
  · simp [cap,castTotal]
  · intro i j
    split
    · rename_i a
      dsimp only [cap]
      rw [if_neg a.1]
      by_cases hj : j = last n
      · rw [if_pos hj,Nat.cast_add,Nat.cast_one,castTotal]
        have q := bounded ⟨first0,ds,de,zeros,edges,mtz⟩ i a.1
        have m : 0 ≤ M * (1 - bit (r.arc i j)) :=
          mul_nonneg hm (by unfold bit; split <;> norm_num)
        linarith only [q,m]
      · rw [if_neg hj]
        exact mtz i j a.2.2 a.1 a.2.1
    · rename_i bad
      dsimp only [cap]
      by_cases a : i = last n
      · simp [a,(zeros j).2.2,bit]
      by_cases b : j = first n
      · simp [b,(zeros i).2.1,bit]
      have e : i = j := by by_contra t; exact bad ⟨a,b,t⟩
      simp [e,(zeros j).1,bit]

theorem expand {r : Path n} {v : Fin n → Bool} {M : ℝ}
    (a : degree r v) (b : ends r) (c : levels r v) (e : arcs r M) : pathOk r v M := by
  have invalid (i j : Node n) (h : ¬(i ≠ last n ∧ j ≠ first n ∧ i ≠ j)) : r.arc i j = false := by
    have g := e i j
    rw [if_neg h] at g
    cases k : r.arc i j <;> simp [k,bit] at *
  refine ⟨by exact_mod_cast b.2.2,b.1,b.2.1,?_,fun i => ⟨(a i).2,(a i).1,c.1 i⟩,?_⟩
  · exact fun i => ⟨invalid _ _ (by simp),invalid _ _ (by simp),invalid _ _ (by simp)⟩
  · intro i j ne nl nf
    have hh := e i j
    rw [if_pos (show i ≠ last n ∧ j ≠ first n ∧ i ≠ j from ⟨nl,nf,ne⟩)] at hh
    exact hh

def repack (x : GPlan p) : GPlan p :=
  {x with
    robotPath := fun r => cap (x.robotPath r) (x.robotVisits r)
    pickerPath := fun a => cap (x.pickerPath a) (x.pickerVisits a)
    queue := fun s => cap (x.queue s) (fun r => x.robotVisits r s)
    robotArrival := fun r j => if j = first p.shelves then 0 else x.robotArrival r j
    pickerArrival := fun a j => if j = first p.shelves then 0 else x.pickerArrival a j}



variable {d : GInput p}
theorem forward (hM : 0 ≤ d.pathM) (hs : 0 ≤ d.serviceOrderM)
    {y : (gold p).Raw d} (hy : (gold p).feasible d y) :
    (submitted p).feasible d (repack y.1) ∧
    (submitted p).value d (repack y.1) = (gold p).value d y := by
  let x := y.1
  obtain ⟨⟨ord,staff,q,demand,stock,loads,ps,rs⟩,⟨ra,pa,rt,pt,mov,meet,serial⟩,rp,pp,qp,upper,att⟩ := hy
  have rr := fun r => clip (rp r) hM
  have pr := fun a => clip (pp a) hM
  have qr := fun s => clip (qp s) hs
  constructor
  · refine ⟨?_,?_,fun r s => (staff s).2.2 r,?_,fun r s => (q r s).1,
      fun r u => (demand r u).symm,stock,loads,
      fun r => (rr r).1,fun r => (rr r).2.1,fun r => (rr r).2.2.1,fun r => (rr r).2.2.2,
      fun a => (pr a).1,fun a => (pr a).2.1,fun a => (pr a).2.2.1,fun a => (pr a).2.2.2,
      fun s => (qr s).1,fun s => (qr s).2.1,fun s => (qr s).2.2.1,fun s => (qr s).2.2.2,
      ?_,?_,?_,?_,?_,?_,?_,fun s r k _ => serial r k s,?_,?_⟩
    · intro r
      have h := Nat.cast_le (α := ℝ) |>.mpr (ord r)
      simpa [repack] using h
    · intro s
      exact le_min (staff s).1 (staff s).2.1
    · intro r s u
      have a := (q r s).2 u
      exact ⟨⟨a.1,a.2.1⟩,a.2.2⟩
    · intro r j
      split
      · rename_i e
        exact if_pos e
      · rename_i e
        dsimp only [repack,first]
        rw [if_neg e]
        exact ⟨(ra r j).1,(ra r j).2 e⟩
    · intro r s j e
      dsimp only [repack,first]
      rw [if_neg e.1]
      exact (mov r s j e.1 e.2).1
    · intro a j
      split
      · rename_i e
        exact if_pos e
      · rename_i e
        dsimp only [repack,first]
        rw [if_neg e]
        exact ⟨(pa a j).1,(pa a j).2 e⟩
    · intro r a s j e
      dsimp only [repack,first]
      rw [if_neg e.1]
      exact (mov r s j e.1 e.2).2 a
    · intro r s
      dsimp only [repack,first]
      have es := noninitial s
      unfold actual first at es
      rw [if_neg es]
      exact ⟨(rt r s).2.2, (rt r s).1,(rt r s).2.1⟩
    · intro a s
      dsimp only [repack,first]
      have es := noninitial s
      unfold actual first at es
      rw [if_neg es]
      exact pt a s
    · intro r a s
      dsimp only [repack,first]
      have es := noninitial s
      unfold actual first at es
      simp only [if_neg es]
      exact meet r s a
    · intro a b e
      have g := Nat.cast_le (α := ℝ) |>.mpr (rs a b e.1 e.2)
      simpa [repack] using g
    · intro a b e
      simpa only [repack,bit,mul_comm] using ps a b e.1 e.2
  · change sSup (Set.range (fun r => (repack x).robotArrival r (last p.shelves))) = y.2
    have e : (fun r => (repack x).robotArrival r (last p.shelves)) =
        (fun r => x.robotArrival r (last p.shelves)) := funext (fun _ => if_neg different)
    rw [e]
    exact IsGreatest.csSup_eq ⟨att,by rintro _ ⟨r,rfl⟩; exact upper r⟩

/-- A nonnegative walking-order allowance, and a service deactivation
    allowance covering one complete shelf. The latter is only needed
    because the archived timing loop includes an unselected self arc. -/
def sizeOK (d : GInput p) :=
  0 ≤ d.pathM ∧ 0 ≤ d.serviceOrderM ∧ 0 ≤ d.handling ∧ d.handling * p.products ≤ d.serviceM

theorem durationBound (hd : sizeOK d) (x : GPlan p) (r : Robot p) (s : Shelf p) :
    duration d x r s ≤ d.serviceM := by
  unfold duration
  apply le_trans _ hd.2.2.2
  apply mul_le_mul_of_nonneg_left _ hd.2.2.1
  have h : ∑ u : Product p, bit (x.item r s u) ≤ ∑ _u : Product p, (1:ℝ) :=
    Finset.sum_le_sum (fun u _ => by unfold bit; split <;> norm_num)
  simpa [Product] using h

theorem backwardFor (ad : (gold p).accepts d)
    {x : GPlan p} (hx : (submitted p).feasible d x) (dur : ∀ r s, duration d x r s ≤ d.serviceM) :
    (gold p).feasible d (x,(submitted p).value d x) := by
  obtain ⟨ord,staff,support,quant,prod,demand,stock,loads,
    rd,re,rl,rc,pd,pe,pl,pc,qd,qe,ql,qc,ra,rm,pa,pm,rt,pt,meet,serial,rs,ps⟩ := hx
  have rp := fun r => expand (r := x.robotPath r) (v := x.robotVisits r)
      (M := d.pathM) (rd r) (re r) (rl r) (rc r)
  have pp := fun a => expand (r := x.pickerPath a) (v := x.pickerVisits a)
      (M := d.pathM) (pd a) (pe a) (pl a) (pc a)
  have qp := fun s => expand (r := x.queue s) (v := fun r => x.robotVisits r s)
      (M := d.serviceOrderM) (qd s) (qe s) (ql s) (qc s)
  refine ⟨⟨?_,?_,?_,fun r u => (demand r u).symm,stock,loads,?_,?_⟩,
    ⟨?_,?_,?_,pt,?_,fun r s a => meet r a s,?_⟩,rp,pp,qp,?_⟩
  · intro r
    apply (Nat.cast_le (α := ℝ)).mp
    simpa using ord r
  · intro s
    exact ⟨(le_min_iff.mp (staff s)).1, (le_min_iff.mp (staff s)).2,fun r => support r s⟩
  · intro r s
    exact ⟨prod r s,fun u => ⟨(quant r s u).1.1,(quant r s u).1.2,(quant r s u).2⟩⟩
  · intro a b lt eq
    simpa only [bit,mul_comm] using ps a b ⟨lt,eq⟩
  · intro a b lt eq
    apply (Nat.cast_le (α := ℝ)).mp
    simpa using rs a b ⟨lt,eq⟩
  · intro r j
    have h := ra r j
    split at h
    · rename_i e
      exact ⟨le_of_eq h.symm, fun ne => (ne e).elim⟩
    · exact ⟨h.1,fun _ => h.2⟩
  · intro a j
    have h := pa a j
    split at h
    · rename_i e
      exact ⟨le_of_eq h.symm, fun ne => (ne e).elim⟩
    · exact ⟨h.1,fun _ => h.2⟩
  · intro r s
    exact ⟨(rt r s).2.1,(rt r s).2.2,(rt r s).1⟩
  · intro r s j e f
    exact ⟨rm r s j ⟨e,f⟩,fun a => pm r a s j ⟨e,f⟩⟩
  · intro r k s
    by_cases e : r = k
    · subst k
      have nil := ((qp s).2.2.2.1 (actual r)).1
      dsimp only
      rw [nil]
      have b := dur r s
      simp only [bit,Bool.false_eq_true,if_false,sub_zero,mul_one]
      linarith
    · exact serial s r k e
  · let f := fun r => x.robotArrival r (last p.shelves)
    haveI : Nonempty (Robot p) := ⟨⟨0,ad⟩⟩
    obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have best : IsGreatest (Set.range f) (f r) :=
      ⟨⟨r,rfl⟩,by rintro _ ⟨a,rfl⟩; exact hr a (Finset.mem_univ _)⟩
    exact ⟨fun a => (hr a (Finset.mem_univ _)).trans_eq best.csSup_eq.symm,⟨r,best.csSup_eq.symm⟩⟩
theorem backward (hd : sizeOK d) (ad : (gold p).accepts d)
    {x : GPlan p} (hx : (submitted p).feasible d x) :
    (gold p).feasible d (x,(submitted p).value d x) :=
  backwardFor ad hx (durationBound hd x)

theorem compressTwice (x : GPlan p) : repack (repack x)=repack x := by
  have twice (b : Prop) [Decidable b] (x y : Nat) : (if b then x else if b then x else y) = (if b then x else y) := by by_cases h : b <;> simp [h]
  have twice' (b : Prop) [Decidable b] (x y : ℝ) : (if b then x else if b then x else y) = (if b then x else y) := by by_cases h : b <;> simp [h]
  simp [repack,cap,twice,twice']
theorem bn (a : Bool) : 0 ≤ bit a := by cases a <;> norm_num [bit]
theorem nz (hm : 0≤d.handling) (x : GPlan p) (r : Robot p) (s : Shelf p) :
   0≤duration d x r s := mul_nonneg hm (Finset.sum_nonneg fun _ _ => bn _)
theorem outlink {v : Fin n → Bool} {z : Path n} {M : ℝ} (h : pathOk z v M) (r : Fin n)
   (e : v r=true) : z.arc (actual r) (last n) = true ∨
    ∃ j : Fin n,j≠r ∧ z.arc (actual r) (actual j)=true := by
  by_contra g
  have z0 : ∀ j,z.arc (actual r) j=false := by
    intro j
    by_cases a : j=last n
    · subst j;exact Bool.eq_false_iff.mpr (fun t => g (Or.inl t))
    by_cases b : j=first n
    · subst j;exact (h.2.2.2.1 _).2.1
    have u : j.val<n := by
      have b1 : j.val≠n := fun t => b (Fin.ext t)
      have a1 : j.val≠n+1 := fun t => a (Fin.ext t)
      unfold Node at j;omega
    let i : Fin n := ⟨j.val,u⟩
    change z.arc (actual r) (actual i)=false
    by_cases hi : i=r
    · rw [hi];exact (h.2.2.2.1 _).1
    · exact Bool.eq_false_iff.mpr fun t => g (Or.inr ⟨i,hi,t⟩)
  have u := (h.2.2.2.2.1 r).1
  simp [z0,e,bit] at u
theorem diagonal (hp : 1<p.robots) (hm : 0≤d.handling) (hm2 : 0≤d.serviceM) {x : GPlan p}
    (hx : (submitted p).feasible d x) (r : Robot p) (s : Shelf p) : duration d x r s ≤ d.serviceM := by
  obtain ⟨_,_,_,quant,_,_,_,_,_,_,_,_,_,_,_,_,qd,qe,ql,qc,_,_,_,_,rt,_,_,ser,_⟩ := hx
  have h := expand (r := x.queue s) (v := fun j => x.robotVisits j s)
      (M := d.serviceOrderM) (qd s) (qe s) (ql s) (qc s)
  have ser1 (a b : Robot p) (ne : a≠b) : x.pickStart a s+duration d x a s-d.serviceM ≤ x.pickStart b s := by
    have g := ser s a b ne
    have l := mul_nonneg hm2 (bn ((x.queue s).arc (actual a) (actual b)))
    change x.pickStart a s+duration d x a s-d.serviceM*(1-bit ((x.queue s).arc (actual a) (actual b))) ≤ x.pickStart b s at g
    linarith only [g,l]
  have ser2 (a b : Robot p) (ne : a≠b) (e : (x.queue s).arc (actual a) (actual b)=true) :
      x.pickStart a s+duration d x a s ≤ x.pickStart b s := by
    have g := ser s a b ne
    change x.pickStart a s+duration d x a s-d.serviceM*(1-bit ((x.queue s).arc (actual a) (actual b))) ≤ x.pickStart b s at g
    simpa [e,bit] using g
  by_cases er : x.robotVisits r s=true
  case neg =>
    have he : ∀ u,bit (x.item r s u)=0 := by
      intro u
      have m := (quant r s u).1.1.trans (quant r s u).2
      exact le_antisymm (by simpa [bit,er] using m) (bn _)
    simpa [duration,he] using hm2
  rcases outlink h r er with endr|⟨j,ne,a⟩
  case pos.inr => linarith [ser2 r j ne.symm a,ser1 j r ne,nz hm x j s]
  let others := Finset.univ.erase r
  have nh : others.Nonempty := by
    by_cases e : r.val=0
    · exact ⟨⟨1,hp⟩,Finset.mem_erase.mpr ⟨fun t => by have := congrArg Fin.val t;simp [e] at this,Finset.mem_univ _⟩⟩
    · exact ⟨⟨0,by omega⟩,Finset.mem_erase.mpr ⟨fun t => e (congrArg Fin.val t.symm),Finset.mem_univ _⟩⟩
  obtain ⟨j,hj,m⟩ := Finset.exists_max_image _ (fun i => (x.queue s).order (actual i)) nh
  have ne := (Finset.mem_erase.mp hj).1
  by_cases ej : x.robotVisits j s=true
  case neg =>
    have z := (rt j s).2.2
    simp [bit,ej] at z
    linarith only [z,ser1 r j ne.symm,(rt r s).2.1]
  rcases outlink h j ej with endj|⟨k,ek,a⟩
  · have ne1 : actual j ≠ actual r := fun t => ne (Fin.ext (show (actual j).val=(actual r).val from congrArg Fin.val t))
    let f := fun i => bit ((x.queue s).arc i (last p.robots))
    have e : ({actual j,actual r} : Finset (Node p.robots)) ⊆ Finset.univ := Finset.subset_univ _
    have m1 := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) e (fun i _ _ => bn _)
    rw [show ∑ i,f i=1 from h.2.2.1] at m1
    rw [Finset.sum_insert (by simp [ne1]),Finset.sum_singleton] at m1
    norm_num [f,endj,endr,bit] at m1
  · by_cases e : k=r
    · subst k;linarith [ser2 j r ne a,ser1 r j ne.symm,nz hm x j s]
    · have u := m k (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)
      have l := h.2.2.2.2.2 (actual j) (actual k)
         (fun t => ek (Fin.ext (show (actual k).val=(actual j).val from congrArg Fin.val t.symm))) (nonterminal _) (noninitial _)
      simp only [bit,a,if_true,sub_self,mul_zero,sub_zero] at l
      have b : ((x.queue s).order (actual k):ℝ) ≤ (x.queue s).order (actual j) := by exact_mod_cast u
      linarith
def shelfLimit (d : GInput p) := ∀ s,
  d.handling * (∑ u, if 1 ≤ d.stock s u then (1:ℝ) else 0) ≤ d.serviceM
theorem oneRobot (hm : 0≤d.handling) (hs : shelfLimit d) {x : GPlan p} (hx : (submitted p).feasible d x)
    (r : Robot p) (s : Shelf p) : duration d x r s ≤ d.serviceM := by
  apply le_trans _ (hs s)
  apply mul_le_mul_of_nonneg_left _ hm
  apply Finset.sum_le_sum;intro u _
  have e := (hx.2.2.2.1 r s u).1
  by_cases a : x.item r s u=true
  · have t : 1≤d.stock s u := by simpa [a] using e.1.trans e.2
    simp [bit,a,t]
  · simp [bit,a];split <;> norm_num
def business (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with
   accepts := fun d => (gold p).accepts d ∧ 0≤d.pathM ∧ 0≤d.serviceOrderM ∧ 0≤d.handling ∧
     0≤d.serviceM ∧ (1<p.robots ∨ shelfLimit d)
   observe := fun _ y => repack y.1 }
def participant (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with observe := fun _ x => repack x}
theorem allPlans : ∀ p,PlanGraph.Equivalent (business p) (participant p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd y h
    obtain ⟨q,w⟩ := forward hd.2.1 hd.2.2.1 h
    exact ⟨_,q,compressTwice _,w⟩
  · intro d hd x h
    have u : ∀ r s,duration d x r s ≤ d.serviceM := by
      rcases hd.2.2.2.2.2 with hp|a
      · exact diagonal hp hd.2.2.2.1 hd.2.2.2.2.1 h
      · exact oneRobot hd.2.2.2.1 a h
    exact ⟨_,backwardFor hd.1 h u,rfl,rfl⟩
end Routes

theorem effective (p : GParam) (d : GInput p) (ad : (gold p).accepts d)
    (hd : Routes.sizeOK d) (value : ℝ) :
    (∃ y, (gold p).feasible d y ∧ (gold p).value d y = value) ↔
    (∃ x, (submitted p).feasible d x ∧ (submitted p).value d x = value) := by
  constructor
  · rintro ⟨y,hy,hv⟩
    obtain ⟨hs,he⟩ := Routes.forward hd.1 hd.2.1 hy
    exact ⟨_,hs,he.trans hv⟩
  · rintro ⟨x,hx,hv⟩
    exact ⟨_,Routes.backward hd ad hx,hv⟩
end
#print axioms Routes.forward
#print axioms Routes.backward
#print axioms effective



#print axioms Routes.diagonal
#print axioms Routes.allPlans

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
set_option maxRecDepth 7000
variable {p : GParam} {d : GInput p}
namespace Routes

-- This is precisely the diagonal r=r' of (4.31). No hypothesis on M.
theorem diagonalNeeded {y : (gold p).Raw d} (h : (gold p).feasible d y)
    (r : Robot p) (s : Shelf p) : duration d y.1 r s ≤ d.serviceM := by
  have nil := ((h.2.2.2.2.1 s).2.2.2.1 (actual r)).1
  have e := h.2.1.2.2.2.2.2.2 r r s
  simp only [nil,bit,Bool.false_eq_true,if_false,sub_zero,mul_one] at e
  linarith only [e]

-- Even allowing arbitrary changes to the auxiliary ranks and dummy
-- arrivals cannot help if the same physical job violates the diagonal.
theorem admissible (ad : (gold p).accepts d) {x : GPlan p}
    (hx : (submitted p).feasible d x) :
    (∃ y, (gold p).feasible d y ∧ repack y.1 = repack x ∧
      (gold p).value d y = (submitted p).value d x) ↔
       ∀ r s, duration d x r s ≤ d.serviceM := by
  constructor
  · rintro ⟨y,h,e,_⟩ r s
    change duration d (repack x) r s ≤ d.serviceM
    rw [← e]
    exact diagonalNeeded h r s
  · exact fun t => ⟨_,backwardFor ad hx t,rfl,rfl⟩

-- Determine a safe bound purely from data, ignoring all stocked but
-- never requested SKUs. Order quantities may be fractional.
def required (d : GInput p) (s : Shelf p) (u : Product p) :=
     1 ≤ d.stock s u ∧ 1 ≤ ∑ i, d.demand i u
def demandLimit (d : GInput p) : Prop := ∀ s,
    d.handling * (∑ u, if required d s u then (1:ℝ) else 0) ≤ d.serviceM
theorem improve (hm : 0 ≤ d.handling) (h : shelfLimit d) : demandLimit d := by
  intro s
  apply le_trans _ (h s)
  apply mul_le_mul_of_nonneg_left _ hm
  apply Finset.sum_le_sum
  intro u _
  by_cases t : required d s u
  · simp [t,t.1]
  · simp [t];split <;> norm_num

theorem demanded (hp : p.robots ≤ 1) {x : GPlan p} (hx : (submitted p).feasible d x)
    (r : Robot p) (s : Shelf p) (u : Product p) (e : x.item r s u=true) :
    required d s u := by
  have q := hx.2.2.2.1
  have hs : 1 ≤ d.stock s u := by simpa [e] using (q r s u).1.1.trans (q r s u).1.2
  have hs1 : 1 ≤ x.quantity r s u := by simpa [e] using (q r s u).1.1
  have nnq (a : Shelf p) : 0 ≤ x.quantity r a u :=
    (bn _).trans (q r a u).1.1
  have hs2 : x.quantity r s u ≤ ∑ a, x.quantity r a u :=
    Finset.single_le_sum (f := fun a => x.quantity r a u)
      (fun a _ => nnq a) (Finset.mem_univ _)
  have eq (i : Order p) : x.assignment i = r := by
    apply Fin.ext
    have a := (x.assignment i).isLt
    have b := r.isLt
    omega
  have hg := hx.2.2.2.2.2.1 r u
  simp only [eq,if_true] at hg
  exact ⟨hs, (hs1.trans hs2).trans_eq hg⟩

theorem oneDemanded (hp : p.robots ≤ 1) (hm : 0 ≤ d.handling) (hs : demandLimit d)
    {x : GPlan p} (hx : (submitted p).feasible d x) (r : Robot p) (s : Shelf p) :
    duration d x r s ≤ d.serviceM := by
  apply le_trans _ (hs s)
  apply mul_le_mul_of_nonneg_left _ hm
  apply Finset.sum_le_sum
  intro u _
  by_cases e : x.item r s u=true
  · simp [bit,e,demanded hp hx r s u e]
  · simp [bit,e];split <;> norm_num

def checked (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with
   accepts := fun d => (gold p).accepts d ∧ 0≤d.pathM ∧ 0≤d.serviceOrderM ∧ 0≤d.handling ∧
     0≤d.serviceM ∧ (1<p.robots ∨ demandLimit d)
   observe := fun _ y => repack y.1 }
end Routes

open Routes
theorem wider : ∀ p,PlanGraph.Equivalent (checked p) (participant p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd y h
    obtain ⟨q,w⟩ := forward hd.2.1 hd.2.2.1 h
    exact ⟨_,q,compressTwice _,w⟩
  · intro d hd x h
    have u : ∀ r s,duration d x r s ≤ d.serviceM := by
      by_cases hp : 1<p.robots
      · exact diagonal hp hd.2.2.2.1 hd.2.2.2.2.1 h
      · exact oneDemanded (le_of_not_gt hp) hd.2.2.2.1 (hd.2.2.2.2.2.resolve_left hp) h
    exact ⟨_,backwardFor hd.1 h u,rfl,rfl⟩
end
#print axioms Routes.diagonalNeeded
#print axioms Routes.admissible
#print axioms Routes.improve
#print axioms Routes.demanded
#print axioms Routes.oneDemanded
#print axioms wider

#check wider

#check Routes.forward
#check Routes.backward
#check effective
#check Routes.diagonal
#check Routes.allPlans
#check Routes.diagonalNeeded
#check Routes.admissible
#check Routes.improve
#check Routes.demanded
#check Routes.oneDemanded
#check wider
