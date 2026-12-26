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
theorem compressTwice (x : GPlan p) : repack (repack x)=repack x := by
  have twice (b : Prop) [Decidable b] (x y : Nat) : (if b then x else if b then x else y) = (if b then x else y) := by by_cases h : b <;> simp [h]
  have twice' (b : Prop) [Decidable b] (x y : ℝ) : (if b then x else if b then x else y) = (if b then x else y) := by by_cases h : b <;> simp [h]
  simp [repack,cap,twice,twice']
def participant (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with observe := fun _ x => repack x}
end Routes
namespace R20
open Routes
variable {p : GParam} {d : GInput p}
def arcRef (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with observe := fun _ y => repack y.1}
lemma toArc (hM : 0 ≤ d.pathM) (hs : 0 ≤ d.serviceOrderM)
    {y : (arcRef p).Raw d} (hy : (arcRef p).feasible d y) :
    (submitted p).feasible d (repack y.1) ∧
    (submitted p).value d (repack y.1) = (arcRef p).value d y := by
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
      ?_,?_,?_,?_,?_,?_,?_,fun s r k hk => serial r k s hk,?_,?_⟩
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


lemma fromArc (ad : (gold p).accepts d)
    {x : GPlan p} (hx : (submitted p).feasible d x) :
    (arcRef p).feasible d (x,(submitted p).value d x) := by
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
  · intro r k s h; exact serial s r k h
  · let f := fun r => x.robotArrival r (last p.shelves)
    haveI : Nonempty (Robot p) := ⟨⟨0,ad.1⟩⟩
    obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have best : IsGreatest (Set.range f) (f r) :=
      ⟨⟨r,rfl⟩,by rintro _ ⟨a,rfl⟩; exact hr a (Finset.mem_univ _)⟩
    exact ⟨fun a => (hr a (Finset.mem_univ _)).trans_eq best.csSup_eq.symm,⟨r,best.csSup_eq.symm⟩⟩

lemma graph (p : GParam) : PlanGraph.Equivalent (arcRef p) (participant p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd y hy
    obtain ⟨h,e⟩ := toArc hd.2.1 hd.2.2.1 hy
    exact ⟨_,h,compressTwice _,e⟩
  · intro d hd x hx
    exact ⟨_,fromArc hd hx,rfl,rfl⟩
end R20
end
#check R20.graph
#print axioms R20.graph
