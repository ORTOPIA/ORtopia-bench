import WholeReference
import NativeTransfer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open WholeReference
open scoped BigOperators
namespace NativeSurgery
noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
def num (b : Bool) : ℝ := if b then 1 else 0

private theorem countPrefix (n a b : Nat) (h : a+b≤n) :
  (∑ u : Fin n, if a≤u.val ∧ u.val<a+b then (1:ℝ) else 0) = b := by
  induction n generalizing a b with
  | zero =>
    have h0 : b=0 := by omega
    simp [h0]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b =>
        have he (i : Fin n) : (0≤i.succ.val ∧ i.succ.val<0+(b+1)) ↔ (0≤i.val ∧ i.val<0+b) := by simp
        simp only [he]
        have hh := ih 0 b (by omega)
        simp at hh ⊢
        rw [hh]; ring
    | succ a =>
      have he (i : Fin n) : (a+1≤i.succ.val ∧ i.succ.val<a+1+b) ↔
          (a≤i.val ∧ i.val<a+b) := by change (_≤i.val+1 ∧ i.val+1<_) ↔ _; omega
      simp only [he]
      simpa using ih a b (by omega)

private theorem coverage (n a b : Nat) (inBounds : a+b≤n) (occ : Fin n → Bool) :
    ((b:ℝ) ≤ ∑ t : Fin n, if a≤t.val ∧ t.val<a+b then num (occ t) else 0) ↔
    ∀ t : Fin n, a≤t.val → t.val<a+b → occ t=true := by
  classical
  have count := countPrefix n a b inBounds
  let cap := fun t : Fin n => if a≤t.val ∧ t.val<a+b then (1:ℝ) else 0
  let usage := fun t : Fin n => if a≤t.val ∧ t.val<a+b then num (occ t) else 0
  have leCap (t : Fin n) : usage t ≤ cap t := by
    by_cases inWin : a≤t.val ∧ t.val<a+b <;> cases hc : occ t <;> simp [cap,usage,num,inWin,hc]
  constructor
  · intro h t lo hi
    by_contra absent
    have miss : occ t=false := by cases ht : occ t <;> simp_all
    have ht : usage t < cap t := by simp [usage,cap,lo,hi,miss,num]
    have strict : (∑ u, usage u) < ∑ u, cap u :=
      Finset.sum_lt_sum (fun i _ => leCap i) ⟨t,Finset.mem_univ _,ht⟩
    change (∑ u : Fin n, if a≤u.val ∧ u.val<a+b then num (occ u) else 0) <
      (∑ u : Fin n, if a≤u.val ∧ u.val<a+b then (1:ℝ) else 0) at strict
    linarith
  · intro h
    have eqv (t : Fin n) : usage t=cap t := by
      by_cases hb : a≤t.val ∧ t.val<a+b
      · simp [usage,cap,hb,h t hb.1 hb.2,num]
      · simp [usage,cap,hb]
    calc
      (b:ℝ) = ∑ u, cap u := count.symm
      _ = ∑ u, usage u := Finset.sum_congr rfl fun u _ => (eqv u).symm
      _ ≤ _ := le_rfl


private theorem oneStart {p : Parameter} (d : Input p) (x : Plan p) (i : I p) (s : S)
    (late : ∀ (r : R p s) (t : T p), p.slots<t.val+d.duration i s → x.start i s r t=false) :
    (∑ r, ∑ t : T p, if t.val+d.duration i s ≤ p.slots then num (x.start i s r t) else 0) =
    ∑ r, ∑ t, num (x.start i s r t) := by
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro t _
  by_cases h : t.val+d.duration i s ≤ p.slots
  · simp [h]
  · simp [h,late r t (by omega),num]

private theorem completion {p : Parameter} (d : Input p) (x : Plan p) (i : I p) (s : S)
    (one : (∑ r, ∑ t, num (x.start i s r t)) = 1) :
    (∑ r, ∑ t:T p, ((t.val:ℝ)+d.duration i s)*num (x.start i s r t)) =
    (∑ r, ∑ t:T p, (t.val:ℝ)*num (x.start i s r t)) + d.duration i s := by
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,one,mul_one]

def candidateRows {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
    (∀ i s, (∑ r, ∑ t : T p, if t.val+d.duration i s ≤ p.slots then num (x.start i s r t) else 0)=1) ∧
    (∀ i s r t, p.slots<t.val+d.duration i s → x.start i s r t=false) ∧
    (∀ s r (u : T p), (∑ i, ∑ t : T p, if ((u.val:ℤ)+1-d.duration i s ≤ (t.val:ℤ) ∧ t.val≤u.val)
      then num (x.start i s r t) else 0) ≤ 1) ∧
    (∀ i s r t u, x.start i s r t=true → t.val≤u.val → u.val<t.val+d.duration i s → x.occupied i s r u=true) ∧
    (∀ s t, x.stageLoad s t = ∑ r, ∑ i, num (x.occupied i s r t)) ∧
    (∀ s t, x.stageLoad s t ≤ (rooms p s : ℝ)) ∧
    (∀ s, (∑ t, x.stageLoad s t) = ∑ i, (d.duration i s : ℝ)) ∧
    (∀ i s, x.complete i s = (∑ r, ∑ t : T p, (t.val:ℝ)*num (x.start i s r t)) + d.duration i s) ∧
    (∀ i, x.complete i 0 ≤ ∑ r, ∑ t : T p, (t.val:ℝ)*num (x.start i 1 r t)) ∧
    (∀ i, x.complete i 1 ≤ x.complete i 0 + d.duration i 1) ∧
    (∀ s r t, (t.val:ℝ)+1-x.roomEnd s r ≤ (p.slots:ℝ)*num (x.closed s r t)) ∧
    (∀ s r t, (∑ i, num (x.occupied i s r t)) ≤ (p.slots:ℝ)*(1-num (x.closed s r t))) ∧
    (∀ s r, x.roomEnd s r - d.normalEnd ≤ x.overtime s r) ∧
    (∀ s r, 0 ≤ x.overtime s r) ∧ (∀ s t, 0 ≤ x.stageLoad s t) ∧
    (∀ i s, 0 ≤ x.complete i s) ∧ (∀ s r, 0 ≤ x.roomEnd s r)

private theorem conflictTest (u t l : Nat) :
  ((u : ℤ)+1-l ≤ (t : ℤ) ∧ t≤u) ↔ t≤u ∧ u<t+l := by omega

private theorem rowIff {p : Parameter} (d : Input p) (x : Plan p) :
    candidateRows d x ↔ (model p).feasible d x := by
  classical
  unfold candidateRows
  simp only [conflictTest]
  constructor
  · rintro ⟨starts,late,conf,occ,load,cap,total,finish,order,deadline,cl1,cl2,ov,otpos,ln,cn,rn⟩
    have one (i : I p) (s : S) := (oneStart d x i s (late i s)).symm.trans (starts i s)
    refine ⟨late,one,conf,?_,?_,total,?_,?_,?_,?_,?_,cn⟩
    · intro i s r t hb
      change (d.duration i s:ℝ)*num (x.start i s r t) ≤ _
      by_cases start : x.start i s r t=true
      · simp only [num,start,if_true,mul_one]
        exact (coverage p.slots t.val (d.duration i s) hb (x.occupied i s r)).mpr
          (fun u lo hi => occ i s r t u start lo hi)
      · have zero : x.start i s r t=false := by cases h : x.start i s r t <;> simp_all
        simp [num,zero]
        apply Finset.sum_nonneg; intro u _; split
        · change 0 ≤ num (x.occupied i s r u)
          cases x.occupied i s r u <;> norm_num [num]
        · exact le_rfl
    · intro s t; exact (Finset.sum_comm).trans (load s t).symm
    · intro i s; exact (completion d x i s (one i s)).trans (finish i s).symm
    · intro i; exact ⟨order i,sub_nonpos.mpr (deadline i)⟩
    · intro s r t; exact ⟨cl1 s r t,cl2 s r t⟩
    · intro s r; exact ⟨ov s r,otpos s r,rn s r⟩
    · intro s t; exact ⟨ln s t,cap s t⟩
  · rintro ⟨late,one,conf,occ,load,total,finish,order,closed,ov,cap,cn⟩
    refine ⟨fun i s => (oneStart d x i s (late i s)).trans (one i s),late,conf,?_,?_,
      fun s t => (cap s t).2,total,?_,fun i => (order i).1,fun i => sub_nonpos.mp (order i).2,
      fun s r t => (closed s r t).1,fun s r t => (closed s r t).2,fun s r => (ov s r).1,
      fun s r => (ov s r).2.1,fun s t => (cap s t).1,cn,fun s r => (ov s r).2.2⟩
    · intro i s r t u start lo hi
      have fits : t.val+d.duration i s≤p.slots := by
        by_contra h
        have bad := late i s r t (by omega)
        simp [start] at bad
      have h := occ i s r t fits
      change (d.duration i s:ℝ)*num (x.start i s r t) ≤ _ at h
      simp only [num,start,if_true,mul_one] at h
      exact (coverage p.slots t.val (d.duration i s) fits (x.occupied i s r)).mp h u lo hi
    · intro s t; exact (load s t).symm.trans Finset.sum_comm
    · intro i s; exact (finish i s).symm.trans (completion d x i s (one i s))


-- A numeric 0/1 decision has a unique Boolean representative at every coordinate.
def readBit (v : ℝ) : Bool := decide (v=1)
theorem read_num (b : Bool) : readBit (num b)=b := by cases b <;> norm_num [num,readBit]
theorem num_read (v : ℝ) (h : v=0 ∨ v=1) : num (readBit v)=v := by
  rcases h with rfl|rfl <;> norm_num [readBit,num]
structure Numeric (p : Parameter) where
  start : I p → (s:S) → R p s → T p → ℝ
  occupied : I p → (s:S) → R p s → T p → ℝ
  closed : (s:S) → R p s → T p → ℝ
  load : S → T p → ℝ
  complete : I p → S → ℝ
  roomEnd : (s:S) → R p s → ℝ
  overtime : (s:S) → R p s → ℝ

def lift {p} (x : Plan p) : Numeric p :=
  ⟨fun i s r t => num (x.start i s r t), fun i s r t => num (x.occupied i s r t),
   fun s r t => num (x.closed s r t),x.stageLoad,x.complete,x.roomEnd,x.overtime⟩
def project {p} (x : Numeric p) : Plan p :=
  ⟨fun i s r t => readBit (x.start i s r t),fun i s r t => readBit (x.occupied i s r t),
   fun s r t => readBit (x.closed s r t),x.load,x.complete,x.roomEnd,x.overtime⟩
def binary (v : ℝ) : Prop := v=0 ∨ v=1
def bits {p} (x : Numeric p) : Prop :=
  (∀ i s r t, binary (x.start i s r t)) ∧ (∀ i s r t, binary (x.occupied i s r t)) ∧
  (∀ s r t, binary (x.closed s r t))
theorem lift_bits {p} (x : Plan p) : bits (lift x) := by
  have h (b : Bool) : binary (num b) := by cases b <;> simp [binary,num]
  exact ⟨fun _ _ _ _ => h _,fun _ _ _ _ => h _,fun _ _ _ => h _⟩
theorem project_lift {p} (x : Plan p) : project (lift x)=x := by
  cases x; simp [project,lift,read_num]
theorem lift_project {p} (y : Numeric p) (hy : bits y) : lift (project y)=y := by
  obtain ⟨h1,h2,h3⟩:=hy
  cases y
  simp only [lift,project]
  congr 1
  · funext i s r t; exact num_read _ (h1 i s r t)
  · funext i s r t; exact num_read _ (h2 i s r t)
  · funext s r t; exact num_read _ (h3 s r t)

def rawValue {p} (d : Input p) (y : Numeric p) : ℝ :=
  ∑ s : S, ((∑ r, y.overtime s r*d.overtimeCost s)+(rooms p s:ℝ)*d.capacityCost s)
theorem score {p} (d : Input p) (y : Numeric p) : rawValue d y = (model p).value d (project y) := by
  unfold rawValue
  change _ = (∑ s : S, ∑ r, d.overtimeCost s * y.overtime s r) + ∑ s : S, d.capacityCost s * (rooms p s : ℝ)
  simp only [Finset.sum_add_distrib,mul_comm]

-- A numeric positive integral duration corresponds to a unique duration count.
theorem durationDomain (v : ℝ) :
    ((∃ n : Nat, (n:ℝ)=v) ∧ 1≤v) ↔ ∃! n : Nat, (n:ℝ)=v ∧ 0<n := by
  constructor
  · rintro ⟨⟨n,rfl⟩,h⟩
    have hn : 1≤n := by exact_mod_cast h
    exact ⟨n,⟨rfl,by omega⟩,fun y hy => by exact_mod_cast hy.1⟩
  · rintro ⟨n,⟨rfl,h⟩,_⟩
    exact ⟨⟨n,rfl⟩,by exact_mod_cast (show 1≤n by omega)⟩

def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Numeric p
  accepts := fun d => ∀ i s, 1≤d.duration i s
  feasible := fun d y => bits y ∧ candidateRows d (project y)
  observe := fun _ => project
  value := rawValue
  sense := .min

theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ => lift) (fun _ => project) rfl
  · intro d; rfl
  · intro d _ x hx
    have hp := project_lift x
    refine ⟨⟨lift_bits x,hp.symm ▸ (rowIff d x).mpr hx⟩,hp,?_⟩
    exact (score d (lift x)).trans (congrArg ((model p).value d) hp)
  · intro d _ y hy
    exact ⟨(rowIff d (project y)).mp hy.2,rfl,(score d y).symm⟩

#print axioms wholeCertificate
#print axioms lift_project
#print axioms durationDomain
end
end NativeSurgery
