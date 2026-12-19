import WholeReference
import NativeTransfer
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
open scoped BigOperators Classical
open WholeReference
open private maxVal bigM branch completed from WholeReference
namespace NativeClinic
noncomputable section

theorem finiteMax {n : ℕ} (f : Fin n → ℕ) (pos : 0<n) :
    (∃ i,maxVal f=f i) ∧ ∀ i,f i≤maxVal f := by
  classical
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ f ne
  have ex : ∃ m,(∃ i,m=f i) ∧ ∀ i,f i≤m := ⟨_,⟨m,rfl⟩,fun i=>hm i (Finset.mem_univ _)⟩
  exact Classical.epsilon_spec ex

def loadSum {p} (d : Input p) (s : S p) : ℕ := ∑ k,∑ n,d.duration s k n
def margin {p} (d : Input p) (m : ℝ) :=
  (1:ℝ) ≤ m ∧ (∀ n s, (d.normal n:ℝ)+loadSum d s ≤ m) ∧
  (m=1 ∨ ∃ n s,m=(d.normal n:ℝ)+loadSum d s)

theorem exactMargin {p} (d : Input p) (pos : 0<p.scenarios) (m : ℝ) : margin d m ↔ m=bigM d := by
  let a:=maxVal d.normal
  let b:=maxVal (loadSum d)
  obtain ⟨⟨i,hi⟩,hn⟩:=finiteMax d.normal (Nat.succ_pos _)
  obtain ⟨⟨w,hw⟩,hs⟩:=finiteMax (loadSum d) pos
  have calcM : bigM d = max 1 ((a:ℝ)+b) := by
    simp [bigM,a,b,loadSum,Nat.cast_max]
    rfl
  rw [calcM]
  have mx : ∀ j v, (d.normal j:ℝ)+loadSum d v ≤ (a:ℝ)+b := by
    intro j v; exact_mod_cast Nat.add_le_add (hn j) (hs v)
  have hit : (a:ℝ)+b=(d.normal i:ℝ)+loadSum d w := by dsimp [a,b]; rw [hi,hw]
  constructor
  · rintro ⟨floor,bd,eq|⟨j,v,e⟩⟩
    · apply le_antisymm
      · rw [eq]; exact le_max_left _ _
      · exact max_le floor (hit ▸ bd i w)
    · apply le_antisymm
      · rw [e]; exact (mx j v).trans (le_max_right _ _)
      · exact max_le floor (hit ▸ bd i w)
  · rintro rfl
    refine ⟨le_max_left _ _,fun j v=>(mx j v).trans (le_max_right _ _),?_⟩
    rcases le_total ((a:ℝ)+b) 1 with h|h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr ⟨i,w,(max_eq_right h).trans hit⟩

def select (u a b m : ℝ) (c : Bool) := a≤u ∧ b≤u ∧
  if c then u=a ∧ u≤b+m else u=b ∧ u≤a+m

theorem branches (u a b m : ℝ) (c : Bool) :
    select u a b m c ↔ branch u a b m c := by
  cases c <;> simp only [select,branch,Bool.false_eq_true,if_false,if_true,mul_zero,mul_one,sub_zero,sub_self,add_zero]
  all_goals constructor <;> rintro ⟨a₁,b₁,c₁,d₁⟩ <;> refine ⟨a₁,b₁,?_,?_⟩ <;> linarith

theorem ordered {n : ℕ} (f : Fin (n+1) → ℝ) :
    (∀ i j,i<j → f i≤f j) ↔ ∀ i : Fin n,f i.castSucc≤f i.succ := by
  rw [←Fin.monotone_iff_le_succ]
  constructor
  · intro h i j le
    rcases lt_or_eq_of_le le with lt|rfl
    · exact h _ _ lt
    · rfl
  · intro h i j lt; exact h lt.le

theorem neighborSum {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    (∑ i,∑ j,if i.val=j.val+1 then f i j else 0) = ∑ j : Fin n,f j.succ j.castSucc := by
  classical
  rw [Fin.sum_univ_succ]
  have base (j : Fin (n+1)) : (0 : Fin (n+1)).val ≠ j.val+1 := by simp
  simp only [base,if_false,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have edge (j : Fin (n+1)) : i.succ.val=j.val+1 ↔ j=i.castSucc := by
    constructor
    · intro h; apply Fin.ext; change j.val=i.val; change i.val+1=j.val+1 at h; omega
    · rintro rfl; rfl
  simp only [edge]
  simp

theorem padding {n : ℕ} (f : Fin n → Bool) : ∃! g : Fin (n+1)→Bool,
    g 0=false ∧ ∀ j,g j.succ=f j := by
  refine ⟨Fin.cases (motive := fun _ => Bool) false f,⟨rfl,fun _=>rfl⟩,?_⟩
  intro g h;funext i;refine Fin.cases ?_ (fun j=>?_) i
  · exact h.1
  · exact h.2 j

def rows {p} (d : Input p) (x : Plan p) (m : ℝ) :=
  x.appointment 0 0=0 ∧ (∀ k n,0≤x.appointment k n ∧ x.appointment k n≤d.normal n) ∧
  (∀ n (i j : K p), i<j → x.appointment i n≤x.appointment j n) ∧
  (∀ k (i j : N p), i<j → x.appointment k i≤x.appointment k j) ∧
  (∀ s k n,x.ready s k n≤x.start s k n ∧ x.available s k n≤x.start s k n ∧
    0≤x.start s k n ∧ 0≤x.ready s k n ∧ 0≤x.available s k n) ∧
  (∀ s k,x.ready s k 0=x.appointment k 0) ∧ (∀ s n,x.available s 0 n=x.appointment 0 n) ∧
  (∀ s k (j : Fin p.followingStations),select (x.ready s k j.succ) (x.appointment k j.succ)
    (completed d x s k j.castSucc) m (x.patientBranch s k j)) ∧
  (∀ s (j : Fin p.followingPatients) n,select (x.available s j.succ n) (x.appointment j.succ n)
    (completed d x s j.castSucc n) m (x.doctorBranch s j n)) ∧
  (∀ s n, d.normal n≤x.finish s n ∧ completed d x s (Fin.last _) n≤x.finish s n ∧ 0≤x.finish s n) ∧
  (∀ s k,x.wait s k=(∑ n,(x.start s k n-x.ready s k n)) ∧
    x.leisure s k=(∑ (i : N p),∑ j,if i.val=j.val+1 then x.ready s k i-completed d x s k j else 0) ∧
    0≤x.wait s k ∧ 0≤x.leisure s k) ∧
  (∀ s n,x.idle s n=(∑ k,(x.start s k n-x.available s k n)) ∧
    x.usable s n=(∑ (i : K p),∑ j,if i.val=j.val+1 then x.available s i n-completed d x s j n else 0) ∧
    x.overtime s n=x.finish s n-d.normal n ∧ 0≤x.idle s n ∧ 0≤x.usable s n ∧ 0≤x.overtime s n)

theorem rowIff {p} (d : Input p) (x : Plan p) : rows d x (bigM d) ↔ (model p).feasible d x := by
  unfold rows model
  simp only [branches,neighborSum]
  have pat : (∀ n (i j : K p),i<j → x.appointment i n≤x.appointment j n) ↔
      ∀ (i : Fin p.followingPatients) n,x.appointment i.castSucc n≤x.appointment i.succ n :=
    ⟨fun h i n=>(ordered (fun k=>x.appointment k n)).mp (h n) i,
     fun h n=>(ordered (fun k=>x.appointment k n)).mpr (fun i=>h i n)⟩
  have st : (∀ k (i j : N p),i<j → x.appointment k i≤x.appointment k j) ↔
      ∀ k (j : Fin p.followingStations),x.appointment k j.castSucc≤x.appointment k j.succ :=
    ⟨fun h k=>(ordered (x.appointment k)).mp (h k),fun h k=>(ordered (x.appointment k)).mpr (h k)⟩
  rw [pat,st]

def nativeAccept {p} (d : Input p) :=
  (0<p.scenarios) ∧ (∀ k,0≤d.waitRate k ∧ 0≤d.leisureRate k ∧ d.leisureRate k≤d.waitRate k) ∧
  (∀ n,0≤d.idleRate n ∧ 0≤d.usableRate n ∧ 0≤d.overtimeRate n ∧ d.usableRate n≤d.idleRate n) ∧ ∃ m,margin d m

theorem domain {p} (d : Input p) : (model p).accepts d ↔ nativeAccept d := by
  constructor
  · rintro ⟨n,w,s⟩
    refine ⟨n,?_,?_,⟨_,(exactMargin d n _).mpr rfl⟩⟩
    · intro k; exact ⟨(w k).1.trans (w k).2,w k⟩
    · intro i;obtain ⟨a,b,c⟩:=s i;exact ⟨a.trans b,a,c,b⟩
  · rintro ⟨n,w,s,_⟩
    exact ⟨n,fun k=>(w k).2,fun i=>⟨(s i).2.1,(s i).2.2.2,(s i).2.2.1⟩⟩

def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Plan p
  sense := .min
  accepts := nativeAccept
  feasible := fun d x=>∃ m,margin d m ∧ rows d x m
  observe := fun _ x=>x
  value := fun d x=>(∑ s, ((∑ k,(d.waitRate k*x.wait s k+d.leisureRate k*x.leisure s k))+
    ∑ n,(d.idleRate n*x.idle s n+d.usableRate n*x.usable s n+d.overtimeRate n*x.overtime s n)))/p.scenarios

theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x=>x) (fun _ x=>x) rfl domain
  · intro d hd x hx
    exact ⟨⟨_,(exactMargin d hd.1 _).mpr rfl,(rowIff d x).mpr hx⟩,rfl,rfl⟩
  · rintro d hd x ⟨m,hm,hx⟩
    rw [(exactMargin d hd.1 m).mp hm] at hx
    exact ⟨(rowIff d x).mp hx,rfl,rfl⟩

#print axioms wholeCertificate
#print axioms exactMargin
#print axioms neighborSum
#print axioms padding
#print axioms branches
#print axioms ordered

end
end NativeClinic
