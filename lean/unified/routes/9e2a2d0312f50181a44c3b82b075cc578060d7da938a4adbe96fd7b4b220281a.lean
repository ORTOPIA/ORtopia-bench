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
open WholeReference
open scoped BigOperators
set_option maxHeartbeats 5800000
namespace Rail
abbrev Train (p : GParam) := Fin (p.extraTrains+1)
abbrev M (p : GParam) := Station → Train p → ℝ
abbrev Y (p : GParam) := GPlan p × M p × M p × M p × M p × M p × M p × M p × M p × M p
variable {p : GParam} (d : GInput p) (x : State p)
def phys := ∀ s a,0 ≤ d.lower s a
def gain (s : Station) (j : Train p) := outbound (fun i => d.acceleration i (x.level i j)) s
def loss (s : Station) (j : Train p) := inbound (fun i => d.deceleration i (x.level i j)) s
def pack (w : M p) : Y p := (x.toPlan,x.arrive,x.onboard,x.left,traction d x,braking d x,gain d x,loss d x,x.energyAfter,w)
def boarding (s : Station) (j : Train p) := min (waitingBefore d x s j) (1200 - incoming x s j + alight d x s j)
def gears := ∀ s j,d.lower s (x.level s j) ≤ run d x s j ∧
   ∀ a,d.lower s a ≤ run d x s j → a ≤ x.level s j
theorem ps {n : Nat} (f : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    (∑ t : Fin (n+1), if t.val+1=j.val then f t else 0) = previousTrain f 0 j := by
  induction j using Fin.cases with
  | zero => simp [previousTrain]
  | succ i =>
    rw [Finset.sum_eq_single i.castSucc]
    · simp [previousTrain]
    · intro b _ ne;exact if_neg (fun e => ne (Fin.ext (by simpa using e)))
    · simp
theorem pt {n : Nat} (f : Fin (n+1) → ℝ) (b : ℝ) (j : Fin (n+1)) :
    (if j.val=0 then b else previousTrain f 0 j) = previousTrain f b j := by
  induction j using Fin.cases <;> simp [previousTrain]
theorem recd (s : Station) (j : Train p) :
   (∑ t : Station,∑ k,if s.val+t.val=9 then x.transfer t k j else 0) = received x s j := by
  rw [Finset.sum_eq_single (opposite s)]
  · simp [received,show s.val+(opposite s).val=9 by simp [opposite];omega]
  · intro t _ ne
    have no : s.val+t.val≠9 := fun e => ne (Fin.ext (by simp [opposite];omega))
    simp [no]
  · simp
theorem aux (s : Station) (j : Train p) :
  (∑ i : SectionIdx,if i.succ=s then (50+(11:ℝ)/100*x.onboard i.castSucc j)*
      (x.arrive s j-x.arrive i.castSucc j)/3600 else 0) = auxiliary x s j := by
  induction s using Fin.cases with
  | zero => simp [auxiliary,show ∀ i : SectionIdx,i.succ≠0 from by decide]
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [auxiliary,show (11:ℝ)/100=0.11 by norm_num]
    · intro b _ ne;simp [ne]
    · simp
theorem nnAux (ok : phys d) (t : timetable d x) (q : passengers d x) (s : Station) (j : Train p) :
    0 ≤ auxiliary x s j := by
  induction s using Fin.cases with
  | zero => simp [auxiliary]
  | succ i =>
    simp only [auxiliary,Fin.cases_succ]
    have e := t.2.1 i j
    have r := (ok i _).trans e.2.2.2.1
    have dw := (t.2.2.2 i.castSucc j).2.2.1
    have b := (q i.castSucc j).2.2.2.1
    have a : 0 ≤ x.arrive i.succ j - x.arrive i.castSucc j := by rw [e.1,depart];linarith
    exact div_nonneg (mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) b)) a) (by norm_num)
theorem energy (h : (∀ s j,(0 ≤ x.energyAfter s j ∧ x.energyAfter s j ≤ 500))) (s : Station) (j : Train p) :
  (0 ≤ stored x s j ∧ stored x s j ≤ 500) ∧ 0 ≤ saved d x s j ∧ 0 ≤ taken d x s j := by
  have b : 0 ≤ stored x s j ∧ stored x s j ≤ 500 := by
    induction j using Fin.cases with
    | zero => norm_num [stored,previousTrain]
    | succ i => simpa [stored,previousTrain] using h s i.castSucc
  have z : 0 ≤ saved d x s j :=
    le_min (mul_nonneg (by norm_num) (le_max_left _ _)) (sub_nonneg.mpr b.2)
  exact ⟨b,z,le_min (mul_nonneg (by norm_num) (add_nonneg b.1 z)) (le_max_left _ _)⟩
theorem same (s t : Station) (h : s.val+t.val=9) : t=opposite s := by
  apply Fin.ext;simp [opposite];omega
theorem overlapEq (s : Station) (j k : Train p) :
    500 * max (min (x.arrive s j) (depart d x (opposite s) k+gain d x (opposite s) k) -
        max (x.arrive s j-loss d x s j) (depart d x (opposite s) k)) 0/3600 =
      500/3600 * overlap d x s j k := by
  unfold overlap
  dsimp only [gain,loss]
  rw [max_comm _ 0];ring
theorem decomp (y : Y p) (h : (submitted p).feasible d y) :
    ∃ x : State p, ∃ w : M p, y=pack d x w ∧ x.board=boarding d x ∧ gears d x := by
  obtain ⟨u,a,b,c,t,r,m,n,e,w⟩ := y
  dsimp only [submitted] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,g,k,_⟩ := h
  let L := fun i j => Classical.choose (g i j)
  have law := fun i j => Classical.choose_spec (g i j)
  let y : State p := ⟨u,a,b,c,c,L,e⟩
  let z : State p := {y with board:=boarding d y}
  have t1 : t=traction d z := by
    funext s j
    induction s using Fin.lastCases with
    | last => exact (k j).2.2.1
    | cast i =>
      have h := (law i j).2.1
      change t i.castSucc j = (200+75/1000*b i.castSucc j)*d.tractionCoef i (L i j) at h
      rw [show (75:ℝ)/1000=0.075 by norm_num] at h
      unfold traction outbound
      rw [dif_pos (show i.castSucc.val < 9 from i.isLt)]
      exact h
  have t2 : r=braking d z := by
    funext s j
    induction s using Fin.cases with
    | zero => exact (k j).1
    | succ i =>
      have h := (law i j).2.2.1
      change r i.succ j = (200+75/1000*b i.castSucc j)*d.brakeCoef i (L i j) at h
      rw [show (75:ℝ)/1000=0.075 by norm_num] at h
      exact h
  have t3 : m=gain d z := by
    funext s j
    induction s using Fin.lastCases with
    | last => exact (k j).2.2.2
    | cast i =>
      unfold gain outbound
      rw [dif_pos (show i.castSucc.val < 9 from i.isLt)]
      exact (law i j).2.2.2.1
  have t4 : n=loss d z := by
    funext s j;induction s using Fin.cases with
    | zero => exact (k j).2.1
    | succ i => exact (law i j).2.2.2.2
  refine ⟨z,w,?_,rfl,fun i j => (law i j).1⟩
  change (u,a,b,c,t,r,m,n,e,w)=(u,a,b,c,traction d z,braking d z,gain d z,loss d z,e,w)
  rw [t1,t2,t3,t4]
theorem flag (n : ℕ) (u : ℝ) : (if n ≠ 0 then u*u else 0) = (if n=0 then 0 else u^2) := by
  by_cases e : n=0 <;> simp [e,pow_two]
theorem cost : (submitted p).value d (pack d x (taken d x)) = (gold p).value d x := by
  dsimp only [submitted,gold,WholeReference.model,pack]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    have eq : (fun t => x.arrive i t + (d.plannedDwell i t + x.dwellControl i t + d.dwellNoise i t)) = depart d x i := rfl
    simp only [flag,ps,pt,aux,recd,gap,eq]
    simp only [depart,dwell]
    ring
  · simp only [pow_two];ring
theorem packed (w : M p) (bd : x.board=boarding d x) (gg : gears d x) (ok : phys d) :
    (submitted p).feasible d (pack d x w) ↔ (gold p).feasible d x ∧ w=taken d x := by
  dsimp only [submitted,pack]
  have pi (s : Station) (j : Train p) : (∑ i : Station, if i.val + 1 = s.val then x.onboard i j else 0) = incoming x s j :=
    ps (n:=9) (fun i => x.onboard i j) s
  have mb (s : Station) (j : Train p) : max (braking d x s j - (∑ k,x.transfer s j k) / 0.7) 0 =
     max 0 (braking d x s j - sent x s j / 0.7) := max_comm _ _
  have mt (s : Station) (j : Train p) : max (traction d x s j - received x s j) 0 =
     max 0 (traction d x s j - received x s j) := max_comm _ _
  simp only [abs_le,pi,ps,pt,recd,show (7:ℝ)/10=0.7 by norm_num,show (3:ℝ)/100=0.03 by norm_num,
     show (9:ℝ)/10=0.9 by norm_num,show (75:ℝ)/1000=0.075 by norm_num,mb,mt]
  constructor
  · rintro ⟨ar,ad,u,f,n,h,pax,lim,dw,_,_,o,en,st,b⟩
    have t : timetable d x := ⟨f,fun i j => ⟨n i j,(ar i j).1,(ar i j).2,gg i j⟩,
      fun j => u 4 j rfl,fun i j => ⟨(ad i j).1,(ad i j).2,(max_le_iff.mp (dw i j)).1,h i j⟩⟩
    have q : passengers d x := by
      intro i j
      dsimp only
      rw [bd]
      obtain ⟨⟨b1,b2⟩,b3,b4,b5,b6⟩ := lim i j
      exact ⟨rfl,(pax i j).1,(pax i j).2,b1,b2,b5,b3,b4,b6,(max_le_iff.mp (dw i j)).2⟩
    have eq : w=taken d x := funext fun i => funext fun j => (st i j).1
    subst w
    refine ⟨⟨t,q,?_,?_⟩,rfl⟩
    · intro i j k
      have l := o i (opposite i) j k (by simp [opposite];omega)
      rw [← overlapEq];exact l
    · intro i j
      have e := energy d x (fun s k => (b s k).2.2) i j
      exact ⟨(en i j).1.2,(en i j).2.2,(st i j).2,(b i j).2.2.1,(b i j).2.2.2,
        e.2.1,e.2.2,(b i j).2.1.1,(b i j).2.1.2,nnAux d x ok t q i j⟩
  · rintro ⟨⟨t,q,o,en⟩,rfl⟩
    refine ⟨fun i j => ⟨(t.2.1 i j).2.1,(t.2.1 i j).2.2.1⟩,
      fun i j => ⟨(t.2.2.2 i j).1,(t.2.2.2 i j).2.1⟩,?_,t.1,fun i j => (t.2.1 i j).1,
      fun i j => (t.2.2.2 i j).2.2.2,?_,?_,?_,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
    · intro i j e
      have h : i=4 := Fin.ext e
      subst i;exact t.2.2.1 j
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h;exact ⟨h.2.1,h.2.2.1⟩
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h
      obtain ⟨_,_,_,a,b,c,e,f,g,_⟩ := h
      exact ⟨⟨a,b⟩,e,f,c,g⟩
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h
      exact max_le (t.2.2.2 i j).2.2.1 h.2.2.2.2.2.2.2.2.2
    · intro i j
      refine ⟨x.level i j,gg i j,?_,rfl,?_,rfl⟩
      · unfold traction outbound;rw [dif_pos (show i.castSucc.val<9 from i.isLt)];rfl
      · unfold gain outbound;rw [dif_pos (show i.castSucc.val<9 from i.isLt)];rfl
    · intro i v j k e
      have he := same i v e;subst v
      have h := o i j k;rw [← overlapEq] at h;exact h
    · intro i j
      exact ⟨⟨Finset.sum_nonneg (fun k _ => (o i j k).1),(en i j).1⟩,
        Finset.sum_nonneg (fun k _ => (o (opposite i) k j).1),(en i j).2.1⟩
    · intro i j;exact ⟨rfl,(en i j).2.2.1⟩
    · intro i j
      have z := energy d x (fun s k => ⟨(en s k).2.2.2.1,(en s k).2.2.2.2.1⟩) i j
      obtain ⟨_,_,_,a,b,_,_,c,e,_⟩ := en i j
      exact ⟨z.1,⟨c,e⟩,a,b⟩
def actual (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ phys d}
theorem fullClaim : ∀ p, PlanGraph.Equivalent (actual p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have b : x.board=boarding d x := funext fun i => funext fun j => (h.2.1 i j).1
    have g : gears d x := fun i j => (h.1.2.1 i j).2.2.2
    exact ⟨pack d x (taken d x),(packed d x _ b g hd.2).mpr ⟨h,rfl⟩,rfl,cost d x⟩
  · intro d hd y h
    obtain ⟨x,w,rfl,b,g⟩ := decomp d y h
    obtain ⟨a,rfl⟩ := (packed d x w b g hd.2).mp h
    exact ⟨x,a,rfl,(cost d x).symm⟩
end Rail
end
#print axioms Rail.fullClaim

#check Rail.fullClaim
