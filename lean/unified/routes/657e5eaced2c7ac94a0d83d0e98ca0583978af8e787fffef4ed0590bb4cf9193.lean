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
variable {p : GParam}

def noBack (d : GInput p) := (∀ u v t,d.directArc u v t = true → u < v) ∧
  ∀ i (u v : Station p) t (a b : Bool),u.val+1 = v.val →
    0 ≤ d.travel u t - d.acceleration i u * (1-bit a) - d.deceleration i v * (1-bit b)

abbrev Levels (p : GParam) := Scenario p → Station p → ℕ → ℝ
abbrev mid (v : Station p) := v.val > 0 ∧ v.val ≤ p.extraStations
def size {w : Scenario p} (r : Response p w) (i : Train p) (u : Station p) :=
  ((r.consist i u).val : ℝ)+1
def prevSize {w : Scenario p} (r : Response p w) (i : Train p) (v : Station p) :=
  ∑ u : Station p, if u.val+1=v.val then size r i u else 0
def dr {w : Scenario p} (r : Response p w) (u v : Station p) (t : Minute p) :=
  (r.direct u v t).elim (0:ℝ) (fun a => (a.val:ℝ)+1)
theorem drEq {w : Scenario p} (r : Response p w) (u v : Station p) (t : Minute p) :
    (directModules r u v t : ℝ) = dr r u v t := by
  unfold directModules dr
  cases r.direct u v t <;> simp [modules,Option.elim]
theorem previous {w : Scenario p} (r : Response p w) (i : Train p) (u v : Station p)
    (e : u.val+1=v.val) : prevSize r i v = size r i u := by
  unfold prevSize
  rw [Finset.sum_eq_single u]
  · exact if_pos e
  · exact fun j _ ne => if_neg (fun h => ne (Fin.ext (by omega)))
  · exact fun n => (n (Finset.mem_univ _)).elim
def soFar (n a : ℕ) (z : ℝ) := if a < n then z else 0
theorem advance (n a : ℕ) (z : ℝ) :
    soFar (n+1) a z = soFar n a z + if a=n then z else 0 := by
  unfold soFar
  split_ifs <;> first | omega | ring
def level (d : GInput p) (x : GPlan p) (w : Scenario p) (v : Station p) (n : ℕ) :=
  let r := x.response w
  (d.inventory v : ℝ) +
    (∑ i,soFar n (x.shared.arrival i v).val (prevSize r i v)) +
    (∑ u,∑ a,soFar n (a.val+d.directTime u v a) (dr r u v a)) -
    (∑ i,soFar n (x.shared.departure i v).val (size r i v)) -
    ∑ u,∑ a : Minute p,soFar n a.val (dr r v u a)

theorem beginLevel (d : GInput p) (x : GPlan p) (w : Scenario p) (v : Station p) :
    level d x w v 0 = (d.inventory v : ℝ) := by simp [level,soFar]

theorem levelStep (d : GInput p) (x : GPlan p) (w : Scenario p) (v : Station p) (t : Minute p) :
    level d x w v (t.val+1) = level d x w v t.val +
       ((∑ i,((if x.shared.arrival i v = t then prevSize (x.response w) i v else 0) -
          (if x.shared.departure i v = t then size (x.response w) i v else 0))) +
         (∑ u,∑ a : Minute p,if a.val+d.directTime u v a=t.val then dr (x.response w) u v a else 0) -
         ∑ u, dr (x.response w) v u t) := by
  have finEq (a : Minute p) : a.val = t.val ↔ a=t := Fin.ext_iff.symm
  simp only [level,advance,finEq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
     Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem levelEq (d : GInput p) (x : GPlan p) (w : Scenario p) (u v : Station p)
    (e : u.val+1=v.val) (t : Minute p) : (stock d x w u v t : ℝ) = level d x w v (t.val+1) := by
  have eq (a : Minute p) : a ≤ t ↔ a.val ≤ t.val := Iff.rfl
  have arrive (a b : ℕ) : a+1+b ≤ t.val+1 ↔ a+b ≤ t.val := by omega
  simp only [stock,clock,level,soFar,previous _ _ _ _ e,Int.cast_add,Int.cast_sub,Int.cast_sum,
    Int.cast_natCast,Int.cast_one,Int.cast_ite,Int.cast_zero,drEq,modules,Nat.cast_add,Nat.cast_one,
    Nat.lt_succ_iff,Nat.add_le_add_iff_right,arrive,eq,size]
  <;> rfl

theorem stockEq (d : GInput p) (x : GPlan p) (w : Scenario p) (u v : Station p)
    (e : u.val+1=v.val) (t : Minute p) :
    (0 ≤ stock d x w u v t ∧ stock d x w u v t ≤ d.inventoryLimit v) ↔
      (0 ≤ level d x w v (t.val+1) ∧ level d x w v (t.val+1) ≤ d.inventoryLimit v) := by
  rw [← levelEq d x w u v e t]
  exact_mod_cast Iff.rfl

theorem tracing (d : GInput p) (x : GPlan p) (w : Scenario p) (v : Station p)
    (y : ℕ → ℝ) (init : y 0 = d.inventory v)
    (step : ∀ t : Minute p, y (t.val+1) = y t.val +
       ((∑ i,((if x.shared.arrival i v = t then prevSize (x.response w) i v else 0) -
          (if x.shared.departure i v = t then size (x.response w) i v else 0))) +
         (∑ u,∑ a : Minute p,if a.val+d.directTime u v a=t.val then dr (x.response w) u v a else 0) -
         ∑ u, dr (x.response w) v u t)) :
    ∀ n : ℕ,n ≤ p.horizon → y n = level d x w v n := by
  intro n
  induction n with
  | zero => intro _;exact init.trans (beginLevel d x w v).symm
  | succ n ih =>
    intro h
    have a := step ⟨n,h⟩
    have b := levelStep d x w v ⟨n,h⟩
    dsimp only at a b
    rw [ih (by omega)] at a
    exact a.trans b.symm

theorem waitCalc (x : Timetable p) (v : Station p) (a : Sum (Train p) (Minute p)) (r : ℕ) :
    (∑ i, if a = .inl i then ((x.departure i v).val:ℝ)+1-r else 0) +
      (∑ t : Minute p, if a = .inr t then (t.val:ℝ)+1-r else 0) =
      (departs x v a:ℝ)-r := by
  cases a <;> simp [departs,clock]
theorem chosen (i j r : ℕ) :
    ((i:ℝ)-r ≥ (j:ℝ)-r+1) ↔ j < i := by
  have e : ((j:ℝ)+1 ≤ i) ↔ j<i := by exact_mod_cast (show j+1 ≤ i ↔ j<i from Iff.rfl)
  rw [← e]
  constructor <;> intro h <;> linarith
theorem clockEq (t : Minute p) : (clock t : ℝ) = (t.val:ℝ)+1 := by simp [clock]
theorem optionActive {X : Type} (a : Option X) : a.isSome = true ↔ a ≠ none := by
  cases a <;> simp

theorem fixedCapacity (d : GInput p) (x : GPlan p) (w : Scenario p) (i : Train p) (u : Station p) :
    ((∑ g, if (x.response w).service g = .inl i ∧ d.origin w g ≤ u ∧ u < d.destination w g
      then d.riders w g else 0) ≤ d.capacity * modules ((x.response w).consist i u)) ↔
      (if u.val=p.extraStations+1 then
          (∑ g, if d.origin w g ≤ u ∧ u < d.destination w g ∧ (x.response w).service g = .inl i
             then (d.riders w g:ℝ) else 0) = 0
       else (∑ g, if d.origin w g ≤ u ∧ u < d.destination w g ∧ (x.response w).service g = .inl i
             then (d.riders w g:ℝ) else 0) ≤ d.capacity * size (x.response w) i u) := by
  have le (a b : ℕ) : a ≤ b ↔ (a:ℝ) ≤ b := Nat.cast_le.symm
  rw [le]
  split
  · next h =>
    have z (g : Group p w) : ¬u < d.destination w g := by
      have l := (d.destination w g).isLt
      intro r
      change u.val < (d.destination w g).val at r
      omega
    simp [z]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_mul,modules,Nat.cast_add,
       Nat.cast_one,size,and_comm,and_left_comm,and_assoc]
theorem directCapacity (d : GInput p) (x : GPlan p) (w : Scenario p) (u v : Station p) (t : Minute p) :
    ((∑ g, if (x.response w).service g = .inr t ∧ d.origin w g = u ∧ d.destination w g = v
      then d.riders w g else 0) ≤ d.capacity * directModules (x.response w) u v t) ↔
      ((∑ g, if d.origin w g = u ∧ d.destination w g = v ∧ (x.response w).service g = .inr t
          then (d.riders w g:ℝ) else 0) ≤ d.capacity * dr (x.response w) u v t) := by
  have le (a b : ℕ) : a ≤ b ↔ (a:ℝ) ≤ b := Nat.cast_le.symm
  rw [le]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_mul,drEq,and_comm,and_left_comm,and_assoc]

theorem eligible (d : GInput p) (x : GPlan p) (w : Scenario p) (g : Group p w) :
    (available d x w g ((x.response w).service g) ∧ ∀ a,available d x w g a → a ≠ (x.response w).service g →
       departs x.shared (d.origin w g) ((x.response w).service g) < departs x.shared (d.origin w g) a) ↔
    (∀ a, ((x.response w).service g = a → available d x w g a) ∧
      (available d x w g a ∧ ¬(x.response w).service g = a →
      (departs x.shared (d.origin w g) a : ℝ)-d.arrives w g ≥
        (departs x.shared (d.origin w g) ((x.response w).service g):ℝ)-d.arrives w g+1)) := by
  simp only [chosen]
  constructor
  · rintro ⟨a,b⟩ y
    exact ⟨fun h => h ▸ a,fun h => b y h.1 (Ne.symm h.2)⟩
  · intro h
    exact ⟨(h _).1 rfl,fun a y z => (h a).2 ⟨y,Ne.symm z⟩⟩

theorem arrives (r : ℕ) (t : Minute p) :
    r ≤ clock t ↔ (t.val:ℝ)+1 ≥ (r:ℝ) := by
  rw [← clockEq]
  exact Nat.cast_le.symm

theorem startTime (d : GInput p) (x : GPlan p) (i : Train p) :
    (d.adjustmentLow i ≤ (clock (x.shared.arrival i 0) : ℤ)-d.baseline i ∧
     (clock (x.shared.arrival i 0) : ℤ)-d.baseline i ≤ d.adjustmentHigh i) ↔
    (((x.shared.arrival i 0).val:ℝ)+1-d.baseline i ≥ d.adjustmentLow i ∧
     ((x.shared.arrival i 0).val:ℝ)+1-d.baseline i ≤ d.adjustmentHigh i) := by
  rw [← clockEq]
  exact_mod_cast Iff.rfl

theorem forward (d : GInput p) (hd : noBack d) (x : GPlan p) (h : (gold p).feasible d x) :
    (submitted p).feasible d (x,level d x) := by
  obtain ⟨⟨start,dwell,journey,gap⟩,ok⟩ := h
  dsimp only [submitted]
  simp only [waitCalc]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun w i u => (fixedCapacity d x w i u).mp ((ok w).2.2.1 i u),
     fun w u v t => (directCapacity d x w u v t).mp ((ok w).2.2.2.1 u v t),
     fun w v _ => beginLevel d x w v,?_⟩
  · intro i v
    obtain ⟨a,b,c,e⟩ := start i
    constructor
    · rintro (z|z)
      · exact (show (0:Station p) = v from Fin.ext z.symm) ▸ c
      · exact (show Fin.last (p.extraStations+1) = v from Fin.ext z.symm) ▸ e
    · intro z
      have eq : v = 0 := Fin.ext z
      subst v
      exact (startTime d x i).mp ⟨a,b⟩
  · intro i v
    obtain ⟨a,b,c⟩ := dwell i v
    simpa only [clockEq,ge_iff_le,bit] using And.intro (And.intro b c) a
  · intro i j v e
    have z := gap i j v e.symm
    rw [clockEq,clockEq] at z
    linarith
  · intro i u v e
    have z := journey i u v e.symm
    simp only [clockEq,bit] at z
    have nz := hd.2 i u v (x.shared.departure i u) (x.shared.stops i u) (x.shared.stops i v) e.symm
    unfold bit at nz
    constructor <;> linarith
  · intro w u v t q
    exact ((ok w).1 u v t ((optionActive _).mpr q)).1
  · intro w g i
    have c := (eligible d x w g).mp ((ok w).2.1 g) (.inl i)
    simpa only [available,arrives,departs,clockEq] using c
  · intro w g t
    have c := (eligible d x w g).mp ((ok w).2.1 g) (.inr t)
    simpa only [available,arrives,departs,clockEq,optionActive] using c
  · intro w v t hv
    let u : Station p := ⟨v.val-1,by omega⟩
    have e : u.val+1=v.val := by dsimp [u];omega
    exact ⟨levelStep d x w v t,(stockEq d x w u v e t).mp ((ok w).2.2.2.2 u v t e (by omega))⟩

theorem backward (d : GInput p) (hd : noBack d) (x : GPlan p) (y : Levels p)
    (h : (submitted p).feasible d (x,y)) : (gold p).feasible d x := by
  dsimp only [submitted] at h
  simp only [waitCalc] at h
  obtain ⟨start,dwell,gap,journey,arcs,fixed,direct,cap,dCap,init,steps⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨a,b⟩ := (startTime d x i).mpr ((start i 0).2 rfl)
    exact ⟨a,b,(start i 0).1 (.inl rfl),(start i _).1 (.inr rfl)⟩
  · intro i v
    obtain ⟨⟨a,b⟩,c⟩ := dwell i v
    simpa only [clockEq,ge_iff_le,bit] using And.intro c (And.intro a b)
  · intro i u v e
    have z := (journey i u v e.symm).2
    simp only [clockEq,bit]
    linarith
  · intro i j v e
    have z := gap i j v e.symm
    rw [clockEq,clockEq]
    linarith
  · intro w
    refine ⟨?_,?_,fun i u => (fixedCapacity d x w i u).mpr (cap w i u),
      fun u v t => (directCapacity d x w u v t).mpr (dCap w u v t),?_⟩
    · intro u v t e
      have a := arcs w u v t ((optionActive _).mp e)
      exact ⟨a,hd.1 u v t a⟩
    · intro g
      apply (eligible d x w g).mpr
      intro a
      cases a with
      | inl i => simpa only [available,arrives,departs,clockEq] using fixed w g i
      | inr t => simpa only [available,arrives,departs,clockEq,optionActive] using direct w g t
    · intro u v t e hv
      have m : v.val>0 ∧ v.val ≤ p.extraStations := by omega
      have s := tracing d x w v (y w v) (init w v m) (fun i => (steps w v i m).1)
      apply (stockEq d x w u v e t).mpr
      rw [← s _ t.isLt]
      exact (steps w v t m).2

theorem opt {A : Type} (z : Option A) (f : A → ℝ) : (z.map f).getD 0 = z.elim 0 f := by
  cases z <;> rfl
theorem costEq (d : GInput p) (x : GPlan p) (y : Levels p) :
    (gold p).value d x = (submitted p).value d (x,y) := by
  dsimp only [gold,model,submitted,cost,passengerCost]
  simp only [waitCalc,opt]
  apply Finset.sum_congr rfl
  intro w _
  apply congrArg (d.probability w * ·)
  apply congrArg₂ (·+·) _ rfl
  apply congrArg (d.passengerWeight*d.timeValue* ·)
  apply Finset.sum_congr rfl
  intro g _
  cases (x.response w).service g <;> simp [clockEq]

def scope (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ noBack d}
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (scope p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨(x,level d x),forward d hd.2 x h,rfl,(costEq d x _).symm⟩
  · intro d hd x h
    exact ⟨x.1,backward d hd.2 x.1 x.2 h,rfl,costEq d x.1 x.2⟩

-- Archived inputs have strictly positive DRT travel (v-u)r and zero
-- acceleration/deceleration credits. These imply both earlier conditions.
def geometry (d : GInput p) :=
  ∀ u v t, d.directArc u v t = true →
    ∃ r : ℝ, 0 ≤ r ∧ (d.directTime u v t : ℝ) = ((v.val:ℝ)-u.val)*r
theorem ordered (d : GInput p) (hd : (gold p).accepts d) (ha : geometry d) :
    ∀ u v t, d.directArc u v t = true → u < v := by
  intro u v t h
  obtain ⟨r,hr,ht⟩ := ha u v t h
  have hv : 0 < (d.directTime u v t : ℝ) := by exact_mod_cast hd.2.2.2.2 u v t h
  rw [ht] at hv
  by_contra! he
  have le : (v.val:ℝ)-u.val ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (show v.val ≤ u.val from he))
  exact (mul_nonpos_of_nonpos_of_nonneg le hr).not_lt hv
def archive (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ geometry d ∧
    (∀ i u, d.acceleration i u = 0 ∧ d.deceleration i u = 0) ∧ ∀ u t, 0 ≤ d.travel u t}
theorem archivedDomain (p : GParam) : PlanGraph.Equivalent (archive p) (submitted p) := by
  refine ⟨rfl,?_⟩
  rintro d ⟨hd,ha,zero,tt⟩
  have hh : noBack d := by
    refine ⟨ordered d hd ha,?_⟩
    intro i u v t a b _
    simpa [(zero i u).1,(zero i v).2] using tt u t
  exact (fullClaim p).2 d ⟨hd,hh⟩
-- In the more general statement only a segment actually operated must have
-- nonnegative runtime. No restriction on savings at unrealized stops or times.
def chronological (x : GPlan p) :=
  ∀ (i : Train p) (u v : Station p),u.val+1=v.val →
    (clock (x.shared.departure i u) : ℝ) ≤ clock (x.shared.arrival i v)
theorem actualForward (d : GInput p) (x : GPlan p) (hc : chronological x) (h : (gold p).feasible d x) :
    (submitted p).feasible d (x,level d x) := by
  obtain ⟨⟨start,dwell,journey,gap⟩,ok⟩ := h
  dsimp only [submitted]
  simp only [waitCalc]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun w i u => (fixedCapacity d x w i u).mp ((ok w).2.2.1 i u),
     fun w u v t => (directCapacity d x w u v t).mp ((ok w).2.2.2.1 u v t),
     fun w v _ => beginLevel d x w v,?_⟩
  · intro i v
    obtain ⟨a,b,c,e⟩ := start i
    constructor
    · rintro (z|z)
      · exact (show (0:Station p) = v from Fin.ext z.symm) ▸ c
      · exact (show Fin.last (p.extraStations+1) = v from Fin.ext z.symm) ▸ e
    · intro z
      have eq : v = 0 := Fin.ext z
      subst v
      exact (startTime d x i).mp ⟨a,b⟩
  · intro i v
    obtain ⟨a,b,c⟩ := dwell i v
    simpa only [clockEq,ge_iff_le,bit] using And.intro (And.intro b c) a
  · intro i j v e
    have z := gap i j v e.symm
    rw [clockEq,clockEq] at z
    linarith
  · intro i u v e
    have z := journey i u v e.symm
    simp only [clockEq,bit] at z
    have nz := hc i u v e.symm
    rw [clockEq,clockEq] at nz
    constructor <;> linarith
  · intro w u v t q
    exact ((ok w).1 u v t ((optionActive _).mpr q)).1
  · intro w g i
    have c := (eligible d x w g).mp ((ok w).2.1 g) (.inl i)
    simpa only [available,arrives,departs,clockEq] using c
  · intro w g t
    have c := (eligible d x w g).mp ((ok w).2.1 g) (.inr t)
    simpa only [available,arrives,departs,clockEq,optionActive] using c
  · intro w v t hv
    let u : Station p := ⟨v.val-1,by omega⟩
    have e : u.val+1=v.val := by dsimp [u];omega
    exact ⟨levelStep d x w v t,(stockEq d x w u v e t).mp ((ok w).2.2.2.2 u v t e (by omega))⟩

theorem actualBackward (d : GInput p) (hd : ∀ u v t,d.directArc u v t = true → u < v) (x : GPlan p) (y : Levels p)
    (h : (submitted p).feasible d (x,y)) : (gold p).feasible d x := by
  dsimp only [submitted] at h
  simp only [waitCalc] at h
  obtain ⟨start,dwell,gap,journey,arcs,fixed,direct,cap,dCap,init,steps⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨a,b⟩ := (startTime d x i).mpr ((start i 0).2 rfl)
    exact ⟨a,b,(start i 0).1 (.inl rfl),(start i _).1 (.inr rfl)⟩
  · intro i v
    obtain ⟨⟨a,b⟩,c⟩ := dwell i v
    simpa only [clockEq,ge_iff_le,bit] using And.intro c (And.intro a b)
  · intro i u v e
    have z := (journey i u v e.symm).2
    simp only [clockEq,bit]
    linarith
  · intro i j v e
    have z := gap i j v e.symm
    rw [clockEq,clockEq]
    linarith
  · intro w
    refine ⟨?_,?_,fun i u => (fixedCapacity d x w i u).mpr (cap w i u),
      fun u v t => (directCapacity d x w u v t).mpr (dCap w u v t),?_⟩
    · intro u v t e
      have a := arcs w u v t ((optionActive _).mp e)
      exact ⟨a,hd u v t a⟩
    · intro g
      apply (eligible d x w g).mpr
      intro a
      cases a with
      | inl i => simpa only [available,arrives,departs,clockEq] using fixed w g i
      | inr t => simpa only [available,arrives,departs,clockEq,optionActive] using direct w g t
    · intro u v t e hv
      have m : v.val>0 ∧ v.val ≤ p.extraStations := by omega
      have s := tracing d x w v (y w v) (init w v m) (fun i => (steps w v i m).1)
      apply (stockEq d x w u v e t).mpr
      rw [← s _ t.isLt]
      exact (steps w v t m).2


def timetable (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ ∀ u v t,d.directArc u v t = true → u < v, feasible := fun d x => (gold p).feasible d x ∧ chronological x}
theorem operational (p : GParam) : PlanGraph.Equivalent (timetable p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨(x,level d x),actualForward d x h.2 h.1,rfl,(costEq d x _).symm⟩
  · intro d hd x h
    refine ⟨x.1,⟨actualBackward d hd.2 x.1 x.2 h,?_⟩,rfl,costEq d x.1 x.2⟩
    intro i u v e
    have hq := h.2.2.2.1 i u v e.symm
    rw [clockEq,clockEq]
    linarith only [hq.1,hq.2]

end
#print axioms archivedDomain
#print axioms operational
#print axioms levelStep
#print axioms stockEq
#print axioms tracing
#print axioms forward
#print axioms backward
#print axioms costEq
#print axioms fullClaim




#check fullClaim

#check archivedDomain
#check operational
#check levelStep
#check stockEq
#check tracing
#check forward
#check backward
#check costEq
#check fullClaim
