import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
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
-- import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
open WholeReference Real
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {p : GParam}
def step (n : ℕ) := 2*π / n
theorem repeated (a : ℝ) (n : ℕ) : rotate (cos a) (sin a) n = (cos (n*a),sin (n*a)) := by
  induction n with
  | zero => simp [rotate]
  | succ n ih =>
    simp only [rotate,ih,Nat.cast_succ,add_mul,one_mul,Real.cos_add,Real.sin_add]
    exact Prod.ext rfl (add_comm _ _)


theorem uniqueStep {n : ℕ} {c s : ℝ} (h : polygonData n c s) :
    c = cos (step n) ∧ s = sin (step n) := by
  rcases h.2 with ⟨rfl,rfl,rfl⟩ | ⟨hn,hcs,hc,hs,hrep,hmax⟩
  · simp [step]
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have eh : (n:ℝ)*step n = 2*π := mul_div_cancel₀ _ (ne_of_gt np)
  have st : 0 < step n := div_pos (mul_pos (by norm_num) pi_pos) np
  have pu : step n ≤ π := (div_le_iff np).mpr (by nlinarith [pi_pos])
  have ac : 0 < arccos c := arccos_pos.mpr hc
  have cu : cos (arccos c) = c := cos_arccos (by nlinarith [sq_nonneg s]) hc.le
  have su : sin (arccos c) = s := by rw [sin_arccos,show 1-c^2 = s^2 by linarith,sqrt_sq hs]
  have eq : cos ((n:ℝ)*arccos c) = 1 := by
    have a := repeated (arccos c) n
    rw [cu,su,hrep] at a
    exact congrArg Prod.fst a.symm
  have lb : step n ≤ arccos c := by
    by_contra! lt
    have ul := mul_lt_mul_of_pos_left lt np
    rw [eh] at ul
    have pos := mul_pos np ac
    exact pos.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) ul).mp eq)
  have h₁ := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) pu st
  rw [cos_zero] at h₁
  have h₂ := hmax (cos (step n)) (sin (step n)) (cos_sq_add_sin_sq _) h₁
    (sin_nonneg_of_nonneg_of_le_pi st.le pu) (by rw [repeated,eh,cos_two_pi,sin_two_pi])
  have he : step n = arccos c := by
    apply le_antisymm lb
    by_contra! lt
    have hl := cos_lt_cos_of_nonneg_of_le_pi st.le (arccos_le_pi c) lt
    rw [cu] at hl
    exact hl.not_le h₂
  rw [he,cu,su]; simp

def phi (k j : Phase) := -2*π*((k.val+3-j.val)%3:ℕ)/3
theorem trigPhase (d : GInput p) (hd : (gold p).accepts d) (k j : Phase) :
    let q := (k.val+3-j.val)%3
    cos (phi k j) = (if q = 0 then 1 else -1/2) ∧
    sin (phi k j) = (if q = 0 then 0 else if q = 1 then -d.rootThree/2 else d.rootThree/2) := by
  have r : Real.sqrt 3 = d.rootThree := by rw [← hd.2.2.1,sqrt_sq hd.2.1]
  have a : cos (-2*π/3) = -1/2 ∧ sin (-2*π/3) = -(d.rootThree/2) := by
    rw [show -2*π/3 = -(π-π/3) by ring,cos_neg,sin_neg,cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three,r]
    constructor <;> ring
  have b : cos (-2*π*2/3) = -1/2 ∧ sin (-2*π*2/3) = d.rootThree/2 := by
    rw [show -2*π*2/3 = π-π/3-2*π by ring,cos_sub_two_pi,sin_sub_two_pi,cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three,r]
    constructor <;> ring
  have hv := Nat.mod_lt (k.val+3-j.val) (by decide : 0 < 3)
  have ha : (k.val+3-j.val)%3 = 0 ∨ (k.val+3-j.val)%3 = 1 ∨ (k.val+3-j.val)%3 = 2 := by omega
  rcases ha with h | h | h
  · simp [phi,h]
  · simpa only [phi,h,Nat.cast_one,mul_one,if_true,if_neg (by decide : (1:ℕ) ≠ 0),neg_div] using a
  · simpa only [phi,h,Nat.cast_ofNat,if_neg (by decide : (2:ℕ) ≠ 0),if_neg (by decide : (2:ℕ) ≠ 1)] using b


abbrev LocalEdges (p : GParam) := Fin p.cycles → Line p → Bool
def parallel (d : GInput p) (e f : Line p) :=
  (d.head e = d.head f ∧ d.tail e = d.tail f) ∨ (d.head e = d.tail f ∧ d.tail e = d.head f)
def everyCycle (d : GInput p) (x : State p) (q : LocalEdges p) :=
  ∀ c, (∑ e ∈ d.cycle c, bit (q c e)) ≤ ((d.cycle c).card : ℝ)-1 ∧
    ∀ e ∈ d.cycle c, ∀ f, parallel d e f → bit (x.active f) ≤ bit (q c e)
def common (d : GInput p) (x : State p) (e : Line p) := decide (∃ f, parallel d e f ∧ x.active f = true)
def compress (d : GInput p) (x : State p) : State p := {x with cycleEdge := common d x}
theorem cycleOk (d : GInput p) (x : State p) (q : LocalEdges p) (h : everyCycle d x q) :
    topology d (compress d x) := by
  intro c
  constructor
  · refine le_trans (Finset.sum_le_sum ?_) (h c).1
    intro e he
    by_cases a : ∃ f, parallel d e f ∧ x.active f = true
    · obtain ⟨f,b,t⟩ := a
      have m := (h c).2 e he f b
      have hx : common d x e = true := decide_eq_true ⟨f,b,t⟩
      rw [t] at m
      simpa only [compress,hx] using m
    · cases r : q c e <;> simp [compress,common,a,bit]
  · intro e he f b
    by_cases h : x.active f = true
    · have hx : common d x e = true := decide_eq_true ⟨f,b,h⟩
      simp [compress,hx,h]
    · cases z : common d x e <;> simp [compress,z,bit,h]

abbrev OtherEnd (p : GParam) := Line p → Phase → Axis → ℝ
def negative (x : State p) : OtherEnd p := fun e k a => -x.flow e k a
def thermalAt (n : ℕ) (m : ℕ) (P Q : ℝ) :=
  (sin (((m:ℝ)+1)*step n) - sin (m*step n)) * P - (cos (((m:ℝ)+1)*step n) - cos (m*step n)) * Q
def areaAt (d : GInput p) (x : State p) (e : Line p) (k : Phase) (m : ℕ) :=
  let u := rotate d.cosStep d.sinStep m
  let v := rotate d.cosStep d.sinStep (m+1)
  (v.2-u.2)*x.flow e k false - (v.1-u.1)*x.flow e k true
theorem twoEnds (d : GInput p) (hd : (gold p).accepts d) (x : State p) (e : Line p) (k : Phase) (m : ℕ) :
    box (-(d.sinStep*d.thermal e k)) (areaAt d x e k m) (d.sinStep*d.thermal e k) ↔
    thermalAt p.polygon m (x.flow e k false) (x.flow e k true) ≤ sin (step p.polygon)*d.thermal e k ∧
    thermalAt p.polygon m (negative x e k false) (negative x e k true) ≤ sin (step p.polygon)*d.thermal e k := by
  have a := uniqueStep hd.1
  simp only [areaAt,a.1,a.2,repeated,Nat.cast_succ,thermalAt,negative,box]
  constructor <;> rintro ⟨r,s⟩ <;> constructor <;> linarith

def dropAt (d : GInput p) (x : State p) (e : Line p) (k : Phase) : ℝ :=
  ∑ j ∈ d.linePhase e,
    ((2*(cos (phi k j)*d.resist e k j+sin (phi k j)*d.react e k j))*x.flow e j false -
    (2*(sin (phi k j)*d.resist e k j-cos (phi k j)*d.react e k j))*x.flow e j true)

theorem phasor (d : GInput p) (hd : (gold p).accepts d) (x : State p) (e : Line p) (k : Phase) :
    dropAt d x e k = voltageDrop d x e k := by
  unfold dropAt voltageDrop
  apply Finset.sum_congr rfl
  intro j _
  have z := trigPhase d hd k j
  rw [z.1,z.2]
  ring


def balances (d : GInput p) (x : State p) (other : OtherEnd p) : Prop :=
  (∀ i k a, (k ∉ d.busPhase i → x.served i k a = 0) ∧ (k ∈ d.busPhase i →
    box 0 (x.served i k a) (d.demand i k a) ∧
    (∑ g, if d.genBus g = i then x.generation g k a else 0) - x.served i k a =
    ∑ e, if d.head e = i then x.flow e k a else if d.tail e = i then other e k a else 0)) ∧
  (∀ g k a, (k ∉ d.genPhase g → x.generation g k a = 0) ∧ (k ∈ d.genPhase g →
    (a = false → 0 ≤ x.generation g k a) ∧ x.generation g k a ≤ d.cap g k a * bit (x.gen g) ∧
    x.generation g k a ≤ d.cap g k a * x.connected (d.genControl g))) ∧
  ∀ k a (criticalOnly : Bool), let use := fun i => k ∈ d.busPhase i ∧ (criticalOnly = false ∨ d.critical i = true)
    (if criticalOnly then d.criticalService else d.totalService) * (∑ i, if use i then d.demand i k a else 0)
      ≤ ∑ i, if use i then x.served i k a else 0

def electrical (d : GInput p) (x : State p) (other : OtherEnd p) : Prop :=
  (∀ i k, k ∈ d.busPhase i → box ((d.lowVolt i k)^2) (x.voltage i k) ((d.highVolt i k)^2)) ∧
  ∀ e k, (k ∉ d.linePhase e → ∀ a, x.flow e k a = 0) ∧ (k ∈ d.linePhase e →
    let i := d.head e
    let j := d.tail e
    let vm := max ((d.highVolt i k)^2-(d.lowVolt j k)^2) ((d.highVolt j k)^2-(d.lowVolt i k)^2)
    let openBound := vm*(1-bit (x.active e))
    box (-openBound) (x.voltage i k-x.voltage j k-dropAt d x e k) openBound ∧
    (∀ a, let f := x.flow e k a
          let b := bit (x.direction e a)
          let m := (∑ v, if k ∈ d.busPhase v then d.demand v k false else 0)*bit (x.active e)
          let total := ∑ r ∈ d.linePhase e, x.flow e r a
          box (-d.thermal e k*b) f (d.thermal e k*(1-b)) ∧ (box (-m) f m ∧ box (-m) (other e k a) m) ∧
          (d.transformer e = true →
            box (d.lowShare e*total+(d.highShare e-d.lowShare e)*b*total) ((d.linePhase e).card*f)
                (d.highShare e*total+(d.lowShare e-d.highShare e)*b*total))) ∧
    ∀ n : Fin p.polygon,
      thermalAt p.polygon n.val (x.flow e k false) (x.flow e k true) ≤ sin (step p.polygon)*d.thermal e k ∧
      thermalAt p.polygon n.val (other e k false) (other e k true) ≤ sin (step p.polygon)*d.thermal e k)

theorem reflectBound (m f : ℝ) : (box (-m) f m ∧ box (-m) (-f) m) ↔ box (-m) f m := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  exact ⟨neg_le_neg h.2,by linarith [h.1]⟩

theorem gridEq (d : GInput p) (hd : (gold p).accepts d) (x : State p) :
    electrical d x (negative x) ↔ physics d x := by
  unfold electrical physics
  refine and_congr Iff.rfl (forall_congr' fun e => forall_congr' fun k =>
    and_congr Iff.rfl (imp_congr_right fun hk => ?_))
  rw [phasor d hd x e k]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun a => ?_
    simp only [negative,reflectBound,add_mul]
  · exact forall_congr' fun n => (twoEnds d hd x e k n.val).symm

def reset (d : GInput p) (x : State p) : State p :=
  {x with voltage := fun i k => if k ∈ d.busPhase i then x.voltage i k else 0}
theorem resetPhysics (d : GInput p) (hd : (gold p).accepts d) (x : State p) (h : physics d x) :
    physics d (reset d x) := by
  constructor
  · intro i k hk; simpa only [reset,hk,if_true] using h.1 i k hk
  · intro e k
    refine ⟨(h.2 e k).1,?_⟩
    intro hk
    have aa := (hd.2.2.2.1 e).2.1 hk
    have bb := (hd.2.2.2.1 e).2.2.1 hk
    simp only [reset,aa,bb,if_true]
    exact (h.2 e k).2 hk


def project (d : GInput p) (b : Plan p) :=
  (∀ e, d.newEdge e = false → b.build e = false) ∧
  (∀ e, d.hardenable e = false → b.harden e = false) ∧
  (∀ e, d.newSwitch e = false → b.switch e = false) ∧
  (∀ g, d.newGen g = false → b.gen g = false)
def invoice (d : GInput p) (b : Plan p) :=
  (∑ e, if d.newEdge e then d.buildCost e * bit (b.build e) else 0) +
    (∑ e, if d.hardenable e then d.hardCost e * bit (b.harden e) else 0) +
    (∑ e, if d.newSwitch e then d.switchCost e * bit (b.switch e) else 0) +
    ∑ g, if d.newGen g then d.genCost g * bit (b.gen g) else 0

theorem bill (d : GInput p) (x : Decision p) (h : project d x.investment) :
    invoice d x.investment = (gold p).value d x := by
  have e1 : ∀ e, (if d.newEdge e then d.buildCost e * bit (x.investment.build e) else 0) =
      d.buildCost e * bit (x.investment.build e) := by
    intro e; cases z : d.newEdge e <;> simp [h.1 e,bit,z]
  have e2 : ∀ e, (if d.hardenable e then d.hardCost e * bit (x.investment.harden e) else 0) =
      d.hardCost e * bit (x.investment.harden e) := by
    intro e; cases z : d.hardenable e <;> simp [h.2.1 e,bit,z]
  have e3 : ∀ e, (if d.newSwitch e then d.switchCost e * bit (x.investment.switch e) else 0) =
      d.switchCost e * bit (x.investment.switch e) := by
    intro e; cases z : d.newSwitch e <;> simp [h.2.2.1 e,bit,z]
  have e4 : ∀ e, (if d.newGen e then d.genCost e * bit (x.investment.gen e) else 0) =
      d.genCost e * bit (x.investment.gen e) := by
    intro e; cases z : d.newGen e <;> simp [h.2.2.2 e,bit,z]
  simp only [invoice,e1,e2,e3,e4,← Finset.sum_add_distrib]
  rfl

structure Paper (p : GParam) where
  build : Plan p
  stages : Scenario p → State p
  cycles : Scenario p → LocalEdges p
  ends : Scenario p → OtherEnd p

def raw (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Paper p
  accepts := (gold p).accepts
  feasible := fun d y => project d y.build ∧ ∀ s,
    let v := y.stages s
    let f := y.ends s
    asset d y.build s v ∧ balances d v f ∧ control d v ∧ everyCycle d v (y.cycles s) ∧
      electrical d v f ∧ (∀ e k a, v.flow e k a + f e k a = 0) ∧
      (∀ i k, k ∉ d.busPhase i → v.voltage i k = 0)
  observe := fun _ y => y.build
  value := fun d y => invoice d y.build
  sense := .min

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (raw p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    let y : Paper p := ⟨x.investment,fun s => reset d (x.state s),fun s _ => (x.state s).cycleEdge,fun s => negative (x.state s)⟩
    have hp : project d x.investment := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
    refine ⟨y,⟨hp,?_⟩,rfl,bill d x hp⟩
    intro s
    obtain ⟨a,b,c,g,m⟩ := h.2.2.2.2 s
    refine ⟨a,b,c,g,(gridEq d hd _).mpr (resetPhysics d hd _ m),?_,?_⟩
    · intro e k r; exact add_right_neg _
    · intro i k h; exact if_neg h
  · intro d hd y h
    let z : Decision p := ⟨y.build,fun s => compress d (y.stages s)⟩
    refine ⟨z,⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,?_⟩,rfl,(bill d z h.1).symm⟩
    intro s
    obtain ⟨a,b,c,g,m,f,_⟩ := h.2 s
    have neg : y.ends s = negative (y.stages s) := by
      funext e k r; exact eq_neg_of_add_eq_zero_right (f e k r)
    rw [neg] at b m
    exact ⟨a,b,c,cycleOk d (y.stages s) _ g,(gridEq d hd _).mp m⟩

end
#print axioms uniqueStep
#print axioms trigPhase
#print axioms cycleOk
#print axioms twoEnds
#print axioms phasor
#print axioms gridEq
#print axioms resetPhysics
#print axioms bill
#print axioms fullClaim

#check fullClaim

#check uniqueStep
#check trigPhase
#check cycleOk
#check twoEnds
#check phasor
#check gridEq
#check resetPhysics
#check bill
#check fullClaim
