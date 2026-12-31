import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace OnlineOnly
open WholeReference ModelJudge Classical
open private isOnline between comp network controls penalty from WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500
variable {p : Parameter} (d : Input p) (x : Plan p)

def serving (n : N p) (k : K p) := ∃ g, d.genBus g=n ∧ d.onlineGen g k=true

/-- The manuscript only provides these fields where the equipment
    exists (L12-13, L28, L32-34). Leave all online fields unchanged. -/
def publish : Plan p :=
  { x with
    voltageDeviation := fun n k b => if serving d n k then x.voltageDeviation n k b else 0
    genDeviation := fun g k b => if d.onlineGen g k then x.genDeviation g k b else 0
    overload := fun e b s => if isOnline (d.onlineLine e) s then x.overload e b s else 0 }

theorem live (f : K p → Bool) (s : S p) :
    (s = none ∨ ∃ k, s=some k ∧ f k=true) ↔ isOnline f s = true := by
  cases s <;> simp [isOnline]
theorem emergency (s : S p) :
    (if s=none then false else true) = s.isSome := by
  cases s <;> simp

theorem farEnd (g b i j a : ℝ) :
    j*i*(g*Real.cos (-a)+b*Real.sin (-a)) = i*j*(g*Real.cos a-b*Real.sin a) ∧
    j*i*(b*Real.cos (-a)-g*Real.sin (-a)) = i*j*(b*Real.cos a+g*Real.sin a) := by
  rw [Real.cos_neg,Real.sin_neg]
  constructor <;> ring

theorem scale (a q t : ℝ) :
    Real.sqrt (a^2+q^2) ≤ t ↔ 0 ≤ t ∧ a^2+q^2 ≤ t^2 := by
  rw [Real.sqrt_le_iff,and_comm]

theorem zeroControls (h : controls d x) (g : G p) (s : S p)
    (off : ¬ isOnline (d.onlineGen g) s = true) (q : Bool) :
    x.generation g s q = 0 := by simpa [off] using h.1 g s q

theorem zeroNetwork (h : network d x) (e : E p) (s : S p)
    (off : ¬ isOnline (d.onlineLine e) s = true) (side q : Bool) :
    x.flow e side s q = 0 := by
  have h' := h.1 e side s
  rw [if_neg off] at h'
  cases q
  · exact h'.1
  · exact h'.2.1

theorem buses
    (gzero : ∀ g s, ¬ isOnline (d.onlineGen g) s = true → ∀ q, x.generation g s q = 0)
    (ezero : ∀ e s, ¬ isOnline (d.onlineLine e) s = true → ∀ side q, x.flow e side s q = 0)
    (s : S p) (n : N p) (q : Bool) :
    (∑ g : G p, if d.genBus g=n ∧ isOnline (d.onlineGen g) s=true then x.generation g s q else 0) =
      (∑ g : G p, if d.genBus g=n then x.generation g s q else 0) ∧
    (∑ e : E p, if isOnline (d.onlineLine e) s=true then
      (∑ side : Bool, if d.endpoint e side=n then x.flow e side s q else 0) else 0) =
      (∑ e : E p, ∑ side : Bool, if d.endpoint e side=n then x.flow e side s q else 0) := by
  constructor
  · apply Finset.sum_congr rfl
    intro g _
    by_cases h : isOnline (d.onlineGen g) s=true
    · simp [h]
    · simp [h,gzero g s h]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : isOnline (d.onlineLine e) s=true
    · simp [h]
    · simp [h,ezero e s h]

theorem forward (h : (submitted p).feasible d x) :
    (model p).feasible d (publish d x) := by
  obtain ⟨vol,ref,gen,sh,line,ovr,act,react,vctrl,gctrl⟩ := h
  simp only [live,emergency] at vol gen line ovr act react
  have ctrl : controls d (publish d x) := by
    refine ⟨fun g s q => gen s g q, ?_, ?_⟩
    · intro g k
      by_cases active : d.onlineGen g k=true
      · have work : serving d (d.genBus g) k := ⟨g,rfl,active⟩
        obtain ⟨vp,vn,ve,z⟩ := vctrl k (d.genBus g) work
        obtain ⟨low,hi⟩ := z g ⟨rfl,active⟩
        obtain ⟨ap,an,ae,al,ah⟩ := gctrl k g active
        have b := gen (some k) g true
        have r := gen (some k) g false
        simp only [isOnline,active,if_true] at b r
        simp only [publish,active,work,if_true]
        exact ⟨ve,⟨vn,sub_nonneg.mpr b.2,low⟩,⟨vp,sub_nonneg.mpr b.1,hi⟩,
          ae,⟨an,sub_nonneg.mpr r.2,al⟩,⟨ap,sub_nonneg.mpr r.1,ah⟩⟩
      · simp [active,publish]
    · intro n k absent q
      exact if_neg (show ¬ serving d n k from absent)
  refine ⟨ctrl,?_,?_⟩
  · intro e side s
    have le := line s e
    by_cases active : isOnline (d.onlineLine e) s=true
    · rw [if_pos active] at le
      obtain ⟨a,b,c,f⟩ := le
      have ol := ovr s e side active
      rw [scale] at ol
      simp only [publish,active,if_true]
      refine ⟨?_,?_,ol.1,ol.2⟩
      · cases side
        · exact a
        · simp only [Bool.not_true]
          rw [← neg_sub (x.angle (d.endpoint e false) s), (farEnd _ _ _ _ _).1]
          exact c
      · cases side
        · exact b
        · simp only [Bool.not_true]
          rw [← neg_sub (x.angle (d.endpoint e false) s), (farEnd _ _ _ _ _).2]
          exact f
    · rw [if_neg active] at le
      simp only [publish,if_neg active]
      exact ⟨le side false,le side true,trivial⟩
  · intro s
    refine ⟨ref s,?_⟩
    intro n
    refine ⟨vol s n,sh s n,?_⟩
    have zero : ∀ e t, ¬ isOnline (d.onlineLine e) t = true → ∀ side q, x.flow e side t q = 0 := by
      intro e t off
      simpa only [if_neg off] using line t e
    have same := buses d x (zeroControls d (publish d x) ctrl) zero s n
    intro q
    cases q
    · have a := act s n
      rw [(same false).1,(same false).2] at a
      simpa only [publish,Bool.false_eq_true,if_false,add_zero] using a
    · have a := react s n
      rw [(same true).1,(same true).2] at a
      exact a

theorem backward (h : (model p).feasible d x) : (submitted p).feasible d x := by
  obtain ⟨ctrl,net⟩ := h
  have same := buses d x (zeroControls d x ctrl) (zeroNetwork d x net)
  dsimp only [submitted]
  simp only [live,emergency]
  refine ⟨fun s n => ((net.2 s).2 n).1,fun s => (net.2 s).1,
          fun s g q => ctrl.1 g s q,fun s n => ((net.2 s).2 n).2.1,
          ?_,?_,?_,?_,?_,?_⟩
  · intro s e
    by_cases active : isOnline (d.onlineLine e) s = true
    · rw [if_pos active]
      have a := net.1 e false s
      have b := net.1 e true s
      rw [if_pos active] at a b
      simp only [Bool.not_true] at b
      rw [← neg_sub (x.angle (d.endpoint e false) s), (farEnd _ _ _ _ _).1,
          (farEnd _ _ _ _ _).2] at b
      exact ⟨a.1,a.2.1,b.1,b.2.1⟩
    · exact (if_neg active).mpr (zeroNetwork d x net e s active)
  · intro s e side active
    have a := net.1 e side s
    rw [if_pos active] at a
    exact ⟨a.2.2.1,(scale _ _ _).mpr a.2.2.2⟩
  · intro s n
    rw [(same s n false).1,(same s n false).2]
    simpa only [Bool.false_eq_true,if_false,add_zero] using ((net.2 s).2 n).2.2 false
  · intro s n
    rw [(same s n true).1,(same s n true).2]
    exact ((net.2 s).2 n).2.2 true
  · rintro k n ⟨g,eg,active⟩
    have a := ctrl.2.1 g k
    rw [if_pos active] at a
    simp only [eg] at a
    refine ⟨a.2.2.1.1,a.2.1.1,a.1,?_⟩
    rintro j ⟨ej,ac⟩
    have b := ctrl.2.1 j k
    rw [if_pos ac] at b
    simp only [ej] at b
    exact ⟨b.2.1.2.2,b.2.2.1.2.2⟩
  · intro k g active
    have a := ctrl.2.1 g k
    rw [if_pos active] at a
    obtain ⟨_,_,_,e,down,up⟩ := a
    exact ⟨up.1,down.1,e,down.2.2,up.2.2⟩

theorem fixed (h : (model p).feasible d x) : publish d x = x := by
  obtain ⟨ctrl,net⟩ := h
  have ve : (fun n k b => if serving d n k then x.voltageDeviation n k b else 0) =
      x.voltageDeviation := by
    funext n k b
    by_cases active : serving d n k
    · exact if_pos active
    · exact (if_neg active).trans (ctrl.2.2 n k active b).symm
  have ge : (fun g k b => if d.onlineGen g k then x.genDeviation g k b else 0) =
      x.genDeviation := by
    funext g k b
    by_cases active : d.onlineGen g k = true
    · exact if_pos active
    · have a := ctrl.2.1 g k
      rw [if_neg active] at a
      exact (if_neg active).trans (a b).symm
  have oe : (fun e b s => if isOnline (d.onlineLine e) s then x.overload e b s else 0) =
      x.overload := by
    funext e b s
    by_cases active : isOnline (d.onlineLine e) s = true
    · exact if_pos active
    · have a := net.1 e b s
      rw [if_neg active] at a
      exact (if_neg active).trans a.2.2.symm
  unfold publish
  rw [ve,ge,oe]

theorem objectives : (submitted p).value d x = (model p).value d (publish d x) := by
  simp only [submitted,model,publish,penalty,isOnline,if_true,add_assoc]
  congr 4
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases active : d.onlineLine e k = true <;> simp [active]

def atInterface (p : Parameter) : Model (Input p) (Plan p) ℝ :=
  { submitted p with accepts := (model p).accepts, observe := publish }

theorem whole (p : Parameter) : Equivalent (model p) (atInterface p) := by
  refine equivalentOfTransfers (a:=model p) (b:=atInterface p) rfl (fun _ => Iff.rfl) ?_ ?_
  · intro d _ a ha
    have e := fixed d a ha
    exact ⟨a,backward d a ha,e,(objectives d a).trans (by rw [e])⟩
  · intro d _ a ha
    exact ⟨publish d a,forward d a ha,rfl,(objectives d a).symm⟩

abbrev refGraph (p : Parameter) := model p
abbrev candGraph (p : Parameter) := atInterface p

theorem operational (p : Parameter) :
    PlanGraph.Equivalent (refGraph p) (candGraph p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d _ a ha
    have e := fixed d a ha
    exact ⟨a,backward d a ha,e,(objectives d a).trans (by rw [e])⟩
  · intro d _ a ha
    exact ⟨publish d a,forward d a ha,rfl,(objectives d a).symm⟩

/-- Direct replay of the archived auto27 strict witness. No search or fallback. -/
theorem separation : ¬ (∀ q, PlanGraph.Equivalent (model q) (submitted q)) := by
  intro h
  let p : GParam := ⟨1, 1, 0, 1⟩
  let d : GInput p := ⟨0, fun _ _ => 0, fun _ => 0, fun _ _ => false, fun _ _ => false, fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ z => z^2⟩
  let x : GPlan p := ⟨fun _ _ => 1, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ sign => if sign then 1 else 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩
  refine PlanGraph.candOnly (a := WholeReference.model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · refine ⟨by decide, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩, ?_, ?_, ?_⟩
    · intro _g
      exact le_rfl
    · intro e
      exact Fin.elim0 e
    · intro _n _q
      refine ⟨?_,?_,?_⟩
      · intro a b w _ _ hw hu
        change (w*a+(1-w)*b)^2 ≤ w*a^2+(1-w)*b^2
        nlinarith only [mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hu)) (sq_nonneg (a-b))]
      · intro a
        exact neg_sq a
      · rintro ⟨a,b,hf⟩
        change ∀ t : ℝ, t^2 = a*t+b at hf
        linarith [hf 0, hf 1, hf (-1)]
  · dsimp only [submitted, d, x, p]
    all_goals norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_zero]
  · rintro ⟨y,hy,hp,_⟩
    dsimp only [WholeReference.model,WholeReference.model,submitted] at hp
    subst y
    refine one_ne_zero (show (1:ℝ) = 0 from hy.1.2.2 0 0 ?_ true)
    rintro ⟨g,_,ho⟩
    exact Bool.false_ne_true ho

end
end OnlineOnly
#print axioms OnlineOnly.forward
#print axioms OnlineOnly.backward
#print axioms OnlineOnly.whole
#print axioms OnlineOnly.operational
#print axioms OnlineOnly.separation
