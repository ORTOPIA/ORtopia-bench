import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GridRecords
open WholeReference Classical
open private valid genOn bounds responds branchOn fixed shuntLimit inSegment unitCost flow
  ratings balance response saturation interpolation penalty from WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable

/- The source is the original numbered SC-ACOPF, not the generated AST.
   Lines 6–11 use the public data normalization and status functions.
   Lines 14–15 have controls for originally online generators only.
   Completing a missing component by zero does not constrain any supplied
   component, including an online machine lost in a contingency (line 34). -/
variable {p : Parameter} (d : Input p) (x : State p) (k : C p) (r : Run p)
def extendState : State p :=
  {x with active := fun g => if (d.gen g).online then x.active g else 0
          reactive := fun g => if (d.gen g).online then x.reactive g else 0}
def extendRun : Run p := {r with state := fun c => extendState d (r.state c)}

def emit : Plan p := ⟨(extendRun d r).state none |>.active,
    (extendRun d r).state none |>.reactive, fun s => (r.state s).shunt⟩

/- Lines 17–24. P,Q are defined by equalities, so substituting the right
   sides is reversible. Segment totals in lines 15,48 are substituted likewise. -/
def ends (e : E p) (u : Bool) : ℝ × ℝ :=
  let z := d.branch e
  let i := if u then z.toBus else z.fromBus
  let j := if u then z.fromBus else z.toBus
  let v := x.voltage i
  let w := x.voltage j
  let a := x.angle i-x.angle j
  let g := z.resistance/(z.resistance^2+z.reactance^2)
  let b := -z.reactance/(z.resistance^2+z.reactance^2)
  let τ := z.winding1/z.winding2
  let φ := z.degrees*Real.pi/180
  let term := fun (G B P Q θ : ℝ) =>
      (P*v^2-v*w*(G*Real.cos θ+B*Real.sin θ), Q*v^2+v*w*(B*Real.cos θ-G*Real.sin θ))
  if z.transformer then
    if u then term (g/τ) (b/τ) g (-b) (a+φ)
    else term (g/τ) (b/τ) (g/τ^2+z.magG) (-(b/τ^2+z.magB)) (a-φ)
  else term g b g (-(b+z.charge/2)) a

theorem branches (e : E p) (u : Bool) : flow d (extendState d x) e u = ends d x e u := by
  cases u <;> cases h : (d.branch e).transformer <;>
    simp [flow,extendState,ends,h,sub_eq_add_neg] <;> constructor <;> ring

/- Lines 26–34 and 48. -/
def physical : Prop :=
  (∀ i, 0 ≤ x.voltage i ∧ d.loV k.isSome i ≤ x.voltage i ∧ x.voltage i ≤ d.hiV k.isSome i ∧
         shuntLimit d i false ≤ x.shunt i ∧ x.shunt i ≤ shuntLimit d i true ∧
         ∀ q plus s, inSegment d s (x.busSlack i q plus s)) ∧
  (∀ g, (d.gen g).online = true → let v := d.gen g
        if genOn d k g then v.loP/d.base ≤ x.active g ∧ x.active g ≤ v.hiP/d.base ∧
                              v.loQ/d.base ≤ x.reactive g ∧ x.reactive g ≤ v.hiQ/d.base
        else x.active g = 0 ∧ x.reactive g = 0) ∧
  ∀ e, (d.branch e).online = true → ∀ s, inSegment d s (x.branchSlack e s)

theorem physicalIff (hd : (model p).accepts d) :
    bounds d k (extendState d x) ↔ physical d x k := by
  unfold physical bounds
  apply and_congr
  · exact ⟨fun h i => ⟨((hd.2.2.2.1 i).2.2.2.2 k.isSome).1.trans (h i).1,h i⟩,
      fun h i => (h i).2⟩
  apply and_congr _ Iff.rfl
  apply forall_congr'
  intro g
  cases h : (d.gen g).online <;> simp [genOn,h,extendState]

def thermal : Prop :=
  ∀ e, branchOn d k e = true → ∀ u : Bool,
    let z := d.branch e
    let v := x.voltage (if u then z.toBus else z.fromBus)
    let cap := if z.transformer then z.rating k.isSome/d.base else z.rating k.isSome/d.base*v
    let y := ends d x e u
    y.1^2 + y.2^2 ≤ (cap + ∑ s, x.branchSlack e s)^2

theorem thermalIff : ratings d k (extendState d x) ↔ thermal d x k := by
  simp only [ratings,thermal,branches,mul_ite,mul_one]
  rfl

def nodal : Prop :=
  ∀ i, ∀ q : Bool,
    let power := ∑ g, if genOn d k g ∧ (d.gen g).bus = i then
      (if q then x.reactive g else x.active g) else 0
    let F := ∑ e, if branchOn d k e then
      let f := fun u => if q then (ends d x e u).2 else (ends d x e u).1
      (if (d.branch e).fromBus = i then f false else 0) +
      (if (d.branch e).toBus = i then f true else 0) else 0
    let shunt := fixed d.fixedShunt i q / d.base
    let load := fixed d.load i q / d.base
    (if q then power+(shunt+x.shunt i)*(x.voltage i)^2-load-F
          else power-load-shunt*(x.voltage i)^2-F) =
      (∑ s, x.busSlack i q true s) - ∑ s, x.busSlack i q false s

theorem nodalIff : balance d k (extendState d x) ↔ nodal d x k := by
  unfold balance nodal
  apply forall_congr'
  intro i
  apply forall_congr'
  intro q
  have power :
      (∑ g, if genOn d k g ∧ (d.gen g).bus = i then
        (if q then (extendState d x).reactive g else (extendState d x).active g) else 0) =
      ∑ g, if genOn d k g ∧ (d.gen g).bus = i then
        (if q then x.reactive g else x.active g) else 0 := by
    apply Finset.sum_congr rfl
    intro g _
    cases h : (d.gen g).online <;> simp [extendState,genOn,h]
  dsimp only
  simp only [power,branches]
  cases q <;> simp [extendState,sub_eq_add_neg,add_assoc,add_left_comm,add_comm]

/- Source lines 37–44. This equivalence includes degenerate lower = upper. -/
theorem signs (v l u a : ℝ) (lo : l ≤ v) (hi : v ≤ u) :
    saturation v l u a ↔ (v-l)*(-a) ≤ 0 ∧ (u-v)*(-a) ≥ 0 := by
  unfold saturation
  constructor
  · rintro (⟨_,ha,h⟩|⟨_,ha,h⟩)
    · exact ⟨by linarith, mul_nonneg (sub_nonneg.mpr hi) (neg_nonneg.mpr ha)⟩
    · exact ⟨mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) (neg_nonpos.mpr ha),by linarith⟩
  · rintro ⟨left,right⟩
    rcases le_total a 0 with ha|ha
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) ha
      exact .inl ⟨sub_nonneg.mpr lo,ha,by linarith⟩
    · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) ha
      exact .inr ⟨sub_nonpos.mpr hi,ha,by linarith⟩

def responses : Prop :=
  ∀ c g, genOn d (some c) g = true →
    let t := r.state (some c)
    let o := r.state none
    let z := d.gen g
    let a := t.active g - (o.active g + z.alpha*r.delta c)
    let b := t.voltage z.bus - o.voltage z.bus
    (if responds d c g then
      (t.active g-z.loP/d.base)*a ≤ 0 ∧ (z.hiP/d.base-t.active g)*a ≥ 0
     else t.active g = o.active g) ∧
    ((t.reactive g-z.loQ/d.base)*b ≤ 0 ∧ (z.hiQ/d.base-t.reactive g)*b ≥ 0)

theorem responseIff (h : ∀ s, physical d (r.state s) s) :
    response d (extendRun d r) ↔ responses d r := by
  unfold response responses
  apply forall_congr'
  intro c
  apply forall_congr'
  intro g
  apply forall_congr'
  intro hg
  have live : (d.gen g).online = true := (Bool.and_eq_true _ _).mp hg |>.1
  have b := (h (some c)).2.1 g live
  dsimp only at b
  rw [if_pos hg] at b
  simp only [extendRun,extendState,live,if_true,
    signs _ _ _ _ b.1 b.2.1,signs _ _ _ _ b.2.2.1 b.2.2.2,neg_sub]

def mixture : Prop :=
  ∀ g, (d.gen g).online = true →
    (∀ h, 0 ≤ r.weights g h) ∧ (∑ h, r.weights g h) = 1 ∧
    (r.state none).active g = ∑ h, d.sampleMW g h/d.base*r.weights g h

theorem mixIff : interpolation d (extendRun d r) ↔ mixture d r := by
  apply forall_congr'
  intro g
  apply forall_congr'
  intro hg
  dsimp only [extendRun,extendState]
  rw [if_pos hg]
  exact and_congr Iff.rfl (and_congr Iff.rfl eq_comm)

/- Lines 47–52. Each slack is charged independently. -/
def charge (f : Fin 3 → ℝ) := ∑ s, unitCost s*d.base*f s
def scenario :=
  (∑ i, (charge d (x.busSlack i true true)+charge d (x.busSlack i true false)+
          charge d (x.busSlack i false true)+charge d (x.busSlack i false false))) +
    ∑ e, if branchOn d k e then charge d (x.branchSlack e) else 0

theorem chargeIff : penalty d k (extendState d x) = scenario d x k := by
  simp only [penalty,scenario,extendState,charge,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
    mul_ite,mul_zero]
  have e : ∀ (f : Fin 3 → ℝ) (a : Prop) [Decidable a],
      (if a then (∑ s, f s) else 0) = (∑ s, if a then f s else 0) := by
    intro f a ha
    by_cases h : a <;> simp [h]
  simp only [e]
  conv_lhs =>
    enter [1,1,1,1]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [1,1,1,2]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [1,1,2]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [1,2]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]
    rw [Finset.sum_comm]

abbrev refGraph := model
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Run p
  accepts := valid
  feasible := fun d r =>
    (r.state none).angle d.reference = 0 ∧
    (∀ s, physical d (r.state s) s ∧ thermal d (r.state s) s ∧ nodal d (r.state s) s) ∧
    responses d r ∧ mixture d r
  observe := emit
  value := fun d r => (∑ g, if (d.gen g).online then ∑ i, d.sampleCost g i*r.weights g i else 0) +
    scenario d (r.state none) none/2 +
    (∑ c : K p, scenario d (r.state (some c)) (some c))/(2*p.contingencies)
  sense := .min

theorem constraints (hd : (model p).accepts d) :
    (model p).feasible d (extendRun d r) ↔ (candGraph p).feasible d r := by
  constructor
  · rintro ⟨a,b,c,f⟩
    have phys (s : C p) := (physicalIff d (r.state s) s hd).mp (f s).1
    exact ⟨a,fun s => ⟨phys s,(thermalIff d (r.state s) s).mp (f s).2.1,
      (nodalIff d (r.state s) s).mp (f s).2.2⟩,(responseIff d r phys).mp b,(mixIff d r).mp c⟩
  · rintro ⟨a,f,b,c⟩
    exact ⟨a,(responseIff d r (fun s => (f s).1)).mpr b,(mixIff d r).mpr c,
      fun s => ⟨(physicalIff d (r.state s) s hd).mpr (f s).1,
        (thermalIff d (r.state s) s).mpr (f s).2.1,(nodalIff d (r.state s) s).mpr (f s).2.2⟩⟩

theorem objectives : (model p).value d (extendRun d r) = (candGraph p).value d r := by
  simp only [model,candGraph,extendRun,chargeIff]

theorem fixedState (h : (model p).feasible d r) : extendRun d r = r := by
  have e (s : C p) (g : G p) (off : (d.gen g).online = false) :
      (r.state s).active g = 0 ∧ (r.state s).reactive g = 0 := by
    have hh := ((h.2.2.2 s).1.2.1 g)
    simpa [genOn,off] using hh
  have a (s : C p) : (extendState d (r.state s)).active = (r.state s).active := by
    funext g
    cases hh : (d.gen g).online with
    | false => simp [extendState,hh,(e s g hh).1]
    | true => simp [extendState,hh]
  have b (s : C p) : (extendState d (r.state s)).reactive = (r.state s).reactive := by
    funext g
    cases hh : (d.gen g).online with
    | false => simp [extendState,hh,(e s g hh).2]
    | true => simp [extendState,hh]
  have eq : (fun s => extendState d (r.state s)) = r.state := by
    funext s
    unfold extendState
    have u := a s
    have v := b s
    dsimp only [extendState] at u v
    rw [u,v]
  unfold extendRun
  rw [eq]

theorem operational (p : Parameter) : PlanGraph.Equivalent (refGraph p) (candGraph p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd a ha
    have e := fixedState d a ha
    refine ⟨a,(constraints d a hd).mp (by rwa [e]),?_,(objectives d a).symm.trans (by rw [e])⟩
    change (model p).observe d (extendRun d a) = (model p).observe d a
    rw [e]
  · intro d hd a ha
    exact ⟨extendRun d a,(constraints d a hd).mpr ha,rfl,objectives d a⟩

/- Strict AST separation from the original auto32 witness. -/
private abbrev point : GParam := ⟨1,2,0,1,0,0,fun _ => 1⟩
private def grid : Input point where
  base := 1
  reference := 0
  busNumber := fun _ => 1
  area := fun _ => 1
  voltageBase := fun _ => 1
  loV := fun _ _ => 1
  hiV := fun _ _ => 1
  branch := Fin.elim0
  gen := fun g => ⟨0,if g.val = 0 then "A" else "B",decide (g.val = 0),0,1,0,1,0⟩
  outage := fun _ => .inr 0
  load := Fin.elim0
  fixedShunt := Fin.elim0
  switched := fun _ => false
  blockCount := fun _ _ => 0
  blockSusceptance := fun _ _ => 0
  sampleMW := fun _ _ => 0
  sampleCost := fun _ _ => 0

private def dispatch : Plan point where
  active := fun g => if g.val = 0 then 0 else 1
  reactive := fun _ => 0
  shunt := fun _ _ => 0

private theorem adm : (model point).accepts grid := by
  norm_num [model,valid,grid,point,I,G,E,K,Function.Injective,Fin.forall_fin_succ,
    Fin.ext_iff]
  all_goals decide

private theorem allOption {A : Type} {P : Option A → Prop} :
    (∀ k, P k) ↔ P none ∧ (∀ a, P (some a)) := by
  constructor
  · exact fun h => ⟨h none,fun a => h (some a)⟩
  · rintro ⟨n,s⟩ (_|a)
    · exact n
    · exact s a


theorem separation : ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
    intro h
    let x : (submitted point).Raw grid := (dispatch,fun _ _ => (1:ℝ),
      fun _ => (fun _ => ((1:ℝ),(0:ℝ)),fun _ => ((0:ℝ),(0:ℝ)),fun _ _ => ((0:ℝ),(0:ℝ)),
        (0:ℝ),fun _ _ => (0:ℝ)))
    refine PlanGraph.candOnly (a := model point) (b := submitted point) grid x adm ?_ ?_ (h point)
    · dsimp only [submitted,x,point]
      norm_num [grid,dispatch,point,I,G,E,K,allOption,Fin.forall_fin_succ,Fin.exists_fin_succ,
        Fin.sum_univ_succ]
    · rintro ⟨v,hv,hp,_⟩
      have z := ((hv.2.2.2 none).1.2.1 1)
      have hact := congrArg (fun y : Plan point => y.active 1) hp
      change (v.state none).active 1 = dispatch.active 1 at hact
      norm_num [grid,point,genOn,dispatch] at z hact
      exact zero_ne_one (z.1.symm.trans hact)

end
end GridRecords
#print axioms GridRecords.separation
#print axioms GridRecords.operational
#print axioms GridRecords.signs
