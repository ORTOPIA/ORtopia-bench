import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private bit chain selected uses atBase from WholeReference
open scoped BigOperators
namespace RecoveryRoutes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}



variable (d : Input p) (s : S p) (a : A p)
def Pair (c e : Copy s) : Prop :=
  d.dest (d.copyOf s c) = d.origin (d.copyOf s e) ∧
    d.arrival s c + d.turn s a (d.copyOf s c) (d.copyOf s e) ≤ d.departure s e
def Adjacent (cs : List (Copy s)) : Prop :=
  ∀ pre c e tail, cs = pre ++ c::e::tail → Pair d s a c e
def Starts (w : E p) (t : ℝ) (prev : Option (L p)) (cs : List (Copy s)) : Prop :=
  ∀ c tail, cs = c::tail → d.origin (d.copyOf s c) = w ∧
    t + prev.elim 0 (fun f => d.turn s a f (d.copyOf s c)) ≤ d.departure s c
def Events (cs : List (Copy s)) : Prop :=
  ∀ c ∈ cs.toFinset, d.compatible s a c = true ∧ 0 ≤ d.departure s c ∧ d.arrival s c ≤ d.horizon s
theorem adjacency (c : Copy s) (cs : List (Copy s)) :
    Adjacent d s a (c::cs) ↔
      Starts d s a (d.dest (d.copyOf s c)) (d.arrival s c) (some (d.copyOf s c)) cs ∧ Adjacent d s a cs := by
  constructor
  · intro h
    constructor
    · rintro e tail rfl
      have r := h [] c e tail rfl
      exact ⟨r.1.symm,r.2⟩
    · intro pre f g tail q
      exact h (c::pre) f g tail (by rw [q]; rfl)
  · rintro ⟨u,v⟩ (_|⟨i,pre⟩) f g tail eq
    · simp only [List.nil_append,List.cons.injEq] at eq
      rcases eq with ⟨rfl,t⟩
      exact ⟨(u g tail t).1.symm,(u g tail t).2⟩
    · exact v pre f g tail (List.cons.inj eq).2
theorem events (c : Copy s) (cs : List (Copy s)) :
    Events d s a (c::cs) ↔
      (d.compatible s a c = true ∧ 0 ≤ d.departure s c ∧ d.arrival s c ≤ d.horizon s)
        ∧ Events d s a cs := by
  simp only [Events,List.mem_toFinset,List.mem_cons]
  constructor
  · exact fun h => ⟨h c (Or.inl rfl),fun e h' => h e (Or.inr h')⟩
  · rintro ⟨u,v⟩ e (rfl|h)
    · exact u
    · exact v _ h
theorem tnn (ok : (model p).accepts d) (prev : Option (L p)) (c : Copy s) :
    0 ≤ prev.elim 0 (fun f => d.turn s a f (d.copyOf s c)) := by
  cases prev with
  | none => exact le_rfl
  | some f => exact ok.2.2.2.2.2 s a f _
theorem finish (ok : (model p).accepts d) (w : E p) (t : ℝ) (prev : Option (L p))
    (cs : List (Copy s)) (h : chain d s a w t prev cs) : t ≤ d.horizon s := by
  induction cs generalizing w t prev with
  | nil => exact h
  | cons c cs ih =>
    have n := tnn d s a ok prev c
    exact le_trans (le_add_of_nonneg_right n) (h.2.2.1.trans
      ((ok.2.2.2.2.1 s c).2.trans (ih _ _ _ h.2.2.2)))
theorem path (ok : (model p).accepts d) (w : E p) (t : ℝ) (prev : Option (L p))
    (cs : List (Copy s)) (lo : 0 ≤ t) (hi : t ≤ d.horizon s) :
    chain d s a w t prev cs ↔ Events d s a cs ∧ Starts d s a w t prev cs ∧ Adjacent d s a cs := by
  induction cs generalizing w t prev with
  | nil =>
    refine ⟨fun _ => ⟨by simp [Events],by simp [Starts],?_⟩,fun _ => hi⟩
    intro pre c e tail h
    cases pre <;> contradiction
  | cons c cs ih =>
    rw [adjacency,events]
    constructor
    · intro h
      have n := tnn d s a ok prev c
      have dep := le_trans (add_nonneg lo n) h.2.2.1
      have arr := dep.trans (ok.2.2.2.2.1 s c).2
      have up := finish d s a ok _ _ _ _ h.2.2.2
      have recu := (ih _ _ _ arr up).mp h.2.2.2
      refine ⟨⟨⟨h.1,dep,up⟩,recu.1⟩,?_,recu.2⟩
      intro e tail eq
      rcases List.cons.inj eq with ⟨rfl,rfl⟩
      exact ⟨h.2.1,h.2.2.1⟩
    · rintro ⟨⟨⟨u,l,h⟩,z⟩,start,r⟩
      have ar := l.trans (ok.2.2.2.2.1 s c).2
      exact ⟨u,(start c cs rfl).1,(start c cs rfl).2,(ih _ _ _ ar h).mpr ⟨z,r⟩⟩

theorem sumSet {α β : Type} [DecidableEq α] [AddCommMonoid β] (cs : List α)
    (f : α → β) (h : cs.Nodup) : (∑ c ∈ cs.toFinset, f c) = (cs.map f).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using h.1),ih h.2]
    simp
theorem member {α : Type} [DecidableEq α] (cs : List α) (c : α) (h : cs.Nodup) :
    (if c ∈ cs.toFinset then 1 else 0) = cs.count c := by
  simp only [List.mem_toFinset]
  split
  · exact (List.count_eq_one_of_mem h (by assumption)).symm
  · exact (List.count_eq_zero_of_not_mem (by assumption)).symm
def Ready : Prop := ∀ s a, 0 ≤ d.ready s a ∧ d.ready s a ≤ d.horizon s
def Unique (x : Plan p) : Prop :=
  ∀ s a, (x.route s a).elim True (fun cs => (cs.map (d.copyOf s)).Nodup)
theorem valid (ok : (model p).accepts d) (window : Ready d) (x : Plan p) :
    ((x.route s a).elim True (fun cs => (cs.map (d.copyOf s)).Nodup) ∧
     (x.route s a).elim True (Events d s a) ∧
     (x.route s a).elim True (fun cs => ∀ c tail, cs = c::tail →
       d.origin (d.copyOf s c) = d.startAirport s a ∧ d.ready s a ≤ d.departure s c) ∧
     (x.route s a).elim True (Adjacent d s a)) ↔
    (∀ cs, x.route s a = some cs →
      (cs.map (d.copyOf s)).Nodup ∧ chain d s a (d.startAirport s a) (d.ready s a) none cs) := by
  cases x.route s a with
  | none => simp
  | some cs =>
    simp only [Option.elim_some,Option.some.injEq,forall_eq']
    rw [path d s a ok _ _ _ _ (window s a).1 (window s a).2]
    simp [Starts]
theorem count (x : Plan p) (u : Unique d x) (f : L p) :
    (x.route s a).elim (0:Nat) (fun cs => if f ∈ (cs.map (d.copyOf s)).toFinset then 1 else 0)
      = ((selected x s a).map (d.copyOf s)).count f := by
  have h := u s a
  unfold selected
  cases e : x.route s a with
  | none => simp
  | some cs =>
    rw [e] at h
    exact member _ _ h
theorem sumRoute {β : Type} [AddCommMonoid β] (x : Plan p) (u : Unique d x) (f : Copy s → β) :
    (x.route s a).elim (0:β) (fun cs => ∑ c ∈ cs.toFinset, f c) =
      ((selected x s a).map f).sum := by
  have h := u s a
  unfold selected
  cases e : x.route s a with
  | none => simp
  | some cs =>
    rw [e] at h
    exact sumSet cs f (List.Nodup.of_map _ h)
theorem base (x : Plan p) (b : B p) :
    (↑((x.route s a).elim (0:Nat) (fun cs => if
      cs.foldl (fun _ c => d.dest (d.copyOf s c)) (d.startAirport s a) = d.baseAirport b
      then 1 else 0) : Nat) : Int) = atBase d s a b x := by
  unfold atBase
  cases x.route s a <;> simp [apply_ite (Nat.cast : Nat → Int)]
theorem bitNat (b : Bool) : ((if b then 1 else 0 : Nat) : Int) = bit b := by cases b <;> simp [bit]
theorem bitReal (b : Bool) : (if b then 1 else 0 : ℝ) = (bit b : ℝ) := by cases b <;> simp [bit]
theorem countRow (x : Plan p) (u : Unique d x) (f : L p) :
    ((∑ a, (x.route s a).elim (0:Nat) (fun cs => if f ∈ (cs.map (d.copyOf s)).toFinset then 1 else 0)) +
     (if x.advanceCancel f then 1 else 0) + (if x.liveCancel s f then 1 else 0) = 1) ↔
    ((∑ a, ((selected x s a).map (d.copyOf s)).count f : Int) +
      bit (x.advanceCancel f) + bit (x.liveCancel s f) = 1) := by
  have cast (a b : Nat) : a = b ↔ (a:Int) = (b:Int) := by simp
  rw [cast]
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_one,count d s _ x u,bitNat]
theorem baseRow (x : Plan p) (b : B p) :
    ((∑ a, (x.route s a).elim (0:Nat) (fun cs => if
      cs.foldl (fun _ c => d.dest (d.copyOf s c)) (d.startAirport s a) = d.baseAirport b
      then 1 else 0)) + x.shortage s b ≥ d.required b) ↔
    ((d.required b : Int) ≤ (∑ a, atBase d s a b x) + (x.shortage s b : Int)) := by
  have cast (a b : Nat) : a ≥ b ↔ (b:Int) ≤ (a:Int) := by simp
  rw [cast]
  simp only [Nat.cast_add,Nat.cast_sum]
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => base d s a x b)
  rw [h]
theorem slotRow (x : Plan p) (u : Unique d x) (o : Slot s) :
    (∑ a, (x.route s a).elim (0:Int) (fun cs => ∑ c ∈ cs.toFinset, uses d s o c)) =
    ∑ a, ((selected x s a).map (uses d s o)).sum :=
  Finset.sum_congr rfl (fun a _ => sumRoute d s a x u _)
theorem cost (x : Plan p) (u : Unique d x) : (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model]
  have aux (s : S p) (a : A p) := sumRoute d s a x u
    (fun c => d.swapCost a (d.copyOf s c) + d.delayCost s c)
  simp only [bitReal,aux]
theorem constraints (x : Plan p) (ok : (model p).accepts d) (window : Ready d) :
    (submitted p).feasible d x ↔ (model p).feasible d x := by
  constructor
  · rintro ⟨u,e,h,v,c,t,b⟩
    refine ⟨fun s a => (valid d s a ok window x).mp ⟨u s a,e s a,h s a,v s a⟩,
      fun s f => (countRow d s x u f).mp (c f s),?_,fun s o => (baseRow d s x o).mp (b s o)⟩
    intro s o
    rw [←slotRow d s x u o]; exact t s o
  · rintro ⟨path,rows,slots,bases⟩
    have h (s : S p) (a : A p) := (valid d s a ok window x).mpr (path s a)
    have u : Unique d x := fun s a => (h s a).1
    refine ⟨u,fun s a => (h s a).2.1,fun s a => (h s a).2.2.1,fun s a => (h s a).2.2.2,
      fun f s => (countRow d s x u f).mpr (rows s f),?_,fun s b => (baseRow d s x b).mpr (bases s b)⟩
    intro s o
    exact (slotRow d s x u o).trans_le (slots s o)
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ Ready d}
abbrev candGraph (p : Parameter) := submitted p
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    have h := (constraints d x ok.1 ok.2).mpr hx
    exact ⟨x,h,rfl,cost d x h.1⟩
  · intro d ok x hx
    exact ⟨x,(constraints d x ok.1 ok.2).mp hx,rfl,(cost d x hx.1).symm⟩
theorem full (d : Input p) (ok : (model p).accepts d) (h : Ready d) (x : Plan p) (v : Value p) :
    Reachable (model p) d x v ↔ Reachable (submitted p) d x v :=
  (operational p).2 d ⟨ok,h⟩ x v

theorem pointwise (x : Plan p) (v : Value p) (ok : (model p).accepts d) (window : Ready d) :
    Reachable (model p) d x v ↔ Reachable (submitted p) d x v :=
  (operational p).2 d ⟨ok,window⟩ x v

-- The historical AST accepts an empty route even when the aircraft
-- becomes ready strictly after the horizon. The original route domain
-- puts every source inside [t0,H] and includes waiting until H.
abbrev sample : Parameter := ⟨1,1,1,1,1,fun _ => 1,fun _ => 1⟩
def sampleD : Input sample :=
  ⟨fun _ => 1,fun _ => 1,fun _ _ => 2,fun _ => 1,fun _ => 1,fun _ => 0,
   fun _ _ => 0,fun _ _ => 3,fun _ => 2,fun _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
   fun _ _ => 0,fun _ _ => 1,fun _ _ _ => true,fun _ _ _ _ => 0,fun _ _ => 0,fun _ _ => 0,
   fun _ _ _ => true,fun _ _ _ => true,fun _ _ => 2⟩
def sampleX : Plan sample :=
  ⟨fun _ => true,fun _ _ => false,fun _ _ => some [],fun _ _ => 0⟩
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model sample) (b:=submitted sample) sampleD sampleX ?_ ?_ ?_ (h sample)
  · norm_num [model,sample,sampleD,S,Fin.sum_univ_one]
  · dsimp only [submitted,sample,sampleD,sampleX]
    norm_num [Fin.forall_fin_succ,Fin.sum_univ_one]
  · rintro ⟨x,hx,hp,_⟩
    change x = sampleX at hp
    subst x
    have e := (hx.1 0 0 [] rfl).2
    norm_num [chain,sampleD] at e
end
end RecoveryRoutes
#print axioms RecoveryRoutes.path
#print axioms RecoveryRoutes.sumSet
#print axioms RecoveryRoutes.member
#print axioms RecoveryRoutes.countRow
#print axioms RecoveryRoutes.baseRow
#print axioms RecoveryRoutes.slotRow
#print axioms RecoveryRoutes.cost
#print axioms RecoveryRoutes.constraints
#print axioms RecoveryRoutes.pointwise
#print axioms RecoveryRoutes.operational
#print axioms RecoveryRoutes.separation


#print axioms RecoveryRoutes.full
