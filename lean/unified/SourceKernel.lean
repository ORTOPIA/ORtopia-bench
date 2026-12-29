import PlanGraph

/- The source language has higher-order binders. All mathematical primitives
   are named in a separate dictionary. No completion of an undefined operator
   or business-coordinate projection is built into the compiler. -/
namespace SourceKernel
set_option autoImplicit false
inductive Term where
  | atom (a : Nat)
  | localVar (name : Nat)
  | app (f x : Term)
  | bind (name : Nat) (body : Term)

inductive Code where
  | atom (a : Nat)
  | slot (name depth : Nat)
  | app (f x : Code)
  | bind (name : Nat) (body : Code)

def bump (f : Nat → Nat) (x : Nat) : Nat → Nat :=
  fun n => if n = x then 0 else f n + 1

def lower (f : Nat → Nat) : Term → Code
  | .atom a => .atom a
  | .localVar n => .slot n (f n)
  | .app t u => .app (lower f t) (lower f u)
  | .bind n t => .bind n (lower (bump f n) t)

def recover : Code → Term
  | .atom a => .atom a
  | .slot n _ => .localVar n
  | .app t u => .app (recover t) (recover u)
  | .bind n t => .bind n (recover t)

theorem recover_lower (f : Nat → Nat) (e : Term) : recover (lower f e) = e := by
  induction e generalizing f <;> simp_all [recover, lower]

/-- Values may be partial, relational or higher-order. Parameterization is
    deliberate: this theorem does not assign meanings to missing symbols. -/
structure Ops (D : Type) where
  atom : Nat → D
  app : D → D → D
  lam : (D → D) → D

variable {D : Type}
def eval (o : Ops D) (env : Nat → D) : Term → D
  | .atom a => o.atom a
  | .localVar n => env n
  | .app t u => o.app (eval o env t) (eval o env u)
  | .bind n t => o.lam (fun d => eval o (fun i => if i = n then d else env i) t)

def push (d : D) (env : Nat → D) : Nat → D
  | 0 => d
  | n+1 => env n

def run (o : Ops D) (stack : Nat → D) : Code → D
  | .atom a => o.atom a
  | .slot _ n => stack n
  | .app t u => o.app (run o stack t) (run o stack u)
  | .bind _ t => o.lam (fun d => run o (push d stack) t)

theorem preservation (o : Ops D) (e : Term) (f : Nat → Nat) (s : Nat → D) :
    run o s (lower f e) = eval o (fun i => s (f i)) e := by
  induction e generalizing f s with
  | atom => rfl
  | localVar => rfl
  | app t u ht hu => simp only [lower, run, eval, ht, hu]
  | bind n t ht =>
    simp only [lower, run, eval]
    apply congrArg o.lam
    funext d
    rw [ht]
    have h : (fun i => push d s (bump f n i)) =
        (fun i => if i = n then d else s (f i)) := by
      funext i
      by_cases h : i = n <;> simp [bump, push, h]
    rw [h]

inductive Role where
  | domain | definition | constraint
structure Sheet (T : Type) where
  rows : List (Nat × Role × T)
  goal : Nat × T
  sense : ModelJudge.Sense

def transform {A B : Type} (f : A → B) (z : Sheet A) : Sheet B :=
  ⟨z.rows.map (fun r => (r.1, r.2.1, f r.2.2)), (z.goal.1, f z.goal.2), z.sense⟩

theorem inverseSheet (s : Sheet Term) :
    transform recover (transform (lower (fun _ => 0)) s) = s := by
  cases s
  simp [transform, List.map_map, Function.comp_def, recover_lower]

/-- Provide explicit semantics for domains, side definitions (which can be
    reporting-only), constraints, partial objective values and observations. -/
structure Contract (I X P V D : Type) where
  dataOps : I → Ops D
  planOps : I → X → Ops D
  closed : D
  dataDomain : I → Prop
  rawDomain : I → X → Prop
  valid : I → Nat → D → Prop
  definitionHolds : I → X → Nat → D → Prop
  holds : I → X → Nat → D → Prop
  amount : I → X → Nat → D → V
  observe : I → X → P

variable {I X P V : Type}
def model {T : Type} (k : Contract I X P V D) (read : Ops D → T → D)
    (s : Sheet T) : ModelJudge.Model I P V where
  Raw := fun _ => X
  sense := s.sense
  accepts := fun i => k.dataDomain i ∧ ∀ r ∈ s.rows, r.2.1 = Role.domain →
    k.valid i r.1 (read (k.dataOps i) r.2.2)
  feasible := fun i x => k.rawDomain i x ∧
    (∀ r ∈ s.rows, r.2.1 = Role.definition →
      k.definitionHolds i x r.1 (read (k.planOps i x) r.2.2)) ∧
    (∀ r ∈ s.rows, r.2.1 = Role.constraint →
      k.holds i x r.1 (read (k.planOps i x) r.2.2))
  observe := k.observe
  value := fun i x => k.amount i x s.goal.1 (read (k.planOps i x) s.goal.2)

def source (k : Contract I X P V D) :=
  model k (fun o => eval o (fun _ => k.closed))
def executable (k : Contract I X P V D) :=
  model k (fun o => run o (fun _ => k.closed))

theorem equivalentModel (k : Contract I X P V D) (s : Sheet Term) :
    executable k (transform (lower (fun _ => 0)) s) = source k s := by
  unfold executable source model
  congr 1 <;> funext i
  · simp [transform, List.mem_map, preservation]
  · funext x
    simp [transform, List.mem_map, preservation]
  · funext x
    simp [transform, preservation]

theorem graphPreserved (s : Sheet Term) (t : Sheet Code)
    (h : transform (lower (fun _ => 0)) s = t) (k : Contract I X P V D) :
    PlanGraph.Strict.AllFeasible (source k s) (executable k t) := by
  rw [← h, equivalentModel]
  exact PlanGraph.Strict.allFeasible_iff.mpr (PlanGraph.equivalentSelf _)

end SourceKernel
