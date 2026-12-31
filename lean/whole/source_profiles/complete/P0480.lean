namespace ProfileChannels
open WholeReference PlanGraph Classical BoxChoice GeneratedBoxes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 6500

/-- Halve just the observed command column. Its dual column doubles.
    Command and attack are no longer exchangeable. -/
def scale (k : Obs q) (i : Channel q) : ℝ :=
  invD k i * Option.elim i 1 (fun j => Option.elim j 1
     (fun h => Option.elim h 2 (fun _ => 1)))

def sample : Input q :=
  { data 2 with control := fun j => if j.val = 3 then 1/2 else 0, pinvD := scale }

def generatedProfile : Profile q :=
  generated sample (fun x t => coord (1 - 2*x.command t) 0) (fun _ _ => coord 2 0)

theorem admitted : (expanded q).accepts generatedProfile := by
  change domain sample
  norm_num [domain,rightPinv,sample,scale,dataD,dataZ,data,invD,invZ,stack,lift,phys,coord,sum3,f3,f2,Channel,Obs,q,
    Option.forall,Option.elim,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,sum2,Fintype.sum_option,show (0 : Feature q) ≠ 2 by decide,show (1 : Feature q) ≠ 2 by decide,show (2 : Feature q) ≠ 0 by decide,show (2 : Feature q) ≠ 1 by decide,
    Fin.val_succ,Fin.val_zero,Fin.coe_castSucc]

theorem projectedFormula (x : Plan q) (y : State q) (hy : y ∈ projected sample x 0) :
    ∃ e a : ℝ, |e| ≤ 1 ∧ |a| ≤ 1 ∧ y = coord (1 - 2*x.command 0 - e - a) 0 := by
  obtain ⟨z,hz,n,b,hn,hb,rfl⟩ := hy
  change z ∈ reachable sample x (0+1) at hz
  rw [reachable] at hz
  obtain ⟨z0,h0,e,a,f,g,he,ha,hf,hg,rfl⟩ := hz
  rw [reachable] at h0
  change z0 = lift (coord 0 0) at h0
  subst z0
  simp only [sample,data,sub_zero,abs_nonpos_iff] at hn hb hf hg he ha
  refine ⟨e,a,he,ha,?_⟩
  funext i
  fin_cases i <;> norm_num [hn,hb,hf,hg,commandAt,applyModel,sample,scale,dataD,dataZ,data,invD,invZ,stack,lift,phys,coord,sum3,f3,f2,Channel,Obs,q,
    Option.forall,Option.elim,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,sum2,Fintype.sum_option,show (0 : Feature q) ≠ 2 by decide,show (1 : Feature q) ≠ 2 by decide,show (2 : Feature q) ≠ 0 by decide,show (2 : Feature q) ≠ 1 by decide,
    Fin.val_succ,Fin.val_zero,Fin.coe_castSucc]
  ring

theorem coverageAll (x : Plan q) (t : Step q) :
    covers (generatedProfile.atStep x t) (projected sample x t) := by
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  apply (coverage (coord (1 - 2*x.command 0) 0) (coord 2 0) (by
    intro i; fin_cases i <;> norm_num [coord]) _).mpr
  intro y hy i
  obtain ⟨e,a,he,ha,rfl⟩ := projectedFormula x _ hy
  have e1 := abs_le.mp he
  have a1 := abs_le.mp ha
  fin_cases i <;> norm_num [coord]
  rw [abs_le]
  constructor <;> linarith

theorem permitted : Reachable (expanded q) generatedProfile trial 0 := by
  refine ⟨trial,?_,rfl,?_⟩
  · intro t
    refine ⟨by norm_num [allowed,trial,generatedProfile,generated,sample,data],coverageAll _ _,?_⟩
    intro i
    change checkBox sample trial t i
      (coord (1-2*trial.command t) 0 i - radius (diagonal (coord (1-2*trial.command t) 0) (coord 2 0)) i)
      (coord (1-2*trial.command t) 0 i + radius (diagonal (coord (1-2*trial.command t) 0) (coord 2 0)) i)
    simp only [span _ (coord 2 0) (by intro j; fin_cases j <;> norm_num [coord])]
    fin_cases i <;> norm_num [checkBox,tolerance,trial,sample,data,coord]
  · dsimp only [expanded,generatedProfile,generated,objective,trial,sample,data]
    norm_num [coord,q,Step,Coord,Fin.sum_univ_succ,Fin.sum_univ_zero]

theorem impossible (x : Plan q) : ¬ (submitted q).feasible sample x := by
  rintro ⟨_,⟨c,r,h0,r0,h⟩,_⟩
  obtain ⟨_,hr,box⟩ := h 0
  have bounds := box 0
  norm_num [trial,h0,r0,sample,scale,dataD,dataZ,data,invD,invZ,stack,lift,phys,coord,sum3,f3,f2,Channel,Obs,q,
    Option.forall,Option.elim,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,sum2,Fintype.sum_option,show (0 : Feature q) ≠ 2 by decide,show (1 : Feature q) ≠ 2 by decide,show (2 : Feature q) ≠ 0 by decide,show (2 : Feature q) ≠ 1 by decide,
    Fin.val_succ,Fin.val_zero,Fin.coe_castSucc] at bounds hr
  norm_num [hr] at bounds
  linarith only [bounds.1,bounds.2.1]

def frozen (p : Parameter) : ModelJudge.Model (Profile p) (Plan p) ℝ :=
  {expanded p with
   feasible := fun d x => (submitted p).feasible d.base x
   value := fun d x => (submitted p).value d.base x}

theorem strictDifference :
    (expanded q).accepts generatedProfile ∧
    Reachable (expanded q) generatedProfile trial 0 ∧
    (∀ x v, ¬ Reachable (frozen q) generatedProfile x v) ∧
    ¬ Equivalent (expanded q) (frozen q) := by
  have h : ∀ x v, ¬ Reachable (frozen q) generatedProfile x v := by
    rintro _ _ ⟨y,hy,_⟩
    exact impossible y hy
  exact ⟨admitted,permitted,h,fun g => h _ _ ((g.2 generatedProfile admitted _ _).mp permitted)⟩

/-- Decode the same physical command/disturbance/attack in the frozen
    Option enumeration. This only permutes the columns of the supplied inverse. -/
def swap {p : Parameter} : Channel p → Channel p
  | none => some (some none)
  | some none => some none
  | some (some none) => none
  | some (some (some j)) => some (some (some j))

def asInput {p : Parameter} (d : Input p) : Input p :=
  {d with pinvD := fun k i => d.pinvD k (swap i)}

theorem bijective {p : Parameter} (i : Channel p) : swap (swap i) = i := by
  rcases i with _|(_|(_|i)) <;> rfl
theorem roundTrip {p : Parameter} (d : Input p) : asInput (asInput d) = d := by
  simp [asInput,bijective]

theorem stackAgreement {p : Parameter} (x : Lift p) (u w a : ℝ) (i : Channel p) :
    Option.elim i u (fun j => Option.elim j w (fun k => Option.elim k a x)) =
      stack x u w a (swap i) := by
  rcases i with _|(_|(_|i)) <;> rfl

theorem restored : Reachable (submitted q) (asInput sample) trial 0 := by
  refine ⟨trial,?_,rfl,?_⟩
  · refine ⟨by intro t; norm_num [asInput,trial,sample,data],⟨(fun n => if n = 0 then lift (coord 0 0) else lift (coord 1 0)),
      rad,rfl,fun w => rfl,?_⟩,⟨0,0,rfl,rfl⟩⟩
    intro t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    norm_num [asInput,swap,rad,trial,Step,applyModel,sample,scale,dataD,dataZ,data,invD,invZ,stack,lift,phys,coord,sum3,f3,f2,Channel,Obs,q,
    Option.forall,Option.elim,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,sum2,Fintype.sum_option,show (0 : Feature q) ≠ 2 by decide,show (1 : Feature q) ≠ 2 by decide,show (2 : Feature q) ≠ 0 by decide,show (2 : Feature q) ≠ 1 by decide,
    Fin.val_succ,Fin.val_zero,Fin.coe_castSucc]
  · dsimp only [submitted,asInput,sample,data,trial]
    norm_num [coord,q,Step,Coord,Fin.sum_univ_succ,Fin.sum_univ_zero]

end
end ProfileChannels
#print axioms ProfileChannels.admitted
#print axioms ProfileChannels.projectedFormula
#print axioms ProfileChannels.coverageAll
#print axioms ProfileChannels.permitted
#print axioms ProfileChannels.impossible
#print axioms ProfileChannels.strictDifference
#print axioms ProfileChannels.bijective
#print axioms ProfileChannels.roundTrip
#print axioms ProfileChannels.stackAgreement
#print axioms ProfileChannels.restored
namespace ProfileChannels
open WholeReference PlanGraph Classical BoxChoice GeneratedBoxes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
variable {p : Parameter}

/-- On the manuscript side the first N indices are gaps and the final N
    are speeds. The public interface interleaves the same coordinates. -/
def alternating (i : Coord p) : Coord p :=
  ⟨if i.val < p.followers+1 then 2*i.val else 2*(i.val-(p.followers+1))+1,by
    have := i.isLt
    split <;> omega⟩
def blocked (i : Coord p) : Coord p :=
  ⟨if i.val%2 = 0 then i.val/2 else i.val/2+(p.followers+1),by
    have := i.isLt
    split <;> omega⟩
def layout (p : Parameter) : Coord p ≃ Coord p where
  toFun := alternating
  invFun := blocked
  left_inv := by
    intro i
    apply Fin.ext
    simp only [alternating,blocked]
    split_ifs <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    simp only [alternating,blocked]
    split_ifs <;> omega

def rearrange (x : Plan p) : Plan p :=
  ⟨x.command,fun t i => x.state t (alternating i)⟩

def layoutInput (d : Input p) : Input p :=
  {asInput d with
    measured := fun i => d.measured (alternating i)
    reference := fun i => d.reference (alternating i)
    physical := fun t i => d.physical t (alternating i)
    projectionError := fun i => d.projectionError (alternating i)
    encode := fun y => d.encode (fun i => y (blocked i))}

theorem undo (x : Plan p) (t : Step p) (i : Coord p) :
    (rearrange x).state t (blocked i) = x.state t i := by
  change x.state t (alternating (blocked i)) = _
  rw [show alternating (blocked i) = i from (layout p).apply_symm_apply i]

theorem encodeLift (d : Input p) (y : State p) :
    (layoutInput d).encode (fun i => y (alternating i)) = d.encode y := by
  have hy : (fun i => y (alternating (blocked i))) = y :=
    funext fun i => congrArg y ((layout p).apply_symm_apply i)
  exact congrArg d.encode hy

theorem alignedTolerance (d : Input p) (i : Coord p) :
    tolerance d (alternating i) =
      if i.val < p.followers+1 then d.gapTolerance else d.speedTolerance := by
  simp only [tolerance,alternating]
  split_ifs <;> first | rfl | omega

theorem alignedWeight (d : Input p) (i : Coord p) :
    weight d (alternating i) =
      (if i.val < p.followers+1 then d.gapWeight else d.speedWeight) *
      d.decay ^ (if i.val < p.followers+1 then i.val else i.val-(p.followers+1)) := by
  simp only [weight,alternating]
  split_ifs <;> first | omega | (congr 2; omega)

theorem alignedValue (d : Input p) (x : Plan p) :
    objective d x = (submitted p).value (layoutInput d) (rearrange x) := by
  unfold objective
  dsimp only [submitted,layoutInput,asInput,rearrange]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  rw [← Equiv.sum_comp (layout p)]
  apply Finset.sum_congr rfl
  intro i _
  change weight d (alternating i) * _ = _
  rw [alignedWeight]
  rfl
end
end ProfileChannels
#print axioms ProfileChannels.layout
#print axioms ProfileChannels.undo
#print axioms ProfileChannels.encodeLift
#print axioms ProfileChannels.alignedTolerance
#print axioms ProfileChannels.alignedWeight
#print axioms ProfileChannels.alignedValue
namespace ProfileChannels
open WholeReference PlanGraph Classical BoxChoice GeneratedBoxes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 7000
variable {p : Parameter}

abbrev Supports (p : Parameter) := Lift p × (Lift p → ℝ)

def matrix (d : Input p) (i : Feature p) (j : Channel p) :=
  ∑ k, d.encode (d.physical k.succ) i * d.pinvD k j

def outRow (d : Input p) (i : Coord p) (j : Feature p) :=
  ∑ k, d.physical k.succ i * d.pinvZ k j

def channel (z : Lift p) (u w a : ℝ) (i : Channel p) :=
  Option.elim i u (fun j => Option.elim j w (fun h => Option.elim h a z))

def inRadius (d : Input p) (r : Lift p → ℝ) (v : Channel p → ℝ) :=
  r (fun j => v (some (some (some j)))) +
    |d.disturbanceRadius * v (some none)| + |d.inputErrorRadius * v (some (some none))|

def advance (d : Input p) (u : ℝ) (z : Supports p) : Supports p :=
  let y := channel z.1 u d.leadSpeed 0
  let s := inRadius d z.2
  ⟨fun i => ∑ j, matrix d i j * y j,
   fun w => s (fun j => ∑ i, w i * matrix d i j) +
     (∑ k, ∑ i, (|w i * (-d.liftError i) * (∑ j, d.pinvD k j * y j)| +
       |w i| * s (fun j => -d.liftError i * d.pinvD k j))) +
     ∑ i, |w i * d.liftError i|⟩

def rollout (d : Input p) (x : Plan p) : ℕ → Supports p
  | 0 => ⟨d.encode d.measured,fun _ => 0⟩
  | n+1 => advance d (commandAt x n) (rollout d x n)

def output (d : Input p) (z : Supports p) : State p × State p :=
  ⟨fun i => ∑ j, outRow d i j * z.1 j,
   fun i => z.2 (outRow d i) + (∑ k,
     (|-d.projectionError i * (∑ j, d.pinvZ k j * z.1 j)| +
      z.2 (fun j => -d.projectionError i * d.pinvZ k j))) + |d.projectionError i|⟩

def stepOut (d : Input p) (x : Plan p) (t : Step p) := output d (rollout d x (t.val+1))

def stage (d : Input p) (x : Plan p) (t : Step p) (z : Supports p) :=
  ∀ i : Coord p, let b := output d z
                 let a := if i.val < p.followers+1 then d.gapTolerance else d.speedTolerance
                 d.reference i-a ≤ b.1 i-b.2 i ∧ b.1 i+b.2 i ≤ d.reference i+a ∧
                   b.1 i-b.2 i ≤ x.state t i ∧ x.state t i ≤ b.1 i+b.2 i

theorem normalized (d : Input p) (x : Plan p) (hh : 0 < p.horizon) :
    (submitted p).feasible d x ↔ ∀ t,
      allowed d.commandLimit (x.command t) ∧ stage d x t (rollout d x (t.val+1)) := by
  constructor
  · rintro ⟨a,⟨c,r,h0,r0,h⟩,_⟩ t
    have uniq : ∀ n, n ≤ p.horizon → (c n,r n) = rollout d x n := by
      intro n hn
      induction n with
      | zero => exact Prod.ext h0 (funext r0)
      | succ n ih =>
        have eq := ih (Nat.le_of_succ_le hn)
        let t : Step p := ⟨n,hn⟩
        have ht := h t
        rw [rollout,← eq,show commandAt x n = x.command t from dif_pos hn]
        exact Prod.ext (funext ht.1) (funext ht.2.1)
    refine ⟨a t,?_⟩
    rw [← uniq (t.val+1) t.isLt]
    exact (h t).2.2
  · intro h
    refine ⟨fun t => (h t).1,⟨fun n => (rollout d x n).1,fun n => (rollout d x n).2,
      rfl,fun _ => rfl,?_⟩,⟨_,(⟨0,hh⟩ : Step p),rfl,rfl⟩⟩
    intro t
    refine ⟨?_,?_,(h t).2⟩
    · intro i
      have go : rollout d x (Nat.succ t.val) = advance d (x.command t) (rollout d x t.val) := by
        rw [rollout,show commandAt x t.val = x.command t from dif_pos t.isLt]
      dsimp only
      rw [go]
      rfl
    · intro w
      have go : rollout d x (Nat.succ t.val) = advance d (x.command t) (rollout d x t.val) := by
        rw [rollout,show commandAt x t.val = x.command t from dif_pos t.isLt]
      dsimp only
      rw [go]
      rfl


def spaces (d : Input p) (x : Plan p) (t : Step p) : State p × State p :=
  let y := stepOut (layoutInput d) (rearrange x) t
  (fun i => y.1 (blocked i),fun i => y.2 (blocked i))

def algorithm (d : Input p) := generated d (fun x t => (spaces d x t).1)
  (fun x t => (spaces d x t).2)

/-- The proof obligations concern the generated envelope alone. They
    do not mention feasibility, the controller's cost or any chosen plan. -/
def SoundEnvelope (d : Input p) : Prop := ∀ x t,
  (∀ i, 0 ≤ (spaces d x t).2 i) ∧
    ∀ y ∈ projected d x t, ∀ i, |y i - (spaces d x t).1 i| ≤ (spaces d x t).2 i

def checked (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => domain d ∧ SoundEnvelope d
  feasible := fun d x => (expanded p).feasible (algorithm d) x
  observe := fun _ x => x
  value := objective
  sense := .min

def decoded (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  {checked p with
   feasible := fun d x => (submitted p).feasible (layoutInput d) (rearrange x)
   value := fun d x => (submitted p).value (layoutInput d) (rearrange x)}

theorem boxTest (d : Input p) (x : Plan p) (t : Step p) :
    (∀ i, checkBox d x t i ((spaces d x t).1 i - (spaces d x t).2 i)
      ((spaces d x t).1 i + (spaces d x t).2 i)) ↔
    stage (layoutInput d) (rearrange x) t
      (rollout (layoutInput d) (rearrange x) (t.val+1)) := by
  have reorder : ∀ f : Coord p → Prop,
      (∀ i, f i) ↔ (∀ j, f (alternating j)) :=
    fun f => ⟨fun h j => h _, fun h j => (show alternating (blocked j) = j from
      (layout p).apply_symm_apply j) ▸ h (blocked j)⟩
  rw [reorder]
  dsimp only [spaces,stepOut,checkBox,stage]
  simp only [show ∀ i : Coord p, blocked (alternating i) = i from (layout p).left_inv,alignedTolerance]
  exact Iff.rfl

theorem sameFeasible (d : Input p) (x : Plan p) (hd : domain d) (he : SoundEnvelope d) :
    (checked p).feasible d x ↔ (decoded p).feasible d x := by
  change (expanded p).feasible (algorithm d) x ↔ (submitted p).feasible (layoutInput d) (rearrange x)
  unfold algorithm
  rw [normalized _ _ hd.1,supportTest _ _ _ _ (fun t => (he x t).1)]
  apply forall_congr'
  intro t
  exact ⟨fun h => ⟨h.1,(boxTest d x t).mp h.2.2⟩,
         fun h => ⟨h.1,(he x t).2,(boxTest d x t).mpr h.2⟩⟩

theorem generatedGraph (p : Parameter) : Equivalent (checked p) (decoded p) := by
  refine ⟨rfl,?_⟩
  intro d hd plan value
  constructor
  · rintro ⟨x,hx,ho,hv⟩
    exact ⟨x,(sameFeasible d x hd.1 hd.2).mp hx,ho,(alignedValue d x).symm.trans hv⟩
  · rintro ⟨x,hx,ho,hv⟩
    exact ⟨x,(sameFeasible d x hd.1 hd.2).mpr hx,ho,(alignedValue d x).trans hv⟩

theorem sampleOutput (x : Plan q) (t : Step q) :
    spaces sample x t = (coord (1-2*x.command t) 0,coord 2 0) := by
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  have ha : @alternating q = id := by funext i; fin_cases i <;> rfl
  have hb : @blocked q = id := by funext i; fin_cases i <;> rfl
  have hu : layoutInput sample = asInput sample := by simp [layoutInput,ha,hb,asInput]
  have hx : rearrange x = x := by simp [rearrange,ha]
  unfold spaces
  rw [hu,hx]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [stepOut,rollout,output,advance,matrix,channel,outRow,inRadius,commandAt,
      asInput,swap,hb,sample,scale,dataD,dataZ,data,invD,invZ,stack,lift,phys,coord,sum3,f3,f2,Channel,Obs,q,
    Option.forall,Option.elim,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,sum2,Fintype.sum_option,show (0 : Feature q) ≠ 2 by decide,show (1 : Feature q) ≠ 2 by decide,show (2 : Feature q) ≠ 0 by decide,show (2 : Feature q) ≠ 1 by decide,
    Fin.val_succ,Fin.val_zero,Fin.coe_castSucc]
  all_goals ring

theorem sampleAdmitted : (checked q).accepts sample := by
  refine ⟨admitted,?_⟩
  intro x t
  rw [sampleOutput]
  have hr : ∀ i, 0 ≤ coord 2 0 i := by intro i; fin_cases i <;> norm_num [coord]
  exact ⟨hr,(coverage (coord (1-2*x.command t) 0) (coord 2 0) hr _).mp (coverageAll x t)⟩
end
end ProfileChannels
#print axioms ProfileChannels.normalized
#print axioms ProfileChannels.boxTest
#print axioms ProfileChannels.sameFeasible
#print axioms ProfileChannels.generatedGraph
#print axioms ProfileChannels.sampleOutput
#print axioms ProfileChannels.sampleAdmitted
