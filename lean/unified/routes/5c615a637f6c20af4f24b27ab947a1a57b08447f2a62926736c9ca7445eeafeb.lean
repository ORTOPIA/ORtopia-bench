import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 7000000
variable {p : GParam}
def padded (d : GInput p) := ∀ i k a, k ∉ d.busPhase i → d.demand i k a = 0
def reference (p : GParam) := {model p with
  accepts := fun d => (model p).accepts d ∧ padded d}
def allBalances (d : GInput p) (x : State p) (other : OtherEnd p) : Prop :=
  (∀ i k a, (k ∉ d.busPhase i → x.served i k a = 0) ∧ (k ∈ d.busPhase i →
    box 0 (x.served i k a) (d.demand i k a) ∧
    (∑ g, if d.genBus g = i then x.generation g k a else 0) - x.served i k a =
    ∑ e, if d.head e = i then x.flow e k a else if d.tail e = i then other e k a else 0)) ∧
  (∀ g k a, (k ∉ d.genPhase g → x.generation g k a = 0) ∧ (k ∈ d.genPhase g →
    (a = false → 0 ≤ x.generation g k a) ∧ x.generation g k a ≤ d.cap g k a * bit (x.gen g) ∧
    x.generation g k a ≤ d.cap g k a * x.connected (d.genControl g))) ∧
  ∀ k a (criticalOnly : Bool), let use := fun i => (criticalOnly = false ∨ d.critical i = true)
    (if criticalOnly then d.criticalService else d.totalService) * (∑ i, if use i then d.demand i k a else 0)
      ≤ ∑ i, if use i then x.served i k a else 0


def allPhases (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Paper p
  accepts := (gold p).accepts
  feasible := fun d y => project d y.build ∧ ∀ s,
    let v := y.stages s
    let f := y.ends s
    asset d y.build s v ∧ allBalances d v f ∧ control d v ∧ everyCycle d v (y.cycles s) ∧
      electrical d v f ∧ (∀ e k a, v.flow e k a + f e k a = 0) ∧
      (∀ i k, k ∉ d.busPhase i → v.voltage i k = 0)
  observe := fun _ y => y.build
  value := fun d y => invoice d y.build
  sense := .min


lemma totals (d : GInput p) (k : Phase) (u : Bus p → ℝ)
    (no : ∀ i, k ∉ d.busPhase i → u i = 0) (b : Bool) :
    (∑ i, if k ∈ d.busPhase i ∧ (b = false ∨ d.critical i = true) then u i else 0) =
    ∑ i, if b = false ∨ d.critical i = true then u i else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : k ∈ d.busPhase i
  · simp [hi]
  · simp [hi,no i hi]
lemma all_iff (d : GInput p) (h : padded d) (x : State p) (e : OtherEnd p) :
    balances d x e ↔ allBalances d x e := by
  unfold balances allBalances
  refine and_congr_right (fun f => and_congr_right (fun _ => ?_))
  refine forall_congr' (fun k => forall_congr' (fun a => forall_congr' (fun b => ?_)))
  dsimp only
  rw [totals d k (fun i => d.demand i k a) (fun i => h i k a) b,
      totals d k (fun i => x.served i k a) (fun i => (f i k a).1) b]
lemma matchAll (d : GInput p) (h : padded d) (y : Paper p) :
    (raw p).feasible d y ↔ (allPhases p).feasible d y := by
  dsimp only [raw,allPhases]
  simp only [all_iff d h]
theorem projected (p : GParam) : PlanGraph.Equivalent (reference p) (allPhases p) := by
  refine ⟨rfl,?_⟩
  intro d hd x v
  refine ((fullClaim p).2 d hd.1 x v).trans ?_
  constructor
  · rintro ⟨y,hy,e,o⟩
    exact ⟨y,(matchAll d hd.2 y).mp hy,e,o⟩
  · rintro ⟨y,hy,e,o⟩
    exact ⟨y,(matchAll d hd.2 y).mpr hy,e,o⟩

-- Encode the manuscript variables in exactly the product type the frozen submission uses.
abbrev Payload (p : GParam) := ((GPlan p) × (((Fin (WholeReference.Parameter.scenarios p)) → (((Fin (WholeReference.Parameter.lines p)) ⊕ (Fin (WholeReference.Parameter.commEdges p))) → (Bool))) × (((Fin (WholeReference.Parameter.scenarios p)) → (((Fin (WholeReference.Parameter.lines p)) ⊕ (Fin (WholeReference.Parameter.commEdges p))) → (Bool))) × (((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.lines p)) → (Bool))) × (((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.generators p)) → (Bool))) × (((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.lines p)) → ((Bool) → (Bool)))) × (((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.cycles p)) → ((Fin (WholeReference.Parameter.lines p)) → (Bool)))) × (((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.commNodes p)) → (ℝ))) × (((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.commEdges p)) → (ℝ))) × (((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.generators p)) → ((Fin (3)) → ((Bool) → (ℝ))))) × (((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.buses p)) → ((Fin (3)) → ((Bool) → (ℝ))))) × (((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.lines p)) → ((Bool) → ((Fin (3)) → ((Bool) → (ℝ)))))) × ((Fin (WholeReference.Parameter.scenarios p)) → ((Fin (WholeReference.Parameter.buses p)) → ((Fin (3)) → (ℝ))))))))))))))))
def put (a : Paper p) : Payload p :=
  (a.build,fun s => (a.stages s).available,fun s => (a.stages s).harden,
    fun s e => (a.stages s).switch (.inl e),fun s => (a.stages s).gen,
    fun s => (a.stages s).direction,a.cycles,fun s => (a.stages s).connected,
    fun s => (a.stages s).commFlow,fun s => (a.stages s).generation,fun s => (a.stages s).served,
    (fun s e b => if b then a.ends s e else (a.stages s).flow e),fun s => (a.stages s).voltage)
def read (y : Payload p) : Paper p :=
  let a := y.2.1
  let h := y.2.2.1
  let w := y.2.2.2.1
  let g := y.2.2.2.2.1
  let dir := y.2.2.2.2.2.1
  let q := y.2.2.2.2.2.2.1
  let links := y.2.2.2.2.2.2.2.1
  let flux := y.2.2.2.2.2.2.2.2.1
  let gen := y.2.2.2.2.2.2.2.2.2.1
  let served := y.2.2.2.2.2.2.2.2.2.2.1
  let power := y.2.2.2.2.2.2.2.2.2.2.2.1
  let volts := y.2.2.2.2.2.2.2.2.2.2.2.2
  ⟨y.1,fun s => ⟨a s,h s,Sum.elim (w s) (fun _ => false),g s,
    fun e => a s (.inl e) && !(w s e),fun _ => false,dir s,fun e => power s e false,
    gen s,served s,volts s,flux s,links s⟩,q,fun s e => power s e true⟩
lemma lossless (y : Payload p) : put (read y) = y := by
  rcases y with ⟨b,a,h,w,g,di,q,links,flux,gen,z,f,v⟩
  have h' : (fun s e (t:Bool) => if t then f s e true else f s e false) = f := by
    funext s e t; cases t <;> rfl
  dsimp only [read,put,Sum.elim_inl]
  rw [h']
lemma reconstructed (d : GInput p) (a : Paper p) (s : Scenario p)
    (ha : asset d a.build s (a.stages s)) :
    (read (put a)).stages s = {a.stages s with cycleEdge := fun _ => false} := by
  have join : Sum.elim (fun e => (a.stages s).switch (.inl e)) (fun _ : Wire p => false) =
      (a.stages s).switch := by
    funext e
    cases e with
    | inl _ => rfl
    | inr w => exact (ha.2.2.1 w).symm
  have diff : (fun e => (a.stages s).available (.inl e) && !(a.stages s).switch (.inl e)) =
      (a.stages s).active := by
    funext e
    have r := (ha.2.1 e).2.2.2
    cases he : (a.stages s).available (.inl e) <;>
      cases hw : (a.stages s).switch (.inl e) <;>
      cases hk : (a.stages s).active e <;> norm_num [bit,he,hw,hk] at r ⊢
  dsimp only [read,put]
  rw [join,diff]
  simp only [Bool.false_eq_true, if_false]
lemma staged (d : GInput p) (a : Paper p) (h : (allPhases p).feasible d a) :
    (allPhases p).feasible d (read (put a)) := by
  refine ⟨h.1,?_⟩
  intro s
  have hs := h.2 s
  dsimp only
  rw [reconstructed d a s hs.1]
  exact hs
-- The two aggregate service rows below are copied from the frozen expression unchanged.
def service (d : GInput p) (x : Payload p) : Prop := (∀ v1045 : (Fin (WholeReference.Parameter.scenarios p)), (∀ v1049 : (Fin (3)), (∀ v1052 : (Bool), (((∑ v1056 : (Fin (WholeReference.Parameter.buses p)), (if (((WholeReference.Input.critical d) v1056) = (true)) then ((Prod.fst (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd x))))))))))) v1045 v1056 v1049 v1052) else ((0) : (ℝ)))) ≥ ((WholeReference.Input.criticalService d) * (∑ v1090 : (Fin (WholeReference.Parameter.buses p)), (if (((WholeReference.Input.critical d) v1090) = (true)) then ((WholeReference.Input.demand d) v1090 v1049 v1052) else ((0) : (ℝ)))))) ∧ ((∑ v1111 : (Fin (WholeReference.Parameter.buses p)), ((Prod.fst (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd (Prod.snd x))))))))))) v1045 v1111 v1049 v1052)) ≥ ((WholeReference.Input.totalService d) * (∑ v1135 : (Fin (WholeReference.Parameter.buses p)), ((WholeReference.Input.demand d) v1135 v1049 v1052))))))))
lemma exposed (d : GInput p) (x : Payload p) (h : (submitted p).feasible d x) :
    service d x := h.2.2.2.2.2.2.2.2.2.2.2.1
lemma serviceOK (d : GInput p) (x : Payload p) (h : (allPhases p).feasible d (read x)) :
    service d x := by
  intro s k u
  have hx := (h.2 s).2.1.2.2 k u
  have a := hx true
  have b := hx false
  simpa only [read,Bool.true_eq_false,or_false,false_or,true_or,if_true,if_false]
    using And.intro a b
def numbered (p : GParam) := {submitted p with
  feasible := fun d x => (allPhases p).feasible d (read x) ∧ service d x}
lemma transcode (p : GParam) : PlanGraph.Equivalent (allPhases p) (numbered p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ a h
    have u := staged d a h
    exact ⟨put a,⟨u,serviceOK _ _ u⟩,rfl,(bill d ⟨a.build,a.stages⟩ h.1).symm⟩
  · intro d _ x h
    exact ⟨read x,h.1,rfl,bill d ⟨(read x).build,(read x).stages⟩ h.1.1⟩
theorem result (p : GParam) : PlanGraph.Equivalent (reference p) (numbered p) ∧
    (∀ x : Payload p, put (read x) = x) ∧
    (∀ (d : GInput p) (x : Payload p),
      ((submitted p).feasible d x → service d x) ∧
      ((numbered p).feasible d x → service d x) ∧
      (submitted p).value d x = (numbered p).value d x) := by
  refine ⟨⟨rfl,?_⟩,lossless,fun d x => ⟨exposed d x,fun h => h.2,rfl⟩⟩
  intro d hd x v
  exact ((projected p).2 d hd x v).trans ((transcode p).2 d hd.1 x v)
end R15
end
#check R15.result
#print axioms R15.result
