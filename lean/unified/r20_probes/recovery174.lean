import Current
open WholeReference Routes
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 3200000
noncomputable section
namespace Recovery174
variable {p : Parameter} {n : Nat}

/- Repacking records no arbitrary clock at an artificial origin and
   normalizes an artificial terminal rank. Describe the full set of possible
   completions. Every other coordinate comes from the submitted observation. -/
structure Aux (p : Parameter) where
  robotOrigin : Robot p → ℝ
  pickerOrigin : Picker p → ℝ
  robotEnd : Robot p → Nat
  pickerEnd : Picker p → Nat
  queueEnd : Shelf p → Nat

def read (x : Plan p) : Aux p :=
  ⟨fun r => x.robotArrival r (first p.shelves),
   fun a => x.pickerArrival a (first p.shelves),
   fun r => (x.robotPath r).order (last p.shelves),
   fun a => (x.pickerPath a).order (last p.shelves),
   fun s => (x.queue s).order (last p.robots)⟩

def setRank (r : Path n) (k : Nat) : Path n :=
  {r with order := fun i => if i = last n then k else r.order i}
def restore (x : Plan p) (u : Aux p) : Plan p :=
  {x with
    robotPath := fun r => setRank (x.robotPath r) (u.robotEnd r)
    pickerPath := fun a => setRank (x.pickerPath a) (u.pickerEnd a)
    queue := fun s => setRank (x.queue s) (u.queueEnd s)
    robotArrival := fun r j => if j = first p.shelves then u.robotOrigin r else x.robotArrival r j
    pickerArrival := fun a j => if j = first p.shelves then u.pickerOrigin a else x.pickerArrival a j}

-- Exactly the incoming order inequalities at the artificial terminal.
def bound (r : Path n) (M : ℝ) (k : Nat) :=
  ∀ i, i ≠ last n →
    (r.order i : ℝ) + 1 - M * (1 - bit (r.arc i (last n))) ≤ k

def allowed (d : Input p) (x : Plan p) (u : Aux p) :=
  (∀ r, 0 ≤ u.robotOrigin r) ∧ (∀ a, 0 ≤ u.pickerOrigin a) ∧
  (∀ r, bound (x.robotPath r) d.pathM (u.robotEnd r)) ∧
  (∀ a, bound (x.pickerPath a) d.pathM (u.pickerEnd a)) ∧
  (∀ s, bound (x.queue s) d.serviceOrderM (u.queueEnd s))

lemma terminal {r : Path n} {v : Fin n → Bool} {M : ℝ} (h : pathOk r v M) :
    bound r M (r.order (last n)) :=
  fun i hi => h.2.2.2.2.2 i (last n) hi hi different

lemma capped {r : Path n} {v : Fin n → Bool} {M : ℝ} (h : pathOk r v M) :
    bound (cap r v) M (r.order (last n)) := by
  intro i hi
  simpa only [cap,if_neg hi] using terminal h i hi

lemma path {r : Path n} {v : Fin n → Bool} {M : ℝ} {k : Nat} (h : pathOk r v M)
    (b : bound r M k) : pathOk (setRank r k) v M := by
  refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2.1,?_,?_⟩
  · simpa only [setRank,if_neg (Ne.symm different)] using h.1
  · intro i
    simpa only [setRank,if_neg (nonterminal i)] using h.2.2.2.2.1 i
  · intro i j ne hi hj
    by_cases e : j = last n
    · subst j
      simpa only [setRank,if_neg hi,if_pos rfl] using b i hi
    · simpa only [setRank,if_neg hi,if_neg e] using h.2.2.2.2.2 i j ne hi hj

lemma own {d : Input p} {x : Plan p} {t : ℝ} (h : (model p).feasible d (x,t)) :
    allowed d x (read x) ∧ allowed d (repack x) (read x) := by
  obtain ⟨_,⟨ra,pa,_⟩,rp,pp,qp,_⟩ := h
  exact ⟨⟨fun r => (ra r _).1,fun a => (pa a _).1,
      fun r => terminal (rp r),fun a => terminal (pp a),fun s => terminal (qp s)⟩,
    ⟨fun r => (ra r _).1,fun a => (pa a _).1,
      fun r => capped (rp r),fun a => capped (pp a),fun s => capped (qp s)⟩⟩

lemma undo {α : Type} (i : Node n) (f : Node n → α) :
    ∀ j, (if j = i then f i else f j) = f j := by
  intro j
  by_cases e : j = i <;> simp [e]

lemma undoTwice {α : Type} (i : Node n) (f : Node n → α) (b : α) :
    ∀ j, (if j = i then f i else if j = i then b else f j) = f j := by
  intro j
  by_cases e : j = i <;> simp [e]

lemma self (x : Plan p) : restore x (read x) = x := by
  simp only [restore,read,setRank,undo]

lemma roundTrip (x : Plan p) : restore (repack x) (read x) = x := by
  simp only [restore,read,repack,setRank,cap,undoTwice]

lemma restoreFeasible {d : Input p} {x : Plan p} {t : ℝ} (h : (model p).feasible d (x,t))
    {u : Aux p} (a : allowed d x u) : (model p).feasible d (restore x u,t) := by
  obtain ⟨ha,⟨ra,pa,rt,pt,mov,meet,serial⟩,rp,pp,qp,upper,r,att⟩ := h
  obtain ⟨r0,p0,re,pe,qe⟩ := a
  refine ⟨ha,⟨?_,?_,?_,?_,?_,?_,serial⟩,fun i => path (rp i) (re i),
    fun i => path (pp i) (pe i),fun i => path (qp i) (qe i),?_,r,?_⟩
  · intro i j
    by_cases e : j = first p.shelves
    · subst j
      exact ⟨by simpa only [restore,if_pos rfl] using r0 i,fun ne => (ne rfl).elim⟩
    · simpa only [restore,setRank,if_neg e] using ra i j
  · intro i j
    by_cases e : j = first p.shelves
    · subst j
      exact ⟨by simpa only [restore,if_pos rfl] using p0 i,fun ne => (ne rfl).elim⟩
    · simpa only [restore,setRank,if_neg e] using pa i j
  · intro i s
    simpa only [restore,if_neg (noninitial s)] using rt i s
  · intro i s
    simpa only [restore,if_neg (noninitial s)] using pt i s
  · intro i s j ne ns
    simpa only [restore,setRank,duration,if_neg ne] using mov i s j ne ns
  · intro i s b
    simpa only [restore,if_neg (noninitial s)] using meet i s b
  · intro i
    simpa only [restore,if_neg different] using upper i
  · simpa only [restore,if_neg different] using att

-- Guard the live observation *before* using its raw coordinates.
theorem observation (p : Parameter) (d : Input p) (x : (submitted p).Raw d) :
    (submitted p).observe d x = x := rfl

def completed (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun d => (submitted p).Raw d × Aux p
  accepts := (model p).accepts
  feasible := fun d z => (submitted p).feasible d z.1 ∧ allowed d ((submitted p).observe d z.1) z.2
  observe := fun d z => restore ((submitted p).observe d z.1) z.2
  value := fun d z => (submitted p).value d z.1
  sense := (submitted p).sense

-- Every live decision can be kept literally unchanged. Completion cannot
-- silently filter any submitted point, even at the artificial coordinates.
theorem unchanged (p : Parameter) (d : Input p) (hd : (model p).accepts d)
    (x : (submitted p).Raw d) (hx : (submitted p).feasible d x) :
    ∃ u, (completed p).feasible d (x,u) ∧
      (completed p).observe d (x,u) = (submitted p).observe d x ∧
      (completed p).value d (x,u) = (submitted p).value d x := by
  have hf : (model p).feasible d (x,(submitted p).value d x) := R20.fromArc hd hx
  refine ⟨read ((submitted p).observe d x),⟨hx,?_⟩,self _,rfl⟩
  rw [observation]
  exact (own hf).1

theorem graph (p : Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (completed p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd y hy
    obtain ⟨hf,hv⟩ := R20.toArc hd.2.1 hd.2.2.1 hy
    refine ⟨(repack y.1,read y.1),⟨hf,?_⟩,?_,hv⟩
    · exact (own (x := y.1) (t := y.2) hy).2
    · exact roundTrip y.1
  · intro d hd z hz
    obtain ⟨x,u⟩ := z
    have hf : (model p).feasible d (x,(submitted p).value d x) := R20.fromArc hd hz.1
    exact ⟨_,restoreFeasible hf hz.2,rfl,rfl⟩

end Recovery174
end
#print axioms Recovery174.observation
#print axioms Recovery174.unchanged
#print axioms Recovery174.roundTrip
#print axioms Recovery174.restoreFeasible
#print axioms Recovery174.graph
