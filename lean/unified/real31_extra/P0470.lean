-- Both transfers are on the currently compiled raw submission. The only
-- discarded public coordinate is waiting at a sink with no outgoing arcs.
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
noncomputable section
namespace Fleet31
open Classical WholeReference Fleet
attribute [local instance] Classical.propDecidable
open scoped BigOperators
variable {p : Parameter} {d : Input p}

def project (b : Plan p) : Plan p :=
  { b with waiting := fun s k i => if i = terminal then 0 else b.waiting s k i }

theorem masked (u : Finset (Node p)) (f : Node p → ℝ) :
    (∑ j, if j ∈ u then f j else 0) = ∑ j ∈ u, f j := by
  rw [← Finset.sum_filter]
  simp

def upload (d : Input p) (x : Decision p) : (submitted p).Raw d :=
  (project x.toPlan,x.payload,x.energy,x.droneTime,x.truckTime,x.serve,x.ready,x.retrieval,
    x.before,x.afterWindow,fun s i => if cust i then x.early s i else 0,
    fun s i => if cust i then x.late s i else 0,x.returnLate)

theorem forward (hd : (gold p).accepts d) (x : Decision p) (hx : (gold p).feasible d x) :
    (submitted p).feasible d (upload d x) := by
  obtain ⟨_,r,w,t,c,f⟩ := (law hd x _).mpr ⟨complete p,hx⟩
  change routes d x.toPlan at r
  change ∀ k, weights d x k at w
  change ∀ s k i j,arc i j → linkTime d x s k i j at t
  change ∀ s i, sync d x s i at c
  change ∀ s k, final d x s k at f
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k i
    refine ⟨?_,fun _ => ⟨((w k).1 i).1,((w k).1 i).2.1⟩,?_⟩
    · intro off
      exact congrArg bit (roadOnly r k i off)
    intro s
    have e := (c s i).2.2 k
    refine ⟨?_,e.2.1,e.1,(c s i).1,e.2.2.1,?_,?_,(f s k).1⟩
    · change if i = terminal then (project x.toPlan).waiting s k i = 0
        else (project x.toPlan).waiting s k i ≥ 0
      by_cases h : i = terminal
      · simp [project,h]
      · simpa only [project,if_neg h] using e.2.2.2.1
    · change 0 ≤ if cust i then x.early s i else 0
      split
      · exact ((c s i).2.1 (by assumption)).1
      · exact le_rfl
    · change 0 ≤ if cust i then x.late s i else 0
      split
      · exact ((c s i).2.1 (by assumption)).2.1
      · exact le_rfl
  · intro k i j h
    obtain ⟨a,b,g⟩ := r.1 k i j h
    simp [upload,project,a,b,g]
  · intro k
    obtain ⟨u,v,_⟩ := r.2.2.1 k
    exact ⟨u.1,u.2.1,v.1,v.2.1⟩
  · intro k i hi
    obtain ⟨u,v,_⟩ := r.2.2.1 k
    exact ⟨u.2.2 i hi,v.2.2 i hi⟩
  · exact fun i h => (r.2.2.2 i h).1
  · exact fun i h => (r.2.2.2 i h.1).2.1 h.2
  · exact fun k i h => ((r.2.2.2 i (hd.1 i h)).2.2.2.2 k).1 h
  · exact fun k i h => ((r.2.2.2 i h).2.2.2.2 k).2
  · exact fun i h => ⟨(r.2.2.2 i h).2.2.1,(r.2.2.2 i h).2.2.2.1⟩
  · exact fun k => (r.2.2.1 k).2.2.1
  · exact fun k => (r.2.2.1 k).2.2.2
  · exact fun k i j h => (((w k).2 i j h.1).1 h.2).1
  · exact fun k i j h => (((w k).2 i j h.1).2 h.2).1
  · intro k i hi
    simp only [masked]
    exact ((w k).1 i).2.2 hi
  · exact fun k i j h => (((w k).2 i j h.1).1 h.2).2
  · exact fun k i j h => (((w k).2 i j h.1).2 h.2).2
  · exact fun s k i j h => (t s k i j h.1).1 h.2
  · intro s k i j h
    simp only [masked]
    exact ((t s k i j h.1).2.1 h.2).1
  · intro s k i j h
    simp only [masked]
    exact ((t s k i j h.1).2.1 h.2).2
  · intro s k i j h
    have hi : i ≠ terminal := h.1
    simp only [upload,project,if_neg hi,masked]
    exact (t s k i j h).2.2.1
  · intro s k i j h
    have hi : i ≠ terminal := h.1
    simp only [upload,project,if_neg hi,masked]
    exact (t s k i j h).2.2.2
  · exact fun s k i h => ((c s i).2.2 k).2.2.2.2.1 h
  · exact fun s k i h => (((c s i).2.2 k).2.2.2.2.2 h).1
  · exact fun s k i h => (((c s i).2.2 k).2.2.2.2.2 h).2
  · intro s i hi
    have h := ((c s i).2.1 hi).2.2
    have ci : cust i := hi
    simp only [upload,if_pos ci]
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro s i hi
    have h := ((c s i).2.1 hi).2.2.2.2.2
    have ci : cust i := hi
    simp only [upload,if_pos ci]
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · exact fun s i h => ((c s i).2.1 h).2.2.2.2.2.2.2.2
  · intro s k
    simp only [masked]
    exact (f s k).2

theorem forwardCost (hd : (gold p).accepts d) (x : Decision p) (hx : (gold p).feasible d x) :
    (submitted p).value d (upload d x) = (gold p).value d x := by
  rw [← cost x ((routesEq hd _).mpr hx.1)]
  unfold submitted
  dsimp only [upload,project]
  simp only [masked,bill,bit,arc,cust,depot,terminal,flyTime,Nat.cast_add,Nat.cast_one]
  simp (config := {contextual := true})

def download (d : Input p) (y : (submitted p).Raw d) : Decision p :=
  ⟨y.1,fun k i => y.2.1 k (if i = terminal then depot else i),
   fun k i => y.2.2.1 k (if i = terminal then depot else i),
   y.2.2.2.2.1,y.2.2.2.1,y.2.2.2.2.2.2.1,
   fun s i => if Nonempty (Pair p) then y.2.2.2.2.2.1 s i else 0,
   y.2.2.2.2.2.2.2.2.2.2.1,y.2.2.2.2.2.2.2.2.2.2.2.1,y.2.2.2.2.2.2.2.2.2.2.2.2,
   y.2.2.2.2.2.2.2.2.1,y.2.2.2.2.2.2.2.2.2.1,y.2.2.2.2.2.2.2.1⟩

theorem noBit (b : Bool) : bit b = 0 → b = false := by cases b <;> norm_num [bit]
theorem noArc (a b c : Bool) : bit a + bit b + bit c = 0 →
    a = false ∧ b = false ∧ c = false := by cases a <;> cases b <;> cases c <;> norm_num [bit]

theorem backward (hd : (gold p).accepts d) (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) :
    (gold p).feasible d (download d y) := by
  refine ((law hd (download d y) (fun _ _ => 1)).mp ?_).2
  refine ⟨complete p,?_,?_,?_,?_,?_⟩
  · change routes d y.1
    refine ⟨?_,?_,?_,?_⟩
    · exact fun k i j h => noArc _ _ _ (hy.2.1 k i j h)
    · exact fun k i hi => noBit _ ((hy.1 k i).1 (fun h => hi (hd.1 i h)))
    · intro k
      have h := hy.2.2.1 k
      exact ⟨⟨h.1,h.2.1,fun i hi => (hy.2.2.2.1 k i hi).1⟩,
             ⟨h.2.2.1,h.2.2.2,fun i hi => (hy.2.2.2.1 k i hi).2⟩,hy.2.2.2.2.2.2.2.2.2.1 k,hy.2.2.2.2.2.2.2.2.2.2.1 k⟩
    · intro i h
      exact ⟨hy.2.2.2.2.1 i h,fun e => hy.2.2.2.2.2.1 i ⟨h,e⟩,(hy.2.2.2.2.2.2.2.2.1 i h).1,(hy.2.2.2.2.2.2.2.2.1 i h).2,
          fun k => ⟨hy.2.2.2.2.2.2.1 k i,hy.2.2.2.2.2.2.2.1 k i h⟩⟩
  · intro k
    change weights d (download d y) k
    constructor
    · intro i
      have nz : depot (p:=p) ≠ terminal := by
        intro q;have w : (0:ℕ) = p.customers+1 := congrArg Fin.val q;omega
      by_cases hi : i = terminal
      · simp only [download,if_pos hi]
        exact ⟨((hy.1 k depot).2.1 nz).1,((hy.1 k depot).2.1 nz).2,fun h => (h hi).elim⟩
      · have h := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k i hi
        simp only [masked] at h
        simp only [download,if_neg hi]
        exact ⟨((hy.1 k i).2.1 hi).1,((hy.1 k i).2.1 hi).2,fun _ => h⟩
    · intro i j h
      constructor
      · intro eligible
        have hj := (hd.1 j eligible).2
        simp only [download,if_neg hj,if_neg h.1]
        exact ⟨hy.2.2.2.2.2.2.2.2.2.2.2.1 k i j ⟨h,eligible⟩,hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k i j ⟨h,eligible⟩⟩
      · intro eligible
        simp only [download,if_neg h.1]
        exact ⟨hy.2.2.2.2.2.2.2.2.2.2.2.2.1 k i j ⟨h,eligible⟩,hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k i j ⟨h,eligible⟩⟩
  · intro s k i j h
    change linkTime d (download d y) s k i j
    have h17 := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k i j
    have h18 := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k i j
    have h19 := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k i j h
    have h20 := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k i j h
    simp only [masked] at h17 h18 h19 h20
    have live : Nonempty (Pair p) := ⟨k⟩
    simp only [linkTime,download,if_pos live]
    exact ⟨fun e => hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k i j ⟨h,e⟩,fun e => ⟨h17 ⟨h,e⟩,h18 ⟨h,e⟩⟩,h19,h20⟩
  · intro s i
    change sync d (download d y) s i
    refine ⟨?_,?_,?_⟩
    · by_cases live : Nonempty (Pair p)
      · simp only [download,if_pos live]
        exact ((hy.1 live.some i).2.2 s).2.2.2.1
      · simp [download,live]
    · intro h
      have live : Nonempty (Pair p) := by
        by_contra nh
        letI : IsEmpty (Pair p) := ⟨fun a => nh ⟨a⟩⟩
        have g : (∑ k,heads y.1 k i) = 1 := hy.2.2.2.2.1 i h
        simp at g
      have z := ((hy.1 live.some i).2.2 s).2.2.2.2.2
      have a := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s i h
      have b := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s i h
      simp only [download,if_pos live]
      exact ⟨z.1,z.2.1,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s i h⟩
    · intro k
      have live : Nonempty (Pair p) := ⟨k⟩
      have z := (hy.1 k i).2.2 s
      simp only [download,if_pos live]
      refine ⟨z.2.2.1,z.2.1,z.2.2.2.2.1,?_,hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k i,fun h => ⟨hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k i h,hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k i h⟩⟩
      have wait := z.1
      split at wait
      · exact le_of_eq wait.symm
      · exact wait
  · intro s k
    have h := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s k
    simp only [masked] at h
    exact ⟨((hy.1 k depot).2.2 s).2.2.2.2.2.2.2,h⟩

theorem backwardCost (hd : (gold p).accepts d) (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) :
    (gold p).value d (download d y) = (submitted p).value d y := by
  rw [← cost _ ((routesEq hd _).mpr (backward hd y hy).1)]
  unfold submitted
  dsimp only [download]
  simp only [masked,bill,bit,arc,cust,depot,terminal,flyTime,Nat.cast_add,Nat.cast_one,download]


def visible (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ :=
  { WholeReference.model p with observe := fun _ x => project x.toPlan }

theorem visibleGraph (p : GParam) : PlanGraph.Equivalent (visible p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨upload d x,forward hd x hx,rfl,forwardCost hd x hx⟩
  · intro d hd y hy
    refine ⟨download d y, backward hd y hy, ?_, backwardCost hd y hy⟩
    change project y.1 = y.1
    have wait : ∀ s k, y.1.waiting s k terminal = 0 := by
      intro s k
      have h := ((hy.1 k terminal).2.2 s).1
      simpa only [terminal,ite_true] using h
    have he : (fun s k i => if i = terminal then (0:ℝ) else y.1.waiting s k i) = y.1.waiting := by
      funext s k i
      by_cases e : i = terminal
      · subst i; simp [wait]
      · exact if_neg e
    unfold project
    rw [he]
end Fleet31

theorem threshold31 (p : GParam) :
    PlanGraph.Equivalent (Fleet31.visible p) (submitted p) ∧
    ∀ d, (WholeReference.model p).accepts d → ∀ v : ℝ,
      ((∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x = v) ↔
       ∃ y, (submitted p).feasible d y ∧ (submitted p).value d y = v) := by
  refine ⟨Fleet31.visibleGraph p,?_⟩
  intro d hd v
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨Fleet31.upload d x,Fleet31.forward hd x hx,(Fleet31.forwardCost hd x hx).trans e⟩
  · rintro ⟨y,hy,e⟩
    exact ⟨Fleet31.download d y,Fleet31.backward hd y hy,(Fleet31.backwardCost hd y hy).trans e⟩

theorem graph31 : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := R14result
end
