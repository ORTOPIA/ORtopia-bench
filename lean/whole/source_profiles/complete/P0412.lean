namespace ScenarioRouting
open ScenarioTransfers
noncomputable section
set_option maxHeartbeats 8800000
set_option maxRecDepth 5000

abbrev Extra := (∀ _ : Sc q, (l : Line q) → Train l → Visit l → (m : Line q) → Visit m → ℕ) ×
    (∀ _ : Sc q, (l : Line q) → Visit l → ℕ → ℕ)

theorem frozenQueue (b : ℝ) (z : Extra)
    (ok : (submitted q).feasible (data b) (x,z)) :
    ∀ s l i, z.2 s l i 1 = 0 := by
  have h := ok.2.2.2.2.2.2.2.2.2.1
  intro s
  specialize h s
  norm_num [x,data,edge,q,Line,Visit,Sc,Train,Tick,Fin.forall_fin_succ,Fin.sum_univ_succ,
    Fin.sum_univ_zero,Fin.val_succ] at h ⊢
  omega

theorem frozenTransfers (b : ℝ) (z : Extra)
    (ok : (submitted q).feasible (data b) (x,z)) :
    ∀ s, z.1 s 0 0 1 1 0 = ⌊b⌋₊ := by
  intro s
  have h := (ok.2.2.2.2.2.2.2.2.1 s 0 0 1).1 1 0
  norm_num [x,data,edge,q,Line,Visit,Sc,Train,Tick] at h
  exact ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h.1)).mpr h).symm

theorem frozenBill (b : ℝ) (z : Extra)
    (ok : (submitted q).feasible (data b) (x,z)) :
    (submitted q).value (data b) (x,z) = withScenarios b b := by
  unfold withScenarios
  rw [expense,expense]
  have hq := frozenQueue b z ok
  have ht := frozenTransfers b z ok
  dsimp only [submitted,data,edge,q,x]
  norm_num [q,Line,Visit,Sc,Train,Tick,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.val_succ,hq,ht]
  have card : (Finset.univ.filter (fun k : Fin 2 => k.val = 0)).card = 1 := by decide
  rw [card]
  norm_num
  ring

abbrev Selector (p : Parameter) :=
  Profile p → (l : Line p) → Visit l → (m : Line p) → Visit m → ℝ

variable {p : Parameter}
def scalar (u : Profile p) (choose : Selector p) : Input p :=
  {u.base with fraction := fun l i m j =>
    if u.base.walk l i m j = none then 0 else choose u l i m j}

def recorded (choose : Selector p) : ModelJudge.Model (Profile p) (Plan p) ℝ where
  Raw := fun u => (submitted p).Raw (scalar u choose)
  accepts := fun u => (submitted p).accepts (scalar u choose)
  feasible := fun u => (submitted p).feasible (scalar u choose)
  observe := fun u => (submitted p).observe (scalar u choose)
  value := fun u => (submitted p).value (scalar u choose)
  sense := (submitted p).sense

theorem restore (d : Input p) (ok : valid d) :
    scalar (uniform d) (fun y => y.base.fraction) = d := by
  have h : (fun l i m j => if d.walk l i m j = none then (0:ℝ) else d.fraction l i m j) = d.fraction := by
    funext l i m j
    split
    · exact ((ok.2.2.2.2.2.2.1 l i m j).2.2 ‹_›).symm
    · rfl
  dsimp only [scalar, uniform]
  rw [h]

theorem unchanged (d : Input p) (ok : valid d) (y : Plan p) (v : ℝ) :
    Reachable (recorded (fun u : Profile p => u.base.fraction)) (uniform d) y v ↔
      Reachable (submitted p) d y v := by
  change Reachable (submitted p) (scalar (uniform d) (fun u => u.base.fraction)) y v ↔ _
  rw [restore d ok]

theorem broadcast (choose : Selector q) : scalar demo choose = data (choose demo 0 1 1 0) := by
  have h : (fun l i m j => if demo.base.walk l i m j = none then (0:ℝ) else choose demo l i m j) =
      (data (choose demo 0 1 1 0)).fraction := by
    funext l i m j
    simp only [demo,data]
    by_cases e : edge l i m j
    · have hl : l=0 := Fin.ext e.1
      have hi : i.val=1 := e.2.1
      have hm : m=1 := Fin.ext e.2.2.1
      have hj : j.val=0 := e.2.2.2
      subst l m
      have hi' : i=1 := Fin.ext hi
      have hj' : j=0 := Fin.ext hj
      subst i j
      simp [e]
    · simp [e]
  dsimp only [scalar]
  rw [h]
  rfl

theorem noScalar (choose : Selector q) :
    ¬ Equivalent (expanded q) (recorded choose) := by
  intro h
  have hit := (h.2 demo distinguishes.1 x 3).mp distinguishes.2.1
  change Reachable (submitted q) (scalar demo choose) x 3 at hit
  rw [broadcast] at hit
  let b := choose demo 0 1 1 0
  obtain ⟨⟨y,z⟩,ok,obs,v⟩ := hit
  change y=x at obs
  subst y
  have cost : withScenarios b b = 3 := (frozenBill b z ok).symm.trans v
  unfold withScenarios at cost
  rw [expense,expense] at cost
  norm_num [data,x,q,Line,Fin.sum_univ_succ,Fin.sum_univ_zero] at cost
  have frac : (⌊b⌋₊:ℝ) = 1/2 := by linarith
  rcases Nat.eq_zero_or_pos ⌊b⌋₊ with he|he
  · rw [he,Nat.cast_zero] at frac; norm_num at frac
  · have one : (1:ℝ) ≤ ⌊b⌋₊ := by exact_mod_cast he
    linarith
end
end ScenarioRouting
#print axioms ScenarioRouting.frozenQueue
#print axioms ScenarioRouting.frozenTransfers
#print axioms ScenarioRouting.frozenBill
#print axioms ScenarioRouting.restore
#print axioms ScenarioRouting.broadcast
#print axioms ScenarioRouting.noScalar
#print axioms ScenarioRouting.unchanged

open WholeReference PlanGraph Classical
open scoped BigOperators

namespace RestoredTransfers
open ScenarioRouting ScenarioTransfers
noncomputable section
set_option maxHeartbeats 8800000
set_option maxRecDepth 5000
variable {p : Parameter}

abbrev Extras (p : Parameter) :=
  (∀ _ : Sc p, (l : Line p) → Train l → Visit l → (m : Line p) → Visit m → ℕ) ×
  (∀ _ : Sc p, (l : Line p) → Visit l → ℕ → ℕ)

def focus (u : Profile p) (s : Sc p) : Input p :=
  {slice u s with
    prob := fun i => if s = i then 1 else 0
    arrival := fun _ => u.base.arrival s
    alightFraction := fun _ => u.base.alightFraction s}

def copy (y : Plan p) (s : Sc p) : Plan p :=
  {y with board := fun _ => y.board s, alight := fun _ => y.alight s, load := fun _ => y.load s}

def aux (z : Extras p) (s : Sc p) : Extras p := ⟨fun _ => z.1 s,fun _ => z.2 s⟩

/-- Scenario replication isolates precisely the constraints of the selected
    scenario in the original AST. The shared timetable and original cost,
    sampling grid and auxiliary variables are kept. -/
def indexed (p : Parameter) : ModelJudge.Model (Profile p) (Plan p) ℝ where
  Raw := fun _ => Plan p × Extras p
  accepts := fun u => (expanded p).accepts u
  feasible := fun u a => ∀ s, (submitted p).feasible (focus u s) (copy a.1 s, aux a.2 s)
  observe := fun _ a => a.1
  value := fun u a => (submitted p).value u.base a
  sense := (submitted p).sense

theorem nonempty (u : Profile p) (h : (expanded p).accepts u) : Nonempty (Sc p) := by
  by_contra e
  have emp := not_nonempty_iff.mp e
  have g : ∑ s, u.base.prob s = 1 := h.1
  simp at g

theorem old (d : Input p) (h : valid d) (y : Plan p) (v : ℝ) :
    Reachable (indexed p) (uniform d) y v ↔ Reachable (submitted p) d y v := by
  let s := Classical.choice (nonempty (uniform d) ((acceptedUniform d).mpr h))
  constructor
  · rintro ⟨⟨a,z⟩,ok,obs,cost⟩
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := ok s
    refine ⟨(a,z),?_,obs,cost⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,fun i => (ok i).2.2.2.2.2.2.2.1 i,
      fun i => (ok i).2.2.2.2.2.2.2.2.1 i,fun i => (ok i).2.2.2.2.2.2.2.2.2.1 i,
      fun i => (ok i).2.2.2.2.2.2.2.2.2.2 i⟩
  · rintro ⟨⟨a,z⟩,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩,obs,cost⟩
    refine ⟨(a,z),?_,obs,cost⟩
    intro i
    exact ⟨h1,h2,h3,h4,h5,h6,h7,fun _ => h8 i,fun _ => h9 i,fun _ => h10 i,fun _ => h11 i⟩

theorem focusedValid (u : Profile p) (h : (expanded p).accepts u) (s : Sc p) :
    valid (focus u s) := by
  obtain ⟨a,b,_,_,e,f,g,j⟩ := h.2 s
  exact ⟨a,b,fun i => by simp [focus];split <;> norm_num,by simp [focus],e,fun _ => f s,g,j⟩

theorem publicFlow (u : Profile p) (y : Plan p) (s : Sc p) :
    (model p).feasible (focus u s) (copy y s) ↔
      timetable u.base y ∧ flowAt (slice u s) y s :=
  ⟨fun h => ⟨h.1,h.2.1 s,h.2.2 s⟩,fun h => ⟨h.1,fun _ => h.2.1,fun _ => h.2.2⟩⟩

def route (d : Input p) (y : Plan p) := ∑ l, d.cost l * y.count l

def net (d : Input p) (y : Plan p) (z : Extras p) (s : Sc p) : ℝ :=
  let qT := ∑ l, ∑ i : Visit l, z.2 s l i p.periods
  let late := ∑ m, ∑ j : Visit m, ∑ l, ∑ i : Visit l, ∑ k : Train l,
    if k.val < y.count l ∧ ∃ w, d.walk l i m j = some w ∧
       let dt := (d.offset l i : ℤ) - d.dwell l i + w - d.offset m j
       let atEnd := (y.depart l k : ℤ) + dt
       atEnd ≥ (p.periods : ℤ)+1 ∧ atEnd ≤ (p.periods : ℤ)+dt
    then z.1 s l k i m j else 0
  (d.step / 2) * ((∑ l, ∑ i : Visit l, ∑ t, d.arrival s l i t : ℕ) : ℝ) +
  d.step * ((∑ l, ∑ i : Visit l, ∑ t : Tick p, if t.val.succ < p.periods then z.2 s l i t.val.succ else 0 : ℕ) : ℝ) +
  d.terminalWeight * ((qT + late : ℕ) : ℝ)

theorem bill (d : Input p) (y : Plan p) (z : Extras p) :
    (submitted p).value d (y,z) =
      route d y + d.passengerWeight * ∑ i, d.prob i * net d y z i := rfl

theorem weighted (f : Sc p → ℝ) (w : Sc p → ℝ) (h : ∑ i, w i = 1) (r b : ℝ) :
    (∑ i, w i * (r + b * f i)) = r + b * ∑ i, w i * f i := by
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,h,one_mul]
  rw [Finset.mul_sum]
  apply congrArg (fun x => r + x)
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fBill (u : Profile p) (y : Plan p) (z : Extras p) (s : Sc p) :
    (submitted p).value (focus u s) (copy y s,z) =
      route u.base y + u.base.passengerWeight * net u.base y z s := by
  rw [bill]
  change route u.base y + u.base.passengerWeight *
    (∑ i, (if s = i then 1 else 0) * net (focus u s) (copy y s) z i) = _
  simp [ite_mul]
  exact Or.inl rfl

theorem fPublic (u : Profile p) (y : Plan p) (s : Sc p) :
    (model p).value (focus u s) (copy y s) =
      route u.base y + u.base.passengerWeight * waiting (slice u s) y s := by
  change route u.base y + u.base.passengerWeight *
    (∑ i, (if s = i then 1 else 0) * waiting (focus u s) (copy y s) i) = _
  simp [ite_mul]
  exact Or.inl rfl

theorem average (u : Profile p) (h : (expanded p).accepts u) (y : Plan p) (z : Extras p) :
    (indexed p).value u (y,z) =
      ∑ s, u.base.prob s * (submitted p).value (focus u s) (copy y s,aux z s) := by
  change (submitted p).value u.base (y,z) = _
  rw [bill]
  have e (s : Sc p) : net u.base y (aux z s) s = net u.base y z s := rfl
  simp only [fBill,e]
  exact (weighted (net u.base y z) _ h.1 _ _).symm

theorem averagePublic (u : Profile p) (h : (expanded p).accepts u) (y : Plan p) :
    (expanded p).value u y =
      ∑ s, u.base.prob s * (model p).value (focus u s) (copy y s) := by
  simp only [fPublic]
  exact (weighted (fun i => waiting (slice u i) y i) _ h.1 _ _).symm

def diagonal (z : Sc p → Extras p) : Extras p := ⟨fun i => (z i).1 i, fun i => (z i).2 i⟩

theorem combine (u : Profile p) (y : Plan p) (z : Sc p → Extras p)
    (ok : ∀ s, (submitted p).feasible (focus u s) (copy y s,z s)) :
    (indexed p).feasible u (y,diagonal z) := by
  intro s
  obtain ⟨a,b,c,d,e,f,g,j,k,l,m⟩ := ok s
  exact ⟨a,b,c,d,e,f,g,fun _ => j s,fun _ => k s,fun _ => l s,fun _ => m s⟩

theorem diagonalCost (u : Profile p) (y : Plan p) (z : Sc p → Extras p) (s : Sc p) :
    (submitted p).value (focus u s) (copy y s,aux (diagonal z) s) =
      (submitted p).value (focus u s) (copy y s,z s) := by
  rw [fBill,fBill]
  rfl

theorem lift (orig : Equivalent (model p) (submitted p)) :
    Equivalent (expanded p) (indexed p) := by
  refine ⟨rfl,?_⟩
  intro u h y v
  constructor
  · rintro ⟨a,ok,obs,cost⟩
    change a = y at obs
    subst a
    have each (s : Sc p) : ∃ z : Extras p,
        (submitted p).feasible (focus u s) (copy y s,z) ∧
        (submitted p).value (focus u s) (copy y s,z) = (model p).value (focus u s) (copy y s) := by
      have good := (publicFlow u y s).mpr ⟨ok.1,ok.2 s⟩
      obtain ⟨⟨b,z⟩,hz,eq,c⟩ := (orig.2 (focus u s) (focusedValid u h s) (copy y s)
        ((model p).value (focus u s) (copy y s))).mp ⟨copy y s,good,rfl,rfl⟩
      change b = copy y s at eq
      subst b
      exact ⟨z,hz,c⟩
    choose z hz hv using each
    refine ⟨(y,diagonal z),combine u y z hz,rfl,?_⟩
    rw [average u h,← cost,averagePublic u h]
    exact Finset.sum_congr rfl (fun i _ => by rw [diagonalCost,hv])
  · rintro ⟨⟨b,z⟩,ok,obs,cost⟩
    change b = y at obs
    subst b
    have each (s : Sc p) :
        (timetable u.base y ∧ flowAt (slice u s) y s) ∧
        (model p).value (focus u s) (copy y s) =
        (submitted p).value (focus u s) (copy y s,aux z s) := by
      obtain ⟨a,ha,eq,c⟩ := (orig.2 (focus u s) (focusedValid u h s) (copy y s)
        ((submitted p).value (focus u s) (copy y s,aux z s))).mpr
          ⟨(copy y s,aux z s),ok s,rfl,rfl⟩
      change a = copy y s at eq
      subst a
      exact ⟨(publicFlow u y s).mp ha,c⟩
    let s := Classical.choice (nonempty u h)
    refine ⟨y,⟨(each s).1.1,fun i => (each i).1.2⟩,rfl,?_⟩
    rw [averagePublic u h,← cost,average u h]
    exact Finset.sum_congr rfl (fun i _ => congrArg _ (each i).2)

/-- A condition on the old whole-graph equivalence is necessary as well
    as sufficient. No extra proof obligations arise from the new index. -/
theorem exactReduction (p : Parameter) :
    Equivalent (expanded p) (indexed p) ↔ Equivalent (model p) (submitted p) := by
  refine ⟨?_,lift⟩
  intro h
  refine ⟨rfl,?_⟩
  intro d hd y v
  exact (restriction d y v).2.symm.trans ((h.2 (uniform d) ((acceptedUniform d).mpr hd) y v).trans
    (old d hd y v))

def rates (b : Sc q → ℝ) : Profile q := ⟨data 0,fun i => (data (b i)).fraction⟩
def ratesAux (b : Sc q → ℝ) : Extras q :=
  ⟨fun s l _ i m j => if edge l i m j then ⌊b s⌋₊ else 0,fun _ _ _ _ => 0⟩

theorem runs (b : Sc q → ℝ) (bounds : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    (indexed q).feasible (rates b) (x,ratesAux b) := by
  intro s
  have le : ⌊b s⌋₊ ≤ 1 := by
    have g := Nat.floor_le (bounds s).1
    exact_mod_cast (g.trans (bounds s).2)
  have lo := Nat.floor_le (bounds s).1
  have hi := Nat.lt_floor_add_one (b s)
  dsimp only [submitted,focus,copy,aux,ratesAux,rates,slice,x,data,edge,q]
  norm_num [q,Line,Visit,Sc,Train,Tick,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,lo,hi,le]
  all_goals
    intros
    split_ifs <;> omega

theorem measured (b : Sc q → ℝ) (z : Extras q)
    (ok : (indexed q).feasible (rates b) (x,z)) :
    (indexed q).value (rates b) (x,z) = (expanded q).value (rates b) x := by
  have hq (i : Sc q) (l : Line q) (j : Visit l) : z.2 i l j 1 = 0 :=
    frozenQueue (b i) (aux z i) (ok i) i l j
  have ht (i : Sc q) : z.1 i 0 0 1 1 0 = ⌊b i⌋₊ :=
    frozenTransfers (b i) (aux z i) (ok i) i
  have e (s : Sc q) : waiting (slice (rates b) s) x s = 1/2 + ⌊b s⌋₊ := expense (b s) s
  simp only [expanded,e]
  dsimp only [indexed,submitted,rates,data,edge,q,x]
  norm_num [q,Line,Visit,Sc,Train,Tick,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.val_succ,hq,ht]
  have card : (Finset.univ.filter (fun k : Fin 2 => k.val = 0)).card = 1 := by decide
  rw [card]
  norm_num

theorem exactAtPlan (b : Sc q → ℝ) (bounds : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (v : ℝ) :
    Reachable (expanded q) (rates b) x v ↔ Reachable (indexed q) (rates b) x v := by
  constructor
  · rintro ⟨a,_,obs,cost⟩
    change a=x at obs
    subst a
    exact ⟨(x,ratesAux b),runs b bounds,rfl,(measured _ _ (runs b bounds)).trans cost⟩
  · rintro ⟨⟨a,z⟩,ok,obs,cost⟩
    change a=x at obs
    subst a
    exact ⟨x,⟨(ride 0).1,fun s => ⟨(ride (b s)).2.1 s,(ride (b s)).2.2 s⟩⟩,rfl,
      (measured _ _ ok).symm.trans cost⟩

theorem restoresDemo : Reachable (indexed q) demo x 3 := by
  have h (s : Sc q) : 0 ≤ (s.val : ℝ) ∧ (s.val : ℝ) ≤ 1 := by
    have hs : s.val < 2 := s.isLt
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show s.val ≤ 1 by omega)⟩
  exact (exactAtPlan (fun s => s.val) h 3).mp distinguishes.2.1

theorem actualTransfer (u : Profile p) (ha : (expanded p).accepts u)
    (y : Plan p) (z : Extras p) (hz : (indexed p).feasible u (y,z)) :
    ∀ s l k i m j, z.1 s l k i m j = transferQty (slice u s) y s l i m j k := by
  intro s l k i m j
  have h := (((hz s).2.2.2.2.2.2.2.2.1 s l k i).1 m j).1
  let n := z.1 s l k i m j
  let r := (slice u s).fraction l i m j * y.alight s l k i
  change (if (slice u s).walk l i m j ≠ none then (n : ℝ) ≤ r ∧ r < (n : ℝ) + 1 else n = 0) at h
  split at h
  · exact ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h.1)).mpr h).symm
  · rename_i e
    have b := (((ha.2 s).2.2.2.2.2.2.1 l i m j).2.2 (not_not.mp e))
    unfold transferQty
    rw [b,zero_mul,Nat.floor_zero]
    exact h

theorem uniqueQueues (u : Profile p) (ha : (expanded p).accepts u)
    (y : Plan p) (z z' : Extras p) (hz : (indexed p).feasible u (y,z))
    (hz' : (indexed p).feasible u (y,z')) :
    ∀ s l i t, t ≤ p.periods → z.2 s l i t = z'.2 s l i t := by
  have same : z.1 = z'.1 := by
    funext s l k i m j
    exact (actualTransfer u ha y z hz s l k i m j).trans (actualTransfer u ha y z' hz' s l k i m j).symm
  intro s l i t ht
  have a := (hz s).2.2.2.2.2.2.2.2.2.1 s l i
  have b := (hz' s).2.2.2.2.2.2.2.2.2.1 s l i
  dsimp only [aux] at a b
  rw [same] at a
  induction t with
  | zero => exact a.1.trans b.1.symm
  | succ t ih =>
    let k : Tick p := ⟨t,ht⟩
    have r := (a.2 k).2
    have g := (b.2 k).2
    rw [ih (by omega)] at r
    exact r.trans g.symm

theorem uniqueValue (u : Profile p) (ha : (expanded p).accepts u)
    (y : Plan p) (z z' : Extras p) (hz : (indexed p).feasible u (y,z))
    (hz' : (indexed p).feasible u (y,z')) :
    (indexed p).value u (y,z) = (indexed p).value u (y,z') := by
  have same : z.1 = z'.1 := by
    funext s l k i m j
    exact (actualTransfer u ha y z hz s l k i m j).trans (actualTransfer u ha y z' hz' s l k i m j).symm
  have hq := uniqueQueues u ha y z z' hz hz'
  have stop (s : Sc p) (l : Line p) (i : Visit l) : z.2 s l i p.periods = z'.2 s l i p.periods :=
    hq _ _ _ _ le_rfl
  have before (s : Sc p) (l : Line p) (i : Visit l) (t : Tick p) :
      z.2 s l i t.val.succ = z'.2 s l i t.val.succ := hq _ _ _ _ t.isLt
  change (submitted p).value u.base (y,z) = (submitted p).value u.base (y,z')
  rw [bill,bill]
  simp only [net,stop,before,same]
end
end RestoredTransfers
#print axioms RestoredTransfers.old
#print axioms RestoredTransfers.bill
#print axioms RestoredTransfers.average
#print axioms RestoredTransfers.exactReduction
#print axioms RestoredTransfers.exactAtPlan
#print axioms RestoredTransfers.restoresDemo
#print axioms RestoredTransfers.actualTransfer
#print axioms RestoredTransfers.uniqueQueues
#print axioms RestoredTransfers.uniqueValue
