import Base
namespace Road31
noncomputable section
open WholeReference Road Finset Classical
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
attribute [local instance] Classical.propDecidable
variable {p : Parameter}

private def boundedTimes (d : Input p) (l : Stops p) :=
  ∀ i, let z := l.get i
       d.early z.1 ≤ z.2 ∧ z.2 ≤ d.late z.1
private def advance (d : Input p) (a b : Site p × ℝ) :=
  b.2 ≥ a.2 + d.service a.1 ∧
    dist d b.2 - dist d (a.2 + d.service a.1) ≥ d.distance a.1 b.1
private def moves (d : Input p) (l : Stops p) :=
  ∀ i j : Fin l.length, j.val = i.val.succ → advance d (l.get i) (l.get j)
private def holds (d : Input p) (v : Site p) (q : ℝ) :=
  0 ≤ q ∧ q ≤ d.capacity ∧ (v = .source ∨ v = .sink → q = 0)
private def loads (d : Input p) (q : ℝ) (l : Stops p) :=
  ∀ i, holds d (l.get i).1 (q + load d l i)

private theorem timeCons (d : Input p) (z : Site p × ℝ) (l : Stops p) :
    boundedTimes d (z::l) ↔
    (d.early z.1 ≤ z.2 ∧ z.2 ≤ d.late z.1) ∧ boundedTimes d l := by
  constructor
  · intro h
    exact ⟨h (0 : Fin (l.length+1)),fun i => h i.succ⟩
  · rintro ⟨h,k⟩ i
    exact Fin.cases h (fun j => k j) i

private theorem moveCons (d : Input p) (a b : Site p × ℝ) (l : Stops p) :
    moves d (a::b::l) ↔ advance d a b ∧ moves d (b::l) := by
  constructor
  · intro h
    exact ⟨h (0 : Fin (l.length+2)) (Fin.succ (0 : Fin (l.length+1))) rfl,fun i j e => h i.succ j.succ (congrArg Nat.succ e)⟩
  · rintro ⟨h,k⟩ i j
    refine Fin.cases ?_ (fun v => ?_) i
    · intro e
      have ej : j = Fin.succ (0 : Fin (l.length+1)) := Fin.ext e
      subst j
      exact h
    · refine Fin.cases ?_ (fun u => ?_) j
      · intro e
        exact False.elim (Nat.noConfusion e)
      · intro e
        exact k v u (Nat.succ.inj e)

private theorem moveEnd (d : Input p) (a : Site p × ℝ) : moves d [a] := by
  intro i j h
  have hi : i.val < 1 := i.isLt
  have hj : j.val < 1 := j.isLt
  omega

-- Split an inclusive prefix into the first increment and the shorter prefix.
private theorem loadFirst (d : Input p) (a : Site p × ℝ) (l : Stops p) :
    load d (a::l) (0 : Fin (l.length+1)) = delta d a.1 := by
  change (∑ j : Fin (l.length+1), if j ≤ 0 then delta d ((a::l).get j).1 else 0) = _
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]
private theorem loadRest (d : Input p) (a : Site p × ℝ) (l : Stops p) (i : Fin l.length) :
    load d (a::l) i.succ = delta d a.1 + load d l i := by
  change (∑ j : Fin (l.length+1), if j ≤ i.succ then delta d ((a::l).get j).1 else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.zero_le,if_true,List.get_cons_zero,Fin.succ_le_succ_iff]
  rfl
private theorem loadCons (d : Input p) (q : ℝ) (a : Site p × ℝ) (l : Stops p) :
    loads d q (a::l) ↔ holds d a.1 (q + delta d a.1) ∧ loads d (q + delta d a.1) l := by
  constructor
  · intro h
    constructor
    · simpa only [loadFirst,List.get_cons_zero] using h (0 : Fin (l.length+1))
    · intro i
      have k := h i.succ
      rw [loadRest,←add_assoc] at k
      exact k
  · rintro ⟨h,j⟩ i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [loadFirst,List.get_cons_zero] using h
    · rw [loadRest,←add_assoc]
      exact j k

private theorem deltaPick (d : Input p) (j : Req p) :
    delta d (.pickup j) = d.quantity j := by simp [delta]
private theorem deltaDrop (d : Input p) (j : Req p) :
    delta d (.drop j) = -d.quantity j := by simp [delta]
private theorem distEq (d : Input p) (t : ℝ) :
    dist d t = distanceAt d t := by simp [dist,distanceAt,max_comm]

private theorem arcMove {d : Input p} (hd : (gold p).accepts d)
    (a b : Site p × ℝ) (ne : a.1 ≠ b.1) :
    arc d a.1 b.1 (a.2 + d.service a.1) b.2 ↔
     (d.early b.1 ≤ b.2 ∧ b.2 ≤ d.late b.1) ∧ advance d a b := by
  rw [← exactArc hd]
  simp only [link,advance,distEq,ne,ne_eq,ge_iff_le]
  tauto

-- z has already been visited. q is the onboard amount after z, and
-- the remaining list includes the terminal when evaluated in the three rows.
private theorem recursive {d : Input p} (hd : (gold p).accepts d)
    (f q : ℝ) (z : Site p × ℝ) (l : Stops p)
    (nd : ((z::(l ++ [(.sink,f)])).map Prod.fst).Nodup)
    (ns : Site.source ∉ l.map Prod.fst) :
    timing d f z.1 (z.2 + d.service z.1) q l ↔
      boundedTimes d (l ++ [(.sink,f)]) ∧
      moves d (z::(l ++ [(.sink,f)])) ∧
      loads d q (l ++ [(.sink,f)]) := by
  induction l generalizing q z with
  | nil =>
    have ne : z.1 ≠ Site.sink := by simpa using nd
    have ez : delta d .sink = 0 := by simp [delta]
    have et : boundedTimes d [] := fun i => Fin.elim0 i
    have el : loads d q [] := fun i => Fin.elim0 i
    have eq : (0 ≤ q ∧ q ≤ d.capacity ∧ q = 0) ↔ q = 0 :=
      ⟨fun h => h.2.2,fun h => h.symm ▸ ⟨le_rfl,hd.2.2.2.1,rfl⟩⟩
    rw [timing,List.nil_append,timeCons,moveCons,loadCons,arcMove hd z (.sink,f) ne]
    simp only [ez,add_zero,holds,et,el,moveEnd,true_or,or_true,true_implies,eq]
    tauto
  | cons b l ih =>
    simp only [List.cons_append,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at nd
    have ne : z.1 ≠ b.1 := nd.1.1
    have nt : ((b::(l ++ [(.sink,f)])).map Prod.fst).Nodup := by
      simp only [List.map_cons,List.nodup_cons]
      exact nd.2
    have nEnd : b.1 ≠ Site.sink := by
      intro e
      apply nd.2.1
      simp [e]
    simp only [List.map_cons,List.mem_cons,not_or] at ns
    have trail := ih (q + delta d b.1) b nt ns.2
    rw [List.cons_append,timeCons,moveCons,loadCons]
    suffices split : timing d f z.1 (z.2+d.service z.1) q (b::l) ↔
        ((d.early b.1 ≤ b.2 ∧ b.2 ≤ d.late b.1) ∧ advance d z b) ∧
         holds d b.1 (q + delta d b.1) ∧
         timing d f b.1 (b.2 + d.service b.1) (q + delta d b.1) l by
      rw [split,trail]
      tauto
    obtain ⟨v,t⟩ := b
    cases v with
    | source => exact (ns.1 rfl).elim
    | sink => exact (nEnd rfl).elim
    | pickup j =>
      rw [timing,arcMove hd z (.pickup j,t) ne]
      simp [deltaPick,holds,and_assoc]
    | drop j =>
      rw [timing,arcMove hd z (.drop j,t) ne]
      simp [deltaDrop,sub_eq_add_neg,holds,and_assoc]

/-- Exact comparison of time and load rows on routes with distinct labels. -/
theorem timeRows {d : Input p} (hd : (gold p).accepts d) (r : Route p)
    (nd : (labels d r).Nodup) :
    base d r ↔ windows d r ∧ consecutive d r ∧ capacity d r := by
  let a : Site p × ℝ := (.source,-d.service .source)
  have ns : Site.source ∉ r.stops.map Prod.fst := by
    simp only [labels,stops,List.map_cons,List.nodup_cons,List.map_append,List.mem_append,not_or] at nd
    exact nd.1.1
  have e := recursive hd r.returnTime 0 a r.stops nd ns
  have cv : capacity d r ↔ loads d 0 (stops d r) := by
    simp only [capacity,loads,holds,zero_add]
  have start : a.2 + d.service a.1 = 0 := by simp [a]
  have load0 : delta d a.1 = 0 := by simp [a,delta]
  have clear : holds d a.1 0 := ⟨le_rfl,hd.2.2.2.1,fun _ => rfl⟩
  rw [start] at e
  rw [base,e,cv]
  change _ ↔ boundedTimes d (a::(r.stops ++ [(.sink,r.returnTime)])) ∧
    moves d (a::(r.stops ++ [(.sink,r.returnTime)])) ∧
    loads d 0 (a::(r.stops ++ [(.sink,r.returnTime)]))
  rw [timeCons,loadCons,load0,zero_add]
  simp only [clear,true_and]
  tauto
end
end Road31
#print axioms Road31.timeRows

