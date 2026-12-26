import Base

namespace Road31
noncomputable section
open WholeReference Road Finset Classical
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
variable {p : Parameter}

-- Pair order is a property of the labelled stops, independent of their
-- timestamps. Equal service times are allowed when travel is instantaneous.
private def precedes (j : Req p) (l : Stops p) : Prop :=
  ∃ i k : Fin l.length, i < k ∧ (l.get i).1 = .pickup j ∧ (l.get k).1 = .drop j

private theorem beforeCons (j : Req p) (a : Site p × ℝ) (l : Stops p) :
    precedes j (a::l) ↔
    (a.1 = Site.pickup j ∧ Site.drop j ∈ l.map Prod.fst) ∨ precedes j l := by
  constructor
  · rintro ⟨i,k,hik,hi,hk⟩
    cases k using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero i hik)
    | succ k =>
      cases i using Fin.cases with
      | zero => exact .inl ⟨hi,List.mem_map.mpr ⟨l.get k,List.mem_iff_get.mpr ⟨k,rfl⟩,hk⟩⟩
      | succ i => exact .inr ⟨i,k,Fin.succ_lt_succ_iff.mp hik,hi,hk⟩
  · rintro (⟨ha,h⟩ | ⟨i,k,hik,hi,hk⟩)
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hb
      exact ⟨(0 : Fin (l.length+1)),k.succ,Fin.succ_pos _,ha,he⟩
    · exact ⟨i.succ,k.succ,Fin.succ_lt_succ_iff.mpr hik,hi,hk⟩

private theorem traceDistinct (j : Req p) (l : Stops p) (h : (l.map Prod.fst).Nodup) :
    (Road.trace j l).Nodup := by
  induction l with
  | nil => simp [Road.trace]
  | cons a l ih =>
    obtain ⟨v,t⟩ := a
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    have hu := ih ht
    cases v with
    | source | sink => exact hu
    | pickup i =>
      by_cases he : i = j
      · subst i
        rw [Road.trace,if_pos rfl]
        exact List.Nodup.cons (fun e => hn ((Road.projected j l).1.mpr e)) hu
      · simpa only [Road.trace,if_neg he] using hu
    | drop i =>
      by_cases he : i = j
      · subst i
        rw [Road.trace,if_pos rfl]
        exact List.Nodup.cons (fun e => hn ((Road.projected j l).2.mpr e)) hu
      · simpa only [Road.trace,if_neg he] using hu

private theorem noPickup {l : List Bool} (h : l.Nodup) (hn : true ∉ l) :
    l = [] ∨ l = [false] := by
  cases l with
  | nil => simp
  | cons b l =>
    cases b with
    | true => simp at hn
    | false =>
      obtain ⟨hf,_⟩ := List.nodup_cons.mp h
      cases l with
      | nil => simp
      | cons b l =>
        cases b
        · simp at hf
        · simp at hn

private theorem exactOrder (j : Req p) (l : Stops p) (h : (l.map Prod.fst).Nodup) :
    precedes j l ↔ Road.trace j l = [true,false] := by
  induction l with
  | nil => simp [precedes,Road.trace]
  | cons a l ih =>
    obtain ⟨v,t⟩ := a
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rw [beforeCons, ih ht, (Road.projected j l).2]
    cases v with
    | source | sink => simp [Road.trace]
    | pickup i =>
      by_cases e : i = j
      · subst i
        have nt : true ∉ Road.trace j l := fun hh => hn ((Road.projected j l).1.mpr hh)
        rcases noPickup (traceDistinct j l ht) nt with ht|ht <;> simp [Road.trace,ht]
      · simp [Road.trace,e]
    | drop i =>
      by_cases e : i = j
      · subst i
        have nf : false ∉ Road.trace j l := fun hh => hn ((Road.projected j l).2.mpr hh)
        have ne : Road.trace j l ≠ [true,false] := by intro ht; simp [ht] at nf
        simp [Road.trace,ne]
      · simp [Road.trace,e]

private theorem traceStops (d : Input p) (r : Route p) (j : Req p) :
    Road.trace j (stops d r) = Road.trace j r.stops := by
  have append (l : Stops p) :
      Road.trace j (l ++ [(.sink,r.returnTime)]) = Road.trace j l := by
    induction l with
    | nil => simp [Road.trace]
    | cons a l ih =>
      obtain ⟨v,t⟩ := a
      cases v <;> simp [Road.trace,ih]
  exact append r.stops

private theorem noTerminals {d : Input p} {f a q : ℝ} {v : Site p} {l : Stops p}
    (h : Road.timing d f v a q l) :
    Site.source ∉ l.map Prod.fst ∧ Site.sink ∉ l.map Prod.fst := by
  induction l generalizing v a q with
  | nil => simp
  | cons z l ih =>
    obtain ⟨u,t⟩ := z
    cases u with
    | source | sink => exact False.elim h.2
    | pickup i | drop i => simpa using ih h.2.2.2

private theorem pickupLabel (d : Input p) (r : Route p) (j : Req p) :
    Site.pickup j ∈ labels d r ↔ j ∈ Road.assigned r := by
  rw [Road.chosen,← traceStops d r j,← (Road.projected j (stops d r)).1]
  rfl

theorem shapeForward {p : Parameter} {d : Input p} (hd : (gold p).accepts d)
    (r : Route p) (hr : legalRoute d r) : shape d r ∧ ordered d r := by
  have h := Road.toRoute hd r hr
  obtain ⟨noS,noT⟩ := noTerminals h.2.2.1
  have hu : (labels d r).Nodup := by
    simp only [labels,stops,List.map_cons,List.map_append,List.map_nil]
    apply List.Nodup.cons
    · simp [noS]
    rw [List.nodup_append_comm]
    exact List.Nodup.cons noT (Road.distinct h)
  refine ⟨⟨hu,?_,?_⟩,?_⟩
  · intro j
    unfold labels
    rw [(Road.projected j _).1,(Road.projected j _).2,traceStops,h.2.2.2]
    split <;> simp
  · rw [Road.lengthRule h]
    simp only [pickupLabel,← Finset.sum_filter]
    simp
  · intro j hj
    apply (exactOrder j _ hu).mpr
    rw [traceStops,h.2.2.2,if_pos ((pickupLabel d r j).mp hj)]

theorem shapeBack {p : Parameter} {d : Input p} (r : Route p) (a : shape d r)
    (b : ordered d r) : paired r := by
  intro j
  rw [← traceStops d r j]
  by_cases hj : j ∈ Road.assigned r
  · rw [if_pos hj]
    exact (exactOrder j _ a.1).mp (b j ((pickupLabel d r j).mpr hj))
  · rw [if_neg hj]
    have hp : Site.pickup j ∉ labels d r := fun e => hj ((pickupLabel d r j).mp e)
    have ht : true ∉ Road.trace j (stops d r) :=
      fun e => hp ((Road.projected j _).1.mpr e)
    have hf : false ∉ Road.trace j (stops d r) :=
      fun e => hp ((a.2.1 j).mpr ((Road.projected j _).2.mpr e))
    rcases noPickup (traceDistinct j _ a.1) ht with he|he
    · exact he
    · simp [he] at hf
#print axioms shapeForward
#print axioms shapeBack
end
end Road31
