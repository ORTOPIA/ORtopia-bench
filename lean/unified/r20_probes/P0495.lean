import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace R20Probe
open TransitReplay
noncomputable section
variable {p : Parameter} {w z : World p} {d : Input p}

-- An odd assignment is the egress leg. Remember the exact corresponding
-- train arrival while the event waits in the queue and after dispatch.
def Logged (w : World p) : Prop :=
  (∀ e ∈ w.queue, ∀ q, e.kind = .exit q → ∃ r s, (q.root,r,s,e.t) ∈ w.railLog) ∧
  (∀ a ∈ w.choices, a.2.1 % 2 = 1 → a.2.2.mode = .direct ∧
    ∃ r s, (a.2.1/2,r,s,a.1) ∈ w.railLog)

theorem start (d : Input p) : Logged (initial d) := by simp [Logged,initial]

theorem rail (h : Logged w) (l : Leg) (r : Rail) (t : ℝ) :
    Logged (railEvent d w l r t) := by
  constructor
  · intro e he q hq
    have old (he' : e ∈ w.queue) := h.1 e he' q hq
    simp only [railEvent, List.mem_append, List.mem_singleton]
    cases hm : l.mode <;> simp only [railEvent, hm, List.mem_append, List.mem_singleton] at he
    all_goals
      first
      | exact (old he).imp fun _ ⟨s,hs⟩ => ⟨s, Or.inl hs⟩
      | rcases he with he|he
        · exact (old he).imp fun _ ⟨s,hs⟩ => ⟨s, Or.inl hs⟩
        · subst e; simp at hq <;> subst q <;> exact ⟨r,_, Or.inr rfl⟩
  · intro a ha hi
    obtain ⟨hd,u,s,hs⟩ := h.2 a ha hi
    exact ⟨hd,u,s,List.mem_append_left _ hs⟩

theorem direct {q : Request} {neg : Bool} {t : ℝ} {cars : List Car} {j : ℕ} {c : Choice}
    (h : dispatch d neg t cars q j true = some c) : c.mode = .direct := by
  cases hr : ride d neg t cars q j q.origin q.dest q.desired with
  | none => simp [dispatch,hr,best,Id.run] at h
  | some u =>
    simp [dispatch,hr,best,Id.run] at h
    subst c
    rfl

theorem appendChoice {q : Request} {exitOnly neg : Bool} (h : Logged w)
    (hq : exitOnly = true → ∃ r s, (q.root,r,s,w.now) ∈ w.railLog) :
    Logged (assignRequest d neg w q exitOnly) := by
  unfold assignRequest
  dsimp only
  split
  · exact h
  · rename_i c hc
    have base : Logged {w with choices := w.choices ++
        [(w.now,2*q.root + if exitOnly then 1 else 0,c)]} := by
      refine ⟨h.1,?_⟩
      intro a ha hi
      rcases List.mem_append.mp ha with h'|h'
      · exact h.2 a h' hi
      obtain rfl := List.mem_singleton.mp h'
      dsimp only at hi ⊢
      cases exitOnly
      · simp at hi
      · refine ⟨direct hc, ?_⟩
        rw [show (2*q.root + if true then 1 else 0)/2 = q.root by simp; omega]
        exact hq rfl
    split
    · apply rail; exact base
    · exact base

theorem arrive (h : Logged w) (v : Car) : Logged (physical d w v) := by
  unfold physical
  split
  · exact h
  · dsimp only; split
    · exact h
    · split
      · apply rail; exact h
      · apply rail; exact h
      · exact h

theorem reloc {pos : Bool} (h : Logged w) (hr : relocate d pos w z) : Logged z := by
  unfold relocate at hr
  split at hr
  · subst z; exact h
  split at hr
  · rcases hr with ⟨a,_,rfl⟩|⟨_,rfl⟩ <;> exact h
  · subst z; exact h

theorem bestMem {α : Type} {key : α → List ℝ} {xs : List α} {v : α}
    (h : best key xs = some v) : v ∈ xs := by
  unfold best at h
  have aux (ys : List α) (a : Option α)
      (ha : ys.foldl (fun old y => match old with
        | none => some y
        | some b => if lexlt (key y) (key b) then some y else some b) a = some v) :
      a = some v ∨ v ∈ ys := by
    induction ys generalizing a with
    | nil => exact .inl ha
    | cons y ys ih =>
      rw [List.foldl_cons] at ha
      rcases ih _ ha with e|e
      · cases a <;> simp only at e
        · exact .inr (List.mem_cons.mpr (.inl (Option.some.inj e).symm))
        · split at e
          · exact .inr (List.mem_cons.mpr (.inl (Option.some.inj e).symm))
          · exact .inl e
      · exact .inr (List.mem_cons_of_mem _ e)
  exact (aux _ _ h).resolve_left (by simp)

theorem indexed (xs : List Event) (i n : ℕ) (e : Event)
    (h : (n+i,e) ∈ xs.enumFrom n) : xs.get? i = some e ∧ e ∈ xs := by
  induction xs generalizing n i with
  | nil => simp [List.enumFrom] at h
  | cons a xs ih =>
    simp only [List.enumFrom,List.mem_cons,Prod.mk.injEq] at h
    rcases h with ⟨hi,rfl⟩|ht
    · have : i = 0 := by omega
      subst i; simp
    · cases i with
      | zero =>
        have aux (ys : List Event) (m k : ℕ) (hh : (k,e) ∈ ys.enumFrom m) : m ≤ k := by
          induction ys generalizing m with
          | nil => simp [List.enumFrom] at hh
          | cons a ys ih =>
            simp only [List.enumFrom,List.mem_cons,Prod.mk.injEq] at hh
            rcases hh with ⟨h1,_⟩|h2
            · omega
            · have := ih _ h2; omega
        have := aux _ _ _ ht; omega
      | succ i =>
        rw [show n+i.succ=n+1+i by omega] at ht
        obtain ⟨hg,hm⟩ := ih i _ ht
        exact ⟨hg,List.mem_cons_of_mem _ hm⟩

theorem queueTime {i : ℕ} {e : Event} {t : ℝ}
    (h : nextEvent d w = some (t,.queued i)) (hg : w.queue.get? i = some e) :
    t = e.t ∧ e ∈ w.queue := by
  unfold nextEvent at h
  rcases List.mem_append.mp (bestMem h) with hc|hq
  · obtain ⟨v,_,hv⟩ := (List.mem_filterMap _ _).mp hc
    cases ht : due d w v.2 <;> simp [ht] at hv
  · obtain ⟨⟨j,a⟩,ha,he⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq,Pending.queued.injEq] at he
    obtain ⟨h1,rfl⟩ := he
    obtain ⟨hx,hm⟩ := indexed w.queue j 0 a (by simpa only [Nat.zero_add,List.enum] using ha)
    rw [hg] at hx
    obtain rfl := Option.some.inj hx
    exact ⟨h1.symm,hm⟩

theorem advance (h : Logged w) {neg pos : Bool} (hs : step d neg pos w z) : Logged z := by
  have hs' := hs.2
  split at hs'
  · contradiction
  · rename_i time event he
    cases event with
    | car i =>
      obtain ⟨v,_,rfl⟩ := hs'
      apply arrive; exact h
    | queued i =>
      obtain ⟨e,hg,ha⟩ := hs'
      have result := queueTime he (e:=e) hg
      let post := {moveTo d w time with queue := w.queue.take i ++ w.queue.drop (i+1)}
      have hp : Logged post := by
        refine ⟨?_, h.2⟩
        intro a ham
        apply h.1 a
        rcases List.mem_append.mp ham with ha'|ha'
        · exact List.mem_of_mem_take ha'
        · exact List.mem_of_mem_drop ha'
      dsimp only at ha
      split at ha
      · subst z; exact hp
      · apply reloc _ ha
        apply appendChoice hp; simp
      · rename_i q hq
        apply reloc _ ha
        apply appendChoice hp
        intro _
        change ∃ r s, (q.root,r,s,time) ∈ w.railLog
        rw [result.1]
        exact h.1 e result.2 q hq

theorem terminal (h : Logged w) :
    ends d w ↔ w.halt.isNone ∧ nextEvent d w = none ∧ Candidate.mandatory d w := by
  constructor
  · rintro ⟨a,b,c,f,g⟩
    refine ⟨a,b,c,f,?_⟩
    intro v hv hm
    obtain ⟨_,_,_,_,u,hu,hi,_,hd,leg⟩ := g v hv hm
    exact ⟨u,hu,hi,hd,leg⟩
  · rintro ⟨a,b,c,f,g⟩
    refine ⟨a,b,c,f,?_⟩
    intro v hv hm
    obtain ⟨u,hu,hi,hd,leg⟩ := g v hv hm
    have even : v.2.1 % 2 = 0 := by
      by_contra hn
      have eq := (h.2 v hv (by omega)).1
      rw [hm] at eq; contradiction
    obtain ⟨r,s,hr⟩ := (h.2 u hu (by omega)).2
    rw [show u.2.1/2 = v.2.1/2 by omega] at hr
    exact ⟨r,s,u.1,hr,u,hu,hi,rfl,hd,leg⟩

theorem trace (h : Logged w) (a b : Bool) (xs : List (World p)) :
    complete d a b w xs ↔ Candidate.replay d a b w xs := by
  induction xs generalizing w with
  | nil => exact terminal h
  | cons y ys ih =>
    rw [complete,Candidate.replay]
    exact and_congr_right (fun hs => ih (advance h hs))

theorem checked (p : Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    exact ⟨x,fun a b => (trace (d:=d) (start d) a b (x a b)).mp (hx a b),rfl,rfl⟩
  · intro d _ x hx
    exact ⟨x,fun a b => (trace (d:=d) (start d) a b (x a b)).mpr (hx a b),rfl,rfl⟩
#print axioms checked
end
end R20Probe
