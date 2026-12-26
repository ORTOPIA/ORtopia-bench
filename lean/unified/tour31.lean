import Proof
import Mathlib.Tactic
namespace Tour31
noncomputable section
open Classical AgreedTourCount Dispatch Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {p : Parameter} {d : Input p}

def both (a b u v : Node p) := (a=u ∧ b=v) ∨ (a=v ∧ b=u)

def pos {α : Type} (base : Node p) (f : α → Node p) (l : List α) (u v : Node p) (i : Fin l.length) :=
  ((i.val=0 ∨ i.val+1=l.length) ∧ both base (f (l.get i)) u v) ∨
    ∃ j : Fin l.length, j.val=i.val+1 ∧ both (f (l.get i)) (f (l.get j)) u v

def linked (t : Tree p) (u v : Node p) :=
  (∃ i, pos (.inl t.depot) (fun z => .inr (.inl z.1)) t.calls u v i) ∨
  (∃ i : Fin t.calls.length, ∃ r : Route p, ∃ j : Fin r.length,
    r ∈ (t.calls.get i).2 ∧ pos (.inr (.inl (t.calls.get i).1)) (fun c => .inr (.inr c)) r u v j)

-- A chain has a directed head and a fixed last vertex, before closing the cycle.
def chain {α : Type} (base start : Node p) (f : α → Node p) (l : List α) (u v : Node p) :=
    (∃ i : Fin l.length, i.val = 0 ∧ both start (f (l.get i)) u v) ∨
    (∃ i : Fin l.length, i.val+1 = l.length ∧ both base (f (l.get i)) u v) ∨
    (∃ i j : Fin l.length, j.val=i.val+1 ∧ both (f (l.get i)) (f (l.get j)) u v)

theorem pairEq (u v a b : Node p) :
    ({u,v} : Finset (Node p)) = {a,b} ↔ both a b u v := by
  constructor
  · intro h
    have hu : u ∈ ({a,b} : Finset (Node p)) := h ▸ (by simp : u ∈ ({u,v} : Finset (Node p)))
    have hv : v ∈ ({a,b} : Finset (Node p)) := h ▸ (by simp : v ∈ ({u,v} : Finset (Node p)))
    have ha : a ∈ ({u,v} : Finset (Node p)) := by rw [h]; simp
    have hb : b ∈ ({u,v} : Finset (Node p)) := by rw [h]; simp
    simp only [mem_insert,mem_singleton] at hu hv ha hb
    unfold both
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact pair_comm _ _

theorem chain_mem {α : Type} (base start : Node p) (f : α → Node p) (u v : Node p)
    (l : List α) (h : l ≠ []) :
    ({u,v} : Finset (Node p)) ∈ edges base start (l.map f) ↔ chain base start f l u v := by
  induction l generalizing start with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil =>
      simp [chain,edges,pairEq,Fin.exists_fin_succ,both]
      all_goals tauto
    | cons b l =>
      rw [List.map_cons, edges, mem_insert, pairEq, ih (f a) (List.cons_ne_nil _ _)]
      simp [chain,Fin.exists_fin_succ,or_assoc,or_left_comm,or_comm]

theorem cycle_mem {α : Type} (base : Node p) (f : α → Node p) (u v : Node p)
    (l : List α) (h : l ≠ []) :
    ({u,v} : Finset (Node p)) ∈ edges base base (l.map f) ↔ ∃ i, pos base f l u v i := by
  rw [chain_mem _ _ _ _ _ _ h]
  unfold chain pos
  constructor
  · rintro (⟨i,a,b⟩|⟨i,a,b⟩|⟨i,j,a,b⟩)
    · exact ⟨i,.inl ⟨.inl a,b⟩⟩
    · exact ⟨i,.inl ⟨.inr a,b⟩⟩
    · exact ⟨i,.inr ⟨j,a,b⟩⟩
  · rintro ⟨i,(⟨(a|a),b⟩|⟨j,a,b⟩)⟩
    · exact .inl ⟨i,a,b⟩
    · exact .inr (.inl ⟨i,a,b⟩)
    · exact .inr (.inr ⟨i,j,a,b⟩)

theorem graph_mem (t : Tree p) (ht : valid d t) (u v : Node p) :
    ({u,v} : Finset (Node p)) ∈ treeEdges t ↔ linked t u v := by
  unfold treeEdges linked
  dsimp only
  rw [mem_union, cycle_mem _ _ _ _ _ ht.1]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨z,hz,b⟩ := mem_biUnion.mp h
    obtain ⟨r,hr,e⟩ := mem_biUnion.mp b
    have hz := List.mem_toFinset.mp hz
    have a := (ht.2.2.2.2 z hz r hr).1
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    obtain ⟨j,hj⟩ := (cycle_mem _ _ _ _ _ a).mp e
    exact ⟨i,r,j,hr,hj⟩
  · rintro ⟨i,r,j,hr,hj⟩
    have h := List.get_mem t.calls i.val i.isLt
    refine mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr h,mem_biUnion.mpr ⟨r,hr,?_⟩⟩
    exact (cycle_mem _ _ _ _ _ (ht.2.2.2.2 _ h r hr).1).mpr ⟨j,hj⟩


theorem edges_pair (last start : Node p) (l : List (Node p)) (hl : l.Nodup) (a : start ∉ l)
    (b : last ∉ l) (h : start = last → l ≠ []) (e) (he : e ∈ edges last start l) :
    ∃ u v, u ≠ v ∧ e = ({u,v} : Finset (Node p)) := by
  induction l generalizing start with
  | nil =>
    exact ⟨start,last,fun eq => h eq rfl,mem_singleton.mp he⟩
  | cons v l ih =>
    rw [edges,mem_insert] at he
    obtain ⟨hv,hl⟩ := List.nodup_cons.mp hl
    simp only [List.mem_cons, not_or] at a b
    rcases he with rfl|he
    · exact ⟨start,v,a.1,rfl⟩
    · exact ih _ hl hv b.2 (fun eq => False.elim (b.1 eq.symm)) he

theorem price_sum (t : Tree p) (ht : valid d t) :
    (∑ u, ∑ v, if linked t u v then d.price ({u} ∪ {v}) else 0) / 2 = treeCost d t := by
  have pair : ∀ e ∈ treeEdges t, ∃ u v, u ≠ v ∧ e = ({u,v} : Finset (Node p)) := by
    intro e he
    rcases mem_union.mp he with a|a
    · apply edges_pair _ _ _ _ _ _ _ _ a
      · have h := ht.2.1.map (f:=fun s => (Sum.inr (Sum.inl s) : Node p))
          (by intro i j k;simpa using k)
        simpa [List.map_map,Function.comp_def] using h
      · simp
      · simp
      · simp [ht.1]
    · obtain ⟨z,hz,b⟩ := mem_biUnion.mp a
      obtain ⟨r,hr,g⟩ := mem_biUnion.mp b
      obtain ⟨ne,nd,_⟩ := ht.2.2.2.2 z (List.mem_toFinset.mp hz) r hr
      apply edges_pair _ _ _ _ _ _ _ _ g
      · exact nd.map (by intro i j k;simpa using k)
      · simp
      · simp
      · simp [ne]
  have summand : ∀ u v, (if linked t u v then d.price ({u} ∪ {v}) else 0) =
      ∑ e ∈ treeEdges t, if ({u,v} : Finset (Node p)) = e then d.price e else 0 := by
    intro u v
    rw [← graph_mem t ht u v, sum_ite_eq]
    have e : ({u} ∪ {v} : Finset (Node p)) = {u,v} := by ext; simp
    rw [e]
    split_ifs <;> rfl
  simp_rw [summand]
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),treeCost,sum_mul]
  simp_rw [show ∀ u, (∑ v, ∑ e ∈ treeEdges t, if ({u,v}:Finset (Node p))=e then d.price e else 0) =
    ∑ e ∈ treeEdges t, ∑ v, if ({u,v}:Finset (Node p))=e then d.price e else 0 from fun u => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  obtain ⟨a,b,ne,rfl⟩ := pair e he
  have step (u v : Node p) : (if ({u,v} : Finset (Node p))={a,b} then d.price {a,b} else 0) =
      (if a=u then if b=v then d.price {a,b} else 0 else 0) +
      (if b=u then if a=v then d.price {a,b} else 0 else 0) := by
    simp only [pairEq]
    by_cases eq : a=u
    · subst u; simp [both,ne.symm]
    · by_cases e : b=u
      · subst u; simp [both,ne]
      · simp [both,eq,e]
  simp_rw [step,sum_add_distrib]
  have inner (u w z : Node p) : (∑ v, if w=u then if z=v then d.price {a,b} else 0 else 0) =
      if w=u then d.price {a,b} else 0 := by
    by_cases eq : w=u <;> simp [eq]
  simp_rw [inner]
  simp [mul_two]

theorem fin_sum {α : Type} (l : List α) (f : α → Nat) :
    (∑ i : Fin l.length, (f (l.get i) : ℝ)) = ((l.map f).sum : ℝ) := by
  have h : List.ofFn (fun i => f (l.get i)) = l.map f := by
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [← h,List.sum_ofFn,Nat.cast_sum]

theorem nodup {α β : Type} (l : List α) (f : α → β) :
    (∀ i j : Fin l.length, f (l.get i) = f (l.get j) → i=j) ↔ (l.map f).Nodup := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j e
    simp only [List.get_map] at e
    exact Fin.ext (congrArg (@Fin.val l.length) (h _ _ e))
  · intro h i j e
    let i' : Fin (l.map f).length := ⟨i,by simp⟩
    let j' : Fin (l.map f).length := ⟨j,by simp⟩
    have eq : (l.map f).get i' = (l.map f).get j' := by
      simp [List.get_map,i',j',e]
    exact Fin.ext (congrArg (@Fin.val (l.map f).length) (h eq))

def countR (t : Tree p) (c : C p) :=
    ∑ i : Fin t.calls.length, ∑ r ∈ (t.calls.get i).2, if c ∈ r.toFinset then (1:ℝ) else 0

theorem count_eq (t : Tree p) (c : C p) : countR t c = (hits t c : ℝ) := by
  unfold hits countR
  rw [← fin_sum]
  simp

def qty (d : Input p) (s : Finset (C p)) := ∑ c, if c ∈ s then mean d c else 0

theorem equal_qty (s : Finset (C p)) : qty d s = quantity d s := by
  simp [qty,quantity,← Finset.sum_filter]

theorem pr (s : Finset (C p)) : (∑ o, if (∑ c, if c ∈ s then (d.demand o c : ℝ) else 0) ≤
    (d.secondCapacity:ℝ) then d.mass o else 0) = probability d s := by
  apply sum_congr rfl
  intro o _
  have f : univ.filter (fun c => c ∈ s) = s := by ext; simp
  rw [← Finset.sum_filter, f, ← Nat.cast_sum]
  simp only [Nat.cast_le]

theorem cert {k : Nat} {z : ℝ} (e : z = quantity d univ - (k:ℝ)) :
    ((∃ s, quantity d s = z ∧ d.level ≤ probability d s) ∧
    (∀ s, quantity d s > z → probability d s < d.level)) ↔ scan d z := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨⟨k,e,g,?_⟩,h⟩
    rintro j hj ⟨s,u,r⟩
    have lt : (j:ℝ) < k := by exact_mod_cast hj
    exact r.not_lt (h _ (by linarith))
  · exact fun h => ⟨by obtain ⟨_,_,a,_⟩ := h.1; exact a,h.2⟩

theorem cap_eq (hd : 0 < d.secondCapacity) (b : ℕ) :
    (0 < d.secondCapacity ∧ (b:ℝ)*d.secondCapacity ≤ d.firstCapacity ∧
    (b+1:ℝ)*d.secondCapacity > d.firstCapacity) ↔ b = theta d := by
  constructor
  · rintro ⟨_,lo,hi⟩
    exact (Nat.div_eq_of_lt_le (by exact_mod_cast lo) (by exact_mod_cast hi)).symm
  · rintro rfl
    have a := Nat.div_mul_le_self d.firstCapacity d.secondCapacity
    have b := Nat.lt_mul_div_succ d.firstCapacity hd
    rw [Nat.mul_comm] at b
    unfold theta
    exact ⟨hd,by exact_mod_cast a,by exact_mod_cast b⟩

def compact (d : Input p) (a : Plan p) (k b n : ℕ) (f : Tree p → Node p → Node p → Prop) :=
  let z := quantity d univ - k
  (0 < d.secondCapacity ∧ (b:ℝ)*d.secondCapacity ≤ d.firstCapacity ∧
    (b+1:ℝ)*d.secondCapacity > d.firstCapacity) ∧
  ((∃ s, qty d s = z ∧ probability d s ≥ d.level) ∧
    ∀ s,qty d s > z → probability d s < d.level) ∧
  (∀ t ∈ a, 0<t.calls.length ∧ ∀ i j, (t.calls.get i).1 = (t.calls.get j).1 → i=j) ∧
  (∀ t i r, t ∈ a ∧ r ∈ (t.calls.get i).2 → 0<r.length ∧ r.Nodup ∧ probability d r.toFinset ≥ d.level) ∧
  (∀ t ∈ a, (∑ i : Fin t.calls.length, ((t.calls.get i).2.card : ℝ)) ≤ b ∧
    (∀ c, countR t c ≤ 1)) ∧
  (∀ t u v,t ∈ a → (f t u v ↔ linked t u v)) ∧
  (0<b ∧ 0<z ∧ ∀ c, ((n:ℝ)-1)*b*z < p.customers * mean d c ∧
    p.customers * mean d c ≤ (n:ℝ)*b*z) ∧
  (∀ c, (∑ t ∈ a, countR t c) = 1) ∧ n ≤ a.card

theorem decode31 (hd : (gold p).accepts d) (a : Plan p) (k b n : ℕ)
    (f : Tree p → Node p → Node p → Prop) :
    (submitted p).feasible d (a,k,b,n,f) ↔ compact d a k b n f := by
  have mass : (∑ o, d.mass o) = 1 := hd.2.2.2.2.2.2.2.1
  simp only [submitted,mass,div_one,pr]
  rfl

theorem size31 (t : Tree p) :
    (∑ i : Fin t.calls.length, ((t.calls.get i).2.card : ℝ)) =
    (((t.calls.map (fun z => z.2.card)).sum : ℕ) : ℝ) := fin_sum t.calls (fun z => z.2.card)

theorem cost31 (hd : (gold p).accepts d) (a : Plan p) (k b n : ℕ)
    (f : Tree p → Node p → Node p → Prop)
    (ha : ∀ t ∈ a, valid d t) (hf : ∀ t u v,t ∈ a → (f t u v ↔ linked t u v)) :
    (submitted p).value d (a,k,b,n,f) = (gold p).value d a := by
  apply sum_congr rfl
  intro t ht
  refine Eq.trans ?_ (price_sum t (ha t ht))
  change (∑ u, ∑ v, if f t u v then d.price ({u} ∪ {v}) else 0) / 2 = _
  simp only [hf t _ _ ht]

theorem theta_pos (hd : (gold p).accepts d) : 0<theta d :=
  Nat.div_pos (Nat.le_of_lt hd.2.2.2.2.1) hd.2.2.2.1

def crosses (d : Input p) (z : ℝ) (n : ℕ) :=
  ∀ c, ((n:ℝ)-1)*(theta d)*z < p.customers * mean d c ∧
    p.customers * mean d c ≤ (n:ℝ)*(theta d)*z

theorem lower31 (hd : (gold p).accepts d) {z : ℝ} {n : ℕ} (hz : 0<z) (hs : scan d z) :
    crosses d z n ↔ consensus d z n := by
  have hp := theta_pos hd
  have pos : 0 < (theta d:ℝ)*z := by positivity
  constructor
  · intro h
    obtain ⟨t,m,_,ht,hm⟩ := hd.2.2.2.2.2.2.2.2.2.2
    obtain rfl := sameScan hs ht
    let i : C p := ⟨0,hd.2.2.1⟩
    obtain ⟨a,b⟩ := h i
    have g : ceiling (p.customers*mean d i / ((theta d:ℝ)*z)) n := by
      exact ⟨(div_le_iff pos).mpr (by rwa [← mul_assoc]),.inr ((lt_div_iff pos).mpr (by rwa [← mul_assoc]))⟩
    obtain rfl := ceilUnique g (hm.2 i)
    exact hm
  · intro h c
    have hi : 0 < quantity d univ := lt_of_lt_of_le hz (by
      obtain ⟨k,e,_⟩ := hs.1
      rw [e]
      exact sub_le_self _ (Nat.cast_nonneg _))
    have nn : n ≠ 0 := by
      intro ne
      have a := h.1.1
      rw [ne,Nat.cast_zero] at a
      exact (not_le_of_gt (div_pos hi pos)) a
    obtain ⟨up,lo⟩ := h.2 c
    rw [mul_assoc, mul_assoc]
    exact ⟨(lt_div_iff pos).mp (lo.resolve_left nn), (div_le_iff pos).mp up⟩

theorem sums (a : Plan p) (h : ∀ t ∈ a, valid d t) (c : C p) :
    (∑ t ∈ a, countR t c) = ((∑ t ∈ a, visits t c : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro t ht
  rw [count_eq,sameVisits t (show routes d t from (h t ht).2.2.2.2)]

theorem recover31 (hd : (gold p).accepts d) (a : Plan p) (k b n : ℕ)
    (f : Tree p → Node p → Node p → Prop) (h : compact d a k b n f) :
    (gold p).feasible d a := by
  obtain ⟨h1,h2,h3,h4,h5,h6,⟨_,hz,h7⟩,h8,h9⟩ := h
  obtain rfl := (cap_eq hd.2.2.2.1 b).mp h1
  simp only [equal_qty] at h2
  have hs := (cert (d:=d) (k:=k) rfl).mp h2
  have hv : ∀ t ∈ a, valid d t := by
    intro t ht
    apply (eligible d t).mp
    refine ⟨List.length_pos.mp (h3 t ht).1,(nodup _ _).mp (h3 t ht).2,?_,?_,?_⟩
    · intro z hz r hr
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
      have e := h4 t i r ⟨ht,hr⟩
      exact ⟨List.length_pos.mp e.1,e.2⟩
    · have b := (h5 t ht).1
      rw [size31] at b
      exact_mod_cast b
    · intro c
      have b := (h5 t ht).2 c
      rw [count_eq] at b
      exact_mod_cast b
  refine ⟨hv,?_,_,n,hz,hs,(lower31 hd hz hs).mp h7,h9⟩
  intro c
  have b := h8 c
  rw [sums a hv] at b
  exact_mod_cast b

theorem transfer31 (hd : (gold p).accepts d) (a : Plan p) (ha : (gold p).feasible d a) :
    ∃ k b n, compact d a k b n linked := by
  obtain ⟨hv,hc,z,n,hz,hs,hh,hn⟩ := ha
  obtain ⟨k,e,_⟩ := hs.1
  refine ⟨k,theta d,n,(cap_eq hd.2.2.2.1 _).mpr rfl,?_,?_,?_,?_,fun _ _ _ _ => Iff.rfl,?_,?_,hn⟩
  · simp only [equal_qty]
    rw [← e]
    exact (cert e).mpr hs
  · intro t ht
    have v := hv t ht
    exact ⟨List.length_pos.mpr v.1,(nodup _ _).mpr v.2.1⟩
  · rintro t i r ⟨ht,hr⟩
    have b := (hv t ht).2.2.2.2 _ (List.get_mem _ i.val i.isLt) r hr
    exact ⟨List.length_pos.mpr b.1,b.2⟩
  · intro t ht
    have v := (eligible d t).mpr (hv t ht)
    constructor
    · rw [size31]
      exact_mod_cast v.2.2.2.1
    · intro c
      rw [count_eq]
      exact_mod_cast v.2.2.2.2 c
  · rw [← e]
    exact ⟨theta_pos hd,hz,(lower31 hd hz hs).mpr hh⟩
  · intro c
    rw [sums a hv,hc]
    simp

theorem verified : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd a ha
    obtain ⟨k,b,n,h⟩ := transfer31 hd a ha
    exact ⟨(a,k,b,n,linked),(decode31 hd _ _ _ _ _).mpr h,rfl,
      cost31 hd a k b n linked ha.1 (fun _ _ _ _ => Iff.rfl)⟩
  · rintro d hd ⟨a,k,b,n,f⟩ hx
    have h := (decode31 hd a k b n f).mp hx
    have v := recover31 hd a k b n f h
    exact ⟨a,v,rfl,(cost31 hd a k b n f v.1 h.2.2.2.2.2.1).symm⟩
end
end Tour31
#print axioms Tour31.verified
