import Submission
import PlanGraph
import Mathlib.Tactic.Tauto
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

variable {p : Parameter}
private abbrev Row (p : Parameter) := Nat → Vertex p
private abbrev Grid (p : Parameter) := Nat → Row p
private def row (n : Nat) (f : Row p) : Route p :=
  Nat.rec (motive := fun _ => Route p) [] (fun j r => (f (j+1)).elim r (fun a => r ++ [a])) n
private def rows (m : Nat) (a : Nat → Nat) (f : Grid p) : List (Route p) :=
  Nat.rec (motive := fun _ => List (Route p)) []
    (fun j l => if 1 ≤ a j then row (a j) (f j) :: l else l) m
private def okay (n : Nat) (f : Row p) :=
  (∀ j, 1 ≤ j → j ≤ n → f j ≠ none) ∧ (1 ≤ n → f 0 = none ∧ f (n+1) = none)

private lemma row_step (n : Nat) (f : Row p) :
    row (n+1) f = (f (n+1)).elim (row n f) (fun i => row n f ++ [i]) := rfl

private lemma row_head (n : Nat) (f : Row p) (i : Fin p) (hi : f 1 = some i) :
    row (n+1) f = i :: row n (fun j => f (j+1)) := by
  induction n with
  | zero => rw [row_step,hi];rfl
  | succ n ih =>
    rw [row_step,ih,row_step n]
    cases f (n+1+1) <;> rfl

private lemma row_get (n : Nat) (f : Row p)
    (h : ∀ j,1 ≤ j → j ≤ n → f j ≠ none) :
    (row n f).length = n ∧ ∀ j, j < n → (row n f).get? j = f (j+1) := by
  induction n generalizing f with
  | zero => exact ⟨rfl,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ : ∃ i, f 1 = some i := by
      cases he : f 1 with
      | none => exact (h 1 le_rfl (by omega) he).elim
      | some i => exact ⟨i,rfl⟩
    obtain ⟨hl,hg⟩ := ih (fun k => f (k+1)) (fun j hj hu => h _ (by omega) (by omega))
    rw [row_head _ _ _ hi]
    refine ⟨by simp [hl],?_⟩
    rintro (_|j) hj
    · exact hi.symm
    · exact hg j (by omega)

private def line (l : Route p) : Row p := fun j => if j=0 then none else l.get? (j-1)

private lemma line_ok (l : Route p) : okay l.length (line l) ∧ row l.length (line l) = l := by
  have hh : okay l.length (line l) := by
    constructor
    · intro j hj h
      simp [line,show j ≠ 0 by omega,List.get?_eq_get (l := l) (show j-1 < l.length by omega)]
    · intro _
      simp [line]
  refine ⟨hh,?_⟩
  obtain ⟨hl,hg⟩ := row_get _ _ hh.1
  apply List.ext_get?
  intro j
  by_cases hj : j < l.length
  · rw [hg j hj];simp [line]
  · rw [List.get?_eq_none.mpr (by rw [hl];omega),List.get?_eq_none.mpr (by omega)]

private lemma rows_step (m : Nat) (a : Nat → Nat) (f : Grid p) :
    rows (m+1) a f = if 1 ≤ a m then row (a m) (f m) :: rows m a f else rows m a f := rfl

private lemma rows_congr (m : Nat) (a b : Nat → Nat) (f g : Grid p)
    (h : ∀ i, i < m → a i = b i ∧ f i = g i) : rows m a f = rows m b g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rows_step,rows_step,(h m (by omega)).1,(h m (by omega)).2,ih (by intro i hi;exact h i (by omega))]

private lemma encode (m : Nat) (l : List (Route p)) (hl : l.length ≤ m)
    (hn : ∀ r ∈ l, r ≠ []) :
    ∃ (a : Nat → Nat) (f : Grid p), rows m a f = l ∧ ∀ i : Fin m, okay (a i) (f i) := by
  induction m generalizing l with
  | zero =>
    have h : l = [] := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero hl)
    exact ⟨fun _ => 0,fun _ _ => none,h.symm,fun i => Fin.elim0 i⟩
  | succ m ih =>
    cases l with
    | nil =>
      obtain ⟨a,f,he,hk⟩ := ih [] (by simp) (by simp)
      let a' := fun i => if i=m then 0 else a i
      have eq : rows m a' f = rows m a f := rows_congr _ _ _ _ _ fun i hi =>
        ⟨if_neg (ne_of_lt hi),rfl⟩
      refine ⟨a',f,by rw [rows_step,eq,he]; simp [a'],?_⟩
      intro i
      by_cases h : i.val = m
      · simp [a',h,okay];intro j hj he;omega
      · simp only [a',if_neg h];exact hk ⟨i,by omega⟩
    | cons r l =>
      have h0 : 1 ≤ r.length := List.length_pos.mpr (hn r (by simp))
      obtain ⟨a,f,he,hk⟩ := ih l (by simp at hl;exact hl) (fun s hs => hn s (by simp [hs]))
      let a' := fun i => if i=m then r.length else a i
      let f' := fun i => if i=m then line r else f i
      have eq : rows m a' f' = rows m a f := rows_congr _ _ _ _ _ fun i hi =>
        ⟨if_neg (ne_of_lt hi),if_neg (ne_of_lt hi)⟩
      refine ⟨a',f',by rw [rows_step,eq,he];simp [a',f',h0,(line_ok r).2],?_⟩
      intro i
      by_cases h : i.val = m
      · simpa [a',f',h] using (line_ok r).1
      · simp only [a',f',if_neg h];exact hk ⟨i,by omega⟩

private lemma prefix_sum {α : Type} [AddCommMonoid α] (g : Nat → α) (n m : Nat) (hn : n ≤ m) :
    (∑ j : Fin m, if j.val < n then g j.val else 0) = ∑ j : Fin n,g j.val := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun j h => (⟨j.val,(Finset.mem_filter.mp h).2⟩ : Fin n))
  · exact fun _ _ => Finset.mem_univ _
  · intro i _ j _ h; have hh := congrArg Fin.val h;exact Fin.ext hh
  · intro i _
    exact ⟨⟨i.val,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩,rfl⟩
  · exact fun _ _ => rfl

private lemma inner {α : Type} [AddCommMonoid α] (g : Nat → α) (n : Nat) (hn : n ≤ p) :
    (∑ j : Fin (p+2), if 1 ≤ j.val ∧ j.val ≤ n then g j.val else 0) =
      ∑ j : Fin n,g (j.val+1) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.not_succ_le_zero,false_and,if_false,zero_add,Fin.val_succ,
    Nat.succ_le_succ_iff,Nat.zero_le,true_and,show ¬ (1:Nat) ≤ 0 by decide]
  exact prefix_sum (fun j => g (j+1)) n (p+1) (by omega)

private def price (d : Input p) (f : Row p) (j : Nat) :=
  (d.edge (f j) (f (j+1))).elim (0:ℝ) id

private lemma opt (u : Option ℝ) : u.isSome = true ↔ u ≠ none := by cases u <;> simp

private lemma facts (d : Input p) (n : Nat) (f : Row p)
    (h : ∀ j,1 ≤ j → j ≤ n → f j ≠ none) (he : f (n+1) = none) :
    (followsEdges d (f 0) (row n f) ↔ ∀ j, j ≤ n → d.edge (f j) (f (j+1)) ≠ none) ∧
    routeCost d (f 0) (row n f) = (∑ j : Fin (n+1), price d f j) ∧
    ((row n f).map d.demand).sum = (∑ j : Fin n, (f (j.val+1)).elim 0 d.demand) ∧
    ∀ i, (row n f).count i = (∑ j : Fin n, if f (j.val+1) = some i then 1 else 0) := by
  induction n generalizing f with
  | zero =>
    change f 1 = none at he
    change (followsEdges d (f 0) [] ↔ _) ∧ routeCost d (f 0) [] = _ ∧ (([].map d.demand).sum = _) ∧ ∀ i, ([] : Route p).count i = _
    simp [followsEdges,routeCost,Fin.sum_univ_one,price,he]
    cases d.edge (f 0) none <;> simp
  | succ n ih =>
    obtain ⟨i,hi⟩ : ∃ i, f 1 = some i := by
      cases he : f 1 with
      | none => exact (h 1 le_rfl (by omega) he).elim
      | some i => exact ⟨i,rfl⟩
    let g := fun j => f (j+1)
    obtain ⟨A,B,C,D⟩ := ih g (fun j hj hu => h _ (by omega) (by omega)) he
    have hg : g 0 = some i := hi
    rw [hg] at A B
    rw [row_head _ _ _ hi]
    change (followsEdges d (f 0) (i::row n g) ↔ _) ∧ routeCost d (f 0) (i::row n g) = _ ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · rw [followsEdges,A]
      constructor
      · rintro ⟨h0,hg⟩ (_|j) hj
        · rw [show 0+1=1 from rfl,hi]
          exact (opt _).mp h0
        · exact hg j (by omega)
      · intro he
        exact ⟨(opt _).mpr (by rw [← hi]; exact he 0 (by omega)),fun j hj => he (j+1) (by omega)⟩
    · rw [routeCost,Fin.sum_univ_succ,B]
      apply congrArg (fun z => z + (∑ j : Fin (n+1), price d g j))
      change _ = (d.edge (f 0) (f 1)).elim 0 id
      rw [hi]
      cases d.edge (f 0) (some i) <;> rfl
    · rw [List.map_cons,List.sum_cons,C,Fin.sum_univ_succ]
      simp [hi,g]
    · intro j
      rw [List.count_cons,D,Fin.sum_univ_succ]
      simp [hi,g,add_comm,eq_comm]


private lemma cv {m : Nat} (i : Fin m) : i.castSucc.val = i.val := rfl
private def good (m : Nat) (a : Nat → Nat) (f : Grid p) :=
  ∀ i : Fin m, okay (a i) (f i)

private lemma basics (m : Nat) (a : Nat → Nat) (f : Grid p) :
    (rows m a f).length ≤ m ∧
    ∀ r, r ∈ rows m a f ↔ ∃ i : Fin m, 1 ≤ a i ∧ r = row (a i) (f i) := by
  induction m with
  | zero => simp [rows]
  | succ m ih =>
    rw [rows_step]
    constructor
    · split
      · exact Nat.succ_le_succ ih.1
      · exact Nat.le_succ_of_le ih.1
    · intro r
      rw [Fin.exists_fin_succ']
      simp only [cv,Fin.val_last]
      split <;> rename_i h
      · simp only [List.mem_cons,ih.2,h,true_and]; exact or_comm
      · simp only [ih.2,h,false_and,or_false]

private lemma rows_sum {α : Type} [AddCommMonoid α] (m : Nat) (a : Nat → Nat) (f : Grid p) (w : Route p → α) :
    ((rows m a f).map w).sum =
      ∑ i : Fin m,if 1 ≤ a i then w (row (a i) (f i)) else 0 := by
  induction m with
  | zero => simp [rows]
  | succ m ih =>
    rw [rows_step,Fin.sum_univ_castSucc]
    simp only [cv,Fin.val_last]
    split <;> simp [ih, *,add_comm]

private lemma rows_count (m : Nat) (a : Nat → Nat) (f : Grid p) (j : Fin p) :
    (rows m a f).join.count j = ∑ i : Fin m,(row (a i) (f i)).count j := by
  induction m with
  | zero => simp [rows]
  | succ m ih =>
    rw [rows_step,Fin.sum_univ_castSucc]
    simp only [cv,Fin.val_last]
    split
    · simp [List.count_append,ih,add_comm]
    · rw [show a m=0 by omega];simp [ih,show row 0 (f m)=[] by rfl]

private def cnt (a : Nat) (f : Row p) (j : Fin p) :=
  ∑ z : Fin (p+2), if 1 ≤ z.val ∧ z.val ≤ a ∧ f z.val = some j then 1 else 0

private lemma cnt_eq (d : Input p) (a : Nat) (f : Row p) (h : okay a f)
    (ha : a ≤ p) (j : Fin p) : cnt a f j = (row a f).count j := by
  unfold cnt
  simp only [ite_and]
  have e := inner (fun k => if f k = some j then (1:Nat) else 0) a ha
  simp only [ite_and] at e
  rw [e]
  by_cases hk : 1 ≤ a
  · exact ((facts d a f h.1 (h.2 hk).2).2.2.2 j).symm
  · subst_vars
    rw [show a = 0 by omega]
    simp [row]

private lemma raw_ok (d : Input p) (a : Nat → Nat) (f : Grid p)
    (hx : (submitted p).feasible d (a,f)) : good d.fleet a f := by
  intro i
  refine ⟨?_,fun h => ⟨hx.2.2.1 i h,hx.2.2.2.1 i h⟩⟩
  intro j hj h
  have b : a i ≤ p := (hx.1 i).2
  exact hx.2.2.2.2.1 i ⟨j,by omega⟩ ⟨hj,h⟩

private lemma seen (d : Input p) (a : Nat → Nat) (f : Grid p)
    (hx : (submitted p).feasible d (a,f)) :
    ∀ j : Fin p, (rows d.fleet a f).join.count j = 1 := by
  intro j
  rw [rows_count]
  exact Eq.trans (Finset.sum_congr rfl fun i _ =>
    (cnt_eq d (a i) (f i) (raw_ok d a f hx i) (hx.1 i).2 j).symm) (hx.2.2.2.2.2.2.2.1 j)

private lemma valid (d : Input p) (a : Nat → Nat) (f : Grid p)
    (hx : (submitted p).feasible d (a,f)) : feasible d (rows d.fleet a f) := by
  refine ⟨(basics _ _ _).1,?_,seen _ _ _ hx⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩ := (basics _ _ _).2 r |>.mp hr
  have h := raw_ok d a f hx i
  have b : a i ≤ p := (hx.1 i).2
  obtain ⟨h0,he⟩ := h.2 hi
  obtain ⟨E,_,C,_⟩ := facts d (a i) (f i) h.1 he
  rw [h0] at E
  refine ⟨List.length_pos.mp (by rw [(row_get _ _ h.1).1];exact hi),?_,E.mpr ?_,?_⟩
  · apply List.nodup_iff_count_le_one.mpr
    intro j
    rw [← seen d a f hx j,rows_count]
    exact Finset.single_le_sum (f:=fun u : Fin d.fleet => (row (a u) (f u)).count j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro j hj
    exact hx.2.2.2.2.2.1 i ⟨j,by omega⟩ ⟨hi,hj⟩
  · rw [C,← inner (fun z => (f i z).elim 0 d.demand) _ b]
    exact hx.2.2.2.2.2.2.2.2.2.1 i hi

private lemma cost (d : Input p) (a : Nat → Nat) (f : Grid p)
    (hx : (submitted p).feasible d (a,f)) :
    (model p).value d (rows d.fleet a f) = (submitted p).value d (a,f) := by
  change ((rows d.fleet a f).map (routeCost d none)).sum = _
  rw [rows_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := raw_ok _ _ _ hx i
  have b : a i ≤ p := (hx.1 i).2
  by_cases hi : 1 ≤ a i
  · obtain ⟨h0,he⟩ := h.2 hi
    have C := (facts d (a i) (f i) h.1 he).2.1
    rw [h0] at C
    dsimp only
    rw [if_pos hi,if_pos hi,C]
    simpa only [Nat.lt_succ_iff] using (prefix_sum (price d (f i)) (a i+1) (p+2) (by omega)).symm
  · dsimp only
    rw [if_neg hi,if_neg hi]

private lemma exclusive {α : Type} [Fintype α] (w : α → ℕ) (h : (∑ i,w i) ≤ 1)
    {i j : α} (hne : i ≠ j) (hi : 1 ≤ w i) (hj : 1 ≤ w j) : False := by
  classical
  have he := Finset.sum_le_sum_of_subset (Finset.subset_univ ({i,j} : Finset α)) (f:=w)
  rw [Finset.sum_insert (by simp [hne]),Finset.sum_singleton] at he
  have hh := le_trans he h
  omega

private def hit (a : Nat) (f : Row p) (j : Fin p) (k : Fin (p+2)) : Nat :=
  if 1 ≤ k.val ∧ k.val ≤ a ∧ f k.val = some j then 1 else 0

private lemma present (a : Nat) (f : Row p) (j : Fin p) (k : Fin (p+2))
    (hl : 1 ≤ k.val) (hu : k.val ≤ a) (he : f k.val = some j) :
    1 ≤ cnt a f j := by
  have h : hit a f j k = 1 := if_pos ⟨hl,hu,he⟩
  exact h.symm.trans_le (Finset.single_le_sum (f:=hit a f j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))

private lemma submitted_ok (d : Input p) (a : Nat → Nat) (f : Grid p) (hs : good d.fleet a f)
    (hx : feasible d (rows d.fleet a f)) : (submitted p).feasible d (a,f) := by
  have rr (i : Fin d.fleet) (h : 1 ≤ a i) := hx.2.1 _ (((basics _ _ _).2 _).mpr ⟨i,h,rfl⟩)
  have bound (i : Fin d.fleet) : a i ≤ p := by
    by_cases hi : 1 ≤ a i
    · have he := (rr i hi).2.1.length_le_card
      rw [(row_get _ _ (hs i).1).1] at he
      simpa [Customer] using he
    · omega
  have cnt_all (j : Fin p) : (∑ i : Fin d.fleet,cnt (a i) (f i) j) = 1 := by
    rw [← hx.2.2 j,rows_count]
    exact Finset.sum_congr rfl fun i _ => cnt_eq d (a i) (f i) (hs i) (bound i) j
  refine ⟨fun i => ⟨Nat.zero_le _,bound i⟩,?_,fun i hi => ((hs i).2 hi).1,
    fun i hi => ((hs i).2 hi).2,fun i k h => (hs i).1 k h.1 h.2,?_,?_,cnt_all,?_,?_,?_⟩
  · intro i k
    change f i k = none ∨ ∃ j,f i k = some j
    cases f i k <;> simp
  · intro i k h
    have hi : 1 ≤ a i := h.1
    obtain ⟨h0,he⟩ := (hs i).2 hi
    have H := (facts d (a i) (f i) (hs i).1 he).1
    rw [h0] at H
    exact H.mp (rr i hi).2.2.1 k h.2
  · intro i k l h he
    rcases h with ⟨hk,hk',hl,hl',hlt⟩
    have hn := (hs i).1 _ hk hk'
    change f i k = f i l at he
    obtain ⟨j,hj⟩ : ∃ j, f i k = some j := by cases e : f i k with
      | none => exact (hn e).elim
      | some j => exact ⟨j,rfl⟩
    have hle : cnt (a i) (f i) j ≤ 1 := by
      rw [← cnt_all j]
      exact Finset.single_le_sum (f:=fun v : Fin d.fleet => cnt (a v) (f v) j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact exclusive (hit (a i) (f i) j) hle (show k ≠ l from ne_of_lt hlt)
      (le_of_eq (if_pos ⟨hk,hk',hj⟩).symm) (le_of_eq (if_pos ⟨hl,hl',he.symm.trans hj⟩).symm)
  · intro i u k l h he
    rcases h with ⟨hne,hk,hk',hl,hl'⟩
    have hn := (hs i).1 _ hk hk'
    change f i k = f u l at he
    obtain ⟨j,hj⟩ : ∃ j, f i k = some j := by cases e : f i k with
      | none => exact (hn e).elim
      | some j => exact ⟨j,rfl⟩
    exact exclusive (fun v : Fin d.fleet => cnt (a v) (f v) j) (cnt_all j).le hne
      (present _ _ _ k hk hk' hj) (present _ _ _ l hl hl' (he.symm.trans hj))
  · intro i hi
    have hc := (facts d (a i) (f i) (hs i).1 ((hs i).2 hi).2).2.2.1
    rw [← inner (fun z => (f i z).elim 0 d.demand) _ (bound i)] at hc
    exact hc.symm.trans_le (rr i hi).2.2.2
  · have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun i : Fin d.fleet => if 1 ≤ a i then (1:Nat) else 0)
        (g:=fun _ => 1) (fun i _ => by dsimp only; split <;> decide)
    simpa using h

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers (a := model p) (b := submitted p) rfl
  · intro d hd x hx
    change feasible d x at hx
    obtain ⟨a,f,he,hs⟩ := encode d.fleet x hx.1 (fun r hr => (hx.2.1 r hr).1)
    change List (Route p) at x
    subst x
    have H := submitted_ok d a f hs hx
    exact ⟨(a,f),H,rfl,(cost d a f H).symm⟩
  · rintro d hd ⟨a,f⟩ hx
    exact ⟨rows d.fleet a f,valid d a f hx,rfl,cost d a f hx⟩
#print axioms verified
end
