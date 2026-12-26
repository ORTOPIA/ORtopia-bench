import Repair
noncomputable section
open Classical WholeReference PlanGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
namespace GridAC
variable {p : GParam}
lemma restoreWide {d : Input p} (hp : 0 < d.base) {v : Run p}
    (hv : (gold p).feasible d v) :
    rows false d (clean d v) (observe v) (physical d v) := by
  obtain ⟨href,hresp,hint,hs⟩ := hv

  have gg (s : C p) (g : G p) := ((hs s).1.2.1 g)
  have hx (s : C p) (e : E p) (t : Bool) :
      flux d s ((clean d v).state s) (physical d v s) t e (d.branch e).transformer := by
    simp only [flux,flow_eq]
    exact ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_,href,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro g
    refine ⟨rfl,rfl,fun h => ?_⟩
    obtain ⟨a,b,w⟩ := hint g h
    exact ⟨a,b,by simpa only [calcEq,clean,observe] using w.symm⟩
  · exact fun s i r plus j => (seg _ _ _).mpr (((hs s).1.1 i).2.2.2.2 r plus j)
  · intro s e j
    change segment d j (if (d.branch e).online then (v.state s).branchSlack e j else 0)
    split
    · rename_i he
      exact (seg _ _ _).mpr ((hs s).1.2.2 e he j)
    · exact ⟨⟨le_rfl,fun _ => div_nonneg (by norm_num) hp.le⟩,fun _ => div_nonneg (by norm_num) hp.le⟩
  · intro s i
    obtain ⟨a,b,c,m,_⟩ := (hs s).1.1 i
    simp only [shunt,postEq]
    exact ⟨⟨a,b⟩,c,m⟩
  · intro s g he
    have gp := gg s g
    dsimp only at gp
    rw [if_pos ((gen _ _ _).mp he)] at gp
    exact ⟨⟨gp.1,gp.2.1⟩,gp.2.2⟩
  · intro s g he
    have gp := gg s g
    dsimp only at gp
    rw [if_neg (mt (gen _ _ _).mpr he)] at gp
    exact gp
  · rintro s e t ⟨_,he⟩
    have hf := hx s e t
    rw [Bool.eq_false_iff.mpr he] at hf
    exact hf
  · rintro s e t ⟨_,he⟩
    have hf := hx s e t
    rw [he] at hf
    exact hf
  · exact fun s i => (balance (physicalGood d v s)).mpr (hs s).2.2 i false
  · exact fun s i => (balance (physicalGood d v s)).mpr (hs s).2.2 i true
  · intro s e t he
    have hr := (ratings (physicalGood d v s)).mpr (hs s).2.1 e t he
    simpa only [rating,clean,he.1,if_true] using hr
  · rintro k g ⟨he,ha⟩
    have hr := (hresp k g ((gen _ _ _).mp he)).1
    rw [if_neg (mt (area _ _ _).mpr ha)] at hr
    exact hr
  · rintro k g ⟨he,ha⟩
    have hr := (hresp k g ((gen _ _ _).mp he)).1
    rw [if_pos ((area _ _ _).mp ha)] at hr
    exact (sat _ _ _ _).mpr hr
  · intro k g he
    exact (sat _ _ _ _).mpr (hresp k g ((gen _ _ _).mp he)).2



end GridAC
namespace Exact439
open GridAC
variable {p : GParam}
-- Each innermost list is a record of counts and signed per-unit entries.
-- A zero terminates that record, never the other records at this bus.
def limit (up : Bool) : List (ℕ × ℝ) → ℝ
  | [] => 0
  | (n,b) :: tail => if (n:ℝ)*b = 0 then 0 else
      (n:ℝ)*(if up then max 0 b else min 0 b) + limit up tail

abbrev Records := List (List (ℕ × ℝ))
def total (up : Bool) : Records → ℝ
  | [] => 0
  | z :: tail => limit up z + total up tail

theorem sign (r : Records) : total false r ≤ 0 ∧ 0 ≤ total true r := by
  have l (s : List (ℕ × ℝ)) : limit false s ≤ 0 ∧ 0 ≤ limit true s := by
    induction s with
    | nil => exact ⟨le_rfl,le_rfl⟩
    | cons a s ih =>
      obtain ⟨n,b⟩ := a
      by_cases hz : (n:ℝ)*b = 0
      · simp [limit,hz]
      · simp only [limit,if_neg hz,Bool.false_eq_true,not_false_eq_true,if_false,if_true]
        exact ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (min_le_left _ _)) ih.1,
          add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)) ih.2⟩
  induction r with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons z r ih => exact ⟨add_nonpos (l z).1 ih.1,add_nonneg (l z).2 ih.2⟩

def piece (lo hi : ℝ) (j : Fin 8) :=
  if j = 0 then (if lo = 0 then hi else lo)
  else if j = 1 then (if lo = 0 then 0 else hi) else 0

def pack (d : Input p) (r : I p → Records) : Input p :=
  {d with switched := fun _ => true, blockCount := fun _ _ => 1, blockSusceptance := fun i j => piece (total false (r i)) (total true (r i)) j * d.base}

def choose (up : Bool) (x : ℝ) := if up then max 0 x else min 0 x

theorem compressed (lo hi : ℝ) (a : lo ≤ 0) (b : 0 ≤ hi) (up : Bool) :
    (∑ j : Fin 8, if ∀ t ≤ j, piece lo hi t ≠ 0 then choose up (piece lo hi j) else 0)
       = if up then hi else lo := by
  have ok (j : Fin 8) : (if ∀ t ≤ j, piece lo hi t ≠ 0 then choose up (piece lo hi j) else 0) =
      choose up (piece lo hi j) := by
    by_cases h : piece lo hi j = 0
    · simp [h,choose]
    have e : j = 0 ∨ j = 1 := by
      by_cases h0 : j = 0
      · exact Or.inl h0
      by_cases h1 : j = 1
      · exact Or.inr h1
      exact (h (by simp [piece,h0,h1])).elim
    refine if_pos ?_
    intro t ht
    rcases e with rfl|rfl
    · have eq := (by decide : ∀ t : Fin 8, t ≤ 0 → t = 0) t ht
      rw [eq]
      exact h
    · have eq := (by decide : ∀ t : Fin 8, t ≤ 1 → t = 0 ∨ t = 1) t ht
      rcases eq with rfl | rfl
      · have n : lo ≠ 0 := fun e => h (by simp [piece,e])
        simp [piece,n]
      · exact h
  simp_rw [ok]
  rw [← Finset.sum_subset (Finset.subset_univ ({0,1} : Finset (Fin 8))) (by
    intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [piece,hj.1,hj.2,choose])]
  rw [Finset.sum_insert (by decide : (0:Fin 8) ∉ ({1}:Finset (Fin 8))),Finset.sum_singleton]
  by_cases e : lo = 0
  · subst lo
    cases up <;> simp [piece,choose,min_eq_left b,max_eq_right b]
  · cases up <;> simp [piece,e,choose,min_eq_left b,max_eq_right b,min_eq_right a,max_eq_left a]

theorem blocks (d : Input p) (r : I p → Records) (hp : 0 < d.base) (i : I p) (up : Bool) :
    bound (pack d r) i up = total up (r i) := by
  have z := compressed _ _ (sign (r i)).1 (sign (r i)).2 up
  unfold bound
  simp only [pack,Nat.cast_one,one_mul,mul_div_cancel_right₀ _ hp.ne',true_and]
  cases up
  · simpa [choose] using z
  · simpa [choose] using z

theorem result (p : GParam) (d : Input p) (r : I p → Records) (hp : 0 < d.base)
    (a : Plan p) (v : ℝ) :
    Reachable (model p) (pack d r) a v ↔ Reachable (R15.indexed p) (pack d r) a v := by
  let b := pack d r
  constructor
  · rintro ⟨w,hw,ha,hv⟩
    let x := encode b (clean b w)
    refine ⟨x,?_,ha,?_⟩
    · change rows false b (decode (encode b (clean b w))) x.1 (meter x)
      rw [decoded]
      exact restoreWide (d:=b) hp hw
    · change (submitted p).value b (encode b (clean b w)) = _
      rw [paid,decoded,cleanScore,value]
      exact hv
  · rintro ⟨x,hx,ha,hv⟩
    have h : rows false b (decode x) x.1 (meter x) := hx
    have ho : observe (decode x) = x.1 := reading h rfl
    rw [← ho] at h
    refine ⟨decode x,extract h,ho.trans ha,?_⟩
    exact ((paid b x).trans (value b _)).symm.trans hv
end Exact439
end
#check Exact439.blocks
#check Exact439.result
#print axioms Exact439.blocks
#print axioms Exact439.result
