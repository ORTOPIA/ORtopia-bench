import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace PortSlots
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


def clean (x : Plan p) : Plan p :=
  {x with before := fun k l => if k = l then false else x.before k l
          left := fun k l => if k = l then false else x.left k l}
theorem clear (x : Plan p) (d : Input p) (h : berthOk d x) : clean x = x := by
  have a : (fun k l => if k = l then false else x.before k l) = x.before := by
    funext k l
    by_cases e : k = l
    · subst l; simp [(h.1 k).2.2.2.2.1]
    · simp [e]
  have b : (fun k l => if k = l then false else x.left k l) = x.left := by
    funext k l
    by_cases e : k = l
    · subst l; simp [(h.1 k).2.2.2.2.2]
    · simp [e]
  unfold clean
  rw [a,b]
theorem mark (b : Bool) : (if b then 1 else 0 : ℝ) = bit b := rfl
theorem product (a : ℝ) (P : Prop) [Decidable P] :
    a * (if P then 1 else 0) = if P then a else 0 := by split <;> simp
theorem sumOne {n : Nat} (j : Fin n) : (∑ i, if j = i then (1:ℝ) else 0) = 1 := by simp
theorem atOne {n : Nat} (j : Fin n) (g : Fin n → ℝ) :
    g j = ∑ i, g i * (if j = i then 1 else 0) := by simp [product]
theorem block {n : Nat} (a b : Nat) (ha : a ≤ b) (hb : b ≤ n) :
    (∑ i : Fin n, if a ≤ i.val ∧ i.val < b then (1:ℝ) else 0) = ↑(b-a) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then (1:ℝ) else 0)]
  have e : (Finset.range n).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range,Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter,e,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]

theorem timeBlock {n : Nat} (a b : Fin n) (h : a ≤ b) :
    (↑(b.val+2) : ℝ) ≥ ↑a.val.succ +
      ∑ i : Fin n, if a.val ≤ i.val ∧ i.val ≤ b.val then (1:ℝ) else 0 := by
  have ab : a.val ≤ b.val+1 := Nat.le_succ_of_le h
  simp only [show ∀ i : Fin n, i.val ≤ b.val ↔ i.val < b.val+1 from fun _ => by omega]
  rw [block a.val (b.val+1) ab b.isLt, Nat.cast_sub ab]
  push_cast; linarith

theorem dockTransitions {n : Nat} (a i : Fin n) (l : Nat) (hl : 0 < l) :
    let start := fun j : Fin n => if a = j then (1:ℝ) else 0
    let span := fun j : Fin n => if a.val ≤ j.val ∧ j.val < a.val+l then (1:ℝ) else 0
    (i.val = 0 → start i = span i) ∧ start i ≤ span i ∧
    ∀ j : Fin n, i.val = j.val.succ → span i - span j ≤ start i ∧ start i ≤ 1 - span j := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro h; split_ifs <;> first | norm_num; done | exfalso; omega
  · split_ifs <;> first | norm_num; done | exfalso; omega
  · intro j h
    split_ifs <;> first | norm_num; done | exfalso; omega

theorem timeTransitions {n : Nat} (a b i : Fin n) (ab : a ≤ b) :
    let start := fun j : Fin n => if a = j then (1:ℝ) else 0
    let span := fun j : Fin n => if a.val ≤ j.val ∧ j.val ≤ b.val then (1:ℝ) else 0
    let stop := fun j : Fin n => if b = j then (1:ℝ) else 0
    (i.val = 0 → start i = span i) ∧ (i.val.succ = n → stop i = span i) ∧
    start i ≤ span i ∧ stop i ≤ span i ∧
    (↑(b.val+2) : ℝ) ≥ ↑(i.val+2) * span i ∧
    ∀ j : Fin n, j.val = i.val.succ → span j - span i ≤ start j ∧ start j ≤ 1-span i ∧
      span i - span j ≤ stop i ∧ stop i ≤ 1-span j := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h; split_ifs <;> first | norm_num; done | exfalso; omega
  · intro h; split_ifs <;> first | norm_num; done | exfalso; omega
  · split_ifs <;> first | norm_num; done | exfalso; omega
  · split_ifs <;> first | norm_num; done | exfalso; omega
  · split
    · rename_i e; rw [mul_one]; exact Nat.cast_le.mpr (Nat.add_le_add_right e.2 2)
    · rw [mul_zero]; exact Nat.cast_nonneg _
  · intro j h
    split_ifs <;> first | norm_num; done | exfalso; omega

theorem disjointSpace {n : Nat} (a b : Fin n) (l : Nat) (v : Bool) :
    (∀ s : Fin n, bit v +
      (∑ i : Fin n, if i.val ≥ s.val.succ-l ∧ a = i then (1:ℝ) else 0) +
      (if b = s then 1 else 0) ≤ 2) ↔ (v = true → a.val + l ≤ b.val) := by
  have e (s : Fin n) :
      (∑ i : Fin n, if i.val ≥ s.val.succ-l ∧ a = i then (1:ℝ) else 0) =
        if a.val ≥ s.val.succ-l then 1 else 0 := by
    rw [Finset.sum_eq_single a (by intro i _ h; simp [Ne.symm h]) (by simp)]
    simp
  simp only [e]
  constructor
  · intro h hv
    specialize h b
    by_contra miss
    rw [if_pos (by omega),if_pos rfl,hv] at h
    norm_num [bit] at h
  · intro h s
    unfold bit; split_ifs <;> first | norm_num; done | exfalso; subst_vars; specialize h rfl; omega

theorem disjointTime {n : Nat} (a b c d : Fin n) (v : Bool) (ab : a ≤ b) (cd : c ≤ d) :
    (∀ i j : Fin n, i.val.succ ≥ j.val → bit v +
      (if a.val ≤ i.val ∧ i.val ≤ b.val then (1:ℝ) else 0) +
      (if c.val ≤ j.val ∧ j.val ≤ d.val then (1:ℝ) else 0) ≤ 2) ↔
      (v = true → b.val + 1 < c.val) := by
  constructor
  · intro h hv
    by_contra miss
    specialize h b c (not_lt.mp miss)
    rw [if_pos ⟨ab,le_rfl⟩,if_pos ⟨le_rfl,cd⟩,hv] at h
    norm_num [bit] at h
  · intro h i j hj
    unfold bit; split_ifs <;> first | norm_num; done | exfalso; specialize h (by assumption); omega
theorem uniqueLoc {n m : Nat} (loc : Fin n → Fin m) :
    (∀ s, (∑ g, if loc g = s then (1:ℝ) else 0) ≤ 1) ↔ Function.Injective loc := by
  constructor
  · intro h i j e
    by_contra neq
    have grow := Finset.sum_erase_add _ (fun k => if loc k = loc i then (1:ℝ) else 0) (Finset.mem_univ i)
    have val := h (loc i)
    rw [←grow] at val
    have lower := Finset.single_le_sum (s := Finset.univ.erase i)
      (f := fun k => if loc k = loc i then (1:ℝ) else 0)
      (by intro k _; dsimp only; split <;> norm_num) (Finset.mem_erase.mpr ⟨Ne.symm neq,Finset.mem_univ j⟩)
    simp only [if_true,e] at lower val
    linarith
  · intro inj s
    by_cases h : ∃ g, loc g = s
    · obtain ⟨g,rfl⟩ := h
      simp [inj.eq_iff]
    · push_neg at h; simp [h]

theorem order {n m : Nat} (loc : Fin n → Fin m) :
    (∀ s : Fin m, (∑ g, if loc g = s then (1:ℝ) else 0) ≤ 1 ∧ ∀ h : Fin n,
      (∑ g : Fin n, if g.val < h.val then
        ∑ i : Fin m, if i.val > s.val then (if loc g = i then (1:ℝ) else 0) else 0
          else 0) ≤ ↑(n*m) * (1 - if loc h = s then 1 else 0)) ↔
      StrictMono loc := by
  have e (g : Fin n) (s : Fin m) :
      (∑ i : Fin m, if i.val > s.val then (if loc g = i then (1:ℝ) else 0) else 0) =
        if (loc g).val > s.val then 1 else 0 := by
    rw [Finset.sum_eq_single (loc g) (by intro i _ h; simp [Ne.symm h]) (by simp)]
    simp
  simp only [e]
  constructor
  · intro H g h gh
    have inj := (uniqueLoc loc).mp (fun i => (H i).1)
    apply lt_of_le_of_ne _ (inj.ne gh.ne)
    by_contra bad
    have gt : (loc g).val > (loc h).val := not_le.mp bad
    have val := (H (loc h)).2 h
    rw [if_pos rfl,sub_self,mul_zero] at val
    have lower := Finset.single_le_sum (s := Finset.univ)
      (f := fun k : Fin n => if k.val < h.val then if (loc k).val > (loc h).val then (1:ℝ) else 0 else 0)
      (by intro k _; dsimp only; split_ifs <;> norm_num) (Finset.mem_univ g)
    simp only [if_pos (show g.val < h.val from gh),if_pos gt] at lower
    exact (not_le.mpr zero_lt_one) (lower.trans val)
  · intro asc s
    refine ⟨(uniqueLoc loc).mpr asc.injective s,?_⟩
    intro h
    by_cases atS : loc h = s
    · subst s
      rw [if_pos rfl,sub_self,mul_zero]
      apply Finset.sum_nonpos
      intro i _
      split
      · rename_i low; rw [if_neg (show ¬ (loc i).val > (loc h).val from not_lt.mpr (asc low).le)]
      · exact le_rfl
    · rw [if_neg atS,sub_zero,mul_one]
      calc
        _ ≤ ∑ _ : Fin n, (1:ℝ) :=
          Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num)
        _ = ↑n := by simp
        _ ≤ ↑(n*m) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (lt_of_le_of_lt (Nat.zero_le _) s.isLt))

theorem crane (op av : Bool) (s t : Pos p) :
    (bit op ≤ bit av * (if s=t then 1 else 0)) ↔ (op = true → s=t ∧ av=true) := by
  cases op <;> cases av <;> by_cases e : s=t <;> norm_num [e,bit]
theorem busy (d : Input p) (x : Plan p) (k : Ship p) (s : Pos p) (t : Period p) :
    let berth := if (x.berthStart k).val ≤ s.val ∧ s.val < (x.berthStart k).val+d.length k then (1:ℝ) else 0
    let time := if (x.begin k).val ≤ t.val ∧ t.val ≤ (x.finish k).val then (1:ℝ) else 0
    let b := berth * time
    b ≤ berth ∧ b ≤ time ∧ b ≥ berth+time-1 ∧
      (↑(x.begin k).val.succ : ℝ) ≤ ↑t.val.succ * b + ↑p.periods * (1-b) ∧
      (↑((x.finish k).val+2) : ℝ) ≥ ↑(t.val+2) * b := by
  have h := (x.begin k).isLt
  dsimp only
  have h1 : (↑(x.begin k).val : ℝ) + 1 ≤ ↑p.periods := by exact_mod_cast h
  have h2 : 0 ≤ (↑(x.finish k).val : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) (x.finish k).val; linarith
  split_ifs <;> norm_num <;> first | exact ⟨h1,h2⟩ | omega
theorem shiftReq (d : Input p) (x : Plan p) (s : Pos p) (k : Ship p) :
    (∑ i : Fin (d.length k), d.workload k i *
      (if (x.berthStart k).val+i.val = s.val then (1:ℝ) else 0)) = required d x k s := by
  simp only [product,required]
theorem active (d : Input p) (x : Plan p) (k : Ship p) (s : Pos p) (t : Period p) :
    (if (x.berthStart k).val ≤ s.val ∧ s.val < (x.berthStart k).val+d.length k ∧
      (x.begin k).val ≤ t.val ∧ t.val ≤ (x.finish k).val then (1:ℝ) else 0) =
        bit (present d x k s t) := by
  simp only [bit,present,decide_eq_true_eq]; rfl
theorem service (d : Input p) (x : Plan p) (s : Pos p) (k : Ship p) (t : Period p) :
    (if (x.berthStart k).val ≤ s.val ∧ s.val < (x.berthStart k).val+d.length k ∧
      (x.begin k).val ≤ t.val ∧ t.val ≤ (x.finish k).val then
      (∑ g, if x.operating g s t then x.productivity t g else 0) else 0) =
        handled d x k s t := by
  simp only [handled,present,decide_eq_true_eq,siteWork,operation]; rfl
theorem remaining (d : Input p) (x : Plan p) (s : Pos p) (k : Ship p) (t : Period p) :
    (if t.val = 0 then required d x k s else required d x k s -
      ∑ r : Period p, if r.val < t.val then handled d x k s r else 0) = backlog d x k s t := by
  by_cases h : t.val = 0
  · simp [h,backlog,show ∀ i : Period p, ¬ i < t from fun i => show ¬ i.val < t.val from by rw [h]; exact Nat.not_lt_zero _]
  · rw [if_neg h]; rfl

theorem prodOp (x : Plan p) (g : Crane p) (s : Pos p) (t : Period p) :
    x.productivity t g * bit (x.operating g s t) = operation x g s t := product _ _
theorem prodShip (d : Input p) (x : Plan p) (s : Pos p) (k : Ship p) (t : Period p) :
    (∑ g, if x.operating g s t then x.productivity t g else 0) * bit (present d x k s t) =
      handled d x k s t := product _ _

theorem productNN (v : ℝ) (b : Bool) (h : 0 ≤ v) :
    0 ≤ (if b then v else 0) ∧ (if b then v else 0) ≤ v := by split <;> exact ⟨by first | exact h | exact le_rfl,by first | exact h | exact le_rfl⟩

theorem align (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ (model p).feasible d (clean x) := by
  dsimp only [submitted,model]
  simp only [mark,disjointSpace,crane,shiftReq,active,service,remaining,prodOp,prodShip]
  constructor
  · rintro ⟨start,span,space,time,rel,prior,loc,worker,_,truck,operate,ship,car⟩
    have len (k : Ship p) : 0 < d.length k := by
      have h := ((span k).2 (x.berthStart k)).2.1
      by_contra miss
      have e : d.length k = 0 := Nat.eq_zero_of_not_pos miss
      norm_num [e] at h
    have fin (k : Ship p) : x.begin k ≤ x.finish k := by
      have h := ((time k).2.2.2.2.2.2.2 (x.begin k)).2.2.1
      by_contra miss
      have e : ¬ (x.begin k).val ≤ (x.finish k).val := miss
      norm_num [e] at h
    refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,fun i t => (worker t).2 i,fun t => (truck t).1⟩,⟨?_,?_,fun s t => (car s).2 t⟩⟩
    · intro k
      have cap := (start k).2.2.2.1
      have release := (start k).2.2.2.2
      rw [le_sub_iff_add_le] at cap
      have c : (x.berthStart k).val+1+d.length k ≤ p.positions := by exact_mod_cast cap
      refine ⟨len k,c,?_,fin k,?_,?_⟩
      · simpa [clean] using release
      · simp [clean]
      · simp [clean]
    · intro k l ne
      have later := (disjointTime _ _ _ _ _ (fin k) (fin l)).mp (prior k l ne)
      have disj := space k l ne
      dsimp only [clean]
      simp only [if_neg ne, if_neg ne.symm]
      refine ⟨?_,?_,?_,disj,later⟩
      all_goals
        rcases lt_or_gt_of_ne ne with h|h
        · rcases rel k l h with ⟨e,f,g⟩; linarith
        · rcases rel l k h with ⟨e,f,g⟩; linarith
    · intro g h t gh
      exact (order (fun g => x.location g t)).mp (loc t).2 gh
    · intro g t
      rcases (worker t).1 g with ⟨_,a,b⟩
      rcases (truck t).2 g with ⟨c,e,f,u,v,w⟩
      exact ⟨a,b,e,f,c,u,v,by rw [mul_comm] at w; exact w⟩
    · intro g s t
      rcases ((worker t).1 g).1 s with ⟨a,b⟩
      rcases operate g s t with ⟨_,_,u,v⟩
      exact ⟨a,b,u,by rw [mul_comm d.bigM] at v; exact v⟩
    · intro k s
      exact ⟨((car s).1 k).1,((car s).1 k).2.1⟩
    · intro k s t
      rcases ship k s t with ⟨_,_,u,v⟩
      exact ⟨((car s).1 k).2.2 t,u,by rw [mul_comm d.bigM] at v; exact v⟩
  · rintro ⟨⟨info,rel⟩,res,car⟩
    change resources d x at res
    change cargo d x at car
    rcases res with ⟨asc,crew,op,avail,truck⟩
    rcases car with ⟨req,back,work⟩
    dsimp only [clean] at info rel
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,busy d x,?_,?_,?_,?_⟩
    · intro k
      rcases info k with ⟨_,a,b,_⟩
      refine ⟨sumOne _,Nat.cast_nonneg _,atOne _ (fun s => (s.val.succ : ℝ)),?_,?_⟩
      · rw [le_sub_iff_add_le]
        exact_mod_cast a
      · simpa using b
    · intro k
      rcases info k with ⟨l,a,_⟩
      refine ⟨?_,fun i => dockTransitions _ _ _ l⟩
      rw [block _ _ (Nat.le_add_right _ _) (by omega),Nat.add_sub_cancel_left]
    · intro k l ne
      have h := (rel k l ne).2.2.2.1
      rw [if_neg ne] at h
      exact h
    · intro k
      have ab := (info k).2.2.2.1
      exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,sumOne _,atOne _ (fun t => (t.val.succ : ℝ)),
        sumOne _,atOne _ (fun t => ((t.val+2:Nat):ℝ)),timeBlock _ _ ab,fun i => timeTransitions _ _ i ab⟩
    · intro k l hl
      have ne : k ≠ l := (show k < l from hl).ne
      have h := rel k l ne
      simp only [if_neg ne,if_neg ne.symm] at h
      exact ⟨by linarith [h.1],h.2.2.1,h.2.1⟩
    · intro k l ne
      have h := (rel k l ne).2.2.2.2
      rw [if_neg ne] at h
      exact (disjointTime _ _ _ _ _ (info k).2.2.2.1 (info l).2.2.2.1).mpr h
    · intro t
      exact ⟨fun _ => sumOne _,(order (fun g => x.location g t)).mpr (fun g h gh => asc g h t gh)⟩
    · intro t
      exact ⟨fun g => ⟨fun s => ⟨(op g s t).1,(op g s t).2.1⟩,(crew g t).1,(crew g t).2.1⟩,
        fun i => avail i t⟩
    · intro t
      refine ⟨truck t,?_⟩
      intro g
      rcases crew g t with ⟨_,_,a,b,c,e,f,u⟩
      exact ⟨c,a,b,e,f,by rw [mul_comm]; exact u⟩
    · intro g s t
      have nn := productNN _ (x.operating g s t) (crew g t).2.2.2.2.2.1
      rcases (op g s t).2.2 with ⟨a,b⟩
      exact ⟨nn.1,nn.2,a,by rw [mul_comm d.bigM]; exact b⟩
    · intro k s t
      have n : 0 ≤ siteWork x s t :=
        Finset.sum_nonneg (fun g _ => (productNN _ (x.operating g s t) (crew g t).2.2.2.2.2.1).1)
      have nn := productNN _ (present d x k s t) n
      rcases (back k s t).2 with ⟨a,b⟩
      exact ⟨nn.1,nn.2,a,by rw [mul_comm d.bigM]; exact b⟩
    · intro s
      exact ⟨fun k => ⟨(req k s).1,(req k s).2,fun t => (back k s t).1⟩,work s⟩

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun _ x => clean x}
theorem price (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d (clean x) := by
  dsimp only [submitted,model,clean]; simp [Period,Ship]
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    have e := clear x d hx.1
    refine ⟨x,(align d x).mpr (by rwa [e]),e,?_⟩
    have h := price d x; rw [e] at h; exact h
  · intro d ok x hx
    exact ⟨clean x,(align d x).mp hx,rfl,(price d x).symm⟩

abbrev sample : Parameter := ⟨1,2,1,0,0⟩
def sampleD : Input sample := ⟨fun _ => 1,fun _ => 0,fun _ _ => 0,fun _ _ => false,
  fun _ _ => false,fun _ => 1,1,fun _ => 1,1,1⟩
def sampleX : Plan sample := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => true,
  fun _ _ => true,fun _ _ => 0,fun _ _ _ => false,fun _ _ _ => false,fun _ _ => 0,fun _ _ => 0⟩
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model sample) (b := submitted sample) sampleD sampleX trivial ?_ ?_ (h sample)
  · apply (align _ _).mpr
    dsimp only [model,berthOk,resources,cargo]
    norm_num [sample,sampleD,sampleX,clean,required,backlog,handled,siteWork,operation,bit,present,
      Ship,Period,Worker,Pos,Crane,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    simp [show ∀ i, sampleD.workload 0 i = 0 from fun _ => rfl]
  · rintro ⟨y,hy,hp,_⟩
    change y = sampleX at hp
    subst y
    have bad := (hy.1.1 0).2.2.2.2.1
    contradiction
end
end PortSlots
#print axioms PortSlots.clear
#print axioms PortSlots.block
#print axioms PortSlots.timeBlock
#print axioms PortSlots.dockTransitions
#print axioms PortSlots.timeTransitions
#print axioms PortSlots.disjointSpace
#print axioms PortSlots.disjointTime
#print axioms PortSlots.uniqueLoc
#print axioms PortSlots.order
#print axioms PortSlots.busy
#print axioms PortSlots.remaining
#print axioms PortSlots.align
#print axioms PortSlots.price
#print axioms PortSlots.operational
#print axioms PortSlots.separation
