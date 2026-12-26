"""Additional graph proofs for registered formula submissions.

Each branch constructs the ordinary PlanGraph certificate on the aligned
predicates. A changed row must typecheck against the same proof or fall
through to the pre-existing searches.
"""
from textwrap import dedent, indent

# These scripts run after rewriting with the checked coordinate covers.
# All conditions on input values come from cover_input, never from the user.
_ROWS = {
    # P0039. The zero-speed/zero-coverage branch omits the inverse-density
    # calculation. The positive branch uses the positive square root.
    "P0039": ("""
have hp : 0 < (p : ℝ) := hd.1
have scale : 0 < d.demandScale := hd.2.1
constructor
· intro h
  refine ⟨h,?_,rfl,rfl,?_,?_⟩
  · intro i
    have pos : 0 < (i.val : ℝ) + 1 := by positivity
    exact ⟨Real.sqrt_pos.mpr pos,Real.mul_self_sqrt pos.le⟩
  · exact ⟨Real.sqrt_nonneg _,Real.mul_self_sqrt
      (div_nonneg (mul_nonneg h.2.2.1 h.2.1) hp.le),rfl⟩
  · intro i
    by_cases b : x.centers > 0 ∧ x.speed > 0 ∧ x.arc > 0
    · left
      refine ⟨b,?_⟩
      simp only [if_pos b]
      have u := mul_pos hp b.2.1
      have ratio := div_pos (mul_pos (show 0 < (i.val:ℝ)+1 by positivity) b.2.2) u
      have sqPos := Real.sqrt_pos.mpr ratio
      refine ⟨?_,div_pos scale sqPos,?_⟩
      · rw [mul_assoc, div_mul_cancel₀ _ u.ne']
      · rw [div_mul_div_comm, Real.mul_self_sqrt ratio.le, div_mul_cancel₀ _ ratio.ne']
    · right
      exact ⟨b,if_neg b,if_neg b⟩
· exact fun h => h.1
""", """
have hp : 0 < (p : ℝ) := hd.1
have nn : 0 ≤ x.speed := hx.2.1
have arc : 0 ≤ x.arc := hx.2.2.1
let r := Real.sqrt (x.arc*x.speed / (p:ℝ))
have rr : r^2 = x.arc*x.speed / (p:ℝ) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg arc nn) hp.le)
have collapse : Real.sqrt (x.speed^5*x.arc^3/(p:ℝ)^3) = x.speed * r * r * r := by
  have sqv : (x.speed*r*r*r)^2 = x.speed^5*x.arc^3/(p:ℝ)^3 := by
    calc
      _ = x.speed^2*(r^2)^3 := by ring
      _ = _ := by rw [rr,div_pow]; ring
  rw [← sqv, Real.sqrt_sq]
  exact mul_nonneg (mul_nonneg (mul_nonneg nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
simp only [actual_objective, gold9, sub6, collapse, sq, r]
"""),
    # P0111. The extra row normalizes decline and all displayed choices by
    # exactly the same strictly positive sum, even for an empty menu.
    "P0111": ("""
have ha := (show (gradingModel p).accepts d from hd)
rw [cover_input p d] at ha
have hD : gold4 p d := ha.2.2.2.2.1
have hA : gold5 p d := ha.2.2.2.2.2
have norm : sub3 p d x := by
  intro i
  rw [← Finset.sum_div, ← add_div]
  refine div_self (ne_of_gt (add_pos_of_pos_of_nonneg (hD i) ?_))
  apply nativeSumNonnegative
  intro j
  exact mul_nonneg (hA i j) (by split <;> norm_num)
simp only [norm, actual_constraint, sub0, sub1, sub2, gold6, gold7,
  graphIndicator01, graphForallTrue, menuCountCast, and_true, true_and]
""", """
simp only [EXPANDED, graphSelectCost]
"""),
    # P0062. The first-slot and adjacent-slot selector equalities are
    # redundant consequences of the endpoint indices, even when T = 0.
    "P0062": ("""
have firstSlot : sub4 p d x := by
  intro t h
  have zero : t.val = 0 := by
    by_contra nz
    apply h
    exact ⟨⟨0, Nat.zero_lt_of_lt t.isLt⟩, Nat.cast_lt.mpr (Nat.pos_of_ne_zero nz)⟩
  simp only [zero, Nat.cast_zero]
have adjacent : sub5 p d x := by
  intro s t he
  simp only [he]
simp only [actual_constraint, firstSlot, adjacent, true_and, and_true]
simp only [EXPANDED, graphIndicator01, ge_iff_le, Finset.sum_sub_distrib,
  ← Finset.mul_sum, ← add_sub_assoc]
constructor
· rintro ⟨⟨ch,cu⟩,⟨gen,gu⟩,mode,flow,bound,hi,lo,⟨cn,gn⟩,finish⟩
  exact ⟨mode,⟨cn,ch,cu⟩,⟨gn,gen,gu⟩,bound,flow,hi,lo,fun h => (finish h).symm⟩
· rintro ⟨mode,⟨cn,ch,cu⟩,⟨gn,gen,gu⟩,bound,flow,hi,lo,finish⟩
  exact ⟨⟨ch,cu⟩,⟨gen,gu⟩,mode,flow,bound,hi,lo,⟨cn,gn⟩,fun h => (finish h).symm⟩
""", """
simp only [EXPANDED, Finset.sum_sub_distrib]
"""),
    # P0063. A node selector picks a single hub's own assignment. Service
    # capacity and both conservation rows permute the service and hub axes.
    "P0063": ("""
simp only [EXPANDED, graphIndicator01, graphForallTrue, ite_mul,
  one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ne_eq]
constructor
· rintro ⟨one,link,cap,svc,outF,inF,lim,nonneg⟩
  refine ⟨nonneg,one,link,cap,svc,?_,?_,fun k l t h => lim t k l h⟩
  · intro i k
    rw [Finset.sum_comm]
    exact outF i k
  · intro i k
    rw [Finset.sum_comm]
    exact inF i k
· rintro ⟨nonneg,one,link,cap,svc,outF,inF,lim⟩
  refine ⟨one,link,cap,svc,?_,?_,fun t k l h => lim k l t h,nonneg⟩
  · intro i k
    rw [Finset.sum_comm]
    exact outF i k
  · intro i k
    rw [Finset.sum_comm]
    exact inF i k
""", """
have rotate {a b c : Nat} (f : Fin a → Fin b → Fin c → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  rw [Finset.sum_comm (f := fun k i => ∑ j, f i j k)]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
have reverse4 {a b c e : Nat} (f : Fin a → Fin b → Fin c → Fin e → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ l, ∑ j, ∑ k, ∑ i, f i j k l := by
  rw [Finset.sum_comm (f := fun l j => ∑ k, ∑ i, f i j k l), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [rotate (fun i k l => f i j k l)]
  exact Finset.sum_congr rfl (fun l _ => Finset.sum_comm)
simp only [EXPANDED, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
  mul_assoc, add_assoc]
refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
apply congrArg₂ (· + ·)
· symm; apply rotate
· symm; apply reverse4
"""),
    # P0429. Inactive edges are exactly the binary edges forced to zero.
    # The node condition splits on either incoming or outgoing incidence.
    "P0429": ("""
have edge (v : ℝ) (b : Bool) :
    ((v = 0 ∨ v = 1) ∧ (b = false → v = 0)) ↔
      ((v = 0 ∨ v = 1) ∧ v ≤ if b then 1 else 0) := by
  cases b <;> constructor <;> rintro ⟨rfl|rfl,h⟩ <;> norm_num at *
have test (b : Bool) : ((if b then (1:ℝ) else 0) = 1) ↔ b = true := by
  cases b <;> simp
have budget (e : sub0 p d x) : gold3 p d x ↔ sub2 p d x := by
  have cost (i) : (if d.candidate i then d.edgeCost i * x.buildEdge i else 0) =
      d.edgeCost i * x.buildEdge i := by
    cases h : d.candidate i
    · have off := ((edge _ _).mpr (e i)).2 h
      simp [off]
    · rfl
  simp only [gold3, edgeSpending, sub2, cost, iff_self]
simp only [EXPANDED, edge, test]
constructor
· rintro ⟨eb,nb,flow,link,node,piece,q,nn,domain,e,v⟩
  refine ⟨e,v,(budget e).mp eb,nb,domain,flow,link,?_,nn,piece,q⟩
  rintro i j k o ⟨hj,hk | hk⟩
  · exact (node i o j k hj).1 hk
  · exact (node i o j k hj).2 hk
· rintro ⟨e,v,eb,nb,domain,flow,link,node,nn,piece,q⟩
  exact ⟨(budget e).mpr eb,nb,flow,link,fun i o j k hj =>
    ⟨fun hk => node i j k o ⟨hj,.inl hk⟩,fun hk => node i j k o ⟨hj,.inr hk⟩⟩,
    piece,q,nn,domain,e,v⟩
""", "rfl"),

    # P0201. Incidence multiplication selects signed terminal quantities.
    # The absolute line mismatch and overload bounds each replace two rows.
    "P0201": ("""
have ab (r : ℝ) : 0 - min r (0-r) = |r| := by
  rw [zero_sub, zero_sub]
  rcases le_total 0 r with h | h
  · rw [min_eq_right (by linarith), neg_neg, abs_of_nonneg h]
  · rw [min_eq_left (by linarith), abs_of_nonpos h]
have limit (z v : ℝ) : |z| ≤ v ↔ 0 ≤ z + v ∧ z - v ≤ 0 := by
  rw [abs_le]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
have overload (z a b : ℝ) : |z| ≤ a+b ↔ z-b ≤ a ∧ 0-a ≤ z+b := by
  rw [abs_le]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
simp only [actual_constraint, sub0, sub1, sub2, sub3, sub4, sub5, sub6, sub7,
  gold0,gold1,gold2,gold3,gold4,gold5,gold6,gold7,gold8,gold9,gold10,gold11,gold12,
  sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
  Finset.mem_univ, if_true, graphIndicator01, true_and, ab, overload, limit, forall_and, add_assoc]
constructor
· rintro ⟨angle,balance,flow,valid,lo,hi,power,up,down,o1,o2,gen,shed⟩
  exact ⟨balance,⟨shed,angle⟩,valid,flow,⟨lo,hi⟩,⟨gen,power⟩,⟨up,down⟩,o1,o2⟩
· rintro ⟨balance,⟨shed,angle⟩,valid,flow,⟨lo,hi⟩,⟨gen,power⟩,⟨up,down⟩,o1,o2⟩
  exact ⟨angle,balance,flow,valid,lo,hi,power,up,down,o1,o2,gen,shed⟩
""", """
simp only [actual_objective, sub8, gold13, ite_mul, zero_mul, one_mul, Finset.mul_sum]
"""),
    # P0077. Expand the six-dimensional sensitivity row only; the path
    # sets and the OD/time axes retain their original dependent lengths.
    "P0077": ("""
have lengthSix (f : Fin 6 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  <;> rfl
have hv : sub9 p d x := by
  have nn : 0 ≤ ∑ j, x.sensitivity 0 j * x.sensitivity 0 j :=
    nativeSumNonnegative fun _ => mul_self_nonneg _
  exact ⟨Real.sqrt_nonneg _, Real.mul_self_sqrt nn⟩
have total : gold6 p d x ↔ sub8 p d x := by
  simp only [gold6, sub8, lengthSix, mul_comm]
constructor
· rintro ⟨a,b,c,q,e,s,u,l,tu,tl,t,one,nn,up⟩
  exact ⟨fun i j k => ⟨nn i j k,up i j k⟩,one,
    ⟨fun i j => ⟨u i j,l i j⟩,fun i => ⟨tu i,tl i⟩,t⟩,a,b,c,q,e,total.mp s,hv⟩
· rintro ⟨share,one,⟨od,time,t⟩,a,b,c,q,e,s,_⟩
  exact ⟨a,b,c,q,e,total.mpr s,fun i j => (od i j).1,fun i j => (od i j).2,
    fun i => (time i).1,fun i => (time i).2,t,one,
    fun i j k => (share i j k).1,fun i j k => (share i j k).2⟩
""", """
simp only [actual_objective, gold15, sub10, sq]
rw [add_comm _ d.referenceCost]
simp only [add_assoc]
"""),
    # P0310. Summing by region group is a partition, and an empty-demand
    # group cannot receive any nonnegative shipments.
    "P0310": ("""
change Plan p at x
have monotone {n : Nat} {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) :
    (∑ i, f i) ≤ ∑ i, g i := by
  have diff := nativeSumNonnegative (fun i => sub_nonneg.mpr (h i))
  rw [Finset.sum_sub_distrib] at diff
  exact sub_nonneg.mp diff
have split (f : Fin p.regions → ℝ) :
    (∑ g, ∑ i, if d.regionGroup i = g then f i else 0) = ∑ i, f i := by
  rw [Finset.sum_comm]
  simp
have volume (m : Fin p.centers) :
    (∑ k, ∑ i, d.volume k * x m i k) = ∑ i, ∑ k, d.volume k * x m i k :=
  Finset.sum_comm
simp only [EXPANDED, split, volume, ge_iff_le]
constructor
· rintro ⟨nn,dem,stock,cap⟩
  refine ⟨nn,dem,stock,cap,?_⟩
  intro g hz
  rw [Finset.sum_comm]
  apply le_antisymm
  · rw [← hz]
    apply monotone
    intro i
    by_cases hi : d.regionGroup i = g
    · simp only [hi, if_true]
      rw [Finset.sum_comm]
      exact monotone (dem i)
    · simp [hi,hz]
  · apply nativeSumNonnegative
    intro i
    apply nativeSumNonnegative
    intro m
    split
    · exact nativeSumNonnegative (nn m i)
    · exact le_rfl
· exact fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
""", """
have move (g : Fin p.groups) (f : Fin p.centers → Fin p.regions → ℝ) :
    (∑ m, ∑ i, if d.regionGroup i = g then f m i else 0) =
    ∑ i, if d.regionGroup i = g then ∑ m, f m i else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : d.regionGroup i = g <;> simp [hi]
simp only [EXPANDED, move, mul_div_assoc, gt_iff_lt]
"""),
    # P0414. Coordinates outside the service radius vanish because they
    # are nonnegative integers with upper bound zero. Clear the positive
    # vehicle capacity when rewriting the fleet lower bound.
    "P0414": ("""
change Plan p at x
have hc : 0 < d.vehicleCap := hd
have cutoff (c : Fin p.customer) :
    (if ∃ i, d.eligible i c = true then (0:ℝ) else d.demand c) =
    if ∀ i, d.eligible i c = false then d.demand c else 0 := by
  by_cases h : ∃ i, d.eligible i c = true
  · obtain ⟨i,hi⟩ := h
    rw [if_pos ⟨i,hi⟩, if_neg (fun hf => Bool.noConfusion (hi.symm.trans (hf i)))]
  · rw [if_neg h, if_pos (fun i => Bool.eq_false_iff.mpr (fun he => h ⟨i,he⟩))]
have align (hz : ∀ i c, d.eligible i c = false → x.allocation i c = 0) :
    (gold1 p d x ↔ sub1 p d x) ∧ (gold2 p d x ↔ sub2 p d x) := by
  have a (i c) : (if d.eligible i c then x.allocation i c else 0) = x.allocation i c := by
    cases h : d.eligible i c
    · simp [hz i c h]
    · rfl
  have b (i c) : (if d.eligible i c then d.demand c * x.allocation i c else 0) =
      d.demand c * x.allocation i c := by
    cases h : d.eligible i c
    · simp [hz i c h]
    · rfl
  simp only [gold1, gold2, serveOnce, facilityLimit, sub1, sub2, a, b, iff_self, and_self]
simp only [actual_constraint, gold3, allocationLink, sub0, gold6, minimumFleet,
  sub5, cutoff, ge_iff_le, div_le_iff hc, gold7, domains]
constructor
· rintro ⟨once,lim,link,r,f,minF,op,sel,assign,n,hz⟩
  refine ⟨?_,(align hz).1.mp once,(align hz).2.mp lim,r,fun i => (f i).symm,minF,op,sel,assign,n⟩
  intro i c
  cases h : d.eligible i c
  · simp [hz i c h]
  · exact link i c h
· rintro ⟨link,once,lim,r,f,minF,op,sel,assign,n⟩
  have hz (i c) (h : d.eligible i c = false) : x.allocation i c = 0 := by
    have up := link i c
    rw [if_neg (by simp [h])] at up
    obtain ⟨k,hk⟩ := assign i c
    exact le_antisymm up (hk.symm ▸ Nat.cast_nonneg k)
  exact ⟨(align hz).1.mpr once,(align hz).2.mpr lim,
    fun i c h => by simpa only [if_pos h] using link i c, r,fun i => (f i).symm,minF,op,sel,assign,n,hz⟩
""", "rfl"),
}

# A feasible observation must be attainable at the same value. These are
# concrete graph exclusions, not differences in row counts or variable names.
_POINTS = {
    # The official distance predicate allows diagonal entries, and the
    # reference tests them. The alternate exclusion requires i ≠ j.
    "P0347": """
let q : Parameter := ⟨1,1,fun _ => 1⟩
let a : Input q := ⟨fun _ => 0, fun _ => 1, fun _ => 1, 2, 2,
  fun _ _ => 2, 1, 1, 1, 1, 1, 1, 1⟩
let z : Plan q := ⟨fun _ => false, fun _ _ _ => true, fun _ _ => true, 1⟩
apply Finding.different
intro e
refine PlanGraph.candOnly (a := goldModel q) (b := userModel q) a z trivial ?_ ?_ (e q)
· change actual_constraint q a z
  norm_num [actual_constraint, SUBS, a, z, q, Fin.forall_fin_succ, Fin.sum_univ_succ]
· rintro ⟨y,hy,hp,_⟩
  change y = z at hp
  subst y
  rw [cover_constraint] at hy
  have diag := hy.2.2.2.2.2.2 (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)
  norm_num [q,a,z,WholeReference.bit] at diag
""",
    # A dedicated train visits a single intermediate station. Its sequence
    # numbers are positive on the full route, including both endpoints.
    "P0353": """
let q : Parameter := ⟨1,1,1,3⟩
let a : Input q := ⟨fun _ => 3,fun _ _ => true,fun i => (i.val : ℝ),fun _ i => i.val != 1,
  fun _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1,1,fun _ _ => 1,fun _ => 1,fun _ _ => true,
  0,fun _ => 0,0,fun _ => 0,fun _ => 0,0,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,
  fun _ _ => 0,fun _ => 0,0,fun _ _ => 0,fun _ => 1,2⟩
let z : Plan q := ⟨fun _ _ _ => 1,fun _ => 0,fun _ => 1,fun _ _ _ => 1,
  fun _ _ _ i => if i.val = 1 then 1 else 0,
  fun _ _ _ _i j => if _i.val+1 = j.val then 1 else 0,
  fun _ => 0,fun _ _ _ _ => 1⟩
apply Finding.different
intro e
refine PlanGraph.refOnly (a := goldModel q) (b := userModel q) a z ?_ ?_ ?_ (e q)
· change (WholeReference.model q).accepts a
  simp only [WholeReference.model, trainData, stationData, deadlineData, q, a,
    Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.isValue]
· change (WholeReference.model q).feasible a z
  simp only [UNFOLD, q, a, z, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.isValue]
· rintro ⟨y,hy,hp,_⟩
  change y = z at hp
  subst y
  change actual_constraint q a z at hy
  have bad : sub4 q a z := hy.2.2.2.2.1
  have origin := (bad 0 0 0 0).2.2
  norm_num [q,a,z] at origin
""",
}


def _branch(body):
    return "  | ortopia_try 2400000 =>\n" + indent(body.strip(), "    ") + "\n"


def diagonal():
    """A separate graph theorem on the customary completed distance matrix."""
    proof = """
apply Finding.equivalent
intro p
refine ⟨rfl,?_⟩
intro d hd diag
have same (x : Plan p) : (goldModel p).feasible d x ↔ (userModel p).feasible d x := by
  change (gradingModel p).feasible d x ↔ actual_constraint p d x
  rw [cover_constraint]
  have reduce (off : gold3 p d x) :
      (gold1 p d x ↔ sub4 p d x) ∧ (gold4 p d x ↔ sub5 p d x) := by
    have zone (i : Parcel p) :
        (∑ z, ∑ r, bit (x.deliver i z r)) = ∑ r, bit (x.deliver i (d.home i) r) := by
      apply Finset.sum_eq_single (d.home i)
      · intro z _ hz
        simp [fun r => off i z r hz, bit]
      · simp
    have projected (z : Zone p) (r : Robot p z) (i : Parcel p) :
        (if d.home i = z then bit (x.deliver i z r) else 0) = bit (x.deliver i z r) := by
      by_cases e : d.home i = z
      · rw [if_pos e]
      · simp [e,off i z r (Ne.symm e),bit]
    constructor
    · constructor
      · intro h i
        change bit (x.truck i) + (∑ z, ∑ r, bit (x.deliver i z r)) = 1
        rw [zone]
        exact h i _ rfl
      · intro h i z e
        subst z
        rw [← zone]
        exact h i
    · simp only [gold4, projected]
      rfl
  constructor
  · rintro ⟨fleet,one,oversize,off,cap,load,far⟩
    have capacity := (reduce off).2.mp cap
    refine ⟨fleet,?_,?_,?_,(reduce off).1.mp one,capacity,
      fun i j z r h => far z r i j h.2,load⟩
    · intro i
      refine ⟨graphIndicator01 _,?_⟩
      apply (graphBitLe _ _).mpr
      exact oversize i
    · intro z r
      refine ⟨graphIndicator01 _,?_⟩
      cases x.enabled z r <;> norm_num
    · intro i z r
      refine ⟨graphIndicator01 _,(graphBitLe _ _).mpr ?_,(graphBitLe _ _).mpr ?_⟩
      · intro hi
        by_contra n
        rw [off i z r (Ne.symm n)] at hi
        contradiction
      · intro hi
        by_contra he
        have up := capacity z r
        rw [if_neg he, mul_zero] at up
        have diff := nativeSumNonnegative (n := p.parcels) (f := fun j =>
          (if x.deliver j z r then (1:ℝ) else 0) - (if j = i then 1 else 0)) (by
            intro j
            by_cases h : j = i
            · subst j; simp [hi]
            · simp only [if_neg h, sub_zero]
              split <;> norm_num)
        rw [Finset.sum_sub_distrib] at diff
        have single : (∑ j, if j = i then (1:ℝ) else 0) = 1 := by simp
        rw [single] at diff
        linarith
  · rintro ⟨fleet,truck,_,links,one,capacity,far,load⟩
    have off : gold3 p d x := by
      intro i z r hz
      exact Bool.eq_false_iff.mpr (fun h => hz ((graphBitLe _ _).mp (links i z r).2.1 h).symm)
    refine ⟨fleet,(reduce off).1.mpr one,fun i => (graphBitLe _ _).mp (truck i).2,
      off,(reduce off).2.mpr capacity,load,?_⟩
    intro z r i j h
    exact far i j z r ⟨fun eq => by subst j; exact (not_lt_of_ge (diag i)) h,h⟩
have cost (x : Plan p) : (goldModel p).value d x = (userModel p).value d x := by
  change (gradingModel p).value d x = actual_objective p d x
  rw [cover_objective]
  simp only [gold7,WholeReference.cost,bit,actual_objective,sub8,add_assoc]
intro plan v
constructor
· rintro ⟨x,hx,obs,obj⟩
  exact ⟨x,(same x).mp hx,obs,(cost x).symm.trans obj⟩
· rintro ⟨x,hx,obs,obj⟩
  exact ⟨x,(same x).mpr hx,obs,(cost x).trans obj⟩
"""
    return f"""
def diagonalDistance : Finding (∀ p : Parameter,
    (goldModel p).sense = (userModel p).sense ∧
    ∀ d, (goldModel p).accepts d → (∀ i, d.distance i i ≤ d.distanceLimit) →
      ∀ plan v, PlanGraph.Reachable (goldModel p) d plan v ↔ PlanGraph.Reachable (userModel p) d plan v) := by
  classical
  first
{_branch(proof)}  | exact .unknown
#print axioms diagonalDistance
#reduce match diagonalDistance.status with | .equivalent => "diagonal-certified" | _ => "diagonal-open"
"""


def native(pid, profile, rows):
    if pid in _POINTS:
        body = _POINTS[pid].replace("UNFOLD", ", ".join(profile.unfold))
        body = body.replace("SUBS", ", ".join(
            f"sub{i}" for i, row in enumerate(rows) if row["kind"] == "constraint"))
        return _branch(body)
    if pid not in _ROWS:
        return ""
    body = """apply Finding.equivalent
intro p
apply samePlan
· rfl
"""
    for key, proof in zip(("constraint", "objective"), _ROWS[pid], strict=True):
        names = [f"actual_{key}", *[f"sub{i}" for i,r in enumerate(rows) if r["kind"] == key],
                 *[f"gold{i}" for i,r in enumerate(profile.rows.values()) if r[0] == key],
                 *profile.unfold, "true_and", "and_true", "and_self"]
        relation = "↔" if key == "constraint" else "="
        args = "d x hd" if key == "constraint" else "d x hd hx"
        body += f"· intro {args}\n  change _ {relation} actual_{key} p d x\n  rw [cover_{key} p d x]\n"
        body += indent(proof.strip().replace("EXPANDED",", ".join(names)), "  ") + "\n"
    return _branch(body)



# The pilot parameter is deliberately weaker than an arithmetic ring. A
# theorem conditional on ordinary numeric laws is useful separate evidence,
# never a replacement for the unconditional PlanGraph.Equivalent verdict.
_LAWS = {
    "bit": "(0 : p.num.R) ≠ 1",
    "timesOne": "∀ a : p.num.R, 1 * a = a",
    "timesZero": "∀ a : p.num.R, 0 * a = 0",
    "zeroRight": "∀ a : p.num.R, a * 0 = 0",
    "oneRight": "∀ a : p.num.R, a * 1 = a",
    "sumZero": "∀ n : Nat, Pilot.sum n (fun _ => (0 : p.num.R)) = 0",
    "sumNonnegative": "∀ (n : Nat) (f : Fin n → p.num.R), (∀ i, 0 ≤ f i) → Pilot.sum n f = 0 → ∀ i, f i = 0",
    "refl": "∀ a : p.num.R, a ≤ a",
    "zeroOne": "(0 : p.num.R) ≤ 1",
    "notOneZero": "¬ ((1 : p.num.R) ≤ 0)",
    "move": "∀ (n : Nat) (c : p.num.R) (f : Fin n → p.num.R), c * Pilot.sum n f = Pilot.sum n (fun i => c * f i)",
    "mulOrder": "∀ a b c : p.num.R, (a*b)*c = a*(b*c)",
    "comm": "∀ a b : p.num.R, a * b = b * a",
    "sumPlus": "∀ (n : Nat) (f g : Fin n → p.num.R), Pilot.sum n f + Pilot.sum n g = Pilot.sum n (fun i => f i + g i)",
    "split": "∀ (n : Nat) (f g : Fin n → p.num.R), Pilot.sum n (fun i => f i - g i) = Pilot.sum n f - Pilot.sum n g",
    "distribute": "∀ a b c : p.num.R, a * (b - c) = a*b - a*c",
    "regroup": "∀ a b c d e : p.num.R, (a-b + (c-d)) - e = 0-e+a-b-d+c",
    "swapSub": "∀ a b : p.num.R, 0-a+b = b-a",
    "unit": "∀ a : p.num.R, 0+a = a",
    "unitRight": "∀ a : p.num.R, a+0 = a",
    "minusOne": "(1 : p.num.R) - 1 = 0",
    "minusZero": "(1 : p.num.R) - 0 = 1",
}

_MASK = """
have mask (b : Bool) (v : p.num.R) :
    (if b then (1:p.num.R) else 0) * v = if b then v else 0 := by
  cases b <;> simp [timesOne,timesZero]
"""
_FLAG = """
have flag (b : Bool) : ((if b then (1:p.num.R) else 0) = 1) ↔ b = true := by
  cases b <;> simp [bit]
"""

_PILOTS = {
    "P0046": ("bit", _FLAG + """
apply samePlan
· rfl
· intro d x _
  simp only [DEFS, flag]
  constructor <;> intro h <;> ortopia_from h
· intros; rfl
"""),
    "P0432": ("bit", _FLAG + """
apply samePlan
· rfl
· intro d x _
  simp only [DEFS, flag]
  constructor <;> intro h <;> ortopia_from h
· intros; rfl
"""),
    "P0198": ("timesOne timesZero", _MASK + """
apply samePlan
· rfl
· intro d x _
  simp only [DEFS, mask]
  constructor <;> intro h <;> ortopia_from h
· intros; rfl
"""),
    "P0411": ("timesOne timesZero", _MASK + """
apply samePlan
· rfl
· intro d x _
  simp only [DEFS, mask, Contract.sum_mask_swap p]
  constructor <;> intro h <;> ortopia_from h
· intros; rfl
"""),
    "P0060": ("timesOne timesZero refl distribute sumPlus split regroup swapSub", """
have masked (b : Bool) (v w : p.num.R) :
    ((if b then (1:p.num.R) else 0)*v ≥ (if b then (1:p.num.R) else 0)*w) ↔
    (b = true → v ≥ w) := by
  cases b <;> simp [timesOne,timesZero,refl]
apply samePlan
· rfl
· intro d x _
  simp only [DEFS, masked, distribute, ← sumPlus, split, regroup]
  constructor <;> intro h <;> ortopia_from h
· intro d x _ _
  simp only [DEFS, swapSub]
"""),
    "P0099": ("bit timesZero timesOne unit unitRight minusOne minusZero sumPlus", _FLAG + """
have off (b : Bool) : ((if b then (1:p.num.R) else 0) = 0) ↔ b = false := by
  cases b <;> simp [Ne.symm bit]
apply samePlan
· rfl
· intro d x _
  simp only [DEFS, flag, off, p.subLeZero, p.zeroLeSub]
  constructor
  · rintro ⟨pos,neg,yes,no,card,strong,l,h,c⟩
    exact ⟨c,h,l,card,fun n hn k j => pos n k j hn,yes,
      fun n hn k => neg n k hn,no,fun n hn k => strong n k hn⟩
  · rintro ⟨c,h,l,card,pos,yes,neg,no,strong⟩
    exact ⟨fun n k j hn => pos n hn k j,fun n k hn => neg n hn k,yes,no,
      card,fun n k hn => strong n hn k,l,h,c⟩
· intro d x _ _
  simp only [DEFS, sumPlus]
  apply congrArg (Pilot.sum p.n)
  funext n
  cases hn : d.positive n <;> simp [timesOne,timesZero,unit,unitRight,minusZero,minusOne]
"""),

    # Canonicalize only unavailable paths; the observed plan masks exactly
    # those entries. The load and price formulas distribute over path sums.
    "P0007": ("timesOne timesZero zeroRight move comm mulOrder refl zeroOne notOneZero", _MASK + """
have common (d : Data p) (x : Decision p)
    (off : ∀ i r, d.allowed i r = false → x.take i r = 0) :
    ((goldModel p).feasible d x ↔ (userModel p).feasible d x) ∧
    (goldModel p).value d x = (userModel p).value d x := by
  have use (i r) : (if d.allowed i r then x.take i r else 0) = x.take i r := by
    cases h : d.allowed i r
    · simp [off i r h]
    · rfl
  have price (i r) (c : p.num.R) :
      (if d.allowed i r then d.demand i * c * x.take i r else 0) =
        d.demand i * (x.take i r * c) := by
    cases h : d.allowed i r
    · simp [off i r h,zeroRight,timesZero]
    · rw [if_pos rfl, mulOrder, comm c]
  have arc (i r a) :
      (if d.allowed i r then (if d.uses r a then x.take i r else 0) else 0) =
        (if d.uses r a then x.take i r else 0) := by
    cases h : d.allowed i r <;> cases g : d.uses r a <;> simp [*,off]
  have load (i r a) :
      (if d.allowed i r then (if d.uses r a then d.demand i * x.take i r else 0) else 0) =
        d.demand i * (if d.uses r a then x.take i r else 0) := by
    cases h : d.allowed i r <;> cases g : d.uses r a <;> simp [*,off,zeroRight]
  constructor
  · simp only [DEFS, mask, use, arc, load, move]
    constructor
    · rintro ⟨choose,cap,bin,link,dom⟩
      have b (i r) : binary (x.take i r) := by
        cases h : d.allowed i r
        · exact Or.inl (off i r h)
        · exact dom i r h
      refine ⟨b,?_,bin,choose,link,cap⟩
      intro i r
      cases h : d.allowed i r
      · simpa only [Bool.false_eq_true, if_false, off i r h] using refl 0
      · rcases b i r with u | u <;> simp [u,refl,zeroOne]
    · exact fun h => ⟨h.2.2.2.1,h.2.2.2.2.2,h.2.2.1,h.2.2.2.2.1,fun i r _ => h.1 i r⟩
  · simp only [DEFS, mask, price, move p.path]
apply PlanGraph.equivalentOfTransfers (a := goldModel p) (b := userModel p) rfl
· intro d hd x hx
  let z : Decision p := ⟨fun i r => if d.allowed i r then x.take i r else 0,x.opened⟩
  have g := common d z (fun i r h => by simp [z,h])
  refine ⟨z,g.1.mp ?_,?_,g.2.symm.trans ?_⟩
  · simp only [DEFS] at hx ⊢
    simpa (config := {contextual := true}) [z] using hx
  · simp (config := {contextual := true}) [goldModel,userModel,asModel,z]
  · simp (config := {contextual := true}) [DEFS,z]
· intro d hd x hx
  have h := hx
  simp only [DEFS] at h
  have off (i r) (ho : d.allowed i r = false) : x.take i r = 0 := by
    rcases h.1 i r with z|z
    · exact z
    · have le := h.2.1 i r
      simp only [ho,Bool.false_eq_true,if_false,z] at le
      exact (notOneZero le).elim
  have g := common d x off
  exact ⟨x,g.1.mpr hx,rfl,g.2⟩
"""),
    # Zero-extend weights at nonmembers. Nonnegative entries whose sum
    # is zero must all vanish, for any representative-set cardinality.
    "P0427": ("sumZero sumNonnegative timesZero refl", """
have common (d : Data p) (x : Decision p)
    (off : ∀ g i, d.member g i = false → ∀ r, x.weight g i r = 0) :
    (goldModel p).feasible d x ↔ (userModel p).feasible d x := by
  have masked (g i r) : (if d.member g i then x.weight g i r else 0) = x.weight g i r := by
    cases h : d.member g i
    · simp [off g i h]
    · rfl
  have loss (g i) (f : Fin p.representative → p.num.R) :
      (if d.member g i then Pilot.sum p.representative
        (fun r => x.weight g i r * f r) else 0) =
      Pilot.sum p.representative (fun r => x.weight g i r * f r) := by
    cases h : d.member g i
    · simp only [Bool.false_eq_true,if_false,off g i h,timesZero,sumZero]
    · rfl
  simp only [DEFS, masked, loss]
  constructor
  · rintro ⟨cost,norm,avg,c,ch,w⟩
    refine ⟨c,?_,?_,ch,avg,cost⟩
    · intro g i r
      cases h : d.member g i
      · rw [off g i h]; exact refl _
      · exact w g i r h
    · intro g i
      cases h : d.member g i
      · simp only [Bool.false_eq_true,if_false,off g i h,sumZero]
      · exact norm g i h
  · rintro ⟨c,w,norm,ch,avg,cost⟩
    exact ⟨cost, fun g i h => by simpa only [if_pos h] using norm g i,
      avg,c,ch,fun g i r _ => w g i r⟩
apply PlanGraph.equivalentOfTransfers (a := goldModel p) (b := userModel p) rfl
· intro d hd x hx
  let z : Decision p := ⟨x.center,fun g i r => if d.member g i then x.weight g i r else 0,x.chance,x.loss⟩
  refine ⟨z,(common d z (fun g i h r => by simp [z,h])).mp ?_,?_,rfl⟩
  · simp only [DEFS] at hx ⊢
    rcases hx with ⟨cost,norm,avg,c,ch,w⟩
    refine ⟨?_,?_,?_,c,ch,?_⟩
    · simpa (config := {contextual := true}) [z] using cost
    · intro g i h
      simpa [z,h] using norm g i h
    · simpa (config := {contextual := true}) [z] using avg
    · intro g i r h
      simpa [z,h] using w g i r h
  · simp (config := {contextual := true}) [goldModel,userModel,asModel,z]
· intro d hd x hx
  have h := hx
  simp only [DEFS] at h
  have off (g i) (ho : d.member g i = false) : ∀ r, x.weight g i r = 0 := by
    refine sumNonnegative _ _ (h.2.1 g i) ?_
    simpa only [ho,Bool.false_eq_true,if_false] using h.2.2.1 g i
  exact ⟨x,(common d x off).mpr hx,rfl,rfl⟩
"""),
}


def pilot(pid, unfold):
    if pid not in _PILOTS:
        return ""
    words, proof = _PILOTS[pid]
    names = words.split()
    clause = " →\n    ".join("(" + _LAWS[k] + ")" for k in names)
    body = "apply Finding.equivalent\nintro p " + words + "\n" + proof.strip()
    body = body.replace("DEFS", unfold + ", and_true, true_and, and_self")
    return f"""
def onUsualArithmetic : Finding (∀ p : Parameter,
    {clause} →
    PlanGraph.Equivalent (goldModel p) (userModel p)) := by
  first
{_branch(body)}  | exact .unknown
#print axioms onUsualArithmetic
#reduce match onUsualArithmetic.status with | .equivalent => "arithmetic-certified" | _ => "arithmetic-open"
"""


def law_names(pid):
    return _PILOTS[pid][0].split()


def feasible_domain(guards):
    """All arithmetic terms, including those in the objective, on feasible plans."""
    obligations = []
    for guard in guards:
        body = guard.operand + " ≠ 0" if guard.operation == "div" else "0 ≤ " + guard.operand
        for name, typ, index in reversed(guard.scope):
            body = f"∀ ({name} : {typ}), " + body if index else f"({typ}) → " + body
        obligations.append("(" + body + ")")
    return " ∧ ".join(obligations) or "True"


def guard_proof(pid, guard):
    """The same guard statement as the stock search, under reference inputs."""
    args = ["p", "d", "x", "hd"] + (["hx"] if guard.kind == "objective" else [])
    args.extend(name for name, _, _ in guard.scope)
    by_problem = {
        "P0077": "exact nativeSumNonnegative (fun _ => mul_self_nonneg _)",
        "P0111": """
rw [cover_input p d] at hd
have pos : gold4 p d := hd.2.2.2.2.1
have nn : gold5 p d := hd.2.2.2.2.2
refine ne_of_gt (add_pos_of_pos_of_nonneg (pos _) ?_)
apply nativeSumNonnegative
intro j
exact mul_nonneg (nn _ _) (by split <;> norm_num)
""",
        "P0414": "exact ne_of_gt (show 0 < d.vehicleCap from hd)",
    }
    if pid == "P0310" and guard.scope:
        i = guard.scope[0][0]
        by_problem[pid] = f"""
rw [cover_input p d] at hd
have bounds : gold2 p d := hd.2.2.1
have nonzero : gold6 p d := hd.2.2.2.2.2.2
first
| exact nonzero
| exact (sub_pos.mpr (bounds {i}).1).ne'
| exact (sub_pos.mpr (bounds {i}).2).ne'
| exact ne_of_gt {guard.scope[-1][0]}
"""
    if pid not in by_problem:
        return []
    return ["  | solve", "    | apply Finding.equivalent", "      intro " + " ".join(args),
            indent(by_problem[pid].strip(), "      ")]


def drone_feasible(profile, rows, guards):
    """A separate proof, leaving the all-raw-decisions contract unchanged."""
    body = native("P0039", profile, rows).split("apply Finding.equivalent", 1)[1]
    proof = """apply Finding.equivalent
constructor
· intro p d x hd hx
  have hp : 0 < (p:ℝ) := hd.1
  have a : 0 ≤ x.arc := hx.2.2.1
  have s : 0 ≤ x.speed := hx.2.1
  repeat' apply And.intro
  all_goals intros
  all_goals first
    | solve | positivity
    | have h : x.centers > 0 ∧ x.speed > 0 ∧ x.arc > 0 := by assumption
      have hs : 0 < x.speed := h.2.1
      have ha : 0 < x.arc := h.2.2
      first
      | solve | apply ne_of_gt; apply Real.sqrt_pos.mpr; positivity
      | positivity
· """ + indent(dedent(body).strip(), "  ").lstrip()
    return f"""
def whole : Finding ((∀ (p : Parameter) (d : Data) (x : Decision),
    (goldModel p).accepts d → (goldModel p).feasible d x → {feasible_domain(guards)}) ∧
    (∀ p, PlanGraph.Equivalent (goldModel p) (userModel p))) := by
  classical
  first
{_branch(proof)}  | exact .unknown
"""
