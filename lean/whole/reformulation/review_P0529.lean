namespace Loop
variable {p : GParam}
def inside (d : GInput p) (z : ℝ) := 0 ≤ z ∧ z < d.circumference
def wrap (l z : ℝ) := if z < 0 then z+l else if z ≥ l then z-l else z
/-- For z ≤ y, exactly the seven allowed translation squares can be used,
excluding the crossing of the left and right exterior copies. -/
def covered (l a b : ℝ) : Prop :=
  ∀ z y, a < z → z < y → y < b → -l ≤ z ∧ y < 2*l ∧ (0 ≤ z ∨ y < l)

theorem geometry (l a b : ℝ) (hl : 0 < l) (hab : a < b) :
    (-l ≤ a ∧ b ≤ 2*l ∧ (0 ≤ a ∨ b ≤ l)) ↔ covered l a b := by
  constructor
  · rintro ⟨lo,hi,alt⟩ z y za _ yb
    exact ⟨lo.trans za.le,lt_of_lt_of_le yb hi,
      alt.imp (fun e => e.trans za.le) (fun e => lt_of_lt_of_le yb e)⟩
  · intro h
    constructor
    · by_contra hn
      have e := lt_of_not_ge hn
      obtain ⟨z,az,zb⟩ := exists_between (lt_min hab e)
      obtain ⟨y,zy,yb⟩ := exists_between (lt_of_lt_of_le zb (min_le_left _ _))
      exact (not_lt_of_ge (h z y az zy yb).1) (lt_of_lt_of_le zb (min_le_right _ _))
    constructor
    · by_contra hn
      have e := lt_of_not_ge hn
      obtain ⟨y,ay,yb⟩ := exists_between (max_lt hab e)
      obtain ⟨z,az,zy⟩ := exists_between (lt_of_le_of_lt (le_max_left _ _) ay)
      exact (not_lt_of_ge (le_trans (le_max_right _ _) ay.le)) (h z y az zy yb).2.1
    · by_cases e : 0 ≤ a
      · exact Or.inl e
      right
      by_contra hn
      obtain ⟨z,az,zn⟩ := exists_between (lt_of_not_ge e)
      obtain ⟨y,yl,yb⟩ := exists_between (lt_of_not_ge hn)
      exact (h z y az (zn.trans (hl.trans yl)) yb).2.2.elim
        (not_le.mpr zn) (not_lt.mpr yl.le)

theorem periodic (d : GInput p) (ha : (gold p).accepts d) (u v : ℝ) :
    d.demand (wrap d.circumference u) (wrap d.circumference v) = d.demand u v := by
  have x (a b) : d.demand (wrap d.circumference a) b = d.demand a b := by
    unfold wrap
    split
    · exact (ha.2.2 _ _).2.1
    split
    · simpa using (ha.2.2 (a-d.circumference) b).2.1.symm
    · rfl
  rw [x]
  unfold wrap
  split
  · exact (ha.2.2 _ _).2.2
  split
  · simpa using (ha.2.2 u (v-d.circumference)).2.2.symm
  · rfl

def base (d : GInput p) (cw : Bool) (u : ℝ) :=
  if cw then d.integral (u-d.circumference/2) u (fun a =>
    d.integral u (a+d.circumference/2) (d.demand a))
  else d.integral u (u+d.circumference/2) (fun a =>
    d.integral (a-d.circumference/2) u (d.demand a))

def flow (d : GInput p) (x : GPlan p) (cw : Bool) (u : ℝ) :=
  let n := x.bay u
  let s := x.spacing u
  let j := d.integral (u-n*s/2) (u+n*s/2) (fun a => d.integral a (u+n*s/2) (d.demand a))
  let b := fun m : ℝ => ((m-1)*(n-1)^2)/(m*n^3*s)*j
  base d cw u + n*s*(b x.linesC + b x.linesA)/2

def peak (d : GInput p) (x : GPlan p) (cw : Bool) :=
  ∃ u, inside d u ∧ 0 < flow d x cw u ∧
    (∀ v, inside d v → flow d x cw v ≤ flow d x cw u) ∧
    (if cw then x.headC else x.headA) ≤ d.capacity / flow d x cw u

theorem reference (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    peak d x true ∧ peak d x false := ⟨h.2.2.2.1,h.2.2.2.2.1⟩

theorem backtracking (m n s j : ℝ) :
    ((m-1)*((n-1)*(n-1))*j)/(m*(n*n)*n*s) = (m-1)*(n-1)^2/(m*n^3*s)*j := by ring

theorem candidate (d : GInput p) (ha : (gold p).accepts d)
    (x : (submitted p).Raw d) (h : (submitted p).feasible d x) (cw : Bool) :
    peak d x.1 cw := by
  have e := periodic d ha
  unfold wrap at e
  obtain ⟨pos,⟨u,iu,eq⟩,bounds⟩ := h.2.2.2.1 cw
  have hi := (h.2.2.2.2.1 cw).2
  simp only [e,if_true,Bool.false_eq_true,if_false,backtracking] at eq bounds
  rw [eq] at pos bounds hi
  exact ⟨u,iu,pos,bounds,hi⟩
end Loop

/-- Peak capacity rows and the geometric domain. No conclusion about
all eight cost components or their integrability. -/
theorem effective (p : GParam) (d : GInput p) (ha : (gold p).accepts d) :
    (∀ x : GPlan p, (gold p).feasible d x → Loop.peak d x true ∧ Loop.peak d x false) ∧
    (∀ x : (submitted p).Raw d, (submitted p).feasible d x →
      let y := (submitted p).observe d x
      Loop.peak d y true ∧ Loop.peak d y false ∧
        ∀ u, Loop.inside d u → Loop.covered d.circumference
          (u-y.bay u*y.spacing u/2) (u+y.bay u*y.spacing u/2)) ∧
    (∀ u v, d.demand (Loop.wrap d.circumference u) (Loop.wrap d.circumference v) = d.demand u v) := by
  refine ⟨Loop.reference d,?_,Loop.periodic d ha⟩
  intro x h
  refine ⟨Loop.candidate d ha x h true,Loop.candidate d ha x h false,?_⟩
  intro u hu
  obtain ⟨a,b⟩ := h.2.1.2.1 u hu
  have l := mul_pos (lt_of_lt_of_le zero_lt_one b) a
  have pos : u-x.1.bay u*x.1.spacing u/2 < u+x.1.bay u*x.1.spacing u/2 := by linarith
  exact (Loop.geometry _ _ _ ha.1.1 pos).mp (h.2.2.1 u hu)
end
#print axioms effective
