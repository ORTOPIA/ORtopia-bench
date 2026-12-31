namespace SignedTourPrices
open TourLimit AgreedTourCount ModelJudge
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Parameter}

/-- Remove only the positivity test for an edge price. The scenario,
    scan, ceiling, capacity and complete-network contracts are unchanged. -/
def domain (d : Input p) : Prop :=
  0 < p.depots ∧ 0 < p.satellites ∧ 0 < p.customers ∧ 0 < d.secondCapacity ∧
  d.secondCapacity < d.firstCapacity ∧ 0 ≤ d.level ∧ d.level ≤ 1 ∧
  (∑ o, d.mass o) = 1 ∧ (∀ o, 0 < d.mass o) ∧
  ∃ q n, 0 < q ∧ scan d q ∧ consensus d q n

def signed (p : Parameter) : Model (Input p) (Plan p) ℝ :=
  { WholeReference.model p with accepts := domain }

def source (p : Parameter) : Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := allowed
  observe := fun _ a => a
  value := fun d a => ∑ t ∈ a, treeCost d t
  sense := .min

theorem conservative (d : Input p) : (WholeReference.model p).accepts d ↔
    (signed p).accepts d ∧ (∀ e, e.card = 2 → 0 < d.price e) := by
  constructor
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l⟩
    exact ⟨⟨a,b,c,e,f,g,h,i,j,l⟩,k⟩
  · rintro ⟨⟨a,b,c,e,f,g,h,i,j,l⟩,k⟩
    exact ⟨a,b,c,e,f,g,h,i,j,k,l⟩

theorem feasibleIff {d : Input p} (hd : domain d) (a : Plan p) :
    (signed p).feasible d a ↔ allowed d a := by
  obtain ⟨_,_,hc,_,_,_,_,_,_,q,n,hq,hs,hn⟩ := hd
  constructor
  · rintro ⟨ht,hcvr,m,k,hm,sm,cm,hl⟩
    refine ⟨ht,hcvr,m,hm,(scanIff d m).mp sm,?_⟩
    rw [ratioEq d m hc]
    exact (ceilIff cm.1 _).mp hl
  · rintro ⟨ht,hcvr,m,_,sm,hl⟩
    have he := unique d sm ((scanIff d q).mp hs)
    rw [he,ratioEq d q hc] at hl
    exact ⟨ht,hcvr,q,n,hq,hs,hn,(ceilIff hn.1 _).mpr hl⟩

theorem full (p : Parameter) : Equivalent (signed p) (source p) := by
  refine ⟨rfl,fun _ => Iff.rfl,?_⟩
  intro d a v
  constructor
  · rintro ⟨hd,x,hx,hp,hv⟩
    exact ⟨hd,x,(feasibleIff hd x).mp hx,hp,hv⟩
  · rintro ⟨hd,x,hx,hp,hv⟩
    exact ⟨hd,x,(feasibleIff hd x).mpr hx,hp,hv⟩

theorem sameOnPositive {d : Input p} (h : (WholeReference.model p).accepts d)
    (a : Plan p) (v : ℝ) :
    Attains (signed p) d a v ↔ Attains (WholeReference.model p) d a v := by
  constructor
  · rintro ⟨_,x,hx,hp,hv⟩
    exact ⟨h,x,hx,hp,hv⟩
  · rintro ⟨_,x,hx,hp,hv⟩
    exact ⟨((conservative d).mp h).1,x,hx,hp,hv⟩

theorem signedExample :
    Attains (signed one) negative {trip} (-2) ∧ ¬ (WholeReference.model one).accepts negative := by
  have good : domain negative := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by norm_num [negative],
      by norm_num [negative],by simp [negative,one],by intro o; norm_num [negative],
      1,1,by norm_num,(scanIff negative 1).mpr negMaximum,?_⟩
    norm_num [consensus,theta,quantity,mean,ceiling,negative,one]
  exact ⟨⟨good,({trip} : Plan one),(feasibleIff good _).mpr negPlan.1,rfl,negPlan.2⟩,priceDomain⟩
end
end SignedTourPrices
#print axioms SignedTourPrices.conservative
#print axioms SignedTourPrices.sameOnPositive
#print axioms SignedTourPrices.full
#print axioms SignedTourPrices.signedExample

namespace ArithmeticTourCount
open TourLimit AgreedTourCount ModelJudge
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Parameter}

/-- The arithmetic-mean case in lines 79–83 uses the total expected
    demand. No agreement of all single-customer roundings is assumed. -/
def domain (d : Input p) : Prop :=
  0 < p.depots ∧ 0 < p.satellites ∧ 0 < p.customers ∧ 0 < d.secondCapacity ∧
  d.secondCapacity < d.firstCapacity ∧ 0 ≤ d.level ∧ d.level ≤ 1 ∧
  (∑ o, d.mass o) = 1 ∧ (∀ o, 0 < d.mass o) ∧
  ∃ q, 0 < q ∧ scan d q

def aggregate (p : Parameter) : Model (Input p) (Plan p) ℝ :=
  { WholeReference.model p with
    accepts := domain
    feasible := fun d (a : Plan p) =>
      (∀ t ∈ a, valid d t) ∧ (∀ c, (∑ t ∈ a, visits t c)=1) ∧
      ∃ q n, 0 < q ∧ scan d q ∧
        ceiling (quantity d Finset.univ / ((theta d:ℝ)*q)) n ∧ n ≤ a.card }

def statement (p : Parameter) : Model (Input p) (Plan p) ℝ :=
  { SignedTourPrices.source p with accepts := domain }

theorem within (d : Input p) (h : (SignedTourPrices.signed p).accepts d) :
    domain d := by
  obtain ⟨a,b,c,e,f,g,z,i,j,q,_,hq,hs,_⟩ := h
  exact ⟨a,b,c,e,f,g,z,i,j,q,hq,hs⟩

theorem rounded (v : ℝ) (k : Nat) :
    (∃ n, ceiling v n ∧ n ≤ k) ↔ v ≤ (k:ℝ) := by
  constructor
  · rintro ⟨n,h,hl⟩
    exact (ceilIff h k).mp hl
  · induction k with
    | zero => exact fun hv => ⟨0,⟨hv,.inl rfl⟩,le_rfl⟩
    | succ k ih =>
      intro hv
      by_cases tiny : v ≤ (k:ℝ)
      · obtain ⟨n,h,hl⟩ := ih tiny
        exact ⟨n,h,hl.trans (Nat.le_succ k)⟩
      · refine ⟨k+1,⟨hv,.inr ?_⟩,le_rfl⟩
        rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        exact lt_of_not_ge tiny

theorem feasible {d : Input p} (h : domain d) (a : Plan p) :
    (aggregate p).feasible d a ↔ allowed d a := by
  have hc := h.2.2.1
  constructor
  · rintro ⟨ht,cv,q,n,hq,scanQ,ce,hl⟩
    refine ⟨ht,cv,q,hq,(scanIff d q).mp scanQ,?_⟩
    rw [ratioEq d q hc]
    exact (ceilIff ce a.card).mp hl
  · rintro ⟨ht,cv,q,hq,maxQ,hb⟩
    rw [ratioEq d q hc] at hb
    obtain ⟨n,ce,hl⟩ := (rounded _ _).mpr hb
    exact ⟨ht,cv,q,n,hq,(scanIff d q).mpr maxQ,ce,hl⟩

theorem full (p : Parameter) : Equivalent (aggregate p) (statement p) := by
  refine ⟨rfl,fun _ => Iff.rfl,?_⟩
  intro d a v
  constructor
  · rintro ⟨hd,x,hx,hp,hv⟩
    exact ⟨hd,x,(feasible hd x).mp hx,hp,hv⟩
  · rintro ⟨hd,x,hx,hp,hv⟩
    exact ⟨hd,x,(feasible hd x).mpr hx,hp,hv⟩

theorem preserved {d : Input p} (h : (SignedTourPrices.signed p).accepts d)
    (a : Plan p) (v : ℝ) :
    Attains (aggregate p) d a v ↔ Attains (SignedTourPrices.signed p) d a v := by
  constructor
  · rintro ⟨hd,x,hx,hp,hv⟩
    exact ⟨h,x,(SignedTourPrices.feasibleIff h x).mpr ((feasible hd x).mp hx),hp,hv⟩
  · rintro ⟨_,x,hx,hp,hv⟩
    exact ⟨within d h,x,(feasible (within d h) x).mpr ((SignedTourPrices.feasibleIff h x).mp hx),hp,hv⟩
end
end ArithmeticTourCount
#print axioms ArithmeticTourCount.rounded
#print axioms ArithmeticTourCount.preserved
#print axioms ArithmeticTourCount.full
