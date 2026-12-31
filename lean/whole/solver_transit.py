"""Recover initial state, group assignment and station guards for a shuttle.

The shared order of the stops determines the part of a route still to
be visited. Compare active trips and assigned groups, and distinguish
passengers already on board from those boarding at the current stop.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Algebra.Order.BigOperators.Group.Finset",
           "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(t in reference for t in ("def firstStop ", "def initial ", "def station ",
                    "def board ", "def exits ", "def feasible ", "x.assign", "d.onboard"))
            and all(t in compiled.get("feasible", "") for t in
                    (".active", ".assign", ".onboard", ".dwelling", ".travelling", ".idle", ".position", ".dwell")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
namespace RouteGuard
variable {p : GParam} (d : GInput p) (x : GPlan p)

private theorem num0 {n : ℕ} (i : Fin (n+1)) : i.val = 0 ↔ i = 0 :=
  ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
private theorem positive {n : ℕ} (i : Fin (n+1)) : i.val > 0 ↔ i ≠ 0 := by
  rw [Ne,← num0]; omega
private theorem valid (b : Bus p) (k : Trip p) (i : Stop p) :
    firstStop d b k ≤ i ↔ d.state b = .idle ∨ k ≠ 0 ∨ d.position b ≤ i := by
  by_cases e : k = 0 <;> cases h : d.state b <;> simp [firstStop,e,h]
private theorem fresh (b : Bus p) (k : Trip p) (i : Stop p) :
    (firstStop d b k ≤ i ∧ (k ≠ 0 ∨ d.state b ≠ .dwelling ∨ firstStop d b k < i)) ↔
    d.state b = .idle ∨ k ≠ 0 ∨ (d.state b = .dwelling ∧ i > d.position b) ∨
      (d.state b = .travelling ∧ i ≥ d.position b) := by
  by_cases e : k = 0 <;> cases h : d.state b <;> simp [firstStop,e,h,ge_iff_le]
  exact fun h => h.le
private theorem single (g : Group p) :
    (∑ b : Bus p, ∑ k : Trip p, if x.assign g = (b,k) then (1:ℝ) else 0) = 1 := by
  rw [← Fintype.sum_prod_type (f:=fun a => if x.assign g = a then (1:ℝ) else 0)]
  simp

private theorem active (b : Bus p) (k : Trip p) :
    (∑ g, if x.assign g = (b,k) then (1:ℝ) else 0) ≥ (if x.active b k then 1 else 0) ↔
      (x.active b k = true → ∃ g, x.assign g = (b,k)) := by
  cases e : x.active b k
  · simp only [Bool.false_eq_true,ite_false,ge_iff_le]
    exact iff_of_true (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (by simp)
  · simp only [ite_true,ge_iff_le,forall_const]
    constructor
    · intro h
      by_contra no
      have notEq : ∀ g, x.assign g ≠ (b,k) := fun g e => no ⟨g,e⟩
      norm_num [notEq] at h
    · rintro ⟨g,e⟩
      have h := Finset.single_le_sum (s:=Finset.univ)
        (f:=fun i => if x.assign i = (b,k) then (1:ℝ) else 0)
        (fun i _ => by dsimp only; split <;> norm_num) (Finset.mem_univ g)
      simpa only [e,ite_true] using h

private theorem allBoard (b : Bus p) (k : Trip p) (i : Stop p) :
    board d x b k i false = ∑ g, if d.origin g = i ∧ x.assign g = (b,k) then d.size g else 0 := by
  simp [board,and_comm]
private theorem newBoard (b : Bus p) (k : Trip p) (i : Stop p) :
    board d x b k i true = ∑ g, if d.onboard g = none ∧ d.origin g = i ∧ x.assign g = (b,k)
      then d.size g else 0 := by
  simp [board,and_comm,and_left_comm,and_assoc]
private theorem out (b : Bus p) (k : Trip p) (i : Stop p) :
    exits d x b k i = ∑ g, if d.destination g = i ∧ x.assign g = (b,k) then d.size g else 0 := by
  simp [exits,and_comm]
private theorem stationBand (b : Bus p) (k : Trip p) (i : Stop p)
    (P : Prop) :
    (firstStop d b k ≤ i → (k ≠ 0 ∨ d.state b ≠ .dwelling ∨ firstStop d b k < i) → P) ↔
    ((d.state b = .idle ∨ k ≠ 0 ∨ (d.state b = .dwelling ∧ i > d.position b) ∨
      (d.state b = .travelling ∧ i ≥ d.position b)) → P) := by
  rw [← fresh]; exact and_imp.symm
private theorem swapFrom (g : Group p) (i : Stop p) :
    (if d.origin g = i then (1:ℝ) else 0) = if i = d.origin g then 1 else 0 := by simp only [eq_comm (a:=d.origin g)]
private theorem swapTo (g : Group p) (i : Stop p) :
    (if d.destination g = i then (1:ℝ) else 0) = if i = d.destination g then 1 else 0 := by
  simp only [eq_comm (a:=d.destination g)]
end RouteGuard
open RouteGuard
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 3200000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x)
        (cost : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) =>
        ?_) ?rows ?cost
    case cost =>
      intro d x
      rfl
    case rows =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted,feasible,station]
      simp only [stationBand]
      simp only [valid,allBoard,newBoard,out,swapFrom,swapTo,bit]
      simp only [num0,positive,active,ge_iff_le,gt_iff_lt]
      constructor
      · rintro ⟨nn,group,init,st,load,inc,move,nxt,last⟩
        refine ⟨?_,fun g => ⟨(group g).1,(group g).2.1⟩,nn,single x,?_,?_,
          fun b k l e => (nxt b k l e.symm).1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro b k i
          obtain ⟨a,b,c,f,_⟩ := st b k i
          exact ⟨a,b,c,f⟩
        · intro g b k
          obtain ⟨_,_,onboard,h⟩ := group g
          by_cases e : x.assign g = (b,k)
          · rw [e] at onboard
            simp only [e,onboard,ite_true,le_refl,true_and]
            rintro ⟨en,a,l,r⟩
            rw [en] at h
            have f := h.2.2
            rw [e] at f
            exact False.elim ((not_lt_of_ge (f l a)) r)
          · simp only [e,ite_false]
            split <;> norm_num
        · intro g h
          have m := (group g).2.2.2
          cases e : d.onboard g with
          | none => exact False.elim (h e)
          | some bk => rw [e] at m; exact congrArg some m.1.symm
        · intro b k
          refine ⟨fun h => ?_,fun h => (last b k h).1⟩
          have k0 : k = 0 := by by_contra a; exact h (.inr a)
          subst k
          have hi := init b
          cases e : d.state b <;> simp [initial,e] at hi h
          all_goals simp [hi.1]
        · intro g
          have m := (group g).2.2.2
          cases e : d.onboard g with
          | none => rw [e] at m; simp only [ite_true]; exact ⟨m.1,m.2.1⟩
          | some bk => rw [e] at m; simp [m.2]
        · rintro b _ _ ⟨e,rfl,rfl⟩
          have h := init b
          simpa [initial,e,max_le_iff] using h
        · rintro b _ ⟨rfl,e⟩
          have h := init b
          simp only [initial,e] at h
          exact h.2
        · rintro b _ ⟨rfl,e⟩
          have h := init b
          simp only [initial,e,allBoard,out] at h
          exact h.2
        · rintro b k _ ⟨rfl,g⟩; exact (last b k g).2
        · rintro b k l _ ⟨h,rfl⟩; exact (nxt b k l h.symm).2
        · exact fun b k i => (st b k i).2.2.2.2.2.1
        · exact fun b k i j h => move b k i j h.1.symm h.2
        · intro b k i
          refine ⟨?_,?_,fun h => ⟨(st b k i).2.2.1,(st b k i).2.2.2.2.1 h⟩⟩
          · rintro rfl; exact (load b k).1
          · intro e
            have l : i = Fin.last p.extraStops := Fin.ext e
            subst i; exact (load b k).2
        · exact fun b k j i h => inc b k i j h.1.symm h.2
        · exact fun b k i => (st b k i).2.2.2.2.2.2
      · rintro ⟨base,nonneg,nn,_,group,pin,prefixOn,order,req,idle,trav,dwell,beginTrip,
          after,regular,move,load,inc,limit⟩
        refine ⟨nn,?_,?_,?_,fun b k => ⟨(load b k 0).1 rfl,(load b k (Fin.last _)).2.1 rfl⟩,
          fun b k i j e l => inc b k j i ⟨e.symm,l⟩,fun b k i j e l => move b k i j ⟨e.symm,l⟩,
          fun b k l e => ⟨prefixOn b k l e.symm,after b k l 0 ⟨e.symm,rfl⟩⟩,
          fun b k h => ⟨(order b k).2 h,beginTrip b k 0 ⟨rfl,h⟩⟩⟩
        · intro g
          have h := group g (x.assign g).1 (x.assign g).2
          simp only [Prod.mk.eta,ite_true] at h
          refine ⟨(nonneg g).1,(nonneg g).2,?_,?_⟩
          · cases e : x.active (x.assign g).1 (x.assign g).2 <;> norm_num [e] at h ⊢
          · have r := req g
            cases e : d.onboard g with
            | none =>
              simp only [e,ite_true] at r
              refine ⟨r.1,r.2,?_⟩
              intro k s
              exact le_of_not_gt (fun l => one_ne_zero (h.2 ⟨e,s,k,l⟩))
            | some bk =>
              have y := pin g (by simp [e])
              rw [e] at y
              simp [e] at r
              exact ⟨(Option.some.inj y).symm,r⟩
        · intro b
          have act : d.state b ≠ .idle → x.active b 0 = true := by
            intro h
            have r := (order b 0).1 (by simp [h])
            cases e : x.active b 0 <;> norm_num [e] at r ⊢
          unfold initial
          cases e : d.state b with
          | idle => exact max_le (idle b 0 0 ⟨e,rfl,rfl⟩).1 (idle b 0 0 ⟨e,rfl,rfl⟩).2
          | travelling => exact ⟨act (by simp [e]),trav b 0 ⟨rfl,e⟩⟩
          | dwelling =>
            simp only [allBoard,out]
            exact ⟨act (by simp [e]),dwell b 0 ⟨rfl,e⟩⟩
        · intro b k i
          obtain ⟨a,c,f,g⟩ := base b k i
          exact ⟨a,c,f,g,fun h => ((load b k i).2.2 h).2,regular b k i,limit b k i⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(rows d x).mp h,rfl,(cost d x).symm⟩
    · exact fun d _ x h => ⟨x,(rows d x).mpr h,rfl,cost d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status

end
"""
