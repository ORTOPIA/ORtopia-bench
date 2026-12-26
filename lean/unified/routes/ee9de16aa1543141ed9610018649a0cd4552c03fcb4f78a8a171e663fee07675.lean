import Proof
-- status: counter
-- scope: 原转写使用所有故障的并集，两个机组各有独立故障场景时允许在零响应系数下无代价增发。仅反驳冻结转写，不能判原稿无效。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open GridAC Finset Classical
attribute [local instance] Classical.propDecidable
abbrev par : Parameter := ⟨1,2,0,2,1,0,fun _=>1⟩
def genX (g : G par) : Generator par := ⟨0,if g=0 then "a" else "b",true,0,2,0,0,0⟩
def datum : Input par := ⟨1,0,fun _=>1,fun _=>1,fun _=>1,fun _ _=>1,fun _ _=>1,Fin.elim0,
    genX,Sum.inr,fun _=>⟨0,true,2,0⟩,Fin.elim0,fun _=>false,fun _ _=>0,fun _ _=>0,fun _ _=>1,fun _ _=>0⟩
def loadX (s : C par) (g : G par) : ℝ := if s=none then 1 else if s=some g then 0 else 2
def runX : Run par := ⟨fun s=>⟨fun _=>1,fun _=>0,fun _=>0, loadX s,fun _=>0,fun _ _ _ _=>0, Fin.elim0⟩,
    fun _=>0,fun _ _=>1⟩
theorem accepted : (gold par).accepts datum := by
  refine ⟨by decide,by norm_num [datum], fun _ _ _ => Subsingleton.elim _ _,?_,
     fun e => Fin.elim0 e,fun e => Fin.elim0 e,?_,fun k=>rfl,?_⟩
  · norm_num [datum]
  · change ∀ i j : Fin 2, (if i=0 then "a" else "b")=(if j=0 then "a" else "b") →
      (0:Fin 1)=0 → i=j
    decide
  · norm_num [datum,genX,par]
theorem down (k : K par) (g : G par) : ¬alive true datum k g := by
  intro h
  exact h.2 ⟨g,rfl,rfl⟩
theorem sumG (f : G par → ℝ) : ∑ g, f g = f 0 + f 1 := Fin.sum_univ_two _
theorem sumE (f : E par → ℝ) : ∑ e, f e = 0 := Fin.sum_univ_zero _
theorem cOK (s : C par) (i : I par) (r : Bool) (f : E par → Bool → Bool → ℝ) :
  conservation datum s (runX.state s) f i r := by
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  have casesS : s=none ∨ s=some 0 ∨ s=some 1 := by
    revert s
    change ∀ s : Option (Fin 2), s=none ∨ s=some 0 ∨ s=some 1
    decide
  rcases casesS with rfl|rfl|rfl <;> cases r <;>
    norm_num [conservation,fixedSum,datum,genX,activeG,runX,loadX,sumG,sumE,Fin.sum_univ_two]
theorem yes : (submitted par).feasible datum (encode datum runX) := by
  rw [verbatim,decoded]
  refine ⟨?_,?_,fun _ e => Fin.elim0 e,?_,?_,?_,rfl,fun _ e => Fin.elim0 e,fun _ e => Fin.elim0 e,
    fun s i=>cOK s i _ _,fun s i=>cOK s i _ _,fun _ e => Fin.elim0 e,
    fun k g h => False.elim (down k g h.1),fun k g h => False.elim (down k g h.1),fun k g h => False.elim (down k g h)⟩
  · norm_num [encode,observe,datum,genX,runX,loadX,par]
  · norm_num [segment,runX,datum]
  · norm_num [runX,datum,bound]
  · intro s g _
    dsimp only [runX,datum,genX,loadX]
    split_ifs <;> norm_num
  · intro s g h
    by_cases b : s=some g
    · simp [runX,loadX,b]
    · exact False.elim (h ⟨rfl,by rintro ⟨k,rfl,e⟩;exact b (congrArg some (Sum.inr.inj e))⟩)
theorem freeX : (submitted par).value datum (encode datum runX)=0 := by
  rw [paid,decoded]
  simp [score,surcharge,runX,datum,par,E]
theorem sumZero {X : Type} [Fintype X] {f : X → ℝ} (n : ∀ x,0 ≤ f x) (z : ∑ x,f x = 0) (x : X) : f x=0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => n i)).mp z x (mem_univ x)
theorem noSlack (v : Run par) (segments : ∀ s i r t j, segment datum j ((v.state s).busSlack i r t j))
    (eq : score datum v = 0) (s : C par) (i : I par) (r t : Bool) (j : Fin 3) :
    (v.state s).busSlack i r t j = 0 := by
  let B := fun s i r t j => (v.state s).busSlack i r t j
  have nn (s i r t j) : 0 ≤ B s i r t j := (segments s i r t j).1.1
  have bn (s j i r) : 0 ≤ ∑ t,B s i r t j := sum_nonneg (fun t _ => nn _ _ _ _ _)
  have cn (s j i) : 0 ≤ ∑ r,∑ t,B s i r t j := sum_nonneg (fun r _ => bn _ _ _ _)
  have dn (s j) : 0 ≤ ∑ i,∑ r,∑ t,B s i r t j := sum_nonneg (fun i _ => cn _ _ _)
  have tn (j) : 0 < datum.base * tariff j := by
    unfold tariff; split_ifs <;> norm_num [datum]
  have en (s j) : 0 ≤ datum.base * tariff j * (∑ i,∑ r,∑ t,B s i r t j) :=
    mul_nonneg (tn _).le (dn _ _)
  have sn (s) : 0 ≤ surcharge datum v s := by
    simp only [surcharge,sumE,add_zero];exact sum_nonneg fun j _ => en _ _
  have n (s) : 0 ≤ (if post s then surcharge datum v s / par.contingencies else surcharge datum v s) := by
    split_ifs
    · exact div_nonneg (sn _) (Nat.cast_nonneg _)
    · exact sn _
  have c (g h) : datum.sampleCost g h = 0 := rfl
  simp only [score,c,mul_zero,sum_const_zero,ite_self,zero_add,div_eq_zero_iff] at eq
  have z := sumZero n (eq.resolve_right (by norm_num)) s
  have zs : surcharge datum v s=0 := by
    split_ifs at z
    · exact (div_eq_zero_iff.mp z).resolve_right (by norm_num [par])
    · exact z
  simp only [surcharge,sumE,add_zero] at zs
  have zz := (mul_eq_zero.mp (sumZero (en s) zs j)).resolve_left (tn _).ne'
  exact sumZero (fun t => nn s i r t j) (sumZero (bn s j i) (sumZero (cn s j) zz i) r) t
theorem R14 : ¬∀ p:GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro e
  have h := ((e par).2 datum accepted (observe runX) 0).mpr ⟨_,yes,rfl,freeX⟩
  obtain ⟨x,hx,hp,hv⟩ := ((effective par).2 datum accepted (observe runX) 0).mp h
  change rows false datum (decode x) x.1 (meter x) at hx
  change x.1=observe runX at hp
  rw [hp] at hx
  change (submitted par).value datum x=0 at hv
  rw [paid] at hv
  obtain ⟨_,segments,_,_,_,_,_,_,_,act,_,_,_,response,_⟩ := hx
  have r := response 0 1 ⟨⟨rfl,by simp [datum]⟩,Or.inr ⟨0,rfl,rfl⟩⟩
  norm_num [changeRule,datum,genX,observe,runX,loadX] at r
  have b := act (some 0) 0
  norm_num [conservation,fixedSum,datum,genX,activeG,sumG,sumE,Fin.sum_univ_two] at b
  have hz := noSlack (decode x) segments hv
  simp only [hz,sum_const_zero,sub_zero] at b
  rcases r with ⟨_,_,h|h⟩ | ⟨_,_,h|h⟩ <;> linarith
theorem lowerCost (v : Run par) (segments : ∀ s i r t j, segment datum j ((v.state s).busSlack i r t j))
    (gap : (∑ j,(v.state (some 0)).busSlack 0 false true j) -
      (∑ j,(v.state (some 0)).busSlack 0 false false j) = -1) : 250 ≤ score datum v := by
  let B := fun s i r t j => (v.state s).busSlack i r t j
  have nn (s i r t j) : 0 ≤ B s i r t j := (segments s i r t j).1.1
  have bn (s j i r) : 0 ≤ ∑ t,B s i r t j := sum_nonneg (fun t _ => nn _ _ _ _ _)
  have cn (s j i) : 0 ≤ ∑ r,∑ t,B s i r t j := sum_nonneg (fun r _ => bn _ _ _ _)
  have dn (s j) : 0 ≤ ∑ i,∑ r,∑ t,B s i r t j := sum_nonneg (fun i _ => cn _ _ _)
  have tn (j) : 0 < datum.base * tariff j := by
    unfold tariff; split_ifs <;> norm_num [datum]
  have en (s j) : 0 ≤ datum.base * tariff j * (∑ i,∑ r,∑ t,B s i r t j) :=
    mul_nonneg (tn _).le (dn _ _)
  have sn (s) : 0 ≤ surcharge datum v s := by
    simp only [surcharge,sumE,add_zero];exact sum_nonneg fun j _ => en _ _
  have n (s) : 0 ≤ (if post s then surcharge datum v s / par.contingencies else surcharge datum v s) := by
    split_ifs
    · exact div_nonneg (sn _) (Nat.cast_nonneg _)
    · exact sn _
  have c (g h) : datum.sampleCost g h = 0 := rfl
  have bb : 1 ≤ ∑ j,B (some 0) 0 false false j := by
    have u : 0 ≤ ∑ j,B (some 0) 0 false true j :=
      sum_nonneg (fun j _ => nn _ _ _ _ _)
    change (∑ j,B (some 0) 0 false true j) - (∑ j,B (some 0) 0 false false j) = -1 at gap
    linarith
  have cost : 1000 ≤ surcharge datum v (some 0) := by
    simp only [surcharge,sumE,add_zero]
    refine le_trans ?_ (sum_le_sum (f:=fun j => 1000 * B (some 0) 0 false false j) ?_)
    · rw [← mul_sum]
      linarith
    · intro j _
      have bar : (1000:ℝ) ≤ datum.base * tariff j := by
        unfold tariff;split_ifs <;> norm_num [datum]
      refine mul_le_mul bar ?_ (nn _ _ _ _ _) (tn j).le
      apply le_trans _ (single_le_sum (f:=fun i => ∑ r,∑ t,B (some 0) i r t j)
        (fun i _=>cn (some 0) j i) (mem_univ 0))
      apply le_trans _ (single_le_sum (f:=fun r => ∑ t,B (some 0) 0 r t j)
        (fun r _=>bn (some 0) j 0 r) (mem_univ false))
      exact single_le_sum (f:=fun t => B (some 0) 0 false t j)
        (fun t _ => nn _ _ _ _ _) (mem_univ false)
  have one := single_le_sum (f:=fun s=>if post s then surcharge datum v s / par.contingencies else surcharge datum v s)
    (fun i _ => n i) (mem_univ (some (0 : K par)))
  dsimp only at one
  rw [if_pos (show post (some (0 : K par))=true by rfl)] at one
  have ct : (par.contingencies:ℝ)=2 := by norm_num [par]
  simp only [score,c,mul_zero,sum_const_zero,ite_self,zero_add]
  rw [ct] at one ⊢
  linarith
theorem R14separation :
    (model par).accepts datum ∧
    (∃ x,(submitted par).feasible datum x ∧ (submitted par).value datum x = 0) ∧
    (∀ y,(model par).feasible datum y → 250 ≤ (model par).value datum y) := by
  refine ⟨accepted,⟨_,yes,freeX⟩,?_⟩
  intro y hy
  obtain ⟨x,hx,_,hv⟩ := ((effective par).2 datum accepted _ _).mp ⟨y,hy,rfl,rfl⟩
  change rows false datum (decode x) x.1 (meter x) at hx
  change (submitted par).value datum x=(model par).value datum y at hv
  rw [paid] at hv
  rw [← hv]
  obtain ⟨limits,segments,_,_,_,_,_,_,_,act,_,_,_,response,_⟩ := hx
  apply lowerCost _ segments
  have hh := (limits 1).2.2 rfl
  have base : x.1.active 1=1 := by
    have u := hh.2.1
    have eq := hh.2.2
    have val (g h) : datum.sampleMW g h = 1 := rfl
    have unit : datum.base=1 := rfl
    simp only [val,unit,one_mul,div_one] at eq
    exact eq.trans u
  have r := response 0 1 ⟨⟨rfl,by simp [datum]⟩,Or.inr ⟨0,rfl,rfl⟩⟩
  norm_num [changeRule,datum,genX,base] at r
  have b := act (some 0) 0
  norm_num [conservation,fixedSum,datum,genX,activeG,sumG,sumE,Fin.sum_univ_two] at b
  rcases r with ⟨_,_,h|h⟩ | ⟨_,_,h|h⟩ <;> linarith
end
#print axioms R14
#check R14
#print axioms R14separation
#check R14separation

