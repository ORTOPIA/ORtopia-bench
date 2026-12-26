import Upgrade
set_option autoImplicit false
noncomputable section
namespace R17

def sold (r p q : ℝ) : ℝ :=
  let m := 8 - 2*(p-r)
  if q-m ≤ -1 then q else if q-m ≥ 1 then m else m - ((1-(q-m))*(1-(q-m)))/4

/- 原稿 promotion 的目标为输入 Γ。这里只为核对硬编码而抽出
   一个目标占位，其余各项直接展开自冻结提交。 -/
def rows (target r p q : ℝ) : Prop :=
  (r ≥ 0 ∧ (p ≥ 0 ∧ q ≥ 0 ∧ p ≤ r+7/2)) ∧
  (∀ h k : ℝ, h ≥ 0 ∧ k ≥ 0 ∧ h ≤ r+7/2 →
     p*sold r p q - 3*q ≥ h*sold r h k - 3*k) ∧
  sold r p q ≥ target

theorem literal (n : GParam) (d : GInput n) (r p q : ℝ) :
    ((submitted n).feasible d (r,p,q) ↔ rows 3 r p q) ∧
    (submitted n).value d (r,p,q) = r * sold r p q := by
  exact ⟨Iff.rfl,rfl⟩

/- 即使允许同时使用参数和输入字段，也不能解码两个不同销量目标。
   固定需求 y(z)=8-2z 时二者均满足原稿 baseline 的 y(3)<Γ。 -/
theorem result :
    (8 - 2*(3:ℝ) < 3 ∧ 8 - 2*(3:ℝ) < 4) ∧
    ¬ ∃ get : (n : GParam) → GInput n → ℝ,
      (∃ (n : GParam) (d : GInput n), get n d = 3) ∧
      (∃ (n : GParam) (d : GInput n), get n d = 4) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨get,⟨n,d,h⟩,⟨m,e,k⟩⟩
  cases n
  cases m
  cases d
  cases e
  have eq : (3:ℝ) = 4 := h.symm.trans k
  norm_num at eq

end R17
end
#check R17.literal
#print axioms R17.literal
#check R17.result
#print axioms R17.result
