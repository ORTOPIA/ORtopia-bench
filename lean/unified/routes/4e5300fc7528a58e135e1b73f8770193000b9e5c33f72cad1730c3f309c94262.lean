import Upgrade
set_option autoImplicit false
namespace R17
open BoundedPricing

/- 原稿 data、endpoint 允许估值无有限上界。这里仅核对输入接口能否
   原样表示这类分布，不为零购买概率下的无穷价格指定乘积。 -/
theorem bounded (p : GParam) (d : GInput p)
    (hd : (WholeReference.model p).accepts d) :
    cdf d d.upper = 1 ∧ d.inverse 1 = d.upper ∧
    ∀ a ∈ Set.Icc (0 : ℝ) 1, d.inverse a ≤ d.upper := by
  change boundedLaw d at hd
  obtain ⟨_, _, hlt, _, _, _, _, full, inv⟩ := hd
  have top := inv 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨full, (top.2.2 _ ⟨hlt.le, le_rfl⟩ full).symm,
    fun a ha => (inv a ha).1.2⟩

/- 即使不匹配端点，只要求在 [0,1) 上保持分位值也无法表达无界支撑。 -/
theorem result (H : ℝ → ℝ)
    (unbounded : ∀ M : ℝ, ∃ a ∈ Set.Ico (0 : ℝ) 1, M < H a) :
    ¬ ∃ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d ∧
      ∀ a ∈ Set.Ico (0 : ℝ) 1, d.inverse a = H a := by
  rintro ⟨p,d,hd,keep⟩
  obtain ⟨a,ha,h⟩ := unbounded d.upper
  have le := (bounded p d hd).2.2 a ⟨ha.1, ha.2.le⟩
  rw [keep a ha] at le
  exact (not_lt_of_ge le) h

end R17
#check R17.bounded
#print axioms R17.bounded
#check R17.result
#print axioms R17.result
