theorem separatedTime : (gold p).accepts d ∧
    ∃ z, (submitted p).feasible d z ∧ ∀ y, (gold p).feasible d y →
      ((gold p).observe d y).enter ≠ ((submitted p).observe d z).enter := by
  refine ⟨legal, x, ?_, fun y hy => obstruction y hy⟩
  simp only [submitted]
  refine ⟨⟨⟨7,?_⟩,?_⟩,?_⟩ <;>
    norm_num [p,d,x,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_two,
      Fin.sum_univ_one,Fin.val_succ,Fin.ext_iff]
  split
  · norm_num
  · rename_i hfalse
    exact False.elim (hfalse (by decide))
end
#print axioms separatedTime

