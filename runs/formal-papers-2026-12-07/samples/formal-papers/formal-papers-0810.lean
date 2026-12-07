public section

open scoped InnerProductSpace InnerProduct BigOperators ENNReal

namespace Papers.arxiv_2205_00252

@[simp, grind =] theorem weightProd_unitWeight (a b : ℕ) : weightProd unitWeight a b = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by rfl

end Papers.arxiv_2205_00252
end
