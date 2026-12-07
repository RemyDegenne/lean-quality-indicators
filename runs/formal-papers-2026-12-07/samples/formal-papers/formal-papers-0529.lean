@[expose] public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2309_00335

section MultiSitePauli

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma siteOp_sub (j : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j (A - B) = siteOp j A - siteOp j B := by
  ext s t
  simp only [siteOp_apply, Matrix.sub_apply]
  split_ifs <;> simp

end MultiSitePauli
end Papers.arxiv_2309_00335
end
