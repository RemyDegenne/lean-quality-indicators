public section

noncomputable section

namespace Papers.arxiv_2609_20641

section HybridModel

variable {p : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a : V →L[ℝ] V →L[ℝ] ℝ}

@[simp, grind =]
theorem apply_galerkinReference_eq (ha : IsCoercive a) (V_n : Submodule ℝ V) [CompleteSpace V_n]
    (f : StrongDual ℝ V) {w_n : V} (hw : w_n ∈ V_n) :
    a (galerkinReference ha V_n f) w_n = f w_n := by
  rw [galerkinReference_def]; exact ha.apply_galerkinSolution_eq V_n f hw

end HybridModel
end Papers.arxiv_2609_20641
end
end
