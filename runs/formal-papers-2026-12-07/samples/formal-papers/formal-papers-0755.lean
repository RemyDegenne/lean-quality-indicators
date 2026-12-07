public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_16915

section ExtractingMergersOn

variable {A B C A₁ B₁ C₁ A₂ B₂ C₂ : Type*}

theorem isWeakExtractingMultimergerOn_transportMerger_iff [Fintype A₁] [Nonempty A₁] [Fintype B₁]
    [Nonempty B₁] [Fintype C₁] [Nonempty C₁] [Fintype A₂] [Nonempty A₂] [Fintype B₂] [Nonempty B₂]
    [Fintype C₂] [Nonempty C₂] {t : ℕ} (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁) (eC : C₁ ≃ C₂) {ε : ℝ}
    {s : ℕ} {E : (Fin t → A₁) → B₁ → C₁} : IsWeakExtractingMultimergerOn ε s
      (transportMerger eA eB eC E) ↔ IsWeakExtractingMultimergerOn ε s E :=
  transportMerger_weak_iff_of_pred eA eB eC (isSWhereRandomSource_map_equiv_iff eA)

end ExtractingMergersOn
end Papers.arxiv_2306_16915
end
