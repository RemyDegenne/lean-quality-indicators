@[expose] public section

namespace Papers.arxiv_2610_40312

open MeasureTheory Filter

open scoped unitInterval Topology ContDiff

@[simp]
theorem isAdmissibleWeight_iff (w : ℝ → ℝ) :
    IsAdmissibleWeight w ↔
      ContDiffOn ℝ 1 w (Set.Ioo 0 1) ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < w u) ∧
        IntegrableOn (fun u : ℝ ↦ u * w u) (Set.Ioo 0 1) MeasureTheory.volume :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

end Papers.arxiv_2610_40312
end
