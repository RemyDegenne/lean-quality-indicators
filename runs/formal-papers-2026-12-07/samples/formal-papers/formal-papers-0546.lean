public noncomputable section

universe u

namespace Papers.arxiv_1904_02626

section BarcodesGrid

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ} {k : Type u} [Field k]
  [IsHomologicallyTame k f]

theorem cskmClosedBarcodes_eq_gridClosedBarcodes {m : ℕ} {s : Fin (m + 1) → ℝ}
    (hg : IsCriticalGrid k f s) (r : ℤ) :
    cskmClosedBarcodes f k r = gridClosedBarcodes k f s hg.strictMono r :=
  gridClosedBarcodes_eq_of_isCriticalGrid
    (IsHomologicallyTame.continuous_map (k := k) (f := f))
    (IsHomologicallyTame.exists_criticalGrid (k := k) (f := f)).choose_spec.choose_spec hg r

end BarcodesGrid
end Papers.arxiv_1904_02626
end
