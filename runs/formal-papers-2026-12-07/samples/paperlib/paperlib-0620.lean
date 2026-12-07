public section

noncomputable section

open Set Function Filter Topology MeasureTheory

open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace PaperLib.TorusDirac

private local instance instIsFiniteMeasureUnitCubeBasis (n : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube n)) :=
  isFiniteMeasure_unitCube n

private local instance instIsFiniteMeasureUnitSquareBasis :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_unitSquare

@[simp] theorem liftSection_zakHermiteSection (m : ℕ) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (α : Fin m → ℕ) (ε : γ) (v : Fin (2 * m) → ℝ) :
    liftSection (zakHermiteSection m α ε) v = zakHermite m α v • EuclideanSpace.single ε (1 : ℂ) :=
  congr_fun (liftSection_sectionOfEquivariant _ _ _) v

end PaperLib.TorusDirac
end
end
