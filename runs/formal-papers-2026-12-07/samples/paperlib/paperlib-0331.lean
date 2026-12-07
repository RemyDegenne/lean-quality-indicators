@[expose] public section

open Filter Metric Polynomial Set Topology

open scoped Nat

open PaperLib.Pantograph

namespace Real

theorem infinite_deformedExp_eq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    {x : ℝ | realDeformedExp θ x = 0}.Infinite := by
  have himg : {z : ℂ | deformedExp (θ : ℂ) z = 0} ⊆
      ((↑) : ℝ → ℂ) '' {x : ℝ | realDeformedExp θ x = 0} := fun z hz ↦ by
    obtain ⟨hz_eq, hx0⟩ :=
      Complex.eq_re_of_deformedExp_eq_zero (abs_lt.mpr ⟨by linarith, hθ1⟩) hz
    exact ⟨z.re, hx0, hz_eq.symm⟩
  exact ((Complex.infinite_deformedExp_eq_zero hθ0 hθ1).mono himg).of_image ((↑) : ℝ → ℂ)

end Real
end
