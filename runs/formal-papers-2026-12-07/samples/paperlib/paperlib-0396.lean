public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore

open Matrix Polynomial

open scoped NumberField

section UltrametricDet

theorem adicAbv_det_vandermonde_le_of_sub {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {N : ℕ} (z : Fin N → K) (z₀ : K) {ρ : ℝ}
    (hz : ∀ j : Fin N, NumberField.HeightOneSpectrum.adicAbv K v (z j - z₀) ≤ ρ) :
    NumberField.HeightOneSpectrum.adicAbv K v (Matrix.vandermonde z).det ≤ ρ ^ (N.choose 2) := by
  refine adicAbv_det_vandermonde_le v z fun i j _ ↦ ?_
  have hsub : z j - z i = (z j - z₀) + (-(z i - z₀)) := by ring
  rw [hsub]
  refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max K v _ _).trans (max_le (hz j) ?_)
  simpa only [AbsoluteValue.map_neg] using hz i

end UltrametricDet
end PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore
end
