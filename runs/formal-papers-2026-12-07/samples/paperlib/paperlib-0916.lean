@[expose] public section

namespace VortexFilament

section SelfSimilarNLSAndSharpness

open Complex Filter MeasureTheory Set

open scoped ENNReal FourierTransform

theorem hasDerivAt_deriv_selfSimilarNLS_x (a t x : ℝ) :
    HasDerivAt (deriv (selfSimilarNLS a t))
      ((I / (2 * (t : ℂ)) - (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) * selfSimilarNLS a t x) x := by
  rw [show deriv (selfSimilarNLS a t) =
      fun y : ℝ ↦ (I * (y : ℂ) / (2 * (t : ℂ))) * selfSimilarNLS a t y from
    funext fun y ↦ (hasDerivAt_selfSimilarNLS_x a t y).deriv]
  have hlin : HasDerivAt (fun y : ℝ ↦ I * (y : ℂ) / (2 * (t : ℂ))) (I / (2 * (t : ℂ))) x := by
    simpa [mul_one] using
      ((HasDerivAt.ofReal_comp (hasDerivAt_id' x)).const_mul I).div_const (2 * (t : ℂ))
  convert hlin.fun_mul (hasDerivAt_selfSimilarNLS_x a t x) using 1
  calc (I / (2 * (t : ℂ)) - (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) * selfSimilarNLS a t x
      = (I / (2 * (t : ℂ)) + (I * I) * (x : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) *
          selfSimilarNLS a t x := by rw [Complex.I_mul_I]; ring
    _ = _ := by ring

end SelfSimilarNLSAndSharpness
end VortexFilament
end
