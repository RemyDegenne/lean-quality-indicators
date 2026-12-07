@[expose] public section

open Module Set Submodule

namespace ContinuousLinearMap

section PrecompAndAntidualDuality

section PrecompBanach

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem essentialSpectrum_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    essentialSpectrum ℂ (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      essentialSpectrum ℂ T := by
  ext μ
  rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, not_iff_not]
  have hshift :
      (precomp ℂ (T - μ • (1 : X →L[ℂ] X)) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) - μ • 1 := by
    ext f x; simp
  rw [← hshift, isFredholm_precomp_iff]

end PrecompBanach
end PrecompAndAntidualDuality
end ContinuousLinearMap
end
