public section

noncomputable section

open Filter MeasureTheory Set

open scoped Topology

namespace Papers.arxiv_2310_19209

section AbelAndZaitsevPolyanin

theorem zaitsev_parametric_abelSol_of_comp {q C ξ k W' : ℝ} {W : ℝ → ℝ} (hq : 0 < q)
    (hξ : 0 < ξ) (hE : 0 < zaitsevE q C ξ) (hk : (k ^ 2)⁻¹ = 2 * (2 + q) / (4 + q) ^ 2)
    (hW : HasDerivAt W W' ((q + 4) / q * zaitsevA q * ξ * zaitsevE q C ξ ^ (2 / q)))
    (hcomp :
      (fun r ↦ W ((q + 4) / q * zaitsevA q * r * zaitsevE q C r ^ (2 / q))) =ᶠ[𝓝 ξ]
        fun r ↦
          zaitsevA q * zaitsevE q C r ^ (2 / q) * (zaitsevR q r * zaitsevE q C r + 2 / q * r)) :
    let u0 : ℝ := (q + 4) / q * zaitsevA q * ξ * zaitsevE q C ξ ^ (2 / q)
    let ω : ℝ := (4 + q) ^ 2 / (4 + 2 * q)
    W u0 * W' = ω / k ^ 2 * W u0 - (u0 - u0 ^ (1 + q)) / k ^ 2 := by
  intro u0 ω
  obtain ⟨u', w', hu'_pos, hu', hw', hode⟩ := zaitsev_parametric_abelSol hq hξ hE hk
  have hw'_eq : W' * u' = w' :=
    ((hW.comp ξ hu').congr_of_eventuallyEq hcomp.symm).unique hw'
  rw [hcomp.eq_of_nhds]
  refine mul_right_cancel₀ hu'_pos.ne' ?_
  calc (zaitsevA q * zaitsevE q C ξ ^ (2 / q) *
          (zaitsevR q ξ * zaitsevE q C ξ + 2 / q * ξ) * W') * u'
      = (zaitsevA q * zaitsevE q C ξ ^ (2 / q) *
          (zaitsevR q ξ * zaitsevE q C ξ + 2 / q * ξ)) * (W' * u') := by ring
    _ = (zaitsevA q * zaitsevE q C ξ ^ (2 / q) *
          (zaitsevR q ξ * zaitsevE q C ξ + 2 / q * ξ)) * w' := by rw [hw'_eq]
    _ = (ω / k ^ 2 * (zaitsevA q * zaitsevE q C ξ ^ (2 / q) *
          (zaitsevR q ξ * zaitsevE q C ξ + 2 / q * ξ)) - (u0 - u0 ^ (1 + q)) / k ^ 2) * u' :=
        hode

end AbelAndZaitsevPolyanin
end Papers.arxiv_2310_19209
end
end
