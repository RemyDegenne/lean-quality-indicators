public section

namespace Papers.arxiv_2508_16149

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold Topology

open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

noncomputable section

section ToponogovHinge

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section GeodesicHelpers

variable [I.Boundaryless]

theorem sturm_compare_le_model {Δ L c : ℝ} {u u_mod : ℝ → ℝ}
    (hL_pos : 0 < L) (hL_bound : 0 < Δ → L < Real.pi / Real.sqrt Δ)
    (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 L)) (hmod_c2 : ContDiff ℝ 2 u_mod)
    (h0 : u_mod 0 = u 0) (hL : u_mod L = u L)
    (hu_ode : ∀ t ∈ Ioo 0 L, c ≤ deriv (deriv u) t + Δ * u t)
    (hmod_ode : ∀ t : ℝ, deriv (deriv u_mod) t + Δ * u_mod t = c) :
    ∀ t ∈ Icc 0 L, u t ≤ u_mod t := by
  let w : ℝ → ℝ := fun t ↦ u_mod t - u t
  have hw_c2 : ContDiffOn ℝ 2 w (Icc 0 L) := hmod_c2.contDiffOn.sub hu_c2
  have hw_ode : ∀ t ∈ Ioo 0 L, deriv (deriv w) t + Δ * w t ≤ 0 := fun t ht ↦ by
    have hev : deriv w =ᶠ[𝓝 t] fun s ↦ deriv u_mod s - deriv u s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ((hasDerivAt_of_contDiffOn_Ioo hmod_c2.contDiffOn hs).sub
        (hasDerivAt_of_contDiffOn_Ioo hu_c2 hs)).deriv
    have hd2 : HasDerivAt (deriv w) (deriv (deriv u_mod) t - deriv (deriv u) t) t :=
      ((hasDerivAt_deriv_of_contDiffOn_Ioo hmod_c2.contDiffOn ht).sub
        (hasDerivAt_deriv_of_contDiffOn_Ioo hu_c2 ht)).congr_of_eventuallyEq hev
    dsimp only [w]; rw [hd2.deriv]; linarith [hu_ode t ht, hmod_ode t]
  intro t ht
  exact sub_nonneg.mp (sturm_two_point_nonneg hL_pos hL_bound hw_c2
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr hL) hw_ode t ht)

end GeodesicHelpers
end ToponogovHinge
end
end Papers.arxiv_2508_16149
end
