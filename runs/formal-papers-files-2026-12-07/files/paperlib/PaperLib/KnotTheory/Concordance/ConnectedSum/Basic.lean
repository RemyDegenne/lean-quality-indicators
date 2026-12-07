module

public import TauCeti.KnotTheory.Slice.ConnectedSum

import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
import TauCeti.KnotTheory.ConnectedSum.Commutativity

/-!
# Algebraic and Isotopy Properties of Knot Connected Sum, Turnover, and Reverse Mirror

This file develops the involutive, equivariant, ambient-isotopy, and slice-invariant algebra of
the knot connected sum `TauCeti.SmoothCircleEmbedding.connectedSum`, the half-turn operation
`TauCeti.SmoothCircleEmbedding.turnOver`, and the reverse-mirror operation
`TauCeti.SmoothCircleEmbedding.reverseMirror` for smooth knots in the unit sphere of a real inner
product space `E` of dimension `n + 1`.

## Main results

* `PaperLib.SmoothCircleEmbedding.isConnectedSumPosition_iff`: logical characterization of
  `IsConnectedSumPosition ι K` by local agreement with `greatCircle ι` on `Im z ≤ 0` and positive
  vertical inner product on `Im z > 0`.
* `PaperLib.SmoothCircleEmbedding.IsConnectedSumPosition.inner_pos_iff`,
  `PaperLib.SmoothCircleEmbedding.IsConnectedSumPosition.inner_eq_zero_iff`,
  `PaperLib.SmoothCircleEmbedding.IsConnectedSumPosition.inner_eq_zero_iff_eq_one_or_neg_one`,
  `PaperLib.SmoothCircleEmbedding.IsConnectedSumPosition.inner_nonneg_iff`,
  `PaperLib.SmoothCircleEmbedding.IsConnectedSumPosition.inner_nonpos_iff`,
  `PaperLib.SmoothCircleEmbedding.IsConnectedSumPosition.inner_neg_iff`: exact sign and antipodal
  equator comparisons for the vertical coordinate `⟪K z, ι i⟫` of a knot in connected-sum position.
* `PaperLib.SmoothCircleEmbedding.not_isConnectedSumPosition_reverse_greatCircle`,
  `PaperLib.SmoothCircleEmbedding.exists_isConnectedSumPosition_and_not`: non-tautology and
  non-vacuity witnesses for `IsConnectedSumPosition`.
* `PaperLib.SmoothCircleEmbedding.turnOver_turnOver`,
  `PaperLib.SmoothCircleEmbedding.turnOver_greatCircle`,
  `PaperLib.SmoothCircleEmbedding.turnOver_rotate`,
  `PaperLib.SmoothCircleEmbedding.turnOver_reverse`,
  `PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_turnOver`,
  `PaperLib.SmoothCircleEmbedding.cobordismDistance_turnOver`: involutivity, equivariant, and
  smooth ambient isotopy algebra of `turnOver`, together with invariance of smooth/topological
  sliceness, slice genera, and cobordism distance.
* `PaperLib.SmoothCircleEmbedding.coe_reverseMirror_eq_reflection_one`,
  `PaperLib.SmoothCircleEmbedding.reverseMirror_reverseMirror`,
  `PaperLib.SmoothCircleEmbedding.reverseMirror_turnOver`,
  `PaperLib.SmoothCircleEmbedding.isConnectedSumPosition_reverseMirror_iff`,
  `PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_reverseMirror_reverse_mirror`,
  `PaperLib.SmoothCircleEmbedding.reverseMirror_connectedSum`: hyperplane-reflection formula,
  involutivity, iff-preservation of connected-sum position, smooth ambient isotopy to
  `K.reverse.mirror`, and homomorphism property of `reverseMirror` across `connectedSum`.
* `PaperLib.SmoothCircleEmbedding.inner_connectedSum_pos_iff`,
  `PaperLib.SmoothCircleEmbedding.inner_connectedSum_eq_zero_iff_eq_one_or_neg_one`,
  `PaperLib.SmoothCircleEmbedding.greatCircle_connectedSum_eq_turnOver`,
  `PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_greatCircle_connectedSum`,
  `PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_connectedSum_comm`,
  `PaperLib.SmoothCircleEmbedding.cobordismDistance_connectedSum_comm_eq_zero`: equator separation,
  left-unit, and commutativity properties of `connectedSum` up to smooth ambient isotopy, and their
  consequences for sliceness, slice genera, and cobordism distance.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, Chapters 1, 2, and 8, `doi:10.1007/978-1-4612-0691-0`,
  ISBN 0-387-98254-X.
* D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, 1976,
  ISBN 0-914098-16-0.
* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics **5**,
  Walter de Gruyter, Berlin, 2003, `doi:10.1515/9783110198034`, ISBN 3-11-017005-1.
* R. H. Fox and J. W. Milnor, *Singularities of 2-spheres in 4-space and cobordism of knots*,
  Osaka J. Math. **3** (1966), 257–267, `doi:10.18910/7307`.
-/

public section

noncomputable section

open Metric Module Set Filter Topology Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace PaperLib.SmoothCircleEmbedding

open TauCeti TauCeti.SmoothCircleEmbedding

attribute [local instance] finrank_real_complex_fact'

private theorem neg_inv_circle (z : Circle) : (-z)⁻¹ = -z⁻¹ :=
  Circle.ext (by simp)

private theorem circle_im_eq_zero_iff (z : Circle) :
    (z : ℂ).im = 0 ↔ z = 1 ∨ z = -1 := by
  refine ⟨fun him ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hsq : (z : ℂ).re ^ 2 = 1 := by
    have h : ⟪(z : ℂ), (z : ℂ)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, Circle.norm_coe, one_pow]
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, him] at h
    linarith
  rcases sq_eq_one_iff.mp hsq with hre | hre
  · left; exact Circle.ext (Complex.ext (by simpa using hre) (by simpa using him))
  · right; exact Circle.ext (Complex.ext (by simpa using hre) (by simpa using him))

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {ι : ℂ →ₗᵢ[ℝ] E}
  {K K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

/-! ### Connected-sum position characterizations and witnesses -/

/-- A knot `K` is in connected-sum position with respect to `ι` if and only if it agrees locally
with `greatCircle ι` at every point of the closed lower semicircle `Im z ≤ 0` and maps the open
upper semicircle `Im z > 0` into the open upper hemisphere `⟪x, ι i⟫ > 0`. -/
@[grind =]
theorem isConnectedSumPosition_iff :
    IsConnectedSumPosition ι K ↔
      (∀ z : Circle, (z : ℂ).im ≤ 0 → ⇑K =ᶠ[𝓝 z] ⇑(greatCircle (n := n) ι)) ∧
        ∀ z : Circle, 0 < (z : ℂ).im → 0 < ⟪(K z : E), ι Complex.I⟫ :=
  ⟨fun h ↦ ⟨fun _ hz ↦ h.eventuallyEq_greatCircle hz, fun _ hz ↦ h.inner_pos hz⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun hz ↦ h₁ _ hz, fun hz ↦ h₂ _ hz⟩⟩

/-- A knot in connected-sum position agrees with the great circle at `1`. -/
theorem IsConnectedSumPosition.apply_one (h : IsConnectedSumPosition ι K) :
    K 1 = greatCircle (n := n) ι 1 :=
  h.apply_eq (by simp)

/-- A knot in connected-sum position agrees with the great circle at `-1`. -/
theorem IsConnectedSumPosition.apply_neg_one (h : IsConnectedSumPosition ι K) :
    K (-1) = greatCircle (n := n) ι (-1) :=
  h.apply_eq (by simp)

/-- A knot in connected-sum position agrees with the great circle at any circle point with complex
coordinate `-i`. -/
theorem IsConnectedSumPosition.apply_of_coe_eq_neg_I (h : IsConnectedSumPosition ι K)
    {z₀ : Circle} (hz₀ : (z₀ : ℂ) = -Complex.I) :
    K z₀ = greatCircle (n := n) ι z₀ :=
  h.apply_eq (by simp [hz₀])

/-- For a knot in connected-sum position, the height `⟪K z, ι i⟫` is positive if and only if
`Im z > 0`. -/
theorem IsConnectedSumPosition.inner_pos_iff (h : IsConnectedSumPosition ι K) (z : Circle) :
    0 < ⟪(K z : E), ι Complex.I⟫ ↔ 0 < (z : ℂ).im := by
  rw [← sign_eq_one_iff, h.sign_inner, sign_eq_one_iff]

/-- For a knot in connected-sum position, the height `⟪K z, ι i⟫` vanishes if and only if
`Im z = 0`. -/
theorem IsConnectedSumPosition.inner_eq_zero_iff (h : IsConnectedSumPosition ι K) (z : Circle) :
    ⟪(K z : E), ι Complex.I⟫ = 0 ↔ (z : ℂ).im = 0 := by
  rw [← sign_eq_zero_iff, h.sign_inner, sign_eq_zero_iff]

/-- For a knot in connected-sum position, the height `⟪K z, ι i⟫` vanishes if and only if
`z = 1` or `z = -1`. -/
theorem IsConnectedSumPosition.inner_eq_zero_iff_eq_one_or_neg_one
    (h : IsConnectedSumPosition ι K) (z : Circle) :
    ⟪(K z : E), ι Complex.I⟫ = 0 ↔ z = 1 ∨ z = -1 := by
  rw [IsConnectedSumPosition.inner_eq_zero_iff h z, circle_im_eq_zero_iff]

/-- For a knot in connected-sum position, the height `⟪K z, ι i⟫` is negative if and only if
`Im z < 0`. -/
theorem IsConnectedSumPosition.inner_neg_iff (h : IsConnectedSumPosition ι K) (z : Circle) :
    ⟪(K z : E), ι Complex.I⟫ < 0 ↔ (z : ℂ).im < 0 := by
  rw [← sign_eq_neg_one_iff, h.sign_inner, sign_eq_neg_one_iff]

/-- For a knot in connected-sum position, the height `⟪K z, ι i⟫` is nonnegative if and only if
`Im z ≥ 0`. -/
theorem IsConnectedSumPosition.inner_nonneg_iff (h : IsConnectedSumPosition ι K) (z : Circle) :
    0 ≤ ⟪(K z : E), ι Complex.I⟫ ↔ 0 ≤ (z : ℂ).im := by
  rw [← not_lt, ← not_lt, IsConnectedSumPosition.inner_neg_iff h z]

/-- For a knot in connected-sum position, the height `⟪K z, ι i⟫` is nonpositive if and only if
`Im z ≤ 0`. -/
theorem IsConnectedSumPosition.inner_nonpos_iff (h : IsConnectedSumPosition ι K) (z : Circle) :
    ⟪(K z : E), ι Complex.I⟫ ≤ 0 ↔ (z : ℂ).im ≤ 0 := by
  rw [← not_lt, ← not_lt, IsConnectedSumPosition.inner_pos_iff h z]

variable (ι) in
/-- Reversing the orientation of the great circle takes the upper semicircle into the lower
hemisphere, so the reversed great circle is not in connected-sum position. -/
theorem not_isConnectedSumPosition_reverse_greatCircle :
    ¬ IsConnectedSumPosition ι (greatCircle (n := n) ι).reverse := by
  intro h
  let z : Circle := Circle.exp (Real.pi / 2)
  have hz : (z : ℂ) = Complex.I := by
    simp [z, Circle.coe_exp, Complex.ofReal_div, Complex.exp_pi_div_two_mul_I]
  have him : 0 < (z : ℂ).im := by
    rw [hz, Complex.I_im]
    exact zero_lt_one
  have hpos := h.inner_pos him
  have hval : ⟪((greatCircle (n := n) ι).reverse z : E), ι Complex.I⟫ = -1 := by
    rw [reverse_apply, coe_greatCircle_apply, ι.inner_map_map, Circle.coe_inv_eq_conj, hz]
    simp
  linarith

variable (ι) in
/-- Both connected-sum position and its negation are realized on `SmoothCircleEmbedding`s into
the unit sphere of `E`. -/
theorem exists_isConnectedSumPosition_and_not :
    (∃ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1), IsConnectedSumPosition ι K) ∧
      ∃ K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1), ¬ IsConnectedSumPosition ι K :=
  ⟨⟨greatCircle ι, isConnectedSumPosition_greatCircle ι⟩,
    ⟨(greatCircle ι).reverse, not_isConnectedSumPosition_reverse_greatCircle ι⟩⟩

/-! ### Involutive and equivariant algebra of `turnOver` -/

variable (ι K) in
/-- Turning a knot over twice returns the original parametrized knot. -/
@[simp]
theorem turnOver_turnOver : turnOver ι (turnOver ι K) = K :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp

variable (ι) in
/-- The turnover operation on knots is an involution. -/
theorem turnOver_involutive :
    Function.Involutive
      (turnOver (n := n) ι :
        SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) →
          SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :=
  turnOver_turnOver ι

/-- Two turned-over knots are equal if and only if the original knots are equal. -/
@[simp]
theorem turnOver_inj : turnOver ι K₁ = turnOver ι K₂ ↔ K₁ = K₂ :=
  (turnOver_involutive ι).injective.eq_iff

variable (ι) in
/-- Turning the great circle over leaves it unchanged as a parametrized embedding. -/
@[simp]
theorem turnOver_greatCircle : turnOver ι (greatCircle (n := n) ι) = greatCircle ι :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by
    rw [coe_turnOver_apply, reflection_greatCircle_neg, coe_greatCircle_apply]

variable (ι K) in
/-- Turning a knot over commutes with rotating its circle parameter. -/
@[simp]
theorem turnOver_rotate (a : Circle) : turnOver ι (K.rotate a) = (turnOver ι K).rotate a :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp [mul_neg]

variable (ι K) in
/-- Turning a knot over commutes with reversing its orientation. -/
@[simp]
theorem turnOver_reverse : turnOver ι K.reverse = (turnOver ι K).reverse :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp

variable (ι K) in
/-- The image of `turnOver ι K` is the image of `K` under the half-turn in the plane `ι ℂ`. -/
theorem range_turnOver :
    Set.range (turnOver ι K) =
      (LinearMap.range ι.toLinearMap)ᗮ.reflection.unitSphereDiffeomorph (n := n) (k := n) ∞ ''
        Set.range K := by
  ext y
  simp only [mem_range, mem_image, exists_exists_eq_and]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨-z, Subtype.ext ?_⟩, fun ⟨z, hz⟩ ↦ ⟨-z, Subtype.ext ?_⟩⟩
  · rw [← hz, coe_turnOver_apply, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]
  · rw [← hz, coe_turnOver_apply, neg_neg, LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply]

variable (ι K) in
/-- **A knot is smoothly ambient isotopic to its turned-over copy.** Since the circle is compact,
the smooth isotopy `smoothIsotopic_turnOver` extends to a smooth ambient isotopy of the unit
sphere. -/
theorem smoothAmbientIsotopic_turnOver :
    SmoothEmbedding.SmoothAmbientIsotopic K (turnOver ι K) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact SmoothEmbedding.smoothAmbientIsotopic_iff_toContMDiffMap.mpr
    (smoothIsotopic_turnOver ι K).smoothAmbientIsotopic

private theorem coe_turnOver_rotate_neg_one (z : Circle) :
    ((turnOver ι K).rotate (-1) z : E) = (LinearMap.range ι.toLinearMap)ᗮ.reflection (K z) := by
  simp

variable (ι K) in
/-- Turning a knot over preserves and reflects smooth sliceness. -/
@[simp]
theorem isSmoothlySlice_turnOver_iff : IsSmoothlySlice (turnOver ι K) ↔ IsSmoothlySlice K := by
  rw [← isSmoothlySlice_rotate_iff (K := turnOver ι K) (-1)]
  exact isSmoothlySlice_congr_linearIsometryEquiv (LinearMap.range ι.toLinearMap)ᗮ.reflection
    coe_turnOver_rotate_neg_one

variable (ι K) in
/-- Turning a knot over preserves and reflects topological sliceness. -/
@[simp]
theorem isTopologicallySlice_turnOver_iff :
    IsTopologicallySlice (turnOver ι K) ↔ IsTopologicallySlice K := by
  rw [← isTopologicallySlice_rotate_iff (K := turnOver ι K) (-1)]
  exact isTopologicallySlice_congr_linearIsometryEquiv (LinearMap.range ι.toLinearMap)ᗮ.reflection
    coe_turnOver_rotate_neg_one

variable (ι K) in
/-- Turning a knot over preserves its smooth slice genus. -/
@[simp]
theorem sliceGenus_turnOver : sliceGenus (turnOver ι K) = sliceGenus K := by
  rw [← sliceGenus_rotate (K := turnOver ι K) (-1)]
  exact sliceGenus_congr_linearIsometryEquiv (LinearMap.range ι.toLinearMap)ᗮ.reflection
    coe_turnOver_rotate_neg_one

variable (ι K) in
/-- Turning a knot over preserves its topological slice genus. -/
@[simp]
theorem topologicalSliceGenus_turnOver :
    topologicalSliceGenus (turnOver ι K) = topologicalSliceGenus K := by
  rw [← topologicalSliceGenus_rotate (K := turnOver ι K) (-1)]
  exact topologicalSliceGenus_congr_linearIsometryEquiv (LinearMap.range ι.toLinearMap)ᗮ.reflection
    coe_turnOver_rotate_neg_one

variable (ι K₁ K₂) in
/-- Turning the first knot over does not change the cobordism distance. -/
@[simp]
theorem cobordismDistance_turnOver_left :
    cobordismDistance (turnOver ι K₁) K₂ = cobordismDistance K₁ K₂ :=
  cobordismDistance_congr_concordant (concordant_turnOver ι K₁).symm (.refl K₂)

variable (ι K₁ K₂) in
/-- Turning the second knot over does not change the cobordism distance. -/
@[simp]
theorem cobordismDistance_turnOver_right :
    cobordismDistance K₁ (turnOver ι K₂) = cobordismDistance K₁ K₂ :=
  cobordismDistance_congr_concordant (.refl K₁) (concordant_turnOver ι K₂).symm

variable (ι K₁ K₂) in
/-- Turning both knots over preserves their cobordism distance. -/
theorem cobordismDistance_turnOver :
    cobordismDistance (turnOver ι K₁) (turnOver ι K₂) = cobordismDistance K₁ K₂ := by
  rw [cobordismDistance_turnOver_left, cobordismDistance_turnOver_right]

/-! ### Involutive and connected-sum algebra of `reverseMirror` -/

/-- The composite of the reflection in `⟪x, ι i⟫ = 0` and the half-turn in `ι ℂ` is the reflection
in the hyperplane `⟪x, ι 1⟫ = 0`. -/
private theorem reflection_orthogonal_range_reflection_I (x : E) :
    (LinearMap.range ι.toLinearMap)ᗮ.reflection ((ℝ ∙ ι Complex.I)ᗮ.reflection x) =
      (ℝ ∙ ι 1)ᗮ.reflection x := by
  let P := LinearMap.range ι.toLinearMap
  obtain ⟨y, ⟨w, rfl⟩, z, hz, rfl⟩ := P.exists_add_mem_mem_orthogonal x
  have hz1 : ⟪ι 1, z⟫ = 0 := ((P.mem_orthogonal z).mp hz) _ (LinearMap.mem_range_self _ _)
  have hzi : ⟪ι Complex.I, z⟫ = 0 := ((P.mem_orthogonal z).mp hz) _ (LinearMap.mem_range_self _ _)
  have hw : ι w = w.re • ι 1 + w.im • ι Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  have h1i : ⟪ι 1, ι Complex.I⟫ = 0 := by simp [ι.inner_map_map, Complex.inner]
  have hi1 : ⟪ι Complex.I, ι 1⟫ = 0 := by rw [real_inner_comm, h1i]
  simp only [LinearIsometry.coe_toLinearMap]
  rw [map_add, map_add, map_add,
    reflection_orthogonal_singleton_eq_self_of_inner_eq_zero hz1,
    reflection_orthogonal_singleton_eq_self_of_inner_eq_zero hzi,
    Submodule.reflection_mem_subspace_eq_self hz, hw]
  simp only [map_add, map_smul, map_neg,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg,
    reflection_orthogonal_singleton_eq_self_of_inner_eq_zero h1i,
    reflection_orthogonal_singleton_eq_self_of_inner_eq_zero hi1,
    LinearIsometry.reflection_orthogonal_range_apply]
  module

private theorem reflection_one_reflection_orthogonal_range (x : E) :
    (ℝ ∙ ι 1)ᗮ.reflection ((LinearMap.range ι.toLinearMap)ᗮ.reflection x) =
      (ℝ ∙ ι Complex.I)ᗮ.reflection x := by
  have h := congrArg (ℝ ∙ ι 1)ᗮ.reflection
    (reflection_orthogonal_range_reflection_I (ι := ι) ((ℝ ∙ ι Complex.I)ᗮ.reflection x))
  simpa only [Submodule.reflection_reflection] using h

variable (ι K) in
/-- The reverse mirror image acts pointwise by reflecting `K (-z)⁻¹` in the hyperplane
`⟪x, ι 1⟫ = 0`. -/
theorem coe_reverseMirror_eq_reflection_one (z : Circle) :
    (reverseMirror ι K z : E) = (ℝ ∙ ι 1)ᗮ.reflection (K (-z)⁻¹) := by
  rw [coe_reverseMirror_apply, reflection_orthogonal_range_reflection_I]

variable (ι K) in
/-- Taking the reverse mirror image twice returns the original knot. -/
@[simp]
theorem reverseMirror_reverseMirror : reverseMirror ι (reverseMirror ι K) = K :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by
    rw [coe_reverseMirror_eq_reflection_one, coe_reverseMirror_eq_reflection_one,
      Submodule.reflection_reflection]
    simp

variable (ι) in
/-- The reverse mirror operation on knots is an involution. -/
theorem reverseMirror_involutive :
    Function.Involutive
      (reverseMirror (n := n) ι :
        SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) →
          SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :=
  reverseMirror_reverseMirror ι

/-- Two knots have the same reverse mirror image if and only if they are equal. -/
@[simp]
theorem reverseMirror_inj : reverseMirror ι K₁ = reverseMirror ι K₂ ↔ K₁ = K₂ :=
  (reverseMirror_involutive ι).injective.eq_iff

variable (ι) in
/-- The great circle is its own reverse mirror image. -/
@[simp]
theorem reverseMirror_greatCircle : reverseMirror ι (greatCircle (n := n) ι) = greatCircle ι := by
  refine SmoothEmbedding.ext fun z ↦ Subtype.ext ?_
  rw [coe_reverseMirror_apply, coe_greatCircle_apply, ι.reflection_orthogonal_singleton_map_I,
    LinearIsometry.reflection_orthogonal_range_apply, coe_greatCircle_apply, ← map_neg]
  congr 1
  simp only [Circle.coe_inv, Circle.coe_neg, map_inv₀, map_neg, inv_neg, neg_neg]
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]

variable (ι K) in
/-- The reverse mirror image commutes with turning a knot over. -/
theorem reverseMirror_turnOver :
    reverseMirror ι (turnOver ι K) = turnOver ι (reverseMirror ι K) := by
  refine SmoothEmbedding.ext fun z ↦ Subtype.ext ?_
  rw [coe_reverseMirror_eq_reflection_one, coe_turnOver_apply, coe_turnOver_apply,
    coe_reverseMirror_apply, neg_inv_circle, neg_neg, neg_neg,
    reflection_one_reflection_orthogonal_range, Submodule.reflection_reflection]

/-- The reverse mirror image of a knot is in connected-sum position if and only if the knot itself
is in connected-sum position. -/
@[simp]
theorem isConnectedSumPosition_reverseMirror_iff :
    IsConnectedSumPosition ι (reverseMirror ι K) ↔ IsConnectedSumPosition ι K :=
  ⟨fun h ↦ reverseMirror_reverseMirror ι K ▸ h.reverseMirror, IsConnectedSumPosition.reverseMirror⟩

/-- **The reverse mirror image of a connected sum is the connected sum of the reverse mirror
images.** Because `z ↦ (-z)⁻¹` preserves both the upper and lower semicircles `Im z ≥ 0` and
`Im z < 0`, `reverseMirror` distributes directly over `connectedSum` without swapping the order of
the summands. -/
@[simp]
theorem reverseMirror_connectedSum (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    reverseMirror ι (connectedSum K₁ K₂ h₁ h₂) =
      connectedSum (reverseMirror ι K₁) (reverseMirror ι K₂) h₁.reverseMirror h₂.reverseMirror := by
  refine SmoothEmbedding.ext fun z ↦ Subtype.ext ?_
  have him : (((-z)⁻¹ : Circle) : ℂ).im = (z : ℂ).im := by
    simp
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · have hz' : 0 ≤ (((-z)⁻¹ : Circle) : ℂ).im := him.symm ▸ hz
    rw [connectedSum_apply_of_im_nonneg _ _ hz, coe_reverseMirror_eq_reflection_one,
      coe_reverseMirror_eq_reflection_one, connectedSum_apply_of_im_nonneg _ _ hz']
  · have hz' : (((-z)⁻¹ : Circle) : ℂ).im < 0 := him.symm ▸ hz
    rw [coe_reverseMirror_eq_reflection_one, coe_connectedSum_apply_of_im_neg _ _ hz',
      coe_connectedSum_apply_of_im_neg _ _ hz, coe_reverseMirror_apply,
      neg_inv_circle, neg_neg, neg_neg, reflection_one_reflection_orthogonal_range,
      Submodule.reflection_reflection]

/-! ### Equator separation, left unit, commutativity, and slice consequences for `connectedSum` -/

/-- A connected sum of knots in connected-sum position evaluates at `1` to `greatCircle ι 1`. -/
@[simp]
theorem connectedSum_apply_one (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    connectedSum K₁ K₂ h₁ h₂ 1 = greatCircle (n := n) ι 1 := by
  rw [connectedSum_apply_of_im_nonneg h₁ h₂ (by simp), IsConnectedSumPosition.apply_one h₁]

/-- A connected sum of knots in connected-sum position evaluates at `-1` to
`greatCircle ι (-1)`. -/
@[simp]
theorem connectedSum_apply_neg_one (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    connectedSum K₁ K₂ h₁ h₂ (-1) = greatCircle (n := n) ι (-1) := by
  rw [connectedSum_apply_of_im_nonneg h₁ h₂ (by simp), IsConnectedSumPosition.apply_neg_one h₁]

/-- A connected sum lies in the open upper hemisphere `⟪x, ι i⟫ > 0` if and only if `Im z > 0`. -/
theorem inner_connectedSum_pos_iff (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (z : Circle) :
    0 < ⟪(connectedSum K₁ K₂ h₁ h₂ z : E), ι Complex.I⟫ ↔ 0 < (z : ℂ).im := by
  rw [← sign_eq_one_iff, sign_inner_connectedSum h₁ h₂, sign_eq_one_iff]

/-- A connected sum lies in the open lower hemisphere `⟪x, ι i⟫ < 0` if and only if `Im z < 0`. -/
theorem inner_connectedSum_neg_iff (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (z : Circle) :
    ⟪(connectedSum K₁ K₂ h₁ h₂ z : E), ι Complex.I⟫ < 0 ↔ (z : ℂ).im < 0 := by
  rw [← sign_eq_neg_one_iff, sign_inner_connectedSum h₁ h₂, sign_eq_neg_one_iff]

/-- A connected sum meets the equatorial great sphere `⟪x, ι i⟫ = 0` if and only if `Im z = 0`. -/
theorem inner_connectedSum_eq_zero_iff (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (z : Circle) :
    ⟪(connectedSum K₁ K₂ h₁ h₂ z : E), ι Complex.I⟫ = 0 ↔ (z : ℂ).im = 0 := by
  rw [← sign_eq_zero_iff, sign_inner_connectedSum h₁ h₂, sign_eq_zero_iff]

/-- A connected sum meets the equatorial great sphere `⟪x, ι i⟫ = 0` if and only if `z = 1` or
`z = -1`. -/
theorem inner_connectedSum_eq_zero_iff_eq_one_or_neg_one (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) (z : Circle) :
    ⟪(connectedSum K₁ K₂ h₁ h₂ z : E), ι Complex.I⟫ = 0 ↔ z = 1 ∨ z = -1 := by
  rw [inner_connectedSum_eq_zero_iff h₁ h₂, circle_im_eq_zero_iff]

/-- The connected sum with the great circle on the left is the turned-over second summand. -/
theorem greatCircle_connectedSum_eq_turnOver (h₀ : IsConnectedSumPosition ι (greatCircle ι))
    (h₂ : IsConnectedSumPosition ι K₂) :
    connectedSum (greatCircle ι) K₂ h₀ h₂ = turnOver ι K₂ :=
  SmoothEmbedding.ext fun z ↦ Subtype.ext <| by simp [greatCircle_connectedSum]

/-- The connected sum with the great circle on the left is smoothly isotopic to the second
summand. -/
theorem smoothIsotopic_greatCircle_connectedSum (h₀ : IsConnectedSumPosition ι (greatCircle ι))
    (h₂ : IsConnectedSumPosition ι K₂) :
    SmoothIsotopic (connectedSum (greatCircle ι) K₂ h₀ h₂).toContMDiffMap K₂.toContMDiffMap :=
  greatCircle_connectedSum_eq_turnOver h₀ h₂ ▸ (smoothIsotopic_turnOver ι K₂).symm

/-- **The great circle is a left unit up to smooth ambient isotopy.** -/
theorem smoothAmbientIsotopic_greatCircle_connectedSum
    (h₀ : IsConnectedSumPosition ι (greatCircle ι)) (h₂ : IsConnectedSumPosition ι K₂) :
    SmoothEmbedding.SmoothAmbientIsotopic (connectedSum (greatCircle ι) K₂ h₀ h₂) K₂ :=
  greatCircle_connectedSum_eq_turnOver h₀ h₂ ▸ (smoothAmbientIsotopic_turnOver ι K₂).symm

/-- **Connected sum of knots in connected-sum position is commutative up to smooth ambient
isotopy.** -/
theorem smoothAmbientIsotopic_connectedSum_comm (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    SmoothEmbedding.SmoothAmbientIsotopic
      (connectedSum K₁ K₂ h₁ h₂) (connectedSum K₂ K₁ h₂ h₁) :=
  turnOver_connectedSum ι h₁ h₂ ▸ smoothAmbientIsotopic_turnOver ι (connectedSum K₁ K₂ h₁ h₂)

/-- Smooth sliceness of a connected sum is independent of the order of the summands. -/
theorem isSmoothlySlice_connectedSum_comm_iff (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    IsSmoothlySlice (connectedSum K₁ K₂ h₁ h₂) ↔ IsSmoothlySlice (connectedSum K₂ K₁ h₂ h₁) := by
  rw [← turnOver_connectedSum ι h₁ h₂, isSmoothlySlice_turnOver_iff]

/-- Topological sliceness of a connected sum is independent of the order of the summands. -/
theorem isTopologicallySlice_connectedSum_comm_iff (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    IsTopologicallySlice (connectedSum K₁ K₂ h₁ h₂) ↔
      IsTopologicallySlice (connectedSum K₂ K₁ h₂ h₁) := by
  rw [← turnOver_connectedSum ι h₁ h₂, isTopologicallySlice_turnOver_iff]

/-- The smooth slice genus of a connected sum is independent of the order of the summands. -/
theorem sliceGenus_connectedSum_comm (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    sliceGenus (connectedSum K₁ K₂ h₁ h₂) = sliceGenus (connectedSum K₂ K₁ h₂ h₁) := by
  rw [← turnOver_connectedSum ι h₁ h₂, sliceGenus_turnOver]

/-- The topological slice genus of a connected sum is independent of the order of the summands. -/
theorem topologicalSliceGenus_connectedSum_comm (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    topologicalSliceGenus (connectedSum K₁ K₂ h₁ h₂) =
      topologicalSliceGenus (connectedSum K₂ K₁ h₂ h₁) := by
  rw [← turnOver_connectedSum ι h₁ h₂, topologicalSliceGenus_turnOver]

/-- Swapping the summands of a connected sum gives a knot at cobordism distance `0`. -/
@[simp]
theorem cobordismDistance_connectedSum_comm_eq_zero (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂) :
    cobordismDistance (connectedSum K₁ K₂ h₁ h₂) (connectedSum K₂ K₁ h₂ h₁) = 0 :=
  (concordant_connectedSum_comm ι h₁ h₂).cobordismDistance_eq_zero

/-- Interchanging the summands of a connected sum in the first argument preserves the cobordism
distance. -/
theorem cobordismDistance_connectedSum_comm_left (h₁ : IsConnectedSumPosition ι K₁)
    (h₂ : IsConnectedSumPosition ι K₂)
    (K₃ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    cobordismDistance (connectedSum K₁ K₂ h₁ h₂) K₃ =
      cobordismDistance (connectedSum K₂ K₁ h₂ h₁) K₃ := by
  rw [← turnOver_connectedSum ι h₁ h₂, cobordismDistance_turnOver_left]

/-- Interchanging the summands of a connected sum in the second argument preserves the cobordism
distance. -/
theorem cobordismDistance_connectedSum_comm_right
    (K₀ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1))
    (h₁ : IsConnectedSumPosition ι K₁) (h₂ : IsConnectedSumPosition ι K₂) :
    cobordismDistance K₀ (connectedSum K₁ K₂ h₁ h₂) =
      cobordismDistance K₀ (connectedSum K₂ K₁ h₂ h₁) := by
  rw [← turnOver_connectedSum ι h₁ h₂, cobordismDistance_turnOver_right]

/-- **The reverse mirror image of a knot plus the knot itself is smoothly slice.** -/
theorem isSmoothlySlice_reverseMirror_connectedSum (h : IsConnectedSumPosition ι K) :
    IsSmoothlySlice (connectedSum (reverseMirror ι K) K h.reverseMirror h) := by
  rw [isSmoothlySlice_connectedSum_comm_iff]
  exact isSmoothlySlice_connectedSum_reverseMirror h

/-- **The reverse mirror image of a knot plus the knot itself is topologically slice.** -/
theorem isTopologicallySlice_reverseMirror_connectedSum (h : IsConnectedSumPosition ι K) :
    IsTopologicallySlice (connectedSum (reverseMirror ι K) K h.reverseMirror h) :=
  (isSmoothlySlice_reverseMirror_connectedSum h).isTopologicallySlice

/-- A knot summed with its reverse mirror image has smooth slice genus `0`. -/
@[simp]
theorem sliceGenus_connectedSum_reverseMirror_eq_zero (h : IsConnectedSumPosition ι K) :
    sliceGenus (connectedSum K (reverseMirror ι K) h h.reverseMirror) = 0 :=
  (isSmoothlySlice_connectedSum_reverseMirror h).sliceGenus_eq_zero

/-- A knot summed with its reverse mirror image has topological slice genus `0`. -/
@[simp]
theorem topologicalSliceGenus_connectedSum_reverseMirror_eq_zero (h : IsConnectedSumPosition ι K) :
    topologicalSliceGenus (connectedSum K (reverseMirror ι K) h h.reverseMirror) = 0 :=
  (isTopologicallySlice_connectedSum_reverseMirror h).topologicalSliceGenus_eq_zero

/-- The reverse mirror image of a knot summed with the knot has smooth slice genus `0`. -/
@[simp]
theorem sliceGenus_reverseMirror_connectedSum_eq_zero (h : IsConnectedSumPosition ι K) :
    sliceGenus (connectedSum (reverseMirror ι K) K h.reverseMirror h) = 0 :=
  (isSmoothlySlice_reverseMirror_connectedSum h).sliceGenus_eq_zero

/-- The reverse mirror image of a knot summed with the knot has topological slice genus `0`. -/
@[simp]
theorem topologicalSliceGenus_reverseMirror_connectedSum_eq_zero (h : IsConnectedSumPosition ι K) :
    topologicalSliceGenus (connectedSum (reverseMirror ι K) K h.reverseMirror h) = 0 :=
  (isTopologicallySlice_reverseMirror_connectedSum h).topologicalSliceGenus_eq_zero

end General

/-! ### Reverse mirror and ambient isotopy in Euclidean space -/

section Euclidean

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ} (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- **The reverse mirror image is smoothly ambient isotopic to the mirror image of the reverse.**
For any knot `K` in the unit sphere of `ℝⁿ⁺¹` and any great circle `ι`, `reverseMirror ι K` is a
turned-over copy of `K.reverse` transported by a hyperplane reflection, hence smoothly ambient
isotopic to `K.reverse.mirror`. -/
theorem smoothAmbientIsotopic_reverseMirror_reverse_mirror :
    SmoothEmbedding.SmoothAmbientIsotopic (reverseMirror ι K) K.reverse.mirror := by
  rw [reverseMirror_eq_turnOver]
  exact (smoothAmbientIsotopic_turnOver ι _).symm.trans
    (K.reverse.smoothAmbientIsotopic_mirror_of_det_eq_neg_one
      (linearEquiv_det_reflection_orthogonal_singleton
        ((map_ne_zero_iff ι ι.injective).2 Complex.I_ne_zero)))

end Euclidean

/-! ### Specializations to the unknot in `S³` -/

section Unknot

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- The standard unknot in `S³` is in connected-sum position with respect to
`complexToEuclideanFour`. -/
theorem isConnectedSumPosition_unknot :
    IsConnectedSumPosition complexToEuclideanFour unknot :=
  unknot_eq_greatCircle ▸ isConnectedSumPosition_greatCircle complexToEuclideanFour

/-- The reversed unknot in `S³` is not in connected-sum position with respect to
`complexToEuclideanFour`. -/
theorem not_isConnectedSumPosition_reverse_unknot :
    ¬ IsConnectedSumPosition complexToEuclideanFour unknot.reverse :=
  unknot_eq_greatCircle ▸ not_isConnectedSumPosition_reverse_greatCircle complexToEuclideanFour

/-- Turning the standard unknot over leaves it unchanged. -/
@[simp]
theorem turnOver_unknot : turnOver complexToEuclideanFour unknot = unknot :=
  unknot_eq_greatCircle ▸ turnOver_greatCircle complexToEuclideanFour

/-- The standard unknot is its own reverse mirror image. -/
@[simp]
theorem reverseMirror_unknot : reverseMirror complexToEuclideanFour unknot = unknot :=
  unknot_eq_greatCircle ▸ reverseMirror_greatCircle complexToEuclideanFour

end Unknot

end PaperLib.SmoothCircleEmbedding

end
