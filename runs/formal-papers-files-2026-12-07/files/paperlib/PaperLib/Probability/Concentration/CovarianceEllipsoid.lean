module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.NumberTheory.DiophantineApproximation.EllipsoidCounting

/-!
# $L^2$-Covariance Ellipsoid Bounds

Provides $L^2$-covariance ellipsoid building blocks for Bohr-set covering by convex generalized
arithmetic progressions (CGAPs), proved unconditionally under standard Lean axioms:
rounding vectors, residuals, robust full rank (`PaperLib.ProbabilityTheory.IsRobustFullRank`),
the `(d + 1) × (d + 1)` covariance matrix (`PaperLib.ProbabilityTheory.covMatrix`),
lattice covolume and `IsZLattice` facts for the integer rounding lattice, and the
$L^2$-covariance ellipsoid determinant, unit-ball ratio, and Lebesgue measure upper bounds
(`PaperLib.ProbabilityTheory.leb_le_of_robustFullRank_covariance`).

## Main definitions

* `PaperLib.ProbabilityTheory.roundingVec`
* `PaperLib.ProbabilityTheory.roundingErrVec`
* `PaperLib.ProbabilityTheory.IsRobustFullRank`
* `PaperLib.ProbabilityTheory.covMatrix`

## Main results

* `PaperLib.ProbabilityTheory.discreteTopology_span_roundingVec`
* `PaperLib.ProbabilityTheory.isZLattice_span_roundingVec`
* `PaperLib.ProbabilityTheory.one_le_covolume_span_roundingVec`
* `PaperLib.ProbabilityTheory.leb_le_of_robustFullRank_covariance`

## References

* T. V. Arak, *On the convergence rate in Kolmogorov's uniform limit theorem. I*,
  Theory Probab. Appl. 26 (1981), 219–239.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Submodule
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Rounding Maps, Robust Full Rank, and $L^2$-Covariance Matrix -/

section CovarianceDefs

/-- Rounding vector `n_z(u) j = round (u * z j)` in `ℤ^d`. -/
@[expose] def roundingVec {d : ℕ} (z : Fin d → ℝ) (u : ℝ) : Fin d → ℤ :=
  fun j ↦ round (u * z j)

/-- Coordinatewise evaluation of `roundingVec`. -/
theorem roundingVec_apply {d : ℕ} (z : Fin d → ℝ) (u : ℝ) (j : Fin d) :
    roundingVec z u j = round (u * z j) := rfl

/-- The rounding vector at `u = 0` vanishes identically. -/
@[simp]
theorem roundingVec_zero {d : ℕ} (z : Fin d → ℝ) : roundingVec z 0 = 0 := by
  ext j; simp [roundingVec]

/-- Rounding residual vector `ε_z(u) j = u * z j - round (u * z j)` in `[-1 / 2, 1 / 2]^d`. -/
@[expose] def roundingErrVec {d : ℕ} (z : Fin d → ℝ) (u : ℝ) : Fin d → ℝ :=
  fun j ↦ u * z j - (roundingVec z u j : ℝ)

/-- Coordinatewise evaluation of `roundingErrVec`. -/
theorem roundingErrVec_apply {d : ℕ} (z : Fin d → ℝ) (u : ℝ) (j : Fin d) :
    roundingErrVec z u j = u * z j - (roundingVec z u j : ℝ) := rfl

/-- The rounding residual vector at `u = 0` vanishes identically. -/
@[simp]
theorem roundingErrVec_zero {d : ℕ} (z : Fin d → ℝ) : roundingErrVec z 0 = 0 := by
  ext j; simp [roundingErrVec]

/-- Each coordinate of `roundingErrVec` has absolute value at most `1 / 2`. -/
theorem abs_roundingErrVec_le_half {d : ℕ} (z : Fin d → ℝ) (u : ℝ) (j : Fin d) :
    |roundingErrVec z u j| ≤ 1 / 2 := by
  simpa only [roundingErrVec_apply, roundingVec_apply] using abs_sub_round (u * z j)

private lemma measurable_round_real : Measurable (round : ℝ → ℤ) := by
  refine measurable_to_countable' fun k ↦ ?_
  let I : Set ℝ := Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
  let B : Set ℝ := {x : ℝ | round x = k} \ I
  have hI_sub : I ⊆ {x : ℝ | round x = k} := fun x hx ↦ by
    by_contra hne
    have h1 : |x - (k : ℝ)| < 1 / 2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have htri := abs_sub_le (round x : ℝ) x (k : ℝ)
    rw [abs_sub_comm (round x : ℝ) x] at htri
    linarith [abs_sub_round x]
  have hB_sub : B ⊆ ({(k : ℝ) - 1 / 2, (k : ℝ) + 1 / 2} : Set ℝ) := fun x hx ↦ by
    have hmem := abs_le.mp (hx.1 ▸ abs_sub_round x)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : x = (k : ℝ) - 1 / 2
    · exact Or.inl h1
    · right; by_contra h2
      exact hx.2 ⟨lt_of_le_of_ne (by linarith [hmem.1]) (Ne.symm h1),
        lt_of_le_of_ne (by linarith [hmem.2]) h2⟩
  have heq : {x : ℝ | round x = k} = I ∪ B := by
    ext x; by_cases hIx : x ∈ I
    · exact ⟨fun _ ↦ Or.inl hIx, fun _ ↦ hI_sub hIx⟩
    · exact ⟨fun hx ↦ Or.inr ⟨hx, hIx⟩, fun h ↦ h.elim (fun hI ↦ absurd hI hIx) (fun hB ↦ hB.1)⟩
  change MeasurableSet {x : ℝ | round x = k}
  rw [heq]
  exact measurableSet_Ioo.union ((Set.finite_singleton _ |>.insert _).subset hB_sub).measurableSet

/-- Measurability of the rounding vector map `u ↦ roundingVec z u`. -/
@[fun_prop]
theorem measurable_roundingVec {d : ℕ} (z : Fin d → ℝ) : Measurable (roundingVec z) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_round_real.comp (measurable_id.mul measurable_const)

/-- Measurability of each coordinate `u ↦ roundingErrVec z u j`. -/
@[fun_prop]
theorem measurable_roundingErrVec_coord {d : ℕ} (z : Fin d → ℝ) (j : Fin d) :
    Measurable fun u : ℝ ↦ roundingErrVec z u j :=
  (measurable_id.mul measurable_const).sub
    (measurable_from_top.comp (measurable_round_real.comp (measurable_id.mul measurable_const)))

/-- `(B, z)` is `ϑ`-robustly full-rank in `ℝ^d` if every proper linear subspace
`H ⊂neq EuclideanSpace ℝ (Fin d)` misses a set `{u ∈ B | n_z(u) ∉ H}` of Lebesgue measure
strictly greater than `ϑ`. -/
@[expose] def IsRobustFullRank {d : ℕ} (B : Set ℝ) (z : Fin d → ℝ) (ϑ : ℝ) : Prop :=
  ∀ H : Submodule ℝ (EuclideanSpace ℝ (Fin d)), H ≠ ⊤ →
    ϑ < volume.real {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H}

private def extErrVec {d : ℕ} (z : Fin d → ℝ) (u : ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)

private lemma measurable_extErrVec_coord {d : ℕ} (z : Fin d → ℝ) (i : Fin (d + 1)) :
    Measurable fun u : ℝ ↦ extErrVec z u i :=
  Fin.cases measurable_id (fun j ↦ by simpa [extErrVec] using measurable_roundingErrVec_coord z j) i

private lemma integrableOn_extErrVec_mul {d : ℕ} {B : Set ℝ} (hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1)
    (z : Fin d → ℝ) (i j : Fin (d + 1)) :
    IntegrableOn (fun u : ℝ ↦ extErrVec z u i * extErrVec z u j) B volume := by
  refine IntegrableOn.mono_set ?_ hB_sub
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_extErrVec_coord z i).mul (measurable_extErrVec_coord z j)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hle : ∀ k : Fin (d + 1), |extErrVec z u k| ≤ 1 := fun k ↦
    Fin.cases (by simpa [extErrVec] using abs_le.mpr hu)
      (fun m ↦ (abs_roundingErrVec_le_half z u m).trans (by norm_num)) k
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [hle i, hle j, abs_nonneg (extErrVec z u i), abs_nonneg (extErrVec z u j)]

/-- The `(d + 1) × (d + 1)` normalized $L^2$-covariance matrix of `(u, ε_z(u))` over `B`. -/
def covMatrix {d : ℕ} (B : Set ℝ) (z : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ (volume.real B)⁻¹ * ∫ u in B, extErrVec z u i * extErrVec z u j

/-- Entrywise formula for `covMatrix B z`. -/
theorem covMatrix_apply {d : ℕ} (B : Set ℝ) (z : Fin d → ℝ) (i j : Fin (d + 1)) :
    covMatrix B z i j = (volume.real B)⁻¹ *
      ∫ u in B, Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u) i *
        Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u) j := by
  unfold covMatrix extErrVec; rfl

/-- The covariance matrix `covMatrix B z` is symmetric. -/
theorem covMatrix_isSymm {d : ℕ} (B : Set ℝ) (z : Fin d → ℝ) : (covMatrix B z).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, covMatrix_apply]
  exact congrArg ((volume.real B)⁻¹ * ·) (integral_congr_ae (ae_of_all _ fun u ↦ mul_comm _ _))

/-- Quadratic-form identity for `covMatrix B z` as a normalized integral of squared inner
products. -/
theorem dotProduct_covMatrix_mulVec {d : ℕ} {B : Set ℝ} (hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1)
    (z : Fin d → ℝ) (w : Fin (d + 1) → ℝ) :
    w ⬝ᵥ Matrix.mulVec (covMatrix B z) w = (volume.real B)⁻¹ *
      ∫ u in B, (w ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2 := by
  have hint : ∀ i j : Fin (d + 1),
      IntegrableOn (fun u : ℝ ↦ w i * w j * (extErrVec z u i * extErrVec z u j)) B volume :=
    fun i j ↦ (integrableOn_extErrVec_mul hB_sub z i j).const_mul (w i * w j)
  simp_rw [show ∀ u : ℝ, (w ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2 =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), w i * w j * (extErrVec z u i * extErrVec z u j)
    from fun u ↦ by
      rw [sq, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [extErrVec]; ring]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint _ j, integral_const_mul, Finset.mul_sum]
  rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [covMatrix_apply, extErrVec]; ring

end CovarianceDefs

/-! ### 3. Rounding Lattice, Schur Complement, Hadamard, and Spectral Ellipsoid Helpers -/

section LatticeAndMatrixHelpers

/-- The `ℤ`-span of `{roundingVec z u : u ∈ B}` is a sublattice of `ℤ^d`. -/
theorem span_roundingVec_le_euclideanColLattice_one {d : ℕ} (B : Set ℝ) (z : Fin d → ℝ) :
    Submodule.span ℤ (Set.range fun u : B ↦
        WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ))) ≤
      (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice := by
  refine Submodule.span_le.mpr ?_; rintro _ ⟨u, rfl⟩
  rw [SetLike.mem_coe, Matrix.mem_euclideanColLattice_iff]
  exact ⟨roundingVec z u.1, by ext j; simp⟩

/-- The `ℤ`-span of `{roundingVec z u : u ∈ B}` carries the discrete topology. -/
theorem discreteTopology_span_roundingVec {d : ℕ} (B : Set ℝ) (z : Fin d → ℝ) :
    DiscreteTopology (Submodule.span ℤ (Set.range fun u : B ↦
      WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ)))) := by
  let L := Submodule.span ℤ (Set.range fun u : B ↦
    WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ)))
  let L₁ := (1 : Matrix (Fin d) (Fin d) ℝ).euclideanColLattice
  have : DiscreteTopology L₁ := Matrix.discreteTopology_euclideanColLattice (by simp)
  let f : L → L₁ := Set.inclusion (span_roundingVec_le_euclideanColLattice_one B z)
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  rw [← show f ⁻¹' {f x} = {x} from by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
    exact ⟨fun h ↦ Subtype.ext (congrArg (fun w : L₁ ↦ (w : EuclideanSpace ℝ (Fin d))) h),
      fun h ↦ by rw [h]⟩]
  exact (isOpen_discrete {f x}).preimage (continuous_subtype_val.subtype_mk _)

/-- Under `IsRobustFullRank`, the `ℤ`-span of `{roundingVec z u : u ∈ B}` is a full-rank
`ℤ`-lattice in `ℝ^d`. -/
theorem isZLattice_span_roundingVec {d : ℕ} {B : Set ℝ} {z : Fin d → ℝ} {ϑ : ℝ}
    (hϑ : 0 ≤ ϑ) (hfull : IsRobustFullRank B z ϑ)
    [DiscreteTopology (Submodule.span ℤ (Set.range fun u : B ↦
      WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ))))] :
    IsZLattice ℝ (Submodule.span ℤ (Set.range fun u : B ↦
      WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ)))) := by
  refine ⟨?_⟩; by_contra htop
  let L := Submodule.span ℤ (Set.range fun u : B ↦
    WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ)))
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (L : Set _)
  have hpos : 0 < volume.real {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H} :=
    hϑ.trans_lt (hfull H htop)
  obtain ⟨u, huB, huH⟩ :
      ({u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  exact huH (Submodule.subset_span (Submodule.subset_span ⟨⟨u, huB⟩, rfl⟩))

/-- The covolume of the `ℤ`-span of `{roundingVec z u : u ∈ B}` is at least `1`. -/
theorem one_le_covolume_span_roundingVec {d : ℕ} {B : Set ℝ} {z : Fin d → ℝ} {ϑ : ℝ}
    (hϑ : 0 ≤ ϑ) (hfull : IsRobustFullRank B z ϑ) :
    1 ≤ ZLattice.covolume (Submodule.span ℤ (Set.range fun u : B ↦
      WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ)))) volume := by
  have := discreteTopology_span_roundingVec B z; have := isZLattice_span_roundingVec hϑ hfull
  exact PaperLib.ZLattice.one_le_covolume_of_le_euclideanColLattice_one _
    (span_roundingVec_le_euclideanColLattice_one B z)

private lemma finsupp_quad_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (xf : Fin n →₀ ℝ) :
    (xf.sum fun i xi ↦ xf.sum fun j xj ↦ star xi * M i j * xj) =
      (xf : Fin n → ℝ) ⬝ᵥ Matrix.mulVec M xf := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hinner : ∀ i : Fin n, (xf.sum fun j xj ↦ star (xf i) * M i j * xj) =
      xf i * Matrix.mulVec M xf i := fun i ↦ by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change xf i * M i j * xf j = xf i * (M i j * xf j); ring
  simp_rw [hinner]; rfl

private lemma posDef_dotProduct_mulVec_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ Matrix.mulVec M x := by
  let xf : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm x
  have hxf_ne : xf ≠ 0 := fun h ↦ hx (by ext i; simpa [xf] using DFunLike.congr_fun h i)
  have hpos := hM.2 hxf_ne
  rwa [finsupp_quad_eq] at hpos

private lemma posDef_of_isHermitian_dotProduct {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hH : M.IsHermitian) (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Matrix.mulVec M x) :
    M.PosDef := by
  refine ⟨hH, fun xf hxf ↦ ?_⟩
  rw [finsupp_quad_eq]
  exact hpos xf fun h ↦ hxf (by ext i; exact congrFun h i)

private lemma posDef_diag_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (i : Fin n) : 0 < M i i := by
  have hpos := posDef_dotProduct_mulVec_pos hM
    (fun h ↦ by have h0 := congrFun h i; simp at h0 : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0)
  rw [dotProduct, Finset.sum_eq_single i (fun _ _ hk ↦ by simp [hk])
    (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul, Matrix.mulVec,
    dotProduct, Finset.sum_eq_single i (fun _ _ hk ↦ by simp [hk])
    (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one] at hpos
  exact hpos

private def schurVec {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  fun i ↦ M i.succ 0

private def schurSub {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m +
    1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ M i.succ j.succ

private def schurComp {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m +
    1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  schurSub M - (M 0 0)⁻¹ • Matrix.vecMulVec (schurVec M) (schurVec M)

private lemma dotProduct_cons_eq_schur {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.IsHermitian) (ha : M 0 0 ≠ 0) (t : ℝ) (y : Fin m → ℝ) :
    Fin.cons (α := fun _ ↦ ℝ) t y ⬝ᵥ Matrix.mulVec M (Fin.cons (α := fun _ ↦ ℝ) t y) =
      M 0 0 * (t + (M 0 0)⁻¹ * (schurVec M ⬝ᵥ y)) ^ 2 +
        y ⬝ᵥ Matrix.mulVec (schurComp M) y := by
  have hsym : ∀ i : Fin m, M 0 i.succ = schurVec M i := fun i ↦ by
    simpa [schurVec] using (congrFun (congrFun hM.eq 0) i.succ).symm
  have h1 : Fin.cons (α := fun _ ↦ ℝ) t y ⬝ᵥ Matrix.mulVec M (Fin.cons (α := fun _ ↦ ℝ) t y) =
      M 0 0 * t ^ 2 + 2 * t * (schurVec M ⬝ᵥ y) + y ⬝ᵥ Matrix.mulVec (schurSub M) y := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have h0 : ∑ i : Fin m, M 0 i.succ * y i = schurVec M ⬝ᵥ y := by
      rw [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsym i]
    have h0t : ∑ i : Fin m, y i * (M i.succ 0 * t + ∑ j : Fin m, M i.succ j.succ * y j) =
        t * (schurVec M ⬝ᵥ y) + y ⬝ᵥ Matrix.mulVec (schurSub M) y := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      rw [dotProduct,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [schurVec]; ring
    rw [h0, h0t]; simp only [dotProduct, Matrix.mulVec]; ring
  have h2 : y ⬝ᵥ Matrix.mulVec ((M 0 0)⁻¹ • Matrix.vecMulVec (schurVec M) (schurVec M)) y =
      (M 0 0)⁻¹ * (schurVec M ⬝ᵥ y) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hvm : Matrix.mulVec (Matrix.vecMulVec (schurVec M) (schurVec M)) y =
        (schurVec M ⬝ᵥ y) • schurVec M := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hvm, dotProduct_smul, smul_eq_mul, dotProduct_comm y (schurVec M), sq]
  rw [h1, schurComp, Matrix.sub_mulVec, dotProduct_sub, h2]; field_simp [ha]; ring

private lemma posDef_schurComp {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.PosDef) : (schurComp M).PosDef := by
  have ha : 0 < M 0 0 := posDef_diag_pos hM 0
  refine posDef_of_isHermitian_dotProduct ?_ ?_
  · ext i j
    simp only [schurComp, schurSub, schurVec, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_trivial]
    have h := congrFun (congrFun hM.isHermitian.eq i.succ) j.succ
    simp only [Matrix.conjTranspose_apply, star_trivial] at h; rw [h]; ring
  · intro y hy; let t : ℝ := -(M 0 0)⁻¹ * (schurVec M ⬝ᵥ y)
    have hcons_ne : Fin.cons (α := fun _ ↦ ℝ) t y ≠ 0 :=
      fun h ↦ hy (by ext i; simpa using congrFun h i.succ)
    have hpos := posDef_dotProduct_mulVec_pos hM hcons_ne
    rw [dotProduct_cons_eq_schur hM.isHermitian ha.ne' t y,
      show t + (M 0 0)⁻¹ * (schurVec M ⬝ᵥ y) = 0 from by dsimp [t]; ring,
      zero_pow two_ne_zero, mul_zero, zero_add] at hpos; exact hpos

private lemma det_eq_mul_schurComp {m : ℕ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hM : M.IsHermitian) (ha : M 0 0 ≠ 0) : M.det = M 0 0 * (schurComp M).det := by
  have hsym : ∀ j : Fin m, M 0 j.succ = schurVec M j := fun j ↦ by
    simpa [schurVec] using (congrFun (congrFun hM.eq 0) j.succ).symm
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦ (if i = j then 1 else 0) - if i ≠ 0 ∧ j = 0 then (M 0 0)⁻¹ * M i 0 else 0
  have hL_tri : (Matrix.transpose L).BlockTriangular id := fun i j hij ↦ by
    have hij' : j < i := hij
    have hi0 : i ≠ 0 := fun h ↦ by subst h; exact Nat.not_lt_zero _ hij'
    simp [L, hij'.ne, hi0]
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hL_tri]
    exact Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = 0 <;> simp [L, hi]
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (Fin.cases (fun j ↦ M 0 j)
    (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ schurComp M i j)))
  have hLM : L * M = R := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]; refine Fin.cases ?_ (fun i' ↦ ?_) i
    · have h0s : ∀ k : Fin m, L 0 k.succ = 0 := fun k ↦ by simp [L, (Fin.succ_ne_zero k).symm]
      simp [L, R, h0s]
    · have his : ∀ k : Fin m, L i'.succ k.succ = if i' = k then 1 else 0 := fun k ↦ by
        simp [L, Fin.succ_inj]
      rw [show L i'.succ 0 = -(M 0 0)⁻¹ * M i'.succ 0 by simp [L]]; simp_rw [his]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [Finset.sum_eq_single i' (fun k _ hk ↦ by simp [hk.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul, R, Matrix.of_apply, Fin.cases_succ, Fin.cons_zero]
        field_simp [ha]; ring
      · rw [Finset.sum_eq_single i' (fun k _ hk ↦ by simp [hk.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul, R, Matrix.of_apply, Fin.cases_succ, Fin.cons_succ,
          schurComp, schurSub, schurVec, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul]; rw [hsym j']; dsimp [schurVec]; ring
  rw [← show (L * M).det = M.det by rw [Matrix.det_mul, hL_det, one_mul],
    hLM, Matrix.det_succ_column_zero, Fin.sum_univ_succ,
    show ∑ i : Fin m, (-1 : ℝ) ^ (i.succ : ℕ) * R i.succ 0 *
      (R.submatrix i.succ.succAbove Fin.succ).det = 0 from Finset.sum_eq_zero fun i _ ↦ by simp [R],
    add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, R, Fin.cases_zero, Matrix.of_apply,
    Fin.succAbove_zero]; congr 1

private lemma posDef_det_le_prod_diag :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}, M.PosDef → M.det ≤ ∏ i : Fin n, M i i
  | 0, _, _ => by simp
  | m + 1, M, hM => by
    have ha : 0 < M 0 0 := posDef_diag_pos hM 0
    have hS : (schurComp M).PosDef := posDef_schurComp hM
    rw [det_eq_mul_schurComp hM.isHermitian ha.ne', Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left ((posDef_det_le_prod_diag hS).trans (Finset.prod_le_prod₀
      (fun i _ ↦ (posDef_diag_pos hS i).le) fun i _ ↦ by
        simp only [schurComp, schurSub, schurVec, Matrix.sub_apply, Matrix.of_apply,
          Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        linarith [mul_nonneg (inv_nonneg.mpr ha.le) (mul_self_nonneg (M i.succ 0))])) ha.le

private lemma spectrum_ellipsoid_equiv_and_vol {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) {r : ℝ} (hr : 0 < r) :
    ∃ T : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ v : EuclideanSpace ℝ (Fin m),
        ‖T v‖ ≤ 1 ↔ WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v) ≤ r ^ 2) ∧
      volume.real {v : EuclideanSpace ℝ (Fin m) |
          WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v) ≤ r ^ 2} =
        r ^ m * volume.real (ConvexBody.euclideanUnitBall m :
          Set (EuclideanSpace ℝ (Fin m))) / Real.sqrt M.det := by
  let hH := hM.isHermitian; let b := hH.eigenvectorBasis; let μ := hH.eigenvalues
  have hμ_pos : ∀ i : Fin m, 0 < μ i := hM.eigenvalues_pos
  let D : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (Real.sqrt (μ i) / r) * x i)
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (r / Real.sqrt (μ i)) * x i)
      left_inv := fun x ↦ by
        ext i; have hs := (Real.sqrt_pos.mpr (hμ_pos i)).ne'; field_simp [hs, hr.ne']
      right_inv := fun x ↦ by
        ext i; have hs := (Real.sqrt_pos.mpr (hμ_pos i)).ne'; field_simp [hs, hr.ne']
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] }
  let T := b.repr.toLinearEquiv.trans (D.trans b.repr.symm.toLinearEquiv)
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin m),
      ‖T v‖ ^ 2 = (1 / r ^ 2) * (WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v)) := fun v ↦ by
    have hT_norm : ‖T v‖ ^ 2 = ∑ i : Fin m, (Real.sqrt (μ i) / r * b.repr v i) ^ 2 := by
      rw [show ‖T v‖ = ‖D (b.repr v)‖ from b.repr.symm.norm_map _, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
    have hspectral : Matrix.mulVec M (WithLp.ofLp v) =
        WithLp.ofLp (∑ i : Fin m, (μ i * b.repr v i) • b i) :=
      calc Matrix.mulVec M (WithLp.ofLp v)
          = Matrix.mulVec M (WithLp.ofLp (∑ i : Fin m, b.repr v i • b i)) := by
              congr 1; exact congrArg WithLp.ofLp (b.sum_repr v).symm
        _ = Matrix.mulVec M (∑ i : Fin m, b.repr v i • WithLp.ofLp (b i)) := by simp
        _ = ∑ i : Fin m, b.repr v i • Matrix.mulVec M (WithLp.ofLp (b i)) := by
              simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = ∑ i : Fin m, (μ i * b.repr v i) • WithLp.ofLp (b i) := Finset.sum_congr rfl fun i _ ↦ by
              rw [hH.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
        _ = WithLp.ofLp (∑ i : Fin m, (μ i * b.repr v i) • b i) := by simp
    have hquad : WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v) =
        ∑ i : Fin m, μ i * (b.repr v i) ^ 2 := by
      rw [hspectral, ← star_trivial (WithLp.ofLp _), dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_right, b.repr_apply_apply, real_inner_comm (b i) v]; ring
    rw [hT_norm, hquad, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_pow, div_pow, Real.sq_sqrt (hμ_pos i).le]; ring
  have hiff : ∀ v : EuclideanSpace ℝ (Fin m),
      ‖T v‖ ≤ 1 ↔ WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v) ≤ r ^ 2 := fun v ↦ by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg (T v)) zero_le_one two_ne_zero,
      hnorm_sq v, one_pow, one_div, inv_mul_le_iff₀ (sq_pos_of_pos hr), mul_one]
  refine ⟨T, hiff, ?_⟩
  have hdet_T : LinearMap.det T.toLinearMap = Real.sqrt M.det / r ^ m := by
    have h1 : LinearMap.det b.repr.symm.toLinearEquiv.toLinearMap *
        LinearMap.det b.repr.toLinearEquiv.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, show b.repr.symm.toLinearEquiv.toLinearMap ∘ₗ
          b.repr.toLinearEquiv.toLinearMap = LinearMap.id from by ext x; simp, LinearMap.det_id]
    have hdet_conj : LinearMap.det T.toLinearMap = LinearMap.det D.toLinearMap := by
      rw [show T.toLinearMap = b.repr.symm.toLinearEquiv.toLinearMap ∘ₗ D.toLinearMap ∘ₗ
          b.repr.toLinearEquiv.toLinearMap from rfl, LinearMap.det_comp, LinearMap.det_comp,
        mul_comm (LinearMap.det D.toLinearMap) _, ← mul_assoc, h1, one_mul]
    have hdet_D : LinearMap.det D.toLinearMap = ∏ i : Fin m, (Real.sqrt (μ i) / r) := by
      let e := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      rw [← LinearMap.det_toMatrix e D.toLinearMap, show LinearMap.toMatrix e e D.toLinearMap =
        Matrix.diagonal (fun i ↦ Real.sqrt (μ i) / r) from by
          ext i j; simp [LinearMap.toMatrix_apply, D, e, Matrix.diagonal_apply],
            Matrix.det_diagonal]
    have hsq_prod : (∏ i : Fin m, Real.sqrt (μ i)) ^ 2 = ∏ i : Fin m, μ i := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt (hμ_pos i).le
    have hdetM : M.det = ∏ i : Fin m, μ i := by
      simpa [μ] using hH.det_eq_prod_eigenvalues
    rw [hdet_conj, hdet_D, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hdetM, ← hsq_prod,
      Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _)]
  have himg : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 =
      T.toLinearMap '' {v : EuclideanSpace ℝ (Fin m) |
        WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v) ≤ r ^ 2} := by
    ext y; constructor
    · intro hy; rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact ⟨T.symm y, (hiff (T.symm y)).mp (by rwa [T.apply_symm_apply]), T.apply_symm_apply y⟩
    · rintro ⟨v, hv, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]; exact (hiff v).mpr hv
  have hvol_rel : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) =
      |LinearMap.det T.toLinearMap| * volume.real {v : EuclideanSpace ℝ (Fin m) |
        WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v) ≤ r ^ 2} := by
    rw [Measure.real, himg, Measure.addHaar_image_linearMap volume T.toLinearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  rw [ConvexBody.coe_euclideanUnitBall, hvol_rel, abs_of_pos (hdet_T ▸
    div_pos (Real.sqrt_pos.mpr hM.det_pos) (pow_pos hr m)), hdet_T]
  field_simp [(Real.sqrt_pos.mpr hM.det_pos).ne', hr.ne']

end LatticeAndMatrixHelpers

/-! ### 4. $L^2$-Covariance Ellipsoid Volume and Covolume Bound -/

section CovarianceEllipsoidMain

private lemma posDef_inv_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹.PosDef := by
  have hdet : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hinv_symm : M⁻¹.IsHermitian := by
    ext i j; have h1 := congrFun (congrFun (Matrix.transpose_nonsing_inv M).symm i) j
    have hT : Matrix.transpose M = M := hM.isHermitian
    simpa [Matrix.conjTranspose, hT] using h1.symm
  refine posDef_of_isHermitian_dotProduct hinv_symm fun y hy ↦ ?_
  let x : Fin n → ℝ := Matrix.mulVec M⁻¹ y
  have hx : x ≠ 0 := fun h0 ↦ hy (by
    calc y = Matrix.mulVec (M * M⁻¹) y := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      _ = Matrix.mulVec M x := (Matrix.mulVec_mulVec y M M⁻¹).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero])
  have hMx : Matrix.mulVec M x = y := by
    dsimp only [x]; rw [Matrix.mulVec_mulVec y M M⁻¹, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  simpa only [hMx, dotProduct_comm] using posDef_dotProduct_mulVec_pos hM hx

private lemma ellipsoid_isCompact_convex_symm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {r : ℝ}
    (T : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hT : ∀ v : EuclideanSpace ℝ (Fin m),
      ‖T v‖ ≤ 1 ↔ WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v) ≤ r ^ 2) :
    let E : Set (EuclideanSpace ℝ (Fin m)) :=
      {v | WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v) ≤ r ^ 2}
    IsCompact E ∧ Convex ℝ E ∧ (∀ v ∈ E, -v ∈ E) := by
  intro E; let Tc := T.toContinuousLinearEquiv
  have hE_eq : E = Tc ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    ext v; simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right]
    exact (hT v).symm
  refine ⟨hE_eq ▸ Tc.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 1),
    hE_eq ▸ (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).linear_preimage T.toLinearMap,
    fun v hv ↦ by
      have hv' : WithLp.ofLp v ⬝ᵥ Matrix.mulVec M (WithLp.ofLp v) ≤ r ^ 2 := hv
      change WithLp.ofLp (-v) ⬝ᵥ Matrix.mulVec M (WithLp.ofLp (-v)) ≤ r ^ 2
      simpa [WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] using hv'⟩

private lemma covMatrix_posDef {d : ℕ} {B : Set ℝ} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1) (hB_pos : 0 < volume.real B)
    (z : Fin d → ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) (hfull : IsRobustFullRank B z ϑ) :
    (covMatrix B z).PosDef := by
  refine posDef_of_isHermitian_dotProduct (covMatrix_isSymm B z) fun w hw ↦ ?_
  rw [dotProduct_covMatrix_mulVec hB_sub z w]
  have hnn : 0 ≤ (volume.real B)⁻¹ *
      ∫ u in B, (w ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hB_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  refine lt_of_le_of_ne hnn (Ne.symm fun heq ↦ ?_)
  have hint_zero : ∫ u in B, (w ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2 = 0 :=
    (mul_eq_zero.mp heq).resolve_left (inv_ne_zero hB_pos.ne')
  have hint_on : IntegrableOn
      (fun u : ℝ ↦ (w ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2) B volume := by
    have hsum : (fun u : ℝ ↦ (w ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u)) ^ 2) =
        fun u ↦ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          w i * w j * (extErrVec z u i * extErrVec z u j) := funext fun u ↦ by
      rw [sq, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [extErrVec]; ring
    rw [hsum]; exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrableOn_extErrVec_mul hB_sub z i j).const_mul (w i * w j)
  have hae : ∀ᵐ u ∂(volume.restrict B),
      w ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u) = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint_on).mp hint_zero] with u hu; exact sq_eq_zero_iff.mp hu
  let α₀ : ℝ := w 0; let q : Fin d → ℝ := fun j ↦ w j.succ; let a : ℝ := α₀ + q ⬝ᵥ z
  have hae_aff : ∀ᵐ u ∂(volume.restrict B),
      a * u - ∑ j : Fin d, q j * (roundingVec z u j : ℝ) = 0 := by
    filter_upwards [hae] with u hu
    have hdecomp : w ⬝ᵥ Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u) =
        a * u - ∑ j : Fin d, q j * (roundingVec z u j : ℝ) := by
      rw [dotProduct, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, roundingErrVec_apply, α₀, q, a, dotProduct,
        mul_sub, Finset.sum_sub_distrib]
      rw [add_mul, Finset.sum_mul, ← add_sub_assoc,
        Finset.sum_congr rfl fun _ _ ↦ show w _ * (u * z _) = w _ * z _ * u by ring]
    rwa [← hdecomp]
  have ha_zero : a = 0 := by
    by_contra ha_ne
    have hpos_n : ∃ n₀ : Fin d → ℤ, 0 < volume {u ∈ B | roundingVec z u = n₀} := by
      by_contra! hzero
      have hcov : B ⊆ ⋃ n : Fin d → ℤ, {u ∈ B | roundingVec z u = n} := fun u hu ↦
        Set.mem_iUnion.mpr ⟨roundingVec z u, hu, rfl⟩
      have hnull : volume B = 0 := le_antisymm ((measure_mono hcov).trans
        (measure_iUnion_null fun n ↦ le_antisymm (hzero n) bot_le).le) bot_le
      have : volume.real B = 0 := by simp [Measure.real, hnull]
      linarith
    obtain ⟨n₀, hn₀⟩ := hpos_n; let B₀ : Set ℝ := {u ∈ B | roundingVec z u = n₀}
    have hB₀_meas : MeasurableSet B₀ :=
      hB_meas.inter ((measurable_roundingVec z) (measurableSet_singleton n₀))
    have hae_B₀ : ∀ᵐ u ∂(volume.restrict B₀), a * u - ∑ j : Fin d, q j * (n₀ j : ℝ) = 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono (fun _ (h : _ ∈ B₀) ↦ h.1) le_rfl) hae_aff,
        ae_restrict_mem hB₀_meas] with u hu huB₀; rwa [huB₀.2] at hu
    let c₀ : ℝ := (∑ j : Fin d, q j * (n₀ j : ℝ)) / a
    have hnull2 : volume ({u | a * u - ∑ j : Fin d, q j * (n₀ j : ℝ) ≠ 0} ∩ B₀) = 0 := by
      rw [← Measure.restrict_apply₀' hB₀_meas.nullMeasurableSet]; exact ae_iff.mp hae_B₀
    have hB₀_eq : B₀ ⊆ {c₀} ∪ ({u | a * u - ∑ j : Fin d, q j * (n₀ j : ℝ) ≠ 0} ∩ B₀) :=
      fun u hu ↦ by_cases (fun h0 : a * u - ∑ j : Fin d, q j * (n₀ j : ℝ) = 0 ↦ Or.inl (by
        simp only [Set.mem_singleton_iff, c₀]; field_simp [ha_ne]; linarith)) (fun h0 ↦ Or.inr ⟨h0,
          hu⟩)
    exact hn₀.ne' (le_antisymm ((measure_mono hB₀_eq).trans
      ((measure_union_le _ _).trans (by simp [hnull2]))) bot_le)
  have hq_zero : q = 0 := by
    by_contra hq_ne; let qE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 q
    have hqE_ne : qE ≠ 0 := fun h ↦ hq_ne (funext fun j ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) h)
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker (innerSL ℝ qE).toLinearMap
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have hmem : qE ∈ H := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem; change inner ℝ qE qE = 0 at hmem
      rw [real_inner_self_eq_norm_sq] at hmem
      exact hqE_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hmem))
    have hS_sub : {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H} ⊆
        {u | a * u - ∑ j : Fin d, q j * (roundingVec z u j : ℝ) ≠ 0} ∩ B :=
      fun u ⟨huB, huH⟩ ↦ ⟨by
        change a * u - ∑ j : Fin d, q j * (roundingVec z u j : ℝ) ≠ 0
        rw [ha_zero, zero_mul, zero_sub, neg_ne_zero]; intro h0; apply huH
        rw [LinearMap.mem_ker]; change inner ℝ qE (WithLp.toLp 2 (fun j ↦ _)) = 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simpa [qE, dotProduct, mul_comm] using h0, huB⟩
    have hnull_S : volume {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H} = 0 :=
      le_antisymm ((measure_mono hS_sub).trans (by
        rw [← Measure.restrict_apply₀' hB_meas.nullMeasurableSet]
        exact (ae_iff.mp hae_aff).le)) bot_le
    have hvr : volume.real {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H} = 0 := by
      rw [Measure.real, hnull_S, ENNReal.toReal_zero]
    linarith [hfull H hH_ne]
  refine hw (by
    ext i; refine Fin.cases ?_ (fun j ↦ congrFun hq_zero j) i
    simpa [a, hq_zero] using ha_zero)

private lemma covMatrix_det_le {d : ℕ} {B : Set ℝ} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1) (hB_pos : 0 < volume.real B) (z : Fin d → ℝ)
    (hM_posDef : (covMatrix B z).PosDef) {η₁ : ℝ}
    (hη₁ : ∀ j : Fin d, (volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2 ≤ η₁) :
    (covMatrix B z).det ≤ η₁ ^ d := by
  have hhad := posDef_det_le_prod_diag hM_posDef
  have h00_le : covMatrix B z 0 0 ≤ 1 := by
    simp only [covMatrix_apply, Fin.cons_zero]
    have hB_fin : volume B ≠ ⊤ := (lt_of_le_of_lt (measure_mono hB_sub)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hint_le : ∫ u in B, u * u ≤ ∫ _ in B, (1 : ℝ) :=
      setIntegral_mono_on (integrableOn_extErrVec_mul hB_sub z 0 0) (integrableOn_const hB_fin)
        hB_meas fun u hu ↦ by have := abs_le.mpr (hB_sub hu); nlinarith [abs_nonneg u, sq_abs u]
    rw [setIntegral_const, smul_eq_mul, mul_one] at hint_le
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hB_pos.le)).trans_eq
      (inv_mul_cancel₀ hB_pos.ne')
  have hj_nn : ∀ j : Fin d, 0 ≤ covMatrix B z j.succ j.succ := fun j ↦
    (posDef_diag_pos hM_posDef j.succ).le
  rw [Fin.prod_univ_succ] at hhad
  have hprod_le : ∏ j : Fin d, covMatrix B z j.succ j.succ ≤ η₁ ^ d := by
    have hle : ∏ j ∈ (Finset.univ : Finset (Fin d)), covMatrix B z j.succ j.succ ≤
        ∏ _j ∈ (Finset.univ : Finset (Fin d)), η₁ :=
      Finset.prod_le_prod₀ (fun j _ ↦ hj_nn j) fun j _ ↦ by
        simpa only [covMatrix_apply, Fin.cons_succ, ← sq] using hη₁ j
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle
  exact hhad.trans (by
    simpa using mul_le_mul h00_le hprod_le (Finset.prod_nonneg fun j _ ↦ hj_nn j) zero_le_one)

private lemma extErrVec_quad_sum_eq {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (z : Fin d → ℝ) :
    (fun u : ℝ ↦ extErrVec z u ⬝ᵥ Matrix.mulVec M (extErrVec z u)) =
      fun u ↦ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        M i j * (extErrVec z u i * extErrVec z u j) := by
  ext u; rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma covMatrix_trace_inv {d : ℕ} {B : Set ℝ} (hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1)
    (z : Fin d → ℝ) (hM_posDef : (covMatrix B z).PosDef) :
    (volume.real B)⁻¹ *
      ∫ u in B, extErrVec z u ⬝ᵥ Matrix.mulVec (covMatrix B z)⁻¹ (extErrVec z u) =
      (d : ℝ) + 1 := by
  let M := covMatrix B z; have hunit : IsUnit M.det := hM_posDef.det_pos.ne'.isUnit
  have hint : ∀ i j : Fin (d + 1),
      IntegrableOn (fun u : ℝ ↦ M⁻¹ i j * (extErrVec z u i * extErrVec z u j)) B volume :=
    fun i j ↦ (integrableOn_extErrVec_mul hB_sub z i j).const_mul (M⁻¹ i j)
  change (volume.real B)⁻¹ * ∫ u in B, extErrVec z u ⬝ᵥ Matrix.mulVec M⁻¹ (extErrVec z u) =
    (d : ℝ) + 1
  rw [extErrVec_quad_sum_eq M⁻¹ z,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint _ j, integral_const_mul, Finset.mul_sum]
  have hsym : ∀ i j : Fin (d + 1), M i j = M j i := fun i j ↦
    ((covMatrix_isSymm B z).apply i j).symm
  have hprod : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (volume.real B)⁻¹ *
        (M⁻¹ i j * ∫ u in B, extErrVec z u i * extErrVec z u j) =
      ∑ i : Fin (d + 1), (M⁻¹ * M) i i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcov : (volume.real B)⁻¹ * ∫ u in B, extErrVec z u i * extErrVec z u j = M i j := rfl
    rw [show (volume.real B)⁻¹ * (M⁻¹ i j * ∫ u in B, extErrVec z u i * extErrVec z u j) =
        M⁻¹ i j * ((volume.real B)⁻¹ * ∫ u in B, extErrVec z u i * extErrVec z u j) by ring,
      hcov, hsym i j]
  rw [hprod, Matrix.nonsing_inv_mul _ hunit,
    Finset.sum_congr rfl fun i _ ↦ Matrix.one_apply_eq i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; rfl

private lemma eucSuccSplit_measurePreserving (d : ℕ) :
    MeasurePreserving (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (v 0, WithLp.toLp 2 (fun j : Fin d ↦ v j.succ))) volume volume := by
  have heq : (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (v 0, WithLp.toLp 2 (fun j : Fin d ↦ v j.succ))) =
      (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0) ∘
        (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm := by
    ext v <;> [rfl; simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]]
  rw [heq]
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm).comp
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))))

private lemma shear_ellipsoid_covol_bound {d : ℕ} (hd : 1 ≤ d) {B B' : Set ℝ}
    (hB'_sub : B' ⊆ B) (hB'_gt : (1 / 2 : ℝ) * volume.real B < volume.real B')
    (z : Fin d → ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) (hfull : IsRobustFullRank B z ϑ)
    (hB'_full : IsRobustFullRank B' z (ϑ / 2))
    (hM_posDef : (covMatrix B z).PosDef) {c : ℝ} (hc_pos : 0 < c)
    (hB'_mem : ∀ u ∈ B', extErrVec z u ⬝ᵥ Matrix.mulVec (covMatrix B z)⁻¹ (extErrVec z u) ≤ c ^ 2) :
    let Λ := Submodule.span ℤ (Set.range fun u : B ↦
      WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ)))
    volume.real B ≤
      2 * ((d : ℝ) + 1) * (1 + Real.sqrt d / 2) ^ d * c ^ (d + 1) *
        volume.real (ConvexBody.euclideanUnitBall (d + 1) :
          Set (EuclideanSpace ℝ (Fin (d + 1)))) *
        Real.sqrt (covMatrix B z).det / ZLattice.covolume Λ volume := by
  intro Λ; let M_cov := covMatrix B z
  have hMinv_posDef : M_cov⁻¹.PosDef := posDef_inv_of_posDef hM_posDef
  let Λ' := Submodule.span ℤ (Set.range fun u : B' ↦
    WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ)))
  have hΛ_disc := discreteTopology_span_roundingVec B z; have hΛ_lat :=
    isZLattice_span_roundingVec hϑ.le hfull
  have hΛ'_disc := discreteTopology_span_roundingVec B' z
  have hΛ'_lat := isZLattice_span_roundingVec (by positivity) hB'_full
  have hcov_le : ZLattice.covolume Λ volume ≤ ZLattice.covolume Λ' volume :=
    PaperLib.ZLattice.covolume_sublattice_ge Λ' Λ (Submodule.span_le.mpr
      (by rintro _ ⟨⟨u, hu⟩, rfl⟩; exact Submodule.subset_span ⟨⟨u, hB'_sub hu⟩, rfl⟩))
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  obtain ⟨T_E, hT_E_iff, hE_vol⟩ := spectrum_ellipsoid_equiv_and_vol hMinv_posDef hc_pos
  let E : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    {v | WithLp.ofLp v ⬝ᵥ Matrix.mulVec M_cov⁻¹ (WithLp.ofLp v) ≤ c ^ 2}
  obtain ⟨hE_compact, hE_conv, hE_symm⟩ := ellipsoid_isCompact_convex_symm T_E hT_E_iff
  let Φ_split : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun v ↦ (v 0, WithLp.toLp 2 (fun j : Fin d ↦ v j.succ))
      invFun := fun p ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.1 (WithLp.ofLp p.2))
      left_inv := fun v ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun r x ↦ by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ Fin.cases continuous_fst (fun j ↦ ((continuous_apply j).comp
          (EuclideanSpace.equiv (Fin d) ℝ).continuous).comp continuous_snd) i) }
  let Ψ_shear : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun p ↦ (p.1, WithLp.toLp 2 (fun j : Fin d ↦ p.1 * z j) - p.2)
      invFun := fun p ↦ (p.1, WithLp.toLp 2 (fun j : Fin d ↦ p.1 * z j) - p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp [add_mul]; ring
      map_smul' := fun r x ↦ by ext <;> simp [mul_assoc, mul_sub]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let L_tot := Φ_split.trans Ψ_shear; let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := L_tot '' E
  have hK_compact : IsCompact K := hE_compact.image L_tot.continuous
  have hK_conv : Convex ℝ K := hE_conv.linear_image L_tot.toLinearMap
  have hK_symm : ∀ p ∈ K, -p ∈ K := fun p ⟨v, hv, h⟩ ↦ h ▸ ⟨-v, hE_symm v hv, map_neg L_tot v⟩
  have hK_vol : volume.real K = c ^ (d + 1) * volume.real (ConvexBody.euclideanUnitBall (d + 1) :
        Set (EuclideanSpace ℝ (Fin (d + 1)))) * Real.sqrt M_cov.det := by
    let Ψ_euc := Φ_split.trans (Ψ_shear.trans Φ_split.symm)
    have hK_eq : K = Φ_split '' (Ψ_euc '' E) := by
      ext p; simp only [K, Set.mem_image, L_tot, Ψ_euc, ContinuousLinearEquiv.trans_apply,
        Φ_split.apply_symm_apply, exists_exists_and_eq_and]
    have hmeas : MeasurableSet (Φ_split '' (Ψ_euc '' E)) :=
      Φ_split.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
        (Ψ_euc.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
          hE_compact.isClosed.measurableSet)
    have h1 : volume (Φ_split '' (Ψ_euc '' E)) = volume (Ψ_euc '' E) := by
      rw [← (eucSuccSplit_measurePreserving d).measure_preimage hmeas.nullMeasurableSet]
      exact congrArg volume (Set.preimage_image_eq (Ψ_euc '' E) Φ_split.injective)
    have hdet_Ψ : |LinearMap.det Ψ_euc.toLinearMap| = 1 := by
      have hsq : (LinearMap.det Ψ_euc.toLinearMap) ^ 2 = 1 := by
        rw [sq, ← LinearMap.det_comp, show Ψ_euc.toLinearMap ∘ₗ Ψ_euc.toLinearMap = LinearMap.id
          from by ext v; simp [Ψ_euc, Ψ_shear], LinearMap.det_id]
      exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    rw [hK_eq, Measure.real, h1, show Ψ_euc '' E = Ψ_euc.toLinearMap '' E from rfl,
      Measure.addHaar_image_linearMap volume Ψ_euc.toLinearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), hdet_Ψ, one_mul, ← Measure.real, hE_vol,
      Matrix.det_nonsing_inv M_cov, Ring.inverse_eq_inv', Real.sqrt_inv,
      div_eq_mul_inv, inv_inv, mul_assoc]
  let S_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of (Fin.cases (Pi.single 0 1) fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (z i) (-Pi.single i 1))
  have hS_mulVec : ∀ (t : ℝ) (y : Fin d → ℝ),
      Matrix.mulVec S_mat (Fin.cons (α := fun _ ↦ ℝ) t y) =
        Fin.cons (α := fun _ ↦ ℝ) t (fun i ↦ t * z i - y i) := fun t y ↦ by
    ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, S_mat, Fin.succ_ne_zero]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, S_mat, Matrix.of_apply,
        Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply]
      rw [Finset.sum_eq_single k (fun _ _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]; ring
  have hS_invol : S_mat * S_mat = 1 := by
    ext i j
    have hcol : Matrix.mulVec (S_mat * S_mat) (Pi.single j (1 : ℝ)) =
        Matrix.mulVec 1 (Pi.single j (1 : ℝ)) := by
      rw [← Matrix.mulVec_mulVec (Pi.single j (1 : ℝ)) S_mat S_mat, Matrix.one_mulVec]
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · have h0 : (Pi.single (0 : Fin (d + 1)) (1 : ℝ)) = Fin.cons (α := fun _ ↦ ℝ) 1 0 := by
          ext m; refine Fin.cases (by simp) (fun _ ↦ by simp [Fin.succ_ne_zero]) m
        rw [h0, hS_mulVec, hS_mulVec]; ext m; refine Fin.cases (by simp) (fun _ ↦ by simp) m
      · have hk : (Pi.single k.succ (1 : ℝ)) = Fin.cons (α := fun _ ↦ ℝ) 0 (Pi.single k 1) := by
          ext m; refine Fin.cases (by simp [(Fin.succ_ne_zero k).symm])
            (fun l ↦ by simp [Pi.single_apply, Fin.succ_inj]) m
        rw [hk, hS_mulVec, hS_mulVec]; ext m; refine Fin.cases (by simp) (fun _ ↦ by simp) m
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hcol i
  have hS_mulVec_ne : ∀ w : Fin (d + 1) → ℝ, w ≠ 0 → Matrix.mulVec S_mat w ≠ 0 := fun w hw h0 ↦
    hw (by calc w = Matrix.mulVec (S_mat * S_mat) w := by rw [hS_invol, Matrix.one_mulVec]
      _ = Matrix.mulVec S_mat (Matrix.mulVec S_mat w) := (Matrix.mulVec_mulVec w S_mat S_mat).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero])
  let M_K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (Matrix.transpose S_mat) * M_cov⁻¹ * S_mat
  have hMK_posDef : M_K.PosDef := by
    refine posDef_of_isHermitian_dotProduct ?_ fun w hw ↦ ?_
    · have hsym : Matrix.transpose M_cov⁻¹ = M_cov⁻¹ := hMinv_posDef.isHermitian
      ext i j; calc (Matrix.conjTranspose M_K) i j = M_K j i := rfl
        _ = (Matrix.transpose M_K) i j := rfl
        _ = ((Matrix.transpose S_mat) * M_cov⁻¹ * S_mat) i j := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              hsym, Matrix.mul_assoc]
    · have heq : w ⬝ᵥ Matrix.mulVec M_K w =
          Matrix.mulVec S_mat w ⬝ᵥ Matrix.mulVec M_cov⁻¹ (Matrix.mulVec S_mat w) := by
        dsimp only [M_K]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec w,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [heq]; exact posDef_dotProduct_mulVec_pos hMinv_posDef (hS_mulVec_ne w hw)
  have hK_mem : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p ∈ K ↔
      Fin.cons (α := fun _ ↦ ℝ) p.1 (WithLp.ofLp p.2) ⬝ᵥ
        Matrix.mulVec M_K (Fin.cons (α := fun _ ↦ ℝ) p.1 (WithLp.ofLp p.2)) ≤ c ^ 2 := by
    intro p
    rw [show Fin.cons (α := fun _ ↦ ℝ) p.1 (WithLp.ofLp p.2) ⬝ᵥ
          Matrix.mulVec M_K (Fin.cons (α := fun _ ↦ ℝ) p.1 (WithLp.ofLp p.2)) =
        Fin.cons (α := fun _ ↦ ℝ) p.1 (fun i ↦ p.1 * z i - p.2 i) ⬝ᵥ
          Matrix.mulVec M_cov⁻¹ (Fin.cons (α := fun _ ↦ ℝ) p.1 (fun i ↦ p.1 * z i - p.2 i))
      from by dsimp [M_K]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hS_mulVec]]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rwa [show Fin.cons (α := fun _ ↦ ℝ) (L_tot v).1
        (fun i ↦ (L_tot v).1 * z i - (L_tot v).2 i) = WithLp.ofLp v from by
          ext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.cons_succ]
          change (v 0 * z j - (v 0 * z j - v j.succ)) = v j.succ; ring]
    · intro hle
      refine ⟨WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.1 (fun i ↦ p.1 * z i - p.2 i)), hle,
        Prod.ext rfl (by ext j; change p.1 * z j - (p.1 * z j - p.2.ofLp j) = p.2.ofLp j; ring)⟩
  let a₀ : ℝ := M_K 0 0; have ha₀_pos : 0 < a₀ := posDef_diag_pos hMK_posDef 0
  let ℓ₀ : ℝ := c / Real.sqrt a₀; have hℓ₀_nn : 0 ≤ ℓ₀ := by positivity
  have hℓ₀_mem : (ℓ₀, (0 : EuclideanSpace ℝ (Fin d))) ∈ K := by
    rw [hK_mem, show Fin.cons (α := fun _ ↦ ℝ) ℓ₀ (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin d))) =
        Fin.cons (α := fun _ ↦ ℝ) ℓ₀ 0 from rfl,
      dotProduct_cons_eq_schur hMK_posDef.isHermitian ha₀_pos.ne']
    simp only [ℓ₀, div_pow, Real.sq_sqrt ha₀_pos.le, a₀, dotProduct_zero, mul_zero,
      add_zero, Matrix.mulVec_zero]; rw [mul_div_cancel₀ _ ha₀_pos.ne']
  let S_schur := schurComp M_K; have hS_schur_posDef : S_schur.PosDef := posDef_schurComp hMK_posDef
  let P : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' K
  have hP_eq : P = {y : EuclideanSpace ℝ (Fin d) |
      WithLp.ofLp y ⬝ᵥ Matrix.mulVec S_schur (WithLp.ofLp y) ≤ c ^ 2} := by
    ext y; constructor
    · rintro ⟨⟨t, y'⟩, hmem, rfl⟩
      rw [hK_mem, dotProduct_cons_eq_schur hMK_posDef.isHermitian ha₀_pos.ne'] at hmem
      have := mul_nonneg ha₀_pos.le (sq_nonneg (t + (M_K 0 0)⁻¹ * (schurVec M_K ⬝ᵥ WithLp.ofLp y')))
      change WithLp.ofLp y' ⬝ᵥ Matrix.mulVec S_schur (WithLp.ofLp y') ≤ c ^ 2; linarith
    · intro hy; let t : ℝ := -(M_K 0 0)⁻¹ * (schurVec M_K ⬝ᵥ WithLp.ofLp y)
      refine ⟨(t, y), ?_, rfl⟩
      rw [hK_mem, dotProduct_cons_eq_schur hMK_posDef.isHermitian ha₀_pos.ne',
        show t + (M_K 0 0)⁻¹ * (schurVec M_K ⬝ᵥ WithLp.ofLp y) = 0 from by dsimp [t]; ring,
        zero_pow two_ne_zero, mul_zero, zero_add]; exact hy
  obtain ⟨T_P, hT_P_iff, _⟩ := spectrum_ellipsoid_equiv_and_vol hS_schur_posDef hc_pos
  have hP_ball : P = {y : EuclideanSpace ℝ (Fin d) | ‖T_P y‖ ≤ 1} := by
    rw [hP_eq]; ext y; exact (hT_P_iff y).symm
  have hB'_pts : ∀ u ∈ B', (u, WithLp.toLp 2 (fun j : Fin d ↦ (roundingVec z u j : ℝ))) ∈ K := by
    intro u hu; rw [hK_mem]
    have hvec : Fin.cons (α := fun _ ↦ ℝ) u
          (WithLp.ofLp (WithLp.toLp 2 (fun j : Fin d ↦ (roundingVec z u j : ℝ)))) =
        Matrix.mulVec S_mat (extErrVec z u) := by
      change _ = Matrix.mulVec S_mat (Fin.cons (α := fun _ ↦ ℝ) u (roundingErrVec z u))
      rw [hS_mulVec]; ext i; refine Fin.cases rfl (fun j ↦ by simp [roundingErrVec_apply]) i
    have heq2 : Matrix.mulVec S_mat (extErrVec z u) ⬝ᵥ
          Matrix.mulVec M_K (Matrix.mulVec S_mat (extErrVec z u)) =
        extErrVec z u ⬝ᵥ Matrix.mulVec M_cov⁻¹ (extErrVec z u) := by
      dsimp only [M_K]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec (Matrix.mulVec S_mat _),
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec (extErrVec z u) S_mat S_mat, hS_invol, Matrix.one_mulVec]
    rw [hvec, heq2]; exact hB'_mem u hu
  let S_gen : Set (EuclideanSpace ℝ (Fin d)) :=
    Set.range fun u : B' ↦ WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ))
  have hS_gen_sub : S_gen ⊆ P ∩ (Λ' : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨⟨u, hu⟩, rfl⟩; exact ⟨⟨(u, _), hB'_pts u hu, rfl⟩, Submodule.subset_span ⟨⟨u, hu⟩,
      rfl⟩⟩
  have hS_gen_span : Submodule.span ℝ S_gen = ⊤ := by
    rw [eq_top_iff, ← hΛ'_lat.span_top, Submodule.span_le]
    intro v hv; change v ∈ (Λ' : Set (EuclideanSpace ℝ (Fin d))) at hv
    exact Submodule.span_induction (fun _ hx ↦ Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun a x _ hx ↦ by
        change (a • x) ∈ Submodule.span ℝ S_gen
        rw [← Int.cast_smul_eq_zsmul ℝ a x]; exact Submodule.smul_mem _ (a : ℝ) hx) hv
  obtain ⟨b_set, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ S_gen
  let b_basis := Basis.mk hb_li (by rw [Subtype.range_coe, hb_span, hS_gen_span])
  let instFintype : Fintype b_set := FiniteDimensional.fintypeBasisIndex b_basis
  have hb_card : @Fintype.card b_set instFintype = d := by
    simpa [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis b_basis).symm
  let e_idx : Fin d ≃ b_set := (@Fintype.equivFinOfCardEq b_set instFintype d hb_card).symm
  obtain ⟨hPL_fin, hPL_card⟩ := PaperLib.ZLattice.card_ellipsoid_inter_le_babai hd T_P Λ'
    (hb_li.comp e_idx e_idx.injective) (fun i ↦ (hS_gen_sub (hb_sub (e_idx i).2)).2)
    fun i ↦ by
      have hmem : (e_idx i : EuclideanSpace ℝ (Fin d)) ∈ P := (hS_gen_sub (hb_sub (e_idx i).2)).1
      rwa [hP_ball] at hmem
  rw [← hP_ball] at hPL_fin hPL_card
  let F_n : Finset (EuclideanSpace ℝ (Fin d)) := hPL_fin.toFinset
  have hB'_cover : B' ⊆ ⋃ n ∈ F_n, {t : ℝ | (t, n) ∈ K} := fun u hu ↦ by
    let n : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ))
    exact Set.mem_iUnion₂.mpr ⟨n, hPL_fin.mem_toFinset.mpr
      ⟨⟨(u, n), hB'_pts u hu, rfl⟩, Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩⟩, hB'_pts u hu⟩
  have hslice_sub : ∀ n : EuclideanSpace ℝ (Fin d), {t : ℝ | (t, n) ∈ K} ⊆ Set.Icc
      (-(M_K 0 0)⁻¹ * (schurVec M_K ⬝ᵥ WithLp.ofLp n) - ℓ₀)
      (-(M_K 0 0)⁻¹ * (schurVec M_K ⬝ᵥ WithLp.ofLp n) + ℓ₀) := fun n t ht ↦ by
    let shift : ℝ := -(M_K 0 0)⁻¹ * (schurVec M_K ⬝ᵥ WithLp.ofLp n)
    change (t, n) ∈ K at ht
    rw [hK_mem, dotProduct_cons_eq_schur hMK_posDef.isHermitian ha₀_pos.ne'] at ht
    have hn_nn : 0 ≤ WithLp.ofLp n ⬝ᵥ Matrix.mulVec S_schur (WithLp.ofLp n) := by
      by_cases h0 : WithLp.ofLp n = 0; · simp [h0]
      · exact (posDef_dotProduct_mulVec_pos hS_schur_posDef h0).le
    have hsq_le : a₀ * (t - shift) ^ 2 ≤ c ^ 2 := by
      rw [show t - shift = t + (M_K 0 0)⁻¹ * (schurVec M_K ⬝ᵥ WithLp.ofLp n)
        from by dsimp [shift]; ring]; linarith
    have habs : |t - shift| ≤ ℓ₀ := (sq_le_sq.mp (by
      simpa [sq_abs] using show (t - shift) ^ 2 ≤ ℓ₀ ^ 2 by
        dsimp only [ℓ₀]; rw [div_pow, Real.sq_sqrt ha₀_pos.le]
        exact (le_div_iff₀' ha₀_pos).mpr hsq_le)).trans (abs_of_nonneg hℓ₀_nn).le
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hfin_U : volume (⋃ n ∈ F_n, {t : ℝ | (t, n) ∈ K}) ≠ ⊤ :=
    ((measure_biUnion_finset_le F_n _).trans_lt (ENNReal.sum_lt_top.mpr fun n _ ↦
      (lt_of_le_of_lt (measure_mono (hslice_sub n))
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))).ne
  have hB'_le_count : volume.real B' ≤ 2 * ℓ₀ * ((P ∩ (Λ' : Set _)).ncard : ℝ) := by
    have h1 := (measureReal_mono hB'_cover hfin_U).trans (measureReal_biUnion_finset_le F_n _)
    have h2 : ∑ n ∈ F_n, volume.real {t : ℝ | (t, n) ∈ K} ≤ ∑ _n ∈ F_n, 2 * ℓ₀ :=
      Finset.sum_le_sum fun n _ ↦ (measureReal_mono (hslice_sub n)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).trans_eq
        (by rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm (F_n.card : ℝ),
      ← Set.ncard_eq_toFinset_card _ hPL_fin] at h2; exact h1.trans h2
  have hcone := PaperLib.ZLattice.volume_convex_symm_ge_fiber_proj
    hK_compact hK_conv hK_symm hℓ₀_nn hℓ₀_mem
  have h2ℓP : 2 * ℓ₀ * volume.real P ≤ ((d : ℝ) + 1) * volume.real K := by
    have h := mul_le_mul_of_nonneg_left hcone (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rwa [show ((d : ℝ) + 1) * ((2 * ℓ₀ / ((d : ℝ) + 1)) * volume.real P) =
      2 * ℓ₀ * volume.real P from by field_simp] at h
  have h1 := hB'_gt.le.trans
    (hB'_le_count.trans (mul_le_mul_of_nonneg_left hPL_card (by positivity)))
  have h2 : 2 * ℓ₀ * ((1 + Real.sqrt d / 2) ^ d * volume.real P / ZLattice.covolume Λ' volume) ≤
      ((d : ℝ) + 1) * (1 + Real.sqrt d / 2) ^ d * volume.real K / ZLattice.covolume Λ volume := by
    have hdiv := div_le_div₀ (mul_nonneg (pow_nonneg (by positivity) _)
      (mul_nonneg (by positivity) (measureReal_nonneg : 0 ≤ volume.real K)))
      (mul_le_mul_of_nonneg_left h2ℓP (by positivity : 0 ≤ (1 + Real.sqrt d / 2) ^ d))
      hcov_pos hcov_le
    exact (le_of_eq (by ring)).trans (hdiv.trans_eq (by ring))
  have h3 := h1.trans h2; rw [hK_vol] at h3; dsimp only [M_cov] at h3
  calc volume.real B = 2 * ((1 / 2 : ℝ) * volume.real B) := by ring
    _ ≤ 2 * (((d : ℝ) + 1) * (1 + Real.sqrt d / 2) ^ d * (c ^ (d + 1) *
          volume.real (ConvexBody.euclideanUnitBall (d + 1) :
            Set (EuclideanSpace ℝ (Fin (d + 1)))) *
          Real.sqrt (covMatrix B z).det) / ZLattice.covolume Λ volume) :=
        mul_le_mul_of_nonneg_left h3 zero_le_two
    _ = _ := by ring

/-- **$L^2$-Covariance Ellipsoid Volume and Covolume Bound**: there exists an absolute constant
`C_cov ≥ 1` such that for any `d ≥ 1`, measurable `B ⊆ [-1, 1]` with `0 < volume.real B`,
`z : Fin d → ℝ`, `0 < ϑ < volume.real B` with `IsRobustFullRank B z ϑ`, and `η₁ > 0` with
`(volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2 ≤ η₁` for all `j`, letting
`Λ = span_ℤ {n_z(u) : u ∈ B}` and `M_cov = covMatrix B z`, we have:
(i) `M_cov.PosDef ∧ M_cov.det ≤ η₁ ^ d`,
(ii) `ω_{d+1} / √(det M_cov) ≤ C_cov^{d+1} / (covol(Λ) * Leb(B)) * (Leb(B) / ϑ)^{(d+1)/2}`,
(iii) `Leb(B) ≤
  C_cov^{d+1} * (d+1)^{(d+1)/2 + 1} * (Leb(B) / ϑ)^{(d+1)/2} * (η₁^{d/2} / covol(Λ))`. -/
theorem leb_le_of_robustFullRank_covariance :
    ∃ C_cov : ℝ, 1 ≤ C_cov ∧
      ∀ {d : ℕ}, 1 ≤ d → ∀ {B : Set ℝ}, MeasurableSet B → B ⊆ Set.Icc (-1 : ℝ) 1 →
        0 < volume.real B → ∀ (z : Fin d → ℝ) {ϑ : ℝ}, 0 < ϑ → ϑ < volume.real B →
        IsRobustFullRank B z ϑ → ∀ {η₁ : ℝ}, 0 < η₁ →
        (∀ j : Fin d, (volume.real B)⁻¹ * ∫ u in B, (roundingErrVec z u j) ^ 2 ≤ η₁) →
        let Λ := Submodule.span ℤ (Set.range fun u : B ↦
          WithLp.toLp 2 (fun j ↦ (roundingVec z u.1 j : ℝ)))
        let M_cov := covMatrix B z
        (M_cov.PosDef ∧ M_cov.det ≤ η₁ ^ d) ∧
        volume.real (ConvexBody.euclideanUnitBall (d + 1) :
            Set (EuclideanSpace ℝ (Fin (d + 1)))) / Real.sqrt M_cov.det ≤
          C_cov ^ (d + 1) / (ZLattice.covolume Λ volume * volume.real B) *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) ∧
        volume.real B ≤
          C_cov ^ (d + 1) * ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) *
            (η₁ ^ ((d : ℝ) / 2) / ZLattice.covolume Λ volume) := by
  refine ⟨64 * Real.pi * Real.exp 1, by nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9], ?_⟩
  intro d hd B hB_meas hB_sub hB_pos z ϑ hϑ_pos hϑ_lt hfull η₁ hη₁_pos hη₁ Λ M_cov
  have hM_posDef := covMatrix_posDef hB_meas hB_sub hB_pos z hϑ_pos hfull
  have hM_det_pos : 0 < M_cov.det := hM_posDef.det_pos
  have hM_det_le := covMatrix_det_le hB_meas hB_sub hB_pos z hM_posDef hη₁
  refine ⟨⟨hM_posDef, hM_det_le⟩, ?_⟩
  have hMinv_posDef := posDef_inv_of_posDef hM_posDef; have htrace :=
    covMatrix_trace_inv hB_sub z hM_posDef
  let cSq : ℝ := 2 * ((d : ℝ) + 1) * volume.real B / ϑ; have hcSq_pos : 0 < cSq := by positivity
  let c : ℝ := Real.sqrt cSq; have hc_pos : 0 < c := Real.sqrt_pos.mpr hcSq_pos
  let B' : Set ℝ := {u ∈ B | extErrVec z u ⬝ᵥ Matrix.mulVec M_cov⁻¹ (extErrVec z u) ≤ c ^ 2}
  have hmeas_q :
      Measurable (fun u : ℝ ↦ extErrVec z u ⬝ᵥ Matrix.mulVec M_cov⁻¹ (extErrVec z u)) := by
    rw [extErrVec_quad_sum_eq]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((measurable_extErrVec_coord z i).mul (measurable_extErrVec_coord z j))
  have hB'_meas : MeasurableSet B' := hB_meas.inter (measurableSet_le hmeas_q measurable_const)
  have hB'_sub : B' ⊆ B := fun _ h ↦ h.1
  have hB_fin : volume B ≠ ⊤ := (lt_of_le_of_lt (measure_mono hB_sub)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hB_diff_le : volume.real (B \ B') ≤ ϑ / 2 := by
    have hint_q : IntegrableOn (fun u : ℝ ↦ extErrVec z u ⬝ᵥ Matrix.mulVec M_cov⁻¹ (extErrVec z u))
        B volume := by
      rw [extErrVec_quad_sum_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        (integrableOn_extErrVec_mul hB_sub z i j).const_mul (M_cov⁻¹ i j)
    have hdiff_fin : volume (B \ B') ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hB_fin)).ne
    have hmarkov : c ^ 2 * volume.real (B \ B') ≤
        ∫ u in B \ B', extErrVec z u ⬝ᵥ Matrix.mulVec M_cov⁻¹ (extErrVec z u) := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const hdiff_fin)
        (hint_q.mono_set Set.sdiff_subset) (hB_meas.diff hB'_meas) fun u hu ↦ ?_
      by_contra hlt; push Not at hlt; exact hu.2 ⟨hu.1, hlt.le⟩
    have hmono := setIntegral_mono_set hint_q (ae_of_all _ fun u ↦ by
      by_cases h0 : extErrVec z u = 0; · simp [h0]
      · exact (posDef_dotProduct_mulVec_pos hMinv_posDef h0).le)
      (Filter.Eventually.of_forall fun _ (hu : _ ∈ B \ B') ↦ hu.1)
    have hint_B : ∫ u in B, extErrVec z u ⬝ᵥ Matrix.mulVec M_cov⁻¹ (extErrVec z u) =
        ((d : ℝ) + 1) * volume.real B := by
      have h := congrArg (volume.real B * ·) htrace
      rwa [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul, mul_comm] at h
    have hle := (le_div_iff₀' hcSq_pos).mpr ((Real.sq_sqrt hcSq_pos.le) ▸
      hmarkov.trans (hmono.trans_eq hint_B))
    refine hle.trans_eq ?_; dsimp only [cSq]; field_simp [hB_pos.ne', hϑ_pos.ne']
  have hB'_gt : (1 / 2 : ℝ) * volume.real B < volume.real B' := by
    have hle := (measureReal_mono (fun u hu ↦ by
      by_cases hb : u ∈ B' <;> [exact Or.inl hb; exact Or.inr ⟨hu, hb⟩] : B ⊆ B' ∪ (B \ B'))
      (measure_union_lt_top (lt_of_le_of_lt (measure_mono hB'_sub) (lt_top_iff_ne_top.mpr hB_fin))
        (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hB_fin))).ne).trans
      (measureReal_union_le B' (B \ B'))
    linarith
  have hB'_full : IsRobustFullRank B' z (ϑ / 2) := fun H hH ↦ by
    have hle := (measureReal_mono (fun u ⟨huB, huH⟩ ↦ by
      by_cases hb : u ∈ B' <;> [exact Or.inl ⟨hb, huH⟩; exact Or.inr ⟨huB, hb⟩] :
        {u ∈ B | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H} ⊆
          {u ∈ B' | WithLp.toLp 2 (fun j ↦ (roundingVec z u j : ℝ)) ∉ H} ∪ (B \ B'))
      (measure_union_lt_top (lt_of_le_of_lt (measure_mono (show {u ∈ B' | WithLp.toLp 2 (fun j ↦
        (roundingVec z u j : ℝ)) ∉ H} ⊆ B from fun _ h ↦ hB'_sub h.1))
        (lt_top_iff_ne_top.mpr hB_fin)) (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
        (lt_top_iff_ne_top.mpr hB_fin))).ne).trans (measureReal_union_le _ _)
    linarith [hfull H hH]
  have hB_main := shear_ellipsoid_covol_bound hd hB'_sub hB'_gt z hϑ_pos hfull hB'_full
    hM_posDef hc_pos fun _ hu ↦ hu.2
  have hΛ_disc := discreteTopology_span_roundingVec B z; have hΛ_lat :=
    isZLattice_span_roundingVec hϑ_pos.le hfull
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  set ω := volume.real (ConvexBody.euclideanUnitBall (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hω_pos : 0 < ω := ConvexBody.volume_real_euclideanUnitBall_pos (d + 1)
  have hω_le : ω ≤ (4 * Real.pi * Real.exp 1 / ((d : ℝ) + 1)) ^ (((d : ℝ) + 1) / 2) := by
    simpa [ω, Nat.cast_add, Nat.cast_one] using
      PaperLib.ZLattice.volume_real_euclideanUnitBall_le (d := d + 1) (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hbabai_le : (1 + Real.sqrt d / 2) ^ d ≤ (3 / 2 : ℝ) ^ d * ((d : ℝ) + 1) ^ ((d : ℝ) / 2) := by
    have h1 := Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt hd1_ge1)
    have h2 : Real.sqrt d ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    calc (1 + Real.sqrt d / 2) ^ d ≤ ((3 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 1)) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = (3 / 2 : ℝ) ^ d * ((d : ℝ) + 1) ^ ((d : ℝ) / 2) := by
          rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (((d : ℝ) + 1) ^ (1 / 2 : ℝ)) d,
            ← Real.rpow_mul hd1_pos.le]; ring_nf
  have hc_pow : c ^ (d + 1) = 2 ^ (((d : ℝ) + 1) / 2) * ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2) *
      (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) := by
    rw [show c ^ (d + 1) = cSq ^ (((d : ℝ) + 1) / 2) by
        dsimp only [c]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hcSq_pos.le]
        push_cast; ring_nf,
      show cSq = (2 * ((d : ℝ) + 1)) * (volume.real B / ϑ) by dsimp only [cSq]; ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hd1_pos.le]
  have h2_pow : (2 : ℝ) * 2 ^ (((d : ℝ) + 1) / 2) ≤ 2 ^ (d + 1) := by
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc (2 : ℝ) * 2 ^ (((d : ℝ) + 1) / 2)
        = (2 : ℝ) ^ (1 : ℝ) * 2 ^ (((d : ℝ) + 1) / 2) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + ((d : ℝ) + 1) / 2) := (Real.rpow_add zero_lt_two 1 _).symm
      _ ≤ (2 : ℝ) ^ ((d + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
      _ = 2 ^ (d + 1) := Real.rpow_natCast (2 : ℝ) (d + 1)
  have h32_pow : (3 / 2 : ℝ) ^ d ≤ 2 ^ (d + 1) :=
    (pow_le_pow_left₀ (by positivity)
      (by norm_num) d).trans (pow_le_pow_right₀ one_le_two (Nat.le_succ d))
  have hd1_pow_le_2 : ((d : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 ^ (d + 1) :=
    (Real.rpow_le_rpow_of_exponent_le hd1_ge1 (by norm_num)).trans ((Real.rpow_one _).trans_le
      (by exact_mod_cast (Nat.lt_two_pow_self (n := d + 1)).le))
  have hB_clean : volume.real B ≤ 2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) *
      ω * (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) *
      Real.sqrt M_cov.det / ZLattice.covolume Λ volume := by
    have hd_exp : ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) / 2) *
          ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2) = ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) := by
      nth_rw 1 [← Real.rpow_one ((d : ℝ) + 1)]
      rw [← Real.rpow_add hd1_pos, ← Real.rpow_add hd1_pos]; congr 1; ring
    calc volume.real B ≤ 2 * ((d : ℝ) + 1) * (1 + Real.sqrt d / 2) ^ d * c ^ (d + 1) * ω *
            Real.sqrt M_cov.det / ZLattice.covolume Λ volume := hB_main
      _ ≤ 2 * ((d : ℝ) + 1) * ((3 / 2 : ℝ) ^ d * ((d : ℝ) + 1) ^ ((d : ℝ) / 2)) *
            (2 ^ (((d : ℝ) + 1) / 2) * ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2) *
              (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2)) *
            ω * Real.sqrt M_cov.det / ZLattice.covolume Λ volume := by gcongr; exact hc_pow.le
      _ = (2 * 2 ^ (((d : ℝ) + 1) / 2)) * (3 / 2 : ℝ) ^ d * (((d : ℝ) + 1) *
            ((d : ℝ) + 1) ^ ((d : ℝ) / 2) * ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2)) * ω *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) *
            Real.sqrt M_cov.det / ZLattice.covolume Λ volume := by ring
      _ ≤ 2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) * ω *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) *
            Real.sqrt M_cov.det / ZLattice.covolume Λ volume := by rw [hd_exp]; gcongr
  constructor
  · have hdiv_ω : ω / Real.sqrt M_cov.det ≤
        2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) * ω ^ 2 /
          (ZLattice.covolume Λ volume * volume.real B) *
          (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) := by
      have hmul : ω * volume.real B ≤
        (2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) *
            ω ^ 2 * (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) * Real.sqrt M_cov.det) /
            ZLattice.covolume Λ volume :=
        (mul_le_mul_of_nonneg_left hB_clean hω_pos.le).trans_eq (by ring)
      have h4 : ω ≤ (2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) * ω ^ 2 *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) * Real.sqrt M_cov.det) /
            (ZLattice.covolume Λ volume * volume.real B) :=
        calc ω = ω * volume.real B * (volume.real B)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hB_pos.ne', mul_one]
          _ ≤ _ := (mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hB_pos.le)).trans_eq (by ring)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hM_det_pos)]; exact h4.trans_eq (by ring)
    have hω_sq : ω ^ 2 ≤ (4 * Real.pi * Real.exp 1) ^ (d + 1) *
        ((d : ℝ) + 1) ^ (-(((d : ℝ) + 1))) := by
      refine (pow_le_pow_left₀ measureReal_nonneg hω_le 2).trans_eq ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show (((d : ℝ) + 1) / 2) * (2 : ℕ) = (d : ℝ) + 1 by push_cast; ring, div_eq_mul_inv,
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hd1_pos.le,
        ← Real.rpow_neg hd1_pos.le, ← Real.rpow_natCast (4 * Real.pi * Real.exp 1) (d + 1)]
      push_cast; rfl
    have hconst : 2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) * ω ^ 2 ≤
        (64 * Real.pi * Real.exp 1) ^ (d + 1) :=
      calc 2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) * ω ^ 2
          ≤ 2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) *
              ((4 * Real.pi * Real.exp 1) ^ (d + 1) * ((d : ℝ) + 1) ^ (-(((d : ℝ) + 1)))) := by
                gcongr
        _ = 2 ^ (d + 1) * 2 ^ (d + 1) * (((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) *
              ((d : ℝ) + 1) ^ (-(((d : ℝ) + 1)))) * (4 * Real.pi * Real.exp 1) ^ (d + 1) := by ring
        _ = 2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ (1 / 2 : ℝ) *
              (4 * Real.pi * Real.exp 1) ^ (d + 1) := by
            rw [← Real.rpow_add hd1_pos, show (d : ℝ) + 3 / 2 + -((d : ℝ) + 1) = 1 / 2 by ring]
        _ ≤ 2 ^ (d + 1) * 2 ^ (d + 1) * 2 ^ (d + 1) * (4 * Real.pi * Real.exp 1) ^ (d + 1) := by
          gcongr
        _ = (32 * Real.pi * Real.exp 1) ^ (d + 1) := by
            rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
        _ ≤ (64 * Real.pi * Real.exp 1) ^ (d + 1) := by
          gcongr; nlinarith [Real.pi_pos, Real.exp_pos 1]
    exact hdiv_ω.trans (by gcongr)
  · have hsqrt_det : Real.sqrt M_cov.det ≤ η₁ ^ ((d : ℝ) / 2) :=
      (Real.sqrt_le_sqrt hM_det_le).trans_eq (by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hη₁_pos.le]; ring_nf)
    have h4pe_rpow : (4 * Real.pi * Real.exp 1) ^ (((d : ℝ) + 1) / 2) ≤
        (4 * Real.pi * Real.exp 1) ^ (d + 1) := by
      rw [← Real.rpow_natCast _ (d + 1)]
      exact Real.rpow_le_rpow_of_exponent_le
        (by nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]) (by push_cast; linarith)
    have hd1_rpow : ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) * ((d : ℝ) + 1) ^ (-(((d : ℝ) + 1) / 2)) ≤
        ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) := by
      rw [← Real.rpow_add hd1_pos]; exact Real.rpow_le_rpow_of_exponent_le hd1_ge1 (by linarith)
    have hω_split : ω ≤ (4 * Real.pi * Real.exp 1) ^ (((d : ℝ) + 1) / 2) *
        ((d : ℝ) + 1) ^ (-(((d : ℝ) + 1) / 2)) :=
      hω_le.trans_eq (by rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hd1_pos.le, ← Real.rpow_neg hd1_pos.le])
    have h16 : 2 ^ (d + 1) * 2 ^ (d + 1) * (4 * Real.pi * Real.exp 1) ^ (d + 1) ≤
        (64 * Real.pi * Real.exp 1) ^ (d + 1) := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos, Real.exp_pos 1]) (d + 1)
    calc volume.real B ≤ 2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) * ω *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) *
            Real.sqrt M_cov.det / ZLattice.covolume Λ volume := hB_clean
      _ ≤ 2 ^ (d + 1) * 2 ^ (d + 1) * ((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) *
            ((4 * Real.pi * Real.exp 1) ^ (((d : ℝ) + 1) / 2) *
              ((d : ℝ) + 1) ^ (-(((d : ℝ) + 1) / 2))) *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) *
            η₁ ^ ((d : ℝ) / 2) / ZLattice.covolume Λ volume := by gcongr
      _ = 2 ^ (d + 1) * 2 ^ (d + 1) * (4 * Real.pi * Real.exp 1) ^ (((d : ℝ) + 1) / 2) *
            (((d : ℝ) + 1) ^ ((d : ℝ) + 3 / 2) * ((d : ℝ) + 1) ^ (-(((d : ℝ) + 1) / 2))) *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) *
            η₁ ^ ((d : ℝ) / 2) / ZLattice.covolume Λ volume := by ring
      _ ≤ 2 ^ (d + 1) * 2 ^ (d + 1) * (4 * Real.pi * Real.exp 1) ^ (d + 1) *
            ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) *
            η₁ ^ ((d : ℝ) / 2) / ZLattice.covolume Λ volume := by gcongr
      _ ≤ (64 * Real.pi * Real.exp 1) ^ (d + 1) * ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) *
            (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) *
            (η₁ ^ ((d : ℝ) / 2) / ZLattice.covolume Λ volume) := by
          have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h16
            (by positivity : 0 ≤ ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2 + 1) *
              (volume.real B / ϑ) ^ (((d : ℝ) + 1) / 2) * η₁ ^ ((d : ℝ) / 2))) hcov_pos.le
          exact (le_of_eq (by ring)).trans (hd.trans_eq (by ring))

end CovarianceEllipsoidMain

end PaperLib.ProbabilityTheory
