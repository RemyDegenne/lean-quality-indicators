module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_04557.DivFreeKernelMercer
public import Papers.arxiv_2001_04557.VectorSphericalHarmonicsUnisolvence

/-!
# Vector RBF-QR Algorithm on the Unit Sphere (Section 3)

Formalizes Section 3 (Eqs. (15)–(27), Remarks 3.1–3.2) of Kathryn P. Drake
and Grady B. Wright, *A stable algorithm for divergence-free radial basis functions in the flat
limit* (`arXiv:2001.04557v2`).

1. **Tangential kernel $\widetilde{\Phi}_{\mathrm{div}}(\mathbf{x}, \mathbf{y})$ (Eqs.
   (15)–(17))**: Definition in general orthonormal tangent frames and in the standard
   meridional/zonal frame, transpose symmetry, block correspondence with `rbfDirectMatrix`, and
   4-entry vector spherical harmonic Mercer expansions (general Mercer kernels plus MQ, IMQ, IQ, and
   GA).
2. **Kernel shift array $\widetilde{P}_{\mathrm{div}}(\mathbf{x})$, finite truncation $B E Y$, and
   uniform error bound (Eqs. (18)–(21))**: Exact infinite `HasSum` factorization of
   $\widetilde{P}_{\mathrm{div}}(\mathbf{x})$, finite matrix product
   `vshScaledMatrixB M y c * rbfQrDiagE (M * (M + 2)) ε * vshEvalMatrixY M x`, and uniform
   entrywise truncation convergence over $\mathbf{x} \in \mathbb{S}^2$ as $M \to \infty$.
3. **Vector RBF-QR basis, span equivalence, $\varepsilon$-independent QR, and split-degree
   remark (Eqs. (20)–(27), Remarks 3.1–3.2)**: Both the $2 \times 2n$ tangent-coordinate matrix
   `vectorRbfQrBasis` and its globally $C^\infty$ ambient $\mathbb{R}^3$ lift
   `vectorRbfQrFieldBasis` (everywhere tangential and surface divergence-free on $\mathbb{S}^2$),
   column-space span equality with $(B E Y)^\mathrm{T}$ for $\varepsilon \ne 0$, single
   $(\varepsilon, c)$-independent QR via `vshNodalPureB` (Remark 3.1), general-$n$ split-degree
   $\varepsilon^0 = 1$ entries (Remark 3.2), and $\mathcal{O}(\varepsilon^2)$ proximity to
   degree-$\le \mu_0$ harmonics.
4. **Vector RBF-QR collocation system and interpolant**: Invertibility of `rbfQrCollocMatrix` at
   $\varepsilon = 0$ and in a neighborhood of $\varepsilon = 0$, global $C^\infty$ smoothness, exact
   surface divergence-freeness on $\mathbb{S}^2$, exact nodal interpolation, identity with
   `vshInterpolant` at $\varepsilon = 0$, and uniform $\mathcal{O}(\varepsilon^2)$ flat-limit
   convergence on $\mathbb{S}^2$.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`),
  Section 3 (Eqs. (15)–(27), Remarks 3.1–3.2).

## Formalization notes

None.
-/

public section

open Filter Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557

noncomputable section

namespace RadialBasis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Section 1: Tangential Kernel $\widetilde{\Phi}_{\mathrm{div}}$ (Eqs. (15)–(17)) -/

/-- General-frame `2 × 2` tangential kernel
`[a₁ b₁]ᵀ * divFreeRbfKernel ψ x y * [a₂ b₂]`. -/
def divFreeFrameTangentKernel (ψ : ℝ → ℝ) (a₁ b₁ x a₂ b₂ y : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (TangentialCalculus.tangentBasisMatrix a₁ b₁)ᵀ * divFreeRbfKernel ψ x y *
    TangentialCalculus.tangentBasisMatrix a₂ b₂

theorem divFreeFrameTangentKernel_def (ψ : ℝ → ℝ) (a₁ b₁ x a₂ b₂ y : Fin 3 → ℝ) :
    divFreeFrameTangentKernel ψ a₁ b₁ x a₂ b₂ y =
      (TangentialCalculus.tangentBasisMatrix a₁ b₁)ᵀ * divFreeRbfKernel ψ x y *
        TangentialCalculus.tangentBasisMatrix a₂ b₂ := by rfl

@[simp, grind =]
theorem divFreeFrameTangentKernel_apply (ψ : ℝ → ℝ) (a₁ b₁ x a₂ b₂ y : Fin 3 → ℝ)
    (p q : Fin 2) :
    divFreeFrameTangentKernel ψ a₁ b₁ x a₂ b₂ y p q =
      dotProduct (Fin.cases a₁ (fun _ ↦ b₁) p)
        (divFreeRbfKernel ψ x y *ᵥ (Fin.cases a₂ (fun _ ↦ b₂) q)) := by
  have hcol (a b : Fin 3 → ℝ) (r : Fin 2) (i : Fin 3) :
      TangentialCalculus.tangentBasisMatrix a b i r = Fin.cases a (fun _ ↦ b) r i := by
    fin_cases r
    · exact TangentialCalculus.tangentBasisMatrix_apply_zero a b i
    · exact TangentialCalculus.tangentBasisMatrix_apply_one a b i
  rw [divFreeFrameTangentKernel_def, Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, hcol, Matrix.mul_apply, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol]

/-- Transpose symmetry of the general-frame `2 × 2` tangential kernel. -/
theorem transpose_divFreeFrameTangentKernel {ψ : ℝ → ℝ} (a₁ b₁ x a₂ b₂ y : Fin 3 → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) :
    (divFreeFrameTangentKernel ψ a₁ b₁ x a₂ b₂ y)ᵀ =
      divFreeFrameTangentKernel ψ a₂ b₂ y a₁ b₁ x := by
  rw [divFreeFrameTangentKernel_def, divFreeFrameTangentKernel_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, transpose_divFreeRbfKernel hψ,
    Matrix.mul_assoc]

/-- Standard meridional/zonal `2 × 2` tangential surface divergence-free kernel
$\widetilde{\Phi}_{\mathrm{div}}(\mathbf{x}, \mathbf{y})$. -/
def divFreeTangentKernel (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  divFreeFrameTangentKernel ψ (TangentialCalculus.meridionalVec x)
    (TangentialCalculus.zonalVec x) x (TangentialCalculus.meridionalVec y)
    (TangentialCalculus.zonalVec y) y

theorem divFreeTangentKernel_def (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) :
    divFreeTangentKernel ψ x y =
      divFreeFrameTangentKernel ψ (TangentialCalculus.meridionalVec x)
        (TangentialCalculus.zonalVec x) x (TangentialCalculus.meridionalVec y)
        (TangentialCalculus.zonalVec y) y := by rfl

@[simp, grind =]
theorem divFreeTangentKernel_apply (ψ : ℝ → ℝ) (x y : Fin 3 → ℝ) (p q : Fin 2) :
    divFreeTangentKernel ψ x y p q =
      dotProduct
        (Fin.cases (TangentialCalculus.meridionalVec x)
          (fun _ ↦ TangentialCalculus.zonalVec x) p)
        (divFreeRbfKernel ψ x y *ᵥ
          (Fin.cases (TangentialCalculus.meridionalVec y)
            (fun _ ↦ TangentialCalculus.zonalVec y) q)) :=
  divFreeFrameTangentKernel_apply ψ _ _ x _ _ y p q

/-- Transpose symmetry of the meridional/zonal `2 × 2` tangential kernel. -/
theorem transpose_divFreeTangentKernel {ψ : ℝ → ℝ} (x y : Fin 3 → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ (dotProduct (x - y) (x - y))) :
    (divFreeTangentKernel ψ x y)ᵀ = divFreeTangentKernel ψ y x :=
  transpose_divFreeFrameTangentKernel _ _ x _ _ y hψ

/-- Block entry of `rbfDirectMatrix` expressed via `divFreeFrameTangentKernel`. -/
theorem rbfDirectMatrix_block_eq_divFreeFrameTangentKernel (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2)
    (a b : Fin n → Fin 3 → ℝ) (i j : Fin n) (p q : Fin 2) :
    rbfDirectMatrix ψ y a b ⟨2 * i.1 + p.1, by omega⟩ ⟨2 * j.1 + q.1, by omega⟩ =
      divFreeFrameTangentKernel ψ (a i) (b i) (y i).1.ofLp (a j) (b j) (y j).1.ofLp p q :=
  rbfDirectMatrix_block_eq ψ y a b i j p q

/-- Block entry of the meridional/zonal `rbfDirectMatrix` expressed via `divFreeTangentKernel`. -/
theorem rbfDirectMatrix_block_eq_divFreeTangentKernel (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2)
    (i j : Fin n) (p q : Fin 2) :
    rbfDirectMatrix ψ y
        (fun l ↦ TangentialCalculus.meridionalVec (y l).1.ofLp)
        (fun l ↦ TangentialCalculus.zonalVec (y l).1.ofLp)
        ⟨2 * i.1 + p.1, by omega⟩ ⟨2 * j.1 + q.1, by omega⟩ =
      divFreeTangentKernel ψ (y i).1.ofLp (y j).1.ofLp p q :=
  rbfDirectMatrix_block_eq ψ y _ _ i j p q

/-- **General-frame tangential VSH Mercer expansion**: every entry `(p, q)` of
`divFreeFrameTangentKernel` expands as the degree series of meridional and zonal VSH components. -/
theorem hasSum_divFreeFrameTangentKernel_vsh {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (a₁ b₁ a₂ b₂ : Fin 3 → ℝ) (x y : S2) (p q : Fin 2) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ) *
            (if p = 0 then SphericalHarmonic.frameMeridionalDivFreeVSH a₁ μ ν x.1.ofLp
              else SphericalHarmonic.frameZonalDivFreeVSH b₁ μ ν x.1.ofLp) *
            (if q = 0 then SphericalHarmonic.frameMeridionalDivFreeVSH a₂ μ ν y.1.ofLp
              else SphericalHarmonic.frameZonalDivFreeVSH b₂ μ ν y.1.ofLp))
      (divFreeFrameTangentKernel ψ a₁ b₁ x.1.ofLp a₂ b₂ y.1.ofLp p q) := by
  let u : Fin 3 → ℝ := Fin.cases a₁ (fun _ ↦ b₁) p
  let v : Fin 3 → ℝ := Fin.cases a₂ (fun _ ↦ b₂) q
  let Llin : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ dotProduct u z
      map_add' := fun z₁ z₂ ↦ dotProduct_add u z₁ z₂
      map_smul' := fun r z ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := Llin.toContinuousLinearMap
  have hL (z : Fin 3 → ℝ) : L z = dotProduct u z := rfl
  have hs := L.hasSum (hasSum_divFreeRbfKernel_mulVec_vsh hψ_c3 hmercer hsumm x y v)
  rw [hL, ← divFreeFrameTangentKernel_apply ψ a₁ b₁ x.1.ofLp a₂ b₂ y.1.ofLp p q] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [hL, dotProduct_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]
  have hu_eq : dotProduct u (SphericalHarmonic.divFreeVSH (k + 1) ν x.1.ofLp) =
      if p = 0 then SphericalHarmonic.frameMeridionalDivFreeVSH a₁ (k + 1) ν x.1.ofLp
      else SphericalHarmonic.frameZonalDivFreeVSH b₁ (k + 1) ν x.1.ofLp := by
    fin_cases p
    · simp [u, SphericalHarmonic.frameMeridionalDivFreeVSH_def]
    · simp [u, SphericalHarmonic.frameZonalDivFreeVSH_def]
  have hv_eq : dotProduct (SphericalHarmonic.divFreeVSH (k + 1) ν y.1.ofLp) v =
      if q = 0 then SphericalHarmonic.frameMeridionalDivFreeVSH a₂ (k + 1) ν y.1.ofLp
      else SphericalHarmonic.frameZonalDivFreeVSH b₂ (k + 1) ν y.1.ofLp := by
    rw [dotProduct_comm]
    fin_cases q
    · simp [v, SphericalHarmonic.frameMeridionalDivFreeVSH_def]
    · simp [v, SphericalHarmonic.frameZonalDivFreeVSH_def]
  rw [hu_eq, hv_eq]; ring

/-- **Standard meridional/zonal VSH Mercer expansion of
$\widetilde{\Phi}_{\mathrm{div}}(\mathbf{x}, \mathbf{y})$**: entry `(p, q)` equals the degree
series of `G_μ^ν` and `H_μ^ν`. -/
theorem hasSum_divFreeTangentKernel_vsh {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (x y : S2) (p q : Fin 2) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ) *
            (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
            (if q = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν y.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν y.1.ofLp))
      (divFreeTangentKernel ψ x.1.ofLp y.1.ofLp p q) := by
  simpa only [divFreeTangentKernel_def, SphericalHarmonic.meridionalDivFreeVSH_def,
    SphericalHarmonic.zonalDivFreeVSH_def, SphericalHarmonic.frameMeridionalDivFreeVSH_def,
    SphericalHarmonic.frameZonalDivFreeVSH_def] using
    hasSum_divFreeFrameTangentKernel_vsh hψ_c3 hmercer hsumm
      (TangentialCalculus.meridionalVec x.1.ofLp) (TangentialCalculus.zonalVec x.1.ofLp)
      (TangentialCalculus.meridionalVec y.1.ofLp) (TangentialCalculus.zonalVec y.1.ofLp) x y p q

/-- Meridional/zonal VSH Mercer expansion for the multiquadric (MQ) tangential kernel. -/
theorem hasSum_mqDivFreeTangentKernel_vsh (ε : ℝ) (x y : S2) (p q : Fin 2) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * mqSphericalCoeff μ ε) *
            (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
            (if q = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν y.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν y.1.ofLp))
      (divFreeTangentKernel (mqSqProfile ε) x.1.ofLp y.1.ofLp p q) :=
  hasSum_divFreeTangentKernel_vsh
    (fun _ hs ↦ (contDiffAt_mqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    (mercer_sq_of_mercer_profile (mqSqProfile_sq ε) (hasSum_mercer_mqProfile ε))
    (summable_mqSphericalCoeff_mul_pow_mul_deg_pow ε) x y p q

/-- Meridional/zonal VSH Mercer expansion for the inverse multiquadric (IMQ) tangential kernel.
-/
theorem hasSum_imqDivFreeTangentKernel_vsh (ε : ℝ) (x y : S2) (p q : Fin 2) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * imqSphericalCoeff μ ε) *
            (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
            (if q = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν y.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν y.1.ofLp))
      (divFreeTangentKernel (imqSqProfile ε) x.1.ofLp y.1.ofLp p q) :=
  hasSum_divFreeTangentKernel_vsh
    (fun _ hs ↦ (contDiffAt_imqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    (mercer_sq_of_mercer_profile (imqSqProfile_sq ε) (hasSum_mercer_imqProfile ε))
    (summable_imqSphericalCoeff_mul_pow_mul_deg_pow ε) x y p q

/-- Meridional/zonal VSH Mercer expansion for the inverse quadratic (IQ) tangential kernel. -/
theorem hasSum_iqDivFreeTangentKernel_vsh (ε : ℝ) (x y : S2) (p q : Fin 2) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * iqSphericalCoeff μ ε) *
            (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
            (if q = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν y.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν y.1.ofLp))
      (divFreeTangentKernel (iqSqProfile ε) x.1.ofLp y.1.ofLp p q) :=
  hasSum_divFreeTangentKernel_vsh
    (fun _ hs ↦ (contDiffAt_iqSqProfile ε (by have := hs.1; positivity)).of_le (by norm_num))
    (mercer_sq_of_mercer_profile (iqSqProfile_sq ε) (hasSum_mercer_iqProfile ε))
    (summable_iqSphericalCoeff_mul_pow_mul_deg_pow ε) x y p q

/-- Meridional/zonal VSH Mercer expansion for the Gaussian (GA) tangential kernel for arbitrary
`ε : ℝ` (via `|ε|`). -/
theorem hasSum_gaDivFreeTangentKernel_vsh_abs (ε : ℝ) (x y : S2) (p q : Fin 2) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * gaSphericalCoeff μ |ε|) *
            (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
            (if q = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν y.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν y.1.ofLp))
      (divFreeTangentKernel (gaSqProfile ε) x.1.ofLp y.1.ofLp p q) :=
  hasSum_divFreeTangentKernel_vsh
    (fun _ _ ↦ (contDiff_gaSqProfile ε).contDiffAt.of_le (by norm_num))
    (mercer_sq_of_mercer_profile (gaSqProfile_sq ε) (hasSum_mercer_gaProfile_abs ε))
    (summable_ga_abs_pow ε) x y p q

/-- Meridional/zonal VSH Mercer expansion for the Gaussian (GA) tangential kernel for `0 ≤ ε`. -/
theorem hasSum_gaDivFreeTangentKernel_vsh {ε : ℝ} (hε : 0 ≤ ε) (x y : S2) (p q : Fin 2) :
    HasSum
      (fun k : ℕ ↦ let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * gaSphericalCoeff μ ε) *
            (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
            (if q = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν y.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν y.1.ofLp))
      (divFreeTangentKernel (gaSqProfile ε) x.1.ofLp y.1.ofLp p q) := by
  simpa only [abs_of_nonneg hε] using hasSum_gaDivFreeTangentKernel_vsh_abs ε x y p q

/-! ## Section 2: Shift Array $\widetilde{P}_{\mathrm{div}}$, Truncation $B E Y$, and Error Bound -/

/-- Stacked `2n × 2` tangential kernel shift array
$\widetilde{P}_{\mathrm{div}}(\mathbf{x}) = [\widetilde{\Phi}_{\mathrm{div}}(\mathbf{x},
\mathbf{y}_0)^\mathrm{T}; \dots; \widetilde{\Phi}_{\mathrm{div}}(\mathbf{x},
\mathbf{y}_{n-1})^\mathrm{T}]$. -/
def pDivArray (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2) (x : Fin 3 → ℝ) :
    Matrix (Fin (2 * n)) (Fin 2) ℝ :=
  Matrix.of fun r p ↦
    let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    let q : Fin 2 := ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩
    (divFreeTangentKernel ψ x (y i).1.ofLp)ᵀ q p

theorem pDivArray_def (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2) (x : Fin 3 → ℝ) :
    pDivArray ψ y x = Matrix.of fun r p ↦
      let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
      let q : Fin 2 := ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩
      (divFreeTangentKernel ψ x (y i).1.ofLp)ᵀ q p := by rfl

@[simp, grind =]
theorem pDivArray_apply (ψ : ℝ → ℝ) {n : ℕ} (y : Fin n → S2) (x : Fin 3 → ℝ)
    (r : Fin (2 * n)) (p : Fin 2) :
    pDivArray ψ y x r p =
      divFreeTangentKernel ψ x (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp p
        ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ := by
  rfl

/-- Reindexing sum over `k : Fin (M * (M + 2))` as the double sum `∑ μ ∈ Icc 1 M, ∑ ν ∈ Icc (-μ) μ`.
-/
theorem sum_fin_mul_add_two_eq_sum_Icc (M : ℕ) (f : ℕ → ℤ → ℝ) :
    ∑ k : Fin (M * (M + 2)),
        f (SphericalHarmonic.vshModeDegree k.1) (SphericalHarmonic.vshModeOrder k.1) =
      ∑ μ ∈ Finset.Icc 1 M, ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, f μ ν := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (k : Fin (M * (M + 2))) _ ↦
      (⟨SphericalHarmonic.vshModeDegree k.1, SphericalHarmonic.vshModeOrder k.1⟩ :
        Σ _ : ℕ, ℤ))
    (fun k _ ↦ Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨SphericalHarmonic.one_le_vshModeDegree k.1,
        SphericalHarmonic.lt_mul_add_two_iff_vshModeDegree_le.mp k.2⟩,
        Finset.mem_Icc.mpr (abs_le.mp (SphericalHarmonic.abs_vshModeOrder_le k.1))⟩)
    (fun k₁ _ k₂ _ h ↦ by
      have hd : SphericalHarmonic.vshModeDegree k₁.1 = SphericalHarmonic.vshModeDegree k₂.1 :=
        (Sigma.mk.inj h).1
      have ho : SphericalHarmonic.vshModeOrder k₁.1 = SphericalHarmonic.vshModeOrder k₂.1 :=
        eq_of_heq (Sigma.mk.inj h).2
      exact Fin.ext (by
        rw [← SphericalHarmonic.vshModeIndex_vshModeDegree_vshModeOrder k₁.1,
          ← SphericalHarmonic.vshModeIndex_vshModeDegree_vshModeOrder k₂.1, hd, ho]))
    (fun ⟨μ, ν⟩ hmem ↦ by
      rcases Finset.mem_sigma.mp hmem with ⟨hμ, hν⟩
      rcases Finset.mem_Icc.mp hμ with ⟨hμ1, hμM⟩
      have hνabs : |ν| ≤ (μ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hν)
      refine ⟨⟨SphericalHarmonic.vshModeIndex μ ν,
        SphericalHarmonic.vshModeIndex_lt_mul_add_two hμ1 hμM hνabs⟩, Finset.mem_univ _, ?_⟩
      exact Sigma.ext (SphericalHarmonic.vshModeDegree_vshModeIndex hμ1 hνabs)
        (heq_of_eq (SphericalHarmonic.vshModeOrder_vshModeIndex hμ1 hνabs)))
    (fun _ _ ↦ rfl)

private lemma vshScaledMatrixB_mul_diagE_mul_evalY_term (M : ℕ) {n : ℕ} (y : Fin n → S2)
    (c : ℕ → ℝ) (ε : ℝ) (x : Fin 3 → ℝ) (r : Fin (2 * n)) (p : Fin 2)
    (k : Fin (M * (M + 2))) :
    SphericalHarmonic.vshScaledMatrixB M y c r k *
        (Matrix.rbfQrDiagE (M * (M + 2)) ε k k * SphericalHarmonic.vshEvalMatrixY M x k p) =
      SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder k.1) *
        (ε ^ (2 * SphericalHarmonic.vshModeDegree k.1) *
          c (SphericalHarmonic.vshModeDegree k.1)) *
        (if p = 0 then
          SphericalHarmonic.meridionalDivFreeVSH (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1) x
         else
          SphericalHarmonic.zonalDivFreeVSH (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1) x) *
        (if ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ = (0 : Fin 2) then
          SphericalHarmonic.meridionalDivFreeVSH (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1)
            (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp
         else
          SphericalHarmonic.zonalDivFreeVSH (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1)
            (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp) := by
  rw [SphericalHarmonic.vshScaledMatrixB_apply, Matrix.rbfQrDiagE_apply_diag]
  have hy_eq : SphericalHarmonic.vshEvalMatrixY M x k p =
      if p = 0 then
        SphericalHarmonic.meridionalDivFreeVSH (SphericalHarmonic.vshModeDegree k.1)
          (SphericalHarmonic.vshModeOrder k.1) x
      else
        SphericalHarmonic.zonalDivFreeVSH (SphericalHarmonic.vshModeDegree k.1)
          (SphericalHarmonic.vshModeOrder k.1) x := by
    fin_cases p <;> simp
  have hv_eq : SphericalHarmonic.vshNodalMatrix M y r k =
      if ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ = (0 : Fin 2) then
        SphericalHarmonic.meridionalDivFreeVSH (SphericalHarmonic.vshModeDegree k.1)
          (SphericalHarmonic.vshModeOrder k.1)
          (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp
      else
        SphericalHarmonic.zonalDivFreeVSH (SphericalHarmonic.vshModeDegree k.1)
          (SphericalHarmonic.vshModeOrder k.1)
          (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp := by
    let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm
    · have hr : r = ⟨2 * i.1, by change 2 * (r.1 / 2) < 2 * n; omega⟩ :=
        Fin.ext (by change r.1 = 2 * (r.1 / 2); omega)
      have hq : (⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ : Fin 2) = 0 := Fin.ext hm
      rw [hq, ite_eq_left (by decide)]
      conv_lhs => rw [hr]
      rw [SphericalHarmonic.vshNodalMatrix_apply_even]
    · have hr : r = ⟨2 * i.1 + 1, by change 2 * (r.1 / 2) + 1 < 2 * n; omega⟩ :=
        Fin.ext (by change r.1 = 2 * (r.1 / 2) + 1; omega)
      have hq : (⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ : Fin 2) = 1 := Fin.ext hm
      rw [hq, ite_eq_right (by decide)]
      conv_lhs => rw [hr]
      rw [SphericalHarmonic.vshNodalMatrix_apply_odd]
  rw [hy_eq, hv_eq]; ring

/-- Entrywise finite-degree modal expansion of the truncated product
`vshScaledMatrixB M y c * rbfQrDiagE (M * (M + 2)) ε * vshEvalMatrixY M x`. -/
theorem vshScaledMatrixB_mul_diagE_mul_evalY_eq_sum_Icc (M : ℕ) {n : ℕ} (y : Fin n → S2)
    (c : ℕ → ℝ) (ε : ℝ) (x : Fin 3 → ℝ) (r : Fin (2 * n)) (p : Fin 2) :
    (SphericalHarmonic.vshScaledMatrixB M y c * Matrix.rbfQrDiagE (M * (M + 2)) ε *
        SphericalHarmonic.vshEvalMatrixY M x) r p =
      ∑ μ ∈ Finset.Icc 1 M, ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ) *
          (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x
            else SphericalHarmonic.zonalDivFreeVSH μ ν x) *
          (if ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ = (0 : Fin 2) then
            SphericalHarmonic.meridionalDivFreeVSH μ ν
              (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp
           else
            SphericalHarmonic.zonalDivFreeVSH μ ν
              (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hmul (k : Fin (M * (M + 2))) :
      (Matrix.rbfQrDiagE (M * (M + 2)) ε * SphericalHarmonic.vshEvalMatrixY M x) k p =
        Matrix.rbfQrDiagE (M * (M + 2)) ε k k * SphericalHarmonic.vshEvalMatrixY M x k p := by
    simp [Matrix.rbfQrDiagE_def, Matrix.diagonal_mul]
  simp_rw [hmul, vshScaledMatrixB_mul_diagE_mul_evalY_term]
  exact sum_fin_mul_add_two_eq_sum_Icc M fun μ ν ↦
    SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ) *
      (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x
        else SphericalHarmonic.zonalDivFreeVSH μ ν x) *
      (if ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ = (0 : Fin 2) then
        SphericalHarmonic.meridionalDivFreeVSH μ ν
          (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp
       else
        SphericalHarmonic.zonalDivFreeVSH μ ν
          (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp)

/-- Exact infinite VSH `HasSum` factorization of the tangential kernel shift array
$\widetilde{P}_{\mathrm{div}}(\mathbf{x})$. -/
theorem hasSum_pDivArray_vsh {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    {n : ℕ} (y : Fin n → S2) (x : S2) :
    HasSum
      (fun k : ℕ ↦ Matrix.of fun (r : Fin (2 * n)) (p : Fin 2) ↦
        let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ) *
            (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
            (if ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ = (0 : Fin 2) then
              SphericalHarmonic.meridionalDivFreeVSH μ ν
                (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp
             else
              SphericalHarmonic.zonalDivFreeVSH μ ν
                (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp))
      (pDivArray ψ y x.1.ofLp) := by
  have hpi : HasSum
      (fun k : ℕ ↦ fun (r : Fin (2 * n)) (p : Fin 2) ↦
        let μ := k + 1
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ) *
            (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
            (if ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ = (0 : Fin 2) then
              SphericalHarmonic.meridionalDivFreeVSH μ ν
                (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp
             else
              SphericalHarmonic.zonalDivFreeVSH μ ν
                (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩).1.ofLp))
      (fun r p ↦ pDivArray ψ y x.1.ofLp r p) := by
    rw [Pi.hasSum]; intro r
    rw [Pi.hasSum]; intro p
    simpa only [pDivArray_apply] using
      hasSum_divFreeTangentKernel_vsh hψ_c3 hmercer hsumm x
        (y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩) p ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩
  let φ : (Fin (2 * n) → Fin 2 → ℝ) →+ Matrix (Fin (2 * n)) (Fin 2) ℝ :=
    ⟨⟨Matrix.of, rfl⟩, fun _ _ ↦ rfl⟩
  exact hpi.map φ
    (continuous_id.matrixOf :
      Continuous (Matrix.of : (Fin (2 * n) → Fin 2 → ℝ) → Matrix (Fin (2 * n)) (Fin 2) ℝ))

private lemma abs_frameMeridionalOrZonal_le (v : Fin 3 → ℝ) (hv : dotProduct v v = 1)
    (μ : ℕ) (ν : ℤ) (z : S2) :
    |dotProduct v (SphericalHarmonic.divFreeVSH μ ν z.1.ofLp)| ≤ ((μ : ℝ) + 1) ^ 2 := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 v)
    (WithLp.toLp 2 (SphericalHarmonic.divFreeVSH μ ν z.1.ofLp))
  have hinner : ⟪(WithLp.toLp 2 v : E3),
      WithLp.toLp 2 (SphericalHarmonic.divFreeVSH μ ν z.1.ofLp)⟫_ℝ =
      dotProduct v (SphericalHarmonic.divFreeVSH μ ν z.1.ofLp) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hv_norm : ‖(WithLp.toLp 2 v : E3)‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 v : E3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simpa only [dotProduct, sq] using hv
    nlinarith [norm_nonneg (WithLp.toLp 2 v : E3)]
  rw [hinner, hv_norm, one_mul] at hcs
  exact hcs.trans (SphericalHarmonic.norm_divFreeVSH_sphere_le_pow μ ν z)

private lemma abs_meridionalOrZonal_sphere_le (p : Fin 2) (μ : ℕ) (ν : ℤ) (z : S2) :
    |if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν z.1.ofLp
      else SphericalHarmonic.zonalDivFreeVSH μ ν z.1.ofLp| ≤ ((μ : ℝ) + 1) ^ 2 := by
  have hf := TangentialCalculus.isSphereTangentFrame_meridional_zonal_sphere z
  fin_cases p
  · simpa [SphericalHarmonic.meridionalDivFreeVSH_def,
      SphericalHarmonic.frameMeridionalDivFreeVSH_def] using
      abs_frameMeridionalOrZonal_le _ hf.isUnitNormal_first.dotProduct_self μ ν z
  · simpa [SphericalHarmonic.zonalDivFreeVSH_def,
      SphericalHarmonic.frameZonalDivFreeVSH_def] using
      abs_frameMeridionalOrZonal_le _ hf.isUnitNormal_second.dotProduct_self μ ν z

/-- **Uniform truncation error bound over $\mathbf{x} \in \mathbb{S}^2$**: every entry of the
truncation remainder $\widetilde{P}_{\mathrm{div}}(\mathbf{x}) - B E Y(\mathbf{x})$ is bounded
uniformly over $\mathbf{x} \in \mathbb{S}^2$ by twice the degree-`> M` modal tail. -/
theorem abs_pDivArray_sub_vshScaledMatrixB_mul_le {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    (M : ℕ) {n : ℕ} (y : Fin n → S2) (x : S2) (r : Fin (2 * n)) (p : Fin 2) :
    |pDivArray ψ y x.1.ofLp r p -
        (SphericalHarmonic.vshScaledMatrixB M y c * Matrix.rbfQrDiagE (M * (M + 2)) ε *
          SphericalHarmonic.vshEvalMatrixY M x.1.ofLp) r p| ≤
      2 * ∑' k : ℕ, |c (k + M + 1) * ε ^ (2 * (k + M + 1))| *
        (((k + M + 1 : ℕ) : ℝ) + 1) ^ 5 := by
  let q : Fin 2 := ⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩
  let yi : S2 := y ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
  let term : ℕ → ℝ := fun k ↦ let μ := k + 1
    ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
      SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ) *
        (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
          else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
        (if q = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν yi.1.ofLp
          else SphericalHarmonic.zonalDivFreeVSH μ ν yi.1.ofLp)
  have hsum : HasSum term (pDivArray ψ y x.1.ofLp r p) := by
    simpa [pDivArray_apply, q, yi, term] using
      hasSum_divFreeTangentKernel_vsh hψ_c3 hmercer hsumm x yi p q
  have hpart :
      (SphericalHarmonic.vshScaledMatrixB M y c * Matrix.rbfQrDiagE (M * (M + 2)) ε *
        SphericalHarmonic.vshEvalMatrixY M x.1.ofLp) r p =
      ∑ k ∈ Finset.range M, term k := by
    rw [vshScaledMatrixB_mul_diagE_mul_evalY_eq_sum_Icc]
    have heq : Finset.Icc 1 M = (Finset.range M).image (· + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
      · rintro ⟨hm1, hmM⟩; exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [heq, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hterm_le (k : ℕ) :
      |term k| ≤ 2 * (|c (k + 1) * ε ^ (2 * (k + 1))| * (((k + 1 : ℕ) : ℝ) + 1) ^ 5) := by
    dsimp only [term]; set μ := k + 1
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 (ν : ℤ) :
        |SphericalHarmonic.halvedOrderWeight ν * (ε ^ (2 * μ) * c μ) *
            (if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp) *
            (if q = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν yi.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν yi.1.ofLp)| ≤
          |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 4 := by
      have hw : |SphericalHarmonic.halvedOrderWeight ν| ≤ 1 := by
        rw [abs_of_pos (SphericalHarmonic.halvedOrderWeight_pos ν),
          SphericalHarmonic.halvedOrderWeight_def]; split_ifs <;> norm_num
      have hx_le := abs_meridionalOrZonal_sphere_le p μ ν x
      have hy_le := abs_meridionalOrZonal_sphere_le q μ ν yi
      rw [abs_mul, abs_mul, abs_mul, mul_comm (ε ^ (2 * μ)) (c μ)]
      calc |SphericalHarmonic.halvedOrderWeight ν| * |c μ * ε ^ (2 * μ)| *
            |if p = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν x.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν x.1.ofLp| *
            |if q = 0 then SphericalHarmonic.meridionalDivFreeVSH μ ν yi.1.ofLp
              else SphericalHarmonic.zonalDivFreeVSH μ ν yi.1.ofLp|
          ≤ 1 * |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 2 * ((μ : ℝ) + 1) ^ 2 := by gcongr
        _ = |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 4 := by ring
    refine (Finset.sum_le_sum fun ν _ ↦ h1 ν).trans ?_
    rw [Finset.sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul]
    have hcard : (((μ + 1 + (μ : ℤ)).toNat : ℕ) : ℝ) ≤ 2 * ((μ : ℝ) + 1) := by
      have hnat : (μ + 1 + (μ : ℤ)).toNat = 2 * μ + 1 := by omega
      rw [hnat]; push_cast; linarith
    calc (((μ + 1 + (μ : ℤ)).toNat : ℕ) : ℝ) * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 4)
        ≤ (2 * ((μ : ℝ) + 1)) * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 4) := by gcongr
      _ = 2 * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 5) := by ring
  have hsumm_term : Summable term :=
    Summable.of_norm_bounded
      (((hsumm 5).comp_injective (add_left_injective 1)).mul_left 2) hterm_le
  have htail_hasSum := (hasSum_nat_add_iff' M).mpr hsum
  have hsub_eq : pDivArray ψ y x.1.ofLp r p -
      (SphericalHarmonic.vshScaledMatrixB M y c * Matrix.rbfQrDiagE (M * (M + 2)) ε *
        SphericalHarmonic.vshEvalMatrixY M x.1.ofLp) r p = ∑' k : ℕ, term (k + M) := by
    rw [hpart, ← htail_hasSum.tsum_eq]
  have hsumm_shift : Summable (fun k : ℕ ↦ term (k + M)) :=
    (summable_nat_add_iff M).mpr hsumm_term
  have hsumm_bd :
      Summable (fun k : ℕ ↦
        2 * (|c (k + M + 1) * ε ^ (2 * (k + M + 1))| * (((k + M + 1 : ℕ) : ℝ) + 1) ^ 5)) :=
    (((hsumm 5).comp_injective (fun a b h ↦
      Nat.add_right_cancel (Nat.add_right_cancel h))).mul_left 2)
  rw [hsub_eq, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hsumm_shift.norm).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ by
    simpa only [Real.norm_eq_abs, Nat.add_right_comm] using hterm_le (k + M))
    hsumm_shift.norm hsumm_bd

/-- Convergence `B E Y(x) → P̃_div(x)` as truncation degree `M → ∞` (uniformly in `x : S2`). -/
theorem tendsto_vshScaledMatrixB_mul_diagE_mul_evalY {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : ∀ p : ℕ, Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p))
    {n : ℕ} (y : Fin n → S2) (x : S2) :
    Tendsto
      (fun M : ℕ ↦ SphericalHarmonic.vshScaledMatrixB M y c * Matrix.rbfQrDiagE (M * (M + 2)) ε *
        SphericalHarmonic.vshEvalMatrixY M x.1.ofLp)
      atTop (𝓝 (pDivArray ψ y x.1.ofLp)) := by
  have ht_pi : Tendsto
      (fun M : ℕ ↦ fun (r : Fin (2 * n)) (p : Fin 2) ↦
        (SphericalHarmonic.vshScaledMatrixB M y c * Matrix.rbfQrDiagE (M * (M + 2)) ε *
          SphericalHarmonic.vshEvalMatrixY M x.1.ofLp) r p)
      atTop (𝓝 fun (r : Fin (2 * n)) (p : Fin 2) ↦ pDivArray ψ y x.1.ofLp r p) := by
    rw [tendsto_pi_nhds]; intro r
    rw [tendsto_pi_nhds]; intro p
    have ht_tail : Tendsto
        (fun M : ℕ ↦ 2 * ∑' k : ℕ, |c (k + M + 1) * ε ^ (2 * (k + M + 1))| *
          (((k + M + 1 : ℕ) : ℝ) + 1) ^ 5)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, |c (k + (M + 1)) * ε ^ (2 * (k + (M + 1)))| *
          (((k + (M + 1) : ℕ) : ℝ) + 1) ^ 5) atTop (𝓝 0) :=
        (tendsto_sum_nat_add (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 5)).comp
          (tendsto_add_atTop_nat 1)
      simpa only [← Nat.add_assoc, mul_zero] using h0.const_mul 2
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) ht_tail
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_pDivArray_sub_vshScaledMatrixB_mul_le hψ_c3 hmercer hsumm M y x r p
  have hof :
      Continuous (Matrix.of : (Fin (2 * n) → Fin 2 → ℝ) → Matrix (Fin (2 * n)) (Fin 2) ℝ) :=
    continuous_id.matrixOf
  exact hof.continuousAt.tendsto.comp ht_pi

/-! ## Section 3: Vector RBF-QR Basis, Span Equivalence, and $\varepsilon$-Independent QR -/

/-- Reindexed truncated coefficient matrix `B : Matrix (Fin (2 * n)) (Fin (2 * n + N₂)) ℝ`
for degree truncation `M * (M + 2) = 2 * n + N₂`. -/
def vshTruncatedCoeffB (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n + N₂)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin (2 * n))) (finCongr hsplit)
    (SphericalHarmonic.vshScaledMatrixB M y c)

theorem vshTruncatedCoeffB_def (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) :
    vshTruncatedCoeffB M hsplit y c =
      Matrix.reindex (Equiv.refl (Fin (2 * n))) (finCongr hsplit)
        (SphericalHarmonic.vshScaledMatrixB M y c) := by rfl

/-- Pure unscaled nodal matrix `B_pure : Matrix (Fin (2 * n)) (Fin (2 * n + N₂)) ℝ` for
$\varepsilon$- and kernel-independent QR factorization. -/
def vshNodalPureB (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) : Matrix (Fin (2 * n)) (Fin (2 * n + N₂)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin (2 * n))) (finCongr hsplit)
    (SphericalHarmonic.vshNodalMatrix M y)

theorem vshNodalPureB_def (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) :
    vshNodalPureB M hsplit y =
      Matrix.reindex (Equiv.refl (Fin (2 * n))) (finCongr hsplit)
        (SphericalHarmonic.vshNodalMatrix M y) := by rfl

/-- Reindexed truncated evaluation matrix `Y : Matrix (Fin (2 * n + N₂)) (Fin 2) ℝ`. -/
def vshTruncatedEvalY (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (x : Fin 3 → ℝ) : Matrix (Fin (2 * n + N₂)) (Fin 2) ℝ :=
  Matrix.reindex (finCongr hsplit) (Equiv.refl (Fin 2)) (SphericalHarmonic.vshEvalMatrixY M x)

theorem vshTruncatedEvalY_def (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (x : Fin 3 → ℝ) :
    vshTruncatedEvalY M hsplit x =
      Matrix.reindex (finCongr hsplit) (Equiv.refl (Fin 2))
        (SphericalHarmonic.vshEvalMatrixY M x) := by rfl

/-- Diagonal column scaling identity relating `vshTruncatedCoeffB` to `vshNodalPureB`. -/
theorem vshTruncatedCoeffB_eq_vshNodalPureB_mul_diagonal (M : ℕ) {n N₂ : ℕ}
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) :
    vshTruncatedCoeffB M hsplit y c =
      vshNodalPureB M hsplit y *
        Matrix.diagonal fun k : Fin (2 * n + N₂) ↦
          c (SphericalHarmonic.vshModeDegree k.1) *
            SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder k.1) := by
  ext r k
  simp [vshTruncatedCoeffB_def, vshNodalPureB_def, Matrix.mul_diagonal]

/-- The `2 × 2n` Vector RBF-QR tangential basis matrix
$(\widetilde{B}_{\mathrm{div}} Y)^\mathrm{T}$. -/
def vectorRbfQrBasis (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin (2 * n)) ℝ :=
  (Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε * vshTruncatedEvalY M hsplit x)ᵀ

theorem vectorRbfQrBasis_def (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (x : Fin 3 → ℝ) :
    vectorRbfQrBasis M hsplit y c ε x =
      (Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε *
        vshTruncatedEvalY M hsplit x)ᵀ := by rfl

/-- Ambient 3D lift of the `j`-th column of the Vector RBF-QR basis (`j : Fin (2 * n)`):
a linear combination of globally smooth divergence-free vector spherical harmonics
`divFreeVSH μ ν` with coefficients given by row `j` of `rbfQrBtilde`. -/
def vectorRbfQrFieldBasis (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (j : Fin (2 * n)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ k : Fin (2 * n + N₂),
    Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k •
      SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree k.1)
        (SphericalHarmonic.vshModeOrder k.1) x

theorem vectorRbfQrFieldBasis_def (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (j : Fin (2 * n)) (x : Fin 3 → ℝ) :
    vectorRbfQrFieldBasis M hsplit y c ε j x =
      ∑ k : Fin (2 * n + N₂),
        Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k •
          SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1) x := by rfl

/-- Global $C^\infty$ smoothness of every Vector RBF-QR ambient basis vector field on `ℝ³`. -/
theorem contDiff_vectorRbfQrFieldBasis (M : ℕ) {n N₂ : ℕ}
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ)
    (j : Fin (2 * n)) :
    ContDiff ℝ (⊤ : ℕ∞) (vectorRbfQrFieldBasis M hsplit y c ε j) := by
  have heq : vectorRbfQrFieldBasis M hsplit y c ε j = fun x ↦
      ∑ k : Fin (2 * n + N₂),
        Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k •
          SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1) x := rfl
  rw [heq]
  exact ContDiff.sum fun k _ ↦
    (SphericalHarmonic.contDiff_divFreeVSH _ _).const_smul _

/-- Tangency of every Vector RBF-QR basis vector field everywhere in `ℝ³`. -/
@[simp, grind =]
theorem dotProduct_self_vectorRbfQrFieldBasis (M : ℕ) {n N₂ : ℕ}
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ)
    (j : Fin (2 * n)) (x : Fin 3 → ℝ) :
    dotProduct x (vectorRbfQrFieldBasis M hsplit y c ε j x) = 0 := by
  rw [vectorRbfQrFieldBasis_def, dotProduct_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [dotProduct_smul, SphericalHarmonic.dotProduct_self_divFreeVSH, smul_zero]

/-- Exact surface divergence-freeness of every Vector RBF-QR basis vector field on $\mathbb{S}^2$.
-/
@[simp, grind =]
theorem vecSurfaceDiv_vectorRbfQrFieldBasis_sphere (M : ℕ) {n N₂ : ℕ}
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ)
    (j : Fin (2 * n)) (x : S2) :
    TangentialCalculus.vecSurfaceDiv x.1.ofLp
      (vectorRbfQrFieldBasis M hsplit y c ε j) x.1.ofLp = 0 := by
  have heq : vectorRbfQrFieldBasis M hsplit y c ε j = TangentialCalculus.surfaceCurl
      (fun z ↦ ∑ k : Fin (2 * n + N₂),
        Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
          SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1) z) := by
    funext z; rw [vectorRbfQrFieldBasis_def]
    have hdiff (k : Fin (2 * n + N₂)) : DifferentiableAt ℝ (fun w ↦
        Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
          SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1) w) z :=
      ((contDiff_const.mul (SphericalHarmonic.contDiff_cartesianRealHarmonic _ _)).differentiable
        (by simp)).differentiableAt
    have hind : ∀ S : Finset (Fin (2 * n + N₂)),
        TangentialCalculus.surfaceCurl (fun w ↦ ∑ k ∈ S,
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k *
            SphericalHarmonic.cartesianRealHarmonic (SphericalHarmonic.vshModeDegree k.1)
              (SphericalHarmonic.vshModeOrder k.1) w) z =
        ∑ k ∈ S, Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j k •
          SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree k.1)
            (SphericalHarmonic.vshModeOrder k.1) z := by
      intro S; induction S using Finset.cons_induction with
      | empty => simp
      | cons a S ha ih =>
        simp only [Finset.sum_cons]
        rw [TangentialCalculus.surfaceCurl_add (hdiff a)
          (DifferentiableAt.fun_sum fun b (_ : b ∈ S) ↦ hdiff b),
          ih, TangentialCalculus.surfaceCurl_const_smul, SphericalHarmonic.divFreeVSH_def]
    exact (hind Finset.univ).symm
  rw [heq]; exact TangentialCalculus.vecSurfaceDiv_surfaceCurl_sphere_of_contDiff_top
    (ContDiff.sum fun _ _ ↦ contDiff_const.mul
      (SphericalHarmonic.contDiff_cartesianRealHarmonic _ _)) x

/-- Projecting `vectorRbfQrFieldBasis` onto the standard meridional/zonal frame recovers the `j`-th
column of `vectorRbfQrBasis` everywhere on $\mathbb{R}^3$. -/
theorem transpose_tangentBasisMatrix_mulVec_vectorRbfQrFieldBasis (M : ℕ) {n N₂ : ℕ}
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ)
    (j : Fin (2 * n)) (x : Fin 3 → ℝ) (p : Fin 2) :
    ((TangentialCalculus.tangentBasisMatrix (TangentialCalculus.meridionalVec x)
        (TangentialCalculus.zonalVec x))ᵀ *ᵥ
        vectorRbfQrFieldBasis M hsplit y c ε j x) p =
      vectorRbfQrBasis M hsplit y c ε x p j := by
  rw [TangentialCalculus.transpose_tangentBasisMatrix_mulVec]
  fin_cases p
  · change dotProduct (TangentialCalculus.meridionalVec x)
        (vectorRbfQrFieldBasis M hsplit y c ε j x) =
      vectorRbfQrBasis M hsplit y c ε x 0 j
    rw [vectorRbfQrFieldBasis_def, dotProduct_sum, vectorRbfQrBasis_def, Matrix.transpose_apply,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((finCongr hsplit).symm k).1 = k.1 := rfl
    simp only [dotProduct_smul, smul_eq_mul, vshTruncatedEvalY_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [SphericalHarmonic.vshEvalMatrixY_apply_zero, SphericalHarmonic.meridionalDivFreeVSH_def, hk]
  · change dotProduct (TangentialCalculus.zonalVec x)
        (vectorRbfQrFieldBasis M hsplit y c ε j x) =
      vectorRbfQrBasis M hsplit y c ε x 1 j
    rw [vectorRbfQrFieldBasis_def, dotProduct_sum, vectorRbfQrBasis_def, Matrix.transpose_apply,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((finCongr hsplit).symm k).1 = k.1 := rfl
    simp only [dotProduct_smul, smul_eq_mul, vshTruncatedEvalY_def, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [SphericalHarmonic.vshEvalMatrixY_apply_one, SphericalHarmonic.zonalDivFreeVSH_def, hk]

/-- At every unit normal `x` (including the poles of $\mathbb{S}^2$), the `j`-th column of
`vectorRbfQrBasis` lifts back to `vectorRbfQrFieldBasis` via `[meridionalVec x  zonalVec x]`. -/
theorem tangentBasisMatrix_mulVec_vectorRbfQrBasis_col (M : ℕ) {n N₂ : ℕ}
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ)
    (j : Fin (2 * n)) {x : Fin 3 → ℝ} (hx : TangentialCalculus.IsUnitNormal x) :
    TangentialCalculus.tangentBasisMatrix (TangentialCalculus.meridionalVec x)
        (TangentialCalculus.zonalVec x) *ᵥ
        (fun p ↦ vectorRbfQrBasis M hsplit y c ε x p j) =
      vectorRbfQrFieldBasis M hsplit y c ε j x := by
  have hf := TangentialCalculus.isSphereTangentFrame_meridional_zonal hx
  have hproj :
      (TangentialCalculus.tangentBasisMatrix (TangentialCalculus.meridionalVec x)
          (TangentialCalculus.zonalVec x))ᵀ *ᵥ vectorRbfQrFieldBasis M hsplit y c ε j x =
        fun p ↦ vectorRbfQrBasis M hsplit y c ε x p j := by
    ext p; exact transpose_tangentBasisMatrix_mulVec_vectorRbfQrFieldBasis M hsplit y c ε j x p
  rw [← hproj, Matrix.mulVec_mulVec, hf.tangentBasisMatrix_mul_transpose_self,
    TangentialCalculus.tangentProj_mulVec_eq_self
      (dotProduct_self_vectorRbfQrFieldBasis _ _ _ _ _ _ _)]

/-- Invertibility of the leading square block of `vshTruncatedCoeffB M hsplit y c` for a
$\mu_0$-unisolvent node set `y` when `c μ ≠ 0` for `1 ≤ μ ≤ μ₀`. -/
theorem isUnit_det_leftSquareBlock_vshTruncatedCoeffB {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) (c : ℕ → ℝ)
    (hc : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c μ ≠ 0) :
    IsUnit (Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c)).det :=
  SphericalHarmonic.isUnit_det_leftSquareBlock_vshScaledMatrixB hsize hsplit hy c hc

/-- **Exact column-space equivalence**: when `y` is $\mu_0$-unisolvent, `c μ ≠ 0` for
`1 ≤ μ ≤ μ₀`, and `ε ≠ 0`, the columns of `(vshTruncatedCoeffB * rbfQrDiagE * vshTruncatedEvalY)ᵀ`
and `vectorRbfQrBasis` span the exact same subspace of `Fin 2 → ℝ`. -/
theorem vectorRbfQrBasis_colSpace_eq {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) (c : ℕ → ℝ)
    (hc : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c μ ≠ 0) {ε : ℝ} (hε : ε ≠ 0) (x : Fin 3 → ℝ) :
    {v : Fin 2 → ℝ | ∃ w : Fin (2 * n) → ℝ,
        (vshTruncatedCoeffB M hsplit y c * Matrix.rbfQrDiagE (2 * n + N₂) ε *
          vshTruncatedEvalY M hsplit x)ᵀ *ᵥ w = v} =
      {v : Fin 2 → ℝ | ∃ w' : Fin (2 * n) → ℝ,
        vectorRbfQrBasis M hsplit y c ε x *ᵥ w' = v} :=
  Matrix.colSpace_transpose_rbfQr_eq
    (isUnit_det_leftSquareBlock_vshTruncatedCoeffB hsize hsplit hy c hc) hε _

/-- **Full block QR basis theorem**: gives `Q ∈ unitaryGroup`, invertible upper-triangular `R₁`,
`R₂`, QR-choice invariance, invertible transition `Q * R₁ * E₁`, and exact factorization and span
equivalence for all `ε ≠ 0`. -/
theorem exists_qr_vectorRbfQrBasis {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) (c : ℕ → ℝ)
    (hc : ∀ μ, 1 ≤ μ → μ ≤ μ₀ → c μ ≠ 0) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin (2 * n)) ℝ,
      ∃ (R₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (R₂ : Matrix (Fin (2 * n)) (Fin N₂) ℝ),
        R₁.IsUpperTriangular ∧ IsUnit R₁.det ∧
          Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c) = Q * R₁ ∧
          Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c) = Q * R₂ ∧
          R₁⁻¹ * R₂ =
            (Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c))⁻¹ *
              Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c) ∧
          ∀ {ε : ℝ}, ε ≠ 0 → IsUnit (Q * R₁ * Matrix.rbfQrDiagE1 (2 * n) ε).det ∧
            ∀ x : Fin 3 → ℝ,
              vshTruncatedCoeffB M hsplit y c * Matrix.rbfQrDiagE (2 * n + N₂) ε *
                  vshTruncatedEvalY M hsplit x =
                Q * R₁ * Matrix.rbfQrDiagE1 (2 * n) ε *
                  (Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε *
                    vshTruncatedEvalY M hsplit x) ∧
              {v : Fin 2 → ℝ | ∃ w : Fin (2 * n) → ℝ,
                  (vshTruncatedCoeffB M hsplit y c * Matrix.rbfQrDiagE (2 * n + N₂) ε *
                    vshTruncatedEvalY M hsplit x)ᵀ *ᵥ w = v} =
                {v : Fin 2 → ℝ | ∃ w' : Fin (2 * n) → ℝ,
                  vectorRbfQrBasis M hsplit y c ε x *ᵥ w' = v} := by
  obtain ⟨Q, hQ, R₁, R₂, htri, hR₁, hL, hR, hinv, h_eps⟩ :=
    Matrix.exists_rbfQr_basis_factorization
      (isUnit_det_leftSquareBlock_vshTruncatedCoeffB hsize hsplit hy c hc)
  exact ⟨Q, hQ, R₁, R₂, htri, hR₁, hL, hR, hinv, fun hε ↦
    ⟨(h_eps hε).1, fun x ↦ (h_eps hε).2 (vshTruncatedEvalY M hsplit x)⟩⟩

/-- **Shape- and kernel-independent QR factorization**: a single QR factorization
`(Q_pure, R₁, R₂)` of `vshNodalPureB` (independent of `ε` and of the radial kernel) generates
`rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε` for all `ε : ℝ` and all kernel coefficients `c`
that are nonzero up to degree `M`. -/
theorem exists_eps_indep_qr_vectorRbfQr {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) :
    ∃ Q_pure ∈ Matrix.unitaryGroup (Fin (2 * n)) ℝ,
      ∃ (R₁ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (R₂ : Matrix (Fin (2 * n)) (Fin N₂) ℝ),
        R₁.IsUpperTriangular ∧ IsUnit R₁.det ∧
          Matrix.leftSquareBlock (vshNodalPureB M hsplit y) = Q_pure * R₁ ∧
          Matrix.rightRectBlock (vshNodalPureB M hsplit y) = Q_pure * R₂ ∧
          ∀ {c : ℕ → ℝ}, (∀ μ, 1 ≤ μ → μ ≤ M → c μ ≠ 0) → ∀ ε : ℝ,
            let d : Fin (2 * n + N₂) → ℝ := fun k ↦
              c (SphericalHarmonic.vshModeDegree k.1) *
                SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder k.1)
            Matrix.leftSquareBlock (Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε) = 1 ∧
              Matrix.rightRectBlock (Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε) =
                (R₁⁻¹ * R₂) ⊙ Matrix.rbfQrCoeffEtilde d ε := by
  have hB : IsUnit (Matrix.leftSquareBlock (vshNodalPureB M hsplit y)).det := by
    have heq : Matrix.leftSquareBlock (vshNodalPureB M hsplit y) =
        Matrix.reindex (Equiv.refl (Fin (2 * n))) (finCongr hsize.symm)
          (SphericalHarmonic.vshNodalMatrix μ₀ y) := by
      ext i j; have hi := i.2
      simp only [Matrix.leftSquareBlock_apply, vshNodalPureB_def, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
      let idx : Fin n := ⟨i.1 / 2, Nat.div_lt_of_lt_mul hi⟩
      rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
      · have him : i = ⟨2 * idx.1, by change 2 * (i.1 / 2) < 2 * n; omega⟩ :=
          Fin.ext (by change i.1 = 2 * (i.1 / 2); omega)
        rw [him, SphericalHarmonic.vshNodalMatrix_apply_even,
          SphericalHarmonic.vshNodalMatrix_apply_even]; rfl
      · have him : i = ⟨2 * idx.1 + 1, by change 2 * (i.1 / 2) + 1 < 2 * n; omega⟩ :=
          Fin.ext (by change i.1 = 2 * (i.1 / 2) + 1; omega)
        rw [him, SphericalHarmonic.vshNodalMatrix_apply_odd,
          SphericalHarmonic.vshNodalMatrix_apply_odd]; rfl
    rw [heq]; exact (SphericalHarmonic.isDivFreeVSHUnisolvent_iff_isUnit_det hsize y).mp hy
  obtain ⟨Q_pure, hQ, R₁, R₂, htri, hR₁, hL, hR, hall⟩ :=
    Matrix.exists_eps_indep_qr_rbfQrBtilde hB
  refine ⟨Q_pure, hQ, R₁, R₂, htri, hR₁, hL, hR, fun {c} hc ε ↦ ?_⟩
  let d : Fin (2 * n + N₂) → ℝ := fun k ↦
    c (SphericalHarmonic.vshModeDegree k.1) *
      SphericalHarmonic.halvedOrderWeight (SphericalHarmonic.vshModeOrder k.1)
  have hd : ∀ k : Fin (2 * n + N₂), d k ≠ 0 := fun k ↦
    mul_ne_zero (hc _ (SphericalHarmonic.one_le_vshModeDegree k.1)
      (SphericalHarmonic.lt_mul_add_two_iff_vshModeDegree_le.mp (lt_of_lt_of_eq k.2 hsplit.symm)))
      (SphericalHarmonic.halvedOrderWeight_pos _).ne'
  rw [vshTruncatedCoeffB_eq_vshNodalPureB_mul_diagonal]
  exact hall hd ε

/-- **General node counts $2n \ne \mu_0(\mu_0 + 2)$**: when `1 ≤ n`, `2 * n < μ₀ * (μ₀ + 2)` at
`μ₀ = minTruncationDegree n`, and `1 ≤ N₂`, moving split columns into `R₂` forces `rbfQrEtilde`
to contain constant `ε ^ 0 = 1` entries. -/
theorem vectorRbfQr_general_nodeCount_split_degree {n N₂ : ℕ} (hn : 1 ≤ n)
    (hlt : 2 * n < SphericalHarmonic.minTruncationDegree n *
      (SphericalHarmonic.minTruncationDegree n + 2)) (hN₂ : 1 ≤ N₂) :
    ∃ (i : Fin (2 * n)) (j : Fin N₂), ∀ ε : ℝ, Matrix.rbfQrEtilde (2 * n) N₂ ε i j = 1 :=
  Matrix.exists_rbfQrEtilde_eq_one_of_two_mul_lt_minTruncationDegree hn hlt hN₂

/-- At `ε = 0` in the square-degree case `2 * n = μ₀ * (μ₀ + 2)`, each Vector RBF-QR field basis
element coincides identically with `divFreeVSH (vshModeDegree j.1) (vshModeOrder j.1)`. -/
theorem vectorRbfQrFieldBasis_zero {μ₀ M n N₂ : ℕ} (hsize : 2 * n = μ₀ * (μ₀ + 2))
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) (j : Fin (2 * n))
    (x : Fin 3 → ℝ) :
    vectorRbfQrFieldBasis M hsplit y c 0 j x =
      SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree j.1)
        (SphericalHarmonic.vshModeOrder j.1) x := by
  rw [vectorRbfQrFieldBasis_def]
  let e : Fin (2 * n) ⊕ Fin N₂ ≃ Fin (2 * n + N₂) := finSumFinEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hleft :
      (∑ i : Fin (2 * n),
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) 0 j (e (Sum.inl i)) •
            SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree (e (Sum.inl i)).1)
              (SphericalHarmonic.vshModeOrder (e (Sum.inl i)).1) x) =
        SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree j.1)
          (SphericalHarmonic.vshModeOrder j.1) x := by
    rw [Finset.sum_eq_single j]
    · have hfin : e (Sum.inl j) = Fin.castAdd N₂ j := rfl
      rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_eq, one_smul]; rfl
    · intro i _ hi
      have hfin : e (Sum.inl i) = Fin.castAdd N₂ i := rfl
      rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_ne hi.symm, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hright :
      (∑ i : Fin N₂,
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) 0 j (e (Sum.inr i)) •
            SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree (e (Sum.inr i)).1)
              (SphericalHarmonic.vshModeOrder (e (Sum.inr i)).1) x) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfin : e (Sum.inr i) = Fin.natAdd (2 * n) i := rfl
    have h0 : Matrix.rbfQrEtilde (2 * n) N₂ 0 j i = 0 := by
      have hid := Matrix.rbfQrEtilde_zero μ₀ N₂
      have hre : Matrix.rbfQrEtilde (2 * n) N₂ 0 j i =
          Matrix.rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ 0 (finCongr hsize j) i := by
        simp [Matrix.rbfQrEtilde_apply, hsize]
      rw [hre, hid, Matrix.zero_apply]
    rw [hfin, Matrix.rbfQrBtilde_apply_natAdd, Matrix.hadamard_apply, h0, mul_zero, zero_smul]
  rw [hleft, hright, add_zero]

/-- **$\mathcal{O}(\varepsilon^2)$ perturbation bound on the Vector RBF-QR basis**: when `|ε| ≤ 1`
and `2 * n = μ₀ * (μ₀ + 2)`, each basis field differs from its `ε = 0` VSH limit by at most
`(∑ i, |(B₁⁻¹ B₂)_{j,i}| * (deg(2n + i) + 1)^2) * ε^2` uniformly on $\mathbb{S}^2$. -/
theorem norm_vectorRbfQrFieldBasis_sub_divFreeVSH_le {μ₀ M n N₂ : ℕ}
    (hsize : 2 * n = μ₀ * (μ₀ + 2)) (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2)
    (c : ℕ → ℝ) {ε : ℝ} (hε : |ε| ≤ 1) (j : Fin (2 * n)) (x : S2) :
    ‖WithLp.toLp 2 (vectorRbfQrFieldBasis M hsplit y c ε j x.1.ofLp -
        SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree j.1)
          (SphericalHarmonic.vshModeOrder j.1) x.1.ofLp)‖ ≤
      (∑ i : Fin N₂,
          |((Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c))⁻¹ *
              Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c)) j i| *
            (((SphericalHarmonic.vshModeDegree (2 * n + i.1) : ℕ) : ℝ) + 1) ^ 2) *
        ε ^ 2 := by
  rw [vectorRbfQrFieldBasis_def]
  let e : Fin (2 * n) ⊕ Fin N₂ ≃ Fin (2 * n + N₂) := finSumFinEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hleft :
      (∑ i : Fin (2 * n),
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j (e (Sum.inl i)) •
            SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree (e (Sum.inl i)).1)
              (SphericalHarmonic.vshModeOrder (e (Sum.inl i)).1) x.1.ofLp) =
        SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree j.1)
          (SphericalHarmonic.vshModeOrder j.1) x.1.ofLp := by
    rw [Finset.sum_eq_single j]
    · have hfin : e (Sum.inl j) = Fin.castAdd N₂ j := rfl
      rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_eq, one_smul]; rfl
    · intro i _ hi
      have hfin : e (Sum.inl i) = Fin.castAdd N₂ i := rfl
      rw [hfin, Matrix.rbfQrBtilde_apply_castAdd, Matrix.one_apply_ne hi.symm, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hleft, add_sub_cancel_left]
  have hlp :
      (WithLp.toLp 2 (∑ i : Fin N₂,
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j (e (Sum.inr i)) •
            SphericalHarmonic.divFreeVSH (SphericalHarmonic.vshModeDegree (e (Sum.inr i)).1)
              (SphericalHarmonic.vshModeOrder (e (Sum.inr i)).1) x.1.ofLp) : E3) =
        ∑ i : Fin N₂,
          Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε j (e (Sum.inr i)) •
            (WithLp.toLp 2 (SphericalHarmonic.divFreeVSH
              (SphericalHarmonic.vshModeDegree (e (Sum.inr i)).1)
              (SphericalHarmonic.vshModeOrder (e (Sum.inr i)).1) x.1.ofLp) : E3) := by
    ext coord; simp
  rw [hlp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hfin : e (Sum.inr i) = Fin.natAdd (2 * n) i := rfl
  have hdeg : (e (Sum.inr i)).1 = 2 * n + i.1 := rfl
  rw [norm_smul, Real.norm_eq_abs, hdeg, hfin, Matrix.rbfQrBtilde_apply_natAdd,
    Matrix.hadamard_apply, abs_mul]
  have he_le : |Matrix.rbfQrEtilde (2 * n) N₂ ε j i| ≤ ε ^ 2 := by
    have hre : Matrix.rbfQrEtilde (2 * n) N₂ ε j i =
        Matrix.rbfQrEtilde (μ₀ * (μ₀ + 2)) N₂ ε (finCongr hsize j) i := by
      simp [Matrix.rbfQrEtilde_apply, hsize]
    rw [hre]; exact Matrix.abs_rbfQrEtilde_le_sq hε (finCongr hsize j) i
  have hv_le := SphericalHarmonic.norm_divFreeVSH_sphere_le_pow
    (SphericalHarmonic.vshModeDegree (2 * n + i.1))
    (SphericalHarmonic.vshModeOrder (2 * n + i.1)) x
  calc (|((Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c))⁻¹ *
            Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c)) j i| *
          |Matrix.rbfQrEtilde (2 * n) N₂ ε j i|) *
        ‖(WithLp.toLp 2 (SphericalHarmonic.divFreeVSH
          (SphericalHarmonic.vshModeDegree (2 * n + i.1))
          (SphericalHarmonic.vshModeOrder (2 * n + i.1)) x.1.ofLp) : E3)‖
      ≤ (|((Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c))⁻¹ *
            Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c)) j i| * ε ^ 2) *
          (((SphericalHarmonic.vshModeDegree (2 * n + i.1) : ℕ) : ℝ) + 1) ^ 2 := by gcongr
    _ = |((Matrix.leftSquareBlock (vshTruncatedCoeffB M hsplit y c))⁻¹ *
          Matrix.rightRectBlock (vshTruncatedCoeffB M hsplit y c)) j i| *
          (((SphericalHarmonic.vshModeDegree (2 * n + i.1) : ℕ) : ℝ) + 1) ^ 2 * ε ^ 2 := by ring

/-! ## Section 4: Vector RBF-QR Collocation Matrix, Interpolant, and Flat Limit -/

/-- The `2n × 2n` Vector RBF-QR collocation matrix evaluating the tangential components of
`vectorRbfQrFieldBasis` at the nodes `y`. -/
def rbfQrCollocMatrix (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  vshNodalPureB M hsplit y * (Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε)ᵀ

theorem rbfQrCollocMatrix_def (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) :
    rbfQrCollocMatrix M hsplit y c ε =
      vshNodalPureB M hsplit y * (Matrix.rbfQrBtilde (vshTruncatedCoeffB M hsplit y c) ε)ᵀ := by
  rfl

/-- Meridional entry `(2i, j)` of `rbfQrCollocMatrix` equals the meridional projection of
`vectorRbfQrFieldBasis` at node `y i`. -/
theorem rbfQrCollocMatrix_apply_even (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (i : Fin n) (j : Fin (2 * n)) :
    rbfQrCollocMatrix M hsplit y c ε ⟨2 * i.1, by omega⟩ j =
      dotProduct (TangentialCalculus.meridionalVec (y i).1.ofLp)
        (vectorRbfQrFieldBasis M hsplit y c ε j (y i).1.ofLp) := by
  rw [rbfQrCollocMatrix_def, Matrix.mul_apply, vectorRbfQrFieldBasis_def, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vshNodalPureB_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply, Matrix.transpose_apply, dotProduct_smul, smul_eq_mul,
    SphericalHarmonic.vshNodalMatrix_apply_even, SphericalHarmonic.meridionalDivFreeVSH_def,
    mul_comm]
  have hk : ((finCongr hsplit).symm k).1 = k.1 := rfl
  rw [hk]

/-- Zonal entry `(2i + 1, j)` of `rbfQrCollocMatrix` equals the zonal projection of
`vectorRbfQrFieldBasis` at node `y i`. -/
theorem rbfQrCollocMatrix_apply_odd (M : ℕ) {n N₂ : ℕ} (hsplit : M * (M + 2) = 2 * n + N₂)
    (y : Fin n → S2) (c : ℕ → ℝ) (ε : ℝ) (i : Fin n) (j : Fin (2 * n)) :
    rbfQrCollocMatrix M hsplit y c ε ⟨2 * i.1 + 1, by omega⟩ j =
      dotProduct (TangentialCalculus.zonalVec (y i).1.ofLp)
        (vectorRbfQrFieldBasis M hsplit y c ε j (y i).1.ofLp) := by
  rw [rbfQrCollocMatrix_def, Matrix.mul_apply, vectorRbfQrFieldBasis_def, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vshNodalPureB_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply, Matrix.transpose_apply, dotProduct_smul, smul_eq_mul,
    SphericalHarmonic.vshNodalMatrix_apply_odd, SphericalHarmonic.zonalDivFreeVSH_def, mul_comm]
  have hk : ((finCongr hsplit).symm k).1 = k.1 := rfl
  rw [hk]

/-- At `ε = 0` (`2 * n = μ₀ * (μ₀ + 2)`), `rbfQrCollocMatrix` equals the square VSH interpolation
matrix `vshNodalMatrix μ₀ y`. -/
theorem rbfQrCollocMatrix_zero_eq {μ₀ M n N₂ : ℕ} (hsize : 2 * n = μ₀ * (μ₀ + 2))
    (hsplit : M * (M + 2) = 2 * n + N₂) (y : Fin n → S2) (c : ℕ → ℝ) :
    rbfQrCollocMatrix M hsplit y c 0 =
      Matrix.reindex (Equiv.refl (Fin (2 * n))) (finCongr hsize.symm)
        (SphericalHarmonic.vshNodalMatrix μ₀ y) := by
  ext r j
  rcases Nat.mod_two_eq_zero_or_one r.1 with hm | hm
  · let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    have hr : r = ⟨2 * i.1, by omega⟩ := Fin.ext (by change r.1 = 2 * (r.1 / 2); omega)
    rw [hr, rbfQrCollocMatrix_apply_even, vectorRbfQrFieldBasis_zero hsize]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply,
      SphericalHarmonic.meridionalDivFreeVSH_def]
  · let i : Fin n := ⟨r.1 / 2, Nat.div_lt_of_lt_mul r.2⟩
    have hr : r = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by change r.1 = 2 * (r.1 / 2) + 1; omega)
    rw [hr, rbfQrCollocMatrix_apply_odd, vectorRbfQrFieldBasis_zero hsize]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply,
      SphericalHarmonic.zonalDivFreeVSH_def]

/-- Invertibility of `rbfQrCollocMatrix` at `ε = 0` for any $\mu_0$-unisolvent node set `y`. -/
theorem isUnit_det_rbfQrCollocMatrix_zero {μ₀ M n N₂ : ℕ} (hsize : 2 * n = μ₀ * (μ₀ + 2))
    (hsplit : M * (M + 2) = 2 * n + N₂) {y : Fin n → S2}
    (hy : SphericalHarmonic.IsDivFreeVSHUnisolvent μ₀ y) (c : ℕ → ℝ) :
    IsUnit (rbfQrCollocMatrix M hsplit y c 0).det := by
  rw [rbfQrCollocMatrix_zero_eq hsize]
  exact (SphericalHarmonic.isDivFreeVSHUnisolvent_iff_isUnit_det hsize y).mp hy

/-- **Quantitative entrywise matrix perturbation and invertibility lemma**: for any invertible
`A : Matrix (Fin m) (Fin m) ℝ`, there exists `K > 0` such that any perturbation `E` with
`|E i j| ≤ η` and `K * η ≤ 1 / 2` makes `A + E` invertible with `|(A + E)⁻¹ - A⁻¹|ᵢⱼ ≤ 2 K² η`
and `|((A + E)⁻¹ - A⁻¹) *ᵥ rhs|ᵢ ≤ 2 K² η (sup |rhs|)`. -/
theorem exists_inv_perturb_bound {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E : Matrix (Fin m) (Fin m) ℝ} {η : ℝ}, 0 ≤ η →
      (∀ i j, |E i j| ≤ η) → K * η ≤ 1 / 2 →
      IsUnit (A + E).det ∧
        ∀ rhs : Fin m → ℝ, ∀ C : ℝ, 0 ≤ C → (∀ k, |rhs k| ≤ C) →
          ∀ i, |(((A + E)⁻¹ - A⁻¹) *ᵥ rhs) i| ≤ 2 * K * K * η * C := by
  let S₀ : ℝ := ∑ i : Fin m, ∑ j : Fin m, |A⁻¹ i j|
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let S : ℝ := ((m : ℝ) + 1) * (S₀ + 1)
  have hS : 0 < S := by positivity
  refine ⟨S, hS, fun {E} {η} hη hE hsmall ↦ ?_⟩
  have hrow_sum (j : Fin m) : ∑ l : Fin m, |A⁻¹ j l| ≤ S₀ + 1 := by
    have h1 : ∑ l : Fin m, |A⁻¹ j l| ≤ S₀ :=
      Finset.single_le_sum (f := fun i : Fin m ↦ ∑ l : Fin m, |A⁻¹ i l|)
        (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    linarith
  have hS0_le_S : S₀ + 1 ≤ S :=
    le_mul_of_one_le_left (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hm_row_sum (j : Fin m) : (m : ℝ) * ∑ l : Fin m, |A⁻¹ j l| ≤ S := by
    have h1 : ∑ l : Fin m, |A⁻¹ j l| ≤ S₀ + 1 := hrow_sum j
    have h2 : (m : ℝ) * (S₀ + 1) ≤ S := by
      dsimp only [S]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)).trans h2
  have hAinv_mv (w : Fin m → ℝ) (W : ℝ) (hW : ∀ k, |w k| ≤ W) (j : Fin m) :
      |(A⁻¹ *ᵥ w) j| ≤ (S₀ + 1) * W := by
    rcases eq_or_ne m 0 with rfl | _
    · exact Fin.elim0 j
    · have hWnn : 0 ≤ W := (abs_nonneg (w j)).trans (hW j)
      rw [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k : Fin m, |A⁻¹ j k * w k|
          ≤ ∑ k : Fin m, |A⁻¹ j k| * W := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hW k) (abs_nonneg _)
        _ = (∑ k : Fin m, |A⁻¹ j k|) * W := (Finset.sum_mul _ _ _).symm
        _ ≤ (S₀ + 1) * W := mul_le_mul_of_nonneg_right (hrow_sum j) hWnn
  have hAE_mv (z : Fin m → ℝ) (Z : ℝ) (hZ : ∀ k, |z k| ≤ Z) (j : Fin m) :
      |((A⁻¹ * E) *ᵥ z) j| ≤ (S * η) * Z := by
    rcases eq_or_ne m 0 with rfl | _
    · exact Fin.elim0 j
    · have hZnn : 0 ≤ Z := (abs_nonneg (z j)).trans (hZ j)
      rw [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k : Fin m, |(A⁻¹ * E) j k * z k|
          ≤ ∑ k : Fin m, ((∑ l : Fin m, |A⁻¹ j l|) * η) * Z := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, Matrix.mul_apply]
            have hle : |∑ l : Fin m, A⁻¹ j l * E l k| ≤ (∑ l : Fin m, |A⁻¹ j l|) * η := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun l _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE l k) (abs_nonneg _)
            exact mul_le_mul hle (hZ k) (abs_nonneg _)
              (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hη)
        _ = ((m : ℝ) * (∑ l : Fin m, |A⁻¹ j l|)) * η * Z := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (S * η) * Z := by gcongr; exact hm_row_sum j
  have hbound_sol (z : Fin m → ℝ) (W : ℝ) (hW : ∀ k, |((A + E) *ᵥ z) k| ≤ W) :
      ∀ k, |z k| ≤ 2 * S * W := by
    rcases eq_or_ne m 0 with rfl | hm0
    · intro k; exact Fin.elim0 k
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne fun k : Fin m ↦ |z k|
      set Z : ℝ := (Finset.univ : Finset (Fin m)).sup' hne fun k ↦ |z k|
      have hZ : ∀ k, |z k| ≤ Z := fun k ↦ Finset.le_sup' (fun k ↦ |z k|) (Finset.mem_univ k)
      have hAe : A⁻¹ *ᵥ ((A + E) *ᵥ z) = z + (A⁻¹ * E) *ᵥ z := by
        rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      have hWnn : 0 ≤ W := (abs_nonneg _).trans (hW k₀)
      have h2 : |z k₀| ≤ |(A⁻¹ *ᵥ ((A + E) *ᵥ z)) k₀| + |((A⁻¹ * E) *ᵥ z) k₀| := by
        have heq : z k₀ = (A⁻¹ *ᵥ ((A + E) *ᵥ z)) k₀ - ((A⁻¹ * E) *ᵥ z) k₀ := by
          rw [hAe, Pi.add_apply]; ring
        rw [heq]; exact abs_sub _ _
      have h3 : |(A⁻¹ *ᵥ ((A + E) *ᵥ z)) k₀| ≤ S * W :=
        (hAinv_mv _ W hW k₀).trans (mul_le_mul_of_nonneg_right hS0_le_S hWnn)
      have h4 : |((A⁻¹ * E) *ᵥ z) k₀| ≤ (S * η) * Z := hAE_mv z Z hZ k₀
      have h5 : (S * η) * Z ≤ (1 / 2) * Z := by
        have hZnn : 0 ≤ Z := (abs_nonneg (z k₀)).trans (hZ k₀)
        exact mul_le_mul_of_nonneg_right hsmall hZnn
      have hZle : Z ≤ 2 * S * W := by linarith [hk₀]
      exact fun k ↦ (hZ k).trans hZle
  have hinj : Function.Injective (A + E).mulVecLin := fun z₁ z₂ hz ↦ by
    have h0 : (A + E) *ᵥ (z₁ - z₂) = 0 := by
      change (A + E).mulVecLin (z₁ - z₂) = 0; rw [map_sub, hz, sub_self]
    have hbd := hbound_sol (z₁ - z₂) 0 (fun k ↦ by simp [h0])
    ext k; have hk := hbd k; simp only [mul_zero, abs_nonpos_iff, Pi.sub_apply, sub_eq_zero] at hk
    exact hk
  have hbij : Function.Bijective (A + E).mulVecLin :=
    ⟨hinj, (LinearMap.injective_iff_surjective.mp hinj)⟩
  let L : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofBijective (A + E).mulVecLin hbij
  let Binv : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ L.symm (Pi.single j 1) i
  have hdet : IsUnit (A + E).det := by
    refine Matrix.isUnit_det_of_right_inverse (A := A + E) (B := Binv) ?_
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrFun (L.apply_symm_apply (Pi.single j (1 : ℝ))) i
    change (A + E).mulVecLin (L.symm (Pi.single j 1)) i = _ at h
    simp only [Binv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm,
      Matrix.of_apply] at h ⊢
    exact h
  refine ⟨hdet, fun rhs C hC hrhs i ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | _
  · exact Fin.elim0 i
  · let z : Fin m → ℝ := ((A + E)⁻¹ - A⁻¹) *ᵥ rhs
    have hAz : (A + E) *ᵥ z = -(E *ᵥ (A⁻¹ *ᵥ rhs)) := by
      dsimp only [z]
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
      abel
    have hE_bd (k : Fin m) : |((A + E) *ᵥ z) k| ≤ S * η * C := by
      rw [hAz, Pi.neg_apply, abs_neg, mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l : Fin m, |E k l * (A⁻¹ *ᵥ rhs) l|
          ≤ ∑ l : Fin m, η * ((S₀ + 1) * C) := Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hE k l) (hAinv_mv rhs C hrhs l) (abs_nonneg _) hη
        _ = (m : ℝ) * (S₀ + 1) * (η * C) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ S * (η * C) := by
            have hηC : 0 ≤ η * C := mul_nonneg hη hC
            have hmS : (m : ℝ) * (S₀ + 1) ≤ S := by
              dsimp only [S]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
            exact mul_le_mul_of_nonneg_right hmS hηC
        _ = S * η * C := by ring
    exact (hbound_sol z (S * η * C) hE_bd i).trans_eq (by ring)

end RadialBasis

end

end Papers.arxiv_2001_04557
