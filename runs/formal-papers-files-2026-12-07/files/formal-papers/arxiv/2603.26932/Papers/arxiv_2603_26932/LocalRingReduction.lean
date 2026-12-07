module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2603_26932.LocalMatrixNormalForms
public import Papers.arxiv_2603_26932.LocalPieceRings

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Symmetric Local Ring Cokernel Reduction

This module formalizes the symmetric compact Noetherian local ring cokernel reduction of
Section 4.2 (Proposition 4.5 and Corollary 4.6) of Nikita Lvov and Alexander Van Werde,
*On the satisfaction frequency of spectral characterization conditions* (`arXiv:2603.26932v1`),
under standard Lean axioms, together with shared product-Haar and Schur-perturbation lemmas reused
by `UnsymmetricReduction.lean`.

## Main declarations

* `isAddLeftInvariant_prod`, `map_addMonoidHom_eq_of_surjective`,
  `map_prod_add_of_isAddLeftInvariant`, `measure_inter_eq_mul_of_perturb`,
  `measure_fiber_eq_of_block_map`, `continuous_mulVec_const`, `map_mulVec_projRight_vecMeasure`,
  `mapMatrix_residue_add_ideal`, `schur_perturb_blocks`: shared Haar-invariance and Schur lemmas.
* `symMatrixMeasure_residue_rank_inter_coker_eq`, `cond_symMatrixMeasure_coker_eq_idealHaar`,
  `symMatrixVecMeasure_residue_rank_inter_coker_eq`, `cond_symMatrixVecMeasure_coker_eq_idealHaar`:
  symmetric cokernel and `(M, ζ)` vector-cokernel reductions over a compact local ring `𝒪`.
* `isOpen_maximalIdeal_localPieceRingBorel`, `maximalIdeal_localPieceRingBorel`,
  `mem_maximalIdeal_localPieceRingBorel_of_linearComb`, `localPieceSymIdealCombine`,
  `map_prod_symMatrixMeasure_localPieceSymIdealCombine`,
  `map_prod_symMatrixMeasure_localPieceLinearComb`,
  `cond_symMatrixMeasure_localPieceHaar_coker_eq`,
  `cond_symMatrixMeasure_localPieceHaar_coker_eq_sum`,
  `cond_symMatrixVecMeasure_localPieceHaar_coker_eq`,
  `cond_symMatrixVecMeasure_localPieceHaar_coker_eq_sum`: `R_{p, β}` generator law and reductions.

## Source correspondence

* Section 4.2 (`prop: Reduction`, `eq:SafeYawn`): `symMatrixMeasure_residue_rank_inter_coker_eq`,
  `cond_symMatrixMeasure_coker_eq_idealHaar`, `symMatrixVecMeasure_residue_rank_inter_coker_eq`,
  `cond_symMatrixVecMeasure_coker_eq_idealHaar`.
* Section 4.2 (`cor: ReductionBounded`): `map_prod_symMatrixMeasure_localPieceSymIdealCombine`,
  `cond_symMatrixMeasure_localPieceHaar_coker_eq_sum`,
  `cond_symMatrixVecMeasure_localPieceHaar_coker_eq_sum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

universe u

/-! ### Shared product-Haar and Schur-perturbation infrastructure -/

/-- Left additive translation invariance of a product of left-invariant probability measures. -/
theorem isAddLeftInvariant_prod {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalAddGroup G₁]
    [IsTopologicalAddGroup G₂] [SecondCountableTopology G₁] [SecondCountableTopology G₂]
    [MeasurableSpace G₁] [MeasurableSpace G₂] [BorelSpace G₁] [BorelSpace G₂]
    (μ₁ : Measure G₁) [IsProbabilityMeasure μ₁] [μ₁.IsAddLeftInvariant]
    (μ₂ : Measure G₂) [IsProbabilityMeasure μ₂] [μ₂.IsAddLeftInvariant] :
    (μ₁.prod μ₂).IsAddLeftInvariant := by
  rw [← forall_measure_preimage_add_iff]; intro g E hE
  have hmeas : Measurable (g + · : G₁ × G₂ → G₁ × G₂) :=
    (continuous_const.add continuous_id).measurable
  have heq : (μ₁.prod μ₂).map (g + ·) = μ₁.prod μ₂ := by
    symm; refine Measure.prod_eq fun S T hS hT ↦ ?_
    rw [Measure.map_apply hmeas (hS.prod hT),
      show (g + ·) ⁻¹' (S ×ˢ T) = ((g.1 + ·) ⁻¹' S) ×ˢ ((g.2 + ·) ⁻¹' T) by
        ext ⟨_, _⟩; simp [Prod.add_def],
      Measure.prod_prod, measure_preimage_add, measure_preimage_add]
  rw [← Measure.map_apply hmeas hE, heq]

/-- Pushforward of a left-invariant probability measure along a continuous surjective additive
homomorphism between compact Borel additive groups. -/
theorem map_addMonoidHom_eq_of_surjective {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalAddGroup G₁]
    [IsTopologicalAddGroup G₂] [CompactSpace G₁] [CompactSpace G₂]
    [MeasurableSpace G₁] [MeasurableSpace G₂] [BorelSpace G₁] [BorelSpace G₂]
    (μ₁ : Measure G₁) [IsProbabilityMeasure μ₁] [μ₁.IsAddLeftInvariant]
    (μ₂ : Measure G₂) [IsProbabilityMeasure μ₂] [μ₂.IsAddLeftInvariant]
    (φ : G₁ →+ G₂) (hcont : Continuous φ) (hsurj : Function.Surjective φ) : μ₁.map φ = μ₂ := by
  rw [eq_addHaarMeasure_top_of_isAddLeftInvariant μ₁,
    eq_addHaarMeasure_top_of_isAddLeftInvariant μ₂]
  exact (φ.measurePreserving (ν := Measure.addHaarMeasure ⊤) hcont hsurj
    ((Measure.addHaarMeasure_self (K₀ := ⊤)).trans
      (Measure.addHaarMeasure_self (K₀ := ⊤)).symm)).map_eq

/-- Adding a measurable function of an independent random variable preserves `μ`. -/
theorem map_prod_add_of_isAddLeftInvariant {G H : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (ν : Measure H) [IsProbabilityMeasure ν] {f : H → G} (hf : Measurable f) :
    (μ.prod ν).map (fun p : G × H ↦ p.1 + f p.2) = μ := by
  have hg : Measurable (fun p : G × H ↦ p.1 + f p.2) := measurable_fst.add (hf.comp measurable_snd)
  ext S hS; rw [Measure.map_apply hg hS, Measure.prod_apply_symm (hS.preimage hg)]
  have hsec : ∀ y : H, μ ((fun x : G ↦ (x, y)) ⁻¹' ((fun p : G × H ↦ p.1 + f p.2) ⁻¹' S)) =
      μ S := fun y ↦ by
    rw [show (fun x : G ↦ (x, y)) ⁻¹' ((fun p : G × H ↦ p.1 + f p.2) ⁻¹' S) = (f y + ·) ⁻¹' S by
      ext x; simp [add_comm], measure_preimage_add]
  simp_rw [hsec, lintegral_const, measure_univ, mul_one]

/-- Measure factorization `μX (R ∩ S) = μX R * c` under an `R`-preserving perturbation. -/
theorem measure_inter_eq_mul_of_perturb {X D : Type*} [MeasurableSpace X] [MeasurableSpace D]
    (μX : Measure X) (μD : Measure D) [IsProbabilityMeasure μD]
    {perturb : X × D → X} (hpert_meas : Measurable perturb)
    (hpert_map : (μX.prod μD).map perturb = μX) {R S : Set X} (hR : MeasurableSet R)
    (hS : MeasurableSet S) (hR_inv : ∀ x d, perturb (x, d) ∈ R ↔ x ∈ R) {c : ℝ≥0∞}
    (hc : ∀ x ∈ R, μD { d : D | perturb (x, d) ∈ S } = c) : μX (R ∩ S) = μX R * c := by
  conv_lhs => rw [← hpert_map]
  rw [Measure.map_apply hpert_meas (hR.inter hS),
    show perturb ⁻¹' (R ∩ S) = (Prod.fst ⁻¹' R) ∩ (perturb ⁻¹' S) by ext ⟨x, d⟩; simp [hR_inv x d],
    Measure.prod_apply ((hR.preimage measurable_fst).inter (hS.preimage hpert_meas))]
  have hind : (fun x : X ↦ μD (Prod.mk x ⁻¹' ((Prod.fst ⁻¹' R) ∩ (perturb ⁻¹' S)))) =
      R.indicator (fun _ ↦ c) := by
    ext x; by_cases hx : x ∈ R
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' ((Prod.fst ⁻¹' R) ∩ (perturb ⁻¹' S)) =
        { d : D | perturb (x, d) ∈ S } by ext d; simp [hx], hc x hx]
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' ((Prod.fst ⁻¹' R) ∩ (perturb ⁻¹' S)) = ∅ by
        ext d; simp [hx], measure_empty]
  rw [hind, lintegral_indicator_const hR, mul_comm]

/-- Constant-fiber evaluation of `μD T` via `(μP.prod μK).map ψ = μD`. -/
theorem measure_fiber_eq_of_block_map {P K D : Type*} [MeasurableSpace P] [MeasurableSpace K]
    [MeasurableSpace D] (μP : Measure P) [IsProbabilityMeasure μP]
    (μK : Measure K) [IsProbabilityMeasure μK] (μD : Measure D)
    {ψ : P × K → D} (hψ_meas : Measurable ψ) (hψ_map : (μP.prod μK).map ψ = μD)
    {T : Set D} (hT : MeasurableSet T) {c : ℝ≥0∞}
    (hc : ∀ p : P, μK { k : K | ψ (p, k) ∈ T } = c) : μD T = c := by
  rw [← hψ_map, Measure.map_apply hψ_meas hT, Measure.prod_apply (hT.preimage hψ_meas),
    show (fun p : P ↦ μK (Prod.mk p ⁻¹' (ψ ⁻¹' T))) = fun _ ↦ c from funext hc,
    lintegral_const, measure_univ, mul_one]

/-- Continuity of left matrix-vector multiplication `v ↦ M *ᵥ v` over a topological semiring. -/
theorem continuous_mulVec_const {A : Type*} [Semiring A] [TopologicalSpace A]
    [IsTopologicalSemiring A] {m n : ℕ} (M : Matrix (Fin m) (Fin n) A) :
    Continuous (M *ᵥ · : (Fin n → A) → (Fin m → A)) := by
  change Continuous (fun (v : Fin n → A) (i : Fin m) ↦ ∑ j : Fin n, M i j * v j)
  exact continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- Pushforward of `vecMeasure (ringHaar 𝒪) n` under `ξ ↦ fun j ↦ (U *ᵥ ξ) (e.symm (Sum.inr j))`. -/
theorem map_mulVec_projRight_vecMeasure {𝒪 : Type u} [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] {n r k : ℕ} (U : Matrix.GeneralLinearGroup (Fin n) 𝒪)
    (e : Fin n ≃ Fin r ⊕ Fin k) :
    (vecMeasure (ringHaar 𝒪) n).map (fun (ξ : Fin n → 𝒪) (j : Fin k) ↦
        (U.1 *ᵥ ξ) (e.symm (Sum.inr j))) = vecMeasure (ringHaar 𝒪) k := by
  let proj : (Fin n → 𝒪) →+ (Fin k → 𝒪) :=
    { toFun := fun w j ↦ w (e.symm (Sum.inr j)), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous proj := continuous_pi fun _ ↦ continuous_apply _
  have hproj_map := map_addMonoidHom_eq_of_surjective (vecMeasure (ringHaar 𝒪) n)
    (vecMeasure (ringHaar 𝒪) k) proj hcont fun z ↦ ⟨Sum.elim 0 z ∘ e, funext fun j ↦ by simp [proj]⟩
  change (vecMeasure (ringHaar 𝒪) n).map (proj ∘ (U.1 *ᵥ ·)) = vecMeasure (ringHaar 𝒪) k
  rw [← Measure.map_map hcont.measurable (continuous_mulVec_const U.1).measurable,
    map_mulVec_vecMeasure U, hproj_map]

/-- Adding a square matrix with entries in `maximalIdeal 𝒪` leaves `residue.mapMatrix` unchanged. -/
theorem mapMatrix_residue_add_ideal {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝒪) (B : Matrix (Fin n) (Fin n) ↥(IsLocalRing.maximalIdeal 𝒪)) :
    (IsLocalRing.residue 𝒪).mapMatrix (A + B.map Subtype.val) =
      (IsLocalRing.residue 𝒪).mapMatrix A :=
  Matrix.ext fun i j ↦
    have hz : IsLocalRing.residue 𝒪 (B i j).1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (B i j).2
    (map_add (IsLocalRing.residue 𝒪) (A i j) (B i j).1).trans ((congr_arg _ hz).trans (add_zero _))

/-- Algebraic Schur-complement perturbation step over a local ring `𝒪`. -/
theorem schur_perturb_blocks {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] {n k : ℕ} (hk : k ≤ n)
    (U₀ V₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪)
    (Q : Matrix.GeneralLinearGroup (Fin (n - k)) 𝒪)
    {M : Matrix (Fin n) (Fin n) 𝒪} {K₀ : Matrix (Fin k) (Fin k) 𝒪}
    (hK₀ : ∀ i j, K₀ i j ∈ IsLocalRing.maximalIdeal 𝒪)
    (hM : U₀.1 * M * V₀.1 =
      (Matrix.fromBlocks Q.1 0 0 K₀).submatrix (splitBlockEquiv hk) (splitBlockEquiv hk))
    (D₁₁ : Matrix (Fin (n - k)) (Fin (n - k)) ↥(IsLocalRing.maximalIdeal 𝒪))
    (D₁₂ : Matrix (Fin (n - k)) (Fin k) ↥(IsLocalRing.maximalIdeal 𝒪))
    (D₂₁ : Matrix (Fin k) (Fin (n - k)) ↥(IsLocalRing.maximalIdeal 𝒪)) :
    let 𝔪 := IsLocalRing.maximalIdeal 𝒪
    let e := splitBlockEquiv hk
    let Q_Δ := Q.1 + D₁₁.map Subtype.val
    ∃ (U_p V_p : Matrix.GeneralLinearGroup (Fin n) 𝒪)
      (Q_p : Matrix.GeneralLinearGroup (Fin (n - k)) 𝒪) (S_p : Matrix (Fin k) (Fin k) ↥𝔪),
      Q_p.1 = Q_Δ ∧
      (∀ i j, (S_p i j).1 = K₀ i j - (D₂₁.map Subtype.val * Q_Δ⁻¹ * D₁₂.map Subtype.val) i j) ∧
      ∀ (D₂₂ : Matrix (Fin k) (Fin k) ↥𝔪) (Δ : Matrix (Fin n) (Fin n) ↥𝔪),
        U₀.1 * Δ.map Subtype.val * V₀.1 =
          (Matrix.fromBlocks (D₁₁.map Subtype.val) (D₁₂.map Subtype.val)
            (D₂₁.map Subtype.val) (D₂₂.map Subtype.val)).submatrix e e →
        U_p.1 * (M + Δ.map Subtype.val) * V_p.1 =
          (Matrix.fromBlocks Q_p.1 0 0 ((D₂₂ + S_p).map Subtype.val)).submatrix e e := by
  intro 𝔪 e Q_Δ
  have hQ_det : IsUnit Q_Δ.det := (isUnit_det_iff_residue_mapMatrix Q_Δ).mpr
    (mapMatrix_residue_add_ideal Q.1 D₁₁ ▸ (isUnit_det_iff_residue_mapMatrix Q.1).mp
      ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit))
  let B₁₂ := D₁₂.map Subtype.val; let B₂₁ := D₂₁.map Subtype.val
  let L₁ : Matrix (Fin n) (Fin n) 𝒪 := (schurClearLeft Q_Δ B₂₁).submatrix e e
  let R₁ : Matrix (Fin n) (Fin n) 𝒪 := (schurClearRight Q_Δ B₁₂).submatrix e e
  have hL₁ : IsUnit L₁.det := by
    simpa [L₁, det_submatrix_equiv_self] using isUnit_det_schurClearLeft Q_Δ B₂₁
  have hR₁ : IsUnit R₁.det := by
    simpa [R₁, det_submatrix_equiv_self] using isUnit_det_schurClearRight Q_Δ B₁₂
  let S_p : Matrix (Fin k) (Fin k) ↥𝔪 := Matrix.of fun i j ↦
    ⟨K₀ i j - (B₂₁ * Q_Δ⁻¹ * B₁₂) i j, 𝔪.sub_mem (hK₀ i j) <| by
      simp only [Matrix.mul_apply, B₁₂]; exact 𝔪.sum_mem fun a _ ↦ 𝔪.mul_mem_left _ (D₁₂ a j).2⟩
  refine ⟨Matrix.GeneralLinearGroup.mk'' L₁ hL₁ * U₀, V₀ * Matrix.GeneralLinearGroup.mk'' R₁ hR₁,
    Matrix.GeneralLinearGroup.mk'' Q_Δ hQ_det, S_p, rfl, fun _ _ ↦ rfl, fun D₂₂ Δ hΔ ↦ ?_⟩
  have hsum : U₀.1 * (M + Δ.map Subtype.val) * V₀.1 =
      (Matrix.fromBlocks Q_Δ B₁₂ B₂₁ (K₀ + D₂₂.map Subtype.val)).submatrix e e := by
    rw [Matrix.mul_add, Matrix.add_mul, hM, hΔ]; refine Matrix.ext fun i j ↦ ?_
    simp only [e, Matrix.add_apply, submatrix_apply]
    rcases splitBlockEquiv hk i with i₁ | i₂ <;>
      rcases splitBlockEquiv hk j with j₁ | j₂ <;> simp [Q_Δ, B₁₂, B₂₁]
  have hlow : K₀ + D₂₂.map Subtype.val - B₂₁ * Q_Δ⁻¹ * B₁₂ = (D₂₂ + S_p).map Subtype.val :=
    Matrix.ext fun i j ↦ by
      change K₀ i j + (D₂₂ i j).1 - (B₂₁ * Q_Δ⁻¹ * B₁₂) i j =
        (D₂₂ i j).1 + (K₀ i j - (B₂₁ * Q_Δ⁻¹ * B₁₂) i j)
      abel
  change (L₁ * U₀.1) * (M + Δ.map Subtype.val) * (V₀.1 * R₁) =
    (Matrix.fromBlocks Q_Δ 0 0 ((D₂₂ + S_p).map Subtype.val)).submatrix e e
  rw [Matrix.mul_assoc L₁ U₀.1, Matrix.mul_assoc L₁, ← Matrix.mul_assoc _ V₀.1, hsum,
    submatrix_mul_equiv e, submatrix_mul_equiv e, ← Matrix.mul_assoc, schurClear_mul hQ_det, hlow]

/-! ### Symmetric block assembly and general local ring reduction (`prop: Reduction`) -/

private lemma continuous_symMatrix_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) (n : ℕ) :
    Continuous (SymMatrix.map f : SymMatrix A n → SymMatrix B n) :=
  Continuous.subtype_mk (continuous_subtype_val.matrix_map hf) _

private def symBlockAssemble {A : Type u} {n k : ℕ} (hk : k ≤ n)
    (q : (SymMatrix A (n - k) × Matrix (Fin (n - k)) (Fin k) A) × SymMatrix A k) : SymMatrix A n :=
  ⟨(Matrix.fromBlocks q.1.1.1 q.1.2 q.1.2ᵀ q.2.1).submatrix
      (splitBlockEquiv hk) (splitBlockEquiv hk), by
    have hfb : (Matrix.fromBlocks q.1.1.1 q.1.2 q.1.2ᵀ q.2.1).IsSymm :=
      isSymm_fromBlocks_iff.mpr ⟨q.1.1.2, rfl, transpose_transpose _, q.2.2⟩
    rw [Matrix.IsSymm]; exact Matrix.ext fun i j ↦ hfb.apply _ _⟩

private lemma continuous_symBlockAssemble {A : Type u} [TopologicalSpace A] {n k : ℕ}
    (hk : k ≤ n) : Continuous (symBlockAssemble (A := A) hk) := by
  let e := splitBlockEquiv hk
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  dsimp only [symBlockAssemble, submatrix_apply]
  rcases e i with i₁ | i₂ <;> rcases e j with j₁ | j₂
  · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).matrix_elem i₁ j₁
  · exact (continuous_snd.comp continuous_fst).matrix_elem i₁ j₂
  · exact (continuous_snd.comp continuous_fst).matrix_elem j₁ i₂
  · exact (continuous_subtype_val.comp continuous_snd).matrix_elem i₂ j₂

private lemma continuous_idealSymCongr {𝒪 : Type u} [CommRing 𝒪] [TopologicalSpace 𝒪]
    [IsTopologicalRing 𝒪] (𝔞 : Ideal 𝒪) {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) 𝒪) :
    Continuous (idealSymCongr 𝔞 G) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ Continuous.subtype_mk ?_ _) _
  have hv : Continuous (fun S : SymMatrix ↥𝔞 n ↦ S.1.map (Subtype.val : ↥𝔞 → 𝒪)) :=
    continuous_subtype_val.matrix_map continuous_subtype_val
  exact ((continuous_const.matrix_mul hv).matrix_mul continuous_const).matrix_elem i j

private lemma map_idealSymCongr_symBlockAssemble {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪]
    [TopologicalSpace 𝒪] [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
    [MeasurableSpace 𝒪] [BorelSpace 𝒪] (𝔞 : Ideal 𝒪) {n k : ℕ} (hk : k ≤ n)
    (G : Matrix.GeneralLinearGroup (Fin n) 𝒪) :
    Measurable (idealSymCongr 𝔞 G⁻¹ ∘ symBlockAssemble (A := ↥𝔞) hk) ∧
      (((symMatrixMeasure (idealHaar 𝔞) (n - k)).prod
          (rectMatrixMeasure (idealHaar 𝔞) (n - k) k)).prod
          (symMatrixMeasure (idealHaar 𝔞) k)).map
        (idealSymCongr 𝔞 G⁻¹ ∘ symBlockAssemble hk) = symMatrixMeasure (idealHaar 𝔞) n := by
  let e := splitBlockEquiv hk
  let _ := isAddLeftInvariant_prod
    (symMatrixMeasure (idealHaar 𝔞) (n - k)) (rectMatrixMeasure (idealHaar 𝔞) (n - k) k)
  let _ := isAddLeftInvariant_prod
    ((symMatrixMeasure (idealHaar 𝔞) (n - k)).prod (rectMatrixMeasure (idealHaar 𝔞) (n - k) k))
    (symMatrixMeasure (idealHaar 𝔞) k)
  let φ : ((SymMatrix ↥𝔞 (n - k) × Matrix (Fin (n - k)) (Fin k) ↥𝔞) × SymMatrix ↥𝔞 k) →+
      SymMatrix ↥𝔞 n :=
    { toFun := symBlockAssemble hk
      map_zero' := SymMatrix.ext <| Matrix.ext fun i j ↦ by
        simp only [symBlockAssemble, SymMatrix.coe_zero, submatrix_apply]
        rcases splitBlockEquiv hk i with _ | _ <;> rcases splitBlockEquiv hk j with _ | _ <;> rfl
      map_add' := fun x y ↦ SymMatrix.ext <| Matrix.ext fun i j ↦ by
        rw [SymMatrix.coe_add, Matrix.add_apply]; dsimp only [symBlockAssemble, submatrix_apply]
        rcases splitBlockEquiv hk i with _ | _ <;> rcases splitBlockEquiv hk j with _ | _ <;> rfl }
  have hmap : (((symMatrixMeasure (idealHaar 𝔞) (n - k)).prod
      (rectMatrixMeasure (idealHaar 𝔞) (n - k) k)).prod
      (symMatrixMeasure (idealHaar 𝔞) k)).map (symBlockAssemble hk) =
      symMatrixMeasure (idealHaar 𝔞) n := by
    refine map_addMonoidHom_eq_of_surjective _ _ φ (continuous_symBlockAssemble hk) fun D ↦ ?_
    let B := D.1.submatrix e.symm e.symm
    have hb := isSymm_fromBlocks_iff.mp
      (B.fromBlocks_toBlocks ▸ (Matrix.ext fun x y ↦ D.2.apply _ _ : Bᵀ = B))
    refine ⟨((⟨B.toBlocks₁₁, hb.1⟩, B.toBlocks₁₂), ⟨B.toBlocks₂₂, hb.2.2.2⟩),
      SymMatrix.ext (Matrix.ext fun i j ↦ ?_)⟩
    have hfb : Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₁₂ᵀ B.toBlocks₂₂ = B := by
      rw [hb.2.1, B.fromBlocks_toBlocks]
    change (Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₁₂ᵀ B.toBlocks₂₂) (e i) (e j) =
      D.1 i j
    rw [hfb]; simp [B]
  have h1 := (continuous_idealSymCongr 𝔞 G⁻¹).measurable
  have h2 := (continuous_symBlockAssemble (A := ↥𝔞) hk).measurable
  exact ⟨h1.comp h2, by
    rw [← Measure.map_map h1 h2, hmap, map_idealSymCongr_symMatrixMeasure 𝔞 G⁻¹]⟩

private lemma isSymm_schur_shift {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] {r k : ℕ}
    {Q : Matrix (Fin r) (Fin r) 𝒪} (hQ_symm : Q.IsSymm)
    {K₀ : Matrix (Fin k) (Fin k) 𝒪} (hK₀_symm : K₀.IsSymm)
    (D₁₁ : SymMatrix ↥(IsLocalRing.maximalIdeal 𝒪) r)
    (D₁₂ : Matrix (Fin r) (Fin k) ↥(IsLocalRing.maximalIdeal 𝒪))
    {S_mat : Matrix (Fin k) (Fin k) ↥(IsLocalRing.maximalIdeal 𝒪)}
    (hSp_val : ∀ i j, (S_mat i j).1 = K₀ i j -
      ((D₁₂ᵀ).map Subtype.val * (Q + D₁₁.1.map Subtype.val)⁻¹ * D₁₂.map Subtype.val) i j) :
    S_mat.IsSymm := by
  have hQinv : ((Q + D₁₁.1.map Subtype.val)⁻¹)ᵀ = (Q + D₁₁.1.map Subtype.val)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (hQ_symm.add (D₁₁.2.map Subtype.val)).eq]
  have hKsym : (K₀ - (D₁₂ᵀ).map Subtype.val * (Q + D₁₁.1.map Subtype.val)⁻¹ *
      D₁₂.map Subtype.val).IsSymm := by
    rw [show (D₁₂ᵀ).map (Subtype.val : ↥(IsLocalRing.maximalIdeal 𝒪) → 𝒪) =
        (D₁₂.map Subtype.val)ᵀ from rfl, Matrix.IsSymm, transpose_sub, hK₀_symm.eq, transpose_mul,
      transpose_mul, transpose_transpose, hQinv, Matrix.mul_assoc]
  rw [Matrix.IsSymm]; refine Matrix.ext fun i j ↦ Subtype.ext ?_
  change (S_mat j i).1 = (S_mat i j).1; rw [hSp_val j i, hSp_val i j]; exact hKsym.apply i j

private lemma symBlock_congr_cancel {𝒪 : Type u} [CommRing 𝒪] (𝔞 : Ideal 𝒪) {n k : ℕ}
    (hk : k ≤ n) (G : Matrix.GeneralLinearGroup (Fin n) 𝒪)
    (D₁₁ : SymMatrix ↥𝔞 (n - k)) (D₁₂ : Matrix (Fin (n - k)) (Fin k) ↥𝔞) (D₂₂ : SymMatrix ↥𝔞 k) :
    G.1ᵀ * ((idealSymCongr 𝔞 G⁻¹ (symBlockAssemble hk ((D₁₁, D₁₂), D₂₂))).1).map Subtype.val *
      G.1 = (Matrix.fromBlocks (D₁₁.1.map Subtype.val) (D₁₂.map Subtype.val)
        ((D₁₂ᵀ).map Subtype.val) (D₂₂.1.map Subtype.val)).submatrix
          (splitBlockEquiv hk) (splitBlockEquiv hk) := by
  let M_blk : Matrix (Fin n) (Fin n) 𝒪 :=
    (symBlockAssemble hk ((D₁₁, D₁₂), D₂₂)).1.map Subtype.val
  have hinvG2 : (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪) * G.1 = 1 := by
    change ((G⁻¹ * G : Matrix.GeneralLinearGroup (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) = 1; simp
  have hinvG : G.1ᵀ * (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)ᵀ = 1 := by
    rw [← transpose_mul, hinvG2, transpose_one]
  have hcancel : G.1ᵀ * ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)ᵀ * M_blk *
      (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)) * G.1 = M_blk := by
    calc G.1ᵀ * ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)ᵀ * M_blk *
          (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)) * G.1
        = (G.1ᵀ * (↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪)ᵀ) * M_blk *
            ((↑G⁻¹ : Matrix (Fin n) (Fin n) 𝒪) * G.1) := by simp [Matrix.mul_assoc]
      _ = M_blk := by rw [hinvG, hinvG2, Matrix.one_mul, Matrix.mul_one]
  refine hcancel.trans (Matrix.ext fun i j ↦ ?_)
  simp only [M_blk, Matrix.map_apply, symBlockAssemble, submatrix_apply]
  rcases splitBlockEquiv hk i with _ | _ <;> rcases splitBlockEquiv hk j with _ | _ <;> rfl

section GeneralLocalRing

variable {𝒪 : Type u} [CommRing 𝒪] [IsNoetherianRing 𝒪] [IsLocalRing 𝒪] [TopologicalSpace 𝒪]
  [IsTopologicalRing 𝒪] [CompactSpace 𝒪] [SecondCountableTopology 𝒪]
  [MeasurableSpace 𝒪] [BorelSpace 𝒪]

local notation "𝔪_𝒪" => IsLocalRing.maximalIdeal 𝒪
local notation "π_𝒪" => IsLocalRing.residue 𝒪

/-- Unconditional product form of symmetric local ring cokernel reduction (`prop: Reduction`). -/
theorem symMatrixMeasure_residue_rank_inter_coker_eq (hopen : IsOpen ((𝔪_𝒪 : Ideal 𝒪) : Set 𝒪))
    {n k : ℕ} (hk : k ≤ n) {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) 𝒪 → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (B : Matrix (Fin m₂) (Fin m₂) 𝒪),
      Nonempty (matrixCoker A ≃ₗ[𝒪] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : SymMatrix 𝒪 n | E M.1 }) :
    symMatrixMeasure (ringHaar 𝒪) n
        ({ M : SymMatrix 𝒪 n | ((π_𝒪).mapMatrix M.1).rank = n - k } ∩ { M | E M.1 }) =
      symMatrixMeasure (ringHaar 𝒪) n { M : SymMatrix 𝒪 n | ((π_𝒪).mapMatrix M.1).rank = n - k } *
        symMatrixMeasure (idealHaar 𝔪_𝒪) k { K : SymMatrix ↥𝔪_𝒪 k | E (K.map Subtype.val).1 } := by
  let Rnk : Set (SymMatrix 𝒪 n) := { M : SymMatrix 𝒪 n | ((π_𝒪).mapMatrix M.1).rank = n - k }
  have hR_meas : MeasurableSet Rnk :=
    (isOpen_symMatrix_residue_pred hopen (fun A ↦ A.rank = n - k)).measurableSet
  have hmap_sub : Measurable (SymMatrix.map (Subtype.val : ↥𝔪_𝒪 → 𝒪) :
      SymMatrix ↥𝔪_𝒪 n → SymMatrix 𝒪 n) :=
    (continuous_symMatrix_map continuous_subtype_val n).measurable
  let perturb : SymMatrix 𝒪 n × SymMatrix ↥𝔪_𝒪 n → SymMatrix 𝒪 n :=
    fun q ↦ q.1 + q.2.map Subtype.val
  have hpert_meas : Measurable perturb := measurable_fst.add (hmap_sub.comp measurable_snd)
  have hpert_map := map_prod_add_of_isAddLeftInvariant
    (symMatrixMeasure (ringHaar 𝒪) n) (symMatrixMeasure (idealHaar 𝔪_𝒪) n) hmap_sub
  have hR_inv : ∀ M Δ, perturb (M, Δ) ∈ Rnk ↔ M ∈ Rnk := fun M Δ ↦
    Iff.of_eq (congr_arg (fun X ↦ X.rank = n - k) (mapMatrix_residue_add_ideal M.1 Δ.1))
  refine measure_inter_eq_mul_of_perturb (symMatrixMeasure (ringHaar 𝒪) n)
    (symMatrixMeasure (idealHaar 𝔪_𝒪) n) hpert_meas hpert_map hR_meas hSn hR_inv fun M hM ↦ ?_
  obtain ⟨G, Q, K₀, hQ_symm, hK₀_symm, hK₀_mem, hGMG⟩ :=
    (rank_residue_mapMatrix_eq_iff_exists_congruence hk M.2).mp hM
  let GT : Matrix.GeneralLinearGroup (Fin n) 𝒪 := Matrix.GeneralLinearGroup.mk'' G.1ᵀ
    (by rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp G.isUnit)
  obtain ⟨hψ_meas, hψ_map⟩ := map_idealSymCongr_symBlockAssemble 𝔪_𝒪 hk G
  let ψ := idealSymCongr 𝔪_𝒪 G⁻¹ ∘ symBlockAssemble (A := ↥𝔪_𝒪) hk
  have hTM : MeasurableSet { Δ : SymMatrix ↥𝔪_𝒪 n | perturb (M, Δ) ∈ { N | E N.1 } } :=
    hSn.preimage ((measurable_const_add M).comp hmap_sub)
  refine measure_fiber_eq_of_block_map _ (symMatrixMeasure (idealHaar 𝔪_𝒪) k)
    (symMatrixMeasure (idealHaar 𝔪_𝒪) n) hψ_meas hψ_map hTM fun ⟨D₁₁, D₁₂⟩ ↦ ?_
  obtain ⟨_, _, _, S_mat, _, hSp_val, hpert_block⟩ :=
    schur_perturb_blocks hk GT G Q hK₀_mem hGMG D₁₁.1 D₁₂ D₁₂ᵀ
  let S_p : SymMatrix ↥𝔪_𝒪 k := ⟨S_mat, isSymm_schur_shift hQ_symm hK₀_symm D₁₁ D₁₂ hSp_val⟩
  have hset : { D₂₂ : SymMatrix ↥𝔪_𝒪 k | ψ ((D₁₁, D₁₂), D₂₂) ∈
      { Δ : SymMatrix ↥𝔪_𝒪 n | perturb (M, Δ) ∈ { N | E N.1 } } } =
      (S_p + ·) ⁻¹' { K : SymMatrix ↥𝔪_𝒪 k | E (K.map Subtype.val).1 } := by
    ext D₂₂
    have hdiag := hpert_block D₂₂.1 (ψ ((D₁₁, D₁₂), D₂₂)).1
      (symBlock_congr_cancel 𝔪_𝒪 hk G D₁₁ D₁₂ D₂₂)
    have hcomm_K : (D₂₂.1 + S_mat).map Subtype.val = ((S_p + D₂₂).map Subtype.val).1 := by
      rw [SymMatrix.coe_map, SymMatrix.coe_add]
      exact congr_arg (Matrix.map · Subtype.val) (add_comm D₂₂.1 S_mat)
    rw [hcomm_K] at hdiag; exact hE_inv _ _ ⟨matrixCokerEquivOfBlockDiag hdiag⟩
  exact (congr_arg _ hset).trans (measure_preimage_add _ _ _)

/-- Conditional symmetric local ring cokernel reduction (`prop: Reduction`). -/
theorem cond_symMatrixMeasure_coker_eq_idealHaar (hopen : IsOpen ((𝔪_𝒪 : Ideal 𝒪) : Set 𝒪))
    {n k : ℕ} (hk : k ≤ n) {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) 𝒪 → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (B : Matrix (Fin m₂) (Fin m₂) 𝒪),
      Nonempty (matrixCoker A ≃ₗ[𝒪] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : SymMatrix 𝒪 n | E M.1 }) :
    (symMatrixMeasure (ringHaar 𝒪) n)[{ M : SymMatrix 𝒪 n | E M.1 } |
        { M : SymMatrix 𝒪 n | ((π_𝒪).mapMatrix M.1).rank = n - k }] =
      symMatrixMeasure (idealHaar 𝔪_𝒪) k { K : SymMatrix ↥𝔪_𝒪 k | E (K.map Subtype.val).1 } := by
  have hR_meas : MeasurableSet { M : SymMatrix 𝒪 n | ((π_𝒪).mapMatrix M.1).rank = n - k } :=
    (isOpen_symMatrix_residue_pred hopen (fun A ↦ A.rank = n - k)).measurableSet
  rw [ProbabilityTheory.cond_apply hR_meas,
    symMatrixMeasure_residue_rank_inter_coker_eq hopen hk hE_inv hSn, ← mul_assoc,
    ENNReal.inv_mul_cancel (symMatrixMeasure_residue_rank_ne_zero hopen hk) (measure_ne_top _ _),
    one_mul]

/-- Unconditional product form of the joint `(M, ζ)` symmetric vector-cokernel reduction. -/
theorem symMatrixVecMeasure_residue_rank_inter_coker_eq (hopen : IsOpen ((𝔪_𝒪 : Ideal 𝒪) : Set 𝒪))
    {n k : ℕ} (hk : k ≤ n) {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) 𝒪 → (Fin m → 𝒪) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (z₁ : Fin m₁ → 𝒪)
      (B : Matrix (Fin m₂) (Fin m₂) 𝒪) (z₂ : Fin m₂ → 𝒪),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[𝒪] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { p : SymMatrix 𝒪 n × (Fin n → 𝒪) | E p.1.1 p.2 })
    (hSk : MeasurableSet { q : SymMatrix ↥𝔪_𝒪 k × (Fin k → 𝒪) | E (q.1.map Subtype.val).1 q.2 }) :
    ((symMatrixMeasure (ringHaar 𝒪) n).prod (vecMeasure (ringHaar 𝒪) n))
        ({ p : SymMatrix 𝒪 n × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1.1).rank = n - k } ∩
          { p | E p.1.1 p.2 }) =
      symMatrixMeasure (ringHaar 𝒪) n { M : SymMatrix 𝒪 n | ((π_𝒪).mapMatrix M.1).rank = n - k } *
        ((symMatrixMeasure (idealHaar 𝔪_𝒪) k).prod (vecMeasure (ringHaar 𝒪) k))
          { q : SymMatrix ↥𝔪_𝒪 k × (Fin k → 𝒪) | E (q.1.map Subtype.val).1 q.2 } := by
  let e := splitBlockEquiv hk
  let μX := (symMatrixMeasure (ringHaar 𝒪) n).prod (vecMeasure (ringHaar 𝒪) n)
  let μD := (symMatrixMeasure (idealHaar 𝔪_𝒪) n).prod (vecMeasure (ringHaar 𝒪) n)
  let _ := isAddLeftInvariant_prod (symMatrixMeasure (ringHaar 𝒪) n) (vecMeasure (ringHaar 𝒪) n)
  let Rvec : Set (SymMatrix 𝒪 n × (Fin n → 𝒪)) := { p | ((π_𝒪).mapMatrix p.1.1).rank = n - k }
  have hR_meas : MeasurableSet Rvec :=
    (isOpen_symMatrix_residue_pred hopen (fun A ↦ A.rank = n - k)).measurableSet.preimage
      measurable_fst
  have hf_meas : Measurable (fun d : SymMatrix ↥𝔪_𝒪 n × (Fin n → 𝒪) ↦
      (d.1.map (Subtype.val : ↥𝔪_𝒪 → 𝒪), d.2)) :=
    ((continuous_symMatrix_map continuous_subtype_val n).measurable.comp measurable_fst).prodMk
      measurable_snd
  let perturb : (SymMatrix 𝒪 n × (Fin n → 𝒪)) × (SymMatrix ↥𝔪_𝒪 n × (Fin n → 𝒪)) →
      SymMatrix 𝒪 n × (Fin n → 𝒪) := fun q ↦ q.1 + (q.2.1.map Subtype.val, q.2.2)
  have hpert_meas : Measurable perturb := measurable_fst.add (hf_meas.comp measurable_snd)
  have hpert_map := map_prod_add_of_isAddLeftInvariant μX μD hf_meas
  have hR_inv : ∀ x d, perturb (x, d) ∈ Rvec ↔ x ∈ Rvec := fun ⟨M, _⟩ ⟨Δ, _⟩ ↦
    Iff.of_eq (congr_arg (fun X ↦ X.rank = n - k) (mapMatrix_residue_add_ideal M.1 Δ.1))
  have hR_prod : μX Rvec =
      symMatrixMeasure (ringHaar 𝒪) n { M | ((π_𝒪).mapMatrix M.1).rank = n - k } := by
    rw [show Rvec = { M : SymMatrix 𝒪 n | ((π_𝒪).mapMatrix M.1).rank = n - k } ×ˢ Set.univ by
      ext ⟨_, _⟩; simp [Rvec], Measure.prod_prod, measure_univ, mul_one]
  rw [← hR_prod]
  refine measure_inter_eq_mul_of_perturb μX μD hpert_meas hpert_map hR_meas hSn hR_inv ?_
  intro ⟨M, ζ⟩ hM
  obtain ⟨G, Q, K₀, hQ_symm, hK₀_symm, hK₀_mem, hGMG⟩ :=
    (rank_residue_mapMatrix_eq_iff_exists_congruence hk M.2).mp hM
  let GT : Matrix.GeneralLinearGroup (Fin n) 𝒪 := Matrix.GeneralLinearGroup.mk'' G.1ᵀ
    (by rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp G.isUnit)
  let μP := (symMatrixMeasure (idealHaar 𝔪_𝒪) (n - k)).prod
    (rectMatrixMeasure (idealHaar 𝔪_𝒪) (n - k) k)
  let μK := (symMatrixMeasure (idealHaar 𝔪_𝒪) k).prod (vecMeasure (ringHaar 𝒪) n)
  obtain ⟨hψ₁_meas, hψ₁_map⟩ := map_idealSymCongr_symBlockAssemble 𝔪_𝒪 hk G
  let ψ₁ := idealSymCongr 𝔪_𝒪 G⁻¹ ∘ symBlockAssemble (A := ↥𝔪_𝒪) hk
  let ψ : (SymMatrix ↥𝔪_𝒪 (n - k) × Matrix (Fin (n - k)) (Fin k) ↥𝔪_𝒪) ×
      (SymMatrix ↥𝔪_𝒪 k × (Fin n → 𝒪)) → SymMatrix ↥𝔪_𝒪 n × (Fin n → 𝒪) :=
    fun q ↦ (ψ₁ (q.1, q.2.1), q.2.2 - ζ)
  have hsub_meas : Measurable (· - ζ : (Fin n → 𝒪) → (Fin n → 𝒪)) :=
    (continuous_id.sub continuous_const).measurable
  have hψ_meas : Measurable ψ :=
    (hψ₁_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hsub_meas.comp (measurable_snd.comp measurable_snd))
  have hψ_map : (μP.prod μK).map ψ = μD := by
    symm; refine Measure.prod_eq fun S T hS hT ↦ ?_
    rw [Measure.map_apply hψ_meas (hS.prod hT),
      Measure.prod_apply ((hS.prod hT).preimage hψ_meas)]
    have hsec : ∀ p, μK (Prod.mk p ⁻¹' (ψ ⁻¹' (S ×ˢ T))) =
        symMatrixMeasure (idealHaar 𝔪_𝒪) k (Prod.mk p ⁻¹' (ψ₁ ⁻¹' S)) *
          vecMeasure (ringHaar 𝒪) n T := fun p ↦ by
      rw [show Prod.mk p ⁻¹' (ψ ⁻¹' (S ×ˢ T)) =
          (Prod.mk p ⁻¹' (ψ₁ ⁻¹' S)) ×ˢ ((· - ζ) ⁻¹' T) by ext ⟨_, _⟩; simp [ψ],
        Measure.prod_prod, ← Measure.map_apply hsub_meas hT,
        map_sub_const_vecMeasure (ringHaar 𝒪) ζ]
    simp_rw [hsec]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left (hS.preimage hψ₁_meas)),
      ← Measure.prod_apply (hS.preimage hψ₁_meas), ← Measure.map_apply hψ₁_meas hS, hψ₁_map]
  have hTM : MeasurableSet { d : SymMatrix ↥𝔪_𝒪 n × (Fin n → 𝒪) | perturb ((M, ζ), d) ∈
      { p | E p.1.1 p.2 } } := hSn.preimage (measurable_const.add hf_meas)
  refine measure_fiber_eq_of_block_map μP μK μD hψ_meas hψ_map hTM fun ⟨D₁₁, D₁₂⟩ ↦ ?_
  obtain ⟨U_p, _, _, S_mat, _, hSp_val, hpert_block⟩ :=
    schur_perturb_blocks hk GT G Q hK₀_mem hGMG D₁₁.1 D₁₂ D₁₂ᵀ
  let S_p : SymMatrix ↥𝔪_𝒪 k := ⟨S_mat, isSymm_schur_shift hQ_symm hK₀_symm D₁₁ D₁₂ hSp_val⟩
  let g_p : SymMatrix ↥𝔪_𝒪 k × (Fin n → 𝒪) → SymMatrix ↥𝔪_𝒪 k × (Fin k → 𝒪) :=
    Prod.map (· + S_p) (fun (ξ : Fin n → 𝒪) (j : Fin k) ↦ (U_p.1 *ᵥ ξ) (e.symm (Sum.inr j)))
  have hg1_meas : Measurable (· + S_p : SymMatrix ↥𝔪_𝒪 k → SymMatrix ↥𝔪_𝒪 k) :=
    measurable_add_const S_p
  have hg2_meas : Measurable (fun (ξ : Fin n → 𝒪) (j : Fin k) ↦
      (U_p.1 *ᵥ ξ) (e.symm (Sum.inr j))) :=
    ((continuous_pi fun j ↦ continuous_apply (e.symm (Sum.inr j))).comp
      (continuous_mulVec_const U_p.1)).measurable
  have hgp_map : μK.map g_p =
      (symMatrixMeasure (idealHaar 𝔪_𝒪) k).prod (vecMeasure (ringHaar 𝒪) k) :=
    (MeasurePreserving.prod ⟨hg1_meas, map_add_const_symMatrixMeasure (idealHaar 𝔪_𝒪) S_p⟩
      ⟨hg2_meas, map_mulVec_projRight_vecMeasure U_p e⟩).map_eq
  have hset : { r : SymMatrix ↥𝔪_𝒪 k × (Fin n → 𝒪) | ψ ((D₁₁, D₁₂), r) ∈
      { d | perturb ((M, ζ), d) ∈ { p | E p.1.1 p.2 } } } =
      g_p ⁻¹' { q : SymMatrix ↥𝔪_𝒪 k × (Fin k → 𝒪) | E (q.1.map Subtype.val).1 q.2 } := by
    ext ⟨D₂₂, ξ⟩
    have hdiag := hpert_block D₂₂.1 (ψ₁ ((D₁₁, D₁₂), D₂₂)).1
      (symBlock_congr_cancel 𝔪_𝒪 hk G D₁₁ D₁₂ D₂₂)
    change E (M.1 + (ψ₁ ((D₁₁, D₁₂), D₂₂)).1.map Subtype.val) (ζ + (ξ - ζ)) ↔
      E ((D₂₂ + S_p).map Subtype.val).1 (fun j ↦ (U_p.1 *ᵥ ξ) (e.symm (Sum.inr j)))
    exact (Iff.of_eq (congr_arg (E _) (add_sub_cancel ζ ξ))).trans
      (hE_inv _ _ _ _ ⟨matrixVecCokerEquivOfBlockDiag hdiag ξ⟩)
  exact (congr_arg μK hset).trans
    ((Measure.map_apply (hg1_meas.prodMap hg2_meas) hSk).symm.trans
      (congr_arg (· { q : SymMatrix ↥𝔪_𝒪 k × (Fin k → 𝒪) | E (q.1.map Subtype.val).1 q.2 })
        hgp_map))

/-- Conditional probability form of the joint `(M, ζ)` symmetric vector-cokernel reduction. -/
theorem cond_symMatrixVecMeasure_coker_eq_idealHaar (hopen : IsOpen ((𝔪_𝒪 : Ideal 𝒪) : Set 𝒪))
    {n k : ℕ} (hk : k ≤ n) {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) 𝒪 → (Fin m → 𝒪) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) 𝒪) (z₁ : Fin m₁ → 𝒪)
      (B : Matrix (Fin m₂) (Fin m₂) 𝒪) (z₂ : Fin m₂ → 𝒪),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[𝒪] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { p : SymMatrix 𝒪 n × (Fin n → 𝒪) | E p.1.1 p.2 })
    (hSk : MeasurableSet { q : SymMatrix ↥𝔪_𝒪 k × (Fin k → 𝒪) | E (q.1.map Subtype.val).1 q.2 }) :
    ((symMatrixMeasure (ringHaar 𝒪) n).prod (vecMeasure (ringHaar 𝒪) n))[
        { p : SymMatrix 𝒪 n × (Fin n → 𝒪) | E p.1.1 p.2 } |
        { p : SymMatrix 𝒪 n × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1.1).rank = n - k }] =
      ((symMatrixMeasure (idealHaar 𝔪_𝒪) k).prod (vecMeasure (ringHaar 𝒪) k))
        { q : SymMatrix ↥𝔪_𝒪 k × (Fin k → 𝒪) | E (q.1.map Subtype.val).1 q.2 } := by
  have hR_meas : MeasurableSet
      { p : SymMatrix 𝒪 n × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1.1).rank = n - k } :=
    (isOpen_symMatrix_residue_pred hopen (fun A ↦ A.rank = n - k)).measurableSet.preimage
      measurable_fst
  have hR_prod : ((symMatrixMeasure (ringHaar 𝒪) n).prod (vecMeasure (ringHaar 𝒪) n))
      { p : SymMatrix 𝒪 n × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1.1).rank = n - k } =
      symMatrixMeasure (ringHaar 𝒪) n
        { M : SymMatrix 𝒪 n | ((π_𝒪).mapMatrix M.1).rank = n - k } := by
    rw [show { p : SymMatrix 𝒪 n × (Fin n → 𝒪) | ((π_𝒪).mapMatrix p.1.1).rank = n - k } =
        { M : SymMatrix 𝒪 n | ((π_𝒪).mapMatrix M.1).rank = n - k } ×ˢ Set.univ by ext ⟨_, _⟩; simp,
      Measure.prod_prod, measure_univ, mul_one]
  rw [ProbabilityTheory.cond_apply hR_meas, hR_prod,
    symMatrixVecMeasure_residue_rank_inter_coker_eq hopen hk hE_inv hSn hSk, ← mul_assoc,
    ENNReal.inv_mul_cancel (symMatrixMeasure_residue_rank_ne_zero hopen hk) (measure_ne_top _ _),
    one_mul]

end GeneralLocalRing

/-! ### Specialization to `LocalPieceRingBorel` (`R_{p, β}`, `cor: ReductionBounded`) -/

section LocalPieceReduction

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

local notation "R_pβ" => LocalPieceRingBorel p β hβ hirr
local notation "𝔪_pβ" => IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr)
local notation "π_pβ" => IsLocalRing.residue (LocalPieceRingBorel p β hβ hirr)
local notation "μ_pβ" => localPieceHaar p β hβ hirr

/-- Openness of the maximal ideal of `LocalPieceRingBorel p β hβ hirr`. -/
theorem isOpen_maximalIdeal_localPieceRingBorel : IsOpen ((𝔪_pβ : Ideal R_pβ) : Set R_pβ) := by
  simpa only [pow_one] using isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr 1

/-- Explicit generators `(p, β)` of the maximal ideal of `LocalPieceRingBorel p β hβ hirr`. -/
theorem maximalIdeal_localPieceRingBorel :
    𝔪_pβ = Ideal.span {(p : R_pβ), algebraMap (Polynomial ℤ) R_pβ β} :=
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  maximalIdeal_localPieceRing p hirr

/-- Every `(p, β)`-linear combination `p • x + algebraMap ℤ[X] R_{p, β} β * y` belongs to `𝔪_pβ`. -/
theorem mem_maximalIdeal_localPieceRingBorel_of_linearComb (x y : R_pβ) :
    p • x + algebraMap (Polynomial ℤ) R_pβ β * y ∈ 𝔪_pβ := by
  rw [maximalIdeal_localPieceRingBorel p β hβ hirr, nsmul_eq_mul, Ideal.mem_span_pair]
  exact ⟨x, y, by ring⟩

/-- Symmetric `k × k` matrix in `SymMatrix ↥(maximalIdeal R_{p, β}) k` formed via `p H₁ + β H₂`. -/
noncomputable def localPieceSymIdealCombine {k : ℕ} (H₁ H₂ : SymMatrix R_pβ k) :
    SymMatrix ↥𝔪_pβ k :=
  ⟨Matrix.of fun i j ↦
      ⟨p • H₁.1 i j + algebraMap (Polynomial ℤ) R_pβ β * H₂.1 i j,
        mem_maximalIdeal_localPieceRingBorel_of_linearComb p β hβ hirr (H₁.1 i j) (H₂.1 i j)⟩, by
    rw [Matrix.IsSymm]; refine Matrix.ext fun i j ↦ Subtype.ext ?_
    simp [H₁.2.apply i j, H₂.2.apply i j]⟩

@[simp] theorem map_val_localPieceSymIdealCombine {k : ℕ} (H₁ H₂ : SymMatrix R_pβ k) :
    (localPieceSymIdealCombine p β hβ hirr H₁ H₂).map Subtype.val =
      p • H₁ + algebraMap (Polynomial ℤ) R_pβ β • H₂ :=
  SymMatrix.ext <| Matrix.ext fun i j ↦ by
    change p • H₁.1 i j + algebraMap (Polynomial ℤ) R_pβ β * H₂.1 i j =
      ((p • H₁ + algebraMap (Polynomial ℤ) R_pβ β • H₂).1) i j
    simp only [SymMatrix.coe_add, SymMatrix.coe_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]

private theorem continuous_localPieceSymIdealCombine (k : ℕ) :
    Continuous (fun H : SymMatrix R_pβ k × SymMatrix R_pβ k ↦
      localPieceSymIdealCombine p β hβ hirr H.1 H.2) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ Continuous.subtype_mk ?_ _) _
  have h1 : Continuous (fun H : SymMatrix R_pβ k × SymMatrix R_pβ k ↦ (p : R_pβ) * H.1.1 i j) :=
    continuous_const.mul ((continuous_subtype_val.comp continuous_fst).matrix_elem i j)
  have h2 : Continuous (fun H : SymMatrix R_pβ k × SymMatrix R_pβ k ↦
      algebraMap (Polynomial ℤ) R_pβ β * H.2.1 i j) :=
    continuous_const.mul ((continuous_subtype_val.comp continuous_snd).matrix_elem i j)
  convert Continuous.add h1 h2 using 1; ext H; simp [nsmul_eq_mul]

/-- Generator law for `SymHaar(𝔪^{k × k})` over `R_{p, β}` (`cor: ReductionBounded`). -/
theorem map_prod_symMatrixMeasure_localPieceSymIdealCombine (k : ℕ) :
    ((symMatrixMeasure μ_pβ k).prod (symMatrixMeasure μ_pβ k)).map
      (fun H ↦ localPieceSymIdealCombine p β hβ hirr H.1 H.2) =
      symMatrixMeasure (idealHaar 𝔪_pβ) k := by
  let μ := symMatrixMeasure μ_pβ k
  let _ := isAddLeftInvariant_prod μ μ
  let φ : (SymMatrix R_pβ k × SymMatrix R_pβ k) →+ SymMatrix ↥𝔪_pβ k :=
    { toFun := fun H ↦ localPieceSymIdealCombine p β hβ hirr H.1 H.2
      map_zero' := SymMatrix.ext <| Matrix.ext fun i j ↦ Subtype.ext <| by
        simp [localPieceSymIdealCombine]
      map_add' := fun x y ↦ SymMatrix.ext <| Matrix.ext fun i j ↦ Subtype.ext <| by
        rw [SymMatrix.coe_add, Matrix.add_apply]
        simp only [localPieceSymIdealCombine, Prod.fst_add, Prod.snd_add, SymMatrix.coe_add,
          Matrix.add_apply, Matrix.of_apply, AddMemClass.mk_add_mk, nsmul_eq_mul]
        ring }
  refine map_addMonoidHom_eq_of_surjective (μ.prod μ) _ φ
    (continuous_localPieceSymIdealCombine p β hβ hirr k) fun K ↦ ?_
  have hmem : ∀ u : UpperTriIdx k, ∃ c : R_pβ × R_pβ,
      p • c.1 + algebraMap (Polynomial ℤ) R_pβ β * c.2 = (K.1 u.1.1 u.1.2).1 := fun u ↦ by
    let x : ↥𝔪_pβ := K.1 u.1.1 u.1.2
    have hx : x.1 ∈ Ideal.span {(p : R_pβ), algebraMap (Polynomial ℤ) R_pβ β} :=
      maximalIdeal_localPieceRingBorel p β hβ hirr ▸ x.2
    obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.mp hx
    refine ⟨(c₁, c₂), ?_⟩
    change p • c₁ + algebraMap (Polynomial ℤ) R_pβ β * c₂ = x.1
    rw [nsmul_eq_mul, ← hc]; ring
  let c₁ : UpperTriIdx k → R_pβ := fun u ↦ (Classical.choose (hmem u)).1
  let c₂ : UpperTriIdx k → R_pβ := fun u ↦ (Classical.choose (hmem u)).2
  have hc : ∀ u : UpperTriIdx k, p • c₁ u + algebraMap (Polynomial ℤ) R_pβ β * c₂ u =
      (K.1 u.1.1 u.1.2).1 := fun u ↦ Classical.choose_spec (hmem u)
  let H₁ := (symUpperEquiv R_pβ k).symm c₁; let H₂ := (symUpperEquiv R_pβ k).symm c₂
  refine ⟨(H₁, H₂), SymMatrix.ext <| Matrix.ext fun i j ↦ Subtype.ext ?_⟩
  change p • H₁.1 i j + algebraMap (Polynomial ℤ) R_pβ β * H₂.1 i j = (K.1 i j).1
  by_cases hij : i ≤ j
  · rw [symUpperEquiv_symm_apply_of_le c₁ hij, symUpperEquiv_symm_apply_of_le c₂ hij]
    exact hc ⟨(i, j), hij⟩
  · have hji : j ≤ i := le_of_not_ge hij
    rw [← H₁.2.apply i j, ← H₂.2.apply i j, ← congr_arg Subtype.val (K.2.apply i j),
      symUpperEquiv_symm_apply_of_le c₁ hji, symUpperEquiv_symm_apply_of_le c₂ hji]
    exact hc ⟨(j, i), hji⟩

private theorem measurable_symMatrix_val (k : ℕ) :
    Measurable (SymMatrix.map (Subtype.val : ↥𝔪_pβ → R_pβ) :
      SymMatrix ↥𝔪_pβ k → SymMatrix R_pβ k) :=
  (continuous_symMatrix_map continuous_subtype_val k).measurable

private theorem measurable_localPieceSymLinearComb (k : ℕ) :
    Measurable (fun H : SymMatrix R_pβ k × SymMatrix R_pβ k ↦
      p • H.1 + algebraMap (Polynomial ℤ) R_pβ β • H.2) := by
  convert ((continuous_symMatrix_map continuous_subtype_val k).comp
    (continuous_localPieceSymIdealCombine p β hβ hirr k)).measurable using 1
  exact funext fun H ↦ (map_val_localPieceSymIdealCombine p β hβ hirr H.1 H.2).symm

/-- Ambient-ring form of the generator law over `R_{p, β}` (`cor: ReductionBounded`). -/
theorem map_prod_symMatrixMeasure_localPieceLinearComb (k : ℕ) :
    ((symMatrixMeasure μ_pβ k).prod (symMatrixMeasure μ_pβ k)).map
      (fun H ↦ p • H.1 + algebraMap (Polynomial ℤ) R_pβ β • H.2) =
      (symMatrixMeasure (idealHaar 𝔪_pβ) k).map (SymMatrix.map Subtype.val) := by
  rw [← map_prod_symMatrixMeasure_localPieceSymIdealCombine p β hβ hirr k,
    Measure.map_map (measurable_symMatrix_val p β hβ hirr k)
      (continuous_localPieceSymIdealCombine p β hβ hirr k).measurable]
  exact congr_arg (Measure.map · _)
    (funext fun H ↦ (map_val_localPieceSymIdealCombine p β hβ hirr H.1 H.2).symm)

/-- Unconditional product form of the symmetric `R_{p, β}` cokernel reduction (`k ≤ n`). -/
theorem symMatrixMeasure_localPieceHaar_residue_rank_inter_coker_eq {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (B : Matrix (Fin m₂) (Fin m₂) R_pβ),
      Nonempty (matrixCoker A ≃ₗ[R_pβ] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : SymMatrix R_pβ n | E M.1 }) :
    symMatrixMeasure μ_pβ n
        ({ M : SymMatrix R_pβ n | ((π_pβ).mapMatrix M.1).rank = n - k } ∩ { M | E M.1 }) =
      symMatrixMeasure μ_pβ n { M : SymMatrix R_pβ n | ((π_pβ).mapMatrix M.1).rank = n - k } *
        symMatrixMeasure (idealHaar 𝔪_pβ) k { K : SymMatrix ↥𝔪_pβ k | E (K.map Subtype.val).1 } :=
  symMatrixMeasure_residue_rank_inter_coker_eq
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk hE_inv hSn

/-- Symmetric `R_{p, β}` cokernel reduction conditioned on residue rank `n - k` (`k ≤ n`). -/
theorem cond_symMatrixMeasure_localPieceHaar_coker_eq {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (B : Matrix (Fin m₂) (Fin m₂) R_pβ),
      Nonempty (matrixCoker A ≃ₗ[R_pβ] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : SymMatrix R_pβ n | E M.1 }) :
    (symMatrixMeasure μ_pβ n)[{ M : SymMatrix R_pβ n | E M.1 } |
        { M : SymMatrix R_pβ n | ((π_pβ).mapMatrix M.1).rank = n - k }] =
      symMatrixMeasure (idealHaar 𝔪_pβ) k { K : SymMatrix ↥𝔪_pβ k | E (K.map Subtype.val).1 } :=
  cond_symMatrixMeasure_coker_eq_idealHaar
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk hE_inv hSn

/-- Explicit `(p, β)`-generator form of the symmetric `R_{p, β}` cokernel reduction (`k ≤ n`). -/
theorem cond_symMatrixMeasure_localPieceHaar_coker_eq_sum {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (B : Matrix (Fin m₂) (Fin m₂) R_pβ),
      Nonempty (matrixCoker A ≃ₗ[R_pβ] matrixCoker B) → (E A ↔ E B))
    (hSn : MeasurableSet { M : SymMatrix R_pβ n | E M.1 })
    (hSk : MeasurableSet { M : SymMatrix R_pβ k | E M.1 }) :
    (symMatrixMeasure μ_pβ n)[{ M : SymMatrix R_pβ n | E M.1 } |
        { M : SymMatrix R_pβ n | ((π_pβ).mapMatrix M.1).rank = n - k }] =
      ((symMatrixMeasure μ_pβ k).prod (symMatrixMeasure μ_pβ k))
        { H | E (p • H.1 + algebraMap (Polynomial ℤ) R_pβ β • H.2).1 } :=
  (cond_symMatrixMeasure_localPieceHaar_coker_eq p β hβ hirr hk hE_inv hSn).trans <|
    (((Measure.map_apply (measurable_symMatrix_val p β hβ hirr k) hSk).symm.trans
      (congr_arg (· { M : SymMatrix R_pβ k | E M.1 })
        (map_prod_symMatrixMeasure_localPieceLinearComb p β hβ hirr k).symm)).trans
      (Measure.map_apply (measurable_localPieceSymLinearComb p β hβ hirr k) hSk))

/-- Unconditional product form of the `(M, ζ)` symmetric vector-cokernel reduction (`k ≤ n`). -/
theorem symMatrixVecMeasure_localPieceHaar_residue_rank_inter_coker_eq {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → (Fin m → R_pβ) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (z₁ : Fin m₁ → R_pβ)
      (B : Matrix (Fin m₂) (Fin m₂) R_pβ) (z₂ : Fin m₂ → R_pβ),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[R_pβ] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { q : SymMatrix R_pβ n × (Fin n → R_pβ) | E q.1.1 q.2 })
    (hSk : MeasurableSet
      { q : SymMatrix ↥𝔪_pβ k × (Fin k → R_pβ) | E (q.1.map Subtype.val).1 q.2 }) :
    ((symMatrixMeasure μ_pβ n).prod (vecMeasure μ_pβ n))
        ({ q : SymMatrix R_pβ n × (Fin n → R_pβ) | ((π_pβ).mapMatrix q.1.1).rank = n - k } ∩
          { q | E q.1.1 q.2 }) =
      symMatrixMeasure μ_pβ n { M : SymMatrix R_pβ n | ((π_pβ).mapMatrix M.1).rank = n - k } *
        ((symMatrixMeasure (idealHaar 𝔪_pβ) k).prod (vecMeasure μ_pβ k))
          { q : SymMatrix ↥𝔪_pβ k × (Fin k → R_pβ) | E (q.1.map Subtype.val).1 q.2 } :=
  symMatrixVecMeasure_residue_rank_inter_coker_eq
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk hE_inv hSn hSk

/-- Conditional form of the joint `(M, ζ)` symmetric vector-cokernel reduction over `R_{p, β}`. -/
theorem cond_symMatrixVecMeasure_localPieceHaar_coker_eq {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → (Fin m → R_pβ) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (z₁ : Fin m₁ → R_pβ)
      (B : Matrix (Fin m₂) (Fin m₂) R_pβ) (z₂ : Fin m₂ → R_pβ),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[R_pβ] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { q : SymMatrix R_pβ n × (Fin n → R_pβ) | E q.1.1 q.2 })
    (hSk : MeasurableSet
      { q : SymMatrix ↥𝔪_pβ k × (Fin k → R_pβ) | E (q.1.map Subtype.val).1 q.2 }) :
    ((symMatrixMeasure μ_pβ n).prod (vecMeasure μ_pβ n))[
        { q : SymMatrix R_pβ n × (Fin n → R_pβ) | E q.1.1 q.2 } |
        { q : SymMatrix R_pβ n × (Fin n → R_pβ) | ((π_pβ).mapMatrix q.1.1).rank = n - k }] =
      ((symMatrixMeasure (idealHaar 𝔪_pβ) k).prod (vecMeasure μ_pβ k))
        { q : SymMatrix ↥𝔪_pβ k × (Fin k → R_pβ) | E (q.1.map Subtype.val).1 q.2 } :=
  cond_symMatrixVecMeasure_coker_eq_idealHaar
    (isOpen_maximalIdeal_localPieceRingBorel p β hβ hirr) hk hE_inv hSn hSk

/-- Explicit `(p, β)`-generator form of the joint `(M, ζ)` symmetric vector-cokernel reduction. -/
theorem cond_symMatrixVecMeasure_localPieceHaar_coker_eq_sum {n k : ℕ} (hk : k ≤ n)
    {E : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) R_pβ → (Fin m → R_pβ) → Prop}
    (hE_inv : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R_pβ) (z₁ : Fin m₁ → R_pβ)
      (B : Matrix (Fin m₂) (Fin m₂) R_pβ) (z₂ : Fin m₂ → R_pβ),
      Nonempty (matrixVecCoker A z₁ ≃ₗ[R_pβ] matrixVecCoker B z₂) → (E A z₁ ↔ E B z₂))
    (hSn : MeasurableSet { q : SymMatrix R_pβ n × (Fin n → R_pβ) | E q.1.1 q.2 })
    (hSk : MeasurableSet { q : SymMatrix R_pβ k × (Fin k → R_pβ) | E q.1.1 q.2 }) :
    ((symMatrixMeasure μ_pβ n).prod (vecMeasure μ_pβ n))[
        { q : SymMatrix R_pβ n × (Fin n → R_pβ) | E q.1.1 q.2 } |
        { q : SymMatrix R_pβ n × (Fin n → R_pβ) | ((π_pβ).mapMatrix q.1.1).rank = n - k }] =
      (((symMatrixMeasure μ_pβ k).prod (symMatrixMeasure μ_pβ k)).prod (vecMeasure μ_pβ k))
        { q | E (p • q.1.1 + algebraMap (Polynomial ℤ) R_pβ β • q.1.2).1 q.2 } := by
  have hval := measurable_symMatrix_val p β hβ hirr k
  have hcomb := measurable_localPieceSymLinearComb p β hβ hirr k
  have hprod_map := ((MeasurePreserving.prod
      ⟨hcomb, map_prod_symMatrixMeasure_localPieceLinearComb p β hβ hirr k⟩
      (MeasurePreserving.id (vecMeasure μ_pβ k))).map_eq).trans
    (MeasurePreserving.prod
      (μb := (symMatrixMeasure (idealHaar 𝔪_pβ) k).map (SymMatrix.map Subtype.val))
      ⟨hval, rfl⟩ (MeasurePreserving.id (vecMeasure μ_pβ k))).map_eq.symm
  exact (cond_symMatrixVecMeasure_localPieceHaar_coker_eq p β hβ hirr hk hE_inv hSn
    (hSk.preimage (hval.prodMap measurable_id))).trans <|
    (((Measure.map_apply (hval.prodMap measurable_id) hSk).symm.trans
      (congr_arg (· { q : SymMatrix R_pβ k × (Fin k → R_pβ) | E q.1.1 q.2 }) hprod_map.symm)).trans
      (Measure.map_apply (hcomb.prodMap measurable_id) hSk))

end LocalPieceReduction

end Papers.arxiv_2603_26932

end
