module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Canonical Hilbert Structure on Higher-Order Sobolev Spaces `H^k(Ω)`

Upstream `TauCeti.Wkp` constructs `W^{k,p}(Ω)` on an open subset `Ω` of a finite-dimensional real
inner product space `E`, recording iterated weak derivatives in `TauCeti.IteratedGradient E j`
with operator norms. For `k ≥ 2` and `dim E ≥ 2`, `TauCeti.Wkp (volume : Measure E) Ω 2 k` fails
the parallelogram law. This module constructs the canonical Hilbert Sobolev space
`MeasureTheory.WkpHilbert Ω k` (`H^k(Ω)`) wrapping `TauCeti.Wkp (volume : Measure E) Ω 2 k`
with its basis-invariant Hilbert–Schmidt weak-jet inner product.

## Main declarations

* `MeasureTheory.iteratedGradientToHS`, `MeasureTheory.hsToIteratedGradient`,
  `MeasureTheory.iteratedGradientHSInner`, `MeasureTheory.iteratedGradientHSNormSq`.
* `MeasureTheory.SobolevJetHilbert`, `MeasureTheory.wkpToSobolevJetCLM`.
* `MeasureTheory.WkpHilbert` and structural operators `toWkpCLE`, `ofWkpCLM`, `valueCLM`,
  `lowerOrderCLM`, `castOrderLECLM`, `lineDerivCLM`, `restrictCLM`, `ofContDiffOn`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.2.2.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., §3.1.
-/

public section
noncomputable section
namespace MeasureTheory

open TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff

universe u

private theorem lp_norm_le_mul_of_ae {α F G : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Lp F p μ}
    {g : Lp G p μ} {c : ℝ} (hc : 0 ≤ c) (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) : ‖f‖ ≤ c * ‖g‖ := by
  let A : Lp ℝ p μ := (Lp.memLp g).norm.toLp _
  have hA : ‖c • A‖ = c * ‖g‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc, Lp.norm_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  rw [← hA]; refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hle, (Lp.memLp g).norm.coeFn_toLp, Lp.coeFn_smul c A] with x hx hAx hsm
  rwa [hsm, Pi.smul_apply, hAx, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))]

section IteratedGradientHS

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Multi-index coordinate evaluation of `TauCeti.IteratedGradient E j` in an orthonormal
basis. -/
def iteratedGradientEvalBasis {ι : Type*} [Fintype ι] (b' : OrthonormalBasis ι ℝ E) :
    (j : ℕ) → TauCeti.IteratedGradient E j →ₗ[ℝ] EuclideanSpace ℝ (Fin (j + 1) → ι)
  | 0 => { toFun := fun v ↦ WithLp.toLp 2 fun α ↦ ⟪v, b' (α 0)⟫_ℝ
           map_add' := fun _ _ ↦ by ext; simp [inner_add_left]
           map_smul' := fun _ _ ↦ by ext; simp [real_inner_smul_left] }
  | j + 1 =>
      { toFun := fun A ↦
          WithLp.toLp 2 fun α ↦ iteratedGradientEvalBasis b' j (A (b' (α 0))) (Fin.tail α)
        map_add' := fun A B ↦ by
          ext α; exact congrArg (fun f : EuclideanSpace ℝ _ ↦ f (Fin.tail α)) (map_add _ _ _)
        map_smul' := fun r A ↦ by
          ext α; exact congrArg (fun f : EuclideanSpace ℝ _ ↦ f (Fin.tail α)) (map_smul _ r _) }

private theorem inner_evalBasis_zero {ι : Type*} [Fintype ι] (b' : OrthonormalBasis ι ℝ E)
    (v w : TauCeti.IteratedGradient E 0) :
    ⟪iteratedGradientEvalBasis b' 0 v, iteratedGradientEvalBasis b' 0 w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) ι).symm]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (by simpa only [real_inner_comm w] using b'.sum_inner_mul_inner v w)
  change ⟪w, b' i⟫_ℝ * ⟪v, b' i⟫_ℝ = ⟪v, b' i⟫_ℝ * ⟪w, b' i⟫_ℝ; ring

private theorem inner_evalBasis_succ {ι : Type*} [Fintype ι] (b' : OrthonormalBasis ι ℝ E)
    (j : ℕ) (A B : TauCeti.IteratedGradient E (j + 1)) :
    ⟪iteratedGradientEvalBasis b' (j + 1) A, iteratedGradientEvalBasis b' (j + 1) B⟫_ℝ =
      ∑ i : ι, ⟪iteratedGradientEvalBasis b' j (A (b' i)),
        iteratedGradientEvalBasis b' j (B (b' i))⟫_ℝ := by
  simp_rw [PiLp.inner_apply]
  let f : (Fin (j + 2) → ι) → ℝ := fun α ↦
    ⟪(iteratedGradientEvalBasis b' (j + 1) A).ofLp α,
      (iteratedGradientEvalBasis b' (j + 1) B).ofLp α⟫_ℝ
  let g : ι × (Fin (j + 1) → ι) → ℝ := fun p ↦
    ⟪(iteratedGradientEvalBasis b' j (A (b' p.1))).ofLp p.2,
      (iteratedGradientEvalBasis b' j (B (b' p.1))).ofLp p.2⟫_ℝ
  refine ((Equiv.sum_comp (Fin.consEquiv fun _ : Fin (j + 2) ↦ ι) f).symm.trans ?_).trans
    (Fintype.sum_prod_type g)
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [f, g, Fin.consEquiv, Equiv.coe_fn_mk, iteratedGradientEvalBasis,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  rw [Fin.cons_zero, Fin.tail_cons]

private theorem inner_evalBasis_eq :
    ∀ (j : ℕ) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (b₁ : OrthonormalBasis ι₁ ℝ E)
      (b₂ : OrthonormalBasis ι₂ ℝ E) (A B : TauCeti.IteratedGradient E j),
      ⟪iteratedGradientEvalBasis b₁ j A, iteratedGradientEvalBasis b₁ j B⟫_ℝ =
        ⟪iteratedGradientEvalBasis b₂ j A, iteratedGradientEvalBasis b₂ j B⟫_ℝ
  | 0, _, _, _, _, b₁, b₂, v, w => by rw [inner_evalBasis_zero, inner_evalBasis_zero]
  | j + 1, ι₁, ι₂, _, _, b₁, b₂, A, B => by
      classical
      rw [inner_evalBasis_succ, inner_evalBasis_succ]
      have hexp (i : ι₁) :
          ⟪iteratedGradientEvalBasis b₁ j (A (b₁ i)),
            iteratedGradientEvalBasis b₁ j (B (b₁ i))⟫_ℝ =
            ∑ m : ι₂, ∑ n : ι₂, ⟪b₂ m, b₁ i⟫_ℝ * ⟪b₂ n, b₁ i⟫_ℝ *
              ⟪iteratedGradientEvalBasis b₂ j (A (b₂ m)),
                iteratedGradientEvalBasis b₂ j (B (b₂ n))⟫_ℝ := by
        rw [inner_evalBasis_eq j b₁ b₂]
        have hL (C : TauCeti.IteratedGradient E (j + 1)) :
            C (b₁ i) = ∑ m : ι₂, ⟪b₂ m, b₁ i⟫_ℝ • C (b₂ m) := by
          conv_lhs => rw [← b₂.sum_repr' (b₁ i)]
          rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ C.map_smul _ _
        rw [hL A, hL B, map_sum, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun m _ ↦ (inner_sum _ _ _).trans
          (Finset.sum_congr rfl fun n _ ↦ ?_)
        rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      have horth (n : ι₂) :
          (∑ i : ι₁, ⟪b₂ m, b₁ i⟫_ℝ * ⟪b₂ n, b₁ i⟫_ℝ *
            ⟪iteratedGradientEvalBasis b₂ j (A (b₂ m)),
              iteratedGradientEvalBasis b₂ j (B (b₂ n))⟫_ℝ) =
            (if m = n then 1 else 0) * ⟪iteratedGradientEvalBasis b₂ j (A (b₂ m)),
              iteratedGradientEvalBasis b₂ j (B (b₂ n))⟫_ℝ := by
        rw [← Finset.sum_mul, ← OrthonormalBasis.inner_eq_ite b₂ m n]; congr 1
        simpa only [real_inner_comm (b₁ _)] using b₁.sum_inner_mul_inner (b₂ m) (b₂ n)
      simp_rw [horth]; simp

variable [FiniteDimensional ℝ E]

private def ofHSFun : (j : ℕ) →
    EuclideanSpace ℝ (Fin (j + 1) → Fin (Module.finrank ℝ E)) → TauCeti.IteratedGradient E j
  | 0, c => ∑ i : Fin (Module.finrank ℝ E), c (fun _ ↦ i) • stdOrthonormalBasis ℝ E i
  | j + 1, c => ∑ i : Fin (Module.finrank ℝ E), (innerSL ℝ (stdOrthonormalBasis ℝ E i)).smulRight
      (ofHSFun j (WithLp.toLp 2 fun β ↦ c (Fin.cons i β)))

private theorem ofHSFun_left_inv : ∀ (j : ℕ) (A : TauCeti.IteratedGradient E j),
    ofHSFun (E := E) j (iteratedGradientEvalBasis (stdOrthonormalBasis ℝ E) j A) = A
  | 0, v => by
      simpa [ofHSFun, iteratedGradientEvalBasis, real_inner_comm] using
        (stdOrthonormalBasis ℝ E).sum_repr' v
  | j + 1, A => by
      let b := stdOrthonormalBasis ℝ E; ext x
      have hslice (i : Fin (Module.finrank ℝ E)) :
          (WithLp.toLp 2 fun β ↦ (iteratedGradientEvalBasis b (j + 1) A) (Fin.cons i β)) =
            iteratedGradientEvalBasis b j (A (b i)) := by ext β; rfl
      have hterm (i : Fin (Module.finrank ℝ E)) :
          ((innerSL ℝ (b i)).smulRight
            (ofHSFun j (WithLp.toLp 2 fun β ↦
              (iteratedGradientEvalBasis b (j + 1) A) (Fin.cons i β)))) x =
            ⟪b i, x⟫_ℝ • A (b i) := by
        rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hslice, ofHSFun_left_inv j]
      rw [ofHSFun, FunLike.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ hterm i]
      conv_rhs => rw [← b.sum_repr' x]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (A.map_smul _ _).symm

private theorem ofHSFun_right_inv :
    ∀ (j : ℕ) (c : EuclideanSpace ℝ (Fin (j + 1) → Fin (Module.finrank ℝ E))),
      iteratedGradientEvalBasis (stdOrthonormalBasis ℝ E) j (ofHSFun j c) = c
  | 0, c => by
      ext α
      have hα : (fun _ : Fin 1 ↦ α 0) = α :=
        funext fun m ↦ congrArg α (Subsingleton.elim 0 m)
      change ⟪∑ i : Fin (Module.finrank ℝ E), c (fun _ ↦ i) • stdOrthonormalBasis ℝ E i,
        stdOrthonormalBasis ℝ E (α 0)⟫_ℝ = c α
      rw [sum_inner]; simp [real_inner_smul_left, OrthonormalBasis.inner_eq_ite, hα]
  | j + 1, c => by
      let b := stdOrthonormalBasis ℝ E; ext α
      have happ (i₀ : Fin (Module.finrank ℝ E)) :
          (ofHSFun (j + 1) c) (b i₀) = ofHSFun j (WithLp.toLp 2 fun β ↦ c (Fin.cons i₀ β)) := by
        rw [ofHSFun, FunLike.coe_sum, Finset.sum_apply]
        have hterm (i : Fin (Module.finrank ℝ E)) :
            ((innerSL ℝ (b i)).smulRight
              (ofHSFun j (WithLp.toLp 2 fun β ↦ c (Fin.cons i β)))) (b i₀) =
              if i = i₀ then ofHSFun j (WithLp.toLp 2 fun β ↦ c (Fin.cons i β)) else 0 := by
          rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, b.inner_eq_ite]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq' Finset.univ i₀,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i₀) h]
      change (iteratedGradientEvalBasis b j ((ofHSFun (j + 1) c) (b (α 0)))) (Fin.tail α) = c α
      rw [happ, ofHSFun_right_inv j]; exact congrArg c (Fin.cons_self_tail α)

/-- Hilbert–Schmidt Euclidean representation of `TauCeti.IteratedGradient E j` in
`stdOrthonormalBasis ℝ E`. -/
def iteratedGradientToHS (j : ℕ) : TauCeti.IteratedGradient E j ≃L[ℝ]
    EuclideanSpace ℝ (Fin (j + 1) → Fin (Module.finrank ℝ E)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := iteratedGradientEvalBasis (stdOrthonormalBasis ℝ E) j
      invFun := ofHSFun j, left_inv := ofHSFun_left_inv j, right_inv := ofHSFun_right_inv j }

/-- Inverse equivalence reconstructing `TauCeti.IteratedGradient E j` from Euclidean
coordinates. -/
def hsToIteratedGradient (j : ℕ) :
    EuclideanSpace ℝ (Fin (j + 1) → Fin (Module.finrank ℝ E)) ≃L[ℝ]
      TauCeti.IteratedGradient E j :=
  (iteratedGradientToHS (E := E) j).symm

theorem hsToIteratedGradient_def (j : ℕ) :
    hsToIteratedGradient (E := E) j = (iteratedGradientToHS (E := E) j).symm := by rfl

@[simp, grind =] theorem iteratedGradientToHS_zero_apply (v : TauCeti.IteratedGradient E 0)
    (α : Fin 1 → Fin (Module.finrank ℝ E)) :
    iteratedGradientToHS 0 v α = ⟪v, stdOrthonormalBasis ℝ E (α 0)⟫_ℝ := by rfl

@[simp, grind =] theorem iteratedGradientToHS_succ_apply (j : ℕ)
    (A : TauCeti.IteratedGradient E (j + 1)) (α : Fin (j + 2) → Fin (Module.finrank ℝ E)) :
    iteratedGradientToHS (j + 1) A α =
      iteratedGradientToHS j (A (stdOrthonormalBasis ℝ E (α 0))) (Fin.tail α) := by rfl

@[simp, grind =] theorem hsToIteratedGradient_apply_iteratedGradientToHS (j : ℕ)
    (A : TauCeti.IteratedGradient E j) : hsToIteratedGradient j (iteratedGradientToHS j A) = A :=
  (iteratedGradientToHS j).symm_apply_apply A

@[simp, grind =] theorem iteratedGradientToHS_apply_hsToIteratedGradient (j : ℕ)
    (c : EuclideanSpace ℝ (Fin (j + 1) → Fin (Module.finrank ℝ E))) :
    iteratedGradientToHS j (hsToIteratedGradient j c) = c :=
  (iteratedGradientToHS j).apply_symm_apply c

/-- The Hilbert–Schmidt real inner product on `TauCeti.IteratedGradient E j`. -/
def iteratedGradientHSInner (j : ℕ) (A B : TauCeti.IteratedGradient E j) : ℝ :=
  ⟪iteratedGradientToHS j A, iteratedGradientToHS j B⟫_ℝ

/-- The squared Hilbert–Schmidt norm on `TauCeti.IteratedGradient E j`. -/
def iteratedGradientHSNormSq (j : ℕ) (A : TauCeti.IteratedGradient E j) : ℝ :=
  ‖iteratedGradientToHS j A‖ ^ 2

theorem iteratedGradientHSInner_def (j : ℕ) (A B : TauCeti.IteratedGradient E j) :
    iteratedGradientHSInner j A B =
      ⟪iteratedGradientToHS j A, iteratedGradientToHS j B⟫_ℝ := by rfl

theorem iteratedGradientHSNormSq_def (j : ℕ) (A : TauCeti.IteratedGradient E j) :
    iteratedGradientHSNormSq j A = ‖iteratedGradientToHS j A‖ ^ 2 := by rfl

theorem iteratedGradientHSInner_self (j : ℕ) (A : TauCeti.IteratedGradient E j) :
    iteratedGradientHSInner j A A = iteratedGradientHSNormSq j A :=
  real_inner_self_eq_norm_sq (iteratedGradientToHS j A)

/-- **Basis-invariance of the Hilbert–Schmidt inner product on `TauCeti.IteratedGradient`.** -/
theorem iteratedGradientHSInner_eq_sum_basis {ι : Type*} [Fintype ι]
    (b' : OrthonormalBasis ι ℝ E) (j : ℕ) (A B : TauCeti.IteratedGradient E j) :
    iteratedGradientHSInner j A B =
      ∑ α : Fin (j + 1) → ι,
        iteratedGradientEvalBasis b' j A α * iteratedGradientEvalBasis b' j B α := by
  change ⟪iteratedGradientEvalBasis (stdOrthonormalBasis ℝ E) j A,
    iteratedGradientEvalBasis (stdOrthonormalBasis ℝ E) j B⟫_ℝ = _
  rw [inner_evalBasis_eq j (stdOrthonormalBasis ℝ E) b', PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change iteratedGradientEvalBasis b' j B α * iteratedGradientEvalBasis b' j A α = _; ring

/-- **Basis-invariance of the squared Hilbert–Schmidt norm on `TauCeti.IteratedGradient`.** -/
theorem iteratedGradientHSNormSq_eq_sum_basis {ι : Type*} [Fintype ι]
    (b' : OrthonormalBasis ι ℝ E) (j : ℕ) (A : TauCeti.IteratedGradient E j) :
    iteratedGradientHSNormSq j A =
      ∑ α : Fin (j + 1) → ι, (iteratedGradientEvalBasis b' j A α) ^ 2 := by
  rw [← iteratedGradientHSInner_self, iteratedGradientHSInner_eq_sum_basis b' j A A]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- At `j = 0`, the Hilbert–Schmidt inner product coincides with the inner product on `E`. -/
@[simp, grind =] theorem iteratedGradientHSInner_zero (v w : TauCeti.IteratedGradient E 0) :
    iteratedGradientHSInner (E := E) 0 v w = ⟪v, w⟫_ℝ :=
  inner_evalBasis_zero (stdOrthonormalBasis ℝ E) v w

/-- Recursive step of `iteratedGradientHSInner` along any orthonormal basis `b'` of `E`. -/
theorem iteratedGradientHSInner_succ_eq_sum {ι : Type*} [Fintype ι]
    (b' : OrthonormalBasis ι ℝ E) (j : ℕ) (A B : TauCeti.IteratedGradient E (j + 1)) :
    iteratedGradientHSInner (j + 1) A B =
      ∑ i : ι, iteratedGradientHSInner j (A (b' i)) (B (b' i)) := by
  change ⟪iteratedGradientEvalBasis (stdOrthonormalBasis ℝ E) (j + 1) A,
    iteratedGradientEvalBasis (stdOrthonormalBasis ℝ E) (j + 1) B⟫_ℝ = _
  rw [inner_evalBasis_eq (j + 1) (stdOrthonormalBasis ℝ E) b', inner_evalBasis_succ]
  exact Finset.sum_congr rfl fun i _ ↦
    (inner_evalBasis_eq j (stdOrthonormalBasis ℝ E) b' _ _).symm

/-- Recursive step of the squared Hilbert–Schmidt norm along any orthonormal basis `b'` of `E`. -/
theorem norm_iteratedGradientToHS_succ_sq_eq_sum {ι : Type*} [Fintype ι]
    (b' : OrthonormalBasis ι ℝ E) (j : ℕ) (A : TauCeti.IteratedGradient E (j + 1)) :
    ‖iteratedGradientToHS (j + 1) A‖ ^ 2 = ∑ i : ι, ‖iteratedGradientToHS j (A (b' i))‖ ^ 2 :=
  ((iteratedGradientHSNormSq_def (j + 1) A).symm.trans
    (iteratedGradientHSInner_self (j + 1) A).symm).trans
    ((iteratedGradientHSInner_succ_eq_sum b' j A A).trans
      (Finset.sum_congr rfl fun _ _ ↦
        (iteratedGradientHSInner_self j _).trans (iteratedGradientHSNormSq_def j _)))

/-- At `j = 0`, `iteratedGradientToHS 0` is an isometry. -/
@[grind =] theorem norm_iteratedGradientToHS_zero (v : TauCeti.IteratedGradient E 0) :
    ‖iteratedGradientToHS (E := E) 0 v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← iteratedGradientHSInner_def, iteratedGradientHSInner_zero,
    real_inner_self_eq_norm_sq]

/-- The operator norm on `TauCeti.IteratedGradient E j` is bounded by its Hilbert–Schmidt norm. -/
theorem norm_le_norm_iteratedGradientToHS :
    ∀ (j : ℕ) (A : TauCeti.IteratedGradient E j), ‖A‖ ≤ ‖iteratedGradientToHS j A‖
  | 0, v => (norm_iteratedGradientToHS_zero v).ge
  | j + 1, A => by
      let b := stdOrthonormalBasis ℝ E
      refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ ?_
      have hx : A x = ∑ i : Fin (Module.finrank ℝ E), ⟪b i, x⟫_ℝ • A (b i) := by
        conv_lhs => rw [← b.sum_repr' x]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ A.map_smul _ _
      have htri : ‖A x‖ ≤
          ∑ i : Fin (Module.finrank ℝ E), |⟪b i, x⟫_ℝ| * ‖iteratedGradientToHS j (A (b i))‖ := by
        rw [hx]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_norm_iteratedGradientToHS j _) (abs_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ |⟪b i, x⟫_ℝ|) (fun i ↦ ‖iteratedGradientToHS j (A (b i))‖)
      have hbx : ∑ i : Fin (Module.finrank ℝ E), |⟪b i, x⟫_ℝ| ^ 2 = ‖x‖ ^ 2 :=
        (Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq, real_inner_comm x (b i)]).trans
          ((b.sum_inner_mul_inner x x).trans (real_inner_self_eq_norm_sq x))
      rw [hbx, ← norm_iteratedGradientToHS_succ_sq_eq_sum b j A] at hcs
      exact htri.trans <| (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity)).1 (by linarith)

/-- The squared Hilbert–Schmidt norm is bounded by `(dim E)^j * ‖A‖^2`. -/
theorem norm_iteratedGradientToHS_sq_le :
    ∀ (j : ℕ) (A : TauCeti.IteratedGradient E j),
      ‖iteratedGradientToHS j A‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) ^ j * ‖A‖ ^ 2
  | 0, v => by rw [pow_zero, one_mul, norm_iteratedGradientToHS_zero]
  | j + 1, A => by
      let b := stdOrthonormalBasis ℝ E
      rw [norm_iteratedGradientToHS_succ_sq_eq_sum b j A]
      have hi (i : Fin (Module.finrank ℝ E)) :
          ‖iteratedGradientToHS j (A (b i))‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) ^ j * ‖A‖ ^ 2 :=
        (norm_iteratedGradientToHS_sq_le j (A (b i))).trans <|
          mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
              (by simpa [b.norm_eq_one i] using A.le_opNorm (b i)))
            (by positivity)
      refine (Finset.sum_le_sum fun i _ ↦ hi i).trans ?_
      exact le_of_eq (by simp [pow_succ]; ring)

private def contractIG (v : E) :
    (j : ℕ) → TauCeti.IteratedGradient E (j + 1) →L[ℝ] TauCeti.IteratedGradient E j
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun A : E →L[ℝ] E ↦ ContinuousLinearMap.adjoint A v
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractIG v j)

private theorem norm_iteratedGradientToHS_contractIG_le (v : E) :
    ∀ (j : ℕ) (A : TauCeti.IteratedGradient E (j + 1)),
      ‖iteratedGradientToHS j (contractIG v j A)‖ ≤ ‖v‖ * ‖iteratedGradientToHS (j + 1) A‖
  | 0, A => by
      let b := stdOrthonormalBasis ℝ E
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [norm_iteratedGradientToHS_zero, mul_pow, norm_iteratedGradientToHS_succ_sq_eq_sum b 0 A]
      have hnorm :
          ‖contractIG v 0 A‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), ⟪v, A (b i)⟫_ℝ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (contractIG v 0 A)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : ⟪contractIG v 0 A, b i⟫_ℝ = ⟪v, A (b i)⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left A (b i) v
        have h1' : ⟪b i, contractIG v 0 A⟫_ℝ = ⟪v, A (b i)⟫_ℝ := (real_inner_comm _ _).trans h1
        rw [h1, h1', sq]
      rw [hnorm, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_iteratedGradientToHS_zero]
      nlinarith [abs_real_inner_le_norm v (A (b i)), sq_abs ⟪v, A (b i)⟫_ℝ,
        abs_nonneg ⟪v, A (b i)⟫_ℝ]
  | j + 1, A => by
      let b := stdOrthonormalBasis ℝ E
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [norm_iteratedGradientToHS_succ_sq_eq_sum b j (contractIG v (j + 1) A), mul_pow,
        norm_iteratedGradientToHS_succ_sq_eq_sum b (j + 1) A, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
        (norm_iteratedGradientToHS_contractIG_le v j (A (b i)))

end IteratedGradientHS

section SobolevJetHilbert

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Recursive `WithLp 2` Hilbert jet tower underlying `WkpHilbert Ω k`. -/
@[reducible, expose]
def SobolevJetHilbert (Ω : Opens E) : ℕ → Type u
  | 0 => Lp ℝ 2 ((volume : Measure E).restrict Ω)
  | k + 1 => WithLp 2 (SobolevJetHilbert Ω k ×
      Lp (EuclideanSpace ℝ (Fin (k + 1) → Fin (Module.finrank ℝ E))) 2
        ((volume : Measure E).restrict Ω))

/-- Normed additive commutative group instance on `SobolevJetHilbert Ω k`. -/
@[instance_reducible, expose]
def instNormedAddCommGroupSobolevJetHilbert (Ω : Opens E) :
    (k : ℕ) → NormedAddCommGroup (SobolevJetHilbert Ω k)
  | 0 => inferInstance
  | k + 1 => let _ := instNormedAddCommGroupSobolevJetHilbert Ω k; inferInstance
attribute [instance] instNormedAddCommGroupSobolevJetHilbert

/-- Real inner product space instance on `SobolevJetHilbert Ω k`. -/
@[instance_reducible, expose]
def instInnerProductSpaceSobolevJetHilbert (Ω : Opens E) :
    (k : ℕ) → InnerProductSpace ℝ (SobolevJetHilbert Ω k)
  | 0 => inferInstance
  | k + 1 =>
      let _ := instNormedAddCommGroupSobolevJetHilbert Ω k
      let _ := instInnerProductSpaceSobolevJetHilbert Ω k; inferInstance
attribute [instance] instInnerProductSpaceSobolevJetHilbert

/-- Completeness of the Hilbert jet tower `SobolevJetHilbert Ω k`. -/
theorem instCompleteSpaceSobolevJetHilbert (Ω : Opens E) :
    (k : ℕ) → CompleteSpace (SobolevJetHilbert Ω k)
  | 0 => inferInstance
  | k + 1 =>
      let _ := instNormedAddCommGroupSobolevJetHilbert Ω k
      let _ := instCompleteSpaceSobolevJetHilbert Ω k; inferInstance
attribute [instance] instCompleteSpaceSobolevJetHilbert

/-- Bounded real-linear embedding of `TauCeti.Wkp (volume : Measure E) Ω 2 k` into
`SobolevJetHilbert Ω k`. -/
def wkpToSobolevJetCLM (Ω : Opens E) :
    (k : ℕ) → TauCeti.Wkp (volume : Measure E) Ω 2 k →L[ℝ] SobolevJetHilbert Ω k
  | 0 => ContinuousLinearMap.id ℝ (Lp ℝ 2 ((volume : Measure E).restrict Ω))
  | k + 1 =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (SobolevJetHilbert Ω k)
        (Lp (EuclideanSpace ℝ (Fin (k + 1) → Fin (Module.finrank ℝ E))) 2
          ((volume : Measure E).restrict Ω))).symm.toContinuousLinearMap.comp
        (((wkpToSobolevJetCLM Ω k).comp (TauCeti.Wkp.lowerOrderL k)).prod
          (((iteratedGradientToHS (E := E) k).toContinuousLinearMap.compLpL 2
            ((volume : Measure E).restrict Ω)).comp (TauCeti.Wkp.iteratedGradientL k)))

@[grind =] theorem wkpToSobolevJetCLM_zero_apply (Ω : Opens E)
    (w : TauCeti.Wkp (volume : Measure E) Ω 2 0) : wkpToSobolevJetCLM Ω 0 w = w := by rfl

theorem wkpToSobolevJetCLM_succ_apply (Ω : Opens E) (k : ℕ)
    (w : TauCeti.Wkp (volume : Measure E) Ω 2 (k + 1)) :
    wkpToSobolevJetCLM Ω (k + 1) w =
      WithLp.toLp 2 (wkpToSobolevJetCLM Ω k (TauCeti.Wkp.lowerOrder k w),
        (iteratedGradientToHS (E := E) k).toContinuousLinearMap.compLpL 2
          ((volume : Measure E).restrict Ω) (TauCeti.Wkp.iteratedGradient k w)) := by
  rw [wkpToSobolevJetCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.iteratedGradientL_apply]; rfl

/-- `wkpToSobolevJetCLM Ω k` is injective for every order `k`. -/
theorem wkpToSobolevJetCLM_injective (Ω : Opens E) :
    ∀ k : ℕ, Function.Injective (wkpToSobolevJetCLM Ω k)
  | 0, _, _, h => by rwa [wkpToSobolevJetCLM_zero_apply, wkpToSobolevJetCLM_zero_apply] at h
  | k + 1, _, _, h => by
      rw [wkpToSobolevJetCLM_succ_apply, wkpToSobolevJetCLM_succ_apply] at h
      exact TauCeti.Wkp.ext_lowerOrder k <|
        wkpToSobolevJetCLM_injective Ω k (congrArg (fun p ↦ (WithLp.ofLp p).1) h)

/-- **Lower norm bound of `wkpToSobolevJetCLM`.** -/
theorem norm_le_norm_wkpToSobolevJetCLM (Ω : Opens E) :
    ∀ (k : ℕ) (w : TauCeti.Wkp (volume : Measure E) Ω 2 k), ‖w‖ ≤ ‖wkpToSobolevJetCLM Ω k w‖
  | 0, w => by change ‖w‖ ≤ ‖(wkpToSobolevJetCLM Ω 0) w‖; rw [wkpToSobolevJetCLM_zero_apply]
  | k + 1, w => by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k w,
        wkpToSobolevJetCLM_succ_apply, WithLp.prod_norm_sq_eq_of_L2]
      have h2 : ‖TauCeti.Wkp.iteratedGradient k w‖ ≤
          ‖(iteratedGradientToHS (E := E) k).toContinuousLinearMap.compLpL 2
            ((volume : Measure E).restrict Ω) (TauCeti.Wkp.iteratedGradient k w)‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [((iteratedGradientToHS (E := E) k).toContinuousLinearMap).coeFn_compLpL
          (TauCeti.Wkp.iteratedGradient k w)] with x hx
        rw [hx]; exact norm_le_norm_iteratedGradientToHS k _
      exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
        (norm_le_norm_wkpToSobolevJetCLM Ω k _))
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h2)

/-- **Upper norm bound of `wkpToSobolevJetCLM`.** -/
theorem norm_wkpToSobolevJetCLM_le (Ω : Opens E) :
    ∀ (k : ℕ) (w : TauCeti.Wkp (volume : Measure E) Ω 2 k),
      ‖wkpToSobolevJetCLM Ω k w‖ ≤ (max (1 : ℝ) (Module.finrank ℝ E)) ^ k * ‖w‖
  | 0, w => by
      rw [pow_zero, one_mul]; exact (congrArg norm (wkpToSobolevJetCLM_zero_apply Ω w)).le
  | k + 1, w => by
      set M : ℝ := max 1 (Module.finrank ℝ E)
      have hM1 : 1 ≤ M := le_max_left 1 _
      have hMdim : (Module.finrank ℝ E : ℝ) ≤ M := le_max_right 1 _
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [wkpToSobolevJetCLM_succ_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow,
        TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k w, mul_add]
      have h1 : ‖wkpToSobolevJetCLM Ω k (TauCeti.Wkp.lowerOrder k w)‖ ^ 2 ≤
          (M ^ (k + 1)) ^ 2 * ‖TauCeti.Wkp.lowerOrder k w‖ ^ 2 := by
        have hih := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
          (norm_wkpToSobolevJetCLM_le Ω k (TauCeti.Wkp.lowerOrder k w))
        rw [mul_pow] at hih
        exact hih.trans <| mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hM1 (Nat.le_succ k)) 2)
          (sq_nonneg _)
      have h2 : ‖(iteratedGradientToHS (E := E) k).toContinuousLinearMap.compLpL 2
            ((volume : Measure E).restrict Ω) (TauCeti.Wkp.iteratedGradient k w)‖ ≤
          M ^ (k + 1) * ‖TauCeti.Wkp.iteratedGradient k w‖ := by
        refine lp_norm_le_mul_of_ae (by positivity) ?_
        filter_upwards [((iteratedGradientToHS (E := E) k).toContinuousLinearMap).coeFn_compLpL
          (TauCeti.Wkp.iteratedGradient k w)] with x hx
        rw [hx]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
          ((norm_iteratedGradientToHS_sq_le k _).trans ?_)
        rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) hMdim k).trans
          (pow_le_pow_right₀ hM1 (Nat.le_succ k))).trans
          (by rw [sq]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM1))
      exact add_le_add h1
        (by rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h2)

end SobolevJetHilbert

section WkpHilbert

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Hilbert Sobolev space `H^k(Ω)` wrapping `TauCeti.Wkp (volume : Measure E) Ω 2 k` with its
Hilbert–Schmidt weak-jet inner product. -/
@[ext]
structure WkpHilbert (Ω : Opens E) (k : ℕ) : Type u where
  /-- The underlying weak Sobolev function in `TauCeti.Wkp (volume : Measure E) Ω 2 k`. -/
  toWkp : TauCeti.Wkp (volume : Measure E) Ω 2 k

namespace WkpHilbert

section AlgebraicAndHilbert

variable {Ω : Opens E} {k : ℕ}

/-- Zero element of `WkpHilbert Ω k`. -/
instance : Zero (WkpHilbert Ω k) := ⟨⟨0⟩⟩

/-- Addition on `WkpHilbert Ω k`. -/
instance : Add (WkpHilbert Ω k) := ⟨fun u v ↦ ⟨u.toWkp + v.toWkp⟩⟩

/-- Negation on `WkpHilbert Ω k`. -/
instance : Neg (WkpHilbert Ω k) := ⟨fun u ↦ ⟨-u.toWkp⟩⟩

/-- Subtraction on `WkpHilbert Ω k`. -/
instance : Sub (WkpHilbert Ω k) := ⟨fun u v ↦ ⟨u.toWkp - v.toWkp⟩⟩

/-- Natural scalar multiplication on `WkpHilbert Ω k`. -/
instance : SMul ℕ (WkpHilbert Ω k) := ⟨fun n u ↦ ⟨n • u.toWkp⟩⟩

/-- Integer scalar multiplication on `WkpHilbert Ω k`. -/
instance : SMul ℤ (WkpHilbert Ω k) := ⟨fun n u ↦ ⟨n • u.toWkp⟩⟩

/-- Real scalar multiplication on `WkpHilbert Ω k`. -/
instance : SMul ℝ (WkpHilbert Ω k) := ⟨fun r u ↦ ⟨r • u.toWkp⟩⟩

@[simp, grind =] theorem toWkp_zero : (0 : WkpHilbert Ω k).toWkp = 0 := by rfl

@[simp, grind =] theorem toWkp_add (u v : WkpHilbert Ω k) :
    (u + v).toWkp = u.toWkp + v.toWkp := by rfl

@[simp, grind =] theorem toWkp_neg (u : WkpHilbert Ω k) : (-u).toWkp = -u.toWkp := by rfl

@[simp, grind =] theorem toWkp_sub (u v : WkpHilbert Ω k) :
    (u - v).toWkp = u.toWkp - v.toWkp := by rfl

@[simp, grind =] theorem toWkp_smul (r : ℝ) (u : WkpHilbert Ω k) :
    (r • u).toWkp = r • u.toWkp := by rfl

/-- Additive commutative group structure on `WkpHilbert Ω k`. -/
instance : AddCommGroup (WkpHilbert Ω k) :=
  Function.Injective.addCommGroup toWkp (fun _ _ h ↦ WkpHilbert.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `WkpHilbert Ω k`. -/
instance : Module ℝ (WkpHilbert Ω k) :=
  Function.Injective.module ℝ
    ({ toFun := toWkp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      WkpHilbert Ω k →+ TauCeti.Wkp (volume : Measure E) Ω 2 k)
    (fun _ _ h ↦ WkpHilbert.ext h) (fun _ _ ↦ rfl)

/-- Normed additive commutative group structure on `WkpHilbert Ω k`. -/
instance : NormedAddCommGroup (WkpHilbert Ω k) :=
  NormedAddCommGroup.induced (WkpHilbert Ω k) (SobolevJetHilbert Ω k)
    ({ toFun := fun u ↦ wkpToSobolevJetCLM Ω k u.toWkp
       map_zero' := by rw [toWkp_zero, map_zero]
       map_add' := fun u v ↦ by rw [toWkp_add, map_add] } :
      WkpHilbert Ω k →+ SobolevJetHilbert Ω k)
    (fun _ _ h ↦ WkpHilbert.ext (wkpToSobolevJetCLM_injective Ω k h))

theorem norm_eq_sobolevJet (u : WkpHilbert Ω k) :
    ‖u‖ = ‖wkpToSobolevJetCLM Ω k u.toWkp‖ := by rfl

/-- Hilbert–Schmidt weak-jet real inner product on `WkpHilbert Ω k`. -/
instance : Inner ℝ (WkpHilbert Ω k) where
  inner u v := ⟪wkpToSobolevJetCLM Ω k u.toWkp, wkpToSobolevJetCLM Ω k v.toWkp⟫_ℝ

theorem inner_def (u v : WkpHilbert Ω k) :
    ⟪u, v⟫_ℝ = ⟪wkpToSobolevJetCLM Ω k u.toWkp, wkpToSobolevJetCLM Ω k v.toWkp⟫_ℝ := by rfl

/-- Real inner product space structure on `WkpHilbert Ω k`. -/
instance : InnerProductSpace ℝ (WkpHilbert Ω k) where
  norm_smul_le r u := by
    rw [norm_eq_sobolevJet, norm_eq_sobolevJet, toWkp_smul, map_smul]; exact norm_smul_le r _
  norm_sq_eq_re_inner u := by
    rw [norm_eq_sobolevJet, RCLike.re_to_real, inner_def, real_inner_self_eq_norm_sq]
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, inner_def, real_inner_comm]
  add_left u v w := by rw [inner_def, inner_def, inner_def, toWkp_add, map_add, inner_add_left]
  smul_left u v r := by
    rw [inner_def, inner_def, toWkp_smul, map_smul, real_inner_smul_left, starRingEnd_apply,
      star_trivial]

/-- `‖u.toWkp‖ ≤ ‖u‖` for every `u ∈ WkpHilbert Ω k`. -/
theorem norm_toWkp_le (u : WkpHilbert Ω k) : ‖u.toWkp‖ ≤ ‖u‖ :=
  norm_le_norm_wkpToSobolevJetCLM Ω k u.toWkp

/-- `‖u‖ ≤ (max 1 (dim E))^k * ‖u.toWkp‖` for every `u ∈ WkpHilbert Ω k`. -/
theorem norm_le_mul_norm_toWkp (u : WkpHilbert Ω k) :
    ‖u‖ ≤ (max (1 : ℝ) (Module.finrank ℝ E)) ^ k * ‖u.toWkp‖ :=
  norm_wkpToSobolevJetCLM_le Ω k u.toWkp

end AlgebraicAndHilbert

/-- Continuous linear equivalence between `WkpHilbert Ω k` and
`TauCeti.Wkp (volume : Measure E) Ω 2 k`. -/
def toWkpCLE (Ω : Opens E) (k : ℕ) :
    WkpHilbert Ω k ≃L[ℝ] TauCeti.Wkp (volume : Measure E) Ω 2 k where
  toFun := toWkp
  invFun w := ⟨w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r u := by rw [RingHom.id_apply, toWkp_smul]
  continuous_toFun := (LinearMap.mkContinuous
    ({ toFun := toWkp, map_add' := fun _ _ ↦ rfl
       map_smul' := fun r u ↦ by rw [RingHom.id_apply, toWkp_smul] } :
      WkpHilbert Ω k →ₗ[ℝ] TauCeti.Wkp (volume : Measure E) Ω 2 k)
    1 fun u ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_toWkp_le u
    ).continuous
  continuous_invFun := (LinearMap.mkContinuous
    ({ toFun := fun w ↦ (⟨w⟩ : WkpHilbert Ω k), map_add' := fun _ _ ↦ rfl
       map_smul' := fun r _ ↦ by rw [RingHom.id_apply]; rfl } :
      TauCeti.Wkp (volume : Measure E) Ω 2 k →ₗ[ℝ] WkpHilbert Ω k)
    ((max (1 : ℝ) (Module.finrank ℝ E)) ^ k) (norm_wkpToSobolevJetCLM_le Ω k)).continuous

/-- Continuous linear map wrapping `TauCeti.Wkp (volume : Measure E) Ω 2 k` into
`WkpHilbert Ω k`. -/
def ofWkpCLM (Ω : Opens E) (k : ℕ) :
    TauCeti.Wkp (volume : Measure E) Ω 2 k →L[ℝ] WkpHilbert Ω k :=
  (toWkpCLE Ω k).symm.toContinuousLinearMap

theorem ofWkpCLM_def (Ω : Opens E) (k : ℕ) :
    ofWkpCLM Ω k = (toWkpCLE Ω k).symm.toContinuousLinearMap := by rfl

@[simp, grind =] theorem toWkpCLE_apply {Ω : Opens E} {k : ℕ} (u : WkpHilbert Ω k) :
    toWkpCLE Ω k u = u.toWkp := by rfl

@[simp, grind =] theorem toWkpCLE_symm_apply {Ω : Opens E} {k : ℕ}
    (w : TauCeti.Wkp (volume : Measure E) Ω 2 k) : (toWkpCLE Ω k).symm w = ⟨w⟩ := by rfl

@[simp, grind =] theorem ofWkpCLM_apply {Ω : Opens E} {k : ℕ}
    (w : TauCeti.Wkp (volume : Measure E) Ω 2 k) : ofWkpCLM Ω k w = ⟨w⟩ := by rfl

/-- Completeness of `WkpHilbert Ω k`, transported along `toWkpCLE`. -/
instance instCompleteSpace {Ω : Opens E} {k : ℕ} : CompleteSpace (WkpHilbert Ω k) :=
  (⟨(toWkpCLE Ω k).toEquiv, (toWkpCLE Ω k).toContinuousLinearMap.lipschitzWith.uniformContinuous,
    (toWkpCLE Ω k).symm.toContinuousLinearMap.lipschitzWith.uniformContinuous⟩ :
    WkpHilbert Ω k ≃ᵤ TauCeti.Wkp (volume : Measure E) Ω 2 k).completeSpace_iff.2
    (TauCeti.Wkp.instCompleteSpace k)

/-- Continuous real-linear projection from `WkpHilbert Ω k` to its `L²(Ω)` value class. -/
def valueCLM (Ω : Opens E) (k : ℕ) :
    WkpHilbert Ω k →L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict Ω) :=
  (TauCeti.Wkp.valueL k).comp (toWkpCLE Ω k).toContinuousLinearMap

theorem valueCLM_def (Ω : Opens E) (k : ℕ) :
    valueCLM Ω k = (TauCeti.Wkp.valueL k).comp (toWkpCLE Ω k).toContinuousLinearMap := by rfl

@[simp, grind =] theorem valueCLM_apply {Ω : Opens E} {k : ℕ} (u : WkpHilbert Ω k) :
    valueCLM Ω k u = TauCeti.Wkp.value k u.toWkp := by
  rw [valueCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    toWkpCLE_apply, TauCeti.Wkp.valueL_apply]

/-- The `L²(Ω)` value norm is bounded by the `H^k(Ω)` norm. -/
theorem norm_valueCLM_le {Ω : Opens E} {k : ℕ} (u : WkpHilbert Ω k) :
    ‖valueCLM Ω k u‖ ≤ ‖u‖ := by
  rw [valueCLM_apply]; exact (TauCeti.Wkp.norm_value_le k u.toWkp).trans (norm_toWkp_le u)

/-- Two elements of `WkpHilbert Ω k` with equal `L²(Ω)` value classes coincide. -/
theorem valueCLM_injective (Ω : Opens E) (k : ℕ) : Function.Injective (valueCLM Ω k) :=
  fun _ _ h ↦ by
    rw [valueCLM_apply, valueCLM_apply] at h; exact WkpHilbert.ext (TauCeti.Wkp.ext k h)

/-- Continuous real-linear projection `H^{k+1}(Ω) →L[ℝ] H^k(Ω)`. -/
def lowerOrderCLM (Ω : Opens E) (k : ℕ) : WkpHilbert Ω (k + 1) →L[ℝ] WkpHilbert Ω k :=
  (ofWkpCLM Ω k).comp
    ((TauCeti.Wkp.lowerOrderL k).comp (toWkpCLE Ω (k + 1)).toContinuousLinearMap)

theorem lowerOrderCLM_def (Ω : Opens E) (k : ℕ) : lowerOrderCLM Ω k = (ofWkpCLM Ω k).comp
    ((TauCeti.Wkp.lowerOrderL k).comp (toWkpCLE Ω (k + 1)).toContinuousLinearMap) := by rfl

@[simp, grind =] theorem toWkp_lowerOrderCLM {Ω : Opens E} {k : ℕ}
    (u : WkpHilbert Ω (k + 1)) :
    (lowerOrderCLM Ω k u).toWkp = TauCeti.Wkp.lowerOrder k u.toWkp := by
  rw [lowerOrderCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ofWkpCLM_apply, ContinuousLinearEquiv.coe_coe, toWkpCLE_apply, TauCeti.Wkp.lowerOrderL_apply]

@[grind =] theorem valueCLM_lowerOrderCLM {Ω : Opens E} {k : ℕ}
    (u : WkpHilbert Ω (k + 1)) :
    valueCLM Ω k (lowerOrderCLM Ω k u) = valueCLM Ω (k + 1) u := by
  rw [valueCLM_apply, valueCLM_apply, toWkp_lowerOrderCLM, TauCeti.Wkp.value_succ]

/-- Continuous real-linear projection to the `L²` Hilbert–Schmidt highest weak derivative. -/
def hsIteratedGradientCLM (Ω : Opens E) (k : ℕ) :
    WkpHilbert Ω (k + 1) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin (k + 1) → Fin (Module.finrank ℝ E))) 2
        ((volume : Measure E).restrict Ω) :=
  (((iteratedGradientToHS (E := E) k).toContinuousLinearMap.compLpL 2
    ((volume : Measure E).restrict Ω)).comp (TauCeti.Wkp.iteratedGradientL k)).comp
    (toWkpCLE Ω (k + 1)).toContinuousLinearMap

theorem hsIteratedGradientCLM_def (Ω : Opens E) (k : ℕ) : hsIteratedGradientCLM Ω k =
    (((iteratedGradientToHS (E := E) k).toContinuousLinearMap.compLpL 2
      ((volume : Measure E).restrict Ω)).comp (TauCeti.Wkp.iteratedGradientL k)).comp
      (toWkpCLE Ω (k + 1)).toContinuousLinearMap := by rfl

@[simp, grind =] theorem hsIteratedGradientCLM_apply {Ω : Opens E} {k : ℕ}
    (u : WkpHilbert Ω (k + 1)) : hsIteratedGradientCLM Ω k u =
      (iteratedGradientToHS (E := E) k).toContinuousLinearMap.compLpL 2
        ((volume : Measure E).restrict Ω) (TauCeti.Wkp.iteratedGradient k u.toWkp) := by
  rw [hsIteratedGradientCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, toWkpCLE_apply, TauCeti.Wkp.iteratedGradientL_apply]

/-- At order `0`, `WkpHilbert Ω 0` has the exact `L²(Ω)` norm of its value component. -/
@[simp, grind =] theorem norm_zero_eq {Ω : Opens E} (u : WkpHilbert Ω 0) :
    ‖u‖ = ‖valueCLM Ω 0 u‖ := by
  rw [norm_eq_sobolevJet, wkpToSobolevJetCLM_zero_apply, valueCLM_apply, TauCeti.Wkp.value_zero]

/-- At order `0`, the inner product on `WkpHilbert Ω 0` is the `L²(Ω)` inner product. -/
@[simp, grind =] theorem inner_zero {Ω : Opens E} (u v : WkpHilbert Ω 0) :
    ⟪u, v⟫_ℝ = ⟪valueCLM Ω 0 u, valueCLM Ω 0 v⟫_ℝ := by
  rw [inner_def, wkpToSobolevJetCLM_zero_apply, wkpToSobolevJetCLM_zero_apply,
    valueCLM_apply, valueCLM_apply, TauCeti.Wkp.value_zero, TauCeti.Wkp.value_zero]

/-- Recursive squared-norm decomposition on `WkpHilbert Ω (k + 1)`. -/
theorem norm_sq_succ {Ω : Opens E} {k : ℕ} (u : WkpHilbert Ω (k + 1)) :
    ‖u‖ ^ 2 = ‖lowerOrderCLM Ω k u‖ ^ 2 + ‖hsIteratedGradientCLM Ω k u‖ ^ 2 := by
  rw [norm_eq_sobolevJet, wkpToSobolevJetCLM_succ_apply, WithLp.prod_norm_sq_eq_of_L2,
    norm_eq_sobolevJet, toWkp_lowerOrderCLM, hsIteratedGradientCLM_apply]; rfl

/-- Recursive inner-product decomposition on `WkpHilbert Ω (k + 1)`. -/
theorem inner_succ {Ω : Opens E} {k : ℕ} (u v : WkpHilbert Ω (k + 1)) :
    ⟪u, v⟫_ℝ = ⟪lowerOrderCLM Ω k u, lowerOrderCLM Ω k v⟫_ℝ +
      ⟪hsIteratedGradientCLM Ω k u, hsIteratedGradientCLM Ω k v⟫_ℝ := by
  rw [inner_def, wkpToSobolevJetCLM_succ_apply, wkpToSobolevJetCLM_succ_apply,
    WithLp.prod_inner_apply, inner_def, toWkp_lowerOrderCLM, toWkp_lowerOrderCLM,
    hsIteratedGradientCLM_apply, hsIteratedGradientCLM_apply]

/-- At order `1`, `WkpHilbert Ω 1` is isometric to
`TauCeti.Wkp (volume : Measure E) Ω 2 1`. -/
@[simp, grind =] theorem norm_one_eq {Ω : Opens E} (u : WkpHilbert Ω 1) :
    ‖u‖ = ‖u.toWkp‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_succ,
    TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u.toWkp]
  have hlow : ‖lowerOrderCLM Ω 0 u‖ = ‖TauCeti.Wkp.lowerOrder 0 u.toWkp‖ := by
    rw [norm_zero_eq, valueCLM_apply, TauCeti.Wkp.value_zero, toWkp_lowerOrderCLM]
  have hhigh : ‖hsIteratedGradientCLM Ω 0 u‖ = ‖TauCeti.Wkp.iteratedGradient 0 u.toWkp‖ := by
    rw [hsIteratedGradientCLM_apply, Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [((iteratedGradientToHS (E := E) 0).toContinuousLinearMap).coeFn_compLpL
      (TauCeti.Wkp.iteratedGradient 0 u.toWkp)] with x hx
    rw [hx, ContinuousLinearEquiv.coe_coe, norm_iteratedGradientToHS_zero]
  rw [hlow, hhigh]

/-- `lowerOrderCLM Ω k` is a contraction (`‖lowerOrderCLM Ω k u‖ ≤ ‖u‖`). -/
theorem norm_lowerOrderCLM_le {Ω : Opens E} {k : ℕ} (u : WkpHilbert Ω (k + 1)) :
    ‖lowerOrderCLM Ω k u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_succ]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- `hsIteratedGradientCLM Ω k` is a contraction (`‖hsIteratedGradientCLM Ω k u‖ ≤ ‖u‖`). -/
theorem norm_hsIteratedGradientCLM_le {Ω : Opens E} {k : ℕ} (u : WkpHilbert Ω (k + 1)) :
    ‖hsIteratedGradientCLM Ω k u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_succ]; exact le_add_of_nonneg_left (sq_nonneg _)

/-- Continuous linear inclusion `H^k(Ω) →L[ℝ] H^j(Ω)` for `j ≤ k`. -/
def castOrderLECLM {Ω : Opens E} :
    {j k : ℕ} → j ≤ k → WkpHilbert Ω k →L[ℝ] WkpHilbert Ω j
  | _, 0, hjk => Nat.eq_zero_of_le_zero hjk ▸ ContinuousLinearMap.id ℝ (WkpHilbert Ω 0)
  | j, k + 1, hjk =>
      if h : j = k + 1 then h ▸ ContinuousLinearMap.id ℝ (WkpHilbert Ω (k + 1))
      else (castOrderLECLM (Nat.le_of_lt_succ (lt_of_le_of_ne hjk h))).comp (lowerOrderCLM Ω k)

@[grind =] theorem valueCLM_castOrderLECLM {Ω : Opens E} :
    ∀ {j k : ℕ} (hjk : j ≤ k) (u : WkpHilbert Ω k),
      valueCLM Ω j (castOrderLECLM hjk u) = valueCLM Ω k u
  | _, 0, hjk, _ => by obtain rfl := Nat.eq_zero_of_le_zero hjk; rfl
  | j, k + 1, hjk, u => by
      rw [castOrderLECLM]; split_ifs with h
      · subst h; rfl
      · rw [ContinuousLinearMap.comp_apply, valueCLM_castOrderLECLM, valueCLM_lowerOrderCLM]

@[simp, grind =] theorem castOrderLECLM_rfl {Ω : Opens E} (k : ℕ) :
    castOrderLECLM (Ω := Ω) (le_refl k) = ContinuousLinearMap.id ℝ (WkpHilbert Ω k) := by
  ext u : 1; exact valueCLM_injective Ω k (valueCLM_castOrderLECLM (le_refl k) u)

@[simp, grind =] theorem castOrderLECLM_succ {Ω : Opens E} (k : ℕ) :
    castOrderLECLM (Ω := Ω) (Nat.le_succ k) = lowerOrderCLM Ω k := by
  ext u : 1; exact valueCLM_injective Ω k
    ((valueCLM_castOrderLECLM (Nat.le_succ k) u).trans (valueCLM_lowerOrderCLM u).symm)

theorem castOrderLECLM_trans {Ω : Opens E} {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (castOrderLECLM (Ω := Ω) hij).comp (castOrderLECLM hjk) =
      castOrderLECLM (hij.trans hjk) := by
  ext u : 1; apply valueCLM_injective Ω i
  rw [ContinuousLinearMap.comp_apply, valueCLM_castOrderLECLM, valueCLM_castOrderLECLM,
    valueCLM_castOrderLECLM]

/-- `castOrderLECLM hjk` is a contraction (`‖castOrderLECLM hjk u‖ ≤ ‖u‖`). -/
theorem norm_castOrderLECLM_le {Ω : Opens E} :
    ∀ {j k : ℕ} (hjk : j ≤ k) (u : WkpHilbert Ω k), ‖castOrderLECLM hjk u‖ ≤ ‖u‖
  | _, 0, hjk, _ => by obtain rfl := Nat.eq_zero_of_le_zero hjk; exact le_rfl
  | j, k + 1, hjk, u => by
      rw [castOrderLECLM]; split_ifs with h
      · subst h; exact le_rfl
      · exact (norm_castOrderLECLM_le _ (lowerOrderCLM Ω k u)).trans (norm_lowerOrderCLM_le u)

private theorem exists_wkp_lineDeriv_contract {Ω : Opens E} (v : E) :
    ∀ (k : ℕ) (w : TauCeti.Wkp (volume : Measure E) Ω 2 (k + 2)),
      ∃ d : TauCeti.Wkp (volume : Measure E) Ω 2 (k + 1),
        TauCeti.HasWeakLineDerivOn (volume : Measure E) Ω
          (TauCeti.Wkp.value (k + 2) w) (TauCeti.Wkp.value (k + 1) d) v ∧
        TauCeti.Wkp.iteratedGradient k d =
          (contractIG v k).compLp (TauCeti.Wkp.iteratedGradient (k + 1) w)
  | 0, w => by
      obtain ⟨d, hd, hgrad⟩ :=
        TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq w v
      let d' : TauCeti.Wkp (volume : Measure E) Ω 2 1 := d
      have hd1 : TauCeti.HasWeakLineDerivOn (volume : Measure E) Ω
          (TauCeti.Wkp.value 2 w) (TauCeti.Wkp.value 1 d') v := by
        rwa [TauCeti.Wkp.value_one d']
      refine ⟨d', hd1, ?_⟩
      change TauCeti.Wkp.iteratedGradient 0 d' =
        (contractIG v 0).compLp (TauCeti.Wkp.iteratedGradient 1 w)
      rw [TauCeti.Wkp.iteratedGradient_zero d']; apply Lp.ext
      let b := stdOrthonormalBasis ℝ E
      filter_upwards [ae_all_iff.2 fun i ↦ hgrad (b i),
        (contractIG v 0).coeFn_compLp (TauCeti.Wkp.iteratedGradient 1 w)] with x hx hcomp
      apply ext_inner_right ℝ; intro y; rw [← b.sum_repr' y, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, hx i, hcomp]; congr 1
      exact (real_inner_comm _ _).trans
        (ContinuousLinearMap.adjoint_inner_left (TauCeti.Wkp.iteratedGradient 1 w x) (b i) v).symm
  | k + 1, w => by
      obtain ⟨d, hd, hdk⟩ := exists_wkp_lineDeriv_contract v k (TauCeti.Wkp.lowerOrder (k + 2) w)
      have hD : TauCeti.HasWeakFDerivOn (volume : Measure E) Ω (TauCeti.Wkp.iteratedGradient k d)
          ((contractIG v (k + 1)).compLp (TauCeti.Wkp.iteratedGradient (k + 2) w)) := by
        rw [hdk]
        refine (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) w).clm_comp
          (contractIG v k)).congr_ae (Filter.EventuallyEq.symm ((contractIG v k).coeFn_compLp _))
          ).congr_ae_deriv ?_
        filter_upwards [(contractIG v (k + 1)).coeFn_compLp
          (TauCeti.Wkp.iteratedGradient (k + 2) w)] with x hx; rw [hx]; rfl
      refine ⟨TauCeti.Wkp.mk k d _ hD, ?_, TauCeti.Wkp.iteratedGradient_mk k d _ hD⟩
      rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_succ (k + 2) w]; exact hd

private def lineDerivAux (Ω : Opens E) (v : E) :
    (k : ℕ) → WkpHilbert Ω (k + 1) → WkpHilbert Ω k
  | 0, u => ⟨(innerSL ℝ v).compLp (TauCeti.Wkp.iteratedGradient 0 u.toWkp)⟩
  | k + 1, u => ⟨(exists_wkp_lineDeriv_contract v k u.toWkp).choose⟩

private theorem hasWeakLineDerivOn_lineDerivAux (Ω : Opens E) (v : E) :
    ∀ (k : ℕ) (u : WkpHilbert Ω (k + 1)),
      TauCeti.HasWeakLineDerivOn (volume : Measure E) Ω
        (valueCLM Ω (k + 1) u) (valueCLM Ω k (lineDerivAux Ω v k u)) v
  | 0, u => by
      rw [valueCLM_apply, valueCLM_apply, lineDerivAux, TauCeti.Wkp.value_zero]
      refine ((TauCeti.Wkp.hasWeakFDerivOn_value u.toWkp).hasWeakLineDerivOn v).congr_ae_deriv ?_
      filter_upwards [(innerSL ℝ v).coeFn_compLp (TauCeti.Wkp.iteratedGradient 0 u.toWkp)]
        with x hx
      rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  | k + 1, u => by
      rw [valueCLM_apply, valueCLM_apply, lineDerivAux]
      exact (exists_wkp_lineDeriv_contract v k u.toWkp).choose_spec.1

private theorem lowerOrderCLM_lineDerivAux (Ω : Opens E) (v : E) (k : ℕ)
    (u : WkpHilbert Ω (k + 2)) :
    lowerOrderCLM Ω k (lineDerivAux Ω v (k + 1) u) =
      lineDerivAux Ω v k (lowerOrderCLM Ω (k + 1) u) := by
  apply valueCLM_injective Ω k; apply Lp.ext
  have h1 := hasWeakLineDerivOn_lineDerivAux Ω v (k + 1) u
  rw [← valueCLM_lowerOrderCLM (u := lineDerivAux Ω v (k + 1) u),
    ← valueCLM_lowerOrderCLM (u := u)] at h1
  exact h1.ae_eq (hasWeakLineDerivOn_lineDerivAux Ω v k (lowerOrderCLM Ω (k + 1) u))

private theorem norm_lineDerivAux_le (Ω : Opens E) (v : E) :
    ∀ (k : ℕ) (u : WkpHilbert Ω (k + 1)), ‖lineDerivAux Ω v k u‖ ≤ ‖v‖ * ‖u‖
  | 0, u => by
      refine (?_ : ‖lineDerivAux Ω v 0 u‖ ≤ ‖v‖ * ‖TauCeti.Wkp.iteratedGradient 0 u.toWkp‖).trans
        (mul_le_mul_of_nonneg_left
          ((TauCeti.Wkp.norm_iteratedGradient_le 0 u.toWkp).trans (norm_toWkp_le u))
          (norm_nonneg v))
      rw [norm_zero_eq, valueCLM_apply, lineDerivAux, TauCeti.Wkp.value_zero]
      refine lp_norm_le_mul_of_ae (norm_nonneg v) ?_
      filter_upwards [(innerSL ℝ v).coeFn_compLp (TauCeti.Wkp.iteratedGradient 0 u.toWkp)]
        with x hx
      rw [hx, innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm v _
  | k + 1, u => by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [norm_sq_succ, mul_pow, norm_sq_succ u, mul_add, lowerOrderCLM_lineDerivAux]
      have hlow := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
        (norm_lineDerivAux_le Ω v k (lowerOrderCLM Ω (k + 1) u))
      have hhigh : ‖hsIteratedGradientCLM Ω k (lineDerivAux Ω v (k + 1) u)‖ ≤
          ‖v‖ * ‖hsIteratedGradientCLM Ω (k + 1) u‖ := by
        rw [hsIteratedGradientCLM_apply, hsIteratedGradientCLM_apply, lineDerivAux,
          (exists_wkp_lineDeriv_contract v k u.toWkp).choose_spec.2]
        refine lp_norm_le_mul_of_ae (norm_nonneg v) ?_
        filter_upwards [((iteratedGradientToHS (E := E) k).toContinuousLinearMap).coeFn_compLpL
            ((contractIG v k).compLp (TauCeti.Wkp.iteratedGradient (k + 1) u.toWkp)),
          (contractIG v k).coeFn_compLp (TauCeti.Wkp.iteratedGradient (k + 1) u.toWkp),
          ((iteratedGradientToHS (E := E) (k + 1)).toContinuousLinearMap).coeFn_compLpL
            (TauCeti.Wkp.iteratedGradient (k + 1) u.toWkp)] with x hx1 hx2 hx3
        rw [hx1, hx2, hx3]; exact norm_iteratedGradientToHS_contractIG_le v k _
      have hhsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hhigh
      rw [mul_pow] at hlow hhsq; exact add_le_add hlow hhsq

/-- Continuous real-linear directional weak derivative operator
`∂_v : WkpHilbert Ω (k + 1) →L[ℝ] WkpHilbert Ω k` with sharp operator norm bound `‖v‖`. -/
def lineDerivCLM (Ω : Opens E) (k : ℕ) (v : E) :
    WkpHilbert Ω (k + 1) →L[ℝ] WkpHilbert Ω k :=
  LinearMap.mkContinuous
    { toFun := lineDerivAux Ω v k
      map_add' := fun u₁ u₂ ↦ valueCLM_injective Ω k <| Lp.ext <|
        ((hasWeakLineDerivOn_lineDerivAux Ω v k (u₁ + u₂)).ae_eq
          (((hasWeakLineDerivOn_lineDerivAux Ω v k u₁).add
            (hasWeakLineDerivOn_lineDerivAux Ω v k u₂)).congr_ae
            (by rw [map_add]; exact (Lp.coeFn_add _ _).symm))).trans
          (by rw [map_add]; exact (Lp.coeFn_add _ _).symm)
      map_smul' := fun r u ↦ valueCLM_injective Ω k <| Lp.ext <| by
        rw [RingHom.id_apply]
        exact ((hasWeakLineDerivOn_lineDerivAux Ω v k (r • u)).ae_eq
          (((hasWeakLineDerivOn_lineDerivAux Ω v k u).const_smul r).congr_ae
            (by rw [map_smul]; exact (Lp.coeFn_smul r _).symm))).trans
          (by rw [map_smul]; exact (Lp.coeFn_smul r _).symm) }
    ‖v‖ (norm_lineDerivAux_le Ω v k)

/-- `valueCLM Ω k (lineDerivCLM Ω k v u)` is the weak directional derivative of
`valueCLM Ω (k + 1) u` in direction `v` on `Ω`. -/
theorem hasWeakLineDerivOn_lineDerivCLM {Ω : Opens E} {k : ℕ} (v : E)
    (u : WkpHilbert Ω (k + 1)) :
    TauCeti.HasWeakLineDerivOn (volume : Measure E) Ω
       (valueCLM Ω (k + 1) u) (valueCLM Ω k (lineDerivCLM Ω k v u)) v :=
  hasWeakLineDerivOn_lineDerivAux Ω v k u

/-- Uniqueness characterization of `lineDerivCLM Ω k v u` via `HasWeakLineDerivOn`. -/
theorem eq_lineDerivCLM_iff {Ω : Opens E} {k : ℕ} (v : E)
    (u : WkpHilbert Ω (k + 1)) (d : WkpHilbert Ω k) :
    d = lineDerivCLM Ω k v u ↔ TauCeti.HasWeakLineDerivOn (volume : Measure E) Ω
      (valueCLM Ω (k + 1) u) (valueCLM Ω k d) v :=
  ⟨fun h ↦ h ▸ hasWeakLineDerivOn_lineDerivCLM v u,
    fun hd ↦ valueCLM_injective Ω k (Lp.ext (hd.ae_eq (hasWeakLineDerivOn_lineDerivCLM v u)))⟩

/-- **Sharp Hilbert–Schmidt directional derivative estimate:**
`‖∂_v u‖_{H^k(Ω)} ≤ ‖v‖ * ‖u‖_{H^{k+1}(Ω)}`. -/
theorem norm_lineDerivCLM_le {Ω : Opens E} {k : ℕ} (v : E) (u : WkpHilbert Ω (k + 1)) :
    ‖lineDerivCLM Ω k v u‖ ≤ ‖v‖ * ‖u‖ :=
  norm_lineDerivAux_le Ω v k u

/-- The operator norm of `lineDerivCLM Ω k v` is at most `‖v‖`. -/
theorem opNorm_lineDerivCLM_le (Ω : Opens E) (k : ℕ) (v : E) : ‖lineDerivCLM Ω k v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) (norm_lineDerivCLM_le v)

/-- `lineDerivCLM` commutes with `lowerOrderCLM`. -/
@[simp, grind =] theorem lowerOrderCLM_lineDerivCLM {Ω : Opens E} {k : ℕ} (v : E)
    (u : WkpHilbert Ω (k + 2)) :
    lowerOrderCLM Ω k (lineDerivCLM Ω (k + 1) v u) =
      lineDerivCLM Ω k v (lowerOrderCLM Ω (k + 1) u) :=
  lowerOrderCLM_lineDerivAux Ω v k u

private theorem norm_restrict_wkp_le {U Ω : Opens E} (hU : U ≤ Ω) :
    ∀ (k : ℕ) (u : WkpHilbert Ω k),
      ‖(⟨TauCeti.Wkp.restrictL hU k u.toWkp⟩ : WkpHilbert U k)‖ ≤ ‖u‖
  | 0, u => by
      rw [norm_zero_eq, norm_zero_eq u, valueCLM_apply, valueCLM_apply, TauCeti.Wkp.value_zero,
        TauCeti.Wkp.value_zero]; exact TauCeti.Wkp.norm_restrictL_le hU 0 u.toWkp
  | k + 1, u => by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_succ, norm_sq_succ u]
      have heq : lowerOrderCLM U k ⟨TauCeti.Wkp.restrictL hU (k + 1) u.toWkp⟩ =
          ⟨TauCeti.Wkp.restrictL hU k (lowerOrderCLM Ω k u).toWkp⟩ := by
        apply WkpHilbert.ext; rw [toWkp_lowerOrderCLM, toWkp_lowerOrderCLM]
        exact TauCeti.Wkp.lowerOrder_restrictL hU k u.toWkp
      have hlow : ‖lowerOrderCLM U k ⟨TauCeti.Wkp.restrictL hU (k + 1) u.toWkp⟩‖ ≤
          ‖lowerOrderCLM Ω k u‖ := by rw [heq]; exact norm_restrict_wkp_le hU k _
      have hμ :
          (volume : Measure E).restrict U ≤ (1 : ℝ≥0∞) • (volume : Measure E).restrict Ω := by
        simpa only [one_smul] using
          Measure.restrict_mono_set (volume : Measure E) (SetLike.coe_subset_coe.mpr hU)
      let r : Lp (EuclideanSpace ℝ (Fin (k + 1) → Fin (Module.finrank ℝ E))) 2
            ((volume : Measure E).restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin (k + 1) → Fin (Module.finrank ℝ E))) 2
            ((volume : Measure E).restrict U) := Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) hμ
      have hr_eq : hsIteratedGradientCLM U k ⟨TauCeti.Wkp.restrictL hU (k + 1) u.toWkp⟩ =
          r (hsIteratedGradientCLM Ω k u) := by
        apply Lp.ext; rw [hsIteratedGradientCLM_apply]
        filter_upwards [((iteratedGradientToHS (E := E) k).toContinuousLinearMap).coeFn_compLpL
            (TauCeti.Wkp.iteratedGradient k (TauCeti.Wkp.restrictL hU (k + 1) u.toWkp)),
          (((iteratedGradientToHS (E := E) k).toContinuousLinearMap).coeFn_compLpL
            (TauCeti.Wkp.iteratedGradient k u.toWkp)).filter_mono (MeasureTheory.ae_mono
              (Measure.restrict_mono_set (volume : Measure E) (SetLike.coe_subset_coe.mpr hU))),
          TauCeti.Wkp.iteratedGradient_restrictL_ae hU k u.toWkp,
          Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp) hμ (hsIteratedGradientCLM Ω k u)]
          with x hxU hxΩ hgrad hrx
        rw [hxU, hgrad, hrx, hsIteratedGradientCLM_apply, hxΩ]
      have hop : ‖r‖ ≤ 1 := by
        simpa only [ENNReal.toReal_one, Real.one_rpow] using Lp.norm_LpToLpOfMeasureLeSMul_le
          (E := EuclideanSpace ℝ (Fin (k + 1) → Fin (Module.finrank ℝ E))) (p := 2) (c := 1)
          (by simp) hμ
      have hhigh : ‖hsIteratedGradientCLM U k ⟨TauCeti.Wkp.restrictL hU (k + 1) u.toWkp⟩‖ ≤
          ‖hsIteratedGradientCLM Ω k u‖ := by
        rw [hr_eq]; simpa only [one_mul] using r.le_of_opNorm_le hop (hsIteratedGradientCLM Ω k u)
      exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hlow)
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hhigh)

/-- Open-subdomain restriction `WkpHilbert Ω k →L[ℝ] WkpHilbert U k` for `U ≤ Ω` with
contraction constant `1`. -/
def restrictCLM {U Ω : Opens E} (hU : U ≤ Ω) (k : ℕ) :
    WkpHilbert Ω k →L[ℝ] WkpHilbert U k :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨TauCeti.Wkp.restrictL hU k u.toWkp⟩
      map_add' := fun u v ↦
        WkpHilbert.ext (map_add (TauCeti.Wkp.restrictL hU k) u.toWkp v.toWkp)
      map_smul' := fun r u ↦
        WkpHilbert.ext (map_smul (TauCeti.Wkp.restrictL hU k) r u.toWkp) }
    1 fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_restrict_wkp_le hU k u

@[simp, grind =] theorem toWkp_restrictCLM {U Ω : Opens E} (hU : U ≤ Ω) (k : ℕ)
    (u : WkpHilbert Ω k) :
    (restrictCLM hU k u).toWkp = TauCeti.Wkp.restrictL hU k u.toWkp := by rfl

/-- Restriction preserves the `L²` value representative almost everywhere on `U`. -/
theorem valueCLM_restrictCLM_ae {U Ω : Opens E} (hU : U ≤ Ω) (k : ℕ) (u : WkpHilbert Ω k) :
    (valueCLM U k (restrictCLM hU k u) : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
      valueCLM Ω k u := by
  rw [valueCLM_apply, valueCLM_apply, toWkp_restrictCLM]
  exact TauCeti.Wkp.value_restrictL_ae hU k u.toWkp

/-- Restriction does not increase the `H^k` Hilbert norm (`‖restrictCLM hU k u‖ ≤ ‖u‖`). -/
theorem norm_restrictCLM_le {U Ω : Opens E} (hU : U ≤ Ω) (k : ℕ) (u : WkpHilbert Ω k) :
    ‖restrictCLM hU k u‖ ≤ ‖u‖ :=
  norm_restrict_wkp_le hU k u

/-- The operator norm of `restrictCLM hU k` is at most `1`. -/
theorem opNorm_restrictCLM_le {U Ω : Opens E} (hU : U ≤ Ω) (k : ℕ) : ‖restrictCLM hU k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_restrictCLM_le hU k u

@[simp, grind =] theorem restrictCLM_self {Ω : Opens E} (k : ℕ) (u : WkpHilbert Ω k) :
    restrictCLM (le_refl Ω) k u = u :=
  WkpHilbert.ext (TauCeti.Wkp.restrictL_self k u.toWkp)

@[simp, grind =] theorem restrictCLM_restrictCLM {V U Ω : Opens E} (hU : U ≤ Ω) (hV : V ≤ U)
    (k : ℕ) (u : WkpHilbert Ω k) :
    restrictCLM hV k (restrictCLM hU k u) = restrictCLM (hV.trans hU) k u :=
  WkpHilbert.ext (TauCeti.Wkp.restrictL_restrictL hU hV k u.toWkp)

theorem lowerOrderCLM_restrictCLM {U Ω : Opens E} (hU : U ≤ Ω) (k : ℕ)
    (u : WkpHilbert Ω (k + 1)) :
    lowerOrderCLM U k (restrictCLM hU (k + 1) u) = restrictCLM hU k (lowerOrderCLM Ω k u) := by
  apply WkpHilbert.ext
  rw [toWkp_lowerOrderCLM, toWkp_restrictCLM, toWkp_restrictCLM, toWkp_lowerOrderCLM]
  exact TauCeti.Wkp.lowerOrder_restrictL hU k u.toWkp

/-- Construct an element of `WkpHilbert Ω k` from a classical `C^k(Ω)` function whose iterated
Fréchet derivatives through order `k` belong to `L²(Ω)`. -/
def ofContDiffOn (Ω : Opens E) (k : ℕ) (f : E → ℝ) (hf : ContDiffOn ℝ k f Ω)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 ((volume : Measure E).restrict Ω)) :
    WkpHilbert Ω k :=
  ⟨(TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn k hf hmem).choose⟩

/-- The `L²(Ω)` value of `ofContDiffOn Ω k f hf hmem` agrees almost everywhere on `Ω` with `f`. -/
theorem valueCLM_ofContDiffOn_ae (Ω : Opens E) (k : ℕ) (f : E → ℝ) (hf : ContDiffOn ℝ k f Ω)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 ((volume : Measure E).restrict Ω)) :
    (valueCLM Ω k (ofContDiffOn Ω k f hf hmem) : E → ℝ) =ᵐ[
      (volume : Measure E).restrict Ω] f := by
  rw [valueCLM_apply, ofContDiffOn]
  exact (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn k hf hmem).choose_spec

/-- Uniqueness characterization of `ofContDiffOn Ω k f hf hmem`. -/
theorem eq_ofContDiffOn_iff {Ω : Opens E} {k : ℕ} {f : E → ℝ} (hf : ContDiffOn ℝ k f Ω)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 ((volume : Measure E).restrict Ω))
    (u : WkpHilbert Ω k) :
    u = ofContDiffOn Ω k f hf hmem ↔
      (valueCLM Ω k u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f :=
  ⟨fun h ↦ h ▸ valueCLM_ofContDiffOn_ae Ω k f hf hmem, fun hu ↦
    valueCLM_injective Ω k <| Lp.ext <| hu.trans (valueCLM_ofContDiffOn_ae Ω k f hf hmem).symm⟩

/-- **Parallelogram identity on `WkpHilbert Ω k`.** -/
theorem norm_add_sq_add_norm_sub_sq {Ω : Opens E} {k : ℕ} (u v : WkpHilbert Ω k) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [parallelogram_law_with_norm ℝ u v]

/-- Whole-space `WkpHilbert (⊤ : Opens E) k` is nontrivial for every finite-dimensional real
inner product space `E` and every order `k : ℕ`, witnessed by a smooth radial bump function. -/
instance instNontrivialTop (k : ℕ) : Nontrivial (WkpHilbert (⊤ : Opens E) k) := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hcont : ContDiff ℝ ∞ φ := φ.contDiff
  have hmem : ∀ i ≤ k,
      MemLp (iteratedFDeriv ℝ i φ) 2 ((volume : Measure E).restrict (⊤ : Opens E)) := fun i _ ↦ by
    simp only [Opens.coe_top, Measure.restrict_univ]
    exact (hcont.continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.iteratedFDeriv i)
  have hck : ContDiffOn ℝ k φ (⊤ : Opens E) := (hcont.of_le (by simp)).contDiffOn
  refine ⟨⟨ofContDiffOn (⊤ : Opens E) k φ hck hmem, 0, fun hu0 ↦ ?_⟩⟩
  have hval := valueCLM_ofContDiffOn_ae (⊤ : Opens E) k φ hck hmem
  rw [hu0, map_zero, Opens.coe_top, Measure.restrict_univ] at hval
  have hae : ∀ᵐ x ∂(volume : Measure E), (φ : E → ℝ) x = 0 :=
    hval.symm.trans (Lp.coeFn_zero ℝ 2 (volume : Measure E))
  have hsub : Metric.ball (0 : E) 1 ⊆ {x : E | ¬ (φ : E → ℝ) x = 0} := fun x hx ↦ by
    change ¬ (φ : E → ℝ) x = 0
    rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]; exact one_ne_zero
  exact (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
    (measure_mono_null hsub (ae_iff.1 hae))

/-- Explicit non-vacuity of `WkpHilbert (⊤ : Opens ℝ) k` for every `k : ℕ`. -/
theorem nontrivial_top_real (k : ℕ) : Nontrivial (WkpHilbert (⊤ : Opens ℝ) k) := inferInstance

/-- The open unit square `(0, 1)² ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare2D : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
  is_open' := (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

private theorem subset_closedBall_unitSquare2D :
    (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 2 :=
  fun x ⟨hx0, hx1⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg x) (by positivity)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]

private def unitSquareOfContDiff (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) : WkpHilbert unitSquare2D k :=
  ⟨(TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2) k
    isOpen_univ (hf.of_le (by simp)).contDiffOn (isCompact_closedBall 0 2)
    subset_closedBall_unitSquare2D (Set.subset_univ _)).choose⟩

private theorem unitSquareOfContDiff_ae (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) : (valueCLM unitSquare2D k (unitSquareOfContDiff f hf k) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict unitSquare2D] f := by
  rw [valueCLM_apply, unitSquareOfContDiff]
  exact (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := unitSquare2D) (p := 2) k isOpen_univ (hf.of_le (by simp)).contDiffOn
    (isCompact_closedBall 0 2) subset_closedBall_unitSquare2D (Set.subset_univ _)).choose_spec

private theorem contDiff_coord_sq_half (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i) ^ 2 / 2) :=
  ((((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).contDiff).pow 2
  ).div_const 2

/-- The quadratic function `x ↦ (x 0)^2 / 2` in `WkpHilbert unitSquare2D k`. -/
def unitSquareQuadFirst (k : ℕ) : WkpHilbert unitSquare2D k :=
  unitSquareOfContDiff _ (contDiff_coord_sq_half 0) k

/-- The quadratic function `x ↦ (x 1)^2 / 2` in `WkpHilbert unitSquare2D k`. -/
def unitSquareQuadSecond (k : ℕ) : WkpHilbert unitSquare2D k :=
  unitSquareOfContDiff _ (contDiff_coord_sq_half 1) k

/-- On `(0, 1)² ⊆ EuclideanSpace ℝ (Fin 2)`, the quadratic witnesses `x₀²/2` and `x₁²/2` are
distinct and satisfy the Hilbert parallelogram identity in `WkpHilbert unitSquare2D 2`. -/
theorem unitSquare2D_parallelogram_quadratics :
    unitSquareQuadFirst 2 ≠ unitSquareQuadSecond 2 ∧
      ‖unitSquareQuadFirst 2 + unitSquareQuadSecond 2‖ ^ 2 +
          ‖unitSquareQuadFirst 2 - unitSquareQuadSecond 2‖ ^ 2 =
        2 * ‖unitSquareQuadFirst 2‖ ^ 2 + 2 * ‖unitSquareQuadSecond 2‖ ^ 2 := by
  refine ⟨fun heq ↦ ?_, norm_add_sq_add_norm_sub_sq _ _⟩
  have hdiff : ∀ᵐ (x : EuclideanSpace ℝ (Fin 2))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))), (x 0) ^ 2 / 2 = (x 1) ^ 2 / 2 :=
    (unitSquareOfContDiff_ae _ (contDiff_coord_sq_half 0) 2).symm.trans <|
      (Filter.EventuallyEq.of_eq <|
        congrArg (fun u ↦ ⇑(valueCLM unitSquare2D 2 u)) heq).trans
        (unitSquareOfContDiff_ae _ (contDiff_coord_sq_half 1) 2)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 3 / 4]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ (1 / 8)
  have hcoord (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ B) :
      |x 0 - 1 / 4| < 1 / 8 ∧ |x 1 - 3 / 4| < 1 / 8 := by
    have hdist : ‖x - x₀‖ < 1 / 8 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx
    exact ⟨(PiLp.norm_apply_le (x - x₀) 0).trans_lt hdist,
      (PiLp.norm_apply_le (x - x₀) 1).trans_lt hdist⟩
  have hBU : B ⊆ (unitSquare2D : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    obtain ⟨h0, h1⟩ := hcoord x hx; rw [abs_lt] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : B ⊆ {x : EuclideanSpace ℝ (Fin 2) | ¬ (x 0) ^ 2 / 2 = (x 1) ^ 2 / 2} :=
    fun x hx ↦ by
      obtain ⟨h0, h1⟩ := hcoord x hx; rw [abs_lt] at h0 h1
      change ¬ (x 0) ^ 2 / 2 = (x 1) ^ 2 / 2; nlinarith
  have hzero := measure_mono_null hsub (ae_iff.1 hdiff)
  rw [Measure.restrict_apply' unitSquare2D.isOpen.measurableSet,
    Set.inter_eq_self_of_subset_left hBU] at hzero
  exact (Metric.measure_ball_pos volume x₀ (by norm_num)).ne' hzero

end WkpHilbert
end WkpHilbert
end MeasureTheory
