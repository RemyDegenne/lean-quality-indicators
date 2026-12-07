module

public import PaperLib.Analysis.Fourier.NeuralOperator.Architecture
public import Mathlib.Analysis.Polynomial.Basic

import PaperLib.Analysis.Fourier.NeuralOperator.BilinearGadget
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Universal Approximation for Multi-Layer Fourier Neural Operators

This module proves the Kovachki–Lanthaler–Mishra universal approximation theorem for multi-layer
Fourier neural operators (`UnitAddTorus.SobolevFNO`) between vector-valued periodic Sobolev spaces
`UnitAddTorus.PeriodicEuclideanSobolev d s d_a → UnitAddTorus.PeriodicEuclideanSobolev d s' d_u`
on the $d$-dimensional unit torus `UnitAddTorus (Fin d)` under standard Lean axioms:

1. **Sign-free finite real Fourier synthesis**: every box Fourier projection
   `PeriodicVectorSobolev.boxFourierProj N u` expands over the symmetric mode box
   `torusModeBox d N` (`|k_i| < N`) into smooth cosine and sine carrier modes without
   zero-frequency case splits.
2. **Spectral inner-product extraction & three-layer realization**: a vanishing-first-weight
   (`FirstWeightZero`) three-layer Fourier neural operator extracts finitely many $H^s$ inner
   products via a frequency-weighted Dirichlet convolution kernel in the first layer and a spatially
   constant averaging kernel in the second layer, applies Tauber–Wiener ridge nonlinearities,
   and modulates
   smooth output Fourier modes in the third layer + output projection $Q$.
3. **Universal approximation (`SobolevFNO.exists_approx_of_continuousOn`,
   `SobolevFNO.exists_gelu_approx_of_continuousOn`)**: for every smooth (`C^∞`) non-polynomial
   activation `σ : ℝ → ℝ` (and specifically `Real.gelu`), `0 ≤ s`, `s' : ℝ`, compact set
   `K ⊆ H^s(𝕋^d; ℝ^{d_a})`, operator `G` continuous on `K`, and `ε > 0`, there exists a bundled
   `SobolevFNO` with `FirstWeightZero` uniformly `ε`-approximating `G` on `K` in $H^{s'}$.

## Main declarations

* `UnitAddTorus.SobolevFNO.exists_approx_of_continuousOn`: universal approximation on compact sets
  for `ContinuousOn` operators and arbitrary smooth non-polynomial activations.
* `UnitAddTorus.SobolevFNO.exists_approx`: specialization to globally `Continuous` operators.
* `UnitAddTorus.SobolevFNO.exists_gelu_approx_of_continuousOn`: universal approximation for
  `Real.gelu` on compact sets (`ContinuousOn` formulation).
* `UnitAddTorus.SobolevFNO.exists_gelu_approx`: universal approximation for `Real.gelu` on compact
  sets (`Continuous` formulation).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace NNReal Polynomial Real

namespace UnitAddTorus

/-! ### 1. Real Fourier Carrier Modes and Sign-Free Finite Synthesis -/

private theorem continuous_finset_sum_fn {X E ι : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (S : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_of_cont {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin d) → E} (hf : Continuous f) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private def singleChannelCLM {n : ℕ} (i : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

private theorem singleChannelCLM_apply {n : ℕ} (i : Fin n) (c : ℝ) (j : Fin n) :
    (singleChannelCLM i c) j = if j = i then c else 0 := by
  change (c • EuclideanSpace.single i (1 : ℝ)) j = _
  by_cases h : j = i <;> simp [EuclideanSpace.single, h]

private theorem piLp_finset_sum_apply {ι α : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ α) (i : α) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def ϕCos {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : ℝ := (mFourier (-k) x).re

private def ϕSin {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : ℝ := (mFourier (-k) x).im

private theorem abs_ϕCos_le_one {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    |ϕCos k x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply (-k) x)

private theorem abs_ϕSin_le_one {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    |ϕSin k x| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply (-k) x)

private theorem continuous_ϕCos {d : ℕ} (k : Fin d → ℤ) : Continuous (ϕCos k) :=
  Complex.continuous_re.comp (mFourier (-k)).continuous

private theorem continuous_ϕSin {d : ℕ} (k : Fin d → ℤ) : Continuous (ϕSin k) :=
  Complex.continuous_im.comp (mFourier (-k)).continuous

private theorem contDiff_ϕCos_coe {d : ℕ} (k : Fin d → ℤ) :
    ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ ϕCos k (fun i ↦ (x i : UnitAddCircle)) :=
  Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe (-k))

private theorem contDiff_ϕSin_coe {d : ℕ} (k : Fin d → ℤ) :
    ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ ϕSin k (fun i ↦ (x i : UnitAddCircle)) :=
  Complex.imCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe (-k))

private theorem mFourier_apply_neg {d : ℕ} (n : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    mFourier n (-y) = conj (mFourier n y) := by
  have h0 : mFourier n (0 : UnitAddTorus (Fin d)) = 1 := by simp [mFourier]
  have h1 : mFourier n y * mFourier n (-y) = 1 := by
    rw [← mFourier_apply_add, add_neg_cancel, h0]
  have h2 : mFourier n y * conj (mFourier n y) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mFourier_apply, one_pow,
      Complex.ofReal_one]
  have hne : mFourier n y ≠ 0 := fun hz ↦ by
    have hn := norm_mFourier_apply n y; rw [hz, norm_zero] at hn; exact zero_ne_one hn
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private theorem ϕCos_sub {d : ℕ} (k : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    ϕCos k (x - y) = ϕCos k x * ϕCos k y + ϕSin k x * ϕSin k y := by
  dsimp only [ϕCos, ϕSin]
  rw [sub_eq_add_neg, mFourier_apply_add, mFourier_apply_neg]; simp [Complex.mul_re]

private theorem mFourierCoeff_ofReal_eq {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f volume) (n : Fin d → ℤ) :
    mFourierCoeff (fun z ↦ (f z : ℂ)) n =
      ((torusCosCoeff f n : ℝ) : ℂ) + ((torusSinCoeff f n : ℝ) : ℂ) * I := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_def, torusSinCoeff_def]
  have h1 : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-n) z).re * f z) volume :=
    hf.bdd_mul (continuous_ϕCos n).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ abs_ϕCos_le_one n z)
  have h2 : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-n) z).im * f z) volume :=
    hf.bdd_mul (continuous_ϕSin n).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ abs_ϕSin_le_one n z)
  have hfun : (fun z : UnitAddTorus (Fin d) ↦ mFourier (-n) z • (f z : ℂ)) =
      fun z ↦ Complex.ofRealCLM ((mFourier (-n) z).re * f z) +
        Complex.ofRealCLM ((mFourier (-n) z).im * f z) * I := by
    funext z; apply Complex.ext <;> simp [smul_eq_mul, Complex.ofRealCLM_apply]
  rw [hfun, integral_add (Complex.ofRealCLM.integrable_comp h1)
    ((Complex.ofRealCLM.integrable_comp h2).mul_const I), integral_mul_const,
    Complex.ofRealCLM.integral_comp_comm h1, Complex.ofRealCLM.integral_comp_comm h2]
  simp [Complex.ofRealCLM_apply, smul_eq_mul]

private theorem mFourierCoeff_linComb_mFourier {d : ℕ} (α β : ℂ) (k n : Fin d → ℤ) :
    mFourierCoeff (fun z : UnitAddTorus (Fin d) ↦ α * mFourier (-k) z + β * mFourier k z) n =
      α * (if n = -k then 1 else 0) + β * (if n = k then 1 else 0) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hi (m : Fin d → ℤ) :
      Integrable (fun z : UnitAddTorus (Fin d) ↦ mFourier (-n) z * mFourier m z) volume :=
    integrable_of_cont ((mFourier (-n)).continuous.mul (mFourier m).continuous)
  have hrew : (fun z : UnitAddTorus (Fin d) ↦
        mFourier (-n) z • (α * mFourier (-k) z + β * mFourier k z)) =
      fun z ↦ α * (mFourier (-n) z * mFourier (-k) z) + β * (mFourier (-n) z * mFourier k z) := by
    funext z; simp only [smul_eq_mul]; ring
  rw [hrew, integral_add ((hi (-k)).const_mul α) ((hi k).const_mul β),
    integral_const_mul, integral_const_mul]
  have hmc (m : Fin d → ℤ) :
      (∫ z : UnitAddTorus (Fin d), mFourier (-n) z * mFourier m z) = if n = m then 1 else 0 := by
    have h := TauCeti.UnitAddTorus.mFourierCoeff_mFourier m n
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.single_apply] at h
    simpa only [smul_eq_mul] using h
  rw [hmc (-k), hmc k]

private theorem torusCoeff_ϕCos {d : ℕ} (k n : Fin d → ℤ) :
    torusCosCoeff (ϕCos k) n =
      (if n = -k then (1 / 2 : ℝ) else 0) + (if n = k then (1 / 2 : ℝ) else 0) ∧
    torusSinCoeff (ϕCos k) n = 0 := by
  have hdecomp : (fun z : UnitAddTorus (Fin d) ↦ (ϕCos k z : ℂ)) =
      fun z ↦ (1 / 2 : ℂ) * mFourier (-k) z + (1 / 2 : ℂ) * mFourier k z := by
    funext z
    have hconj : mFourier k z = conj (mFourier (-k) z) := by
      simpa only [neg_neg] using mFourier_neg (n := -k) (x := z)
    rw [hconj]; apply Complex.ext <;> simp [ϕCos]; ring
  have hm := mFourierCoeff_linComb_mFourier (1 / 2 : ℂ) (1 / 2 : ℂ) k n
  rw [← hdecomp, mFourierCoeff_ofReal_eq (integrable_of_cont (continuous_ϕCos k)) n] at hm
  have hre := congrArg Complex.re hm; have him := congrArg Complex.im hm
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, zero_add, add_zero, mul_one] at hre him
  refine ⟨by rw [hre]; congr 1 <;> split_ifs <;> norm_num, ?_⟩
  rw [him]
  have h1 : (if n = -k then (1 : ℂ) else 0).im = 0 := by split_ifs <;> norm_num
  have h2 : (if n = k then (1 : ℂ) else 0).im = 0 := by split_ifs <;> norm_num
  have h3 : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [h1, h2, h3]; ring

private theorem torusCoeff_ϕSin {d : ℕ} (k n : Fin d → ℤ) :
    torusCosCoeff (ϕSin k) n = 0 ∧
    torusSinCoeff (ϕSin k) n =
      (if n = -k then (-1 / 2 : ℝ) else 0) + (if n = k then (1 / 2 : ℝ) else 0) := by
  have hdecomp : (fun z : UnitAddTorus (Fin d) ↦ (ϕSin k z : ℂ)) =
      fun z ↦ (-I / 2 : ℂ) * mFourier (-k) z + (I / 2 : ℂ) * mFourier k z := by
    funext z
    have hconj : mFourier k z = conj (mFourier (-k) z) := by
      simpa only [neg_neg] using mFourier_neg (n := -k) (x := z)
    rw [hconj]; apply Complex.ext <;> (simp [ϕSin]; ring)
  have hm := mFourierCoeff_linComb_mFourier (-I / 2 : ℂ) (I / 2 : ℂ) k n
  rw [← hdecomp, mFourierCoeff_ofReal_eq (integrable_of_cont (continuous_ϕSin k)) n] at hm
  have hre := congrArg Complex.re hm; have him := congrArg Complex.im hm
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, zero_add, add_zero, mul_one] at hre him
  have hc1 : (-I / 2 : ℂ).re = 0 ∧ (-I / 2 : ℂ).im = -1 / 2 := ⟨by norm_num, by norm_num⟩
  have hc2 : (I / 2 : ℂ).re = 0 ∧ (I / 2 : ℂ).im = 1 / 2 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, by rw [him, hc1.1, hc1.2, hc2.1, hc2.2]; congr 1 <;> split_ifs <;> norm_num⟩
  rw [hre, hc1.1, hc2.1]
  have h1 : (if n = -k then (1 : ℂ) else 0).im = 0 := by split_ifs <;> norm_num
  have h2 : (if n = k then (1 : ℂ) else 0).im = 0 := by split_ifs <;> norm_num
  rw [h1, h2]; ring

private theorem integrable_finset_sum_torus {d : ℕ} {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → UnitAddTorus (Fin d) → E}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem torusCosCoeff_finset_sum {d : ℕ} {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) {f : ι → UnitAddTorus (Fin d) → E}
    (hf : ∀ i ∈ s, Integrable (f i) volume) (n : Fin d → ℤ) :
    torusCosCoeff (fun x ↦ ∑ i ∈ s, f i x) n = ∑ i ∈ s, torusCosCoeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using torusCosCoeff_const (0 : E) n
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (torusCosCoeff_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_torus s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) n).trans
        (congrArg (torusCosCoeff (f a) n + ·)
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem torusSinCoeff_finset_sum {d : ℕ} {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) {f : ι → UnitAddTorus (Fin d) → E}
    (hf : ∀ i ∈ s, Integrable (f i) volume) (n : Fin d → ℤ) :
    torusSinCoeff (fun x ↦ ∑ i ∈ s, f i x) n = ∑ i ∈ s, torusSinCoeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (torusSinCoeff_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_torus s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) n).trans
        (congrArg (torusSinCoeff (f a) n + ·)
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem torusCoeff_sum_torusModeBox {d : ℕ} (M : ℕ) (c b : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hb : ∀ k, b (-k) = -b k) (n : Fin d → ℤ) :
    torusCosCoeff (fun x ↦ ∑ k ∈ torusModeBox d M, (c k * ϕCos k x + b k * ϕSin k x)) n =
        (if n ∈ torusModeBox d M then c n else 0) ∧
      torusSinCoeff (fun x ↦ ∑ k ∈ torusModeBox d M, (c k * ϕCos k x + b k * ϕSin k x)) n =
        (if n ∈ torusModeBox d M then b n else 0) := by
  have hc_int (k : Fin d → ℤ) : Integrable (fun x ↦ c k * ϕCos k x) volume :=
    (integrable_of_cont (continuous_ϕCos k)).const_mul (c k)
  have hs_int (k : Fin d → ℤ) : Integrable (fun x ↦ b k * ϕSin k x) volume :=
    (integrable_of_cont (continuous_ϕSin k)).const_mul (b k)
  have hneg_iff (k : Fin d → ℤ) : (n = -k ↔ k = -n) ∧ (n = k ↔ k = n) :=
    ⟨⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩, eq_comm⟩
  have hterm_cos (k : Fin d → ℤ) :
      torusCosCoeff (fun x ↦ c k * ϕCos k x + b k * ϕSin k x) n =
        (if k = -n then (1 / 2 : ℝ) * c k else 0) + (if k = n then (1 / 2 : ℝ) * c k else 0) := by
    have hadd := torusCosCoeff_add (hc_int k) (hs_int k) n
    change torusCosCoeff (fun x ↦ c k * ϕCos k x + b k * ϕSin k x) n =
      torusCosCoeff (c k • ϕCos k) n + torusCosCoeff (b k • ϕSin k) n at hadd
    rw [hadd, torusCosCoeff_smul, torusCosCoeff_smul, (torusCoeff_ϕCos k n).1,
      (torusCoeff_ϕSin k n).1, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_add]
    simp only [(hneg_iff k).1, (hneg_iff k).2]; congr 1 <;> split_ifs <;> ring
  have hterm_sin (k : Fin d → ℤ) :
      torusSinCoeff (fun x ↦ c k * ϕCos k x + b k * ϕSin k x) n =
        (if k = -n then (-1 / 2 : ℝ) * b k else 0) +
          (if k = n then (1 / 2 : ℝ) * b k else 0) := by
    have hadd := torusSinCoeff_add (hc_int k) (hs_int k) n
    change torusSinCoeff (fun x ↦ c k * ϕCos k x + b k * ϕSin k x) n =
      torusSinCoeff (c k • ϕCos k) n + torusSinCoeff (b k • ϕSin k) n at hadd
    rw [hadd, torusSinCoeff_smul, torusSinCoeff_smul, (torusCoeff_ϕCos k n).2,
      (torusCoeff_ϕSin k n).2, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_add]
    simp only [(hneg_iff k).1, (hneg_iff k).2]; congr 1 <;> split_ifs <;> ring
  rw [torusCosCoeff_finset_sum (torusModeBox d M) (f := fun k x ↦ c k * ϕCos k x + b k * ϕSin k x)
      (fun k _ ↦ (hc_int k).add (hs_int k)) n,
    torusSinCoeff_finset_sum (torusModeBox d M) (f := fun k x ↦ c k * ϕCos k x + b k * ϕSin k x)
      (fun k _ ↦ (hc_int k).add (hs_int k)) n]
  simp_rw [hterm_cos, hterm_sin, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hn : n ∈ torusModeBox d M
  · have hnn : -n ∈ torusModeBox d M := neg_mem_torusModeBox_iff.mpr hn
    simp only [hn, hnn, ↓reduceIte, hc n, hb n]; exact ⟨by ring, by ring⟩
  · simp [hn, mt neg_mem_torusModeBox_iff.mp hn]

private abbrev ModeIdx (d N m : ℕ) :=
  {k : Fin d → ℤ // k ∈ torusModeBox d N} × Bool × Fin m

private def modeWave {d N m : ℕ} (μ : ModeIdx d N m) (x : UnitAddTorus (Fin d)) : ℝ :=
  if μ.2.1 then ϕCos μ.1.1 x else ϕSin μ.1.1 x

private theorem contDiff_modeWave_coe {d N m : ℕ} (μ : ModeIdx d N m) :
    ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ modeWave μ (fun i ↦ (x i : UnitAddCircle)) := by
  by_cases h : μ.2.1
  · simpa [modeWave, h] using contDiff_ϕCos_coe μ.1.1
  · simpa [modeWave, h] using contDiff_ϕSin_coe μ.1.1

private theorem continuous_modeWave {d N m : ℕ} (μ : ModeIdx d N m) :
    Continuous (modeWave μ) := by
  by_cases h : μ.2.1
  · exact (continuous_ϕCos μ.1.1).congr fun x ↦ by simp [modeWave, h]
  · exact (continuous_ϕSin μ.1.1).congr fun x ↦ by simp [modeWave, h]

private def modeBasis {d N m : ℕ} (s' : ℝ) (μ : ModeIdx d N m) :
    PeriodicEuclideanSobolev d s' m :=
  PeriodicVectorSobolev.ofSmooth s'
    (fun x ↦ modeWave μ x • EuclideanSpace.single μ.2.2 (1 : ℝ))
    ((contDiff_modeWave_coe μ).smul contDiff_const)

private def modeCoeff {d N m : ℕ} {s' : ℝ} (μ : ModeIdx d N m)
    (u : PeriodicEuclideanSobolev d s' m) : ℝ :=
  if μ.2.1 then torusCosCoeff u.val μ.1.1 μ.2.2 else torusSinCoeff u.val μ.1.1 μ.2.2

private theorem val_finset_sum {d m : ℕ} {s : ℝ} {ι : Type*} (S : Finset ι)
    (g : ι → PeriodicEuclideanSobolev d s m) :
    (∑ i ∈ S, g i).val = ∑ i ∈ S, (g i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

private theorem coeFn_finset_sum_sobolev {d m : ℕ} {s : ℝ} {ι : Type*} (S : Finset ι)
    (g : ι → PeriodicEuclideanSobolev d s m)
    (f : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m))
    (hg : ∀ i ∈ S, (g i).val =ᵐ[volume] f i) :
    ((∑ i ∈ S, g i).val : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin m)) =ᵐ[volume]
      fun x ↦ ∑ i ∈ S, f i x := by
  classical
  rw [val_finset_sum]
  induction S using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2
        (volume : Measure (UnitAddTorus (Fin d)))] with x _
      simp
  | insert a S ha ih =>
      filter_upwards [Lp.coeFn_add (g a).val (∑ i ∈ S, (g i).val),
        hg a (Finset.mem_insert_self a S),
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)] with x hadd h0 hS
      rw [Finset.sum_insert ha, hadd, Pi.add_apply, h0, hS, Finset.sum_insert ha]

private theorem boxFourierProj_eq_sum_modeBasis {d m : ℕ} {s' : ℝ} (N : ℕ)
    (u : PeriodicEuclideanSobolev d s' m) :
    PeriodicVectorSobolev.boxFourierProj N u =
      ∑ μ : ModeIdx d N m, modeCoeff μ u • modeBasis s' μ := by
  apply PeriodicVectorSobolev.ext
  refine eq_of_torusCoeff_eq (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [PeriodicVectorSobolev.torusCosCoeff_boxFourierProj, val_finset_sum,
      torusCosCoeff_lp_finset_sum]
    ext j; rw [piLp_finset_sum_apply]
    have hterm (μ : ModeIdx d N m) :
        (torusCosCoeff (modeCoeff μ u • (modeBasis s' μ).val) n) j =
          if μ.2.2 = j then modeCoeff μ u * torusCosCoeff (modeWave μ) n else 0 := by
      rw [torusCosCoeff_lp_smul, PiLp.smul_apply, smul_eq_mul, modeBasis,
        PeriodicVectorSobolev.torusCosCoeff_ofSmooth,
        show (fun x : UnitAddTorus (Fin d) ↦ modeWave μ x • EuclideanSpace.single μ.2.2 (1 : ℝ)) =
          fun x ↦ singleChannelCLM μ.2.2 (modeWave μ x) from rfl,
        torusCosCoeff_comp_clm (singleChannelCLM μ.2.2)
          (integrable_of_cont (continuous_modeWave μ)) n, singleChannelCLM_apply]
      by_cases hj : μ.2.2 = j
      · simp only [hj, ↓reduceIte]
      · simp only [hj, Ne.symm hj, ↓reduceIte, mul_zero]
    simp_rw [PeriodicVectorSobolev.val_smul, hterm]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hinner (k : {k // k ∈ torusModeBox d N}) :
        (∑ r : Fin m, if r = j then modeCoeff (k, true, r) u *
            torusCosCoeff (modeWave (k, true, r)) n else 0) +
          (∑ r : Fin m, if r = j then modeCoeff (k, false, r) u *
            torusCosCoeff (modeWave (k, false, r)) n else 0) =
          torusCosCoeff (fun x ↦ torusCosCoeff u.val k.1 j * ϕCos k.1 x +
            torusSinCoeff u.val k.1 j * ϕSin k.1 x) n := by
      simp only [modeCoeff, ↓reduceIte, Bool.false_eq_true, Finset.sum_ite_eq', Finset.mem_univ]
      rw [show modeWave (k, true, j) = ϕCos k.1 from rfl,
        show modeWave (k, false, j) = ϕSin k.1 from rfl,
        ← smul_eq_mul, ← smul_eq_mul, ← torusCosCoeff_smul, ← torusCosCoeff_smul,
        ← torusCosCoeff_add ((integrable_of_cont (continuous_ϕCos k.1)).smul _)
          ((integrable_of_cont (continuous_ϕSin k.1)).smul _)]
      rfl
    simp_rw [hinner]
    rw [Finset.univ_eq_attach, Finset.sum_attach (torusModeBox d N) (fun k ↦ torusCosCoeff
        (fun x ↦ torusCosCoeff u.val k j * ϕCos k x + torusSinCoeff u.val k j * ϕSin k x) n),
      ← torusCosCoeff_finset_sum (torusModeBox d N)
        (f := fun k x ↦ torusCosCoeff u.val k j * ϕCos k x + torusSinCoeff u.val k j * ϕSin k x)
        (fun k _ ↦ ((integrable_of_cont (continuous_ϕCos k)).const_mul _).add
          ((integrable_of_cont (continuous_ϕSin k)).const_mul _)) n,
      (torusCoeff_sum_torusModeBox N (fun k ↦ torusCosCoeff u.val k j)
        (fun k ↦ torusSinCoeff u.val k j)
        (fun k ↦ by simp [torusCosCoeff_neg]) (fun k ↦ by simp [torusSinCoeff_neg]) n).1]
    split_ifs <;> simp
  · rw [PeriodicVectorSobolev.torusSinCoeff_boxFourierProj, val_finset_sum,
      torusSinCoeff_lp_finset_sum]
    ext j; rw [piLp_finset_sum_apply]
    have hterm (μ : ModeIdx d N m) :
        (torusSinCoeff (modeCoeff μ u • (modeBasis s' μ).val) n) j =
          if μ.2.2 = j then modeCoeff μ u * torusSinCoeff (modeWave μ) n else 0 := by
      rw [torusSinCoeff_lp_smul, PiLp.smul_apply, smul_eq_mul, modeBasis,
        PeriodicVectorSobolev.torusSinCoeff_ofSmooth,
        show (fun x : UnitAddTorus (Fin d) ↦ modeWave μ x • EuclideanSpace.single μ.2.2 (1 : ℝ)) =
          fun x ↦ singleChannelCLM μ.2.2 (modeWave μ x) from rfl,
        torusSinCoeff_comp_clm (singleChannelCLM μ.2.2)
          (integrable_of_cont (continuous_modeWave μ)) n, singleChannelCLM_apply]
      by_cases hj : μ.2.2 = j
      · simp only [hj, ↓reduceIte]
      · simp only [hj, Ne.symm hj, ↓reduceIte, mul_zero]
    simp_rw [PeriodicVectorSobolev.val_smul, hterm]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hinner (k : {k // k ∈ torusModeBox d N}) :
        (∑ r : Fin m, if r = j then modeCoeff (k, true, r) u *
            torusSinCoeff (modeWave (k, true, r)) n else 0) +
          (∑ r : Fin m, if r = j then modeCoeff (k, false, r) u *
            torusSinCoeff (modeWave (k, false, r)) n else 0) =
          torusSinCoeff (fun x ↦ torusCosCoeff u.val k.1 j * ϕCos k.1 x +
            torusSinCoeff u.val k.1 j * ϕSin k.1 x) n := by
      simp only [modeCoeff, ↓reduceIte, Bool.false_eq_true, Finset.sum_ite_eq', Finset.mem_univ]
      rw [show modeWave (k, true, j) = ϕCos k.1 from rfl,
        show modeWave (k, false, j) = ϕSin k.1 from rfl,
        ← smul_eq_mul, ← smul_eq_mul, ← torusSinCoeff_smul, ← torusSinCoeff_smul,
        ← torusSinCoeff_add ((integrable_of_cont (continuous_ϕCos k.1)).smul _)
          ((integrable_of_cont (continuous_ϕSin k.1)).smul _)]
      rfl
    simp_rw [hinner]
    rw [Finset.univ_eq_attach, Finset.sum_attach (torusModeBox d N) (fun k ↦ torusSinCoeff
        (fun x ↦ torusCosCoeff u.val k j * ϕCos k x + torusSinCoeff u.val k j * ϕSin k x) n),
      ← torusSinCoeff_finset_sum (torusModeBox d N)
        (f := fun k x ↦ torusCosCoeff u.val k j * ϕCos k x + torusSinCoeff u.val k j * ϕSin k x)
        (fun k _ ↦ ((integrable_of_cont (continuous_ϕCos k)).const_mul _).add
          ((integrable_of_cont (continuous_ϕSin k)).const_mul _)) n,
      (torusCoeff_sum_torusModeBox N (fun k ↦ torusCosCoeff u.val k j)
        (fun k ↦ torusSinCoeff u.val k j)
        (fun k ↦ by simp [torusCosCoeff_neg]) (fun k ↦ by simp [torusSinCoeff_neg]) n).2]
    split_ifs <;> simp

/-! ### 2. Continuous Linear Fourier Coefficient Functionals on `PeriodicEuclideanSobolev` -/

private theorem abs_torusCoeff_le_norm_of_nonneg {d m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (v : PeriodicEuclideanSobolev d s m) (k : Fin d → ℤ) (j : Fin m) :
    |torusCosCoeff v.val k j| ≤ ‖v‖ ∧ |torusSinCoeff v.val k j| ≤ ‖v‖ := by
  have hle : (1 + torusFreqSq k) ^ (-s / 2) ≤ 1 :=
    one_add_torusFreqSq_rpow_le_one_of_nonpos (by linarith) k
  have h1 : |torusCosCoeff v.val k j| ≤ ‖torusCosCoeff v.val k‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (torusCosCoeff v.val k) j
  have h2 : |torusSinCoeff v.val k j| ≤ ‖torusSinCoeff v.val k‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (torusSinCoeff v.val k) j
  refine ⟨h1.trans ((PeriodicVectorSobolev.norm_torusCosCoeff_le_of_sobolev v k).trans ?_),
    h2.trans ((PeriodicVectorSobolev.norm_torusSinCoeff_le_of_sobolev v k).trans ?_)⟩
  · exact (mul_le_mul_of_nonneg_right hle (norm_nonneg v)).trans_eq (one_mul _)
  · exact (mul_le_mul_of_nonneg_right hle (norm_nonneg v)).trans_eq (one_mul _)

private theorem continuous_modeCoeff {d N m : ℕ} {s' : ℝ} (μ : ModeIdx d N m) :
    Continuous (modeCoeff (s' := s') μ) := by
  by_cases h : μ.2.1
  · have heq : modeCoeff (s' := s') μ =
        fun u ↦ (EuclideanSpace.proj μ.2.2) (PeriodicVectorSobolev.cosCoeffCLM μ.1.1 u) := by
      ext u; simp [modeCoeff, h, EuclideanSpace.proj]
    rw [heq]
    exact (EuclideanSpace.proj μ.2.2).continuous.comp
      (PeriodicVectorSobolev.cosCoeffCLM μ.1.1).continuous
  · have heq : modeCoeff (s' := s') μ =
        fun u ↦ (EuclideanSpace.proj μ.2.2) (PeriodicVectorSobolev.sinCoeffCLM μ.1.1 u) := by
      ext u; simp [modeCoeff, h, EuclideanSpace.proj]
    rw [heq]
    exact (EuclideanSpace.proj μ.2.2).continuous.comp
      (PeriodicVectorSobolev.sinCoeffCLM μ.1.1).continuous

/-! ### 3. Spectral Inner-Product Extraction and Three-Layer FNO Realization -/

private def quadInputScale (h : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ | ⟨1, _⟩ => h
  | ⟨2, _⟩ | ⟨3, _⟩ => 0

private def quadBiasShift (t₂ h v : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ | ⟨2, _⟩ => t₂ + h * v
  | ⟨1, _⟩ | ⟨3, _⟩ => t₂ - h * v

private def quadOutWeight (σ : ℝ → ℝ) (t₂ h : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ | ⟨3, _⟩ => (2 * h ^ 2 * deriv (deriv σ) t₂)⁻¹
  | ⟨1, _⟩ | ⟨2, _⟩ => -(2 * h ^ 2 * deriv (deriv σ) t₂)⁻¹

private theorem continuous_quadBiasShift {X : Type*} [TopologicalSpace X] (t₂ h : ℝ)
    {f : X → ℝ} (hf : Continuous f) (q : Fin 4) :
    Continuous fun x ↦ quadBiasShift t₂ h (f x) q := by
  rcases q with ⟨qv, hqv⟩; interval_cases qv <;> dsimp only [quadBiasShift] <;>
    first
    | exact continuous_const.add (continuous_const.mul hf)
    | exact continuous_const.sub (continuous_const.mul hf)

private theorem contDiff_quadBiasShift {d : ℕ} (t₂ h : ℝ) {w : (Fin d → ℝ) → ℝ}
    (hw : ContDiff ℝ ∞ w) (q : Fin 4) :
    ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ quadBiasShift t₂ h (w x) q := by
  rcases q with ⟨qv, hqv⟩; interval_cases qv <;> dsimp only [quadBiasShift] <;>
    first
    | exact contDiff_const.add (contDiff_const.mul hw)
    | exact contDiff_const.sub (contDiff_const.mul hw)

private theorem sum_quad_eq_bilinearDiff (σ : ℝ → ℝ) (t₂ h u v : ℝ) :
    ∑ q : Fin 4,
        quadOutWeight σ t₂ h q * σ (quadInputScale h q * u + quadBiasShift t₂ h v q) =
      bilinearDiff σ t₂ h u v := by
  rw [Fin.sum_univ_four, bilinearDiff_def, div_eq_inv_mul]
  dsimp only [quadOutWeight, quadInputScale, quadBiasShift]
  rw [show h * u + (t₂ + h * v) = t₂ + h * u + h * v by ring,
    show h * u + (t₂ - h * v) = t₂ + h * u - h * v by ring,
    show 0 * u + (t₂ + h * v) = t₂ + h * v by ring,
    show 0 * u + (t₂ - h * v) = t₂ - h * v by ring]
  ring

private def dirichletWeightKernel {d : ℕ} (s : ℝ) (M : ℕ) (z : UnitAddTorus (Fin d)) : ℝ :=
  ∑ k ∈ torusModeBox d M, (1 + torusFreqSq k) ^ s * ϕCos k z

private theorem continuous_dirichletWeightKernel {d : ℕ} (s : ℝ) (M : ℕ) :
    Continuous (dirichletWeightKernel (d := d) s M) :=
  continuous_finset_sum_fn _ fun k _ ↦ continuous_const.mul (continuous_ϕCos k)

private def inputModeField {d d_a : ℕ} {s : ℝ} (M : ℕ)
    (a : PeriodicEuclideanSobolev d s d_a) (r : Fin d_a) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ k ∈ torusModeBox d M, (1 + torusFreqSq k) ^ s *
    (torusCosCoeff a.val k r * ϕCos k x + torusSinCoeff a.val k r * ϕSin k x)

private def dirModeField {d d_a : ℕ} {s : ℝ} (M : ℕ)
    (wi : PeriodicEuclideanSobolev d s d_a) (r : Fin d_a) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ k ∈ torusModeBox d M,
    (torusCosCoeff wi.val k r * ϕCos k x + torusSinCoeff wi.val k r * ϕSin k x)

private theorem continuous_inputModeField {d d_a : ℕ} {s : ℝ} (M : ℕ)
    (a : PeriodicEuclideanSobolev d s d_a) (r : Fin d_a) :
    Continuous (inputModeField M a r) :=
  continuous_finset_sum_fn _ fun k _ ↦ continuous_const.mul
    ((continuous_const.mul (continuous_ϕCos k)).add (continuous_const.mul (continuous_ϕSin k)))

private theorem continuous_dirModeField {d d_a : ℕ} {s : ℝ} (M : ℕ)
    (wi : PeriodicEuclideanSobolev d s d_a) (r : Fin d_a) :
    Continuous (dirModeField M wi r) :=
  continuous_finset_sum_fn _ fun k _ ↦
    (continuous_const.mul (continuous_ϕCos k)).add (continuous_const.mul (continuous_ϕSin k))

private theorem abs_weighted_modeSum_le {d d_a : ℕ} {s : ℝ} (hs : 0 ≤ s) (M : ℕ)
    (w : (Fin d → ℤ) → ℝ) (hw : ∀ k ∈ torusModeBox d M, 0 ≤ w k)
    (v : PeriodicEuclideanSobolev d s d_a) (r : Fin d_a) (y : UnitAddTorus (Fin d)) :
    |∑ k ∈ torusModeBox d M, w k *
        (torusCosCoeff v.val k r * ϕCos k y + torusSinCoeff v.val k r * ϕSin k y)| ≤
      (∑ k ∈ torusModeBox d M, w k) * (2 * ‖v‖) := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw k hk)]
  refine mul_le_mul_of_nonneg_left ?_ (hw k hk)
  have hc := (abs_torusCoeff_le_norm_of_nonneg hs v k r).1
  have hsb := (abs_torusCoeff_le_norm_of_nonneg hs v k r).2
  have htri := abs_add_le (torusCosCoeff v.val k r * ϕCos k y)
    (torusSinCoeff v.val k r * ϕSin k y)
  have hm1 : |torusCosCoeff v.val k r * ϕCos k y| ≤ ‖v‖ := by
    rw [abs_mul]; nlinarith [abs_nonneg (torusCosCoeff v.val k r), abs_ϕCos_le_one k y]
  have hm2 : |torusSinCoeff v.val k r * ϕSin k y| ≤ ‖v‖ := by
    rw [abs_mul]; nlinarith [abs_nonneg (torusSinCoeff v.val k r), abs_ϕSin_le_one k y]
  linarith

private theorem integral_dirichletWeightKernel_eq_inputModeField {d d_a : ℕ} {s : ℝ} (M : ℕ)
    (a : PeriodicEuclideanSobolev d s d_a) (r : Fin d_a) (x : UnitAddTorus (Fin d)) :
    (∫ y : UnitAddTorus (Fin d), dirichletWeightKernel s M (x - y) * a.val y r) =
      inputModeField M a r x := by
  have ha_int : Integrable a.val volume := (Lp.memLp a.val).integrable one_le_two
  let pr : EuclideanSpace ℝ (Fin d_a) →L[ℝ] ℝ := EuclideanSpace.proj r
  have har_int : Integrable (fun y ↦ a.val y r) volume := pr.integrable_comp ha_int
  have hcos_int (k : Fin d → ℤ) : Integrable (fun y ↦ ϕCos k y * a.val y r) volume :=
    har_int.bdd_mul (continuous_ϕCos k).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ abs_ϕCos_le_one k y)
  have hsin_int (k : Fin d → ℤ) : Integrable (fun y ↦ ϕSin k y * a.val y r) volume :=
    har_int.bdd_mul (continuous_ϕSin k).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ abs_ϕSin_le_one k y)
  have hrew (k : Fin d → ℤ) :
      (fun y : UnitAddTorus (Fin d) ↦
        (1 + torusFreqSq k) ^ s * (ϕCos k (x - y) * a.val y r)) =
      fun y ↦ ((1 + torusFreqSq k) ^ s * ϕCos k x) * (ϕCos k y * a.val y r) +
        ((1 + torusFreqSq k) ^ s * ϕSin k x) * (ϕSin k y * a.val y r) := by
    funext y; rw [ϕCos_sub]; ring
  have hexpand : (fun y : UnitAddTorus (Fin d) ↦ dirichletWeightKernel s M (x - y) * a.val y r) =
      fun y ↦ ∑ k ∈ torusModeBox d M,
        (1 + torusFreqSq k) ^ s * (ϕCos k (x - y) * a.val y r) := by
    funext y; simp only [dirichletWeightKernel, Finset.sum_mul, mul_assoc]
  rw [hexpand, integral_finsetSum (torusModeBox d M) fun k _ ↦ by
    rw [hrew k]; exact ((hcos_int k).const_mul _).add ((hsin_int k).const_mul _)]
  dsimp only [inputModeField]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hrew k, integral_add ((hcos_int k).const_mul _) ((hsin_int k).const_mul _),
    integral_const_mul, integral_const_mul]
  have hcos_eq : (∫ y, ϕCos k y * a.val y r) = torusCosCoeff a.val k r := by
    simpa [ϕCos, smul_eq_mul, pr] using
      (torusCosCoeff_def (fun y ↦ pr (a.val y)) k).symm.trans (torusCosCoeff_comp_clm pr ha_int k)
  have hsin_eq : (∫ y, ϕSin k y * a.val y r) = torusSinCoeff a.val k r := by
    simpa [ϕSin, smul_eq_mul, pr] using
      (torusSinCoeff_def (fun y ↦ pr (a.val y)) k).symm.trans (torusSinCoeff_comp_clm pr ha_int k)
  rw [hcos_eq, hsin_eq]; ring

private theorem sum_integral_inputModeField_mul_dirModeField {d d_a : ℕ} {s : ℝ} (M : ℕ)
    (a wi : PeriodicEuclideanSobolev d s d_a) :
    (∑ r : Fin d_a, ∫ x : UnitAddTorus (Fin d),
        inputModeField M a r x * dirModeField M wi r x) =
      ⟪PeriodicVectorSobolev.boxFourierProj M wi, a⟫_ℝ := by
  let P_fn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a) :=
    fun x ↦ WithLp.toLp 2 fun r ↦ inputModeField M a r x
  let U_fn : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d_a) :=
    fun x ↦ WithLp.toLp 2 fun r ↦ dirModeField M wi r x
  have hP_cont : Continuous P_fn :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ continuous_inputModeField M a r)
  have hU_cont : Continuous U_fn :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ continuous_dirModeField M wi r)
  have hP_lp := PeriodicVectorSobolev.memLp_of_continuous_torus hP_cont
  have hU_lp := PeriodicVectorSobolev.memLp_of_continuous_torus hU_cont
  let P := hP_lp.toLp P_fn; let U := hU_lp.toLp U_fn
  have hL2_eq : ⟪P, U⟫_ℝ =
      ∑ r : Fin d_a, ∫ x : UnitAddTorus (Fin d),
        inputModeField M a r x * dirModeField M wi r x := by
    rw [L2.inner_def, ← integral_finsetSum Finset.univ fun r _ ↦
      integrable_of_cont (f := fun x ↦ inputModeField M a r x * dirModeField M wi r x)
        ((continuous_inputModeField M a r).mul (continuous_dirModeField M wi r))]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hP_lp, MemLp.coeFn_toLp hU_lp] with x hPx hUx
    rw [hPx, hUx, EuclideanSpace.inner_eq_star_dotProduct]
    simp [P_fn, U_fn, dotProduct, mul_comm]
  have hP_coeff (n : Fin d → ℤ) (r : Fin d_a) :
      torusCosCoeff P n r =
          (if n ∈ torusModeBox d M then (1 + torusFreqSq n) ^ s * torusCosCoeff a.val n r
            else 0) ∧
        torusSinCoeff P n r =
          (if n ∈ torusModeBox d M then (1 + torusFreqSq n) ^ s * torusSinCoeff a.val n r
            else 0) := by
    let pr : EuclideanSpace ℝ (Fin d_a) →L[ℝ] ℝ := EuclideanSpace.proj r
    have hcos_p : torusCosCoeff P n r = torusCosCoeff (inputModeField M a r) n :=
      (congrArg (fun v : EuclideanSpace ℝ (Fin d_a) ↦ v r)
        (torusCosCoeff_congr_ae (MemLp.coeFn_toLp hP_lp) n)).trans
        (torusCosCoeff_comp_clm pr (integrable_of_cont hP_cont) n).symm
    have hsin_p : torusSinCoeff P n r = torusSinCoeff (inputModeField M a r) n :=
      (congrArg (fun v : EuclideanSpace ℝ (Fin d_a) ↦ v r)
        (torusSinCoeff_congr_ae (MemLp.coeFn_toLp hP_lp) n)).trans
        (torusSinCoeff_comp_clm pr (integrable_of_cont hP_cont) n).symm
    have hfn : inputModeField M a r = fun x ↦ ∑ k ∈ torusModeBox d M,
        (((1 + torusFreqSq k) ^ s * torusCosCoeff a.val k r) * ϕCos k x +
          ((1 + torusFreqSq k) ^ s * torusSinCoeff a.val k r) * ϕSin k x) := by
      funext x; dsimp only [inputModeField]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcos_p, hsin_p, hfn]
    exact torusCoeff_sum_torusModeBox M
      (fun k ↦ (1 + torusFreqSq k) ^ s * torusCosCoeff a.val k r)
      (fun k ↦ (1 + torusFreqSq k) ^ s * torusSinCoeff a.val k r)
      (fun k ↦ by simp [torusFreqSq_neg, torusCosCoeff_neg])
      (fun k ↦ by simp [torusFreqSq_neg, torusSinCoeff_neg]) n
  have hU_coeff (n : Fin d → ℤ) (r : Fin d_a) :
      torusCosCoeff U n r = (if n ∈ torusModeBox d M then torusCosCoeff wi.val n r else 0) ∧
        torusSinCoeff U n r = (if n ∈ torusModeBox d M then torusSinCoeff wi.val n r else 0) := by
    let pr : EuclideanSpace ℝ (Fin d_a) →L[ℝ] ℝ := EuclideanSpace.proj r
    have hcos_u : torusCosCoeff U n r = torusCosCoeff (dirModeField M wi r) n :=
      (congrArg (fun v : EuclideanSpace ℝ (Fin d_a) ↦ v r)
        (torusCosCoeff_congr_ae (MemLp.coeFn_toLp hU_lp) n)).trans
        (torusCosCoeff_comp_clm pr (integrable_of_cont hU_cont) n).symm
    have hsin_u : torusSinCoeff U n r = torusSinCoeff (dirModeField M wi r) n :=
      (congrArg (fun v : EuclideanSpace ℝ (Fin d_a) ↦ v r)
        (torusSinCoeff_congr_ae (MemLp.coeFn_toLp hU_lp) n)).trans
        (torusSinCoeff_comp_clm pr (integrable_of_cont hU_cont) n).symm
    rw [hcos_u, hsin_u]
    exact torusCoeff_sum_torusModeBox M (fun k ↦ torusCosCoeff wi.val k r)
      (fun k ↦ torusSinCoeff wi.val k r) (fun k ↦ by simp [torusCosCoeff_neg])
      (fun k ↦ by simp [torusSinCoeff_neg]) n
  rw [← hL2_eq]
  refine (hasSum_inner_torusCoeff P U).unique
    ((PeriodicVectorSobolev.hasSum_inner
      (PeriodicVectorSobolev.boxFourierProj M wi) a).congr_fun fun n ↦ ?_)
  rw [PeriodicVectorSobolev.torusCosCoeff_boxFourierProj,
    PeriodicVectorSobolev.torusSinCoeff_boxFourierProj]
  by_cases hn : n ∈ torusModeBox d M
  · simp only [hn, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      (hP_coeff n _).1, (hP_coeff n _).2, (hU_coeff n _).1, (hU_coeff n _).2]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · simp only [hn, ↓reduceIte, inner_zero_left, add_zero, mul_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, (hU_coeff n _).1, (hU_coeff n _).2, hn]

private theorem continuous_integral_torus {d : ℕ} {X : Type*} [TopologicalSpace X]
    {g : X → UnitAddTorus (Fin d) → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous fun x : X ↦ ∫ y : UnitAddTorus (Fin d), g x y := by
  let I_map : C(UnitAddTorus (Fin d), ℝ) → ℝ := fun f ↦ ∫ y : UnitAddTorus (Fin d), f y
  have hI_lip : LipschitzWith 1 I_map := LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hsub : I_map f₁ - I_map f₂ = ∫ y : UnitAddTorus (Fin d), (f₁ - f₂) y := by
      dsimp only [I_map]
      rw [← integral_sub (integrable_of_cont f₁.continuous) (integrable_of_cont f₂.continuous)]
      rfl
    rw [hsub, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y ↦
      ContinuousMap.norm_coe_le_norm (f₁ - f₂) y)).trans_eq (by simp)
  exact hI_lip.continuous.comp (ContinuousMap.curry ⟨Function.uncurry g, hg⟩).continuous

private def zeroSobolevFNO (σ : ℝ → ℝ) (d d_a d_u : ℕ) (s s' : ℝ) :
    SobolevFNO σ d d_a d_u s s' where
  arch :=
    { latentIn := 0, latentOut := 0
      lift := { weight := 0, bias := 0 }
      chain := FourierChain.single
        { weight := 0, kernel := 0, kernel_memLp := fun i ↦ Fin.elim0 i
          bias := 0, bias_memLp := MemLp.zero }
      proj := { weight := 0, bias := 0 } }
  op := fun _ ↦ 0
  continuous_op := continuous_const
  ae_eq_evalFn := fun _ ↦ by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d_u)) 2
      (volume : Measure (UnitAddTorus (Fin d)))] with x hx
    rw [PeriodicVectorSobolev.val_zero, hx]; ext j
    simp [FourierNeuralOperator.evalFn_apply, NeuralNetwork.AffineLayer.eval_def]

private theorem firstWeightZero_zeroSobolevFNO (σ : ℝ → ℝ) (d d_a d_u : ℕ) (s s' : ℝ) :
    (zeroSobolevFNO σ d d_a d_u s s').arch.FirstWeightZero := by
  rw [FourierNeuralOperator.firstWeightZero_def, zeroSobolevFNO,
    FourierChain.firstWeightZero_single]

private theorem norm_eq_zero_of_channel_zero {d : ℕ} {s' : ℝ}
    (u : PeriodicEuclideanSobolev d s' 0) : ‖u‖ = 0 := by
  have hu : u = 0 := PeriodicVectorSobolev.ext
    (eq_of_torusCoeff_eq (fun _ ↦ by ext j; exact Fin.elim0 j)
      (fun _ ↦ by ext j; exact Fin.elim0 j))
  rw [hu, norm_zero]

private def layer2PreAct {d d_a P : ℕ} {s : ℝ} (σ : ℝ → ℝ) (t₂ h₁ : ℝ) (M : ℕ)
    (wDir : Fin P → PeriodicEuclideanSobolev d s d_a) (θ : Fin P → ℝ) (i : Fin P)
    (a : PeriodicEuclideanSobolev d s d_a) : ℝ :=
  (∑ r : Fin d_a, ∫ y : UnitAddTorus (Fin d),
    bilinearDiff σ t₂ h₁ (inputModeField M a r y) (dirModeField M (wDir i) r y)) + θ i

private theorem continuous_bilinearDiff_pair {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (t₂ h : ℝ) :
    Continuous fun q : ℝ × ℝ ↦ bilinearDiff σ t₂ h q.1 q.2 := by
  have hsc : Continuous σ := hσ.continuous
  simp_rw [bilinearDiff_def]
  exact ((((hsc.comp ((continuous_const.add (continuous_const.mul continuous_fst)).add
      (continuous_const.mul continuous_snd))).sub
    (hsc.comp ((continuous_const.add (continuous_const.mul continuous_fst)).sub
      (continuous_const.mul continuous_snd)))).sub
    (hsc.comp (continuous_const.add (continuous_const.mul continuous_snd)))).add
    (hsc.comp (continuous_const.sub (continuous_const.mul continuous_snd)))).div_const _

private theorem continuous_layer2PreAct {d d_a P : ℕ} {s : ℝ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (t₂ h₁ : ℝ) (M : ℕ)
    (wDir : Fin P → PeriodicEuclideanSobolev d s d_a) (θ : Fin P → ℝ) (i : Fin P) :
    Continuous (layer2PreAct σ t₂ h₁ M wDir θ i) := by
  refine (continuous_finset_sum_fn Finset.univ fun r _ ↦ ?_).add continuous_const
  refine continuous_integral_torus ?_
  have h_in : Continuous fun p : PeriodicEuclideanSobolev d s d_a × UnitAddTorus (Fin d) ↦
      inputModeField M p.1 r p.2 := by
    refine continuous_finset_sum_fn (torusModeBox d M) fun k _ ↦ continuous_const.mul ?_
    have hc_cont : Continuous fun p : PeriodicEuclideanSobolev d s d_a × UnitAddTorus (Fin d) ↦
        torusCosCoeff p.1.val k r := by
      rw [show (fun p : PeriodicEuclideanSobolev d s d_a × UnitAddTorus (Fin d) ↦
            torusCosCoeff p.1.val k r) =
          fun p ↦ (EuclideanSpace.proj r) (PeriodicVectorSobolev.cosCoeffCLM k p.1) from
        funext fun p ↦ by simp [EuclideanSpace.proj]]
      exact (EuclideanSpace.proj r).continuous.comp
        ((PeriodicVectorSobolev.cosCoeffCLM k).continuous.comp continuous_fst)
    have hs_cont : Continuous fun p : PeriodicEuclideanSobolev d s d_a × UnitAddTorus (Fin d) ↦
        torusSinCoeff p.1.val k r := by
      rw [show (fun p : PeriodicEuclideanSobolev d s d_a × UnitAddTorus (Fin d) ↦
            torusSinCoeff p.1.val k r) =
          fun p ↦ (EuclideanSpace.proj r) (PeriodicVectorSobolev.sinCoeffCLM k p.1) from
        funext fun p ↦ by simp [EuclideanSpace.proj]]
      exact (EuclideanSpace.proj r).continuous.comp
        ((PeriodicVectorSobolev.sinCoeffCLM k).continuous.comp continuous_fst)
    exact (hc_cont.mul ((continuous_ϕCos k).comp continuous_snd)).add
      (hs_cont.mul ((continuous_ϕSin k).comp continuous_snd))
  have h_dir : Continuous fun p : PeriodicEuclideanSobolev d s d_a × UnitAddTorus (Fin d) ↦
      dirModeField M (wDir i) r p.2 :=
    (continuous_dirModeField M (wDir i) r).comp continuous_snd
  exact (continuous_bilinearDiff_pair hσ t₂ h₁).comp (h_in.prodMk h_dir)

private abbrev L1Idx (P d_a : ℕ) := Fin P × Fin d_a × Fin 4

private abbrev L3Idx (d N d_u : ℕ) := ModeIdx d N d_u × Fin 4

private def buildLayer1 {d d_a P : ℕ} {s : ℝ} (t₂ h₁ : ℝ) (M : ℕ)
    (wDir : Fin P → PeriodicEuclideanSobolev d s d_a) :
    FourierLayer d d_a (Fintype.card (L1Idx P d_a)) :=
  let e₁ := (Fintype.equivFin (L1Idx P d_a)).symm
  { weight := 0
    kernel := Matrix.of fun m j z ↦
      if j = (e₁ m).2.1 then quadInputScale h₁ (e₁ m).2.2 * dirichletWeightKernel s M z else 0
    kernel_memLp := fun m j ↦ by
      simp only [Matrix.of_apply]
      have hc : Continuous fun z : UnitAddTorus (Fin d) ↦
          if j = (e₁ m).2.1 then
            quadInputScale h₁ (e₁ m).2.2 * dirichletWeightKernel s M z else 0 := by
        split_ifs
        · exact continuous_const.mul (continuous_dirichletWeightKernel s M)
        · exact continuous_const
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact MemLp.of_bound hc.aestronglyMeasurable B
        (Eventually.of_forall fun z ↦ hB z (mem_univ z))
    bias := fun x ↦ WithLp.toLp 2 fun m ↦
      quadBiasShift t₂ h₁ (dirModeField M (wDir (e₁ m).1) (e₁ m).2.1 x) (e₁ m).2.2
    bias_memLp := PeriodicVectorSobolev.memLp_of_continuous_torus <|
      (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun m ↦
        continuous_quadBiasShift t₂ h₁
          (continuous_dirModeField M (wDir (e₁ m).1) (e₁ m).2.1) (e₁ m).2.2 }

private def buildLayer2 {d d_a P : ℕ} (σ : ℝ → ℝ) (t₂ h₁ : ℝ) (θ : Fin P → ℝ) :
    FourierLayer d (Fintype.card (L1Idx P d_a)) P :=
  let e₁ := (Fintype.equivFin (L1Idx P d_a)).symm
  { weight := 0
    kernel := Matrix.of fun i' m _ ↦
      if (e₁ m).1 = i' then quadOutWeight σ t₂ h₁ (e₁ m).2.2 else 0
    kernel_memLp := fun _ _ ↦ memLp_const _
    bias := fun _ ↦ WithLp.toLp 2 θ
    bias_memLp := memLp_const _ }

private def buildLayer3 {d N d_u P : ℕ} (t₂ h₃ : ℝ)
    (A : ModeIdx d N d_u → Fin P → ℝ) :
    FourierLayer d P (Fintype.card (L3Idx d N d_u)) :=
  let e₃ := (Fintype.equivFin (L3Idx d N d_u)).symm
  { weight := Matrix.of fun m i ↦ quadInputScale h₃ (e₃ m).2 * A (e₃ m).1 i
    kernel := 0
    kernel_memLp := fun _ _ ↦ MemLp.zero
    bias := fun x ↦ WithLp.toLp 2 fun m ↦ quadBiasShift t₂ h₃ (modeWave (e₃ m).1 x) (e₃ m).2
    bias_memLp := PeriodicVectorSobolev.memLp_of_continuous_torus <|
      (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun m ↦
        continuous_quadBiasShift t₂ h₃ (continuous_modeWave (e₃ m).1) (e₃ m).2 }

private def buildThreeLayerArch {d d_a d_u P : ℕ} {s : ℝ} (σ : ℝ → ℝ)
    (t₂ h₁ h₃ : ℝ) (M N : ℕ)
    (wDir : Fin P → PeriodicEuclideanSobolev d s d_a) (θ : Fin P → ℝ)
    (A : ModeIdx d N d_u → Fin P → ℝ) :
    FourierNeuralOperator d d_a d_u :=
  let e₃ := (Fintype.equivFin (L3Idx d N d_u)).symm
  { latentIn := d_a
    latentOut := Fintype.card (L3Idx d N d_u)
    lift := { weight := 1, bias := 0 }
    chain := FourierChain.cons (buildLayer1 t₂ h₁ M wDir)
      (FourierChain.cons (buildLayer2 (d := d) (d_a := d_a) σ t₂ h₁ θ)
        (FourierChain.single (buildLayer3 t₂ h₃ A)))
    proj :=
      { weight := Matrix.of fun j m ↦
          if (e₃ m).1.2.2 = j then quadOutWeight σ t₂ h₃ (e₃ m).2 else 0
        bias := 0 } }

private theorem evalFn_buildLayer1 {d d_a P : ℕ} {s : ℝ} (σ : ℝ → ℝ) (t₂ h₁ : ℝ) (M : ℕ)
    (wDir : Fin P → PeriodicEuclideanSobolev d s d_a) (a : PeriodicEuclideanSobolev d s d_a)
    (x : UnitAddTorus (Fin d)) (m : Fin (Fintype.card (L1Idx P d_a))) :
    let e₁ := (Fintype.equivFin (L1Idx P d_a)).symm
    ((buildLayer1 t₂ h₁ M wDir).evalFn σ a.val x) m =
      σ (quadInputScale h₁ (e₁ m).2.2 * inputModeField M a (e₁ m).2.1 x +
        quadBiasShift t₂ h₁ (dirModeField M (wDir (e₁ m).1) (e₁ m).2.1 x) (e₁ m).2.2) := by
  intro e₁
  rw [FourierLayer.evalFn_apply, matrixTorusConv_apply]
  simp only [buildLayer1, Matrix.zero_mulVec, Pi.zero_apply, zero_add, Matrix.of_apply]
  have hconv : (∑ j : Fin d_a, ∫ y : UnitAddTorus (Fin d),
        (if j = (e₁ m).2.1 then
          quadInputScale h₁ (e₁ m).2.2 * dirichletWeightKernel s M (x - y) else 0) *
          a.val y j) =
      quadInputScale h₁ (e₁ m).2.2 * inputModeField M a (e₁ m).2.1 x := by
    rw [Finset.sum_eq_single (e₁ m).2.1 (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    rw [show (fun y : UnitAddTorus (Fin d) ↦
          (quadInputScale h₁ (e₁ m).2.2 * dirichletWeightKernel s M (x - y)) *
            a.val y (e₁ m).2.1) =
        fun y ↦ quadInputScale h₁ (e₁ m).2.2 *
          (dirichletWeightKernel s M (x - y) * a.val y (e₁ m).2.1) by funext y; ring,
      integral_const_mul, integral_dirichletWeightKernel_eq_inputModeField]
  rw [hconv]

private theorem evalFn_buildLayer2 {d d_a P : ℕ} {s : ℝ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (t₂ h₁ : ℝ) (M : ℕ) (wDir : Fin P → PeriodicEuclideanSobolev d s d_a) (θ : Fin P → ℝ)
    (a : PeriodicEuclideanSobolev d s d_a) (x : UnitAddTorus (Fin d)) (i' : Fin P) :
    ((buildLayer2 (d := d) (d_a := d_a) σ t₂ h₁ θ).evalFn σ
      ((buildLayer1 t₂ h₁ M wDir).evalFn σ a.val) x) i' =
      σ (layer2PreAct σ t₂ h₁ M wDir θ i' a) := by
  let e₁ := (Fintype.equivFin (L1Idx P d_a)).symm
  rw [FourierLayer.evalFn_apply, matrixTorusConv_apply]
  simp only [buildLayer2, Matrix.zero_mulVec, Pi.zero_apply, zero_add, Matrix.of_apply]
  congr 1; dsimp only [layer2PreAct]; congr 1
  have hsum_eq : (∑ m : Fin (Fintype.card (L1Idx P d_a)), ∫ y : UnitAddTorus (Fin d),
        (if (e₁ m).1 = i' then quadOutWeight σ t₂ h₁ (e₁ m).2.2 else 0) *
          ((buildLayer1 t₂ h₁ M wDir).evalFn σ a.val y) m) =
      ∑ p : L1Idx P d_a, ∫ y : UnitAddTorus (Fin d),
        (if p.1 = i' then quadOutWeight σ t₂ h₁ p.2.2 else 0) *
          σ (quadInputScale h₁ p.2.2 * inputModeField M a p.2.1 y +
            quadBiasShift t₂ h₁ (dirModeField M (wDir p.1) p.2.1 y) p.2.2) := by
    refine Fintype.sum_equiv e₁ _ _ fun m ↦ ?_
    congr 1; funext y; rw [evalFn_buildLayer1 σ t₂ h₁ M wDir a y m]
  rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_eq_single i'
    (fun i _ hi ↦ by simp [hi]) (fun hi ↦ absurd (Finset.mem_univ i') hi),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hq_int (q : Fin 4) :
      Integrable (fun y : UnitAddTorus (Fin d) ↦
        quadOutWeight σ t₂ h₁ q *
          σ (quadInputScale h₁ q * inputModeField M a r y +
            quadBiasShift t₂ h₁ (dirModeField M (wDir i') r y) q)) volume :=
    integrable_of_cont <| continuous_const.mul <| hσ.continuous.comp <|
      (continuous_const.mul (continuous_inputModeField M a r)).add
        (continuous_quadBiasShift t₂ h₁ (continuous_dirModeField M (wDir i') r) q)
  simp only [↓reduceIte]
  rw [← integral_finsetSum Finset.univ fun q _ ↦ hq_int q]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    sum_quad_eq_bilinearDiff σ t₂ h₁ (inputModeField M a r y) (dirModeField M (wDir i') r y))

private def buildThreeLayerOp {d d_a d_u P : ℕ} {s s' : ℝ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (t₂ h₁ h₃ : ℝ) (M N : ℕ)
    (wDir : Fin P → PeriodicEuclideanSobolev d s d_a) (θ : Fin P → ℝ)
    (A : ModeIdx d N d_u → Fin P → ℝ) (a : PeriodicEuclideanSobolev d s d_a) :
    PeriodicEuclideanSobolev d s' d_u :=
  ∑ μ : ModeIdx d N d_u,
    PeriodicVectorSobolev.ofSmooth s'
      (fun x ↦ bilinearDiff σ t₂ h₃
        (∑ i : Fin P, A μ i * σ (layer2PreAct σ t₂ h₁ M wDir θ i a)) (modeWave μ x) •
        EuclideanSpace.single μ.2.2 (1 : ℝ))
      (contDiff_bilinearDiff_smul hσ t₂ h₃
        (∑ i : Fin P, A μ i * σ (layer2PreAct σ t₂ h₁ M wDir θ i a))
        (contDiff_modeWave_coe μ) _)

private def buildThreeLayerFNO {d d_a d_u P : ℕ} {s s' : ℝ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (t₂ h₁ h₃ : ℝ) (M N : ℕ)
    (wDir : Fin P → PeriodicEuclideanSobolev d s d_a) (θ : Fin P → ℝ)
    (A : ModeIdx d N d_u → Fin P → ℝ) :
    SobolevFNO σ d d_a d_u s s' where
  arch := buildThreeLayerArch σ t₂ h₁ h₃ M N wDir θ A
  op := buildThreeLayerOp hσ t₂ h₁ h₃ M N wDir θ A
  continuous_op := by
    let ζ : ModeIdx d N d_u → PeriodicEuclideanSobolev d s d_a → ℝ :=
      fun μ a ↦ ∑ i : Fin P, A μ i * σ (layer2PreAct σ t₂ h₁ M wDir θ i a)
    have hζ_cont (μ : ModeIdx d N d_u) : Continuous (ζ μ) :=
      continuous_finset_sum_fn Finset.univ fun i _ ↦
        continuous_const.mul (hσ.continuous.comp (continuous_layer2PreAct hσ t₂ h₁ M wDir θ i))
    refine continuous_finset_sum_fn Finset.univ fun μ _ ↦ ?_
    let v₀ : EuclideanSpace ℝ (Fin d_u) := EuclideanSpace.single μ.2.2 (1 : ℝ)
    have hbias_cd (q : Fin 4) :
        ContDiff ℝ ∞ fun x : Fin d → ℝ ↦
          quadBiasShift t₂ h₃ (modeWave μ (fun i ↦ (x i : UnitAddCircle))) q :=
      contDiff_quadBiasShift t₂ h₃ (contDiff_modeWave_coe μ) q
    let term (q : Fin 4) (a : PeriodicEuclideanSobolev d s d_a) :
        PeriodicEuclideanSobolev d s' d_u :=
      PeriodicVectorSobolev.ofSmooth s'
        (fun x ↦ σ (quadInputScale h₃ q * ζ μ a + quadBiasShift t₂ h₃ (modeWave μ x) q) • v₀)
        ((hσ.comp (contDiff_const.add (hbias_cd q))).smul contDiff_const)
    have hdecomp (a : PeriodicEuclideanSobolev d s d_a) :
        PeriodicVectorSobolev.ofSmooth s'
            (fun x ↦ bilinearDiff σ t₂ h₃ (ζ μ a) (modeWave μ x) • v₀)
            (contDiff_bilinearDiff_smul hσ t₂ h₃ (ζ μ a) (contDiff_modeWave_coe μ) v₀) =
          ∑ q : Fin 4, quadOutWeight σ t₂ h₃ q • term q a := by
      apply PeriodicVectorSobolev.ext; apply Lp.ext_iff.2
      have hrhs_ae := coeFn_finset_sum_sobolev Finset.univ
        (fun q : Fin 4 ↦ quadOutWeight σ t₂ h₃ q • term q a)
        (fun q x ↦ quadOutWeight σ t₂ h₃ q •
          (σ (quadInputScale h₃ q * ζ μ a + quadBiasShift t₂ h₃ (modeWave μ x) q) • v₀))
        fun q _ ↦ by
          filter_upwards [Lp.coeFn_smul (quadOutWeight σ t₂ h₃ q) (term q a).val,
            PeriodicVectorSobolev.coeFn_ofSmooth s'
              (fun x ↦ σ (quadInputScale h₃ q * ζ μ a +
                quadBiasShift t₂ h₃ (modeWave μ x) q) • v₀)
              ((hσ.comp (contDiff_const.add (hbias_cd q))).smul contDiff_const)] with x hs ho
          rw [PeriodicVectorSobolev.val_smul, hs, Pi.smul_apply, ho]
      filter_upwards [PeriodicVectorSobolev.coeFn_ofSmooth s'
          (fun x ↦ bilinearDiff σ t₂ h₃ (ζ μ a) (modeWave μ x) • v₀)
          (contDiff_bilinearDiff_smul hσ t₂ h₃ (ζ μ a) (contDiff_modeWave_coe μ) v₀),
        hrhs_ae] with x hlhs hrhs
      rw [hlhs, hrhs, ← sum_quad_eq_bilinearDiff σ t₂ h₃ (ζ μ a) (modeWave μ x)]
      simp [smul_smul, Finset.sum_smul]
    rw [show (fun a ↦ PeriodicVectorSobolev.ofSmooth s'
          (fun x ↦ bilinearDiff σ t₂ h₃ (ζ μ a) (modeWave μ x) • v₀)
          (contDiff_bilinearDiff_smul hσ t₂ h₃ (ζ μ a) (contDiff_modeWave_coe μ) v₀)) =
        fun a ↦ ∑ q : Fin 4, quadOutWeight σ t₂ h₃ q • term q a from funext hdecomp]
    refine continuous_finset_sum_fn Finset.univ fun q _ ↦ ?_
    exact ((continuous_ofSmooth_comp_add_bias hσ s' (hbias_cd q) v₀).comp
      (continuous_const.mul (hζ_cont μ))).const_smul (quadOutWeight σ t₂ h₃ q)
  ae_eq_evalFn := fun a ↦ by
    let e₃ := (Fintype.equivFin (L3Idx d N d_u)).symm
    let ζ : ModeIdx d N d_u → ℝ :=
      fun μ ↦ ∑ i : Fin P, A μ i * σ (layer2PreAct σ t₂ h₁ M wDir θ i a)
    let v₂ := (buildLayer2 (d := d) (d_a := d_a) σ t₂ h₁ θ).evalFn σ
      ((buildLayer1 t₂ h₁ M wDir).evalFn σ a.val)
    have hlift : (buildThreeLayerArch σ t₂ h₁ h₃ M N wDir θ A).liftFn a.val = a.val := by
      ext x j
      simp [buildThreeLayerArch, FourierNeuralOperator.liftFn_apply,
        NeuralNetwork.AffineLayer.eval_def]
    have hl3 (x : UnitAddTorus (Fin d)) (m : Fin (Fintype.card (L3Idx d N d_u))) :
        ((buildLayer3 t₂ h₃ A).evalFn σ v₂ x) m =
          σ (quadInputScale h₃ (e₃ m).2 * ζ (e₃ m).1 +
            quadBiasShift t₂ h₃ (modeWave (e₃ m).1 x) (e₃ m).2) := by
      rw [FourierLayer.evalFn_apply]
      simp only [buildLayer3, matrixTorusConv_zero_left, PiLp.zero_apply, add_zero]
      have hmv : (Matrix.mulVec (Matrix.of fun m' i ↦ quadInputScale h₃ (e₃ m').2 * A (e₃ m').1 i)
            (WithLp.ofLp (v₂ x))) m = quadInputScale h₃ (e₃ m).2 * ζ (e₃ m).1 := by
        simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, ζ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (WithLp.ofLp (v₂ x)) i = (v₂ x) i from rfl,
          evalFn_buildLayer2 hσ t₂ h₁ M wDir θ a x i, mul_assoc]
      rw [hmv]
    have heval_pt (x : UnitAddTorus (Fin d)) :
        (buildThreeLayerArch σ t₂ h₁ h₃ M N wDir θ A).evalFn σ a.val x =
          ∑ μ : ModeIdx d N d_u,
            bilinearDiff σ t₂ h₃ (ζ μ) (modeWave μ x) • EuclideanSpace.single μ.2.2 (1 : ℝ) := by
      ext j
      rw [FourierNeuralOperator.evalFn_apply, hlift]
      simp only [buildThreeLayerArch, FourierChain.evalFn_cons, FourierChain.evalFn_single,
        NeuralNetwork.AffineLayer.eval_def, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec,
        Matrix.of_apply, dotProduct, piLp_finset_sum_apply]
      have hsum_e3 : (∑ m : Fin (Fintype.card (L3Idx d N d_u)),
            (if (e₃ m).1.2.2 = j then quadOutWeight σ t₂ h₃ (e₃ m).2 else 0) *
              (WithLp.ofLp ((buildLayer3 t₂ h₃ A).evalFn σ v₂ x)) m) =
          ∑ p : L3Idx d N d_u, (if p.1.2.2 = j then quadOutWeight σ t₂ h₃ p.2 else 0) *
            σ (quadInputScale h₃ p.2 * ζ p.1 + quadBiasShift t₂ h₃ (modeWave p.1 x) p.2) := by
        refine Fintype.sum_equiv e₃ _ _ fun m ↦ ?_
        congr 1; exact hl3 x m
      change (∑ m : Fin (Fintype.card (L3Idx d N d_u)),
          (if (e₃ m).1.2.2 = j then quadOutWeight σ t₂ h₃ (e₃ m).2 else 0) *
            (WithLp.ofLp ((buildLayer3 t₂ h₃ A).evalFn σ v₂ x)) m) = _
      rw [hsum_e3, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      by_cases hμ : μ.2.2 = j
      · simp only [hμ, ↓reduceIte, sum_quad_eq_bilinearDiff, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply, mul_one]
      · have hne : j ≠ μ.2.2 := fun he ↦ hμ he.symm
        simp [hμ, hne, EuclideanSpace.single]
    dsimp only [buildThreeLayerOp]
    filter_upwards [coeFn_finset_sum_sobolev Finset.univ
      (fun μ : ModeIdx d N d_u ↦ PeriodicVectorSobolev.ofSmooth s'
        (fun x ↦ bilinearDiff σ t₂ h₃ (ζ μ) (modeWave μ x) • EuclideanSpace.single μ.2.2 (1 : ℝ))
        (contDiff_bilinearDiff_smul hσ t₂ h₃ (ζ μ) (contDiff_modeWave_coe μ) _))
      (fun μ x ↦ bilinearDiff σ t₂ h₃ (ζ μ) (modeWave μ x) • EuclideanSpace.single μ.2.2 (1 : ℝ))
      fun μ _ ↦ PeriodicVectorSobolev.coeFn_ofSmooth s' _ _] with x hx
    exact hx.trans (heval_pt x).symm

private theorem firstWeightZero_buildThreeLayerFNO {d d_a d_u P : ℕ} {s s' : ℝ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (t₂ h₁ h₃ : ℝ) (M N : ℕ)
    (wDir : Fin P → PeriodicEuclideanSobolev d s d_a) (θ : Fin P → ℝ)
    (A : ModeIdx d N d_u → Fin P → ℝ) :
    (buildThreeLayerFNO (d_u := d_u) (s' := s') hσ t₂ h₁ h₃ M N wDir θ A).arch.FirstWeightZero :=
  by simp [FourierNeuralOperator.firstWeightZero_def, buildThreeLayerFNO, buildThreeLayerArch,
       buildLayer1]

/-! ### 4. Four-Stage Error Budget and Universal Approximation Theorems -/

private theorem norm_sub_four_lt {E : Type*} [SeminormedAddCommGroup E]
    {u₀ u₁ u₂ u₃ u₄ : E} {ε : ℝ}
    (h₁ : ‖u₀ - u₁‖ < ε / 4) (h₂ : ‖u₁ - u₂‖ < ε / 4)
    (h₃ : ‖u₂ - u₃‖ < ε / 4) (h₄ : ‖u₃ - u₄‖ < ε / 4) :
    ‖u₀ - u₄‖ < ε := by
  have heq : u₀ - u₄ = (u₀ - u₁) + (u₁ - u₂) + (u₂ - u₃) + (u₃ - u₄) := by abel
  rw [heq]
  have ht1 := norm_add_le ((u₀ - u₁) + (u₁ - u₂) + (u₂ - u₃)) (u₃ - u₄)
  have ht2 := norm_add_le ((u₀ - u₁) + (u₁ - u₂)) (u₂ - u₃)
  have ht3 := norm_add_le (u₀ - u₁) (u₁ - u₂)
  linarith

private theorem norm_sum_modeBasis_sub_lt {d N m : ℕ} {s' : ℝ} {α β : ModeIdx d N m → ℝ}
    {ε_part : ℝ} (hε : 0 < ε_part)
    (hpt : ∀ μ : ModeIdx d N m,
      |α μ - β μ| ≤ ε_part / (1 + ∑ ν : ModeIdx d N m, ‖modeBasis s' ν‖)) :
    ‖(∑ μ : ModeIdx d N m, α μ • modeBasis s' μ) -
        (∑ μ : ModeIdx d N m, β μ • modeBasis s' μ)‖ < ε_part := by
  let S : ℝ := ∑ ν : ModeIdx d N m, ‖modeBasis s' ν‖
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h1S_pos : 0 < 1 + S := by linarith
  rw [← Finset.sum_sub_distrib, show (∑ μ : ModeIdx d N m, (α μ • modeBasis s' μ -
        β μ • modeBasis s' μ)) = ∑ μ : ModeIdx d N m, (α μ - β μ) • modeBasis s' μ from
      Finset.sum_congr rfl fun μ _ ↦ (sub_smul (α μ) (β μ) _).symm]
  have hle : ‖∑ μ : ModeIdx d N m, (α μ - β μ) • modeBasis s' μ‖ ≤ (ε_part / (1 + S)) * S := by
    calc
      ‖∑ μ : ModeIdx d N m, (α μ - β μ) • modeBasis s' μ‖
          ≤ ∑ μ : ModeIdx d N m, ‖(α μ - β μ) • modeBasis s' μ‖ := norm_sum_le _ _
      _ = ∑ μ : ModeIdx d N m, |α μ - β μ| * ‖modeBasis s' μ‖ :=
            Finset.sum_congr rfl fun μ _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ μ : ModeIdx d N m, (ε_part / (1 + S)) * ‖modeBasis s' μ‖ :=
            Finset.sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_right (hpt μ) (norm_nonneg _)
      _ = (ε_part / (1 + S)) * S := (Finset.mul_sum Finset.univ _ _).symm
  exact hle.trans_lt (by
    have hlt : (ε_part / (1 + S)) * S < (ε_part / (1 + S)) * (1 + S) :=
      mul_lt_mul_of_pos_left (by linarith) (div_pos hε h1S_pos)
    rwa [div_mul_cancel₀ _ h1S_pos.ne'] at hlt)

/-- **Universal Approximation Theorem for Multi-Layer Fourier Neural Operators (`ContinuousOn`
formulation)**: for every `C^∞` activation `σ : ℝ → ℝ` that does not coincide globally on `ℝ` with
any polynomial, every dimension `d : ℕ`, channel counts `d_a, d_u : ℕ`, Sobolev orders `0 ≤ s` and
`s' : ℝ`, compact subset `K ⊆ PeriodicEuclideanSobolev d s d_a`, operator
`G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u` continuous on `K`, and
tolerance `ε > 0`, there exists a bundled `SobolevFNO` with vanishing first local weight
(`FirstWeightZero`) satisfying `‖G a - F.op a‖ < ε` for all `a ∈ K`. -/
theorem SobolevFNO.exists_approx_of_continuousOn
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hnp : ∀ P : Polynomial ℝ, ∃ t : ℝ, σ t ≠ P.eval t)
    {d d_a d_u : ℕ} {s s' : ℝ} (hs : 0 ≤ s)
    {K : Set (PeriodicEuclideanSobolev d s d_a)} (hK : IsCompact K)
    {G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u}
    (hG : ContinuousOn G K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : SobolevFNO σ d d_a d_u s s',
      F.arch.FirstWeightZero ∧ ∀ a ∈ K, ‖G a - F.op a‖ < ε := by
  classical
  by_cases hKne : K.Nonempty
  · rcases Nat.eq_zero_or_pos d_u with rfl | hd_u
    · refine ⟨zeroSobolevFNO σ d d_a 0 s s',
        firstWeightZero_zeroSobolevFNO σ d d_a 0 s s', fun a _ ↦ ?_⟩
      rw [norm_eq_zero_of_channel_zero (G a - (zeroSobolevFNO σ d d_a 0 s s').op a)]
      exact hε
    · obtain ⟨t₂, ht₂⟩ := Real.exists_iteratedDeriv_two_ne_zero_of_contDiff_not_polynomial hσ hnp
      have hTW : PaperLib.Real.IsTauberWiener σ :=
        PaperLib.Real.isTauberWiener_of_contDiff_not_polynomial hσ hnp
      obtain ⟨B₀, hB₀⟩ := hK.isBounded.subset_closedBall (0 : PeriodicEuclideanSobolev d s d_a)
      let B_K : ℝ := max 1 B₀
      have hB_K_pos : 0 < B_K := lt_of_lt_of_le zero_lt_one (le_max_left 1 B₀)
      have hK_norm : ∀ a ∈ K, ‖a‖ ≤ B_K := fun a ha ↦
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hB₀ ha : ‖a‖ ≤ B₀).trans
          (le_max_right 1 B₀)
      have hε4 : 0 < ε / 4 := by positivity
      -- Stage 1: Output frequency truncation N on compact image G '' K
      obtain ⟨N₀, hN₀⟩ := PeriodicVectorSobolev.uniform_approx_boxFourierProj_of_isCompact
        (hK.image_of_continuousOn hG) hε4
      let N : ℕ := max N₀ 1
      have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
      have herr1 : ∀ a ∈ K, ‖G a - PeriodicVectorSobolev.boxFourierProj N (G a)‖ < ε / 4 :=
        fun a ha ↦ by
          rw [norm_sub_rev]
          exact hN₀ N (le_max_left N₀ 1) (G a) ⟨a, ha, rfl⟩
      have hMode_ne : Nonempty (ModeIdx d N d_u) :=
        ⟨(⟨0, zero_mem_torusModeBox hN_pos⟩, true, ⟨0, hd_u⟩)⟩
      let S_basis : ℝ := 1 + ∑ ν : ModeIdx d N d_u, ‖modeBasis s' ν‖
      have hS_basis_pos : 0 < S_basis :=
        lt_of_lt_of_le zero_lt_one
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      -- Stage 2: Tauber-Wiener inner-product ridge approximation of each output mode functional
      let δ₂ : ℝ := (ε / 4) / S_basis
      have hδ₂ : 0 < δ₂ := div_pos hε4 hS_basis_pos
      have htw_each (μ : ModeIdx d N d_u) :
          ∃ (R : ℕ) (_ : 0 < R) (c θ_r : Fin R → ℝ)
            (w_r : Fin R → PeriodicEuclideanSobolev d s d_a),
            ∀ a ∈ K, |modeCoeff μ (G a) - ∑ r : Fin R, c r * σ (⟪w_r r, a⟫_ℝ + θ_r r)| < δ₂ := by
        obtain ⟨R, hR, c, θ_r, w_r, hpt, -, -⟩ :=
          hTW.exists_inner_ridge_approx_of_continuousOn hK
            ((continuous_modeCoeff μ).comp_continuousOn hG) hδ₂
        exact ⟨R, hR, c, θ_r, w_r, hpt⟩
      choose R_μ hR_μ c_tw θ_tw w_tw htw_bound using htw_each
      let FlatIdx := Σ μ : ModeIdx d N d_u, Fin (R_μ μ)
      let P : ℕ := Fintype.card FlatIdx
      let e_P : Fin P ≃ FlatIdx := (Fintype.equivFin FlatIdx).symm
      let wDir : Fin P → PeriodicEuclideanSobolev d s d_a := fun i ↦ w_tw (e_P i).1 (e_P i).2
      let θ : Fin P → ℝ := fun i ↦ θ_tw (e_P i).1 (e_P i).2
      let A : ModeIdx d N d_u → Fin P → ℝ :=
        fun μ i ↦ if (e_P i).1 = μ then c_tw (e_P i).1 (e_P i).2 else 0
      have hflat_eq (μ : ModeIdx d N d_u) (a : PeriodicEuclideanSobolev d s d_a) :
          (∑ i : Fin P, A μ i * σ (⟪wDir i, a⟫_ℝ + θ i)) =
            ∑ r : Fin (R_μ μ), c_tw μ r * σ (⟪w_tw μ r, a⟫_ℝ + θ_tw μ r) := by
        have h1 : (∑ i : Fin P, A μ i * σ (⟪wDir i, a⟫_ℝ + θ i)) =
            ∑ p : FlatIdx,
              (if p.1 = μ then c_tw p.1 p.2 else 0) * σ (⟪w_tw p.1 p.2, a⟫_ℝ + θ_tw p.1 p.2) :=
          Fintype.sum_equiv e_P _ _ fun _ ↦ rfl
        rw [h1, Fintype.sum_sigma, Finset.sum_eq_single μ
          (fun μ' _ hμ' ↦ by simp [hμ']) (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)]
        simp
      have herr2 : ∀ a ∈ K,
          ‖PeriodicVectorSobolev.boxFourierProj N (G a) -
            ∑ μ : ModeIdx d N d_u,
              (∑ i : Fin P, A μ i * σ (⟪wDir i, a⟫_ℝ + θ i)) • modeBasis s' μ‖ < ε / 4 :=
        fun a ha ↦ by
          rw [boxFourierProj_eq_sum_modeBasis N (G a)]
          refine norm_sum_modeBasis_sub_lt hε4 fun μ ↦ ?_
          rw [hflat_eq μ a]; exact (htw_bound μ a ha).le
      -- Stage 3: Input frequency truncation M and Layer-1/2 bilinear gadget step h₁
      let R_in : ℝ := 1 + ∑ i : Fin P, (‖wDir i‖ * B_K + |θ i|)
      have hτ_le : ∀ (i : Fin P), ∀ a ∈ K, |⟪wDir i, a⟫_ℝ + θ i| ≤ R_in := fun i a ha ↦
        ((abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm (wDir i) a).trans
          (mul_le_mul_of_nonneg_left (hK_norm a ha) (norm_nonneg _))) le_rfl)).trans
          ((Finset.single_le_sum (f := fun j : Fin P ↦ ‖wDir j‖ * B_K + |θ j|)
            (fun j _ ↦ add_nonneg (mul_nonneg (norm_nonneg _) hB_K_pos.le) (abs_nonneg _))
            (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
      have hdσ_cont : Continuous (deriv σ) := by
        simpa only [iteratedDeriv_one] using
          (hσ.continuous_iteratedDeriv 1 (by simp : ((1 : ℕ) : ℕ∞ω) ≤ ∞))
      obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (-(R_in + 1)) (R_in + 1)) hdσ_cont.continuousOn
      let L_σ : ℝ := max 0 L₀
      have hL_σ_nn : 0 ≤ L_σ := le_max_left 0 L₀
      have hσ_lip : ∀ {x y : ℝ}, |y| ≤ R_in → |x - y| ≤ 1 → |σ x - σ y| ≤ L_σ * |x - y| :=
        fun {x y} hy hxy ↦ by
          have hx_abs : |x| ≤ R_in + 1 := by linarith [abs_sub_abs_le_abs_sub x y]
          simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
            (fun z _ ↦ hσ.differentiable (by simp) z)
            (fun z hz ↦ (hL₀ z hz).trans (le_max_right 0 L₀))
            (convex_Icc (-(R_in + 1)) (R_in + 1))
            (abs_le.mp (hy.trans (by linarith))) (abs_le.mp hx_abs)
      let S_A : ℝ := 1 + ∑ μ : ModeIdx d N d_u, ∑ i : Fin P, |A μ i|
      have hS_A_pos : 0 < S_A :=
        lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      let η_in : ℝ := min 1 (δ₂ / ((L_σ + 1) * S_A))
      have hη_in_pos : 0 < η_in :=
        lt_min zero_lt_one (div_pos hδ₂ (mul_pos (by linarith) hS_A_pos))
      have hM_each (i : Fin P) :
          ∃ M_i : ℕ, ∀ M ≥ M_i,
            ‖PeriodicVectorSobolev.boxFourierProj M (wDir i) - wDir i‖ < (η_in / 2) / B_K := by
        obtain ⟨M_i, hM_i⟩ := Metric.tendsto_atTop.1
          (PeriodicVectorSobolev.tendsto_boxFourierProj (wDir i))
          ((η_in / 2) / B_K) (div_pos (half_pos hη_in_pos) hB_K_pos)
        exact ⟨M_i, fun M hM ↦ by simpa only [dist_eq_norm] using hM_i M hM⟩
      choose M_of hM_of using hM_each
      let M : ℕ := Finset.univ.sup M_of
      have hM_approx : ∀ (i : Fin P), ∀ a ∈ K,
          |⟪PeriodicVectorSobolev.boxFourierProj M (wDir i), a⟫_ℝ - ⟪wDir i, a⟫_ℝ| < η_in / 2 :=
        fun i a ha ↦ by
          rw [← inner_sub_left]
          have h1 := (abs_real_inner_le_norm
            (PeriodicVectorSobolev.boxFourierProj M (wDir i) - wDir i) a).trans
            (mul_le_mul_of_nonneg_left (hK_norm a ha) (norm_nonneg _))
          have h2 := hM_of i M (Finset.le_sup (f := M_of) (Finset.mem_univ i))
          exact h1.trans_lt (by
            have hlt := mul_lt_mul_of_pos_right h2 hB_K_pos
            rwa [div_mul_cancel₀ _ hB_K_pos.ne'] at hlt)
      let W_M : ℝ := ∑ k ∈ torusModeBox d M, (1 + torusFreqSq k) ^ s
      have hW_M_nn : 0 ≤ W_M :=
        Finset.sum_nonneg fun k _ ↦ (one_add_torusFreqSq_rpow_pos s k).le
      let B_w : ℝ := ∑ i : Fin P, ‖wDir i‖
      have hB_w_nn : 0 ≤ B_w := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      let B₁ : ℝ := 1 + W_M * (2 * B_K) + ((torusModeBox d M).card : ℝ) * (2 * B_w)
      have h_in_le : ∀ a ∈ K, ∀ (r : Fin d_a) (y : UnitAddTorus (Fin d)),
          |inputModeField M a r y| ≤ B₁ := fun a ha r y ↦ by
        have h1 : |inputModeField M a r y| ≤ W_M * (2 * B_K) :=
          (abs_weighted_modeSum_le hs M (fun k ↦ (1 + torusFreqSq k) ^ s)
            (fun k _ ↦ (one_add_torusFreqSq_rpow_pos s k).le)
            a r y).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK_norm a ha) zero_le_two)
              hW_M_nn)
        dsimp only [B₁]; linarith [mul_nonneg (Nat.cast_nonneg (torusModeBox d M).card)
          (mul_nonneg zero_le_two hB_w_nn)]
      have h_dir_le : ∀ (i : Fin P) (r : Fin d_a) (y : UnitAddTorus (Fin d)),
          |dirModeField M (wDir i) r y| ≤ B₁ := fun i r y ↦ by
        have hwi_le : ‖wDir i‖ ≤ B_w :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (wDir j)) (Finset.mem_univ i)
        have h1 : |dirModeField M (wDir i) r y| ≤ ((torusModeBox d M).card : ℝ) * (2 * B_w) := by
          have hw1 := abs_weighted_modeSum_le hs M (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
            (wDir i) r y
          simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hw1
          exact hw1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hwi_le zero_le_two) (Nat.cast_nonneg _))
        dsimp only [B₁]; linarith [mul_nonneg hW_M_nn (mul_nonneg zero_le_two hB_K_pos.le)]
      obtain ⟨h₁_0, hh₁_0, hh₁_bound⟩ := exists_abs_bilinearDiff_sub_lt hσ ht₂ B₁
        (ε := (η_in / 2) / ((d_a : ℝ) + 1)) (div_pos (half_pos hη_in_pos) (by positivity))
      let h₁ : ℝ := h₁_0 / 2
      have hh₁_mem : h₁ ∈ Set.Ioo 0 h₁_0 := ⟨half_pos hh₁_0, half_lt_self hh₁_0⟩
      have hξ_close : ∀ (i : Fin P), ∀ a ∈ K,
          |layer2PreAct σ t₂ h₁ M wDir θ i a - (⟪wDir i, a⟫_ℝ + θ i)| < η_in := fun i a ha ↦ by
        have hstep_b : |layer2PreAct σ t₂ h₁ M wDir θ i a -
            (⟪PeriodicVectorSobolev.boxFourierProj M (wDir i), a⟫_ℝ + θ i)| < η_in / 2 := by
          dsimp only [layer2PreAct]
          rw [add_sub_add_right_eq_sub,
            ← sum_integral_inputModeField_mul_dirModeField M a (wDir i),
            ← Finset.sum_sub_distrib]
          have hr_le (r : Fin d_a) :
              |(∫ y : UnitAddTorus (Fin d),
                  bilinearDiff σ t₂ h₁ (inputModeField M a r y) (dirModeField M (wDir i) r y)) -
                ∫ y : UnitAddTorus (Fin d),
                  inputModeField M a r y * dirModeField M (wDir i) r y| ≤
                (η_in / 2) / ((d_a : ℝ) + 1) := by
            have hi1 : Integrable (fun y : UnitAddTorus (Fin d) ↦
                bilinearDiff σ t₂ h₁ (inputModeField M a r y) (dirModeField M (wDir i) r y))
                volume :=
              integrable_of_cont <| (continuous_bilinearDiff_pair hσ t₂ h₁).comp <|
                (continuous_inputModeField M a r).prodMk (continuous_dirModeField M (wDir i) r)
            have hi2 : Integrable (fun y : UnitAddTorus (Fin d) ↦
                inputModeField M a r y * dirModeField M (wDir i) r y) volume :=
              integrable_of_cont <|
                (continuous_inputModeField M a r).mul (continuous_dirModeField M (wDir i) r)
            rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
            exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs]
              exact (hh₁_bound h₁ hh₁_mem _ _ (h_in_le a ha r y) (h_dir_le i r y)).le)).trans_eq
              (by simp)
          have hsum_le :=
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hr_le r)).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
          have hd_pos : (0 : ℝ) < (d_a : ℝ) + 1 := by positivity
          have hlt := mul_lt_mul_of_pos_right (lt_add_one (d_a : ℝ))
            (div_pos (half_pos hη_in_pos) hd_pos)
          rw [mul_div_cancel₀ _ hd_pos.ne'] at hlt
          exact hsum_le.trans_lt hlt
        have hstep_a : |(⟪PeriodicVectorSobolev.boxFourierProj M (wDir i), a⟫_ℝ + θ i) -
            (⟪wDir i, a⟫_ℝ + θ i)| < η_in / 2 := by
          rw [add_sub_add_right_eq_sub]; exact hM_approx i a ha
        have htri := abs_sub_le (layer2PreAct σ t₂ h₁ M wDir θ i a)
          (⟪PeriodicVectorSobolev.boxFourierProj M (wDir i), a⟫_ℝ + θ i) (⟪wDir i, a⟫_ℝ + θ i)
        linarith
      let ζ : ModeIdx d N d_u → PeriodicEuclideanSobolev d s d_a → ℝ :=
        fun μ a ↦ ∑ i : Fin P, A μ i * σ (layer2PreAct σ t₂ h₁ M wDir θ i a)
      have herr3 : ∀ a ∈ K,
          ‖(∑ μ : ModeIdx d N d_u,
              (∑ i : Fin P, A μ i * σ (⟪wDir i, a⟫_ℝ + θ i)) • modeBasis s' μ) -
            (∑ μ : ModeIdx d N d_u, ζ μ a • modeBasis s' μ)‖ < ε / 4 := fun a ha ↦ by
        refine norm_sum_modeBasis_sub_lt hε4 fun μ ↦ ?_
        rw [abs_sub_comm]; dsimp only [ζ]; rw [← Finset.sum_sub_distrib]
        have hA_le : (∑ i : Fin P, |A μ i|) ≤ S_A :=
          (Finset.single_le_sum (f := fun ν : ModeIdx d N d_u ↦ ∑ i : Fin P, |A ν i|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ μ)).trans (le_add_of_nonneg_left zero_le_one)
        have hpt_i (i : Fin P) :
            |A μ i * σ (layer2PreAct σ t₂ h₁ M wDir θ i a) -
                A μ i * σ (⟪wDir i, a⟫_ℝ + θ i)| ≤ |A μ i| * (L_σ * η_in) := by
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hcl := (hξ_close i a ha).le
          exact (hσ_lip (hτ_le i a ha) (hcl.trans (min_le_left _ _))).trans
            (mul_le_mul_of_nonneg_left hcl hL_σ_nn)
        calc
          |∑ i : Fin P, (A μ i * σ (layer2PreAct σ t₂ h₁ M wDir θ i a) -
              A μ i * σ (⟪wDir i, a⟫_ℝ + θ i))|
              ≤ (∑ i : Fin P, |A μ i|) * (L_σ * η_in) :=
                ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ ↦ hpt_i i)).trans_eq (Finset.sum_mul _ _ _).symm
          _ ≤ S_A * ((L_σ + 1) * η_in) :=
                mul_le_mul hA_le (mul_le_mul_of_nonneg_right (by linarith) hη_in_pos.le)
                  (mul_nonneg hL_σ_nn hη_in_pos.le) hS_A_pos.le
          _ = ((L_σ + 1) * S_A) * η_in := by ring
          _ ≤ ((L_σ + 1) * S_A) * (δ₂ / ((L_σ + 1) * S_A)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _)
                  (mul_nonneg (by linarith) hS_A_pos.le)
          _ = δ₂ := mul_div_cancel₀ _ (mul_pos (by linarith) hS_A_pos).ne'
      -- Stage 4: Layer-3 + Q carrier-wave modulation step h₃ in H^{s'}
      have hζ_cont (μ : ModeIdx d N d_u) : Continuous (ζ μ) :=
        continuous_finset_sum_fn Finset.univ fun i _ ↦
          continuous_const.mul (hσ.continuous.comp (continuous_layer2PreAct hσ t₂ h₁ M wDir θ i))
      have hζ_bdd (μ : ModeIdx d N d_u) : ∃ B_μ : ℝ, 0 ≤ B_μ ∧ ∀ a ∈ K, |ζ μ a| ≤ B_μ := by
        obtain ⟨B_μ, hB_μ⟩ := hK.exists_bound_of_continuousOn (hζ_cont μ).continuousOn
        exact ⟨max 0 B_μ, le_max_left 0 B_μ, fun a ha ↦
          (Real.norm_eq_abs _ ▸ hB_μ a ha).trans (le_max_right 0 B_μ)⟩
      choose B_of hB_of_nn hB_of using hζ_bdd
      let B₃ : ℝ := ∑ μ : ModeIdx d N d_u, B_of μ
      have hζ_le_B₃ : ∀ (μ : ModeIdx d N d_u), ∀ a ∈ K, |ζ μ a| ≤ B₃ := fun μ a ha ↦
        (hB_of μ a ha).trans (Finset.single_le_sum (fun ν _ ↦ hB_of_nn ν) (Finset.mem_univ μ))
      let C_mode : ℝ := (Fintype.card (ModeIdx d N d_u) : ℝ)
      have hC_mode_pos : 0 < C_mode := Nat.cast_pos.mpr Fintype.card_pos
      let δ₄ : ℝ := (ε / 4) / C_mode
      have hh₃_each (μ : ModeIdx d N d_u) :=
        exists_sobolev_norm_bilinearDiff_sub_lt hσ ht₂ s' (contDiff_modeWave_coe μ)
          (EuclideanSpace.single μ.2.2 (1 : ℝ)) B₃ (div_pos hε4 hC_mode_pos)
      choose h₀_of hh₀_of hh₃_bound using hh₃_each
      let h₃_sup : ℝ := Finset.univ.inf' Finset.univ_nonempty h₀_of
      have hh₃_sup_pos : 0 < h₃_sup :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun μ _ ↦ hh₀_of μ
      let h₃ : ℝ := h₃_sup / 2
      let F : SobolevFNO σ d d_a d_u s s' := buildThreeLayerFNO hσ t₂ h₁ h₃ M N wDir θ A
      let term₃ (μ : ModeIdx d N d_u) (a : PeriodicEuclideanSobolev d s d_a) :=
        PeriodicVectorSobolev.ofSmooth s'
          (fun x ↦ bilinearDiff σ t₂ h₃ (ζ μ a) (modeWave μ x) •
            EuclideanSpace.single μ.2.2 (1 : ℝ))
          (contDiff_bilinearDiff_smul hσ t₂ h₃ (ζ μ a) (contDiff_modeWave_coe μ) _)
      have herr4 : ∀ a ∈ K,
          ‖(∑ μ : ModeIdx d N d_u, ζ μ a • modeBasis s' μ) - F.op a‖ < ε / 4 := fun a ha ↦ by
        rw [norm_sub_rev]
        change ‖(∑ μ : ModeIdx d N d_u, term₃ μ a) -
          ∑ μ : ModeIdx d N d_u, ζ μ a • modeBasis s' μ‖ < ε / 4
        rw [← Finset.sum_sub_distrib]
        have hle := norm_sum_le (Finset.univ : Finset (ModeIdx d N d_u)) fun μ ↦
          term₃ μ a - ζ μ a • modeBasis s' μ
        have hsum_lt :
            (∑ μ : ModeIdx d N d_u, ‖term₃ μ a - ζ μ a • modeBasis s' μ‖) <
              ∑ _μ : ModeIdx d N d_u, δ₄ :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun μ _ ↦
            hh₃_bound μ h₃ ⟨half_pos hh₃_sup_pos, (half_lt_self hh₃_sup_pos).trans_le
              (Finset.inf'_le h₀_of (Finset.mem_univ μ))⟩ (ζ μ a) (hζ_le_B₃ μ a ha)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ (ε / 4) hC_mode_pos.ne'] at hsum_lt
        exact hle.trans_lt hsum_lt
      exact ⟨F, firstWeightZero_buildThreeLayerFNO hσ t₂ h₁ h₃ M N wDir θ A,
        fun a ha ↦ norm_sub_four_lt (herr1 a ha) (herr2 a ha) (herr3 a ha) (herr4 a ha)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨zeroSobolevFNO σ d d_a d_u s s',
      firstWeightZero_zeroSobolevFNO σ d d_a d_u s s',
      fun a ha ↦ False.elim (by simp [hKne] at ha)⟩

/-- **Universal Approximation Theorem for Multi-Layer Fourier Neural Operators (`Continuous`
formulation)**: every globally continuous nonlinear operator
`G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u` (`0 ≤ s`, `s' : ℝ`) is
uniformly approximated to arbitrary accuracy `ε > 0` on every compact set `K` by a bundled
`SobolevFNO` with vanishing first local weight (`FirstWeightZero`). -/
theorem SobolevFNO.exists_approx
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hnp : ∀ P : Polynomial ℝ, ∃ t : ℝ, σ t ≠ P.eval t)
    {d d_a d_u : ℕ} {s s' : ℝ} (hs : 0 ≤ s)
    {K : Set (PeriodicEuclideanSobolev d s d_a)} (hK : IsCompact K)
    {G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u}
    (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : SobolevFNO σ d d_a d_u s s',
      F.arch.FirstWeightZero ∧ ∀ a ∈ K, ‖G a - F.op a‖ < ε :=
  exists_approx_of_continuousOn hσ hnp hs hK hG.continuousOn hε

/-- **GELU Universal Approximation Theorem for Multi-Layer Fourier Neural Operators
(`ContinuousOn` formulation)**: specialization of `SobolevFNO.exists_approx_of_continuousOn` to
the Gaussian error linear unit `Real.gelu`. -/
theorem SobolevFNO.exists_gelu_approx_of_continuousOn
    {d d_a d_u : ℕ} {s s' : ℝ} (hs : 0 ≤ s)
    {K : Set (PeriodicEuclideanSobolev d s d_a)} (hK : IsCompact K)
    {G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u}
    (hG : ContinuousOn G K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : SobolevFNO Real.gelu d d_a d_u s s',
      F.arch.FirstWeightZero ∧ ∀ a ∈ K, ‖G a - F.op a‖ < ε :=
  exists_approx_of_continuousOn Real.contDiff_gelu
    (fun P ↦ by
      by_contra hP; push Not at hP
      exact Real.not_exists_polynomial_gelu ⟨P, hP⟩)
    hs hK hG hε

/-- **GELU Universal Approximation Theorem for Multi-Layer Fourier Neural Operators (`Continuous`
formulation)**: specialization of `SobolevFNO.exists_approx` to `Real.gelu`. -/
theorem SobolevFNO.exists_gelu_approx
    {d d_a d_u : ℕ} {s s' : ℝ} (hs : 0 ≤ s)
    {K : Set (PeriodicEuclideanSobolev d s d_a)} (hK : IsCompact K)
    {G : PeriodicEuclideanSobolev d s d_a → PeriodicEuclideanSobolev d s' d_u}
    (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : SobolevFNO Real.gelu d d_a d_u s s',
      F.arch.FirstWeightZero ∧ ∀ a ∈ K, ‖G a - F.op a‖ < ε :=
  exists_gelu_approx_of_continuousOn hs hK hG.continuousOn hε

end UnitAddTorus
