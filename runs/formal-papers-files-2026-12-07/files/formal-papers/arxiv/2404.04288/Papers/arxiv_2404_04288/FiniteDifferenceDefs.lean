module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "On the convergence of Newton
   series and the asymptotics of finite differences", arXiv:2404.04288,
   https://arxiv.org/abs/2404.04288. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Defs.Filter
public import PaperLib.Analysis.LaplaceTransform.EulerBinomialAcceleration

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Monoid

/-!
# Finite Differences, Newton Series, Cosets, and Exponential-Polynomial Asymptotics

Defines the forward, backward, and central finite difference operators of step $h \in \mathbb{R}$,
Newton series terms and convergence, arithmetic cosets $a + b\mathbb{Z}$, and Euler series
transformations, and establishes discrete Leibniz identities and exponential-polynomial finite
difference asymptotics used across the Laplace and Fourier sections.

## Main declarations

- `Papers.arxiv_2404_04288.forwardDiff`, `Papers.arxiv_2404_04288.backwardDiff`,
  `Papers.arxiv_2404_04288.centralDiff`: $n$-th order forward, backward, and central finite
  differences.
- `Papers.arxiv_2404_04288.newtonSeriesTerm`, `Papers.arxiv_2404_04288.HasNewtonSeries`:
  Newton series terms $\binom{z - z_0}{k} \Delta^k[f](z_0)$ and convergence to $f(z)$.
- `Papers.arxiv_2404_04288.addZCoset`: arithmetic coset $a + b\mathbb{Z} \subseteq \mathbb{C}$.
- `Papers.arxiv_2404_04288.eulerTransformTerm`,
  `Papers.arxiv_2404_04288.HasEulerTransform`: Euler transformation of an alternating series.
- `Papers.arxiv_2404_04288.forwardDiff_leibniz`,
  `Papers.arxiv_2404_04288.forwardDiff_poly_eq_zero`,
  `Papers.arxiv_2404_04288.tendsto_forwardDiff_poly_mul_cexp_zero`,
  `Papers.arxiv_2404_04288.forwardDiff_poly_mul_cexp_isLittleO`,
  `Papers.arxiv_2404_04288.centralDiff_poly_mul_cexp_isLittleO`: discrete Leibniz rule and
  asymptotics of finite differences of $z \mapsto P(z) e^{\lambda z}$.

## Source correspondence

In `manuscript.tex`:
- Section 1 (`manuscript.tex:118-124`): `forwardDiff`, `backwardDiff`, `centralDiff`.
- Definition 1 (`manuscript.tex:135-140`): `newtonSeriesTerm`, `HasNewtonSeries`.
- Definition 5 (`manuscript.tex:443-448`): `addZCoset`.
- Definition 6 (`manuscript.tex:656-661`): `eulerTransformTerm`, `HasEulerTransform`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04288

open Complex Filter Finset Asymptotics
open scoped fwdDiff Topology

/-! ### Finite difference operators -/

/-- Forward difference $\Delta_h^n[f](z) = \sum_{k=0}^n \binom{n}{k} f(z + kh) (-1)^{n-k}$,
defined as the $n$-fold iterate of `fwdDiff (h : ℂ)`. -/
noncomputable def forwardDiff (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Δ_[(h : ℂ)]^[n] f) z

/-- Unfolding lemma for `forwardDiff`. -/
lemma forwardDiff_def (h : ℝ) (n : ℕ) (f : ℂ → ℂ) :
    forwardDiff h n f = (Δ_[(h : ℂ)]^[n] f) := (rfl)

/-- Pointwise evaluation of `forwardDiff` in terms of `fwdDiff`. -/
@[grind =] lemma forwardDiff_apply (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    forwardDiff h n f z = (Δ_[(h : ℂ)]^[n] f) z := (rfl)

/-- Closed-form binomial sum for `forwardDiff`. -/
theorem forwardDiff_eq_sum (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    forwardDiff h n f z = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * f (z + (k : ℂ) * (h : ℂ)) * (-1 : ℂ) ^ (n - k) := by
  rw [forwardDiff_apply, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

@[simp] lemma forwardDiff_zero (h : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    forwardDiff h 0 f z = f z := by
  simp [forwardDiff_apply]

lemma forwardDiff_succ (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    forwardDiff h (n + 1) f z = forwardDiff h n f (z + (h : ℂ)) - forwardDiff h n f z := by
  rw [forwardDiff_apply, Function.iterate_succ_apply', fwdDiff]
  rfl

lemma forwardDiff_succ_left (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    forwardDiff h (n + 1) f z =
      forwardDiff h n (fun w ↦ f (w + (h : ℂ)) - f w) z := by
  rw [forwardDiff_apply, Function.iterate_succ_apply]
  rfl

@[simp] lemma forwardDiff_add (h : ℝ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    forwardDiff h n (f + g) z = forwardDiff h n f z + forwardDiff h n g z := by
  simp [forwardDiff_apply]

@[simp] lemma forwardDiff_const_mul (h : ℝ) (n : ℕ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    forwardDiff h n (fun w ↦ c * f w) z = c * forwardDiff h n f z := by
  rw [forwardDiff_apply, forwardDiff_apply]
  exact congrFun (fwdDiff_iter_const_smul (h : ℂ) c f n) z

@[simp] lemma forwardDiff_sub (h : ℝ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    forwardDiff h n (f - g) z = forwardDiff h n f z - forwardDiff h n g z := by
  have hsub : f - g = f + fun w ↦ (-1 : ℂ) * g w := by
    ext w; simp [sub_eq_add_neg]
  rw [hsub, forwardDiff_add, forwardDiff_const_mul]
  ring

@[simp] lemma forwardDiff_finset_sum {ι : Type*} (s : Finset ι) (h : ℝ) (n : ℕ)
    (F : ι → ℂ → ℂ) (z : ℂ) :
    forwardDiff h n (fun w ↦ ∑ i ∈ s, F i w) z = ∑ i ∈ s, forwardDiff h n (F i) z := by
  rw [forwardDiff_apply]
  have hsum : (fun w ↦ ∑ i ∈ s, F i w) = ∑ i ∈ s, F i := by
    ext w; simp
  rw [hsum, fwdDiff_iter_finsetSum, Finset.sum_apply]
  rfl

lemma forwardDiff_congr {h : ℝ} {n : ℕ} {f g : ℂ → ℂ} {z : ℂ}
    (hfg : ∀ k ≤ n, f (z + (k : ℂ) * (h : ℂ)) = g (z + (k : ℂ) * (h : ℂ))) :
    forwardDiff h n f z = forwardDiff h n g z := by
  simp_rw [forwardDiff_eq_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hfg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Backward difference $\nabla_h^n[f](z) = \sum_{k=0}^n \binom{n}{k} f(z - kh) (-1)^k$. -/
noncomputable def backwardDiff (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℂ) * f (z - (k : ℂ) * (h : ℂ)) * (-1 : ℂ) ^ k

/-- Unfolding lemma for `backwardDiff`. -/
lemma backwardDiff_def (h : ℝ) (n : ℕ) (f : ℂ → ℂ) :
    backwardDiff h n f = fun z ↦ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * f (z - (k : ℂ) * (h : ℂ)) * (-1 : ℂ) ^ k := (rfl)

/-- Pointwise evaluation of `backwardDiff`. -/
@[grind =] lemma backwardDiff_apply (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    backwardDiff h n f z = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * f (z - (k : ℂ) * (h : ℂ)) * (-1 : ℂ) ^ k := (rfl)

/-- Reflection identity $\nabla_h^n[f](z) = (-1)^n \Delta_h^n[w \mapsto f(-w)](-z)$. -/
theorem backwardDiff_eq_forwardDiff (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    backwardDiff h n f z = (-1 : ℂ) ^ n * forwardDiff h n (fun w ↦ f (-w)) (-z) := by
  rw [backwardDiff_apply, forwardDiff_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have harg : -(-z + (k : ℂ) * (h : ℂ)) = z - (k : ℂ) * (h : ℂ) := by ring
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ k := by
    rw [← pow_add, show n + (n - k) = 2 * n - k by omega]
    have hpow : (-1 : ℂ) ^ (2 * n - k) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (2 * n) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h2n : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul]; simp
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    calc (-1 : ℂ) ^ (2 * n - k)
        = (-1 : ℂ) ^ (2 * n - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [hsq, mul_one]
      _ = ((-1 : ℂ) ^ (2 * n - k) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
      _ = (-1 : ℂ) ^ k := by rw [hpow, h2n, one_mul]
  rw [harg]
  calc (n.choose k : ℂ) * f (z - (k : ℂ) * (h : ℂ)) * (-1 : ℂ) ^ k
      = (n.choose k : ℂ) * f (z - (k : ℂ) * (h : ℂ)) *
          ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k)) := by rw [hsign]
    _ = (-1 : ℂ) ^ n * ((n.choose k : ℂ) * f (z - (k : ℂ) * (h : ℂ)) * (-1 : ℂ) ^ (n - k)) := by
          ring

lemma backwardDiff_congr {h : ℝ} {n : ℕ} {f g : ℂ → ℂ} {z : ℂ}
    (hfg : ∀ k ≤ n, f (z - (k : ℂ) * (h : ℂ)) = g (z - (k : ℂ) * (h : ℂ))) :
    backwardDiff h n f z = backwardDiff h n g z := by
  simp_rw [backwardDiff_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hfg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

@[simp] lemma backwardDiff_add (h : ℝ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    backwardDiff h n (f + g) z = backwardDiff h n f z + backwardDiff h n g z := by
  simp only [backwardDiff_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Central difference
$\delta_h^n[f](z) = \sum_{k=0}^n \binom{n}{k} f(z + (\frac{n}{2} - k)h) (-1)^k$. -/
noncomputable def centralDiff (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℂ) * f (z + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ)) * (-1 : ℂ) ^ k

/-- Unfolding lemma for `centralDiff`. -/
lemma centralDiff_def (h : ℝ) (n : ℕ) (f : ℂ → ℂ) :
    centralDiff h n f = fun z ↦ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * f (z + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ)) * (-1 : ℂ) ^ k := (rfl)

/-- Pointwise evaluation of `centralDiff`. -/
@[grind =] lemma centralDiff_apply (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    centralDiff h n f z = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * f (z + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ)) * (-1 : ℂ) ^ k := (rfl)

/-- Shift identity $\delta_h^n[f](z) = \Delta_h^n[f](z - \frac{n}{2}h)$. -/
theorem centralDiff_eq_forwardDiff (h : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    centralDiff h n f z = forwardDiff h n f (z - ((n : ℂ) / 2) * (h : ℂ)) := by
  rw [centralDiff_apply, forwardDiff_eq_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hidx : n + 1 - 1 - k = n - k := by omega
  rw [hidx, Nat.choose_symm hk_le]
  have hcast : ((n - k : ℕ) : ℂ) = (n : ℂ) - (k : ℂ) := Nat.cast_sub hk_le
  have harg : z + ((n : ℂ) / 2 - ((n - k : ℕ) : ℂ)) * (h : ℂ) =
      z - (n : ℂ) / 2 * (h : ℂ) + (k : ℂ) * (h : ℂ) := by
    rw [hcast]; ring
  rw [harg]

lemma centralDiff_congr {h : ℝ} {n : ℕ} {f g : ℂ → ℂ} {z : ℂ}
    (hfg : ∀ k ≤ n,
      f (z + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ)) =
        g (z + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ))) :
    centralDiff h n f z = centralDiff h n g z := by
  simp_rw [centralDiff_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hfg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

@[simp] lemma centralDiff_add (h : ℝ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    centralDiff h n (f + g) z = centralDiff h n f z + centralDiff h n g z := by
  simp only [centralDiff_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Newton series, arithmetic cosets, and Euler transformation -/

/-- The $k$-th term $\binom{z - z_0}{k} \Delta_1^k[f](z_0)$ of the Newton series of $f$
centered at $z_0$. -/
noncomputable def newtonSeriesTerm (f : ℂ → ℂ) (z₀ z : ℂ) (k : ℕ) : ℂ :=
  Ring.choose (z - z₀) k * forwardDiff 1 k f z₀

/-- Unfolding lemma for `newtonSeriesTerm`. -/
lemma newtonSeriesTerm_def (f : ℂ → ℂ) (z₀ z : ℂ) :
    newtonSeriesTerm f z₀ z = fun k ↦ Ring.choose (z - z₀) k * forwardDiff 1 k f z₀ := (rfl)

/-- Pointwise evaluation of `newtonSeriesTerm`. -/
@[simp, grind =] lemma newtonSeriesTerm_apply (f : ℂ → ℂ) (z₀ z : ℂ) (k : ℕ) :
    newtonSeriesTerm f z₀ z k = Ring.choose (z - z₀) k * forwardDiff 1 k f z₀ := (rfl)

/-- The Newton series of $f$ centered at $z_0$ exists and converges to $f(z)$ at $z$. -/
def HasNewtonSeries (f : ℂ → ℂ) (z₀ z : ℂ) : Prop :=
  HasSum (newtonSeriesTerm f z₀ z) (f z)

lemma hasNewtonSeries_iff (f : ℂ → ℂ) (z₀ z : ℂ) :
    HasNewtonSeries f z₀ z ↔ HasSum (newtonSeriesTerm f z₀ z) (f z) := Iff.rfl

lemma hasNewtonSeries_add {f g : ℂ → ℂ} {z₀ z : ℂ}
    (hf : HasNewtonSeries f z₀ z) (hg : HasNewtonSeries g z₀ z) :
    HasNewtonSeries (f + g) z₀ z := by
  rw [hasNewtonSeries_iff] at hf hg ⊢
  have heq : newtonSeriesTerm (f + g) z₀ z =
      fun k ↦ newtonSeriesTerm f z₀ z k + newtonSeriesTerm g z₀ z k := by
    ext k
    simp only [newtonSeriesTerm_apply, forwardDiff_add, mul_add]
  rw [heq]
  exact hf.add hg

lemma hasNewtonSeries_const_mul {f : ℂ → ℂ} {z₀ z : ℂ} (c : ℂ)
    (hf : HasNewtonSeries f z₀ z) :
    HasNewtonSeries (fun w ↦ c * f w) z₀ z := by
  rw [hasNewtonSeries_iff] at hf ⊢
  have heq : newtonSeriesTerm (fun w ↦ c * f w) z₀ z =
      fun k ↦ c * newtonSeriesTerm f z₀ z k := by
    ext k
    simp only [newtonSeriesTerm_apply, forwardDiff_const_mul]
    ring
  rw [heq]
  exact hf.mul_left c

lemma hasNewtonSeries_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    {z₀ z : ℂ} (hF : ∀ i ∈ s, HasNewtonSeries (F i) z₀ z) :
    HasNewtonSeries (fun w ↦ ∑ i ∈ s, F i w) z₀ z := by
  rw [hasNewtonSeries_iff]
  have heq : newtonSeriesTerm (fun w ↦ ∑ i ∈ s, F i w) z₀ z =
      fun k ↦ ∑ i ∈ s, newtonSeriesTerm (F i) z₀ z k := by
    ext k
    simp only [newtonSeriesTerm_apply, forwardDiff_finset_sum, Finset.mul_sum]
  rw [heq]
  exact hasSum_sum hF

/-- Unconditional convergence of a Newton series implies convergence of its partial sums. -/
lemma HasNewtonSeries.tendsto_sum {f : ℂ → ℂ} {z₀ z : ℂ} (h : HasNewtonSeries f z₀ z) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, newtonSeriesTerm f z₀ z k) atTop (𝓝 (f z)) :=
  ((hasNewtonSeries_iff f z₀ z).mp h).tendsto_sum_nat

/-- The arithmetic coset $a + b\mathbb{Z} = \{a + b n : n \in \mathbb{Z}\} \subseteq \mathbb{C}$. -/
def addZCoset (a b : ℂ) : Set ℂ := {w : ℂ | ∃ n : ℤ, w = a + b * (n : ℂ)}

lemma addZCoset_def (a b : ℂ) :
    addZCoset a b = {w : ℂ | ∃ n : ℤ, w = a + b * (n : ℂ)} := (rfl)

@[simp, grind =] lemma mem_addZCoset_iff (a b w : ℂ) :
    w ∈ addZCoset a b ↔ ∃ n : ℤ, w = a + b * (n : ℂ) := Iff.rfl

/-- The $n$-th term $\frac{(-1)^n \Delta_1^n[f](0)}{2^{n+1}}$ of the Euler transformation of
$\sum_{n=0}^\infty (-1)^n f(n)$. -/
noncomputable def eulerTransformTerm (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * forwardDiff 1 n f 0 / (2 : ℂ) ^ (n + 1)

lemma eulerTransformTerm_def (f : ℂ → ℂ) :
    eulerTransformTerm f = fun n ↦ (-1 : ℂ) ^ n * forwardDiff 1 n f 0 / (2 : ℂ) ^ (n + 1) := (rfl)

@[simp, grind =] lemma eulerTransformTerm_apply (f : ℂ → ℂ) (n : ℕ) :
    eulerTransformTerm f n = (-1 : ℂ) ^ n * forwardDiff 1 n f 0 / (2 : ℂ) ^ (n + 1) := (rfl)

/-- The Euler transformation identity $\sum_{n=0}^\infty (-1)^n f(n) =
\sum_{n=0}^\infty \frac{(-1)^n \Delta_1^n[f](0)}{2^{n+1}}$ with common sum $S$. -/
def HasEulerTransform (f : ℂ → ℂ) (S : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * f n) atTop (𝓝 S) ∧
    HasSum (eulerTransformTerm f) S

lemma hasEulerTransform_iff (f : ℂ → ℂ) (S : ℂ) :
    HasEulerTransform f S ↔
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * f n) atTop (𝓝 S) ∧
        HasSum (eulerTransformTerm f) S := Iff.rfl

/-- `HasEulerTransform` implies convergence of the Euler-transformed partial sums to `S`. -/
lemma HasEulerTransform.tendsto_eulerSum {f : ℂ → ℂ} {S : ℂ} (h : HasEulerTransform f S) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, eulerTransformTerm f n) atTop (𝓝 S) :=
  ((hasEulerTransform_iff f S).mp h).2.tendsto_sum_nat

/-- Connection between `eulerAccel` of `alternatingPartialSum` from
`PaperLib.Analysis.LaplaceTransform.EulerBinomialAcceleration` and `forwardDiff`. -/
theorem eulerAccel_alternatingPartialSum_eq_forwardDiff (f : ℝ → ℝ) (M₁ : ℕ) :
    eulerAccel (alternatingPartialSum (fun k : ℕ ↦ f k)) M₁ 0 =
      f 0 + ∑ k ∈ Finset.range M₁,
        (-1 / 2 : ℝ) ^ (k + 1) * (forwardDiff 1 k (fun z : ℂ ↦ (f z.re : ℂ)) 1).re := by
  rw [eulerAccel_alternatingPartialSum]
  simp only [alternatingPartialSum_zero, Nat.cast_zero, pow_zero, one_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [forwardDiff_eq_sum, fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun m : ℕ ↦ f (m : ℝ)) k 1]
  simp only [smul_eq_mul, zsmul_eq_mul, Complex.re_sum, Complex.ofReal_one, mul_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hre : ((1 : ℂ) + (j : ℂ)).re = ((1 + j : ℕ) : ℝ) := by simp
  rw [hre]
  have hprod : ((k.choose j : ℂ) * (f ((1 + j : ℕ) : ℝ) : ℂ) * (-1 : ℂ) ^ (k - j)).re =
      (k.choose j : ℝ) * f ((1 + j : ℕ) : ℝ) * (-1 : ℝ) ^ (k - j) := by
    norm_cast
  rw [hprod]
  push_cast
  ring

/-! ### Discrete Leibniz rule, polynomial annihilation, and exponential-polynomial asymptotics -/

/-- Discrete Leibniz rule:
$\Delta_h^n[u \cdot v](z) =
  \sum_{j=0}^n \binom{n}{j} \Delta_h^j[u](z) \Delta_h^{n-j}[v](z + jh)$. -/
theorem forwardDiff_leibniz (h : ℝ) (n : ℕ) (u v : ℂ → ℂ) (z : ℂ) :
    forwardDiff h n (fun w ↦ u w * v w) z =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * forwardDiff h j u z *
          forwardDiff h (n - j) v (z + (j : ℂ) * (h : ℂ)) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [forwardDiff_succ, ih (z + (h : ℂ)), ih z]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * forwardDiff h j u (z + (h : ℂ)) *
          forwardDiff h (n - j) v (z + (h : ℂ) + (j : ℂ) * (h : ℂ)) =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * (forwardDiff h (j + 1) u z + forwardDiff h j u z) *
            forwardDiff h (n - j) v (z + ((j + 1 : ℕ) : ℂ) * (h : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [forwardDiff_succ, sub_add_cancel]
      congr 2
      push_cast
      ring
    rw [hsplit]
    let A : ℕ → ℂ := fun j ↦
      (n.choose j : ℂ) * forwardDiff h (j + 1) u z *
        forwardDiff h (n - j) v (z + ((j + 1 : ℕ) : ℂ) * (h : ℂ))
    let B : ℕ → ℂ := fun j ↦
      (n.choose j : ℂ) * forwardDiff h j u z *
        forwardDiff h (n + 1 - j) v (z + (j : ℂ) * (h : ℂ))
    have hexpand : ∀ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * (forwardDiff h (j + 1) u z + forwardDiff h j u z) *
            forwardDiff h (n - j) v (z + ((j + 1 : ℕ) : ℂ) * (h : ℂ)) -
          (n.choose j : ℂ) * forwardDiff h j u z *
            forwardDiff h (n - j) v (z + (j : ℂ) * (h : ℂ)) = A j + B j := by
      intro j hj
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - j = n - j + 1 := by omega
      have harg : z + (j : ℂ) * (h : ℂ) + (h : ℂ) =
          z + ((j + 1 : ℕ) : ℂ) * (h : ℂ) := by
        push_cast; ring
      dsimp only [A, B]
      rw [hsub, forwardDiff_succ h (n - j) v _, forwardDiff_succ h j u z, harg]
      ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hB0 : B 0 = forwardDiff h 0 u z * forwardDiff h (n + 1) v z := by
      dsimp only [B]; simp
    have hAn : A n = forwardDiff h (n + 1) u z *
        forwardDiff h 0 v (z + ((n + 1 : ℕ) : ℂ) * (h : ℂ)) := by
      dsimp only [A]; simp
    have hcombine : (∑ j ∈ Finset.range n, A j) + (∑ j ∈ Finset.range n, B (j + 1)) =
        ∑ j ∈ Finset.range n,
          ((n + 1).choose (j + 1) : ℂ) * forwardDiff h (j + 1) u z *
            forwardDiff h (n - j) v (z + ((j + 1 : ℕ) : ℂ) * (h : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hsub : n + 1 - (j + 1) = n - j := by omega
      dsimp only [A, B]
      rw [hsub, Nat.choose_succ_succ']
      push_cast
      ring
    have hfull : ∑ j ∈ Finset.range (n + 2),
        ((n + 1).choose j : ℂ) * forwardDiff h j u z *
          forwardDiff h (n + 1 - j) v (z + (j : ℂ) * (h : ℂ)) =
        forwardDiff h 0 u z * forwardDiff h (n + 1) v z +
          (∑ j ∈ Finset.range n,
            ((n + 1).choose (j + 1) : ℂ) * forwardDiff h (j + 1) u z *
              forwardDiff h (n - j) v (z + ((j + 1 : ℕ) : ℂ) * (h : ℂ))) +
          forwardDiff h (n + 1) u z *
            forwardDiff h 0 v (z + ((n + 1 : ℕ) : ℂ) * (h : ℂ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero,
        Nat.sub_zero, Nat.choose_self, Nat.sub_self, Nat.succ_sub_succ]
      ring
    rw [hfull, ← hB0, ← hAn, ← hcombine]
    ring

private lemma poly_comp_add_sub_natDegree_le {k : ℕ} (Q : Polynomial ℂ) (c : ℂ)
    (hQ : Q.natDegree ≤ k + 1) :
    (Q.comp (Polynomial.X + Polynomial.C c) - Q).natDegree ≤ k := by
  by_cases hQ0 : Q.natDegree ≤ k
  · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ hQ0)
    rw [Polynomial.natDegree_comp]
    simpa using hQ0
  · have hQk : Q.natDegree = k + 1 := by omega
    have hcomp_deg : (Q.comp (Polynomial.X + Polynomial.C c)).natDegree = k + 1 := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hQk]
    have hcomp_lead : (Q.comp (Polynomial.X + Polynomial.C c)).leadingCoeff = Q.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by simp)]
      simp
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [Polynomial.coeff_sub, sub_eq_zero]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hmeq | hm_gt
    · have hm_val : m = k + 1 := hmeq.symm
      rw [hm_val]
      calc (Q.comp (Polynomial.X + Polynomial.C c)).coeff (k + 1)
          = (Q.comp (Polynomial.X + Polynomial.C c)).leadingCoeff := by
              rw [← hcomp_deg]; rfl
        _ = Q.leadingCoeff := hcomp_lead
        _ = Q.coeff (k + 1) := by rw [← hQk]; rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Forward difference of a polynomial vanishes for orders strictly exceeding its degree. -/
theorem forwardDiff_poly_eq_zero (h : ℝ) (P : Polynomial ℂ) :
    ∀ {n : ℕ}, P.natDegree < n → ∀ z : ℂ, forwardDiff h n (fun w ↦ P.eval w) z = 0 := by
  have hdeg : ∀ (k : ℕ) (Q : Polynomial ℂ), Q.natDegree ≤ k →
      ∀ n : ℕ, k < n → ∀ z : ℂ, forwardDiff h n (fun w ↦ Q.eval w) z = 0 := by
    intro k
    induction k with
    | zero =>
      intro Q hQ n hn z
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hQ)
      rcases n with _ | n
      · omega
      · rw [forwardDiff_succ_left]
        have hzero : (fun w : ℂ ↦ (Polynomial.C c).eval (w + (h : ℂ)) -
            (Polynomial.C c).eval w) = 0 := by
          ext w; simp
        rw [hzero, forwardDiff_apply]
        simp [fwdDiff_iter_eq_sum_shift]
    | succ k ih =>
      intro Q hQ n hn z
      rcases n with _ | n
      · omega
      · rw [forwardDiff_succ_left]
        let Q₁ : Polynomial ℂ := Q.comp (Polynomial.X + Polynomial.C (h : ℂ)) - Q
        have heq : (fun w ↦ Q.eval (w + (h : ℂ)) - Q.eval w) = fun w ↦ Q₁.eval w := by
          ext w
          simp [Q₁, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add]
        rw [heq]
        exact ih Q₁ (poly_comp_add_sub_natDegree_le Q (h : ℂ) hQ) n
          (Nat.succ_lt_succ_iff.mp hn) z
  intro n hn z
  exact hdeg P.natDegree P le_rfl n hn z

/-- Iterated forward difference of an exponential $w \mapsto e^{\lambda w}$. -/
theorem forwardDiff_cexp (h : ℝ) (n : ℕ) (lam z : ℂ) :
    forwardDiff h n (fun w ↦ Complex.exp (lam * w)) z =
      Complex.exp (lam * z) * (Complex.exp (lam * (h : ℂ)) - 1) ^ n := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [forwardDiff_succ, ih (z + (h : ℂ)), ih z, mul_add, Complex.exp_add, pow_succ]
    ring

/-- Explicit Leibniz expansion for $\Delta_h^n[w \mapsto P(w) e^{\lambda w}](z)$ when
`P.natDegree ≤ n`. -/
theorem forwardDiff_poly_mul_cexp_eq (h : ℝ) (P : Polynomial ℂ) (lam z : ℂ)
    {n : ℕ} (hn : P.natDegree ≤ n) :
    forwardDiff h n (fun w ↦ P.eval w * Complex.exp (lam * w)) z =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        (n.choose j : ℂ) * forwardDiff h j (fun w ↦ P.eval w) z *
          (Complex.exp (lam * (z + (j : ℂ) * (h : ℂ))) *
            (Complex.exp (lam * (h : ℂ)) - 1) ^ (n - j)) := by
  rw [forwardDiff_leibniz]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [forwardDiff_cexp]
  · intro j _ hjnot
    have hj_gt : P.natDegree < j := Nat.lt_of_not_ge fun hle ↦
      hjnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [forwardDiff_poly_eq_zero h P hj_gt z, mul_zero, zero_mul]

private lemma tendsto_pow_mul_geom_div_atTop (d : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hrR : r < R) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * r ^ (n - j) / R ^ n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ d / R ^ j) * (r / R) ^ (n - j)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((m + j : ℕ) : ℝ) ^ d * (r / R) ^ m) atTop (𝓝 0) := by
      have hsum : (fun m : ℕ ↦ ((m + j : ℕ) : ℝ) ^ d * (r / R) ^ m) =
          fun m : ℕ ↦ ∑ i ∈ Finset.range (d + 1),
            ((d.choose i : ℝ) * (j : ℝ) ^ (d - i)) * ((m : ℝ) ^ i * (r / R) ^ m) := by
        ext m
        push_cast
        rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsum]
      have h0 : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range (d + 1),
          ((d.choose i : ℝ) * (j : ℝ) ^ (d - i)) * ((m : ℝ) ^ i * (r / R) ^ m))
          atTop (𝓝 (∑ _i ∈ Finset.range (d + 1), (0 : ℝ))) := by
        refine tendsto_finsetSum (Finset.range (d + 1)) fun i _ ↦ ?_
        have hi := (tendsto_const_nhds (x := (d.choose i : ℝ) * (j : ℝ) ^ (d - i))).mul (by
          simpa [Real.norm_of_nonneg (div_nonneg hr hR.le)] using
            tendsto_pow_const_mul_const_pow_of_abs_lt_one i (r := r / R)
              (by rw [abs_of_nonneg (div_nonneg hr hR.le), div_lt_one hR]; exact hrR))
        rwa [mul_zero] at hi
      simpa only [Finset.sum_const_zero] using h0
    have hle : ∀ᶠ (n : ℕ) in atTop,
        ((n : ℝ) ^ d / R ^ j) * (r / R) ^ (n - j) =
          (R ^ j)⁻¹ * (((n - j + j : ℕ) : ℝ) ^ d * (r / R) ^ (n - j)) := by
      filter_upwards [eventually_ge_atTop j] with n hn
      have hsub : n - j + j = n := Nat.sub_add_cancel hn
      rw [hsub]
      ring
    refine Tendsto.congr' (hle.mono fun _ h ↦ h.symm) ?_
    have hcomp : Tendsto (fun n : ℕ ↦ ((n - j + j : ℕ) : ℝ) ^ d * (r / R) ^ (n - j))
        atTop (𝓝 0) := hpow.comp (tendsto_sub_atTop_nat j)
    simpa using tendsto_const_nhds.mul hcomp
  refine Tendsto.congr' ?_ h1
  filter_upwards [eventually_ge_atTop j] with n hn
  have hpowR : R ^ n = R ^ j * R ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  rw [hpowR, div_pow]
  ring

private lemma tendsto_choose_mul_pow_div_atTop (j : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hrR : r < R) :
    Tendsto (fun n : ℕ ↦ (n.choose j : ℝ) * r ^ (n - j) / R ^ n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_pow_mul_geom_div_atTop j hr hR hrR j)
  filter_upwards with n
  have hnn : 0 ≤ (n.choose j : ℝ) * r ^ (n - j) / R ^ n := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
  gcongr

private lemma isLittleO_two_pow_of_tendsto_div {F : ℕ → ℂ}
    (hF : Tendsto (fun n : ℕ ↦ ‖F n‖ / (2 : ℝ) ^ n) atTop (𝓝 0)) :
    F =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hF).2 ε hε] with n hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [Real.norm_of_nonneg h2pos.le]
  exact (div_lt_iff₀ h2pos).mp hn |>.le

/-- If `‖Complex.exp (lam * h) - 1‖ < 1`, then `Δ_h^n[P * exp(lam ·)](z) → 0`. -/
theorem tendsto_forwardDiff_poly_mul_cexp_zero (h : ℝ) (P : Polynomial ℂ) (lam z : ℂ)
    (hnorm : ‖Complex.exp (lam * (h : ℂ)) - 1‖ < 1) :
    Tendsto (fun n : ℕ ↦ forwardDiff h n (fun w ↦ P.eval w * Complex.exp (lam * w)) z)
      atTop (𝓝 0) := by
  have hsum_eq : ∀ᶠ (n : ℕ) in atTop,
      forwardDiff h n (fun w ↦ P.eval w * Complex.exp (lam * w)) z =
        ∑ j ∈ Finset.range (P.natDegree + 1),
          (n.choose j : ℂ) * forwardDiff h j (fun w ↦ P.eval w) z *
            (Complex.exp (lam * (z + (j : ℂ) * (h : ℂ))) *
              (Complex.exp (lam * (h : ℂ)) - 1) ^ (n - j)) := by
    filter_upwards [eventually_ge_atTop P.natDegree] with n hn
    exact forwardDiff_poly_mul_cexp_eq h P lam z hn
  refine Tendsto.congr' (hsum_eq.mono fun _ h ↦ h.symm) ?_
  have hsum0 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
      (n.choose j : ℂ) * forwardDiff h j (fun w ↦ P.eval w) z *
        (Complex.exp (lam * (z + (j : ℂ) * (h : ℂ))) *
          (Complex.exp (lam * (h : ℂ)) - 1) ^ (n - j)))
      atTop (𝓝 (∑ _j ∈ Finset.range (P.natDegree + 1), (0 : ℂ))) := by
    refine tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j _ ↦ ?_
    have h0 : Tendsto (fun n : ℕ ↦
        ‖forwardDiff h j (fun w ↦ P.eval w) z *
          Complex.exp (lam * (z + (j : ℂ) * (h : ℂ)))‖ *
          ((n.choose j : ℝ) * ‖Complex.exp (lam * (h : ℂ)) - 1‖ ^ (n - j) / (1 : ℝ) ^ n))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_choose_mul_pow_div_atTop j (norm_nonneg _) one_pos hnorm)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun (_ : ℕ) ↦ norm_nonneg _) (fun n ↦ ?_) h0)
    simp only [one_pow, div_one, norm_mul, Complex.norm_natCast, norm_pow]
    exact le_of_eq (by ring)
  simpa only [Finset.sum_const_zero] using hsum0

/-- If `‖Complex.exp (lam * h) - 1‖ < 2`, then `Δ_h^n[P * exp(lam ·)](z) = o(2^n)`. -/
theorem forwardDiff_poly_mul_cexp_isLittleO (h : ℝ) (P : Polynomial ℂ) (lam z : ℂ)
    (hnorm : ‖Complex.exp (lam * (h : ℂ)) - 1‖ < 2) :
    (fun n : ℕ ↦ forwardDiff h n (fun w ↦ P.eval w * Complex.exp (lam * w)) z) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  refine isLittleO_two_pow_of_tendsto_div ?_
  have hsum_eq : ∀ᶠ (n : ℕ) in atTop,
      ‖forwardDiff h n (fun w ↦ P.eval w * Complex.exp (lam * w)) z‖ / (2 : ℝ) ^ n =
        ‖∑ j ∈ Finset.range (P.natDegree + 1),
          (n.choose j : ℂ) * forwardDiff h j (fun w ↦ P.eval w) z *
            (Complex.exp (lam * (z + (j : ℂ) * (h : ℂ))) *
              (Complex.exp (lam * (h : ℂ)) - 1) ^ (n - j))‖ / (2 : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop P.natDegree] with n hn
    rw [forwardDiff_poly_mul_cexp_eq h P lam z hn]
  refine Tendsto.congr' (hsum_eq.mono fun _ h ↦ h.symm) ?_
  have hbound : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.range (P.natDegree + 1),
        ‖forwardDiff h j (fun w ↦ P.eval w) z *
          Complex.exp (lam * (z + (j : ℂ) * (h : ℂ)))‖ *
          ((n.choose j : ℝ) * ‖Complex.exp (lam * (h : ℂ)) - 1‖ ^ (n - j) / (2 : ℝ) ^ n))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        ‖forwardDiff h j (fun w ↦ P.eval w) z *
          Complex.exp (lam * (z + (j : ℂ) * (h : ℂ)))‖ *
          ((n.choose j : ℝ) * ‖Complex.exp (lam * (h : ℂ)) - 1‖ ^ (n - j) / (2 : ℝ) ^ n))
        atTop (𝓝 (∑ _j ∈ Finset.range (P.natDegree + 1), (0 : ℝ))) := by
      refine tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j _ ↦ ?_
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_choose_mul_pow_div_atTop j (norm_nonneg _) two_pos hnorm)
    simpa only [Finset.sum_const_zero] using h0
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hbound
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [norm_mul, Complex.norm_natCast, norm_pow, ← div_eq_mul_inv]
  exact le_of_eq (by ring)

private lemma norm_eval_poly_shift_le (P : Polynomial ℂ) (z : ℂ) (h : ℝ) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ,
      ‖forwardDiff h j (fun w ↦ P.eval w) (z - ((n : ℂ) / 2) * (h : ℂ))‖ ≤
        C * ((n : ℝ) + 1) ^ P.natDegree := by
  let B : ℝ := ‖z‖ + ((j : ℝ) + 1) * |h| + 1
  have hB0 : 0 ≤ B := by positivity
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ‖z‖ + ((j : ℝ) + 1) * |h| := by positivity
    linarith
  let Cpoly : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * B ^ i
  have hCpoly : 0 ≤ Cpoly := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _)
    (pow_nonneg hB0 _)
  refine ⟨((j + 1 : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) * Cpoly,
    mul_nonneg (by positivity) hCpoly, fun n ↦ ?_⟩
  rw [forwardDiff_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (j + 1),
      ‖(j.choose k : ℂ) * P.eval (z - (n : ℂ) / 2 * (h : ℂ) + (k : ℂ) * (h : ℂ)) *
          (-1 : ℂ) ^ (j - k)‖ ≤
        ((2 ^ j : ℕ) : ℝ) * Cpoly * ((n : ℝ) + 1) ^ P.natDegree := by
    intro k hk
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose : (j.choose k : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk).trans_eq
        (Nat.sum_range_choose j)
    have harg : ‖z - (n : ℂ) / 2 * (h : ℂ) + (k : ℂ) * (h : ℂ)‖ ≤ B * ((n : ℝ) + 1) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn2 : (n : ℝ) / 2 ≤ (n : ℝ) + 1 := by linarith
      have hk_real : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hk_le
      have hj_mul : (k : ℝ) ≤ (j : ℝ) * ((n : ℝ) + 1) :=
        hk_real.trans (le_mul_of_one_le_right (Nat.cast_nonneg j) hn1)
      have hdiff_norm : ‖-((n : ℂ) / 2 * (h : ℂ)) + (k : ℂ) * (h : ℂ)‖ =
          |(k : ℝ) - (n : ℝ) / 2| * |h| := by
        have hc : -((n : ℂ) / 2 * (h : ℂ)) + (k : ℂ) * (h : ℂ) =
            ((((k : ℝ) - (n : ℝ) / 2) * h : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc ‖z - (n : ℂ) / 2 * (h : ℂ) + (k : ℂ) * (h : ℂ)‖
          = ‖z + (-((n : ℂ) / 2 * (h : ℂ)) + (k : ℂ) * (h : ℂ))‖ := by ring_nf
        _ ≤ ‖z‖ + ‖-((n : ℂ) / 2 * (h : ℂ)) + (k : ℂ) * (h : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + |(k : ℝ) - (n : ℝ) / 2| * |h| := by rw [hdiff_norm]
        _ ≤ ‖z‖ + ((k : ℝ) + (n : ℝ) / 2) * |h| := by
            gcongr
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (by positivity)])
        _ ≤ ‖z‖ + ((j : ℝ) * ((n : ℝ) + 1) + ((n : ℝ) + 1)) * |h| := by gcongr
        _ = ‖z‖ + ((j : ℝ) + 1) * |h| * ((n : ℝ) + 1) := by ring
        _ ≤ (‖z‖ + ((j : ℝ) + 1) * |h| + 1) * ((n : ℝ) + 1) := by nlinarith [norm_nonneg z]
    have hPeval : ‖P.eval (z - (n : ℂ) / 2 * (h : ℂ) + (k : ℂ) * (h : ℂ))‖ ≤
        Cpoly * ((n : ℝ) + 1) ^ P.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow]
      have hpow_le : ((n : ℝ) + 1) ^ i ≤ ((n : ℝ) + 1) ^ P.natDegree :=
        pow_le_pow_right₀ (by linarith) hi_le
      calc ‖P.coeff i‖ * ‖z - (n : ℂ) / 2 * (h : ℂ) + (k : ℂ) * (h : ℂ)‖ ^ i
          ≤ ‖P.coeff i‖ * (B * ((n : ℝ) + 1)) ^ i := by gcongr
        _ = ‖P.coeff i‖ * B ^ i * ((n : ℝ) + 1) ^ i := by rw [mul_pow]; ring
        _ ≤ ‖P.coeff i‖ * B ^ i * ((n : ℝ) + 1) ^ P.natDegree := by gcongr
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    calc (j.choose k : ℝ) * ‖P.eval (z - (n : ℂ) / 2 * (h : ℂ) + (k : ℂ) * (h : ℂ))‖
        ≤ ((2 ^ j : ℕ) : ℝ) * (Cpoly * ((n : ℝ) + 1) ^ P.natDegree) :=
          mul_le_mul hchoose hPeval (norm_nonneg _) (by positivity)
      _ = ((2 ^ j : ℕ) : ℝ) * Cpoly * ((n : ℝ) + 1) ^ P.natDegree := by ring
  calc ∑ k ∈ Finset.range (j + 1),
        ‖(j.choose k : ℂ) * P.eval (z - (n : ℂ) / 2 * (h : ℂ) + (k : ℂ) * (h : ℂ)) *
            (-1 : ℂ) ^ (j - k)‖
      ≤ ∑ _k ∈ Finset.range (j + 1),
          ((2 ^ j : ℕ) : ℝ) * Cpoly * ((n : ℝ) + 1) ^ P.natDegree :=
        Finset.sum_le_sum hterm
    _ = ((j + 1 : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) * Cpoly * ((n : ℝ) + 1) ^ P.natDegree := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- If `lam.re = 0` and `‖Complex.exp (lam * h) - 1‖ < 2`, then
`δ_h^n[P * exp(lam ·)](z) = o(2^n)`. -/
theorem centralDiff_poly_mul_cexp_isLittleO (h : ℝ) (P : Polynomial ℂ) {lam : ℂ}
    (hre : lam.re = 0) (z : ℂ) (hnorm : ‖Complex.exp (lam * (h : ℂ)) - 1‖ < 2) :
    (fun n : ℕ ↦ centralDiff h n (fun w ↦ P.eval w * Complex.exp (lam * w)) z) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  refine isLittleO_two_pow_of_tendsto_div ?_
  have hsum_eq : ∀ᶠ (n : ℕ) in atTop,
      ‖centralDiff h n (fun w ↦ P.eval w * Complex.exp (lam * w)) z‖ / (2 : ℝ) ^ n =
        ‖∑ j ∈ Finset.range (P.natDegree + 1),
          (n.choose j : ℂ) *
            forwardDiff h j (fun w ↦ P.eval w) (z - ((n : ℂ) / 2) * (h : ℂ)) *
            (Complex.exp (lam * (z - ((n : ℂ) / 2) * (h : ℂ) + (j : ℂ) * (h : ℂ))) *
              (Complex.exp (lam * (h : ℂ)) - 1) ^ (n - j))‖ / (2 : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop P.natDegree] with n hn
    rw [centralDiff_eq_forwardDiff, forwardDiff_poly_mul_cexp_eq h P lam _ hn]
  refine Tendsto.congr' (hsum_eq.mono fun _ h ↦ h.symm) ?_
  have hbound : Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.range (P.natDegree + 1),
        (Classical.choose (norm_eval_poly_shift_le P z h j) *
          2 ^ P.natDegree * ‖Complex.exp (lam * z)‖) *
          ((n : ℝ) ^ (j + P.natDegree) * ‖Complex.exp (lam * (h : ℂ)) - 1‖ ^ (n - j) /
            (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        (Classical.choose (norm_eval_poly_shift_le P z h j) *
          2 ^ P.natDegree * ‖Complex.exp (lam * z)‖) *
          ((n : ℝ) ^ (j + P.natDegree) * ‖Complex.exp (lam * (h : ℂ)) - 1‖ ^ (n - j) /
            (2 : ℝ) ^ n))
        atTop (𝓝 (∑ _j ∈ Finset.range (P.natDegree + 1), (0 : ℝ))) := by
      refine tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j _ ↦ ?_
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_mul_geom_div_atTop (j + P.natDegree) (norm_nonneg _) two_pos hnorm j)
    simpa only [Finset.sum_const_zero] using h0
  refine squeeze_zero' (Eventually.of_forall fun (_ : ℕ) ↦ by positivity) ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hC0, hC⟩ := Classical.choose_spec (norm_eval_poly_shift_le P z h j)
  let C := Classical.choose (norm_eval_poly_shift_le P z h j)
  have hn_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
  have hpow_le : ((n : ℝ) + 1) ^ P.natDegree ≤ (2 : ℝ) ^ P.natDegree * (n : ℝ) ^ P.natDegree := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hn_le _
  have hexp_norm : ‖Complex.exp (lam * (z - (n : ℂ) / 2 * (h : ℂ) + (j : ℂ) * (h : ℂ)))‖ =
      ‖Complex.exp (lam * z)‖ := by
    have hre1 : (lam * (z - (n : ℂ) / 2 * (h : ℂ) + (j : ℂ) * (h : ℂ))).re = (lam * z).re := by
      have hs : z - (n : ℂ) / 2 * (h : ℂ) + (j : ℂ) * (h : ℂ) =
          z + ((((j : ℝ) - (n : ℝ) / 2) * h : ℝ) : ℂ) := by push_cast; ring
      simp only [hs, mul_add, Complex.add_re, Complex.mul_re, hre, Complex.ofReal_im, mul_zero]
      ring
    rw [Complex.norm_exp, Complex.norm_exp, hre1]
  simp only [norm_mul, Complex.norm_natCast, norm_pow, ← div_eq_mul_inv]
  rw [hexp_norm]
  have hmul_bound : (n.choose j : ℝ) *
      ‖forwardDiff h j (fun w ↦ P.eval w) (z - (n : ℂ) / 2 * (h : ℂ))‖ ≤
      C * 2 ^ P.natDegree * (n : ℝ) ^ (j + P.natDegree) := by
    calc (n.choose j : ℝ) *
          ‖forwardDiff h j (fun w ↦ P.eval w) (z - (n : ℂ) / 2 * (h : ℂ))‖
        ≤ (n : ℝ) ^ j * (C * ((n : ℝ) + 1) ^ P.natDegree) :=
          mul_le_mul hch (hC n) (norm_nonneg _) (by positivity)
      _ ≤ (n : ℝ) ^ j * (C * ((2 : ℝ) ^ P.natDegree * (n : ℝ) ^ P.natDegree)) := by
          gcongr
      _ = C * 2 ^ P.natDegree * (n : ℝ) ^ (j + P.natDegree) := by
          rw [pow_add]; ring
  calc (n.choose j : ℝ) *
        ‖forwardDiff h j (fun w ↦ P.eval w) (z - (n : ℂ) / 2 * (h : ℂ))‖ *
        (‖Complex.exp (lam * z)‖ * ‖Complex.exp (lam * (h : ℂ)) - 1‖ ^ (n - j)) /
        (2 : ℝ) ^ n
      ≤ C * 2 ^ P.natDegree * (n : ℝ) ^ (j + P.natDegree) *
          (‖Complex.exp (lam * z)‖ * ‖Complex.exp (lam * (h : ℂ)) - 1‖ ^ (n - j)) /
          (2 : ℝ) ^ n := by gcongr
    _ = C * 2 ^ P.natDegree * ‖Complex.exp (lam * z)‖ *
          ((n : ℝ) ^ (j + P.natDegree) * ‖Complex.exp (lam * (h : ℂ)) - 1‖ ^ (n - j) /
            (2 : ℝ) ^ n) := by ring

end Papers.arxiv_2404_04288
