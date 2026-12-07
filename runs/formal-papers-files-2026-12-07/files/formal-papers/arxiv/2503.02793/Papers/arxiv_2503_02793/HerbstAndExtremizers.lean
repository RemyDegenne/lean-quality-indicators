module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, Pierre Youssef, "Intrinsic
   regularity in the discrete log-Sobolev inequality", arXiv:2503.02793v1,
   https://arxiv.org/abs/2503.02793v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02793.Extremizers

/-!
# Discrete Herbst Concentration, Diameter Bound (Lemma 1), and Extremizer Structure (Lemma 2)

This module proves:
1. The Dirac-mass lower bound $\log(1/\pi(x_0)) \le \mathrm{t}_{\mathrm{LS}}(T, \pi)$
   (`log_inv_prob_le_invLogSobolevConst`).
2. The discrete Herbst sub-Gaussian moment-generating bound under MLSI
   (`expectation_exp_mul_le_of_lipConst_le_one`) and the oscillation bound
   $\max f - \min f \le \sqrt{2}\,\mathrm{t}_{\mathrm{LS}}(T, \pi)$ for $1$-Lipschitz observables
   (`osc_le_sqrt_two_mul_invLogSobolevConst`), yielding **Lemma 1**
   (`graphDiam_le_sqrt_two_mul_invLogSobolevConst`):
   $$\mathrm{diam}_T \le \sqrt{2}\,\mathrm{t}_{\mathrm{LS}}(T, \pi).$$
3. **Lemma 2** (`lsi_extremizer_euler_lagrange` and
   `invLogSobolevConst_eq_of_no_nonconst_extremizer`): every positive extremizer $f$ of LSI
   normalized by $g = \sqrt{f / \mathbf{E}_\pi[f]}$ solves the Euler-Lagrange equation
   $\mathrm{t}_{\mathrm{LS}} \mathcal{L} g + 2 g \log g = 0$, and if no non-constant positive
   function attains equality in LSI then
   $\mathrm{t}_{\mathrm{LS}} = 2\mathrm{t}_{\mathrm{rel}} = 4\mathrm{t}_{\mathrm{MLS}}$.
-/

public section

open scoped BigOperators Matrix NNReal Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2503_02793

section HerbstAndExtremizers

variable {X : Type*} [Fintype X]

private lemma dirichletEnergy_const_mul' (T : Matrix X X ℝ) (π : X → ℝ) (c : ℝ) (f : X → ℝ) :
    dirichletEnergy T π (fun x ↦ c * f x) = c ^ 2 * dirichletEnergy T π f := by
  rw [dirichletEnergy_def, dirichletForm_def,
    show (fun x ↦ c * f x) = c • f from rfl, carreDuChampBilin_smul_left,
    carreDuChampBilin_smul_right, expectation_smul, expectation_smul, ← mul_assoc, ← sq]
  rfl

private lemma continuous_dirichletEnergy' (T : Matrix X X ℝ) (π : X → ℝ) :
    Continuous (dirichletEnergy T π) := by
  have heq : dirichletEnergy T π =
      fun f ↦ ∑ x : X, π x * ((1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) ^ 2) := by
    ext f; simp [dirichletEnergy_apply, expectation_apply, carreDuChamp_apply]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun x _ ↦
    continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ fun y _ ↦
      continuous_const.mul (((continuous_apply y).sub (continuous_apply x)).pow 2)))

private lemma continuous_expectation' (π : X → ℝ) : Continuous (expectation π) :=
  continuous_finsetSum Finset.univ fun x _ ↦ continuous_const.mul (continuous_apply x)

private lemma l2Var_eq_expectation_sub_sq' {π : X → ℝ} (hπ : IsProbDist π) (f : X → ℝ) :
    l2Var π f = expectation π (fun x ↦ (f x - expectation π f) ^ 2) := by
  rw [l2Var_eq_l2Inner_sub_mean hπ, l2Inner_def, expectation_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmean : l2Inner π f (fun _ ↦ 1) = expectation π f := by
    simp [l2Inner_def, expectation_apply]
  rw [hmean, sq]

private lemma l2Var_eq_expectation_sq_sub_sq' (π : X → ℝ) (f : X → ℝ) :
    l2Var π f = expectation π (fun x ↦ f x ^ 2) - expectation π f ^ 2 := by
  rw [l2Var_def, l2Inner_def, l2Inner_def, expectation_apply, expectation_apply]
  simp_rw [mul_one, sq]

private lemma expectation_sq_pos_of_pos' {π : X → ℝ} (hpos : ∀ x, 0 < π x)
    {g : X → ℝ} (hg : ∃ x, g x ≠ 0) : 0 < expectation π (fun x ↦ g x ^ 2) := by
  rcases hg with ⟨x₀, hx₀⟩
  rw [expectation_apply]
  exact (mul_pos (hpos x₀) (sq_pos_of_ne_zero hx₀)).trans_le
    (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hpos x).le (sq_nonneg (g x)))
      (Finset.mem_univ x₀))

private lemma two_mul_sq_add_one_mul_log_le' {t : ℝ} (ht : -1 < t) :
    2 * (1 + t) ^ 2 * Real.log (1 + t) ≤ 2 * t + 3 * t ^ 2 + (2 / 3 : ℝ) * t ^ 3 := by
  let g : ℝ → ℝ := fun u ↦
    2 * u + 3 * u ^ 2 + (2 / 3 : ℝ) * u ^ 3 - 2 * (1 + u) ^ 2 * Real.log (1 + u)
  let g' : ℝ → ℝ := fun u ↦ 4 * u + 2 * u ^ 2 - 4 * (1 + u) * Real.log (1 + u)
  have hg'_deriv (u : ℝ) (hu : -1 < u) : HasDerivAt g' (4 * (u - Real.log (1 + u))) u := by
    have h1 : 0 < 1 + u := by linarith
    have hd1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hdlog : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 + u)⁻¹ u :=
      (hd1.log h1.ne').congr_deriv (by ring)
    have hdpoly : HasDerivAt (fun v : ℝ ↦ 4 * v + 2 * v ^ 2) (4 + 4 * u) u := by
      have h1' : HasDerivAt (fun v : ℝ ↦ 4 * v) 4 u := by simpa using (hasDerivAt_id u).const_mul 4
      have h2' : HasDerivAt (fun v : ℝ ↦ 2 * v ^ 2) (4 * u) u :=
        ((hasDerivAt_pow 2 u).const_mul 2).congr_deriv (by ring)
      exact h1'.add h2'
    have hdp : HasDerivAt (fun v ↦ 4 * (1 + v) * Real.log (1 + v))
        (4 * Real.log (1 + u) + 4) u := by
      have hc : HasDerivAt (fun v ↦ 4 * (1 + v)) 4 u := by
        simpa using (hd1.const_mul 4)
      refine (hc.mul hdlog).congr_deriv ?_
      field_simp [h1.ne']
    exact (hdpoly.sub hdp).congr_deriv (by ring)
  have hg_deriv (u : ℝ) (hu : -1 < u) : HasDerivAt g (g' u) u := by
    have h1 : 0 < 1 + u := by linarith
    have hd1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hdlog : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 + u)⁻¹ u :=
      (hd1.log h1.ne').congr_deriv (by ring)
    have hdpoly : HasDerivAt (fun v : ℝ ↦ 2 * v + 3 * v ^ 2 + (2 / 3 : ℝ) * v ^ 3)
        (2 + 6 * u + 2 * u ^ 2) u := by
      have h1' : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      have h2' : HasDerivAt (fun v : ℝ ↦ 3 * v ^ 2) (6 * u) u :=
        ((hasDerivAt_pow 2 u).const_mul 3).congr_deriv (by ring)
      have h3' : HasDerivAt (fun v : ℝ ↦ (2 / 3 : ℝ) * v ^ 3) (2 * u ^ 2) u :=
        ((hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
      exact (h1'.add h2').add h3'
    have hdp : HasDerivAt (fun v ↦ 2 * (1 + v) ^ 2 * Real.log (1 + v))
        (4 * (1 + u) * Real.log (1 + u) + 2 * (1 + u)) u := by
      have hsq : HasDerivAt (fun v ↦ 2 * (1 + v) ^ 2) (4 * (1 + u)) u :=
        (((hasDerivAt_pow 2 (1 + u)).comp u hd1).const_mul 2).congr_deriv (by ring)
      refine (hsq.mul hdlog).congr_deriv ?_
      field_simp [h1.ne']
    exact (hdpoly.sub hdp).congr_deriv (by dsimp only [g']; ring)
  have hg'_nonneg (u : ℝ) (hu : -1 < u) : 0 ≤ deriv g' u := by
    rw [(hg'_deriv u hu).deriv]
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith
  have hg'_mono : MonotoneOn g' (Set.Ioi (-1)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi (-1))
      (fun u hu ↦ (hg'_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg'_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ hg'_nonneg u (interior_subset hu)
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg_nonneg : ∀ u : ℝ, -1 < u → 0 ≤ g u := by
    have hg0 : g 0 = 0 := by simp [g]
    intro u hu
    rcases le_total 0 u with hu0 | hu0
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun v hv ↦ (hg_deriv v
            (by linarith [Set.mem_Ici.mp hv])).continuousAt.continuousWithinAt)
          (fun v hv ↦ (hg_deriv v (by
            have hv0 : 0 ≤ v := interior_subset hv
            linarith [show (-1 : ℝ) < 0 by norm_num])).differentiableAt.differentiableWithinAt)
          fun v hv ↦ by
            have hv0 : 0 ≤ v := interior_subset hv
            have hvm1 : (-1 : ℝ) < v := by linarith [show (-1 : ℝ) < 0 by norm_num, hv0]
            rw [(hg_deriv v hvm1).deriv, ← hg'0]
            exact hg'_mono (by norm_num : (-1 : ℝ) < 0) hvm1 hv0
      have hle : g 0 ≤ g u := hmono Set.self_mem_Ici hu0 hu0
      linarith
    · have hanti : AntitoneOn g (Set.Ioc (-1) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0)
          (fun v hv ↦ (hg_deriv v hv.1).continuousAt.continuousWithinAt)
          (fun v hv ↦ (hg_deriv v (interior_subset hv).1).differentiableAt.differentiableWithinAt)
          fun v hv ↦ by
            have hvm : v ∈ Set.Ioc (-1) 0 := interior_subset hv
            rw [(hg_deriv v hvm.1).deriv, ← hg'0]
            exact hg'_mono hvm.1 (by norm_num : (-1 : ℝ) < 0) hvm.2
      have hle : g 0 ≤ g u := hanti ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
      linarith
  have hgt0 := hg_nonneg t ht
  dsimp only [g] at hgt0; linarith

private lemma one_add_mul_log_ge_self' {s : ℝ} (hs : 0 ≤ s) : s ≤ (1 + s) * Real.log (1 + s) := by
  have h1 : 0 < 1 + s := by linarith
  have hinv := Real.one_sub_inv_le_log_of_pos h1
  have hmul := mul_le_mul_of_nonneg_left hinv h1.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ h1.ne'] at hmul
  linarith

private lemma entropy_one_add_sq_le' {π : X → ℝ} (hπ : IsProbDist π) {u : X → ℝ}
    (hu_mean : expectation π u = 0) (hu_gt : ∀ x, -1 < u x)
    {M : ℝ} (hu_le : ∀ x, u x ≤ M) :
    entropy π (fun x ↦ (1 + u x) ^ 2) ≤
      (2 + (2 / 3 : ℝ) * M) * expectation π (fun x ↦ u x ^ 2) := by
  have hsq_mean : expectation π (fun x ↦ (1 + u x) ^ 2) = 1 + expectation π (fun x ↦ u x ^ 2) := by
    simp only [expectation_apply]
    have hpt : ∑ x : X, π x * (1 + u x) ^ 2 =
        ((∑ x : X, π x) + 2 * (∑ x : X, π x * u x)) + ∑ x : X, π x * u x ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt, hπ.sum_eq_one, show ∑ x : X, π x * u x = expectation π u from rfl, hu_mean]; ring
  have hlog_sq (x : X) :
      (1 + u x) ^ 2 * Real.log ((1 + u x) ^ 2) = 2 * (1 + u x) ^ 2 * Real.log (1 + u x) := by
    rw [Real.log_pow]; push_cast; ring
  have hpt_bound (x : X) : (1 + u x) ^ 2 * Real.log ((1 + u x) ^ 2) ≤
      2 * u x + (3 + (2 / 3 : ℝ) * M) * u x ^ 2 := by
    rw [hlog_sq x]
    have h1 := two_mul_sq_add_one_mul_log_le' (hu_gt x)
    have h2 : u x ^ 3 ≤ M * u x ^ 2 := by
      calc u x ^ 3 = u x ^ 2 * u x := by ring
        _ ≤ u x ^ 2 * M := mul_le_mul_of_nonneg_left (hu_le x) (sq_nonneg _)
        _ = M * u x ^ 2 := by ring
    linarith
  have hsum1 : expectation π (fun x ↦ (1 + u x) ^ 2 * Real.log ((1 + u x) ^ 2)) ≤
      (3 + (2 / 3 : ℝ) * M) * expectation π (fun x ↦ u x ^ 2) := by
    calc expectation π (fun x ↦ (1 + u x) ^ 2 * Real.log ((1 + u x) ^ 2))
        ≤ expectation π (fun x ↦ 2 * u x + (3 + (2 / 3 : ℝ) * M) * u x ^ 2) :=
          expectation_mono hπ.nonneg hpt_bound
      _ = 2 * expectation π u + (3 + (2 / 3 : ℝ) * M) * expectation π (fun x ↦ u x ^ 2) := by
          simp only [expectation_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (3 + (2 / 3 : ℝ) * M) * expectation π (fun x ↦ u x ^ 2) := by rw [hu_mean]; ring
  have hs_nn : 0 ≤ expectation π (fun x ↦ u x ^ 2) :=
    expectation_nonneg hπ.nonneg fun x ↦ sq_nonneg _
  have hsum2 := one_add_mul_log_ge_self' hs_nn
  rw [entropy_def, hsq_mean]
  linarith

/-- Applying the log-Sobolev inequality to a Dirac mass $\mathbf{1}_{\{x_0\}}$ yields
$\log(1/\pi(x_0)) \le \mathrm{t}_{\mathrm{LS}}(T, \pi)$. -/
theorem log_inv_prob_le_invLogSobolevConst {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    (x₀ : X) :
    Real.log ((π x₀)⁻¹) ≤ invLogSobolevConst T π := by
  classical
  let f : X → ℝ := fun y ↦ if y = x₀ then 1 else 0
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hsqrt : (fun y ↦ Real.sqrt (f y)) = f := by
    ext y; dsimp only [f]; split_ifs <;> simp
  have hmean : expectation π f = π x₀ := by
    rw [expectation_apply, Finset.sum_eq_single x₀]
    · simp [f]
    · intro y _ hy; simp [f, hy]
    · intro hmem; exact absurd (Finset.mem_univ x₀) hmem
  have hent : entropy π f = π x₀ * Real.log ((π x₀)⁻¹) := by
    have hlog0 : expectation π (fun y ↦ f y * Real.log (f y)) = 0 := by
      rw [expectation_apply]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      dsimp only [f]; split_ifs <;> simp
    rw [entropy_def, hlog0, hmean, Real.log_inv]
    ring
  have hE_le : dirichletEnergy T π f ≤ π x₀ := by
    rw [dirichletEnergy_apply, expectation_apply]
    have hsplit : ∑ x : X, π x * carreDuChamp T f x =
        π x₀ * carreDuChamp T f x₀ + ∑ x ∈ Finset.univ.erase x₀, π x * carreDuChamp T f x :=
      (Finset.add_sum_erase Finset.univ (fun x ↦ π x * carreDuChamp T f x)
        (Finset.mem_univ x₀)).symm
    have hx₀ : carreDuChamp T f x₀ ≤ 1 / 2 := by
      rw [carreDuChamp_apply]
      have hsum : ∑ y : X, T x₀ y * (f y - f x₀) ^ 2 ≤ ∑ y : X, T x₀ y := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hsq : (f y - f x₀) ^ 2 ≤ 1 := by
          dsimp only [f]; split_ifs <;> norm_num
        nlinarith [hT.nonneg x₀ y]
      rw [hT.2 x₀] at hsum
      linarith
    have hrest : ∑ x ∈ Finset.univ.erase x₀, π x * carreDuChamp T f x ≤ (1 / 2 : ℝ) * π x₀ := by
      have hterm (x : X) (hx : x ≠ x₀) : carreDuChamp T f x = (1 / 2 : ℝ) * T x x₀ := by
        rw [carreDuChamp_apply]
        congr 1
        rw [Finset.sum_eq_single x₀]
        · simp [f, hx]
        · intro y _ hy; simp [f, hx, hy]
        · intro hmem; exact absurd (Finset.mem_univ x₀) hmem
      have heq : ∑ x ∈ Finset.univ.erase x₀, π x * carreDuChamp T f x =
          (1 / 2 : ℝ) * ∑ x ∈ Finset.univ.erase x₀, π x * T x x₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hterm x (Finset.ne_of_mem_erase hx)]; ring
      rw [heq]
      have hsum_le : ∑ x ∈ Finset.univ.erase x₀, π x * T x x₀ ≤ ∑ x : X, π x * T x x₀ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun x _ _ ↦
          mul_nonneg (hπ.nonneg x) (hT.nonneg x x₀)
      have hstat : ∑ x : X, π x * T x x₀ = π x₀ := congr_fun (hrev.isStationaryMeasure hT) x₀
      rw [hstat] at hsum_le
      linarith
    have h1 : π x₀ * carreDuChamp T f x₀ ≤ (1 / 2 : ℝ) * π x₀ := by
      have := mul_le_mul_of_nonneg_left hx₀ (hπ.nonneg x₀)
      linarith
    rw [hsplit]; linarith
  have hlsi := entropy_le_invLogSobolevConst_mul_of_nonneg hT hIrr hπ hrev hf_nn
  rw [hsqrt, hent] at hlsi
  have hπ_pos := prob_pos hT hIrr hπ hrev x₀
  have hmul := hlsi.trans (mul_le_mul_of_nonneg_left hE_le
    (invLogSobolevConst_nonneg hT hIrr hπ hrev))
  exact le_of_mul_le_mul_left (by linarith) hπ_pos

private lemma exp_sub_one_mul_le {u : ℝ} (hu : 0 ≤ u) :
    (Real.exp u - 1) * u ≤ ((Real.exp u + 1) / 2) * u ^ 2 := by
  let G : ℝ → ℝ := fun t ↦ ((Real.exp t + 1) / 2) * t ^ 2 - (Real.exp t - 1) * t
  let G' : ℝ → ℝ := fun t ↦ (t ^ 2 / 2) * Real.exp t + t - Real.exp t + 1
  let G'' : ℝ → ℝ := fun t ↦ (t + t ^ 2 / 2 - 1) * Real.exp t + 1
  have hG'_deriv (t : ℝ) : HasDerivAt G' (G'' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * Real.exp s)
        (t * Real.exp t + (t ^ 2 / 2) * Real.exp t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      refine (hp.mul (Real.hasDerivAt_exp t)).congr_deriv ?_; ring
    have h2 := ((h1.add (hasDerivAt_id t)).sub (Real.hasDerivAt_exp t)).add_const (1 : ℝ)
    exact h2.congr_deriv (by dsimp only [G'']; ring)
  have hG''_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ G'' t := by
    have hG''_deriv (t : ℝ) : HasDerivAt G'' ((2 * t + t ^ 2 / 2) * Real.exp t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2 - 1) (1 + t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
        exact (((hasDerivAt_id t).add hsq).sub_const 1).congr_deriv (by ring)
      exact ((hp.mul (Real.hasDerivAt_exp t)).add_const 1).congr_deriv (by ring)
    have hmono : MonotoneOn G'' (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hG''_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hG''_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht0 : 0 ≤ t := interior_subset ht
          rw [(hG''_deriv t).deriv]
          have : 0 ≤ 2 * t + t ^ 2 / 2 := by nlinarith [sq_nonneg t]
          exact mul_nonneg this (Real.exp_nonneg t)
    intro t ht
    have h0 : G'' 0 ≤ G'' t := hmono Set.self_mem_Ici ht ht
    have hG0 : G'' 0 = 0 := by simp [G'']
    linarith
  have hG_deriv (t : ℝ) : HasDerivAt G (G' t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((Real.exp s + 1) / 2) * s ^ 2)
        ((Real.exp t / 2) * t ^ 2 + ((Real.exp t + 1) / 2) * (2 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (Real.exp s + 1) / 2) (Real.exp t / 2) t := by
        simpa using ((Real.hasDerivAt_exp t).add_const 1).div_const 2
      have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact hp.mul hq
    have h2 : HasDerivAt (fun s : ℝ ↦ (Real.exp s - 1) * s)
        (Real.exp t * t + (Real.exp t - 1) * 1) t :=
      ((Real.hasDerivAt_exp t).sub_const 1).mul (hasDerivAt_id t)
    exact (h1.sub h2).congr_deriv (by dsimp only [G']; ring)
  have hG'_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ G' t := by
    have hmono : MonotoneOn G' (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hG'_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hG'_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [(hG'_deriv t).deriv]
          exact hG''_nonneg t (interior_subset ht)
    intro t ht
    have h0 : G' 0 ≤ G' t := hmono Set.self_mem_Ici ht ht
    have hG0 : G' 0 = 0 := by simp [G']
    linarith
  have hmono : MonotoneOn G (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hG_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hG_deriv t).deriv]
        exact hG'_nonneg t (interior_subset ht)
  have h0 : G 0 ≤ G u := hmono Set.self_mem_Ici hu hu
  have hG0 : G 0 = 0 := by simp [G]
  dsimp only [G] at h0
  linarith

private lemma exp_sub_mul_le (a b : ℝ) :
    (Real.exp b - Real.exp a) * (b - a) ≤ ((Real.exp a + Real.exp b) / 2) * (b - a) ^ 2 := by
  rcases le_total a b with hab | hba
  · have hu : 0 ≤ b - a := sub_nonneg.mpr hab
    have h1 := mul_le_mul_of_nonneg_left (exp_sub_one_mul_le hu) (Real.exp_nonneg a)
    have h2 : Real.exp a * (Real.exp (b - a) - 1) = Real.exp b - Real.exp a := by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
    have h3 : Real.exp a * ((Real.exp (b - a) + 1) / 2) = (Real.exp a + Real.exp b) / 2 := by
      rw [mul_div_assoc', mul_add, ← Real.exp_add, add_sub_cancel, mul_one, add_comm]
    calc (Real.exp b - Real.exp a) * (b - a)
        = Real.exp a * ((Real.exp (b - a) - 1) * (b - a)) := by rw [← h2]; ring
      _ ≤ Real.exp a * (((Real.exp (b - a) + 1) / 2) * (b - a) ^ 2) := h1
      _ = ((Real.exp a + Real.exp b) / 2) * (b - a) ^ 2 := by rw [← h3]; ring
  · have hu : 0 ≤ a - b := sub_nonneg.mpr hba
    have h1 := mul_le_mul_of_nonneg_left (exp_sub_one_mul_le hu) (Real.exp_nonneg b)
    have h2 : Real.exp b * (Real.exp (a - b) - 1) = Real.exp a - Real.exp b := by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
    have h3 : Real.exp b * ((Real.exp (a - b) + 1) / 2) = (Real.exp a + Real.exp b) / 2 := by
      rw [mul_div_assoc', mul_add, ← Real.exp_add, add_sub_cancel, mul_one]
    calc (Real.exp b - Real.exp a) * (b - a)
        = (Real.exp a - Real.exp b) * (a - b) := by ring
      _ = Real.exp b * ((Real.exp (a - b) - 1) * (a - b)) := by rw [← h2]; ring
      _ ≤ Real.exp b * (((Real.exp (a - b) + 1) / 2) * (a - b) ^ 2) := h1
      _ = ((Real.exp a + Real.exp b) / 2) * (b - a) ^ 2 := by rw [← h3]; ring

private lemma dirichletForm_exp_le {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hlip : lipConst T f ≤ 1) (lam : ℝ) :
    dirichletForm T π (fun x ↦ Real.exp (lam * f x)) (fun x ↦ lam * f x) ≤
      (lam ^ 2 / 2) * expectation π (fun x ↦ Real.exp (lam * f x)) := by
  rw [dirichletForm_apply, expectation_apply]
  have hsum : ∑ x : X, π x * ((1 / 2 : ℝ) * ∑ y : X,
      T x y * (Real.exp (lam * f y) - Real.exp (lam * f x)) * (lam * f y - lam * f x)) ≤
      ∑ x : X, π x * ((1 / 2 : ℝ) * ∑ y : X,
        T x y * (((Real.exp (lam * f x) + Real.exp (lam * f y)) / 2) * lam ^ 2)) := by
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)) (hπ.nonneg x)
    rcases (hT.nonneg x y).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have h1 := exp_sub_mul_le (lam * f x) (lam * f y)
      have hdiff : |f y - f x| ≤ 1 := by
        rw [abs_sub_comm]; exact (abs_sub_le_lipConst f hpos).trans hlip
      have hsq : (f y - f x) ^ 2 ≤ 1 := by
        have habs := abs_le.mp hdiff
        nlinarith [habs.1, habs.2]
      have hlam_sq : (lam * f y - lam * f x) ^ 2 ≤ lam ^ 2 := by
        calc (lam * f y - lam * f x) ^ 2 = lam ^ 2 * (f y - f x) ^ 2 := by ring
          _ ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
          _ = lam ^ 2 := mul_one _
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hlam_sq (by positivity))
      nlinarith [hpos.le]
  have hrhs : ∑ x : X, π x * ((1 / 2 : ℝ) * ∑ y : X,
      T x y * (((Real.exp (lam * f x) + Real.exp (lam * f y)) / 2) * lam ^ 2)) =
      (lam ^ 2 / 2) * ∑ x : X, π x * Real.exp (lam * f x) := by
    have hsplit : ∑ x : X, π x * ((1 / 2 : ℝ) * ∑ y : X,
        T x y * (((Real.exp (lam * f x) + Real.exp (lam * f y)) / 2) * lam ^ 2)) =
        (lam ^ 2 / 4) * ((∑ x : X, ∑ y : X, π x * T x y * Real.exp (lam * f x)) +
          (∑ x : X, ∑ y : X, π x * T x y * Real.exp (lam * f y))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hs1 : ∑ x : X, ∑ y : X, π x * T x y * Real.exp (lam * f x) =
        ∑ x : X, π x * Real.exp (lam * f x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have : ∑ y : X, π x * T x y * Real.exp (lam * f x) =
          (π x * Real.exp (lam * f x)) * ∑ y : X, T x y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this, hT.2 x, mul_one]
    have hs2 : ∑ x : X, ∑ y : X, π x * T x y * Real.exp (lam * f y) =
        ∑ y : X, π y * Real.exp (lam * f y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hstat : ∑ x : X, π x * T x y = π y := congr_fun (hrev.isStationaryMeasure hT) y
      rw [← Finset.sum_mul, hstat]
    rw [hsplit, hs1, hs2]; ring
  linarith

/-- Discrete Herbst argument: under MLSI, any mean-zero $1$-Lipschitz observable satisfies
$\mathbf{E}_\pi[e^{\lambda f}] \le \exp(\mathrm{t}_{\mathrm{MLS}} \lambda^2 / 2)$ for all
$\lambda \ge 0$. -/
theorem expectation_exp_mul_le_of_lipConst_le_one {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hmean : expectation π f = 0) (hlip : lipConst T f ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    expectation π (fun x ↦ Real.exp (lam * f x)) ≤
      Real.exp (invModLogSobolevConst T π * lam ^ 2 / 2) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp [hπ.sum_eq_one]
  let Λ : ℝ → ℝ := fun t ↦ expectation π (fun x ↦ Real.exp (t * f x))
  let Λ' : ℝ → ℝ := fun t ↦ expectation π (fun x ↦ f x * Real.exp (t * f x))
  have hΛ_pos (t : ℝ) : 0 < Λ t := by
    obtain ⟨x₀⟩ := hπ.nonempty
    have hπ_pos := prob_pos hT hIrr hπ hrev x₀
    dsimp only [Λ]
    rw [expectation_apply]
    exact (mul_pos hπ_pos (Real.exp_pos (t * f x₀))).trans_le
      (Finset.single_le_sum (f := fun x : X ↦ π x * Real.exp (t * f x))
        (fun x _ ↦ mul_nonneg (hπ.nonneg x) (Real.exp_nonneg _)) (Finset.mem_univ x₀))
  have hΛ_deriv (t : ℝ) : HasDerivAt Λ (Λ' t) t := by
    have hterm (x : X) :
        HasDerivAt (fun s : ℝ ↦ π x * Real.exp (s * f x)) (π x * (f x * Real.exp (t * f x))) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ s * f x) (f x) t := by
        simpa using (hasDerivAt_id t).mul_const (f x)
      exact ((hd.exp).const_mul (π x)).congr_deriv (by ring)
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ x : X, π x * Real.exp (s * f x))
        (∑ x : X, π x * (f x * Real.exp (t * f x))) t :=
      HasDerivAt.fun_sum fun x _ ↦ hterm x
    simpa only [Λ, Λ', expectation_apply] using hsum
  let L : ℝ → ℝ := fun t ↦ Real.log (Λ t)
  have hL_deriv (t : ℝ) : HasDerivAt L (Λ' t / Λ t) t :=
    (hΛ_deriv t).log (hΛ_pos t).ne'
  let c : ℝ := invModLogSobolevConst T π / 2
  let H : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else L t / t
  have hH_cont : ContinuousOn H (Set.Ici 0) := by
    intro t ht
    rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · have hL0 : L 0 = 0 := by simp [L, Λ, hπ.sum_eq_one]
      have hL'0 : Λ' 0 / Λ 0 = 0 := by
        have h1 : Λ' 0 = 0 := by simpa [Λ'] using hmean
        rw [h1, zero_div]
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hL_deriv 0)
      rw [hL0, hL'0] at hslope
      have hnhds : Tendsto (fun s : ℝ ↦ L s / s) (𝓝[>] 0) (𝓝 0) := by
        have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
        exact (hslope.mono_left hsub).congr fun s ↦ by simp [div_eq_inv_mul]
      rw [Metric.continuousWithinAt_iff]
      intro ε' hε'
      obtain ⟨δ', hδ', hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hnhds ε' hε'
      refine ⟨δ', hδ', fun s hs hdist ↦ ?_⟩
      rcases (Set.mem_Ici.mp hs).eq_or_lt with rfl | hs_pos
      · simpa [H] using hε'
      · have hs_mem : s ∈ Set.Ioi (0 : ℝ) := hs_pos
        have hb := hball hs_mem hdist
        simpa [H, not_le.mpr hs_pos] using hb
    · have hcont_at : ContinuousAt (fun s : ℝ ↦ L s / s) t :=
        (hL_deriv t).continuousAt.div continuousAt_id ht_pos.ne'
      have hev : (fun s : ℝ ↦ L s / s) =ᶠ[𝓝 t] H :=
        (eventually_gt_nhds ht_pos).mono fun s hs ↦ by simp [H, not_le.mpr hs]
      exact (hcont_at.congr_of_eventuallyEq hev.symm).continuousWithinAt
  have hH_deriv (t : ℝ) (ht : 0 < t) :
      HasDerivAt H ((t * Λ' t - Λ t * L t) / (t ^ 2 * Λ t)) t := by
    have hq : HasDerivAt (fun s : ℝ ↦ L s / s) ((t * Λ' t - Λ t * L t) / (t ^ 2 * Λ t)) t := by
      refine ((hL_deriv t).div (hasDerivAt_id t) ht.ne').congr_deriv ?_
      simp only [id_eq]; field_simp [ht.ne', (hΛ_pos t).ne']
    have hev : (fun s : ℝ ↦ L s / s) =ᶠ[𝓝 t] H :=
      (eventually_gt_nhds ht).mono fun s hs ↦ by simp [H, not_le.mpr hs]
    exact hq.congr_of_eventuallyEq hev.symm
  let Φ : ℝ → ℝ := fun t ↦ c * t - H t
  have hΦ_mono : MonotoneOn Φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuousOn_const.mul continuousOn_id |>.sub hH_cont)
      (fun t ht ↦ by
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact (((hasDerivAt_id t).const_mul c).sub
          (hH_deriv t ht0)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        have hc0 : HasDerivAt (fun y : ℝ ↦ c * y) (c * 1) t := (hasDerivAt_id t).const_mul c
        have hd : HasDerivAt Φ (c - (t * Λ' t - Λ t * L t) / (t ^ 2 * Λ t)) t :=
          (hc0.sub (hH_deriv t ht0)).congr_deriv (by ring)
        rw [hd.deriv, sub_nonneg, div_le_iff₀ (mul_pos (sq_pos_of_pos ht0) (hΛ_pos t))]
        have hent_eq : entropy π (fun x ↦ Real.exp (t * f x)) = t * Λ' t - Λ t * L t := by
          rw [entropy_def]
          have h1 : expectation π (fun x ↦ Real.exp (t * f x) * Real.log (Real.exp (t * f x))) =
              t * Λ' t := by
            simp only [Real.log_exp, Λ', expectation_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
          rw [h1]
        have hmlsi := entropy_le_invModLogSobolevConst_mul hT hIrr hπ hrev
          (fun x ↦ Real.exp_pos (t * f x))
        have hlog_eq : (fun x ↦ Real.log (Real.exp (t * f x))) = fun x ↦ t * f x := by
          ext x; exact Real.log_exp _
        rw [hent_eq, hlog_eq] at hmlsi
        have hdir := dirichletForm_exp_le hT hπ hrev hlip t
        have hmls_nn := invModLogSobolevConst_nonneg hT hIrr hπ hrev
        have hbound : t * Λ' t - Λ t * L t ≤
            invModLogSobolevConst T π * ((t ^ 2 / 2) * Λ t) :=
          hmlsi.trans (mul_le_mul_of_nonneg_left hdir hmls_nn)
        dsimp only [c]; linarith
  have hΦ0 : Φ 0 ≤ Φ lam := hΦ_mono Set.self_mem_Ici hlam_pos.le hlam_pos.le
  have hH_le : L lam / lam ≤ c * lam := by
    have h0 : Φ 0 = 0 := by simp [Φ, H]
    have hlam_eq : Φ lam = c * lam - L lam / lam := by simp [Φ, H, not_le.mpr hlam_pos]
    linarith
  have hL_le : L lam ≤ invModLogSobolevConst T π * lam ^ 2 / 2 := by
    rw [div_le_iff₀ hlam_pos] at hH_le
    dsimp only [c] at hH_le; linarith
  calc expectation π (fun x ↦ Real.exp (lam * f x))
      = Real.exp (L lam) := (Real.exp_log (hΛ_pos lam)).symm
    _ ≤ Real.exp (invModLogSobolevConst T π * lam ^ 2 / 2) := Real.exp_le_exp.mpr hL_le

/-- Oscillation bound $\max f - \min f \le \sqrt{2}\,\mathrm{t}_{\mathrm{LS}}(T, \pi)$ for any
$1$-Lipschitz observable $f : X \to \mathbb{R}$. -/
theorem osc_le_sqrt_two_mul_invLogSobolevConst {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hlip : lipConst T f ≤ 1) (x y : X) :
    f y - f x ≤ Real.sqrt 2 * invLogSobolevConst T π := by
  have hupper (g : X → ℝ) (hg_mean : expectation π g = 0) (hg_lip : lipConst T g ≤ 1) (z : X) :
      g z ≤ invLogSobolevConst T π / Real.sqrt 2 := by
    have hls_nn := invLogSobolevConst_nonneg hT hIrr hπ hrev
    rcases le_or_gt (g z) 0 with hgz | hgz
    · exact hgz.trans (div_nonneg hls_nn (Real.sqrt_nonneg 2))
    · have hquad (lam : ℝ) (hlam : 0 ≤ lam) :
          lam * g z - invModLogSobolevConst T π * lam ^ 2 / 2 ≤ invLogSobolevConst T π := by
        have hexp := expectation_exp_mul_le_of_lipConst_le_one hT hIrr hπ hrev hg_mean hg_lip hlam
        have hπ_pos := prob_pos hT hIrr hπ hrev z
        have hpt : π z * Real.exp (lam * g z) ≤ expectation π (fun w ↦ Real.exp (lam * g w)) := by
          rw [expectation_apply]
          exact Finset.single_le_sum (f := fun w : X ↦ π w * Real.exp (lam * g w))
            (fun w _ ↦ mul_nonneg (hπ.nonneg w) (Real.exp_nonneg _)) (Finset.mem_univ z)
        have hratio : Real.exp (lam * g z) ≤
            (π z)⁻¹ * Real.exp (invModLogSobolevConst T π * lam ^ 2 / 2) := by
          rw [inv_mul_eq_div, le_div_iff₀' hπ_pos]
          linarith
        have hlog := Real.log_le_log (Real.exp_pos _) hratio
        rw [Real.log_exp, Real.log_mul (inv_ne_zero hπ_pos.ne') (Real.exp_pos _).ne',
          Real.log_exp] at hlog
        linarith [log_inv_prob_le_invLogSobolevConst hT hIrr hπ hrev z]
      rcases (invModLogSobolevConst_nonneg hT hIrr hπ hrev).eq_or_lt with hmls0 | hmls_pos
      · have h1 := hquad ((invLogSobolevConst T π + 1) / g z) (by positivity)
        rw [← hmls0, zero_mul, zero_div, sub_zero, div_mul_cancel₀ _ hgz.ne'] at h1
        linarith
      · have h1 := hquad (g z / invModLogSobolevConst T π) (by positivity)
        have hsq_le : g z ^ 2 ≤ 2 * invModLogSobolevConst T π * invLogSobolevConst T π := by
          have hsimp : (g z / invModLogSobolevConst T π) * g z -
              invModLogSobolevConst T π * (g z / invModLogSobolevConst T π) ^ 2 / 2 =
              g z ^ 2 / (2 * invModLogSobolevConst T π) := by
            field_simp [hmls_pos.ne']; ring
          rw [hsimp, div_le_iff₀ (by positivity)] at h1
          linarith
        have h4 := four_mul_invModLogSobolevConst_le_invLogSobolevConst hT hIrr hπ hrev
        have hsq_bound : g z ^ 2 ≤ (invLogSobolevConst T π / Real.sqrt 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith
        nlinarith [Real.sqrt_nonneg 2, div_nonneg hls_nn (Real.sqrt_nonneg 2)]
  let f₀ : X → ℝ := fun z ↦ f z - expectation π f
  have hf₀_mean : expectation π f₀ = 0 := by
    simp only [f₀]
    rw [show (fun z ↦ f z - expectation π f) = f - fun _ ↦ expectation π f from rfl,
      expectation_sub, expectation_const hπ, sub_self]
  have hf₀_lip : lipConst T f₀ ≤ 1 := by
    have heq : lipConst T f₀ = lipConst T f := by
      simp only [f₀, sub_eq_add_neg, lipConst_add_const]
    rw [heq]; exact hlip
  have hneg_mean : expectation π (-f₀) = 0 := by
    rw [show -f₀ = (-1 : ℝ) • f₀ by ext z; simp, expectation_smul, hf₀_mean, mul_zero]
  have hneg_lip : lipConst T (-f₀) ≤ 1 := by
    rw [lipConst_neg]; exact hf₀_lip
  have hy := hupper f₀ hf₀_mean hf₀_lip y
  have hx : -f₀ x ≤ invLogSobolevConst T π / Real.sqrt 2 := hupper (-f₀) hneg_mean hneg_lip x
  have hdiff : f y - f x = f₀ y - f₀ x := by simp [f₀]
  have htwo : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]
  calc f y - f x = f₀ y - f₀ x := hdiff
    _ ≤ 2 * (invLogSobolevConst T π / Real.sqrt 2) := by linarith
    _ = (2 / Real.sqrt 2) * invLogSobolevConst T π := by ring
    _ = Real.sqrt 2 * invLogSobolevConst T π := by rw [htwo]

/-- **Lemma 1** (Section 2.1): For any irreducible reversible Markov chain,
$\mathrm{diam}_T \le \sqrt{2}\,\mathrm{t}_{\mathrm{LS}}(T, \pi)$. -/
theorem graphDiam_le_sqrt_two_mul_invLogSobolevConst {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    (graphDiam T : ℝ) ≤ Real.sqrt 2 * invLogSobolevConst T π := by
  have : Nonempty X := hπ.nonempty
  obtain ⟨x, y, hxy⟩ := exists_graphDist_eq_graphDiam T
  have hsym := hasSymmetricSupport_of_reversible hT hIrr hπ hrev
  have hosc := osc_le_sqrt_two_mul_invLogSobolevConst hT hIrr hπ hrev
    (lipConst_graphDist_le_one hIrr hsym x) x y
  rw [graphDist_self, Nat.cast_zero, sub_zero, hxy] at hosc
  exact hosc

/-- **Lemma 2 (first part)** (Section 2.1, eq. (14)): If
$f : X \to (0, \infty)$ achieves equality in the log-Sobolev inequality, then
$g := \sqrt{f / \mathbf{E}_\pi[f]}$ satisfies
$\mathrm{t}_{\mathrm{LS}} \mathcal{L} g + 2 g \log g = 0$. -/
theorem lsi_extremizer_euler_lagrange {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hf : ∀ x, 0 < f x)
    (hext : entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))) :
    let g : X → ℝ := fun x ↦ Real.sqrt (f x / expectation π f)
    ∀ x, invLogSobolevConst T π * generator T g x + 2 * g x * Real.log (g x) = 0 := by
  intro g x₀
  have hEf_pos : 0 < expectation π f := by
    obtain ⟨z₀⟩ := hπ.nonempty
    rw [expectation_apply]
    exact (mul_pos (prob_pos hT hIrr hπ hrev z₀) (hf z₀)).trans_le
      (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hπ.nonneg z) (hf z).le) (Finset.mem_univ z₀))
  have hg_pos (x : X) : 0 < g x := Real.sqrt_pos.mpr (div_pos (hf x) hEf_pos)
  have hg_sq (x : X) : g x ^ 2 = f x / expectation π f :=
    Real.sq_sqrt (div_nonneg (hf x).le hEf_pos.le)
  have hg_norm : expectation π (fun x ↦ g x ^ 2) = 1 := by
    have hpt : expectation π (fun x ↦ g x ^ 2) = expectation π f * (expectation π f)⁻¹ := by
      simp only [hg_sq, expectation_apply, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hpt]
    exact mul_inv_cancel₀ hEf_pos.ne'
  have hg_ext : entropy π (fun x ↦ g x ^ 2) = invLogSobolevConst T π * dirichletEnergy T π g := by
    have h1 : (fun x ↦ g x ^ 2) = fun x ↦ (expectation π f)⁻¹ * f x := by
      ext x; rw [hg_sq x, div_eq_inv_mul]
    have h2 : g = fun x ↦ Real.sqrt ((expectation π f)⁻¹) * Real.sqrt (f x) := by
      ext x; dsimp only [g]; rw [div_eq_inv_mul, Real.sqrt_mul (inv_nonneg.mpr hEf_pos.le)]
    rw [h1, entropy_const_mul π (inv_nonneg.mpr hEf_pos.le), hext, h2,
      dirichletEnergy_const_mul', Real.sq_sqrt (inv_nonneg.mpr hEf_pos.le)]
    ring
  let h : X → ℝ := fun x ↦ invLogSobolevConst T π * generator T g x + 2 * g x * Real.log (g x)
  let Φ : ℝ → ℝ := fun t ↦
    invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ g x + t * h x) -
      entropy π (fun x ↦ (g x + t * h x) ^ 2)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hg_ext]
  obtain ⟨gmin, hgmin_pos, hgmin_le⟩ : ∃ gmin : ℝ, 0 < gmin ∧ ∀ x, gmin ≤ g x := by
    have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty_iff.mpr hπ.nonempty
    obtain ⟨xm, _, hxm⟩ := Finset.exists_min_image Finset.univ g hne
    exact ⟨g xm, hg_pos xm, fun x ↦ hxm x (Finset.mem_univ x)⟩
  let Mh : ℝ := ∑ x : X, |h x|
  have hMh_nn : 0 ≤ Mh := Finset.sum_nonneg fun x _ ↦ abs_nonneg _
  let δ : ℝ := gmin / (2 * (Mh + 1))
  have hδ_pos : 0 < δ := by positivity
  have hball : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ x : X, 0 < g x + t * h x := by
    intro t ht x
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have h1 : |t * h x| ≤ gmin / 2 := by
      rw [abs_mul]
      have hhx : |h x| ≤ Mh :=
        Finset.single_le_sum (fun y _ ↦ abs_nonneg (h y)) (Finset.mem_univ x)
      calc |t| * |h x| ≤ δ * Mh := mul_le_mul ht.le hhx (abs_nonneg _) hδ_pos.le
        _ ≤ δ * (Mh + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        _ = gmin / 2 := by dsimp only [δ]; field_simp [show (0 : ℝ) < Mh + 1 by linarith]
    linarith [(abs_le.mp h1).1, hgmin_le x]
  have hmin : IsLocalMin Φ 0 := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) fun t ht ↦ ?_
    rw [hΦ0]
    have hgt_pos := hball t ht
    have hsq_pos (x : X) : 0 < (g x + t * h x) ^ 2 := sq_pos_of_pos (hgt_pos x)
    have hlsi := entropy_le_invLogSobolevConst_mul hT hIrr hπ hrev hsq_pos
    have hsqrt_eq : (fun x ↦ Real.sqrt ((g x + t * h x) ^ 2)) = fun x ↦ g x + t * h x := by
      ext x; exact Real.sqrt_sq (hgt_pos x).le
    rw [hsqrt_eq] at hlsi
    dsimp only [Φ]; linarith
  have hE_deriv : HasDerivAt (fun t : ℝ ↦ dirichletEnergy T π (fun x ↦ g x + t * h x))
      (-2 * expectation π (fun x ↦ h x * generator T g x)) 0 := by
    have heq : (fun t : ℝ ↦ dirichletEnergy T π (fun x ↦ g x + t * h x)) =
        fun t : ℝ ↦ dirichletEnergy T π g + 2 * t * dirichletForm T π g h +
          t ^ 2 * dirichletEnergy T π h := by
      ext t
      simp only [dirichletEnergy_apply, dirichletForm_apply, carreDuChamp_apply,
        expectation_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1; ext y; ring
    rw [heq]
    have hc0 : HasDerivAt (fun _ : ℝ ↦ dirichletEnergy T π g) 0 0 := hasDerivAt_const 0 _
    have ha : HasDerivAt (fun t : ℝ ↦ 2 * t * dirichletForm T π g h)
        (2 * 1 * dirichletForm T π g h) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (dirichletForm T π g h)
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 * dirichletEnergy T π h)
        ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * dirichletEnergy T π h) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const (dirichletEnergy T π h)
    refine ((hc0.add ha).add hb).congr_deriv ?_
    rw [dirichletForm_symm, dirichletForm_eq_neg_expectation_mul_generator hrev h g]
    ring
  have hent_deriv : HasDerivAt (fun t : ℝ ↦ entropy π (fun x ↦ (g x + t * h x) ^ 2))
      (4 * expectation π (fun x ↦ h x * (g x * Real.log (g x)))) 0 := by
    let φ : ℝ → X → ℝ := fun t x ↦ (g x + t * h x) ^ 2
    have hφ_deriv (t : ℝ) (x : X) :
        HasDerivAt (fun s : ℝ ↦ φ s x) (2 * (g x + t * h x) * h x) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ g x + s * h x) (h x) t := by
        simpa using ((hasDerivAt_id t).mul_const (h x)).const_add (g x)
      exact (hd1.pow 2).congr_deriv (by ring)
    have hterm_deriv (x : X) :
        HasDerivAt (fun s : ℝ ↦ π x * (φ s x * Real.log (φ s x)))
          (π x * (2 * g x * h x * (Real.log (g x ^ 2) + 1))) 0 := by
      have hpos0 : 0 < φ 0 x := by simp [φ, sq_pos_of_pos (hg_pos x)]
      have hlog := (hφ_deriv 0 x).log hpos0.ne'
      have hmul := ((hφ_deriv 0 x).mul hlog).const_mul (π x)
      refine hmul.congr_deriv ?_
      dsimp only [φ]
      simp only [zero_mul, add_zero]
      field_simp [(hg_pos x).ne']
    have hs1 : HasDerivAt (fun s : ℝ ↦ expectation π (fun x ↦ φ s x * Real.log (φ s x)))
        (expectation π (fun x ↦ 2 * g x * h x * (Real.log (g x ^ 2) + 1))) 0 := by
      simpa only [expectation_apply] using HasDerivAt.fun_sum fun x _ ↦ hterm_deriv x
    have hmean_deriv : HasDerivAt (fun s : ℝ ↦ expectation π (φ s))
        (expectation π (fun x ↦ 2 * g x * h x)) 0 := by
      have hsum : HasDerivAt (fun s : ℝ ↦ ∑ x : X, π x * φ s x)
          (∑ x : X, π x * (2 * (g x + 0 * h x) * h x)) 0 :=
        HasDerivAt.fun_sum fun x _ ↦ (hφ_deriv 0 x).const_mul (π x)
      simp only [zero_mul, add_zero] at hsum
      simpa only [expectation_apply] using hsum
    have hmean0 : expectation π (φ 0) = 1 := by simpa [φ] using hg_norm
    have hs2 : HasDerivAt (fun s : ℝ ↦ expectation π (φ s) * Real.log (expectation π (φ s)))
        (expectation π (fun x ↦ 2 * g x * h x)) 0 := by
      have hlog := hmean_deriv.log (by rw [hmean0]; norm_num : expectation π (φ 0) ≠ 0)
      refine (hmean_deriv.mul hlog).congr_deriv ?_
      rw [hmean0]; simp
    have hent_eq : (fun s : ℝ ↦ entropy π (fun x ↦ (g x + s * h x) ^ 2)) =
        fun s : ℝ ↦ expectation π (fun x ↦ φ s x * Real.log (φ s x)) -
          expectation π (φ s) * Real.log (expectation π (φ s)) := by
      ext s; simp [entropy_def, φ]
    rw [hent_eq]
    refine (hs1.sub hs2).congr_deriv ?_
    simp only [expectation_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.log_pow]; push_cast; ring
  have hΦ_deriv : HasDerivAt Φ (-2 * expectation π (fun x ↦ h x ^ 2)) 0 := by
    refine ((hE_deriv.const_mul (invLogSobolevConst T π)).sub hent_deriv).congr_deriv ?_
    simp only [h, expectation_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hzero := hmin.hasDerivAt_eq_zero hΦ_deriv
  have hsum0 : ∑ x : X, π x * h x ^ 2 = 0 := by
    rw [expectation_apply] at hzero; linarith
  have hterm0 : π x₀ * h x₀ ^ 2 = 0 := by
    have hle := Finset.single_le_sum (fun x _ ↦ mul_nonneg (hπ.nonneg x) (sq_nonneg (h x)))
      (Finset.mem_univ x₀)
    have hnn := mul_nonneg (hπ.nonneg x₀) (sq_nonneg (h x₀))
    linarith
  rcases mul_eq_zero.mp hterm0 with hπ0 | hh0
  · exact absurd hπ0 (prob_pos hT hIrr hπ hrev x₀).ne'
  · exact sq_eq_zero_iff.mp hh0

/-- **Lemma 2 (second part)** (Section 2.1): If no non-constant positive function
achieves equality in the log-Sobolev inequality, then
$\mathrm{t}_{\mathrm{LS}}(T, \pi) = 2\mathrm{t}_{\mathrm{rel}}(T, \pi) =
4\mathrm{t}_{\mathrm{MLS}}(T, \pi)$. -/
theorem invLogSobolevConst_eq_of_no_nonconst_extremizer {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π)
    (hno : ∀ f : X → ℝ, (∀ x, 0 < f x) →
      entropy π f = invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) →
      ∃ c : ℝ, f = fun _ ↦ c) :
    invLogSobolevConst T π = 2 * relaxationTime T π ∧
      2 * relaxationTime T π = 4 * invModLogSobolevConst T π := by
  classical
  have h1 := relaxationTime_le_two_mul_invModLogSobolevConst hT hIrr hπ hrev
  have h2 := four_mul_invModLogSobolevConst_le_invLogSobolevConst hT hIrr hπ hrev
  suffices hle : invLogSobolevConst T π ≤ 2 * relaxationTime T π by
    refine ⟨?_, ?_⟩ <;> linarith
  by_contra! hgt
  have hpos := prob_pos hT hIrr hπ hrev
  have hrt_nn := relaxationTime_nonneg hT hIrr hπ hrev
  have hls_pos : 0 < invLogSobolevConst T π := by linarith
  let ε : ℝ := (invLogSobolevConst T π - 2 * relaxationTime T π) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let δ : ℝ := min (1 / 4 : ℝ) (3 * ε / (4 * (relaxationTime T π + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  let K : Set (X → ℝ) := {g : X → ℝ | (∀ x, 0 ≤ g x) ∧ expectation π (fun x ↦ g x ^ 2) = 1}
  let Sδ : Set (X → ℝ) := {g : X → ℝ | g ∈ K ∧ ∃ x, δ ≤ |g x - expectation π g|}
  have hK_cp : IsCompact K := by
    have heq : K = (⋂ x : X, {g : X → ℝ | 0 ≤ g x}) ∩
        {g : X → ℝ | expectation π (fun x ↦ g x ^ 2) = 1} := by
      ext g; simp [K]
    rw [heq]
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter ?_
      exact isClosed_eq ((continuous_expectation' π).comp
        (continuous_pi fun x ↦ (continuous_apply x).pow 2)) continuous_const
    · rw [Metric.isBounded_iff]
      obtain ⟨pmin, hpmin_pos, hpmin_le⟩ : ∃ pmin : ℝ, 0 < pmin ∧ ∀ x, pmin ≤ π x := by
        have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty_iff.mpr hπ.nonempty
        obtain ⟨xm, _, hxm⟩ := Finset.exists_min_image Finset.univ π hne
        exact ⟨π xm, hpos xm, fun x ↦ hxm x (Finset.mem_univ x)⟩
      refine ⟨2 * Real.sqrt (pmin⁻¹), fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
      rw [dist_pi_le_iff (by positivity)]
      intro x
      have hbd (g : X → ℝ) (hg : g ∈ K) : |g x| ≤ Real.sqrt (pmin⁻¹) := by
        have hsq : pmin * g x ^ 2 ≤ 1 := by
          have h1 : π x * g x ^ 2 ≤ expectation π (fun y ↦ g y ^ 2) := by
            rw [expectation_apply]
            exact Finset.single_le_sum (fun y _ ↦ mul_nonneg (hπ.nonneg y) (sq_nonneg (g y)))
              (Finset.mem_univ x)
          rw [hg.2] at h1
          exact (mul_le_mul_of_nonneg_right (hpmin_le x) (sq_nonneg (g x))).trans h1
        have hsq_le : g x ^ 2 ≤ pmin⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀' hpmin_pos]; linarith
        calc |g x| = Real.sqrt (g x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (pmin⁻¹) := Real.sqrt_le_sqrt hsq_le
      calc dist (g₁ x) (g₂ x) = |g₁ x - g₂ x| := Real.dist_eq _ _
        _ ≤ |g₁ x| + |g₂ x| := abs_sub _ _
        _ ≤ Real.sqrt (pmin⁻¹) + Real.sqrt (pmin⁻¹) :=
            add_le_add (hbd g₁ (by rw [heq]; exact hg₁)) (hbd g₂ (by rw [heq]; exact hg₂))
        _ = 2 * Real.sqrt (pmin⁻¹) := by ring
  have hSδ_cp : IsCompact Sδ := by
    have hcl : IsClosed {g : X → ℝ | ∃ x, δ ≤ |g x - expectation π g|} := by
      rw [show {g : X → ℝ | ∃ x, δ ≤ |g x - expectation π g|} =
          ⋃ x : X, {g : X → ℝ | δ ≤ |g x - expectation π g|} by ext g; simp]
      exact isClosed_iUnion_of_finite fun x ↦ isClosed_le continuous_const
        (((continuous_apply x).sub (continuous_expectation' π)).abs)
    exact hK_cp.inter_right hcl
  have hnear_bound : ∀ g ∈ K, g ∉ Sδ →
      entropy π (fun x ↦ g x ^ 2) ≤ (2 * relaxationTime T π + ε) * dirichletEnergy T π g := by
    intro g hgK hgNot
    have hclose : ∀ x, |g x - expectation π g| < δ := by
      intro x; by_contra! hx; exact hgNot ⟨hgK, x, hx⟩
    have hm_ge : (3 / 4 : ℝ) ≤ expectation π g := by
      by_contra! hm_lt
      have hv : l2Var π g ≤ δ ^ 2 := by
        rw [l2Var_eq_expectation_sub_sq' hπ, expectation_apply]
        calc ∑ x : X, π x * (g x - expectation π g) ^ 2
            ≤ ∑ x : X, π x * δ ^ 2 := Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
                rw [abs_of_pos hδ_pos]; exact (hclose x).le)) (hπ.nonneg x)
          _ = δ ^ 2 := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]
      have hsq : expectation π (fun x ↦ g x ^ 2) = l2Var π g + expectation π g ^ 2 := by
        rw [l2Var_eq_expectation_sq_sub_sq']; ring
      rw [hgK.2] at hsq
      have hm_nn : 0 ≤ expectation π g := expectation_nonneg hπ.nonneg hgK.1
      nlinarith
    set m := expectation π g
    have hm_pos : 0 < m := by linarith
    let u : X → ℝ := fun x ↦ (g x - m) / m
    have hu_mean : expectation π u = 0 := by
      simp only [u, div_eq_mul_inv]
      rw [show (fun x ↦ (g x - m) * m⁻¹) = m⁻¹ • (g - fun _ ↦ m) by ext x; simp; ring,
        expectation_smul, expectation_sub, expectation_const hπ, sub_self, mul_zero]
    have hu_gt : ∀ x, -1 < u x := fun x ↦ by
      have hgx : -δ < g x - m := (abs_lt.mp (hclose x)).1
      dsimp only [u]; rw [lt_div_iff₀ hm_pos]; linarith
    have hu_le : ∀ x, u x ≤ 4 * δ / 3 := fun x ↦ by
      have hgx : g x - m ≤ δ := (abs_lt.mp (hclose x)).2.le
      dsimp only [u]; rw [div_le_iff₀ hm_pos]; nlinarith
    have hg_eq (x : X) : g x ^ 2 = m ^ 2 * (1 + u x) ^ 2 := by
      have h1 : m * (1 + u x) = g x := by
        dsimp only [u]; field_simp [hm_pos.ne']; ring
      calc g x ^ 2 = (m * (1 + u x)) ^ 2 := by rw [h1]
        _ = m ^ 2 * (1 + u x) ^ 2 := by ring
    have hu_sq : m ^ 2 * expectation π (fun x ↦ u x ^ 2) = l2Var π g := by
      rw [l2Var_eq_expectation_sub_sq' hπ, ← expectation_const_mul]
      congr 1; ext x
      have h1 : m * u x = g x - m := by dsimp only [u]; field_simp [hm_pos.ne']
      calc m ^ 2 * u x ^ 2 = (m * u x) ^ 2 := by ring
        _ = (g x - m) ^ 2 := by rw [h1]
    have hcoeff : (2 + (2 / 3 : ℝ) * (4 * δ / 3)) * relaxationTime T π ≤
        2 * relaxationTime T π + ε := by
      have hδ_le : δ ≤ 3 * ε / (4 * (relaxationTime T π + 1)) := min_le_right _ _
      have hmul : δ * (relaxationTime T π + 1) ≤ 3 * ε / 4 := by
        rw [le_div_iff₀ (by positivity)] at hδ_le; linarith
      nlinarith
    simp_rw [hg_eq]
    rw [entropy_const_mul π (sq_nonneg m)]
    calc m ^ 2 * entropy π (fun x ↦ (1 + u x) ^ 2)
        ≤ m ^ 2 * ((2 + (2 / 3 : ℝ) * (4 * δ / 3)) * expectation π (fun x ↦ u x ^ 2)) :=
          mul_le_mul_of_nonneg_left (entropy_one_add_sq_le' hπ hu_mean hu_gt hu_le) (sq_nonneg m)
      _ = (2 + (2 / 3 : ℝ) * (4 * δ / 3)) * (m ^ 2 * expectation π (fun x ↦ u x ^ 2)) := by ring
      _ = (2 + (2 / 3 : ℝ) * (4 * δ / 3)) * l2Var π g := by rw [hu_sq]
      _ ≤ (2 + (2 / 3 : ℝ) * (4 * δ / 3)) * (relaxationTime T π * dirichletEnergy T π g) :=
          mul_le_mul_of_nonneg_left (l2Var_le_relaxationTime_mul hT hIrr hπ hrev g) (by positivity)
      _ = ((2 + (2 / 3 : ℝ) * (4 * δ / 3)) * relaxationTime T π) * dirichletEnergy T π g := by ring
      _ ≤ (2 * relaxationTime T π + ε) * dirichletEnergy T π g :=
          mul_le_mul_of_nonneg_right hcoeff (dirichletEnergy_nonneg hT.nonneg hπ.nonneg g)
  let Ψ : (X → ℝ) → ℝ := fun g ↦
    invLogSobolevConst T π * dirichletEnergy T π g - entropy π (fun x ↦ g x ^ 2)
  have hΨ_cont : Continuous Ψ :=
    (continuous_const.mul (continuous_dirichletEnergy' T π)).sub
      ((continuous_entropy π).comp (continuous_pi fun x ↦ (continuous_apply x).pow 2))
  have hΨ_nonneg (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) : 0 ≤ Ψ g := by
    have hlsi := entropy_le_invLogSobolevConst_mul_of_nonneg hT hIrr hπ hrev
      (fun x ↦ sq_nonneg (g x))
    have hsqrt_eq : (fun x ↦ Real.sqrt (g x ^ 2)) = g := by
      ext x; exact Real.sqrt_sq (hg x)
    rw [hsqrt_eq] at hlsi
    dsimp only [Ψ]; linarith
  have hSδ_ne : Sδ.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hmem : 2 * relaxationTime T π + ε ∈ {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
        entropy π f ≤ c * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))} := by
      refine ⟨by positivity, fun f hf ↦ ?_⟩
      let g : X → ℝ := fun x ↦ Real.sqrt (f x)
      have hN_pos : 0 < expectation π (fun x ↦ g x ^ 2) :=
        expectation_sq_pos_of_pos' hpos (by
          obtain ⟨z₀⟩ := hπ.nonempty
          exact ⟨z₀, (Real.sqrt_pos.mpr (hf z₀)).ne'⟩)
      let N : ℝ := Real.sqrt (expectation π (fun x ↦ g x ^ 2))
      have hN_gt0 : 0 < N := Real.sqrt_pos.mpr hN_pos
      let g₀ : X → ℝ := fun x ↦ N⁻¹ * g x
      have hg₀_K : g₀ ∈ K := by
        refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hN_gt0.le) (Real.sqrt_nonneg _), ?_⟩
        simp only [g₀, expectation_apply]
        have hpt : ∑ x : X, π x * (N⁻¹ * g x) ^ 2 =
            (N ^ 2)⁻¹ * ∑ x : X, π x * g x ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpt, Real.sq_sqrt hN_pos.le]
        exact inv_mul_cancel₀ hN_pos.ne'
      have hg₀_not : g₀ ∉ Sδ := by rw [hEmpty]; exact Set.notMem_empty _
      have hb := hnear_bound g₀ hg₀_K hg₀_not
      have hf_eq : f = fun x ↦ N ^ 2 * g₀ x ^ 2 := by
        ext x; dsimp only [g₀, g]
        rw [mul_pow, Real.sq_sqrt (hf x).le, inv_pow, Real.sq_sqrt hN_pos.le]
        field_simp [hN_pos.ne']
      have hg_eq : (fun x ↦ Real.sqrt (f x)) = fun x ↦ N * g₀ x := by
        ext x; dsimp only [g, g₀]; field_simp [hN_gt0.ne']
      have hE_eq : dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) =
          N ^ 2 * dirichletEnergy T π g₀ := by
        rw [hg_eq]; exact dirichletEnergy_const_mul' T π N g₀
      rw [hE_eq, hf_eq, entropy_const_mul π (sq_nonneg N)]
      nlinarith [sq_nonneg N]
    have hle' := (isLeast_invLogSobolevConst hT hIrr hπ hrev).2 hmem
    dsimp only [ε] at hle'; linarith
  obtain ⟨gstar, hgstar_mem, hgstar_min⟩ := hSδ_cp.exists_isMinOn hSδ_ne hΨ_cont.continuousOn
  have hΨ_gstar_zero : Ψ gstar = 0 := by
    refine le_antisymm ?_ (hΨ_nonneg gstar hgstar_mem.1.1)
    by_contra! hΨ_pos
    obtain ⟨Emax, hEmax_pos, hEmax⟩ :
        ∃ Emax : ℝ, 0 < Emax ∧ ∀ g ∈ Sδ, dirichletEnergy T π g ≤ Emax := by
      obtain ⟨gm, hgm, hgm_max⟩ :=
        hSδ_cp.exists_isMaxOn hSδ_ne (continuous_dirichletEnergy' T π).continuousOn
      have hgm_pos : 0 < dirichletEnergy T π gm := by
        rcases (dirichletEnergy_nonneg hT.nonneg hπ.nonneg gm).eq_or_lt with h0 | hp
        · obtain ⟨c, hc⟩ := (dirichletEnergy_eq_zero_iff_const hT hIrr hπ hrev gm).mp h0.symm
          obtain ⟨x₁, hx₁⟩ := hgm.2
          have hmean_c : expectation π gm = c := by rw [hc, expectation_const hπ]
          rw [hmean_c, hc, sub_self, abs_zero] at hx₁
          linarith
        · exact hp
      exact ⟨dirichletEnergy T π gm, hgm_pos, fun g hg ↦ hgm_max hg⟩
    let η : ℝ := min ε (Ψ gstar / Emax)
    have hη_pos : 0 < η := lt_min hε_pos (div_pos hΨ_pos hEmax_pos)
    have hη_le_ε : η ≤ ε := min_le_left _ _
    have hmem : invLogSobolevConst T π - η ∈ {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
        entropy π f ≤ c * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))} := by
      refine ⟨by
        have hε_le : ε ≤ invLogSobolevConst T π := by dsimp only [ε]; linarith
        linarith, fun f hf ↦ ?_⟩
      let g : X → ℝ := fun x ↦ Real.sqrt (f x)
      have hN_pos : 0 < expectation π (fun x ↦ g x ^ 2) :=
        expectation_sq_pos_of_pos' hpos (by
          obtain ⟨z₀⟩ := hπ.nonempty
          exact ⟨z₀, (Real.sqrt_pos.mpr (hf z₀)).ne'⟩)
      let N : ℝ := Real.sqrt (expectation π (fun x ↦ g x ^ 2))
      have hN_gt0 : 0 < N := Real.sqrt_pos.mpr hN_pos
      let g₀ : X → ℝ := fun x ↦ N⁻¹ * g x
      have hg₀_K : g₀ ∈ K := by
        refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hN_gt0.le) (Real.sqrt_nonneg _), ?_⟩
        simp only [g₀, expectation_apply]
        have hpt : ∑ x : X, π x * (N⁻¹ * g x) ^ 2 =
            (N ^ 2)⁻¹ * ∑ x : X, π x * g x ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpt, Real.sq_sqrt hN_pos.le]
        exact inv_mul_cancel₀ hN_pos.ne'
      have hg₀_bound :
          entropy π (fun x ↦ g₀ x ^ 2) ≤ (invLogSobolevConst T π - η) * dirichletEnergy T π g₀ := by
        by_cases hg₀_S : g₀ ∈ Sδ
        · have hmin_le : Ψ gstar ≤ Ψ g₀ := hgstar_min hg₀_S
          have hE_le : dirichletEnergy T π g₀ ≤ Emax := hEmax g₀ hg₀_S
          have hη_le : η * dirichletEnergy T π g₀ ≤ Ψ gstar := by
            have h1 : η ≤ Ψ gstar / Emax := min_le_right _ _
            have h2 : η * Emax ≤ Ψ gstar := (le_div_iff₀ hEmax_pos).mp h1
            nlinarith [dirichletEnergy_nonneg hT.nonneg hπ.nonneg g₀]
          dsimp only [Ψ] at hmin_le
          nlinarith
        · have hb := hnear_bound g₀ hg₀_K hg₀_S
          have hE_nn := dirichletEnergy_nonneg hT.nonneg hπ.nonneg g₀
          have hcoeff_le : 2 * relaxationTime T π + ε ≤ invLogSobolevConst T π - η := by
            dsimp only [ε] at hη_le_ε ⊢; linarith
          exact hb.trans (mul_le_mul_of_nonneg_right hcoeff_le hE_nn)
      have hf_eq : f = fun x ↦ N ^ 2 * g₀ x ^ 2 := by
        ext x; dsimp only [g₀, g]
        rw [mul_pow, Real.sq_sqrt (hf x).le, inv_pow, Real.sq_sqrt hN_pos.le]
        field_simp [hN_pos.ne']
      have hsqrt_f : (fun x ↦ Real.sqrt (f x)) = fun x ↦ N * g₀ x := by
        ext x; dsimp only [g₀, g]; field_simp [hN_gt0.ne']
      have hE_eq : dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) =
          N ^ 2 * dirichletEnergy T π g₀ := by
        rw [hsqrt_f]; exact dirichletEnergy_const_mul' T π N g₀
      rw [hE_eq, hf_eq, entropy_const_mul π (sq_nonneg N)]
      nlinarith [sq_nonneg N]
    have hle' := (isLeast_invLogSobolevConst hT hIrr hπ hrev).2 hmem
    linarith
  have hgstar_pos : ∀ x, 0 < gstar x := by
    by_contra! hnot_pos
    obtain ⟨x₀, hx₀_le⟩ := hnot_pos
    have hx₀_zero : gstar x₀ = 0 := le_antisymm hx₀_le (hgstar_mem.1.1 x₀)
    have hpow_nn : ∀ (n : ℕ) (a b : X), 0 ≤ (T ^ n) a b := by
      intro n
      induction n with
      | zero =>
        intro a b; by_cases hab : a = b <;> simp [hab]
      | succ n ih =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih a w) (hT.nonneg w b)
    have hP : ∃ n : ℕ, ∃ w : X, 0 < (T ^ n) x₀ w ∧ 0 < gstar w := by
      have hne : ∃ z₁ : X, 0 < gstar z₁ := by
        by_contra! hall0
        have h0 : expectation π (fun x ↦ gstar x ^ 2) = 0 := by
          rw [expectation_apply]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hgx0 : gstar x = 0 := le_antisymm (hall0 x) (hgstar_mem.1.1 x)
          simp [hgx0]
        rw [hgstar_mem.1.2] at h0; norm_num at h0
      obtain ⟨z₁, hz₁⟩ := hne
      have hd_pos := @stepIter_graphDist_pos X _ T hIrr
        (fun z : X ↦ if z = z₁ then (1 : ℝ) else 0)
        (fun z : X ↦ by split_ifs <;> norm_num) z₁ (by simp) x₀
      rw [stepIter_eq_pow_mulVec, Matrix.mulVec, dotProduct, Finset.sum_eq_single z₁] at hd_pos
      · simp only [↓reduceIte, mul_one] at hd_pos
        exact ⟨graphDist T x₀ z₁, z₁, hd_pos, hz₁⟩
      · intro w _ hw; simp [hw]
      · intro hmem; exact absurd (Finset.mem_univ z₁) hmem
    let m := Nat.find hP
    have hm_spec : ∃ w : X, 0 < (T ^ m) x₀ w ∧ 0 < gstar w := Nat.find_spec hP
    have hm_ne_zero : m ≠ 0 := by
      intro hm0
      obtain ⟨w, hTw, hgw⟩ := hm_spec
      rw [hm0, pow_zero] at hTw
      have hxw : x₀ = w := by
        by_contra hne; simp [hne] at hTw
      rw [← hxw, hx₀_zero] at hgw
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
    rw [hk] at hm_spec
    obtain ⟨y₀, hky₀, hgy₀⟩ := hm_spec
    rw [pow_succ, Matrix.mul_apply] at hky₀
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hky₀.ne'
    have hku₀_pos : 0 < (T ^ k) x₀ u₀ :=
      lt_of_le_of_ne (hpow_nn k x₀ u₀) (left_ne_zero_of_mul hu₀).symm
    have huy₀_pos : 0 < T u₀ y₀ :=
      lt_of_le_of_ne (hT.nonneg u₀ y₀) (right_ne_zero_of_mul hu₀).symm
    have hgu₀_zero : gstar u₀ = 0 := by
      by_contra! hne0
      have hgu₀_pos : 0 < gstar u₀ := lt_of_le_of_ne (hgstar_mem.1.1 u₀) (Ne.symm hne0)
      exact Nat.find_min hP (by omega : k < m) ⟨u₀, hku₀_pos, hgu₀_pos⟩
    let e : X → ℝ := fun x ↦ if x = u₀ then 1 else 0
    let gt : ℝ → X → ℝ := fun t x ↦ gstar x + t * e x
    have hdir_neg : dirichletForm T π gstar e < 0 := by
      rw [dirichletForm_symm, dirichletForm_eq_neg_expectation_mul_generator hrev e gstar]
      have hmean_e : expectation π (fun x ↦ e x * generator T gstar x) =
          π u₀ * generator T gstar u₀ := by
        rw [expectation_apply, Finset.sum_eq_single u₀]
        · simp [e]
        · intro x _ hx; simp [e, hx]
        · intro hmem; exact absurd (Finset.mem_univ u₀) hmem
      have hgen_pos : 0 < generator T gstar u₀ := by
        rw [generator_apply]
        have hterm : 0 < T u₀ y₀ * (gstar y₀ - gstar u₀) := by
          rw [hgu₀_zero, sub_zero]; exact mul_pos huy₀_pos hgy₀
        exact hterm.trans_le (Finset.single_le_sum
          (f := fun y : X ↦ T u₀ y * (gstar y - gstar u₀))
          (fun y _ ↦ by
            rw [hgu₀_zero, sub_zero]; exact mul_nonneg (hT.nonneg u₀ y) (hgstar_mem.1.1 y))
          (Finset.mem_univ y₀))
      rw [hmean_e]
      have := mul_pos (hpos u₀) hgen_pos
      linarith
    let A : ℝ := invLogSobolevConst T π * dirichletForm T π gstar e
    have hA_neg : A < 0 := mul_neg_of_pos_of_neg hls_pos hdir_neg
    let B : ℝ := invLogSobolevConst T π * dirichletEnergy T π e + (1 + π u₀) * π u₀
    have hlim : Tendsto (fun t : ℝ ↦
        2 * A + t * B - 2 * π u₀ * (t * Real.log t)) (𝓝[>] 0) (𝓝 (2 * A)) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * B) (𝓝[>] 0) (𝓝 0) := by
        have hmul : Tendsto (fun t : ℝ ↦ t * B) (𝓝[>] 0) (𝓝 (0 * B)) :=
          continuousWithinAt_id.mul continuousWithinAt_const
        simpa using hmul
      have h2 : Tendsto (fun t : ℝ ↦ 2 * π u₀ * (t * Real.log t)) (𝓝[>] 0) (𝓝 0) := by
        have hml : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
          simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using hml.const_mul (2 * π u₀)
      simpa using (tendsto_const_nhds.add h1).sub h2
    obtain ⟨t, ⟨ht_neg, ht_pos⟩, ht_lt1⟩ :=
      (((hlim.eventually (eventually_lt_nhds (by linarith : 2 * A < 0))).and
        self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
    have hgt_nn : ∀ x, 0 ≤ gt t x := fun x ↦ by
      dsimp only [gt, e]; split_ifs <;> linarith [hgstar_mem.1.1 x]
    have hΨ_gt_nn : 0 ≤ Ψ (gt t) := hΨ_nonneg (gt t) hgt_nn
    have hE_gt : dirichletEnergy T π (gt t) =
        dirichletEnergy T π gstar + 2 * t * dirichletForm T π gstar e +
          t ^ 2 * dirichletEnergy T π e := by
      simp only [gt, dirichletEnergy_apply, dirichletForm_apply, carreDuChamp_apply,
        expectation_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1; ext y; ring
    have hent_gt_ge : entropy π (fun x ↦ gstar x ^ 2) + 2 * π u₀ * t ^ 2 * Real.log t -
        (1 + π u₀) * π u₀ * t ^ 2 ≤ entropy π (fun x ↦ gt t x ^ 2) := by
      have hsum_log : expectation π (fun x ↦ gt t x ^ 2 * Real.log (gt t x ^ 2)) =
          expectation π (fun x ↦ gstar x ^ 2 * Real.log (gstar x ^ 2)) +
            2 * π u₀ * t ^ 2 * Real.log t := by
        simp only [expectation_apply]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
        have hu₀_gt : π u₀ * (gt t u₀ ^ 2 * Real.log (gt t u₀ ^ 2)) =
            2 * π u₀ * t ^ 2 * Real.log t := by
          have : gt t u₀ = t := by simp [gt, e, hgu₀_zero]
          rw [this, Real.log_pow]; push_cast; ring
        have hu₀_gs : π u₀ * (gstar u₀ ^ 2 * Real.log (gstar u₀ ^ 2)) = 0 := by
          simp [hgu₀_zero]
        have hrest : ∑ x ∈ Finset.univ.erase u₀, π x * (gt t x ^ 2 * Real.log (gt t x ^ 2)) =
            ∑ x ∈ Finset.univ.erase u₀, π x * (gstar x ^ 2 * Real.log (gstar x ^ 2)) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne := Finset.ne_of_mem_erase hx
          simp [gt, e, hne]
        rw [hu₀_gt, hu₀_gs, hrest]; ring
      have hmean_gt : expectation π (fun x ↦ gt t x ^ 2) = 1 + π u₀ * t ^ 2 := by
        simp only [expectation_apply]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
        have hu₀_val : π u₀ * gt t u₀ ^ 2 = π u₀ * t ^ 2 := by
          have : gt t u₀ = t := by simp [gt, e, hgu₀_zero]
          rw [this]
        have hrest : ∑ x ∈ Finset.univ.erase u₀, π x * gt t x ^ 2 =
            ∑ x ∈ Finset.univ.erase u₀, π x * gstar x ^ 2 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne := Finset.ne_of_mem_erase hx
          simp [gt, e, hne]
        have hgs_sum : π u₀ * gstar u₀ ^ 2 +
            ∑ x ∈ Finset.univ.erase u₀, π x * gstar x ^ 2 = 1 := by
          rw [Finset.add_sum_erase Finset.univ (fun x : X ↦ π x * gstar x ^ 2)
            (Finset.mem_univ u₀)]
          simpa [expectation_apply] using hgstar_mem.1.2
        have hu₀_gs0 : π u₀ * gstar u₀ ^ 2 = 0 := by simp [hgu₀_zero]
        rw [hu₀_val, hrest]; linarith
      have hmean_gs : expectation π (fun x ↦ gstar x ^ 2) = 1 := hgstar_mem.1.2
      have hge1 : 1 ≤ 1 + π u₀ * t ^ 2 := by nlinarith [hπ.nonneg u₀, sq_nonneg t]
      have hlog_le : Real.log (1 + π u₀ * t ^ 2) ≤ π u₀ * t ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + π u₀ * t ^ 2)]
      have hprod_le : (1 + π u₀ * t ^ 2) * Real.log (1 + π u₀ * t ^ 2) ≤
          (1 + π u₀) * π u₀ * t ^ 2 := by
        have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht_pos, ht_lt1]
        have h1_le : 1 + π u₀ * t ^ 2 ≤ 1 + π u₀ := by nlinarith [hπ.nonneg u₀]
        have hlog_nn : 0 ≤ Real.log (1 + π u₀ * t ^ 2) := Real.log_nonneg hge1
        calc (1 + π u₀ * t ^ 2) * Real.log (1 + π u₀ * t ^ 2)
            ≤ (1 + π u₀) * Real.log (1 + π u₀ * t ^ 2) :=
              mul_le_mul_of_nonneg_right h1_le hlog_nn
          _ ≤ (1 + π u₀) * (π u₀ * t ^ 2) :=
              mul_le_mul_of_nonneg_left hlog_le (by linarith [hπ.nonneg u₀])
          _ = (1 + π u₀) * π u₀ * t ^ 2 := by ring
      have he1 := entropy_def π (fun x ↦ gt t x ^ 2)
      have he2 := entropy_def π (fun x ↦ gstar x ^ 2)
      rw [hmean_gt] at he1
      rw [hmean_gs, Real.log_one, mul_zero, sub_zero] at he2
      rw [he1, he2, hsum_log]
      linarith
    have hdiff_le : Ψ (gt t) ≤ t * (2 * A + t * B - 2 * π u₀ * (t * Real.log t)) := by
      have h0 := hΨ_gstar_zero
      dsimp only [Ψ, A, B] at h0 ⊢
      rw [hE_gt]
      nlinarith
    have hprod_neg : t * (2 * A + t * B - 2 * π u₀ * (t * Real.log t)) < 0 :=
      mul_neg_of_pos_of_neg ht_pos ht_neg
    linarith
  let fstar : X → ℝ := fun x ↦ gstar x ^ 2
  have hfstar_pos : ∀ x, 0 < fstar x := fun x ↦ sq_pos_of_pos (hgstar_pos x)
  have hext : entropy π fstar =
      invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (fstar x)) := by
    have hsqrt : (fun x ↦ Real.sqrt (fstar x)) = gstar := by
      ext x; exact Real.sqrt_sq (hgstar_pos x).le
    rw [hsqrt]
    dsimp only [Ψ, fstar] at hΨ_gstar_zero
    linarith
  obtain ⟨c, hc⟩ := hno fstar hfstar_pos hext
  have hc_nn : 0 ≤ c := by
    obtain ⟨z₀⟩ := hπ.nonempty
    have := congrFun hc z₀
    dsimp only [fstar] at this
    nlinarith [sq_nonneg (gstar z₀)]
  have hgstar_const : gstar = fun _ ↦ Real.sqrt c := by
    ext x
    have h1 := congrFun hc x
    dsimp only [fstar] at h1
    rw [← Real.sqrt_sq (hgstar_pos x).le, h1]
  obtain ⟨x₁, hx₁⟩ := hgstar_mem.2
  have hmean_c : expectation π gstar = Real.sqrt c := by rw [hgstar_const, expectation_const hπ]
  rw [hmean_c, hgstar_const, sub_self, abs_zero] at hx₁
  linarith

end HerbstAndExtremizers

end Papers.arxiv_2503_02793

end
