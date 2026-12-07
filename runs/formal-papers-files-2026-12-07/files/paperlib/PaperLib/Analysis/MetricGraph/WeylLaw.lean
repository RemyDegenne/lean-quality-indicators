module

public import PaperLib.Analysis.MetricGraph.SchrodingerStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Order.Northcott.Enumeration

/-!
# Weyl's Eigenvalue Counting Law for the Kirchhoff Laplacian on Metric Graphs

This module develops the variational eigenvalue counting function, Dirichlet--Kirchhoff domain
monotonicity and finite-codimension interlacing, the exact Dirichlet sine spectrum, and Weyl's
eigenvalue counting law for the Kirchhoff Laplacian on compact rayless metric multigraphs
`G : MetricGraph V BEdge Empty`:

1. **Eigenvalue counting function and Hilbert-basis identification**:
   `MetricGraph.schrodingerCountingLe` counts the variational eigenvalues `λ_k ≤ Λ`. Under
   `[Finite V] [Fintype BEdge] [Nonempty BEdge]`, sublevel sets are finite initial intervals
   `Set.Iio (G.schrodingerCountingLe D α q Λ)`, yielding monotonicity
   `MetricGraph.schrodingerCountingLe_mono` and threshold equivalences
   `MetricGraph.schrodingerEigval_le_iff_lt_schrodingerCountingLe` and
   `MetricGraph.lt_schrodingerEigval_iff_schrodingerCountingLe_le`.
   Given any `ℕ`-indexed orthonormal eigenbasis of `G.GraphL2` with monotone eigenvalues
   `μ`, `MetricGraph.schrodingerEigval_and_counting_of_hilbertBasis` identifies both `λ_k = μ_k`
   and `N(Λ) = #{j | μ_j ≤ Λ}`.
2. **Domain monotonicity and Dirichlet--Kirchhoff interlacing**:
   via the isometric inclusion `MetricGraph.FormDomain.inclusion` (`D₁ ⊆ D₂`),
   `MetricGraph.schrodingerEigval_le_of_subset` proves `λ_k(D₁) ≤ λ_k(D₂)`. Because the vertex-trace
   linear map `G.FormDomain ∅ →ₗ[ℝ] (V → ℝ)` has kernel equal to the image of `G.FormDomain
   Set.univ`, `MetricGraph.schrodingerEigval_univ_le_empty_add_card` establishes
   `λ_k(Set.univ) ≤ λ_{k + |V|}(∅)`, yielding the counting interlacing bounds
   `MetricGraph.schrodingerCountingLe_univ_le_empty` and
   `MetricGraph.schrodingerCountingLe_empty_le_univ_add_card`.
3. **Exact Dirichlet spectrum on `G.FormDomain Set.univ`**:
   the normalized edgewise sine modes `MetricGraph.dirichletSineMode` satisfy the weak eigenvalue
   equation (`MetricGraph.schrodingerForm_dirichletSineMode`) and form an orthonormal Hilbert basis
   of `G.GraphL2` (`MetricGraph.dirichletSineHilbertBasisProd`), giving the exact counting formula
   `MetricGraph.schrodingerCountingLe_univ_zero` at `α = 0, q = 0`:
   `N_{V}(q²) = ∑ e, ⌊q ℓ_e / π⌋` for `q ≥ 0`.
4. **Weyl's bracketing bounds, asymptotic law, and concrete witnesses**:
   `MetricGraph.weyl_counting_bounds` proves
   `q * G.totalLen / π - |E| ≤ N_∅(q²) ≤ q * G.totalLen / π + |V|` (`0 ≤ q`), and
   `MetricGraph.tendsto_schrodingerCountingLe_div` establishes `N_∅(q²) / q → G.totalLen / π` as
   `q → ∞` (with mixed-Dirichlet and `√λ` versions plus concrete witnesses on `segmentGraph` and
   `bouquetGraph`).

## Main declarations

- `MetricGraph.schrodingerCountingLe`, `MetricGraph.schrodingerCountingLe_mono`,
  `MetricGraph.schrodingerEigval_le_iff_lt_schrodingerCountingLe`,
  `MetricGraph.lt_schrodingerEigval_iff_schrodingerCountingLe_le`
- `MetricGraph.schrodingerEigval_and_counting_of_hilbertBasis`
- `MetricGraph.FormDomain.inclusion`, `MetricGraph.schrodingerEigval_le_of_subset`,
  `MetricGraph.schrodingerEigval_univ_le_empty_add_card`,
  `MetricGraph.schrodingerCountingLe_anti_of_subset`,
  `MetricGraph.schrodingerCountingLe_univ_le_empty`,
  `MetricGraph.schrodingerCountingLe_empty_le_univ_add_card`
- `MetricGraph.dirichletSineMode`, `MetricGraph.schrodingerForm_dirichletSineMode`,
  `MetricGraph.dirichletSineHilbertBasisProd`, `MetricGraph.schrodingerCountingLe_univ_zero`
- `MetricGraph.weyl_counting_bounds`, `MetricGraph.weyl_counting_bounds_of_dirichlet`,
  `MetricGraph.tendsto_schrodingerCountingLe_div`,
  `MetricGraph.tendsto_schrodingerCountingLe_div_of_dirichlet`,
  `MetricGraph.tendsto_schrodingerCountingLe_div_sqrt`
- `MetricGraph.segmentGraph_schrodingerCountingLe_univ_zero`,
  `MetricGraph.segmentGraph_schrodingerEigval_univ_zero`,
  `MetricGraph.exists_segmentGraph_weyl_witness`,
  `MetricGraph.exists_bouquetGraph_two_weyl_witness`
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology InnerProductSpace
open scoped ENNReal InnerProductSpace Real

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomainWeyl
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) :=
  Submodule.normedAddCommGroup (G.formDomainSubmodule D)

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomainWeyl
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) :=
  Submodule.innerProductSpace (G.formDomainSubmodule D)

/-! ### 1. Eigenvalue counting function and Hilbert-basis identification -/

section CountingAndHilbertBasis

variable {V BEdge : Type*} [Fintype BEdge]

/-- Non-strict Courant--Fischer eigenvalue counting function
`N_{D, α, q}(lam) = #{k : ℕ | G.schrodingerEigval D α q k ≤ lam}`. -/
noncomputable def schrodingerCountingLe [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q : G.GraphL2) (lam : ℝ) : ℕ :=
  {k : ℕ | G.schrodingerEigval D α q k ≤ lam}.ncard

lemma schrodingerCountingLe_def [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q : G.GraphL2) (lam : ℝ) :
    G.schrodingerCountingLe D α q lam =
      {k : ℕ | G.schrodingerEigval D α q k ≤ lam}.ncard := by
  rfl

/-- Every sublevel set `{k : ℕ | G.schrodingerEigval D α q k ≤ lam}` is finite when
`[Finite V] [Fintype BEdge] [Nonempty BEdge]`. -/
theorem finite_setOf_schrodingerEigval_le [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (lam : ℝ) :
    {k : ℕ | G.schrodingerEigval D α q k ≤ lam}.Finite := by
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp (G.tendsto_schrodingerEigval_atTop D α q)
    (lam + 1)).exists_forall_of_atTop
  refine (Set.finite_Iio M).subset fun k (hk : G.schrodingerEigval D α q k ≤ lam) ↦ ?_
  by_contra hlt
  rw [Set.mem_Iio, not_lt] at hlt
  linarith [hM k hlt]

/-- On a graph with at least one bounded edge, the sublevel set `{k : ℕ | λ_k ≤ lam}` is the
initial interval `Set.Iio (G.schrodingerCountingLe D α q lam)`. -/
theorem setOf_schrodingerEigval_le_eq_Iio [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (lam : ℝ) :
    {k : ℕ | G.schrodingerEigval D α q k ≤ lam} =
      Set.Iio (G.schrodingerCountingLe D α q lam) := by
  let S : Set ℕ := {k : ℕ | G.schrodingerEigval D α q k ≤ lam}
  have hfin : S.Finite := G.finite_setOf_schrodingerEigval_le D α q lam
  have hmono := G.monotone_schrodingerEigval D α q
  have hdown : ∀ {j k : ℕ}, j ≤ k → k ∈ S → j ∈ S := fun hjk hk ↦ (hmono hjk).trans hk
  ext k
  rw [Set.mem_Iio, schrodingerCountingLe_def]
  change k ∈ S ↔ k < S.ncard
  refine ⟨fun hk ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : Set.Iio (k + 1) ⊆ S := fun j hj ↦ hdown (Nat.lt_succ_iff.mp hj) hk
    have hcard := Set.ncard_le_ncard hsub hfin
    rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio] at hcard
    omega
  · by_contra hnot
    have hsub : S ⊆ Set.Iio k := fun j hj ↦ by
      by_contra hge
      rw [Set.mem_Iio, not_lt] at hge
      exact hnot (hdown hge hj)
    have hcard := Set.ncard_le_ncard hsub (Set.finite_Iio k)
    rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio] at hcard
    omega

/-- Initial-segment threshold characterization:
`G.schrodingerEigval D α q k ≤ lam ↔ k < G.schrodingerCountingLe D α q lam`. -/
theorem schrodingerEigval_le_iff_lt_schrodingerCountingLe [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2)
    (lam : ℝ) (k : ℕ) :
    G.schrodingerEigval D α q k ≤ lam ↔ k < G.schrodingerCountingLe D α q lam := by
  have hmem : k ∈ {j : ℕ | G.schrodingerEigval D α q j ≤ lam} ↔
      k ∈ Set.Iio (G.schrodingerCountingLe D α q lam) := by
    rw [G.setOf_schrodingerEigval_le_eq_Iio D α q lam]
  simpa only [Set.mem_ofPred_eq, Set.mem_Iio] using hmem

/-- Strict threshold characterization:
`lam < G.schrodingerEigval D α q k ↔ G.schrodingerCountingLe D α q lam ≤ k`. -/
theorem lt_schrodingerEigval_iff_schrodingerCountingLe_le [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2)
    (lam : ℝ) (k : ℕ) :
    lam < G.schrodingerEigval D α q k ↔ G.schrodingerCountingLe D α q lam ≤ k := by
  rw [← not_le, G.schrodingerEigval_le_iff_lt_schrodingerCountingLe, not_lt]

/-- Monotonicity of `schrodingerCountingLe` in the spectral threshold `lam`. -/
theorem schrodingerCountingLe_mono [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2)
    {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    G.schrodingerCountingLe D α q lam₁ ≤ G.schrodingerCountingLe D α q lam₂ := by
  rw [schrodingerCountingLe_def, schrodingerCountingLe_def]
  exact Set.ncard_le_ncard (fun _ hk ↦ hk.trans hle)
    (G.finite_setOf_schrodingerEigval_le D α q lam₂)

/-- Adding a constant potential shifts the eigenvalue counting threshold by `+ c`. -/
theorem schrodingerCountingLe_add_const [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2)
    (c lam : ℝ) :
    G.schrodingerCountingLe D α (q + G.constGraphL2 c) (lam + c) =
      G.schrodingerCountingLe D α q lam := by
  simp only [schrodingerCountingLe_def, G.schrodingerEigval_add_const, add_le_add_iff_right]

private lemma exists_mem_ne_zero_of_finrank_eq_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) {k : ℕ} (hfin : Module.finrank ℝ S = k + 1) :
    ∃ u ∈ S, u ≠ 0 := by
  have hne : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

private lemma nonempty_courantFischer_of_hilbertBasis [Finite V]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} {q : G.GraphL2}
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D}
    (hJ : ∀ n, FormDomain.toL2 (eigvec n) = basis n) (k : ℕ) :
    { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } }.Nonempty := by
  let v : Fin (k + 1) → G.FormDomain D := fun j ↦ eigvec j.1
  have horth : Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (v j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show v i = eigvec i.1 from rfl, show v j = eigvec j.1 from rfl, hJ, hJ,
      orthonormal_iff_ite.mp basis.orthonormal i.1 j.1]
    simp [Fin.ext_iff]
  have hlin : LinearIndependent ℝ v :=
    horth.linearIndependent.of_comp (FormDomain.toL2 (G := G) (D := D)).toLinearMap
  exact ⟨_, Submodule.span ℝ (Set.range v),
    by rw [finrank_span_eq_card hlin, Fintype.card_fin], rfl⟩

private lemma bddBelow_courantFischer [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    BddBelow { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } } := by
  refine ⟨-G.schrodingerShift D α q, ?_⟩
  rintro _ ⟨E, hfinE, rfl⟩
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_eq_succ E hfinE
  have hcoerc := G.half_norm_sq_le_shiftedSchrodingerForm D α q le_rfl u₀
  rw [G.shiftedSchrodingerForm_apply, real_inner_self_eq_norm_sq] at hcoerc
  have hq0 : -G.schrodingerShift D α q ≤
      G.schrodingerForm D α q u₀ u₀ / ‖FormDomain.toL2 u₀‖ ^ 2 := by
    rw [le_div_iff₀ (norm_toL2_sq_pos hu₀_ne)]
    linarith [sq_nonneg ‖u₀‖]
  exact hq0.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨u₀, hu₀_mem, hu₀_ne, rfl⟩)

private lemma bilin_sum_left {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (s : Finset ι) (f : ι → E) (w : E) :
    B (∑ i ∈ s, f i) w = ∑ i ∈ s, B (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ih => simp [Finset.sum_insert ha, map_add]

private lemma bilin_sum_right {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u : E) (s : Finset ι) (f : ι → E) :
    B u (∑ i ∈ s, f i) = ∑ i ∈ s, B u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, map_add, ih]

private lemma bilin_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (a : ℝ) (u w : E) :
    B (a • u) w = a * B u w := by rw [B.map_smul]; rfl

private lemma bilin_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u : E) (a : ℝ) (w : E) :
    B u (a • w) = a * B u w := by rw [(B u).map_smul]; rfl

private lemma lower_bound_bilinear_of_ortho_basis {E H : Type*}
    [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : E →ₗ[ℝ] H) (B : E → E → ℝ)
    (hB_add : ∀ x y z : E, B (x + y) z = B x z + B y z)
    (hB_smul : ∀ (a : ℝ) (x z : E), B (a • x) z = a * B x z)
    (hB_symm : ∀ x y : E, B x y = B y x)
    (hB_nonneg : ∀ x : E, 0 ≤ B x x)
    {basis : HilbertBasis ℕ ℝ H} {eigvec : ℕ → E} {eigval : ℕ → ℝ}
    (hmono : Monotone eigval) (hJ : ∀ n, J (eigvec n) = basis n)
    (hB_eig : ∀ (n : ℕ) (w : E), B (eigvec n) w = eigval n * ⟪basis n, J w⟫_ℝ)
    {k : ℕ} {u : E} (horth : ∀ j < k, ⟪basis j, J u⟫_ℝ = 0) :
    eigval k * ‖J u‖ ^ 2 ≤ B u u := by
  have hB_sum_left (s : Finset ℕ) (f : ℕ → E) (w : E) :
      B (∑ i ∈ s, f i) w = ∑ i ∈ s, B (f i) w := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        have h0 : B 0 w = 0 := by simpa using hB_smul 0 (0 : E) w
        simpa using h0
    | insert a s ha ih => rw [Finset.sum_insert ha, hB_add, ih, Finset.sum_insert ha]
  have hB_sub (x s : E) : B (x - s) (x - s) = B x x - 2 * B s x + B s s := by
    have hneg_l (y z : E) : B (-y) z = -B y z := by simpa using hB_smul (-1 : ℝ) y z
    have hsub_l (x₁ x₂ z : E) : B (x₁ - x₂) z = B x₁ z - B x₂ z := by
      rw [sub_eq_add_neg, hB_add, hneg_l, sub_eq_add_neg]
    have hsub_r (z x₁ x₂ : E) : B z (x₁ - x₂) = B z x₁ - B z x₂ := by
      rw [hB_symm, hsub_l, hB_symm z x₁, hB_symm z x₂]
    rw [hsub_r, hsub_l, hsub_l, hB_symm x s]
    ring
  let a : ℕ → ℝ := fun j ↦ basis.repr (J u) j
  have ha_eq (j : ℕ) : a j = ⟪basis j, J u⟫_ℝ := basis.repr_apply_apply _ j
  have hgram (N : ℕ) : ∑ j ∈ Finset.range N, eigval j * a j ^ 2 ≤ B u u := by
    let sN : E := ∑ j ∈ Finset.range N, a j • eigvec j
    have hsu : B sN u = ∑ j ∈ Finset.range N, eigval j * a j ^ 2 := by
      dsimp only [sN]
      rw [hB_sum_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hB_smul, hB_eig j u, ← ha_eq j]
      ring
    have hL2 : J sN = ∑ m ∈ Finset.range N, a m • basis m := by
      dsimp only [sN]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, hJ m]
    have hinner_sN (j : ℕ) (hj : j ∈ Finset.range N) : ⟪basis j, J sN⟫_ℝ = a j := by
      rw [hL2, inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, basis.orthonormal.1 j,
          one_pow, mul_one]
      · intro m _ hmj
        rw [real_inner_smul_right, orthonormal_iff_ite.mp basis.orthonormal j m,
          ite_eq_right hmj.symm, mul_zero]
      · intro h; exact (h hj).elim
    have hss : B sN sN = ∑ j ∈ Finset.range N, eigval j * a j ^ 2 := by
      dsimp only [sN]
      rw [hB_sum_left]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hB_smul, hB_eig j sN, hinner_sN j hj]
      ring
    have hnn := hB_nonneg (u - sN)
    rw [hB_sub, hsu, hss] at hnn
    linarith
  have hpartial (N : ℕ) : eigval k * ∑ j ∈ Finset.range N, a j ^ 2 ≤ B u u := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hgram N)
    by_cases hjk : j < k
    · rw [ha_eq j, horth j hjk, zero_pow two_ne_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hjk)) (sq_nonneg _)
  have hparseval : HasSum (fun j : ℕ ↦ a j ^ 2) (‖J u‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (basis.repr (J u))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map] at h
    exact h.congr_fun fun j ↦ by simp [a, Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (eigval k))
    (Eventually.of_forall hpartial)

private lemma schrodingerForm_sum_eigvec_le [Finite V]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} {q : G.GraphL2}
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D} {μ : ℕ → ℝ}
    (hmono : Monotone μ) (hJ : ∀ n, FormDomain.toL2 (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (w : G.FormDomain D),
      G.schrodingerForm D α q (eigvec n) w =
        μ n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ)
    (k : ℕ) (coeff : Fin (k + 1) → ℝ) :
    G.schrodingerForm D α q (∑ i, coeff i • eigvec i.1) (∑ i, coeff i • eigvec i.1) ≤
      μ k * ‖FormDomain.toL2 (∑ i, coeff i • eigvec i.1)‖ ^ 2 := by
  have horth_J : Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (eigvec j.1)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hJ i.1, hJ j.1, orthonormal_iff_ite.mp basis.orthonormal i.1 j.1]
    simp [Fin.ext_iff]
  have hnorm_sq : ‖FormDomain.toL2 (∑ i : Fin (k + 1), coeff i • eigvec i.1)‖ ^ 2 =
      ∑ i : Fin (k + 1), (coeff i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, map_sum]
    simp only [map_smul]
    rw [horth_J.inner_sum coeff coeff Finset.univ]
    simp [sq]
  have hform_eq : G.schrodingerForm D α q
      (∑ i, coeff i • eigvec i.1) (∑ i, coeff i • eigvec i.1) =
      ∑ i : Fin (k + 1), μ i.1 * (coeff i) ^ 2 := by
    rw [bilin_sum_left]
    simp_rw [bilin_sum_right, bilin_smul_left, bilin_smul_right]
    have hterm (i j : Fin (k + 1)) :
        G.schrodingerForm D α q (eigvec i.1) (eigvec j.1) =
          if i = j then μ i.1 else 0 := by
      rw [heig i.1 (eigvec j.1), hJ, hJ, orthonormal_iff_ite.mp basis.orthonormal i.1 j.1]
      by_cases hij : i = j
      · subst hij; simp
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hval]
    simp_rw [hterm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hform_eq, hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hmono (Nat.lt_succ_iff.mp i.2)) (sq_nonneg _)

private lemma lower_bound_schrodingerForm_of_hilbertBasis [Finite V]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} {q : G.GraphL2}
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D} {μ : ℕ → ℝ}
    (hmono : Monotone μ) (hJ : ∀ n, FormDomain.toL2 (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (w : G.FormDomain D),
      G.schrodingerForm D α q (eigvec n) w =
        μ n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ)
    {k : ℕ} {u : G.FormDomain D} (horth : ∀ j < k, ⟪basis j, FormDomain.toL2 u⟫_ℝ = 0) :
    μ k * ‖FormDomain.toL2 u‖ ^ 2 ≤ G.schrodingerForm D α q u u := by
  set c := G.schrodingerShift D α q
  have hlb := lower_bound_bilinear_of_ortho_basis
    (FormDomain.toL2 (G := G) (D := D)).toLinearMap
    (fun x y ↦ G.shiftedSchrodingerForm D α q c x y)
    (fun x y z ↦ by rw [ContinuousLinearMap.map_add]; rfl)
    (fun a x z ↦ by rw [ContinuousLinearMap.map_smul]; rfl)
    (G.shiftedSchrodingerForm_symm D α q c)
    (fun x ↦ (mul_nonneg (by norm_num) (sq_nonneg ‖x‖)).trans
      (G.half_norm_sq_le_shiftedSchrodingerForm D α q le_rfl x))
    (fun i j hij ↦ add_le_add (hmono hij) le_rfl)
    hJ
    (fun j w ↦ by
      change G.shiftedSchrodingerForm D α q c (eigvec j) w =
        (μ j + c) * ⟪basis j, FormDomain.toL2 w⟫_ℝ
      rw [G.shiftedSchrodingerForm_apply, heig j w, hJ j]
      ring)
    horth
  have hlb' : (μ k + c) * ‖FormDomain.toL2 u‖ ^ 2 ≤ G.shiftedSchrodingerForm D α q c u u := hlb
  rw [G.shiftedSchrodingerForm_apply, real_inner_self_eq_norm_sq, add_mul] at hlb'
  linarith

/-- **General Hilbert-eigenbasis identification**: given an orthonormal `HilbertBasis ℕ ℝ`
on `G.GraphL2`, variational eigenfunctions `eigvec : ℕ → G.FormDomain D` with
`FormDomain.toL2 (eigvec k) = basis k`, and a monotone eigenvalue sequence `μ : ℕ → ℝ`,
the Courant--Fischer eigenvalues and counting function satisfy `G.schrodingerEigval D α q k = μ k`
and `G.schrodingerCountingLe D α q lam = {j : ℕ | μ j ≤ lam}.ncard`. -/
theorem schrodingerEigval_and_counting_of_hilbertBasis [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2)
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D} {μ : ℕ → ℝ}
    (hmono : Monotone μ)
    (hJ : ∀ k, FormDomain.toL2 (eigvec k) = basis k)
    (heig : ∀ (k : ℕ) (w : G.FormDomain D),
      G.schrodingerForm D α q (eigvec k) w =
        μ k * ⟪FormDomain.toL2 (eigvec k), FormDomain.toL2 w⟫_ℝ) :
    (∀ k, G.schrodingerEigval D α q k = μ k) ∧
    (∀ lam, G.schrodingerCountingLe D α q lam = {j : ℕ | μ j ≤ lam}.ncard) := by
  have hid (k : ℕ) : G.schrodingerEigval D α q k = μ k := by
    let S_all : Set ℝ := { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D),
      Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 } }
    let v : Fin (k + 1) → G.FormDomain D := fun j ↦ eigvec j.1
    have horth_J : Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (v j)) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [show v i = eigvec i.1 from rfl, show v j = eigvec j.1 from rfl, hJ, hJ,
        orthonormal_iff_ite.mp basis.orthonormal i.1 j.1]
      simp [Fin.ext_iff]
    have hlin_v : LinearIndependent ℝ v :=
      horth_J.linearIndependent.of_comp (FormDomain.toL2 (G := G) (D := D)).toLinearMap
    let E₀ : Submodule ℝ (G.FormDomain D) := Submodule.span ℝ (Set.range v)
    have hfin_E₀ : Module.finrank ℝ E₀ = k + 1 := by
      rw [finrank_span_eq_card hlin_v, Fintype.card_fin]
    let R₀ : Set ℝ := { s : ℝ | ∃ u ∈ E₀, u ≠ 0 ∧
      s = G.schrodingerForm D α q u u / ‖FormDomain.toL2 u‖ ^ 2 }
    have hv_ne (j : Fin (k + 1)) : v j ≠ 0 := by
      intro h0
      have h1 : ‖FormDomain.toL2 (v j)‖ = 1 := horth_J.1 j
      rw [h0, map_zero, norm_zero] at h1
      norm_num at h1
    have hR₀_att : μ k ∈ R₀ := by
      refine ⟨v ⟨k, Nat.lt_succ_self k⟩, Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩,
        hv_ne _, ?_⟩
      have h1 := heig k (v ⟨k, Nat.lt_succ_self k⟩)
      have hn : ‖FormDomain.toL2 (v ⟨k, Nat.lt_succ_self k⟩)‖ = 1 := horth_J.1 _
      rw [show v ⟨k, Nat.lt_succ_self k⟩ = eigvec k from rfl] at hn ⊢
      rw [h1, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, div_one]
    have hR₀_upper : ∀ s ∈ R₀, s ≤ μ k := by
      rintro _ ⟨u, huE, hu0, rfl⟩
      obtain ⟨coeff, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huE
      rw [div_le_iff₀ (norm_toL2_sq_pos hu0)]
      exact schrodingerForm_sum_eigvec_le hmono hJ heig k coeff
    have hsSup_E₀ : sSup R₀ = μ k :=
      le_antisymm (csSup_le ⟨μ k, hR₀_att⟩ hR₀_upper)
        (le_csSup ⟨μ k, hR₀_upper⟩ hR₀_att)
    have hlower_all : ∀ r ∈ S_all, μ k ≤ r := by
      rintro _ ⟨E, hfinE, rfl⟩
      have : FiniteDimensional ℝ E :=
        Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
      let proj : E →ₗ[ℝ] (Fin k → ℝ) :=
        { toFun := fun u j ↦ ⟪basis j.1, FormDomain.toL2 u.1⟫_ℝ
          map_add' := fun u₁ u₂ ↦ by ext j; simp [inner_add_right]
          map_smul' := fun a u₁ ↦ by ext j; simp [inner_smul_right] }
      have hker : LinearMap.ker proj ≠ ⊥ :=
        proj.ker_ne_bot_of_finrank_lt (by simp [hfinE])
      obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hu₀_val_ne : u₀.1 ≠ 0 := Subtype.coe_ne_coe.mpr hu₀_ne
      have horth_u₀ (j : ℕ) (hj : j < k) : ⟪basis j, FormDomain.toL2 u₀.1⟫_ℝ = 0 :=
        congrFun (LinearMap.mem_ker.mp hu₀_ker) ⟨j, hj⟩
      have hlb := lower_bound_schrodingerForm_of_hilbertBasis hmono hJ heig horth_u₀
      have hquot : μ k ≤ G.schrodingerForm D α q u₀.1 u₀.1 / ‖FormDomain.toL2 u₀.1‖ ^ 2 := by
        rwa [le_div_iff₀ (norm_toL2_sq_pos hu₀_val_ne)]
      exact hquot.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E)
        ⟨u₀.1, u₀.2, hu₀_val_ne, rfl⟩)
    have hmem_E₀ : μ k ∈ S_all := ⟨E₀, hfin_E₀, hsSup_E₀.symm⟩
    rw [schrodingerEigval_def]
    exact le_antisymm (csInf_le ⟨μ k, hlower_all⟩ hmem_E₀) (le_csInf ⟨μ k, hmem_E₀⟩ hlower_all)
  refine ⟨hid, fun lam ↦ ?_⟩
  simp only [schrodingerCountingLe_def, hid]

end CountingAndHilbertBasis

/-! ### 2. Domain monotonicity and Dirichlet--Kirchhoff finite-codimension interlacing -/

section DomainInterlacing

section InclusionAPI

variable {V BEdge : Type*}

/-- Canonical linear inclusion `G.FormDomain D₂ →ₗ[ℝ] G.FormDomain D₁` when `D₁ ⊆ D₂`. -/
@[expose] noncomputable def FormDomain.inclusion {G : MetricGraph V BEdge Empty} {D₁ D₂ : Set V}
    (hD : D₁ ⊆ D₂) : G.FormDomain D₂ →ₗ[ℝ] G.FormDomain D₁ :=
  Submodule.inclusion (G.formDomainSubmodule_antitone hD)

lemma FormDomain.inclusion_def {G : MetricGraph V BEdge Empty} {D₁ D₂ : Set V} (hD : D₁ ⊆ D₂) :
    FormDomain.inclusion (G := G) hD =
      Submodule.inclusion (G.formDomainSubmodule_antitone hD) := rfl

lemma FormDomain.inclusion_injective {G : MetricGraph V BEdge Empty} {D₁ D₂ : Set V}
    (hD : D₁ ⊆ D₂) : Function.Injective (FormDomain.inclusion (G := G) hD) :=
  Submodule.inclusion_injective _

@[simp, grind =]
lemma FormDomain.toL2_inclusion {G : MetricGraph V BEdge Empty} {D₁ D₂ : Set V}
    (hD : D₁ ⊆ D₂) (u : G.FormDomain D₂) :
    FormDomain.toL2 (FormDomain.inclusion hD u) = FormDomain.toL2 u := rfl

@[simp, grind =]
lemma FormDomain.toDerivL2_inclusion {G : MetricGraph V BEdge Empty} {D₁ D₂ : Set V}
    (hD : D₁ ⊆ D₂) (u : G.FormDomain D₂) :
    FormDomain.toDerivL2 (FormDomain.inclusion hD u) = FormDomain.toDerivL2 u := rfl

@[simp, grind =]
lemma FormDomain.edgeRep_inclusion {G : MetricGraph V BEdge Empty} {D₁ D₂ : Set V}
    (hD : D₁ ⊆ D₂) (u : G.FormDomain D₂) (e : BEdge) (x : ℝ) :
    FormDomain.edgeRep (FormDomain.inclusion hD u) e x = FormDomain.edgeRep u e x := rfl

@[simp, grind =]
lemma FormDomain.vertexVal_inclusion {G : MetricGraph V BEdge Empty} {D₁ D₂ : Set V}
    (hD : D₁ ⊆ D₂) (u : G.FormDomain D₂) (v : V) :
    FormDomain.vertexVal (FormDomain.inclusion hD u) v = FormDomain.vertexVal u v := by
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · obtain ⟨h⟩ := hne
    rw [FormDomain.vertexVal_eq_halfEdgeTraceL _ h, FormDomain.vertexVal_eq_halfEdgeTraceL u h]; rfl
  · have hz {D' : Set V} (x : G.FormDomain D') : FormDomain.vertexVal x v = 0 := by
      have hval : FormDomain.vertexVal x v =
          (@dite (G.FormDomain D' →L[ℝ] ℝ) (Nonempty (G.IncidHalfEdge v)) (Classical.dec _)
            (fun h ↦ (G.halfEdgeTraceL (Classical.choice h)).comp
              (G.formDomainSubmodule D').subtypeL)
            (fun _ ↦ 0)) x := rfl
      rw [hval, dite_eq_right_of_eq_false (eq_false hne)]; rfl
    rw [hz _, hz _]

/-- Vertex-evaluation linear map `G.FormDomain ∅ →ₗ[ℝ] (V → ℝ)`. -/
private noncomputable def vertexValLM (G : MetricGraph V BEdge Empty) :
    G.FormDomain ∅ →ₗ[ℝ] (V → ℝ) :=
  LinearMap.pi fun v : V ↦ (FormDomain.vertexValL (G := G) (D := ∅) v).toLinearMap

private lemma ker_vertexValLM_eq_range_inclusion (G : MetricGraph V BEdge Empty) :
    LinearMap.ker (vertexValLM G) =
      LinearMap.range (FormDomain.inclusion (G := G) (empty_subset Set.univ)) := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hu
    have hv (v : V) : FormDomain.vertexVal u v = 0 := congrFun hu v
    refine ⟨⟨u.1, G.mem_formDomainSubmodule_iff.mpr
      ⟨(G.mem_formDomainSubmodule_iff.mp u.2).1, fun v _ h ↦ ?_⟩⟩, Subtype.ext rfl⟩
    rw [← FormDomain.vertexVal_eq_halfEdgeTraceL u h, hv v]
  · rintro ⟨w, rfl⟩
    ext v
    simp only [vertexValLM, LinearMap.pi_apply, ContinuousLinearMap.coe_coe,
      FormDomain.vertexValL_apply, FormDomain.vertexVal_inclusion]
    exact FormDomain.vertexVal_eq_zero_of_mem w (Set.mem_univ v)

end InclusionAPI

variable {V BEdge : Type*} [Fintype BEdge]

/-- The bilinear form `G.schrodingerForm _ 0 q` is preserved under `FormDomain.inclusion hD`. -/
@[simp, grind =]
lemma schrodingerForm_inclusion [Finite V] {G : MetricGraph V BEdge Empty} {D₁ D₂ : Set V}
    (hD : D₁ ⊆ D₂) (q : G.GraphL2) (u w : G.FormDomain D₂) :
    G.schrodingerForm D₁ 0 q (FormDomain.inclusion hD u) (FormDomain.inclusion hD w) =
      G.schrodingerForm D₂ 0 q u w := by
  let _ := Fintype.ofFinite V
  classical
  simp only [schrodingerForm_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    FormDomain.toDerivL2_inclusion, FormDomain.edgeRep_inclusion]

/-- **Dirichlet domain monotonicity**: shrinking the Dirichlet vertex set (`D₁ ⊆ D₂`) lowers
every Courant--Fischer eigenvalue (`G.schrodingerEigval D₁ 0 q k ≤ G.schrodingerEigval D₂ 0 q k`).
-/
theorem schrodingerEigval_le_of_subset [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {D₁ D₂ : Set V} (hD : D₁ ⊆ D₂)
    (q : G.GraphL2) (k : ℕ) :
    G.schrodingerEigval D₁ 0 q k ≤ G.schrodingerEigval D₂ 0 q k := by
  obtain ⟨basis, _, -, -, hJ, -⟩ := G.exists_schrodinger_eigenbasis D₂ 0 q
  rw [schrodingerEigval_def, schrodingerEigval_def]
  refine le_csInf (nonempty_courantFischer_of_hilbertBasis hJ k) ?_
  rintro _ ⟨E₂, hfinE₂, rfl⟩
  let ι := FormDomain.inclusion (G := G) hD
  let E₁ : Submodule ℝ (G.FormDomain D₁) := Submodule.map ι E₂
  have hfinE₁ : Module.finrank ℝ E₁ = k + 1 := by
    rw [← (E₂.equivMapOfInjective ι (FormDomain.inclusion_injective hD)).finrank_eq, hfinE₂]
  have hmem₁ : sSup { s : ℝ | ∃ u ∈ E₂, u ≠ 0 ∧
      s = G.schrodingerForm D₂ 0 q u u / ‖FormDomain.toL2 u‖ ^ 2 } ∈
      { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D₁), Module.finrank ℝ E = k + 1 ∧
        r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
          s = G.schrodingerForm D₁ 0 q u u / ‖FormDomain.toL2 u‖ ^ 2 } } := by
    refine ⟨E₁, hfinE₁, ?_⟩
    congr 1
    ext s
    constructor
    · rintro ⟨u, huE₂, hu0, rfl⟩
      refine ⟨ι u, Submodule.mem_map_of_mem huE₂,
        fun h0 ↦ hu0 ((FormDomain.inclusion_injective hD) (h0.trans (map_zero ι).symm)), ?_⟩
      simp only [ι, schrodingerForm_inclusion, FormDomain.toL2_inclusion]
    · rintro ⟨x, hxE₁, hx0, rfl⟩
      obtain ⟨u, huE₂, rfl⟩ := Submodule.mem_map.mp hxE₁
      refine ⟨u, huE₂, fun h0 ↦ hx0 (by rw [h0, map_zero]), ?_⟩
      simp only [ι, schrodingerForm_inclusion, FormDomain.toL2_inclusion]
  exact csInf_le (bddBelow_courantFischer G D₁ 0 q k) hmem₁

/-- **Finite-codimension Dirichlet--Kirchhoff interlacing**:
`G.schrodingerEigval Set.univ 0 q k ≤ G.schrodingerEigval ∅ 0 q (k + Nat.card V)`. -/
theorem schrodingerEigval_univ_le_empty_add_card [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (q : G.GraphL2) (k : ℕ) :
    G.schrodingerEigval Set.univ 0 q k ≤ G.schrodingerEigval ∅ 0 q (k + Nat.card V) := by
  let _ := Fintype.ofFinite V
  obtain ⟨basis, eigvec, hmono, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis ∅ 0 q
  let n : ℕ := k + Nat.card V
  let v : Fin (n + 1) → G.FormDomain ∅ := fun j ↦ eigvec j.1
  have horth_J : Orthonormal ℝ (fun j : Fin (n + 1) ↦ FormDomain.toL2 (v j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show v i = eigvec i.1 from rfl, show v j = eigvec j.1 from rfl, hJ, hJ,
      orthonormal_iff_ite.mp basis.orthonormal i.1 j.1]
    simp [Fin.ext_iff]
  have hlin_v : LinearIndependent ℝ v :=
    horth_J.linearIndependent.of_comp (FormDomain.toL2 (G := G) (D := ∅)).toLinearMap
  let E₀ : Submodule ℝ (G.FormDomain ∅) := Submodule.span ℝ (Set.range v)
  have hfin_E₀ : Module.finrank ℝ E₀ = n + 1 := by
    rw [finrank_span_eq_card hlin_v, Fintype.card_fin]
  have : FiniteDimensional ℝ E₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let T_E : E₀ →ₗ[ℝ] (V → ℝ) := (vertexValLM G).comp E₀.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker T_E
  have hrange_le : Module.finrank ℝ (LinearMap.range T_E) ≤ Nat.card V := by
    rw [← show Module.finrank ℝ (V → ℝ) = Nat.card V from
      by rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]]
    exact Submodule.finrank_le _
  have hker_ge : k + 1 ≤ Module.finrank ℝ (LinearMap.ker T_E) := by dsimp only [n] at hfin_E₀; omega
  let b := Module.finBasis ℝ (LinearMap.ker T_E)
  let ι := FormDomain.inclusion (G := G) (empty_subset Set.univ)
  let idx : Fin (k + 1) → Fin (Module.finrank ℝ (LinearMap.ker T_E)) := Fin.castLE hker_ge
  have hmem_range (i : Fin (k + 1)) :
      ((b (idx i)).1.1 : G.FormDomain ∅) ∈ LinearMap.range ι := by
    rw [← ker_vertexValLM_eq_range_inclusion G, LinearMap.mem_ker]
    exact LinearMap.mem_ker.mp (b (idx i)).2
  let w : Fin (k + 1) → G.FormDomain Set.univ := fun i ↦ (hmem_range i).choose
  have hw_eq (i : Fin (k + 1)) : ι (w i) = (b (idx i)).1.1 := (hmem_range i).choose_spec
  have hlin_b : LinearIndependent ℝ (fun i : Fin (k + 1) ↦ ι (w i)) := by
    have h1 : LinearIndependent ℝ (fun i : Fin (k + 1) ↦ b (idx i)) :=
      b.linearIndependent.comp idx (Fin.castLE_injective hker_ge)
    have h2 : LinearIndependent ℝ (fun i : Fin (k + 1) ↦
        E₀.subtype ((LinearMap.ker T_E).subtype (b (idx i)))) :=
      (h1.map' _ (Submodule.ker_subtype _)).map' _ (Submodule.ker_subtype _)
    have hfun : (fun i : Fin (k + 1) ↦ E₀.subtype ((LinearMap.ker T_E).subtype (b (idx i)))) =
        fun i : Fin (k + 1) ↦ ι (w i) := funext fun i ↦ (hw_eq i).symm
    rwa [← hfun]
  have hlin_w : LinearIndependent ℝ w := hlin_b.of_comp ι
  let E_univ : Submodule ℝ (G.FormDomain Set.univ) := Submodule.span ℝ (Set.range w)
  have hfin_E_univ : Module.finrank ℝ E_univ = k + 1 := by
    rw [finrank_span_eq_card hlin_w, Fintype.card_fin]
  have hsub_E₀ : Submodule.map ι E_univ ≤ E₀ := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hw_eq i]
    exact (b (idx i)).1.2
  have hray_le : ∀ u ∈ E_univ, u ≠ 0 →
      G.schrodingerForm Set.univ 0 q u u / ‖FormDomain.toL2 u‖ ^ 2 ≤
        G.schrodingerEigval ∅ 0 q n := by
    intro u huE hu0
    have hιu_mem : ι u ∈ E₀ := hsub_E₀ (Submodule.mem_map_of_mem huE)
    obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hιu_mem
    have hform := schrodingerForm_sum_eigvec_le hmono hJ heig n coeff
    change G.schrodingerForm ∅ 0 q (∑ i, coeff i • v i) (∑ i, coeff i • v i) ≤
      G.schrodingerEigval ∅ 0 q n * ‖FormDomain.toL2 (∑ i, coeff i • v i)‖ ^ 2 at hform
    rw [hcoeff] at hform
    rw [div_le_iff₀ (norm_toL2_sq_pos hu0)]
    simpa only [ι, schrodingerForm_inclusion, FormDomain.toL2_inclusion] using hform
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_eq_succ E_univ hfin_E_univ
  have hsSup_le : sSup { s : ℝ | ∃ u ∈ E_univ, u ≠ 0 ∧
      s = G.schrodingerForm Set.univ 0 q u u / ‖FormDomain.toL2 u‖ ^ 2 } ≤
      G.schrodingerEigval ∅ 0 q n :=
    csSup_le ⟨G.schrodingerForm Set.univ 0 q u₀ u₀ / ‖FormDomain.toL2 u₀‖ ^ 2,
      u₀, hu₀_mem, hu₀_ne, rfl⟩ fun _ ⟨u, huE, hu0, hs⟩ ↦ hs ▸ hray_le u huE hu0
  rw [schrodingerEigval_def]
  exact (csInf_le (bddBelow_courantFischer G Set.univ 0 q k)
    ⟨E_univ, hfin_E_univ, rfl⟩).trans hsSup_le

/-- Antitonicity of the eigenvalue counting function with respect to the Dirichlet vertex set
when `α = 0`. -/
theorem schrodingerCountingLe_anti_of_subset [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {D₁ D₂ : Set V} (hD : D₁ ⊆ D₂)
    (q : G.GraphL2) (lam : ℝ) :
    G.schrodingerCountingLe D₂ 0 q lam ≤ G.schrodingerCountingLe D₁ 0 q lam := by
  rw [schrodingerCountingLe_def, schrodingerCountingLe_def]
  exact Set.ncard_le_ncard
    (fun k hk ↦ (G.schrodingerEigval_le_of_subset hD q k).trans hk)
    (G.finite_setOf_schrodingerEigval_le D₁ 0 q lam)

/-- Counting comparison between full Dirichlet (`Set.univ`) and pure Kirchhoff (`∅`) boundary
conditions: `N_{V}(lam) ≤ N_∅(lam)`. -/
theorem schrodingerCountingLe_univ_le_empty [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (q : G.GraphL2) (lam : ℝ) :
    G.schrodingerCountingLe Set.univ 0 q lam ≤ G.schrodingerCountingLe ∅ 0 q lam :=
  G.schrodingerCountingLe_anti_of_subset (empty_subset Set.univ) q lam

/-- Finite-codimension counting interlacing: `N_∅(lam) ≤ N_{V}(lam) + |V|`. -/
theorem schrodingerCountingLe_empty_le_univ_add_card [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (q : G.GraphL2) (lam : ℝ) :
    G.schrodingerCountingLe ∅ 0 q lam ≤
      G.schrodingerCountingLe Set.univ 0 q lam + Nat.card V := by
  by_contra hlt
  rw [not_le] at hlt
  have hle_empty : G.schrodingerEigval ∅ 0 q
      (G.schrodingerCountingLe Set.univ 0 q lam + Nat.card V) ≤ lam :=
    (G.schrodingerEigval_le_iff_lt_schrodingerCountingLe ∅ 0 q lam
      (G.schrodingerCountingLe Set.univ 0 q lam + Nat.card V)).mpr hlt
  have hle_univ : G.schrodingerEigval Set.univ 0 q
      (G.schrodingerCountingLe Set.univ 0 q lam) ≤ lam :=
    (G.schrodingerEigval_univ_le_empty_add_card q
      (G.schrodingerCountingLe Set.univ 0 q lam)).trans hle_empty
  have hcontra := (G.schrodingerEigval_le_iff_lt_schrodingerCountingLe Set.univ 0 q lam
    (G.schrodingerCountingLe Set.univ 0 q lam)).mp hle_univ
  exact (lt_irrefl _) hcontra

end DomainInterlacing

/-! ### 3. Exact Dirichlet sine spectrum on `G.FormDomain Set.univ` at `α = 0, q = 0` -/

section DirichletSineSpectrum

variable {V BEdge : Type*}

private noncomputable def sineModeFun (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ)
    (x : ℝ) : ℝ :=
  Real.sqrt (2 / G.edgeLen e) *
    Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * x / G.edgeLen e)

private noncomputable def sineModeDerivFun (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ)
    (x : ℝ) : ℝ :=
  Real.sqrt (2 / G.edgeLen e) * (((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e) *
    Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * x / G.edgeLen e)

private lemma hasDerivAt_sineModeFun (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ)
    (x : ℝ) :
    HasDerivAt (sineModeFun G e m) (sineModeDerivFun G e m x) x := by
  let ω : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e
  have harg : HasDerivAt (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * Real.pi * t / G.edgeLen e) ω x := by
    have h := ((hasDerivAt_id' x).const_mul (((m + 1 : ℕ) : ℝ) * Real.pi)).div_const (G.edgeLen e)
    simpa only [id_eq, mul_one, ω] using h
  refine (harg.sin.const_mul (Real.sqrt (2 / G.edgeLen e))).congr_deriv ?_
  dsimp only [sineModeDerivFun, ω]; ring

private lemma hasDerivAt_sineModeDerivFun (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ)
    (x : ℝ) :
    HasDerivAt (sineModeDerivFun G e m)
      (-((((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e) ^ 2) * sineModeFun G e m x) x := by
  let ω : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e
  have harg : HasDerivAt (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * Real.pi * t / G.edgeLen e) ω x := by
    have h := ((hasDerivAt_id' x).const_mul (((m + 1 : ℕ) : ℝ) * Real.pi)).div_const (G.edgeLen e)
    simpa only [id_eq, mul_one, ω] using h
  have hfun : sineModeDerivFun G e m = fun t : ℝ ↦
      (Real.sqrt (2 / G.edgeLen e) * ω) *
        Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * t / G.edgeLen e) := rfl
  rw [hfun]
  refine (harg.cos.const_mul (Real.sqrt (2 / G.edgeLen e) * ω)).congr_deriv ?_
  dsimp only [sineModeFun, ω]; ring

private lemma memLp_sineModeFun (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ) :
    MemLp (sineModeFun G e m) 2 (volume.restrict (Ioo 0 (G.edgeLen e))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (G.edgeLen e))) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  refine MemLp.of_bound (by unfold sineModeFun; fun_prop)
    (Real.sqrt (2 / G.edgeLen e)) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, sineModeFun, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma memLp_sineModeDerivFun (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ) :
    MemLp (sineModeDerivFun G e m) 2 (volume.restrict (Ioo 0 (G.edgeLen e))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (G.edgeLen e))) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  refine MemLp.of_bound (by unfold sineModeDerivFun; fun_prop)
    (Real.sqrt (2 / G.edgeLen e) * (((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e))
    (Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ Real.sqrt (2 / G.edgeLen e) *
      (((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (G.edgeLen_nonneg e))
  rw [Real.norm_eq_abs, sineModeDerivFun, abs_mul, abs_of_nonneg hnonneg]
  exact mul_le_of_le_one_right hnonneg (Real.abs_cos_le_one _)

private noncomputable def edgeSineW1p (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ) :
    TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2 := by
  let Ω : Opens ℝ := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩
  let uLp := (memLp_sineModeFun G e m).toLp (sineModeFun G e m)
  let gLp := (memLp_sineModeDerivFun G e m).toLp (sineModeDerivFun G e m)
  refine TauCeti.W1p.mk uLp gLp ?_
  have hfderiv : fderiv ℝ (sineModeFun G e m) = fun x ↦ innerSL ℝ (sineModeDerivFun G e m x) := by
    ext x; rw [(hasDerivAt_sineModeFun G e m x).hasFDerivAt.fderiv]; simp
  have hloc : LocallyIntegrableOn (fderiv ℝ (sineModeFun G e m)) Ω volume := by
    rw [hfderiv]
    exact ((innerSL ℝ (E := ℝ)).continuous.comp
      (by unfold sineModeDerivFun; fun_prop)).locallyIntegrable.locallyIntegrableOn _
  have hweak := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Ω) hloc
    fun x _ ↦ (hasDerivAt_sineModeFun G e m x).differentiableAt
  rw [hfderiv] at hweak
  refine (hweak.congr_ae (memLp_sineModeFun G e m).coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [(memLp_sineModeDerivFun G e m).coeFn_toLp] with x hx; rw [hx]

private lemma edgeSineW1p_mem_w1p0Submodule (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ) :
    edgeSineW1p G e m ∈
      TauCeti.w1p0Submodule (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2 := by
  have hlen : 0 < G.edgeLen e := G.edgeLen_pos e
  rw [TauCeti.W1p.mem_w1p0Submodule_Ioo_iff (by norm_num) hlen]
  have hval : (TauCeti.W1p.value (edgeSineW1p G e m) : ℝ → ℝ) =ᵐ[volume.restrict
      (Ioo 0 (G.edgeLen e))] sineModeFun G e m := by
    simpa only [edgeSineW1p, TauCeti.W1p.value_mk] using (memLp_sineModeFun G e m).coeFn_toLp
  have hgrad : (TauCeti.W1p.gradient (edgeSineW1p G e m) : ℝ → ℝ) =ᵐ[volume.restrict
      (Ioo 0 (G.edgeLen e))] sineModeDerivFun G e m := by
    simpa only [edgeSineW1p, TauCeti.W1p.gradient_mk] using
      (memLp_sineModeDerivFun G e m).coeFn_toLp
  have hgrad_Ioc : (TauCeti.W1p.gradient (edgeSineW1p G e m) : ℝ → ℝ) =ᵐ[volume.restrict
      (Ioc 0 (G.edgeLen e))] sineModeDerivFun G e m := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hftc (t : ℝ) (ht0 : 0 ≤ t) (htL : t ≤ G.edgeLen e) :
      ∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient (edgeSineW1p G e m) s =
        sineModeFun G e m t - sineModeFun G e m 0 := by
    rw [intervalIntegral.integral_of_le ht0]
    have hsub : Ioc 0 t ⊆ Ioc 0 (G.edgeLen e) := Ioc_subset_Ioc_right htL
    have hae : (TauCeti.W1p.gradient (edgeSineW1p G e m) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 t)]
        sineModeDerivFun G e m :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hgrad_Ioc
    rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le ht0]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_sineModeFun G e m s)
      ((by unfold sineModeDerivFun; fun_prop : Continuous _).intervalIntegrable _ _)
  have h0 : sineModeFun G e m 0 = 0 := by simp [sineModeFun]
  have hL : sineModeFun G e m (G.edgeLen e) = 0 := by
    rw [sineModeFun, mul_div_cancel_right₀ _ hlen.ne', Real.sin_nat_mul_pi, mul_zero]
  refine ⟨?_, ?_⟩
  · filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    rw [ht, hftc t htIoo.1.le htIoo.2.le, h0, sub_zero]
  · rw [hftc (G.edgeLen e) hlen.le le_rfl, hL, h0, sub_zero]

/-- Normalized sine mode on bounded edge `e` in `W^{1,2}_0(0, ℓ_e)`. -/
noncomputable def edgeSineW1p0 (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ) :
    TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2 :=
  ⟨edgeSineW1p G e m, edgeSineW1p_mem_w1p0Submodule G e m⟩

private lemma value_edgeSineW1p0_ae_eq (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ) :
    (TauCeti.W1p.value (edgeSineW1p0 G e m : G.EdgeH1 e) : ℝ → ℝ) =ᵐ[volume.restrict
      (Ioo 0 (G.edgeLen e))] sineModeFun G e m := by
  simpa only [edgeSineW1p0, edgeSineW1p, TauCeti.W1p.value_mk] using
    (memLp_sineModeFun G e m).coeFn_toLp

private lemma gradient_edgeSineW1p0_ae_eq (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ) :
    (TauCeti.W1p.gradient (edgeSineW1p0 G e m : G.EdgeH1 e) : ℝ → ℝ) =ᵐ[volume.restrict
      (Ioo 0 (G.edgeLen e))] sineModeDerivFun G e m := by
  simpa only [edgeSineW1p0, edgeSineW1p, TauCeti.W1p.gradient_mk] using
    (memLp_sineModeDerivFun G e m).coeFn_toLp

/-- Normalized Dirichlet sine mode on bounded edge `e` with frequency index `m`, embedded into
`G.FormDomain Set.univ`. -/
@[expose] noncomputable def dirichletSineMode (G : MetricGraph V BEdge Empty)
    (e : BEdge) (m : ℕ) : G.FormDomain Set.univ :=
  FormDomain.ofEdgeW1p0 (G := G) (D := Set.univ) e (edgeSineW1p0 G e m)

lemma dirichletSineMode_def (G : MetricGraph V BEdge Empty)
    (e : BEdge) (m : ℕ) :
    dirichletSineMode G e m =
      FormDomain.ofEdgeW1p0 (G := G) (D := Set.univ) e (edgeSineW1p0 G e m) := rfl

private lemma ofEdgeW1p0_coe {G : MetricGraph V BEdge Empty} (D : Set V)
    (e : BEdge) (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) :
    (FormDomain.ofEdgeW1p0 (G := G) (D := D) e w).1 =
      @PiLp.single 2 BEdge G.EdgeH1 (Classical.decEq BEdge) _ e (w : G.EdgeH1 e) := rfl

private lemma toL2_ofEdgeW1p0_same {G : MetricGraph V BEdge Empty} (D : Set V)
    (e : BEdge) (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) :
    FormDomain.toL2 (FormDomain.ofEdgeW1p0 (G := G) (D := D) e w) e =
      TauCeti.W1p.value (w : G.EdgeH1 e) := by
  classical
  rw [FormDomain.toL2_apply, ofEdgeW1p0_coe, PiLp.ofLp_single, Pi.single_eq_same]

private lemma toL2_ofEdgeW1p0_ne {G : MetricGraph V BEdge Empty} (D : Set V)
    {e e' : BEdge} (hne : e' ≠ e)
    (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) :
    FormDomain.toL2 (FormDomain.ofEdgeW1p0 (G := G) (D := D) e w) e' = 0 := by
  classical
  rw [FormDomain.toL2_apply, ofEdgeW1p0_coe, PiLp.ofLp_single, Pi.single_eq_of_ne hne,
    ← TauCeti.W1p.valueL_apply, map_zero]

private lemma toDerivL2_ofEdgeW1p0_same {G : MetricGraph V BEdge Empty} (D : Set V)
    (e : BEdge) (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) :
    FormDomain.toDerivL2 (FormDomain.ofEdgeW1p0 (G := G) (D := D) e w) e =
      TauCeti.W1p.gradient (w : G.EdgeH1 e) := by
  classical
  rw [FormDomain.toDerivL2_apply, ofEdgeW1p0_coe, PiLp.ofLp_single, Pi.single_eq_same]

private lemma toDerivL2_ofEdgeW1p0_ne {G : MetricGraph V BEdge Empty} (D : Set V)
    {e e' : BEdge} (hne : e' ≠ e)
    (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) :
    FormDomain.toDerivL2 (FormDomain.ofEdgeW1p0 (G := G) (D := D) e w) e' = 0 := by
  classical
  rw [FormDomain.toDerivL2_apply, ofEdgeW1p0_coe, PiLp.ofLp_single, Pi.single_eq_of_ne hne,
    ← TauCeti.W1p.gradientL_apply, map_zero]

private lemma schrodingerForm_zero_zero_eq_inner [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (u w : G.FormDomain D) :
    G.schrodingerForm D 0 0 u w = ⟪FormDomain.toDerivL2 u, FormDomain.toDerivL2 w⟫_ℝ := by
  let _ := Fintype.ofFinite V
  classical
  rw [G.schrodingerForm_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hpot : ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      ((0 : G.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep w e x = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hzero : (fun x ↦ ((0 : G.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) =ᵐ[volume.restrict
          (Ioo 0 (G.edgeLen e))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx
      rw [PiLp.zero_apply, hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hzero, integral_zero]
  rw [hpot, add_zero]

private lemma integral_toL2_dirichletSineMode_ne_left
    {G : MetricGraph V BEdge Empty} {e e' : BEdge} (hne : e' ≠ e) (m : ℕ)
    (g : ℝ → ℝ) :
    ∫ x in Ioo 0 (G.edgeLen e'),
      FormDomain.toL2 (dirichletSineMode G e m) e' x * g x = 0 := by
  have h0 := toL2_ofEdgeW1p0_ne (G := G) Set.univ hne (edgeSineW1p0 G e m)
  have hae : (fun x ↦ FormDomain.toL2 (dirichletSineMode G e m) e' x * g x) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e'))] fun _ ↦ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e')))] with x hx
    rw [dirichletSineMode_def, h0, hx, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae hae, integral_zero]

private lemma integral_toDerivL2_dirichletSineMode_ne_left
    {G : MetricGraph V BEdge Empty} {e e' : BEdge} (hne : e' ≠ e) (m : ℕ)
    (g : ℝ → ℝ) :
    ∫ x in Ioo 0 (G.edgeLen e'),
      FormDomain.toDerivL2 (dirichletSineMode G e m) e' x * g x = 0 := by
  have h0 := toDerivL2_ofEdgeW1p0_ne (G := G) Set.univ hne (edgeSineW1p0 G e m)
  have hae : (fun x ↦ FormDomain.toDerivL2 (dirichletSineMode G e m) e' x * g x) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e'))] fun _ ↦ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e')))] with x hx
    rw [dirichletSineMode_def, h0, hx, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae hae, integral_zero]

/-- **Dirichlet sine eigenfunction equation**: each normalized edge sine mode
`dirichletSineMode G e m` solves the weak Dirichlet eigenvalue problem for `α = 0, q = 0` with
eigenvalue `(((m + 1 : ℕ) : ℝ) * π / G.edgeLen e) ^ 2`. -/
theorem schrodingerForm_dirichletSineMode [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (e : BEdge) (m : ℕ) (w : G.FormDomain Set.univ) :
    G.schrodingerForm Set.univ 0 0 (dirichletSineMode G e m) w =
      (((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e) ^ 2 *
        ⟪FormDomain.toL2 (dirichletSineMode G e m), FormDomain.toL2 w⟫_ℝ := by
  have hlen := G.edgeLen_pos e
  let lam : ℝ := (((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e) ^ 2
  rw [schrodingerForm_zero_zero_eq_inner, G.inner_graphL2_eq_sum]
  rw [Finset.sum_eq_single e
    (fun e' _ hne ↦ integral_toDerivL2_dirichletSineMode_ne_left hne m (FormDomain.toDerivL2 w e'))
    (fun h ↦ (h (Finset.mem_univ e)).elim)]
  have hL : ∫ x in Ioo 0 (G.edgeLen e),
      FormDomain.toDerivL2 (dirichletSineMode G e m) e x * FormDomain.toDerivL2 w e x =
      ∫ x in (0 : ℝ)..G.edgeLen e,
        sineModeDerivFun G e m x * FormDomain.toDerivL2 w e x := by
    rw [intervalIntegral.integral_of_le hlen.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have h1 := toDerivL2_ofEdgeW1p0_same (G := G) Set.univ e (edgeSineW1p0 G e m)
    filter_upwards [gradient_edgeSineW1p0_ae_eq G e m] with x hx
    rw [dirichletSineMode_def, h1, hx]
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩
      (FormDomain.toL2 w e : ℝ → ℝ) (FormDomain.toDerivL2 w e : ℝ → ℝ) 1 := by
    simpa [FormDomain.toL2_apply, FormDomain.toDerivL2_apply] using
      (TauCeti.W1p.hasWeakFDerivOn (w.1 e)).hasWeakLineDerivOn (1 : ℝ)
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (G.edgeLen e))) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  have hibp := hweak.integral_deriv_smul_eq_sub ((Lp.memLp _).integrable one_le_two)
    (FormDomain.continuousOn_edgeRep w e) (FormDomain.toL2_ae_eq_edgeRep w e) hlen.le
    (φ := sineModeDerivFun G e m) (by unfold sineModeDerivFun; fun_prop)
  have hw_0 : FormDomain.edgeRep w e 0 = 0 := by
    rw [FormDomain.edgeRep_at_zero]
    exact FormDomain.vertexVal_eq_zero_of_mem w (Set.mem_univ _)
  have hw_L : FormDomain.edgeRep w e (G.edgeLen e) = 0 := by
    rw [FormDomain.edgeRep_at_edgeLen]
    exact FormDomain.vertexVal_eq_zero_of_mem w (Set.mem_univ _)
  simp only [smul_eq_mul, hw_L, hw_0, mul_zero, sub_self, zero_sub] at hibp
  have hder : ∫ t in (0 : ℝ)..G.edgeLen e,
      deriv (sineModeDerivFun G e m) t * FormDomain.edgeRep w e t =
      -lam * ∫ t in (0 : ℝ)..G.edgeLen e, sineModeFun G e m t * FormDomain.edgeRep w e t := by
    have hcongr : ∫ t in (0 : ℝ)..G.edgeLen e,
        deriv (sineModeDerivFun G e m) t * FormDomain.edgeRep w e t =
        ∫ t in (0 : ℝ)..G.edgeLen e,
          (-lam) * (sineModeFun G e m t * FormDomain.edgeRep w e t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [(hasDerivAt_sineModeDerivFun G e m t).deriv]
      dsimp only [lam]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hR : ⟪FormDomain.toL2 (dirichletSineMode G e m), FormDomain.toL2 w⟫_ℝ =
      ∫ t in (0 : ℝ)..G.edgeLen e, sineModeFun G e m t * FormDomain.edgeRep w e t := by
    rw [G.inner_graphL2_eq_sum, Finset.sum_eq_single e
      (fun e' _ hne ↦ integral_toL2_dirichletSineMode_ne_left hne m (FormDomain.toL2 w e'))
      (fun h ↦ (h (Finset.mem_univ e)).elim),
      intervalIntegral.integral_of_le hlen.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have h1 := toL2_ofEdgeW1p0_same (G := G) Set.univ e (edgeSineW1p0 G e m)
    filter_upwards [value_edgeSineW1p0_ae_eq G e m, FormDomain.toL2_ae_eq_edgeRep w e]
      with x hx1 hx2
    rw [dirichletSineMode_def, h1, hx1, hx2]
  rw [hL, show ∫ t in (0 : ℝ)..G.edgeLen e, sineModeDerivFun G e m t * FormDomain.toDerivL2 w e t =
    -(∫ t in (0 : ℝ)..G.edgeLen e, deriv (sineModeDerivFun G e m) t * FormDomain.edgeRep w e t)
    by linarith [hibp], hder, hR]
  ring

/-- Orthonormality of the Dirichlet sine modes in `G.GraphL2`. -/
theorem orthonormal_toL2_dirichletSineMode [Fintype BEdge] (G : MetricGraph V BEdge Empty) :
    Orthonormal ℝ (fun p : BEdge × ℕ ↦ FormDomain.toL2 (dirichletSineMode G p.1 p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨e₁, m₁⟩ ⟨e₂, m₂⟩
  rw [G.inner_graphL2_eq_sum]
  by_cases he : e₁ = e₂
  · subst he
    rw [Finset.sum_eq_single e₁
      (fun e' _ hne ↦ integral_toL2_dirichletSineMode_ne_left hne m₁
        (FormDomain.toL2 (dirichletSineMode G e₁ m₂) e'))
      (fun h ↦ (h (Finset.mem_univ e₁)).elim)]
    have hlen : 0 < G.edgeLen e₁ := G.edgeLen_pos e₁
    have hint : ∫ x in Ioo 0 (G.edgeLen e₁),
        FormDomain.toL2 (dirichletSineMode G e₁ m₁) e₁ x *
          FormDomain.toL2 (dirichletSineMode G e₁ m₂) e₁ x =
        (2 / G.edgeLen e₁) * ∫ x in (0 : ℝ)..G.edgeLen e₁,
          Real.sin (((m₁ : ℝ) + 1) * (Real.pi / G.edgeLen e₁ * x)) *
            Real.sin (((m₂ : ℝ) + 1) * (Real.pi / G.edgeLen e₁ * x)) := by
      rw [intervalIntegral.integral_of_le hlen.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      have h1 := toL2_ofEdgeW1p0_same (G := G) Set.univ e₁ (edgeSineW1p0 G e₁ m₁)
      have h2 := toL2_ofEdgeW1p0_same (G := G) Set.univ e₁ (edgeSineW1p0 G e₁ m₂)
      filter_upwards [value_edgeSineW1p0_ae_eq G e₁ m₁, value_edgeSineW1p0_ae_eq G e₁ m₂]
        with x hx1 hx2
      simp_rw [dirichletSineMode_def]
      rw [h1, h2, hx1, hx2, sineModeFun, sineModeFun]
      have hsq : Real.sqrt (2 / G.edgeLen e₁) * Real.sqrt (2 / G.edgeLen e₁) =
          2 / G.edgeLen e₁ := Real.mul_self_sqrt (div_nonneg zero_le_two hlen.le)
      have harg1 : ((m₁ + 1 : ℕ) : ℝ) * Real.pi * x / G.edgeLen e₁ =
          ((m₁ : ℝ) + 1) * (Real.pi / G.edgeLen e₁ * x) := by push_cast; ring
      have harg2 : ((m₂ + 1 : ℕ) : ℝ) * Real.pi * x / G.edgeLen e₁ =
          ((m₂ : ℝ) + 1) * (Real.pi / G.edgeLen e₁ * x) := by push_cast; ring
      rw [harg1, harg2]
      linear_combination (Real.sin (((m₁ : ℝ) + 1) * (Real.pi / G.edgeLen e₁ * x)) *
        Real.sin (((m₂ : ℝ) + 1) * (Real.pi / G.edgeLen e₁ * x))) * hsq
    have hch := intervalIntegral.integral_comp_mul_left
      (fun θ ↦ Real.sin (((m₁ : ℝ) + 1) * θ) * Real.sin (((m₂ : ℝ) + 1) * θ))
      (div_ne_zero Real.pi_ne_zero hlen.ne') (a := 0) (b := G.edgeLen e₁)
    rw [mul_zero, div_mul_cancel₀ _ hlen.ne', smul_eq_mul, inv_div] at hch
    rw [hint, hch, ← mul_assoc,
      show 2 / G.edgeLen e₁ * (G.edgeLen e₁ / Real.pi) = 2 / Real.pi by field_simp [hlen.ne'],
      TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m₁ m₂]
    by_cases hm : m₁ = m₂
    · subst hm; simp
    · simp [hm]
  · rw [ite_eq_right (fun h ↦ he (congrArg Prod.fst h))]
    refine Finset.sum_eq_zero fun e' _ ↦ ?_
    by_cases he1 : e' = e₁
    · subst he1
      have hcomm : (fun x ↦ FormDomain.toL2 (dirichletSineMode G e' m₁) e' x *
          FormDomain.toL2 (dirichletSineMode G e₂ m₂) e' x) =
          (fun x ↦ FormDomain.toL2 (dirichletSineMode G e₂ m₂) e' x *
            FormDomain.toL2 (dirichletSineMode G e' m₁) e' x) :=
        funext fun x ↦ mul_comm _ _
      rw [hcomm]
      exact integral_toL2_dirichletSineMode_ne_left he m₂
        (FormDomain.toL2 (dirichletSineMode G e' m₁) e')
    · exact integral_toL2_dirichletSineMode_ne_left he1 m₁
        (FormDomain.toL2 (dirichletSineMode G e₂ m₂) e')

/-- Completeness of the Dirichlet sine modes in `G.GraphL2`. -/
theorem orthogonal_span_toL2_dirichletSineMode_eq_bot [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) :
    (Submodule.span ℝ
      (Set.range fun p : BEdge × ℕ ↦ FormDomain.toL2 (dirichletSineMode G p.1 p.2)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf; apply PiLp.ext; intro e
  have hlen : 0 < G.edgeLen e := G.edgeLen_pos e
  have hf_oc : MemLp (f e) 2 (volume.restrict (Ioc 0 (G.edgeLen e))) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp (f e)
  have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hf_oc.integrable one_le_two)
      fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hin := (Submodule.mem_orthogonal _ _).1 hf _
      (Submodule.subset_span ⟨(e, m), rfl⟩)
    rw [G.inner_graphL2_eq_sum, Finset.sum_eq_single e
      (fun e' _ hne ↦ integral_toL2_dirichletSineMode_ne_left hne m (f e'))
      (fun h ↦ (h (Finset.mem_univ e)).elim)] at hin
    have hmul0 : Real.sqrt (2 / G.edgeLen e) * ∫ t in Ioo 0 (G.edgeLen e),
        f e t * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * (t - 0) / (G.edgeLen e - 0)) = 0 := by
      rw [← integral_const_mul]
      refine (integral_congr_ae ?_).trans hin
      have h1 := toL2_ofEdgeW1p0_same (G := G) Set.univ e (edgeSineW1p0 G e m)
      filter_upwards [value_edgeSineW1p0_ae_eq G e m] with t ht
      rw [dirichletSineMode_def, h1, ht, sineModeFun]
      simp only [sub_zero]
      ring
    rw [intervalIntegral.integral_of_le hlen.le, integral_Ioc_eq_integral_Ioo]
    exact (mul_eq_zero.mp hmul0).resolve_left (Real.sqrt_pos.mpr (div_pos two_pos hlen)).ne'
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
  exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- Canonical `(BEdge × ℕ)`-indexed orthonormal Dirichlet sine Hilbert basis of `G.GraphL2`. -/
noncomputable def dirichletSineHilbertBasisProd [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) :
    HilbertBasis (BEdge × ℕ) ℝ G.GraphL2 :=
  HilbertBasis.mkOfOrthogonalEqBot (G.orthonormal_toL2_dirichletSineMode)
    (G.orthogonal_span_toL2_dirichletSineMode_eq_bot)

@[simp, grind =]
lemma dirichletSineHilbertBasisProd_apply [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (p : BEdge × ℕ) :
    G.dirichletSineHilbertBasisProd p = FormDomain.toL2 (dirichletSineMode G p.1 p.2) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p

/-- Indexed Dirichlet eigenvalue `(((p.2 + 1 : ℕ) : ℝ) * π / G.edgeLen p.1) ^ 2` for
`p : BEdge × ℕ`. -/
@[expose] noncomputable def dirichletEigenvalueProd (G : MetricGraph V BEdge Empty)
    (p : BEdge × ℕ) : ℝ :=
  (((p.2 + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen p.1) ^ 2

lemma dirichletEigenvalueProd_def (G : MetricGraph V BEdge Empty) (p : BEdge × ℕ) :
    G.dirichletEigenvalueProd p = (((p.2 + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen p.1) ^ 2 := rfl

lemma dirichletEigenvalueProd_pos (G : MetricGraph V BEdge Empty) (p : BEdge × ℕ) :
    0 < G.dirichletEigenvalueProd p :=
  sq_pos_of_pos (div_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) Real.pi_pos)
    (G.edgeLen_pos p.1))

/-- Only finitely many pairs `(e, m) : BEdge × ℕ` have Dirichlet eigenvalue at most `R`. -/
theorem finite_setOf_dirichletEigenvalueProd_le [Finite BEdge]
    (G : MetricGraph V BEdge Empty) (R : ℝ) :
    {p : BEdge × ℕ | G.dirichletEigenvalueProd p ≤ R}.Finite := by
  cases nonempty_fintype BEdge
  let N : ℕ := Nat.floor (Real.sqrt (max R 0) * G.totalLen / Real.pi)
  refine ((Set.finite_univ (α := BEdge)).prod (Set.finite_Iic N)).subset fun p hp ↦ ⟨trivial, ?_⟩
  have hle_R : (((p.2 + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen p.1) ^ 2 ≤ max R 0 :=
    hp.trans (le_max_left R 0)
  have hle_sqrt : ((p.2 + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen p.1 ≤ Real.sqrt (max R 0) :=
    Real.le_sqrt_of_sq_le hle_R
  have hlen_le : G.edgeLen p.1 ≤ G.totalLen := by
    rw [totalLen_def]
    exact Finset.single_le_sum (fun e _ ↦ G.edgeLen_nonneg e) (Finset.mem_univ p.1)
  have hmul : ((p.2 + 1 : ℕ) : ℝ) * Real.pi ≤ Real.sqrt (max R 0) * G.edgeLen p.1 :=
    (div_le_iff₀ (G.edgeLen_pos p.1)).mp hle_sqrt
  have hdiv : ((p.2 + 1 : ℕ) : ℝ) ≤ Real.sqrt (max R 0) * G.totalLen / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    exact hmul.trans (mul_le_mul_of_nonneg_left hlen_le (Real.sqrt_nonneg _))
  exact Nat.le_floor ((le_add_of_nonneg_right zero_le_one).trans
    (by simpa only [Nat.cast_add, Nat.cast_one] using hdiv))

/-- Monotone `ℕ`-enumeration of the Dirichlet sine Hilbert basis on `G.GraphL2`. -/
theorem exists_dirichletSineHilbertBasis_nat [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) :
    ∃ (σ : ℕ ≃ BEdge × ℕ) (basis : HilbertBasis ℕ ℝ G.GraphL2),
      Monotone (G.dirichletEigenvalueProd ∘ σ) ∧
      Tendsto (G.dirichletEigenvalueProd ∘ σ) atTop atTop ∧
      (∀ n, FormDomain.toL2 (dirichletSineMode G (σ n).1 (σ n).2) = basis n) ∧
      ∀ (n : ℕ) (w : G.FormDomain Set.univ),
        G.schrodingerForm Set.univ 0 0 (dirichletSineMode G (σ n).1 (σ n).2) w =
          G.dirichletEigenvalueProd (σ n) *
            ⟪FormDomain.toL2 (dirichletSineMode G (σ n).1 (σ n).2), FormDomain.toL2 w⟫_ℝ := by
  have hfin := G.finite_setOf_dirichletEigenvalueProd_le
  have : Infinite (BEdge × ℕ) :=
    Infinite.of_injective (fun n : ℕ ↦ (Classical.arbitrary BEdge, n))
      fun _ _ h ↦ (Prod.ext_iff.mp h).2
  obtain ⟨σ, hmono⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    G.dirichletEigenvalueProd hfin
  let B₀ := G.dirichletSineHilbertBasisProd
  let basis : HilbertBasis ℕ ℝ G.GraphL2 :=
    HilbertBasis.mk (B₀.orthonormal.comp σ σ.injective)
      (by rw [σ.surjective.range_comp, B₀.dense_span])
  have hB (n : ℕ) : basis n = B₀ (σ n) := by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply]
  refine ⟨σ, basis, hmono, TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin σ.injective,
    fun n ↦ by rw [hB n, dirichletSineHilbertBasisProd_apply],
    fun n w ↦ G.schrodingerForm_dirichletSineMode (σ n).1 (σ n).2 w⟩

/-- **Exact Dirichlet counting formula**: for `0 ≤ q`,
`G.schrodingerCountingLe Set.univ 0 0 (q ^ 2) = ∑ e : BEdge, Nat.floor (q * G.edgeLen e / π)`. -/
theorem schrodingerCountingLe_univ_zero [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {q : ℝ} (hq : 0 ≤ q) :
    G.schrodingerCountingLe Set.univ 0 0 (q ^ 2) =
      ∑ e : BEdge, Nat.floor (q * G.edgeLen e / Real.pi) := by
  classical
  obtain ⟨σ, basis, hmono, -, hJ, heig⟩ := G.exists_dirichletSineHilbertBasis_nat
  rw [(G.schrodingerEigval_and_counting_of_hilbertBasis Set.univ 0 0 hmono hJ heig).2 (q ^ 2)]
  have himg : {j : ℕ | (G.dirichletEigenvalueProd ∘ σ) j ≤ q ^ 2} =
      σ.symm '' {p : BEdge × ℕ | G.dirichletEigenvalueProd p ≤ q ^ 2} := by
    ext j
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_image]
    exact ⟨fun hj ↦ ⟨σ j, hj, σ.symm_apply_apply j⟩,
      fun ⟨p, hp, hjp⟩ ↦ by rwa [← hjp, σ.apply_symm_apply]⟩
  rw [himg, Set.ncard_image_of_injective _ σ.symm.injective]
  let S : Finset (BEdge × ℕ) :=
    Finset.univ.biUnion fun e : BEdge ↦
      (Finset.range (Nat.floor (q * G.edgeLen e / Real.pi))).image (e, ·)
  have hset : {p : BEdge × ℕ | G.dirichletEigenvalueProd p ≤ q ^ 2} = (S : Set (BEdge × ℕ)) := by
    ext ⟨e, m⟩
    simp only [Set.mem_ofPred_eq, dirichletEigenvalueProd_def, Finset.mem_coe, S,
      Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_and]
    have hnonneg : 0 ≤ (((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (G.edgeLen_nonneg e)
    have hq_nonneg : 0 ≤ q * G.edgeLen e / Real.pi :=
      div_nonneg (mul_nonneg hq (G.edgeLen_nonneg e)) Real.pi_pos.le
    have hiff : (((m + 1 : ℕ) : ℝ) * Real.pi / G.edgeLen e) ^ 2 ≤ q ^ 2 ↔
        m < Nat.floor (q * G.edgeLen e / Real.pi) := by
      rw [sq_le_sq₀ hnonneg hq, div_le_iff₀ (G.edgeLen_pos e), ← le_div_iff₀ Real.pi_pos,
        ← Nat.le_floor_iff hq_nonneg, Nat.succ_le_iff]
    rw [hiff]
    exact ⟨fun hm ↦ ⟨e, m, hm, rfl⟩,
      fun ⟨_, _, hm', heq⟩ ↦ by cases heq; exact hm'⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Finset.card_range]
  · intro e₁ _ e₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨e', m⟩ h1 h2
    obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)

/-- For any negative threshold `lam < 0`, `G.schrodingerCountingLe Set.univ 0 0 lam = 0`. -/
theorem schrodingerCountingLe_univ_zero_eq_zero_of_neg [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {lam : ℝ} (hlam : lam < 0) :
    G.schrodingerCountingLe Set.univ 0 0 lam = 0 := by
  obtain ⟨σ, basis, hmono, -, hJ, heig⟩ := G.exists_dirichletSineHilbertBasis_nat
  rw [(G.schrodingerEigval_and_counting_of_hilbertBasis Set.univ 0 0 hmono hJ heig).2 lam]
  have hempty : {j : ℕ | (G.dirichletEigenvalueProd ∘ σ) j ≤ lam} = ∅ :=
    Set.eq_empty_of_forall_notMem fun j hj ↦
      (hlam.trans (G.dirichletEigenvalueProd_pos (σ j))).not_ge hj
  rw [hempty, Set.ncard_empty]

end DirichletSineSpectrum

/-! ### 4. Weyl's bracketing theorem, asymptotic law, and concrete witnesses -/

section WeylAsymptotics

variable {V BEdge : Type*} [Finite V] [Fintype BEdge] [Nonempty BEdge]

/-- **Mixed-Dirichlet Weyl bracketing bounds**: for any Dirichlet vertex set `D : Set V` and
`0 ≤ q`, `q * G.totalLen / π - |E| ≤ N_D(q²) ≤ q * G.totalLen / π + |V|`. -/
theorem weyl_counting_bounds_of_dirichlet (G : MetricGraph V BEdge Empty) (D : Set V)
    {q : ℝ} (hq : 0 ≤ q) :
    q * G.totalLen / Real.pi - (Fintype.card BEdge : ℝ) ≤
      (G.schrodingerCountingLe D 0 0 (q ^ 2) : ℝ) ∧
    (G.schrodingerCountingLe D 0 0 (q ^ 2) : ℝ) ≤
      q * G.totalLen / Real.pi + (Nat.card V : ℝ) := by
  have hlow_nat : G.schrodingerCountingLe Set.univ 0 0 (q ^ 2) ≤
      G.schrodingerCountingLe D 0 0 (q ^ 2) :=
    G.schrodingerCountingLe_anti_of_subset (Set.subset_univ D) 0 (q ^ 2)
  have hhigh_nat : G.schrodingerCountingLe D 0 0 (q ^ 2) ≤
      G.schrodingerCountingLe ∅ 0 0 (q ^ 2) :=
    G.schrodingerCountingLe_anti_of_subset (Set.empty_subset D) 0 (q ^ 2)
  have hinterl := G.schrodingerCountingLe_empty_le_univ_add_card 0 (q ^ 2)
  have huniv := G.schrodingerCountingLe_univ_zero hq
  have hsum_len : ∑ e : BEdge, q * G.edgeLen e / Real.pi = q * G.totalLen / Real.pi := by
    rw [totalLen_def, Finset.mul_sum, ← Finset.sum_div]
  refine ⟨?_, ?_⟩
  · have hstep : q * G.totalLen / Real.pi - (Fintype.card BEdge : ℝ) ≤
        (G.schrodingerCountingLe Set.univ 0 0 (q ^ 2) : ℝ) := by
      have hcard : (Fintype.card BEdge : ℝ) = ∑ _e : BEdge, (1 : ℝ) := by simp
      rw [huniv, Nat.cast_sum, ← hsum_len, hcard, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      linarith [Nat.lt_floor_add_one (q * G.edgeLen e / Real.pi)]
    exact hstep.trans (by exact_mod_cast hlow_nat)
  · have hle : (G.schrodingerCountingLe D 0 0 (q ^ 2) : ℝ) ≤
        (G.schrodingerCountingLe Set.univ 0 0 (q ^ 2) : ℝ) + (Nat.card V : ℝ) := by
      exact_mod_cast hhigh_nat.trans hinterl
    refine hle.trans (add_le_add ?_ le_rfl)
    rw [huniv, Nat.cast_sum, ← hsum_len]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    exact Nat.floor_le (div_nonneg (mul_nonneg hq (G.edgeLen_nonneg e)) Real.pi_pos.le)

/-- **Weyl's bracketing theorem for the Kirchhoff Laplacian**: for any `0 ≤ q`,
`q * G.totalLen / π - |E| ≤ N_∅(q²) ≤ q * G.totalLen / π + |V|`. -/
theorem weyl_counting_bounds (G : MetricGraph V BEdge Empty) {q : ℝ} (hq : 0 ≤ q) :
    q * G.totalLen / Real.pi - (Fintype.card BEdge : ℝ) ≤
      (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ∧
    (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ≤
      q * G.totalLen / Real.pi + (Nat.card V : ℝ) :=
  G.weyl_counting_bounds_of_dirichlet ∅ hq

/-- **Weyl's asymptotic counting law** for any Dirichlet vertex set `D : Set V`:
`N_D(q²) / q → G.totalLen / π` as `q → ∞`. -/
theorem tendsto_schrodingerCountingLe_div_of_dirichlet (G : MetricGraph V BEdge Empty) (D : Set V) :
    Tendsto (fun q : ℝ ↦ (G.schrodingerCountingLe D 0 0 (q ^ 2) : ℝ) / q)
      atTop (𝓝 (G.totalLen / Real.pi)) := by
  have hdiv1 : Tendsto (fun q : ℝ ↦ (Fintype.card BEdge : ℝ) / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hdiv2 : Tendsto (fun q : ℝ ↦ (Nat.card V : ℝ) / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlow : Tendsto (fun q : ℝ ↦ G.totalLen / Real.pi - (Fintype.card BEdge : ℝ) / q)
      atTop (𝓝 (G.totalLen / Real.pi)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := G.totalLen / Real.pi)).sub hdiv1
  have hhigh : Tendsto (fun q : ℝ ↦ G.totalLen / Real.pi + (Nat.card V : ℝ) / q)
      atTop (𝓝 (G.totalLen / Real.pi)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := G.totalLen / Real.pi)).add hdiv2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hb := (G.weyl_counting_bounds_of_dirichlet D hq.le).1
    have hdiv := div_le_div_of_nonneg_right hb hq.le
    calc
      G.totalLen / Real.pi - (Fintype.card BEdge : ℝ) / q
        = (q * G.totalLen / Real.pi - (Fintype.card BEdge : ℝ)) / q := by field_simp [hq.ne']
      _ ≤ (G.schrodingerCountingLe D 0 0 (q ^ 2) : ℝ) / q := hdiv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hb := (G.weyl_counting_bounds_of_dirichlet D hq.le).2
    have hdiv := div_le_div_of_nonneg_right hb hq.le
    calc
      (G.schrodingerCountingLe D 0 0 (q ^ 2) : ℝ) / q
        ≤ (q * G.totalLen / Real.pi + (Nat.card V : ℝ)) / q := hdiv
      _ = G.totalLen / Real.pi + (Nat.card V : ℝ) / q := by field_simp [hq.ne']

/-- **Weyl's asymptotic counting law for the Kirchhoff Laplacian**:
`N_∅(q²) / q → G.totalLen / π` as `q → ∞`. -/
theorem tendsto_schrodingerCountingLe_div (G : MetricGraph V BEdge Empty) :
    Tendsto (fun q : ℝ ↦ (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) / q)
      atTop (𝓝 (G.totalLen / Real.pi)) :=
  G.tendsto_schrodingerCountingLe_div_of_dirichlet ∅

/-- **Weyl's asymptotic counting law in the spectral parameter `λ`**:
`N_D(λ) / √λ → G.totalLen / π` as `λ → ∞`. -/
theorem tendsto_schrodingerCountingLe_div_sqrt (G : MetricGraph V BEdge Empty) (D : Set V) :
    Tendsto (fun lam : ℝ ↦ (G.schrodingerCountingLe D 0 0 lam : ℝ) / Real.sqrt lam)
      atTop (𝓝 (G.totalLen / Real.pi)) := by
  have hcomp : Tendsto (fun lam : ℝ ↦
      (G.schrodingerCountingLe D 0 0 ((Real.sqrt lam) ^ 2) : ℝ) / Real.sqrt lam)
      atTop (𝓝 (G.totalLen / Real.pi)) :=
    (G.tendsto_schrodingerCountingLe_div_of_dirichlet D).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨(max b 0) ^ 2, fun x hx ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
  rw [Real.sq_sqrt hlam]

end WeylAsymptotics

section Witnesses

/-- Exact Dirichlet counting function on `segmentGraph L hL` (`L > 0`):
for `0 ≤ q`, `schrodingerCountingLe Set.univ 0 0 (q ^ 2) = Nat.floor (q * L / π)`. -/
theorem segmentGraph_schrodingerCountingLe_univ_zero (L : ℝ) (hL : 0 < L) {q : ℝ} (hq : 0 ≤ q) :
    (segmentGraph L hL).schrodingerCountingLe Set.univ 0 0 (q ^ 2) =
      Nat.floor (q * L / Real.pi) := by
  rw [(segmentGraph L hL).schrodingerCountingLe_univ_zero hq]
  simp [segmentGraph_edgeLen]

/-- Exact Dirichlet eigenvalues on `segmentGraph L hL` (`L > 0`):
`schrodingerEigval Set.univ 0 0 k = (((k + 1 : ℕ) : ℝ) * π / L) ^ 2` for every `k : ℕ`. -/
theorem segmentGraph_schrodingerEigval_univ_zero (L : ℝ) (hL : 0 < L) (k : ℕ) :
    (segmentGraph L hL).schrodingerEigval Set.univ 0 0 k =
      (((k + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 := by
  let G := segmentGraph L hL
  let σ : ℕ ≃ PUnit × ℕ :=
    { toFun := fun n ↦ ((), n)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨(), _⟩ ↦ rfl }
  let B₀ := G.dirichletSineHilbertBasisProd
  let basis : HilbertBasis ℕ ℝ G.GraphL2 :=
    HilbertBasis.mk (B₀.orthonormal.comp σ σ.injective)
      (by rw [σ.surjective.range_comp, B₀.dense_span])
  have hB (n : ℕ) : basis n = B₀ ((), n) := by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply, σ]
    rfl
  let μ : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2
  have hmono : Monotone μ := fun i j hij ↦ by
    dsimp only [μ]
    gcongr
  exact (G.schrodingerEigval_and_counting_of_hilbertBasis Set.univ 0 0 hmono
    (fun n ↦ by rw [hB n, dirichletSineHilbertBasisProd_apply])
    (fun n w ↦ by simpa [μ, G] using G.schrodingerForm_dirichletSineMode () n w)).1 k

/-- Concrete Weyl witness on `segmentGraph L hL` (`L > 0`):
1. Exact Dirichlet ground eigenvalue `(π / L)^2`.
2. Strict counting separation at `lam = 0`: `N_{V}(0) = 0 < N_∅(0)`.
3. Exact Dirichlet unit count at `(π / L)^2`: `N_{V}((π / L)^2) = 1`.
4. Explicit bracketing `q * L / π - 1 ≤ N_∅(q²) ≤ q * L / π + 2` for `0 ≤ q`.
5. Asymptotic Weyl limit `N_∅(q²) / q → L / π`. -/
theorem exists_segmentGraph_weyl_witness (L : ℝ) (hL : 0 < L) :
    let G := segmentGraph L hL
    G.schrodingerEigval Set.univ 0 0 0 = (Real.pi / L) ^ 2 ∧
      G.schrodingerCountingLe Set.univ 0 0 0 = 0 ∧
      0 < G.schrodingerCountingLe ∅ 0 0 0 ∧
      G.schrodingerCountingLe Set.univ 0 0 ((Real.pi / L) ^ 2) = 1 ∧
      (∀ q : ℝ, 0 ≤ q →
        q * L / Real.pi - 1 ≤ (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ∧
        (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ≤ q * L / Real.pi + 2) ∧
      Tendsto (fun q : ℝ ↦ (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) / q)
        atTop (𝓝 (L / Real.pi)) := by
  let G := segmentGraph L hL
  have hlam0 : G.schrodingerEigval Set.univ 0 0 0 = (Real.pi / L) ^ 2 := by
    rw [segmentGraph_schrodingerEigval_univ_zero L hL 0]; simp
  have hcnt0_univ : G.schrodingerCountingLe Set.univ 0 0 0 = 0 := by
    have h := segmentGraph_schrodingerCountingLe_univ_zero L hL (q := 0) le_rfl; simpa using h
  have hcnt0_empty : 0 < G.schrodingerCountingLe ∅ 0 0 0 := by
    rw [← G.schrodingerEigval_le_iff_lt_schrodingerCountingLe ∅ 0 0 0 0,
      segmentGraph_schrodingerEigval_zero_eq_zero L hL]
  have hcnt1_univ : G.schrodingerCountingLe Set.univ 0 0 ((Real.pi / L) ^ 2) = 1 := by
    have h := segmentGraph_schrodingerCountingLe_univ_zero L hL (div_pos Real.pi_pos hL).le
    rw [h, show (Real.pi / L) * L / Real.pi = 1 by field_simp [hL.ne', Real.pi_ne_zero]]; norm_num
  have htot : G.totalLen = L := by rw [totalLen_def]; simp [G]
  have hbnd : ∀ q : ℝ, 0 ≤ q →
      q * L / Real.pi - 1 ≤ (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ∧
      (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ≤ q * L / Real.pi + 2 := fun q hq ↦ by
    have hb := G.weyl_counting_bounds hq
    simpa [htot, G, Nat.card_eq_fintype_card, Fintype.card_bool] using hb
  have hlim : Tendsto (fun q : ℝ ↦ (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) / q)
      atTop (𝓝 (L / Real.pi)) := by simpa [htot] using G.tendsto_schrodingerCountingLe_div
  exact ⟨hlam0, hcnt0_univ, hcnt0_empty, hcnt1_univ, hbnd, hlim⟩

/-- Multi-edge self-loop Weyl witness on the 2-loop bouquet `bouquetGraph 2 ![1, 2]` (total length
`3`, two edges, one vertex): exact Dirichlet counting sum, bracketing
`3q/π - 2 ≤ N_∅(q²) ≤ 3q/π + 1`, and asymptotic Weyl limit `3 / π`. -/
theorem exists_bouquetGraph_two_weyl_witness :
    let ℓ : Fin 2 → ℝ := ![1, 2]
    let hℓ : ∀ i, 0 < ℓ i := fun i ↦ by fin_cases i <;> simp [ℓ]
    let G := bouquetGraph 2 ℓ hℓ
    G.totalLen = 3 ∧
      (∀ q : ℝ, 0 ≤ q →
        G.schrodingerCountingLe Set.univ 0 0 (q ^ 2) =
          Nat.floor (q / Real.pi) + Nat.floor (2 * q / Real.pi)) ∧
      G.schrodingerCountingLe Set.univ 0 0 (Real.pi ^ 2) = 3 ∧
      (∀ q : ℝ, 0 ≤ q →
        3 * q / Real.pi - 2 ≤ (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ∧
        (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ≤ 3 * q / Real.pi + 1) ∧
      Tendsto (fun q : ℝ ↦ (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) / q)
        atTop (𝓝 (3 / Real.pi)) := by
  let ℓ : Fin 2 → ℝ := ![1, 2]
  have hℓ : ∀ i, 0 < ℓ i := fun i ↦ by fin_cases i <;> simp [ℓ]
  let G := bouquetGraph 2 ℓ hℓ
  have htot : G.totalLen = 3 := by rw [totalLen_def, Fin.sum_univ_two]; simp [G, ℓ]; norm_num
  have hdir (q : ℝ) (hq : 0 ≤ q) :
      G.schrodingerCountingLe Set.univ 0 0 (q ^ 2) =
        Nat.floor (q / Real.pi) + Nat.floor (2 * q / Real.pi) := by
    rw [G.schrodingerCountingLe_univ_zero hq, Fin.sum_univ_two]; simp [G, ℓ, mul_comm q 2]
  have hpi : G.schrodingerCountingLe Set.univ 0 0 (Real.pi ^ 2) = 3 := by
    rw [hdir Real.pi Real.pi_pos.le, div_self Real.pi_ne_zero,
      mul_div_cancel_right₀ 2 Real.pi_ne_zero]; norm_num
  have hbnd (q : ℝ) (hq : 0 ≤ q) :
      3 * q / Real.pi - 2 ≤ (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ∧
      (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) ≤ 3 * q / Real.pi + 1 := by
    have hb := G.weyl_counting_bounds hq; rw [htot] at hb
    simpa [G, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_punit, mul_comm q 3]
      using hb
  have hlim : Tendsto (fun q : ℝ ↦ (G.schrodingerCountingLe ∅ 0 0 (q ^ 2) : ℝ) / q)
      atTop (𝓝 (3 / Real.pi)) := by simpa [htot] using G.tendsto_schrodingerCountingLe_div
  exact ⟨htot, hdir, hpi, hbnd, hlim⟩

end Witnesses

end MetricGraph
