module

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Euclidean.AffineIsometryGroup
public import PaperLib.Topology.MetricSpace.EuclideanDistortion.OrbitDistortion
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Orbit Space Reduction for Affine Isometry Groups with a Subspace of Translations

This module establishes the isometric reduction of Euclidean orbit spaces $V / \Gamma$ by subgroups
$\Gamma \le \mathrm{E}(V)$ whose translation subgroup $T = \Gamma \cap V$ is a linear subspace
of a finite-dimensional real inner product space $V$ and whose point group and affine graph are
closed in the natural topology (`Theorem \ref{thm.euclidean-subgroup}`):

1. **Point-group stability** (`EuclideanGeometry.translationSubspace_pointGroup_invariant`,
   `EuclideanGeometry.translationSubspace_orthogonal_pointGroup_invariant`): both $T$ and $T^\perp$
   are stable under the point group $G = \pi(\Gamma) \le \mathrm{O}(V)$.
2. **Closedness predicate for affine isometry subgroups**
   (`EuclideanGeometry.IsClosedAffineSubgroup`, `_def`, `_iff`): closedness of the image of $\Gamma$
   under $\gamma \mapsto (\pi(\gamma), \gamma(0)) \in \mathrm{O}(V) \times V$.
3. **Isometric orbit-space equivalence and distortion equality**
   (`EuclideanGeometry.translationSubspaceOrthogonalOrbitQuotientIsometryEquiv`,
   `EuclideanGeometry.hilbertDistortion_translationSubspace_orthogonal_eq`): when $G = \pi(\Gamma)$
   is closed in $\mathrm{O}(V)$ and $\Gamma$ is closed in $\mathrm{E}(V)$, the inclusion
   $T^\perp \hookrightarrow V$ induces an isometry $T^\perp / G \simeq_i V / \Gamma$ and hence
   $c_2(T^\perp / G) = c_2(V / \Gamma)$.
4. **Counterexample and concrete witnesses**
   (`EuclideanGeometry.not_isClosedAffineSubgroup_rational_translation`,
   `EuclideanGeometry.translationSubspace_quotient_vertical_line_witness`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Convex ENNReal InnerProductSpace MulAction NNReal

namespace EuclideanGeometry

section ClosedSubgroup

/-- A subgroup `Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)` is **closed in the affine topology** if its image under
`γ ↦ (pointGroupHom V γ, γ 0)` is closed in `(V ≃ₗᵢ[ℝ] V) × V`. -/
@[expose]
def IsClosedAffineSubgroup {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : Prop :=
  IsClosed ((fun γ : V ≃ᵃⁱ[ℝ] V ↦ (pointGroupHom V γ, γ 0)) '' (Γ : Set (V ≃ᵃⁱ[ℝ] V)))

/-- Definitional unfolding of `EuclideanGeometry.IsClosedAffineSubgroup`. -/
theorem isClosedAffineSubgroup_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) :
    IsClosedAffineSubgroup Γ =
      IsClosed ((fun γ : V ≃ᵃⁱ[ℝ] V ↦ (pointGroupHom V γ, γ 0)) '' (Γ : Set (V ≃ᵃⁱ[ℝ] V))) :=
  rfl

/-- Characterization of `EuclideanGeometry.IsClosedAffineSubgroup`. -/
@[simp]
theorem isClosedAffineSubgroup_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) :
    IsClosedAffineSubgroup Γ ↔
      IsClosed ((fun γ : V ≃ᵃⁱ[ℝ] V ↦ (pointGroupHom V γ, γ 0)) '' (Γ : Set (V ≃ᵃⁱ[ℝ] V))) :=
  Iff.rfl

end ClosedSubgroup

section TranslationSubspaceReduction

private def restrictPointGroupSubmodule
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (W : Submodule ℝ V)
    (hW : ∀ A ∈ pointGroup Γ, ∀ v ∈ W, A v ∈ W)
    (g : pointGroup Γ) : W ≃ₗᵢ[ℝ] W where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨g.1 x.1, hW g.1 g.2 x.1 x.2⟩
      invFun := fun x ↦ ⟨g.1.symm x.1, by
        have hinv : g.1⁻¹ ∈ pointGroup Γ := (pointGroup Γ).inv_mem g.2
        exact hW g.1⁻¹ hinv x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext (g.1.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (g.1.apply_symm_apply x.1)
      map_add' := fun x y ↦ Subtype.ext (g.1.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (g.1.map_smul c x.1) }
  norm_map' := fun x ↦ g.1.norm_map x.1

private noncomputable def affineCocycle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (hT : IsSubspaceTranslation Γ)
    (g : pointGroup Γ) : (translationSubspace Γ hT)ᗮ :=
  (translationSubspace Γ hT)ᗮ.orthogonalProjectionOnto
    ((Classical.choose (mem_pointGroup_iff.mp g.2)) 0)

private lemma affineCocycle_eq_of_mem
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (hT : IsSubspaceTranslation Γ)
    {g : pointGroup Γ} {γ : V ≃ᵃⁱ[ℝ] V} (hγΓ : γ ∈ Γ) (hγg : pointGroupHom V γ = g.1) :
    affineCocycle Γ hT g = (translationSubspace Γ hT)ᗮ.orthogonalProjectionOnto (γ 0) := by
  classical
  set γ₀ := Classical.choose (mem_pointGroup_iff.mp g.2)
  have hγ₀Γ : γ₀ ∈ Γ := (Classical.choose_spec (mem_pointGroup_iff.mp g.2)).1
  have hγ₀g : pointGroupHom V γ₀ = g.1 := (Classical.choose_spec (mem_pointGroup_iff.mp g.2)).2
  have hker : γ * γ₀⁻¹ ∈ (pointGroupHom V).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hγg, hγ₀g, mul_inv_cancel]
  obtain ⟨t, ht⟩ := (mem_ker_pointGroupHom_iff (V := V)).mp hker
  have htT : t ∈ translationSubspace Γ hT := by
    rw [mem_translationSubspace_iff, mem_translationAddSubgroup_iff, ← ht]
    exact Γ.mul_mem hγΓ (Γ.inv_mem hγ₀Γ)
  have hγ_eq : γ = AffineIsometryEquiv.constVAdd ℝ V t * γ₀ := by
    rw [← ht, inv_mul_cancel_right]
  have hzero : γ 0 = t + γ₀ 0 := by
    rw [hγ_eq, AffineIsometryEquiv.coe_mul, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd]
    exact vadd_eq_add t (γ₀ 0)
  rw [affineCocycle, hzero, map_add,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero htT, zero_add]

private lemma eq_sum_orthogonalProjectionOnto
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (v : V) :
    v = (W.orthogonalProjectionOnto v : V) + (Wᗮ.orthogonalProjectionOnto v : V) := by
  have h0 := Submodule.orthogonalDecomposition_symm_apply W (W.orthogonalDecomposition v)
  rw [W.orthogonalDecomposition.symm_apply_apply, Submodule.orthogonalDecomposition_apply] at h0
  exact h0

private lemma affineCocycle_mul
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (hT : IsSubspaceTranslation Γ)
    (g₁ g₂ : pointGroup Γ) :
    affineCocycle Γ hT (g₁ * g₂) =
      restrictPointGroupSubmodule (translationSubspace Γ hT)ᗮ
        (fun _ hA _ hv ↦ translationSubspace_orthogonal_pointGroup_invariant hT hA hv)
        g₁ (affineCocycle Γ hT g₂) + affineCocycle Γ hT g₁ := by
  classical
  obtain ⟨γ₁, hγ₁Γ, hγ₁g⟩ := g₁.2
  obtain ⟨γ₂, hγ₂Γ, hγ₂g⟩ := g₂.2
  have hmul_g : pointGroupHom V (γ₁ * γ₂) = (g₁ * g₂).1 := by
    rw [map_mul, hγ₁g, hγ₂g]
    rfl
  rw [affineCocycle_eq_of_mem Γ hT (Γ.mul_mem hγ₁Γ hγ₂Γ) hmul_g,
    affineCocycle_eq_of_mem Γ hT hγ₁Γ hγ₁g,
    affineCocycle_eq_of_mem Γ hT hγ₂Γ hγ₂g]
  set T := translationSubspace Γ hT
  have h0 : (γ₁ * γ₂) 0 = g₁.1 (γ₂ 0) + γ₁ 0 := by
    rw [AffineIsometryEquiv.coe_mul, Function.comp_apply,
      apply_eq_pointGroupHom_add_zero γ₁ (γ₂ 0), hγ₁g]
  have hT_mem : g₁.1 (T.orthogonalProjectionOnto (γ₂ 0)) ∈ T :=
    translationSubspace_pointGroup_invariant hT g₁.2 (T.orthogonalProjectionOnto (γ₂ 0)).2
  have hT_orth : g₁.1 (Tᗮ.orthogonalProjectionOnto (γ₂ 0)) ∈ Tᗮ :=
    translationSubspace_orthogonal_pointGroup_invariant hT g₁.2
      (Tᗮ.orthogonalProjectionOnto (γ₂ 0)).2
  have hproj_split :
      Tᗮ.orthogonalProjectionOnto (g₁.1 (γ₂ 0)) =
        restrictPointGroupSubmodule Tᗮ
          (fun _ hA _ hv ↦ translationSubspace_orthogonal_pointGroup_invariant hT hA hv)
          g₁ (Tᗮ.orthogonalProjectionOnto (γ₂ 0)) := by
    conv_lhs => rw [eq_sum_orthogonalProjectionOnto T (γ₂ 0)]
    rw [g₁.1.map_add, map_add,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hT_mem, zero_add]
    exact Subtype.ext (by
      have hself := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨g₁.1 (Tᗮ.orthogonalProjectionOnto (γ₂ 0)), hT_orth⟩ : Tᗮ)
      exact congrArg Subtype.val hself)
  rw [h0, map_add, hproj_split]

private lemma continuous_affineCocycle_of_isClosed
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (hT : IsSubspaceTranslation Γ)
    (hG : IsClosed (pointGroup Γ : Set (V ≃ₗᵢ[ℝ] V)))
    (hΓ : IsClosedAffineSubgroup Γ) :
    Continuous (affineCocycle Γ hT) := by
  have : CompactSpace (pointGroup Γ) := Convex.IsClosedOrthogonalSubgroup.compactSpace hG
  have : T2Space (pointGroup Γ) := inferInstance
  have : BaireSpace (pointGroup Γ) := BaireSpace.of_t2Space_locallyCompactSpace
  let T := translationSubspace Γ hT
  let G := pointGroup Γ
  let P : G × Tᗮ → (V ≃ₗᵢ[ℝ] V) × V := fun p ↦ (p.1.1, (p.2 : V))
  have hP_cont : Continuous P :=
    Continuous.prodMap continuous_subtype_val continuous_subtype_val
  let S : Set (G × Tᗮ) :=
    P ⁻¹' ((fun γ : V ≃ᵃⁱ[ℝ] V ↦ (pointGroupHom V γ, γ 0)) '' (Γ : Set (V ≃ᵃⁱ[ℝ] V)))
  have hS_closed : IsClosed S := hΓ.preimage hP_cont
  have hS_eq : ∀ p : G × Tᗮ, p ∈ S ↔ p.2 = affineCocycle Γ hT p.1 := by
    intro ⟨g, y⟩
    constructor
    · rintro ⟨γ, hγΓ, hγ_eq⟩
      have hγg : pointGroupHom V γ = g.1 := congrArg Prod.fst hγ_eq
      have hγ0 : γ 0 = (y : V) := congrArg Prod.snd hγ_eq
      rw [affineCocycle_eq_of_mem Γ hT hγΓ hγg, hγ0]
      exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y).symm
    · intro hy
      obtain ⟨γ₀, hγ₀Γ, hγ₀g⟩ := g.2
      have hy_eq := hy.trans (affineCocycle_eq_of_mem Γ hT hγ₀Γ hγ₀g)
      set t : V := γ₀ 0 - (y : V)
      have htT : t ∈ T := by
        have hdecomp := eq_sum_orthogonalProjectionOnto T (γ₀ 0)
        have hy_val : (y : V) = (Tᗮ.orthogonalProjectionOnto (γ₀ 0) : V) :=
          congrArg Subtype.val hy_eq
        have ht_eq : t = (T.orthogonalProjectionOnto (γ₀ 0) : V) := by
          dsimp [t]
          rw [hy_val]
          exact sub_eq_of_eq_add hdecomp
        rw [ht_eq]
        exact (T.orthogonalProjectionOnto (γ₀ 0)).2
      have htΓ : AffineIsometryEquiv.constVAdd ℝ V (-t) ∈ Γ := by
        have ht_neg : -t ∈ T := T.neg_mem htT
        rw [mem_translationSubspace_iff, mem_translationAddSubgroup_iff] at ht_neg
        exact ht_neg
      refine ⟨AffineIsometryEquiv.constVAdd ℝ V (-t) * γ₀, Γ.mul_mem htΓ hγ₀Γ, Prod.ext ?_ ?_⟩
      · change pointGroupHom V (AffineIsometryEquiv.constVAdd ℝ V (-t) * γ₀) = g.1
        rw [map_mul, pointGroupHom_constVAdd, one_mul, hγ₀g]
      · change (AffineIsometryEquiv.constVAdd ℝ V (-t) * γ₀) 0 = (y : V)
        rw [AffineIsometryEquiv.coe_mul, Function.comp_apply,
          AffineIsometryEquiv.coe_constVAdd]
        change -t +ᵥ (γ₀ 0) = (y : V)
        rw [vadd_eq_add]
        dsimp [t]
        abel
  let K : ℕ → Set G := fun n ↦ Prod.fst '' (S ∩ (Set.univ ×ˢ Metric.closedBall (0 : Tᗮ) n))
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun n ↦ by
    have hcomp : IsCompact (S ∩ (Set.univ ×ˢ Metric.closedBall (0 : Tᗮ) n)) :=
      (isCompact_univ.prod (isCompact_closedBall (0 : Tᗮ) n)).of_isClosed_subset
        (hS_closed.inter (isClosed_univ.prod isClosed_closedBall))
        Set.inter_subset_right
    exact (hcomp.image continuous_fst).isClosed
  have hK_cover : (⋃ n : ℕ, K n) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖affineCocycle Γ hT g‖
    refine ⟨n, (g, affineCocycle Γ hT g), ⟨(hS_eq (g, affineCocycle Γ hT g)).mpr rfl,
      ⟨Set.mem_univ g, mem_closedBall_zero_iff.mpr hn⟩⟩, rfl⟩
  have hne_int : ∃ n : ℕ, (interior (K n)).Nonempty := by
    have hdense := dense_iUnion_interior_of_closed hK_closed hK_cover
    obtain ⟨g, hg⟩ := hdense.nonempty
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hg
    exact ⟨n, g, hn⟩
  obtain ⟨N, g₀, hg₀_int⟩ := hne_int
  have hopen_cov : (⋃ h : G, (fun x : G ↦ h * x) '' interior (K N)) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    refine ⟨g * g₀⁻¹, g₀, hg₀_int, ?_⟩
    group
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun h : G ↦ (fun x : G ↦ h * x) '' interior (K N))
    (fun h ↦ (Homeomorph.mulLeft h).isOpenMap _ isOpen_interior)
    (hopen_cov ▸ Subset.rfl)
  have hF_ne : F.Nonempty := by
    obtain ⟨h, hhF, _⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (1 : G)))
    exact ⟨h, hhF⟩
  let M : ℝ := (N : ℝ) + F.sup' hF_ne (fun h : G ↦ ‖affineCocycle Γ hT h‖)
  have hbound : ∀ g : G, ‖affineCocycle Γ hT g‖ ≤ M := by
    intro g
    have hg_cov : g ∈ ⋃ h ∈ F, (fun x : G ↦ h * x) '' interior (K N) := hF (Set.mem_univ g)
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hg_cov
    obtain ⟨h, hhF, x, hx_int, rfl⟩ := hg_cov
    obtain ⟨⟨x', y⟩, ⟨hx'S, _, hy_ball⟩, hxx'⟩ := interior_subset hx_int
    change x' = x at hxx'
    subst hxx'
    have hy_eq : y = affineCocycle Γ hT x' := (hS_eq (x', y)).mp hx'S
    have hx'_norm : ‖affineCocycle Γ hT x'‖ ≤ N := by
      rw [← hy_eq]
      exact mem_closedBall_zero_iff.mp hy_ball
    rw [affineCocycle_mul Γ hT h x']
    calc
      ‖restrictPointGroupSubmodule Tᗮ
          (fun _ hA _ hv ↦ translationSubspace_orthogonal_pointGroup_invariant hT hA hv)
          h (affineCocycle Γ hT x') + affineCocycle Γ hT h‖
        ≤ ‖restrictPointGroupSubmodule Tᗮ
            (fun _ hA _ hv ↦ translationSubspace_orthogonal_pointGroup_invariant hT hA hv)
            h (affineCocycle Γ hT x')‖ + ‖affineCocycle Γ hT h‖ := norm_add_le _ _
      _ = ‖affineCocycle Γ hT x'‖ + ‖affineCocycle Γ hT h‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ (N : ℝ) + F.sup' hF_ne (fun k : G ↦ ‖affineCocycle Γ hT k‖) :=
          add_le_add hx'_norm (Finset.le_sup' (fun k : G ↦ ‖affineCocycle Γ hT k‖) hhF)
  have hS_sub : S ⊆ Set.univ ×ˢ Metric.closedBall (0 : Tᗮ) M := by
    rintro ⟨g, y⟩ hgy
    refine ⟨Set.mem_univ g, mem_closedBall_zero_iff.mpr ?_⟩
    rw [(hS_eq (g, y)).mp hgy]
    exact hbound g
  have hS_comp : IsCompact S :=
    (isCompact_univ.prod (isCompact_closedBall (0 : Tᗮ) M)).of_isClosed_subset hS_closed hS_sub
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  let eSG : S ≃ G :=
    { toFun := fun p ↦ p.1.1
      invFun := fun g ↦ ⟨(g, affineCocycle Γ hT g), (hS_eq (g, affineCocycle Γ hT g)).mpr rfl⟩
      left_inv := fun ⟨⟨g, y⟩, hgy⟩ ↦ Subtype.ext (Prod.ext rfl ((hS_eq (g, y)).mp hgy).symm)
      right_inv := fun _ ↦ rfl }
  have heSG_cont : Continuous eSG := continuous_fst.comp continuous_subtype_val
  have heSG_symm : Continuous eSG.symm := heSG_cont.continuous_symm_of_equiv_compact_to_t2
  exact (continuous_snd.comp continuous_subtype_val).comp heSG_symm

private lemma exists_fixed_point_affineCocycle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (hT : IsSubspaceTranslation Γ)
    (hG : IsClosed (pointGroup Γ : Set (V ≃ₗᵢ[ℝ] V)))
    (hΓ : IsClosedAffineSubgroup Γ) :
    ∃ p₀ : (translationSubspace Γ hT)ᗮ, ∀ g : pointGroup Γ,
      restrictPointGroupSubmodule (translationSubspace Γ hT)ᗮ
        (fun _ hA _ hv ↦ translationSubspace_orthogonal_pointGroup_invariant hT hA hv)
        g p₀ + affineCocycle Γ hT g = p₀ := by
  have hG_closed : Convex.IsClosedOrthogonalSubgroup (pointGroup Γ) := hG
  have : CompactSpace (pointGroup Γ) := hG_closed.compactSpace
  let T := translationSubspace Γ hT
  let G := pointGroup Γ
  let μ : Measure G := hG_closed.haarMeasure
  have : IsProbabilityMeasure μ :=
    Convex.IsClosedOrthogonalSubgroup.isProbabilityMeasure_haarMeasure hG_closed
  have : Measure.IsMulLeftInvariant μ :=
    Convex.IsClosedOrthogonalSubgroup.isMulLeftInvariant_haarMeasure hG_closed
  have hb_cont : Continuous (affineCocycle Γ hT) :=
    continuous_affineCocycle_of_isClosed Γ hT hG hΓ
  have hb_int : Integrable (affineCocycle Γ hT) μ := hb_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ h : G, affineCocycle Γ hT h ∂μ, fun g ↦ ?_⟩
  let L : Tᗮ →L[ℝ] Tᗮ :=
    (restrictPointGroupSubmodule Tᗮ
      (fun _ hA _ hv ↦ translationSubspace_orthogonal_pointGroup_invariant hT hA hv)
      g).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomm : L (∫ h : G, affineCocycle Γ hT h ∂μ) =
      ∫ h : G, L (affineCocycle Γ hT h) ∂μ :=
    (L.integral_comp_comm hb_int).symm
  have hadd :
      (∫ h : G, L (affineCocycle Γ hT h) ∂μ) + affineCocycle Γ hT g =
        ∫ h : G, (L (affineCocycle Γ hT h) + affineCocycle Γ hT g) ∂μ := by
    have hconst : (∫ _ : G, affineCocycle Γ hT g ∂μ) = affineCocycle Γ hT g := by
      rw [MeasureTheory.integral_const, measureReal_def, MeasureTheory.measure_univ,
        ENNReal.toReal_one, one_smul]
    have hadd' :
        ∫ h : G, (L (affineCocycle Γ hT h) + affineCocycle Γ hT g) ∂μ =
          (∫ h : G, L (affineCocycle Γ hT h) ∂μ) + ∫ _ : G, affineCocycle Γ hT g ∂μ :=
      integral_add (L.integrable_comp hb_int) (integrable_const (affineCocycle Γ hT g))
    rw [hadd', hconst]
  have hmul_eq :
      (∫ h : G, (L (affineCocycle Γ hT h) + affineCocycle Γ hT g) ∂μ) =
        ∫ h : G, affineCocycle Γ hT (g * h) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    exact (affineCocycle_mul Γ hT g h).symm
  change L (∫ h : G, affineCocycle Γ hT h ∂μ) + affineCocycle Γ hT g =
    ∫ h : G, affineCocycle Γ hT h ∂μ
  rw [hcomm, hadd, hmul_eq]
  exact integral_mul_left_eq_self (μ := μ) (affineCocycle Γ hT) g

/-- **Orbit space reduction for Euclidean groups with a subspace of translations**
(`Theorem \ref{thm.euclidean-subgroup}`):
let $V$ be a finite-dimensional real inner product space, $\Gamma \le \mathrm{E}(V)$ a subgroup
whose translation subgroup $T = \Gamma \cap V$ is a linear subspace of $V$, and assume that the
point group $G = \pi(\Gamma) \le \mathrm{O}(V)$ and the affine subgroup $\Gamma$ are closed.
Then $T$ and $T^\perp$ are $G$-stable, and the inclusion $T^\perp \hookrightarrow V$ induces an
isometry $T^\perp / G \simeq_i V / \Gamma$. -/
noncomputable def translationSubspaceOrthogonalOrbitQuotientIsometryEquiv
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (hT : IsSubspaceTranslation Γ)
    (hG : IsClosed (pointGroup Γ : Set (V ≃ₗᵢ[ℝ] V)))
    (hΓ : IsClosedAffineSubgroup Γ) :
    let _ : SMul (pointGroup Γ) (translationSubspace Γ hT)ᗮ := ⟨fun g x ↦ ⟨g.1 x.1,
      translationSubspace_orthogonal_pointGroup_invariant hT g.2 x.2⟩⟩
    let _ : MulAction (pointGroup Γ) (translationSubspace Γ hT)ᗮ :=
      { one_smul := fun _ ↦ Subtype.ext rfl
        mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
    let _ : IsIsometricSMul (pointGroup Γ) (translationSubspace Γ hT)ᗮ :=
      { isometry_smul := fun g ↦ Isometry.of_dist_eq fun x y ↦ g.1.isometry.dist_eq x.1 y.1 }
    let _ : SMul Γ V := ⟨fun γ v ↦ γ.1 v⟩
    let _ : MulAction Γ V := { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    let _ : IsIsometricSMul Γ V := { isometry_smul := fun γ ↦ γ.1.isometry }
    MulAction.orbitRel.Quotient (pointGroup Γ) (translationSubspace Γ hT)ᗮ ≃ᵢ
      MulAction.orbitRel.Quotient Γ V := by
  classical
  let T := translationSubspace Γ hT
  let G := pointGroup Γ
  let _ : SMul G Tᗮ := ⟨fun g x ↦ ⟨g.1 x.1,
    translationSubspace_orthogonal_pointGroup_invariant hT g.2 x.2⟩⟩
  let _ : MulAction G Tᗮ :=
    { one_smul := fun _ ↦ Subtype.ext rfl
      mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
  let _ : IsIsometricSMul G Tᗮ :=
    { isometry_smul := fun g ↦ Isometry.of_dist_eq fun x y ↦ g.1.isometry.dist_eq x.1 y.1 }
  let _ : SMul Γ V := ⟨fun γ v ↦ γ.1 v⟩
  let _ : MulAction Γ V :=
    { one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let _ : IsIsometricSMul Γ V :=
    { isometry_smul := fun γ ↦ γ.1.isometry }
  have hp₀_ex : ∃ p₀ : Tᗮ, ∀ g : G,
      restrictPointGroupSubmodule Tᗮ
        (fun _ hA _ hv ↦ translationSubspace_orthogonal_pointGroup_invariant hT hA hv)
        g p₀ + affineCocycle Γ hT g = p₀ :=
    exists_fixed_point_affineCocycle Γ hT hG hΓ
  let p₀ : Tᗮ := Classical.choose hp₀_ex
  have hp₀ : ∀ g : G, restrictPointGroupSubmodule Tᗮ
      (fun _ hA _ hv ↦ translationSubspace_orthogonal_pointGroup_invariant hT hA hv)
      g p₀ + affineCocycle Γ hT g = p₀ :=
    Classical.choose_spec hp₀_ex
  let projTOrth : V → Tᗮ := fun v ↦ Tᗮ.orthogonalProjectionOnto v - p₀
  have hprojTOrth_shift : ∀ (y : Tᗮ) (t : T),
      projTOrth ((p₀ : V) + (y : V) + (t : V)) = y := fun y t ↦ by
    dsimp [projTOrth]
    have hadd : (p₀ : V) + (y : V) + (t : V) = ((p₀ + y : Tᗮ) : V) + (t : V) := by
      simp [add_assoc]
    rw [hadd, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero t.2, add_zero,
        add_sub_cancel_left]
  have hprojTOrth_gamma : ∀ (γ : Γ) (v : V),
      projTOrth (γ.1 v) = (⟨pointGroupHom V γ.1, ⟨γ.1, γ.2, rfl⟩⟩ : G) • projTOrth v := by
    intro γ v
    let g : G := ⟨pointGroupHom V γ.1, ⟨γ.1, γ.2, rfl⟩⟩
    have hdecomp := eq_sum_orthogonalProjectionOnto T v
    have hv_eq : v = (p₀ : V) + (projTOrth v : V) + (T.orthogonalProjectionOnto v : V) := by
      dsimp [projTOrth]
      calc
        v = (T.orthogonalProjectionOnto v : V) + (Tᗮ.orthogonalProjectionOnto v : V) := hdecomp
        _ = (p₀ : V) + ((Tᗮ.orthogonalProjectionOnto v : V) - (p₀ : V)) +
              (T.orthogonalProjectionOnto v : V) := by abel
    have hγv : γ.1 v = (g.1 (p₀ : V) + (γ.1 0 - (Tᗮ.orthogonalProjectionOnto (γ.1 0) : V) +
        (affineCocycle Γ hT g : V))) + (g.1 (projTOrth v : V) +
        g.1 (T.orthogonalProjectionOnto v : V)) := by
      rw [apply_eq_pointGroupHom_add_zero γ.1 v]
      conv_lhs => rw [hv_eq]
      rw [g.1.map_add, g.1.map_add, affineCocycle_eq_of_mem Γ hT γ.2 rfl]
      abel
    have hp₀_eq : (g.1 (p₀ : V) + (affineCocycle Γ hT g : V)) = (p₀ : V) :=
      congrArg Subtype.val (hp₀ g)
    have hT1 : γ.1 0 - (Tᗮ.orthogonalProjectionOnto (γ.1 0) : V) ∈ T := by
      have hs := eq_sum_orthogonalProjectionOnto T (γ.1 0)
      have heq_t : γ.1 0 - (Tᗮ.orthogonalProjectionOnto (γ.1 0) : V) =
          (T.orthogonalProjectionOnto (γ.1 0) : V) :=
        sub_eq_of_eq_add hs
      rw [heq_t]
      exact (T.orthogonalProjectionOnto (γ.1 0)).2
    have hT2 : g.1 (T.orthogonalProjectionOnto v : V) ∈ T :=
      translationSubspace_pointGroup_invariant hT g.2 (T.orthogonalProjectionOnto v).2
    have hmem_T :
        (γ.1 0 - (Tᗮ.orthogonalProjectionOnto (γ.1 0) : V)) +
          g.1 (T.orthogonalProjectionOnto v : V) ∈ T :=
      T.add_mem hT1 hT2
    have hmem_Torth : g.1 (projTOrth v : V) ∈ Tᗮ :=
      translationSubspace_orthogonal_pointGroup_invariant hT g.2 (projTOrth v).2
    have hγv_split : γ.1 v = (p₀ : V) + ((⟨g.1 (projTOrth v : V), hmem_Torth⟩ : Tᗮ) : V) +
        ((⟨(γ.1 0 - (Tᗮ.orthogonalProjectionOnto (γ.1 0) : V)) +
          g.1 (T.orthogonalProjectionOnto v : V), hmem_T⟩ : T) : V) := by
      have h1 : (g.1 (p₀ : V) + (γ.1 0 - (Tᗮ.orthogonalProjectionOnto (γ.1 0) : V) +
          (affineCocycle Γ hT g : V))) + (g.1 (projTOrth v : V) +
          g.1 (T.orthogonalProjectionOnto v : V)) =
          (g.1 (p₀ : V) + (affineCocycle Γ hT g : V)) + g.1 (projTOrth v : V) +
          ((γ.1 0 - (Tᗮ.orthogonalProjectionOnto (γ.1 0) : V)) +
            g.1 (T.orthogonalProjectionOnto v : V)) := by abel
      rw [hγv, h1, hp₀_eq]
    rw [hγv_split, hprojTOrth_shift]
    rfl
  refine
    { toFun := Quotient.lift (fun y : Tᗮ ↦ Quotient.mk (MulAction.orbitRel Γ V) ((p₀ : V) +
      (y : V)))
        fun y₁ y₂ hrel ↦ Quotient.sound ?_
      invFun := Quotient.lift (fun v : V ↦ Quotient.mk (MulAction.orbitRel G Tᗮ) (projTOrth v))
        fun v₁ v₂ hrel ↦ Quotient.sound ?_
      left_inv := ?_
      right_inv := ?_
      isometry_toFun := ?_ }
  · obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hrel
    obtain ⟨γ, hγΓ, hγg⟩ := g.2
    have hγ_orth : g.1 (y₂ : V) = (y₁ : V) := congrArg Subtype.val hg
    have hc_eq : ((affineCocycle Γ hT g : V) - (γ 0)) ∈ T := by
      have hs := eq_sum_orthogonalProjectionOnto T (γ 0)
      rw [affineCocycle_eq_of_mem Γ hT hγΓ hγg]
      set pT : V := (T.orthogonalProjectionOnto (γ 0) : V)
      set pO : V := (Tᗮ.orthogonalProjectionOnto (γ 0) : V)
      have hs' : γ 0 = pT + pO := hs
      have hsub : pO - γ 0 = -pT := by rw [hs']; abel
      rw [hsub]
      exact T.neg_mem (T.orthogonalProjectionOnto (γ 0)).2
    set c : V := (affineCocycle Γ hT g : V) - γ 0
    have hcΓ : AffineIsometryEquiv.constVAdd ℝ V c ∈ Γ := by
      rw [mem_translationSubspace_iff, mem_translationAddSubgroup_iff] at hc_eq
      exact hc_eq
    refine MulAction.mem_orbit_iff.mpr ⟨⟨AffineIsometryEquiv.constVAdd ℝ V c * γ,
      Γ.mul_mem hcΓ hγΓ⟩, ?_⟩
    change (AffineIsometryEquiv.constVAdd ℝ V c * γ) ((p₀ : V) + (y₂ : V)) = (p₀ : V) + (y₁ : V)
    rw [AffineIsometryEquiv.coe_mul, Function.comp_apply]
    simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
    rw [apply_eq_pointGroupHom_add_zero γ ((p₀ : V) + (y₂ : V)), hγg, g.1.map_add, hγ_orth]
    have hp₀_eq : g.1 (p₀ : V) + (affineCocycle Γ hT g : V) = (p₀ : V) :=
      congrArg Subtype.val (hp₀ g)
    dsimp [c]
    have hassoc : ((affineCocycle Γ hT g : V) - γ 0) +
        ((g.1 (p₀ : V) + (y₁ : V)) + γ 0) =
        (g.1 (p₀ : V) + (affineCocycle Γ hT g : V)) + (y₁ : V) := by abel
    rw [hassoc, hp₀_eq]
  · obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp hrel
    refine MulAction.mem_orbit_iff.mpr ⟨⟨pointGroupHom V γ.1, ⟨γ.1, γ.2, rfl⟩⟩, ?_⟩
    change (⟨pointGroupHom V γ.1, ⟨γ.1, γ.2, rfl⟩⟩ : G) • projTOrth v₂ = projTOrth v₁
    rw [← hprojTOrth_gamma γ v₂]
    exact congrArg projTOrth hγ
  · rintro ⟨y⟩
    refine Quotient.sound ?_
    have h0 : (p₀ : V) + (y : V) = (p₀ : V) + (y : V) + ((0 : T) : V) := by simp
    change (MulAction.orbitRel G Tᗮ) (projTOrth ((p₀ : V) + (y : V))) y
    rw [h0, hprojTOrth_shift y 0]
  · rintro ⟨v⟩
    refine Quotient.sound ?_
    have hs := eq_sum_orthogonalProjectionOnto T v
    have htT : -(T.orthogonalProjectionOnto v : V) ∈ T :=
      T.neg_mem (T.orthogonalProjectionOnto v).2
    rw [mem_translationSubspace_iff, mem_translationAddSubgroup_iff] at htT
    refine MulAction.mem_orbit_iff.mpr
      ⟨⟨AffineIsometryEquiv.constVAdd ℝ V (-(T.orthogonalProjectionOnto v : V)), htT⟩, ?_⟩
    change (AffineIsometryEquiv.constVAdd ℝ V (-(T.orthogonalProjectionOnto v : V))) v =
      (p₀ : V) + (projTOrth v : V)
    simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
    dsimp [projTOrth]
    set pT : V := (T.orthogonalProjectionOnto v : V)
    set pO : V := (Tᗮ.orthogonalProjectionOnto v : V)
    have hs' : v = pT + pO := hs
    calc
      -pT + v = -pT + (pT + pO) := by rw [hs']
      _ = (p₀ : V) + (pO - (p₀ : V)) := by abel
  · refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
    induction q₁ using Quotient.inductionOn with
    | h y₁ =>
      induction q₂ using Quotient.inductionOn with
      | h y₂ =>
        change PaperLib.MulAction.orbitDist Γ
            (Quotient.mk (MulAction.orbitRel Γ V) ((p₀ : V) + (y₁ : V)))
            (Quotient.mk (MulAction.orbitRel Γ V) ((p₀ : V) + (y₂ : V))) =
          PaperLib.MulAction.orbitDist G
            (Quotient.mk (MulAction.orbitRel G Tᗮ) y₁)
            (Quotient.mk (MulAction.orbitRel G Tᗮ) y₂)
        refine le_antisymm ?_ ?_
        · refine le_ciInf fun g ↦ ?_
          obtain ⟨γ, hγΓ, hγg⟩ := g.2
          have hc_eq : ((affineCocycle Γ hT g : V) - (γ 0)) ∈ T := by
            have hs := eq_sum_orthogonalProjectionOnto T (γ 0)
            rw [affineCocycle_eq_of_mem Γ hT hγΓ hγg]
            set pT : V := (T.orthogonalProjectionOnto (γ 0) : V)
            set pO : V := (Tᗮ.orthogonalProjectionOnto (γ 0) : V)
            have hs' : γ 0 = pT + pO := hs
            have hsub : pO - γ 0 = -pT := by rw [hs']; abel
            rw [hsub]
            exact T.neg_mem (T.orthogonalProjectionOnto (γ 0)).2
          set c : V := (affineCocycle Γ hT g : V) - γ 0
          have hcΓ : AffineIsometryEquiv.constVAdd ℝ V c ∈ Γ := by
            rw [mem_translationSubspace_iff, mem_translationAddSubgroup_iff] at hc_eq
            exact hc_eq
          let γ' : Γ := ⟨AffineIsometryEquiv.constVAdd ℝ V c * γ, Γ.mul_mem hcΓ hγΓ⟩
          refine (PaperLib.MulAction.orbitDist_mk_le_dist_smul γ' ((p₀ : V) + (y₁ : V))
            ((p₀ : V) + (y₂ : V))).trans_eq ?_
          have hp₀_eq : g.1 (p₀ : V) + (affineCocycle Γ hT g : V) = (p₀ : V) :=
            congrArg Subtype.val (hp₀ g)
          have hact : γ'.1 ((p₀ : V) + (y₁ : V)) = (p₀ : V) + (g.1 (y₁ : V)) := by
            change (AffineIsometryEquiv.constVAdd ℝ V c * γ) ((p₀ : V) + (y₁ : V)) =
              (p₀ : V) + g.1 (y₁ : V)
            rw [AffineIsometryEquiv.coe_mul, Function.comp_apply]
            simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
            rw [apply_eq_pointGroupHom_add_zero γ ((p₀ : V) + (y₁ : V)), hγg, g.1.map_add]
            dsimp [c]
            have hassoc : ((affineCocycle Γ hT g : V) - γ 0) +
                ((g.1 (p₀ : V) + g.1 (y₁ : V)) + γ 0) =
                (g.1 (p₀ : V) + (affineCocycle Γ hT g : V)) + g.1 (y₁ : V) := by abel
            rw [hassoc, hp₀_eq]
          change dist (γ'.1 ((p₀ : V) + (y₁ : V))) ((p₀ : V) + (y₂ : V)) = dist (g • y₁) y₂
          rw [hact, dist_add_left]
          rfl
        · refine le_ciInf fun γ ↦ ?_
          let g : G := ⟨pointGroupHom V γ.1, ⟨γ.1, γ.2, rfl⟩⟩
          refine (PaperLib.MulAction.orbitDist_mk_le_dist_smul g y₁ y₂).trans ?_
          have h1 : y₁ = projTOrth ((p₀ : V) + (y₁ : V)) := by
            have h0 : (p₀ : V) + (y₁ : V) = (p₀ : V) + (y₁ : V) + ((0 : T) : V) := by simp
            rw [h0, hprojTOrth_shift y₁ 0]
          have h2 : y₂ = projTOrth ((p₀ : V) + (y₂ : V)) := by
            have h0 : (p₀ : V) + (y₂ : V) = (p₀ : V) + (y₂ : V) + ((0 : T) : V) := by simp
            rw [h0, hprojTOrth_shift y₂ 0]
          have hg1 : g • y₁ = projTOrth (γ.1 ((p₀ : V) + (y₁ : V))) := by
            change (⟨pointGroupHom V γ.1, ⟨γ.1, γ.2, rfl⟩⟩ : G) • y₁ =
              projTOrth (γ.1 ((p₀ : V) + (y₁ : V)))
            rw [hprojTOrth_gamma γ ((p₀ : V) + (y₁ : V)), ← h1]
          conv_lhs => rw [hg1, h2]
          dsimp [projTOrth]
          rw [dist_sub_right, dist_eq_norm, dist_eq_norm,
            ← Tᗮ.orthogonalProjectionOnto.map_sub]
          exact Tᗮ.norm_orthogonalProjectionOnto_apply_le _

/-- **Euclidean distortion equality for translation-subspace quotients**
(`Theorem \ref{thm.euclidean-subgroup}`):
under the hypotheses of `translationSubspaceOrthogonalOrbitQuotientIsometryEquiv`,
$c_2(T^\perp / G) = c_2(V / \Gamma)$. -/
theorem hilbertDistortion_translationSubspace_orthogonal_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (hT : IsSubspaceTranslation Γ)
    (hG : IsClosed (pointGroup Γ : Set (V ≃ₗᵢ[ℝ] V)))
    (hΓ : IsClosedAffineSubgroup Γ) :
    let _ : SMul (pointGroup Γ) (translationSubspace Γ hT)ᗮ := ⟨fun g x ↦ ⟨g.1 x.1,
      translationSubspace_orthogonal_pointGroup_invariant hT g.2 x.2⟩⟩
    let _ : MulAction (pointGroup Γ) (translationSubspace Γ hT)ᗮ :=
      { one_smul := fun _ ↦ Subtype.ext rfl
        mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
    let _ : IsIsometricSMul (pointGroup Γ) (translationSubspace Γ hT)ᗮ :=
      { isometry_smul := fun g ↦ Isometry.of_dist_eq fun x y ↦ g.1.isometry.dist_eq x.1 y.1 }
    let _ : SMul Γ V := ⟨fun γ v ↦ γ.1 v⟩
    let _ : MulAction Γ V := { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    let _ : IsIsometricSMul Γ V := { isometry_smul := fun γ ↦ γ.1.isometry }
    Metric.hilbertDistortion
        (MulAction.orbitRel.Quotient (pointGroup Γ) (translationSubspace Γ hT)ᗮ) =
      Metric.hilbertDistortion (MulAction.orbitRel.Quotient Γ V) := by
  let _ : SMul (pointGroup Γ) (translationSubspace Γ hT)ᗮ := ⟨fun g x ↦ ⟨g.1 x.1,
    translationSubspace_orthogonal_pointGroup_invariant hT g.2 x.2⟩⟩
  let _ : MulAction (pointGroup Γ) (translationSubspace Γ hT)ᗮ :=
    { one_smul := fun _ ↦ Subtype.ext rfl
      mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
  let _ : IsIsometricSMul (pointGroup Γ) (translationSubspace Γ hT)ᗮ :=
    { isometry_smul := fun g ↦ Isometry.of_dist_eq fun x y ↦ g.1.isometry.dist_eq x.1 y.1 }
  let _ : SMul Γ V := ⟨fun γ v ↦ γ.1 v⟩
  let _ : MulAction Γ V := { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ : IsIsometricSMul Γ V := { isometry_smul := fun γ ↦ γ.1.isometry }
  exact Metric.hilbertDistortion_eq_of_isometryEquiv
    (translationSubspaceOrthogonalOrbitQuotientIsometryEquiv Γ hT hG hΓ)

end TranslationSubspaceReduction

/-! ### Counterexample Without Closed Affine Subgroup and Concrete Witnesses -/

section Witnesses

/-- **Negative witness (necessity of closedness of `Γ` in `E(V)`)**:
for the rank-`1` translation subgroup `Γ = {τ_q | q ∈ ℚ} ≤ E(ℝ)`, the point group
`G = pointGroup Γ = ⊥` is closed in `O(ℝ)`, yet `IsClosedAffineSubgroup Γ` fails. -/
theorem not_isClosedAffineSubgroup_rational_translation :
    let Γ : Subgroup (ℝ ≃ᵃⁱ[ℝ] ℝ) :=
      { carrier := {γ : ℝ ≃ᵃⁱ[ℝ] ℝ | ∃ q : ℚ, γ = AffineIsometryEquiv.constVAdd ℝ ℝ (q : ℝ)}
        one_mem' := ⟨0, by ext; simp⟩
        mul_mem' := by
          rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
          refine ⟨q₁ + q₂, by ext x; simp; ring⟩
        inv_mem' := by
          rintro _ ⟨q, rfl⟩
          refine ⟨-q, AffineIsometryEquiv.ext fun x ↦ ?_⟩
          rw [AffineIsometryEquiv.coe_inv]
          refine (AffineIsometryEquiv.constVAdd ℝ ℝ (q : ℝ)).symm_apply_eq.mpr ?_
          simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, Rat.cast_neg]
          ring }
    IsClosed (pointGroup Γ : Set (ℝ ≃ₗᵢ[ℝ] ℝ)) ∧ ¬ IsClosedAffineSubgroup Γ := by
  intro Γ
  have hG : pointGroup Γ = ⊥ := by
    ext A
    simp only [mem_pointGroup_iff, Subgroup.mem_bot]
    constructor
    · rintro ⟨γ, ⟨q, rfl⟩, rfl⟩
      exact pointGroupHom_constVAdd (q : ℝ)
    · rintro rfl
      exact ⟨1, Γ.one_mem, map_one _⟩
  refine ⟨hG ▸ isClosed_singleton, ?_⟩
  intro hclosed
  set S : Set ((ℝ ≃ₗᵢ[ℝ] ℝ) × ℝ) :=
    (fun γ : ℝ ≃ᵃⁱ[ℝ] ℝ ↦ (pointGroupHom ℝ γ, γ 0)) '' (Γ : Set (ℝ ≃ᵃⁱ[ℝ] ℝ))
  have hS_eq : S = {(1 : ℝ ≃ₗᵢ[ℝ] ℝ)} ×ˢ Set.range (fun q : ℚ ↦ (q : ℝ)) := by
    ext ⟨A, x⟩
    simp only [S, Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨γ, ⟨q, rfl⟩, h⟩
      refine ⟨(congrArg Prod.fst h).symm.trans (pointGroupHom_constVAdd (q : ℝ)),
        q, ?_⟩
      have hsnd := congrArg Prod.snd h
      simpa using hsnd
    · rintro ⟨rfl, q, rfl⟩
      exact ⟨AffineIsometryEquiv.constVAdd ℝ ℝ (q : ℝ), ⟨q, rfl⟩,
        Prod.ext (pointGroupHom_constVAdd (q : ℝ)) (by simp)⟩
  have hS_closed : IsClosed S := hclosed
  have hcl : closure S = {(1 : ℝ ≃ₗᵢ[ℝ] ℝ)} ×ˢ Set.univ := by
    rw [hS_eq, closure_prod_eq, closure_singleton, Rat.denseRange_cast.closure_eq]
  have hmem_S : ((1 : ℝ ≃ₗᵢ[ℝ] ℝ), Real.sqrt 2) ∈ S := by
    rw [← hS_closed.closure_eq, hcl]
    exact ⟨rfl, Set.mem_univ _⟩
  obtain ⟨γ, ⟨q, rfl⟩, hγ_eq⟩ := hmem_S
  have hsq : (q : ℝ) = Real.sqrt 2 := by
    simpa using congrArg Prod.snd hγ_eq
  exact irrational_sqrt_two.ne_rat q hsq.symm

/-- **Positive witness**: for the subgroup `Γ = {τ_(0, y) | y ∈ ℝ} ≤ E(ℝ × ℝ)` of vertical
translations on the Euclidean plane `V = EuclideanSpace ℝ (Fin 2)`, `T = {0} × ℝ` is a
`1`-dimensional linear subspace, `G = ⊥`, and `IsClosedAffineSubgroup Γ` holds. -/
theorem translationSubspace_quotient_vertical_line_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let e₂ : V := EuclideanSpace.single 1 1
    let Γ : Subgroup (V ≃ᵃⁱ[ℝ] V) :=
      { carrier := {γ : V ≃ᵃⁱ[ℝ] V | ∃ t : ℝ, γ = AffineIsometryEquiv.constVAdd ℝ V (t • e₂)}
        one_mem' := ⟨0, by ext; simp⟩
        mul_mem' := by
          rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
          refine ⟨t₁ + t₂, by ext x; simp [add_smul, add_assoc]⟩
        inv_mem' := by
          rintro _ ⟨t, rfl⟩
          refine ⟨-t, AffineIsometryEquiv.ext fun x ↦ ?_⟩
          rw [AffineIsometryEquiv.coe_inv]
          refine (AffineIsometryEquiv.constVAdd ℝ V (t • e₂)).symm_apply_eq.mpr ?_
          simp only [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
          rw [neg_smul, add_neg_cancel_left] }
    ∃ _ : IsSubspaceTranslation Γ,
      IsClosed (pointGroup Γ : Set (V ≃ₗᵢ[ℝ] V)) ∧ IsClosedAffineSubgroup Γ := by
  intro V e₂ Γ
  have hT : IsSubspaceTranslation Γ := by
    rw [isSubspaceTranslation_iff]
    intro c v hv
    rw [mem_translationAddSubgroup_iff] at hv ⊢
    obtain ⟨t, ht⟩ := hv
    have hv_eq : v = t • e₂ := by
      have h0 := congrArg (fun φ : V ≃ᵃⁱ[ℝ] V ↦ φ 0) ht
      simpa using h0
    subst hv_eq
    refine ⟨c * t, ?_⟩
    rw [mul_smul]
  have hG : pointGroup Γ = ⊥ := by
    ext A
    simp only [mem_pointGroup_iff, Subgroup.mem_bot]
    constructor
    · rintro ⟨γ, ⟨t, rfl⟩, rfl⟩
      exact pointGroupHom_constVAdd (t • e₂)
    · rintro rfl
      exact ⟨1, Γ.one_mem, map_one _⟩
  refine ⟨hT, hG ▸ isClosed_singleton, ?_⟩
  let g : ℝ → V := fun t ↦ t • e₂
  have hf_img :
      (fun γ : V ≃ᵃⁱ[ℝ] V ↦ (pointGroupHom V γ, γ 0)) '' (Γ : Set (V ≃ᵃⁱ[ℝ] V)) =
        {(1 : V ≃ₗᵢ[ℝ] V)} ×ˢ Set.range g := by
    ext ⟨A, v⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Set.mem_range, g]
    constructor
    · rintro ⟨γ, ⟨t, rfl⟩, h⟩
      refine ⟨(congrArg Prod.fst h).symm.trans (pointGroupHom_constVAdd (t • e₂)),
        t, ?_⟩
      have hsnd := congrArg Prod.snd h
      simpa using hsnd
    · rintro ⟨rfl, t, rfl⟩
      exact ⟨AffineIsometryEquiv.constVAdd ℝ V (t • e₂), ⟨t, rfl⟩,
        Prod.ext (pointGroupHom_constVAdd (t • e₂)) (by simp)⟩
  rw [isClosedAffineSubgroup_iff, hf_img]
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]
    rw [PiLp.norm_single, norm_one]
  have hg_iso : Isometry g := Isometry.of_dist_eq fun t₁ t₂ ↦ by
    dsimp [g]
    rw [dist_eq_norm, ← sub_smul, norm_smul, he₂_norm, mul_one, Real.dist_eq, Real.norm_eq_abs]
  exact isClosed_singleton.prod hg_iso.isClosedEmbedding.isClosed_range

end Witnesses

end EuclideanGeometry
