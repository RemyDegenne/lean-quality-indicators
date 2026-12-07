module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Envelope
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Orthogonality
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveDegree
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefBase

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveLelongWeil
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveNormalize
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveProjective
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveWeilCurve
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefInduct
import PaperLib.AlgebraicGeometry.Picard.Ample
import PaperLib.AlgebraicGeometry.Variety.AffineProper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Weil Reciprocity Log Identity on Branch-Separated Curve Models

Proves `weil_log_identity`: the global logarithmic Weil reciprocity identity for two
model-induced relative potentials on a branch-separated projective regular curve model `(𝒳, j)`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.CurveBranchSep AlgebraicGeometry.CurveDegree
open AlgebraicGeometry.CurveLelong AlgebraicGeometry.CurveLelongEval
open AlgebraicGeometry.CurveLelongProof PaperLib.AlgebraicGeometry.CurveLelongWeil
open AlgebraicGeometry.CurveWeilCurve AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.ModelMetric
open scoped BigOperators

namespace AlgebraicGeometry.CurveLelongMain

section WeilLogIdentity

private noncomputable def powCongrIso' {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₂) : ∀ n : ℕ, L₁.npow n ≅ L₂.npow n
  | 0 => Iso.refl _
  | n + 1 => tensorCongrLeft (powCongrIso' e n) ≪≫ tensorCongrRight e

private lemma powCongrIso'_hom_tensorPowSection {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₂) (U : X.Opens) (s : Γ(L₁.obj, U)) :
    ∀ n : ℕ, (powCongrIso' e n).hom.hom.app U (tensorPowSection L₁ n U s) =
      tensorPowSection L₂ n U (e.hom.hom.app U s)
  | 0 => by
    rw [tensorPowSection_zero, tensorPowSection_zero]
    rfl
  | n + 1 => by
    rw [tensorPowSection_succ, tensorPowSection_succ]
    change (tensorCongrRight e).hom.hom.app U
        ((tensorCongrLeft (powCongrIso' e n)).hom.hom.app U
          (ContinuousMetric.tensorSection U (tensorPowSection L₁ n U s) s)) =
      ContinuousMetric.tensorSection U (tensorPowSection L₂ n U (e.hom.hom.app U s))
        (e.hom.hom.app U s)
    rw [tensorCongrLeft_hom_tensorSection, tensorCongrRight_hom_tensorSection,
      powCongrIso'_hom_tensorPowSection e U s n]

private lemma eqToIso_npow_norm {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} (m : ContinuousMetric K L)
    {k n : ℕ} (h : k = n) (U : X.Opens) (s : Γ((L.npow k).obj, U))
    (p : X.BerkovichAnalytification K) :
    (m.pow n).norm U ((eqToIso (congrArg L.npow h)).hom.hom.app U s) p =
      (m.pow k).norm U s p := by
  subst h
  rfl

private lemma nonvanishingLocus_eqToIso_npow {X : Scheme.{u}} {L : InvertibleSheaf X}
    {k n : ℕ} (h : k = n) (U : X.Opens) (s : Γ((L.npow k).obj, U)) :
    (L.npow n).obj.nonvanishingLocus ((eqToIso (congrArg L.npow h)).hom.hom.app U s) =
      (L.npow k).obj.nonvanishingLocus s := by
  subst h
  rfl

private lemma finite_closed_zeroLocus_of_avoiding {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s : Γ(M.obj, ⊤))
    (hs : ∀ ξ : 𝒳, (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ →
      ξ ∈ M.obj.nonvanishingLocus s) :
    ∃ F : Finset 𝒳,
      (∀ z ∈ F, IsClosed ({z} : Set 𝒳)) ∧
      (∀ z : 𝒳, (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
          IsLocalRing.closedPoint (NormedField.valuationSubring K) →
        z ∉ M.obj.nonvanishingLocus s → z ∈ F) := by
  obtain ⟨hfin, hcl⟩ := specialFiber_nonvanishing_compl_finite_closed h𝒳 hdim M s hs
  refine ⟨hfin.toFinset, fun z hz ↦ hcl z (hfin.mem_toFinset.mp hz), fun z hzs hznv ↦ ?_⟩
  exact hfin.mem_toFinset.mpr ⟨hzs, hznv⟩

private lemma nonvanishingLocus_sup_eq_top_of_specialFiber_disjoint {K : Type u}
    [NormedField K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {M₁ M₂ : InvertibleSheaf 𝒳} {L : InvertibleSheaf X} {r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (e₁ : (InvertibleSheaf.pullback j).obj (M₁.npow r₁) ≅ L)
    (e₂ : (InvertibleSheaf.pullback j).obj (M₂.npow r₂) ≅ L)
    (s₁ : Γ(M₁.obj, ⊤)) (s₂ : Γ(M₂.obj, ⊤))
    (hdisj : ∀ z : 𝒳, (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      z ∈ M₁.obj.nonvanishingLocus s₁ ∨ z ∈ M₂.obj.nonvanishingLocus s₂) :
    let u₁ := e₁.hom.hom.app ⊤ (j.pullbackSectionsLE (M₁.npow r₁).obj ⊤ ⊤ le_top
      (tensorPowSection M₁ r₁ ⊤ s₁))
    let u₂ := e₂.hom.hom.app ⊤ (j.pullbackSectionsLE (M₂.npow r₂).obj ⊤ ⊤ le_top
      (tensorPowSection M₂ r₂ ⊤ s₂))
    L.obj.nonvanishingLocus u₁ ⊔ L.obj.nonvanishingLocus u₂ = ⊤ := by
  classical
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  let u₁ := e₁.hom.hom.app ⊤ (j.pullbackSectionsLE (M₁.npow r₁).obj ⊤ ⊤ le_top
    (tensorPowSection M₁ r₁ ⊤ s₁))
  let u₂ := e₂.hom.hom.app ⊤ (j.pullbackSectionsLE (M₂.npow r₂).obj ⊤ ⊤ le_top
    (tensorPowSection M₂ r₂ ⊤ s₂))
  have hloc₁ : L.obj.nonvanishingLocus u₁ = j ⁻¹ᵁ M₁.obj.nonvanishingLocus s₁ := by
    let eMod₁ : ((InvertibleSheaf.pullback j).obj (M₁.npow r₁)).obj ≅ L.obj :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e₁
    have h1 : L.obj.nonvanishingLocus u₁ =
        ((InvertibleSheaf.pullback j).obj (M₁.npow r₁)).obj.nonvanishingLocus
          (j.pullbackSectionsLE (M₁.npow r₁).obj ⊤ ⊤ le_top
            (tensorPowSection M₁ r₁ ⊤ s₁)) :=
      Scheme.Modules.nonvanishingLocus_hom_app eMod₁ _
    rw [h1, InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j (M₁.npow r₁) ⊤ ⊤ le_top,
      top_inf_eq, nonvanishingLocus_tensorPowSection_of_pos M₁ hr₁]
  have hloc₂ : L.obj.nonvanishingLocus u₂ = j ⁻¹ᵁ M₂.obj.nonvanishingLocus s₂ := by
    let eMod₂ : ((InvertibleSheaf.pullback j).obj (M₂.npow r₂)).obj ≅ L.obj :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e₂
    have h2 : L.obj.nonvanishingLocus u₂ =
        ((InvertibleSheaf.pullback j).obj (M₂.npow r₂)).obj.nonvanishingLocus
          (j.pullbackSectionsLE (M₂.npow r₂).obj ⊤ ⊤ le_top
            (tensorPowSection M₂ r₂ ⊤ s₂)) :=
      Scheme.Modules.nonvanishingLocus_hom_app eMod₂ _
    rw [h2, InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j (M₂.npow r₂) ⊤ ⊤ le_top,
      top_inf_eq, nonvanishingLocus_tensorPowSection_of_pos M₂ hr₂]
  change L.obj.nonvanishingLocus u₁ ⊔ L.obj.nonvanishingLocus u₂ = ⊤
  rw [hloc₁, hloc₂]
  have hsup : M₁.obj.nonvanishingLocus s₁ ⊔ M₂.obj.nonvanishingLocus s₂ = ⊤ :=
    opens_eq_top_of_specialFiber_subset fun z hz ↦ hdisj z hz
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hmem : j x ∈ M₁.obj.nonvanishingLocus s₁ ⊔ M₂.obj.nonvanishingLocus s₂ := hsup.symm ▸ trivial
  exact hmem

private lemma isAffineOpen_nonvanishingLocus_of_pair {K : Type u} [Field K] {X : Scheme.{u}}
    [IsIntegral X] [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    (hdim : X.varietyDim K = 1) (L : InvertibleSheaf X) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (hs₀ : s₀ ≠ 0) (hU₀ : L.obj.nonvanishingLocus s₀ ≠ ⊤) (i : Fin 2) :
    IsAffineOpen (L.obj.nonvanishingLocus (![s₀, s₁] i)) := by
  let π := CurveWeilCurve.pairToProjectiveLine K L s₀ s₁ hcov
  have hfin : IsFinite π := isFinite_pairToProjectiveLine hdim L s₀ s₁ hcov hs₀ hU₀
  let W := Proj.basicOpen (plGrading K) (projectiveLine.coord K i)
  have hW_aff : IsAffineOpen W := by
    have h0 : ((projectiveLine.polynomialChartι K i).opensRange : (projectiveLine K).Opens) =
        W :=
      projectiveLine.opensRange_polynomialChartι K i
    rw [← h0]
    exact isAffineOpen_opensRange (projectiveLine.polynomialChartι K i)
  have _ : IsAffine W.toScheme := hW_aff
  have _ : IsAffine (π ⁻¹ᵁ W).toScheme := isAffine_of_isAffineHom (π ∣_ W)
  have hpre_eq : π ⁻¹ᵁ W = L.obj.nonvanishingLocus (![s₀, s₁] i) :=
    pairToProjectiveLine_preimage_basicOpen K L s₀ s₁ hcov i
  rw [← hpre_eq]
  exact (inferInstance : IsAffine (π ⁻¹ᵁ W).toScheme)

private lemma section_ne_zero_and_locus_ne_top_of_ample {K : Type u} [Field K]
    {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] (hdim : X.varietyDim K = 1)
    {L : InvertibleSheaf X} (hL : (LineBundleClass.mk L).IsAmple)
    (s : Γ(L.obj, ⊤)) (hs_gen : genericPoint X ∈ L.obj.nonvanishingLocus s) :
    s ≠ 0 ∧ L.obj.nonvanishingLocus s ≠ ⊤ := by
  refine ⟨fun h0 ↦ ?_, fun htop ↦ ?_⟩
  · rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs_gen
    exact hs_gen
  · have hL1 : LineBundleClass.mk L = 1 :=
      LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top.mpr ⟨s, htop⟩
    have ha1 : (1 : LineBundleClass X).IsAmple := hL1 ▸ hL
    exact Scheme.not_isQuasiAffine_of_isProper_of_one_le_varietyDim (K := K)
      (by rw [hdim]) inferInstance (LineBundleClass.isAmple_one_iff.mp ha1)

private lemma sectionRatio_npowSection_one {C : Scheme.{u}} (L : InvertibleSheaf C)
    (u v : Γ(L.obj, ⊤))
    (hm : L.obj.nonvanishingLocus u ≤
      (InvertibleSheaf.npow L 1).obj.nonvanishingLocus (L.npowSection 1 ⊤ u)) :
    InvertibleSheaf.sectionRatio (L.npow 1)
      (L.npowSection 1 ⊤ u) (L.npowSection 1 ⊤ v) hm =
      InvertibleSheaf.sectionRatio L u v le_rfl := by
  let U := L.obj.nonvanishingLocus u
  have h1 : InvertibleSheaf.sectionRatio L u v le_rfl • L.obj.presheaf.map U.leTop.op u =
      L.obj.presheaf.map U.leTop.op v :=
    InvertibleSheaf.sectionRatio_smul L u v le_rfl
  have hsmul : L.npowSection 1 U (InvertibleSheaf.sectionRatio L u v le_rfl •
      L.obj.presheaf.map U.leTop.op u) =
      InvertibleSheaf.sectionRatio L u v le_rfl •
        L.npowSection 1 U (L.obj.presheaf.map U.leTop.op u) := by
    rw [InvertibleSheaf.npowSection_succ, InvertibleSheaf.npowSection_succ,
      InvertibleSheaf.tmulSection_smul_right, InvertibleSheaf.npowSection_zero,
      InvertibleSheaf.npowSection_zero]
    rfl
  have hnp := (congrArg (L.npowSection 1 U) h1).symm.trans hsmul
  rw [← L.map_npowSection 1 U.leTop u, ← L.map_npowSection 1 U.leTop v] at hnp
  refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus
    (s := (L.npow 1).obj.presheaf.map U.leTop.op (L.npowSection 1 ⊤ u))
    (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hm) ?_
  dsimp only
  rw [InvertibleSheaf.sectionRatio_smul, hnp]

private lemma det_mulLeft_span_congr {K B : Type u} [Field K] [CommRing B] [Algebra K B]
    {z₁ z₂ t : B} (h : z₁ = z₂) :
    (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {z₁}) t) :
      (B ⧸ Ideal.span {z₁}) →ₗ[K] (B ⧸ Ideal.span {z₁})).det =
    (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {z₂}) t) :
      (B ⧸ Ideal.span {z₂}) →ₗ[K] (B ⧸ Ideal.span {z₂})).det := by
  subst h; rfl

private lemma weil_log_identity_log_det_eq {K B₀ B₁ : Type u} [NontriviallyNormedField K]
    [CommRing B₀] [CommRing B₁] [Algebra K B₀] [Algebra K B₁]
    {r_us r_uv r_ut r_ua r_ub : B₀} {r_su r_sv r_st r_sa r_sb : B₁}
    (ha₀_eq : r_ua = r_uv) (hb₀_eq : r_ub = r_ut)
    (ha₁_eq : r_sa = r_sv) (hb₁_eq : r_sb = r_st)
    (hweil_alg :
      (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_us}) r_ua)).det *
        (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_su}) r_sb)).det *
        (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_ub}) r_us)).det =
      (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_us}) r_ub)).det *
        (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_su}) r_sa)).det *
        (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_ua}) r_us)).det)
    (hu_J₀_a₀ : IsUnit (Ideal.Quotient.mk (Ideal.span {r_us}) r_uv))
    (hu_J₁_b₁ : IsUnit (Ideal.Quotient.mk (Ideal.span {r_su}) r_st))
    (hu_Ib₀_t₀ : IsUnit (Ideal.Quotient.mk (Ideal.span {r_ut}) r_us))
    (hu_J₀_b₀ : IsUnit (Ideal.Quotient.mk (Ideal.span {r_us}) r_ut))
    (hu_J₁_a₁ : IsUnit (Ideal.Quotient.mk (Ideal.span {r_su}) r_sv))
    (hu_Ia₀_t₀ : IsUnit (Ideal.Quotient.mk (Ideal.span {r_uv}) r_us))
    {rhs_1 rhs_2 rhs_3 rhs_4 rhs_5 rhs_6 : ℝ}
    (hd_J₀_a₀ : Module.Finite K (B₀ ⧸ Ideal.span {r_us}) ∧
      -Real.log ‖(LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_us}) r_uv)).det‖ = rhs_1)
    (hd_J₁_b₁ : Module.Finite K (B₁ ⧸ Ideal.span {r_su}) ∧
      -Real.log ‖(LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_su}) r_st)).det‖ = rhs_2)
    (hd_Ib₀_t₀ : Module.Finite K (B₀ ⧸ Ideal.span {r_ut}) ∧
      -Real.log ‖(LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_ut}) r_us)).det‖ = rhs_3)
    (hd_J₀_b₀ : Module.Finite K (B₀ ⧸ Ideal.span {r_us}) ∧
      -Real.log ‖(LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_us}) r_ut)).det‖ = rhs_4)
    (hd_J₁_a₁ : Module.Finite K (B₁ ⧸ Ideal.span {r_su}) ∧
      -Real.log ‖(LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_su}) r_sv)).det‖ = rhs_5)
    (hd_Ia₀_t₀ : Module.Finite K (B₀ ⧸ Ideal.span {r_uv}) ∧
      -Real.log ‖(LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {r_uv}) r_us)).det‖ = rhs_6) :
    rhs_1 + rhs_2 + rhs_3 = rhs_4 + rhs_5 + rhs_6 := by
  have _ := hd_J₀_a₀.1
  have _ := hd_J₁_b₁.1
  have _ := hd_Ib₀_t₀.1
  have _ := hd_Ia₀_t₀.1
  have hlhs_det := neg_log_norm_det_mul_three (K := K) hu_J₀_a₀ hu_J₁_b₁ hu_Ib₀_t₀
  have hrhs_det := neg_log_norm_det_mul_three (K := K) hu_J₀_b₀ hu_J₁_a₁ hu_Ia₀_t₀
  have h1 := congrArg (fun z ↦ (LinearMap.mulLeft K (Ideal.Quotient.mk
    (Ideal.span {r_us}) z)).det) ha₀_eq.symm
  have h2 := congrArg (fun z ↦ (LinearMap.mulLeft K (Ideal.Quotient.mk
    (Ideal.span {r_su}) z)).det) hb₁_eq.symm
  have h3 := det_mulLeft_span_congr (K := K) (t := r_us) hb₀_eq.symm
  have h4 := congrArg (fun z ↦ (LinearMap.mulLeft K (Ideal.Quotient.mk
    (Ideal.span {r_us}) z)).det) hb₀_eq.symm
  have h5 := congrArg (fun z ↦ (LinearMap.mulLeft K (Ideal.Quotient.mk
    (Ideal.span {r_su}) z)).det) ha₁_eq.symm
  have h6 := det_mulLeft_span_congr (K := K) (t := r_us) ha₀_eq.symm
  have hweil_eq' := (congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h2) h3).trans
    (hweil_alg.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) h4 h5) h6).symm)
  have hlog_eq := congrArg (fun x : K ↦ -Real.log ‖x‖) hweil_eq'
  rwa [hlhs_det, hrhs_det, hd_J₀_a₀.2, hd_J₁_b₁.2, hd_Ib₀_t₀.2,
    hd_J₀_b₀.2, hd_J₁_a₁.2, hd_Ia₀_t₀.2] at hlog_eq

private lemma weil_log_identity_combine {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    [Fintype (topSpecialFiberPoints K 𝒳)]
    (A M₁ M₂ : InvertibleSheaf 𝒳)
    (pOf : topSpecialFiberPoints K 𝒳 → X.BerkovichAnalytification K)
    (φ₁ φ₂ : C(X.BerkovichAnalytification K, ℝ))
    {m_U p_U r_U m_S p_S r_S m_V p_V r_V m_T p_T r_T K_deg : ℕ}
    (hrU_pos : 1 ≤ r_U) (hpU_pos : 1 ≤ p_U) (hrV_pos : 1 ≤ r_V) (hpV_pos : 1 ≤ p_V)
    (hkU : r_U * p_U * m_U = K_deg) (hkS : r_S * p_S * m_S = K_deg)
    (hkV : r_V * p_V * m_V = K_deg) (hkT : r_T * p_T * m_T = K_deg)
    (hlog_eq :
      let R := NormedField.valuationSubring K
      let N_U := (A.tensorPowLeft M₁ m_U).npow p_U
      let N_S := (A.tensorPowLeft (InvertibleSheaf.trivial 𝒳) m_S).npow p_S
      let N_V := (A.tensorPowLeft M₂ m_V).npow p_V
      let N_T := (A.tensorPowLeft (InvertibleSheaf.trivial 𝒳) m_T).npow p_T
      ((r_S : ℝ) * ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳 η.2.choose N_S : ℝ) *
          ((r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η) - (r_V : ℝ) * (p_V : ℝ) * φ₂ (pOf η))) +
      ((r_U : ℝ) * ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳 η.2.choose N_U : ℝ) * 0) +
      ((r_T : ℝ) * ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳 η.2.choose N_T : ℝ) *
          ((r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η))) =
      ((r_S : ℝ) * ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳 η.2.choose N_S : ℝ) *
          ((r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η))) +
      ((r_U : ℝ) * ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳 η.2.choose N_U : ℝ) *
          (-((r_V : ℝ) * (p_V : ℝ) * φ₂ (pOf η)))) +
      ((r_V : ℝ) * ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳 η.2.choose N_V : ℝ) *
          ((r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η)))) :
    ∑ η : topSpecialFiberPoints K 𝒳,
      (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℕ) : ℝ) *
        ((specialFiberComponentDeg K 𝒳 η.2.choose M₂ : ℝ) * φ₁ (pOf η) -
         (specialFiberComponentDeg K 𝒳 η.2.choose M₁ : ℝ) * φ₂ (pOf η)) = 0 := by
  let R := NormedField.valuationSubring K
  let N_U := (A.tensorPowLeft M₁ m_U).npow p_U
  let N_S := (A.tensorPowLeft (InvertibleSheaf.trivial 𝒳) m_S).npow p_S
  let N_V := (A.tensorPowLeft M₂ m_V).npow p_V
  let N_T := (A.tensorPowLeft (InvertibleSheaf.trivial 𝒳) m_T).npow p_T
  have hdeg_tensorPow : ∀ (ℰ : InvertibleSheaf 𝒳) (m₀ p₀ : ℕ)
      (η : topSpecialFiberPoints K 𝒳),
      specialFiberComponentDeg K 𝒳 η.2.choose ((A.tensorPowLeft ℰ m₀).npow p₀) =
        (p₀ : ℤ) * ((m₀ : ℤ) * specialFiberComponentDeg K 𝒳 η.2.choose A +
          specialFiberComponentDeg K 𝒳 η.2.choose ℰ) := by
    intro ℰ m₀ p₀ η
    have hmk : LineBundleClass.mk (A.tensorPowLeft ℰ m₀) =
        LineBundleClass.mk ((A.npow m₀).tensorProduct ℰ) := by
      rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_tensorProduct,
        InvertibleSheaf.mk_npow]
    rw [specialFiberComponentDeg_npow 𝒳 η.2 _ p₀,
      specialFiberComponentDeg_congr_mk 𝒳 η.2.choose hmk,
      specialFiberComponentDeg_tensorProduct 𝒳 η.2,
      specialFiberComponentDeg_npow 𝒳 η.2 A m₀]
  have hdeg_U : ∀ η : topSpecialFiberPoints K 𝒳,
      (specialFiberComponentDeg K 𝒳 η.2.choose N_U : ℝ) =
        (p_U : ℝ) * ((m_U : ℝ) * (specialFiberComponentDeg K 𝒳 η.2.choose A : ℝ) +
          (specialFiberComponentDeg K 𝒳 η.2.choose M₁ : ℝ)) := fun η ↦ by
    have hr := congrArg (Int.cast (R := ℝ)) (hdeg_tensorPow M₁ m_U p_U η)
    push_cast at hr; exact hr
  have hdeg_S : ∀ η : topSpecialFiberPoints K 𝒳,
      (specialFiberComponentDeg K 𝒳 η.2.choose N_S : ℝ) =
        (p_S : ℝ) * ((m_S : ℝ) * (specialFiberComponentDeg K 𝒳 η.2.choose A : ℝ)) := fun η ↦ by
    have h := hdeg_tensorPow (InvertibleSheaf.trivial 𝒳) m_S p_S η
    rw [specialFiberComponentDeg_trivial 𝒳 η.2.choose, add_zero] at h
    have hr := congrArg (Int.cast (R := ℝ)) h
    push_cast at hr; exact hr
  have hdeg_V : ∀ η : topSpecialFiberPoints K 𝒳,
      (specialFiberComponentDeg K 𝒳 η.2.choose N_V : ℝ) =
        (p_V : ℝ) * ((m_V : ℝ) * (specialFiberComponentDeg K 𝒳 η.2.choose A : ℝ) +
          (specialFiberComponentDeg K 𝒳 η.2.choose M₂ : ℝ)) := fun η ↦ by
    have hr := congrArg (Int.cast (R := ℝ)) (hdeg_tensorPow M₂ m_V p_V η)
    push_cast at hr; exact hr
  have hdeg_T : ∀ η : topSpecialFiberPoints K 𝒳,
      (specialFiberComponentDeg K 𝒳 η.2.choose N_T : ℝ) =
        (p_T : ℝ) * ((m_T : ℝ) * (specialFiberComponentDeg K 𝒳 η.2.choose A : ℝ)) := fun η ↦ by
    have h := hdeg_tensorPow (InvertibleSheaf.trivial 𝒳) m_T p_T η
    rw [specialFiberComponentDeg_trivial 𝒳 η.2.choose, add_zero] at h
    have hr := congrArg (Int.cast (R := ℝ)) h
    push_cast at hr; exact hr
  have hk_U_cast : (r_U : ℝ) * (p_U : ℝ) * (m_U : ℝ) = (K_deg : ℝ) := by exact_mod_cast hkU
  have hk_S_cast : (r_S : ℝ) * (p_S : ℝ) * (m_S : ℝ) = (K_deg : ℝ) := by exact_mod_cast hkS
  have hk_V_cast : (r_V : ℝ) * (p_V : ℝ) * (m_V : ℝ) = (K_deg : ℝ) := by exact_mod_cast hkV
  have hk_T_cast : (r_T : ℝ) * (p_T : ℝ) * (m_T : ℝ) = (K_deg : ℝ) := by exact_mod_cast hkT
  have hdiff : ((r_U : ℝ) * (p_U : ℝ) * (r_V : ℝ) * (p_V : ℝ)) *
      ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
          ((specialFiberComponentDeg K 𝒳 η.2.choose M₂ : ℝ) * φ₁ (pOf η) -
           (specialFiberComponentDeg K 𝒳 η.2.choose M₁ : ℝ) * φ₂ (pOf η)) = 0 := by
    have hsub := sub_eq_zero.mpr hlog_eq.symm
    rw [Finset.mul_sum, ← hsub]
    simp only [Finset.mul_sum, mul_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [hdeg_U η, hdeg_S η, hdeg_V η, hdeg_T η]
    linear_combination
      -(specialFiberComponentDeg K 𝒳 η.2.choose A : ℝ) *
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
        ((r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η)) * hk_V_cast +
      (specialFiberComponentDeg K 𝒳 η.2.choose A : ℝ) *
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
        ((r_V : ℝ) * (p_V : ℝ) * φ₂ (pOf η)) * hk_U_cast +
      (specialFiberComponentDeg K 𝒳 η.2.choose A : ℝ) *
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
        ((r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η) - (r_V : ℝ) * (p_V : ℝ) * φ₂ (pOf η)) * hk_S_cast +
      (specialFiberComponentDeg K 𝒳 η.2.choose A : ℝ) *
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
        ((r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η)) * hk_T_cast -
      (specialFiberComponentDeg K 𝒳 η.2.choose A : ℝ) *
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
        ((r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η)) * hk_S_cast
  have hpos_coeff : (0 : ℝ) < (r_U : ℝ) * (p_U : ℝ) * (r_V : ℝ) * (p_V : ℝ) := by positivity
  exact (mul_eq_zero.mp hdiff).resolve_left hpos_coeff.ne'

/-- **Weil Reciprocity Logarithmic Identity** on a branch-separated projective regular curve
model `(𝒳, j)`: for two model-induced relative potentials `φ₁, φ₂` induced by `(M₁, e₁)` and
`(M₂, e₂)`,
`∑ η, mult(η) * (deg(M₂, V_η) * φ₁(pOf η) - deg(M₁, V_η) * φ₂(pOf η)) = 0`. -/
theorem weil_log_identity {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsRegular X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (hsep : ∀ η' ∈ topSpecialFiberPoints K 𝒳, ∀ p q : X.BerkovichAnalytification K,
      reductionCenter h𝒳 p = η' → reductionCenter h𝒳 q = η' → p = q)
    (A M₁ M₂ : InvertibleSheaf 𝒳) (hA : (LineBundleClass.mk A).IsAmple)
    {L_A : InvertibleSheaf X}
    {e_A : (InvertibleSheaf.pullback j).obj A ≅ L_A} {m_A : ContinuousMetric K L_A}
    (hm_A : IsInducedByModel h𝒳 A e_A m_A)
    (e₁ : (InvertibleSheaf.pullback j).obj M₁ ≅ InvertibleSheaf.trivial X)
    (e₂ : (InvertibleSheaf.pullback j).obj M₂ ≅ InvertibleSheaf.trivial X)
    (φ₁ φ₂ : C(X.BerkovichAnalytification K, ℝ))
    (hm₁ : IsInducedByModel h𝒳 M₁ e₁ ((ContinuousMetric.trivialMetric K X).twist φ₁))
    (hm₂ : IsInducedByModel h𝒳 M₂ e₂ ((ContinuousMetric.trivialMetric K X).twist φ₂)) :
    let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
    let _ : Fintype (topSpecialFiberPoints K 𝒳) :=
      (finite_topSpecialFiberPoints h𝒳 hdim).fintype
    ∃ pOf : topSpecialFiberPoints K 𝒳 → X.BerkovichAnalytification K,
      (∀ η, (pOf η).point = genericPoint X ∧ reductionCenter h𝒳 (pOf η) = η.1) ∧
      ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℕ) : ℝ) *
          ((specialFiberComponentDeg K 𝒳 η.2.choose M₂ : ℝ) * φ₁ (pOf η) -
           (specialFiberComponentDeg K 𝒳 η.2.choose M₁ : ℝ) * φ₂ (pOf η)) = 0 := by
  classical
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have _ : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
  have _ : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of K))).mp inferInstance
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let _ : Fintype (topSpecialFiberPoints K 𝒳) := (finite_topSpecialFiberPoints h𝒳 hdim).fintype
  obtain ⟨pOf, Z_bad, hpOf_spec, hZ_cl, hZ_inter, hconst⟩ :=
    exists_finite_closed_const_relPotential h𝒳 hdim hsep M₁ M₂ e₁ e₂ φ₁ φ₂ hm₁ hm₂
  -- Step 1: Four sequential pairs (U, S, V, T) avoiding Ms(𝒳), Z_bad, and previous zero loci
  obtain ⟨m_U, p_U, hm_U, hp_U, hm_U_ample, u₀, u₁, hu_ms, hu_Z, hcov_U⟩ :=
    exists_separated_basepointFree_pair_both_avoiding h𝒳 hdim A M₁ hA Z_bad hZ_cl
  let N_U := InvertibleSheaf.npow (InvertibleSheaf.tensorPowLeft A M₁ m_U) p_U
  obtain ⟨Z_U₀, hZU₀_cl, hZU₀_mem⟩ :=
    finite_closed_zeroLocus_of_avoiding h𝒳 hdim N_U u₀ (fun ξ h1 h2 ↦ (hu_ms ξ h1 h2).1)
  obtain ⟨Z_U₁, hZU₁_cl, hZU₁_mem⟩ :=
    finite_closed_zeroLocus_of_avoiding h𝒳 hdim N_U u₁ (fun ξ h1 h2 ↦ (hu_ms ξ h1 h2).2)
  let Z_S := Z_bad ∪ Z_U₀ ∪ Z_U₁
  have hZS_cl : ∀ z ∈ Z_S, IsClosed ({z} : Set 𝒳) := by
    intro z hz
    simp only [Z_S, Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz
    · exact hZ_cl z hz
    · exact hZU₀_cl z hz
    · exact hZU₁_cl z hz
  obtain ⟨m_S, p_S, hm_S, hp_S, hm_S_ample, s₀, s₁, hs_ms, hs_Z, hcov_S⟩ :=
    exists_separated_basepointFree_pair_both_avoiding h𝒳 hdim A (InvertibleSheaf.trivial 𝒳)
      hA Z_S hZS_cl
  let N_S := InvertibleSheaf.npow (InvertibleSheaf.tensorPowLeft A (InvertibleSheaf.trivial 𝒳) m_S)
    p_S
  obtain ⟨Z_S₀, hZS₀_cl, hZS₀_mem⟩ :=
    finite_closed_zeroLocus_of_avoiding h𝒳 hdim N_S s₀ (fun ξ h1 h2 ↦ (hs_ms ξ h1 h2).1)
  obtain ⟨Z_S₁, hZS₁_cl, hZS₁_mem⟩ :=
    finite_closed_zeroLocus_of_avoiding h𝒳 hdim N_S s₁ (fun ξ h1 h2 ↦ (hs_ms ξ h1 h2).2)
  let Z_V := Z_S ∪ Z_S₀ ∪ Z_S₁
  have hZV_cl : ∀ z ∈ Z_V, IsClosed ({z} : Set 𝒳) := by
    intro z hz
    simp only [Z_V, Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz
    · exact hZS_cl z hz
    · exact hZS₀_cl z hz
    · exact hZS₁_cl z hz
  obtain ⟨m_V, p_V, hm_V, hp_V, hm_V_ample, v₀, v₁, hv_ms, hv_Z, hcov_V⟩ :=
    exists_separated_basepointFree_pair_both_avoiding h𝒳 hdim A M₂ hA Z_V hZV_cl
  let N_V := InvertibleSheaf.npow (InvertibleSheaf.tensorPowLeft A M₂ m_V) p_V
  obtain ⟨Z_V₀, hZV₀_cl, hZV₀_mem⟩ :=
    finite_closed_zeroLocus_of_avoiding h𝒳 hdim N_V v₀ (fun ξ h1 h2 ↦ (hv_ms ξ h1 h2).1)
  obtain ⟨Z_V₁, hZV₁_cl, hZV₁_mem⟩ :=
    finite_closed_zeroLocus_of_avoiding h𝒳 hdim N_V v₁ (fun ξ h1 h2 ↦ (hv_ms ξ h1 h2).2)
  let Z_T := Z_V ∪ Z_V₀ ∪ Z_V₁
  have hZT_cl : ∀ z ∈ Z_T, IsClosed ({z} : Set 𝒳) := by
    intro z hz
    simp only [Z_T, Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz
    · exact hZV_cl z hz
    · exact hZV₀_cl z hz
    · exact hZV₁_cl z hz
  obtain ⟨m_T, p_T, hm_T, hp_T, hm_T_ample, t₀, t₁, ht_ms, ht_Z, hcov_T⟩ :=
    exists_separated_basepointFree_pair_both_avoiding h𝒳 hdim A (InvertibleSheaf.trivial 𝒳)
      hA Z_T hZT_cl
  let N_T := InvertibleSheaf.npow (InvertibleSheaf.tensorPowLeft A (InvertibleSheaf.trivial 𝒳) m_T)
    p_T
  -- Step 2: Common degree K_deg and line bundle L := L_A^{⊗ K_deg}
  let k_U := m_U * p_U
  let k_S := m_S * p_S
  let k_V := m_V * p_V
  let k_T := m_T * p_T
  have hkU_pos : 1 ≤ k_U := Nat.mul_pos hm_U hp_U
  have hkS_pos : 1 ≤ k_S := Nat.mul_pos hm_S hp_S
  have hkV_pos : 1 ≤ k_V := Nat.mul_pos hm_V hp_V
  have hkT_pos : 1 ≤ k_T := Nat.mul_pos hm_T hp_T
  let r_U := k_S * k_V * k_T
  let r_S := k_U * k_V * k_T
  let r_V := k_U * k_S * k_T
  let r_T := k_U * k_S * k_V
  have hrU_pos : 1 ≤ r_U := Nat.mul_pos (Nat.mul_pos hkS_pos hkV_pos) hkT_pos
  have hrS_pos : 1 ≤ r_S := Nat.mul_pos (Nat.mul_pos hkU_pos hkV_pos) hkT_pos
  have hrV_pos : 1 ≤ r_V := Nat.mul_pos (Nat.mul_pos hkU_pos hkS_pos) hkT_pos
  have hrT_pos : 1 ≤ r_T := Nat.mul_pos (Nat.mul_pos hkU_pos hkS_pos) hkV_pos
  let K_deg := k_U * k_S * k_V * k_T
  have hK_pos : 0 < K_deg := by
    dsimp only [K_deg]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hkU_pos hkS_pos) hkV_pos) hkT_pos
  have h_U : k_U * r_U = K_deg := by dsimp only [K_deg, r_U]; ring
  have h_S : k_S * r_S = K_deg := by dsimp only [K_deg, r_S]; ring
  have h_V : k_V * r_V = K_deg := by dsimp only [K_deg, r_V]; ring
  have h_T : k_T * r_T = K_deg := by dsimp only [K_deg, r_T]; ring
  let L : InvertibleSheaf X := L_A.npow K_deg
  let m_triv := ContinuousMetric.trivialMetric K X
  obtain ⟨e_triv, hm_triv0⟩ := IsInducedByModel.trivialMetric (X := X) h𝒳
  have hm_triv : IsInducedByModel h𝒳 (InvertibleSheaf.trivial 𝒳) e_triv
      (m_triv.twist 0) := by
    rwa [ContinuousMetric.twist_zero]
  obtain ⟨e_NU, hm_NU⟩ := exists_iso_twist_tensorPowLeft_npow h𝒳 hm_A hm₁ m_U p_U
  obtain ⟨e_NS, hm_NS⟩ := exists_iso_twist_tensorPowLeft_npow h𝒳 hm_A hm_triv m_S p_S
  obtain ⟨e_NV, hm_NV⟩ := exists_iso_twist_tensorPowLeft_npow h𝒳 hm_A hm₂ m_V p_V
  obtain ⟨e_NT, hm_NT⟩ := exists_iso_twist_tensorPowLeft_npow h𝒳 hm_A hm_triv m_T p_T
  rw [smul_zero] at hm_NS hm_NT
  let ep_U := pullbackNpowIso j N_U r_U
  let ep_S := pullbackNpowIso j N_S r_S
  let ep_V := pullbackNpowIso j N_V r_V
  let ep_T := pullbackNpowIso j N_T r_T
  have hep_U := pullbackNpowIso_hom_pullbackSectionsLE_tensorPowSection j N_U r_U
  have hep_S := pullbackNpowIso_hom_pullbackSectionsLE_tensorPowSection j N_S r_S
  have hep_V := pullbackNpowIso_hom_pullbackSectionsLE_tensorPowSection j N_V r_V
  have hep_T := pullbackNpowIso_hom_pullbackSectionsLE_tensorPowSection j N_T r_T
  let e_U_L : (InvertibleSheaf.pullback j).obj (N_U.npow r_U) ≅ L :=
    ep_U ≪≫ powCongrIso' e_NU r_U ≪≫ powMulIso L_A k_U r_U ≪≫ eqToIso (congrArg L_A.npow h_U)
  let e_S_L : (InvertibleSheaf.pullback j).obj (N_S.npow r_S) ≅ L :=
    ep_S ≪≫ powCongrIso' e_NS r_S ≪≫ powMulIso L_A k_S r_S ≪≫ eqToIso (congrArg L_A.npow h_S)
  let e_V_L : (InvertibleSheaf.pullback j).obj (N_V.npow r_V) ≅ L :=
    ep_V ≪≫ powCongrIso' e_NV r_V ≪≫ powMulIso L_A k_V r_V ≪≫ eqToIso (congrArg L_A.npow h_V)
  let e_T_L : (InvertibleSheaf.pullback j).obj (N_T.npow r_T) ≅ L :=
    ep_T ≪≫ powCongrIso' e_NT r_T ≪≫ powMulIso L_A k_T r_T ≪≫ eqToIso (congrArg L_A.npow h_T)
  let mkSec : ∀ {N : InvertibleSheaf 𝒳} {r : ℕ}
      (e : (InvertibleSheaf.pullback j).obj (N.npow r) ≅ L), Γ(N.obj, ⊤) → Γ(L.obj, ⊤) :=
    fun {N} {r} e s ↦ e.hom.hom.app ⊤ (j.pullbackSectionsLE (N.npow r).obj ⊤ ⊤ le_top
      (tensorPowSection N r ⊤ s))
  let u₀_L : Γ(L.obj, ⊤) := mkSec e_U_L u₀
  let s₀_L : Γ(L.obj, ⊤) := mkSec e_S_L s₀
  let v₀_L : Γ(L.obj, ⊤) := mkSec e_V_L v₀
  let t₀_L : Γ(L.obj, ⊤) := mkSec e_T_L t₀
  -- Helper: norm of `mkSec` at points avoiding the zero locus of `s`
  let mK : ContinuousMetric K L := m_A.pow K_deg
  have hnorm_sec : ∀ {N : InvertibleSheaf 𝒳} {k r : ℕ}
      {eN : (InvertibleSheaf.pullback j).obj N ≅ L_A.npow k}
      {ψ_c : C(X.BerkovichAnalytification K, ℝ)}
      (_ : IsInducedByModel h𝒳 N eN ((m_A.pow k).twist ψ_c))
      {ep : (InvertibleSheaf.pullback j).obj (N.npow r) ≅
        ((InvertibleSheaf.pullback j).obj N).npow r}
      (_ : ∀ s : Γ(N.obj, ⊤),
        ep.hom.hom.app ⊤ (j.pullbackSectionsLE (N.npow r).obj ⊤ ⊤ le_top
          (tensorPowSection N r ⊤ s)) =
          tensorPowSection ((InvertibleSheaf.pullback j).obj N) r ⊤
            (j.pullbackSectionsLE N.obj ⊤ ⊤ le_top s))
      (hmul : k * r = K_deg) (s : Γ(N.obj, ⊤)) (q : X.BerkovichAnalytification K)
      (_ : reductionCenter h𝒳 q ∈ N.obj.nonvanishingLocus s),
      let eL : (InvertibleSheaf.pullback j).obj (N.npow r) ≅ L :=
        ep ≪≫ powCongrIso' eN r ≪≫ powMulIso L_A k r ≪≫ eqToIso (congrArg L_A.npow hmul)
      mK.norm ⊤ (mkSec eL s) q = Real.exp ((r : ℝ) * ψ_c q) := by
    intro N k r eN ψ_c hmN ep hep hmul s q hq eL
    have hnorm1 := isInducedByModel_global_norm hmN s hq
    rw [ContinuousMetric.twist_norm] at hnorm1
    let s_k : Γ((L_A.npow k).obj, ⊤) :=
      eN.hom.hom.app ⊤ (j.pullbackSectionsLE N.obj ⊤ ⊤ le_top s)
    have hnorm_sk : (m_A.pow k).norm ⊤ s_k q = Real.exp (ψ_c q) := by
      have h1 : (m_A.pow k).norm ⊤ s_k q * Real.exp (-ψ_c q) = 1 := by
        rw [mul_comm]; exact hnorm1
      have h2 := eq_div_of_mul_eq (Real.exp_pos (-ψ_c q)).ne' h1
      rwa [one_div, ← Real.exp_neg, neg_neg] at h2
    have hsec_eq : mkSec eL s = (eqToIso (congrArg L_A.npow hmul)).hom.hom.app ⊤
        ((powMulIso L_A k r).hom.hom.app ⊤ (tensorPowSection (L_A.npow k) r ⊤ s_k)) := by
      dsimp only [mkSec, eL, s_k]
      change (eqToIso (congrArg L_A.npow hmul)).hom.hom.app ⊤
          ((powMulIso L_A k r).hom.hom.app ⊤ ((powCongrIso' eN r).hom.hom.app ⊤
            (ep.hom.hom.app ⊤ (j.pullbackSectionsLE (N.npow r).obj ⊤ ⊤ le_top
              (tensorPowSection N r ⊤ s))))) = _
      rw [hep s]
      congr 2
      exact powCongrIso'_hom_tensorPowSection eN ⊤ (j.pullbackSectionsLE N.obj ⊤ ⊤ le_top s) r
    dsimp only [mK]
    rw [hsec_eq, eqToIso_npow_norm m_A hmul,
      norm_pow_tensorPowSection_powMulIso _ _ _ _ _ q trivial,
      hnorm_sk, ← Real.exp_nat_mul, mul_comm]
  -- Helper: nonvanishing locus of `mkSec`
  have hloc_sec : ∀ {N : InvertibleSheaf 𝒳} {r : ℕ} (hr : 1 ≤ r)
      (eL : (InvertibleSheaf.pullback j).obj (N.npow r) ≅ L) (s : Γ(N.obj, ⊤)),
      L.obj.nonvanishingLocus (mkSec eL s) = j ⁻¹ᵁ N.obj.nonvanishingLocus s := by
    intro N r hr eL s
    let eMod : ((InvertibleSheaf.pullback j).obj (N.npow r)).obj ≅ L.obj :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso eL
    have h1 : L.obj.nonvanishingLocus (mkSec eL s) =
        ((InvertibleSheaf.pullback j).obj (N.npow r)).obj.nonvanishingLocus
          (j.pullbackSectionsLE (N.npow r).obj ⊤ ⊤ le_top (tensorPowSection N r ⊤ s)) :=
      Scheme.Modules.nonvanishingLocus_hom_app eMod _
    rw [h1, InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j (N.npow r) ⊤ ⊤ le_top,
      top_inf_eq, nonvanishingLocus_tensorPowSection_of_pos N hr]
  -- Special-fiber disjointness of (u₀, s₀, v₀, t₀)
  have hdisj_us : ∀ z : 𝒳, (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R →
      z ∈ N_U.obj.nonvanishingLocus u₀ ∨ z ∈ N_S.obj.nonvanishingLocus s₀ := by
    intro z hzs
    by_cases h : z ∈ N_U.obj.nonvanishingLocus u₀
    · exact Or.inl h
    · right
      refine (hs_Z z ?_).1
      simp only [Z_S, Finset.mem_union]
      exact Or.inl (Or.inr (hZU₀_mem z hzs h))
  have hdisj_uv : ∀ z : 𝒳, (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R →
      z ∈ N_U.obj.nonvanishingLocus u₀ ∨ z ∈ N_V.obj.nonvanishingLocus v₀ := by
    intro z hzs
    by_cases h : z ∈ N_U.obj.nonvanishingLocus u₀
    · exact Or.inl h
    · right
      refine (hv_Z z ?_).1
      simp only [Z_V, Z_S, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr (hZU₀_mem z hzs h))))
  have hdisj_sv : ∀ z : 𝒳, (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R →
      z ∈ N_S.obj.nonvanishingLocus s₀ ∨ z ∈ N_V.obj.nonvanishingLocus v₀ := by
    intro z hzs
    by_cases h : z ∈ N_S.obj.nonvanishingLocus s₀
    · exact Or.inl h
    · right
      refine (hv_Z z ?_).1
      simp only [Z_V, Finset.mem_union]
      exact Or.inl (Or.inr (hZS₀_mem z hzs h))
  have hdisj_ut : ∀ z : 𝒳, (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R →
      z ∈ N_U.obj.nonvanishingLocus u₀ ∨ z ∈ N_T.obj.nonvanishingLocus t₀ := by
    intro z hzs
    by_cases h : z ∈ N_U.obj.nonvanishingLocus u₀
    · exact Or.inl h
    · right
      refine (ht_Z z ?_).1
      simp only [Z_T, Z_V, Z_S, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hZU₀_mem z hzs h))))))
  have hdisj_st : ∀ z : 𝒳, (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R →
      z ∈ N_S.obj.nonvanishingLocus s₀ ∨ z ∈ N_T.obj.nonvanishingLocus t₀ := by
    intro z hzs
    by_cases h : z ∈ N_S.obj.nonvanishingLocus s₀
    · exact Or.inl h
    · right
      refine (ht_Z z ?_).1
      simp only [Z_T, Z_V, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr (hZS₀_mem z hzs h))))
  have hdisj_vt : ∀ z : 𝒳, (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R →
      z ∈ N_V.obj.nonvanishingLocus v₀ ∨ z ∈ N_T.obj.nonvanishingLocus t₀ := by
    intro z hzs
    by_cases h : z ∈ N_V.obj.nonvanishingLocus v₀
    · exact Or.inl h
    · right
      refine (ht_Z z ?_).1
      simp only [Z_T, Finset.mem_union]
      exact Or.inl (Or.inr (hZV₀_mem z hzs h))
  -- Covering equations on X
  have hcov_us : L.obj.nonvanishingLocus u₀_L ⊔ L.obj.nonvanishingLocus s₀_L = ⊤ :=
    nonvanishingLocus_sup_eq_top_of_specialFiber_disjoint h𝒳 hrU_pos hrS_pos e_U_L e_S_L u₀ s₀
      hdisj_us
  have hcov_su : L.obj.nonvanishingLocus s₀_L ⊔ L.obj.nonvanishingLocus u₀_L = ⊤ := by
    rw [sup_comm, hcov_us]
  have hcov_uv : L.obj.nonvanishingLocus u₀_L ⊔ L.obj.nonvanishingLocus v₀_L = ⊤ :=
    nonvanishingLocus_sup_eq_top_of_specialFiber_disjoint h𝒳 hrU_pos hrV_pos e_U_L e_V_L u₀ v₀
      hdisj_uv
  have hcov_vu : L.obj.nonvanishingLocus v₀_L ⊔ L.obj.nonvanishingLocus u₀_L = ⊤ := by
    rw [sup_comm, hcov_uv]
  have hcov_sv : L.obj.nonvanishingLocus s₀_L ⊔ L.obj.nonvanishingLocus v₀_L = ⊤ :=
    nonvanishingLocus_sup_eq_top_of_specialFiber_disjoint h𝒳 hrS_pos hrV_pos e_S_L e_V_L s₀ v₀
      hdisj_sv
  have hcov_ut : L.obj.nonvanishingLocus u₀_L ⊔ L.obj.nonvanishingLocus t₀_L = ⊤ :=
    nonvanishingLocus_sup_eq_top_of_specialFiber_disjoint h𝒳 hrU_pos hrT_pos e_U_L e_T_L u₀ t₀
      hdisj_ut
  have hcov_tu : L.obj.nonvanishingLocus t₀_L ⊔ L.obj.nonvanishingLocus u₀_L = ⊤ := by
    rw [sup_comm, hcov_ut]
  have hcov_st : L.obj.nonvanishingLocus s₀_L ⊔ L.obj.nonvanishingLocus t₀_L = ⊤ :=
    nonvanishingLocus_sup_eq_top_of_specialFiber_disjoint h𝒳 hrS_pos hrT_pos e_S_L e_T_L s₀ t₀
      hdisj_st
  have hcov_vt : L.obj.nonvanishingLocus v₀_L ⊔ L.obj.nonvanishingLocus t₀_L = ⊤ :=
    nonvanishingLocus_sup_eq_top_of_specialFiber_disjoint h𝒳 hrV_pos hrT_pos e_V_L e_T_L v₀ t₀
      hdisj_vt
  -- Generic-point nonvanishing, ampleness, and non-triviality
  have hgen_X_mem : ∀ {N : InvertibleSheaf 𝒳} {r : ℕ} (hr : 1 ≤ r)
      (eL : (InvertibleSheaf.pullback j).obj (N.npow r) ≅ L) (s : Γ(N.obj, ⊤))
      (_ : ∀ ξ : 𝒳, (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R →
        Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ →
        ξ ∈ N.obj.nonvanishingLocus s),
      genericPoint X ∈ L.obj.nonvanishingLocus (mkSec eL s) := by
    intro N r hr eL s hs_ms
    rw [hloc_sec hr eL s]
    have hX_ne : Nonempty X := ⟨genericPoint X⟩
    have hj_dom : IsDominant j := ⟨by
      change Dense (Set.range j)
      rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
      intro z
      have hgen_in : genericPoint 𝒳 ∈ Set.range j :=
        ((genericPoint_spec 𝒳).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
          ⟨j (genericPoint X), trivial, ⟨genericPoint X, rfl⟩⟩
      exact closure_mono (Set.singleton_subset_iff.mpr hgen_in)
        ((genericPoint_spec 𝒳).symm ▸ Set.mem_univ z)⟩
    change j (genericPoint X) ∈ N.obj.nonvanishingLocus s
    rw [j.genericPoint_eq_of_isDominant]
    have hsp_ex : ∃ ξ : 𝒳, (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R ∧
        Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ := by
      have hsp_ne : ∃ z : 𝒳, (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R := by
        by_contra! hno
        have hbot : (⊥ : 𝒳.Opens) = ⊤ :=
          opens_eq_top_of_specialFiber_subset fun z hz ↦ absurd hz (hno z)
        have hgen : genericPoint 𝒳 ∈ (⊥ : 𝒳.Opens) := hbot.symm ▸ trivial
        exact hgen
      obtain ⟨z, hz_sp⟩ := hsp_ne
      obtain ⟨ξ, hξs, hξm, _⟩ := exists_maximal_specialFiber_specializes K 𝒳 hz_sp
      exact ⟨ξ, hξs, hξm⟩
    obtain ⟨ξ, hξs, hξm⟩ := hsp_ex
    exact ((genericPoint_spec 𝒳).mem_open_set_iff (N.obj.nonvanishingLocus s).isOpen).mpr
      ⟨ξ, trivial, hs_ms ξ hξs hξm⟩
  have hL_ample : (LineBundleClass.mk L).IsAmple := by
    have hLA : (LineBundleClass.mk L_A).IsAmple := by
      have hmk : LineBundleClass.mk L_A = LineBundleClass.mk ((InvertibleSheaf.pullback j).obj A) :=
        LineBundleClass.mk_eq_mk_iff.mpr
          ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e_A.symm⟩
      rw [hmk, ← LineBundleClass.pullback_mk]
      exact hA.pullback_of_isOpenImmersion j
    have hmkL : LineBundleClass.mk L = LineBundleClass.mk L_A ^ K_deg :=
      InvertibleSheaf.mk_npow L_A K_deg
    rw [hmkL]
    exact hLA.pow hK_pos
  have hu₀_ne_pair := section_ne_zero_and_locus_ne_top_of_ample hdim hL_ample u₀_L
    (hgen_X_mem hrU_pos e_U_L u₀ (fun ξ h1 h2 ↦ (hu_ms ξ h1 h2).1))
  have hs₀_ne_pair := section_ne_zero_and_locus_ne_top_of_ample hdim hL_ample s₀_L
    (hgen_X_mem hrS_pos e_S_L s₀ (fun ξ h1 h2 ↦ (hs_ms ξ h1 h2).1))
  have hv₀_ne_pair := section_ne_zero_and_locus_ne_top_of_ample hdim hL_ample v₀_L
    (hgen_X_mem hrV_pos e_V_L v₀ (fun ξ h1 h2 ↦ (hv_ms ξ h1 h2).1))
  have ht₀_ne_pair := section_ne_zero_and_locus_ne_top_of_ample hdim hL_ample t₀_L
    (hgen_X_mem hrT_pos e_T_L t₀ (fun ξ h1 h2 ↦ (ht_ms ξ h1 h2).1))
  -- Apply `scheme_weil_reciprocity` with `m := 1`
  let a := L.npowSection 1 ⊤ v₀_L
  let b := L.npowSection 1 ⊤ t₀_L
  have hloc_a : (L.npow 1).obj.nonvanishingLocus a = L.obj.nonvanishingLocus v₀_L :=
    InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L Nat.one_pos ⊤ v₀_L
  have hloc_b : (L.npow 1).obj.nonvanishingLocus b = L.obj.nonvanishingLocus t₀_L :=
    InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L Nat.one_pos ⊤ t₀_L
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have hgen := hgen_X_mem hrV_pos e_V_L v₀ (fun ξ h1 h2 ↦ (hv_ms ξ h1 h2).1)
    rw [← hloc_a, h0, Scheme.Modules.nonvanishingLocus_zero] at hgen
    exact hgen
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have hgen := hgen_X_mem hrT_pos e_T_L t₀ (fun ξ h1 h2 ↦ (ht_ms ξ h1 h2).1)
    rw [← hloc_b, h0, Scheme.Modules.nonvanishingLocus_zero] at hgen
    exact hgen
  have ha_cov₀ : L.obj.nonvanishingLocus u₀_L ⊔ (L.npow 1).obj.nonvanishingLocus a = ⊤ := by
    rw [hloc_a]; exact hcov_uv
  have ha_cov₁ : L.obj.nonvanishingLocus s₀_L ⊔ (L.npow 1).obj.nonvanishingLocus a = ⊤ := by
    rw [hloc_a]; exact hcov_sv
  have hb_cov₀ : L.obj.nonvanishingLocus u₀_L ⊔ (L.npow 1).obj.nonvanishingLocus b = ⊤ := by
    rw [hloc_b]; exact hcov_ut
  have hb_cov₁ : L.obj.nonvanishingLocus s₀_L ⊔ (L.npow 1).obj.nonvanishingLocus b = ⊤ := by
    rw [hloc_b]; exact hcov_st
  obtain ⟨hfin_J₀, hfin_J₁, hfin_Ia₀, hfin_Ib₀, hweil_alg⟩ :=
    scheme_weil_reciprocity hdim L u₀_L s₀_L hcov_us hu₀_ne_pair.1 hu₀_ne_pair.2
      Nat.one_pos a b ha_ne hb_ne ha_cov₀ ha_cov₁ hb_cov₀ hb_cov₁
  -- Affine open properties for the four charts
  have hU₀_aff : IsAffineOpen (L.obj.nonvanishingLocus u₀_L) :=
    isAffineOpen_nonvanishingLocus_of_pair hdim L u₀_L s₀_L hcov_us
      hu₀_ne_pair.1 hu₀_ne_pair.2 0
  have hS₀_aff : IsAffineOpen (L.obj.nonvanishingLocus s₀_L) :=
    isAffineOpen_nonvanishingLocus_of_pair hdim L u₀_L s₀_L hcov_us
      hu₀_ne_pair.1 hu₀_ne_pair.2 1
  have hV₀_aff : IsAffineOpen (L.obj.nonvanishingLocus v₀_L) :=
    isAffineOpen_nonvanishingLocus_of_pair hdim L v₀_L u₀_L hcov_vu
      hv₀_ne_pair.1 hv₀_ne_pair.2 0
  have hT₀_aff : IsAffineOpen (L.obj.nonvanishingLocus t₀_L) :=
    isAffineOpen_nonvanishingLocus_of_pair hdim L t₀_L u₀_L hcov_tu
      ht₀_ne_pair.1 ht₀_ne_pair.2 0
  -- Helper: IsUnit of sectionRatio in quotient
  have hunit_of : ∀ {u_L t_L g_L : Γ(L.obj, ⊤)},
      IsAffineOpen (L.obj.nonvanishingLocus u_L) →
      L.obj.nonvanishingLocus t_L ⊔ L.obj.nonvanishingLocus g_L = ⊤ →
      IsUnit (Ideal.Quotient.mk (Ideal.span {InvertibleSheaf.sectionRatio L u_L t_L le_rfl})
        (InvertibleSheaf.sectionRatio L u_L g_L le_rfl)) := by
    intro u_L t_L g_L haff hsup
    refine isUnit_quot_of_nonvanishing_sup haff ?_
    rw [InvertibleSheaf.basicOpen_sectionRatio, InvertibleSheaf.basicOpen_sectionRatio,
      ← inf_sup_left, hsup, inf_top_eq]
  -- Also rewrite `a₀, b₀, a₁, b₁` in `hweil_alg` via `sectionRatio_npowSection_one`
  let hm₀ := (InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L Nat.one_pos ⊤ u₀_L).ge
  let hm₁ := (InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L Nat.one_pos ⊤ s₀_L).ge
  have ha₀_eq : InvertibleSheaf.sectionRatio (L.npow 1) (L.npowSection 1 ⊤ u₀_L) a hm₀ =
      InvertibleSheaf.sectionRatio L u₀_L v₀_L le_rfl :=
    sectionRatio_npowSection_one L u₀_L v₀_L hm₀
  have hb₀_eq : InvertibleSheaf.sectionRatio (L.npow 1) (L.npowSection 1 ⊤ u₀_L) b hm₀ =
      InvertibleSheaf.sectionRatio L u₀_L t₀_L le_rfl :=
    sectionRatio_npowSection_one L u₀_L t₀_L hm₀
  have ha₁_eq : InvertibleSheaf.sectionRatio (L.npow 1) (L.npowSection 1 ⊤ s₀_L) a hm₁ =
      InvertibleSheaf.sectionRatio L s₀_L v₀_L le_rfl :=
    sectionRatio_npowSection_one L s₀_L v₀_L hm₁
  have hb₁_eq : InvertibleSheaf.sectionRatio (L.npow 1) (L.npowSection 1 ⊤ s₀_L) b hm₁ =
      InvertibleSheaf.sectionRatio L s₀_L t₀_L le_rfl :=
    sectionRatio_npowSection_one L s₀_L t₀_L hm₁
  have hu_J₀_a₀ : IsUnit (Ideal.Quotient.mk
      (Ideal.span {InvertibleSheaf.sectionRatio L u₀_L s₀_L le_rfl})
      (InvertibleSheaf.sectionRatio L u₀_L v₀_L le_rfl)) := hunit_of hU₀_aff hcov_sv
  have hu_J₁_b₁ : IsUnit (Ideal.Quotient.mk
      (Ideal.span {InvertibleSheaf.sectionRatio L s₀_L u₀_L le_rfl})
      (InvertibleSheaf.sectionRatio L s₀_L t₀_L le_rfl)) := hunit_of hS₀_aff hcov_ut
  have hu_Ib₀_t₀ : IsUnit (Ideal.Quotient.mk
      (Ideal.span {InvertibleSheaf.sectionRatio L u₀_L t₀_L le_rfl})
      (InvertibleSheaf.sectionRatio L u₀_L s₀_L le_rfl)) :=
    hunit_of hU₀_aff (by rw [sup_comm]; exact hcov_st)
  have hu_J₀_b₀ : IsUnit (Ideal.Quotient.mk
      (Ideal.span {InvertibleSheaf.sectionRatio L u₀_L s₀_L le_rfl})
      (InvertibleSheaf.sectionRatio L u₀_L t₀_L le_rfl)) := hunit_of hU₀_aff hcov_st
  have hu_J₁_a₁ : IsUnit (Ideal.Quotient.mk
      (Ideal.span {InvertibleSheaf.sectionRatio L s₀_L u₀_L le_rfl})
      (InvertibleSheaf.sectionRatio L s₀_L v₀_L le_rfl)) := hunit_of hS₀_aff hcov_uv
  have hu_Ia₀_t₀ : IsUnit (Ideal.Quotient.mk
      (Ideal.span {InvertibleSheaf.sectionRatio L u₀_L v₀_L le_rfl})
      (InvertibleSheaf.sectionRatio L u₀_L s₀_L le_rfl)) :=
    hunit_of hU₀_aff (by rw [sup_comm]; exact hcov_sv)
  -- Apply `neg_log_norm_det_of_pair` to the 6 determinants
  have hd_J₀_a₀ := neg_log_norm_det_of_pair h𝒳 hdim Z_bad hZ_inter N_S hm_S_ample s₀ s₁
    hs_ms (fun z hz ↦ hs_Z z (by simp [Z_S, hz])) hcov_S hrS_pos e_S_L u₀_L s₀_L rfl hcov_su
    hU₀_aff (InvertibleSheaf.sectionRatio L u₀_L v₀_L le_rfl) hu_J₀_a₀
    (fun η ↦ (r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η) - (r_V : ℝ) * (p_V : ℝ) * φ₂ (pOf η))
    (fun η q hq_not hq_red ↦ by
      have hz_not : reductionCenter h𝒳 q ∉ N_S.obj.nonvanishingLocus s₀ := fun hm ↦
        hq_not (by rw [hloc_sec hrS_pos e_S_L s₀]; exact mem_of_reductionCenter_mem h𝒳 hm)
      have hz_S₀ : reductionCenter h𝒳 q ∈ Z_S₀ :=
        hZS₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hz_not
      have hz_U : reductionCenter h𝒳 q ∈ N_U.obj.nonvanishingLocus u₀ := by
        by_contra hnu
        have hz_U₀ := hZU₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hnu
        exact hz_not (hs_Z _ (by simp [Z_S, hz_U₀])).1
      have hz_V : reductionCenter h𝒳 q ∈ N_V.obj.nonvanishingLocus v₀ :=
        (hv_Z _ (by simp [Z_V, hz_S₀])).1
      have hq_u : q.point ∈ L.obj.nonvanishingLocus u₀_L := by
        rw [hloc_sec hrU_pos e_U_L u₀]; exact mem_of_reductionCenter_mem h𝒳 hz_U
      have hnm_u := hnorm_sec hm_NU hep_U h_U u₀ q hz_U
      have hnm_v := hnorm_sec hm_NV hep_V h_V v₀ q hz_V
      have hc := hconst η q hq_red
      rw [neg_log_evalNorm_sectionRatio mK u₀_L v₀_L hq_u hnm_u hnm_v,
        ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.smul_apply, smul_eq_mul, hc.1, hc.2]
      ring)
  have hd_J₁_b₁ := neg_log_norm_det_of_pair h𝒳 hdim Z_bad hZ_inter N_U hm_U_ample u₀ u₁
    hu_ms (fun z hz ↦ hu_Z z hz) hcov_U hrU_pos e_U_L s₀_L u₀_L rfl hcov_us
    hS₀_aff (InvertibleSheaf.sectionRatio L s₀_L t₀_L le_rfl) hu_J₁_b₁
    (fun _ ↦ 0)
    (fun η q hq_not _ ↦ by
      have hz_not : reductionCenter h𝒳 q ∉ N_U.obj.nonvanishingLocus u₀ := fun hm ↦
        hq_not (by rw [hloc_sec hrU_pos e_U_L u₀]; exact mem_of_reductionCenter_mem h𝒳 hm)
      have hz_U₀ : reductionCenter h𝒳 q ∈ Z_U₀ :=
        hZU₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hz_not
      have hz_S : reductionCenter h𝒳 q ∈ N_S.obj.nonvanishingLocus s₀ :=
        (hs_Z _ (by simp [Z_S, hz_U₀])).1
      have hz_T : reductionCenter h𝒳 q ∈ N_T.obj.nonvanishingLocus t₀ :=
        (ht_Z _ (by simp [Z_T, Z_V, Z_S, hz_U₀])).1
      have hq_s : q.point ∈ L.obj.nonvanishingLocus s₀_L := by
        rw [hloc_sec hrS_pos e_S_L s₀]; exact mem_of_reductionCenter_mem h𝒳 hz_S
      have hnm_s := hnorm_sec hm_NS hep_S h_S s₀ q hz_S
      have hnm_t := hnorm_sec hm_NT hep_T h_T t₀ q hz_T
      rw [neg_log_evalNorm_sectionRatio mK s₀_L t₀_L hq_s hnm_s hnm_t]
      simp)
  have hd_Ib₀_t₀ := neg_log_norm_det_of_pair h𝒳 hdim Z_bad hZ_inter N_T hm_T_ample t₀ t₁
    ht_ms (fun z hz ↦ ht_Z z (by simp [Z_T, Z_V, Z_S, hz])) hcov_T hrT_pos e_T_L u₀_L t₀_L rfl
    hcov_tu hU₀_aff (InvertibleSheaf.sectionRatio L u₀_L s₀_L le_rfl) hu_Ib₀_t₀
    (fun η ↦ (r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η))
    (fun η q hq_not hq_red ↦ by
      have hz_not : reductionCenter h𝒳 q ∉ N_T.obj.nonvanishingLocus t₀ := fun hm ↦
        hq_not (by rw [hloc_sec hrT_pos e_T_L t₀]; exact mem_of_reductionCenter_mem h𝒳 hm)
      have hz_U : reductionCenter h𝒳 q ∈ N_U.obj.nonvanishingLocus u₀ := by
        by_contra hnu
        have hz_U₀ := hZU₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hnu
        exact hz_not (ht_Z _ (by simp [Z_T, Z_V, Z_S, hz_U₀])).1
      have hz_S : reductionCenter h𝒳 q ∈ N_S.obj.nonvanishingLocus s₀ := by
        by_contra hns
        have hz_S₀ := hZS₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hns
        exact hz_not (ht_Z _ (by simp [Z_T, Z_V, hz_S₀])).1
      have hq_u : q.point ∈ L.obj.nonvanishingLocus u₀_L := by
        rw [hloc_sec hrU_pos e_U_L u₀]; exact mem_of_reductionCenter_mem h𝒳 hz_U
      have hnm_u := hnorm_sec hm_NU hep_U h_U u₀ q hz_U
      have hnm_s := hnorm_sec hm_NS hep_S h_S s₀ q hz_S
      have hc := hconst η q hq_red
      rw [neg_log_evalNorm_sectionRatio mK u₀_L s₀_L hq_u hnm_u hnm_s,
        ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply, mul_zero, hc.1]
      ring)
  have hd_J₀_b₀ := neg_log_norm_det_of_pair h𝒳 hdim Z_bad hZ_inter N_S hm_S_ample s₀ s₁
    hs_ms (fun z hz ↦ hs_Z z (by simp [Z_S, hz])) hcov_S hrS_pos e_S_L u₀_L s₀_L rfl hcov_su
    hU₀_aff (InvertibleSheaf.sectionRatio L u₀_L t₀_L le_rfl) hu_J₀_b₀
    (fun η ↦ (r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η))
    (fun η q hq_not hq_red ↦ by
      have hz_not : reductionCenter h𝒳 q ∉ N_S.obj.nonvanishingLocus s₀ := fun hm ↦
        hq_not (by rw [hloc_sec hrS_pos e_S_L s₀]; exact mem_of_reductionCenter_mem h𝒳 hm)
      have hz_S₀ : reductionCenter h𝒳 q ∈ Z_S₀ :=
        hZS₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hz_not
      have hz_U : reductionCenter h𝒳 q ∈ N_U.obj.nonvanishingLocus u₀ := by
        by_contra hnu
        have hz_U₀ := hZU₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hnu
        exact hz_not (hs_Z _ (by simp [Z_S, hz_U₀])).1
      have hz_T : reductionCenter h𝒳 q ∈ N_T.obj.nonvanishingLocus t₀ :=
        (ht_Z _ (by simp [Z_T, Z_V, hz_S₀])).1
      have hq_u : q.point ∈ L.obj.nonvanishingLocus u₀_L := by
        rw [hloc_sec hrU_pos e_U_L u₀]; exact mem_of_reductionCenter_mem h𝒳 hz_U
      have hnm_u := hnorm_sec hm_NU hep_U h_U u₀ q hz_U
      have hnm_t := hnorm_sec hm_NT hep_T h_T t₀ q hz_T
      have hc := hconst η q hq_red
      rw [neg_log_evalNorm_sectionRatio mK u₀_L t₀_L hq_u hnm_u hnm_t,
        ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply, mul_zero, hc.1]
      ring)
  have hd_J₁_a₁ := neg_log_norm_det_of_pair h𝒳 hdim Z_bad hZ_inter N_U hm_U_ample u₀ u₁
    hu_ms (fun z hz ↦ hu_Z z hz) hcov_U hrU_pos e_U_L s₀_L u₀_L rfl hcov_us
    hS₀_aff (InvertibleSheaf.sectionRatio L s₀_L v₀_L le_rfl) hu_J₁_a₁
    (fun η ↦ -((r_V : ℝ) * (p_V : ℝ) * φ₂ (pOf η)))
    (fun η q hq_not hq_red ↦ by
      have hz_not : reductionCenter h𝒳 q ∉ N_U.obj.nonvanishingLocus u₀ := fun hm ↦
        hq_not (by rw [hloc_sec hrU_pos e_U_L u₀]; exact mem_of_reductionCenter_mem h𝒳 hm)
      have hz_U₀ : reductionCenter h𝒳 q ∈ Z_U₀ :=
        hZU₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hz_not
      have hz_S : reductionCenter h𝒳 q ∈ N_S.obj.nonvanishingLocus s₀ :=
        (hs_Z _ (by simp [Z_S, hz_U₀])).1
      have hz_V : reductionCenter h𝒳 q ∈ N_V.obj.nonvanishingLocus v₀ :=
        (hv_Z _ (by simp [Z_V, Z_S, hz_U₀])).1
      have hq_s : q.point ∈ L.obj.nonvanishingLocus s₀_L := by
        rw [hloc_sec hrS_pos e_S_L s₀]; exact mem_of_reductionCenter_mem h𝒳 hz_S
      have hnm_s := hnorm_sec hm_NS hep_S h_S s₀ q hz_S
      have hnm_v := hnorm_sec hm_NV hep_V h_V v₀ q hz_V
      have hc := hconst η q hq_red
      rw [neg_log_evalNorm_sectionRatio mK s₀_L v₀_L hq_s hnm_s hnm_v,
        ContinuousMap.zero_apply, mul_zero, ContinuousMap.smul_apply, smul_eq_mul, hc.2]
      ring)
  have hd_Ia₀_t₀ := neg_log_norm_det_of_pair h𝒳 hdim Z_bad hZ_inter N_V hm_V_ample v₀ v₁
    hv_ms (fun z hz ↦ hv_Z z (by simp [Z_V, Z_S, hz])) hcov_V hrV_pos e_V_L u₀_L v₀_L rfl
    hcov_vu hU₀_aff (InvertibleSheaf.sectionRatio L u₀_L s₀_L le_rfl) hu_Ia₀_t₀
    (fun η ↦ (r_U : ℝ) * (p_U : ℝ) * φ₁ (pOf η))
    (fun η q hq_not hq_red ↦ by
      have hz_not : reductionCenter h𝒳 q ∉ N_V.obj.nonvanishingLocus v₀ := fun hm ↦
        hq_not (by rw [hloc_sec hrV_pos e_V_L v₀]; exact mem_of_reductionCenter_mem h𝒳 hm)
      have hz_V₀ : reductionCenter h𝒳 q ∈ Z_V₀ :=
        hZV₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hz_not
      have hz_U : reductionCenter h𝒳 q ∈ N_U.obj.nonvanishingLocus u₀ := by
        by_contra hnu
        have hz_U₀ := hZU₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hnu
        exact hz_not (hv_Z _ (by simp [Z_V, Z_S, hz_U₀])).1
      have hz_S : reductionCenter h𝒳 q ∈ N_S.obj.nonvanishingLocus s₀ := by
        by_contra hns
        have hz_S₀ := hZS₀_mem _ (reductionCenter_over_eq_closedPoint h𝒳 q) hns
        exact hz_not (hv_Z _ (by simp [Z_V, hz_S₀])).1
      have hq_u : q.point ∈ L.obj.nonvanishingLocus u₀_L := by
        rw [hloc_sec hrU_pos e_U_L u₀]; exact mem_of_reductionCenter_mem h𝒳 hz_U
      have hnm_u := hnorm_sec hm_NU hep_U h_U u₀ q hz_U
      have hnm_s := hnorm_sec hm_NS hep_S h_S s₀ q hz_S
      have hc := hconst η q hq_red
      rw [neg_log_evalNorm_sectionRatio mK u₀_L s₀_L hq_u hnm_u hnm_s,
        ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply, mul_zero, hc.1]
      ring)
  -- Combine via `weil_log_identity_log_det_eq` and `weil_log_identity_combine`
  let _ : Algebra K Γ(X, L.obj.nonvanishingLocus u₀_L) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫
      (X ↘ Spec (.of K)).appLE ⊤ (L.obj.nonvanishingLocus u₀_L) le_top).hom.toAlgebra
  let _ : Algebra K Γ(X, L.obj.nonvanishingLocus s₀_L) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫
      (X ↘ Spec (.of K)).appLE ⊤ (L.obj.nonvanishingLocus s₀_L) le_top).hom.toAlgebra
  have hlog_eq := weil_log_identity_log_det_eq
    ha₀_eq hb₀_eq ha₁_eq hb₁_eq hweil_alg
    hu_J₀_a₀ hu_J₁_b₁ hu_Ib₀_t₀ hu_J₀_b₀ hu_J₁_a₁ hu_Ia₀_t₀
    hd_J₀_a₀ hd_J₁_b₁ hd_Ib₀_t₀ hd_J₀_b₀ hd_J₁_a₁ hd_Ia₀_t₀
  have hkU : r_U * p_U * m_U = K_deg := by dsimp only [K_deg, r_U, k_U, k_S, k_V, k_T]; ring
  have hkS : r_S * p_S * m_S = K_deg := by dsimp only [K_deg, r_S, k_U, k_S, k_V, k_T]; ring
  have hkV : r_V * p_V * m_V = K_deg := by dsimp only [K_deg, r_V, k_U, k_S, k_V, k_T]; ring
  have hkT : r_T * p_T * m_T = K_deg := by dsimp only [K_deg, r_T, k_U, k_S, k_V, k_T]; ring
  exact ⟨pOf, hpOf_spec, weil_log_identity_combine A M₁ M₂ pOf φ₁ φ₂
    hrU_pos hp_U hrV_pos hp_V hkU hkS hkV hkT hlog_eq⟩

end WeilLogIdentity

end AlgebraicGeometry.CurveLelongMain
