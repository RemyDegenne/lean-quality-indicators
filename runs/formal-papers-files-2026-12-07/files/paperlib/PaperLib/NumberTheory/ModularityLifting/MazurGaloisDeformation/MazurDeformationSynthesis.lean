module

/-
Copyright (c) 2026 Google LLC
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.AdjointCohomology
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.AdjointTangentSpace
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.CentralizerSchur
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.ContinuousFramedLift
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.NumberFieldGalois
public import PaperLib.NumberTheory.ModularityLifting.MazurGaloisDeformation.SmallExtObstruction
public import
  PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.SchlessingerSynthesis

/-!
# Mazur's Universal Galois Deformation Rings, Presentations, and Krull Dimension Bounds

Under standard Lean axioms, this module combines Schlessinger's pro-representability and
obstruction-presentation theory (`SchlessingerHull`) with continuous profinite Galois deformation
theory (`MazurDeformation`) to establish Mazur's representability, presentation, smoothness, and
Krull dimension theorems for framed and unframed deformations of continuous residual Galois
representations, together with classical $\mathbb{Z}_p$ and $\mathbb{F}_p$ witnesses and sharpness:

1. **Universal framed deformation ring $R^{\square}(\bar{\rho})$**: cohomological dimensions
   `mazurFramedTangentDim` ($d_1^{\square}$), `mazurTangentDim` ($d_1$), and `mazurObstructionDim`
   ($d_2$), `mazurUniversalFramedRing` and `mazurUniversalFramedIso` under $\Phi_p$, reduced
   cotangent dimension $d_1^{\square}$, Pro-Yoneda uniqueness, and universal framed lifting.
2. **Unframed miniversal hull $R^{\mathrm{versal}}(\bar{\rho})$ without centralizer hypotheses**:
   `mazurVersalDeformationRing`, `mazurVersalHullNatTrans`, `IsMiniversalHull`, `IsHullMorphism`,
   reduced cotangent dimension $d_1$, and `(H4)` upgrade (`isIso_mazurVersalHullNatTrans_iff`).
3. **Mazur's universal unframed deformation ring $R(\bar{\rho})$ under scalar centralizer**:
   `mazurUniversalDeformationRing`, `mazurUniversalDeformationIso`, reduced cotangent dimension
   $d_1$, framing gap $d_1^{\square} = d_1 + (|n|^2 - 1)$, Pro-Yoneda uniqueness, framing morphism
   `mazurUniversalFramingCNLHom`, universal lifting, and specializations to matrix-spanning,
   $\mathrm{GL}_1$, surjective $\mathrm{GL}_2$, and `SRamifiedGaloisGroup`.
4. **Cohomological power-series presentations, smoothness, and DVR Krull dimension bounds**:
   $\widehat{\mathcal{C}}_{\mathcal{O}}$-presentations
   $\mathcal{O}[\![X_1, \dots, X_{d_1}]\!] / (f_1, \dots, f_{d_2})$, general Krull bounds, Mazur's
   DVR inequality $\dim R(\bar{\rho}) \ge d_1 - d_2 + 1$, and unobstructed power-series forms.
5. **Classical witnesses and hypothesis sharpness over $\mathbb{Z}_p$ and $\mathbb{F}_p$**:
   coprime Teichmüller rigidity $R(\bar{\rho}) \cong \mathbb{Z}_p$, tautological
   $\mathrm{GL}_2(\mathbb{F}_p)$ witness over $\mathbb{Z}_p$, sharpness of scalar centralizer and
   $\Phi_p$, and obstructed $\mathbb{Z}/2\mathbb{Z} \to \mathrm{GL}_1(\mathbb{F}_2)$ over
   $\mathbb{F}_2$ with $d_1 = d_2 = 1$, $R \cong \mathbb{F}_2[\![X_0]\!] / (X_0^2)$, $\dim R = 0$.

## Main declarations

* `MazurDeformation.mazurFramedTangentDim`, `MazurDeformation.mazurTangentDim`,
  `MazurDeformation.mazurObstructionDim`, `MazurDeformation.mazurUniversalFramedRing`,
  `MazurDeformation.mazurUniversalFramedIso`,
  `MazurDeformation.finrank_reducedCotangent_mazurUniversalFramedRing`,
  `MazurDeformation.contFramedTangentIso`,
  `MazurDeformation.existsUnique_cnlEquiv_mazurUniversalFramedRing`,
  `MazurDeformation.mazurUniversalFramedLift`,
  `MazurDeformation.existsUnique_cnlAlgHom_of_contFramedLift`.
* `MazurDeformation.mazurVersalDeformationRing`, `MazurDeformation.mazurVersalHullNatTrans`,
  `MazurDeformation.isMiniversalHull_mazurVersalHullNatTrans`,
  `MazurDeformation.isHullMorphism_mazurVersalHullNatTrans`,
  `MazurDeformation.finrank_reducedCotangent_mazurVersalDeformationRing`,
  `MazurDeformation.isIso_mazurVersalHullNatTrans_iff`.
* `MazurDeformation.mazurUniversalDeformationRing`, `MazurDeformation.mazurUniversalDeformationIso`,
  `MazurDeformation.finrank_reducedCotangent_mazurUniversalDeformationRing`,
  `MazurDeformation.mazurFramedTangentDim_eq_add_framing`,
  `MazurDeformation.existsUnique_cnlEquiv_mazurUniversalDeformationRing`,
  `MazurDeformation.mazurUniversalFramingCNLHom`,
  `MazurDeformation.mazurUniversalDeformationIsoOfSpanEqTop`,
  `MazurDeformation.mazurUniversalDeformationIsoFinOne`,
  `MazurDeformation.mazurUniversalDeformationIsoOfSurjectiveGL2`,
  `MazurDeformation.mazurUniversalDeformationIsoSRamified`.
* `MazurDeformation.exists_presentation_mazurVersalDeformationRing`,
  `MazurDeformation.exists_presentation_mazurUniversalDeformationRing`,
  `MazurDeformation.exists_presentation_mazurUniversalFramedRing`,
  `MazurDeformation.ringKrullDim_mazurUniversalDeformationRing_bound`,
  `MazurDeformation.mazur_dvr_krullDim_inequality`,
  `MazurDeformation.mazur_dvr_krullDim_inequality_framed`,
  `MazurDeformation.mazurUniversalDeformationUnobstructedCNLEquiv`,
  `MazurDeformation.mazurUniversalFramedUnobstructedCNLEquiv`,
  `MazurDeformation.ringKrullDim_mazurUniversalDeformationRing_unobstructed`,
  `MazurDeformation.krullDimNat_mazurUniversalDeformationRing_dvr_unobstructed`.
* `MazurDeformation.mazurCoprimePadicCNLEquiv`,
  `MazurDeformation.mazur_coprime_teichmuller_rigidity`,
  `MazurDeformation.gl2ZModTautologicalRep`, `MazurDeformation.gl2ZModUniversalDeformationRing`,
  `MazurDeformation.gl2ZModUniversalDeformationIso`,
  `MazurDeformation.mazur_gl2_zmod_universal_witness`,
  `MazurDeformation.sharpness_dropping_scalarCentralizer_padicInt`,
  `MazurDeformation.sharpness_dropping_mazurPhiP_padicInt`,
  `MazurDeformation.mazurModTwoUniversalCNLEquiv`,
  `MazurDeformation.sharpness_modTwo_obstructed_zeroDim`.

## References

* B. Mazur, *Deforming Galois representations*, MSRI Publ. 16, Springer, 1989, Sections 1.2–1.6.
* G. Böckle, *Deformations of Galois representations*, Birkhäuser, 2013, Theorems 1.4 and 2.4.
-/

@[expose] public section

universe u

namespace MazurDeformation

open CategoryTheory IsLocalRing TauCeti.Deformation SchlessingerHull

/-! ### 1. Cohomological Dimensions and Universal Framed Deformation Ring $R^{\square}(\bar{\rho})$
-/

section CohomologicalDimensions
variable {k G n : Type u} [Field k] [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n]
/-- Framed tangent dimension $d_1^{\square} := \dim_k Z^1_{\mathrm{cont}}$. -/
noncomputable abbrev mazurFramedTangentDim (ρ₀ : ContinuousResidualRep G n k) : ℕ :=
  Module.finrank k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom))

/-- Unframed tangent dimension $d_1 := \dim_k H^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$. -/
noncomputable abbrev mazurTangentDim [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G n k) : ℕ :=
  Module.finrank k (ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom))

/-- Obstruction dimension $d_2 := \dim_k H^2_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho})$. -/
noncomputable abbrev mazurObstructionDim [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G n k) : ℕ :=
  Module.finrank k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))
end CohomologicalDimensions

section ProYonedaUniqueness
variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]
/-- Canonical Pro-Yoneda uniqueness for any pro-representing pair `(R₀, iso₀)` of `D`. -/
theorem existsUnique_cnlEquiv_of_proRepIso {D : ArtinLocalAlg O k ⥤ Type u} {R₀ R : CNLAlg O k}
    (iso₀ : proRepFunctor R₀ ≅ D) (iso : proRepFunctor R ≅ D) :
    ∃! e : CNLEquiv R R₀, (natIsoOfCNLEquiv e).hom ≫ iso.hom = iso₀.hom := by
  let ψ : proRepFunctor R₀ ≅ proRepFunctor R := iso₀ ≪≫ iso.symm
  let e₀ : CNLEquiv R R₀ := (proYonedaIsoEquiv R₀ R).symm ψ
  have hnat : natIsoOfCNLEquiv e₀ = ψ := (proYonedaIsoEquiv R₀ R).apply_symm_apply ψ
  refine ⟨e₀, ?_, fun e he ↦ ?_⟩
  · dsimp only
    rw [congrArg Iso.hom hnat]
    change (iso₀.hom ≫ iso.inv) ≫ iso.hom = iso₀.hom
    rw [Category.assoc, iso.inv_hom_id, Category.comp_id]
  · have hhom : (natIsoOfCNLEquiv e).hom = ψ.hom := by
      change (natIsoOfCNLEquiv e).hom = iso₀.hom ≫ iso.inv
      rw [← he, Category.assoc, iso.hom_inv_id, Category.comp_id]
    exact (proYonedaIsoEquiv R₀ R).injective ((Iso.ext hhom).trans hnat.symm)

/-- Any pro-represented functor satisfies Schlessinger's condition `(H4)`. -/
theorem hasSchlessingerH4_of_proRepIso {D : ArtinLocalAlg O k ⥤ Type u} {R : CNLAlg O k}
    (iso : proRepFunctor R ≅ D) : HasSchlessingerH4 D where
  bijective_pullback_self_of_isSmallExtension f hf :=
    bijective_schlessingerPullbackMap_of_iso iso f f hf.surjective
      ((hasSchlessingerH4_proRepFunctor R).bijective_pullback_self_of_isSmallExtension f hf)

/-- Over `[IsResidueAlgebra O k]`, any pro-represented functor satisfies `(H3)`. -/
theorem hasSchlessingerH3_of_proRepIso [IsLocalRing O] [IsResidueAlgebra O k]
    {D : ArtinLocalAlg O k ⥤ Type u} [HasSchlessingerH0 D] [HasSchlessingerH2 D]
    {R : CNLAlg O k} (iso : proRepFunctor R ≅ D) : HasSchlessingerH3 D :=
  let _ : Module.Finite k (TangentSpace (proRepFunctor R)) :=
    (instHasSchlessingerH3ProRepFunctor R).finite_tangentSpace
  { finite_tangentSpace := Module.Finite.equiv (schlessingerDifferentialEquiv iso) }
end ProYonedaUniqueness

section UniversalFramedRing
variable (O : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] {k : Type u} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra O k] [IsResidueAlgebra O k]
  {G n : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype n] [DecidableEq n] (ρ₀ : ContinuousResidualRep G n k)
  (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)

/-- **Mazur's Universal Framed Deformation Ring** $R^{\square}(\bar{\rho}) \in
\widehat{\mathcal{C}}_{\mathcal{O}}$ (`\label{thm:ml-mazur-universal-deformation-ring}` (1)). -/
noncomputable def mazurUniversalFramedRing : CNLAlg O k :=
  let _ : HasSchlessingerH3 (contFramedDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contFramedDeformationFunctor O ρ₀ p hPhi
  schlessingerHullCNLAlg (contFramedDeformationFunctor O ρ₀)

/-- **Universal Framed Pro-Representing Isomorphism** $h_{R^{\square}(\bar{\rho})} \cong
D^{\square}_{\bar{\rho}}$ (`\label{thm:ml-mazur-universal-deformation-ring}` (1)). -/
noncomputable def mazurUniversalFramedIso :
    proRepFunctor (mazurUniversalFramedRing O p ρ₀ hPhi) ≅ contFramedDeformationFunctor O ρ₀ :=
  let _ : HasSchlessingerH3 (contFramedDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contFramedDeformationFunctor O ρ₀ p hPhi
  schlessingerHullNatIso (contFramedDeformationFunctor O ρ₀)

/-- Reduced $\mathcal{O}$-cotangent dimension of `mazurUniversalFramedRing` is $d_1^{\square}$. -/
@[scoped simp] theorem finrank_reducedCotangent_mazurUniversalFramedRing :
    Module.finrank k (ReducedCotangent O (mazurUniversalFramedRing O p ρ₀ hPhi)) =
      mazurFramedTangentDim ρ₀ := by
  let _ : HasSchlessingerH3 (contFramedDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contFramedDeformationFunctor O ρ₀ p hPhi
  exact (finrank_reducedCotangent_schlessingerHullCNLAlg
    (contFramedDeformationFunctor O ρ₀)).trans
    (finrank_tangentSpace_contFramedDeformationFunctor O ρ₀)

omit [IsNoetherianRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [Finite k] [Fact p.Prime] [CharP k p] [IsResidueAlgebra O k] in
/-- Canonical $k$-linear isomorphism $Z^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) \simeq_k
t_{D^{\square}_{\bar{\rho}}}$ (`\label{thm:ml-mazur-universal-deformation-ring}` (1)). -/
noncomputable def contFramedTangentIso :
    ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom) ≃ₗ[k]
      TangentSpace (contFramedDeformationFunctor O ρ₀) :=
  contFramedTangentLinearEquiv O ρ₀

/-- **Canonical Pro-Yoneda Uniqueness of $R^{\square}(\bar{\rho})$**. -/
theorem existsUnique_cnlEquiv_mazurUniversalFramedRing (R : CNLAlg O k)
    (iso : proRepFunctor R ≅ contFramedDeformationFunctor O ρ₀) :
    ∃! e : CNLEquiv R (mazurUniversalFramedRing O p ρ₀ hPhi),
      (natIsoOfCNLEquiv e).hom ≫ iso.hom = (mazurUniversalFramedIso O p ρ₀ hPhi).hom :=
  existsUnique_cnlEquiv_of_proRepIso (mazurUniversalFramedIso O p ρ₀ hPhi) iso

/-- Objectwise bijection between augmented morphisms $R^{\square}(\bar{\rho}) \to A$ and
`ContFramedLift ρ₀ A`. -/
noncomputable def mazurUniversalFramedEquiv (A : ArtinLocalAlg O k) :
    { φ : (mazurUniversalFramedRing O p ρ₀ hPhi).carrier →ₐ[O] A.obj.left //
        A.augmentation.comp φ = (mazurUniversalFramedRing O p ρ₀ hPhi).aug } ≃
      ContFramedLift ρ₀ A :=
  ((mazurUniversalFramedIso O p ρ₀ hPhi).app A).toEquiv

/-- Pushforward of the universal framed representation along `φ`. -/
noncomputable def mazurUniversalFramedLift {A : ArtinLocalAlg O k}
    (φ : (mazurUniversalFramedRing O p ρ₀ hPhi).carrier →ₐ[O] A.obj.left)
    (hφ : A.augmentation.comp φ = (mazurUniversalFramedRing O p ρ₀ hPhi).aug) :
    ContFramedLift ρ₀ A :=
  mazurUniversalFramedEquiv O p ρ₀ hPhi A ⟨φ, hφ⟩

/-- `mazurUniversalFramedLift` agrees with `mazurUniversalFramedEquiv` on subtypes. -/
@[simp] theorem mazurUniversalFramedEquiv_apply {A : ArtinLocalAlg O k}
    (φ : { φ : (mazurUniversalFramedRing O p ρ₀ hPhi).carrier →ₐ[O] A.obj.left //
      A.augmentation.comp φ = (mazurUniversalFramedRing O p ρ₀ hPhi).aug }) :
    mazurUniversalFramedEquiv O p ρ₀ hPhi A φ = mazurUniversalFramedLift O p ρ₀ hPhi φ.1 φ.2 := rfl

omit [IsNoetherianRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [Finite k] [Fact p.Prime] [CharP k p] [IsResidueAlgebra O k] in
private theorem proRepIso_contFramedLift_map {R : CNLAlg O k}
    (iso : proRepFunctor R ≅ contFramedDeformationFunctor O ρ₀) {A B : ArtinLocalAlg O k}
    (f : A ⟶ B) (φ : R.carrier →ₐ[O] A.obj.left) (hφ : A.augmentation.comp φ = R.aug)
    (hφ' : B.augmentation.comp (f.hom.left.hom.comp φ) = R.aug) :
    ContFramedLift.map f ((iso.app A).toEquiv ⟨φ, hφ⟩) =
      (iso.app B).toEquiv ⟨f.hom.left.hom.comp φ, hφ'⟩ := by
  have hmap : (proRepFunctor R).map f ⟨φ, hφ⟩ = ⟨f.hom.left.hom.comp φ, hφ'⟩ := Subtype.ext rfl
  change (contFramedDeformationFunctor O ρ₀).map f (iso.hom.app A ⟨φ, hφ⟩) =
    iso.hom.app B ⟨f.hom.left.hom.comp φ, hφ'⟩
  rw [← hmap]
  exact (NatTrans.naturality_apply iso.hom f ⟨φ, hφ⟩).symm

/-- Naturality of `mazurUniversalFramedLift` along `f : A ⟶ B` in `ArtinLocalAlg O k`. -/
theorem mazurUniversalFramedLift_map {A B : ArtinLocalAlg O k} (f : A ⟶ B)
    (φ : (mazurUniversalFramedRing O p ρ₀ hPhi).carrier →ₐ[O] A.obj.left)
    (hφ : A.augmentation.comp φ = (mazurUniversalFramedRing O p ρ₀ hPhi).aug) :
    ContFramedLift.map f (mazurUniversalFramedLift O p ρ₀ hPhi φ hφ) =
      mazurUniversalFramedLift O p ρ₀ hPhi (f.hom.left.hom.comp φ)
        (by rw [← AlgHom.comp_assoc, ArtinLocalAlg.augmentation_comp, hφ]) :=
  proRepIso_contFramedLift_map O ρ₀ (mazurUniversalFramedIso O p ρ₀ hPhi) f φ hφ _

/-- **Universal Framed Lift Property**: every `ρ : ContFramedLift ρ₀ A` is induced via
`mazurUniversalFramedLift` by a unique augmented $\mathcal{O}$-algebra morphism. -/
theorem existsUnique_cnlAlgHom_of_contFramedLift {A : ArtinLocalAlg O k}
    (ρ : ContFramedLift ρ₀ A) :
    ∃! φ : { φ : (mazurUniversalFramedRing O p ρ₀ hPhi).carrier →ₐ[O] A.obj.left //
        A.augmentation.comp φ = (mazurUniversalFramedRing O p ρ₀ hPhi).aug },
      mazurUniversalFramedLift O p ρ₀ hPhi φ.1 φ.2 = ρ :=
  (mazurUniversalFramedEquiv O p ρ₀ hPhi A).bijective.existsUnique ρ
end UniversalFramedRing

/-! ### 2. Unframed Miniversal Hull $R^{\mathrm{versal}}(\bar{\rho})$ Without Centralizer Hypothesis
-/

section MiniversalHull
variable (O : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] {k : Type u} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra O k] [IsResidueAlgebra O k]
  {G n : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype n] [DecidableEq n] (ρ₀ : ContinuousResidualRep G n k)
  (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)

/-- **Mazur's Miniversal Unframed Deformation Ring** $R^{\mathrm{versal}}(\bar{\rho}) \in
\widehat{\mathcal{C}}_{\mathcal{O}}$ (`\label{thm:ml-mazur-universal-deformation-ring}` (2)). -/
noncomputable def mazurVersalDeformationRing : CNLAlg O k :=
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  schlessingerHullCNLAlg (contDeformationFunctor O ρ₀)

/-- **Miniversal Hull Morphism** $h_{R^{\mathrm{versal}}(\bar{\rho})} \to D_{\bar{\rho}}$
(`\label{thm:ml-mazur-universal-deformation-ring}` (2)). -/
noncomputable def mazurVersalHullNatTrans :
    proRepFunctor (mazurVersalDeformationRing O p ρ₀ hPhi) ⟶ contDeformationFunctor O ρ₀ :=
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  schlessingerHullNatTrans (contDeformationFunctor O ρ₀)

omit [IsNoetherianRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [Finite k] [Fact p.Prime] [CharP k p] [IsResidueAlgebra O k] in
/-- Canonical $k$-linear isomorphism $H^1_{\mathrm{cont}}(G, \mathrm{ad}\,\bar{\rho}) \simeq_k
t_{D_{\bar{\rho}}}$ (`\label{thm:ml-mazur-universal-deformation-ring}` (2)). -/
noncomputable def contDeformationTangentIso :
    ContH1 k G (GaloisDeformation.AdjointModule ρ₀.hom) ≃ₗ[k]
      TangentSpace (contDeformationFunctor O ρ₀) :=
  contDeformationTangentLinearEquiv O ρ₀

/-- `mazurVersalHullNatTrans O p ρ₀ hPhi` is formally smooth. -/
theorem isFormallySmoothNatTrans_mazurVersalHullNatTrans :
    IsFormallySmoothNatTrans (mazurVersalHullNatTrans O p ρ₀ hPhi) :=
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  instIsFormallySmoothNatTransSchlessingerHullNatTrans (contDeformationFunctor O ρ₀)

/-- `mazurVersalHullNatTrans O p ρ₀ hPhi` is a miniversal hull (`IsMiniversalHull`). -/
theorem isMiniversalHull_mazurVersalHullNatTrans :
    IsMiniversalHull (mazurVersalHullNatTrans O p ρ₀ hPhi) :=
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  instIsMiniversalHullSchlessingerHullNatTrans (contDeformationFunctor O ρ₀)

/-- `mazurVersalHullNatTrans O p ρ₀ hPhi` is a hull morphism (`IsHullMorphism`). -/
theorem isHullMorphism_mazurVersalHullNatTrans :
    IsHullMorphism (mazurVersalHullNatTrans O p ρ₀ hPhi) :=
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  instIsHullMorphismSchlessingerHullNatTrans (contDeformationFunctor O ρ₀)

/-- Every component of `mazurVersalHullNatTrans O p ρ₀ hPhi` is surjective on Artinian rings. -/
theorem surjective_mazurVersalHullNatTrans_app (A : ArtinLocalAlg O k) :
    Function.Surjective ((mazurVersalHullNatTrans O p ρ₀ hPhi).app A) := by
  let _ : IsFormallySmoothNatTrans (mazurVersalHullNatTrans O p ρ₀ hPhi) :=
    isFormallySmoothNatTrans_mazurVersalHullNatTrans O p ρ₀ hPhi
  exact surjective_app_of_isFormallySmoothNatTrans (mazurVersalHullNatTrans O p ρ₀ hPhi)
    ⟨(uniqueProRepFunctorResidue (mazurVersalDeformationRing O p ρ₀ hPhi)).default⟩ A

/-- Reduced $\mathcal{O}$-cotangent dimension of `mazurVersalDeformationRing` equals $d_1$. -/
@[scoped simp] theorem finrank_reducedCotangent_mazurVersalDeformationRing :
    Module.finrank k (ReducedCotangent O (mazurVersalDeformationRing O p ρ₀ hPhi)) =
      mazurTangentDim ρ₀ := by
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  exact (finrank_reducedCotangent_schlessingerHullCNLAlg (contDeformationFunctor O ρ₀)).trans
    (finrank_tangentSpace_contDeformationFunctor O ρ₀)

/-- **Criterion for Upgrade from Miniversal Hull to Universal Ring**:
`mazurVersalHullNatTrans O p ρ₀ hPhi` is an isomorphism iff `(H4)` holds. -/
theorem isIso_mazurVersalHullNatTrans_iff :
    IsIso (mazurVersalHullNatTrans O p ρ₀ hPhi) ↔
      HasSchlessingerH4 (contDeformationFunctor O ρ₀) :=
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  isIso_schlessingerHullNatTrans_iff_hasSchlessingerH4 (contDeformationFunctor O ρ₀)
end MiniversalHull

/-! ### 3. Mazur's Universal Unframed Deformation Ring $R(\bar{\rho})$ Under Scalar Centralizer -/

section UniversalUnframedRing
section GeneralScalarCentralizer
variable (O : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] {k : Type u} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra O k] [IsResidueAlgebra O k]
  {G n : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype n] [DecidableEq n] (ρ₀ : ContinuousResidualRep G n k)
  (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
  (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)

/-- Bundled pro-representing pair `(R(ρ̄), h_{R(ρ̄)} ≅ D_{ρ̄})` under $\Phi_p$ and scalar
centralizer. -/
noncomputable def mazurUniversalDeformationPair :
    (R : CNLAlg O k) × (proRepFunctor R ≅ contDeformationFunctor O ρ₀) :=
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  let _ : HasSchlessingerH4 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH4_contDeformationFunctor_of_hasScalarCentralizer hcent
  ⟨schlessingerHullCNLAlg (contDeformationFunctor O ρ₀),
    schlessingerHullNatIso (contDeformationFunctor O ρ₀)⟩

/-- **Mazur's Universal Unframed Deformation Ring** $R(\bar{\rho}) \in
\widehat{\mathcal{C}}_{\mathcal{O}}$ (`\label{thm:ml-mazur-universal-deformation-ring}` (3)). -/
noncomputable def mazurUniversalDeformationRing : CNLAlg O k :=
  (mazurUniversalDeformationPair O p ρ₀ hPhi hcent).1

/-- **Mazur's Universal Unframed Pro-Representing Isomorphism**
$h_{R(\bar{\rho})} \cong D_{\bar{\rho}}$ (`\label{thm:ml-mazur-universal-deformation-ring}` (3)). -/
noncomputable def mazurUniversalDeformationIso :
    proRepFunctor (mazurUniversalDeformationRing O p ρ₀ hPhi hcent) ≅
      contDeformationFunctor O ρ₀ :=
  (mazurUniversalDeformationPair O p ρ₀ hPhi hcent).2

/-- `mazurUniversalDeformationRing` coincides definitionally with `mazurVersalDeformationRing`. -/
theorem mazurUniversalDeformationRing_eq_versal :
    mazurUniversalDeformationRing O p ρ₀ hPhi hcent = mazurVersalDeformationRing O p ρ₀ hPhi := rfl

/-- Forward morphism of `mazurUniversalDeformationIso` agrees with `mazurVersalHullNatTrans`. -/
@[scoped simp] theorem mazurUniversalDeformationIso_hom :
    (mazurUniversalDeformationIso O p ρ₀ hPhi hcent).hom =
      mazurVersalHullNatTrans O p ρ₀ hPhi := rfl

/-- Reduced $\mathcal{O}$-cotangent dimension of `mazurUniversalDeformationRing` equals $d_1$. -/
@[scoped simp] theorem finrank_reducedCotangent_mazurUniversalDeformationRing :
    Module.finrank k (ReducedCotangent O (mazurUniversalDeformationRing O p ρ₀ hPhi hcent)) =
      mazurTangentDim ρ₀ :=
  finrank_reducedCotangent_mazurVersalDeformationRing O p ρ₀ hPhi

/-- **Canonical Pro-Yoneda Uniqueness of $R(\bar{\rho})$**. -/
theorem existsUnique_cnlEquiv_mazurUniversalDeformationRing (R : CNLAlg O k)
    (iso : proRepFunctor R ≅ contDeformationFunctor O ρ₀) :
    ∃! e : CNLEquiv R (mazurUniversalDeformationRing O p ρ₀ hPhi hcent),
      (natIsoOfCNLEquiv e).hom ≫ iso.hom =
        (mazurUniversalDeformationIso O p ρ₀ hPhi hcent).hom :=
  existsUnique_cnlEquiv_of_proRepIso (mazurUniversalDeformationIso O p ρ₀ hPhi hcent) iso

/-- **Canonical Framing Morphism** $R(\bar{\rho}) \to R^{\square}(\bar{\rho})$ in `CNLAlg O k`. -/
noncomputable def mazurUniversalFramingCNLHom :
    CNLHom (mazurUniversalDeformationRing O p ρ₀ hPhi hcent)
      (mazurUniversalFramedRing O p ρ₀ hPhi) :=
  cnlHomOfNatTrans ((mazurUniversalFramedIso O p ρ₀ hPhi).hom ≫
    toContDeformationNatTrans O ρ₀ ≫ (mazurUniversalDeformationIso O p ρ₀ hPhi hcent).inv)

/-- `mazurUniversalFramingCNLHom` intertwines the universal framed and unframed deformations. -/
theorem natTransOfCNLHom_mazurUniversalFramingCNLHom :
    natTransOfCNLHom (mazurUniversalFramingCNLHom O p ρ₀ hPhi hcent) ≫
        (mazurUniversalDeformationIso O p ρ₀ hPhi hcent).hom =
      (mazurUniversalFramedIso O p ρ₀ hPhi).hom ≫ toContDeformationNatTrans O ρ₀ := by
  rw [mazurUniversalFramingCNLHom, natTransOfCNLHom_cnlHomOfNatTrans, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Objectwise bijection between augmented morphisms $R(\bar{\rho}) \to A$ and
`ContDeformation ρ₀ A`. -/
noncomputable def mazurUniversalDeformationEquiv (A : ArtinLocalAlg O k) :
    { φ : (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier →ₐ[O] A.obj.left //
        A.augmentation.comp φ = (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).aug } ≃
      ContDeformation ρ₀ A :=
  ((mazurUniversalDeformationIso O p ρ₀ hPhi hcent).app A).toEquiv

/-- Pushforward of the universal unframed deformation along `φ`. -/
noncomputable def mazurUniversalDeformationLift {A : ArtinLocalAlg O k}
    (φ : (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier →ₐ[O] A.obj.left)
    (hφ : A.augmentation.comp φ = (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).aug) :
    ContDeformation ρ₀ A :=
  mazurUniversalDeformationEquiv O p ρ₀ hPhi hcent A ⟨φ, hφ⟩

/-- `mazurUniversalDeformationLift` agrees with `mazurUniversalDeformationEquiv` on subtypes. -/
@[simp] theorem mazurUniversalDeformationEquiv_apply {A : ArtinLocalAlg O k}
    (φ : { φ : (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier →ₐ[O] A.obj.left //
      A.augmentation.comp φ = (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).aug }) :
    mazurUniversalDeformationEquiv O p ρ₀ hPhi hcent A φ =
      mazurUniversalDeformationLift O p ρ₀ hPhi hcent φ.1 φ.2 := rfl

/-- **Universal Unframed Deformation Property**: every `x : ContDeformation ρ₀ A` is induced via
`mazurUniversalDeformationLift` by a unique augmented $\mathcal{O}$-algebra morphism. -/
theorem existsUnique_cnlAlgHom_of_contDeformation {A : ArtinLocalAlg O k}
    (x : ContDeformation ρ₀ A) :
    ∃! φ : { φ : (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier →ₐ[O] A.obj.left //
        A.augmentation.comp φ = (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).aug },
      mazurUniversalDeformationLift O p ρ₀ hPhi hcent φ.1 φ.2 = x :=
  (mazurUniversalDeformationEquiv O p ρ₀ hPhi hcent A).bijective.existsUnique x
end GeneralScalarCentralizer

/-- **Relative Framing Tangent Dimension Formula**
(`\label{thm:ml-mazur-universal-deformation-ring}` (3)): $d_1^{\square} = d_1 + (|n|^2 - 1)$. -/
theorem mazurFramedTangentDim_eq_add_framing {k G n : Type u} [Field k] [Finite k]
    (p : ℕ) [Fact p.Prime] [CharP k p] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype n] [DecidableEq n] [Nonempty n] (ρ₀ : ContinuousResidualRep G n k)
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    mazurFramedTangentDim ρ₀ = mazurTangentDim ρ₀ + (Fintype.card n ^ 2 - 1) := by
  have _ : Module.Finite k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    moduleFinite_contZ1_adjointModule_of_satisfiesMazurPhiP p hPhi ρ₀.isOpen_ker
  exact finrank_contZ1_adjointModule_of_hasScalarCentralizer ρ₀ hcent

section PolymorphicSpecializations
variable (O : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] {k : Type u} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra O k] [IsResidueAlgebra O k]
/-- **Burnside Matrix-Spanning Specialization**. -/
noncomputable def mazurUniversalDeformationIsoOfSpanEqTop
    {G n : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype n] [DecidableEq n] (ρ₀ : ContinuousResidualRep G n k)
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (hspan : Submodule.span k (Set.range fun g : G ↦ (ρ₀.hom g : Matrix n n k)) = ⊤) :
    proRepFunctor (mazurUniversalDeformationRing O p ρ₀ hPhi
      (hasScalarCentralizer_residual_of_span_eq_top hspan)) ≅ contDeformationFunctor O ρ₀ :=
  mazurUniversalDeformationIso O p ρ₀ hPhi (hasScalarCentralizer_residual_of_span_eq_top hspan)

/-- **$S$-Ramified Galois Group Specialization** ($G_{F, S}$). -/
noncomputable def mazurUniversalDeformationRingSRamified
    {G : Type u} {Places : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {n : Type u} [Fintype n] [DecidableEq n] (hG : GaloisDeformation.SatisfiesMazurPhiP p G)
    (S : Set Places) (inertia : Places → Subgroup G)
    (ρ₀ : ContinuousResidualRep (SRamifiedGaloisGroup S inertia) n k)
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) : CNLAlg O k :=
  mazurUniversalDeformationRing O p ρ₀ (satisfiesMazurPhiP_sRamifiedGaloisGroup hG S inertia) hcent

/-- Universal pro-representing isomorphism on `SRamifiedGaloisGroup S inertia`. -/
noncomputable def mazurUniversalDeformationIsoSRamified
    {G : Type u} {Places : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {n : Type u} [Fintype n] [DecidableEq n] (hG : GaloisDeformation.SatisfiesMazurPhiP p G)
    (S : Set Places) (inertia : Places → Subgroup G)
    (ρ₀ : ContinuousResidualRep (SRamifiedGaloisGroup S inertia) n k)
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    proRepFunctor (mazurUniversalDeformationRingSRamified O p hG S inertia ρ₀ hcent) ≅
      contDeformationFunctor O ρ₀ :=
  mazurUniversalDeformationIso O p ρ₀ (satisfiesMazurPhiP_sRamifiedGaloisGroup hG S inertia) hcent
end PolymorphicSpecializations
section LowRankSpecializations
variable (O : Type) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] {k : Type} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra O k] [IsResidueAlgebra O k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
/-- **One-Dimensional Character Specialization** (`GL_1`). -/
noncomputable def mazurUniversalDeformationRingFinOne (ρ₀ : ContinuousResidualRep G (Fin 1) k)
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) : CNLAlg O k :=
  mazurUniversalDeformationRing O p ρ₀ hPhi (hasScalarCentralizer_residual_fin_one ρ₀)

/-- Universal pro-representing isomorphism for any `ρ₀ : ContinuousResidualRep G (Fin 1) k`. -/
noncomputable def mazurUniversalDeformationIsoFinOne (ρ₀ : ContinuousResidualRep G (Fin 1) k)
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    proRepFunctor (mazurUniversalDeformationRingFinOne O p ρ₀ hPhi) ≅
      contDeformationFunctor O ρ₀ :=
  mazurUniversalDeformationIso O p ρ₀ hPhi (hasScalarCentralizer_residual_fin_one ρ₀)

/-- **Surjective $\mathrm{GL}_2(k)$ Specialization** (characteristic-free, including $p = 2$). -/
noncomputable def mazurUniversalDeformationRingOfSurjectiveGL2
    (ρ₀ : ContinuousResidualRep G (Fin 2) k) (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (hsurj : Function.Surjective ρ₀.hom) : CNLAlg O k :=
  mazurUniversalDeformationRing O p ρ₀ hPhi (hasScalarCentralizer_residual_of_surjective_gl2 hsurj)

/-- Pro-representing isomorphism for surjective `ρ₀ : ContinuousResidualRep G (Fin 2) k`. -/
noncomputable def mazurUniversalDeformationIsoOfSurjectiveGL2
    (ρ₀ : ContinuousResidualRep G (Fin 2) k) (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (hsurj : Function.Surjective ρ₀.hom) :
    proRepFunctor (mazurUniversalDeformationRingOfSurjectiveGL2 O p ρ₀ hPhi hsurj) ≅
      contDeformationFunctor O ρ₀ :=
  mazurUniversalDeformationIso O p ρ₀ hPhi (hasScalarCentralizer_residual_of_surjective_gl2 hsurj)
end LowRankSpecializations
end UniversalUnframedRing

/-! ### 4. Cohomological Presentations, Smoothness, and Mazur's DVR Krull Dimension Bound -/

section PresentationsAndKrullBounds
section TransportHelpers
variable {O k : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] [Field k] [Algebra O k] [IsResidueAlgebra O k]

/-- Transport `CNLEquiv` on `mvPowerSeriesCNLAlg O k` along an equality of arities `d₀ = d₁`. -/
noncomputable def cnlEquivMvPowerSeriesOfEq {d₀ d₁ : ℕ} (hd : d₀ = d₁) :
    CNLEquiv (mvPowerSeriesCNLAlg O k d₀) (mvPowerSeriesCNLAlg O k d₁) :=
  hd ▸ CNLEquiv.refl (mvPowerSeriesCNLAlg O k d₀)

private theorem exists_hull_presentation_of_finrank_eq
    {D : ArtinLocalAlg O k ⥤ Type u} [HasSchlessingerH1 D] [HasSchlessingerH3 D]
    {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    {d₁ d₂ : ℕ} (hd₁ : Module.finrank k (TangentSpace D) = d₁) (hd₂ : Module.finrank k V = d₂) :
    ∃ (f : Fin d₂ → MvPowerSeries (Fin d₁) O) (hf : ∀ j, f j ∈ firstOrderMvIdeal O d₁),
      Nonempty (CNLEquiv (schlessingerHullCNLAlg D)
        (mvPowerSeriesQuotCNLAlg O k d₁ (Ideal.span (Set.range f))
          ((span_range_le_firstOrderMvIdeal hf).trans
            (firstOrderMvIdeal_le_maximalIdeal O d₁)))) := by
  subst hd₁
  subst hd₂
  let d := Module.finrank k (TangentSpace D)
  let η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d).quotient (schlessingerHullIdeal D)
      ((schlessingerHullIdeal_le_firstOrder D).trans (firstOrderMvIdeal_le_maximalIdeal O d))) ⟶
      D := schlessingerHullNatTrans D
  let _ : IsFormallySmoothNatTrans η := instIsFormallySmoothNatTransSchlessingerHullNatTrans D
  obtain ⟨f, hf, _, hEquiv⟩ := exists_obstruction_presentation_cnlEquiv O_D hO
    (schlessingerHullIdeal D) (schlessingerHullIdeal_le_firstOrder D) η
  exact ⟨f, hf, hEquiv⟩

/-- Canonical `CNLEquiv` `schlessingerHullCNLAlg D ≃ mvPowerSeriesCNLAlg O k d₁` when `V = 0`. -/
noncomputable def unobstructedHullCNLEquivOfFinrankEq
    {D : ArtinLocalAlg O k ⥤ Type u} [HasSchlessingerH1 D] [HasSchlessingerH3 D]
    {V : Type u} [AddCommGroup V] [Module k V] [Subsingleton V]
    (O_D : ObstructionTheory D V) (hO : O_D.IsComplete)
    {d₁ : ℕ} (hd₁ : Module.finrank k (TangentSpace D) = d₁) :
    CNLEquiv (schlessingerHullCNLAlg D) (mvPowerSeriesCNLAlg O k d₁) :=
  let d := Module.finrank k (TangentSpace D)
  let η : proRepFunctor ((presMvPowerSeriesCNLAlg O k d).quotient (schlessingerHullIdeal D)
      ((schlessingerHullIdeal_le_firstOrder D).trans (firstOrderMvIdeal_le_maximalIdeal O d))) ⟶
      D := schlessingerHullNatTrans D
  let _ : IsFormallySmoothNatTrans η := instIsFormallySmoothNatTransSchlessingerHullNatTrans D
  (unobstructedQuotientCNLEquiv O_D hO (schlessingerHullIdeal D)
    (schlessingerHullIdeal_le_firstOrder D) η).trans (cnlEquivMvPowerSeriesOfEq hd₁)

private theorem isObstructedPresentation_of_exists_cnlEquiv {R : CNLAlg O k} {d₁ d₂ : ℕ}
    (hex : ∃ (f : Fin d₂ → MvPowerSeries (Fin d₁) O) (hf : ∀ j, f j ∈ firstOrderMvIdeal O d₁),
      Nonempty (CNLEquiv R (mvPowerSeriesQuotCNLAlg O k d₁ (Ideal.span (Set.range f))
        ((span_range_le_firstOrderMvIdeal hf).trans (firstOrderMvIdeal_le_maximalIdeal O d₁))))) :
    IsObstructedPresentation O d₁ d₂ R.carrier := by
  obtain ⟨f, hf, ⟨e⟩⟩ := hex
  exact ⟨⟨f, fun j ↦ firstOrderMvIdeal_le_maximalIdeal O d₁ (hf j), ⟨e.symm.equiv⟩⟩⟩
end TransportHelpers

section GeneralNoetherianLocalPresentations
variable (O : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] {k : Type u} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra O k] [IsResidueAlgebra O k]
  {G n : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype n] [DecidableEq n] (ρ₀ : ContinuousResidualRep G n k)
  (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)

/-- **Cohomological Power-Series Presentation of $R^{\mathrm{versal}}(\bar{\rho})$**
(`\label{thm:ml-mazur-universal-deformation-ring}` (4)). -/
theorem exists_presentation_mazurVersalDeformationRing
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    ∃ (f : Fin (mazurObstructionDim ρ₀) → MvPowerSeries (Fin (mazurTangentDim ρ₀)) O)
      (hf : ∀ j, f j ∈ firstOrderMvIdeal O (mazurTangentDim ρ₀)),
      Nonempty (CNLEquiv (mazurVersalDeformationRing O p ρ₀ hPhi)
        (mvPowerSeriesQuotCNLAlg O k (mazurTangentDim ρ₀) (Ideal.span (Set.range f))
          ((span_range_le_firstOrderMvIdeal hf).trans
            (firstOrderMvIdeal_le_maximalIdeal O (mazurTangentDim ρ₀))))) := by
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  exact exists_hull_presentation_of_finrank_eq
    (contDeformationObstructionTheory O ρ₀) (isComplete_contDeformationObstructionTheory O ρ₀)
    (finrank_tangentSpace_contDeformationFunctor O ρ₀) rfl

/-- **Cohomological Power-Series Presentation of Mazur's Universal Ring $R(\bar{\rho})$**
(`\label{thm:ml-mazur-universal-deformation-ring}` (4)). -/
theorem exists_presentation_mazurUniversalDeformationRing
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    ∃ (f : Fin (mazurObstructionDim ρ₀) → MvPowerSeries (Fin (mazurTangentDim ρ₀)) O)
      (hf : ∀ j, f j ∈ firstOrderMvIdeal O (mazurTangentDim ρ₀)),
      Nonempty (CNLEquiv (mazurUniversalDeformationRing O p ρ₀ hPhi hcent)
        (mvPowerSeriesQuotCNLAlg O k (mazurTangentDim ρ₀) (Ideal.span (Set.range f))
          ((span_range_le_firstOrderMvIdeal hf).trans
            (firstOrderMvIdeal_le_maximalIdeal O (mazurTangentDim ρ₀))))) :=
  exists_presentation_mazurVersalDeformationRing O p ρ₀ hPhi

/-- **Cohomological Power-Series Presentation of $R^{\square}(\bar{\rho})$**
(`\label{thm:ml-mazur-universal-deformation-ring}` (4)). -/
theorem exists_presentation_mazurUniversalFramedRing
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    ∃ (f : Fin (mazurObstructionDim ρ₀) → MvPowerSeries (Fin (mazurFramedTangentDim ρ₀)) O)
      (hf : ∀ j, f j ∈ firstOrderMvIdeal O (mazurFramedTangentDim ρ₀)),
      Nonempty (CNLEquiv (mazurUniversalFramedRing O p ρ₀ hPhi)
        (mvPowerSeriesQuotCNLAlg O k (mazurFramedTangentDim ρ₀) (Ideal.span (Set.range f))
          ((span_range_le_firstOrderMvIdeal hf).trans
            (firstOrderMvIdeal_le_maximalIdeal O (mazurFramedTangentDim ρ₀))))) := by
  let _ : HasSchlessingerH3 (contFramedDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contFramedDeformationFunctor O ρ₀ p hPhi
  exact exists_hull_presentation_of_finrank_eq
    (contFramedObstructionTheory O ρ₀) (isComplete_contFramedObstructionTheory O ρ₀)
    (finrank_tangentSpace_contFramedDeformationFunctor O ρ₀) rfl

/-- **General Krull Dimension Bound for $R^{\mathrm{versal}}(\bar{\rho})$** in `WithBot ℕ∞`. -/
theorem ringKrullDim_mazurVersalDeformationRing_bound
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    ringKrullDim O + mazurTangentDim ρ₀ ≤
      ringKrullDim (mazurVersalDeformationRing O p ρ₀ hPhi).carrier + mazurObstructionDim ρ₀ := by
  let _ := isObstructedPresentation_of_exists_cnlEquiv
    (exists_presentation_mazurVersalDeformationRing O p ρ₀ hPhi)
  exact IsObstructedPresentation.ringKrullDim_add_le (O := O) (mazurTangentDim ρ₀)
    (mazurObstructionDim ρ₀) (mazurVersalDeformationRing O p ρ₀ hPhi).carrier

/-- **Natural-Number Krull Dimension Bound for $R^{\mathrm{versal}}(\bar{\rho})$**. -/
theorem krullDimNat_mazurVersalDeformationRing_bound
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    krullDimNat O + mazurTangentDim ρ₀ ≤
      krullDimNat (mazurVersalDeformationRing O p ρ₀ hPhi).carrier + mazurObstructionDim ρ₀ := by
  let _ := isObstructedPresentation_of_exists_cnlEquiv
    (exists_presentation_mazurVersalDeformationRing O p ρ₀ hPhi)
  have h := IsObstructedPresentation.krullDimNat_add_sub_le (O := O) (mazurTangentDim ρ₀)
    (mazurObstructionDim ρ₀) (mazurVersalDeformationRing O p ρ₀ hPhi).carrier
  omega

/-- **General Krull Dimension Bound for Mazur's Universal Ring $R(\bar{\rho})$**
(`\label{thm:ml-mazur-universal-deformation-ring}` (4)). -/
theorem ringKrullDim_mazurUniversalDeformationRing_bound
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    ringKrullDim O + mazurTangentDim ρ₀ ≤
      ringKrullDim (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier +
        mazurObstructionDim ρ₀ :=
  ringKrullDim_mazurVersalDeformationRing_bound O p ρ₀ hPhi

/-- **Natural-Number Krull Dimension Bound for Mazur's Universal Ring $R(\bar{\rho})$**. -/
theorem krullDimNat_mazurUniversalDeformationRing_bound
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    krullDimNat O + mazurTangentDim ρ₀ ≤
      krullDimNat (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier +
        mazurObstructionDim ρ₀ :=
  krullDimNat_mazurVersalDeformationRing_bound O p ρ₀ hPhi

/-- **General Krull Dimension Bound for $R^{\square}(\bar{\rho})$** in `WithBot ℕ∞`. -/
theorem ringKrullDim_mazurUniversalFramedRing_bound
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    ringKrullDim O + mazurFramedTangentDim ρ₀ ≤
      ringKrullDim (mazurUniversalFramedRing O p ρ₀ hPhi).carrier + mazurObstructionDim ρ₀ := by
  let _ := isObstructedPresentation_of_exists_cnlEquiv
    (exists_presentation_mazurUniversalFramedRing O p ρ₀ hPhi)
  exact IsObstructedPresentation.ringKrullDim_add_le (O := O) (mazurFramedTangentDim ρ₀)
    (mazurObstructionDim ρ₀) (mazurUniversalFramedRing O p ρ₀ hPhi).carrier

/-- **Natural-Number Krull Dimension Bound for $R^{\square}(\bar{\rho})$**. -/
theorem krullDimNat_mazurUniversalFramedRing_bound
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    krullDimNat O + mazurFramedTangentDim ρ₀ ≤
      krullDimNat (mazurUniversalFramedRing O p ρ₀ hPhi).carrier + mazurObstructionDim ρ₀ := by
  let _ := isObstructedPresentation_of_exists_cnlEquiv
    (exists_presentation_mazurUniversalFramedRing O p ρ₀ hPhi)
  have h := IsObstructedPresentation.krullDimNat_add_sub_le (O := O) (mazurFramedTangentDim ρ₀)
    (mazurObstructionDim ρ₀) (mazurUniversalFramedRing O p ρ₀ hPhi).carrier
  omega

/-- **Unobstructed Power-Series Isomorphism for $R^{\mathrm{versal}}(\bar{\rho})$**. -/
noncomputable def mazurVersalDeformationUnobstructedCNLEquiv
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    CNLEquiv (mazurVersalDeformationRing O p ρ₀ hPhi)
      (mvPowerSeriesCNLAlg O k (mazurTangentDim ρ₀)) :=
  let _ : HasSchlessingerH3 (contDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contDeformationFunctor O ρ₀ p hPhi
  unobstructedHullCNLEquivOfFinrankEq (contDeformationObstructionTheory O ρ₀)
    (isComplete_contDeformationObstructionTheory O ρ₀)
    (finrank_tangentSpace_contDeformationFunctor O ρ₀)

/-- **Unobstructed Power-Series Isomorphism for $R(\bar{\rho})$**
(`\label{thm:ml-mazur-universal-deformation-ring}` (4)). -/
noncomputable def mazurUniversalDeformationUnobstructedCNLEquiv
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    CNLEquiv (mazurUniversalDeformationRing O p ρ₀ hPhi hcent)
      (mvPowerSeriesCNLAlg O k (mazurTangentDim ρ₀)) :=
  mazurVersalDeformationUnobstructedCNLEquiv O p ρ₀ hPhi

/-- **Unobstructed Power-Series Isomorphism for $R^{\square}(\bar{\rho})$**
(`\label{thm:ml-mazur-universal-deformation-ring}` (4)). -/
noncomputable def mazurUniversalFramedUnobstructedCNLEquiv
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    CNLEquiv (mazurUniversalFramedRing O p ρ₀ hPhi)
      (mvPowerSeriesCNLAlg O k (mazurFramedTangentDim ρ₀)) :=
  let _ : HasSchlessingerH3 (contFramedDeformationFunctor O ρ₀) :=
    hasSchlessingerH3_contFramedDeformationFunctor O ρ₀ p hPhi
  unobstructedHullCNLEquivOfFinrankEq (contFramedObstructionTheory O ρ₀)
    (isComplete_contFramedObstructionTheory O ρ₀)
    (finrank_tangentSpace_contFramedDeformationFunctor O ρ₀)

/-- **Exact Unobstructed Krull Dimension of $R(\bar{\rho})$**: $\dim R = \dim \mathcal{O} + d_1$. -/
theorem ringKrullDim_mazurUniversalDeformationRing_unobstructed
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    ringKrullDim (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier =
      ringKrullDim O + mazurTangentDim ρ₀ := by
  rw [ringKrullDim_eq_of_ringEquiv
    (mazurUniversalDeformationUnobstructedCNLEquiv O p ρ₀ hPhi hcent).equiv.toRingEquiv]
  exact ringKrullDim_mvPowerSeries_fin O (mazurTangentDim ρ₀)

/-- **Exact Unobstructed Natural-Number Krull Dimension of $R(\bar{\rho})$**. -/
theorem krullDimNat_mazurUniversalDeformationRing_unobstructed
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    krullDimNat (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier =
      krullDimNat O + mazurTangentDim ρ₀ := by
  rw [krullDimNat_eq_of_ringEquiv
    (mazurUniversalDeformationUnobstructedCNLEquiv O p ρ₀ hPhi hcent).equiv.toRingEquiv]
  exact krullDimNat_mvPowerSeries_fin O (mazurTangentDim ρ₀)

/-- **Exact Unobstructed Krull Dimension of $R^{\square}(\bar{\rho})$**. -/
theorem ringKrullDim_mazurUniversalFramedRing_unobstructed
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    ringKrullDim (mazurUniversalFramedRing O p ρ₀ hPhi).carrier =
      ringKrullDim O + mazurFramedTangentDim ρ₀ := by
  rw [ringKrullDim_eq_of_ringEquiv
    (mazurUniversalFramedUnobstructedCNLEquiv O p ρ₀ hPhi).equiv.toRingEquiv]
  exact ringKrullDim_mvPowerSeries_fin O (mazurFramedTangentDim ρ₀)
end GeneralNoetherianLocalPresentations

section DVRKrullDimensionBounds
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {k : Type u} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra O k] [IsResidueAlgebra O k]
  {G n : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype n] [DecidableEq n] (ρ₀ : ContinuousResidualRep G n k)
  (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)

/-- **Mazur's DVR Krull Dimension Inequality for $R^{\mathrm{versal}}(\bar{\rho})$**. -/
theorem mazur_dvr_krullDim_inequality_versal
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    (mazurTangentDim ρ₀ : ℤ) - (mazurObstructionDim ρ₀ : ℤ) + 1 ≤
      (krullDimNat (mazurVersalDeformationRing O p ρ₀ hPhi).carrier : ℤ) := by
  let _ := isObstructedPresentation_of_exists_cnlEquiv
    (exists_presentation_mazurVersalDeformationRing O p ρ₀ hPhi)
  exact IsObstructedPresentation.krullDimNat_dvr_sub_add_one_le (O := O) (mazurTangentDim ρ₀)
    (mazurObstructionDim ρ₀) (mazurVersalDeformationRing O p ρ₀ hPhi).carrier

/-- **Mazur's DVR Krull Dimension Inequality for $R(\bar{\rho})$**
(`\label{thm:ml-mazur-universal-deformation-ring}` (4), Mazur 1989, Section 1.6, Proposition 2). -/
theorem mazur_dvr_krullDim_inequality
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    (mazurTangentDim ρ₀ : ℤ) - (mazurObstructionDim ρ₀ : ℤ) + 1 ≤
      (krullDimNat (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier : ℤ) :=
  mazur_dvr_krullDim_inequality_versal O p ρ₀ hPhi

/-- **Mazur's DVR Krull Dimension Inequality for $R^{\square}(\bar{\rho})$**
(`\label{thm:ml-mazur-universal-deformation-ring}` (4)). -/
theorem mazur_dvr_krullDim_inequality_framed
    [Module.Finite k (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    (mazurFramedTangentDim ρ₀ : ℤ) - (mazurObstructionDim ρ₀ : ℤ) + 1 ≤
      (krullDimNat (mazurUniversalFramedRing O p ρ₀ hPhi).carrier : ℤ) := by
  let _ := isObstructedPresentation_of_exists_cnlEquiv
    (exists_presentation_mazurUniversalFramedRing O p ρ₀ hPhi)
  exact IsObstructedPresentation.krullDimNat_dvr_sub_add_one_le (O := O) (mazurFramedTangentDim ρ₀)
    (mazurObstructionDim ρ₀) (mazurUniversalFramedRing O p ρ₀ hPhi).carrier

/-- **Unobstructed DVR Krull Dimension of $R(\bar{\rho})$**
(`\label{thm:ml-mazur-universal-deformation-ring}` (4)): $\dim R(\bar{\rho}) = d_1 + 1$. -/
theorem krullDimNat_mazurUniversalDeformationRing_dvr_unobstructed
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom)
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    krullDimNat (mazurUniversalDeformationRing O p ρ₀ hPhi hcent).carrier =
      mazurTangentDim ρ₀ + 1 := by
  rw [krullDimNat_mazurUniversalDeformationRing_unobstructed O p ρ₀ hPhi hcent, krullDimNat_dvr,
    add_comm]

/-- **Unobstructed DVR Krull Dimension of $R^{\square}(\bar{\rho})$**:
$\dim R^{\square}(\bar{\rho}) = d_1^{\square} + 1$. -/
theorem krullDimNat_mazurUniversalFramedRing_dvr_unobstructed
    [Subsingleton (ContH2 k G (GaloisDeformation.AdjointModule ρ₀.hom))] :
    krullDimNat (mazurUniversalFramedRing O p ρ₀ hPhi).carrier =
      mazurFramedTangentDim ρ₀ + 1 := by
  rw [krullDimNat_eq_of_ringEquiv
    (mazurUniversalFramedUnobstructedCNLEquiv O p ρ₀ hPhi).equiv.toRingEquiv]
  exact krullDimNat_mvPowerSeries_dvr O (mazurFramedTangentDim ρ₀)
end DVRKrullDimensionBounds
end PresentationsAndKrullBounds
/-! ### 5. Classical Witnesses and Hypothesis Sharpness over $\mathbb{Z}_p$ and $\mathbb{F}_p$ -/
section ClassicalWitnessesAndSharpness
/-- Canonical `CNLEquiv` identifying `mvPowerSeriesCNLAlg O k 0` with `baseCNLAlg O k`. -/
noncomputable def mvPowerSeriesZeroCNLEquivBase (O k : Type u) [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [Field k] [Algebra O k]
    [IsResidueAlgebra O k] :
    CNLEquiv (mvPowerSeriesCNLAlg O k 0) (baseCNLAlg O k) :=
  CNLEquiv.symm
    { equiv := (MvPowerSeries.isEmptyEquiv (Fin 0) O).symm
      aug_comp := AlgHom.ext fun r ↦ (mvPowAug O k 0).commutes r }
section CoprimeTeichmullerRigidity
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype G] [DiscreteTopology G] {n : Type} [Fintype n] [DecidableEq n]
/-- For a finite discrete group `G` of order invertible in `ZMod p`, $d_1 = d_2 = 0$. -/
theorem mazurTangentDim_and_obstructionDim_eq_zero_of_isUnit_card
    (ρ₀ : ContinuousResidualRep G n (ZMod p)) (hcard : IsUnit (Fintype.card G : ZMod p)) :
    mazurTangentDim ρ₀ = 0 ∧ mazurObstructionDim ρ₀ = 0 := by
  have _ : Subsingleton (ContH1 (ZMod p) G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    subsingleton_contH1_of_isUnit_card hcard
  have _ : Subsingleton (ContH2 (ZMod p) G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    subsingleton_contH2_of_isUnit_card hcard
  exact ⟨Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton⟩

/-- **Teichmüller Rigidity Isomorphism over $\mathbb{Z}_p$**
(`\label{cor:ml-mazur-classical-witnesses}` (1)): $R(\bar{\rho}) \cong \mathbb{Z}_p$. -/
noncomputable def mazurCoprimePadicCNLEquiv (ρ₀ : ContinuousResidualRep G n (ZMod p))
    (hcard : IsUnit (Fintype.card G : ZMod p))
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    CNLEquiv (mazurUniversalDeformationRing ℤ_[p] p ρ₀
      (GaloisDeformation.satisfiesMazurPhiP_of_finite p G) hcent) (padicIntCNLAlg p) :=
  let _ : Subsingleton (ContH2 (ZMod p) G (GaloisDeformation.AdjointModule ρ₀.hom)) :=
    subsingleton_contH2_of_isUnit_card hcard
  let hd1 : mazurTangentDim ρ₀ = 0 :=
    (mazurTangentDim_and_obstructionDim_eq_zero_of_isUnit_card p ρ₀ hcard).1
  (mazurUniversalDeformationUnobstructedCNLEquiv ℤ_[p] p ρ₀
    (GaloisDeformation.satisfiesMazurPhiP_of_finite p G) hcent).trans
    ((cnlEquivMvPowerSeriesOfEq (O := ℤ_[p]) (k := ZMod p) hd1).trans
      (mvPowerSeriesZeroCNLEquivBase ℤ_[p] (ZMod p)))

/-- **Coprime Finite Group Teichmüller Rigidity over $\mathbb{Z}_p$**
(`\label{cor:ml-mazur-classical-witnesses}` (1)). -/
theorem mazur_coprime_teichmuller_rigidity (ρ₀ : ContinuousResidualRep G n (ZMod p))
    (hcard : IsUnit (Fintype.card G : ZMod p))
    (hcent : GaloisDeformation.HasScalarCentralizer ρ₀.hom) :
    mazurTangentDim ρ₀ = 0 ∧ mazurObstructionDim ρ₀ = 0 ∧
      Nonempty (CNLEquiv (mazurUniversalDeformationRing ℤ_[p] p ρ₀
        (GaloisDeformation.satisfiesMazurPhiP_of_finite p G) hcent) (padicIntCNLAlg p)) ∧
      krullDimNat (mazurUniversalDeformationRing ℤ_[p] p ρ₀
        (GaloisDeformation.satisfiesMazurPhiP_of_finite p G) hcent).carrier = 1 := by
  obtain ⟨hd1, hd2⟩ := mazurTangentDim_and_obstructionDim_eq_zero_of_isUnit_card p ρ₀ hcard
  let e := mazurCoprimePadicCNLEquiv p ρ₀ hcard hcent
  exact ⟨hd1, hd2, ⟨e⟩,
    (krullDimNat_eq_of_ringEquiv e.equiv.toRingEquiv).trans (krullDimNat_dvr ℤ_[p])⟩

/-- Unconditional specialization of `mazur_coprime_teichmuller_rigidity` to
`trivialResidualRep G (Fin 1) (ZMod p)`. -/
theorem mazur_coprime_trivial_gl1_rigidity (hcard : IsUnit (Fintype.card G : ZMod p)) :
    mazurTangentDim (trivialResidualRep G (Fin 1) (ZMod p)) = 0 ∧
      mazurObstructionDim (trivialResidualRep G (Fin 1) (ZMod p)) = 0 ∧
      Nonempty (CNLEquiv (mazurUniversalDeformationRingFinOne ℤ_[p] p
        (trivialResidualRep G (Fin 1) (ZMod p))
        (GaloisDeformation.satisfiesMazurPhiP_of_finite p G)) (padicIntCNLAlg p)) ∧
      krullDimNat (mazurUniversalDeformationRingFinOne ℤ_[p] p
        (trivialResidualRep G (Fin 1) (ZMod p))
        (GaloisDeformation.satisfiesMazurPhiP_of_finite p G)).carrier = 1 :=
  mazur_coprime_teichmuller_rigidity p (trivialResidualRep G (Fin 1) (ZMod p)) hcard
    (hasScalarCentralizer_residual_fin_one _)
end CoprimeTeichmullerRigidity

section TautologicalGL2Witness
/-- Tautological continuous residual representation $\mathrm{id} : \mathrm{GL}_2(\mathbb{F}_p) \to
\mathrm{GL}_2(\mathbb{F}_p)$ (`\label{cor:ml-mazur-classical-witnesses}` (2)). -/
def gl2ZModTautologicalRep (p : ℕ) [Fact p.Prime] :
    ContinuousResidualRep (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (Fin 2) (ZMod p) where
  hom := MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))
  isOpen_ker := by
    have hpre : ((MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))).ker :
        Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) =
        (Units.val : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) →
          Matrix (Fin 2) (Fin 2) (ZMod p)) ⁻¹' {(1 : Matrix (Fin 2) (Fin 2) (ZMod p))} := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.id_apply, Set.mem_preimage,
        Set.mem_singleton_iff, Units.ext_iff, Units.val_one]
    rw [hpre]
    exact (isOpen_discrete _).preimage Units.continuous_val

/-- `gl2ZModTautologicalRep p` satisfies `GaloisDeformation.HasScalarCentralizer` for every $p$. -/
theorem hasScalarCentralizer_gl2ZModTautologicalRep (p : ℕ) [Fact p.Prime] :
    GaloisDeformation.HasScalarCentralizer (gl2ZModTautologicalRep p).hom :=
  hasScalarCentralizer_id_gl2 (ZMod p)

/-- Mazur's universal deformation ring $R(\mathrm{id}) \in \widehat{\mathcal{C}}_{\mathbb{Z}_p}$
for `gl2ZModTautologicalRep p` (`\label{cor:ml-mazur-classical-witnesses}` (2)). -/
noncomputable def gl2ZModUniversalDeformationRing (p : ℕ) [Fact p.Prime] :
    CNLAlg ℤ_[p] (ZMod p) :=
  mazurUniversalDeformationRing ℤ_[p] p (gl2ZModTautologicalRep p)
    (satisfiesMazurPhiP_gl2_zmod p) (hasScalarCentralizer_gl2ZModTautologicalRep p)

/-- Universal pro-representing isomorphism for `gl2ZModUniversalDeformationRing p`. -/
noncomputable def gl2ZModUniversalDeformationIso (p : ℕ) [Fact p.Prime] :
    proRepFunctor (gl2ZModUniversalDeformationRing p) ≅
      contDeformationFunctor ℤ_[p] (gl2ZModTautologicalRep p) :=
  mazurUniversalDeformationIso ℤ_[p] p (gl2ZModTautologicalRep p)
    (satisfiesMazurPhiP_gl2_zmod p) (hasScalarCentralizer_gl2ZModTautologicalRep p)

/-- **Joint Tautological $\mathrm{GL}_2(\mathbb{F}_p)$ Universal Deformation Witness over
$\mathbb{Z}_p$** (`\label{cor:ml-mazur-classical-witnesses}` (2)). -/
theorem mazur_gl2_zmod_universal_witness (p : ℕ) [Fact p.Prime] :
    GaloisDeformation.SatisfiesMazurPhiP p (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) ∧
      GaloisDeformation.HasScalarCentralizer (gl2ZModTautologicalRep p).hom ∧
      mazurFramedTangentDim (gl2ZModTautologicalRep p) =
        mazurTangentDim (gl2ZModTautologicalRep p) + 3 ∧
      (mazurTangentDim (gl2ZModTautologicalRep p) : ℤ) -
          (mazurObstructionDim (gl2ZModTautologicalRep p) : ℤ) + 1 ≤
        (krullDimNat (gl2ZModUniversalDeformationRing p).carrier : ℤ) := by
  have _ : Finite (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :=
    Finite.of_injective (Units.val : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) → _)
      Units.val_injective
  have _ : Module.Finite (ZMod p)
      (ContH2 (ZMod p) (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))
        (GaloisDeformation.AdjointModule (gl2ZModTautologicalRep p).hom)) :=
    moduleFinite_contH2_adjointModule_of_finite (gl2ZModTautologicalRep p)
  have hgap := mazurFramedTangentDim_eq_add_framing p (gl2ZModTautologicalRep p)
    (satisfiesMazurPhiP_gl2_zmod p) (hasScalarCentralizer_gl2ZModTautologicalRep p)
  rw [Fintype.card_fin] at hgap
  exact ⟨satisfiesMazurPhiP_gl2_zmod p, hasScalarCentralizer_gl2ZModTautologicalRep p, hgap,
    mazur_dvr_krullDim_inequality ℤ_[p] p (gl2ZModTautologicalRep p)
      (satisfiesMazurPhiP_gl2_zmod p) (hasScalarCentralizer_gl2ZModTautologicalRep p)⟩
end TautologicalGL2Witness

section SharpnessSuite
/-- Trivial rank-two residual representation
$\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}) \to \mathrm{GL}_2(\mathbb{F}_p)$. -/
abbrev zmodTrivialGL2Rep (p : ℕ) [Fact p.Prime] :
    ContinuousResidualRep (Multiplicative (ZMod p)) (Fin 2) (ZMod p) :=
  trivialResidualRep (Multiplicative (ZMod p)) (Fin 2) (ZMod p)

/-- Trivial rank-one residual character on
$\prod_{i \in \mathbb{N}} \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$. -/
abbrev piZModTrivialGL1Rep (p : ℕ) [Fact p.Prime] :
    ContinuousResidualRep (∀ _ : ℕ, Multiplicative (ZMod p)) (Fin 1) (ZMod p) :=
  trivialResidualRep (∀ _ : ℕ, Multiplicative (ZMod p)) (Fin 1) (ZMod p)

/-- **Sharpness of Scalar Centralizer over $\mathbb{Z}_p$**
(`\label{cor:ml-mazur-classical-witnesses}` (3)). -/
theorem sharpness_dropping_scalarCentralizer_padicInt (p : ℕ) [Fact p.Prime] :
    ¬ GaloisDeformation.HasScalarCentralizer (zmodTrivialGL2Rep p).hom ∧
      ¬ HasSchlessingerH4 (contDeformationFunctor ℤ_[p] (zmodTrivialGL2Rep p)) ∧
      ¬ IsIso (mazurVersalHullNatTrans ℤ_[p] p (zmodTrivialGL2Rep p)
          (GaloisDeformation.satisfiesMazurPhiP_of_finite p (Multiplicative (ZMod p)))) ∧
      ¬ ∃ R : CNLAlg ℤ_[p] (ZMod p),
          Nonempty (proRepFunctor R ≅ contDeformationFunctor ℤ_[p] (zmodTrivialGL2Rep p)) := by
  have hnotH4 : ¬ HasSchlessingerH4 (contDeformationFunctor ℤ_[p] (zmodTrivialGL2Rep p)) :=
    not_hasSchlessingerH4_contDeformationFunctor_trivial_zmod ℤ_[p] p (ZMod p)
  have hnotIso : ¬ IsIso (mazurVersalHullNatTrans ℤ_[p] p (zmodTrivialGL2Rep p)
      (GaloisDeformation.satisfiesMazurPhiP_of_finite p (Multiplicative (ZMod p)))) :=
    (isIso_mazurVersalHullNatTrans_iff ℤ_[p] p (zmodTrivialGL2Rep p) _).not.mpr hnotH4
  refine ⟨not_hasScalarCentralizer_trivialResidualRep_fin_two, hnotH4, hnotIso, ?_⟩
  rintro ⟨R, ⟨iso⟩⟩
  exact hnotH4 (hasSchlessingerH4_of_proRepIso iso)

/-- **Sharpness of Mazur's $\Phi_p$ Condition over $\mathbb{Z}_p$**
(`\label{cor:ml-mazur-classical-witnesses}` (3)). -/
theorem sharpness_dropping_mazurPhiP_padicInt (p : ℕ) [Fact p.Prime] :
    ¬ GaloisDeformation.SatisfiesMazurPhiP p (∀ _ : ℕ, Multiplicative (ZMod p)) ∧
      ¬ HasSchlessingerH3 (contDeformationFunctor ℤ_[p] (piZModTrivialGL1Rep p)) ∧
      ¬ HasSchlessingerH3 (contFramedDeformationFunctor ℤ_[p] (piZModTrivialGL1Rep p)) ∧
      ¬ ∃ R : CNLAlg ℤ_[p] (ZMod p),
          Nonempty (proRepFunctor R ≅ contDeformationFunctor ℤ_[p] (piZModTrivialGL1Rep p)) := by
  have hnotH3 : ¬ HasSchlessingerH3 (contDeformationFunctor ℤ_[p] (piZModTrivialGL1Rep p)) :=
    not_hasSchlessingerH3_contDeformationFunctor_pi_zmod p ℤ_[p]
  have hnotH3Fr :
      ¬ HasSchlessingerH3 (contFramedDeformationFunctor ℤ_[p] (piZModTrivialGL1Rep p)) :=
    (hasSchlessingerH3_contFramed_iff_contDeformation ℤ_[p] (piZModTrivialGL1Rep p)).not.mpr hnotH3
  refine ⟨GaloisDeformation.not_satisfiesMazurPhiP_pi_zmod p, hnotH3, hnotH3Fr, ?_⟩
  rintro ⟨R, ⟨iso⟩⟩
  exact hnotH3 (hasSchlessingerH3_of_proRepIso iso)

section ModTwoObstructedWitness
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Trivial character $\mathbb{Z}/2\mathbb{Z} \to \mathrm{GL}_1(\mathbb{F}_2)$. -/
abbrev modTwoTrivialGL1Rep :
    ContinuousResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2) :=
  trivialResidualRep (Multiplicative (ZMod 2)) (Fin 1) (ZMod 2)

/-- Case elimination over `Multiplicative (ZMod 2)` at `1` and `Multiplicative.ofAdd 1`. -/
theorem forall_multiplicative_zmod_two {P : Multiplicative (ZMod 2) → Prop}
    (h0 : P 1) (h1 : P (Multiplicative.ofAdd 1)) (g : Multiplicative (ZMod 2)) : P g := by
  change P (Multiplicative.ofAdd (Multiplicative.toAdd g))
  generalize Multiplicative.toAdd g = a
  fin_cases a
  · exact h0
  · exact h1

private theorem charTwo_add_self_eq_zero {R : Type*} [Ring R] [Algebra (ZMod 2) R] (x : R) :
    x + x = 0 := by
  have htwo : algebraMap (ZMod 2) R (1 + 1) = 0 := map_zero _
  rw [map_add, map_one] at htwo
  calc x + x = 1 * x + 1 * x := by rw [one_mul]
    _ = (1 + 1) * x := (add_mul 1 1 x).symm
    _ = 0 := by rw [htwo, zero_mul]

/-- For `ρ : ContFramedLift modTwoTrivialGL1Rep A`, `ρ(1)_{0,0} - 1 ∈ 𝔪_A` has square `0`. -/
theorem modTwo_lift_sub_one_mem_and_sq_zero {A : ArtinLocalAlg (ZMod 2) (ZMod 2)}
    (ρ : ContFramedLift modTwoTrivialGL1Rep A) :
    let u : A.obj.left :=
      ((ρ.hom (Multiplicative.ofAdd 1) :
        Matrix.GeneralLinearGroup (Fin 1) A.obj.left) : Matrix (Fin 1) (Fin 1) A.obj.left) 0 0
    u - 1 ∈ maximalIdeal A.obj.left ∧ (u - 1) * (u - 1) = 0 := by
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let u : A.obj.left := ((ρ.hom σ : Matrix.GeneralLinearGroup (Fin 1) A.obj.left) :
    Matrix (Fin 1) (Fin 1) A.obj.left) 0 0
  have ha_max : u - 1 ∈ maximalIdeal A.obj.left := by
    rw [← ArtinLocalAlg.augmentation_eq_zero_iff, map_sub, map_one]
    have haug := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 1) (ZMod 2) ↦
      (M : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0) (ρ.map_augmentation_hom σ)
    rw [Matrix.GeneralLinearGroup.map_apply] at haug
    exact sub_eq_zero.mpr haug
  have hu_sq : u * u = 1 := by
    have hgl : ρ.hom σ * ρ.hom σ = 1 := by
      rw [← ρ.hom.map_mul, show σ * σ = 1 by decide, ρ.hom.map_one]
    have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 1) A.obj.left ↦
      (M : Matrix (Fin 1) (Fin 1) A.obj.left) 0 0) hgl
    rwa [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.one_apply_eq] at h00
  have ha_sq : (u - 1) * (u - 1) = 0 := by
    rw [show (u - 1) * (u - 1) = u * u - (u + u) + 1 by ring, hu_sq,
      charTwo_add_self_eq_zero u, sub_zero, charTwo_add_self_eq_zero 1]
  exact ⟨ha_max, ha_sq⟩

/-- Continuous framed lift of `modTwoTrivialGL1Rep` attached to `x ∈ {a ∈ 𝔪_A | a^2 = 0}`. -/
noncomputable def modTwoFramedLiftOfSqZero {A : ArtinLocalAlg (ZMod 2) (ZMod 2)}
    (x : (sqZeroMaxIdealDefFunctor (ZMod 2) (ZMod 2)).obj A) :
    ContFramedLift modTwoTrivialGL1Rep A :=
  let u : GaloisDeformation.kerAugmentationGL (Fin 1) A :=
    GaloisDeformation.scalarOneAddMaximal (n := Fin 1) A x.1 x.2.1
  have hu_sq : u.1 * u.1 = 1 := by
    apply Units.ext
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Units.val_mul, Units.val_one,
      Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      GaloisDeformation.scalarOneAddMaximal_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    calc (1 + x.1) * (1 + x.1) = 1 + (x.1 + x.1) + x.1 * x.1 := by ring
      _ = 1 := by rw [charTwo_add_self_eq_zero x.1, x.2.2, add_zero, add_zero]
  { toFramedLift :=
      { hom :=
          { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else u.1
            map_one' := by simp
            map_mul' := forall_multiplicative_zmod_two (fun _ ↦ by simp)
              (forall_multiplicative_zmod_two (by simp) (by
                have h11 : Multiplicative.toAdd
                    (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1) = 0 := by decide
                have hne : (1 : ZMod 2) ≠ 0 := by decide
                simp [h11, hne, hu_sq])) }
        augmentation_map := fun _ ↦ by
          dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
          split_ifs
          · exact map_one _
          · exact GaloisDeformation.map_augmentation_kerAugmentationGL u }
    isOpen_ker := isOpen_discrete _ }

/-- On `Fin 1`, strict equivalence of continuous framed lifts is equality. -/
theorem areContStrictlyEquivalent_fin_one_iff {O k G : Type u} [CommRing O] [Field k]
    [Algebra O k] [Group G] [TopologicalSpace G] {ρ₀ : ContinuousResidualRep G (Fin 1) k}
    {A : ArtinLocalAlg O k} {ρ₁ ρ₂ : ContFramedLift ρ₀ A} :
    AreContStrictlyEquivalent ρ₁ ρ₂ ↔ ρ₁ = ρ₂ := by
  rw [areContStrictlyEquivalent_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ⟨1, by rw [one_smul, h]⟩⟩
  rw [← hu]
  have hm : (u.1 : Matrix (Fin 1) (Fin 1) A.obj.left) 0 0 - 1 ∈ maximalIdeal A.obj.left := by
    have h00 := (GaloisDeformation.mem_kerAugmentationGL_iff (u := u.1)).mp u.2 0 0
    rwa [Matrix.one_apply_eq] at h00
  have hu_eq : u = GaloisDeformation.scalarOneAddMaximal (n := Fin 1) A
      ((u.1 : Matrix (Fin 1) (Fin 1) A.obj.left) 0 0 - 1) hm := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0,
      GaloisDeformation.scalarOneAddMaximal_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      add_sub_cancel]
  rw [hu_eq, ContFramedLift.scalarOneAddMaximal_smul]

/-- Componentwise bijection `ContDeformation modTwoTrivialGL1Rep A ≃ {a ∈ 𝔪_A | a^2 = 0}`. -/
noncomputable def modTwoDeformationEquivSqZero (A : ArtinLocalAlg (ZMod 2) (ZMod 2)) :
    ContDeformation modTwoTrivialGL1Rep A ≃
      (sqZeroMaxIdealDefFunctor (ZMod 2) (ZMod 2)).obj A where
  toFun := Quotient.lift (fun ρ : ContFramedLift modTwoTrivialGL1Rep A ↦
      ⟨((ρ.hom (Multiplicative.ofAdd 1) : Matrix.GeneralLinearGroup (Fin 1) A.obj.left) :
          Matrix (Fin 1) (Fin 1) A.obj.left) 0 0 - 1, modTwo_lift_sub_one_mem_and_sq_zero ρ⟩)
    (fun _ _ h ↦ by rw [areContStrictlyEquivalent_fin_one_iff.mp h])
  invFun x := ContDeformation.mk (modTwoFramedLiftOfSqZero x)
  left_inv := ContDeformation.ind fun ρ ↦
    congrArg ContDeformation.mk <| ContFramedLift.ext <| MonoidHom.ext <|
      forall_multiplicative_zmod_two (by rw [map_one, map_one]) (by
        apply Units.ext
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        change ((if (1 : ZMod 2) = 0 then (1 : Matrix.GeneralLinearGroup (Fin 1) A.obj.left)
          else (GaloisDeformation.scalarOneAddMaximal (n := Fin 1) A _ _).1) :
          Matrix (Fin 1) (Fin 1) A.obj.left) 0 0 = _
        simp only [hne, ↓reduceIte, GaloisDeformation.scalarOneAddMaximal_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply_eq]
        change 1 + (((ρ.hom (Multiplicative.ofAdd 1) : _) :
            Matrix (Fin 1) (Fin 1) A.obj.left) 0 0 - 1) =
          ((ρ.hom (Multiplicative.ofAdd 1) : _) : Matrix (Fin 1) (Fin 1) A.obj.left) 0 0
        ring)
  right_inv x := Subtype.ext <| by
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    change ((if (1 : ZMod 2) = 0 then (1 : Matrix.GeneralLinearGroup (Fin 1) A.obj.left)
      else (GaloisDeformation.scalarOneAddMaximal (n := Fin 1) A x.1 x.2.1).1) :
      Matrix (Fin 1) (Fin 1) A.obj.left) 0 0 - 1 = x.1
    simp only [hne, ↓reduceIte, GaloisDeformation.scalarOneAddMaximal_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq, add_sub_cancel_left]

/-- Natural isomorphism identifying `contDeformationFunctor (ZMod 2) modTwoTrivialGL1Rep` with
`sqZeroMaxIdealDefFunctor (ZMod 2) (ZMod 2)` via $\chi \mapsto \chi(1) - 1$. -/
noncomputable def contDeformationModTwoNatIso :
    contDeformationFunctor (ZMod 2) modTwoTrivialGL1Rep ≅
      sqZeroMaxIdealDefFunctor (ZMod 2) (ZMod 2) :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso (modTwoDeformationEquivSqZero A)) fun {A B} f ↦ by
    ext x
    obtain ⟨ρ, rfl⟩ := ContDeformation.mk_surjective x
    apply Subtype.ext
    change ((ContFramedLift.map f ρ).hom (Multiplicative.ofAdd 1) :
        Matrix (Fin 1) (Fin 1) B.obj.left) 0 0 - 1 =
      f.hom.left.hom (((ρ.hom (Multiplicative.ofAdd 1) :
        Matrix (Fin 1) (Fin 1) A.obj.left) 0 0) - 1)
    rw [ContFramedLift.map_hom_apply, Matrix.GeneralLinearGroup.map_apply,
      map_sub f.hom.left.hom, map_one f.hom.left.hom]
    rfl

/-- Mazur's universal deformation ring $R(\bar{\rho}_{\mathrm{mod}\,2})$ over $\mathbb{F}_2$. -/
noncomputable def mazurModTwoUniversalRing : CNLAlg (ZMod 2) (ZMod 2) :=
  mazurUniversalDeformationRingFinOne (ZMod 2) 2 modTwoTrivialGL1Rep
    (GaloisDeformation.satisfiesMazurPhiP_of_finite 2 (Multiplicative (ZMod 2)))

/-- **Explicit Presentation Isomorphism $R(\bar{\rho}_{\mathrm{mod}\,2}) \cong
\mathbb{F}_2[\![X_0]\!] / (X_0^2)$** (`\label{cor:ml-mazur-classical-witnesses}` (3)). -/
noncomputable def mazurModTwoUniversalCNLEquiv :
    CNLEquiv mazurModTwoUniversalRing (sqZeroQuotCNLAlg (ZMod 2)) :=
  (proYonedaIsoEquiv (sqZeroQuotCNLAlg (ZMod 2)) mazurModTwoUniversalRing).symm
    ((sqZeroQuotNatIso (ZMod 2)) ≪≫ contDeformationModTwoNatIso.symm ≪≫
      (mazurUniversalDeformationIsoFinOne (ZMod 2) 2 modTwoTrivialGL1Rep
        (GaloisDeformation.satisfiesMazurPhiP_of_finite 2 (Multiplicative (ZMod 2)))).symm)

/-- The Krull dimension of `mazurModTwoUniversalRing` over $\mathbb{F}_2$ equals `0`. -/
@[simp] theorem krullDimNat_mazurModTwoUniversalRing :
    krullDimNat mazurModTwoUniversalRing.carrier = 0 :=
  (krullDimNat_eq_of_ringEquiv mazurModTwoUniversalCNLEquiv.equiv.toRingEquiv).trans
    (krullDimNat_field_quotient_X_sq (ZMod 2))

private theorem smul_modTwo_adjoint_eq_self (g : Multiplicative (ZMod 2))
    (m : GaloisDeformation.AdjointModule modTwoTrivialGL1Rep.hom) : g • m = m := by
  apply GaloisDeformation.AdjointModule.ext
  have h1 : modTwoTrivialGL1Rep.hom g = 1 := rfl
  rw [GaloisDeformation.AdjointModule.smul_toMatrix, h1, inv_one, Units.val_one, Matrix.one_mul,
    Matrix.mul_one]

private theorem modTwo_zmod_smul_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (x : M) : x + x = 0 := by
  have htwo : ((1 : ZMod 2) + 1) = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [htwo, zero_smul]

/-- For $\bar{\rho}_{\mathrm{mod}\,2} : \mathbb{Z}/2\mathbb{Z} \to \mathrm{GL}_1(\mathbb{F}_2)$ over
$\mathbb{F}_2$, the obstruction dimension $d_2 = \dim_{\mathbb{F}_2} H^2_{\mathrm{cont}}$ is `1`. -/
theorem mazurObstructionDim_modTwo_trivial_gl1 :
    mazurObstructionDim modTwoTrivialGL1Rep = 1 := by
  let G₂ := Multiplicative (ZMod 2)
  let M := GaloisDeformation.AdjointModule modTwoTrivialGL1Rep.hom
  let σ : G₂ := Multiplicative.ofAdd 1
  have _ : Module.Finite (ZMod 2) (ContH2 (ZMod 2) G₂ M) :=
    moduleFinite_contH2_adjointModule_of_finite modTwoTrivialGL1Rep
  have hd1 : mazurTangentDim modTwoTrivialGL1Rep = 1 :=
    (finrank_tangentSpace_contDeformationFunctor (ZMod 2) modTwoTrivialGL1Rep).symm.trans
      (finrank_tangentSpace_zmod_trivial_gl1 2 (ZMod 2)).1
  have hge : 1 ≤ mazurObstructionDim modTwoTrivialGL1Rep := by
    have hbd := krullDimNat_mazurUniversalDeformationRing_bound (ZMod 2) 2 modTwoTrivialGL1Rep
      (GaloisDeformation.satisfiesMazurPhiP_of_finite 2 G₂)
      (hasScalarCentralizer_residual_fin_one modTwoTrivialGL1Rep)
    change krullDimNat (ZMod 2) + mazurTangentDim modTwoTrivialGL1Rep ≤
      krullDimNat mazurModTwoUniversalRing.carrier + mazurObstructionDim modTwoTrivialGL1Rep at hbd
    rw [krullDimNat_field, hd1, krullDimNat_mazurModTwoUniversalRing] at hbd
    omega
  let evalZ2 : ContZ2 (ZMod 2) G₂ M →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z ↦ (z.1 (σ, σ) - z.1 (1, 1)).toMatrix 0 0
      map_add' := fun z₁ z₂ ↦ by
        change ((z₁.1 (σ, σ) + z₂.1 (σ, σ)) - (z₁.1 (1, 1) + z₂.1 (1, 1))).toMatrix 0 0 = _
        rw [show (z₁.1 (σ, σ) + z₂.1 (σ, σ)) - (z₁.1 (1, 1) + z₂.1 (1, 1)) =
          (z₁.1 (σ, σ) - z₁.1 (1, 1)) + (z₂.1 (σ, σ) - z₂.1 (1, 1)) by abel]
        rfl
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply]
        change (c • z.1 (σ, σ) - c • z.1 (1, 1)).toMatrix 0 0 = _
        rw [← smul_sub]
        rfl }
  have hker_le : contTwoCoboundarySubmodule (ZMod 2) G₂ M ≤ LinearMap.ker evalZ2 := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    have hσσ : (contD1LinearMap (ZMod 2) G₂ M f).1 (σ, σ) = -f.1 1 := by
      rw [coe_contD1LinearMap_apply, smul_modTwo_adjoint_eq_self, show σ * σ = 1 by decide]
      calc f.1 σ - f.1 1 + f.1 σ = (f.1 σ + f.1 σ) - f.1 1 := by abel
        _ = -f.1 1 := by rw [modTwo_zmod_smul_add_self (f.1 σ), zero_sub]
    have h11 : (contD1LinearMap (ZMod 2) G₂ M f).1 (1, 1) = f.1 1 := by
      rw [coe_contD1LinearMap_apply, one_smul, mul_one, sub_self, zero_add]
    have hdiff0 : (contD1LinearMap (ZMod 2) G₂ M f).1 (σ, σ) -
        (contD1LinearMap (ZMod 2) G₂ M f).1 (1, 1) = 0 := by
      rw [hσσ, h11, neg_sub_left, modTwo_zmod_smul_add_self (f.1 1), neg_zero]
    change ((contD1LinearMap (ZMod 2) G₂ M f).1 (σ, σ) -
      (contD1LinearMap (ZMod 2) G₂ M f).1 (1, 1)).toMatrix 0 0 = 0
    rw [hdiff0]
    rfl
  let evalH2 := Submodule.liftQ (contTwoCoboundarySubmodule (ZMod 2) G₂ M) evalZ2 hker_le
  have hinj : Function.Injective evalH2 := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun ξ hξ ↦ ?_)
    obtain ⟨z, rfl⟩ := contH2Mk_surjective (ZMod 2) G₂ M ξ
    have hσσ_eq : z.1 (σ, σ) = z.1 (1, 1) := sub_eq_zero.mp <|
      GaloisDeformation.AdjointModule.ext <| Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        exact hξ
    have hg1 : ∀ g : G₂, z.1 (g, 1) = z.1 (1, 1) := fun g ↦ by
      have hc := z.2.2 g 1 1
      rw [smul_modTwo_adjoint_eq_self, mul_one, mul_one, sub_add_cancel] at hc
      exact (sub_eq_zero.mp hc).symm
    have h1l : ∀ l : G₂, z.1 (1, l) = z.1 (1, 1) := fun l ↦ by
      have hc := z.2.2 1 1 l
      rw [one_smul, mul_one, one_mul, sub_self, zero_add] at hc
      exact sub_eq_zero.mp hc
    rw [Submodule.mem_bot, contH2Mk_eq_zero_iff, mem_contTwoCoboundarySubmodule_iff]
    refine ⟨fun _ ↦ z.1 (1, 1), IsLocallyConstant.const _, fun g h ↦ ?_⟩
    rw [smul_modTwo_adjoint_eq_self, sub_self, zero_add]
    exact forall_multiplicative_zmod_two (P := fun g ↦ ∀ l : G₂, z.1 (1, 1) = z.1 (g, l))
      (fun l ↦ (h1l l).symm) (forall_multiplicative_zmod_two (hg1 σ).symm hσσ_eq.symm) g h
  have hle : mazurObstructionDim modTwoTrivialGL1Rep ≤ 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at h
  exact le_antisymm hle hge

/-- **Obstructed Characteristic-$2$ Sharpness Witness**
(`\label{cor:ml-mazur-classical-witnesses}` (3)): $d_1 = 1$, $d_2 = 1$, non-vanishing `ContH2`
obstruction, and $\dim R(\bar{\rho}_{\mathrm{mod}\,2}) = 0$. -/
theorem sharpness_modTwo_obstructed_zeroDim :
    mazurTangentDim modTwoTrivialGL1Rep = 1 ∧
      mazurObstructionDim modTwoTrivialGL1Rep = 1 ∧
      (contDeformationObstructionTheory (ZMod 2) modTwoTrivialGL1Rep).ob
        (ArtinLocalAlg.cubeAlgToDualNumbers (ZMod 2) (ZMod 2))
        (modTwoDualContDeformation (ZMod 2)) ≠ 0 ∧
      krullDimNat mazurModTwoUniversalRing.carrier = 0 :=
  ⟨(finrank_tangentSpace_contDeformationFunctor (ZMod 2) modTwoTrivialGL1Rep).symm.trans
      (finrank_tangentSpace_zmod_trivial_gl1 2 (ZMod 2)).1,
    mazurObstructionDim_modTwo_trivial_gl1,
    contDeformationObstruction_zmodTwo_ne_zero,
    krullDimNat_mazurModTwoUniversalRing⟩
end ModTwoObstructedWitness
end SharpnessSuite
end ClassicalWitnessesAndSharpness

end MazurDeformation
