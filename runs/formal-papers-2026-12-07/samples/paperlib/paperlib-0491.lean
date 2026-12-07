public section

noncomputable section

open Matrix Subgroup MeasureTheory

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeDegree

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoprime

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeComm

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeOp

open scoped BigOperators MatrixGroups Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeAdjoint

section CommutativityAndSpectral

theorem unramifiedHeckeSubalgebra_comm_and_reduced (N : ℕ) (hN : 0 < N)
    {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    [FiniteDimensional ℂ (PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂)]
    {D : Set SiegelUpperHalf}
    (hD : IsFundamentalDomain (projSubgroup (gamma0SiegelSubgroup N)) D siegelVolume)
    (hDfin : siegelVolume D < ⊤) :
    (∀ A B : unramifiedHeckeSubalgebra N hN k₁ k₂ hk, A * B = B * A) ∧
    (∀ A : unramifiedHeckeSubalgebra N hN k₁ k₂ hk, ∀ n : ℕ, A ^ n = 0 → A = 0) := by
  let S := PetSiegelCuspSpace (gamma0SiegelSubgroup N) k₁ k₂
  let T := unramifiedHeckeFamily N hN k₁ k₂ hk
  have hcomm_gen : ∀ x ∈ Set.range T, ∀ y ∈ Set.range T, Commute x y := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact unramifiedHeckeFamily_commute N hN hk hD hDfin i j
  constructor
  · intro A B
    apply Subtype.ext
    change A.1 * B.1 = B.1 * A.1
    have hcomm_left : ∀ x ∈ Set.range T, Commute x B.1 := fun x hx ↦
      Algebra.adjoin_induction (p := fun y _ ↦ Commute x y)
        (fun y hy ↦ hcomm_gen x hx y hy)
        (fun c ↦ (Algebra.commutes c x).symm)
        (fun _ _ _ _ h1 h2 ↦ h1.add_right h2)
        (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) B.2
    exact Algebra.adjoin_induction (p := fun x _ ↦ Commute x B.1)
      hcomm_left
      (fun c ↦ Algebra.commutes c B.1)
      (fun _ _ _ _ h1 h2 ↦ h1.add_left h2)
      (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) A.2
  · intro A n hAn
    have hact_scalar : ∀ (χ : UnramifiedHeckeIdx N → ℂ) (X : Module.End ℂ S),
        X ∈ unramifiedHeckeSubalgebra N hN k₁ k₂ hk →
        ∃ c : ℂ, ∀ F ∈ ⨅ idx, Module.End.eigenspace (T idx) (χ idx), X F = c • F := by
      intro χ X hX
      refine Algebra.adjoin_induction
        (p := fun Y _ ↦ ∃ c : ℂ, ∀ F ∈ ⨅ idx, Module.End.eigenspace (T idx) (χ idx), Y F = c • F)
        (fun Y hY ↦ by
          obtain ⟨idx, rfl⟩ := hY
          refine ⟨χ idx, fun F hF ↦ ?_⟩
          exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hF idx))
        (fun c ↦ ⟨c, fun F _ ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩)
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, fun F hF ↦ by
          simp [LinearMap.add_apply, h₁ F hF, h₂ F hF, add_smul]⟩)
        (fun X₁ X₂ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, fun F hF ↦ by
          rw [mul_apply_eq_comp, h₂ F hF, map_smul, h₁ F hF, smul_smul, mul_comm]⟩) hX
    have hkill_eig : ∀ (χ : UnramifiedHeckeIdx N → ℂ),
        ∀ F ∈ ⨅ idx, Module.End.eigenspace (T idx) (χ idx), A.1 F = 0 := by
      intro χ F hF
      obtain ⟨c, hc⟩ := hact_scalar χ A.1 A.2
      have hpow : ∀ m : ℕ, (A.1 ^ m) F = c ^ m • F := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hc F hF, smul_smul, ← pow_succ]
      have hzero : (A.1 ^ n) F = 0 := by
        have hval : A.1 ^ n = 0 := by simpa using congrArg Subtype.val hAn
        rw [hval]; simp
      rw [hpow n] at hzero
      rcases smul_eq_zero.mp hzero with hcn | hF0
      · rw [hc F hF, eq_zero_of_pow_eq_zero hcn, zero_smul]
      · rw [hF0, map_zero]
    have htop : ⨆ χ : UnramifiedHeckeIdx N → ℂ,
        ⨅ idx, Module.End.eigenspace (T idx) (χ idx) = ⊤ := by
      have hcnt : Countable (projSubgroup (gamma0SiegelSubgroup N)) := by
        have _ := countable_gamma0SiegelSubgroup N
        exact @countable_projSubgroup _ (countable_gamma0SiegelSubgroup N)
      have hΓ : ∀ γ ∈ gamma0SiegelSubgroup N, gspSimilitude γ.1 = 1 :=
        fun _ hγ ↦ gamma0SiegelSubgroup_similitude_one N hγ
      exact @LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ℂ S _
        (@siegelPeterssonNormed _ hcnt hΓ k₁ k₂ hk D hD hDfin)
        (@siegelPeterssonInnerProductSpace _ hcnt hΓ k₁ k₂ hk D hD hDfin) _ _ T
        (fun idx F G ↦ unramifiedHeckeFamily_selfAdjoint N hN hk hD hDfin idx F G)
        (fun i j _ ↦ unramifiedHeckeFamily_commute N hN hk hD hDfin i j)
    apply Subtype.ext
    change A.1 = 0
    refine LinearMap.ext fun F ↦ ?_
    have hker : ⨆ χ : UnramifiedHeckeIdx N → ℂ,
        ⨅ idx, Module.End.eigenspace (T idx) (χ idx) ≤ LinearMap.ker A.1 :=
      iSup_le fun χ F' hF' ↦ LinearMap.mem_ker.mpr (hkill_eig χ F' hF')
    rw [htop] at hker
    exact LinearMap.mem_ker.mp (hker trivial)

end CommutativityAndSpectral
end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeAdjoint
end
end
