public section

namespace Papers.arxiv_2601_04143

open Polynomial

open scoped IntermediateField

scoped instance instAlgebraResidueFieldQuotientMap (R B : Type*) [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] :
    Algebra (IsLocalRing.ResidueField R)
      (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) :=
  inferInstanceAs <| Algebra (R ⧸ IsLocalRing.maximalIdeal R) _

scoped instance instIsScalarTowerResidueFieldQuotientMap (R B : Type*) [CommRing R]
    [IsLocalRing R] [CommRing B] [Algebra R B] :
    IsScalarTower R (IsLocalRing.ResidueField R)
      (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) :=
  inferInstanceAs <| IsScalarTower R (R ⧸ IsLocalRing.maximalIdeal R) _

theorem exists_idempotent_away_equiv_of_finite {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Module.Finite k A] (s : A) :
    ∃ (u : A) (N : ℕ), s ^ N * (1 - s * u) = 0 ∧ IsIdempotentElem ((s * u) ^ N) ∧
      Nonempty (Localization.Away ((s * u) ^ N) ≃ₐ[A] Localization.Away s) := by
  by_cases hnil : IsNilpotent s
  · obtain ⟨N, hN⟩ := hnil
    refine ⟨0, N + 1, by simp [pow_succ, hN], by simp [IsIdempotentElem], ⟨?_⟩⟩
    have h0 : s ^ (N + 1) = 0 := by rw [pow_succ, hN, zero_mul]
    have : Subsingleton (Localization.Away ((s * 0) ^ (N + 1))) :=
      IsLocalization.subsingleton (M := Submonoid.powers ((s * 0) ^ (N + 1))) ⟨1, by simp⟩
    have : Subsingleton (Localization.Away s) :=
      IsLocalization.subsingleton (M := Submonoid.powers s) ⟨N + 1, h0⟩
    have hu₁ : IsUnit (algebraMap A (Localization.Away s) ((s * 0) ^ (N + 1))) := by
      rw [Subsingleton.elim (algebraMap A (Localization.Away s) ((s * 0) ^ (N + 1))) 1]
      exact isUnit_one
    have hu₂ : IsUnit (algebraMap A (Localization.Away ((s * 0) ^ (N + 1))) s) := by
      rw [Subsingleton.elim (algebraMap A (Localization.Away ((s * 0) ^ (N + 1))) s) 1]
      exact isUnit_one
    let φ : Localization.Away ((s * 0) ^ (N + 1)) →ₐ[A] Localization.Away s :=
      IsLocalization.Away.liftAlgHom (A := A)
        (f := Algebra.ofId A (Localization.Away s)) ((s * 0) ^ (N + 1)) hu₁
    let ψ : Localization.Away s →ₐ[A] Localization.Away ((s * 0) ^ (N + 1)) :=
      IsLocalization.Away.liftAlgHom (A := A)
        (f := Algebra.ofId A (Localization.Away ((s * 0) ^ (N + 1)))) s hu₂
    exact AlgEquiv.ofAlgHom φ ψ
      (AlgHom.ext fun _ => Subsingleton.elim _ _) (AlgHom.ext fun _ => Subsingleton.elim _ _)
  · have hsint : IsIntegral k s := Algebra.IsIntegral.isIntegral s
    let f := minpoly k s
    have hfne : f ≠ 0 := (minpoly.monic hsint).ne_zero
    let N := f.natTrailingDegree
    have hdvd : X ^ N ∣ f :=
      X_pow_dvd_iff.mpr fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
    obtain ⟨g, hg⟩ := hdvd
    have hc : g.coeff 0 ≠ 0 := by
      have hcoeff : f.coeff N = g.coeff 0 := by
        rw [hg, coeff_X_pow_mul']
        simp
      rw [← hcoeff]
      exact coeff_natTrailingDegree_ne_zero.mpr hfne
    let c := g.coeff 0
    let P : k[X] := -(C c⁻¹ * g.divX)
    have hgP : C c⁻¹ * g = 1 - X * P := by
      have hdiv := X_mul_divX_add g
      have hc' : g.coeff 0 = c := rfl
      rw [hc'] at hdiv
      calc
        C c⁻¹ * g = C c⁻¹ * (X * g.divX + C c) := by rw [hdiv]
        _ = C c⁻¹ * C c + X * (C c⁻¹ * g.divX) := by ring
        _ = 1 - X * P := by
          rw [← C_mul, inv_mul_cancel₀ hc, C_1]
          simp [P]
    let u := aeval s P
    have hrel : s ^ N * (1 - s * u) = 0 := by
      have hfs : aeval s f = 0 := minpoly.aeval k s
      have hgs : s ^ N * aeval s g = 0 := by
        simpa [hg] using hfs
      calc
        s ^ N * (1 - s * u) = s ^ N * aeval s (1 - X * P) := by simp [u]
        _ = s ^ N * aeval s (C c⁻¹ * g) := by rw [← hgP]
        _ = algebraMap k A c⁻¹ * (s ^ N * aeval s g) := by
          simp only [map_mul, aeval_C]
          ring
        _ = 0 := by rw [hgs, mul_zero]
    have hsu1 : s ^ N * (s * u) = s ^ N := by
      rw [← sub_eq_zero]
      calc
        s ^ N * (s * u) - s ^ N = -(s ^ N * (1 - s * u)) := by ring
        _ = 0 := by rw [hrel, neg_zero]
    have hsu_pow : ∀ m : ℕ, s ^ N * (s * u) ^ m = s ^ N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mul_assoc, ih, hsu1]
    have he_idem : IsIdempotentElem ((s * u) ^ N) := by
      change (s * u) ^ N * (s * u) ^ N = (s * u) ^ N
      calc
        (s * u) ^ N * (s * u) ^ N = u ^ N * (s ^ N * (s * u) ^ N) := by
          rw [mul_pow]
          ring
        _ = u ^ N * s ^ N := by rw [hsu_pow N]
        _ = (s * u) ^ N := by rw [mul_pow, mul_comm]
    refine ⟨u, N, hrel, he_idem, ⟨?_⟩⟩
    let e := (s * u) ^ N
    have h_e_unit_s : IsUnit (algebraMap A (Localization.Away s) e) := by
      have hsN_unit : IsUnit (algebraMap A (Localization.Away s) (s ^ N)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit s).pow N
      have h1 : algebraMap A (Localization.Away s) (s ^ N) *
          (1 - algebraMap A (Localization.Away s) (s * u)) = 0 := by
        simpa [map_sub, map_one] using congrArg (algebraMap A (Localization.Away s)) hrel
      have h2 : 1 - algebraMap A (Localization.Away s) (s * u) = 0 :=
        hsN_unit.mul_right_injective (by simpa [mul_zero] using h1)
      have h3 : algebraMap A (Localization.Away s) (s * u) = 1 :=
        (sub_eq_zero.mp h2).symm
      have he1 : algebraMap A (Localization.Away s) e = 1 := by
        simp [e, map_pow, h3]
      rw [he1]
      exact isUnit_one
    have h_s_unit_e : IsUnit (algebraMap A (Localization.Away e) s) := by
      cases hN : N with
      | zero =>
        have hsu : s * u = 1 := by
          rw [hN, pow_zero, one_mul, sub_eq_zero] at hrel
          exact hrel.symm
        exact IsUnit.map _ (IsUnit.of_mul_eq_one u hsu)
      | succ M =>
        have hdvd_e : s ∣ e := ⟨u * (s * u) ^ M, by dsimp [e]; rw [hN, pow_succ']; ring⟩
        exact IsLocalization.Away.isUnit_of_dvd e hdvd_e
    let φ : Localization.Away e →ₐ[A] Localization.Away s :=
      IsLocalization.Away.liftAlgHom (A := A) (f := Algebra.ofId A (Localization.Away s))
        e h_e_unit_s
    let ψ : Localization.Away s →ₐ[A] Localization.Away e :=
      IsLocalization.Away.liftAlgHom (A := A) (f := Algebra.ofId A (Localization.Away e))
        s h_s_unit_e
    refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
    · apply AlgHom.toRingHom_injective
      exact IsLocalization.ringHom_ext (.powers s) (by ext x; simp [φ, ψ])
    · apply AlgHom.toRingHom_injective
      exact IsLocalization.ringHom_ext (.powers e) (by ext x; simp [φ, ψ])

end Papers.arxiv_2601_04143
end
