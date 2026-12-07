@[expose] public noncomputable section

open TensorProduct

namespace AlgebraicGeometry.EtaleCohomology

open scoped TateTwistMod

section MatlisReflexive

variable {N : ℕ}

scoped instance instIsMatlisReflexivePUnit (N : ℕ) : IsMatlisReflexive N PUnit where
  card_pos := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_punit, Nat.zero_lt_one]
  card_dual_eq := by
    have hsub : Subsingleton (Module.Dual (ZMod N) PUnit) := by
      refine ⟨fun f g ↦ ?_⟩
      ext ⟨⟩
      have hz : (PUnit.unit : PUnit) = 0 := rfl
      rw [hz, map_zero, map_zero]
    have huniq : Unique (Module.Dual (ZMod N) PUnit) :=
      { default := 0
        uniq := fun f ↦ hsub.elim f 0 }
    have hc1 : Nat.card (Module.Dual (ZMod N) PUnit) = 1 := Nat.card_unique
    have hc2 : Nat.card PUnit = 1 := Nat.card_unique
    exact hc1.trans hc2.symm

scoped instance instIsMatlisReflexiveZMod (N : ℕ) [NeZero N] :
    IsMatlisReflexive N (ZMod N) where
  card_pos := by
    rw [Nat.card_zmod]
    exact Nat.pos_of_ne_zero (NeZero.ne N)
  card_dual_eq := by
    let e : Module.Dual (ZMod N) (ZMod N) ≃ₗ[ZMod N] ZMod N :=
      LinearMap.ringLmapEquivSelf (ZMod N) (ZMod N) (ZMod N)
    exact Nat.card_congr e.toEquiv

scoped instance instIsMatlisReflexiveTateTwistMod (ℓ n : ℕ) [NeZero ℓ] (r : ℤ) :
    IsMatlisReflexive (ℓ ^ n) (TateTwistMod ℓ n r) := by
  have hne : NeZero (ℓ ^ n) := inferInstance
  exact isMatlisReflexive_of_linearEquiv (tateTwistCoordEquiv ℓ n r).symm

scoped instance instIsMatlisReflexiveProd (N : ℕ) (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module (ZMod N) M₁] [AddCommGroup M₂] [Module (ZMod N) M₂]
    [h₁ : IsMatlisReflexive N M₁] [h₂ : IsMatlisReflexive N M₂] :
    IsMatlisReflexive N (M₁ × M₂) where
  card_pos := by
    rw [Nat.card_prod]
    exact Nat.mul_pos h₁.card_pos h₂.card_pos
  card_dual_eq := by
    let e := (Module.dualProdDualEquivDual (ZMod N) M₁ M₂).symm
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, h₁.card_dual_eq, h₂.card_dual_eq, Nat.card_prod]

scoped instance instIsMatlisReflexivePi (N : ℕ) {ι : Type*} [Finite ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module (ZMod N) (M i)]
    [hM : ∀ i, IsMatlisReflexive N (M i)] :
    IsMatlisReflexive N (∀ i, M i) where
  card_pos := by
    classical
    have hF : Fintype ι := Fintype.ofFinite ι
    rw [Nat.card_pi]
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.ne_of_gt (hM i).card_pos
  card_dual_eq := by
    classical
    have hF : Fintype ι := Fintype.ofFinite ι
    let e : (∀ i, Module.Dual (ZMod N) (M i)) ≃ₗ[ZMod N]
        Module.Dual (ZMod N) (∀ i, M i) :=
      LinearMap.lsum (ZMod N) M (ZMod N)
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_pi, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (hM i).card_dual_eq

@[scoped simp]
theorem perfectLeftEquivOfNondegenerate_apply {M P : Type*}
    [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup P] [Module (ZMod N) P]
    (B : M →ₗ[ZMod N] P →ₗ[ZMod N] ZMod N)
    [IsMatlisReflexive N M] [IsMatlisReflexive N P]
    (hLeft : ∀ x : M, (∀ y : P, B x y = 0) → x = 0)
    (hRight : ∀ y : P, (∀ x : M, B x y = 0) → y = 0)
    (x : M) (y : P) :
    perfectLeftEquivOfNondegenerate B hLeft hRight x y = B x y := rfl

end MatlisReflexive
end AlgebraicGeometry.EtaleCohomology
end
