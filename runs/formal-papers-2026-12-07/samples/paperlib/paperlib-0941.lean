public section

namespace RingTheory.KrullPrueferHomol

universe u v w w₁ w₂ w₃ w₄

theorem hereditary_iff_quotient_injective (R : Type u) [Ring R] :
    (∀ I : Ideal R, Module.Projective R I) ↔
      ∀ (E : Type u) [AddCommGroup E] [Module R E] [Module.Injective R E]
        (N : Submodule R E), Module.Injective R (E ⧸ N) := by
  constructor
  · intro hI E _ _ _ N
    refine Module.Baer.injective ?_
    intro I g
    have : Module.Projective R I := hI I
    obtain ⟨lift, hlift⟩ := Module.projective_lifting_property N.mkQ g N.mkQ_surjective
    have hEbaer : Module.Baer R E := Module.Baer.of_injective inferInstance
    obtain ⟨ext, hext⟩ := Module.Baer.extension_property hEbaer I.subtype I.injective_subtype lift
    refine ⟨N.mkQ ∘ₗ ext, fun x hx ↦ ?_⟩
    have h1 : ext x = lift ⟨x, hx⟩ := DFunLike.congr_fun hext ⟨x, hx⟩
    calc N.mkQ (ext x) = N.mkQ (lift ⟨x, hx⟩) := congrArg N.mkQ h1
      _ = (N.mkQ ∘ₗ lift) ⟨x, hx⟩ := rfl
      _ = g ⟨x, hx⟩ := DFunLike.congr_fun hlift ⟨x, hx⟩
  · intro hquot I
    refine Module.Projective.of_lifting_property'' fun f hf ↦ ?_
    let K : Submodule R (I →₀ R) := LinearMap.ker f
    obtain ⟨E, _, _, ιK, hιK_env⟩ := TauCeti.exists_isInjectiveEnvelope (R := R) (M := K)
    have hE_inj : Module.Injective R E := hιK_env.moduleInjective
    have hιK_inj : Function.Injective ιK := hιK_env.injective
    let hEbaer : Module.Baer R E := Module.Baer.of_injective hE_inj
    obtain ⟨α, hα⟩ := hEbaer.extension_property (M := ↥K) (N := (I →₀ R))
      K.subtype K.injective_subtype ιK
    let N : Submodule R E := LinearMap.range ιK
    have hN_inj : Module.Injective R (E ⧸ N) := hquot E N
    have hK_le_ker : K ≤ LinearMap.ker (N.mkQ ∘ₗ α) := by
      intro k hk
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨k, hk⟩, (DFunLike.congr_fun hα ⟨k, hk⟩).symm⟩
    let eqv : ((I →₀ R) ⧸ K) ≃ₗ[R] I := f.quotKerEquivOfSurjective hf
    let β : I →ₗ[R] (E ⧸ N) := (K.liftQ (N.mkQ ∘ₗ α) hK_le_ker).comp eqv.symm.toLinearMap
    have hβ_apply : ∀ x : I →₀ R, β (f x) = N.mkQ (α x) := fun x ↦ by
      change (K.liftQ (N.mkQ ∘ₗ α) hK_le_ker) (eqv.symm (f x)) = N.mkQ (α x)
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply f hf x, Submodule.liftQ_apply]
      rfl
    have hN_baer : Module.Baer R (E ⧸ N) := Module.Baer.of_injective hN_inj
    obtain ⟨γ, hγ⟩ := Module.Baer.extension_property hN_baer I.subtype I.injective_subtype β
    obtain ⟨e₀, he₀⟩ := N.mkQ_surjective (γ 1)
    let γ' : R →ₗ[R] E := LinearMap.toSpanSingleton R E e₀
    have hγ'_mkQ : N.mkQ ∘ₗ γ' = γ := LinearMap.ext_ring <| by
      change N.mkQ (γ' 1) = γ 1
      rw [LinearMap.toSpanSingleton_apply_one, he₀]
    let diff : (I →₀ R) →ₗ[R] E := α - γ' ∘ₗ I.subtype ∘ₗ f
    have hdiff_mem : ∀ x : I →₀ R, diff x ∈ N := fun x ↦ by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      have hmk : N.mkQ (diff x) = N.mkQ (α x) - (N.mkQ ∘ₗ γ') (I.subtype (f x)) := by
        simp [diff, map_sub]
      have hγx : (N.mkQ ∘ₗ γ') (I.subtype (f x)) = β (f x) := by
        rw [hγ'_mkQ]
        exact DFunLike.congr_fun hγ (f x)
      rw [hmk, hγx, hβ_apply, sub_self]
    let ret : (I →₀ R) →ₗ[R] K :=
      (LinearEquiv.ofInjective ιK hιK_inj).symm.toLinearMap ∘ₗ diff.codRestrict N hdiff_mem
    have hret_K : ∀ k : K, ret k.1 = k := fun k ↦ by
      apply hιK_inj
      have hsub :
          ιK ((LinearEquiv.ofInjective ιK hιK_inj).symm ⟨diff k.1, hdiff_mem k.1⟩) = diff k.1 :=
        LinearEquiv.ofInjective_symm_apply ιK ⟨diff k.1, hdiff_mem k.1⟩
      have hfk : f k.1 = 0 := LinearMap.mem_ker.mp k.2
      have hdiff_k : diff k.1 = ιK k := by
        simp only [diff, LinearMap.sub_apply, LinearMap.comp_apply, hfk, map_zero, sub_zero]
        exact DFunLike.congr_fun hα k
      exact hsub.trans hdiff_k
    let secFun : (I →₀ R) →ₗ[R] (I →₀ R) := LinearMap.id - K.subtype ∘ₗ ret
    have hsec_ker : K ≤ LinearMap.ker secFun := fun k hk ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        hret_K ⟨k, hk⟩, Submodule.subtype_apply, sub_self]
    let sec : I →ₗ[R] (I →₀ R) := (K.liftQ secFun hsec_ker).comp eqv.symm.toLinearMap
    refine ⟨sec, LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    change f ((K.liftQ secFun hsec_ker) (eqv.symm (f x))) = f x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply f hf x, Submodule.liftQ_apply]
    simp only [secFun, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    have hfk : f (K.subtype (ret x)) = 0 := LinearMap.mem_ker.mp (ret x).2
    rw [hfk, sub_zero]

end RingTheory.KrullPrueferHomol
end
