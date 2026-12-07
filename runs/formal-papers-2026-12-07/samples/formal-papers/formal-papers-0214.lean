public section

open Filter Matrix MeasureTheory Set

open scoped ContDiff Interval Topology

namespace Papers.arxiv_1811_09672

section CommonParams

variable {m n nc : ℕ} {J R : Jet4Space n → Matrix (Fin n) (Fin n) ℝ}
  {G : Jet4Space n → Matrix (Fin n) (Fin m) ℝ}
  {Jc Rc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin nc) ℝ}
  {Gc : (Fin nc → ℝ) → Matrix (Fin nc) (Fin m) ℝ} {K : Matrix (Fin m) (Fin m) ℝ}
  {C : Jet2Space n → ℝ} {H : Jet2Space n → ℝ} {gradHc : (Fin nc → ℝ) → (Fin nc → ℝ)}
  {lam : Fin nc} {a b : ℝ}

theorem casimirFunctional_constOn_of_combined {x : ℝ → ℝ → Fin n → ℝ} {xc : ℝ → Fin nc → ℝ}
    {I_t I_z : Set ℝ} {t₁ t₂ : ℝ}
    (hI_t : IsOpen I_t) (hI_z : IsOpen I_z) (ht_sub : Icc t₁ t₂ ⊆ I_t)
    (ht₁₂ : t₁ ≤ t₂) (hab : a ≤ b) (hIcc : Icc a b ⊆ I_z) (hC : ContDiff ℝ 3 C)
    (hx : ContDiffOn ℝ 4 (Function.uncurry x) (I_t ×ˢ I_z))
    (hcl : IsClosedLoopTrajectoryOn J R G H Jc Rc Gc gradHc K x xc a b I_t I_z)
    (hdom : ∀ t ∈ Icc t₁ t₂, ∀ z ∈ Icc a b,
      CasimirDomainCondition J R G Gc K C (x t) (xc t) lam z)
    (hcomb : ∀ t ∈ Icc t₁ t₂, CasimirCombinedCondition G Jc Rc Gc K C (x t) (xc t) lam a b)
    (hbd : ∀ t ∈ Icc t₁ t₂, CasimirBoundaryConditionAt C x t a b)
    (hIntY : ∀ t ∈ Icc t₁ t₂, ∀ η : Fin m,
      IntervalIntegrable (fun z ↦ pdePhOutput G H (x t) z η) volume a b)
    (hIntObs : ∀ t ∈ Icc t₁ t₂, ∀ βc : Fin nc, IntervalIntegrable
      (fun z ↦ ∑ α : Fin n, ∑ ξ : Fin m, ∑ η : Fin m,
        variationalDeriv2 C (x t) z α * G (jet4Eval (x t) z) α ξ * K ξ η *
          Gc (xc t) βc η) volume a b) :
    casimirFunctional C (x t₂) (xc t₂) lam a b = casimirFunctional C (x t₁) (xc t₁) lam a b :=
  eq_of_hasDerivAt_zero_on_Icc ht₁₂ fun t ht ↦
    casimir_deriv_eq_zero_of_combined hI_t hI_z (ht_sub ht) hab hIcc hC hx hcl
      (hdom t ht) (hcomb t ht) (hbd t ht) (hIntY t ht) (hIntObs t ht)

end CommonParams
end Papers.arxiv_1811_09672
end
