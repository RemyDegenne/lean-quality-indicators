public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology

namespace Hypergeometric

open scoped Nat

section GeneralizedSlit

theorem generalizedSlit_eq_generalized {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    generalizedSlit a b z = generalized a b z := by
  induction q generalizing z with
  | zero =>
    rw [generalizedSlit_zero, generalized_def]
    exact (hasSum_one_sub_cpow_neg_aux (a 0) hz).unique
      ((summable_generalizedCoeff_of_norm_lt_one (le_refl 1) a hb hz).hasSum.congr_fun fun n ↦ by
        simp [generalizedCoeff_def]; ring)
  | succ q ih =>
    have hb' : ∀ j : Fin q, ∀ n : ℕ, Fin.init b j + (n : ℂ) ≠ 0 := fun j n ↦ hb j.castSucc n
    have hG_ana := analyticOnNhd_generalizedSlit (Fin.init a) hb'
    have hG_eq : ∀ u : ℂ, ‖u‖ < 1 →
        generalizedSlit (Fin.init a) (Fin.init b) u = generalized (Fin.init a) (Fin.init b) u :=
      fun u hu ↦ ih (Fin.init a) hb' hu
    let α := a (Fin.last (q + 1)); let β := b (Fin.last q)
    let m := Nat.floor (max (-α.re) 0) + 1
    let l := Nat.floor (max (α.re + m + 1 - β.re) (max (m + 1 - β.re) 0)) + 2
    have hbeta : ∀ u : ℂ, ‖u‖ < 1 →
        eulerBetaStep m (β + (l : ℂ)) (generalizedSlit (Fin.init a) (Fin.init b)) α u =
          generalized a (Fin.snoc (Fin.init b) (β + (l : ℂ))) u := fun u hu ↦ by
      have h1 := eulerBetaStep_eq_generalized (Fin.init a) hb' α β hG_ana hG_eq hu
      rwa [Fin.snoc_init_self] at h1
    have hshift := applyEulerShift_eq_generalized a hb' l (fun n ↦ hb (Fin.last q) n) hbeta hz
    rw [Fin.snoc_init_self] at hshift; simpa only [generalizedSlit] using hshift

end GeneralizedSlit
end Hypergeometric
end
end
