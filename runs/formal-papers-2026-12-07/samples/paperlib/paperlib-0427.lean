public section

noncomputable section

open Filter MeasureTheory Set

open scoped Topology

namespace PaperLib.Lattice

section Analytic

variable {𝕜 : Type*} [RCLike 𝕜]

theorem uniqueness_wholeLine_exp {m : ℕ} {T : ℝ} {a : ℤ → 𝕜} {u : ℤ → ℝ → 𝕜}
    (hderiv : ∀ x : ℤ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (u x) (shiftConv m a (fun y ↦ u y t) x) (Icc 0 T) t)
    (hinit : ∀ x : ℤ, u x 0 = 0)
    (hgrowth : ∃ C α : ℝ, 0 ≤ C ∧ 0 ≤ α ∧
      ∀ x : ℤ, ∀ t ∈ Icc 0 T, ‖u x t‖ ≤ C * Real.exp (α * |(x : ℝ)|)) :
    ∀ x : ℤ, ∀ t ∈ Icc 0 T, u x t = 0 := by
  obtain ⟨C, α, hC, hα, hbound⟩ := hgrowth
  have hall := weighted_picard_bound (m := m) (T := T) (A := 0) (B := C) (a := a) (u := u)
    (P := fun _ : ℤ ↦ True) (Q := fun _ : ℤ ↦ True)
    (w := fun x : ℤ ↦ Real.exp (-α * |(x : ℝ)|)) (ρ := fun i : ℤ ↦ Real.exp (α * |(i : ℝ)|))
    le_rfl hC (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    (fun x _ i _ ↦ by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : |((x - i : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(i : ℝ)| := by push_cast; exact abs_sub _ _
      nlinarith)
    (fun x _ ↦ hderiv x) (fun _ _ h ↦ (h trivial).elim)
    (fun x _ ↦ by simp [hinit x]) (fun _ _ h ↦ (h trivial).elim)
    (fun x _ t ht ↦ (mul_le_mul_of_nonneg_right (hbound x t ht) (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; simp))
  intro x t ht; have hle := hall x trivial t ht; rw [zero_mul] at hle
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u x t), Real.exp_pos (-α * |(x : ℝ)|)])

end Analytic
end PaperLib.Lattice
end
end
