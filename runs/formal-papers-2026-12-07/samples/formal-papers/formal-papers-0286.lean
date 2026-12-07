@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped Topology NNReal

namespace Papers.arxiv_2609_37489

theorem pwlObj_uniform_convergence_forall {m k : ℕ} (e b : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {h : Fin k → ℝ → ℝ → ℝ} (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) {σ : Fin k → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hh : ∀ j, IsLearningStdDev (h j))
    (hσ : ∀ j, 0 < σ j) (bp : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (M₀ : ℕ)
    (hbp_mono : ∀ M ≥ M₀, 1 ≤ M ∧ ∀ t < M, bp M t < bp M (t + 1))
    (hbp_cover : ∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b, ∀ j i,
      g j i x / h j (n j) (σ j) ∈ Set.Icc (bp M 0) (bp M M))
    (hκ_bound : ∀ M ≥ M₀, ∀ t < M, bp M (t + 1) - bp M t ≤ κ M)
    (hκ_lim : Tendsto κ atTop (𝓝 0)) :
    (∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |pwlObj e d r h q g σ (bp M) M x n - abstractObj e d r h q g σ x n| ≤
        (∑ j : Fin k, ∑ i : Fin m, |q j i| * h j 0 (σ j)) * κ M) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ M in atTop, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |pwlObj e d r h q g σ (bp M) M x n - abstractObj e d r h q g σ x n| < ε) := by
  let C : ℝ := ∑ j : Fin k, ∑ i : Fin m, |q j i| * h j 0 (σ j)
  have hbd : ∀ M ≥ M₀, ∀ x ∈ X, ∀ n ∈ learningBox k b,
      |pwlObj e d r h q g σ (bp M) M x n - abstractObj e d r h q g σ x n| ≤ C * κ M :=
    fun M hM x hx n hn ↦ pwlObj_abs_sub_abstractObj_le e b d r q g (bp M) (hbp_mono M hM).1
      (hbp_mono M hM).2 hh hσ hn (hbp_cover M hM x hx n hn) (hκ_bound M hM)
  refine ⟨hbd, fun ε hε ↦ ?_⟩
  have hCκ : Tendsto (fun M ↦ C * κ M) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul hκ_lim
  filter_upwards [eventually_ge_atTop M₀, hCκ.eventually (Iio_mem_nhds hε)] with M hM hlt
  exact fun x hx n hn ↦ (hbd M hM x hx n hn).trans_lt hlt

end Papers.arxiv_2609_37489
end
