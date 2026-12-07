public section

namespace Papers.arxiv_2408_02347

open Cslib Cslib.Probability Cslib.Probability.PMF

open scoped ENNReal

theorem productDist_apply {n : ℕ} {Ω : Fin n → Type*} [∀ i, Finite (Ω i)]
    (μs : ∀ i, PMF (Ω i)) (x : ∀ i, Ω i) :
    productDist μs x = ∏ i : Fin n, μs i (x i) :=
  Cslib.Probability.PMF.pi_apply μs x

end Papers.arxiv_2408_02347
end
