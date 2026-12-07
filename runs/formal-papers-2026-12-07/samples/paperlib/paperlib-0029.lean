public section

namespace Combinatorics

theorem plackettLuceWeight_def {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    plackettLuceWeight p σ =
      ∏ i : Fin n, p (σ i) / (1 - ∑ j ∈ Finset.Iio i, p (σ j)) :=
  rfl

end Combinatorics
end
