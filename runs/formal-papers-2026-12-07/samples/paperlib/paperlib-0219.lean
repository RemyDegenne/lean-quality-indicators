@[expose] public section

section LowDimBorsukUlamAndWindingDegree

open unitInterval

lemma windingAngleSum_add (z : I → ℝ → ℂ) {N : ℕ} (hN : 0 < N) (m₁ m₂ : ℕ) (t : I) :
    windingAngleSum z hN (m₁ + m₂) t =
      windingAngleSum z hN m₁ t +
        ∑ k ∈ Finset.range m₂, Complex.arg (windingStep z hN t (m₁ + k)) :=
  Finset.sum_range_add _ m₁ m₂

end LowDimBorsukUlamAndWindingDegree
end
