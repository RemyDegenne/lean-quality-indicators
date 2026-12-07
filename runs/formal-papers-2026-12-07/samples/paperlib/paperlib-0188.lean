@[expose] public section

noncomputable section

namespace Matrix

open scoped InnerProductSpace Matrix.Norms.Frobenius

section BandedToeplitzPSD

theorem convex_bandedToeplitzPsdSet (n k : ℕ) :
    Convex ℝ (bandedToeplitzPsdSet n k) := by
  intro X hX Y hY a b ha hb _
  exact ⟨(hX.1.smul a).add (hY.1.smul b), (hX.2.1.smul a).add (hY.2.1.smul b),
    (hX.2.2.smul ha).add (hY.2.2.smul hb)⟩

end BandedToeplitzPSD
end Matrix
end
end
