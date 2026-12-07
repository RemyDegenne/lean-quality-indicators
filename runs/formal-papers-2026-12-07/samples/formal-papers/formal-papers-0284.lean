public section

noncomputable section

open scoped Filter Topology Matrix Polynomial

namespace Papers.arxiv_2501_12066

section AsympEquivSection

theorem AsympEquiv.trans {A B C : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ}
    (hAB : AsympEquiv A B) (hBC : AsympEquiv B C) : AsympEquiv A C :=
  ⟨hAB.1, hBC.2.1, squeeze_zero (fun _ ↦ matWeakNorm_nonneg _)
    (fun n ↦ by simpa only [sub_add_sub_cancel] using matWeakNorm_add_le (A n - B n) (B n - C n))
    (by simpa only [add_zero] using hAB.2.2.add hBC.2.2)⟩

end AsympEquivSection
end Papers.arxiv_2501_12066
end
end
