public section

namespace Papers.arxiv_2405_13220

open PaperLib

open scoped BigOperators Matrix

namespace PairedAutoencoder

section TrainingLosses

variable {Q B Z_q Z_b : Type*}
  [NormedAddCommGroup Z_q] [NormedSpace ℝ Z_q]
  [NormedAddCommGroup Z_b] [NormedSpace ℝ Z_b]
  (P : PairedAutoencoder Q B Z_q Z_b)

theorem sampleLoss_eq_half_add [SeminormedAddCommGroup Q] [SeminormedAddCommGroup B]
    (S : Q → B → ℝ) (q : Q) (b : B) :
    P.sampleLoss S q b =
      (1 / 2 : ℝ) * ‖P.D_b (P.E_b b) - b‖ ^ 2 + (1 / 2 : ℝ) * ‖P.D_q (P.E_q q) - q‖ ^ 2 +
        (1 / 2 : ℝ) * S q b := by
  rw [sampleLoss_apply]; ring

end TrainingLosses
end PairedAutoencoder
end Papers.arxiv_2405_13220
end
