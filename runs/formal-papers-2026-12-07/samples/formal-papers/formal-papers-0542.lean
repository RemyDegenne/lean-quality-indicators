@[expose] public section

namespace Papers.arxiv_2405_14593

open Real

open scoped ContDiff Topology

lemma GCal_eq_delta (sgn s yHat L : ℝ) :
    GCal sgn s yHat L = aEcc s + 2 * delta L * (bEcc sgn s * yHat ^ 3 + cEcc sgn s * yHat ^ 5) := by
  dsimp [GCal]; rw [delta_def]; ring

end Papers.arxiv_2405_14593
end
