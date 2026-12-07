@[expose] public section

open Filter Set Topology

open scoped InnerProductSpace

namespace Papers.arxiv_2512_03934

section SpherePartition

theorem sphereIrrationalPart_infinite (n : ℕ) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ \
      sphereRationalPart n (by omega) ρ).Infinite := by
  simpa using (sphere_inter_open_infinite n hn hρ isOpen_univ
    (sphere_inter_univ_nonempty n (by omega) hρ)).2

end SpherePartition
end Papers.arxiv_2512_03934
end
