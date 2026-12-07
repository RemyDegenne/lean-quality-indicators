public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

open scoped BigOperators ComplexOrder ENNReal Filter InnerProductSpace Matrix NNReal Topology

namespace PaperLib.InformationTheory

theorem det_one_add_mul_comm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ) :
    (1 + A * B).det = (1 + B * A).det := by
  rcases le_total m n with hmn | hnm
  · exact det_one_add_mul_comm_of_le hmn A B
  · exact (det_one_add_mul_comm_of_le hnm B A).symm

end PaperLib.InformationTheory
end
end
