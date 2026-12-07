public section

open Set

open scoped Matrix

namespace NonemptyInterval

@[simp, grind =]
theorem matHadamard_pureMat {M N : Type*} (R S : Matrix M N ℝ) :
    matHadamard (pureMat R) (pureMat S) = pureMat (Matrix.of fun i j ↦ R i j * S i j) := by
  ext i j <;> simp [matHadamard_apply, mul_comm]

end NonemptyInterval
end
