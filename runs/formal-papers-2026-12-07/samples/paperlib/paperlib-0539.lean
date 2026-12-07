public section

namespace CoxeterSystem

section BjornerSemilattice

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem rightWeakInf_simple_simple_of_ne {i j : B} (hij : i ≠ j) :
    cs.rightWeakInf (cs.simple i) (cs.simple j) = 1 := by
  have hle_i := cs.rightWeakInf_le_left (cs.simple i) (cs.simple j)
  have hle_j := cs.rightWeakInf_le_right (cs.simple i) (cs.simple j)
  by_cases h : cs.rightWeakInf (cs.simple i) (cs.simple j) = cs.simple i
  · exfalso; rw [h] at hle_j
    have hlt := hle_j.length_lt_of_ne (cs.simple_injective.ne hij); simp at hlt
  · have hlt := hle_i.length_lt_of_ne h
    rw [cs.length_simple] at hlt; exact cs.length_eq_zero_iff.mp (by omega)

end BjornerSemilattice
end CoxeterSystem
end
