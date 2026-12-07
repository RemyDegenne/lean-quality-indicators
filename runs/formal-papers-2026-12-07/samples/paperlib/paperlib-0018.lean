@[expose] public section

open scoped IsMulCommutative Pointwise

section ConcreteWitnesses

theorem Subgroup.not_isTrivialIntersection_stabilizer_perm_fin_four :
    ¬ (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)).IsTrivialIntersection := by
  intro hTI
  let H := MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let x : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hg_not_norm : g ∉ Subgroup.normalizer (H : Set (Equiv.Perm (Fin 4))) := by
    intro hmem
    let y : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hy : y ∈ H := by
      rw [MulAction.mem_stabilizer_iff]
      decide
    have hgy : g * y * g⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp hmem y).mp hy
    rw [MulAction.mem_stabilizer_iff] at hgy
    revert hgy
    decide
  have hxH : x ∈ H := by
    rw [MulAction.mem_stabilizer_iff]
    decide
  have hgxH : g * x * g⁻¹ ∈ H := by
    rw [MulAction.mem_stabilizer_iff]
    decide
  have hx1 : x = 1 :=
    Subgroup.isTrivialIntersection_iff_eq_one_of_notMem_normalizer.mp hTI hg_not_norm hxH hgxH
  have heval : x 2 = (1 : Equiv.Perm (Fin 4)) 2 := Equiv.ext_iff.mp hx1 2
  revert heval
  decide

end ConcreteWitnesses
end
