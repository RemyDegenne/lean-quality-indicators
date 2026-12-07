@[expose] public section

namespace Papers.arxiv_2604_05196

open Finset

open scoped Matrix

theorem fjStatePath_mem_unitCube2 {n : ℕ} {lam : Fin n → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {xchk_init : EuclideanSpace ℝ (Fin n ⊕ Fin n)} (hlam : ∀ i : Fin n, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hW : W ∈ StochasticMatrices n) (hxchk : xchk_init ∈ UnitCube2 n) (t : ℕ) :
    fjStatePath lam W xchk_init t ∈ UnitCube2 n := by
  induction t with
  | zero => exact hxchk
  | succ t ih =>
    rw [← stackVec_fstHalf_sndHalf (fjStatePath lam W xchk_init (t + 1)),
      stackVec_mem_unitCube2_iff, fstHalf_fjStatePath_succ, sndHalf_fjStatePath]
    exact ⟨fjStep_mem_unitCube hlam hW (sndHalf_mem_unitCube_of_mem_unitCube2 hxchk)
      (fstHalf_mem_unitCube_of_mem_unitCube2 ih),
      sndHalf_mem_unitCube_of_mem_unitCube2 hxchk⟩

end Papers.arxiv_2604_05196
end
