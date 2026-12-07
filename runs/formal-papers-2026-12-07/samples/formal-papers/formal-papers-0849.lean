public section

namespace Papers.arxiv_2202_07316

open Filter Matrix Optimization Set

open scoped BigOperators Gradient InnerProductSpace Topology

universe u v w r

local notation "BX(" β ", " ι ")" => EuclideanSpace ℝ (Σ j : β, ι j)

local notation "BY(" β ", " κ ")" => EuclideanSpace ℝ (Σ j : β, κ j)

local notation "BZ(" β ", " ι ", " κ ")" =>
  EuclideanSpace ℝ ((Σ j : β, ι j) ⊕ (Σ j : β, κ j))

local notation "BW(" ι ", " κ ", " j ")" => EuclideanSpace ℝ (ι j ⊕ κ j)

local notation "BProg(" β ", " ι ", " κ ", " c ")" =>
  NonlinearProgram (EuclideanSpace ℝ ((Σ j : β, ι j) ⊕ (Σ j : β, κ j))) (Σ j : β, c j) Empty

local notation "BMat(" β ", " ι ", " κ ")" =>
  Matrix ((Σ j : β, ι j) ⊕ (Σ j : β, κ j)) ((Σ j : β, ι j) ⊕ (Σ j : β, κ j)) ℝ

section BlockDecomposition

variable {β : Type u} {ιBlock : β → Type v} {κBlock : β → Type w}

section FiniteBlockInner

variable [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]

theorem hasGradientAt_comp_blockUpdate [DecidableEq β]
    {φ : BZ(β, ιBlock, κBlock) → ℝ} {z : BZ(β, ιBlock, κBlock)}
    {j : β} {w : BW(ιBlock, κBlock, j)}
    (hdiff : DifferentiableAt ℝ φ (blockUpdate z j w)) :
    HasGradientAt (fun u ↦ φ (blockUpdate z j u)) (blockProj (∇ φ (blockUpdate z j w)) j) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hdiff.hasFDerivAt.comp w (hasFDerivAt_blockUpdate z j w)).congr_fderiv ?_
  ext d; dsimp [blockEmbCLM]; rw [← inner_gradient_left, inner_blockEmb_right]

end FiniteBlockInner
end BlockDecomposition
end Papers.arxiv_2202_07316
end
