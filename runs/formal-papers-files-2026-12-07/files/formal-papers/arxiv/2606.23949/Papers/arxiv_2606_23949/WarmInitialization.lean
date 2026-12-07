module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Lexing Ying,
   "Variational inference and density estimation with non-negative tensor of hierarchical tucker
   format", arXiv:2606.23949 (v1), https://arxiv.org/abs/2606.23949v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23949.BinaryTreeHT
public import Papers.arxiv_2606_23949.BinaryTreeHTWitnesses
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Gauge
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Barrier
public import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Gauge Warm Initialization, Leave-One-Out Identity, and Alternating Procrustes-Barrier Sweep

Formalization of the orthogonal edge-gauge warm initialization strategy, exact leave-one-out
`M`-norm residual identity, decoupled local log-barrier objective, initial `M`-norm scalar
matching, post-warm-start optimal global Frobenius rescale, Cholesky-weighted orthogonal
Procrustes `Q` step (including leaf direct matricization and `M_f = I` SVD optimality),
rotated-frame interior-point barrier `G` step, safeguarded alternating sweep monotonicity, and a
concrete complete-binary-HT separation witness against naive hard thresholding from Xun Tang,
Haoxuan Chen, and Lexing Ying, *Variational inference and density estimation with non-negative
tensor of hierarchical tucker format* (`arXiv:2606.23949v1`,
`main.tex`). All declarations are proved under standard Lean
axioms.

## Main declarations

* **Orthogonal edge gauges on `CompleteBinaryHT`**:
  `CompleteBinaryHT.evalTensor_orthogonalGauge_eq`,
  `CompleteBinaryHT.frobeniusNorm_coreTensor_orthogonalGauge_eq`,
  `CompleteBinaryHT.subtreeEval_orthogonalGauge`, `CompleteBinaryHT.middleCore_orthogonalGauge`,
  `CompleteBinaryHT.leafCore_orthogonalGauge`, `CompleteBinaryHT.rootCore_orthogonalGauge`,
  `CompleteBinaryHT.frobeniusNorm_sub_evalTensor_eq`.
* **Reference `M`-seminorm & leave-one-out theorem**: `WarmNodeTensor`, `WarmIncGauge`,
  `WarmNodeEuclid`, `warmMNormSq`, `warmMNormSq_nonneg`, `warmMNormSq_smul`,
  `warmMNormSq_ref_eq_frobeniusNorm_sq`, `leave_one_out_frobenius_eq_warmMNormSq`,
  `middleNodeTensor`, `leave_one_out_binaryHT`, `leave_one_out_binaryHT_middle`.
* **Local decoupled objective & scalar rescaling**: `warmLocalLoss`, `warmLocalLossWithParent`,
  `warmInitScale`, `warmInitScale_pos_and_mNormSq_eq`, `optimalScale`,
  `isLeast_optimalScale_frobeniusNorm_sq`, `smulNode_optimalScale_pos_and_eval`.
* **`Q` step Cholesky-weighted Procrustes & SVD optimality**: `bondMatricize`,
  `exists_warmQStep_cholesky_procrustes`, `warmQStep_leaf_procrustes_eq`,
  `warmQStep_binaryLeaf_procrustes_eq`, `warmQStep_svd_minimizer_of_mf_one`, `acceptWarmQStep`,
  `acceptWarmQStep_orthogonal`, `warmLocalLossWithParent_acceptWarmQStep_le`.
* **`G` step rotated-frame barrier calculus & alternating sweep**: `warmRotatedRhs`,
  `rotatedIncidentMsgs_isSymm`, `rotatedIncidentMsgs_posSemidef`, `warmMNormSq_rotated_frame_eq`,
  `warmLocalLoss_eq_nodeBarrierLoss`, `hasGradientAt_warmLocalLoss`,
  `hasFDerivAt_warmLocalGrad`, `warmLocalHessMatrix_posDef`, `strictConvexOn_warmLocalLoss`,
  `strongConvexOn_warmLocalLoss_box`, `acceptWarmGStep`, `acceptWarmGStep_pos`,
  `warmLocalLoss_acceptWarmGStep_le`, `warmAlternatingStep`, `warmAlternatingStep_invariant`.
* **Separation witness**: `hardThresholdHT`, `warmPosWitness`, `warmSignGauge`, `warmSignedRef`,
  `warmSignGauge_orthogonal`, `warmSignedRef_evalTensor_pos_and_neg_cores`,
  `hardThresholdHT_warmSignedRef_zero_and_err_pos`, `warmPosWitness_exact_gauge_recovery`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.23949v1`):
* Section 2.4, `\label{eqn: gauge cancel}` (lines 329–339), and
  Appendix A (lines 575–577): `CompleteBinaryHT.evalTensor_orthogonalGauge_eq`,
  `CompleteBinaryHT.frobeniusNorm_coreTensor_orthogonalGauge_eq`,
  `CompleteBinaryHT.subtreeEval_orthogonalGauge`, `CompleteBinaryHT.middleCore_orthogonalGauge`,
  `CompleteBinaryHT.leafCore_orthogonalGauge`, `CompleteBinaryHT.rootCore_orthogonalGauge`.
* `\label{eqn: warm local diagram}`,
  `\label{eqn: ttns warm diagram}` (lines 341–351, 577–583): `warmMNormSq`, `warmMNormSq_nonneg`,
  `leave_one_out_frobenius_eq_warmMNormSq`, `leave_one_out_binaryHT`,
  `leave_one_out_binaryHT_middle`.
* `\label{eqn: warm local}` (lines 354–359) and Section 3 (`\label{sec: numerics}`, line 392):
  `warmLocalLoss`, `warmLocalLossWithParent`, `warmInitScale`,
  `warmInitScale_pos_and_mNormSq_eq`, `optimalScale`, `isLeast_optimalScale_frobeniusNorm_sq`,
  `smulNode_optimalScale_pos_and_eval`.
* `\label{eqn: procrustes expand}`, `\label{eqn: procrustes K}` (lines 360–370, 584):
  `bondMatricize`, `exists_warmQStep_cholesky_procrustes`, `warmQStep_leaf_procrustes_eq`,
  `warmQStep_binaryLeaf_procrustes_eq`, `warmQStep_svd_minimizer_of_mf_one`, `acceptWarmQStep`.
* `G` step and Algorithm 3 (`\label{alg: warm start}`, lines 372–388, 584): `warmRotatedRhs`,
  `warmMNormSq_rotated_frame_eq`, `warmLocalLoss_eq_nodeBarrierLoss`,
  `hasGradientAt_warmLocalLoss`, `hasFDerivAt_warmLocalGrad`, `warmLocalHessMatrix_posDef`,
  `strictConvexOn_warmLocalLoss`, `strongConvexOn_warmLocalLoss_box`, `acceptWarmGStep`,
  `warmAlternatingStep`, `warmAlternatingStep_invariant`.
* Section 2.4 motivation against hard thresholding negative reference cores (line 327):
  `hardThresholdHT`, `warmPosWitness`, `warmSignGauge`, `warmSignedRef`,
  `warmSignedRef_evalTensor_pos_and_neg_cores`,
  `hardThresholdHT_warmSignedRef_zero_and_err_pos`, `warmPosWitness_exact_gauge_recovery`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23949

open TreeTensorNetwork
open scoped Matrix MatrixOrder InnerProductSpace

/-! ### 1. Orthogonal Edge Gauges on `CompleteBinaryHT` -/

private lemma matrix_cast_apply {E : Type*} {r : E → ℕ} {R : Type*}
    (Q : (e : E) → Matrix (Fin (r e)) (Fin (r e)) R) {e₁ e₂ : E} (he : e₁ = e₂)
    (a b : Fin (r e₂)) :
    Q e₁ (Fin.cast (congrArg r he.symm) a) (Fin.cast (congrArg r he.symm) b) = Q e₂ a b := by
  subst he; rfl

namespace CompleteBinaryHT

section OrthogonalGauge

variable {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}

/-- Global tensor invariance of `CompleteBinaryHT.evalTensor` under any edge-gauge family `Q`
satisfying `(Q e)ᵀ * Q e = 1` on every edge `e`. -/
theorem evalTensor_orthogonalGauge_eq {R : Type*} [CommSemiring R]
    (G : CompleteBinaryHT L n rank R)
    {Q : (e : (completeBinaryTree L).edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R}
    (hQ : ∀ e, (Q e)ᵀ * Q e = 1) : evalTensor (G.orthogonalGauge Q) = G.evalTensor := by
  funext i; rw [evalTensor_apply, evalTensor_apply,
    TreeTensor.eval_orthogonalGauge_eq G (isTree_completeBinaryTree L) Q
      (fun e ↦ Matrix.isOrthonormalCols_iff.mpr (hQ e))]

/-- Core Frobenius-norm preservation at every binary tree node `q` under an orthogonal edge-gauge
family `Q` (`∀ e, (Q e)ᵀ * Q e = 1`). -/
theorem frobeniusNorm_coreTensor_orthogonalGauge_eq (G : CompleteBinaryHT L n rank ℝ)
    {Q : (e : (completeBinaryTree L).edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) ℝ}
    (hQ : ∀ e, (Q e)ᵀ * Q e = 1) (q : BinaryTreeNode L) :
    Matrix.frobeniusNorm ((G.orthogonalGauge Q).coreTensor q) =
      Matrix.frobeniusNorm (G.coreTensor q) :=
  TreeTensor.frobeniusNorm_coreTensor_orthogonalGauge G Q
    (fun e ↦ Matrix.isOrthonormalCols_iff.mpr (hQ e)) q

/-- Subtree branch covariance of `CompleteBinaryHT.subtreeEval` under an orthogonal edge-gauge
family `Q`: interior subtree edges cancel while `parentEdge q h0` acts linearly by
`Q (parentEdge q h0)`. -/
theorem subtreeEval_orthogonalGauge {R : Type*} [CommSemiring R]
    (G : CompleteBinaryHT L n rank R)
    {Q : (e : (completeBinaryTree L).edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R}
    (hQ : ∀ e, (Q e)ᵀ * Q e = 1) (q : BinaryTreeNode L) (h0 : 0 < q.1.1)
    (i : Fin (2 ^ L) → Fin n) (γ : Fin (rank (parentEdge q h0))) :
    subtreeEval (G.orthogonalGauge Q) q h0 i γ =
      ∑ γ' : Fin (rank (parentEdge q h0)),
        Q (parentEdge q h0) γ γ' * G.subtreeEval q h0 i γ' := by
  let he : (⟨s(q, binaryParent q h0), (adj_binaryParent q h0).symm⟩ :
      (completeBinaryTree L).edgeSet) = parentEdge q h0 := Subtype.ext Sym2.eq_swap
  let iso := finCongr (congrArg rank he.symm)
  rw [subtreeEval_def, TreeTensor.subtreeEval_orthogonalGauge G (isTree_completeBinaryTree L) Q
    (fun e ↦ Matrix.isOrthonormalCols_iff.mpr (hQ e)) (adj_binaryParent q h0).symm,
    ← iso.sum_comp]
  refine Finset.sum_congr rfl fun γ' _ ↦ ?_
  rw [subtreeEval_def]
  exact congrArg (· * _) (matrix_cast_apply Q he γ γ')

/-- Explicit 3-bond contraction `(Q_a ⊗ Q_b ⊗ Q_f) G_q` of the gauged middle-node core
`middleCore (G.orthogonalGauge Q) q h0 hL` along the two child edges and parent edge. -/
theorem middleCore_orthogonalGauge {R : Type*} [CommSemiring R]
    (G : CompleteBinaryHT L n rank R)
    (Q : (e : (completeBinaryTree L).edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R)
    (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (α : Fin (rank (leftChildEdge q hL))) (β : Fin (rank (rightChildEdge q hL)))
    (γ : Fin (rank (parentEdge q h0))) :
    middleCore (G.orthogonalGauge Q) q h0 hL α β γ =
      ∑ α' : Fin (rank (leftChildEdge q hL)), ∑ β' : Fin (rank (rightChildEdge q hL)),
        ∑ γ' : Fin (rank (parentEdge q h0)),
          Q (leftChildEdge q hL) α α' * Q (rightChildEdge q hL) β β' *
            Q (parentEdge q h0) γ γ' * G.middleCore q h0 hL α' β' γ' := by
  classical
  rw [middleCore_def, TreeTensor.intSlice_apply, TreeTensor.orthogonalGauge_core,
    Matrix.multilinearContract_apply, ← (middleBondEquiv q h0 hL).sum_comp, Fintype.sum_prod_type]
  have hne := (binaryLeftChild_ne_binaryRightChild q hL).symm
  have hna : binaryParent q h0 ≠ binaryLeftChild q hL :=
    fun h ↦ by have := congrArg (fun z : BinaryTreeNode L ↦ z.1.1) h; simp at this
  have hnb : binaryParent q h0 ≠ binaryRightChild q hL :=
    fun h ↦ by have := congrArg (fun z : BinaryTreeNode L ↦ z.1.1) h; simp at this
  have hea_eb : leftIncEdge q hL ≠ rightIncEdge q hL := fun h ↦ by
    have hv := congrArg (fun e ↦ (otherVertex q e).1) h
    rw [otherVertex_leftIncEdge, otherVertex_rightIncEdge] at hv
    exact binaryLeftChild_ne_binaryRightChild q hL hv
  have hea_ef : leftIncEdge q hL ≠ parentIncEdge q h0 := fun h ↦ by
    have hv := congrArg (fun e ↦ (otherVertex q e).1) h
    rw [otherVertex_leftIncEdge, otherVertex_parentIncEdge] at hv; exact hna hv.symm
  have heb_ef : rightIncEdge q hL ≠ parentIncEdge q h0 := fun h ↦ by
    have hv := congrArg (fun e ↦ (otherVertex q e).1) h
    rw [otherVertex_rightIncEdge, otherVertex_parentIncEdge] at hv; exact hnb hv.symm
  have huniv : (Finset.univ : Finset ((completeBinaryTree L).incidenceSet q)) =
      {leftIncEdge q hL, rightIncEdge q hL, parentIncEdge q h0} := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
      (otherVertex q e).1).mpr (otherVertex q e).2
    rw [neighborFinset_middle h0 hL, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hw
    rcases hw with hf | ha | hb
    · exact Or.inr (Or.inr (Subtype.ext ((incidentEdge_otherVertex q e).symm.trans
        (by rw [incidentEdge_val, hf, Sym2.eq_swap]; exact (parentEdge_val q h0).symm))))
    · exact Or.inl (Subtype.ext ((incidentEdge_otherVertex q e).symm.trans
        (by rw [incidentEdge_val, ha]; exact (leftChildEdge_val q hL).symm)))
    · exact Or.inr (Or.inl (Subtype.ext ((incidentEdge_otherVertex q e).symm.trans
        (by rw [incidentEdge_val, hb]; exact (rightChildEdge_val q hL).symm))))
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β' _ ↦ Finset.sum_congr rfl fun γ' _ ↦ ?_
  rw [middleBondEquiv_apply]
  have hcore_eq : G.core q ((nodePhysEquivOfNotMem (notMem_binaryLeaves_iff.mpr hL)).symm
      PUnit.unit) (middleBond q h0 hL α' β' γ') = G.middleCore q h0 hL α' β' γ' := by
    rw [middleCore_def, TreeTensor.intSlice_apply]
  rw [hcore_eq, huniv, Finset.prod_insert (by simp [hea_eb, hea_ef]),
    Finset.prod_insert (by simp [heb_ef]), Finset.prod_singleton]
  have qa : Q (leftChildEdge q hL) (middleBond q h0 hL α β γ (leftIncEdge q hL))
      (middleBond q h0 hL α' β' γ' (leftIncEdge q hL)) = Q (leftChildEdge q hL) α α' := by
    rw [middleBond_of_left h0 hL α β γ (otherVertex_leftIncEdge q hL),
      middleBond_of_left h0 hL α' β' γ' (otherVertex_leftIncEdge q hL)]
    exact matrix_cast_apply Q rfl α α'
  have qb : Q (rightChildEdge q hL) (middleBond q h0 hL α β γ (rightIncEdge q hL))
      (middleBond q h0 hL α' β' γ' (rightIncEdge q hL)) = Q (rightChildEdge q hL) β β' := by
    rw [middleBond_of_right h0 hL α β γ (otherVertex_rightIncEdge q hL),
      middleBond_of_right h0 hL α' β' γ' (otherVertex_rightIncEdge q hL)]
    exact matrix_cast_apply Q rfl β β'
  have qf : Q (parentEdge q h0) (middleBond q h0 hL α β γ (parentIncEdge q h0))
      (middleBond q h0 hL α' β' γ' (parentIncEdge q h0)) = Q (parentEdge q h0) γ γ' := by
    rw [middleBond_of_parent h0 hL α β γ (otherVertex_parentIncEdge q h0),
      middleBond_of_parent h0 hL α' β' γ' (otherVertex_parentIncEdge q h0)]
    exact matrix_cast_apply Q rfl γ γ'
  exact congrArg (· * _) ((congrArg₂ (· * ·) qa (congrArg₂ (· * ·) qb qf)).trans
    (mul_assoc _ _ _).symm)

/-- Explicit 1-bond contraction `(I_n ⊗ Q_f) G_q` of the gauged leaf core
`leafCore (G.orthogonalGauge Q) q hL hq` along the single parent edge. -/
theorem leafCore_orthogonalGauge {R : Type*} [CommSemiring R]
    (G : CompleteBinaryHT L n rank R)
    (Q : (e : (completeBinaryTree L).edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R)
    (q : BinaryTreeNode L) (hL : 1 ≤ L) (hq : q ∈ binaryLeaves L) (s : Fin n)
    (γ : Fin (rank (parentEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega)))) :
    leafCore (G.orthogonalGauge Q) q hL hq s γ =
      ∑ γ' : Fin (rank (parentEdge q (by
          have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega))),
        Q (parentEdge q (by
            have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega))
          γ γ' * G.leafCore q hL hq s γ' := by
  classical
  have h0 : 0 < q.1.1 := by
    have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
  rw [leafCore_def, TreeTensor.extSlice_apply, TreeTensor.orthogonalGauge_core,
    Matrix.multilinearContract_apply]
  have hef_eq : ∀ e : (completeBinaryTree L).incidenceSet q, e = parentIncEdge q h0 := fun e ↦ by
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
      (otherVertex q e).1).mpr (otherVertex q e).2
    rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
    exact Subtype.ext ((incidentEdge_otherVertex q e).symm.trans
      (by rw [incidentEdge_val, hw, Sym2.eq_swap]; exact (parentEdge_val q h0).symm))
  let eqv : Fin (rank (parentEdge q h0)) ≃
      ((e : (completeBinaryTree L).incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :=
    { toFun := fun γ' e ↦ Fin.cast (congrArg rank (by rw [hef_eq e]; rfl)) γ'
      invFun := fun θ ↦ θ (parentIncEdge q h0)
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun θ ↦ funext fun e ↦ Fin.ext (by cases hef_eq e; rfl) }
  rw [← eqv.sum_comp]
  have huniv : (Finset.univ : Finset ((completeBinaryTree L).incidenceSet q)) =
      {parentIncEdge q h0} := by ext e; simp [hef_eq e]
  refine Finset.sum_congr rfl fun γ' _ ↦ ?_
  rw [huniv, Finset.prod_singleton]
  have hleaf_eq : G.core q ((nodePhysEquivOfMem hq).symm s) (eqv γ') =
      G.leafCore q hL hq s γ' := by
    rw [leafCore_def, TreeTensor.extSlice_apply]; congr 1
  exact congrArg₂ (· * ·) (matrix_cast_apply Q rfl γ γ') hleaf_eq

/-- Explicit 2-bond contraction `(Q_a ⊗ Q_b) G_r` of the gauged root core
`rootCore (G.orthogonalGauge Q) hL` along the left-child and right-child edges at `binaryRoot L`. -/
theorem rootCore_orthogonalGauge {R : Type*} [CommSemiring R]
    (G : CompleteBinaryHT L n rank R)
    (Q : (e : (completeBinaryTree L).edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) R)
    (hL : 1 ≤ L)
    (α : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))))
    (β : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)))) :
    rootCore (G.orthogonalGauge Q) hL α β =
      ∑ α' : Fin (rank (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))),
        ∑ β' : Fin (rank (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL))),
          Q (leftChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)) α α' *
            Q (rightChildEdge (binaryRoot L) (by rw [binaryRoot_level]; exact hL)) β β' *
            G.rootCore hL α' β' := by
  classical
  let hL' : (binaryRoot L).1.1 < L := by rw [binaryRoot_level]; exact hL
  rw [rootCore_def, TreeTensor.intSlice_apply, TreeTensor.orthogonalGauge_core,
    Matrix.multilinearContract_apply, ← (rootBondEquiv hL).sum_comp, Fintype.sum_prod_type]
  have hne := (binaryLeftChild_ne_binaryRightChild (binaryRoot L) hL').symm
  have hea_eb : leftIncEdge (binaryRoot L) hL' ≠ rightIncEdge (binaryRoot L) hL' := fun h ↦ by
    have hv := congrArg (fun e ↦ (otherVertex (binaryRoot L) e).1) h
    rw [otherVertex_leftIncEdge, otherVertex_rightIncEdge] at hv
    exact binaryLeftChild_ne_binaryRightChild (binaryRoot L) hL' hv
  have huniv : (Finset.univ : Finset ((completeBinaryTree L).incidenceSet (binaryRoot L))) =
      {leftIncEdge (binaryRoot L) hL', rightIncEdge (binaryRoot L) hL'} := by
    ext e
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) (binaryRoot L)
      (otherVertex (binaryRoot L) e).1).mpr (otherVertex (binaryRoot L) e).2
    rw [neighborFinset_binaryRoot hL, Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hw with ha | hb
    · exact Or.inl (Subtype.ext ((incidentEdge_otherVertex (binaryRoot L) e).symm.trans
        (by rw [incidentEdge_val, ha]; exact (leftChildEdge_val _ hL').symm)))
    · exact Or.inr (Subtype.ext ((incidentEdge_otherVertex (binaryRoot L) e).symm.trans
        (by rw [incidentEdge_val, hb]; exact (rightChildEdge_val _ hL').symm)))
  refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
  rw [rootBondEquiv_apply]
  have hcore_eq : G.core (binaryRoot L)
      ((nodePhysEquivOfNotMem (notMem_binaryLeaves_iff.mpr hL')).symm PUnit.unit)
      (rootBond hL α' β') = G.rootCore hL α' β' := by
    rw [rootCore_def, TreeTensor.intSlice_apply]
  rw [hcore_eq, huniv, Finset.prod_pair hea_eb]
  have qa : Q (leftChildEdge (binaryRoot L) hL') (rootBond hL α β (leftIncEdge (binaryRoot L) hL'))
      (rootBond hL α' β' (leftIncEdge (binaryRoot L) hL')) =
      Q (leftChildEdge (binaryRoot L) hL') α α' := by
    rw [rootBond_of_left hL α β (otherVertex_leftIncEdge (binaryRoot L) hL'),
      rootBond_of_left hL α' β' (otherVertex_leftIncEdge (binaryRoot L) hL')]
    exact matrix_cast_apply Q rfl α α'
  have qb : Q (rightChildEdge (binaryRoot L) hL')
      (rootBond hL α β (rightIncEdge (binaryRoot L) hL'))
      (rootBond hL α' β' (rightIncEdge (binaryRoot L) hL')) =
      Q (rightChildEdge (binaryRoot L) hL') β β' := by
    rw [rootBond_of_right hL α β (otherVertex_rightIncEdge (binaryRoot L) hL'),
      rootBond_of_right hL α' β' (otherVertex_rightIncEdge (binaryRoot L) hL')]
    exact matrix_cast_apply Q rfl β β'
  exact congrArg (· * _) (congrArg₂ (· * ·) qa qb)

/-- Reindexing along `binaryLeafEquiv L` preserves the Frobenius distance between
`CompleteBinaryHT.evalTensor` and `TreeTensorNetwork.eval`. -/
theorem frobeniusNorm_sub_evalTensor_eq (G F : CompleteBinaryHT L n rank ℝ) :
    Matrix.frobeniusNorm (G.evalTensor - F.evalTensor) =
      Matrix.frobeniusNorm (G.eval - F.eval) := by
  have hsq : Matrix.frobeniusNorm (G.evalTensor - F.evalTensor) ^ 2 =
      Matrix.frobeniusNorm (G.eval - F.eval) ^ 2 := by
    simp only [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
    let eqv : (Fin (2 ^ L) → Fin n) ≃ (binaryLeaves L → Fin n) :=
      Equiv.piCongrLeft' (fun _ ↦ Fin n) (binaryLeafEquiv L).symm
    rw [← eqv.sum_comp (fun j ↦ (G.eval - F.eval) j * (G.eval - F.eval) j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : eqv i = fun w ↦ i (binaryLeafEquiv L w) :=
      funext fun w ↦ by simp [eqv, Equiv.piCongrLeft']
    simp [hi, evalTensor_apply]
  nlinarith [Matrix.frobeniusNorm_nonneg (G.evalTensor - F.evalTensor),
    Matrix.frobeniusNorm_nonneg (G.eval - F.eval)]

end OrthogonalGauge

end CompleteBinaryHT

/-! ### 2. Reference `M`-Seminorm & Exact Leave-One-Out Theorem -/

/-- Local node tensor space at vertex `q` combining `NodePhys ext phys q` and incident bonds. -/
abbrev WarmNodeTensor {V : Type*} [DecidableEq V] (T : SimpleGraph V) (ext : Finset V)
    (phys : ext → ℕ) (rank : T.edgeSet → ℕ) (q : V) : Type _ :=
  ((k : Option (T.incidenceSet q)) →
    NodeMode (NodePhys ext phys q) (fun e : T.incidenceSet q ↦ rank ⟨e.1, e.2.1⟩) k) → ℝ
/-- Incident edge-gauge matrix family at vertex `q`. -/
abbrev WarmIncGauge {V : Type*} (T : SimpleGraph V) (rank : T.edgeSet → ℕ) (q : V) : Type _ :=
  (e : T.incidenceSet q) → Matrix (Fin (rank ⟨e.1, e.2.1⟩)) (Fin (rank ⟨e.1, e.2.1⟩)) ℝ
/-- Euclidean space view of local node tensors at vertex `q` for gradient and convexity calculus. -/
abbrev WarmNodeEuclid {V : Type*} [DecidableEq V] (T : SimpleGraph V) (ext : Finset V)
    (phys : ext → ℕ) (rank : T.edgeSet → ℕ) (q : V) : Type _ :=
  EuclideanSpace ℝ ((k : Option (T.incidenceSet q)) →
    NodeMode (NodePhys ext phys q) (fun e : T.incidenceSet q ↦ rank ⟨e.1, e.2.1⟩) k)

section LeaveOneOut

variable {V : Type*} {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
  {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
  (F : TreeTensor T ext phys rank ℝ) (q : V)

/-- Reference `M`-quadratic seminorm `⟨X, (I ⊗ ⨂_{e ∈ E(q)} M_e) X⟩_F` induced at node `q` by
the self-messages `F.incidentSelfMsgs q` of a reference tree tensor network `F`. -/
noncomputable def warmMNormSq (X : WarmNodeTensor T ext phys rank q) : ℝ :=
  Matrix.frobeniusInner X
    (Matrix.multilinearContract (nodeLiftMat (NodePhys ext phys q) (F.incidentSelfMsgs q)) X)
/-- Definitional expansion of `warmMNormSq`. -/
theorem warmMNormSq_def (X : WarmNodeTensor T ext phys rank q) :
    warmMNormSq F q X = Matrix.frobeniusInner X
      (Matrix.multilinearContract
        (nodeLiftMat (NodePhys ext phys q) (F.incidentSelfMsgs q)) X) := by rfl
/-- Nonnegativity of `warmMNormSq` from positive semidefiniteness of reference self-messages. -/
theorem warmMNormSq_nonneg (X : WarmNodeTensor T ext phys rank q) : 0 ≤ warmMNormSq F q X :=
  Matrix.frobeniusInner_multilinearContract_nonneg
    (nodeLiftMat_posSemidef (NodePhys ext phys q) (F.incidentSelfMsgs_posSemidef q)) X
/-- Evaluating `warmMNormSq` at `0` yields `0`. -/
@[simp, grind =] theorem warmMNormSq_zero : warmMNormSq F q 0 = 0 := by simp [warmMNormSq_def]
/-- Quadratic homogeneity `warmMNormSq F q (c • X) = c ^ 2 * warmMNormSq F q X`. -/
theorem warmMNormSq_smul (c : ℝ) (X : WarmNodeTensor T ext phys rank q) :
    warmMNormSq F q (c • X) = c ^ 2 * warmMNormSq F q X := by
  rw [warmMNormSq_def, warmMNormSq_def, Matrix.multilinearContract_smul,
    Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_smul_right]; ring
/-- The reference `M`-seminorm squared of `F`'s own core at `q` equals `‖F.eval‖_F ^ 2`. -/
theorem warmMNormSq_ref_eq_frobeniusNorm_sq (hT : T.IsTree) :
    warmMNormSq F q (nodeTensorOfSlices (F.core q)) = Matrix.frobeniusNorm F.eval ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, TreeTensor.frobeniusInner_eval_self_eq F hT q, warmMNormSq_def,
    frobeniusInner_multilinearContract_nodeLiftMat_eq_sum_slices]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma warmMNormSq_sub_eq_nodeQuadratic (A B : WarmNodeTensor T ext phys rank q) :
    warmMNormSq F q (A - B) =
      nodeQuadratic (F.incidentSelfMsgs q)
        (Matrix.multilinearContract
          (nodeLiftMat (NodePhys ext phys q) (F.incidentSelfMsgs q)) B)
        (warmMNormSq F q B) A := by
  let L := nodeLiftMat (NodePhys ext phys q) (F.incidentSelfMsgs q)
  have hsymm : ∀ k, (L k).IsSymm := nodeLiftMat_isSymm _ (F.incidentSelfMsgs_isSymm q)
  rw [warmMNormSq_def, warmMNormSq_def, nodeQuadratic_def, Matrix.multilinearContract_sub,
    Matrix.frobeniusInner_sub_left, Matrix.frobeniusInner_sub_right,
    Matrix.frobeniusInner_sub_right]
  have h1 : Matrix.frobeniusInner B (Matrix.multilinearContract L A) =
      Matrix.frobeniusInner (Matrix.multilinearContract L B) A := by
    rw [← Matrix.frobeniusInner_multilinearContract_self_symm hsymm B A, Matrix.frobeniusInner_comm]
  have h2 : Matrix.frobeniusInner A (Matrix.multilinearContract L B) =
      Matrix.frobeniusInner (Matrix.multilinearContract L B) A := Matrix.frobeniusInner_comm _ _
  linarith

/-- **Exact Leave-One-Out Theorem**: if `Q` is an orthogonal edge-gauge family (`(Q e)ᵀ * Q e = 1`
for all `e`) such that `G.orthogonalGauge Q` matches `F` at every vertex `v ≠ q`, then
`‖G.eval - F.eval‖_F ^ 2 = warmMNormSq F q ((Q · G)_q - F_q)`. -/
theorem leave_one_out_frobenius_eq_warmMNormSq (G F : TreeTensor T ext phys rank ℝ)
    (hT : T.IsTree) (q : V) {Q : (e : T.edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) ℝ}
    (hQ : ∀ e, (Q e)ᵀ * Q e = 1)
    (hmatch : ∀ v, v ≠ q → (G.orthogonalGauge Q).core v = F.core v) :
    Matrix.frobeniusNorm (G.eval - F.eval) ^ 2 =
      warmMNormSq F q
        (nodeTensorOfSlices ((G.orthogonalGauge Q).core q) - nodeTensorOfSlices (F.core q)) := by
  have heval : G.eval = (G.orthogonalGauge Q).eval :=
    (G.eval_orthogonalGauge_eq hT Q (fun e ↦ Matrix.isOrthonormalCols_iff.mpr (hQ e))).symm
  have hrep : G.orthogonalGauge Q = F.replaceCore q ((G.orthogonalGauge Q).core q) := by
    refine TreeTensor.core_ext fun v p β ↦ ?_
    by_cases hv : v = q
    · subst hv; rw [TreeTensor.replaceCore_core_same]
    · rw [TreeTensor.replaceCore_core_ne F hv, hmatch v hv]
  have hrhs_eq : (nodeTensorOfSlices fun p ↦
        Matrix.multilinearContract (F.incidentSelfMsgs q) (F.core q p)) =
      Matrix.multilinearContract (nodeLiftMat (NodePhys ext phys q) (F.incidentSelfMsgs q))
        (nodeTensorOfSlices (F.core q)) := by
    conv_rhs => rw [← nodeTensorOfSlices_nodeSlice (Matrix.multilinearContract _ _)]
    congr 1; funext p
    rw [nodeSlice_multilinearContract_nodeLiftMat, nodeSlice_nodeTensorOfSlices]
  rw [heval, hrep, TreeTensor.frobeniusNorm_sq_sub_eq_nodeQuadratic F F hT q,
    show TreeTensor.incidentCrossMsgs F F q = F.incidentSelfMsgs q from rfl, hrhs_eq,
    ← warmMNormSq_ref_eq_frobeniusNorm_sq F q hT, ← warmMNormSq_sub_eq_nodeQuadratic,
    TreeTensor.replaceCore_core_same]

/-- Embed a 3-way middle-node core `T3(α, β, γ)` at middle node `q` (`0 < q.1.1`, `q.1.1 < L`)
into `WarmNodeTensor (completeBinaryTree L) (binaryLeaves L) (fun _ ↦ n) rank q`. -/
def middleNodeTensor {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (T3 : Fin (rank (leftChildEdge q hL)) → Fin (rank (rightChildEdge q hL)) →
      Fin (rank (parentEdge q h0)) → ℝ) :
    WarmNodeTensor (completeBinaryTree L) (binaryLeaves L) (fun _ ↦ n) rank q :=
  nodeTensorOfSlices fun _ θ ↦
    let p := (CompleteBinaryHT.middleBondEquiv q h0 hL).symm θ
    T3 p.1 p.2.1 p.2.2
/-- Definitional expansion of `middleNodeTensor`. -/
theorem middleNodeTensor_def {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    (T3 : Fin (rank (leftChildEdge q hL)) → Fin (rank (rightChildEdge q hL)) →
      Fin (rank (parentEdge q h0)) → ℝ) :
    middleNodeTensor (n := n) q h0 hL T3 = nodeTensorOfSlices fun _ θ ↦
      let p := (CompleteBinaryHT.middleBondEquiv q h0 hL).symm θ
      T3 p.1 p.2.1 p.2.2 := by rfl

private lemma middleNodeTensor_middleCore_eq {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (C : CompleteBinaryHT L n rank ℝ) (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L) :
    middleNodeTensor (n := n) q h0 hL (C.middleCore q h0 hL) = nodeTensorOfSlices (C.core q) := by
  have hnot : q ∉ binaryLeaves L := notMem_binaryLeaves_iff.mpr hL
  ext idx; rw [middleNodeTensor_def, nodeTensorOfSlices_apply, nodeTensorOfSlices_apply]
  dsimp only; rw [CompleteBinaryHT.middleCore_def, TreeTensor.intSlice_apply]
  let p0 : NodePhys (binaryLeaves L) (fun _ ↦ n) q := idx none
  have hp : (nodePhysEquivOfNotMem (n := fun _ ↦ n) hnot).symm PUnit.unit = p0 :=
    (nodePhys_subsingleton_of_notMem (n := fun _ ↦ n) hnot).elim _ _
  have hθ : CompleteBinaryHT.middleBond q h0 hL
      ((CompleteBinaryHT.middleBondEquiv q h0 hL).symm fun k ↦ (idx (some k)).down).1
      ((CompleteBinaryHT.middleBondEquiv q h0 hL).symm fun k ↦ (idx (some k)).down).2.1
      ((CompleteBinaryHT.middleBondEquiv q h0 hL).symm fun k ↦ (idx (some k)).down).2.2 =
      fun k ↦ (idx (some k)).down := (CompleteBinaryHT.middleBondEquiv q h0 hL).apply_symm_apply _
  rw [hp, hθ]

/-- **Exact Leave-One-Out Theorem on `CompleteBinaryHT`**: if `(G.orthogonalGauge Q).core v =
F.core v` at all `v ≠ q` for orthogonal `Q`, then `‖G.evalTensor - F.evalTensor‖_F ^ 2` equals
`warmMNormSq F q ((Q · G)_q - F_q)`. -/
theorem leave_one_out_binaryHT {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (G F : CompleteBinaryHT L n rank ℝ) (q : BinaryTreeNode L)
    {Q : (e : (completeBinaryTree L).edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) ℝ}
    (hQ : ∀ e, (Q e)ᵀ * Q e = 1)
    (hmatch : ∀ v, v ≠ q → (G.orthogonalGauge Q).core v = F.core v) :
    Matrix.frobeniusNorm (G.evalTensor - F.evalTensor) ^ 2 =
      warmMNormSq F q
        (nodeTensorOfSlices ((G.orthogonalGauge Q).core q) - nodeTensorOfSlices (F.core q)) := by
  rw [CompleteBinaryHT.frobeniusNorm_sub_evalTensor_eq]
  exact leave_one_out_frobenius_eq_warmMNormSq G F (isTree_completeBinaryTree L) q hQ hmatch

/-- **Middle-Node Leave-One-Out Identity on `CompleteBinaryHT`**: at any middle node `q`
(`0 < q.1.1`, `q.1.1 < L`), when `(G.orthogonalGauge Q).core v = F.core v` for all `v ≠ q` and
`Q` is orthogonal, `‖G.evalTensor - F.evalTensor‖_F ^ 2` equals the `M`-seminorm squared of
`(Q_a ⊗ Q_b ⊗ Q_f) G_q - F_q`. -/
theorem leave_one_out_binaryHT_middle {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (G F : CompleteBinaryHT L n rank ℝ) (q : BinaryTreeNode L) (h0 : 0 < q.1.1) (hL : q.1.1 < L)
    {Q : (e : (completeBinaryTree L).edgeSet) → Matrix (Fin (rank e)) (Fin (rank e)) ℝ}
    (hQ : ∀ e, (Q e)ᵀ * Q e = 1)
    (hmatch : ∀ v, v ≠ q → (G.orthogonalGauge Q).core v = F.core v) :
    Matrix.frobeniusNorm (G.evalTensor - F.evalTensor) ^ 2 =
      warmMNormSq F q
        (middleNodeTensor (n := n) q h0 hL (fun α β γ ↦
            ∑ α' : Fin (rank (leftChildEdge q hL)), ∑ β' : Fin (rank (rightChildEdge q hL)),
              ∑ γ' : Fin (rank (parentEdge q h0)),
                Q (leftChildEdge q hL) α α' * Q (rightChildEdge q hL) β β' *
                  Q (parentEdge q h0) γ γ' * G.middleCore q h0 hL α' β' γ') -
          middleNodeTensor (n := n) q h0 hL (F.middleCore q h0 hL)) := by
  have hg : (fun α β γ ↦
      ∑ α' : Fin (rank (leftChildEdge q hL)), ∑ β' : Fin (rank (rightChildEdge q hL)),
        ∑ γ' : Fin (rank (parentEdge q h0)),
          Q (leftChildEdge q hL) α α' * Q (rightChildEdge q hL) β β' *
            Q (parentEdge q h0) γ γ' * G.middleCore q h0 hL α' β' γ') =
      CompleteBinaryHT.middleCore (G.orthogonalGauge Q) q h0 hL :=
    funext fun α ↦ funext fun β ↦ funext fun γ ↦
      (CompleteBinaryHT.middleCore_orthogonalGauge G Q q h0 hL α β γ).symm
  rw [hg, middleNodeTensor_middleCore_eq (G.orthogonalGauge Q), middleNodeTensor_middleCore_eq F]
  exact leave_one_out_binaryHT G F q hQ hmatch

end LeaveOneOut

/-! ### 3. Local Decoupled Objective, Initial `M`-Norm Scaling & Optimal Global Rescale -/

section LocalObjectiveAndScaling

variable {V : Type*} {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
  {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
  (F : TreeTensor T ext phys rank ℝ) (q : V)

/-- Local decoupled warm-initialization objective `‖(I ⊗ ⨂ Q_e) G_q - F_q‖_M ^ 2 + logBarrier μ G_q`
at node `q` with incident edge gauges `Q_inc` and barrier parameter `μ`. -/
noncomputable def warmLocalLoss (Q_inc : WarmIncGauge T rank q) (μ : ℝ)
    (G_q : WarmNodeTensor T ext phys rank q) : ℝ :=
  warmMNormSq F q
    (Matrix.multilinearContract (nodeLiftMat (NodePhys ext phys q) Q_inc) G_q -
      nodeTensorOfSlices (F.core q)) + logBarrier μ G_q
/-- Definitional expansion of `warmLocalLoss`. -/
theorem warmLocalLoss_def (Q_inc : WarmIncGauge T rank q) (μ : ℝ)
    (G_q : WarmNodeTensor T ext phys rank q) :
    warmLocalLoss F q Q_inc μ G_q = warmMNormSq F q
      (Matrix.multilinearContract (nodeLiftMat (NodePhys ext phys q) Q_inc) G_q -
        nodeTensorOfSlices (F.core q)) + logBarrier μ G_q := by rfl
/-- Local warm-initialization objective at a non-root node `q` parameterized by the free parent-edge
gauge `Q_p` on `e_par` while child-edge gauges `Q_children` remain fixed. -/
noncomputable def warmLocalLossWithParent (Q_children : WarmIncGauge T rank q)
    (e_par : T.incidenceSet q) (μ : ℝ)
    (Q_p : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ)
    (G_q : WarmNodeTensor T ext phys rank q) : ℝ :=
  warmLocalLoss F q (Function.update Q_children e_par Q_p) μ G_q
/-- Definitional expansion of `warmLocalLossWithParent`. -/
theorem warmLocalLossWithParent_def (Q_children : WarmIncGauge T rank q)
    (e_par : T.incidenceSet q) (μ : ℝ)
    (Q_p : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ)
    (G_q : WarmNodeTensor T ext phys rank q) :
    warmLocalLossWithParent F q Q_children e_par μ Q_p G_q =
      warmLocalLoss F q (Function.update Q_children e_par Q_p) μ G_q := by rfl
/-- Positive scalar factor `√(‖F_q‖_M ^ 2 / ‖G_q‖_M ^ 2)` rescaling an initial positive core `G_q`
to match the reference `M`-norm `‖F_q‖_M`. -/
noncomputable def warmInitScale (G_q : WarmNodeTensor T ext phys rank q) : ℝ :=
  Real.sqrt (warmMNormSq F q (nodeTensorOfSlices (F.core q)) / warmMNormSq F q G_q)
/-- Definitional expansion of `warmInitScale`. -/
theorem warmInitScale_def (G_q : WarmNodeTensor T ext phys rank q) :
    warmInitScale F q G_q =
      Real.sqrt (warmMNormSq F q (nodeTensorOfSlices (F.core q)) / warmMNormSq F q G_q) := by
  rfl

/-- **Initial `M`-Norm Scalar Matching**: when `0 < warmMNormSq F q G_q`,
`0 < warmMNormSq F q F_q`, and `G_q` is entrywise strictly positive, scaling `G_q` by
`c := warmInitScale F q G_q` yields `0 < c`, preserves strict entrywise positivity, and achieves
exact equality `warmMNormSq F q (c • G_q) = warmMNormSq F q F_q`. -/
theorem warmInitScale_pos_and_mNormSq_eq {G_q : WarmNodeTensor T ext phys rank q}
    (hG_norm : 0 < warmMNormSq F q G_q)
    (hF_norm : 0 < warmMNormSq F q (nodeTensorOfSlices (F.core q)))
    (hG_pos : ∀ idx, 0 < G_q idx) :
    0 < warmInitScale F q G_q ∧ (∀ idx, 0 < (warmInitScale F q G_q • G_q) idx) ∧
      warmMNormSq F q (warmInitScale F q G_q • G_q) =
        warmMNormSq F q (nodeTensorOfSlices (F.core q)) := by
  have hc : 0 < warmInitScale F q G_q := Real.sqrt_pos.mpr (div_pos hF_norm hG_norm)
  refine ⟨hc, fun idx ↦ mul_pos hc (hG_pos idx), ?_⟩
  rw [warmMNormSq_smul, warmInitScale_def, Real.sq_sqrt (div_nonneg hF_norm.le hG_norm.le),
    div_mul_cancel₀ _ hG_norm.ne']

/-- Optimal global least-squares scalar factor `⟨P_G, P_tilde⟩_F / ‖P_G‖_F ^ 2` minimizing
`‖c • P_G - P_tilde‖_F ^ 2` over `c : ℝ`. -/
noncomputable def optimalScale {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (P_G P_tilde : ((i : ι) → α i) → ℝ) : ℝ :=
  Matrix.frobeniusInner P_G P_tilde / Matrix.frobeniusNorm P_G ^ 2
/-- Definitional expansion of `optimalScale`. -/
theorem optimalScale_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (P_G P_tilde : ((i : ι) → α i) → ℝ) :
    optimalScale P_G P_tilde = Matrix.frobeniusInner P_G P_tilde / Matrix.frobeniusNorm P_G ^ 2 :=
  by rfl

/-- **Optimal Global Scalar Rescale**: for any nonzero tensor `P_G` (`‖P_G‖_F ≠ 0`) and target
`P_tilde`, `c* := optimalScale P_G P_tilde` globally minimizes `‖c • P_G - P_tilde‖_F ^ 2` over all
`c : ℝ`, attaining `‖P_tilde‖_F ^ 2 - ⟨P_G, P_tilde⟩_F ^ 2 / ‖P_G‖_F ^ 2 ≤ ‖P_G - P_tilde‖_F ^ 2`.
-/
theorem isLeast_optimalScale_frobeniusNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {P_G : ((i : ι) → α i) → ℝ}
    (hPG : Matrix.frobeniusNorm P_G ≠ 0) (P_tilde : ((i : ι) → α i) → ℝ) :
    IsLeast (Set.range fun c : ℝ ↦ Matrix.frobeniusNorm (c • P_G - P_tilde) ^ 2)
        (Matrix.frobeniusNorm (optimalScale P_G P_tilde • P_G - P_tilde) ^ 2) ∧
      Matrix.frobeniusNorm (optimalScale P_G P_tilde • P_G - P_tilde) ^ 2 =
        Matrix.frobeniusNorm P_tilde ^ 2 -
          Matrix.frobeniusInner P_G P_tilde ^ 2 / Matrix.frobeniusNorm P_G ^ 2 ∧
      Matrix.frobeniusNorm (optimalScale P_G P_tilde • P_G - P_tilde) ^ 2 ≤
        Matrix.frobeniusNorm (P_G - P_tilde) ^ 2 := by
  have hpos : 0 < Matrix.frobeniusNorm P_G ^ 2 := sq_pos_of_ne_zero hPG
  have hexp : ∀ c : ℝ, Matrix.frobeniusNorm (c • P_G - P_tilde) ^ 2 =
      Matrix.frobeniusNorm P_G ^ 2 * (c - optimalScale P_G P_tilde) ^ 2 +
        (Matrix.frobeniusNorm P_tilde ^ 2 -
          Matrix.frobeniusInner P_G P_tilde ^ 2 / Matrix.frobeniusNorm P_G ^ 2) := fun c ↦ by
    rw [optimalScale_def]; simp only [Matrix.sq_frobeniusNorm]
    rw [Matrix.frobeniusInner_sub_left, Matrix.frobeniusInner_sub_right,
      Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_smul_left,
      Matrix.frobeniusInner_smul_right, Matrix.frobeniusInner_smul_left,
      Matrix.frobeniusInner_smul_right, Matrix.frobeniusInner_comm P_tilde P_G]
    have hne : Matrix.frobeniusInner P_G P_G ≠ 0 := by
      rw [← Matrix.sq_frobeniusNorm]; exact hpos.ne'
    field_simp [hne]; ring
  have hval : Matrix.frobeniusNorm (optimalScale P_G P_tilde • P_G - P_tilde) ^ 2 =
      Matrix.frobeniusNorm P_tilde ^ 2 -
        Matrix.frobeniusInner P_G P_tilde ^ 2 / Matrix.frobeniusNorm P_G ^ 2 := by
    rw [hexp (optimalScale P_G P_tilde)]; ring
  have hleast : IsLeast (Set.range fun c : ℝ ↦ Matrix.frobeniusNorm (c • P_G - P_tilde) ^ 2)
      (Matrix.frobeniusNorm (optimalScale P_G P_tilde • P_G - P_tilde) ^ 2) :=
    ⟨⟨optimalScale P_G P_tilde, rfl⟩, by
      rintro _ ⟨c, rfl⟩; dsimp only; rw [hval, hexp c]
      nlinarith [sq_nonneg (c - optimalScale P_G P_tilde)]⟩
  exact ⟨hleast, hval, by simpa only [one_smul] using hleast.2 ⟨1, rfl⟩⟩

/-- **Single-Node Positive Realization of Optimal Global Rescale**: when `G` has strictly positive
cores and `0 < ⟨G.eval, P_tilde⟩_F`, scaling vertex `q₀` by `optimalScale G.eval P_tilde` via
`G.smulNode q₀` preserves strict core positivity everywhere, realizes
`optimalScale G.eval P_tilde • G.eval`, and globally minimizes `‖s • G.eval - P_tilde‖_F ^ 2`. -/
theorem smulNode_optimalScale_pos_and_eval (G : TreeTensor T ext phys rank ℝ)
    {P_tilde : ((q : ext) → Fin (phys q)) → ℝ} (q₀ : V) (hG_pos : ∀ q p β, 0 < G.core q p β)
    (hinner : 0 < Matrix.frobeniusInner G.eval P_tilde) :
    let c := optimalScale G.eval P_tilde
    0 < c ∧ (∀ q p β, 0 < (G.smulNode q₀ c).core q p β) ∧ (G.smulNode q₀ c).eval = c • G.eval ∧
      IsLeast (Set.range fun s : ℝ ↦ Matrix.frobeniusNorm (s • G.eval - P_tilde) ^ 2)
        (Matrix.frobeniusNorm ((G.smulNode q₀ c).eval - P_tilde) ^ 2) := by
  intro c
  have hG_ne : G.eval ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.frobeniusInner_zero_left] at hinner; exact lt_irrefl 0 hinner
  have hnorm_ne : Matrix.frobeniusNorm G.eval ≠ 0 :=
    mt (Matrix.frobeniusNorm_eq_zero G.eval).mp hG_ne
  have hc_pos : 0 < c := by
    rw [show c = optimalScale G.eval P_tilde from rfl, optimalScale_def]
    exact div_pos hinner (sq_pos_of_ne_zero hnorm_ne)
  have hcore_pos : ∀ q p β, 0 < (G.smulNode q₀ c).core q p β := fun q p β ↦ by
    by_cases hq : q = q₀
    · subst hq; rw [TreeTensor.smulNode_core_same]; exact mul_pos hc_pos (hG_pos q p β)
    · rw [TreeTensor.smulNode_core_ne G hq]; exact hG_pos q p β
  have heval : (G.smulNode q₀ c).eval = c • G.eval := funext fun i ↦ G.eval_smulNode q₀ c i
  exact ⟨hc_pos, hcore_pos, heval, heval ▸ (isLeast_optimalScale_frobeniusNorm_sq hnorm_ne _).1⟩

end LocalObjectiveAndScaling

/-! ### 4. `Q` Step: Cholesky-Weighted Procrustes, Leaf Reduction, SVD Exactness & Safeguard -/

private lemma nodeLiftMat_cholesky {P : Type*} [Fintype P] [DecidableEq P] {ι : Type*} {d : ι → ℕ}
    {M R : (i : ι) → Matrix (Fin (d i)) (Fin (d i)) ℝ}
    (hR : ∀ i, M i = (R i)ᵀ * R i) (k : Option ι) :
    nodeLiftMat P M k = (nodeLiftMat P R k)ᵀ * nodeLiftMat P R k := by
  cases k with
  | none => rw [nodeLiftMat_none, nodeLiftMat_none]; exact (by simp : (1 : Matrix P P ℝ) = 1ᵀ * 1)
  | some i =>
    ext a b
    rw [Matrix.mul_apply]
    have hmul : (∑ c : NodeMode P d (some i),
        (nodeLiftMat P R (some i))ᵀ a c * nodeLiftMat P R (some i) c b) =
        ∑ c : Fin (d i), (R i)ᵀ a.down c * R i c b.down :=
      Fintype.sum_equiv (Equiv.ulift : NodeMode P d (some i) ≃ Fin (d i)) _ _ fun _ ↦ rfl
    rw [hmul, ← Matrix.mul_apply, ← hR i]
    rfl

private lemma nodeLiftMat_update_eq_singleModeEndo {P : Type*} [Fintype P] [DecidableEq P]
    {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (Q_c : (i : ι) → Matrix (Fin (d i)) (Fin (d i)) ℝ) (i₀ : ι)
    (Q_p : Matrix (Fin (d i₀)) (Fin (d i₀)) ℝ) (k : Option ι) :
    let Q_m : Matrix (NodeMode P d (some i₀)) (NodeMode P d (some i₀)) ℝ :=
      Q_p.reindex Equiv.ulift.symm Equiv.ulift.symm
    nodeLiftMat P (Function.update Q_c i₀ Q_p) k =
      Matrix.singleModeEndo (some i₀) Q_m k * nodeLiftMat P (Function.update Q_c i₀ 1) k := by
  intro Q_m
  cases k with
  | none =>
    rw [Matrix.singleModeEndo_ne (some i₀) Q_m (by simp), nodeLiftMat_none, nodeLiftMat_none]
    exact (Matrix.one_mul 1).symm
  | some i =>
    by_cases hi : i = i₀
    · subst hi; ext a b; rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single b
        (fun c _ hne ↦ by
          have hne' : c.down ≠ b.down := fun h ↦ hne (ULift.ext h)
          rw [Matrix.singleModeEndo_same, nodeLiftMat_some, Function.update_self]
          change Q_m a c * (1 : Matrix (Fin (d i)) (Fin (d i)) ℝ) c.down b.down = 0
          rw [Matrix.one_apply_ne hne', mul_zero])
        (fun hm ↦ (hm (Finset.mem_univ b)).elim)]
      rw [Matrix.singleModeEndo_same, nodeLiftMat_some, nodeLiftMat_some, Function.update_self,
        Function.update_self]
      change Q_p a.down b.down =
        Q_p a.down b.down * (1 : Matrix (Fin (d i)) (Fin (d i)) ℝ) b.down b.down
      rw [Matrix.one_apply_eq, mul_one]
    · have hne : (some i : Option ι) ≠ some i₀ := fun h ↦ hi (Option.some.inj h)
      rw [Matrix.singleModeEndo_ne (some i₀) Q_m hne, nodeLiftMat_some, nodeLiftMat_some,
        Function.update_of_ne hi, Function.update_of_ne hi]; exact (Matrix.one_mul _).symm

section WarmQStep

/-- Matricization of a `NodeMode P d` node tensor along bond mode `some e₀`, typed directly with
row index `Fin (d e₀)`. -/
def bondMatricize {P : Type*} {ι : Type*} [DecidableEq ι] {d : ι → ℕ} (e₀ : ι)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) :
    Matrix (Fin (d e₀)) ((k : {k : Option ι // k ≠ some e₀}) → NodeMode P d k.1) ℝ :=
  (Matrix.modeMatricize (some e₀) X).reindex Equiv.ulift (Equiv.refl _)
/-- Definitional expansion of `bondMatricize`. -/
theorem bondMatricize_def {P : Type*} {ι : Type*} [DecidableEq ι] {d : ι → ℕ} (e₀ : ι)
    (X : ((k : Option ι) → NodeMode P d k) → ℝ) :
    bondMatricize e₀ X = (Matrix.modeMatricize (some e₀) X).reindex Equiv.ulift (Equiv.refl _) :=
  by rfl

variable {V : Type*} {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
  {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
  (F : TreeTensor T ext phys rank ℝ) (q : V)

/-- **`Q`-Step Cholesky Absorption and Weighted Procrustes Expansion**: at any node `q` with
parent incident edge `e_par`, there exist upper-triangular Cholesky factors `R e`
(`F.incidentSelfMsgs q e = (R e)ᵀ * R e`) such that absorbing `Q_children` and `R` on all child
edges `e ≠ e_par` reduces the data term of `warmLocalLossWithParent` to
`Matrix.weightedProcrustesObjective M_f X Z Q_p = (Xᵀ * Q_pᵀ * M_f * Q_p * X).trace -
2 * (Q_pᵀ * K).trace + (Zᵀ * M_f * Z).trace` with `K = M_f * Z * Xᵀ`. -/
theorem exists_warmQStep_cholesky_procrustes (e_par : T.incidenceSet q) :
    ∃ R : WarmIncGauge T rank q,
      (∀ e, (R e).IsUpperTriangular ∧ (∀ i, 0 ≤ R e i i) ∧
        F.incidentSelfMsgs q e = (R e)ᵀ * R e) ∧
      ∀ (Q_children : WarmIncGauge T rank q) (μ : ℝ)
        (Q_p : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ)
        (G_q : WarmNodeTensor T ext phys rank q),
        let R_child := Matrix.inactiveModeMap (some e_par) (nodeLiftMat (NodePhys ext phys q) R)
        let C_hat := Matrix.multilinearContract R_child
          (Matrix.multilinearContract
            (nodeLiftMat (NodePhys ext phys q) (Function.update Q_children e_par 1)) G_q)
        let F_hat := Matrix.multilinearContract R_child (nodeTensorOfSlices (F.core q))
        let X := bondMatricize e_par C_hat
        let Z := bondMatricize e_par F_hat
        let M_f := F.incidentSelfMsgs q e_par
        let K := M_f * Z * Xᵀ
        warmLocalLossWithParent F q Q_children e_par μ Q_p G_q =
            Matrix.weightedProcrustesObjective M_f X Z Q_p + logBarrier μ G_q ∧
          Matrix.weightedProcrustesObjective M_f X Z Q_p =
            (Xᵀ * Q_pᵀ * M_f * Q_p * X).trace - 2 * (Q_pᵀ * K).trace + (Zᵀ * M_f * Z).trace := by
  obtain ⟨R, hR⟩ := Matrix.exists_isUpperTriangular_cholesky_family
    (F.incidentSelfMsgs q) (F.incidentSelfMsgs_posSemidef q)
  refine ⟨R, hR, fun Q_children μ Q_p G_q ↦ ?_⟩
  intro R_child C_hat F_hat X Z M_f K
  let Q_m : Matrix
      (NodeMode (NodePhys ext phys q) (fun e : T.incidenceSet q ↦ rank ⟨e.1, e.2.1⟩) (some e_par))
      (NodeMode (NodePhys ext phys q) (fun e : T.incidenceSet q ↦ rank ⟨e.1, e.2.1⟩) (some e_par))
      ℝ := Q_p.reindex Equiv.ulift.symm Equiv.ulift.symm
  have hmode : Matrix.multilinearContract
      (nodeLiftMat (NodePhys ext phys q) (Function.update Q_children e_par Q_p)) G_q =
      Matrix.modeEndo (some e_par) Q_m (Matrix.multilinearContract
        (nodeLiftMat (NodePhys ext phys q) (Function.update Q_children e_par 1)) G_q) := by
    rw [Matrix.modeEndo_def, Matrix.multilinearContract_multilinearContract]
    congr 1; exact funext (nodeLiftMat_update_eq_singleModeEndo Q_children e_par Q_p)
  have hdata : warmMNormSq F q
      (Matrix.multilinearContract
          (nodeLiftMat (NodePhys ext phys q) (Function.update Q_children e_par Q_p)) G_q -
        nodeTensorOfSlices (F.core q)) = Matrix.weightedProcrustesObjective M_f X Z Q_p := by
    let eι : NodeMode (NodePhys ext phys q)
        (fun e : T.incidenceSet q ↦ rank ⟨e.1, e.2.1⟩) (some e_par) ≃
        Fin (rank ⟨e_par.1, e_par.2.1⟩) := Equiv.ulift
    rw [warmMNormSq_def, hmode,
      Matrix.frobeniusInner_multilinearContract_eq_weightedProcrustes (some e_par)
        (nodeLiftMat (NodePhys ext phys q) (F.incidentSelfMsgs q))
        (nodeLiftMat (NodePhys ext phys q) R)
        (fun k _ ↦ nodeLiftMat_cholesky (fun e ↦ (hR e).2.2) k)
        _ (nodeTensorOfSlices (F.core q)) Q_m,
      ← Matrix.weightedProcrustesObjective_reindex eι (Equiv.refl _)]
    have hM_re : (nodeLiftMat (NodePhys ext phys q) (F.incidentSelfMsgs q) (some e_par)).reindex
        eι eι = M_f := by ext a b; rfl
    have hQ_re : Q_m.reindex eι eι = Q_p := by ext a b; rfl
    rw [hM_re, hQ_re]; rfl
  exact ⟨by rw [warmLocalLossWithParent_def, warmLocalLoss_def, hdata],
    Matrix.weightedProcrustesObjective_eq (F.incidentSelfMsgs_isSymm q e_par) X Z Q_p⟩

/-- **Leaf `Q`-Step Direct Matricization**: at any degree-`1` leaf vertex `q` (`T.degree q = 1`),
there are no child edges, so `warmLocalLossWithParent` reduces directly to
`Matrix.weightedProcrustesObjective M_f (bondMatricize e_par G_q) (bondMatricize e_par F_q) Q_p +
logBarrier μ G_q` without any Cholesky factors. -/
theorem warmQStep_leaf_procrustes_eq {q : V} (hdeg : T.degree q = 1)
    (Q_children : WarmIncGauge T rank q) (e_par : T.incidenceSet q) (μ : ℝ)
    (Q_p : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ)
    (G_q : WarmNodeTensor T ext phys rank q) :
    warmLocalLossWithParent F q Q_children e_par μ Q_p G_q =
      Matrix.weightedProcrustesObjective (F.incidentSelfMsgs q e_par)
        (bondMatricize e_par G_q) (bondMatricize e_par (nodeTensorOfSlices (F.core q))) Q_p +
      logBarrier μ G_q := by
  have hsub : Subsingleton (T.incidenceSet q) := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [SimpleGraph.card_incidenceSet_eq_degree, hdeg])
  obtain ⟨R, _, hproc⟩ := exists_warmQStep_cholesky_procrustes F q e_par
  obtain ⟨hloss, _⟩ := hproc Q_children μ Q_p G_q
  have hup1 : nodeLiftMat (NodePhys ext phys q) (Function.update Q_children e_par 1) =
      fun _ ↦ 1 := funext fun k ↦ by
    cases k with
    | none => rw [nodeLiftMat_none]; rfl
    | some e =>
      rw [hsub.elim e e_par]
      ext a b
      rw [nodeLiftMat_some, Function.update_self]
      by_cases hab : a = b
      · subst hab; change (1 : Matrix _ _ ℝ) a.down a.down = (1 : Matrix _ _ ℝ) a a
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · have hab' : a.down ≠ b.down := fun h ↦ hab (ULift.ext h)
        change (1 : Matrix _ _ ℝ) a.down b.down = (1 : Matrix _ _ ℝ) a b
        rw [Matrix.one_apply_ne hab', Matrix.one_apply_ne hab]
  have hR1 : Matrix.inactiveModeMap (some e_par) (nodeLiftMat (NodePhys ext phys q) R) =
      fun _ ↦ 1 := funext fun k ↦ by
    cases k with
    | none => rw [Matrix.inactiveModeMap_ne _ _ (by simp), nodeLiftMat_none]; rfl
    | some e => rw [hsub.elim e e_par, Matrix.inactiveModeMap_same]
  simpa only [hup1, hR1, Matrix.multilinearContract_one] using hloss

private lemma weightedProcrustesObjective_colEquiv {ι κ₁ κ₂ : Type*}
    [Fintype ι] {F₁ : Fintype κ₁} [Fintype κ₂]
    (Mf : Matrix ι ι ℝ) (Q : Matrix ι ι ℝ) (e : κ₂ ≃ κ₁)
    (X₁ Z₁ : Matrix ι κ₁ ℝ) (X₂ Z₂ : Matrix ι κ₂ ℝ)
    (hX : ∀ i j, X₁ i (e j) = X₂ i j) (hZ : ∀ i j, Z₁ i (e j) = Z₂ i j) :
    @Matrix.weightedProcrustesObjective ι κ₁ _ F₁ Mf X₁ Z₁ Q =
      Matrix.weightedProcrustesObjective Mf X₂ Z₂ Q := by
  simp only [Matrix.weightedProcrustesObjective_def, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
  rw [← @Equiv.sum_comp _ _ _ _ F₁ _ e]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  have hdiff : ∀ r, (∑ l, Q r l * X₁ l (e j)) - Z₁ r (e j) = (∑ l, Q r l * X₂ l j) - Z₂ r j :=
    fun r ↦ by simp only [hX, hZ]
  simp only [hdiff]

/-- **Binary-Tree Leaf `Q`-Step Direct `ρ × n` Matricization**: at any leaf `q ∈ binaryLeaves L`
(`1 ≤ L`) of `CompleteBinaryHT`, there are no child edges and `warmLocalLossWithParent` reduces
directly to `Matrix.weightedProcrustesObjective M_f X_leaf Z_leaf Q_p + logBarrier μ G_q` where
`X_leaf` and `Z_leaf` are the `ρ × n` parent-bond matricizations of `G_q` and `F.leafCore q hL hq`.
-/
theorem warmQStep_binaryLeaf_procrustes_eq {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (F : CompleteBinaryHT L n rank ℝ) (hL : 1 ≤ L) {q : BinaryTreeNode L} (hq : q ∈ binaryLeaves L)
    (Q_children : WarmIncGauge (completeBinaryTree L) rank q) (μ : ℝ)
    (Q_p : Matrix (Fin (rank (parentEdge q (by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega))))
      (Fin (rank (parentEdge q (by
        have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega)))) ℝ)
    (G_q : WarmNodeTensor (completeBinaryTree L) (binaryLeaves L) (fun _ ↦ n) rank q) :
    let h0 : 0 < q.1.1 := by
      have hm := mem_binaryLeaves_iff.mp hq; rw [Fin.ext_iff, Fin.val_last] at hm; omega
    let e_par := CompleteBinaryHT.parentIncEdge q h0
    let X_leaf : Matrix (Fin (rank (parentEdge q h0))) (Fin n) ℝ :=
      Matrix.of fun γ s ↦ nodeSlice G_q ((nodePhysEquivOfMem (n := fun _ ↦ n) hq).symm s)
        (fun e ↦ Fin.cast (congrArg rank (Subtype.ext (by
          have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
            (otherVertex q e).1).mpr (otherVertex q e).2
          rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
          rw [parentEdge_val, Sym2.eq_swap, ← hw, ← incidentEdge_val,
            incidentEdge_otherVertex])).symm) γ)
    let Z_leaf : Matrix (Fin (rank (parentEdge q h0))) (Fin n) ℝ :=
      Matrix.of fun γ s ↦ F.leafCore q hL hq s γ
    warmLocalLossWithParent F q Q_children e_par μ Q_p G_q =
      Matrix.weightedProcrustesObjective (F.incidentSelfMsgs q e_par) X_leaf Z_leaf Q_p +
      logBarrier μ G_q := by
  classical
  intro h0 e_par X_leaf Z_leaf
  rw [warmQStep_leaf_procrustes_eq F (degree_leaf hL hq) Q_children e_par μ Q_p G_q]; congr 1
  have hef_eq : ∀ e : (completeBinaryTree L).incidenceSet q, e = e_par := fun e ↦ by
    have hw := (SimpleGraph.mem_neighborFinset (completeBinaryTree L) q
      (otherVertex q e).1).mpr (otherVertex q e).2
    rw [neighborFinset_leaf hL hq, Finset.mem_singleton] at hw
    exact Subtype.ext ((incidentEdge_otherVertex q e).symm.trans
      (by rw [incidentEdge_val, hw, Sym2.eq_swap]; exact (parentEdge_val q h0).symm))
  let colEquiv : Fin n ≃
      ((k : {k : Option ((completeBinaryTree L).incidenceSet q) // k ≠ some e_par}) →
        NodeMode (NodePhys (binaryLeaves L) (fun _ ↦ n) q) (fun e ↦ rank ⟨e.1, e.2.1⟩) k.1) :=
    { toFun := fun s k ↦ match hk : k.1 with
        | none => (nodePhysEquivOfMem (n := fun _ ↦ n) hq).symm s
        | some e => (k.2 (hk.trans (congrArg some (hef_eq e)))).elim
      invFun := fun f ↦ nodePhysEquivOfMem (n := fun _ ↦ n) hq (f ⟨none, by simp⟩)
      left_inv := fun s ↦ by simp
      right_inv := fun f ↦ funext fun ⟨k, hk⟩ ↦ by
        cases k with
        | none => exact (nodePhysEquivOfMem (n := fun _ ↦ n) hq).symm_apply_apply _
        | some e => exact (hk (congrArg some (hef_eq e))).elim }
  have hsplit : ∀ (γ : Fin (rank (parentEdge q h0))) (s : Fin n) (T0 : WarmNodeTensor
      (completeBinaryTree L) (binaryLeaves L) (fun _ ↦ n) rank q),
      bondMatricize e_par T0 γ (colEquiv s) =
        nodeSlice T0 ((nodePhysEquivOfMem (n := fun _ ↦ n) hq).symm s)
          (fun e ↦ Fin.cast (congrArg rank (by rw [hef_eq e]; rfl)) γ) := fun γ s T0 ↦ by
    refine congrArg T0 (funext fun k ↦ ?_)
    cases k with
    | none => simp [Equiv.piSplitAt, colEquiv]; rfl
    | some e => cases hef_eq e; simp [Equiv.piSplitAt]; rfl
  have hX : ∀ (γ : Fin (rank ⟨e_par.1, e_par.2.1⟩)) (s : Fin n),
      bondMatricize e_par G_q γ (colEquiv s) = X_leaf γ s := fun γ s ↦ by
    erw [hsplit]; dsimp only [X_leaf, Matrix.of_apply]; congr 1
  have hZ : ∀ (γ : Fin (rank ⟨e_par.1, e_par.2.1⟩)) (s : Fin n),
      bondMatricize e_par (nodeTensorOfSlices (F.core q)) γ (colEquiv s) =
      Z_leaf γ s := fun γ s ↦ by
    erw [hsplit, nodeSlice_nodeTensorOfSlices]
    simp only [Z_leaf, CompleteBinaryHT.leafCore_def, TreeTensor.extSlice_apply]
    congr 1
  exact weightedProcrustesObjective_colEquiv _ Q_p colEquiv _ _ X_leaf Z_leaf hX hZ

/-- **Exact `M_f = 1` SVD Optimality for the `Q` Step**: when `M_f = 1` and `D : Matrix.FullSVD r r`
is a full SVD of `K = Z * Xᵀ` (`D.IsFullSVD (Z * Xᵀ)`), `Q_svd := D.U * D.Vᵀ` satisfies
`Q_svdᵀ * Q_svd = 1` and globally minimizes `Matrix.weightedProcrustesObjective 1 X Z Q` over all
orthogonal `Q` (`Qᵀ * Q = 1`). -/
theorem warmQStep_svd_minimizer_of_mf_one {r : ℕ} {κ : Type*} [Fintype κ]
    (X Z : Matrix (Fin r) κ ℝ) {D : Matrix.FullSVD r r} (hD : D.IsFullSVD (Z * Xᵀ)) :
    (D.U * D.Vᵀ)ᵀ * (D.U * D.Vᵀ) = 1 ∧
      IsLeast
        ((Matrix.weightedProcrustesObjective 1 X Z) '' {Q : Matrix (Fin r) (Fin r) ℝ | Qᵀ * Q = 1})
        (Matrix.weightedProcrustesObjective 1 X Z (D.U * D.Vᵀ)) := by
  obtain ⟨hU_orth, hV_orth, hs_nonneg, _, hA⟩ := (Matrix.FullSVD.isFullSVD_iff D (Z * Xᵀ)).mp hD
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hU_orth
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hV_orth
  let σ : Fin r → ℝ := fun i ↦ D.s (Fin.cast (min_self r).symm i)
  have hσ_mat : D.sigmaMatrix = Matrix.diagonal σ := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_left rfl, Matrix.diagonal_apply_eq]
      congr 1
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hij, hval]
  have hSVD : Z * Xᵀ = D.U * Matrix.diagonal σ * D.Vᵀ := by
    rw [hA, Matrix.FullSVD.eval_def, hσ_mat]
  obtain ⟨hQ_orth, _, hmin⟩ := Matrix.procrustes_svd_minimizer hU hV (fun _ ↦ hs_nonneg _) hSVD
  refine ⟨hQ_orth, ⟨D.U * D.Vᵀ, hQ_orth, rfl⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  rw [Matrix.weightedProcrustesObjective_one_eq_frobenius_sq,
    Matrix.weightedProcrustesObjective_one_eq_frobenius_sq]; exact hmin Q hQ

/-- Safeguarded `Q`-step update accepting a candidate orthogonal matrix `Q_cand` only if
`warmLocalLossWithParent` strictly decreases. -/
noncomputable def acceptWarmQStep (Q_children : WarmIncGauge T rank q) (e_par : T.incidenceSet q)
    (μ : ℝ) (G_q : WarmNodeTensor T ext phys rank q)
    (Q_cur Q_cand : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ) :
    Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ :=
  if warmLocalLossWithParent F q Q_children e_par μ Q_cand G_q <
      warmLocalLossWithParent F q Q_children e_par μ Q_cur G_q
  then Q_cand else Q_cur
/-- Definitional expansion of `acceptWarmQStep`. -/
theorem acceptWarmQStep_def (Q_children : WarmIncGauge T rank q) (e_par : T.incidenceSet q) (μ : ℝ)
    (G_q : WarmNodeTensor T ext phys rank q)
    (Q_cur Q_cand : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ) :
    acceptWarmQStep F q Q_children e_par μ G_q Q_cur Q_cand =
      if warmLocalLossWithParent F q Q_children e_par μ Q_cand G_q <
          warmLocalLossWithParent F q Q_children e_par μ Q_cur G_q
      then Q_cand else Q_cur := by rfl
/-- `acceptWarmQStep` preserves orthogonality `Qᵀ * Q = 1`. -/
theorem acceptWarmQStep_orthogonal (Q_children : WarmIncGauge T rank q) (e_par : T.incidenceSet q)
    (μ : ℝ) (G_q : WarmNodeTensor T ext phys rank q)
    {Q_cur Q_cand : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ}
    (hcur : Q_curᵀ * Q_cur = 1) (hcand : Q_candᵀ * Q_cand = 1) :
    (acceptWarmQStep F q Q_children e_par μ G_q Q_cur Q_cand)ᵀ *
      acceptWarmQStep F q Q_children e_par μ G_q Q_cur Q_cand = 1 := by
  rw [acceptWarmQStep_def]; split_ifs <;> assumption
/-- `acceptWarmQStep` monotonically non-increases `warmLocalLossWithParent` relative to both
`Q_cur` and `Q_cand`. -/
theorem warmLocalLossWithParent_acceptWarmQStep_le (Q_children : WarmIncGauge T rank q)
    (e_par : T.incidenceSet q) (μ : ℝ) (G_q : WarmNodeTensor T ext phys rank q)
    (Q_cur Q_cand : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ) :
    warmLocalLossWithParent F q Q_children e_par μ
        (acceptWarmQStep F q Q_children e_par μ G_q Q_cur Q_cand) G_q ≤
      warmLocalLossWithParent F q Q_children e_par μ Q_cur G_q ∧
    warmLocalLossWithParent F q Q_children e_par μ
        (acceptWarmQStep F q Q_children e_par μ G_q Q_cur Q_cand) G_q ≤
      warmLocalLossWithParent F q Q_children e_par μ Q_cand G_q := by
  rw [acceptWarmQStep_def]; split_ifs with hlt
  · exact ⟨hlt.le, le_rfl⟩
  · exact ⟨le_rfl, not_lt.mp hlt⟩

end WarmQStep

/-! ### 5. `G` Step: Rotated-Frame Barrier Subproblem & Safeguarded Alternating Sweep -/

private lemma nodeLiftMat_transpose_mul {P : Type*} [Fintype P] [DecidableEq P] {ι : Type*}
    {d : ι → ℕ} (Q M : (i : ι) → Matrix (Fin (d i)) (Fin (d i)) ℝ) (k : Option ι) :
    (nodeLiftMat P Q k)ᵀ * nodeLiftMat P M k = nodeLiftMat P (fun i ↦ (Q i)ᵀ * M i) k := by
  cases k with
  | none =>
    rw [nodeLiftMat_none, nodeLiftMat_none, nodeLiftMat_none]
    exact (by simp : (1 : Matrix P P ℝ)ᵀ * 1 = 1)
  | some i =>
    ext a b
    rw [Matrix.mul_apply]
    have hmul : (∑ c : NodeMode P d (some i),
        (nodeLiftMat P Q (some i))ᵀ a c * nodeLiftMat P M (some i) c b) =
        ∑ c : Fin (d i), (Q i)ᵀ a.down c * M i c b.down :=
      Fintype.sum_equiv (Equiv.ulift : NodeMode P d (some i) ≃ Fin (d i)) _ _ fun _ ↦ rfl
    rw [hmul, ← Matrix.mul_apply]
    rfl

private lemma rotatedModeMatrix_nodeLiftMat {P : Type*} [Fintype P] [DecidableEq P] {ι : Type*}
    {d : ι → ℕ} (Q M : (i : ι) → Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    Matrix.rotatedModeMatrix (nodeLiftMat P Q) (nodeLiftMat P M) =
      nodeLiftMat P (Matrix.rotatedModeMatrix Q M) :=
  funext fun k ↦ by
    cases k with
    | none =>
      rw [Matrix.rotatedModeMatrix_apply, nodeLiftMat_none, nodeLiftMat_none, nodeLiftMat_none]
      exact (by simp : (1 : Matrix P P ℝ)ᵀ * 1 * 1 = 1)
    | some i =>
      ext a b
      rw [Matrix.rotatedModeMatrix_apply, nodeLiftMat_transpose_mul, Matrix.mul_apply]
      have hmul : (∑ c : NodeMode P d (some i),
          nodeLiftMat P (fun j ↦ (Q j)ᵀ * M j) (some i) a c * nodeLiftMat P Q (some i) c b) =
          ∑ c : Fin (d i), ((Q i)ᵀ * M i) a.down c * Q i c b.down :=
        Fintype.sum_equiv (Equiv.ulift : NodeMode P d (some i) ≃ Fin (d i)) _ _ fun _ ↦ rfl
      rw [hmul, ← Matrix.mul_apply, ← Matrix.rotatedModeMatrix_apply]
      rfl

private lemma nodeLiftMat_mul_transpose_eq_one {P : Type*} [Fintype P] [DecidableEq P]
    {ι : Type*} {d : ι → ℕ} {Q : (i : ι) → Matrix (Fin (d i)) (Fin (d i)) ℝ}
    (hQ : ∀ i, (Q i)ᵀ * Q i = 1) (k : Option ι) :
    nodeLiftMat P Q k * nodeLiftMat P (fun i ↦ (Q i)ᵀ) k = 1 := by
  cases k with
  | none => rw [nodeLiftMat_none, nodeLiftMat_none]; exact Matrix.mul_one 1
  | some i =>
    ext a b
    rw [Matrix.mul_apply]
    have hmul : (∑ c : NodeMode P d (some i),
        nodeLiftMat P Q (some i) a c * nodeLiftMat P (fun j ↦ (Q j)ᵀ) (some i) c b) =
        ∑ c : Fin (d i), Q i a.down c * (Q i)ᵀ c b.down :=
      Fintype.sum_equiv (Equiv.ulift : NodeMode P d (some i) ≃ Fin (d i)) _ _ fun _ ↦ rfl
    rw [hmul, ← Matrix.mul_apply, mul_eq_one_comm.mp (hQ i)]
    by_cases hab : a = b
    · subst hab; change (1 : Matrix _ _ ℝ) a.down a.down = (1 : Matrix _ _ ℝ) a a
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have hab' : a.down ≠ b.down := fun h ↦ hab (ULift.ext h)
      change (1 : Matrix _ _ ℝ) a.down b.down = (1 : Matrix _ _ ℝ) a b
      rw [Matrix.one_apply_ne hab', Matrix.one_apply_ne hab]

section WarmGStep

variable {V : Type*} {T : SimpleGraph V} [Fintype V] [DecidableEq V]
  {ext : Finset V} {phys : ext → ℕ} {rank : T.edgeSet → ℕ}
  (F : TreeTensor T ext phys rank ℝ) (q : V)

/-- Every gauge-conjugated incident message `(Q_inc e)ᵀ * M_e * Q_inc e` is symmetric. -/
theorem rotatedIncidentMsgs_isSymm (Q_inc : WarmIncGauge T rank q) (e : T.incidenceSet q) :
    (Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q) e).IsSymm :=
  Matrix.isSymm_rotatedModeMatrix (F.incidentSelfMsgs_isSymm q e)
/-- Every gauge-conjugated incident message `(Q_inc e)ᵀ * M_e * Q_inc e` is positive semidefinite.
-/
theorem rotatedIncidentMsgs_posSemidef (Q_inc : WarmIncGauge T rank q) (e : T.incidenceSet q) :
    (Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q) e).PosSemidef :=
  Matrix.posSemidef_rotatedModeMatrix (F.incidentSelfMsgs_posSemidef q e)

variable [DecidableRel T.Adj]

/-- Linear right-hand side `(I ⊗ ⨂ (Q_eᵀ * M_e)) F_q` in the rotated-frame `G` subproblem. -/
noncomputable def warmRotatedRhs (Q_inc : WarmIncGauge T rank q) :
    WarmNodeTensor T ext phys rank q :=
  Matrix.multilinearContract
    (nodeLiftMat (NodePhys ext phys q) (fun e ↦ (Q_inc e)ᵀ * F.incidentSelfMsgs q e))
    (nodeTensorOfSlices (F.core q))
/-- Definitional expansion of `warmRotatedRhs`. -/
theorem warmRotatedRhs_def (Q_inc : WarmIncGauge T rank q) :
    warmRotatedRhs F q Q_inc = Matrix.multilinearContract
      (nodeLiftMat (NodePhys ext phys q) (fun e ↦ (Q_inc e)ᵀ * F.incidentSelfMsgs q e))
      (nodeTensorOfSlices (F.core q)) := by rfl

/-- **Exact Rotated-Frame `M`-Norm Equality**: for orthogonal incident gauges `Q_inc`
(`∀ e, (Q_inc e)ᵀ * Q_inc e = 1`), the `M`-seminorm squared of `(I ⊗ ⨂ Q_e) G_q - F_q` equals the
conjugated `(Q_eᵀ M_e Q_e)`-seminorm squared of `G_q - (I ⊗ ⨂ Q_eᵀ) F_q`. -/
theorem warmMNormSq_rotated_frame_eq {Q_inc : WarmIncGauge T rank q}
    (hQ : ∀ e, (Q_inc e)ᵀ * Q_inc e = 1) (G_q : WarmNodeTensor T ext phys rank q) :
    let F_rot := Matrix.multilinearContract
      (nodeLiftMat (NodePhys ext phys q) (fun e ↦ (Q_inc e)ᵀ)) (nodeTensorOfSlices (F.core q))
    warmMNormSq F q
        (Matrix.multilinearContract (nodeLiftMat (NodePhys ext phys q) Q_inc) G_q -
          nodeTensorOfSlices (F.core q)) =
      Matrix.frobeniusInner (G_q - F_rot)
        (Matrix.multilinearContract
          (nodeLiftMat (NodePhys ext phys q)
            (Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q))) (G_q - F_rot)) := by
  intro F_rot
  have hQ_right : Matrix.multilinearContract (nodeLiftMat (NodePhys ext phys q) Q_inc) F_rot =
      nodeTensorOfSlices (F.core q) := by
    dsimp only [F_rot]; rw [Matrix.multilinearContract_multilinearContract,
      funext (nodeLiftMat_mul_transpose_eq_one hQ), Matrix.multilinearContract_one]
  rw [warmMNormSq_def, ← hQ_right, ← Matrix.multilinearContract_sub]
  have hconj := (Matrix.multilinearContract_conjugated_posSemidef
    (nodeLiftMat (NodePhys ext phys q) Q_inc)
    (nodeLiftMat (NodePhys ext phys q) (F.incidentSelfMsgs q))
    (nodeLiftMat_posSemidef _ (F.incidentSelfMsgs_posSemidef q)) (G_q - F_rot)).1
  rwa [rotatedModeMatrix_nodeLiftMat] at hconj

/-- **Rotated-Frame Reduction to `nodeBarrierLoss`**: for fixed incident gauges `Q_inc`,
`warmLocalLoss F q Q_inc μ G_q` coincides with `nodeBarrierLoss` using the conjugated PSD
symmetric messages `Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q)`, linear term
`warmRotatedRhs F q Q_inc`, and constant `warmMNormSq F q F_q`. -/
theorem warmLocalLoss_eq_nodeBarrierLoss (Q_inc : WarmIncGauge T rank q) (μ : ℝ)
    (G_q : WarmNodeTensor T ext phys rank q) :
    warmLocalLoss F q Q_inc μ G_q =
      nodeBarrierLoss (Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q))
        (warmRotatedRhs F q Q_inc) (warmMNormSq F q (nodeTensorOfSlices (F.core q))) μ G_q :=
  by
  let LQ := nodeLiftMat (NodePhys ext phys q) Q_inc
  let LM := nodeLiftMat (NodePhys ext phys q) (F.incidentSelfMsgs q)
  rw [warmLocalLoss_def, nodeBarrierLoss_def, warmMNormSq_sub_eq_nodeQuadratic, nodeQuadratic_def,
    nodeQuadratic_def]
  have hquad := (Matrix.multilinearContract_conjugated_posSemidef LQ LM
    (nodeLiftMat_posSemidef _ (F.incidentSelfMsgs_posSemidef q)) G_q).1
  rw [rotatedModeMatrix_nodeLiftMat] at hquad
  have hcross : Matrix.frobeniusInner
      (Matrix.multilinearContract LM (nodeTensorOfSlices (F.core q)))
      (Matrix.multilinearContract LQ G_q) =
      Matrix.frobeniusInner (warmRotatedRhs F q Q_inc) G_q := by
    rw [Matrix.frobeniusInner_comm, Matrix.frobeniusInner_multilinearContract_left,
      Matrix.multilinearContract_multilinearContract, Matrix.frobeniusInner_comm,
      warmRotatedRhs_def, funext (nodeLiftMat_transpose_mul Q_inc (F.incidentSelfMsgs q))]
  rw [hquad, hcross]

/-- Exact Euclidean gradient of `warmLocalLoss` on the positive orthant `{x | ∀ idx, 0 < x idx}`.
-/
theorem hasGradientAt_warmLocalLoss (Q_inc : WarmIncGauge T rank q) (μ : ℝ)
    {x : WarmNodeEuclid T ext phys rank q} (hx : ∀ idx, 0 < x idx) :
    HasGradientAt (fun y ↦ warmLocalLoss F q Q_inc μ (Matrix.tensorEuclideanEquiv.symm y))
      (Matrix.tensorEuclideanEquiv
        (nodeBarrierGrad (Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q))
          (warmRotatedRhs F q Q_inc) μ (Matrix.tensorEuclideanEquiv.symm x))) x := by
  simp_rw [warmLocalLoss_eq_nodeBarrierLoss]
  exact hasGradientAt_nodeBarrierLoss (rotatedIncidentMsgs_isSymm F q Q_inc)
    (warmRotatedRhs F q Q_inc) (warmMNormSq F q (nodeTensorOfSlices (F.core q))) μ hx

/-- Exact Fréchet derivative of the rotated-frame `warmLocalLoss` gradient equals the
Kronecker-plus-diagonal Hessian `nodeHessMatrix (Matrix.rotatedModeMatrix Q_inc M) μ`. -/
theorem hasFDerivAt_warmLocalGrad (Q_inc : WarmIncGauge T rank q) (μ : ℝ)
    {x : WarmNodeEuclid T ext phys rank q} (hx : ∀ idx, 0 < x idx) :
    HasFDerivAt (fun y ↦ Matrix.tensorEuclideanEquiv
        (nodeBarrierGrad (Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q))
          (warmRotatedRhs F q Q_inc) μ (Matrix.tensorEuclideanEquiv.symm y)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (nodeHessMatrix (Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q)) μ
          (Matrix.tensorEuclideanEquiv.symm x))) x :=
  hasFDerivAt_nodeBarrierGrad (Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q))
    (warmRotatedRhs F q Q_inc) μ hx

/-- Positive definiteness of the rotated-frame Kronecker-plus-diagonal Hessian
`nodeHessMatrix (Matrix.rotatedModeMatrix Q_inc M) μ G_q` for `0 < μ` and `G_q > 0`. -/
theorem warmLocalHessMatrix_posDef (Q_inc : WarmIncGauge T rank q) {μ : ℝ} (hμ : 0 < μ)
    {G_q : WarmNodeTensor T ext phys rank q} (hG : ∀ idx, 0 < G_q idx) :
    (nodeHessMatrix (Matrix.rotatedModeMatrix Q_inc (F.incidentSelfMsgs q)) μ G_q).PosDef :=
  nodeHessMatrix_posDef (rotatedIncidentMsgs_posSemidef F q Q_inc) hμ hG

/-- Strict convexity of `warmLocalLoss` in `G_q` on `{x | ∀ idx, 0 < x idx}` whenever `0 < μ`. -/
theorem strictConvexOn_warmLocalLoss (Q_inc : WarmIncGauge T rank q) {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ {x : WarmNodeEuclid T ext phys rank q | ∀ idx, 0 < x idx}
      (fun x ↦ warmLocalLoss F q Q_inc μ (Matrix.tensorEuclideanEquiv.symm x)) := by
  simp_rw [warmLocalLoss_eq_nodeBarrierLoss]
  exact strictConvexOn_nodeBarrierLoss (rotatedIncidentMsgs_posSemidef F q Q_inc)
    (warmRotatedRhs F q Q_inc) (warmMNormSq F q (nodeTensorOfSlices (F.core q))) hμ

/-- Quantitative `(μ / C ^ 2)`-strong convexity of `warmLocalLoss` in `G_q` on the positive box
`{x | ∀ idx, 0 < x idx ∧ x idx ≤ C}` for `0 < μ` and `0 < C`. -/
theorem strongConvexOn_warmLocalLoss_box (Q_inc : WarmIncGauge T rank q) {μ C : ℝ} (hμ : 0 < μ)
    (hC : 0 < C) :
    StrongConvexOn {x : WarmNodeEuclid T ext phys rank q | ∀ idx, 0 < x idx ∧ x idx ≤ C}
      (μ / C ^ 2) (fun x ↦ warmLocalLoss F q Q_inc μ (Matrix.tensorEuclideanEquiv.symm x)) := by
  simp_rw [warmLocalLoss_eq_nodeBarrierLoss]
  exact strongConvexOn_nodeBarrierLoss_box (rotatedIncidentMsgs_posSemidef F q Q_inc)
    (warmRotatedRhs F q Q_inc) (warmMNormSq F q (nodeTensorOfSlices (F.core q))) hμ hC

/-- Safeguarded `G`-step update accepting a positive candidate `G_cand` only if `warmLocalLoss`
strictly decreases. -/
noncomputable def acceptWarmGStep (Q_inc : WarmIncGauge T rank q) (μ : ℝ)
    (G_cur G_cand : WarmNodeTensor T ext phys rank q) : WarmNodeTensor T ext phys rank q :=
  if warmLocalLoss F q Q_inc μ G_cand < warmLocalLoss F q Q_inc μ G_cur
  then G_cand else G_cur
/-- Definitional expansion of `acceptWarmGStep`. -/
theorem acceptWarmGStep_def (Q_inc : WarmIncGauge T rank q) (μ : ℝ)
    (G_cur G_cand : WarmNodeTensor T ext phys rank q) :
    acceptWarmGStep F q Q_inc μ G_cur G_cand =
      if warmLocalLoss F q Q_inc μ G_cand < warmLocalLoss F q Q_inc μ G_cur
      then G_cand else G_cur := by rfl
/-- `acceptWarmGStep` preserves strict entrywise positivity when both `G_cur` and `G_cand` are
strictly positive. -/
theorem acceptWarmGStep_pos (Q_inc : WarmIncGauge T rank q) (μ : ℝ)
    {G_cur G_cand : WarmNodeTensor T ext phys rank q}
    (hcur : ∀ idx, 0 < G_cur idx) (hcand : ∀ idx, 0 < G_cand idx) (idx) :
    0 < acceptWarmGStep F q Q_inc μ G_cur G_cand idx := by
  rw [acceptWarmGStep_def]; split_ifs
  · exact hcand idx
  · exact hcur idx
/-- `acceptWarmGStep` monotonically non-increases `warmLocalLoss`. -/
theorem warmLocalLoss_acceptWarmGStep_le (Q_inc : WarmIncGauge T rank q) (μ : ℝ)
    (G_cur G_cand : WarmNodeTensor T ext phys rank q) :
    warmLocalLoss F q Q_inc μ (acceptWarmGStep F q Q_inc μ G_cur G_cand) ≤
      warmLocalLoss F q Q_inc μ G_cur := by
  rw [acceptWarmGStep_def]; split_ifs with hlt
  · exact hlt.le
  · exact le_rfl

/-- One safeguarded alternating `(Q, G)` round of warm initialization at non-root node `q`: update
`Q_p` via `acceptWarmQStep` and then update `G_q` via `acceptWarmGStep` under the updated gauge. -/
noncomputable def warmAlternatingStep (Q_children : WarmIncGauge T rank q)
    (e_par : T.incidenceSet q) (μ : ℝ)
    (Q_cur Q_cand : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ)
    (G_cur : WarmNodeTensor T ext phys rank q)
    (G_cand_fn : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ →
      WarmNodeTensor T ext phys rank q) :
    Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ ×
      WarmNodeTensor T ext phys rank q :=
  let Q_next := acceptWarmQStep F q Q_children e_par μ G_cur Q_cur Q_cand
  (Q_next, acceptWarmGStep F q (Function.update Q_children e_par Q_next) μ
    G_cur (G_cand_fn Q_next))
/-- Definitional expansion of `warmAlternatingStep`. -/
theorem warmAlternatingStep_def (Q_children : WarmIncGauge T rank q) (e_par : T.incidenceSet q)
    (μ : ℝ)
    (Q_cur Q_cand : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ)
    (G_cur : WarmNodeTensor T ext phys rank q)
    (G_cand_fn : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ →
      WarmNodeTensor T ext phys rank q) :
    warmAlternatingStep F q Q_children e_par μ Q_cur Q_cand G_cur G_cand_fn =
      let Q_next := acceptWarmQStep F q Q_children e_par μ G_cur Q_cur Q_cand
      (Q_next, acceptWarmGStep F q (Function.update Q_children e_par Q_next) μ
        G_cur (G_cand_fn Q_next)) := by rfl

/-- **Safeguarded Alternating Round Invariance and Monotonicity**: every `warmAlternatingStep`
preserves parent-gauge orthogonality, preserves strict core positivity, and monotonically
non-increases `warmLocalLossWithParent`. -/
theorem warmAlternatingStep_invariant (Q_children : WarmIncGauge T rank q)
    (e_par : T.incidenceSet q) (μ : ℝ)
    {Q_cur Q_cand : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ}
    {G_cur : WarmNodeTensor T ext phys rank q}
    {G_cand_fn : Matrix (Fin (rank ⟨e_par.1, e_par.2.1⟩)) (Fin (rank ⟨e_par.1, e_par.2.1⟩)) ℝ →
      WarmNodeTensor T ext phys rank q}
    (hQ_cur : Q_curᵀ * Q_cur = 1) (hQ_cand : Q_candᵀ * Q_cand = 1)
    (hG_cur : ∀ idx, 0 < G_cur idx) (hG_cand : ∀ Q, ∀ idx, 0 < G_cand_fn Q idx) :
    let step := warmAlternatingStep F q Q_children e_par μ Q_cur Q_cand G_cur G_cand_fn
    step.1ᵀ * step.1 = 1 ∧ (∀ idx, 0 < step.2 idx) ∧
      warmLocalLossWithParent F q Q_children e_par μ step.1 step.2 ≤
        warmLocalLossWithParent F q Q_children e_par μ Q_cur G_cur := by
  intro step
  rw [show step = _ from warmAlternatingStep_def F q Q_children e_par μ Q_cur Q_cand G_cur
    G_cand_fn]
  refine ⟨acceptWarmQStep_orthogonal F q Q_children e_par μ G_cur hQ_cur hQ_cand,
    fun idx ↦ acceptWarmGStep_pos F q _ μ hG_cur (hG_cand _) idx, ?_⟩
  calc warmLocalLossWithParent F q Q_children e_par μ _ _
      ≤ warmLocalLossWithParent F q Q_children e_par μ
          (acceptWarmQStep F q Q_children e_par μ G_cur Q_cur Q_cand) G_cur :=
        warmLocalLoss_acceptWarmGStep_le F q _ μ G_cur _
    _ ≤ warmLocalLossWithParent F q Q_children e_par μ Q_cur G_cur :=
        (warmLocalLossWithParent_acceptWarmQStep_le F q Q_children e_par μ G_cur Q_cur Q_cand).1

end WarmGStep

/-! ### 6. Concrete Separation Witness: Gauge Warm-Start vs. Hard Thresholding -/

section SeparationWitness

/-- Naive entrywise hard thresholding `max (F.core q p β) 0` of a `CompleteBinaryHT` network. -/
def hardThresholdHT {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (F : CompleteBinaryHT L n rank ℝ) : CompleteBinaryHT L n rank ℝ :=
  TreeTensor.ofCore fun q p β ↦ max (F.core q p β) 0
/-- Definitional expansion of `hardThresholdHT`. -/
theorem hardThresholdHT_def {L n : ℕ} {rank : (completeBinaryTree L).edgeSet → ℕ}
    (F : CompleteBinaryHT L n rank ℝ) (q : BinaryTreeNode L)
    (p : NodePhys (binaryLeaves L) (fun _ ↦ n) q)
    (β : (e : (completeBinaryTree L).incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :
    (hardThresholdHT F).core q p β = max (F.core q p β) 0 := by
  rw [hardThresholdHT, TreeTensor.core_ofCore]
/-- Core entry evaluation of `hardThresholdHT`. -/
@[simp, grind =] theorem hardThresholdHT_core {L n : ℕ}
    {rank : (completeBinaryTree L).edgeSet → ℕ} (F : CompleteBinaryHT L n rank ℝ)
    (q : BinaryTreeNode L) (p : NodePhys (binaryLeaves L) (fun _ ↦ n) q)
    (β : (e : (completeBinaryTree L).incidenceSet q) → Fin (rank ⟨e.1, e.2.1⟩)) :
    (hardThresholdHT F).core q p β = max (F.core q p β) 0 := by
  rw [hardThresholdHT, TreeTensor.core_ofCore]

/-- Concrete strictly positive rank-2 depth-1 binary HT tensor with cores `[[2, 1], [1, 2]]`. -/
noncomputable def warmPosWitness : CompleteBinaryHT 1 2 (fun _ ↦ 2) ℝ := posBinaryHTWitness 1
/-- Definitional expansion of `warmPosWitness`. -/
theorem warmPosWitness_def : warmPosWitness = posBinaryHTWitness 1 := by rfl
/-- Orthogonal edge gauge on `completeBinaryTree 1` equal to `-1` on the left-child edge of the
root and `1` on the right-child edge. -/
def warmSignGauge (e : (completeBinaryTree 1).edgeSet) : Matrix (Fin 2) (Fin 2) ℝ :=
  if e = leftChildEdge (binaryRoot 1) (by decide) then -1 else 1
/-- Definitional expansion of `warmSignGauge`. -/
theorem warmSignGauge_def (e : (completeBinaryTree 1).edgeSet) :
    warmSignGauge e = if e = leftChildEdge (binaryRoot 1) (by decide) then -1 else 1 := by rfl
/-- Signed reference binary HT tensor obtained from `warmPosWitness` via `warmSignGauge`. -/
noncomputable def warmSignedRef : CompleteBinaryHT 1 2 (fun _ ↦ 2) ℝ :=
  warmPosWitness.orthogonalGauge warmSignGauge
/-- Definitional expansion of `warmSignedRef`. -/
theorem warmSignedRef_def : warmSignedRef = warmPosWitness.orthogonalGauge warmSignGauge := by rfl
/-- `warmSignGauge` is orthogonal (`(warmSignGauge e)ᵀ * warmSignGauge e = 1`) on every edge. -/
theorem warmSignGauge_orthogonal (e : (completeBinaryTree 1).edgeSet) :
    (warmSignGauge e)ᵀ * warmSignGauge e = 1 := by rw [warmSignGauge_def]; split_ifs <;> simp

private lemma warmPosWitness_leafCore_pos {q : BinaryTreeNode 1} (hq : q ∈ binaryLeaves 1)
    (s γ : Fin 2) : 0 < warmPosWitness.leafCore q (by decide) hq s γ := by
  rw [warmPosWitness_def, CompleteBinaryHT.leafCore_def, TreeTensor.extSlice_apply]
  exact posBinaryHTWitness_core_pos 1 q _ _
private lemma warmPosWitness_rootCore_pos (α β : Fin 2) :
    0 < warmPosWitness.rootCore (by decide) α β := by
  rw [warmPosWitness_def, CompleteBinaryHT.rootCore_def, TreeTensor.intSlice_apply]
  exact posBinaryHTWitness_core_pos 1 (binaryRoot 1) _ _

/-- **Signed Reference Positivity with Strictly Negative Cores**: `warmSignedRef` represents the
exact same strictly positive tensor as `warmPosWitness` (`∀ i, 0 < warmSignedRef.evalTensor i`),
yet every entry of its left-leaf core and every entry of its root core is strictly negative. -/
theorem warmSignedRef_evalTensor_pos_and_neg_cores :
    let a := binaryLeftChild (binaryRoot 1) (by decide)
    have ha : a ∈ binaryLeaves 1 := by rw [mem_binaryLeaves_iff]; decide
    warmSignedRef.evalTensor = warmPosWitness.evalTensor ∧
      (∀ i : Fin (2 ^ 1) → Fin 2, 0 < warmSignedRef.evalTensor i) ∧
      (∀ s γ : Fin 2, warmSignedRef.leafCore a (by decide) ha s γ < 0) ∧
      (∀ α β : Fin 2, warmSignedRef.rootCore (by decide) α β < 0) := by
  intro a ha
  have heval : warmSignedRef.evalTensor = warmPosWitness.evalTensor := by
    rw [warmSignedRef_def]
    exact CompleteBinaryHT.evalTensor_orthogonalGauge_eq warmPosWitness warmSignGauge_orthogonal
  have hpos : ∀ i : Fin (2 ^ 1) → Fin 2, 0 < warmSignedRef.evalTensor i := fun i ↦ by
    rw [heval, warmPosWitness_def]; exact evalTensor_posBinaryHTWitness_pos 1 i
  have hpa : parentEdge a (by decide) = leftChildEdge (binaryRoot 1) (by decide) :=
    Subtype.ext (by
      rw [parentEdge_val, leftChildEdge_val,
        show binaryParent a (by decide) = binaryRoot 1 from binaryParent_binaryLeftChild _ _,
        Sym2.eq_swap])
  have hleaf : ∀ s γ : Fin 2, warmSignedRef.leafCore a (by decide) ha s γ < 0 := fun s γ ↦ by
    rw [warmSignedRef_def, CompleteBinaryHT.leafCore_orthogonalGauge, hpa,
      show warmSignGauge (leftChildEdge (binaryRoot 1) (by decide)) = -1 by
        simp [warmSignGauge_def]]
    have hsum : (∑ γ' : Fin 2, (-1 : Matrix (Fin 2) (Fin 2) ℝ) γ γ' *
        warmPosWitness.leafCore a (by decide) ha s γ') =
        -warmPosWitness.leafCore a (by decide) ha s γ := by
      rw [Finset.sum_eq_single γ (fun γ' _ hne ↦ by simp [Matrix.one_apply_ne (Ne.symm hne)])
        (fun hm ↦ (hm (Finset.mem_univ γ)).elim)]; simp
    rw [hsum]; exact neg_lt_zero.mpr (warmPosWitness_leafCore_pos ha s γ)
  have hlr_ne : rightChildEdge (binaryRoot 1) (by decide) ≠
      leftChildEdge (binaryRoot 1) (by decide) := fun h ↦ by
    have h1 : (s(binaryRoot 1, binaryRightChild (binaryRoot 1) (by decide)) :
        Sym2 (BinaryTreeNode 1)) =
        s(binaryRoot 1, binaryLeftChild (binaryRoot 1) (by decide)) := by
      simpa [leftChildEdge_val, rightChildEdge_val] using congrArg Subtype.val h
    exact (binaryLeftChild_ne_binaryRightChild (binaryRoot 1) (by decide)).symm
      (Sym2.congr_right.mp h1)
  have hroot : ∀ α β : Fin 2, warmSignedRef.rootCore (by decide) α β < 0 := fun α β ↦ by
    rw [warmSignedRef_def, CompleteBinaryHT.rootCore_orthogonalGauge,
      show warmSignGauge (leftChildEdge (binaryRoot 1) (by decide)) = -1 by
        simp [warmSignGauge_def],
      show warmSignGauge (rightChildEdge (binaryRoot 1) (by decide)) = 1 by
        simp [warmSignGauge_def, hlr_ne]]
    have hsum : (∑ α' : Fin 2, ∑ β' : Fin 2,
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) α α' * (1 : Matrix (Fin 2) (Fin 2) ℝ) β β' *
          warmPosWitness.rootCore (by decide) α' β') =
        -warmPosWitness.rootCore (by decide) α β := by
      rw [Finset.sum_eq_single α
        (fun α' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.one_apply_ne (Ne.symm hne)])
        (fun hm ↦ (hm (Finset.mem_univ α)).elim),
        Finset.sum_eq_single β (fun β' _ hne ↦ by simp [Matrix.one_apply_ne (Ne.symm hne)])
        (fun hm ↦ (hm (Finset.mem_univ β)).elim)]; simp
    rw [hsum]; exact neg_lt_zero.mpr (warmPosWitness_rootCore_pos α β)
  exact ⟨heval, hpos, hleaf, hroot⟩

/-- **Failure of Naive Hard Thresholding**: applying `hardThresholdHT` to `warmSignedRef` collapses
the represented tensor identically to `0`, incurring strictly positive squared Frobenius error. -/
theorem hardThresholdHT_warmSignedRef_zero_and_err_pos :
    (hardThresholdHT warmSignedRef).evalTensor = 0 ∧
      0 < Matrix.frobeniusNorm
        ((hardThresholdHT warmSignedRef).evalTensor - warmSignedRef.evalTensor) ^ 2 := by
  obtain ⟨_, hpos, _, hroot_neg⟩ := warmSignedRef_evalTensor_pos_and_neg_cores
  have hnot : binaryRoot 1 ∉ binaryLeaves 1 := by rw [notMem_binaryLeaves_iff]; decide
  have hroot_core_zero : ∀ p β, (hardThresholdHT warmSignedRef).core (binaryRoot 1) p β = 0 := by
    intro p β; rw [hardThresholdHT_core]
    let ab := (CompleteBinaryHT.rootBondEquiv (rank := fun _ ↦ 2) (L := 1) (by decide)).symm β
    have hp : p = (nodePhysEquivOfNotMem hnot).symm PUnit.unit :=
      (nodePhys_subsingleton_of_notMem hnot).elim _ _
    have hβ : β = CompleteBinaryHT.rootBond (rank := fun _ ↦ 2) (by decide) ab.1 ab.2 :=
      ((CompleteBinaryHT.rootBondEquiv (rank := fun _ ↦ 2) (L := 1) (by decide)).apply_symm_apply
        β).symm
    rw [hp, hβ]; exact max_eq_right (hroot_neg ab.1 ab.2).le
  have heval_zero : (hardThresholdHT warmSignedRef).evalTensor = 0 := by
    funext i
    rw [CompleteBinaryHT.evalTensor_apply, TreeTensor.eval_eq_sum_prod_nodeFactor, Pi.zero_apply]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.prod_eq_zero (Finset.mem_univ (binaryRoot 1)) ?_
    rw [TreeTensor.nodeFactor_apply, hroot_core_zero]
  refine ⟨heval_zero, ?_⟩
  have hdiff_ne : (hardThresholdHT warmSignedRef).evalTensor - warmSignedRef.evalTensor ≠ 0 := by
    intro h0; have hi := congr_fun h0 (fun _ ↦ 0)
    rw [heval_zero, Pi.sub_apply, Pi.zero_apply, zero_sub, neg_eq_zero] at hi
    exact (hpos (fun _ ↦ 0)).ne' hi
  exact sq_pos_of_ne_zero (mt (Matrix.frobeniusNorm_eq_zero _).mp hdiff_ne)

/-- **Exact Gauge Warm-Start Recovery**: gauging the strictly positive `warmPosWitness` with the
orthogonal sign-flip `warmSignGauge` achieves zero leave-one-out `M`-seminorm residual at every
node `q` and exact zero global squared Frobenius error against `warmSignedRef`. -/
theorem warmPosWitness_exact_gauge_recovery :
    (∀ q p β, 0 < warmPosWitness.core q p β) ∧
      (∀ q : BinaryTreeNode 1,
        warmMNormSq warmSignedRef q
          (nodeTensorOfSlices ((warmPosWitness.orthogonalGauge warmSignGauge).core q) -
            nodeTensorOfSlices (warmSignedRef.core q)) = 0) ∧
      Matrix.frobeniusNorm (warmPosWitness.evalTensor - warmSignedRef.evalTensor) ^ 2 = 0 := by
  refine ⟨fun q p β ↦ posBinaryHTWitness_core_pos 1 q p β, fun q ↦ ?_, ?_⟩
  · rw [← warmSignedRef_def, sub_self, warmMNormSq_zero]
  · rw [leave_one_out_binaryHT warmPosWitness warmSignedRef (binaryRoot 1) warmSignGauge_orthogonal
      (fun v _ ↦ by rw [warmSignedRef_def]), ← warmSignedRef_def, sub_self, warmMNormSq_zero]

end SeparationWitness

end Papers.arxiv_2606_23949
