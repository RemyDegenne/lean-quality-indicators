public section

noncomputable section

open MeasureTheory Filter Topology Set Module

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix

namespace PaperLib.DiscreteConvolution

section Flattening

variable {κ ι : Type*} [Fintype κ]

@[simp]
theorem seqProdEquivLpProd_symm_single [DecidableEq κ] [DecidableEq ι]
    (p : κ × ι) (a : ℂ) :
    seqProdEquivLpProd.symm (lp.single 2 p a) =
      WithLp.toLp 2 (Pi.single p.1 (lp.single 2 p.2 a)) := by
  ext j k
  simp only [seqProdEquivLpProd_symm_apply, lp.single_apply, Pi.single_apply]
  rcases eq_or_ne j p.1 with rfl | hj
  · simp [Prod.ext_iff, lp.single_apply, Pi.single_apply]
  · have hne : (j, k) ≠ p := fun h ↦ hj (congrArg Prod.fst h)
    simp [hj, hne]

end Flattening
end PaperLib.DiscreteConvolution
end
end
