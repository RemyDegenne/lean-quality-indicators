public section

noncomputable section

open Filter Set Topology

open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace MeasureTheory

@[simp, grind =]
theorem polarDiskHilbertBasis_apply
    (b : ℤ → HilbertBasis ℕ ℂ (Lp ℂ 2 radialDiskMeasure)) (p : ℤ × ℕ) :
    polarDiskHilbertBasis b p = polarDiskMode (fun j k ↦ b j k) p.1 p.2 :=
  polarDiskHilbertBasis_def b p

end MeasureTheory
end
end
