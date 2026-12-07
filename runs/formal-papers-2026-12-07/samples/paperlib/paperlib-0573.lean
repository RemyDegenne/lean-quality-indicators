public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PaperLib Set
  TauCeti.Manifold

open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace PaperLib.Paracomplex

section PeirceMirror

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

@[simp] theorem coe_peirceMirrorIsometry {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    ⇑(peirceMirrorIsometry I M) = (Prod.swap : M × M → M × M) := by
  exact coe_peirceMirrorDiffeomorph

end PeirceMirror
end PaperLib.Paracomplex
end
end
