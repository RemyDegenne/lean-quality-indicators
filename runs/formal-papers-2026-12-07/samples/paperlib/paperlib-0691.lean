public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace Topology

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

open TauCeti.SmoothAlmostComplexStructure

open scoped ContDiff Manifold Matrix TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

section AlgebraicCanonical

attribute [local instance] LocalSmoothChart.instFintypeι LocalSmoothChart.instFintypeσ
  LocalSmoothChart.instDecEqι LocalSmoothChart.instDecEqσ
  Scheme.Analytification.globalSectionsAlgebra

lemma alternatingMap_map_linearCombination {R N P : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {d : ℕ}
    (f : N [⋀^Fin d]→ₗ[R] P) (b : Fin d → N) (M : Matrix (Fin d) (Fin d) R) :
    f (fun s ↦ ∑ r : Fin d, M s r • b r) = M.det • f b := by
  let g : (Fin d → R) [⋀^Fin d]→ₗ[R] P := f.compLinearMap (Fintype.linearCombination R b)
  have hbase : g (Pi.basisFun R (Fin d)) = f b := by
    change f (fun s ↦ Fintype.linearCombination R b (Pi.basisFun R (Fin d) s)) = f b
    congr 1; funext s; simp [Fintype.linearCombination_apply, Pi.basisFun_apply]
  change g (fun s ↦ M s) = _; rw [← hbase]
  have hdet : g = (Pi.basisFun R (Fin d)).det.smulRight (g (Pi.basisFun R (Fin d))) := by
    refine (Pi.basisFun R (Fin d)).ext_alternating fun i hi ↦ ?_
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change g (Pi.basisFun R (Fin d) ∘ σ) =
      (Pi.basisFun R (Fin d)).det (Pi.basisFun R (Fin d) ∘ σ) • g (Pi.basisFun R (Fin d))
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Module.Basis.det_self,
      Units.smul_def, Units.smul_def, zsmul_eq_mul, mul_one, ← Int.cast_smul_eq_zsmul R]
  have hval := congrArg (fun h : (Fin d → R) [⋀^Fin d]→ₗ[R] P ↦ h (fun s ↦ M s)) hdet
  change g (fun s ↦ M s) = (Pi.basisFun R (Fin d)).det (fun s ↦ M s) • g (Pi.basisFun R (Fin d))
    at hval
  rwa [show (Pi.basisFun R (Fin d)).det (fun s ↦ M s) = M.det by rw [Pi.basisFun_det_apply]; rfl]
    at hval

end AlgebraicCanonical
end AlgebraicGeometry.Kollar
end
end
