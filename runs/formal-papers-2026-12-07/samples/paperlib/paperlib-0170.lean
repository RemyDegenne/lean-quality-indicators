public section

open Filter Function MeasureTheory Set Topology

open scoped RealInnerProductSpace

namespace PaperLib.Dynamics.Flow

open _root_.Dynamics

section CubicFront

theorem isNFrontBetween_zero_cubicFront3D :
    IsNFrontBetween cubicThreeDimField Set.univ !₂[-1, 0, 0] !₂[1, 0, 0]
      (orthoSection !₂[0, 0, 0] !₂[1, 0, 0])
      (orthoSection !₂[2, 0, 0] !₂[1, 0, 0])
      0 cubicFrontOrbit3D ![0] := by
  refine ⟨isHeteroclinicConnectionOn_cubicFront3D, ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · intro i j hij
    fin_cases i; fin_cases j; exact False.elim (lt_irrefl _ hij)
  · rw [mem_orthoSection_iff, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, dotProduct, star_trivial, cubicFrontOrbit3D_apply,
      PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h
      have htanh : Real.tanh (ξ / Real.sqrt 2) = 0 := by
        simpa [cubicFrontProfile_def] using h
      have hdiv0 : ξ / Real.sqrt 2 = 0 :=
        Real.tanh_strictMono.injective (by simpa using htanh)
      have hξ0 : ξ = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right (Real.sqrt_pos.mpr two_pos).ne'
      exact ⟨0, Even.zero, hξ0⟩
    · rintro ⟨j, _, rfl⟩
      fin_cases j
      simp
  · rw [mem_orthoSection_iff, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_three, dotProduct, star_trivial, cubicFrontOrbit3D_apply,
      PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h
      have hlt : cubicFrontProfile ξ < 1 := (abs_lt.mp (abs_cubicFrontProfile_lt_one ξ)).2
      linarith
    · rintro ⟨j, hj, _⟩
      fin_cases j
      exact False.elim (Nat.not_odd_zero hj)

end CubicFront
end PaperLib.Dynamics.Flow
end
