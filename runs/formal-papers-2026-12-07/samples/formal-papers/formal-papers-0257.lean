public section

open Filter Metric Set Topology

open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

section NormalisedReductionCorrespondence

theorem sum_normalisedReductionGSer_reidx {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hY : IsOpen Y) {F_ser : ℕ → ℂ × (Fin N → ℂ) → Fin N → ℂ}
    (hF0 : DifferentiableOn ℂ (F_ser 0) (X ×ˢ Y))
    {lam : Fin N → ℂ → ℂ} (hNF : IsNormalForm X Y F_ser lam)
    {x : ℂ} (hx : x ∈ X) (y : Fin N → ℂ) (i : Fin N) (n : ℕ) (h : ℂ) :
    h * y i + ∑ k ∈ Finset.range n, h ^ (k + 2) *
        (normalisedReductionGSer F_ser lam k (x, y) i +
          if k = 0 then (lam i x)⁻¹ *
            deriv (fun u ↦ normalFormOrderOneCoeff F_ser lam u i) x else 0) =
      ∑ r ∈ Finset.range (n + 2), ∑ m ∈ Finset.range (n + 2 - r),
        (h ^ (r + m) / (m.factorial : ℂ)) *
          iteratedDeriv m (fun t : ℂ ↦ normalisedHSer F_ser lam r
            (x, t • (normalFormOrderOneCoeff F_ser lam x + y)) i) 0 := by
  let a := normalFormOrderOneCoeff F_ser lam
  let H_ser := normalisedHSer F_ser lam
  have hli : lam i x ≠ 0 := (hNF.2.1 i).2 x hx
  have hH0_0 : H_ser 0 (x, 0) i = 0 := by
    simp [H_ser, normalisedHSer_apply, hNF.2.2.1 x hx]
  have hH0_1 : iteratedDeriv 1 (fun t : ℂ ↦ H_ser 0 (x, t • (a x + y)) i) 0 = a x i + y i := by
    have hF0_diff : DifferentiableAt ℂ (fun z : Fin N → ℂ ↦ F_ser 0 (x, z)) 0 :=
      (hF0.comp ((differentiableOn_const x).prodMk differentiableOn_id)
        fun _ hy ↦ ⟨hx, hy⟩).differentiableAt (hY.mem_nhds hNF.1)
    have hlin : HasDerivAt (fun t : ℂ ↦ t • (a x + y)) (a x + y) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (a x + y)
    have hF0_i : HasFDerivAt (fun z : Fin N → ℂ ↦ F_ser 0 (x, z) i)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).comp
          (fderiv ℂ (fun z ↦ F_ser 0 (x, z)) 0)) ((0 : ℂ) • (a x + y)) := by
      rw [zero_smul]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) i).hasFDerivAt.comp
        0 hF0_diff.hasFDerivAt
    rw [iteratedDeriv_one,
      show (fun t : ℂ ↦ H_ser 0 (x, t • (a x + y)) i) =
          fun y_1 ↦ (lam i x)⁻¹ * ((fun z ↦ F_ser 0 (x, z) i) ∘ fun t ↦ t • (a x + y)) y_1
        from rfl, ((hF0_i.comp_hasDerivAt 0 hlin).const_mul (lam i x)⁻¹).deriv]
    change (lam i x)⁻¹ * fderiv ℂ (fun z ↦ F_ser 0 (x, z)) 0 (a x + y) i = a x i + y i
    rw [hNF.2.2.2 x hx (a x + y) i, inv_mul_cancel_left₀ hli]; rfl
  have hH1_0 : H_ser 1 (x, 0) i = -a x i := by
    simp [H_ser, normalisedHSer_apply, a, normalFormOrderOneCoeff_apply]
  let T : ℕ → ℕ → ℂ := fun r m ↦
    if 2 ≤ r + m then (h ^ (r + m) / (m.factorial : ℂ)) *
      iteratedDeriv m (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0 else 0
  have hsum_G : (∑ k ∈ Finset.range n, h ^ (k + 2) *
      (normalisedReductionGSer F_ser lam k (x, y) i +
        if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0)) =
      ∑ d ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (d + 1), T r (d - r) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz0 : (∑ r ∈ Finset.range (0 + 1), T r (0 - r)) = 0 := by simp [T]
    have hz1 : (∑ r ∈ Finset.range (0 + 1 + 1), T r (1 - r)) = 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp [T]
    rw [hz1, hz0, add_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [normalisedReductionGSer_apply]
    rw [show (∑ r ∈ Finset.range (k + 3), ((k + 2 - r).factorial : ℂ)⁻¹ *
          iteratedDeriv (k + 2 - r) (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0) -
          (if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0) +
          (if k = 0 then (lam i x)⁻¹ * deriv (fun u ↦ a u i) x else 0) =
        ∑ r ∈ Finset.range (k + 3), ((k + 2 - r).factorial : ℂ)⁻¹ *
          iteratedDeriv (k + 2 - r) (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0 by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r ≤ k + 1 + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    dsimp only [T]
    rw [ite_eq_left_iff.mpr fun hle ↦ absurd (by omega : 2 ≤ r + (k + 1 + 1 - r)) hle,
      show r + (k + 1 + 1 - r) = k + 2 by omega, div_eq_mul_inv]; ring
  have hmiss : (∑ r ∈ Finset.range (n + 2), ∑ m ∈ Finset.range (n + 2 - r),
      (if 2 ≤ r + m then (0 : ℂ) else (h ^ (r + m) / (m.factorial : ℂ)) *
        iteratedDeriv m (fun t : ℂ ↦ H_ser r (x, t • (a x + y)) i) 0)) = h * y i := by
    rw [Finset.sum_range_succ']
    have h0_sum : (∑ m ∈ Finset.range (n + 2 - 0),
        if 2 ≤ 0 + m then (0 : ℂ) else (h ^ (0 + m) / (m.factorial : ℂ)) *
          iteratedDeriv m (fun t : ℂ ↦ H_ser 0 (x, t • (a x + y)) i) 0) =
        h * (a x i + y i) := by
      rw [Nat.sub_zero, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_eq_zero (fun m _ ↦ ite_eq_left_iff.mpr fun hm ↦ absurd (by omega) hm)]
      simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, div_one, iteratedDeriv_zero, zero_smul, hH0_0, hH0_1, mul_zero,
        zero_add, add_zero, ↓reduceIte, show ¬(2 ≤ 1) by omega, ite_self]
    have h1_sum : (∑ r ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 2 - (r + 1)),
        if 2 ≤ r + 1 + m then (0 : ℂ) else (h ^ (r + 1 + m) / (m.factorial : ℂ)) *
          iteratedDeriv m (fun t : ℂ ↦ H_ser (r + 1) (x, t • (a x + y)) i) 0) =
        -(h * a x i) := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ ↦ Finset.sum_eq_zero fun m _ ↦
          ite_eq_left_iff.mpr fun hm ↦ absurd (by omega) hm),
        show n + 2 - (0 + 1) = n + 1 by omega, Finset.sum_range_succ',
        Finset.sum_eq_zero (fun m _ ↦ ite_eq_left_iff.mpr fun hm ↦ absurd (by omega) hm)]
      simp only [Nat.add_zero, pow_one, Nat.factorial_zero, Nat.cast_one, div_one,
        iteratedDeriv_zero, zero_smul, hH1_0, zero_add, ↓reduceIte, show ¬(2 ≤ 1) by omega]
      ring
    rw [h0_sum, h1_sum]; ring
  rw [hsum_G, ← reidx_triangular_sum (n + 2) T, ← hmiss, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp [T]; split_ifs <;> ring

end NormalisedReductionCorrespondence
end Papers.arxiv_2201_04526
end
