@[expose] public section

open Filter MeasureTheory Metric Real Set Topology

open scoped ENNReal NNReal Uniformity

namespace Complex

namespace TubeHardy

section PointwiseBounds

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

theorem norm_shift_le_octantCone (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ))
    {δ : Fin n → ℝ} (hδ : δ ∈ octantCone σ)
    {z : Fin n → ℂ} (hz : z ∈ imagTubeDomain (octantCone σ)) :
    ‖f (z + fun i ↦ (δ i : ℂ) * Complex.I)‖ ≤
      (2 / Real.pi) ^ ((n : ℝ) / p) * ‖f‖ * (∏ i : Fin n, |δ i|) ^ (-(1 / p)) := by
  let g : TubeHardy p (firstOctant n) := octantEquiv σ f
  let δ' : Fin n → ℝ := fun i ↦ octantSign (σ i) * δ i
  have hδ' : δ' ∈ firstOctant n := mem_firstOctant_iff.mpr hδ
  let w : Fin n → ℂ := octantReflect σ z
  have hw : w ∈ imagTubeDomain (firstOctant n) :=
    (octantReflect_mem_imagTubeDomain_firstOctant_iff σ z).mpr hz
  have hw_shift_mem : w + (fun i ↦ (δ' i : ℂ) * Complex.I) ∈ imagTubeDomain (firstOctant n) := by
    rw [mem_imagTubeDomain_iff, mem_firstOctant_iff]
    intro i
    have him : ((w + fun j ↦ (δ' j : ℂ) * Complex.I) i).im = (w i).im + δ' i := by simp
    rw [him]
    exact add_pos (mem_firstOctant_iff.mp hw i) (hδ i)
  have heq_val : g (w + fun i ↦ (δ' i : ℂ) * Complex.I) =
      f (z + fun i ↦ (δ i : ℂ) * Complex.I) := by
    dsimp only [g]
    rw [octantEquiv_apply_of_mem σ f hw_shift_mem]
    congr 1; ext i
    simp only [octantReflect_apply, Pi.add_apply, w, δ', Complex.ofReal_mul]
    calc
      (octantSign (σ i) : ℂ) * ((octantSign (σ i) : ℂ) * z i +
          (octantSign (σ i) : ℂ) * (δ i : ℂ) * Complex.I)
          = ((octantSign (σ i) ^ 2 : ℝ) : ℂ) * (z i + (δ i : ℂ) * Complex.I) := by
            push_cast; ring
      _ = z i + (δ i : ℂ) * Complex.I := by rw [octantSign_sq, Complex.ofReal_one, one_mul]
  have hprod_eq : (∏ i : Fin n, δ' i) = ∏ i : Fin n, |δ i| :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hpos : 0 < octantSign (σ i) * δ i := hδ i
      have habs : |octantSign (σ i) * δ i| = |δ i| := by
        rw [abs_mul, abs_octantSign, one_mul]
      rw [← habs, abs_of_pos hpos]
  have hbound := norm_shift_le_firstOctant g hδ' hw
  rwa [heq_val, norm_octantEquiv, hprod_eq] at hbound

end PointwiseBounds
end TubeHardy
end Complex
end
