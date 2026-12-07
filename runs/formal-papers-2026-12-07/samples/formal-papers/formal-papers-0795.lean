public section

open Filter Topology

open scoped InnerProductSpace

namespace Papers.arxiv_2409_16796

section MuGapBounds

theorem muGap_flStep_le {n : ℕ}
    (rTildeCurr pPrev sCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (δpMul δpAdd δμ ημ δσ ησ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hδp : ∀ i, |δpMul i| ≤ ε ∧ |δpAdd i| ≤ ε)
    (hδμ : ∀ i, |δμ i| ≤ ε ∧ |ημ i| ≤ ε)
    (hδσ : ∀ i, |δσ i| ≤ ε ∧ |ησ i| ≤ ε) :
    let pCurr := flAxpy rTildeCurr βCurr pPrev δpMul δpAdd
    let μCurr := flInner pCurr sCurr δμ ημ
    let σCurr := flInner rTildeCurr sCurr δσ ησ
    muGap μCurr σCurr ≤
      muGapBound n ε βCurr ⟪pPrev, sCurr⟫_ℝ ‖rTildeCurr‖ ‖sCurr‖ ‖pPrev‖ ‖pCurr‖ +
        (|βCurr| * ‖pPrev‖ +
          FloatingPoint.binomQuadCoeff n ε * (‖pCurr‖ + ‖rTildeCurr‖)) * ‖sCurr‖ * ε ^ 2 := by
  intro pCurr μCurr σCurr
  set δp := pCurr - (rTildeCurr + βCurr • pPrev)
  set δμVal := μCurr - ⟪pCurr, sCurr⟫_ℝ; set δσVal := σCurr - ⟪rTildeCurr, sCurr⟫_ℝ
  have hsum := muGap_le_sum_deltas pCurr rTildeCurr pPrev sCurr δp μCurr σCurr βCurr δμVal δσVal
    (by simp only [δp]; abel) (by simp only [δμVal]; ring) (by simp only [δσVal]; ring)
  have hδp' := mul_le_mul_of_nonneg_right
    (norm_flAxpy_sub_le rTildeCurr βCurr pPrev δpMul δpAdd hε
      (fun i ↦ (hδp i).1) (fun i ↦ (hδp i).2)) (norm_nonneg sCurr)
  have hinμ := abs_flInner_sub_le pCurr sCurr δμ ημ hε (fun i ↦ (hδμ i).1) (fun i ↦ (hδμ i).2)
  have hinσ := abs_flInner_sub_le rTildeCurr sCurr δσ ησ hε
    (fun i ↦ (hδσ i).1) (fun i ↦ (hδσ i).2)
  rw [FloatingPoint.binomQuadRem_eq_binomQuadCoeff_mul_sq] at hinμ hinσ
  rw [muGapBound_def]; change muGap μCurr σCurr ≤ _
  linarith only [hsum, hδp', hinμ, hinσ]

end MuGapBounds
end Papers.arxiv_2409_16796
end
