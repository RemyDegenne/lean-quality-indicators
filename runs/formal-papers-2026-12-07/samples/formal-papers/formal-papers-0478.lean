@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology UpperHalfPlane

open scoped ContDiff Distributions Topology UpperHalfPlane ZeroAtInfty

namespace Papers.arxiv_2409_19805

section CauchyProblem

theorem nortonSullivanPlanar_solves_cauchyProblem_zero (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (nortonSullivanPlanar a 0 f) ∧
    (∀ p : ℝ × ℝ, hessianTrace (cauchyMatrix a 0) (nortonSullivanPlanar a 0 f) p = 0) ∧
    (∀ p : ℝ × ℝ, ∑ i : Fin 2, ∑ j : Fin 2,
      (cauchyMatrix a 0 i j : ℂ) *
        fderiv ℝ (fderiv ℝ (nortonSullivanPlanar a 0 f)) p (coordBasis i) (coordBasis j) = 0) ∧
    (∀ x : ℝ, nortonSullivanPlanar a 0 f (x, 0) = (f x : ℂ)) ∧
    (∀ x : ℝ, deriv (fun y ↦ nortonSullivanPlanar a 0 f (x, y)) 0 =
      Complex.I * ((deriv f x : ℝ) : ℂ)) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hdf2 : ContDiff ℝ 2 (deriv f) := (show ContDiff ℝ (2 + 1) f from hf).deriv'
  let g : ℝ → ℂ := fun t ↦ (f t : ℂ)
  let h : ℝ → ℂ := fun t ↦ ((deriv f t : ℝ) : ℂ)
  have hg : ContDiff ℝ 2 g := Complex.ofRealCLM.contDiff.comp hf2
  have hh : ContDiff ℝ 2 h := Complex.ofRealCLM.contDiff.comp hdf2
  have hc1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ g (q.1 + a * q.2)) :=
    hg.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  have hc2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * h (q.1 + a * q.2)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      (hh.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd)))
  let w : ℂ := -(a : ℂ) + Complex.I
  have hF_eq : nortonSullivanPlanar a 0 f =
      fun q : ℝ × ℝ ↦ g (q.1 + a * q.2) + w * ((q.2 : ℂ) * h (q.1 + a * q.2)) := by
    ext q; rw [nortonSullivanPlanar_zero]; simp only [g, h, w]; push_cast; ring
  have hF_c2 : ContDiff ℝ 2 (nortonSullivanPlanar a 0 f) := hF_eq ▸ hc1.add (contDiff_const.mul hc2)
  have hchar : cauchyMatrix a 0 0 0 + (cauchyMatrix a 0 0 1 + cauchyMatrix a 0 1 0) * a +
      cauchyMatrix a 0 1 1 * a ^ 2 = 0 := by simp [cauchyMatrix]; ring
  have hpde : ∀ p : ℝ × ℝ,
      hessianTrace (cauchyMatrix a 0) (nortonSullivanPlanar a 0 f) p = 0 := fun p ↦ by
    rw [hF_eq, hessianTrace_add hc1 (contDiff_const.mul hc2),
      hessianTrace_comp_linear a hchar hg, hessianTrace_const_mul w hc2,
      hessianTrace_snd_mul_comp_linear a hh, mul_zero, add_zero]
  refine ⟨hF_c2, hpde,
    fun p ↦ (hessianTrace_eq_sum_fderiv (cauchyMatrix a 0) hF_c2 p).symm.trans (hpde p),
    fun x ↦ by simp, fun x ↦ ?_⟩
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf_diff : DifferentiableAt ℝ f x := (hf2.differentiable (by norm_num)) x
  have hdg : deriv g x = ((deriv f x : ℝ) : ℂ) := by
    change deriv (Complex.ofRealCLM ∘ f) x = _
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf_diff.hasDerivAt).deriv
  have h1 := hasDerivAt_comp_const_add_mul hg_diff x a 0
  have h2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * h (x + a * y)) (h x) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hcont : Tendsto (fun t : ℝ ↦ h (x + a * t)) (𝓝 0) (𝓝 (h x)) := by
      have hlin : Continuous (fun t : ℝ ↦ x + a * t) := by fun_prop
      have hca : ContinuousAt (fun t : ℝ ↦ h (x + a * t)) 0 :=
        hh.continuous.continuousAt.comp hlin.continuousAt
      simpa only [mul_zero, add_zero] using hca.tendsto
    refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [slope, vsub_eq_sub, sub_zero, Complex.ofReal_zero, zero_mul, Complex.real_smul]
    rw [← mul_assoc]
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    push_cast; rw [inv_mul_cancel₀ htc, one_mul]
  have hsum : HasDerivAt (fun y : ℝ ↦ g (x + a * y) + w * ((y : ℂ) * h (x + a * y)))
      (a • deriv g (x + a * 0) + w * h x) 0 := h1.add (h2.const_mul w)
  have hF_slice : (fun y : ℝ ↦ nortonSullivanPlanar a 0 f (x, y)) =
      fun y : ℝ ↦ g (x + a * y) + w * ((y : ℂ) * h (x + a * y)) :=
    funext fun y ↦ congrFun hF_eq (x, y)
  rw [hF_slice, hsum.deriv]
  simp only [mul_zero, add_zero, hdg, Complex.real_smul]; dsimp [h, w]; ring

end CauchyProblem
end Papers.arxiv_2409_19805
end
