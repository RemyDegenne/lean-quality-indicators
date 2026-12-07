public section

namespace Papers.arxiv_2207_01114

open Complex MeasureTheory Filter Asymptotics Polynomial

open scoped Topology intervalIntegral

section IteratedKernelAndAppendixB

theorem iteratedKernel_swap (a b : ℝ) (lams : List ℝ) (t₀ t : ℝ) :
    iteratedKernel (a :: b :: lams) t₀ t = iteratedKernel (b :: a :: lams) t₀ t := by
  set phi : ℝ → ℝ := iteratedKernel lams t₀
  set g₁ : ℝ → ℝ := iteratedKernel (b :: lams) t₀
  set g : ℝ → ℝ := iteratedKernel (a :: b :: lams) t₀
  set y : ℝ → ℝ := iteratedKernel (a :: lams) t₀
  set h : ℝ → ℝ := iteratedKernel (b :: a :: lams) t₀
  set w : ℝ → ℝ := fun x ↦ g₁ x + (b - a) * g x
  have hw_eq : ∀ x, w x = y x := fun x ↦
    sub_eq_zero.mp (eq_zero_of_hasDerivAt_add_mul_eq_zero (a := a) (t₀ := t₀)
      (w := fun z ↦ w z - y z) (by simp [w, g₁, g, y]) (fun z ↦ by
        have hwz : HasDerivAt w ((phi z - b * g₁ z) + (b - a) * (g₁ z - a * g z)) z :=
          (hasDerivAt_iteratedKernel b lams t₀ z).add
            ((hasDerivAt_iteratedKernel a (b :: lams) t₀ z).const_mul (b - a))
        convert hwz.sub (hasDerivAt_iteratedKernel a lams t₀ z) using 1
        simp only [w]; ring) x)
  refine sub_eq_zero.mp (eq_zero_of_hasDerivAt_add_mul_eq_zero (a := b) (t₀ := t₀)
    (w := fun z ↦ g z - h z) (by simp [g, h]) (fun z ↦ ?_) t)
  convert (hasDerivAt_iteratedKernel a (b :: lams) t₀ z).sub
    (hasDerivAt_iteratedKernel b (a :: lams) t₀ z) using 1
  have hwz : g₁ z + (b - a) * g z = y z := hw_eq z
  linarith

end IteratedKernelAndAppendixB
end Papers.arxiv_2207_01114
end
