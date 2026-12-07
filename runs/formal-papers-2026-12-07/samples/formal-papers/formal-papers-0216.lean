namespace Papers.arxiv_2212_06932

open scoped ComplexConjugate Matrix

public section

theorem twistedKernelN3_swap_yz (μ x y z t : Fin 3 → ℂ) :
    twistedKernelN3 μ x z y t = twistedKernelN3 μ x y z t := by
  simp only [twistedKernelN3_def, gaiottoMatrix_swap_yz]

end
end Papers.arxiv_2212_06932
