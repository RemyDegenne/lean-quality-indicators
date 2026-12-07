namespace Papers.arxiv_2605_29152

@[expose] public section

noncomputable section

open Matrix TauCeti.Neuromanifold

open scoped Matrix.Norms.Frobenius InnerProductSpace

theorem scalarSampleLoss_def (y p : ℝ) : scalarSampleLoss y p = (p - y) ^ 2 := rfl

end
end
end Papers.arxiv_2605_29152
