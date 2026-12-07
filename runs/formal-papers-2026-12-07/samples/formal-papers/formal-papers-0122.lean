@[expose] public section

namespace Papers.arxiv_2212_13531

section OneLayer1D

theorem oneLayerRealize_eq {d : ℕ} (sigma : ℝ → ℝ) (th : OneLayerParam d → ℝ) (x : ℝ) :
    oneLayerRealize sigma th x =
      ∑ k : Fin d, oneLayerW1 th k * oneLayerFeature sigma th k x + oneLayerB1 th := by
  change (NeuralNetwork.ANN.singleHiddenLayer1D
    (oneLayerW0 th) (oneLayerB0 th) (oneLayerW1 th) (oneLayerB1 th)).realize
    sigma (fun _ ↦ x) 0 = _
  rw [NeuralNetwork.ANN.realize_singleHiddenLayer1D]; rfl

end OneLayer1D
end Papers.arxiv_2212_13531
end
