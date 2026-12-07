@[expose] public section

open Filter Function Set Topology

section DiscontinuousBergeBenchmark

theorem not_upperSemicontinuous_morganScalzoStep_sub :
    ¬ UpperSemicontinuous (fun p : ℝ × ℝ ↦ morganScalzoStep (p.2 - p.1)) := by
  intro h
  have hslice : UpperSemicontinuous morganScalzoStep := by
    simpa only [comp_def, sub_zero] using h.comp (Continuous.prodMk_right (0 : ℝ))
  exact not_upperSemicontinuous_morganScalzoStep hslice

end DiscontinuousBergeBenchmark
end
