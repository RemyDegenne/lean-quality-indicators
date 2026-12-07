@[expose] public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter

open scoped ENNReal Topology

section UniformMeasuresAndPreserving

variable {Sq : Type*} [Fintype Sq]

lemma measurePreserving_toCircle [MeasurableSpace Sq] :
    MeasurePreserving (toCircle (Sq := Sq)) (origamiEdgeMeasure Sq)
      (origamiEdgeCircleMeasure Sq) :=
  ⟨measurable_toCircle, by
    rw [← (measurePreserving_fromCircle (Sq := Sq)).map_eq,
      Measure.map_map measurable_toCircle measurable_fromCircle,
      show (toCircle (Sq := Sq)) ∘ fromCircle = id from funext toCircle_fromCircle, Measure.map_id]⟩

end UniformMeasuresAndPreserving
end Papers.arxiv_2404_00078
end
