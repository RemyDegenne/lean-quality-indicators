public section

namespace Papers.arxiv_2112_09622

section BasicRegulatorModel

namespace BasicRegulatorPoint

@[simp, grind =] lemma ofMode_state (m : RegulatorMode) (s : OperationPoint) :
    (ofMode m s).state = s := by rfl

end BasicRegulatorPoint
end BasicRegulatorModel
end Papers.arxiv_2112_09622
end
