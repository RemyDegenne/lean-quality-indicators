public section

universe u

namespace PaperLib.Group

section PillarAndCorollaries

@[megatheorem_corollary]
theorem thompsonNGroupClassificationStatement :
    Group.ThompsonNGroupClassificationStatement.{u} :=
  Group.thompsonNGroupClassificationStatement_iff.mpr fun G _ _ _ _ ↦
    isThompsonNGroupFamily_of_isNGroup (G := G)

end PillarAndCorollaries
end PaperLib.Group
end
