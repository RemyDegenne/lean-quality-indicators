public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_07175

section RDSBFunction

theorem rdsReducedVal_apply (mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus : ℝ) :
    rdsReducedVal mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus =
      rdsReducedRStar mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus -
        rdsReducedRStar mEff mMinus mPlus aMinus aPlus wMinus wPlus
          (Real.log (aMinus * wMinus)) (Real.log (aPlus * wPlus)) := by rfl

end RDSBFunction
end Papers.arxiv_2303_07175
end
end
