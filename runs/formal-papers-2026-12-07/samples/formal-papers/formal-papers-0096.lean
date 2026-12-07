@[expose] public section

namespace Papers.arxiv_2605_07259

open MeasureTheory ProbabilityTheory

open scoped ENNReal

universe u v

@[simp, grind =]
theorem streamCodeEval_vnCode (env : StreamEnv) (c : StreamCode) :
    streamCodeEval env .vnCode c = WithDiv.map .coin (vonNeumannRun env.headStream) :=
  streamCodeEval_of_step fun _ ↦ rfl

end Papers.arxiv_2605_07259
end
