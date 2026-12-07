public section

open scoped Matrix

namespace Matrix

lemma diamondCompletionBenchmark_def :
    diamondCompletionBenchmark =
      Matrix.of ![![1, 1, 1, -1], ![1, 1, 1, 1], ![1, 1, 1, 1], ![-1, 1, 1, 1]] := rfl

end Matrix
end
