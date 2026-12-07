@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace InformationTheory

section BadRegions

variable {Y : Type*} [MeasurableSpace Y]

lemma IsProbabilisticBadRegion.le_exp_mul {ε : ℝ} {P Q : Measure Y} {B : Set Y}
    (h : IsProbabilisticBadRegion ε P Q B) {S : Set Y} (hS : MeasurableSet S) :
    P.real (S \ B) ≤ Real.exp ε * Q.real (S \ B) := (h.2 S hS).2

end BadRegions
end InformationTheory
end
