public section

open MeasureTheory Filter SchwartzMap

open scoped Topology ContDiff InnerProductSpace BigOperators LineDeriv

namespace MaxwellLorentz

section ChargeDensitySection

namespace ChargeDensity

theorem fourier_even (d : ChargeDensity) (k : Vec2) : d.fourier (-k) = d.fourier k :=
  d.fourier_radial (norm_neg k)

end ChargeDensity
end ChargeDensitySection
end MaxwellLorentz
end
