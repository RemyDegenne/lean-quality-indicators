public section

namespace Finset

theorem dirSepMin_three : dirSepMin 3 = 3 := by
  apply le_antisymm (dirSepMin_le_of_le_choose_middle (by decide))
  by_contra hlt
  have hle : dirSepMin 3 ≤ 2 := by omega
  have hch := (dirSepMin_le_iff_le_choose_middle.mp hle)
  norm_num at hch

end Finset
end
