@[expose] public section

namespace Papers.arxiv_2210_13131

open scoped Matrix

section ClampedSat

theorem posSemidef_clampedSatBlockMat_of_eq {h αII αIII : ℝ}
    (hh : 0 < h) (hαII : 0 < αII) (hαIII : 0 < αIII) :
    (clampedSatBlockMat h αII αIII (1 / αII) (1 / αIII)).PosSemidef :=
  (posSemidef_clampedSatBlockMat_iff hh hαII hαIII).mpr ⟨le_rfl, le_rfl⟩

end ClampedSat
end Papers.arxiv_2210_13131
end
