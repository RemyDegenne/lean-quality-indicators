@[expose] public section

namespace Convex

open Set

section FourRegionEnvelope

theorem noResetZone_eq_Icc_of_nonempty {c c₀ S K J₀ : ℝ} {G R : ℝ → ℝ}
    (hS : S ∈ Icc 0 c) (hS_min : IsLeast (G '' Icc 0 c) (G S))
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hG_cont : ContinuousOn G (Icc 0 c))
    (hG_conv : ConvexOn ℝ (Icc 0 c) G) (hR_cont : ContinuousOn R (Icc 0 c))
    (hR_conc : ConcaveOn ℝ (Icc 0 c) R) (hR_mono : MonotoneOn R (Icc 0 c))
    (hne : (noResetZone c₀ G c K J₀ R).Nonempty) :
    noResetZone c₀ G c K J₀ R =
      Icc (sInf (noResetZone c₀ G c K J₀ R)) (sSup (noResetZone c₀ G c K J₀ R)) := by
  have hcl := isClosed_noResetZone c₀ J₀ hS hS_min hK hG_cont hG_conv hR_cont
  have hord := ordConnected_noResetZone J₀ hS hS_min hc₀ hK hG_cont hG_conv hR_conc hR_mono
  have hbddB : BddBelow (noResetZone c₀ G c K J₀ R) := ⟨0, fun x hx ↦ hx.1.1⟩
  have hbddA : BddAbove (noResetZone c₀ G c K J₀ R) := ⟨c, fun x hx ↦ hx.1.2⟩
  have hinf_mem : sInf (noResetZone c₀ G c K J₀ R) ∈ noResetZone c₀ G c K J₀ R :=
    hcl.csInf_mem hne hbddB
  have hsup_mem : sSup (noResetZone c₀ G c K J₀ R) ∈ noResetZone c₀ G c K J₀ R :=
    hcl.csSup_mem hne hbddA
  ext x
  constructor
  · intro hx
    exact ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩
  · intro hx
    exact hord.out hinf_mem hsup_mem hx

end FourRegionEnvelope
end Convex
end
