public section

namespace PaperLib

namespace HeegaardRegionSystem

section CongrAPI

open TauCeti.HeegaardRegionSystem

variable {n m : ℕ} {Point Point' Region Region' Basepoint Basepoint' : Type*}
  (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
  (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point')
  (eRegion : Region ≃ Region') (eBase : Basepoint ≃ Basepoint')

@[simp]
theorem weaklyAdmissible_congr_iff :
    (congr H eCurveA eCurveB ePoint eRegion eBase).WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  simp only [weaklyAdmissible_iff]
  refine ⟨fun h P hP hP0 ↦ ?_, fun h P hP hP0 ↦ ?_⟩
  · have hP' : P ∘ eRegion.symm ∈
        (congr H eCurveA eCurveB ePoint eRegion eBase).periodicDomains := by
      rw [mem_periodicDomains_congr_iff]; convert hP; ext r; simp
    have h0 := h (P ∘ eRegion.symm) hP' (fun r ↦ hP0 (eRegion.symm r))
    exact funext fun r ↦ by simpa using congrFun h0 (eRegion r)
  · have h0 := h (P ∘ eRegion)
      ((mem_periodicDomains_congr_iff H eCurveA eCurveB ePoint eRegion eBase).mp hP)
      (fun r ↦ hP0 (eRegion r))
    exact funext fun r ↦ by simpa using congrFun h0 (eRegion.symm r)

end CongrAPI
end HeegaardRegionSystem
end PaperLib
end
