@[expose] public section

open scoped Pointwise Topology Uniformity

open LinearMap (BilinForm)

namespace Papers.arxiv_2508_17052

namespace BilinForm

open LinearMap.BilinForm

section Lorentzian

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem isLorentzian_iff_exists_causalFuture_inter_neg_eq_singleton {B : BilinForm ℝ V}
    (hSymm : B.IsSymm) :
    (IsLorentzian B) ↔ ∃ t : V, 0 < B t t ∧ (causalFuture B) t ∩ -(causalFuture B) t = {0} := by
  rw [(isLorentzian_iff_exists_proper_causalFuture (B := B)) hSymm]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h v hv hnv ↦ ?_⟩
  · ext v
    simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_singleton_iff]
    refine ⟨fun ⟨hv, hnv⟩ ↦ h v hv hnv, ?_⟩
    rintro rfl
    exact ⟨(zero_mem_causalFuture (B := B)) t, by simp⟩
  · exact Set.mem_singleton_iff.mp (h ▸ ⟨hv, hnv⟩)

end Lorentzian
end BilinForm
end Papers.arxiv_2508_17052
end
