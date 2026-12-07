public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology

open scoped NNReal

namespace NumberField

section CokernelBridge

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

namespace AdelicAnalysis

theorem ideleClassToSClassGroup_surjective :
    Function.Surjective (ideleClassToSClassGroup K S) := by
  intro c
  obtain ⟨xf, rfl⟩ := toSClassGroup_surjective K S c
  refine ⟨(IdeleGroup.ofFiniteIdele (𝓞 K) K xf : IdeleClassGroup (𝓞 K) K), ?_⟩
  rw [ideleClassToSClassGroup_mk, IdeleGroup.toFiniteIdele_ofFiniteIdele]

end AdelicAnalysis
end CokernelBridge
end NumberField
end
end
