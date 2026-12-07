public section

namespace Papers.arxiv_2212_08491

section LocalActionAndRemGroup

@[simp] lemma coe_localRotAtZero {G : Type*} [Zero G] {ρ : Equiv.Perm (⊤ : SimpleGraph G).Dart}
    (hρ : (⊤ : SimpleGraph G).IsGraphRotation ρ) (x : {y : G // y ≠ 0}) :
    (localRotAtZero hρ x).1 = (ρ ⟨(0, x.1), x.2.symm⟩).snd := rfl

end LocalActionAndRemGroup
end Papers.arxiv_2212_08491
end
