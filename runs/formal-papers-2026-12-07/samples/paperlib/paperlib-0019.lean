public section

namespace Computability

section BinaryAndListCodecs

theorem length_natToBitsLSB_le (k : ℕ) : (natToBitsLSB k).length ≤ k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [natToBitsLSB_succ, List.length_cons]; have := ih ((m + 1) / 2) (by omega); omega

end BinaryAndListCodecs
end Computability
end
