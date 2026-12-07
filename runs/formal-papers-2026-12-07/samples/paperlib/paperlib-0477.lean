@[expose] public section

namespace Computability

theorem computableInPolyTime_unary_to_binary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let idB : List Bool → List Bool := id
  have hsuccBits : ComputableInPolyTime idB idB
      (fun bs : List Bool ↦ encodeBinaryNat (ofBinaryBits bs + 1)) :=
    toIdOut (computableInPolyTime_ofBinaryBits.comp computableInPolyTime_succ_nat_binary)
  have hinv : ∀ (n k : ℕ),
      iterUnary ((fun bs ↦ encodeBinaryNat (ofBinaryBits bs + 1)) ∘ Prod.snd)
        (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih => rw [iterUnary_succ, ih, Function.comp_apply, ofBinaryBits_encodeBinaryNat]
  have hiter := (pid (ea := unaryUnit)).iterate_unary (pconst []) (psnd.comp hsuccBits)
    (Polynomial.X + Polynomial.C 1) fun n j hj ↦ by
      rw [hinv n j]
      have hlog : Nat.log 2 j ≤ n := by
        rcases eq_or_ne j 0 with rfl | _
        · simp
        · exact (Nat.log_mono_right hj).trans (Nat.log_le_self 2 n)
      have hlen := length_encodeBinaryNat_le j
      simp only [length_unaryUnit, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  exact ofIdOut (hiter.of_eq fun n ↦ hinv n n)

end Computability
end
