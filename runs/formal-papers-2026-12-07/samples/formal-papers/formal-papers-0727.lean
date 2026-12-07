public section

namespace Papers.arxiv_1811_00483

open Finset Cslib Cslib.Complexity Turing Turing.MultiTapeTM

theorem functional_stronglyConnected_hamCycle {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n)
    (hreach : ∀ i j : Fin n, ∃ k ≥ 1, f^[k] i = j) :
    let cyc : List (Fin n) := (List.range n).map fun k => f^[k] ⟨0, by omega⟩
    cyc.Nodup ∧ (∀ v : Fin n, v ∈ cyc) ∧ f^[n] ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  let z : Fin n := ⟨0, by omega⟩
  have hex0 : ∃ m, 1 ≤ m ∧ f^[m] z = z := hreach z z
  let m := Nat.find hex0
  have hm1 : 1 ≤ m := (Nat.find_spec hex0).1
  have hmf : f^[m] z = z := (Nat.find_spec hex0).2
  have hper : ∀ k, f^[k] z = f^[k % m] z := by
    intro k
    have hdiv : ∀ q r, f^[q * m + r] z = f^[r] z := fun q r => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show (q + 1) * m + r = (q * m + r) + m by ring, Function.iterate_add_apply, hmf, ih]
    conv_lhs => rw [← Nat.div_add_mod k m, Nat.mul_comm]
    exact hdiv (k / m) (k % m)
  have hinj : ∀ a b, a < m → b < m → f^[a] z = f^[b] z → a = b := by
    intro a b ha hb hEq
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hEq.symm (Ne.symm hne) (by omega)
    have hsmall : b - a < m := by omega
    -- `z` is reachable from `f^[a] z`, which is periodic with period `b - a`.
    have hper2 : ∀ q, f^[a + q * (b - a)] z = f^[a] z := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        have hstep : a + (q + 1) * (b - a) = (b - a) + (a + q * (b - a)) := by ring
        rw [hstep, Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
          show b - a + a = b by omega]
        exact hEq.symm
    obtain ⟨d, hd1, hdz⟩ := hreach (f^[a] z) z
    have hda : f^[a + d] z = z := by rwa [Nat.add_comm, Function.iterate_add_apply]
    have hmod : f^[a + d % (b - a)] z = z := by
      have h1 : ∀ q r, f^[a + (q * (b - a) + r)] z = f^[a + r] z := fun q r => by
        rw [show a + (q * (b - a) + r) = r + (a + q * (b - a)) by ring,
          Function.iterate_add_apply, hper2 q, ← Function.iterate_add_apply, Nat.add_comm]
      have := h1 (d / (b - a)) (d % (b - a))
      rw [Nat.mul_comm, Nat.div_add_mod] at this
      exact this.symm.trans hda
    have hlt2 : a + d % (b - a) < b := by have := Nat.mod_lt d (show 0 < b - a by omega); omega
    by_cases h0 : a + d % (b - a) = 0
    · have ha0 : a = 0 := by omega
      subst ha0
      exact Nat.find_min hex0 hb ⟨by omega, hEq.symm⟩
    · exact Nat.find_min hex0 (lt_trans hlt2 hb) ⟨by omega, hmod⟩
  have hsurj : ∀ v : Fin n, ∃ r < m, f^[r] z = v := fun v => by
    obtain ⟨k, _, hk⟩ := hreach z v
    exact ⟨k % m, Nat.mod_lt k (by omega), (hper k).symm.trans hk⟩
  let e : Fin m ≃ Fin n :=
    Equiv.ofBijective (fun i => f^[i.val] z)
      ⟨fun i j h => Fin.ext (hinj i.val j.val i.isLt j.isLt h),
       fun v => let ⟨r, hr, hrv⟩ := hsurj v; ⟨⟨r, hr⟩, hrv⟩⟩
  have hmn : m = n := by simpa using Fintype.card_congr e
  have hmf' : f^[n] ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    (congrArg (fun k => f^[k] z) hmn.symm).trans hmf
  refine ⟨?_, ?_, hmf'⟩
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hEq
    exact hinj a b (hmn.symm ▸ List.mem_range.1 ha) (hmn.symm ▸ List.mem_range.1 hb) hEq
  · intro v
    obtain ⟨r, hr, rfl⟩ := hsurj v
    exact List.mem_map.2 ⟨r, List.mem_range.2 (hmn ▸ hr), rfl⟩

end Papers.arxiv_1811_00483
end
