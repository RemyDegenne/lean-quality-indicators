@[expose] public section

open Filter Set TopologicalSpace

section Subspaces

variable {X : Type*} [TopologicalSpace X]

theorem IsGδ.isChoquetSpace_of_dense [IsChoquetSpace X] {s : Set X} (hs : IsGδ s)
    (hd : Dense s) : IsChoquetSpace s := by
  classical
  obtain ⟨τX, hτX⟩ := IsChoquetSpace.exists_winningStrategy (X := X)
  obtain ⟨Gs, hGs_open, hs_eq⟩ := hs.eq_iInter_nat
  let G : ℕ → Opens X := fun n ↦ ⟨Gs n, hGs_open n⟩
  let valMap : C(s, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let stepFn : List (Opens X) → Opens s → Opens X := fun acc u_next ↦
    liftSubspaceOpen u_next ⊓ G acc.length ⊓ (if acc.isEmpty then ⊤ else τX.move acc)
  let rawMove : List (Opens s) → Opens s :=
    fun l ↦ Opens.comap valMap (τX.move (choquetScanMoves stepFn l))
  let τs : ChoquetPlayerTwoStrategy s :=
    { move := fun l ↦ match l.getLast? with
        | none => ⊥
        | some u => if (rawMove l : Set s).Nonempty ∧ rawMove l ≤ u then rawMove l else u
      move_concat_nonempty := fun _ u hune ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.1, hune]
      move_concat_le := fun _ _ _ ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.2, le_rfl] }
  refine ⟨τs, fun u hu0 hustep ↦ ?_⟩
  let U : ℕ → Opens X := fun n ↦
    stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ u j))) (u n)
  have hsim : ∀ n, choquetScanMoves stepFn (List.ofFn (fun i : Fin n ↦ u i)) =
      List.ofFn (fun i : Fin n ↦ U i) := fun n ↦ choquetScanMoves_ofFn stepFn u n
  have hUn_eq : ∀ n, U n = liftSubspaceOpen (u n) ⊓ G n ⊓
      (if n = 0 then ⊤ else τX.move (List.ofFn (fun i : Fin n ↦ U i))) := fun n ↦ by
    dsimp only [U, stepFn]
    rw [choquetScanMoves_length, List.length_ofFn, hsim n]
    cases n with
    | zero => simp only [List.ofFn_zero, List.isEmpty_nil, ↓reduceIte]
    | succ k =>
      have hne : (List.ofFn (fun i : Fin (k + 1) ↦ U i)).isEmpty = false := by simp
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]; rfl
  have hraw_eq : ∀ n, (U n : Set X).Nonempty →
      rawMove (List.ofFn (fun i : Fin (n + 1) ↦ u i)) =
        τs.move (List.ofFn (fun i : Fin (n + 1) ↦ u i)) := fun n hUne ↦ by
    let Vn : Opens X := τX.move (choquetScanMoves stepFn (List.ofFn (fun i : Fin (n + 1) ↦ u i)))
    have hVn_ne : (Vn : Set X).Nonempty := by
      dsimp only [Vn]; rw [hsim (n + 1), List.ofFn_succ', List.concat_eq_append]
      exact τX.move_concat_nonempty _ (U n) hUne
    obtain ⟨z, hzVn, hzs⟩ := hd.inter_open_nonempty (Vn : Set X) Vn.isOpen hVn_ne
    have hraw_ne : (rawMove (List.ofFn (fun i : Fin (n + 1) ↦ u i)) : Set s).Nonempty :=
      ⟨⟨z, hzs⟩, hzVn⟩
    have hraw_le : rawMove (List.ofFn (fun i : Fin (n + 1) ↦ u i)) ≤ u n := by
      have hleX : Vn ≤ liftSubspaceOpen (u n) := by
        dsimp only [Vn]; rw [hsim (n + 1), List.ofFn_succ', List.concat_eq_append]
        exact (τX.move_concat_le _ (U n) hUne).trans (hUn_eq n ▸ inf_le_left.trans inf_le_left)
      exact (Opens.comap_mono valMap hleX).trans (comap_liftSubspaceOpen (u n)).le
    have hlast : (List.ofFn (fun i : Fin (n + 1) ↦ u i)).getLast? = some (u n) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]; rfl
    simp only [τs, hlast, hraw_ne, hraw_le, and_self, ↓reduceIte]
  have hU_valid : ∀ n, (U n : Set X).Nonempty ∧
      rawMove (List.ofFn (fun i : Fin (n + 1) ↦ u i)) =
        τs.move (List.ofFn (fun i : Fin (n + 1) ↦ u i)) := fun n ↦ by
    induction n with
    | zero =>
      obtain ⟨y₀, hy₀⟩ := hu0
      have hU0_ne : (U 0 : Set X).Nonempty := by
        rw [hUn_eq 0]
        exact ⟨y₀.1, ⟨mem_liftSubspaceOpen hy₀, mem_iInter.mp (hs_eq ▸ y₀.2) 0⟩, trivial⟩
      exact ⟨hU0_ne, hraw_eq 0 hU0_ne⟩
    | succ k ih =>
      obtain ⟨yk, hyk⟩ := (hustep k).1
      have hyk_prev : yk.1 ∈ τX.move (List.ofFn (fun i : Fin (k + 1) ↦ U i)) := by
        have h1 : yk ∈ rawMove (List.ofFn (fun i : Fin (k + 1) ↦ u i)) := ih.2 ▸ (hustep k).2 hyk
        rwa [← hsim (k + 1)]
      have hUk_ne : (U (k + 1) : Set X).Nonempty := by
        rw [hUn_eq (k + 1)]
        exact ⟨yk.1, ⟨mem_liftSubspaceOpen hyk, mem_iInter.mp (hs_eq ▸ yk.2) (k + 1)⟩,
          by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; exact hyk_prev⟩
      exact ⟨hUk_ne, hraw_eq (k + 1) hUk_ne⟩
  have hUX_step : ∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τX.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := fun n ↦
    ⟨(hU_valid (n + 1)).1, by rw [hUn_eq (n + 1)]; simp⟩
  obtain ⟨z, hz⟩ := hτX U (hU_valid 0).1 hUX_step
  have hzs : z ∈ s := hs_eq ▸ mem_iInter.mpr fun n ↦ by
    have hleU : τX.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) ≤ U n := by
      rw [List.ofFn_succ', List.concat_eq_append]
      exact τX.move_concat_le _ (U n) (hU_valid n).1
    exact (hUn_eq n ▸ inf_le_left.trans inf_le_right : U n ≤ G n) (hleU (mem_iInter.mp hz n))
  refine ⟨⟨z, hzs⟩, mem_iInter.mpr fun n ↦ ?_⟩
  rw [← (hU_valid n).2]
  change z ∈ τX.move (choquetScanMoves stepFn (List.ofFn (fun i : Fin (n + 1) ↦ u i)))
  rw [hsim (n + 1)]; exact mem_iInter.mp hz n

end Subspaces
end
