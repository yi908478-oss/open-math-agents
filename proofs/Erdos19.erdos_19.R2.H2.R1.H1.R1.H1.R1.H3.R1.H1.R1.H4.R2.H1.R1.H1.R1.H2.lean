import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1

/-!
The support of a family is contained in the union of a removed edge
and the support of the remaining family. Here at least seven vertices
remain. The support term in the key alone exceeds the window, so the
empty table covers this entire interval.
-/

private theorem cover_support_after_erase
    (G : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (size : x.card ≤ 5) (full : (G.biUnion id).card = 12) :
    7 ≤ ((G.erase x).biUnion id).card := by
  have sub : G.biUnion id ⊆ x ∪ (G.erase x).biUnion id := by
    intro v hv
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp hv
    by_cases eq : y = x
    · subst y
      exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, Finset.mem_erase.mpr ⟨eq, hy⟩, h⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

private theorem cover_key_gap (s n b : ℕ) (h : 7 ≤ s) :
    1863122820415436277688 ≤ (s * 16 + n) * (2 ^ 64) + b := by
  calc
    1863122820415436277688 ≤ 112 * 2 ^ 64 := by decide
    _ ≤ (s * 16 + n) * (2 ^ 64) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.le_add_right _ _

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1.H2 := by
  refine ⟨∅, ?_, ?_, ?_⟩
  · intro F hF
    exact (Finset.notMem_empty F hF).elim
  · intro F hF
    exact (Finset.notMem_empty F hF).elim
  · intro G hV hD hcase
    obtain ⟨x, hM, _, _, hi⟩ := hcase
    have support := cover_support_after_erase G x (hV.1 x hM.1).2 hD.2.2
    exact (not_le_of_gt hi (cover_key_gap _ _ _ support)).elim
