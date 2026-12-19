import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1

/-!
A lower bound for the combined support and edge term in the first
subinterval of the third window. Deleting one edge removes at most
five vertices and exactly one edge. At least seven vertices and five
edges remain, making this window empty.
-/

private theorem residual_bound {G : Finset (Finset (Fin 13))}
    {x : Finset (Fin 13)} (hx : x ∈ G) (small : x.card ≤ 5)
    (many : 6 ≤ G.card) (full : (G.biUnion id).card = 12) :
    117 ≤ ((G.erase x).biUnion id).card * 16 + (G.erase x).card := by
  have sub : G.biUnion id ⊆ (G.erase x).biUnion id ∪ x := by
    intro v hv
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp hv
    by_cases e : y = x
    · exact Finset.mem_union_right _ (e ▸ h)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨y, Finset.mem_erase.mpr ⟨e, hy⟩, h⟩)
  have s := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have n := Finset.card_erase_add_one hx
  omega

private theorem beyond_upper (u w : ℕ) (hu : 117 ≤ u) :
    2096013172967365812399 ≤ u * 2 ^ 64 + w :=
  (show 2096013172967365812399 ≤ 117 * 2 ^ 64 by decide).trans
    ((Nat.mul_le_mul_right _ hu).trans (Nat.le_add_right _ _))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H1 := by
  refine ⟨∅, ?_, ?_, ?_⟩
  · intro F h
    exact (Finset.notMem_empty F h).elim
  · intro F h
    exact (Finset.notMem_empty F h).elim
  · intro G valid dense witness
    obtain ⟨x, hx, _, _, hi⟩ := witness
    have bound := residual_bound hx.1 (valid.1 x hx.1).2 dense.1 dense.2.2
    exact (not_le_of_gt hi (beyond_upper _ _ bound)).elim
