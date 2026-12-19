import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1

/-!
The first key interval is below the contribution of any five surviving
edges on at least three vertices. Only the lower bounds on the number
of edges and on each edge size are needed for this interval.
-/

private theorem residual_size (G : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hx : x ∈ G) (n : 6 ≤ G.card) (big : ∀ y ∈ G, 3 ≤ y.card) :
    3 ≤ ((G.erase x).biUnion id).card ∧ 5 ≤ (G.erase x).card := by
  have a := Finset.card_erase_add_one hx
  have b : 5 ≤ (G.erase x).card := by omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (G.erase x).card by omega)
  have sub : y ⊆ (G.erase x).biUnion id := by
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨y,hy,hv⟩
  exact ⟨(big y (Finset.mem_of_mem_erase hy)).trans (Finset.card_le_card sub),b⟩

private theorem first_key_gap (s n b : ℕ) (hs : 3 ≤ s) (hn : 5 ≤ n) :
    931561410207718138844 ≤ (s * 16 + n) * (2 ^ 64) + b := by
  calc
    931561410207718138844 ≤ 53 * 2 ^ 64 := by decide
    _ ≤ (s * 16 + n) * (2 ^ 64) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.le_add_right _ _

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1.H1 := by
  refine ⟨∅, ?_, ?_, ?_⟩
  · intro F hF
    exact (Finset.notMem_empty F hF).elim
  · intro F hF
    exact (Finset.notMem_empty F hF).elim
  · intro G hV hD hcase
    obtain ⟨x, hM, _, _, hi⟩ := hcase
    obtain ⟨hs,hn⟩ := residual_size G x hM.1 hD.1 (fun y hy => (hV.1 y hy).1)
    exact (not_le_of_gt hi (first_key_gap _ _ _ hs hn)).elim
