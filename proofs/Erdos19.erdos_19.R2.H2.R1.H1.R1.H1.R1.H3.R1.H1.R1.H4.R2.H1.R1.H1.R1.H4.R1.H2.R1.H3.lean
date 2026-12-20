import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1

/-
The key forces ten residual triples on ten points. The erased triple
has too few neighbours to maximize intersections, by double counting.
-/

namespace EFLIncidence
open Finset

abbrev Edge := Finset (Fin 13)
abbrev Family := Finset Edge

private theorem tangent (n : ℕ) :
    n + n + n + n + n ≤ n * n + 6 := by
  by_cases small : n < 5
  · have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  · have h := Nat.mul_le_mul_right n (show 5 ≤ n by omega)
    omega

theorem impossible (G : Family) (x : Edge) (hx : x ∈ G)
    (triples : ∀ a ∈ G, a.card = 3)
    (lin : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1)
    (num : G.card = 11) (full : (G.biUnion id).card = 12)
    (left : ((G.erase x).biUnion id).card = 10)
    (top : ∀ a ∈ G, (G.filter fun m => m ≠ a ∧ (m ∩ a).Nonempty).card ≤
      (G.filter fun m => m ≠ x ∧ (m ∩ x).Nonempty).card) : False := by
  let S := G.biUnion id
  let R := (G.erase x).biUnion id
  let N := G.filter fun m => m ≠ x ∧ (m ∩ x).Nonempty
  -- Every neighbour of x meets it at the same point.
  have join : x ∪ R = S := by
    change x ∪ (G.erase x).biUnion id = G.biUnion id
    conv => rhs; rw [← insert_erase hx, biUnion_insert]
    rfl
  have one : (x ∩ R).card = 1 := by
    have h := card_union_add_card_inter x R
    rw [join, triples x hx] at h
    change S.card = 12 at full
    change R.card = 10 at left
    omega
  obtain ⟨v, hv⟩ := card_eq_one.mp one
  have common (a : Edge) (ha : a ∈ N) : v ∈ a := by
    obtain ⟨ag, ne, w, hit⟩ := mem_filter.mp ha
    obtain ⟨wa, wx⟩ := mem_inter.mp hit
    have wr : w ∈ R := mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨ne, ag⟩, wa⟩
    have hw : w ∈ x ∩ R := mem_inter.mpr ⟨wx, wr⟩
    rw [hv, mem_singleton] at hw
    exact hw ▸ wa
  -- Removing the common point leaves disjoint pairs in a ten-point set.
  have sep : (N : Set Edge).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro w wa wb
    have h := lin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 ne
    exact (mem_erase.mp wa).1 (card_le_one_iff.mp h
      (mem_inter.mpr ⟨(mem_erase.mp wa).2, (mem_erase.mp wb).2⟩)
      (mem_inter.mpr ⟨common a ha, common b hb⟩))
  have small : N.card ≤ 5 := by
    have sub : N.biUnion (fun a => a.erase v) ⊆ R := by
      intro w hw
      obtain ⟨a, ha, wa⟩ := mem_biUnion.mp hw
      obtain ⟨ag, ne, _⟩ := mem_filter.mp ha
      exact mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨ne, ag⟩, (mem_erase.mp wa).2⟩
    have pairs : ∑ a ∈ N, (a.erase v).card = ∑ _a ∈ N, (2 : ℕ) := by
      refine sum_congr rfl ?_
      intro a ha
      rw [card_erase_of_mem (common a ha), triples a (mem_filter.mp ha).1]
    have count := card_le_card sub
    rw [card_biUnion sep, pairs] at count
    change R.card = 10 at left
    simp only [sum_const, Nat.nsmul_eq_mul, left] at count
    omega
  let d (w : Fin 13) := (G.filter fun a => w ∈ a).card
  -- The sum of degrees on an edge counts itself three times and each
  -- other intersecting edge once.
  have localBound (a : Edge) (ha : a ∈ G) : ∑ w ∈ a, d w ≤ 8 := by
    have byEdges : ∑ w ∈ a, d w = ∑ b ∈ G, (b ∩ a).card := by
      calc
        _ = ∑ w ∈ a, ∑ b ∈ G, if w ∈ b then (1 : ℕ) else 0 := by
          refine sum_congr rfl ?_
          intro w _
          rw [← sum_filter]
          simp [d]
        _ = ∑ b ∈ G, ∑ w ∈ a, if w ∈ b then (1 : ℕ) else 0 := sum_comm
        _ = _ := by
          refine sum_congr rfl ?_
          intro b _
          have eq : a.filter (fun w => w ∈ b) = b ∩ a := by
            ext w
            simp [and_comm]
          rw [← sum_filter, eq]
          simp
    have others : ∑ b ∈ G.erase a, (b ∩ a).card ≤
        ∑ b ∈ G.erase a, if (b ∩ a).Nonempty then (1 : ℕ) else 0 := by
      refine sum_le_sum ?_
      intro b hb
      obtain ⟨ne, bg⟩ := mem_erase.mp hb
      by_cases hit : (b ∩ a).Nonempty
      · rw [if_pos hit]
        exact lin b bg a ha ne
      · rw [if_neg hit]
        exact Nat.le_of_not_gt (fun h => hit (card_pos.mp h))
    have eq : (G.erase a).filter (fun b => (b ∩ a).Nonempty) =
        G.filter (fun b => b ≠ a ∧ (b ∩ a).Nonempty) := by
      ext b
      simp [and_assoc, and_left_comm, and_comm]
    rw [← sum_filter, eq] at others
    simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one] at others
    have bound := others.trans ((top a ha).trans small)
    rw [byEdges, ← sum_erase_add _ _ ha, inter_self, triples a ha]
    omega
  -- Count weighted incidences in the two orders.
  have weighted (f : Fin 13 → ℕ) :
      ∑ a ∈ G, ∑ w ∈ a, f w = ∑ w ∈ S, d w * f w := by
    calc
      _ = ∑ a ∈ G, ∑ w ∈ S, if w ∈ a then f w else 0 := by
        refine sum_congr rfl ?_
        intro a ag
        have eq : S.filter (fun w => w ∈ a) = a := by
          ext w
          exact mem_filter.trans ⟨And.right, fun h => ⟨mem_biUnion.mpr ⟨a, ag, h⟩, h⟩⟩
        rw [← sum_filter, eq]
      _ = ∑ w ∈ S, ∑ a ∈ G, if w ∈ a then f w else 0 := sum_comm
      _ = _ := by
        refine sum_congr rfl ?_
        intro w _
        rw [← sum_filter]
        simp [d]
  have first : ∑ w ∈ S, d w = 33 := by
    have h := weighted (fun _ => 1)
    simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one] at h
    have eq : ∑ a ∈ G, a.card = ∑ _a ∈ G, (3 : ℕ) := sum_congr rfl triples
    rw [← h, eq]
    simp [num]
  have upper : ∑ w ∈ S, d w * d w ≤ 88 := by
    rw [← weighted d]
    have h : ∑ a ∈ G, ∑ w ∈ a, d w ≤ ∑ _a ∈ G, (8 : ℕ) := sum_le_sum localBound
    simpa [num] using h
  have lower := sum_le_sum (s := S) (fun w _ => tangent (d w))
  change S.card = 12 at full
  simp only [sum_add_distrib, first, sum_const, Nat.nsmul_eq_mul, full] at lower
  omega

end EFLIncidence

open Finset

private theorem bounds (s m t : ℕ) (few : 5 ≤ m) (many : m ≤ 10)
    (lo : 3144019759451048718598 ≤ (s * 16 + m) * 2^64 + t % (2^64))
    (hi : (s * 16 + m) * 2^64 + t % (2^64) < 3202242347589031102276) :
    s = 10 ∧ m = 10 := by
  have tail := Nat.mod_lt t (show 0 < 2^64 by decide)
  rw [show (2 : ℕ)^64 = 18446744073709551616 by decide] at tail lo hi
  omega

private theorem allThree (G : Finset (Finset (Fin 13))) (eleven : G.card = 11)
    (big : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5)
    (cost : ∑ a ∈ G, (a.card.choose 2 - 1) ≤ 23) :
    ∀ a ∈ G, a.card = 3 := by
  intro a ha
  have amin := (big a ha).1
  by_contra hh
  have a4 : 4 ≤ a.card := by omega
  have ca : 5 ≤ a.card.choose 2 - 1 := by
    have b := Nat.choose_le_choose 2 a4
    have c : Nat.choose 4 2 = 6 := by decide
    omega
  have rest : (G.erase a).card * 2 ≤ ∑ b ∈ G.erase a, (b.card.choose 2 - 1) := by
    calc
      _ = ∑ _b ∈ G.erase a, 2 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        have h := Nat.choose_le_choose 2 (big b (mem_of_mem_erase hb)).1
        have c : Nat.choose 3 2 = 3 := by decide
        omega
  have add := add_sum_erase G (fun b : Finset (Fin 13) => b.card.choose 2 - 1) ha
  have n := card_erase_add_one ha
  omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  refine ⟨∅, ?_, ?_, ?_⟩
  · intro F hf
    exact (notMem_empty F hf).elim
  · intro F hf
    exact (notMem_empty F hf).elim
  · intro G valid dense witness
    obtain ⟨x, hx, _, lo, hi⟩ := witness
    have n := card_erase_add_one hx.1
    have loG := dense.1
    have hiG := dense.2.1
    have mn : 5 ≤ (G.erase x).card := by omega
    have mx : (G.erase x).card ≤ 10 := by omega
    obtain ⟨support, ten⟩ := bounds _ _ _ mn mx lo hi
    have eleven : G.card = 11 := by omega
    have triples := allThree G eleven valid.1 valid.2.2
    apply False.elim
    refine EFLIncidence.impossible G x hx.1 triples valid.2.1 eleven dense.2.2 support ?_
    intro a ha
    exact hx.2.2 a ha ((triples a ha).trans (triples x hx.1).symm)
