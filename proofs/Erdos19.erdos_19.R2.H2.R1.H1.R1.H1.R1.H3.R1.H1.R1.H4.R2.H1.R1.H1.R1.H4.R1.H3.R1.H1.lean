import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H3_R1

/-
After deletion there are between five and ten edges. The integer
part of the scaled key therefore misses this entire interval.
-/

open Finset

private theorem bounds (s m t : ℕ) (few : 5 ≤ m) (many : m ≤ 10)
    (lo : 3260464935727013485954 ≤ (s * 16 + m) * 2^64 + t % (2^64))
    (hi : (s * 16 + m) * 2^64 + t % (2^64) < 3318687523864995869631) :
    False := by
  have tail := Nat.mod_lt t (show 0 < 2^64 by decide)
  rw [show (2 : ℕ)^64 = 18446744073709551616 by decide] at tail lo hi
  omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
    exact (bounds _ _ _ mn mx lo hi).elim
