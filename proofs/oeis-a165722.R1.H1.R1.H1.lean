import OMAReductions.R_oeis_a165722_R1_H1_R1

/-!
Finite lower-digit bound for A165722.
Use the decimal step lemma from the first reduction. A fixed number of
divisions avoids building a dependent list of digits during evaluation.
Leading zeroes make no contribution. The tightest instance is k = 755,
where the lower 453 places sum to 2250 and the bound is 2265.
-/

namespace A165722Window

private def readSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h + 1, y => y % 10 + readSum h (y / 10)

private theorem readSum_eq (h y : ℕ) (hy : y < 10 ^ h) :
    readSum h y = (Nat.digits 10 y).sum := by
  induction h generalizing y with
  | zero =>
    have : y = 0 := by rw [pow_zero] at hy; omega
    subst y
    simp [readSum]
  | succ h ih =>
    rw [readSum, OMA.R_oeis_a165722_R1.step y, ih]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by rwa [← Nat.pow_succ])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem check : ∀ i : Fin 598, let k := i.val + 603;
    readSum (3 * k / 5) (16 ^ k % 10 ^ (3 * k / 5)) ≤ 3 * k := by
  decide +kernel

theorem finish (k : ℕ) (hl : 602 < k) (hr : k ≤ 1200) :
    (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 5))).sum ≤ 3 * k := by
  have h := check ⟨k - 603, by omega⟩
  dsimp only at h
  rw [show k - 603 + 603 = k by omega, readSum_eq _ _ (Nat.mod_lt _ (by positivity))] at h
  exact h

end A165722Window

theorem OMA.solution : OMA.R_oeis_a165722_R1_H1_R1.H1 := by
  exact A165722Window.finish
