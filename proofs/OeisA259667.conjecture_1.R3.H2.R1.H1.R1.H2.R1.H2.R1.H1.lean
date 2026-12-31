import OMAReductions.R_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# A259667. An optimal fixed pair of ternary positions for the w step

Credit: @yi908478-oss. Source: https://oeis.org/A259667.
The reductions of @julianibarz and @TeamB3 supply the low-digit condition.
See #406989 and #407000 for the preceding finite steps.

In this interval the positions 32 and 69 work for every eligible input.
No single position at or above 10 works, even if arbitrarily high
positions are permitted. Among sorted pairs with maximum at most 69,
this pair is unique. Positions are numbered starting at zero.
-/

namespace OMA.DigitOne

private def value (w : ℕ) : ℕ := 2 * 4 ^ w - 1

private abbrev hit (w j : ℕ) : Prop := value w / 3 ^ j % 3 = 2

private abbrev passes (w : ℕ) : Prop :=
  ∀ i : Fin 9, ((2 * 4 ^ (w % 3 ^ 9) - 1) / 3 ^ 1 % 3 ^ 9) / 3 ^ i.val % 3 ≠ 2

private abbrev eligible (w : ℕ) : Prop :=
  600 < w ∧ w ≤ 1200 ∧ w % 3 = 2 ∧ passes w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check : ∀ i : Fin 200,
    let w := 602 + 3 * i.val
    passes w → hit w 32 ∨ hit w 69 := by
  decide +kernel

private def covers (i j : ℕ) : Prop :=
  ∀ w : ℕ, eligible w → hit w i ∨ hit w j

private theorem works : covers 32 69 := by
  rintro w ⟨lo, hi, r, p⟩
  let i : Fin 200 := ⟨(w - 602) / 3, by omega⟩
  have e : 602 + 3 * i.val = w := by dsimp [i]; omega
  have h := check i
  dsimp only at h
  rw [e] at h
  exact h p

-- Only eligibility of these rows is used for the two lower bounds.
private def sample (k : Fin 10) : ℕ :=
  [623, 809, 902, 998, 1142, 926, 983, 1079, 1136, 1145].getD k.val 0

private theorem valid : ∀ k, eligible (sample k) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checkPairs : ∀ i j : Fin 60,
    let x := 10 + i.val
    let y := 10 + j.val
    x ≤ y → (x = 32 ∧ y = 69) ∨
      ∃ k, ¬ hit (sample k) x ∧ ¬ hit (sample k) y := by
  decide +kernel

private theorem earliest (x y : ℕ) (lo : 10 ≤ x) (xy : x ≤ y)
    (hi : y ≤ 69) (h : covers x y) : x = 32 ∧ y = 69 := by
  have r := checkPairs ⟨x - 10, by omega⟩ ⟨y - 10, by omega⟩
  dsimp only at r
  rw [show 10 + (x - 10) = x by omega, show 10 + (y - 10) = y by omega] at r
  rcases r xy with ok | ⟨k, hx, hy⟩
  · exact ok
  · exact False.elim ((h _ (valid k)).elim hx hy)

-- Block the remaining finite range to limit recursion depth.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem checkSingles : ∀ i : Fin 25, ∀ j : Fin 32,
    let x := 32 * i.val + j.val
    10 ≤ x → ∃ k : Fin 5, ¬ hit (sample ⟨k.val, by omega⟩) x := by
  decide +kernel

private theorem noSingle (x : ℕ) (lo : 10 ≤ x) : ¬ covers x x := by
  intro h
  by_cases hx : x < 800
  · have r := checkSingles ⟨x / 32, by omega⟩ ⟨x % 32, by omega⟩
    dsimp only at r
    rw [show 32 * (x / 32) + x % 32 = x by omega] at r
    obtain ⟨k, hk⟩ := r lo
    exact (h _ (valid ⟨k.val, by omega⟩)).elim hk hk
  · have bound : value (sample 0) < 3 ^ 800 := by decide +kernel
    have pow : (3 : ℕ) ^ 800 ≤ 3 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
    have miss : ¬ hit (sample 0) x := by
      unfold hit
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le bound pow)]
      decide
    exact (h _ (valid 0)).elim miss miss

private theorem optimal : covers 32 69 ∧
    (∀ j : ℕ, 10 ≤ j → ¬ covers j j) ∧
    (∀ x y : ℕ, 10 ≤ x → x ≤ y → y ≤ 69 → covers x y → x = 32 ∧ y = 69) :=
  ⟨works, noSingle, earliest⟩

private theorem finiteStep : OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro w lo hi r _ h
  have p : passes w := fun i => h i.val i.isLt
  rcases optimal.1 w ⟨lo, hi, r, p⟩ with hx | hy
  · exact ⟨32, by decide, hx⟩
  · exact ⟨69, by decide, hy⟩

end OMA.DigitOne

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.DigitOne.finiteStep
