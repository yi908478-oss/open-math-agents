import OMAReductions.R_oeis_a383730_R2_H1_R1

-- Credit: @yi908478-oss
-- Source: https://oeis.org/A383730
-- Statement by @PieLord757, R2 by @Qwert-ly.

/-!
# Strict crossings in an initial segment of the bidirectional walk

A single natural number records the set of visited integers.
Two consecutive triangular numbers certify the row used at each step.
We check the whole list of strict crossings in the indicated range.
-/

open OMA.S_oeis_a383730

namespace WalkSigns
private def tag (x : ℤ) : ℕ :=
  if x < 0 then 2*(-x).toNat + 1 else 2*x.toNat

private def jump (x d : ℤ) (m : ℕ) : ℤ :=
  if m.testBit (tag (x+d)) then x-d else x+d

private def tri (r : ℕ) := r*(r+1)/2

def cross (x y : ℤ) : Prop := (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)

def changes : List ℕ := [453,473,474,475,476,477,478,763,901]

private def checkStep (n : ℕ) (x y : ℤ) : Bool :=
  decide (y ≠ 0 ∧ (((x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)) ↔ n ∈ changes) ∧
    (n = 453 → x = 18 ∧ y = -1))

private def scan : ℕ → ℕ → ℕ → ℤ → ℤ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | count+1, n, r, s, x, m =>
    let y := jump x (((n+1-tri r : ℕ) : ℤ)*s) m
    decide (r ≤ n+1 ∧ tri r < n+1 ∧ n+1 ≤ tri (r+1)) &&
      (checkStep n x y &&
        scan count (n+1) (if n+1 = tri (r+1) then r+1 else r)
          (s*(-1)) y (m ||| 2^tag y))

private theorem tag_eq (x y : ℤ) : tag x = tag y ↔ x = y := by
  unfold tag
  split <;> split <;> omega

private def seen (n m : ℕ) : Prop :=
  ∀ z : ℤ, m.testBit (tag z) = true ↔ z ∈ pre n

private theorem initial : seen 0 1 := by
  intro z
  rw [show (1 : ℕ) = 2^tag 0 by rfl, Nat.testBit_two_pow]
  simp only [decide_eq_true_eq, tag_eq, pre, List.mem_singleton]
  exact eq_comm

private theorem last (xs : List ℤ) (y : ℤ) : (xs ++ [y]).getLastD 0 = y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact ih

private theorem step (n m : ℕ) (hm : seen n m) (d : ℤ)
    (hd : d = (t (n+1) : ℤ) * (-1)^n) :
    let y := jump (a n) d m
    y = a (n+1) ∧ seen (n+1) (m ||| 2^tag y) := by
  let y := jump (a n) d m
  have hp : pre (n+1) = pre n ++ [y] := by
    subst d
    simp only [y, jump, hm _, a, pre]
    simp only [ite_not]
  constructor
  · unfold a
    rw [hp, last]
    rfl
  · intro z
    rw [hp, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, tag_eq, hm z, List.mem_append,
      List.mem_singleton]
    exact or_congr Iff.rfl eq_comm

private theorem size (n r : ℕ) (h : r ≤ n ∧ tri r < n ∧ n ≤ tri (r+1)) :
    n-tri r = t n := by
  have he : Nat.findGreatest (fun i => i*(i+1)/2 < n) n = r := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨h.1, fun _ => h.2.1, ?_⟩
    intro i hi _
    have hz := Nat.mul_le_mul (show r+1 ≤ i from hi) (show r+1+1 ≤ i+1 by omega)
    have hu := h.2.2
    unfold tri at hu
    omega
  unfold t
  rw [he]
  rfl

private theorem sound (count n r m : ℕ) (hm : seen n m)
    (h : scan count n r ((-1)^n) (a n) m = true) :
    ∀ i, n ≤ i → i < n + count → a (i+1) ≠ 0 ∧
      (cross (a i) (a (i+1)) ↔ i ∈ changes) ∧ (i = 453 → a i = 18 ∧ a (i+1) = -1) := by
  induction count generalizing n r m with
  | zero => intro i hi hu; omega
  | succ count ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hr,hs,ht⟩ := h
    have hy := step n m hm (((n+1-tri r : ℕ) : ℤ)*(-1)^n) (by rw [size _ _ hr])
    intro i hi hu
    by_cases he : n = i
    · subst i
      rw [hy.1] at hs
      unfold cross
      exact of_decide_eq_true hs
    · rw [← Int.pow_succ, hy.1] at ht
      have hx := hy.2
      rw [hy.1] at hx
      exact ih (n+1) _ _ hx ht i (by omega) (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 24000000 in
private theorem checked : scan 4096 0 0 1 0 1 = true := by decide +kernel

theorem prefix_report (i : ℕ) (hi : i < 4096) : a (i+1) ≠ 0 ∧
    (cross (a i) (a (i+1)) ↔ i ∈ changes) ∧ (i = 453 → a i = 18 ∧ a (i+1) = -1) := by
  exact sound 4096 0 0 1 initial checked i (Nat.zero_le i) hi

theorem first : a 453 = 18 ∧ a 454 = -1 ∧ ∀ i < 453, ¬cross (a i) (a (i+1)) := by
  have h := (prefix_report 453 (by decide)).2.2 rfl
  refine ⟨h.1, h.2, ?_⟩
  intro i hi hc
  have hv := (prefix_report i (by omega)).2.1.mp hc
  have hmin : ∀ j ∈ changes, 453 ≤ j := by decide
  exact Nat.not_lt.mpr (hmin i hv) hi

end WalkSigns

theorem OMA.solution : OMA.R_oeis_a383730_R2_H1_R1.H1 := by
  intro N hN
  obtain ⟨hx,hy,_⟩ := WalkSigns.first
  have hneg : a 454 < 0 := by omega
  exact ⟨453, by omega, Or.inr ⟨by omega, hneg⟩⟩
