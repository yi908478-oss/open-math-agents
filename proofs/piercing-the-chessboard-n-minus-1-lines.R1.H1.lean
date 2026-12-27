import OMAReductions.R_piercing_the_chessboard_n_minus_1_lines_R1

-- Credit: @yi908478-oss
-- Based on the tilted parallel lines and one final line of Ambrus,
-- Bárány, Frankl and Varga, Theorem 3, https://arxiv.org/abs/2111.09702.
-- We choose a rational slope directly. The regular bands are consecutive
-- blocks of 2n - 1 integers and the remaining four cells fit a single band.

namespace Piercing

open Finset

def board (n : ℕ) : Finset (ℕ × ℕ) := Icc 1 n ×ˢ Icc 1 n

def pos (n : ℤ) (p : ℕ × ℕ) : ℤ := (n-1)*(n-p.1) + n*((p.2 : ℤ)-1)

def diagonalValue (n : ℤ) (p : ℕ × ℕ) : ℤ := (n-1)*p.1 + (n-2)*p.2

def regular (n : ℕ) (i : ℕ) : Finset (ℕ × ℕ) :=
  (board n).filter fun p => (pos n p - n) / (2*(n : ℤ)-1) = i

def lastBand (n : ℕ) : Finset (ℕ × ℕ) :=
  (board n).filter fun p =>
    (n : ℤ)^2 - n - 1 ≤ diagonalValue n p ∧ diagonalValue n p ≤ (n : ℤ)^2 - 2

-- Only two lattice points at the initial corner have projection below n.
lemma corner (n x y : ℤ) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hy : 1 ≤ y) (h : (n-1)*(n-x) + n*(y-1) < n) :
    y = 1 ∧ (x = n ∨ x = n-1) := by
  have h₁ : 0 ≤ (n-1)*(n-x) := mul_nonneg (by omega) (by omega)
  have h₂ : 0 ≤ n*(y-1) := mul_nonneg (by omega) (by omega)
  constructor
  · by_contra e
    have : n*1 ≤ n*(y-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  · by_contra e
    have : (n-1)*2 ≤ (n-1)*(n-x) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith

lemma classify (n x y : ℤ) (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hy : 1 ≤ y) (hyn : y ≤ n) :
    (n^2-n-1 ≤ (n-1)*x + (n-2)*y ∧ (n-1)*x + (n-2)*y ≤ n^2-2) ∨
      (0 ≤ ((n-1)*(n-x) + n*(y-1) - n) / (2*n-1) ∧
       ((n-1)*(n-x) + n*(y-1) - n) / (2*n-1) < n-2) := by
  by_cases h : (n-1)*(n-x) + n*(y-1) < n
  · left
    obtain ⟨e, r|r⟩ := corner n x y hn hx hxn hy h <;>
      rw [e,r] <;> constructor <;> linarith
  by_cases h' : (n-1)*(x-1) + n*(n-y) < n
  · left
    have hrot := corner n (n+1-x) (n+1-y) hn (by omega) (by omega)
      (by omega) (by linarith)
    have ey : y = n := by omega
    have ex : x = 1 ∨ x = 2 := by omega
    rcases ex with e|e <;> rw [ey,e] <;> constructor <;> linarith
  right
  refine ⟨Int.ediv_nonneg (by omega) (by omega), ?_⟩
  apply (Int.ediv_lt_iff_lt_mul (by omega)).mpr
  linarith

lemma sameBand (s t d : ℤ) (hd : 0 < d) (h : s / d = t / d) : s - t < d := by
  have a := Int.emod_add_mul_ediv s d
  have b := Int.emod_add_mul_ediv t d
  rw [h] at a
  have c := Int.emod_lt_of_pos s hd
  have e := Int.emod_nonneg t hd.ne'
  omega

end Piercing

open Piercing Finset

theorem OMA.solution : OMA.R_piercing_the_chessboard_n_minus_1_lines_R1.H1 := by
  intro n hn
  let B := (range (n-2)).image (regular n)
  refine ⟨insert (lastBand n) B, ?_, ?_, ?_⟩
  · have hB : B.card ≤ n-2 := card_image_le.trans_eq (card_range _)
    exact (card_insert_le _ _).trans (by omega)
  · intro p hp
    have hmem : p ∈ board n := hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨a,b⟩ := mem_Icc.mp hx
    obtain ⟨c,d⟩ := mem_Icc.mp hy
    rcases classify n p.1 p.2 (by omega) (by omega) (by omega) (by omega) (by omega)
        with last | mid
    · exact ⟨lastBand n, mem_insert_self _ _, mem_filter.mpr ⟨hmem,last⟩⟩
    · let i := (pos n p - n) / (2*(n : ℤ)-1)
      change 0 ≤ i ∧ i < (n : ℤ)-2 at mid
      have hi : i.toNat ∈ range (n-2) := mem_range.mpr (by omega)
      exact ⟨regular n i.toNat, mem_insert_of_mem (mem_image_of_mem _ hi),
        mem_filter.mpr ⟨hmem, (Int.toNat_of_nonneg mid.1).symm⟩⟩
  · intro S hS
    rcases mem_insert.mp hS with rfl|h
    · refine ⟨filter_subset _ _, (n : ℤ)-1, (n : ℤ)-2, ?_⟩
      rw [abs_of_pos (show 0 < (n : ℤ)-1 by omega), abs_of_pos (show 0 < (n : ℤ)-2 by omega)]
      refine ⟨by omega, by omega, ?_⟩
      intro p hp q hq
      have a := (mem_filter.mp hp).2.2
      have b := (mem_filter.mp hq).2.1
      unfold diagonalValue at a b
      linarith
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      refine ⟨filter_subset _ _, -((n : ℤ)-1), n, ?_⟩
      rw [abs_neg, abs_of_pos (show 0 < (n : ℤ)-1 by omega),
        abs_of_pos (show 0 < (n : ℤ) by omega)]
      refine ⟨by omega, by omega, ?_⟩
      intro p hp q hq
      have e := ((mem_filter.mp hp).2).trans ((mem_filter.mp hq).2.symm)
      have a := sameBand _ _ (2*(n : ℤ)-1) (by omega) e
      unfold pos at a
      linarith
