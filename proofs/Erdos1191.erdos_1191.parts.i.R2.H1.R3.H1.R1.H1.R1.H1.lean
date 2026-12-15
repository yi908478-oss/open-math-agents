import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1

/-! Upper bound by a square induction over powers of four. -/

namespace EndpointUpper

open Finset

private noncomputable def cutoff (A : Set ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (4^k)).filter (· ∈ A)

private theorem mem_cutoff {A : Set ℕ} {k x : ℕ} :
    x ∈ cutoff A k ↔ x ∈ A ∧ 1 ≤ x ∧ x ≤ 4^k := by
  classical
  simp only [cutoff, mem_filter, mem_Icc]
  exact and_comm

private theorem cutoff_card (A : Set ℕ) (k : ℕ) :
    (cutoff A k).card = (A ∩ Set.Icc 1 (2^(2*k))).ncard := by
  have he : (↑(cutoff A k) : Set ℕ) = A ∩ Set.Icc 1 (2^(2*k)) := by
    ext x
    rw [mem_coe, mem_cutoff, Set.mem_inter_iff, Set.mem_Icc, pow_mul]
    rfl
  rw [← he, Set.ncard_coe_finset]

private def hits (b : ℕ → ℕ) (N k : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun i => 0 < b i ∧ b i ≤ 4^k + 1

private def mass (b : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)

private theorem mass_mono (b : ℕ → ℕ) : Monotone (mass b) := by
  intro M N h
  unfold mass
  calc
    _ ≤ ∑ i ∈ Icc 1 M, Nat.sqrt (N / b i) :=
      sum_le_sum fun i _ => Nat.sqrt_le_sqrt (Nat.div_le_div_right h)
    _ ≤ _ := sum_le_sum_of_subset (Icc_subset_Icc le_rfl h)

private theorem four_sq (k : ℕ) : 4^k = ((2:ℕ)^k)^2 := by
  rw [← pow_mul,mul_comm, pow_mul]
  rfl

private theorem hit_bound {A : Set ℕ} (ha : ∀ a ∈ A, 1 ≤ a)
    {b : ℕ → ℕ} (hb : ∀ i, 0 < i → ∀ x, b i = x+1 ↔ x ∈ A ∧ x+i ∈ A)
    {n k : ℕ} (hk : k ≤ n) :
    (hits b (4^n) k).card ≤ (cutoff A k).card * (cutoff A (n+1)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun i => (b i - 1, b i - 1 + i))
  · intro i hi
    obtain ⟨h, hi0, hbk⟩ := mem_filter.mp hi
    obtain ⟨hi1, hi2⟩ := mem_Icc.mp h
    obtain ⟨hx, hy⟩ := (hb i hi1 (b i - 1)).mp (by omega)
    have hpow : (4:ℕ)^k ≤ 4^n := Nat.pow_le_pow_right (by decide) hk
    apply mem_product.mpr
    exact ⟨mem_cutoff.mpr ⟨hx, ha _ hx, by dsimp; omega⟩,
      mem_cutoff.mpr ⟨hy, ha _ hy, by dsimp; rw [pow_succ]; omega⟩⟩
  · intro i _ j _ heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    omega

private def acc (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 n, c k * 2^(n-k)

private theorem acc_succ (c : ℕ → ℕ) (n : ℕ) :
    acc c (n+1) = 2*acc c n + c (n+1) := by
  unfold acc
  rw [sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have := (mem_Icc.mp hk).2
  rw [show n+1-k=n-k+1 by omega, pow_succ]
  ring

private theorem weighted_sq (r x y : ℕ) :
    r*(x+y)^2 ≤ (r+1)*x^2 + (r+1)*(r*y^2) := by
  zify
  nlinarith only [sq_nonneg ((x:ℤ) - (r:ℤ)*(y:ℤ))]

/-- The sum of the upper counts at all coarser scales has the requisite square bound.
The induction avoids estimates for real square roots and harmonic sums. -/
private theorem acc_bound (c : ℕ → ℕ) (C : ℕ)
    (hc : ∀ j, 2*j * (c j)^2 ≤ C*4^j) (n : ℕ) :
    (acc c n)^2 ≤ 2*C*n*4^n := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc_succ]
    have h : (2*acc c n)^2 ≤ 2*C*n*4^(n+1) := by
      rw [pow_succ (4:ℕ) n, mul_pow]
      nlinarith only [ih]
    let r := 2*(n+1)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by unfold r; omega)
    calc
      _ ≤ (r+1)*(2*acc c n)^2 + (r+1)*(r*c (n+1)^2) := weighted_sq ..
      _ ≤ (r+1)*(2*C*n*4^(n+1)) + (r+1)*(C*4^(n+1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (hc _))
      _ ≤ _ := by
        unfold r
        nlinarith only [Nat.zero_le (C*4^(n+1))]

private theorem first_scale {b : ℕ → ℕ} {n i : ℕ} (hn : 0 < n)
    (hi : i ∈ Icc 1 (4^n)) :
    Nat.sqrt (4^n / b i) ≤
      ∑ k ∈ Icc 1 n, if i ∈ hits b (4^n) k then 2*2^(n-k) else 0 := by
  by_cases hb : b i = 0
  · simp [hb]
  by_cases ht : 4^n < b i
  · simp [Nat.div_eq_of_lt ht]
  let T := (Icc 1 n).filter fun k => b i ≤ 4^k+1
  have hT : T.Nonempty := ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,le_rfl⟩, by omega⟩⟩
  let k := T.min' hT
  have hkm : k ∈ T := min'_mem T hT
  obtain ⟨hk, hk'⟩ := mem_filter.mp hkm
  obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
  have hlo : 4^(k-1) ≤ b i := by
    by_cases h : k = 1
    · simp [h]; omega
    by_contra! bad
    have hprev : k-1 ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    have hl : k ≤ k-1 := min'_le _ _ hprev
    omega
  have bound : 4^n / b i ≤ (2*2^(n-k))^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hb)
    calc
      _ ≤ 4^n := Nat.div_mul_le_self _ _
      _ = (2*2^(n-k))^2 * 4^(k-1) := by
        rw [mul_pow, ← four_sq, show (2:ℕ)^2 = 4 by decide, ← pow_succ', ← pow_add,
          show (n-k+1)+(k-1) = n by omega]
      _ ≤ _ := Nat.mul_le_mul_left _ hlo
  have hhit : i ∈ hits b (4^n) k := mem_filter.mpr ⟨hi, by omega, hk'⟩
  calc
    _ ≤ 2*2^(n-k) := by simpa using Nat.sqrt_le_sqrt bound
    _ = (if i ∈ hits b (4^n) k then 2*2^(n-k) else 0) := (if_pos hhit).symm
    _ ≤ _ := single_le_sum (f := fun j => if i ∈ hits b (4^n) j then 2*2^(n-j) else 0)
      (fun _ _ => Nat.zero_le _) hk

private theorem mass_upper {A : Set ℕ} (ha : ∀ a ∈ A, 1 ≤ a)
    {b : ℕ → ℕ} (hb : ∀ i, 0 < i → ∀ x, b i = x+1 ↔ x ∈ A ∧ x+i ∈ A)
    {n : ℕ} (hn : 0 < n) :
    mass b (4^n) ≤ 2*(cutoff A (n+1)).card * acc (fun k => (cutoff A k).card) n := by
  calc
    _ ≤ ∑ i ∈ Icc 1 (4^n), ∑ k ∈ Icc 1 n,
        if i ∈ hits b (4^n) k then 2*2^(n-k) else 0 :=
      sum_le_sum fun i hi => first_scale hn hi
    _ = ∑ k ∈ Icc 1 n, (hits b (4^n) k).card * (2*2^(n-k)) := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      have sub : hits b (4^n) k ⊆ Icc 1 (4^n) := filter_subset _ _
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, smul_eq_mul]
    _ ≤ _ := by
      unfold acc
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      exact (Nat.mul_le_mul_right _ (hit_bound ha hb (mem_Icc.mp hk).2)).trans_eq (by ring)

private theorem lift_upper (A : Set ℕ) (C J : ℕ)
    (h : ∀ j ≥ J, (A ∩ Set.Icc 1 (2^j)).ncard ^ 2 * j ≤ C*2^j) :
    ∃ D, ∀ k, 2*k * (cutoff A k).card^2 ≤ D*4^k := by
  let f := fun k => 2*k * (cutoff A k).card^2
  let B := (range J).sup f
  refine ⟨C+B, fun k => ?_⟩
  by_cases hk : J ≤ 2*k
  · have hf := h (2*k) hk
    rw [← cutoff_card, pow_mul] at hf
    rw [mul_comm (2*k)]
    exact hf.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · have hB : f k ≤ B := le_sup (f := f) (mem_range.mpr (by omega : k < J))
    exact hB.trans ((Nat.le_add_left B C).trans (Nat.le_mul_of_pos_right _ (by positivity)))

private theorem multiply_bounds {C n t c : ℕ}
    (ht : t^2 ≤ 2*C*n*4^n) (hc : 2*(n+1)*c^2 ≤ C*4^(n+1)) :
    2*c*t ≤ 4*C*4^n := by
  have hc' : 2*n*c^2 ≤ C*4^(n+1) :=
    (Nat.mul_le_mul_right _ (show 2*n ≤ 2*(n+1) by omega)).trans hc
  apply Nat.mul_self_le_mul_self_iff.mp
  calc
    _ = 4*c^2*t^2 := by ring
    _ ≤ 4*c^2*(2*C*n*4^n) := Nat.mul_le_mul_left _ ht
    _ = 4*C*4^n * (2*n*c^2) := by ring
    _ ≤ 4*C*4^n * (C*4^(n+1)) := Nat.mul_le_mul_left _ hc'
    _ = _ := by rw [pow_succ]; ring

end EndpointUpper

open EndpointUpper

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1.H1 := by
  intro A ha _ C J hh b hb
  obtain ⟨D, hd⟩ := lift_upper A C J hh
  refine ⟨16*D, 1, ?_⟩
  intro N hN
  let n := Nat.log 4 N + 1
  have hn : 0 < n := by unfold n; omega
  have hN' : N < 4^n := Nat.lt_pow_succ_log_self (by decide) _
  have hn' : 4^n ≤ 4*N := by
    unfold n
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  calc
    _ ≤ mass b (4^n) := mass_mono b hN'.le
    _ ≤ _ := mass_upper ha hb hn
    _ ≤ 4*D*4^n := multiply_bounds (acc_bound _ D hd n) (hd (n+1))
    _ ≤ 4*D*(4*N) := Nat.mul_le_mul_left _ hn'
    _ = _ := by ring
