import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1

/-! Lower bound from the lower profile alone, by counting both orientations of each pair. -/

namespace EndpointLower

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

/-- The smaller endpoint determines the difference code. This map on ordered pairs
is recorded in both directions, so each difference contributes at most twice. -/
private theorem many_hits {A : Set ℕ}
    {b : ℕ → ℕ} (hb : ∀ i, 0 < i → ∀ x, b i = x+1 ↔ x ∈ A ∧ x+i ∈ A)
    {n k : ℕ} (hk : k ≤ n) (hc : 2 ≤ (cutoff A n).card) :
    (cutoff A k).card * (cutoff A n).card ≤ 4 * (hits b (4^n) k).card := by
  let X := cutoff A k
  let Y := cutoff A n
  let T := hits b (4^n) k
  let D := X.image fun x => (x,x)
  let F := T.image fun i => (b i - 1, b i - 1 + i)
  let G := T.image fun i => (b i - 1 + i, b i - 1)
  have present {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hlt : x < y)
      (hxk : x ≤ 4^k) (hyn : y ≤ 4^n) :
      y-x ∈ T ∧ b (y-x) = x+1 := by
    have e : b (y-x) = x+1 := (hb _ (by omega : 0 < y-x) x).mpr
      ⟨hx,by rwa [Nat.add_sub_of_le hlt.le]⟩
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, e⟩
  have sub : X ×ˢ Y ⊆ D ∪ F ∪ G := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hxa,_,hxk⟩ := mem_cutoff.mp hx
    obtain ⟨hya,_,hyn⟩ := mem_cutoff.mp hy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · obtain ⟨ht,he⟩ := present hxa hya hlt hxk hyn
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨_, ht, by simp [he, Nat.add_sub_of_le hlt.le]⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image.mpr ⟨x,hx,rfl⟩))))
    · have hxn := hxk.trans (Nat.pow_le_pow_right (by decide) hk)
      obtain ⟨ht,he⟩ := present hya hxa hgt (hgt.le.trans hxk) hxn
      exact mem_union.mpr (.inr (mem_image.mpr ⟨_, ht, by simp [he, Nat.add_sub_of_le hgt.le]⟩))
  have h1 := (card_le_card sub).trans (card_union_le (D ∪ F) G)
  rw [card_product] at h1
  have h2 := card_union_le D F
  have h3 : D.card ≤ X.card := card_image_le
  have h4 : F.card ≤ T.card := card_image_le
  have h5 : G.card ≤ T.card := card_image_le
  have h6 : X.card * 2 ≤ X.card * Y.card := Nat.mul_le_mul_left _ hc
  change X.card * Y.card ≤ 4 * T.card
  omega

/-- Weighted contributions from all applicable scales sum to at most twice
the integer square root. -/
private theorem tail_weight (n m : ℕ) (hm : m ≤ n) :
    (∑ k ∈ Icc m n, 2^(n-k) : ℕ) + 1 = 2 * 2^(n-m) := by
  induction n,hm using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have eq : (∑ k ∈ Icc m n, (2:ℕ)^(n+1-k)) =
        2 * ∑ k ∈ Icc m n, (2:ℕ)^(n-k) := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk => by
        have := (mem_Icc.mp hk).2
        rw [show n+1-k=n-k+1 by omega,pow_succ']
    rw [sum_Icc_succ_top (by omega),eq,Nat.sub_self,pow_zero,show n+1-m=n-m+1 by omega,
      pow_succ']
    omega

private theorem scales_le (b : ℕ → ℕ) (n J : ℕ) :
    (∑ k ∈ Icc J n, 2^(n-k) * (hits b (4^n) k).card) ≤ 2*mass b (4^(n+1)) := by
  let F (i k : ℕ) : ℕ := if i ∈ hits b (4^n) k then 2^(n-k) else 0
  have col (k : ℕ) : 2^(n-k) * (hits b (4^n) k).card =
      ∑ i ∈ Icc 1 (4^n), F i k := by
    have sub : hits b (4^n) k ⊆ Icc 1 (4^n) := filter_subset _ _
    unfold F
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, smul_eq_mul, mul_comm]
  have row (i : ℕ) : ∑ k ∈ Icc J n, F i k ≤ 2*Nat.sqrt (4^(n+1) / b i) := by
    let T := (Icc J n).filter fun k => i ∈ hits b (4^n) k
    unfold F
    rw [← sum_filter]
    change (∑ k ∈ T, 2^(n-k)) ≤ _
    rcases T.eq_empty_or_nonempty with he | ht
    · simp [he]
    let m := T.min' ht
    have hm : m ∈ T := min'_mem _ ht
    obtain ⟨hmem,hi⟩ := mem_filter.mp hm
    have hmn := (mem_Icc.mp hmem).2
    obtain ⟨_,hb,hb'⟩ := mem_filter.mp hi
    have sub : T ⊆ Icc m n := by
      intro k hk
      exact mem_Icc.mpr ⟨min'_le _ _ hk, (mem_Icc.mp (mem_filter.mp hk).1).2⟩
    have low : 2^(n-m) ≤ Nat.sqrt (4^(n+1)/b i) := by
      rw [Nat.le_sqrt', ← four_sq, Nat.le_div_iff_mul_le hb]
      calc
        _ ≤ 4^(n-m) * 4^(m+1) := Nat.mul_le_mul_left _ (by
          rw [pow_succ]
          have : 0 < (4:ℕ)^m := by positivity
          omega)
        _ = _ := by rw [← pow_add,show n-m+(m+1)=n+1 by omega]
    apply (sum_le_sum_of_subset sub).trans
    have := tail_weight n m hmn
    omega
  simp_rw [col]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ Icc 1 (4^n), 2 * Nat.sqrt (4^(n+1) / b i) := sum_le_sum fun i _ => row i
    _ ≤ _ := by
      unfold mass
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset
        (Icc_subset_Icc le_rfl (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))))

private theorem lift_lower {A : Set ℕ} {d J : ℕ}
    (h : ∀ j ≥ J, 2^j < d * (A ∩ Set.Icc 1 (2^j)).ncard ^ 2 * j)
    (k : ℕ) (hk : J ≤ k) : 4^k < 2*k*d*(cutoff A k).card^2 := by
  have hh := h (2*k) (by omega)
  rw [← cutoff_card, pow_mul] at hh
  calc
    _ < _ := hh
    _ = _ := by ring

private theorem enough {n d c : ℕ} (hn : 2*d ≤ n)
    (h : 4^n < 2*n*d*c^2) : 2 ≤ c := by
  by_contra! bad
  have hc : c^2 ≤ 1 := by interval_cases c <;> decide
  have hpow : n < 2^n := Nat.lt_two_pow_self
  have hsq : n^2 ≤ 4^n := by rw [four_sq]; exact Nat.pow_le_pow_left hpow.le _
  have h1 : 2*n*d*c^2 ≤ 2*n*d := by
    simpa using Nat.mul_le_mul_left (2*n*d) hc
  have h2 : 2*n*d ≤ n^2 := by nlinarith only [Nat.mul_le_mul_left n hn]
  omega

private theorem one_scale {d n k x y : ℕ} (hk : k ≤ n)
    (hx : 4^k < 2*k*d*x^2) (hy : 4^n < 2*n*d*y^2) :
    4^n ≤ 2*n*d * (2^(n-k)*(x*y)) := by
  have hu : 4^n ≤ 2*n*d*(2^(n-k)*x)^2 := calc
    _ = 4^(n-k)*4^k := by rw [← pow_add, Nat.sub_add_cancel hk]
    _ ≤ 4^(n-k)*(2*n*d*x^2) := Nat.mul_le_mul_left _ (hx.le.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))))
    _ = _ := by rw [four_sq (n-k)]; ring
  apply Nat.mul_self_le_mul_self_iff.mp
  exact (Nat.mul_le_mul hu hy.le).trans_eq (by ring)

private theorem discrete_lower {A : Set ℕ} {d J : ℕ}
    (h : ∀ j ≥ J, 2^j < d * (A ∩ Set.Icc 1 (2^j)).ncard ^ 2 * j)
    {b : ℕ → ℕ} (hb : ∀ i, 0 < i → ∀ x, b i = x+1 ↔ x ∈ A ∧ x+i ∈ A)
    {n : ℕ} (hn : 0 < n) (hj : 2*J ≤ n) (hd : 2*d ≤ n) :
    4^n ≤ 32*d * mass b (4^(n+1)) := by
  have big := lift_lower h n (by omega)
  have many := enough hd big
  have point (k : ℕ) (hk : k ∈ Icc J n) :
      4^n ≤ 8*n*d * (2^(n-k) * (hits b (4^n) k).card) := by
    obtain ⟨hjk,hkn⟩ := mem_Icc.mp hk
    calc
      _ ≤ 2*n*d * (2^(n-k) * ((cutoff A k).card * (cutoff A n).card)) :=
        one_scale hkn (lift_lower h k hjk) big
      _ ≤ 2*n*d * (2^(n-k) * (4*(hits b (4^n) k).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (many_hits hb hkn many))
      _ = _ := by ring
  have ht := sum_le_sum point
  rw [sum_const, smul_eq_mul, ← mul_sum] at ht
  have hlen : n ≤ 2*(Icc J n).card := by rw [Nat.card_Icc]; omega
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ 2*(Icc J n).card * 4^n := Nat.mul_le_mul_right _ hlen
    _ = 2*((Icc J n).card*4^n) := mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left 2 ht
    _ ≤ 2*(8*n*d*(2*mass b (4^(n+1)))) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (scales_le b n J))
    _ = _ := by ring

end EndpointLower

open EndpointLower

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1.H2 := by
  intro A _ _ d _ J h _ b hb
  let t := 2*J + 2*d + 2
  refine ⟨512*d, 4^t, ?_⟩
  intro N hN
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hlog : t ≤ Nat.log 4 N := (Nat.le_log_iff_pow_le (by decide) hpos.ne').mpr hN
  let n := Nat.log 4 N - 1
  have he : n+1 = Nat.log 4 N := by unfold t at hlog; unfold n; omega
  have hl : 4^(n+1) ≤ N := he.symm ▸ Nat.pow_log_le_self 4 hpos.ne'
  have hu : N < 4^(n+1+1) := by rw [he]; exact Nat.lt_pow_succ_log_self (by decide) N
  unfold t at hlog
  have h₁ : 4^n ≤ 32*d*mass b (4^(n+1)) :=
    discrete_lower h hb (by omega) (by omega) (by omega)
  change N ≤ 512*d*mass b N
  calc
    _ ≤ 4^(n+1+1) := hu.le
    _ = 16*4^n := by rw [pow_succ, pow_succ]; ring
    _ ≤ 16*(32*d*mass b (4^(n+1))) := Nat.mul_le_mul_left _ h₁
    _ ≤ 16*(32*d*mass b N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (mass_mono b hl))
    _ = _ := by ring
