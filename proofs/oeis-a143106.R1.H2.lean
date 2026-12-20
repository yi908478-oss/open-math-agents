import OMAReductions.R_oeis_a143106_R1

/-
No mixing on the two D'Angelo–Kos–Riehl supports.

The setting and the Lucas recurrence come from the merged reduction
oeis-a143106.R1. See also Lebl and Lichtblau, arXiv 0808.0284, for
sharp polynomials constant on a line.

Lift the two groups of mixed terms to homogeneous degree 2k+1. On
x+y+z = 0 each group is invariant under one transposition, and their
sum is symmetric. This forces each group to be symmetric.

At x = 1, y = t the grouped coefficient sums are determined by the
Lucas polynomial evaluated at t(1+t). All k sums are positive, so the
support count gives exactly one choice per index. In the group missing
index 1, the lowest powers at the two ends must agree in both degree and
coefficient. Strict binomial comparison leaves only a diagonal monomial.

The argument proves H2 only. H1 is a separate question.
-/

noncomputable section

namespace NoMix20

open Finset Polynomial

private def weight (d i : ℕ) : ℕ :=
  (d - i).choose i + (d - i - 1).choose (i - 1)

def cost (k i : ℕ) : ℝ := (weight (2 * k + 1) i : ℝ)

private def fibP : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | n + 2 => fibP (n + 1) + X * fibP n

private theorem fibP_coeff (n : ℕ) : ∀ i : ℕ,
    (fibP n).coeff i = ((n - i).choose i : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro i
    cases i <;> simp [fibP, coeff_one]
  | one =>
    intro i
    cases i with
    | zero => simp [fibP]
    | succ i =>
      rw [show 1 - i.succ = 0 by omega]
      simp [fibP, coeff_one]
  | more n h₀ h₁ =>
    intro i
    cases i with
    | zero => rw [fibP, coeff_add, coeff_X_mul_zero, h₁]; simp
    | succ i =>
      rw [fibP, coeff_add, coeff_X_mul, h₁, h₀]
      by_cases hi : i ≤ n
      · rw [show n + 1 - i.succ = n - i by omega,
          show n + 2 - i.succ = (n - i).succ by omega, Nat.choose_succ_succ,
          Nat.cast_add, add_comm]
      · rw [show n + 1 - i.succ = 0 by omega, show n + 2 - i.succ = 0 by omega,
          show n - i = 0 by omega, Nat.choose_eq_zero_of_lt (show 0 < i by omega)]
        simp

-- The index is shifted by two to avoid exceptional initial coefficients.
private def lucP (n : ℕ) : ℝ[X] := fibP (n + 2) + X * fibP n

private theorem lucP_step (n : ℕ) : lucP (n + 2) = lucP (n + 1) + X * lucP n := by
  have recF (m : ℕ) : fibP (m + 2) = fibP (m + 1) + X * fibP m := by rw [fibP]
  unfold lucP
  rw [recF (n + 2), recF n]
  ring

private theorem lucP_eval (t : ℝ) (n : ℕ) :
    (lucP n).eval (t * (1 + t)) = (1 + t) ^ (n + 2) + (-t) ^ (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucP, fibP]; ring
  | one => simp [lucP, fibP]; ring
  | more n h₀ h₁ =>
    rw [lucP_step, eval_add, eval_mul, eval_X, h₁, h₀]
    ring

private theorem lucP_coeff (n i : ℕ) (hi : i ≠ 0) :
    (lucP n).coeff i = (weight (n + 2) i : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [lucP, coeff_add, coeff_X_mul, fibP_coeff, fibP_coeff, weight, Nat.cast_add,
    show n + 2 - j.succ - 1 = n - j by omega, Nat.succ_sub_one]

theorem coeffs (k : ℕ) (w : ℕ → ℝ)
    (h : ∀ t : ℝ, (∑ i ∈ Icc 1 k, w i * (t * (1+t))^i) =
      (1+t)^(2*k+1) - t^(2*k+1) - 1) :
    ∀ i ∈ Icc 1 k, w i = cost k i := by
  intro i hi
  obtain ⟨hil, hik⟩ := mem_Icc.mp hi
  have hi0 : i ≠ 0 := by omega
  let n := 2 * k - 1
  have hd : n + 2 = 2 * k + 1 := by dsimp [n]; omega
  let f : ℕ → ℝ := fun r => (r : ℝ) * (1 + (r : ℝ))
  have hf : StrictMono f := by
    intro a b hab
    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    dsimp [f]
    nlinarith [mul_nonneg (show 0 ≤ (a : ℝ) + b by positivity) (sub_nonneg.mpr hlt.le)]
  have he : (∑ j ∈ Icc 1 k, C (w j) * X^j : ℝ[X]) = lucP n - 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective hf.injective).mono
    rintro _ ⟨r, rfl⟩
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, f, eval_finsetSum, eval_mul, eval_C, eval_X_pow,
      eval_sub, eval_one, lucP_eval, hd, hodd.neg_pow, h]
    ring
  have he' := congrArg (fun p : ℝ[X] => p.coeff i) he
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, hi, coeff_one, hi0,
    lucP_coeff n i hi0, hd, cost] using he'

theorem cost_pos (k i : ℕ) (hi : i ∈ Icc 1 k) : 0 < cost k i := by
  obtain ⟨_, hik⟩ := mem_Icc.mp hi
  have h : 0 < weight (2 * k + 1) i :=
    Nat.add_pos_left (Nat.choose_pos (show i ≤ 2 * k + 1 - i by omega)) _
  unfold cost
  exact_mod_cast h

private theorem weight_mul {d i : ℕ} (hi : 0 < i) (hid : i < d) :
    weight d i * i = (d - i - 1).choose (i - 1) * d := by
  have e := Nat.add_one_mul_choose_eq (d - i - 1) (i - 1)
  rw [show d - i - 1 + 1 = d - i by omega, show i - 1 + 1 = i by omega] at e
  rw [weight, Nat.add_mul, ← e, Nat.mul_comm (d - i), ← Nat.mul_add,
    Nat.sub_add_cancel hid.le]

theorem cost_gt (k j h : ℕ) (hj : 2 ≤ j) (jh : j < h) (hk : h ≤ k)
    (eq : 2*k+1 = j+2*h) : cost k h < cost k j := by
  let d := 2 * k + 1
  have hd : d = j + 2 * h := eq
  have hhd : h < d := lt_of_le_of_lt hk (by omega)
  have hc : (j + h - 1).choose j * j = (j + h - 1).choose (j - 1) * h := by
    have v := Nat.choose_succ_right_eq (j + h - 1) (j - 1)
    rw [show j - 1 + 1 = j by omega, show j + h - 1 - (j - 1) = h by omega] at v
    exact v
  have hh : weight d h * j = (j + h - 1).choose (j - 1) * d := by
    apply mul_right_cancel₀ (show h ≠ 0 by omega)
    rw [mul_right_comm (weight d h) j h, weight_mul (by omega) hhd,
      show d - h - 1 = j + h - 1 by omega,
      Nat.choose_symm_of_eq_add (show j + h - 1 = h - 1 + j by omega),
      mul_right_comm _ d j, hc, mul_right_comm _ h d]
  have strict : (j + h - 1).choose (j - 1) < (d - j - 1).choose (j - 1) := by
    refine lt_of_lt_of_le ?_ (Nat.choose_le_choose (j - 1)
      (show j + h - 1 + 1 ≤ d - j - 1 by omega))
    rw [Nat.choose_succ_left _ _ (by omega)]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  have hw : weight d h < weight d j := by
    apply Nat.lt_of_mul_lt_mul_right (a := j)
    rw [hh, weight_mul (by omega) (by omega)]
    exact Nat.mul_lt_mul_of_pos_right strict (by omega)
  unfold cost
  exact_mod_cast hw

end NoMix20

end

namespace NoMix20
open Finset
noncomputable section

def part (k : ℕ) (w : ℕ → ℝ) (x y : ℝ) :=
  ∑ i ∈ Icc 1 k, w i * x^(2*k+1-2*i) * y^i

def Symm (k : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, (∑ i ∈ Icc 1 k, w i * t^i * (1+t)^i) =
    ∑ i ∈ Icc 1 k, w i * t^(2*k+1-2*i) * (1+t)^i

private def lifted (k : ℕ) (w : ℕ → ℝ) (x y : ℝ) : ℝ :=
  part k w x (y * (x+y))

private theorem scalePart (k : ℕ) (w : ℕ → ℝ) (x y s : ℝ) (hs : s ≠ 0) :
    part k w (x/s) (y/s) * s^(2*k+1) = part k w x (y*s) := by
  unfold part
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have ik := (mem_Icc.mp hi).2
  have ex : s^(2*k+1) = s^(2*k+1-2*i) * s^i * s^i := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [ex, mul_pow]
  calc
    _ = w i * ((x/s)^(2*k+1-2*i) * s^(2*k+1-2*i)) *
        (((y/s)^i * s^i) * s^i) := by ac_rfl
    _ = _ := by rw [← mul_pow, div_mul_cancel₀ x hs, ← mul_pow, div_mul_cancel₀ y hs]

private theorem partAtZero (k : ℕ) (w : ℕ → ℝ) (x : ℝ) : part k w x 0 = 0 := by
  unfold part
  refine sum_eq_zero ?_
  intro i hi
  have ip := (mem_Icc.mp hi).1
  rw [zero_pow (by omega : i ≠ 0), mul_zero]

private theorem homogenize (k : ℕ) (u v : ℕ → ℝ)
    (he : ∀ t : ℝ, t^(2*k+1) + (1-t)^(2*k+1) + part k u t (1-t) +
      part k v (1-t) t = 1) (x y : ℝ) :
    lifted k u x y + lifted k v y x = (x+y)^(2*k+1) - x^(2*k+1) - y^(2*k+1) := by
  unfold lifted
  rw [add_comm y x]
  by_cases h : x+y = 0
  · have hy : y = -x := by linarith
    rw [h, mul_zero, mul_zero, partAtZero, partAtZero, hy, Odd.neg_pow ⟨k, rfl⟩,
      zero_pow (by omega : 2*k+1 ≠ 0)]
    ring
  · have sub : 1 - x/(x+y) = y/(x+y) := by
      field_simp; ring
    have e := congrArg (fun z : ℝ => z * (x+y)^(2*k+1)) (he (x/(x+y)))
    rw [sub, add_mul, add_mul, add_mul, ← mul_pow, div_mul_cancel₀ x h,
      ← mul_pow, div_mul_cancel₀ y h, scalePart k u x y _ h,
      scalePart k v y x _ h, one_mul] at e
    linarith only [e]

-- The second variable of each lifted summand can be exchanged with the
-- third coordinate of a triple of sum zero.
private theorem swapLast (k : ℕ) (w : ℕ → ℝ) (x y z : ℝ) (hz : x+y+z = 0) :
    lifted k w x y = lifted k w x z := by
  have e : y * (x+y) = z * (x+z) := by
    rw [show z = -(x+y) by linarith]
    ring
  unfold lifted
  rw [e]

theorem decomp (k : ℕ) (u v : ℕ → ℝ)
    (he : ∀ t : ℝ, t^(2*k+1) + (1-t)^(2*k+1) + part k u t (1-t) +
      part k v (1-t) t = 1) :
    Symm k u ∧ Symm k v ∧ ∀ t : ℝ,
      (∑ i ∈ Icc 1 k, (u i+v i) * (t * (1+t))^i) = (1+t)^(2*k+1) - t^(2*k+1) - 1 := by
  have hom := homogenize k u v he
  have triple (x y z : ℝ) (hz : x+y+z = 0) :
      lifted k u x y + lifted k v y x = -z^(2*k+1) - x^(2*k+1) - y^(2*k+1) := by
    rw [hom, show x+y = -z by linarith, Odd.neg_pow ⟨k, rfl⟩]
  -- Comparing the two sums exchanges the first coordinate as well.
  have swapFirst (x y z : ℝ) (hz : x+y+z = 0) : lifted k u x y = lifted k u z y := by
    have a := triple x y z hz
    have b := triple z y x (by linarith only [hz])
    rw [swapLast k v y x z (by linarith only [hz])] at a
    linarith only [a, b]
  have su (x y : ℝ) : lifted k u x y = lifted k u y x := by
    let z := -(x+y)
    have hz : x+y+z = 0 := add_neg_cancel _
    calc
      _ = lifted k u z y := swapFirst x y z hz
      _ = lifted k u z x := swapLast k u z y x (by linarith only [hz])
      _ = _ := swapFirst z x y (by linarith only [hz])
  have sv (x y : ℝ) : lifted k v x y = lifted k v y x := by
    have a := hom x y
    have b := hom y x
    rw [su y x, add_comm y x] at b
    linarith only [a, b]
  have spec (w : ℕ → ℝ) (sw : ∀ x y : ℝ, lifted k w x y = lifted k w y x) :
      Symm k w := by
    intro t
    simpa only [lifted, part, one_pow, one_mul, mul_one, add_comm t (1 : ℝ),
      mul_pow, mul_assoc] using sw 1 t
  refine ⟨spec u su, spec v sv, ?_⟩
  intro t
  have a := hom 1 t
  rw [sv t 1, one_pow] at a
  calc
    _ = lifted k u 1 t + lifted k v 1 t := by
      simp only [lifted, part, one_pow, mul_one, add_mul, sum_add_distrib]
    _ = _ := by linarith only [a]

-- Shift down the common power. Natural subtraction is harmless on terms
-- with zero coefficient, and the nonzero terms all have exponent at least m.
private def shiftSum (k : ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 k, w i * t^(e i - m) * (1+t)^i

private theorem shiftContinuous (k : ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    Continuous (shiftSum k w e m) := by
  unfold shiftSum
  apply continuous_finsetSum
  intro i _
  fun_prop

private theorem shiftFactor (k : ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ)
    (lo : ∀ i ∈ Icc 1 k, w i ≠ 0 → m ≤ e i) (t : ℝ) :
    t^m * shiftSum k w e m t = ∑ i ∈ Icc 1 k, w i * t^(e i) * (1+t)^i := by
  unfold shiftSum
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  by_cases h : w i = 0
  · simp [h]
  calc
    _ = w i * (t^m * t^(e i - m)) * (1+t)^i := by ac_rfl
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (lo i hi h)]

private theorem shiftZero (k : ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ) (m a : ℕ)
    (ha : a ∈ Icc 1 k) (strict : ∀ i ∈ Icc 1 k, i ≠ a → w i ≠ 0 → m < e i) :
    shiftSum k w e m 0 = w a * (0 : ℝ)^(e a - m) := by
  unfold shiftSum
  rw [sum_eq_single_of_mem a ha]
  · simp
  · intro i hi ne
    by_cases h : w i = 0
    · simp [h]
    have hlt := strict i hi ne h
    simp [zero_pow (by omega : e i - m ≠ 0)]

theorem extreme (k : ℕ) (w : ℕ → ℝ) (hs : Symm k w) (j h : ℕ)
    (jm : j ∈ Icc 1 k) (hm : h ∈ Icc 1 k) (jne : w j ≠ 0) (hne : w h ≠ 0)
    (spanw : ∀ i ∈ Icc 1 k, w i ≠ 0 → j ≤ i ∧ i ≤ h) :
    2*k+1 = j + 2*h ∧ w j = w h := by
  let r (i : ℕ) := 2*k+1-2*i
  let m := min j (r h)
  have mj : m ≤ j := min_le_left _ _
  have mh : m ≤ r h := min_le_right _ _
  have hk := (mem_Icc.mp hm).2
  have loL (i : ℕ) (hi : i ∈ Icc 1 k) (ne : w i ≠ 0) : m ≤ id i :=
    mj.trans (spanw i hi ne).1
  have loR (i : ℕ) (hi : i ∈ Icc 1 k) (ne : w i ≠ 0) : m ≤ r i := by
    have ih := (spanw i hi ne).2
    unfold r at mh ⊢
    omega
  -- Equality off zero extends to zero by continuity of finite sums.
  have eq : shiftSum k w id m = shiftSum k w r m := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ))
      (shiftContinuous k w id m) (shiftContinuous k w r m) ?_
    intro t ht
    have ne : t ≠ 0 := ht
    apply mul_left_cancel₀ (pow_ne_zero m ne)
    rw [shiftFactor k w id m loL, shiftFactor k w r m loR]
    exact hs t
  have zl := shiftZero k w id m j jm (by
    intro i hi ij ne
    have ji := (spanw i hi ne).1
    change m < i
    omega)
  have zr := shiftZero k w r m h hm (by
    intro i hi ih ne
    have ih' := (spanw i hi ne).2
    unfold r at mh ⊢
    omega)
  have lead := zl.symm.trans ((congrFun eq 0).trans zr)
  change w j * (0 : ℝ)^(j-m) = w h * (0 : ℝ)^(r h-m) at lead
  rcases lt_trichotomy j (r h) with lt | same | gt
  · have em : m = j := min_eq_left lt.le
    rw [em, zero_pow (by omega : r h - j ≠ 0)] at lead
    exact (jne (by simpa using lead)).elim
  · have em : m = j := min_eq_left same.le
    refine ⟨?_, ?_⟩
    · unfold r at same
      omega
    · simpa [em, ← same] using lead
  · have em : m = r h := min_eq_right gt.le
    rw [em, zero_pow (by omega : j - r h ≠ 0)] at lead
    exact (hne (by simpa using lead.symm)).elim

end
end NoMix20

namespace NoMix20
open Finset

def Once (k : ℕ) (u v : ℕ → ℝ) : Prop :=
  ∀ i ∈ Icc 1 k, u i = 0 ∨ v i = 0

-- A branch missing index 1 can contribute only the diagonal monomial.
private theorem diagonalOnly (k : ℕ) (w : ℕ → ℝ) (sw : Symm k w)
    (first : 1 ∈ Icc 1 k → w 1 = 0)
    (values : ∀ i ∈ Icc 1 k, w i ≠ 0 → w i = cost k i) :
    ∀ i ∈ Icc 1 k, w i ≠ 0 → 2*k+1 = 3*i := by
  classical
  intro i hi ne
  let S := (Icc 1 k).filter fun a => w a ≠ 0
  have si : i ∈ S := mem_filter.mpr ⟨hi, ne⟩
  have sn : S.Nonempty := ⟨i, si⟩
  let j := S.min' sn
  let h := S.max' sn
  have sj : j ∈ S := min'_mem S sn
  have sh : h ∈ S := max'_mem S sn
  obtain ⟨jm, jne⟩ := mem_filter.mp sj
  obtain ⟨hm, hne⟩ := mem_filter.mp sh
  have spanw (a : ℕ) (ha : a ∈ Icc 1 k) (na : w a ≠ 0) : j ≤ a ∧ a ≤ h := by
    have sa : a ∈ S := mem_filter.mpr ⟨ha, na⟩
    exact ⟨min'_le S a sa, le_max' S a sa⟩
  obtain ⟨degree, equal⟩ := extreme k w sw j h jm hm jne hne spanw
  have j2 : 2 ≤ j := by
    have j1 := (mem_Icc.mp jm).1
    have nj : j ≠ 1 := by
      intro e
      apply jne
      rw [e]
      exact first (e ▸ jm)
    omega
  have noGap : ¬ j < h := by
    intro gap
    have lt := cost_gt k j h j2 gap (mem_Icc.mp hm).2 degree
    rw [values j jm jne, values h hm hne] at equal
    exact (ne_of_lt lt) equal.symm
  have bounds := spanw i hi ne
  omega

theorem orientation (k : ℕ) (u v : ℕ → ℝ) (su : Symm k u) (sv : Symm k v)
    (sum : ∀ i ∈ Icc 1 k, u i + v i = cost k i) (once : Once k u v) :
    (∀ i ∈ Icc 1 k, v i ≠ 0 → 2*k+1 = 3*i) ∨
    (∀ i ∈ Icc 1 k, u i ≠ 0 → 2*k+1 = 3*i) := by
  by_cases hv : v 1 = 0
  · left
    refine diagonalOnly k v sv (fun _ => hv) ?_
    intro i hi ne
    have s := sum i hi
    rw [(once i hi).resolve_right ne, zero_add] at s
    exact s
  · right
    refine diagonalOnly k u su (fun h => (once 1 h).resolve_right hv) ?_
    intro i hi ne
    have s := sum i hi
    rw [(once i hi).resolve_left ne, add_zero] at s
    exact s

end NoMix20

namespace NoMix20

open Finset MvPolynomial
noncomputable section

private abbrev Exps := Fin 2 →₀ ℕ
private abbrev Poly := MvPolynomial (Fin 2) ℝ
private def indexOf (a b : ℕ) : Exps :=
  Finsupp.single 0 a + Finsupp.single 1 b

private theorem firstOf (a b : ℕ) : indexOf a b 0 = a := by simp [indexOf]
private theorem secondOf (a b : ℕ) : indexOf a b 1 = b := by simp [indexOf]
private theorem reconstruct (m : Exps) : indexOf (m 0) (m 1) = m := by
  ext z
  fin_cases z
  · exact firstOf _ _
  · exact secondOf _ _

private theorem eqOf {a b c d : ℕ} (h : indexOf a b = indexOf c d) :
    a = c ∧ b = d := by
  exact ⟨by simpa only [firstOf] using congrArg (fun f => f 0) h,
    by simpa only [secondOf] using congrArg (fun f => f 1) h⟩

private def aRow (k i : ℕ) := indexOf (2*k+1-2*i) i
private def bRow (k i : ℕ) := indexOf i (2*k+1-2*i)
private def aVal (k : ℕ) (p : Poly) (i : ℕ) := p.coeff (aRow k i)
private def bVal (k : ℕ) (p : Poly) (i : ℕ) :=
  if 2*k+1 ≠ 3*i then p.coeff (bRow k i) else 0

private def UnionSupport (k : ℕ) (p : Poly) : Prop :=
  ∀ m ∈ p.support,
    (m 0 + 2 * m 1 = 2*k+1 ∨ (m 0 = 0 ∧ m 1 = 2*k+1)) ∨
    (2 * m 0 + m 1 = 2*k+1 ∨ (m 0 = 2*k+1 ∧ m 1 = 0))

-- Put the possible diagonal monomial in the first row only.
private theorem classify (k : ℕ) (p : Poly) (hs : UnionSupport k p)
    (m : Exps) (hm : m ∈ p.support) :
    m = indexOf (2*k+1) 0 ∨ m = indexOf 0 (2*k+1) ∨
    (∃ i ∈ Icc 1 k, aRow k i = m) ∨ (∃ i ∈ Icc 1 k, 2*k+1 ≠ 3*i ∧ bRow k i = m) := by
  have h := hs m hm
  by_cases hx : m 1 = 0
  · left
    rw [← show m 0 = 2*k+1 by omega, ← hx]
    exact (reconstruct _).symm
  by_cases hy : m 0 = 0
  · right; left
    rw [← show m 1 = 2*k+1 by omega, ← hy]
    exact (reconstruct _).symm
  right; right
  by_cases ha : m 0 + 2*m 1 = 2*k+1
  · left
    refine ⟨m 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    unfold aRow
    rw [show 2*k+1-2*m 1 = m 0 by omega, reconstruct]
  · right
    refine ⟨m 0, mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
    unfold bRow
    rw [show 2*k+1-2*m 0 = m 1 by omega, reconstruct]

private theorem separate (k : ℕ) (p : Poly) (hs : UnionSupport k p)
    {R : Type} [AddCommMonoid R] (f : ℝ → ℕ → ℕ → R) (hz : ∀ a b, f 0 a b = 0) :
    (∑ m ∈ p.support, f (p.coeff m) (m 0) (m 1)) =
      f (p.coeff (indexOf (2*k+1) 0)) (2*k+1) 0 +
      f (p.coeff (indexOf 0 (2*k+1))) 0 (2*k+1) +
      (∑ i ∈ Icc 1 k, f (aVal k p i) (2*k+1-2*i) i) +
      ∑ i ∈ Icc 1 k, f (bVal k p i) i (2*k+1-2*i) := by
  let I := Icc 1 k
  let J := I.filter fun i => 2*k+1 ≠ 3*i
  let S := (I.image (aRow k)) ∪ (J.image (bRow k))
  let X := indexOf (2*k+1) 0
  let Y := indexOf 0 (2*k+1)
  let F := fun m : Exps => f (p.coeff m) (m 0) (m 1)
  have sub : p.support ⊆ insert X (insert Y S) := by
    intro m hm
    rw [mem_insert, mem_insert, mem_union]
    rcases classify k p hs m hm with e | e | ⟨i,hi,e⟩ | ⟨i,hi,ne,e⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl (mem_image.mpr ⟨i,hi,e⟩)))
    · exact .inr (.inr (.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ne⟩,e⟩)))
  have pos (m : Exps) (hm : m ∈ S) : 1 ≤ m 0 ∧ 1 ≤ m 1 := by
    rcases mem_union.mp hm with ha|hb
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have h := mem_Icc.mp hi
      rw [aRow, firstOf, secondOf]
      omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      have h := mem_Icc.mp (mem_filter.mp hi).1
      rw [bRow, firstOf, secondOf]
      omega
  have yout : Y ∉ S := by
    intro h
    have hy := (pos Y h).1
    rw [show Y 0 = 0 from firstOf _ _] at hy
    omega
  have xout : X ∉ insert Y S := by
    intro h
    rcases mem_insert.mp h with eq | h
    · have := eqOf eq
      omega
    · have hx := (pos X h).2
      rw [show X 1 = 0 from secondOf _ _] at hx
      omega
  have dis : Disjoint (I.image (aRow k)) (J.image (bRow k)) := by
    apply disjoint_left.mpr
    intro m ma mb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ma
    obtain ⟨j,hj,e⟩ := mem_image.mp mb
    have ai := mem_Icc.mp hi
    obtain ⟨hj',ne⟩ := mem_filter.mp hj
    have bj := mem_Icc.mp hj'
    have h := eqOf e
    omega
  have injA : Set.InjOn (aRow k) I := by
    intro i _ j _ e
    exact (eqOf e).2
  have injB : Set.InjOn (bRow k) J := by
    intro i _ j _ e
    exact (eqOf e).1
  have sv : (∑ i ∈ J, F (bRow k i)) = ∑ i ∈ Icc 1 k, f (bVal k p i) i (2*k+1-2*i) := by
    unfold J
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases ne : 2*k+1 ≠ 3*i
    · simp only [if_pos ne, bVal, F, bRow, firstOf, secondOf]
    · simp only [if_neg ne, bVal, hz]
  have expn := sum_subset (f := F) sub (fun m _ hn => by
    unfold F
    rw [MvPolynomial.notMem_support_iff.mp hn, hz])
  change (∑ m ∈ p.support, F m) = _
  rw [expn, sum_insert xout, sum_insert yout, show S = I.image (aRow k) ∪ J.image (bRow k) from rfl,
    sum_union dis, sum_image injA, sum_image injB, sv]
  simp only [X, Y, I, F, aVal, aRow, firstOf, secondOf, add_assoc]

private theorem partLeft (k : ℕ) (w : ℕ → ℝ) (y : ℝ) : part k w 0 y = 0 := by
  apply sum_eq_zero
  intro i hi
  have b := (mem_Icc.mp hi).2
  simp [zero_pow (show 2*k+1-2*i ≠ 0 by omega)]

private theorem partRight (k : ℕ) (w : ℕ → ℝ) (x : ℝ) : part k w x 0 = 0 := by
  apply sum_eq_zero
  intro i hi
  have b := (mem_Icc.mp hi).1
  simp [zero_pow (show i ≠ 0 by omega)]

private theorem evalAs (k : ℕ) (p : Poly) (hs : UnionSupport k p)
    (he : ∀ t : ℝ, MvPolynomial.eval ![t, 1-t] p = 1) (t : ℝ) :
    p.coeff (indexOf (2*k+1) 0) * t^(2*k+1) +
    p.coeff (indexOf 0 (2*k+1)) * (1-t)^(2*k+1) +
    part k (aVal k p) t (1-t) + part k (bVal k p) (1-t) t = 1 := by
  have a := he t
  conv_lhs at a => rw [← MvPolynomial.support_sum_monomial_coeff p]
  simp only [map_sum, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at a
  have expn := separate k p hs (fun z i j => z * (t^i * (1-t)^j)) (by simp)
  rw [expn] at a
  have e : (∑ i ∈ Icc 1 k, bVal k p i * (t^i * (1-t)^(2*k+1-2*i))) =
      part k (bVal k p) (1-t) t := by
    refine sum_congr rfl ?_
    intro i _
    ring
  rw [e] at a
  simpa only [part, pow_zero, mul_one, one_mul, mul_assoc] using a

private def wt (x : ℝ) : ℕ := if x = 0 then 0 else 1

private theorem onceOf (k : ℕ) (p : Poly) (hs : UnionSupport k p) (hc : p.support.card = k+2)
    (x : p.coeff (indexOf (2*k+1) 0) = 1) (y : p.coeff (indexOf 0 (2*k+1)) = 1)
    (s : ∀ i ∈ Icc 1 k, aVal k p i + bVal k p i = cost k i) :
    Once k (aVal k p) (bVal k p) := by
  have h := separate k p hs (fun z _ _ => wt z) (by simp [wt])
  have ones : (∑ m ∈ p.support, wt (p.coeff m)) = ∑ _m ∈ p.support, (1 : ℕ) := by
    apply sum_congr rfl
    intro m hm
    exact if_neg (MvPolynomial.mem_support_iff.mp hm)
  rw [ones, x, y, show wt 1 = 1 by simp [wt]] at h
  simp only [sum_const, smul_eq_mul, mul_one, hc] at h
  have ge : ∀ i ∈ Icc 1 k, 1 ≤ wt (aVal k p i) + wt (bVal k p i) := by
    intro i hi
    have a := s i hi
    have b := cost_pos k i hi
    by_cases u : aVal k p i = 0
    · have nv : bVal k p i ≠ 0 := by linarith
      simp [wt, u, nv]
    · exact Nat.le_add_right_of_le (show 1 ≤ wt (aVal k p i) by simp [wt, u])
  have equal : ∀ i ∈ Icc 1 k, 1 = wt (aVal k p i) + wt (bVal k p i) := by
    apply (sum_eq_sum_iff_of_le ge).mp
    rw [sum_add_distrib]
    simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
    omega
  intro i hi
  by_cases ha : aVal k p i = 0
  · exact .inl ha
  right
  by_contra hb
  have val := equal i hi
  simp [wt, ha, hb] at val

private theorem conclude (k : ℕ) (p : Poly) (hs : UnionSupport k p)
    (sides : (∀ i ∈ Icc 1 k, bVal k p i ≠ 0 → 2*k+1 = 3*i) ∨
             (∀ i ∈ Icc 1 k, aVal k p i ≠ 0 → 2*k+1 = 3*i)) :
    (∀ m ∈ p.support, m 0 + 2*m 1 = 2*k+1 ∨ (m 0 = 0 ∧ m 1 = 2*k+1)) ∨
    (∀ m ∈ p.support, 2*m 0 + m 1 = 2*k+1 ∨ (m 0 = 2*k+1 ∧ m 1 = 0)) := by
  rcases sides with leftOnly|rightOnly
  · left
    intro m hm
    rcases classify k p hs m hm with rfl | rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,ne,rfl⟩
    · rw [firstOf, secondOf]; omega
    · rw [firstOf, secondOf]; omega
    · have := mem_Icc.mp hi
      rw [aRow, firstOf, secondOf]
      omega
    · have h : bVal k p i ≠ 0 := by
        rw [bVal, if_pos ne]
        exact MvPolynomial.mem_support_iff.mp hm
      exact (ne (leftOnly i hi h)).elim
  · right
    intro m hm
    rcases classify k p hs m hm with rfl | rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,ne,rfl⟩
    · rw [firstOf, secondOf]; omega
    · rw [firstOf, secondOf]; omega
    · have h : aVal k p i ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have := rightOnly i hi h
      rw [aRow, firstOf, secondOf]
      omega
    · have := mem_Icc.mp hi
      rw [bRow, firstOf, secondOf]
      omega

theorem noMix : OMA.R_oeis_a143106_R1.H2 := by
  intro k p hp hs
  obtain ⟨_, _, card, ev⟩ := hp
  have e := evalAs k p hs ev
  have pos : 2*k+1 ≠ 0 := by omega
  have x : p.coeff (indexOf (2*k+1) 0) = 1 := by
    simpa only [sub_self, zero_pow pos, one_pow, mul_one, mul_zero, partLeft, partRight,
      add_zero] using e 1
  have y : p.coeff (indexOf 0 (2*k+1)) = 1 := by
    simpa only [sub_zero, zero_pow pos, one_pow, mul_one, mul_zero, partLeft, partRight,
      add_zero, zero_add] using e 0
  obtain ⟨su,sv,sy⟩ := decomp k (aVal k p) (bVal k p) (fun t => by
    simpa only [x, y, one_mul] using e t)
  have sc := coeffs k (fun i => aVal k p i + bVal k p i) sy
  have once := onceOf k p hs (by omega) x y sc
  exact conclude k p hs (orientation k _ _ su sv sc once)

end
end NoMix20

theorem OMA.solution : OMA.R_oeis_a143106_R1.H2 :=
  NoMix20.noMix
