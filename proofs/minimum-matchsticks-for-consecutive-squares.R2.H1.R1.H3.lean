import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1
import Mathlib

/-!
For @justinehler's 144-site endpoint projection. The program below follows
the largest missing distance, charging one or two new endpoints. Unordered
pair costs are bounded using an integer triangular wave on 72 residues.
This is related to the harmonic argument in the parent reduction. See also
the finite-check reduction in PR 379544 by @S-Cassini-5895.

To filter the next endpoints we charge all lower levels forced by the
energy inequality, even after reserving an extra outside vertex. Each
distance too costly to leave outside must occur immediately. No fixed
thresholds, precomputed energy estimates or answers are assumed.

All computation is checked by the kernel. A failed budget test cuts off
a subtree. Exhausting the recursion depth does not. Each split checks the
child state and coverage of all 144 possible first endpoints.
-/

namespace StickSearch
noncomputable section

def cut (a : Nat) := Nat.land a (Nat.sub a 1)
def iso (a : Nat) := Nat.xor (cut a) a
def wLUT : Nat := 0x41e933cd920118237c915a218004810668532c10796a5558972428d0000000000043040c0872dc8f1308979b24789a250c96758281f90c75820000006da9d0000046f14026835e89909086789a628e8e000000f60816f8a796a3734a9774a170a9e4be9562b9a774a7000001b28b70aaa7349f66a9b000006daab6a51c6a52c66aad00000
def posLUT : Nat := 0x4a4b0d4c1e0e444d641f230f7f45754e32650a2007241510868027462e763a4f7a331866000b422173081325381640113e8789815c288b47612f8377703b5e50537b2a346c198d675600490c1d4363227e743109061485262d39791700417212373f3d885b8a60826f5d52296b8c55481c627d3005842c780071363c5a5f6e516a541b7c042b8f35596d691a038e58680257010000
def weightLUT : Nat := 0x120046009a010c019a0242030203d804c205be06ca07e4090a0a3a0b720cb00df20f36107a11bc12fa14321562168817a218ae19aa1a941b6a1c2a1cd21d601dd21e261e5a1e6c1e5a1e261dd21d601cd21c2a1b6a1a9419aa18ae17a216881562143212fa11bc107a0f360df20cb00b720a3a090a07e406ca05be04c203d803020242019a010c009a00460012000000120046009a010c019a0242030203d804c205be06ca07e4090a0a3a0b720cb00df20f36107a11bc12fa14321562168817a218ae19aa1a941b6a1c2a1cd21d601dd21e261e5a1e6c1e5a1e261dd21d601cd21c2a1b6a1a9419aa18ae17a216881562143212fa11bc107a0f360df20cb00b720a3a090a07e406ca05be04c203d803020242019a010c009a004600120000
def data (u : Nat) := Nat.land (Nat.shiftRight wLUT
  (Nat.mul 20 (Nat.mod (iso u) 53))) 1048575
def top (u : Nat) := Nat.land (data u) 63
def fstBit (p : Nat) := Nat.land (Nat.shiftRight posLUT
  (Nat.mul 8 (Nat.mod (iso p) 149))) 255
def weight (x : Nat) := Nat.land (Nat.shiftRight weightLUT (Nat.mul 16 x)) 65535

def bill (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ more u e t => Bool.rec
      (let a := data u
       let s := Nat.add e (Nat.shiftRight a 6)
       Bool.rec
         (Nat.add (Nat.land a 63) (more (cut u) s (Nat.add t 1)))
         (more (cut u) s t)
         (Nat.ble s (Nat.mul 1947 (Nat.mul t t))))
      0 (Nat.beq u 0)) fuel

def allBits : Nat := 0xffffffffffffffffffffffffffffffffffff
def slide (p d : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.lor p (Nat.shiftLeft p 144)) d) allBits
def halo (p d : Nat) := Nat.lor (slide p d) (slide p (Nat.sub 144 d))
def holes (p y k : Nat) : Nat :=
  let a := Nat.lor p y
  Nat.xor allBits (Nat.lor a (slide a k))
def only (p t j fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ more x v => Bool.rec
      (Bool.rec
        (let a := halo p (top v)
         more (Nat.land x (Nat.lor a (slide a j))) (cut v))
        x (Nat.ble (top v) t))
      x (Bool.or (Nat.beq v 0) (Nat.beq x 0))) fuel

def crossCost (x fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ more p => Bool.rec
      (Nat.add (weight (Nat.mod (Nat.add x (Nat.sub 144 (fstBit p))) 144))
        (more (cut p))) 0 (Nat.beq p 0)) fuel

def visit (f : Nat → Bool) (fuel : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun x => Nat.beq x 0)
    (fun _ more x => Bool.rec
      (Bool.rec false (more (cut x)) (f (fstBit x)))
      true (Nat.beq x 0)) fuel

abbrev Walk := Nat → Nat → Nat → Nat → Nat → Nat → Bool

def put (f : Walk) (x : Nat) : Walk := fun p r u e n b =>
  let q := Nat.lor (slide p (Nat.mod (Nat.add x 99) 144))
    (slide r (Nat.mod (Nat.sub 243 x) 144))
  f (Nat.lor p (Nat.shiftLeft 1 x))
    (Nat.lor r (Nat.shiftLeft 1 (Nat.mod (Nat.sub 144 x) 144)))
    (Nat.xor u (Nat.land u q))
    (Nat.add e (crossCost x n p)) (Nat.add n 1) b

def test (mask : Nat) (f : Walk) : Walk := fun p r u e n b =>
  Bool.rec
    (let k := top u
     let y := halo p k
     let v := cut u
     let b1 := Nat.sub b k
     let c2 := bill 45 u e (Nat.add n 2)
     Bool.rec
       (Bool.rec false
         (Bool.rec
           (let b2 := Nat.sub b1 k
            visit (fun x => put (put f (Nat.mod (Nat.add x k) 144)) x p r v e n b2)
              144 (Nat.land mask (only p (Nat.sub b2 (bill 45 u e (Nat.add n 3))) k 45 (holes p y k) v)))
           true (Nat.ble (Nat.add b1 1) (Nat.add k c2)))
         (visit (fun x => put f x p r v e n b1) 144
           (Nat.land mask (only p (Nat.sub b1 c2) 0 45 y v))))
       true (Nat.ble (Nat.add b 1) (Nat.add k (bill 45 u e (Nat.add n 1)))))
    false (Nat.beq u 0)
def check (fuel : Nat) : Walk :=
  Nat.rec (motive := fun _ => Walk) (fun _ _ _ _ _ _ => false)
    (fun _ more => test allBits more) fuel

open Finset

def Fits (n a : ℕ) := ∀ i, a.testBit i = true → i < n

theorem first_spec (a : ℕ) (ha : a ≠ 0) :
    ∃ i : ℕ, a.testBit i = true ∧
      (∀ j, a.testBit j = true → i ≤ j) ∧
      (∀ j, (cut a).testBit j = true ↔ a.testBit j = true ∧ j ≠ i) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a % 2 = 1
    · refine ⟨0, by simp [h], fun _ _ => Nat.zero_le _, ?_⟩
      intro j
      cases j with
      | zero =>
        have hm : (a - 1) % 2 = 0 := by omega
        simp [cut, hm]
      | succ j =>
        have hm : (a - 1) / 2 = a / 2 := by omega
        simp only [cut, Nat.land_eq, Nat.sub_eq, Nat.testBit_and]
        simp [Nat.testBit_succ, hm]
    · have h0 : a % 2 = 0 := by omega
      obtain ⟨i, hi, hmin, hc⟩ := ih (a / 2) (by omega) (by omega)
      refine ⟨i+1, by simpa [Nat.testBit_succ] using hi, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simp [h0] at hj
        | succ j =>
          rw [Nat.testBit_succ] at hj
          exact Nat.succ_le_succ (hmin j hj)
      · intro j
        cases j with
        | zero => simp [cut, h0]
        | succ j =>
          have hm : (a - 1) / 2 = a/2 - 1 := by omega
          simp only [cut, Nat.land_eq, Nat.sub_eq, Nat.testBit_and]
          simpa [cut, Nat.testBit_succ, hm] using hc j

theorem low_spec {a : ℕ} (ha : a ≠ 0) :
    ∃ i : ℕ, a.testBit i = true ∧
      (∀ j, a.testBit j = true → i ≤ j) ∧
      (∀ j, (cut a).testBit j = true ↔ a.testBit j = true ∧ j ≠ i) ∧
      iso a = 2^i := by
  obtain ⟨i, hi, hm, hc⟩ := first_spec a ha
  refine ⟨i, hi, hm, hc, Nat.eq_of_testBit_eq fun j => ?_⟩
  by_cases he : j = i
  · subst j
    have hh : (cut a).testBit i = false := Bool.eq_false_iff.mpr (by simp [hc])
    simp [iso, hi, hh]
  · have hh : (cut a).testBit j = a.testBit j := by
      exact Bool.eq_iff_iff.mpr (by simp [hc, he])
    simp [iso, hh, Nat.testBit_two_pow, Ne.symm he]

-- The multiplicative residues distinguish all the relevant powers of two.
set_option maxRecDepth 8192 in
theorem readPos : ∀ i : Fin 144,
    Nat.land (Nat.shiftRight posLUT (Nat.mul 8 (Nat.mod (2^i.val) 149))) 255 = i.val := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem readDist : ∀ i : Fin 45,
    let a := Nat.land (Nat.shiftRight wLUT (Nat.mul 20 (Nat.mod (2^i.val) 53))) 1048575
    Nat.land a 63 = 45 - i.val ∧ Nat.shiftRight a 6 = weight (45-i.val) := by
  decide +kernel

theorem pos_spec {p : ℕ} (hp : Fits 144 p) (hne : p ≠ 0) :
    p.testBit (fstBit p) = true ∧
      ∀ j, (cut p).testBit j = true ↔ p.testBit j = true ∧ j ≠ fstBit p := by
  obtain ⟨i, hi, _, hc, he⟩ := low_spec hne
  have hh : fstBit p = i := by
    unfold fstBit
    rw [he]
    exact readPos ⟨i, hp i hi⟩
  rw [hh]
  exact ⟨hi, hc⟩

theorem dist_spec {u : ℕ} (hu : Fits 45 u) (hne : u ≠ 0) :
    1 ≤ top u ∧ top u ≤ 45 ∧ u.testBit (45-top u) = true ∧
      (∀ j, u.testBit j = true → 45 - top u ≤ j) ∧
      (∀ j, (cut u).testBit j = true ↔ u.testBit j = true ∧ j ≠ 45 - top u) ∧
      Nat.shiftRight (data u) 6 = weight (top u) := by
  obtain ⟨i, hi, hm, hc, he⟩ := low_spec hne
  have hlt := hu i hi
  have hh : top u = 45-i ∧ Nat.shiftRight (data u) 6 = weight (45-i) := by
    unfold top data
    rw [he]
    exact readDist ⟨i, hlt⟩
  rw [hh.1, show 45 - (45-i) = i by omega]
  exact ⟨by omega, by omega, hi, hm, hc, hh.2⟩

theorem Fits.cut {n a : ℕ} (ha : Fits n a) : Fits n (StickSearch.cut a) := by
  intro i hi
  simp only [StickSearch.cut, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at hi
  exact ha i hi.1

theorem bitAll (i : ℕ) : allBits.testBit i = true ↔ i < 144 := by
  change (2^144 - 1 : ℕ).testBit i = true ↔ _
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem Fits.mask {m a : ℕ} (hm : Fits 144 m) : Fits 144 (Nat.land m a) := by
  intro i hi
  simp only [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hm i hi.1

theorem visit_ok {f : ℕ → Bool} {l x : ℕ}
    (hp : Fits 144 x) (h : visit f l x = true) :
    ∀ i, x.testBit i = true → f i = true := by
  induction l generalizing x with
  | zero =>
    change Nat.beq x 0 = true at h
    rw [Nat.beq_eq] at h
    simp [h]
  | succ l ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hn : Nat.beq x 0 = false := Bool.eq_false_iff.mpr (by simp [hx])
    change Bool.rec (Bool.rec false (visit f l (cut x)) (f (fstBit x))) true
      (Nat.beq x 0) = true at h
    rw [hn] at h
    change Bool.rec false (visit f l (cut x)) (f (fstBit x)) = true at h
    cases hf : f (fstBit x) with
    | false => rw [hf] at h; contradiction
    | true =>
      rw [hf] at h
      intro i hi
      by_cases he : i = fstBit x
      · rwa [he]
      exact ih hp.cut h i (((pos_spec hp hx).2 i).mpr ⟨hi, he⟩)

-- A triangular wave on 72 residues has squared norm 7788.
-- At displacement d its inner product with its translate is
-- 7788 - 2 * weight d. Each coordinate is an integer.
def waveAmp (t : ZMod 72) : ℤ :=
  if t.val < 36 then 18 - (t.val : ℤ) else (t.val : ℤ) - 54

def waveCorr (d : ℕ) : ℤ :=
  ∑ t : ZMod 72, waveAmp (t + (d : ZMod 72)) * waveAmp t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock0 : ∀ i : Fin 12,
    waveCorr (i.val + 0) = 7788 - 2 * (weight (i.val + 0) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock12 : ∀ i : Fin 12,
    waveCorr (i.val + 12) = 7788 - 2 * (weight (i.val + 12) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock24 : ∀ i : Fin 12,
    waveCorr (i.val + 24) = 7788 - 2 * (weight (i.val + 24) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock36 : ∀ i : Fin 12,
    waveCorr (i.val + 36) = 7788 - 2 * (weight (i.val + 36) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock48 : ∀ i : Fin 12,
    waveCorr (i.val + 48) = 7788 - 2 * (weight (i.val + 48) : ℤ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem corrBlock60 : ∀ i : Fin 12,
    waveCorr (i.val + 60) = 7788 - 2 * (weight (i.val + 60) : ℤ) := by decide +kernel

private theorem corrFirst (d : ℕ) (hd : d < 72) :
    waveCorr d = 7788 - 2 * (weight d : ℤ) := by
  by_cases h₁ : d < 12
  · exact corrBlock0 ⟨d, h₁⟩
  by_cases h₂ : d < 24
  · simpa only [Nat.sub_add_cancel (by omega : 12 ≤ d)] using
      corrBlock12 ⟨d-12, by omega⟩
  by_cases h₃ : d < 36
  · simpa only [Nat.sub_add_cancel (by omega : 24 ≤ d)] using
      corrBlock24 ⟨d-24, by omega⟩
  by_cases h₄ : d < 48
  · simpa only [Nat.sub_add_cancel (by omega : 36 ≤ d)] using
      corrBlock36 ⟨d-36, by omega⟩
  by_cases h₅ : d < 60
  · simpa only [Nat.sub_add_cancel (by omega : 48 ≤ d)] using
      corrBlock48 ⟨d-48, by omega⟩
  · simpa only [Nat.sub_add_cancel (by omega : 60 ≤ d)] using
      corrBlock60 ⟨d-60, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem corrAll (d : ℕ) (hd : d < 144) :
    waveCorr d = 7788 - 2 * (weight d : ℤ) := by
  have periodic : ∀ j : Fin 144, weight (j.val % 72) = weight j.val := by decide +kernel
  have hw : weight (d % 72) = weight d := periodic ⟨d, hd⟩
  have hc : ((d % 72 : ℕ) : ZMod 72) = (d : ZMod 72) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod d 72)
  have hh := corrFirst (d % 72) (by omega)
  unfold waveCorr at hh ⊢
  rw [hc, hw] at hh
  exact hh

def wavePhase : ZMod 144 →+* ZMod 72 := ZMod.castHom (by decide : 72 ∣ 144) (ZMod 72)

def waveVec (x : ZMod 144) (t : ZMod 72) : ℤ := waveAmp (t + wavePhase x)

private theorem waveDot (x y : ZMod 144) :
    (∑ t : ZMod 72, waveVec x t * waveVec y t) =
      7788 - 2 * (weight (x-y).val : ℤ) := by
  have hp : ((x-y).val : ZMod 72) = wavePhase x - wavePhase y := by
    rw [← map_natCast wavePhase (x-y).val, ZMod.natCast_zmod_val, map_sub]
  calc
    _ = waveCorr (x-y).val := by
      unfold waveCorr
      refine Fintype.sum_equiv (Equiv.addRight (wavePhase y)) _ _ ?_
      intro t
      change waveAmp (t + wavePhase x) * waveAmp (t + wavePhase y) =
        waveAmp (t + wavePhase y + ((x-y).val : ZMod 72)) * waveAmp (t + wavePhase y)
      rw [hp, show t + wavePhase y + (wavePhase x - wavePhase y) =
        t + wavePhase x by ring]
    _ = _ := corrAll _ (ZMod.val_lt _)

theorem weightFlip (x y : ZMod 144) : weight (x-y).val = weight (y-x).val := by
  have h : (∑ t : ZMod 72, waveVec x t * waveVec y t) =
      ∑ t : ZMod 72, waveVec y t * waveVec x t :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [waveDot x y, waveDot y x] at h
  omega

def pairCost (P : Finset (ZMod 144)) : ℕ :=
  ∑ x ∈ P, ∑ y ∈ P, weight (x-y).val

theorem pairInsert (P : Finset (ZMod 144)) (x : ZMod 144) (hx : x ∉ P) :
    pairCost (insert x P) = pairCost P + 2 * ∑ y ∈ P, weight (x-y).val := by
  have hzero : weight 0 = 0 := by decide +kernel
  have hrev : (∑ y ∈ P, weight (y-x).val) = ∑ y ∈ P, weight (x-y).val :=
    sum_congr rfl fun y _ => weightFlip y x
  unfold pairCost
  simp only [sum_insert hx, sub_self, ZMod.val_zero, hzero, zero_add, sum_add_distrib]
  rw [hrev]
  omega

private theorem waveSquare (A : Finset (ZMod 144)) (t : ZMod 72) :
    (∑ x ∈ A, ∑ y ∈ A, waveVec x t * waveVec y t) =
      (∑ x ∈ A, waveVec x t)^2 := by
  rw [sq, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

theorem pairUpper (A : Finset (ZMod 144)) :
    pairCost A ≤ 2 * (1947 * (A.card * A.card)) := by
  have hs : (0 : ℤ) ≤ ∑ x ∈ A, ∑ y ∈ A, ∑ t : ZMod 72, waveVec x t * waveVec y t := by
    calc
      (0 : ℤ) ≤ ∑ t : ZMod 72, (∑ x ∈ A, waveVec x t)^2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ t : ZMod 72, ∑ x ∈ A, ∑ y ∈ A, waveVec x t * waveVec y t :=
        sum_congr rfl fun t _ => (waveSquare A t).symm
      _ = _ := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun x _ => Finset.sum_comm
  simp only [waveDot, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hu : (∑ x ∈ A, ∑ y ∈ A, (weight (x-y).val : ℤ)) ≤
      2 * (1947 * ((A.card : ℤ) * A.card)) := by
    linarith only [hs]
  unfold pairCost
  exact_mod_cast hu

-- The missing labels are at most 45, so their two orientations cannot
-- coincide modulo 144. They also avoid the pairs already paid for in P.
set_option maxHeartbeats 1800000 in
theorem energyBound (P A : Finset (ZMod 144)) (D : Finset ℕ)
    (hP : P ⊆ A) (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ 45)
    (hc : ∀ d ∈ D, ∃ x : ZMod 144, x ∈ A ∧ x + d ∈ A ∧ ¬(x ∈ P ∧ x + d ∈ P)) :
    pairCost P + 2 * ∑ d ∈ D, weight d ≤ 2 * (1947 * (A.card * A.card)) := by
  have witnesses : ∀ d : ℕ, ∃ x : ZMod 144,
      d ∈ D → x ∈ A ∧ x + d ∈ A ∧ ¬(x ∈ P ∧ x + d ∈ P) := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨x, hx⟩ := hc d hd
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose f hf using witnesses
  let p := fun d : ℕ => (f d + (d : ZMod 144), f d)
  let S := D.image p
  let K := fun z : ZMod 144 × ZMod 144 => weight (z.1 - z.2).val
  have restore (d : ℕ) (hd : d ∈ D) : ((p d).1 - (p d).2).val = d := by
    have h := (hD d hd).2
    dsimp only [p]
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
  have ip : Set.InjOn p ↑D := by
    intro d hd e he eq
    have h := congrArg (fun z : ZMod 144 × ZMod 144 => (z.1 - z.2).val) eq
    change ((p d).1 - (p d).2).val = ((p e).1 - (p e).2).val at h
    rw [restore d hd, restore e he] at h
    exact h
  have out (z : ZMod 144 × ZMod 144) (hz : z ∈ S) :
      z ∈ A ×ˢ A ∧ z ∉ P ×ˢ P := by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
    obtain ⟨hx, hy, hn⟩ := hf d hd
    refine ⟨mem_product.mpr ⟨hy, hx⟩, ?_⟩
    intro h
    exact hn ⟨(mem_product.mp h).2, (mem_product.mp h).1⟩
  have outBoth (z : ZMod 144 × ZMod 144) (hz : z ∈ S ∪ S.image Prod.swap) :
      z ∈ A ×ˢ A ∧ z ∉ P ×ˢ P := by
    rcases mem_union.mp hz with h | h
    · exact out z h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hp⟩ := out w hw
      obtain ⟨hu, hv⟩ := mem_product.mp ha
      refine ⟨mem_product.mpr ⟨hv, hu⟩, ?_⟩
      intro h
      exact hp (mem_product.mpr ⟨(mem_product.mp h).2, (mem_product.mp h).1⟩)
  have dis : Disjoint S (S.image Prod.swap) := by
    rw [disjoint_left]
    intro z hz hs
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
    obtain ⟨w, hw, eq⟩ := mem_image.mp hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    have h₁ : f e = f d + (d : ZMod 144) := congrArg Prod.fst eq
    have h₂ : f e + (e : ZMod 144) = f d := congrArg Prod.snd eq
    have hzmod : ((d+e : ℕ) : ZMod 144) = 0 := by
      push_cast
      linear_combination h₂ - h₁
    have hval := congrArg ZMod.val hzmod
    have hd' := hD d hd
    have he' := hD e he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have disP : Disjoint (P ×ˢ P) (S ∪ S.image Prod.swap) := by
    rw [disjoint_left]
    intro z hz hs
    exact (outBoth z hs).2 hz
  have sub : (P ×ˢ P) ∪ (S ∪ S.image Prod.swap) ⊆ A ×ˢ A := by
    intro z hz
    rcases mem_union.mp hz with hp | hs
    · obtain ⟨hu, hv⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨hP hu, hP hv⟩
    · exact (outBoth z hs).1
  have paid (L : Finset (ZMod 144)) : (∑ z ∈ L ×ˢ L, K z) = pairCost L := by
    rw [sum_product] <;> rfl
  have rev : (∑ z ∈ S.image Prod.swap, K z) = ∑ z ∈ S, K z := by
    have inj : Set.InjOn (Prod.swap : ZMod 144 × ZMod 144 → ZMod 144 × ZMod 144) (S : Set (ZMod 144 × ZMod 144)) := by
      intro x _ y _ he
      simpa only [Prod.swap_swap] using congrArg Prod.swap he
    rw [sum_image inj]
    exact sum_congr rfl fun z _ => weightFlip z.2 z.1
  have tagged : (∑ z ∈ S, K z) = ∑ d ∈ D, weight d := by
    dsimp only [S]
    rw [sum_image ip]
    exact sum_congr rfl fun d hd => congrArg weight (restore d hd)
  have bound : (∑ z ∈ (P ×ˢ P) ∪ (S ∪ S.image Prod.swap), K z) ≤ ∑ z ∈ A ×ˢ A, K z :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  rw [sum_union disP, sum_union dis, rev, tagged, paid P, paid A, ← two_mul] at bound
  exact bound.trans (pairUpper A)

-- A set bit at position i stands for the as-yet unwitnessed distance 45-i.
def label (u d : ℕ) : Prop := 1 ≤ d ∧ d ≤ 45 ∧ u.testBit (45-d) = true
def pending (u d : ℕ) := (Icc 1 45).filter (fun j => d ≤ j ∧ u.testBit (45-j) = true)

theorem memPending (u t j : ℕ) : j ∈ pending u t ↔ label u j ∧ t ≤ j := by
  simp only [pending, mem_filter, mem_Icc, label]
  tauto

theorem labelTop {u : ℕ} (hu : Fits 45 u) (hne : u ≠ 0) :
    label u (top u) ∧ (∀ j, label u j → j ≤ top u) ∧
    (∀ j, label (cut u) j ↔ label u j ∧ j ≠ top u) := by
  obtain ⟨h1, h2, hk, hmin, hcut, _⟩ := dist_spec hu hne
  refine ⟨⟨h1, h2, hk⟩, ?_, ?_⟩
  · rintro j ⟨_, hj, hb⟩
    have := hmin _ hb
    omega
  · intro j
    constructor
    · rintro ⟨hl,hr,hb⟩
      obtain ⟨hb',hn⟩ := (hcut _).mp hb
      exact ⟨⟨hl, hr, hb'⟩, by omega⟩
    · rintro ⟨⟨hl,hr,hb⟩,hn⟩
      exact ⟨hl, hr, (hcut _).mpr ⟨hb, by omega⟩⟩

theorem sumTop {u : ℕ} (hu : Fits 45 u) (hne : u ≠ 0) :
    (∑ j ∈ pending u (top u), weight j) = weight (top u) := by
  obtain ⟨ht, hm, _⟩ := labelTop hu hne
  have hh : pending u (top u) = {top u} := by
    ext j
    rw [memPending, mem_singleton]
    exact ⟨fun h => le_antisymm (hm j h.1) h.2, fun h => by subst j; exact ⟨ht, le_rfl⟩⟩
  rw [hh, sum_singleton]

theorem sumCut {u d : ℕ} (hu : Fits 45 u) (hne : u ≠ 0) (hd : label (cut u) d) :
    (∑ j ∈ pending u d, weight j) = weight (top u) + ∑ j ∈ pending (cut u) d, weight j := by
  obtain ⟨ht, hm, hc⟩ := labelTop hu hne
  have hle := hm d ((hc d).mp hd).1
  have e : pending u d = insert (top u) (pending (cut u) d) := by
    ext j
    rw [memPending, mem_insert, memPending, hc]
    by_cases hj : j = top u
    · simp [hj, ht, hle]
    · simp [hj]
  rw [e, sum_insert (by simp [memPending, hc])]

def limE (t : ℕ) := 1947 * (t*t)
theorem limMono {a b : ℕ} (h : a ≤ b) : limE a ≤ limE b :=
  Nat.mul_le_mul_left 1947 (Nat.mul_le_mul h h)

abbrev Site := ZMod 144
def Allowed (H : Site → ℕ) (Z : Finset Site) (u e t : ℕ) : Prop :=
  ∀ d, label u d → e + (∑ j ∈ pending u d, weight j) ≤
    limE (t + (Z.filter fun x => d ≤ H x).card)

-- Erasing one position decreases every layer cardinality by at most one.
theorem stepBudget {H : Site → ℕ} {Z : Finset Site} {u e t t' : ℕ}
    (hu : Fits 45 u) (hne : u ≠ 0) (h : Allowed H Z u e t) (Y : Finset Site)
    (hy : ∀ d : ℕ, t + (Z.filter fun x => d ≤ H x).card ≤
      t' + (Y.filter fun x => d ≤ H x).card) :
    Allowed H Y (cut u) (e + weight (top u)) t' := by
  intro d hd
  have hh := h d (((labelTop hu hne).2.2 d).mp hd).1
  rw [sumCut hu hne hd, ← Nat.add_assoc] at hh
  exact hh.trans (limMono (hy d))

theorem billNext (l u e t : ℕ) (hne : u ≠ 0) (hu : Fits 45 u) :
    bill (l+1) u e t =
      if e + weight (top u) ≤ limE t then bill l (cut u) (e + weight (top u)) t
      else top u + bill l (cut u) (e + weight (top u)) (t+1) := by
  have hb : Nat.beq u 0 = false := Bool.eq_false_iff.mpr (by simp [hne])
  have hw := (dist_spec hu hne).2.2.2.2.2
  change Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (Nat.add (top u) (bill l (cut u)
    (Nat.add e (Nat.shiftRight (data u) 6)) (t+1)))
    (bill l (cut u) (Nat.add e (Nat.shiftRight (data u) 6)) t)
    (Nat.ble (Nat.add e (Nat.shiftRight (data u) 6)) (limE t))) 0 (Nat.beq u 0) = _
  rw [hb, hw, Nat.add_eq, Nat.add_eq]
  by_cases h : e + weight (top u) ≤ limE t
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
  · have he : Nat.ble (e+weight (top u)) (limE t) = false :=
      Bool.eq_false_iff.mpr (by simpa using h)
    rw [if_neg h, he]

-- Each time the available energy would be exceeded without another
-- vertex, reserve any such vertex at the current level and charge it once.
theorem bill_ok (l : ℕ) {H : Site → ℕ} {Z : Finset Site} {u e t : ℕ}
    (hu : Fits 45 u) (h : Allowed H Z u e t) :
    bill l u e t ≤ ∑ z ∈ Z, H z := by
  induction l generalizing u e Z t with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    by_cases hne : u = 0
    · subst u
      exact Nat.zero_le _
    rw [billNext l u e t hne hu]
    split
    · exact ih hu.cut (stepBudget hu hne h Z (fun _ => le_rfl))
    · rename_i hlt
      have he := h _ (labelTop hu hne).1
      rw [sumTop hu hne] at he
      have hn : (Z.filter fun z => top u ≤ H z).Nonempty := by
        rw [← card_pos]
        by_contra hh
        rw [Nat.eq_zero_of_not_pos hh, Nat.add_zero] at he
        exact hlt he
      obtain ⟨x, hx⟩ := hn
      obtain ⟨hxZ, hhigh⟩ := mem_filter.mp hx
      have hh : Allowed H (Z.erase x) (cut u) (e + weight (top u)) (t+1) := by
        refine stepBudget hu hne h _ ?_
        intro d
        have sub : (Z.filter fun y => d ≤ H y) ⊆
            insert x ((Z.erase x).filter fun y => d ≤ H y) := by
          intro y hy
          obtain ⟨hyZ, hhy⟩ := mem_filter.mp hy
          by_cases hyx : y = x
          · exact mem_insert.mpr (.inl hyx)
          exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hyZ⟩, hhy⟩))
        have hh' := (card_le_card sub).trans (card_insert_le _ _)
        omega
      have hp := ih hu.cut hh
      exact (add_le_add hhigh hp).trans (add_sum_erase _ H hxZ).le

def NoPair (P : Finset Site) (u : ℕ) : Prop :=
  ∀ d, label u d → ∀ x : Site, ¬(x ∈ P ∧ x + d ∈ P)
def Covered (H : Site → ℕ) (u : ℕ) : Prop :=
  ∀ d, label u d → ∃ x : Site, d ≤ H x ∧ d ≤ H (x + d)

theorem outsideBill {H : Site → ℕ} {P : Finset Site} {u e : ℕ}
    (hu : Fits 45 u) (he : 2 * e = pairCost P)
    (hm : NoPair P u) (hc : Covered H u)
    {S : Finset Site} (hs : P ⊆ S) :
    bill 45 u e S.card ≤ ∑ x ∈ Sᶜ, H x := by
  refine bill_ok 45 hu ?_
  intro d hd
  let T := Sᶜ.filter (fun x => d ≤ H x)
  let A := S ∪ T
  have ha : P ⊆ A := hs.trans subset_union_left
  have ha' : ∀ x : Site, d ≤ H x → x ∈ A := by
    intro x hx
    by_cases hx' : x ∈ S
    · exact mem_union.mpr (.inl hx')
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_compl.mpr hx', hx⟩))
  have hw : pairCost P + 2 * ∑ j ∈ pending u d, weight j ≤ 2 * limE A.card := by
    refine energyBound P A (pending u d) ha ?_ ?_
    · intro j hj
      obtain ⟨⟨h1, h2, _⟩, _⟩ := (memPending _ _ _).mp hj
      exact ⟨h1,h2⟩
    · intro j hj
      obtain ⟨hj', hdj⟩ := (memPending _ _ _).mp hj
      obtain ⟨x, hx, hy⟩ := hc j hj'
      exact ⟨x, ha' _ (hdj.trans hx), ha' _ (hdj.trans hy), hm j hj' x⟩
  have cle : A.card ≤ S.card + T.card := card_union_le _ _
  have hf := limMono cle
  change e + _ ≤ limE (S.card + T.card)
  omega

def cells (p : ℕ) := univ.filter (fun x : Site => p.testBit x.val = true)
def reflected (P : Finset Site) (r : ℕ) : Prop :=
  ∀ x : Site, r.testBit x.val = true ↔ -x ∈ P

theorem inCells (p : ℕ) (x : Site) : x ∈ cells p ↔ p.testBit x.val = true := by
  simp [cells]

theorem val144 (x : Site) : x.val < 144 := ZMod.val_lt _

theorem vdiff (x y : Site) : (x-y).val = (x.val + (144 - y.val)) % 144 := by
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_sub (val144 y).le,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]
  ring_nf

theorem vneg (x : Site) : (-x).val = (144 - x.val) % 144 := by
  simpa only [zero_sub, ZMod.val_zero, zero_add] using vdiff 0 x

theorem fitsAdd {p : ℕ} (hp : Fits 144 p) (x : Site) :
    Fits 144 (Nat.lor p (Nat.shiftLeft 1 x.val)) := by
  intro j hj
  change (p ||| (1 <<< x.val)).testBit j = true at hj
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq] at hj
  rcases hj with h | h
  · exact hp j h
  · exact h ▸ val144 x

theorem cellAdd (p : ℕ) (x : Site) : cells (Nat.lor p (Nat.shiftLeft 1 x.val)) =
    insert x (cells p) := by
  ext y
  rw [inCells, mem_insert, inCells]
  change (p ||| (1 <<< x.val)).testBit y.val = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, (ZMod.val_injective 144).eq_iff, eq_comm (a := x), or_comm]

theorem reflAdd {p r : ℕ} (hr : reflected (cells p) r) (x : Site) :
    reflected (insert x (cells p)) (Nat.lor r (Nat.shiftLeft 1 (-x).val)) := by
  intro y
  rw [← inCells, cellAdd, mem_insert, mem_insert, inCells, hr, neg_eq_iff_eq_neg]

theorem slideBit {p i d : ℕ} (hp : Fits 144 p) (hi : i < 144) (hd : d ≤ 144) :
    (slide p d).testBit i = true ↔ p.testBit ((i+d)%144) = true := by
  change (((p ||| p <<< 144) >>> d) &&& allBits).testBit i = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, bitAll, and_iff_left hi,
    Nat.testBit_shiftRight, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  by_cases he : d+i < 144
  · have hm : (i+d)%144 = d+i := by omega
    simp [he.not_ge, hm]
  · have hn : p.testBit (d+i) = false := Bool.eq_false_iff.mpr (fun h => he (hp _ h))
    have hm : (i+d)%144 = d+i-144 := by omega
    simp [hn, Nat.le_of_not_lt he, hm]

theorem slideCell {p d : ℕ} (hp : Fits 144 p) (hd : d ≤ 144) (x : Site) :
    (slide p d).testBit x.val = true ↔ x + d ∈ cells p := by
  rw [slideBit hp (val144 x) hd, inCells, ZMod.val_add, ZMod.val_natCast]
  simp [Nat.add_mod_mod]

def Near (P : Finset Site) (d : ℕ) (x : Site) : Prop :=
  (x + d ∈ P) ∨ (x - d ∈ P)

theorem haloCell {p d : ℕ} (hp : Fits 144 p) (hd : d ≤ 144) (x : Site) :
    (halo p d).testBit x.val = true ↔ Near (cells p) d x := by
  unfold halo Near
  rw [Nat.lor_eq, Nat.sub_eq, Nat.testBit_or, Bool.or_eq_true,
    slideCell hp hd, slideCell hp (Nat.sub_le _ _), Nat.cast_sub hd, ZMod.natCast_self]
  simp [sub_eq_add_neg]

theorem nearIff (P : Finset Site) (d : ℕ) (x : Site) :
    Near P d x ↔ ∃ y ∈ P, x + d = y ∨ y + d = x := by
  unfold Near
  constructor
  · rintro (ha|ha)
    · exact ⟨_, ha, Or.inl rfl⟩
    · exact ⟨_, ha, Or.inr (sub_add_cancel _ _)⟩
  · rintro ⟨y, hy, he|he⟩
    · exact Or.inl (he.symm ▸ hy)
    · exact Or.inr (by rw [← he, add_sub_cancel_right]; exact hy)

theorem slideFits (p j : ℕ) : Fits 144 (slide p j) := by
  intro i hi
  rw [slide, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true, bitAll] at hi
  exact hi.2

theorem fitsOr {a b : ℕ} (ha : Fits 144 a) (hb : Fits 144 b) : Fits 144 (Nat.lor a b) := by
  intro i hi
  rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

theorem holes_ok {p k : ℕ} (hp : Fits 144 p) (hk : k ≤ 144)
    (x : Site) (h1 : x ∉ cells p) (h2 : x + k ∉ cells p)
    (h3 : ¬Near (cells p) k x) (h4 : ¬Near (cells p) k (x+k)) :
    (holes p (halo p k) k).testBit x.val = true := by
  let a := Nat.lor p (halo p k)
  have ha : Fits 144 a := fitsOr hp (fitsOr (slideFits _ _) (slideFits _ _))
  have hh (z : Site) : a.testBit z.val = true ↔ z ∈ cells p ∨ Near (cells p) k z := by
    dsimp only [a]
    rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, haloCell hp hk, inCells]
  have h5 : a.testBit x.val = false := Bool.eq_false_iff.mpr (fun hv => ((hh x).mp hv).elim h1 h3)
  have h6 : (slide a k).testBit x.val = false := Bool.eq_false_iff.mpr
    (by intro hv; rw [slideCell ha hk, inCells, hh] at hv; exact hv.elim h2 h4)
  have h7 := (bitAll _).mpr (val144 x)
  change (allBits ^^^ (a ||| slide a k)).testBit x.val = true
  rw [Nat.testBit_xor, Nat.testBit_or, h7, h5, h6]
  rfl

theorem cost_ok (n : ℕ) {p : ℕ} (hp : Fits 144 p) (hn : (cells p).card = n)
    (x : Site) : crossCost x.val n p = ∑ z ∈ cells p, weight (x-z).val := by
  induction n generalizing p with
  | zero =>
    rw [card_eq_zero.mp hn, sum_empty]
    rfl
  | succ n ih =>
    have hne : p ≠ 0 := by
      rintro rfl
      simp [cells] at hn
    obtain ⟨hbit, hdel⟩ := pos_spec hp hne
    let y : Site := fstBit p
    have he : y.val = fstBit p := ZMod.val_natCast_of_lt (hp _ hbit)
    have hy : y ∈ cells p := (inCells _ _).mpr (by rw [he]; exact hbit)
    have hu : cells (cut p) = (cells p).erase y := by
      ext z
      rw [inCells, mem_erase, inCells, hdel, ← he, and_comm, ne_eq, ne_eq,
        (ZMod.val_injective 144).eq_iff]
    have hcard : (cells (cut p)).card = n := by
      rw [hu, card_erase_of_mem hy, hn]
      omega
    have hb : Nat.beq p 0 = false := Bool.eq_false_iff.mpr (by simp [hne])
    change Bool.rec (motive := fun _ => ℕ)
      (weight ((x.val + (144 - fstBit p)) % 144) + crossCost x.val n (cut p))
      0 (Nat.beq p 0) = _
    rw [hb, ih hp.cut hcard, hu, ← he, ← vdiff]
    exact add_sum_erase _ (fun z => weight (x-z).val) hy

-- A frame stores the selected points, their reflection, remaining
-- distances, internal energy, number selected and outside height budget.
structure Frame where
  p : ℕ
  r : ℕ
  u : ℕ
  e : ℕ
  n : ℕ
  b : ℕ

def Frame.run (s : Frame) (f : Walk) := f s.p s.r s.u s.e s.n s.b

def Frame.hit (s : Frame) (i : ℕ) :=
  Nat.lor (slide s.p ((i + 99) % 144)) (slide s.r ((243-i) % 144))

def Frame.take (s : Frame) (i k : ℕ) : Frame :=
  ⟨Nat.lor s.p (Nat.shiftLeft 1 i),
   Nat.lor s.r (Nat.shiftLeft 1 ((144 - i)%144)),
   Nat.xor s.u (Nat.land s.u (s.hit i)), s.e + crossCost i s.n s.p,
   s.n+1, s.b-k⟩

def Frame.drop (s : Frame) : Frame := {s with u := cut s.u}

structure Valid (H : Site → ℕ) (s : Frame) : Prop where
  fp : Fits 144 s.p
  fr : Fits 144 s.r
  fu : Fits 45 s.u
  rev : reflected (cells s.p) s.r
  size : (cells s.p).card = s.n
  cost : 2 * s.e = pairCost (cells s.p)
  missing : NoPair (cells s.p) s.u
  cov : Covered H s.u
  budget : (∑ x ∈ (cells s.p)ᶜ, H x) ≤ s.b

theorem validDrop {s : Frame} {H : Site → ℕ} (h : Valid H s) (hn : s.u ≠ 0) :
    Valid H s.drop := by
  have hh (d : ℕ) (hd : label (cut s.u) d) := (((labelTop h.fu hn).2.2 d).mp hd).1
  exact ⟨h.fp, h.fr, h.fu.cut, h.rev, h.size, h.cost, fun d hd => h.missing d (hh d hd),
    fun d hd => h.cov d (hh d hd), h.budget⟩

theorem hitCell {s : Frame} {H : Site → ℕ} (h : Valid H s) (x : Site)
    {d : ℕ} (hd : d ≤ 45) :
    (s.hit x.val).testBit (45-d) = true ↔ Near (cells s.p) d x := by
  let y : Site := ((45-d : ℕ) : Site)
  have hy : y.val = 45-d := ZMod.val_natCast_of_lt (by omega)
  have hv := val144 x
  have h1 : y + (((x.val+99)%144 : ℕ) : Site) = x - d := by
    dsimp only [y, Site]
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_sub hd]
    calc
      _ = x - d + (144 : ZMod 144) := by push_cast; ring
      _ = x - d := by rw [show (144 : ZMod 144) = 0 by decide, add_zero]
  have h2 : y + (((243-x.val)%144 : ℕ) : Site) = -(x + d) := by
    dsimp only [y, Site]
    rw [ZMod.natCast_mod, Nat.cast_sub hd, Nat.cast_sub (by omega : x.val ≤ 243),
      ZMod.natCast_zmod_val]
    calc
      _ = -(x + d) + (288 : ZMod 144) := by push_cast; ring
      _ = -(x + d) := by rw [show (288 : ZMod 144) = 0 by decide, add_zero]
  unfold Frame.hit Near
  rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, ← hy,
    slideCell h.fp (Nat.mod_lt _ (by decide : 0 < 144)).le,
    slideCell h.fr (Nat.mod_lt _ (by decide : 0 < 144)).le, h1, h2,
    inCells s.r, h.rev, neg_neg, or_comm]

theorem stripBit (u a j : ℕ) :
    (Nat.xor u (Nat.land u a)).testBit j = true ↔
    u.testBit j = true ∧ ¬ a.testBit j = true := by
  rw [Nat.xor_eq, Nat.land_eq, Nat.testBit_xor, Nat.testBit_and]
  cases u.testBit j <;> cases a.testBit j <;> decide

theorem compInsert (P : Finset Site) (x : Site) (hx : x ∉ P) (H : Site → ℕ) :
    H x + (∑ z ∈ (insert x P)ᶜ, H z) = ∑ z ∈ Pᶜ, H z := by
  have eq : (insert x P)ᶜ = Pᶜ.erase x := by
    ext i
    simp only [mem_compl, mem_insert, mem_erase]
    tauto
  rw [eq]
  exact add_sum_erase _ H (mem_compl.mpr hx)

theorem posStep {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 45) (x : Site) : x + d ≠ x := by
  intro he
  have h : (d : Site) = 0 := add_left_cancel (he.trans (add_zero x).symm)
  have hh := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : d < 144), ZMod.val_zero] at hh
  omega

theorem validTake {s : Frame} {H : Site → ℕ} (h : Valid H s)
    {x : Site} {k : ℕ} (hx : x ∉ cells s.p) (hk : k ≤ H x) :
    Valid H (s.take x.val k) := by
  have sub (d : ℕ) (hd : label (s.take x.val k).u d) :
      label s.u d ∧ ¬Near (cells s.p) d x := by
    obtain ⟨h1,h2,h3⟩ := hd
    dsimp only [Frame.take] at h3
    rw [stripBit, hitCell h x h2] at h3
    exact ⟨⟨h1,h2,h3.1⟩, h3.2⟩
  constructor
  · exact fitsAdd h.fp x
  · dsimp only [Frame.take]
    rw [← vneg]
    exact fitsAdd h.fr _
  · intro j hj
    dsimp only [Frame.take] at hj
    exact h.fu _ ((stripBit _ _ _).mp hj).1
  · dsimp only [Frame.take]
    rw [cellAdd, ← vneg]
    exact reflAdd h.rev x
  · dsimp only [Frame.take]
    rw [cellAdd, card_insert_of_notMem hx, h.size]
  · dsimp only [Frame.take]
    rw [cellAdd, pairInsert _ _ hx, Nat.mul_add, h.cost, cost_ok _ h.fp h.size]
  · intro d hd y hy
    obtain ⟨hold, hno⟩ := sub d hd
    dsimp only [Frame.take] at hy
    rw [cellAdd, mem_insert, mem_insert] at hy
    rcases hy with ⟨hy|hy, hz|hz⟩
    · exact posStep hold.1 hold.2.1 y (hz.trans hy.symm)
    · subst y
      exact hno (Or.inl hz)
    · exact hno ((nearIff _ _ _).mpr ⟨y,hy,Or.inr hz⟩)
    · exact h.missing d hold y ⟨hy,hz⟩
  · exact fun d hd => h.cov d (sub d hd).1
  · dsimp only [Frame.take]
    rw [cellAdd]
    have he := (compInsert _ _ hx H).trans_le h.budget
    omega

-- A distance d greater than the maximum remaining affordable height
-- must already occur once the chosen new position(s) are inserted.
theorem only_ok {p t j : ℕ} (hp : Fits 144 p) (hj : j ≤ 144) (l : ℕ)
    {x v : ℕ} (hv : Fits 45 v) (z : Site) (hz : x.testBit z.val = true)
    (hr : ∀ d, label v d → t < d →
      Near (cells p) d z ∨ Near (cells p) d (z + j)) :
    (only p t j l x v).testBit z.val = true := by
  induction l generalizing x v with
  | zero => exact hz
  | succ l ih =>
    change (Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ)
        (only p t j l (Nat.land x (Nat.lor (halo p (top v)) (slide (halo p (top v)) j)))
          (cut v))
        x (Nat.ble (top v) t)) x (Bool.or (Nat.beq v 0) (Nat.beq x 0))).testBit z.val = true
    by_cases hv' : v = 0
    · subst v
      exact hz
    have hx : x ≠ 0 := by rintro rfl; simp at hz
    have he1 : Nat.beq v 0 = false := Bool.eq_false_iff.mpr (by simp [hv'])
    have he2 : Nat.beq x 0 = false := Bool.eq_false_iff.mpr (by simp [hx])
    rw [he1, he2]
    by_cases hl : top v ≤ t
    · rw [Nat.ble_eq_true_of_le hl]
      exact hz
    have hc : Nat.ble (top v) t = false := Bool.eq_false_iff.mpr (by simpa using hl)
    rw [hc]
    have h0 := labelTop hv hv'
    have hd : top v ≤ 144 := h0.1.2.1.trans (by decide)
    have hf : Fits 144 (halo p (top v)) := fitsOr (slideFits _ _) (slideFits _ _)
    have hit : (Nat.land x (Nat.lor (halo p (top v)) (slide (halo p (top v)) j))).testBit
        z.val = true := by
      rw [Nat.land_eq, Nat.lor_eq, Nat.testBit_and, Nat.testBit_or,
        Bool.and_eq_true, Bool.or_eq_true, slideCell hf hj, inCells,
        haloCell hp hd, haloCell hp hd]
      exact ⟨hz, hr _ h0.1 (Nat.lt_of_not_ge hl)⟩
    exact ih hv.cut hit (fun d hh => hr d ((h0.2.2 d).mp hh).1)

theorem edgeOne {P : Finset Site} {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 45)
    (hm : ∀ x : Site, ¬(x ∈ P ∧ x+d ∈ P)) {y x : Site}
    (h1 : y ∈ insert x P) (h2 : y+d ∈ insert x P) :
    Near P d x := by
  rw [mem_insert] at h1 h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact (posStep hd hu y (h2.trans h1.symm)).elim
  · subst y; exact Or.inl h2
  · exact (nearIff _ _ _).mpr ⟨y, h1, Or.inr h2⟩
  · exact (hm y ⟨h1, h2⟩).elim

theorem shortNe {x : Site} {d k : ℕ} (hd : 1 ≤ d) (hlt : d < k) (hu : k ≤ 45) :
    ¬Near {x} d (x+k) := by
  rw [nearIff]
  rintro ⟨y,hy,he⟩
  rw [mem_singleton] at hy
  subst y
  rcases he with he|he
  · have hz : ((k+d : ℕ) : Site) = 0 := by
      rw [Nat.cast_add]
      exact add_left_cancel ((add_assoc _ _ _).symm.trans (he.trans (add_zero x).symm))
    have hh := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega : k+d < 144), ZMod.val_zero] at hh
    omega
  · have hh := congrArg ZMod.val (add_left_cancel he)
    rw [ZMod.val_natCast_of_lt (by omega : d < 144), ZMod.val_natCast_of_lt
      (by omega : k < 144)] at hh
    omega

theorem edgeTwo {P : Finset Site} {d k : ℕ} (hd : 1 ≤ d) (hlt : d < k)
    (hu : k ≤ 45) (hm : ∀ x : Site, ¬(x ∈ P ∧ x+d ∈ P)) {y x : Site}
    (h1 : y ∈ insert (x+k) (insert x P)) (h2 : y+d ∈ insert (x+k) (insert x P)) :
    Near P d x ∨ Near P d (x+k) := by
  have hd' : d ≤ 45 := by omega
  by_cases hx : Near P d x
  · exact Or.inl hx
  have hn : ∀ z : Site, ¬(z ∈ insert x P ∧ z+d ∈ insert x P) := by
    rintro z ⟨hz,hz'⟩
    exact hx (edgeOne hd hd' hm hz hz')
  have hb := edgeOne hd hd' hn h1 h2
  have hc := shortNe (x := x) hd hlt hu
  unfold Near at hb hc
  rw [mem_insert, mem_insert] at hb
  rw [mem_singleton, mem_singleton] at hc
  exact Or.inr (by unfold Near; tauto)

def Frame.k (s : Frame) := top s.u
def Frame.b1 (s : Frame) := s.b - s.k
def Frame.b2 (s : Frame) := s.b1 - s.k
def Frame.fee (s : Frame) (i : ℕ) := bill 45 s.u s.e (s.n+i)
def Frame.single (s : Frame) (i : ℕ) := s.drop.take i s.k
def Frame.double (s : Frame) (i : ℕ) :=
  (s.single i).take ((i+s.k)%144) s.k
def Frame.front (s : Frame) := halo s.p s.k
def Frame.one (s : Frame) := only s.p (s.b1 - s.fee 2) 0 45 s.front (cut s.u)
def Frame.two (s : Frame) := only s.p (s.b2 - s.fee 3) s.k 45
    (holes s.p s.front s.k) (cut s.u)

def Won (s : Frame) := ∀ H, Valid H s → False
def Sound (f : Walk) := ∀ s : Frame, s.run f = true → Won s

-- A mask can be covered by smaller proved masks. The executable checks
-- the same branch guards for both a closed subtree and a cut at a child.
def Block (s : Frame) (m : ℕ) : Prop :=
  s.u ≠ 0 → s.k + s.fee 1 ≤ s.b → ∀ x : Site, m.testBit x.val = true →
    (s.one.testBit x.val = true → Won (s.single x.val)) ∧
    (s.k + s.fee 2 ≤ s.b1 → s.two.testBit x.val = true → Won (s.double x.val))

theorem blockOr {s : Frame} {a b : ℕ} (ha : Block s a) (hb : Block s b) :
    Block s (Nat.lor a b) := by
  intro h0 h1 z hz
  rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hz
  exact hz.elim (ha h0 h1 z) (hb h0 h1 z)

def visitOne (s : Frame) (m : ℕ) (f : Walk) :=
  visit (fun i => (s.single i).run f) 144 (Nat.land m s.one)
def visitTwo (s : Frame) (m : ℕ) (f : Walk) :=
  visit (fun i => (s.double i).run f) 144 (Nat.land m s.two)

theorem testOK {s : Frame} {m : ℕ} {f : Walk} (h : s.run (test m f) = true)
    (h0 : s.u ≠ 0) (hb : s.k + s.fee 1 ≤ s.b) :
    visitOne s m f = true ∧ (s.k + s.fee 2 ≤ s.b1 → visitTwo s m f = true) := by
  have hg : Nat.beq s.u 0 = false := Bool.eq_false_iff.mpr (by simp [h0])
  have h1 : Nat.ble (s.b+1) (s.k + s.fee 1) = false :=
    Bool.eq_false_iff.mpr fun h' => (Nat.not_succ_le_self _) ((Nat.le_of_ble_eq_true h').trans hb)
  change Bool.rec (motive := fun _ => Bool)
      (Bool.rec
        (Bool.rec false (Bool.rec (visitTwo s m f) true (Nat.ble (s.b1+1) (s.k+s.fee 2)))
          (visitOne s m f))
        true (Nat.ble (s.b+1) (s.k+s.fee 1))) false (Nat.beq s.u 0) = true at h
  rw [hg, h1] at h
  cases hv : visitOne s m f with
  | false =>
    rw [hv] at h
    contradiction
  | true =>
    refine ⟨rfl, fun h2 => ?_⟩
    have he : Nat.ble (s.b1+1) (s.k+s.fee 2) = false :=
      Bool.eq_false_iff.mpr fun h' => (Nat.not_succ_le_self _) ((Nat.le_of_ble_eq_true h').trans h2)
    rw [hv, he] at h
    exact h

theorem runBlock {s : Frame} {m : ℕ} {f : Walk}
    (hf : Sound f) (hm : Fits 144 m) (h : s.run (test m f) = true) :
    Block s m := by
  intro h0 hb x hx
  obtain ⟨h1, h2⟩ := testOK h h0 hb
  constructor
  · intro ho
    apply hf
    exact visit_ok hm.mask h1 x.val (by
      rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true]; exact ⟨hx,ho⟩)
  · intro h2' ht
    apply hf
    exact visit_ok hm.mask (h2 h2') x.val (by
      rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true]; exact ⟨hx,ht⟩)

def same (s : Frame) : Walk := fun p r u e n b =>
  Nat.beq p s.p && Nat.beq r s.r && Nat.beq u s.u &&
    Nat.beq e s.e && Nat.beq n s.n && Nat.beq b s.b

theorem sameSound {s : Frame} (h : Won s) : Sound (same s) := by
  intro t he
  have ht : t = s := by
    cases s
    cases t
    simpa [Frame.run, same, and_assoc] using he
  rw [ht]
  exact h

theorem allFits : Fits 144 allBits := fun i => (bitAll i).mp

theorem partOK {s : Frame} {m : ℕ} {f : Walk}
    (hf : Sound f) (h : s.run (test (Nat.land allBits m) f) = true) :
    Block s m := by
  intro h0 hb x hx
  apply runBlock hf allFits.mask h h0 hb x
  rw [Nat.land_eq, Nat.testBit_and, Bool.and_eq_true, bitAll]
  exact ⟨val144 x, hx⟩

theorem remaining {s : Frame} {H : Site → ℕ} (h : Valid H s)
    {Q : Finset Site} (hq : cells s.p ⊆ Q)
    {i : ℕ} (hi : Q.card = s.n+i) :
    s.fee i ≤ ∑ z ∈ Qᶜ, H z := by
  unfold Frame.fee
  rw [← hi]
  exact outsideBill h.fu h.cost h.missing h.cov hq

theorem forceEdges {s : Frame} {H : Site → ℕ} (h : Valid H s)
    {Q : Finset Site} (hq : cells s.p ⊆ Q)
    {i B : ℕ} (hi : Q.card = s.n+i) (hb : (∑ z ∈ Qᶜ, H z) ≤ B)
    {d : ℕ} (hd : label s.u d) (ht : B - s.fee (i+1) < d) :
    ∃ z : Site, z ∈ Q ∧ z + d ∈ Q := by
  have inc (z : Site) (hz : d ≤ H z) : z ∈ Q := by
    by_contra ho
    have hcount : (insert z Q).card = s.n + (i+1) := by
      rw [card_insert_of_notMem ho, hi, Nat.add_assoc]
    have hh := remaining h (hq.trans (subset_insert _ _)) hcount
    have he := (compInsert _ z ho H).trans_le hb
    omega
  obtain ⟨z,hz,hz'⟩ := h.cov _ hd
  exact ⟨z, inc _ hz, inc _ hz'⟩

theorem payOne {s : Frame} {H : Site → ℕ} (h : Valid H s)
    {x : Site} (hx : x ∉ cells s.p) (hh : s.k ≤ H x) :
    s.k + s.fee 1 ≤ s.b ∧ (∑ z ∈ (insert x (cells s.p))ᶜ, H z) ≤ s.b1 := by
  have hn : (insert x (cells s.p)).card = s.n+1 := by
    rw [card_insert_of_notMem hx, h.size]
  have hp := remaining h (subset_insert _ _) hn
  have hb := (compInsert _ x hx H).trans_le h.budget
  unfold Frame.b1
  omega

theorem ruleOne {s : Frame} {H : Site → ℕ}
    (h : Valid H s) (hn : s.u ≠ 0) (hb : Block s allBits)
    {x : Site} (hx : x ∉ cells s.p) (hh : s.k ≤ H x) (hy : Near (cells s.p) s.k x) :
    False := by
  obtain ⟨hfee,hout⟩ := payOne h hx hh
  have ht := labelTop h.fu hn
  have h1 : s.front.testBit x.val = true :=
    (haloCell h.fp (ht.1.2.1.trans (by decide)) x).mpr hy
  have hit : s.one.testBit x.val = true := by
    refine only_ok h.fp (Nat.zero_le _) 45 h.fu.cut x h1 ?_
    intro d hd hl
    have hcard : (insert x (cells s.p)).card = s.n+1 := by
      rw [card_insert_of_notMem hx, h.size]
    have hold := ((ht.2.2 _).mp hd).1
    obtain ⟨z,hz,hz'⟩ := forceEdges h (subset_insert _ _) hcard hout hold hl
    exact Or.inl (edgeOne hd.1 hd.2.1 (h.missing _ hold) hz hz')
  have hw := (hb hn hfee x ((bitAll _).mpr (val144 _))).1 hit
  exact hw H (validTake (validDrop h hn) hx hh)

theorem ruleTwo {s : Frame} {H : Site → ℕ}
    (h : Valid H s) (hn : s.u ≠ 0) (hb : Block s allBits)
    {x : Site} (hx : x ∉ cells s.p) (hh : s.k ≤ H x) (hy : ¬Near (cells s.p) s.k x)
    (hx' : x + s.k ∉ cells s.p) (hh' : s.k ≤ H (x + s.k))
    (hy' : ¬Near (cells s.p) s.k (x + s.k)) :
    False := by
  obtain ⟨hfee,hout⟩ := payOne h hx hh
  have ht := labelTop h.fu hn
  have hk : s.k ≤ 45 := ht.1.2.1
  have hne : x + s.k ∉ insert x (cells s.p) := by
    rw [mem_insert]
    exact fun hc => hc.elim (posStep ht.1.1 hk x) hx'
  let Q := insert (x+s.k) (insert x (cells s.p))
  have sub : cells s.p ⊆ Q := (subset_insert _ _).trans (subset_insert _ _)
  have hn2 : Q.card = s.n+2 := by
    dsimp only [Q]
    rw [card_insert_of_notMem hne, card_insert_of_notMem hx, h.size]
  have hp := remaining h sub hn2
  have hp2 : H (x+s.k) + (∑ z ∈ Qᶜ, H z) ≤ s.b1 := (compInsert _ _ hne H).trans_le hout
  have hfee2 : s.k + s.fee 2 ≤ s.b1 := (add_le_add hh' hp).trans hp2
  have hout2 : (∑ z ∈ Qᶜ, H z) ≤ s.b2 := by unfold Frame.b2; omega
  have hle : s.k ≤ 144 := hk.trans (by decide)
  have h1 := holes_ok h.fp hle x hx hx' hy hy'
  have hit : s.two.testBit x.val = true := by
    refine only_ok h.fp hle 45 h.fu.cut x h1 ?_
    intro d hd hl
    obtain ⟨hold, hd'⟩ := (ht.2.2 _).mp hd
    have hlt : d < s.k := lt_of_le_of_ne (ht.2.1 d hold) hd'
    obtain ⟨z,hz,hz'⟩ := forceEdges h sub hn2 hout2 hold hl
    exact edgeTwo hd.1 hlt hk (h.missing _ hold) hz hz'
  have hw := (hb hn hfee x ((bitAll _).mpr (val144 _))).2 hfee2 hit
  have hs : Valid H (s.single x.val) := validTake (validDrop h hn) hx hh
  have hz : x + s.k ∉ cells (s.single x.val).p := by
    dsimp only [Frame.single, Frame.take, Frame.drop]
    rw [cellAdd]
    exact hne
  have hv : (x+s.k).val = (x.val + s.k)%144 := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : s.k < 144)]
  have hdoub := validTake hs hz hh'
  rw [hv] at hdoub
  exact hw H hdoub

theorem conclude {s : Frame} (hn : s.u ≠ 0) (hb : Block s allBits) : Won s := by
  intro H h
  have ht : label s.u s.k := (labelTop h.fu hn).1
  -- Use a single new endpoint whenever possible. If this is impossible,
  -- both endpoints of every witness are outside and miss the old halo.
  have miss (x : Site) (hx : x ∉ cells s.p) (hx' : s.k ≤ H x) :
      ¬Near (cells s.p) s.k x := fun hy => ruleOne h hn hb hx hx' hy
  obtain ⟨x,hx,hy⟩ := h.cov s.k ht
  have he := h.missing _ ht x
  have h1 : x ∉ cells s.p := by
    intro hm
    have hout : x+s.k ∉ cells s.p := fun h' => he ⟨hm,h'⟩
    exact miss _ hout hy ((nearIff _ _ _).mpr ⟨x,hm,Or.inr rfl⟩)
  have h2 : x+s.k ∉ cells s.p := fun hm => miss x h1 hx (Or.inl hm)
  exact ruleTwo h hn hb h1 hx (miss x h1 hx) h2 hy (miss _ h2 hy)

theorem recursionOK (l : ℕ) : Sound (check l) := by
  induction l with
  | zero =>
    intro s h
    change false = true at h
    contradiction
  | succ l ih =>
    intro s h
    change s.run (test allBits (check l)) = true at h
    have hn : s.u ≠ 0 := by
      intro he
      cases s with
      | mk p r u e n b =>
        change u = 0 at he
        subst u
        change false = true at h
        contradiction
    exact conclude hn (runBlock ih allFits h)

theorem leaf (s : Frame) (m : ℕ)
    (h : s.run (test (Nat.land allBits m) (check 12)) = true) : Block s m :=
  partOK (recursionOK 12) h

theorem link (s : Frame) (m : ℕ) {t : Frame} (ht : Won t)
    (h : s.run (test (Nat.land allBits m) (same t)) = true) : Block s m :=
  partOK (sameSound ht) h

theorem joinBlocks (s : Frame) {m : ℕ} (h : Block s m)
    (he : m = allBits) (hne : s.u ≠ 0) : Won s :=
  conclude hne (he ▸ h)

-- At the empty frame, every distance in [1,45] is required. Subsequent
-- insertions only forget requirements that could already be realized.
def startFrame (b : ℕ) : Frame := ⟨0,0,2^45-1,0,0,b⟩

theorem emptyOK {H : Site → ℕ} {B : ℕ} (hs : (∑ z, H z) ≤ B)
    (hc : ∀ d, 1 ≤ d → d ≤ 45 → ∃ z : Site, d ≤ H z ∧ d ≤ H (z+d)) :
    Valid H (startFrame B) := by
  have empty : cells 0 = ∅ := by ext; simp [cells]
  constructor
  · intro i hi
    change Nat.testBit 0 i = true at hi
    simp at hi
  · intro i hi
    change Nat.testBit 0 i = true at hi
    simp at hi
  · intro i hi
    change (2^45 - 1 : ℕ).testBit i = true at hi
    rwa [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
  · intro x
    simp [startFrame,empty]
  · simp [startFrame,empty]
  · simp [startFrame,empty,pairCost]
  · intro d hd x
    simp [startFrame,empty]
  · exact fun d hd => hc d hd.1 hd.2.1
  · simpa [startFrame,empty] using hs

-- The four-high-sites hypothesis does not say that the 46-witness
-- avoids the two fixed sites. We insert its endpoints only when new.
def Frame.addHigh (s : Frame) (x : Site) : Frame :=
  if s.p.testBit x.val then s else s.take x.val 45

def caseFrame (i : ℕ) : Frame :=
  ((((startFrame 442).take 0 45).take 47 45).addHigh (i : Site)).addHigh (i+46 : Site)

theorem addHighOK {H : Site → ℕ} {s : Frame} (h : Valid H s) {x : Site} (hx : 45 ≤ H x) :
    Valid H (s.addHigh x) := by
  unfold Frame.addHigh
  split
  · exact h
  · rename_i hh
    exact validTake h (mt (inCells _ _).mp hh) hx

theorem givenPair {H : Site → ℕ} (hs : (∑ z, H z) ≤ 442)
    (hc : ∀ d, 1 ≤ d → d ≤ 45 → ∃ z : Site, d ≤ H z ∧ d ≤ H (z+d))
    (h0 : 45 ≤ H 0) (h47 : 45 ≤ H 47) (z : Site)
    (hx : 45 ≤ H z) (hy : 45 ≤ H (z+46)) :
    Valid H (caseFrame z.val) := by
  have h := emptyOK hs hc
  have h' := validTake h (by simp [startFrame,cells] : (0 : Site) ∉ cells (startFrame 442).p) h0
  have he : (47 : Site) ∉ cells ((startFrame 442).take (0 : Site).val 45).p := by
    dsimp only [Frame.take]
    rw [cellAdd]
    simp [startFrame,cells,show (47 : Site) ≠ 0 by decide]
  unfold caseFrame
  rw [ZMod.natCast_zmod_val]
  exact addHighOK (addHighOK (validTake h' he h47) hx) hy

theorem canonical46 (z : Site) :
    (z.val ≤ 72 ∧ z.val ≠ 1) ∨ ((1-z).val ≤ 72 ∧ (1-z).val ≠ 1) := by
  rw [vdiff, show (1 : Site).val = 1 by decide]
  have := val144 z
  omega

theorem clippedBound
    (wins : ∀ i : ℕ, i ≤ 72 → i ≠ 1 → Won (caseFrame i))
    {H : Site → ℕ} (h0 : 45 ≤ H 0) (h47 : 45 ≤ H 47)
    (hc : ∀ d, 1 ≤ d → d ≤ 45 → ∃ z : Site, d ≤ H z ∧ d ≤ H (z+d))
    (z : Site) (hx : 45 ≤ H z) (hy : 45 ≤ H (z+46)) :
    443 ≤ ∑ w, H w := by
  by_contra h
  have hs : (∑ w, H w) ≤ 442 := by omega
  rcases canonical46 z with ha|ha
  · exact wins _ ha.1 ha.2 H (givenPair hs hc h0 h47 z hx hy)
  let J : Site → ℕ := fun w => H (47-w)
  have hs' : (∑ w, J w) ≤ 442 := (Equiv.sum_comp (Equiv.subLeft (47 : Site)) H).trans_le hs
  have hc' : ∀ d, 1 ≤ d → d ≤ 45 → ∃ w : Site, d ≤ J w ∧ d ≤ J (w+d) := by
    intro d hd hu
    obtain ⟨w,hw,hw'⟩ := hc d hd hu
    refine ⟨47-(w+d),?_,?_⟩
    · dsimp only [J]
      rw [show (47 : Site) - (47 - (w+d)) = w+d by ring]
      exact hw'
    · dsimp only [J]
      rw [show (47 : Site) - (47 - (w+d)+d) = w by ring]
      exact hw
  have hzero : 45 ≤ J 0 := by simpa [J] using h47
  have hlast : 45 ≤ J 47 := by simpa [J] using h0
  have hleft : 45 ≤ J (1-z) := by
    dsimp only [J]
    rw [show (47 : Site) - (1-z) = z+46 by ring]
    exact hy
  have hright : 45 ≤ J (1-z+46) := by
    dsimp only [J]
    rw [show (47 : Site) - (1-z+46) = z by ring]
    exact hx
  exact wins _ ha.1 ha.2 J (givenPair hs' hc' hzero hlast _ hleft hright)

theorem highFour (M : Site → ℕ) (m0 : M 0 = 47) (m47 : M 47 = 47)
    (h4 : 4 ≤ (univ.filter fun z : Site => 46 ≤ M z).card)
    (cover : ∀ d ∈ Icc 1 47, ∃ z : Site, d ≤ M z ∧ d ≤ M (z+d))
    (wins : ∀ i : ℕ, i ≤ 72 → i ≠ 1 → Won (caseFrame i)) :
    449 ≤ ∑ z, M z := by
  let H := fun z => min (M z) 45
  have hc : ∀ d, 1 ≤ d → d ≤ 45 → ∃ z : Site, d ≤ H z ∧ d ≤ H (z+d) := by
    intro d hd hu
    obtain ⟨z,hz,hz'⟩ := cover d (mem_Icc.mpr ⟨hd, by omega⟩)
    exact ⟨z, le_min hz hu, le_min hz' hu⟩
  obtain ⟨x,hx,hx'⟩ := cover 46 (by decide)
  have he : 46 ≤ M (x+46) := by simpa using hx'
  have hclip : 443 ≤ ∑ z, H z :=
    clippedBound wins (le_min (by omega) le_rfl) (le_min (by omega) le_rfl)
      hc x (le_min (by omega) le_rfl) (le_min (by omega) le_rfl)
  have hdiff (z : Site) :
      H z + (if 46 ≤ M z then 1 else 0) +
      (if z = 0 then 1 else 0) + (if z = 47 then 1 else 0) ≤ M z := by
    by_cases ha : z = 0
    · subst z
      simp [H,m0,show (0 : Site) ≠ 47 by decide]
    by_cases hb : z = 47
    · subst z
      simp [H,m47,show (47 : Site) ≠ 0 by decide]
    dsimp only [H]
    rw [if_neg ha,if_neg hb]
    split <;> omega
  have hu := sum_le_sum (s := univ) (fun z _ => hdiff z)
  simp only [sum_add_distrib] at hu
  have hi : (∑ z : Site, if 46 ≤ M z then 1 else 0 : ℕ) =
      (univ.filter fun z : Site => 46 ≤ M z).card := by
    rw [← sum_filter]
    simp
  rw [hi] at hu
  simp only [sum_ite_eq',mem_univ,ite_true] at hu
  omega

-- Kernel certificates. Every named frame is proved infeasible.
def tight0 : Frame := ⟨0xc0000000000b, 0xa00000000006000000000000000000000001, 0x3fffffffff8, 39338, 5, 218⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight0b0 : Block tight0 0x800000001200000000010000040400000000 :=
  leaf tight0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight0b1 : Block tight0 0x280000000000000002a0000000030 :=
  leaf tight0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight0b2 : Block tight0 0x7ffffffd6dfffffffffeffffd1fbffffffcf :=
  leaf tight0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight0done : Won tight0 :=
  joinBlocks tight0 (blockOr tight0b0 (blockOr tight0b1 tight0b2)) (by decide +kernel) (by decide +kernel)

def tight1 : Frame := ⟨0xd00000000003, 0x800000000016000000000000000000000001, 0x3fffffffff8, 39338, 5, 218⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight1b0 : Block tight1 0x800000080000006000000000020000000020 :=
  leaf tight1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight1b1 : Block tight1 0x50000000000000000c1000000014 :=
  leaf tight1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight1b2 : Block tight1 0x7ffffff7afffff9ffffffffff1efffffffcb :=
  leaf tight1 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight1done : Won tight1 :=
  joinBlocks tight1 (blockOr tight1b0 (blockOr tight1b1 tight1b2)) (by decide +kernel) (by decide +kernel)

def tight2 : Frame := ⟨0xc00000000003, 0x800000000006000000000000000000000001, 0xffffffffffe, 25292, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight2b0 : Block tight2 0x130000000000000200000000000 :=
  leaf tight2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight2b1 : Block tight2 0xc0000000000080000000004 :=
  leaf tight2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight2b2 : Block tight2 0xde00000000000000073000000000 :=
  leaf tight2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight2b3 : Block tight2 0xe3cf83ff2000003fffffc00000cffc1f0000 :=
  leaf tight2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight2b4 : Block tight2 0x1c307c0000cff3c000003fffc00003e0fff3 :=
  leaf tight2 _ (by decide +kernel)

theorem tight2e0 : Block tight2 0x100000000000 :=
  link tight2 _ tight1done (by decide +kernel)

theorem tight2e1 : Block tight2 0x8 :=
  link tight2 _ tight0done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight2done : Won tight2 :=
  joinBlocks tight2 (blockOr (blockOr tight2b0 (blockOr tight2b1 tight2b2)) (blockOr (blockOr tight2b3 tight2b4) (blockOr tight2e0 tight2e1))) (by decide +kernel) (by decide +kernel)

def tight3 : Frame := ⟨0xc0000000000d, 0x600000000006000000000000000000000001, 0x3fffffffff8, 39824, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight3b0 : Block tight3 0x1100000000000000100000000020 :=
  leaf tight3 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight3b1 : Block tight3 0x2020200000000000000060000000010 :=
  leaf tight3 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight3b2 : Block tight3 0xfffffdfdecffffffffffffffe9ffffffffcf :=
  leaf tight3 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight3done : Won tight3 :=
  joinBlocks tight3 (blockOr tight3b0 (blockOr tight3b1 tight3b2)) (by decide +kernel) (by decide +kernel)

def tight4 : Frame := ⟨0xc00000000055, 0x540000000006000000000000000000000001, 0x57fffffffc0, 56210, 6, 178⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight4b0 : Block tight4 0x1000240000000004000000008000000000 :=
  leaf tight4 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight4b1 : Block tight4 0xf00008800000000000000042000000080 :=
  leaf tight4 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight4b2 : Block tight4 0xe0105700000000000000020000000100 :=
  leaf tight4 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight4b3 : Block tight4 0xc0000008200000202a000000085c00000000 :=
  leaf tight4 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight4b4 : Block tight4 0x3fe01fc300ffffdfd1fffffff103fffffe7f :=
  leaf tight4 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight4done : Won tight4 :=
  joinBlocks tight4 (blockOr (blockOr tight4b0 tight4b1) (blockOr tight4b2 (blockOr tight4b3 tight4b4))) (by decide +kernel) (by decide +kernel)

def tight5 : Frame := ⟨0xc30000000015, 0x500000000186000000000000000000000001, 0x43ffffffc00, 88558, 7, 138⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight5b0 : Block tight5 0x100028000000018000000002800001800 :=
  leaf tight5 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight5b1 : Block tight5 0xfffefffd7fffffffe7ffffffffd7ffffe7ff :=
  leaf tight5 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight5done : Won tight5 :=
  joinBlocks tight5 (blockOr tight5b0 tight5b1) (by decide +kernel) (by decide +kernel)

def tight6 : Frame := ⟨0x1000000000000000c20000000015, 0x500000000086000000000000001000000001, 0x47ffffffc00, 90810, 7, 138⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight6b0 : Block tight6 0xf8003c02800000061200000000af00001000 :=
  leaf tight6 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight6b1 : Block tight6 0x7ffc3fd7ffffff9edffffffff50ffffefff :=
  leaf tight6 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight6done : Won tight6 :=
  joinBlocks tight6 (blockOr tight6b0 tight6b1) (by decide +kernel) (by decide +kernel)

def tight7 : Frame := ⟨0xc20000000015, 0x500000000086000000000000000000000001, 0x47ffffffea0, 64166, 6, 178⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight7b0 : Block tight7 0x1200000000000000000400000000c0 :=
  leaf tight7 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight7b1 : Block tight7 0x81e003e90400000283400000107a00000002 :=
  leaf tight7 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight7b2 : Block tight7 0x7e1ffc04ebfffffd7cbfffffea85ffffff3d :=
  leaf tight7 _ (by decide +kernel)

theorem tight7e0 : Block tight7 0x10000000000 :=
  link tight7 _ tight5done (by decide +kernel)

theorem tight7e1 : Block tight7 0x1000000000000000000000000000 :=
  link tight7 _ tight6done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight7done : Won tight7 :=
  joinBlocks tight7 (blockOr (blockOr tight7b0 tight7b1) (blockOr tight7b2 (blockOr tight7e0 tight7e1))) (by decide +kernel) (by decide +kernel)

def tight8 : Frame := ⟨0xc80000000015, 0x500000000026000000000000000000000001, 0x1ffffffffa0, 62848, 6, 178⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight8b0 : Block tight8 0x10000008000000001500000000c0 :=
  leaf tight8 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight8b1 : Block tight8 0xffffffffeffffff7ffffffffeaffffffff3f :=
  leaf tight8 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight8done : Won tight8 :=
  joinBlocks tight8 (blockOr tight8b0 tight8b1) (by decide +kernel) (by decide +kernel)

def tight9 : Frame := ⟨0x8000000000c00000000015, 0x500000000006000000000200000000000001, 0x5ffffffffc0, 62276, 6, 178⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight9b0 : Block tight9 0xe0004000200000300a000000008020000100 :=
  leaf tight9 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight9b1 : Block tight9 0x1fffbfffdfffffcff5ffffffff7fdffffeff :=
  leaf tight9 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight9done : Won tight9 :=
  joinBlocks tight9 (blockOr tight9b0 tight9b1) (by decide +kernel) (by decide +kernel)

def tight10 : Frame := ⟨0x800000000000000c10000000015, 0x500000000106000000000000002000000001, 0x53ffffffc00, 91720, 7, 138⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight10b0 : Block tight10 0xfffffcfbf7ffffffabffff0000ac00001800 :=
  leaf tight10 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight10b1 : Block tight10 0x30408000000540000ffff53ffffe7ff :=
  leaf tight10 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight10done : Won tight10 :=
  joinBlocks tight10 (blockOr tight10b0 tight10b1) (by decide +kernel) (by decide +kernel)

def tight11 : Frame := ⟨0x800000000000000c00000000015, 0x500000000006000000000000002000000001, 0x5fffffffea0, 66936, 6, 178⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight11b0 : Block tight11 0x400000001000000000000000044800000000 :=
  leaf tight11 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight11b1 : Block tight11 0xbfffffffeffffffffffffffffab7ffffffff :=
  leaf tight11 _ (by decide +kernel)

theorem tight11e0 : Block tight11 0x10000000000 :=
  link tight11 _ tight10done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight11done : Won tight11 :=
  joinBlocks tight11 (blockOr tight11b0 (blockOr tight11b1 tight11e0)) (by decide +kernel) (by decide +kernel)

def tight12 : Frame := ⟨0xc00000000015, 0x500000000006000000000000000000000001, 0x5fffffffff0, 40396, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight12b0 : Block tight12 0x4000000000000000020000000a2 :=
  leaf tight12 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight12b1 : Block tight12 0x417f000000000000008080000000 :=
  leaf tight12 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight12b2 : Block tight12 0x200fe000008a000010000000000 :=
  leaf tight12 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight12b3 : Block tight12 0x28000000008000000204000000000 :=
  leaf tight12 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight12b4 : Block tight12 0x10080000007b00000040000000000 :=
  leaf tight12 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight12b5 : Block tight12 0x2c0000014280401f80001400000000 :=
  leaf tight12 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight12b6 : Block tight12 0xc40003d0000000054000007f000b40000000 :=
  leaf tight12 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight12b7 : Block tight12 0x3bfffc003000003830074000d0003fffff1d :=
  leaf tight12 _ (by decide +kernel)

theorem tight12e0 : Block tight12 0x20000000000 :=
  link tight12 _ tight7done (by decide +kernel)

theorem tight12e1 : Block tight12 0x40 :=
  link tight12 _ tight4done (by decide +kernel)

theorem tight12e2 : Block tight12 0x800000000000000000000000000 :=
  link tight12 _ tight11done (by decide +kernel)

theorem tight12e3 : Block tight12 0x8000000000000000000000 :=
  link tight12 _ tight9done (by decide +kernel)

theorem tight12e4 : Block tight12 0x80000000000 :=
  link tight12 _ tight8done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight12done : Won tight12 :=
  joinBlocks tight12 (blockOr (blockOr (blockOr tight12b0 (blockOr tight12b1 tight12b2)) (blockOr tight12b3 (blockOr tight12b4 tight12b5))) (blockOr (blockOr tight12b6 (blockOr tight12b7 tight12e0)) (blockOr (blockOr tight12e1 tight12e2) (blockOr tight12e3 tight12e4)))) (by decide +kernel) (by decide +kernel)

def tight13 : Frame := ⟨0xc80000000015, 0x500000000026000000000000000000000001, 0x1ffffffffa0, 62848, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight13b0 : Block tight13 0x37014000008020000000508000000c0 :=
  leaf tight13 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight13b1 : Block tight13 0xfffffc8febfffff7fdfffffffaf7ffffff3f :=
  leaf tight13 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight13done : Won tight13 :=
  joinBlocks tight13 (blockOr tight13b0 tight13b1) (by decide +kernel) (by decide +kernel)

def tight14 : Frame := ⟨0xcc0000000005, 0x400000000066000000000000000000000001, 0xffffffffc0, 56074, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight14b0 : Block tight14 0x800000040000000000000000008000000100 :=
  leaf tight14 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight14b1 : Block tight14 0x400020000000000280000000000000000090 :=
  leaf tight14 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight14b2 : Block tight14 0x380800002560000000037000000808 :=
  leaf tight14 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight14b3 : Block tight14 0x3fffdfc3f7ffffd81ffffffffc0ffffff667 :=
  leaf tight14 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight14done : Won tight14 :=
  joinBlocks tight14 (blockOr (blockOr tight14b0 tight14b1) (blockOr tight14b2 tight14b3)) (by decide +kernel) (by decide +kernel)

def tight15 : Frame := ⟨0x2000000000c80000000005, 0x400000000026000000000800000000000001, 0x1ffffffff20, 67262, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight15b0 : Block tight15 0x21000000008800000000000000000840 :=
  leaf tight15 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight15b1 : Block tight15 0xffffdeffffffff77fffffffffffffffff7bf :=
  leaf tight15 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight15done : Won tight15 :=
  joinBlocks tight15 (blockOr tight15b0 tight15b1) (by decide +kernel) (by decide +kernel)

def tight16 : Frame := ⟨0x100000000000000c80000000005, 0x400000000026000000000000010000000001, 0x1ffffffffc0, 62664, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight16b0 : Block tight16 0xfffe07fc0a000027c3e2000002eff0000180 :=
  leaf tight16 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight16b1 : Block tight16 0x1f803f5ffffd83c1dfffffd100ffffe7f :=
  leaf tight16 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight16done : Won tight16 :=
  joinBlocks tight16 (blockOr tight16b0 tight16b1) (by decide +kernel) (by decide +kernel)

def tight17 : Frame := ⟨0xc80000000005, 0x400000000026000000000000000000000001, 0x1ffffffffe8, 40648, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight17b0 : Block tight17 0x8000000000100000000000000020 :=
  leaf tight17 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight17b1 : Block tight17 0x100000000000000000100000000002 :=
  leaf tight17 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight17b2 : Block tight17 0x2000000000000000018400000000 :=
  leaf tight17 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight17b3 : Block tight17 0x475040000000000000022800000080 :=
  leaf tight17 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight17b4 : Block tight17 0x67a80000001fffeb00000053e0000700 :=
  leaf tight17 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight17b5 : Block tight17 0xffff98000ebfffc00004ffffe8001ffff84d :=
  leaf tight17 _ (by decide +kernel)

theorem tight17e0 : Block tight17 0x40000000000 :=
  link tight17 _ tight14done (by decide +kernel)

theorem tight17e1 : Block tight17 0x2000000000000000000000 :=
  link tight17 _ tight15done (by decide +kernel)

theorem tight17e2 : Block tight17 0x10 :=
  link tight17 _ tight13done (by decide +kernel)

theorem tight17e3 : Block tight17 0x100000000000000000000000000 :=
  link tight17 _ tight16done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight17done : Won tight17 :=
  joinBlocks tight17 (blockOr (blockOr (blockOr tight17b0 tight17b1) (blockOr tight17b2 (blockOr tight17b3 tight17b4))) (blockOr (blockOr tight17b5 tight17e0) (blockOr tight17e1 (blockOr tight17e2 tight17e3)))) (by decide +kernel) (by decide +kernel)

def tight18 : Frame := ⟨0xe00000000025, 0x48000000000e000000000000000000000001, 0x2ffffffffc0, 62178, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight18b0 : Block tight18 0x800000000000003000000000008000000140 :=
  leaf tight18 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight18b1 : Block tight18 0x7fffffffffffffcfffffffffff7ffffffebf :=
  leaf tight18 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight18done : Won tight18 :=
  joinBlocks tight18 (blockOr tight18b0 tight18b1) (by decide +kernel) (by decide +kernel)

def tight19 : Frame := ⟨0xe00000000005, 0x40000000000e000000000000000000000001, 0x7fffffffff8, 39506, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight19b0 : Block tight19 0x800004000000008000000000108000000000 :=
  leaf tight19 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight19b1 : Block tight19 0x13100000000020000065000000010 :=
  leaf tight19 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight19b2 : Block tight19 0x7ffffbfeceffff7ffffdffffe92fffffffcf :=
  leaf tight19 _ (by decide +kernel)

theorem tight19e0 : Block tight19 0x20 :=
  link tight19 _ tight18done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight19done : Won tight19 :=
  joinBlocks tight19 (blockOr (blockOr tight19b0 tight19b1) (blockOr tight19b2 tight19e0)) (by decide +kernel) (by decide +kernel)

def tight20 : Frame := ⟨0x20000000000c00000000045, 0x440000000006000000000080000000000001, 0x57fffffffc0, 64040, 6, 178⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight20b0 : Block tight20 0xc001fefc8800003f4e00000000ff40000100 :=
  leaf tight20 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight20b1 : Block tight20 0x3ffe010377ffffc0b1ffffffff00bffffeff :=
  leaf tight20 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight20done : Won tight20 :=
  joinBlocks tight20 (blockOr tight20b0 tight20b1) (by decide +kernel) (by decide +kernel)

def tight21 : Frame := ⟨0x20000000000c00000000005, 0x400000000006000000000080000000000001, 0x7fffffffff0, 46558, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight21b0 : Block tight21 0x800400000200008000000000000000000000 :=
  leaf tight21 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight21b1 : Block tight21 0xfc0000041e7000001020000000020 :=
  leaf tight21 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight21b2 : Block tight21 0x7ffbfff03dffff3e18fffffefdffffffff9f :=
  leaf tight21 _ (by decide +kernel)

theorem tight21e0 : Block tight21 0x40 :=
  link tight21 _ tight20done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight21done : Won tight21 :=
  joinBlocks tight21 (blockOr (blockOr tight21b0 tight21b1) (blockOr tight21b2 tight21e0)) (by decide +kernel) (by decide +kernel)

def tight22 : Frame := ⟨0x80000000000000c00000000005, 0x400000000006000000000000020000000001, 0x7ffffffffe8, 46404, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight22b0 : Block tight22 0x8000000000000000040000000000 :=
  leaf tight22 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight22b1 : Block tight22 0x1010000408001200011a000000002 :=
  leaf tight22 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight22b2 : Block tight22 0xfffffffe7effffbf7ffedfffea5ffffffffd :=
  leaf tight22 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight22done : Won tight22 :=
  joinBlocks tight22 (blockOr tight22b0 (blockOr tight22b1 tight22b2)) (by decide +kernel) (by decide +kernel)

def tight23 : Frame := ⟨0x2000000000c40000000005, 0x400000000046000000000800000000000001, 0x4ffffffff10, 67660, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight23b0 : Block tight23 0x408b00800008c0000000002100000060 :=
  leaf tight23 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight23b1 : Block tight23 0xffffbf74ff7ffff73fffffffffdeffffff9f :=
  leaf tight23 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight23done : Won tight23 :=
  joinBlocks tight23 (blockOr tight23b0 tight23b1) (by decide +kernel) (by decide +kernel)

def tight24 : Frame := ⟨0x400000000000000c00000000025, 0x480000000006000000000000004000000001, 0x2ffffffff40, 67572, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight24b0 : Block tight24 0x84000000804080000028000000000 :=
  leaf tight24 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight24b1 : Block tight24 0xfffffff7bffffff7fbf7fffffd7fffffffff :=
  leaf tight24 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight24done : Won tight24 :=
  joinBlocks tight24 (blockOr tight24b0 tight24b1) (by decide +kernel) (by decide +kernel)

def tight25 : Frame := ⟨0xc00000000005, 0x400000000006000000000000000000000001, 0x7fffffffffc, 25830, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b0 : Block tight25 0x100000000000000000000010000000002 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b1 : Block tight25 0x800000000000000000020000000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b2 : Block tight25 0x4100000000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b3 : Block tight25 0x805fe00000200000000000400000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b4 : Block tight25 0x120001800000003fc000000000000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b5 : Block tight25 0x3120000200000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b6 : Block tight25 0x40005000000000000000000000100000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b7 : Block tight25 0x20000000000000000000009000000020 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b8 : Block tight25 0x20000000000000000002400001000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b9 : Block tight25 0x40000080000002180000000000000000000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b10 : Block tight25 0x400000000000010400408000000000000000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b11 : Block tight25 0x40000000840900000000003000000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b12 : Block tight25 0x600000000000223000000000800000000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b13 : Block tight25 0x1000000000100e0000000200000000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b14 : Block tight25 0x4080e00000001000002000000010000000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b15 : Block tight25 0x180130000000400000000000000c00c0000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b16 : Block tight25 0x28200000002000400800000000000000c000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b17 : Block tight25 0x20004000000000004014800000008812000 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b18 : Block tight25 0x101800000000008000000000000004020b00 :=
  leaf tight25 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight25b19 : Block tight25 0x800008000300000000001400c000000004c5 :=
  leaf tight25 _ (by decide +kernel)

theorem tight25e0 : Block tight25 0x10 :=
  link tight25 _ tight12done (by decide +kernel)

theorem tight25e1 : Block tight25 0x80000000000 :=
  link tight25 _ tight17done (by decide +kernel)

theorem tight25e2 : Block tight25 0x200000000000 :=
  link tight25 _ tight19done (by decide +kernel)

theorem tight25e3 : Block tight25 0x20000000000000000000000 :=
  link tight25 _ tight21done (by decide +kernel)

theorem tight25e4 : Block tight25 0x8 :=
  link tight25 _ tight3done (by decide +kernel)

theorem tight25e5 : Block tight25 0x80000000000000000000000000 :=
  link tight25 _ tight22done (by decide +kernel)

theorem tight25e6 : Block tight25 0x400000000000000000000000000 :=
  link tight25 _ tight24done (by decide +kernel)

theorem tight25e7 : Block tight25 0x40000000000 :=
  link tight25 _ tight23done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight25done : Won tight25 :=
  joinBlocks tight25 (blockOr (blockOr (blockOr (blockOr tight25b0 (blockOr tight25b1 tight25b2)) (blockOr (blockOr tight25b3 tight25b4) (blockOr tight25b5 tight25b6))) (blockOr (blockOr tight25b7 (blockOr tight25b8 tight25b9)) (blockOr (blockOr tight25b10 tight25b11) (blockOr tight25b12 tight25b13)))) (blockOr (blockOr (blockOr tight25b14 (blockOr tight25b15 tight25b16)) (blockOr (blockOr tight25b17 tight25b18) (blockOr tight25b19 tight25e0))) (blockOr (blockOr tight25e1 (blockOr tight25e2 tight25e3)) (blockOr (blockOr tight25e4 tight25e5) (blockOr tight25e6 tight25e7))))) (by decide +kernel) (by decide +kernel)

def tight26 : Frame := ⟨0xe00000000025, 0x48000000000e000000000000000000000001, 0x2ffffffffc0, 62178, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight26b0 : Block tight26 0x800010440000001000000000008000000180 :=
  leaf tight26 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight26b1 : Block tight26 0x7fffefbbffffffefffffffffff7ffffffe7f :=
  leaf tight26 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight26done : Won tight26 :=
  joinBlocks tight26 (blockOr tight26b0 tight26b1) (by decide +kernel) (by decide +kernel)

def tight27 : Frame := ⟨0xe00000000005, 0x40000000000e000000000000000000000001, 0x7fffffffff8, 39506, 5, 218⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight27b0 : Block tight27 0x18000020000104000000010 :=
  leaf tight27 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight27b1 : Block tight27 0x8000011ff100000bd34000000fb800000008 :=
  leaf tight27 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight27b2 : Block tight27 0x7ffffee00efffe742cbdffffe007ffffffc7 :=
  leaf tight27 _ (by decide +kernel)

theorem tight27e0 : Block tight27 0x20 :=
  link tight27 _ tight26done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight27done : Won tight27 :=
  joinBlocks tight27 (blockOr (blockOr tight27b0 tight27b1) (blockOr tight27b2 tight27e0)) (by decide +kernel) (by decide +kernel)

def tight28 : Frame := ⟨0xe00000000029, 0x28000000000e000000000000000000000001, 0x2ffffffffc0, 62818, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight28b0 : Block tight28 0x4000003000000000020040000100 :=
  leaf tight28 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight28b1 : Block tight28 0xffffffffbfffffcffffffffffdffbffffeff :=
  leaf tight28 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight28done : Won tight28 :=
  joinBlocks tight28 (blockOr tight28b0 tight28b1) (by decide +kernel) (by decide +kernel)

def tight29 : Frame := ⟨0xe00000000249, 0x24800000000e000000000000000000000001, 0x36ffffffc00, 88720, 7, 139⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight29b0 : Block tight29 0xf007f4402000000100000000004800001800 :=
  leaf tight29 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight29b1 : Block tight29 0xff80bbfdffffffeffffffffffb7ffffe7ff :=
  leaf tight29 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight29done : Won tight29 :=
  joinBlocks tight29 (blockOr tight29b0 tight29b1) (by decide +kernel) (by decide +kernel)

def tight30 : Frame := ⟨0x800000000e00000000049, 0x24000000000e000000002000000000000001, 0x37ffffffc00, 89902, 7, 139⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight30b0 : Block tight30 0x490000000300000001020800001800 :=
  leaf tight30 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight30b1 : Block tight30 0xffffffb6fffffffcfffffffefdf7ffffe7ff :=
  leaf tight30 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight30done : Won tight30 :=
  joinBlocks tight30 (blockOr tight30b0 tight30b1) (by decide +kernel) (by decide +kernel)

def tight31 : Frame := ⟨0xe00000000049, 0x24000000000e000000000000000000000001, 0x37fffffff80, 63494, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight31b0 : Block tight31 0x800002000000001000000000004000000000 :=
  leaf tight31 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight31b1 : Block tight31 0x4000000020000000000000000a0000000100 :=
  leaf tight31 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight31b2 : Block tight31 0x380000110000000600000000100000000400 :=
  leaf tight31 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight31b3 : Block tight31 0x7fffdeedfffffe1ffffffffe5bffffff8ff :=
  leaf tight31 _ (by decide +kernel)

theorem tight31e0 : Block tight31 0x200 :=
  link tight31 _ tight29done (by decide +kernel)

theorem tight31e1 : Block tight31 0x800000000000000000000 :=
  link tight31 _ tight30done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight31done : Won tight31 :=
  joinBlocks tight31 (blockOr (blockOr tight31b0 (blockOr tight31b1 tight31b2)) (blockOr tight31b3 (blockOr tight31e0 tight31e1))) (by decide +kernel) (by decide +kernel)

def tight32 : Frame := ⟨0xe20000000009, 0x20000000008e000000000000000000000001, 0x7fffffff60, 56582, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight32b0 : Block tight32 0xc000060500000062200000000190000000c0 :=
  leaf tight32 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight32b1 : Block tight32 0x3ffff9faffffff9ddffffffffe6fffffff3f :=
  leaf tight32 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight32done : Won tight32 :=
  joinBlocks tight32 (blockOr tight32b0 tight32b1) (by decide +kernel) (by decide +kernel)

def tight33 : Frame := ⟨0xf00000000009, 0x20000000001e000000000000000000000001, 0x3ffffffffe0, 54654, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight33b0 : Block tight33 0x8000002108000028400000000900000000c0 :=
  leaf tight33 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight33b1 : Block tight33 0x7fffffdef7ffffd7bffffffff6ffffffff3f :=
  leaf tight33 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight33done : Won tight33 :=
  joinBlocks tight33 (blockOr tight33b0 tight33b1) (by decide +kernel) (by decide +kernel)

def tight34 : Frame := ⟨0x4000000000e00000000209, 0x20800000000e000000000400000000000001, 0x36ffffffc00, 92600, 7, 139⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight34b0 : Block tight34 0xfffffe7fffffffb7dbfffffc104f00001c00 :=
  leaf tight34 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight34b1 : Block tight34 0x1800000004824000003efb0ffffe3ff :=
  leaf tight34 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight34done : Won tight34 :=
  joinBlocks tight34 (blockOr tight34b0 tight34b1) (by decide +kernel) (by decide +kernel)

def tight35 : Frame := ⟨0x4000000000e00000000009, 0x20000000000e000000000400000000000001, 0x3ffffffff80, 67118, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight35b0 : Block tight35 0x2800000000000000000100 :=
  leaf tight35 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight35b1 : Block tight35 0xc00010202000001500000000004000000000 :=
  leaf tight35 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight35b2 : Block tight35 0x3fffefdfdfffffc2ffffffffffbffffffcff :=
  leaf tight35 _ (by decide +kernel)

theorem tight35e0 : Block tight35 0x200 :=
  link tight35 _ tight34done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight35done : Won tight35 :=
  joinBlocks tight35 (blockOr (blockOr tight35b0 tight35b1) (blockOr tight35b2 tight35e0)) (by decide +kernel) (by decide +kernel)

def tight36 : Frame := ⟨0xe00000000009, 0x20000000000e000000000000000000000001, 0x3fffffffff0, 40230, 5, 218⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight36b0 : Block tight36 0x80000000400000800000000010000000000 :=
  leaf tight36 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight36b1 : Block tight36 0x800000000000008000080000000000000090 :=
  leaf tight36 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight36b2 : Block tight36 0x700008044200000000000000080000000000 :=
  leaf tight36 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight36b3 : Block tight36 0x281800020a0000000004800000000 :=
  leaf tight36 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight36b4 : Block tight36 0x79000000060180000004a000000800 :=
  leaf tight36 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight36b5 : Block tight36 0x2000780000000115e7000000017c0008400 :=
  leaf tight36 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight36b6 : Block tight36 0x5fff000387fff000007ffffe0003fff730f :=
  leaf tight36 _ (by decide +kernel)

theorem tight36e0 : Block tight36 0x40 :=
  link tight36 _ tight31done (by decide +kernel)

theorem tight36e1 : Block tight36 0x4000000000000000000000 :=
  link tight36 _ tight35done (by decide +kernel)

theorem tight36e2 : Block tight36 0x100000000000 :=
  link tight36 _ tight33done (by decide +kernel)

theorem tight36e3 : Block tight36 0x20000000000 :=
  link tight36 _ tight32done (by decide +kernel)

theorem tight36e4 : Block tight36 0x20 :=
  link tight36 _ tight28done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight36done : Won tight36 :=
  joinBlocks tight36 (blockOr (blockOr (blockOr tight36b0 (blockOr tight36b1 tight36b2)) (blockOr tight36b3 (blockOr tight36b4 tight36b5))) (blockOr (blockOr tight36b6 (blockOr tight36e0 tight36e1)) (blockOr tight36e2 (blockOr tight36e3 tight36e4)))) (by decide +kernel) (by decide +kernel)

def tight37 : Frame := ⟨0xf00000000009, 0x20000000001e000000000000000000000001, 0x3ffffffffe0, 54654, 6, 175⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight37b0 : Block tight37 0x908000038000000000900000000c0 :=
  leaf tight37 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight37b1 : Block tight37 0xfffffff6f7ffffc7fffffffff6ffffffff3f :=
  leaf tight37 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight37done : Won tight37 :=
  joinBlocks tight37 (blockOr tight37b0 tight37b1) (by decide +kernel) (by decide +kernel)

def tight38 : Frame := ⟨0xf00000000111, 0x11000000001e000000000000000000000001, 0x1dffffffc00, 87646, 7, 136⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight38b0 : Block tight38 0x180000000009800001800 :=
  leaf tight38 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight38b1 : Block tight38 0xfffffffffffffffe7fffffffff67ffffe7ff :=
  leaf tight38 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight38done : Won tight38 :=
  joinBlocks tight38 (blockOr tight38b0 tight38b1) (by decide +kernel) (by decide +kernel)

def tight39 : Frame := ⟨0x800000000f00000000011, 0x10000000001e000000002000000000000001, 0x1fffffffc00, 88902, 7, 136⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight39b0 : Block tight39 0xc00000420000000388000001000000001800 :=
  leaf tight39 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight39b1 : Block tight39 0x3fffffbdfffffffc77fffffeffffffffe7ff :=
  leaf tight39 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight39done : Won tight39 :=
  joinBlocks tight39 (blockOr tight39b0 tight39b1) (by decide +kernel) (by decide +kernel)

def tight40 : Frame := ⟨0xf00000000011, 0x10000000001e000000000000000000000001, 0x1ffffffffc0, 55484, 6, 175⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight40b0 : Block tight40 0x400000000000000000800001000c0 :=
  leaf tight40 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight40b1 : Block tight40 0x800000c0200000142000000004c000000220 :=
  leaf tight40 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight40b2 : Block tight40 0x7fffff3bdfffffe3dffffffff33fffeffc1f :=
  leaf tight40 _ (by decide +kernel)

theorem tight40e0 : Block tight40 0x100 :=
  link tight40 _ tight38done (by decide +kernel)

theorem tight40e1 : Block tight40 0x800000000000000000000 :=
  link tight40 _ tight39done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight40done : Won tight40 :=
  joinBlocks tight40 (blockOr (blockOr tight40b0 tight40b1) (blockOr tight40b2 (blockOr tight40e0 tight40e1))) (by decide +kernel) (by decide +kernel)

def tight41 : Frame := ⟨0xf80000000001, 0x3e000000000000000000000001, 0x1fffffffff8, 33618, 6, 175⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight41b0 : Block tight41 0x41000002000000000060000000058 :=
  leaf tight41 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight41b1 : Block tight41 0xfffffffbefffffdffffffffff9ffffffffa7 :=
  leaf tight41 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight41done : Won tight41 :=
  joinBlocks tight41 (blockOr tight41b0 tight41b1) (by decide +kernel) (by decide +kernel)

def tight42 : Frame := ⟨0x8000000000f00000000101, 0x1000000001e000000000200000000000001, 0x3dffffffc00, 90810, 7, 136⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight42b0 : Block tight42 0x800004200000000280000010080c02001c00 :=
  leaf tight42 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight42b1 : Block tight42 0x7ffffbdffffffffd7fffffeff7f3fdffe3ff :=
  leaf tight42 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight42done : Won tight42 :=
  joinBlocks tight42 (blockOr tight42b0 tight42b1) (by decide +kernel) (by decide +kernel)

def tight43 : Frame := ⟨0x8800000000f00000000001, 0x1e000000002200000000000001, 0x1fffffffc00, 91062, 7, 136⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight43b0 : Block tight43 0xe00000402000000380000001000800101c00 :=
  leaf tight43 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight43b1 : Block tight43 0x1fffffbfdffffffc7ffffffefff7ffefe3ff :=
  leaf tight43 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight43done : Won tight43 :=
  joinBlocks tight43 (blockOr tight43b0 tight43b1) (by decide +kernel) (by decide +kernel)

def tight44 : Frame := ⟨0x8000000000f00000000001, 0x1e000000000200000000000001, 0x3ffffffffc0, 58146, 6, 175⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight44b0 : Block tight44 0xc00040000200001000000001000100000000 :=
  leaf tight44 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight44b1 : Block tight44 0x108c000000266700000000c4000644c0 :=
  leaf tight44 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight44b2 : Block tight44 0x3fffaf73fdffffc198fffffeff3afff9ba3f :=
  leaf tight44 _ (by decide +kernel)

theorem tight44e0 : Block tight44 0x800000000000000000000 :=
  link tight44 _ tight43done (by decide +kernel)

theorem tight44e1 : Block tight44 0x100 :=
  link tight44 _ tight42done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight44done : Won tight44 :=
  joinBlocks tight44 (blockOr (blockOr tight44b0 tight44b1) (blockOr tight44b2 (blockOr tight44e0 tight44e1))) (by decide +kernel) (by decide +kernel)

def tight45 : Frame := ⟨0xf00000000001, 0x1e000000000000000000000001, 0x3fffffffffc, 26090, 5, 218⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight45b0 : Block tight45 0xc00000000000010080000000000000000004 :=
  leaf tight45 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight45b1 : Block tight45 0x800c40002420000000005c000000220 :=
  leaf tight45 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight45b2 : Block tight45 0x3ffff7ff3bfffc3d7ffffffff23ffffffdc3 :=
  leaf tight45 _ (by decide +kernel)

theorem tight45e0 : Block tight45 0x10 :=
  link tight45 _ tight40done (by decide +kernel)

theorem tight45e1 : Block tight45 0x8000000000000000000000 :=
  link tight45 _ tight44done (by decide +kernel)

theorem tight45e2 : Block tight45 0x80000000000 :=
  link tight45 _ tight41done (by decide +kernel)

theorem tight45e3 : Block tight45 0x8 :=
  link tight45 _ tight37done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight45done : Won tight45 :=
  joinBlocks tight45 (blockOr (blockOr tight45b0 (blockOr tight45b1 tight45b2)) (blockOr (blockOr tight45e0 tight45e1) (blockOr tight45e2 tight45e3))) (by decide +kernel) (by decide +kernel)

def tight46 : Frame := ⟨0x20000000000e00000000041, 0x4000000000e000000000080000000000001, 0x77fffffff80, 68494, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight46b0 : Block tight46 0x100000000000000000010000020200 :=
  leaf tight46 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight46b1 : Block tight46 0x80000400000800000000000000000000 :=
  leaf tight46 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight46b2 : Block tight46 0x8010000001400000000104000000100 :=
  leaf tight46 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight46b3 : Block tight46 0xffff77eefbffffe3ffffffffeebffffdfcff :=
  leaf tight46 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight46done : Won tight46 :=
  joinBlocks tight46 (blockOr (blockOr tight46b0 tight46b1) (blockOr tight46b2 tight46b3)) (by decide +kernel) (by decide +kernel)

def tight47 : Frame := ⟨0x20000000001e00000000001, 0xf000000000080000000000001, 0x3ffffffffe0, 57034, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight47b0 : Block tight47 0xc00000400000007080000002000000000180 :=
  leaf tight47 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight47b1 : Block tight47 0x3fffffbfffffff8f7ffffffdfffffffffe7f :=
  leaf tight47 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight47done : Won tight47 :=
  joinBlocks tight47 (blockOr tight47b0 tight47b1) (by decide +kernel) (by decide +kernel)

def tight48 : Frame := ⟨0x24000000000e00000000001, 0xe000000000480000000000001, 0x3ffffffff80, 68950, 6, 177⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight48b0 : Block tight48 0x800000000000000800000000000000000100 :=
  leaf tight48 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight48b1 : Block tight48 0x7f8010000000000040000008000400000200 :=
  leaf tight48 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight48b2 : Block tight48 0x7feffffffffff7bffffff7fffbfffffcff :=
  leaf tight48 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight48done : Won tight48 :=
  joinBlocks tight48 (blockOr tight48b0 (blockOr tight48b1 tight48b2)) (by decide +kernel) (by decide +kernel)

def tight49 : Frame := ⟨0x20000000000e00000000001, 0xe000000000080000000000001, 0x7fffffffff0, 43646, 5, 218⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight49b0 : Block tight49 0x400000000000000080000020001000200 :=
  leaf tight49 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight49b1 : Block tight49 0x8000000000010000000020 :=
  leaf tight49 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight49b2 : Block tight49 0xc00000004000002280000000000000000100 :=
  leaf tight49 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight49b3 : Block tight49 0x2004f8080001822000000000000000800 :=
  leaf tight49 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight49b4 : Block tight49 0x20001fb0000000055d800000103fb01f7410 :=
  leaf tight49 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight49b5 : Block tight49 0x1ff9e0003f7fff000077fffeecc04ee0808f :=
  leaf tight49 _ (by decide +kernel)

theorem tight49e0 : Block tight49 0x40 :=
  link tight49 _ tight46done (by decide +kernel)

theorem tight49e1 : Block tight49 0x4000000000000000000000 :=
  link tight49 _ tight48done (by decide +kernel)

theorem tight49e2 : Block tight49 0x1000000000000 :=
  link tight49 _ tight47done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight49done : Won tight49 :=
  joinBlocks tight49 (blockOr (blockOr (blockOr tight49b0 tight49b1) (blockOr tight49b2 tight49b3)) (blockOr (blockOr tight49b4 tight49b5) (blockOr tight49e0 (blockOr tight49e1 tight49e2)))) (by decide +kernel) (by decide +kernel)

def tight50 : Frame := ⟨0x1e00000000011, 0x10000000000f000000000000000000000001, 0x1ffffffffe0, 53732, 6, 174⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight50b0 : Block tight50 0x800000401000002000000000110000000180 :=
  leaf tight50 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight50b1 : Block tight50 0x7fffffbfefffffdfffffffffeefffffffe7f :=
  leaf tight50 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight50done : Won tight50 :=
  joinBlocks tight50 (blockOr tight50b0 tight50b1) (by decide +kernel) (by decide +kernel)

def tight51 : Frame := ⟨0x8000000000e80000000001, 0x2e000000000200000000000001, 0x1ffffffffc0, 58396, 6, 174⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight51b0 : Block tight51 0x8400000000400000001000000000140 :=
  leaf tight51 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight51b1 : Block tight51 0xc000612c02000012e2c0000000d000004480 :=
  leaf tight51 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight51b2 : Block tight51 0x3fff9693fdffffe91d3ffffeff2fffffba3f :=
  leaf tight51 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight51done : Won tight51 :=
  joinBlocks tight51 (blockOr tight51b0 (blockOr tight51b1 tight51b2)) (by decide +kernel) (by decide +kernel)

def tight52 : Frame := ⟨0xe00000000001, 0xe000000000000000000000001, 0x7fffffffffe, 19044, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b0 : Block tight52 0x200000000040000000000000000000000 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b1 : Block tight52 0x110000000000000000000000000 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b2 : Block tight52 0x800000000000000000000000010000000080 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b3 : Block tight52 0x400000000200004000000000020000000000 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b4 : Block tight52 0x1800000000000000000100000000 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b5 : Block tight52 0x300000110000000000000000000000000002 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b6 : Block tight52 0x1000020000000a000000020 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b7 : Block tight52 0x8000000400fc01040000000044000800100 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b8 : Block tight52 0x68000000180000000001000004000 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b9 : Block tight52 0x82000000038800000000c00000000 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b10 : Block tight52 0xa0000000ae05500000000200001c00 :=
  leaf tight52 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight52b11 : Block tight52 0x7fdff4004e03800020fffffe000ff7fa241 :=
  leaf tight52 _ (by decide +kernel)

theorem tight52e0 : Block tight52 0x8 :=
  link tight52 _ tight36done (by decide +kernel)

theorem tight52e1 : Block tight52 0x100000000000 :=
  link tight52 _ tight45done (by decide +kernel)

theorem tight52e2 : Block tight52 0x20000000000000000000000 :=
  link tight52 _ tight49done (by decide +kernel)

theorem tight52e3 : Block tight52 0x4 :=
  link tight52 _ tight27done (by decide +kernel)

theorem tight52e4 : Block tight52 0x80000000000 :=
  link tight52 _ tight51done (by decide +kernel)

theorem tight52e5 : Block tight52 0x10 :=
  link tight52 _ tight50done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight52done : Won tight52 :=
  joinBlocks tight52 (blockOr (blockOr (blockOr (blockOr tight52b0 tight52b1) (blockOr tight52b2 tight52b3)) (blockOr (blockOr tight52b4 tight52b5) (blockOr tight52b6 (blockOr tight52b7 tight52b8)))) (blockOr (blockOr (blockOr tight52b9 tight52b10) (blockOr tight52b11 tight52e0)) (blockOr (blockOr tight52e1 tight52e2) (blockOr tight52e3 (blockOr tight52e4 tight52e5))))) (by decide +kernel) (by decide +kernel)

def tight53 : Frame := ⟨0x80000000000c00000000011, 0x100000000006000000000020000000000001, 0xdfffffffff0, 47404, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight53b0 : Block tight53 0x800000000000004008000000000001000040 :=
  leaf tight53 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight53b1 : Block tight53 0x1004004800008000000000120000000020 :=
  leaf tight53 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight53b2 : Block tight53 0x7feffbff87fff73ff7fbbfff2dfff07f8000 :=
  leaf tight53 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight53b3 : Block tight53 0x3000080000044000c0000e807f9f :=
  leaf tight53 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight53done : Won tight53 :=
  joinBlocks tight53 (blockOr (blockOr tight53b0 tight53b1) (blockOr tight53b2 tight53b3)) (by decide +kernel) (by decide +kernel)

def tight54 : Frame := ⟨0x80000000001c00000000001, 0x7000000000020000000000001, 0x7fffffffff8, 42852, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight54b0 : Block tight54 0x800000080000010000000002000000000060 :=
  leaf tight54 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight54b1 : Block tight54 0x7ffffff7fffffefffffffffdffffffffff9f :=
  leaf tight54 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight54done : Won tight54 :=
  joinBlocks tight54 (blockOr tight54b0 tight54b1) (by decide +kernel) (by decide +kernel)

def tight55 : Frame := ⟨0xa0000000000c00000000001, 0x60000000000a0000000000001, 0x7fffffffff0, 47846, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight55b0 : Block tight55 0xc00400004000008000008000000200000100 :=
  leaf tight55 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight55b1 : Block tight55 0x3fe840000080006a00000004000000000040 :=
  leaf tight55 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight55b2 : Block tight55 0x13bfffbf7fff15ffff7ffbfffdfffffebf :=
  leaf tight55 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight55done : Won tight55 :=
  joinBlocks tight55 (blockOr tight55b0 (blockOr tight55b1 tight55b2)) (by decide +kernel) (by decide +kernel)

def tight56 : Frame := ⟨0x80000000000c00000000001, 0x6000000000020000000000001, 0xffffffffffc, 29978, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b0 : Block tight56 0x4000000000000000000000180000000080 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b1 : Block tight56 0xc00000002020002000040000000000000040 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b2 : Block tight56 0x2000001a8000010200000000000000000000 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b3 : Block tight56 0x1000000500000005c0000000000200000000 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b4 : Block tight56 0x80200000000080002e008 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b5 : Block tight56 0x8000a004000040031820000000000000000 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b6 : Block tight56 0x60105600400001008000000000100010000 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b7 : Block tight56 0x18000001880004000000000004480001d00 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b8 : Block tight56 0xca000000000800000800005b000800000 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b9 : Block tight56 0x32400000400000004978000200000c0200 :=
  leaf tight56 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight56b10 : Block tight56 0x1080031ff800043007fee0007f700027 :=
  leaf tight56 _ (by decide +kernel)

theorem tight56e0 : Block tight56 0x10 :=
  link tight56 _ tight53done (by decide +kernel)

theorem tight56e1 : Block tight56 0x20000000000000000000000 :=
  link tight56 _ tight55done (by decide +kernel)

theorem tight56e2 : Block tight56 0x1000000000000 :=
  link tight56 _ tight54done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight56done : Won tight56 :=
  joinBlocks tight56 (blockOr (blockOr (blockOr tight56b0 (blockOr tight56b1 tight56b2)) (blockOr (blockOr tight56b3 tight56b4) (blockOr tight56b5 tight56b6))) (blockOr (blockOr tight56b7 (blockOr tight56b8 tight56b9)) (blockOr (blockOr tight56b10 tight56e0) (blockOr tight56e1 tight56e2)))) (by decide +kernel) (by decide +kernel)

def tight57 : Frame := ⟨0x1c00000000049, 0x240000000007000000000000000000000001, 0x37fffffffc0, 61628, 6, 175⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight57b0 : Block tight57 0xc0000c888000002100000000000000000200 :=
  leaf tight57 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight57b1 : Block tight57 0x3ffff3777fffffdefffffffffffffffffdff :=
  leaf tight57 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight57done : Won tight57 :=
  joinBlocks tight57 (blockOr tight57b0 tight57b1) (by decide +kernel) (by decide +kernel)

def tight58 : Frame := ⟨0x1c00000000009, 0x200000000007000000000000000000000001, 0x3fffffffff8, 38788, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight58b0 : Block tight58 0x800000000000010000040000200020000020 :=
  leaf tight58 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight58b1 : Block tight58 0x7ffffffffffffefffffbffffdfffdfffff9f :=
  leaf tight58 _ (by decide +kernel)

theorem tight58e0 : Block tight58 0x40 :=
  link tight58 _ tight57done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight58done : Won tight58 :=
  joinBlocks tight58 (blockOr tight58b0 (blockOr tight58b1 tight58e0)) (by decide +kernel) (by decide +kernel)

def tight59 : Frame := ⟨0x2c00000000011, 0x100000000006800000000000000000000001, 0x1fffffffff2, 39150, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight59b0 : Block tight59 0x393000000600000001120000000020 :=
  leaf tight59 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight59b1 : Block tight59 0xffffffc6cffffff9fffffffeedffffffffdf :=
  leaf tight59 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight59done : Won tight59 :=
  joinBlocks tight59 (blockOr tight59b0 tight59b1) (by decide +kernel) (by decide +kernel)

def tight60 : Frame := ⟨0x2000000000c10000000001, 0x106000000000800000000000001, 0xf3fffffff1e, 45490, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight60b0 : Block tight60 0xc00000000000000000000000020000000000 :=
  leaf tight60 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight60b1 : Block tight60 0x1fff00000000040000000000100000000008 :=
  leaf tight60 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight60b2 : Block tight60 0x2000fffffffffbffffffffffedfffffffff7 :=
  leaf tight60 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight60done : Won tight60 :=
  joinBlocks tight60 (blockOr tight60b0 (blockOr tight60b1 tight60b2)) (by decide +kernel) (by decide +kernel)

def tight61 : Frame := ⟨0x4000000000c20000000001, 0x86000000000400000000000001, 0xe7fffffff8e, 45094, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight61b0 : Block tight61 0xa0040001e0100020f8000000040000000008 :=
  leaf tight61 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight61b1 : Block tight61 0x5ffbfffe1fefffdf07fffffffbfffffffff7 :=
  leaf tight61 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight61done : Won tight61 :=
  joinBlocks tight61 (blockOr tight61b0 tight61b1) (by decide +kernel) (by decide +kernel)

def tight62 : Frame := ⟨0x8000000000c40000000009, 0x200000000046000000000200000000000001, 0x8ffffffff80, 68302, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight62b0 : Block tight62 0x80003ff024000011fa000000005e00020300 :=
  leaf tight62 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight62b1 : Block tight62 0x7fffc00fdbffffee05ffffffffa1fffdfcff :=
  leaf tight62 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight62done : Won tight62 :=
  joinBlocks tight62 (blockOr tight62b0 tight62b1) (by decide +kernel) (by decide +kernel)

def tight63 : Frame := ⟨0x8000000000cc0000000001, 0x66000000000200000000000001, 0x8ffffffffc0, 58934, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight63b0 : Block tight63 0x2000000000604000000000000000100 :=
  leaf tight63 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight63b1 : Block tight63 0xfffffdfccfffff79fbfbfe0100d000001c80 :=
  leaf tight63 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight63b2 : Block tight63 0x330000080000401feff2fffffe27f :=
  leaf tight63 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight63done : Won tight63 :=
  joinBlocks tight63 (blockOr tight63b0 (blockOr tight63b1 tight63b2)) (by decide +kernel) (by decide +kernel)

def tight64 : Frame := ⟨0x8000000000d40000000001, 0x56000000000200000000000001, 0xffffffffc0, 58788, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight64b0 : Block tight64 0x2a00000000200000001008000000180 :=
  leaf tight64 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight64b1 : Block tight64 0xfffffd5ffffffffdfffffffeff7ffffffe7f :=
  leaf tight64 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight64done : Won tight64 :=
  joinBlocks tight64 (blockOr tight64b0 tight64b1) (by decide +kernel) (by decide +kernel)

def tight65 : Frame := ⟨0x8000000000c40000000001, 0x46000000000200000000000001, 0xcffffffffc6, 44672, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight65b0 : Block tight65 0xffffffffffffffffffffffffe7fffffffff7 :=
  leaf tight65 _ (by decide +kernel)

theorem tight65e0 : Block tight65 0x80000000000 :=
  link tight65 _ tight63done (by decide +kernel)

theorem tight65e1 : Block tight65 0x100000000000 :=
  link tight65 _ tight64done (by decide +kernel)

theorem tight65e2 : Block tight65 0x8 :=
  link tight65 _ tight62done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight65done : Won tight65 :=
  joinBlocks tight65 (blockOr (blockOr tight65b0 tight65e0) (blockOr tight65e1 tight65e2)) (by decide +kernel) (by decide +kernel)

def tight66 : Frame := ⟨0x10000000000c80000000001, 0x26000000000100000000000001, 0x9ffffffffe2, 44232, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight66b0 : Block tight66 0x401103cf2810008a7ca0000010ef00000088 :=
  leaf tight66 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight66b1 : Block tight66 0xbfeefc30d7efff75835fffffef10ffffff77 :=
  leaf tight66 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight66done : Won tight66 :=
  joinBlocks tight66 (blockOr tight66b0 tight66b1) (by decide +kernel) (by decide +kernel)

def tight67 : Frame := ⟨0x20000000000d00000000041, 0x40000000016000000000080000000000001, 0x37fffffff40, 68714, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight67b0 : Block tight67 0xc00100008000004880000000000000000080 :=
  leaf tight67 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight67b1 : Block tight67 0x3ffeffff7fffffb77fffffffffffffffff7f :=
  leaf tight67 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight67done : Won tight67 :=
  joinBlocks tight67 (blockOr tight67b0 tight67b1) (by decide +kernel) (by decide +kernel)

def tight68 : Frame := ⟨0x22000000000d00000000001, 0x16000000000880000000000001, 0x1ffffffff20, 69094, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight68b0 : Block tight68 0xf000263c01000017fb800002200100177080 :=
  leaf tight68 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight68b1 : Block tight68 0xfffd9c3feffffe8047ffffddffeffe88f7f :=
  leaf tight68 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight68done : Won tight68 :=
  joinBlocks tight68 (blockOr tight68b0 tight68b1) (by decide +kernel) (by decide +kernel)

def tight69 : Frame := ⟨0x20000000000d00000000001, 0x16000000000080000000000001, 0x3fffffffff0, 43782, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight69b0 : Block tight69 0x4000000000000001020020000800 :=
  leaf tight69 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight69b1 : Block tight69 0xe00400020000009000000000000000000120 :=
  leaf tight69 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight69b2 : Block tight69 0x1ff00ffd8080000fff80000001df00003600 :=
  leaf tight69 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight69b3 : Block tight69 0xbf0003f7fff40007ffffefc20dfffc09f :=
  leaf tight69 _ (by decide +kernel)

theorem tight69e0 : Block tight69 0x40 :=
  link tight69 _ tight67done (by decide +kernel)

theorem tight69e1 : Block tight69 0x2000000000000000000000 :=
  link tight69 _ tight68done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight69done : Won tight69 :=
  joinBlocks tight69 (blockOr (blockOr tight69b0 (blockOr tight69b1 tight69b2)) (blockOr tight69b3 (blockOr tight69e0 tight69e1))) (by decide +kernel) (by decide +kernel)

def tight70 : Frame := ⟨0x40000000000000c00000000009, 0x200000000006000000000000040000000001, 0xbfffffffff0, 46960, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight70b0 : Block tight70 0x40000c000002000020000000040 :=
  leaf tight70 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight70b1 : Block tight70 0xfffffffffbffff3fffffdffffdffffffffbf :=
  leaf tight70 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight70done : Won tight70 :=
  joinBlocks tight70 (blockOr tight70b0 tight70b1) (by decide +kernel) (by decide +kernel)

def tight71 : Frame := ⟨0x80000000000000c00000000011, 0x100000000006000000000000020000000001, 0xdffffffffe2, 47008, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight71b0 : Block tight71 0xffffffffff3fffffffffeeff3fffffff7e00 :=
  leaf tight71 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight71b1 : Block tight71 0xc0000000001100c000000081ff :=
  leaf tight71 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight71done : Won tight71 :=
  joinBlocks tight71 (blockOr tight71b0 tight71b1) (by decide +kernel) (by decide +kernel)

def tight72 : Frame := ⟨0x200000000000000c00000000049, 0x240000000006000000000000008000000001, 0xb7fffffff80, 68338, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight72b0 : Block tight72 0x3801ff12000001b00080000026640000200 :=
  leaf tight72 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight72b1 : Block tight72 0xfc7fe00edfffffe4fff7fffffd99bffffdff :=
  leaf tight72 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight72done : Won tight72 :=
  joinBlocks tight72 (blockOr tight72b0 tight72b1) (by decide +kernel) (by decide +kernel)

def tight73 : Frame := ⟨0x200000000000000c00000000041, 0x40000000006000000000000008000000001, 0xf7fffffff8e, 46998, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight73b0 : Block tight73 0xfffffffffffffffffffffffffffffffffff7 :=
  leaf tight73 _ (by decide +kernel)

theorem tight73e0 : Block tight73 0x8 :=
  link tight73 _ tight72done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight73done : Won tight73 :=
  joinBlocks tight73 (blockOr tight73b0 tight73e0) (by decide +kernel) (by decide +kernel)

def tight74 : Frame := ⟨0x800000000000000c00000000101, 0x10000000006000000000000002000000001, 0xfdffffffe3e, 46820, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight74b0 : Block tight74 0xe000000110000000000c0000000000000088 :=
  leaf tight74 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight74b1 : Block tight74 0x1ffffffeeffffffffff3ffffffffffffff77 :=
  leaf tight74 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight74done : Won tight74 :=
  joinBlocks tight74 (blockOr tight74b0 tight74b1) (by decide +kernel) (by decide +kernel)

def tight75 : Frame := ⟨0xc00000000001, 0x6000000000000000000000001, 0xfffffffffff, 12386, 3, 307⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b0 : Block tight75 0xf800000000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b1 : Block tight75 0x800060000000003f000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b2 : Block tight75 0x4000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b3 : Block tight75 0x10000000000004000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b4 : Block tight75 0x2000001000000000000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b5 : Block tight75 0x1000020000000000000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b6 : Block tight75 0x200000000100000000000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b7 : Block tight75 0x2000000000040000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b8 : Block tight75 0x40000000001000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b9 : Block tight75 0x800000004000000000000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b10 : Block tight75 0x80000008000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b11 : Block tight75 0xc0 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b12 : Block tight75 0x80000000800000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b13 : Block tight75 0x100000000000000000002000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b14 : Block tight75 0x20100000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b15 : Block tight75 0x40400000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b16 : Block tight75 0x800000000000000020 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b17 : Block tight75 0x410000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b18 : Block tight75 0x1008000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b19 : Block tight75 0x1800000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b20 : Block tight75 0x80000000000400000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b21 : Block tight75 0x200000000200000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b22 : Block tight75 0x100100000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b23 : Block tight75 0x8200000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b24 : Block tight75 0x400000000000100000000000100 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b25 : Block tight75 0x2600 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b26 : Block tight75 0x100001800 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b27 : Block tight75 0x2000000002000020080000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b28 : Block tight75 0x4002012000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b29 : Block tight75 0x20000000000000000009000000080000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b30 : Block tight75 0x1000000000004000800000001004000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b31 : Block tight75 0x1c0080000000010000000000000000000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b32 : Block tight75 0x40000080000004000000000000000c000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b33 : Block tight75 0x1c200000000000000000000000000008000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b34 : Block tight75 0xc00200000020000000000000020010000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b35 : Block tight75 0x148400000000000000000000052000000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b36 : Block tight75 0x340000000000000004000000000e0000 :=
  leaf tight75 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem tight75b37 : Block tight75 0x30000000000240c00000f00001 :=
  leaf tight75 _ (by decide +kernel)

theorem tight75e0 : Block tight75 0x4 :=
  link tight75 _ tight25done (by decide +kernel)

theorem tight75e1 : Block tight75 0x200000000000 :=
  link tight75 _ tight52done (by decide +kernel)

theorem tight75e2 : Block tight75 0x80000000000000000000000 :=
  link tight75 _ tight56done (by decide +kernel)

theorem tight75e3 : Block tight75 0x2 :=
  link tight75 _ tight2done (by decide +kernel)

theorem tight75e4 : Block tight75 0x100000000000 :=
  link tight75 _ tight69done (by decide +kernel)

theorem tight75e5 : Block tight75 0x40000000000 :=
  link tight75 _ tight65done (by decide +kernel)

theorem tight75e6 : Block tight75 0x8 :=
  link tight75 _ tight58done (by decide +kernel)

theorem tight75e7 : Block tight75 0x10000000000 :=
  link tight75 _ tight60done (by decide +kernel)

theorem tight75e8 : Block tight75 0x20000000000 :=
  link tight75 _ tight61done (by decide +kernel)

theorem tight75e9 : Block tight75 0x800000000000000000000000000 :=
  link tight75 _ tight74done (by decide +kernel)

theorem tight75e10 : Block tight75 0x40000000000000000000000000 :=
  link tight75 _ tight70done (by decide +kernel)

theorem tight75e11 : Block tight75 0x200000000000000000000000000 :=
  link tight75 _ tight73done (by decide +kernel)

theorem tight75e12 : Block tight75 0x10 :=
  link tight75 _ tight59done (by decide +kernel)

theorem tight75e13 : Block tight75 0x80000000000 :=
  link tight75 _ tight66done (by decide +kernel)

theorem tight75e14 : Block tight75 0x80000000000000000000000000 :=
  link tight75 _ tight71done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem tight75done : Won tight75 :=
  joinBlocks tight75 (blockOr (blockOr (blockOr (blockOr (blockOr tight75b0 (blockOr tight75b1 tight75b2)) (blockOr tight75b3 (blockOr tight75b4 tight75b5))) (blockOr (blockOr tight75b6 (blockOr tight75b7 tight75b8)) (blockOr (blockOr tight75b9 tight75b10) (blockOr tight75b11 tight75b12)))) (blockOr (blockOr (blockOr tight75b13 (blockOr tight75b14 tight75b15)) (blockOr tight75b16 (blockOr tight75b17 tight75b18))) (blockOr (blockOr tight75b19 (blockOr tight75b20 tight75b21)) (blockOr (blockOr tight75b22 tight75b23) (blockOr tight75b24 tight75b25))))) (blockOr (blockOr (blockOr (blockOr tight75b26 (blockOr tight75b27 tight75b28)) (blockOr tight75b29 (blockOr tight75b30 tight75b31))) (blockOr (blockOr tight75b32 (blockOr tight75b33 tight75b34)) (blockOr (blockOr tight75b35 tight75b36) (blockOr tight75b37 tight75e0)))) (blockOr (blockOr (blockOr tight75e1 (blockOr tight75e2 tight75e3)) (blockOr (blockOr tight75e4 tight75e5) (blockOr tight75e6 tight75e7))) (blockOr (blockOr tight75e8 (blockOr tight75e9 tight75e10)) (blockOr (blockOr tight75e11 tight75e12) (blockOr tight75e13 tight75e14)))))) (by decide +kernel) (by decide +kernel)

def u2_0 : Frame := ⟨0x1800000000055, 0x540000000003000000000000000000000001, 0x57fffffffe0, 54458, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_0b0 : Block u2_0 0xe500000810f80000005e000000180 :=
  leaf u2_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_0b1 : Block u2_0 0xfffffff1afffff7ef07ffffffa1ffffffe7f :=
  leaf u2_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u2_0done : Won u2_0 :=
  joinBlocks u2_0 (blockOr u2_0b0 u2_0b1) (by decide +kernel) (by decide +kernel)

def u2_1 : Frame := ⟨0x1800000000015, 0x500000000003000000000000000000000001, 0x5fffffffff8, 38954, 5, 218⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_1b0 : Block u2_1 0x400000000400000000000000044000000000 :=
  leaf u2_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_1b1 : Block u2_1 0x380003fe100022bffa4000013a200000020 :=
  leaf u2_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_1b2 : Block u2_1 0xbc7fffc01afffdd4005bffffe81dffffff9f :=
  leaf u2_1 _ (by decide +kernel)

theorem u2_1e0 : Block u2_1 0x40 :=
  link u2_1 _ u2_0done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u2_1done : Won u2_1 :=
  joinBlocks u2_1 (blockOr (blockOr u2_1b0 u2_1b1) (blockOr u2_1b2 u2_1e0)) (by decide +kernel) (by decide +kernel)

def u2_2 : Frame := ⟨0x1900000000005, 0x400000000013000000000000000000000001, 0x1fffffffff4, 39230, 5, 218⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_2b0 : Block u2_2 0x9000000000020000080000000000 :=
  leaf u2_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_2b1 : Block u2_2 0x3f6080009ffbf0000023fe00000030 :=
  leaf u2_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_2b2 : Block u2_2 0xffffffc00f7fff60040dffffd401ffffffcf :=
  leaf u2_2 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u2_2done : Won u2_2 :=
  joinBlocks u2_2 (blockOr u2_2b0 (blockOr u2_2b1 u2_2b2)) (by decide +kernel) (by decide +kernel)

def u2_3 : Frame := ⟨0x1800000000005, 0x400000000003000000000000000000000001, 0x7fffffffffe, 24794, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_3b0 : Block u2_3 0x40000008000000000420000000008 :=
  leaf u2_3 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_3b1 : Block u2_3 0x400564008000000000008e000000000 :=
  leaf u2_3 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_3b2 : Block u2_3 0xc79f83fba800003fffffc000251ff8000000 :=
  leaf u2_3 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u2_3b3 : Block u2_3 0x3860780001bff74000003fff800007ffffe7 :=
  leaf u2_3 _ (by decide +kernel)

theorem u2_3e0 : Block u2_3 0x10 :=
  link u2_3 _ u2_1done (by decide +kernel)

theorem u2_3e1 : Block u2_3 0x100000000000 :=
  link u2_3 _ u2_2done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u2_3done : Won u2_3 :=
  joinBlocks u2_3 (blockOr (blockOr u2_3b0 (blockOr u2_3b1 u2_3b2)) (blockOr u2_3b3 (blockOr u2_3e0 u2_3e1))) (by decide +kernel) (by decide +kernel)

def u3_0 : Frame := ⟨0x2800000000019, 0x300000000002800000000000000000000001, 0x1fffffffff8, 38744, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u3_0b0 : Block u3_0 0x14200000000000000040000000080 :=
  leaf u3_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u3_0b1 : Block u3_0 0xfffffffe95fffffffffe6ffd7bffffff0020 :=
  leaf u3_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u3_0b2 : Block u3_0 0x280000000001900280000000ff5f :=
  leaf u3_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u3_0done : Won u3_0 :=
  joinBlocks u3_0 (blockOr u3_0b0 (blockOr u3_0b1 u3_0b2)) (by decide +kernel) (by decide +kernel)

def u3_1 : Frame := ⟨0x2a00000000009, 0x20000000000a800000000000000000000001, 0x11fffffffff4, 38988, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u3_1b0 : Block u3_1 0x50000000800000000024000000040 :=
  leaf u3_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u3_1b1 : Block u3_1 0x8000003a0000013000000000082000000010 :=
  leaf u3_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u3_1b2 : Block u3_1 0x7fffffc0fffffec7fffffffff59fffffffaf :=
  leaf u3_1 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u3_1done : Won u3_1 :=
  joinBlocks u3_1 (blockOr u3_1b0 (blockOr u3_1b1 u3_1b2)) (by decide +kernel) (by decide +kernel)

def u3_2 : Frame := ⟨0x2800000000009, 0x200000000002800000000000000000000001, 0x13fffffffffd, 24870, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u3_2b0 : Block u3_2 0x800000004200100000004001000000000004 :=
  leaf u3_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u3_2b1 : Block u3_2 0x7fffffffbdffefffffffbffedfffffffffeb :=
  leaf u3_2 _ (by decide +kernel)

theorem u3_2e0 : Block u3_2 0x200000000000 :=
  link u3_2 _ u3_1done (by decide +kernel)

theorem u3_2e1 : Block u3_2 0x10 :=
  link u3_2 _ u3_0done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u3_2done : Won u3_2 :=
  joinBlocks u3_2 (blockOr (blockOr u3_2b0 u3_2b1) (blockOr u3_2e0 u3_2e1)) (by decide +kernel) (by decide +kernel)

def u4_0 : Frame := ⟨0x4800000000031, 0x180000000002400000000000000000000001, 0x8fffffffff2, 39186, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u4_0b0 : Block u4_0 0xfffffffffb7fffffffffcefb7fffffffff8e :=
  leaf u4_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u4_0b1 : Block u4_0 0x480000000003104800000000071 :=
  leaf u4_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u4_0done : Won u4_0 :=
  joinBlocks u4_0 (blockOr u4_0b0 u4_0b1) (by decide +kernel) (by decide +kernel)

def u4_1 : Frame := ⟨0x4800000000011, 0x100000000002400000000000000000000001, 0x19fffffffffb, 24978, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u4_1b0 : Block u4_1 0x800000010080000000000000200000000000 :=
  leaf u4_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u4_1b1 : Block u4_1 0x60200000d800100000004002160000020004 :=
  leaf u4_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u4_1b2 : Block u4_1 0x1fdffffe277fefffffffbffdc9fffffdffdb :=
  leaf u4_1 _ (by decide +kernel)

theorem u4_1e0 : Block u4_1 0x20 :=
  link u4_1 _ u4_0done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u4_1done : Won u4_1 :=
  joinBlocks u4_1 (blockOr (blockOr u4_1b0 u4_1b1) (blockOr u4_1b2 u4_1e0)) (by decide +kernel) (by decide +kernel)

def u5_0 : Frame := ⟨0x8800000000021, 0x80000000002200000000000000000000001, 0x1cfffffffff7, 25114, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u5_0b0 : Block u5_0 0xc04000006000000000000000090000020040 :=
  leaf u5_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u5_0b1 : Block u5_0 0x34300001850010000000000420800000001c :=
  leaf u5_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u5_0b2 : Block u5_0 0xb8ffffe1affeffffffffffbd67ffffdffa3 :=
  leaf u5_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u5_0done : Won u5_0 :=
  joinBlocks u5_0 (blockOr u5_0b0 (blockOr u5_0b1 u5_0b2)) (by decide +kernel) (by decide +kernel)

def u6_0 : Frame := ⟨0x10800000000041, 0x40000000002100000000000000000000001, 0x1e7fffffffef, 25274, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u6_0b0 : Block u6_0 0xf04000000000000000008000240000000084 :=
  leaf u6_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u6_0b1 : Block u6_0 0xfbfffffffffffffffff7fffdbffffffff7b :=
  leaf u6_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u6_0done : Won u6_0 :=
  joinBlocks u6_0 (blockOr u6_0b0 u6_0b1) (by decide +kernel) (by decide +kernel)

def u7_0 : Frame := ⟨0x20800000000081, 0x20000000002080000000000000000000001, 0x1f3fffffffdf, 25454, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u7_0b0 : Block u7_0 0x400000002000000000000010200000000100 :=
  leaf u7_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u7_0b1 : Block u7_0 0xbfffffffdfffffffffffffefdffffffffeff :=
  leaf u7_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u7_0done : Won u7_0 :=
  joinBlocks u7_0 (blockOr u7_0b0 u7_0b1) (by decide +kernel) (by decide +kernel)

def u8_0 : Frame := ⟨0x40800000000101, 0x10000000002040000000000000000000001, 0x1f9fffffffbf, 25650, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u8_0b0 : Block u8_0 0x8000100000000020280000000200 :=
  leaf u8_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u8_0b1 : Block u8_0 0xffffffff7fffefffffffffdfd7fffffffdff :=
  leaf u8_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u8_0done : Won u8_0 :=
  joinBlocks u8_0 (blockOr u8_0b0 u8_0b1) (by decide +kernel) (by decide +kernel)

def u9_0 : Frame := ⟨0x80800000000201, 0x8000000002020000000000000000000001, 0x1fcfffffff7f, 25858, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u9_0b0 : Block u9_0 0x820000000000100000000040300000000400 :=
  leaf u9_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u9_0b1 : Block u9_0 0x7dffffffffffefffffffffbfcffffffffbff :=
  leaf u9_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u9_0done : Won u9_0 :=
  joinBlocks u9_0 (blockOr u9_0b0 u9_0b1) (by decide +kernel) (by decide +kernel)

def u10_0 : Frame := ⟨0x100800000000401, 0x4000000002010000000000000000000001, 0x1fe7fffffeff, 26074, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u10_0b0 : Block u10_0 0x840000002000000000000080200000000800 :=
  leaf u10_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u10_0b1 : Block u10_0 0x7bffffffdfffffffffffff7fdffffffff7ff :=
  leaf u10_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u10_0done : Won u10_0 :=
  joinBlocks u10_0 (blockOr u10_0b0 u10_0b1) (by decide +kernel) (by decide +kernel)

def u11_0 : Frame := ⟨0x200800000000801, 0x2000000002008000000000000000000001, 0x1ff3fffffdff, 26294, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u11_0b0 : Block u11_0 0x10000020000000100200000001004 :=
  leaf u11_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u11_0b1 : Block u11_0 0xfffffffefffffdfffffffeffdfffffffeffb :=
  leaf u11_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u11_0done : Won u11_0 :=
  joinBlocks u11_0 (blockOr u11_0b0 u11_0b1) (by decide +kernel) (by decide +kernel)

def u12_0 : Frame := ⟨0x400800000001001, 0x1000000002004000000000000000000001, 0x1ff9fffffbff, 26514, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u12_0b0 : Block u12_0 0x3000000e0000000000000200200000002004 :=
  leaf u12_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u12_0b1 : Block u12_0 0xcffffff1fffffffffffffdffdfffffffdffb :=
  leaf u12_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u12_0done : Won u12_0 :=
  joinBlocks u12_0 (blockOr u12_0b0 u12_0b1) (by decide +kernel) (by decide +kernel)

def u13_0 : Frame := ⟨0x800800000002001, 0x800000002002000000000000000000001, 0x1ffcfffff7ff, 26734, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u13_0b0 : Block u13_0 0xb00000040080000000000400200000004004 :=
  leaf u13_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u13_0b1 : Block u13_0 0x4ffffffbff7ffffffffffbffdfffffffbffb :=
  leaf u13_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u13_0done : Won u13_0 :=
  joinBlocks u13_0 (blockOr u13_0b0 u13_0b1) (by decide +kernel) (by decide +kernel)

def u14_0 : Frame := ⟨0x1000800000004001, 0x400000002001000000000000000000001, 0x1ffe7fffefff, 26954, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u14_0b0 : Block u14_0 0xc000062801001a3800000c00200000008004 :=
  leaf u14_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u14_0b1 : Block u14_0 0x3ffff9d7feffe5c7fffff3ffdfffffff7ffb :=
  leaf u14_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u14_0done : Won u14_0 :=
  joinBlocks u14_0 (blockOr u14_0b0 u14_0b1) (by decide +kernel) (by decide +kernel)

def u15_0 : Frame := ⟨0x2000800000008001, 0x200000002000800000000000000000001, 0x1fff3fffdfff, 27174, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u15_0b0 : Block u15_0 0x400004100000181860401880300000034004 :=
  leaf u15_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u15_0b1 : Block u15_0 0xbffffbefffffe7e79fbfe77fcffffffcbffb :=
  leaf u15_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u15_0done : Won u15_0 :=
  joinBlocks u15_0 (blockOr u15_0b0 u15_0b1) (by decide +kernel) (by decide +kernel)

def u16_0 : Frame := ⟨0x4000800000010001, 0x100000002000400000000000000000001, 0x1fff9fffbfff, 27394, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u16_0b0 : Block u16_0 0x800000200408180080803280300000028404 :=
  leaf u16_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u16_0b1 : Block u16_0 0x7fffffdffbf7e7ff7f7fcd7fcffffffd7bfb :=
  leaf u16_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u16_0done : Won u16_0 :=
  joinBlocks u16_0 (blockOr u16_0b0 u16_0b1) (by decide +kernel) (by decide +kernel)

def u17_0 : Frame := ⟨0x8000800000020001, 0x80000002000200000000000000000001, 0x1fffcfff7fff, 27614, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u17_0b0 : Block u17_0 0x401fc8000000006a8030000005000c :=
  leaf u17_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u17_0b1 : Block u17_0 0xffffffbfe037ffffffff957fcffffffafff3 :=
  leaf u17_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u17_0done : Won u17_0 :=
  joinBlocks u17_0 (blockOr u17_0b0 u17_0b1) (by decide +kernel) (by decide +kernel)

def u18_0 : Frame := ⟨0x10000800000040001, 0x40000002000100000000000000000001, 0x1fffe7feffff, 27834, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u18_0b0 : Block u18_0 0xc00003a0344800000000d280340000080004 :=
  leaf u18_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u18_0b1 : Block u18_0 0x3ffffc5fcbb7ffffffff2d7fcbfffff7fffb :=
  leaf u18_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u18_0done : Won u18_0 :=
  joinBlocks u18_0 (blockOr u18_0b0 u18_0b1) (by decide +kernel) (by decide +kernel)

def u19_0 : Frame := ⟨0x20000800000080001, 0x20000002000080000000000000000001, 0x1ffff3fdffff, 28054, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u19_0b0 : Block u19_0 0x800005406808100000018000200000100004 :=
  leaf u19_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u19_0b1 : Block u19_0 0x7ffffabf97f7effffffe7fffdfffffeffffb :=
  leaf u19_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u19_0done : Won u19_0 :=
  joinBlocks u19_0 (blockOr u19_0b0 u19_0b1) (by decide +kernel) (by decide +kernel)

def u20_0 : Frame := ⟨0x40000800000100001, 0x10000002000040000000000000000001, 0x1ffff9fbffff, 28274, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u20_0b0 : Block u20_0 0xc0000a809148100000030000200000200004 :=
  leaf u20_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u20_0b1 : Block u20_0 0x3ffff57f6eb7effffffcffffdfffffdffffb :=
  leaf u20_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u20_0done : Won u20_0 :=
  joinBlocks u20_0 (blockOr u20_0b0 u20_0b1) (by decide +kernel) (by decide +kernel)

def u21_0 : Frame := ⟨0x80000800000200001, 0x8000002000020000000000000000001, 0x1ffffcf7ffff, 28494, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u21_0b0 : Block u21_0 0xc0000d0101c810000007e000200000400004 :=
  leaf u21_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u21_0b1 : Block u21_0 0x3ffff2fefe37effffff81fffdfffffbffffb :=
  leaf u21_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u21_0done : Won u21_0 :=
  joinBlocks u21_0 (blockOr u21_0b0 u21_0b1) (by decide +kernel) (by decide +kernel)

def u22_0 : Frame := ⟨0x100000800000400001, 0x4000002000010000000000000000001, 0x1ffffe6fffff, 28714, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u22_0b0 : Block u22_0 0x81400a0201481800000dc000200000800004 :=
  leaf u22_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u22_0b1 : Block u22_0 0x7ebff5fdfeb7e7fffff23fffdfffff7ffffb :=
  leaf u22_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u22_0done : Won u22_0 :=
  joinBlocks u22_0 (blockOr u22_0b0 u22_0b1) (by decide +kernel) (by decide +kernel)

def u23_0 : Frame := ⟨0x200000800000800001, 0x2000002000008000000000000000001, 0x1fffff1fffff, 28934, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u23_0b0 : Block u23_0 0x240402481000001a0000200001000004 :=
  leaf u23_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u23_0b1 : Block u23_0 0xffffdbfbfdb7efffffe5ffffdffffefffffb :=
  leaf u23_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u23_0done : Won u23_0 :=
  joinBlocks u23_0 (blockOr u23_0b0 u23_0b1) (by decide +kernel) (by decide +kernel)

def u24_0 : Frame := ⟨0x400000800001000001, 0x1000002000004000000000000000001, 0x1fffff9fffff, 29154, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u24_0b0 : Block u24_0 0xffffefffffdfffffbfbfffa0300002000004 :=
  leaf u24_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u24_0b1 : Block u24_0 0x1000002000004040005fcffffdfffffb :=
  leaf u24_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u24_0done : Won u24_0 :=
  joinBlocks u24_0 (blockOr u24_0b0 u24_0b1) (by decide +kernel) (by decide +kernel)

def u25_0 : Frame := ⟨0x800000800002000001, 0x800002000002000000000000000001, 0x1fffff4fffff, 29374, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u25_0b0 : Block u25_0 0xec0000100040000000780000200004000004 :=
  leaf u25_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u25_0b1 : Block u25_0 0x13ffffefffbfffffff87ffffdffffbfffffb :=
  leaf u25_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u25_0done : Won u25_0 :=
  joinBlocks u25_0 (blockOr u25_0b0 u25_0b1) (by decide +kernel) (by decide +kernel)

def u26_0 : Frame := ⟨0x1000000800004000001, 0x400002000001000000000000000001, 0x1ffffee7ffff, 29594, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u26_0b0 : Block u26_0 0x1f6020200000000000d00000200008000004 :=
  leaf u26_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u26_0b1 : Block u26_0 0xe09fdfdfffffffffff2fffffdffff7fffffb :=
  leaf u26_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u26_0done : Won u26_0 :=
  joinBlocks u26_0 (blockOr u26_0b0 u26_0b1) (by decide +kernel) (by decide +kernel)

def u27_0 : Frame := ⟨0x2000000800008000001, 0x200002000000800000000000000001, 0x1ffffdf3ffff, 29814, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u27_0b0 : Block u27_0 0x414140400100100001a00000200010000004 :=
  leaf u27_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u27_0b1 : Block u27_0 0xbebebfbffeffeffffe5fffffdfffeffffffb :=
  leaf u27_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u27_0done : Won u27_0 :=
  joinBlocks u27_0 (blockOr u27_0b0 u27_0b1) (by decide +kernel) (by decide +kernel)

def u28_0 : Frame := ⟨0x4000000800010000001, 0x100002000000400000000000000001, 0x1ffffbf9ffff, 30030, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u28_0b0 : Block u28_0 0xe24a80001e08100002000000200020000004 :=
  leaf u28_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u28_0b1 : Block u28_0 0x1db57fffe1f7effffdffffffdfffdffffffb :=
  leaf u28_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u28_0done : Won u28_0 :=
  joinBlocks u28_0 (blockOr u28_0b0 u28_0b1) (by decide +kernel) (by decide +kernel)

def u29_0 : Frame := ⟨0x8000000800020000001, 0x80002000000200000000000000001, 0x1ffff7fcffff, 30238, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u29_0b0 : Block u29_0 0xbc0101000000100004000000200040000004 :=
  leaf u29_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u29_0b1 : Block u29_0 0x43fefeffffffeffffbffffffdfffbffffffb :=
  leaf u29_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u29_0done : Won u29_0 :=
  joinBlocks u29_0 (blockOr u29_0b0 u29_0b1) (by decide +kernel) (by decide +kernel)

def u30_0 : Frame := ⟨0x10000000800040000001, 0x40002000000100000000000000001, 0x1fffeffe7fff, 30434, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u30_0b0 : Block u30_0 0xfe2000000100000009000000200000000004 :=
  leaf u30_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u30_0b1 : Block u30_0 0x1d3c20238481a2004fd4000153e80000000 :=
  leaf u30_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u30_0b2 : Block u30_0 0xc3dfdc6b7e5dff202bfffcac17ffffffb :=
  leaf u30_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u30_0done : Won u30_0 :=
  joinBlocks u30_0 (blockOr u30_0b0 (blockOr u30_0b1 u30_0b2)) (by decide +kernel) (by decide +kernel)

def u31_0 : Frame := ⟨0x20000000800080000001, 0x20002000000080000000000000001, 0x1fffdfff3fff, 30614, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u31_0b0 : Block u31_0 0x20200000000000010000000000100000000 :=
  leaf u31_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u31_0b1 : Block u31_0 0x11fbc00008100008000000200000000004 :=
  leaf u31_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u31_0b2 : Block u31_0 0xfdec043ffff7efffe7ffffffdffefffffffb :=
  leaf u31_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u31_0done : Won u31_0 :=
  joinBlocks u31_0 (blockOr u31_0b0 (blockOr u31_0b1 u31_0b2)) (by decide +kernel) (by decide +kernel)

def u32_0 : Frame := ⟨0x40000000800100000001, 0x10002000000040000000000000001, 0x1fffbfff9fff, 30774, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u32_0b0 : Block u32_0 0x872000000040100034000000000000000000 :=
  leaf u32_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u32_0b1 : Block u32_0 0x7087f0000000000000000000000200000014 :=
  leaf u32_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u32_0b2 : Block u32_0 0x8480ff83f880c8003e04000367846000308 :=
  leaf u32_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u32_0b3 : Block u32_0 0x100007c037e37fc81fbfffc985b9fffce3 :=
  leaf u32_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u32_0done : Won u32_0 :=
  joinBlocks u32_0 (blockOr (blockOr u32_0b0 u32_0b1) (blockOr u32_0b2 u32_0b3)) (by decide +kernel) (by decide +kernel)

def u33_0 : Frame := ⟨0x80000000800200000001, 0x8002000000020000000000000001, 0x1fff7fffcfff, 30910, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u33_0b0 : Block u33_0 0x810000000048000048000000000000000000 :=
  leaf u33_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u33_0b1 : Block u33_0 0x504000000000000010000000200000000004 :=
  leaf u33_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u33_0b2 : Block u33_0 0x61812000100100020000000000400000000 :=
  leaf u33_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u33_0b3 : Block u33_0 0x28a7edfffeb7efff87ffffffdffbfffffffb :=
  leaf u33_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u33_0done : Won u33_0 :=
  joinBlocks u33_0 (blockOr (blockOr u33_0b0 u33_0b1) (blockOr u33_0b2 u33_0b3)) (by decide +kernel) (by decide +kernel)

def u34_0 : Frame := ⟨0x100000000800400000001, 0x4002000000010000000000000001, 0x1ffeffffe7ff, 31018, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u34_0b0 : Block u34_0 0x48000088000000000000000000 :=
  leaf u34_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u34_0b1 : Block u34_0 0x89c04000000000000000000200000000004 :=
  leaf u34_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u34_0b2 : Block u34_0 0x8023f8000100100040000000000800000000 :=
  leaf u34_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u34_0b3 : Block u34_0 0x774003fffeb7efff37ffffffdff7fffffffb :=
  leaf u34_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u34_0done : Won u34_0 :=
  joinBlocks u34_0 (blockOr (blockOr u34_0b0 u34_0b1) (blockOr u34_0b2 u34_0b3)) (by decide +kernel) (by decide +kernel)

def u35_0 : Frame := ⟨0x200000000800800000001, 0x2002000000008000000000000001, 0x1ffdfffff3ff, 31094, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u35_0b0 : Block u35_0 0x40000000000000100000000040000000000 :=
  leaf u35_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u35_0b1 : Block u35_0 0x40000008000020000000080000000004 :=
  leaf u35_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u35_0b2 : Block u35_0 0x487f80000100100080000000001000000000 :=
  leaf u35_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u35_0b3 : Block u35_0 0xb3803ffffef7effe5ffffffff3effffffffb :=
  leaf u35_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u35_0done : Won u35_0 :=
  joinBlocks u35_0 (blockOr (blockOr u35_0b0 u35_0b1) (blockOr u35_0b2 u35_0b3)) (by decide +kernel) (by decide +kernel)

def u36_0 : Frame := ⟨0x400000000801000000001, 0x1002000000004000000000000001, 0x1ffbfffff9ff, 31134, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u36_0b0 : Block u36_0 0x900018000008000300000000000000000000 :=
  leaf u36_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u36_0b1 : Block u36_0 0x8080000100100000000000002000000000 :=
  leaf u36_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u36_0b2 : Block u36_0 0x6e7f66893ec00000fc6e72801987e000001c :=
  leaf u36_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u36_0b3 : Block u36_0 0x1000176c037effc03918d7fe6581fffffe3 :=
  leaf u36_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u36_0done : Won u36_0 :=
  joinBlocks u36_0 (blockOr (blockOr u36_0b0 u36_0b1) (blockOr u36_0b2 u36_0b3)) (by decide +kernel) (by decide +kernel)

def u37_0 : Frame := ⟨0x800000000802000000001, 0x802000000002000000000000001, 0x1ff7fffffcff, 31134, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u37_0b0 : Block u37_0 0x110020000000000000000000004000000000 :=
  leaf u37_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u37_0b1 : Block u37_0 0x100000000000600000800010000000000 :=
  leaf u37_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u37_0b2 : Block u37_0 0x400000000108100000000000040000000004 :=
  leaf u37_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u37_0b3 : Block u37_0 0xacf8865fbec00001f9fc02003a0c00000018 :=
  leaf u37_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u37_0b4 : Block u37_0 0x20659a04037eff80603f5ffc0b3ffffffe3 :=
  leaf u37_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u37_0done : Won u37_0 :=
  joinBlocks u37_0 (blockOr (blockOr u37_0b0 u37_0b1) (blockOr u37_0b2 (blockOr u37_0b3 u37_0b4))) (by decide +kernel) (by decide +kernel)

def u38_0 : Frame := ⟨0x100000000080c000000001, 0x602000000001000000000000001, 0xfcffffffe3e, 46300, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u38_0b0 : Block u38_0 0xec0100000110080f00000000111800000008 :=
  leaf u38_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u38_0b1 : Block u38_0 0x13fefffffeeff7f0ffffffffeee7fffffff7 :=
  leaf u38_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u38_0done : Won u38_0 :=
  joinBlocks u38_0 (blockOr u38_0b0 u38_0b1) (by decide +kernel) (by decide +kernel)

def u38_1 : Frame := ⟨0x1000000000804000000001, 0x402000000001000000000000001, 0x1feffffffe7f, 31094, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u38_1b0 : Block u38_1 0x80000000040000000000000200010000000 :=
  leaf u38_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u38_1b1 : Block u38_1 0x240000000000b00000000000000000000 :=
  leaf u38_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u38_1b2 : Block u38_1 0xa00000000208000000000000020000000004 :=
  leaf u38_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u38_1b3 : Block u38_1 0x57fdbffffdb7fff4ffffffffdd7feffffffb :=
  leaf u38_1 _ (by decide +kernel)

theorem u38_1e0 : Block u38_1 0x8000000000 :=
  link u38_1 _ u38_0done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u38_1done : Won u38_1 :=
  joinBlocks u38_1 (blockOr (blockOr u38_1b0 u38_1b1) (blockOr u38_1b2 (blockOr u38_1b3 u38_1e0))) (by decide +kernel) (by decide +kernel)

def u39_0 : Frame := ⟨0x2000000000808000000005, 0x400000000202000000000800000000000001, 0x17dffffffe3e, 47166, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_0b0 : Block u39_0 0x200000140000800000000100800000000 :=
  leaf u39_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_0b1 : Block u39_0 0xfffdfffffebffff7ffffffffeff7ffffffff :=
  leaf u39_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u39_0done : Won u39_0 :=
  joinBlocks u39_0 (blockOr u39_0b0 u39_0b1) (by decide +kernel) (by decide +kernel)

def u39_1 : Frame := ⟨0x2000000000818000000001, 0x302000000000800000000000001, 0xf9fffffff1e, 45896, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_1b0 : Block u39_1 0xd00000000000001400000000020000000060 :=
  leaf u39_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_1b1 : Block u39_1 0xfffffffff7e7fc3fffffeff7c7fffffff9e :=
  leaf u39_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_1b2 : Block u39_1 0x200000000081802800000100818000000001 :=
  leaf u39_1 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u39_1done : Won u39_1 :=
  joinBlocks u39_1 (blockOr u39_1b0 (blockOr u39_1b1 u39_1b2)) (by decide +kernel) (by decide +kernel)

def u39_2 : Frame := ⟨0x2000000000a08000000001, 0x20a000000000800000000000001, 0x175fffffff1e, 45756, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_2b0 : Block u39_2 0xc00200000000020000000000100000000018 :=
  leaf u39_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_2b1 : Block u39_2 0x3ffdfffffffffdffffffffffefffffffffe7 :=
  leaf u39_2 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u39_2done : Won u39_2 :=
  joinBlocks u39_2 (blockOr u39_2b0 u39_2b1) (by decide +kernel) (by decide +kernel)

def u39_3 : Frame := ⟨0x3000000000808000000001, 0x202000000001800000000000001, 0xfdffffffe3e, 47396, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_3b0 : Block u39_3 0x100000000000c00000000100000000088 :=
  leaf u39_3 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_3b1 : Block u39_3 0xfffefffffffffff3ffffffffefffffffff77 :=
  leaf u39_3 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u39_3done : Won u39_3 :=
  joinBlocks u39_3 (blockOr u39_3b0 u39_3b1) (by decide +kernel) (by decide +kernel)

def u39_4 : Frame := ⟨0x2000000000808000000001, 0x202000000000800000000000001, 0x1fdfffffff3f, 31018, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_4b0 : Block u39_4 0xf40607c00148100f000000001c3c000000d8 :=
  leaf u39_4 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u39_4b1 : Block u39_4 0xbf9f83ffeb7efe0ffffffffc2c3ffffff23 :=
  leaf u39_4 _ (by decide +kernel)

theorem u39_4e0 : Block u39_4 0x10000000000 :=
  link u39_4 _ u39_1done (by decide +kernel)

theorem u39_4e1 : Block u39_4 0x200000000000 :=
  link u39_4 _ u39_2done (by decide +kernel)

theorem u39_4e2 : Block u39_4 0x4 :=
  link u39_4 _ u39_0done (by decide +kernel)

theorem u39_4e3 : Block u39_4 0x1000000000000000000000 :=
  link u39_4 _ u39_3done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u39_4done : Won u39_4 :=
  joinBlocks u39_4 (blockOr (blockOr u39_4b0 (blockOr u39_4b1 u39_4e0)) (blockOr u39_4e1 (blockOr u39_4e2 u39_4e3))) (by decide +kernel) (by decide +kernel)

def u40_0 : Frame := ⟨0x4000000000830000000001, 0x182000000000400000000000001, 0xf3fffffff8e, 45454, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u40_0b0 : Block u40_0 0xa0040000c000002000000000040000000028 :=
  leaf u40_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u40_0b1 : Block u40_0 0x5ffbffff3fffffdffffffffffbffffffffd7 :=
  leaf u40_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u40_0done : Won u40_0 :=
  joinBlocks u40_0 (blockOr u40_0b0 u40_0b1) (by decide +kernel) (by decide +kernel)

def u40_1 : Frame := ⟨0x4000000000a10000000001, 0x10a000000000400000000000001, 0x16bfffffff8e, 45338, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u40_1b0 : Block u40_1 0xbffff0000010001000000000144000000008 :=
  leaf u40_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u40_1b1 : Block u40_1 0x40000fffffefffefffffffffebbffffffff7 :=
  leaf u40_1 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u40_1done : Won u40_1 :=
  joinBlocks u40_1 (blockOr u40_1b0 u40_1b1) (by decide +kernel) (by decide +kernel)

def u40_2 : Frame := ⟨0x4000000000810000000001, 0x102000000000400000000000001, 0x1fbfffffff9f, 30910, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u40_2b0 : Block u40_2 0x400880000000002400000000000000000000 :=
  leaf u40_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u40_2b1 : Block u40_2 0xa800000000c810100000000000400000001c :=
  leaf u40_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u40_2b2 : Block u40_2 0x17f77fffff37efcbffffffffddbfffffffe3 :=
  leaf u40_2 _ (by decide +kernel)

theorem u40_2e0 : Block u40_2 0x20000000000 :=
  link u40_2 _ u40_0done (by decide +kernel)

theorem u40_2e1 : Block u40_2 0x200000000000 :=
  link u40_2 _ u40_1done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u40_2done : Won u40_2 :=
  joinBlocks u40_2 (blockOr (blockOr u40_2b0 u40_2b1) (blockOr u40_2b2 (blockOr u40_2e0 u40_2e1))) (by decide +kernel) (by decide +kernel)

def u41_0 : Frame := ⟨0x8000000000920000000005, 0x400000000092000000000200000000000001, 0x137fffffff80, 68702, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_0b0 : Block u41_0 0xc0003ef010000000b7800000017f80000240 :=
  leaf u41_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_0b1 : Block u41_0 0x3fffc10fefffffff487ffffffe807ffffdbf :=
  leaf u41_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_0done : Won u41_0 :=
  joinBlocks u41_0 (blockOr u41_0b0 u41_0b1) (by decide +kernel) (by decide +kernel)

def u41_1 : Frame := ⟨0x8000000000820000000005, 0x400000000082000000000200000000000001, 0x177fffffff8e, 47362, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_1b0 : Block u41_1 0xffffffffffffffffffffffffefffffffffff :=
  leaf u41_1 _ (by decide +kernel)

theorem u41_1e0 : Block u41_1 0x100000000000 :=
  link u41_1 _ u41_0done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_1done : Won u41_1 :=
  joinBlocks u41_1 (blockOr u41_1b0 u41_1e0) (by decide +kernel) (by decide +kernel)

def u41_2 : Frame := ⟨0x80000000008e0000000001, 0xe2000000000200000000000001, 0x47fffffffc0, 59160, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_2b0 : Block u41_2 0x8000000000120000000000000000110 :=
  leaf u41_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_2b1 : Block u41_2 0xfffff7fffffffffedffffffffffffffffeef :=
  leaf u41_2 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_2done : Won u41_2 :=
  joinBlocks u41_2 (blockOr u41_2b0 u41_2b1) (by decide +kernel) (by decide +kernel)

def u41_3 : Frame := ⟨0x8000000000960000000001, 0xd2000000000200000000000001, 0x27fffffffc0, 59182, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_3b0 : Block u41_3 0x42000200000120000001008000000120 :=
  leaf u41_3 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_3b1 : Block u41_3 0xffffbdfffdfffffedffffffeff7ffffffedf :=
  leaf u41_3 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_3done : Won u41_3 :=
  joinBlocks u41_3 (blockOr u41_3b0 u41_3b1) (by decide +kernel) (by decide +kernel)

def u41_4 : Frame := ⟨0x8000000000860000000001, 0xc2000000000200000000000001, 0xe7fffffffc6, 44982, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_4b0 : Block u41_4 0x300000001000002000000000000000000010 :=
  leaf u41_4 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_4b1 : Block u41_4 0xcfffffffefffffdfffffffffe7ffffffffef :=
  leaf u41_4 _ (by decide +kernel)

theorem u41_4e0 : Block u41_4 0x80000000000 :=
  link u41_4 _ u41_2done (by decide +kernel)

theorem u41_4e1 : Block u41_4 0x100000000000 :=
  link u41_4 _ u41_3done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_4done : Won u41_4 :=
  joinBlocks u41_4 (blockOr (blockOr u41_4b0 u41_4b1) (blockOr u41_4e0 u41_4e1)) (by decide +kernel) (by decide +kernel)

def u41_5 : Frame := ⟨0x8000000000aa0000000001, 0xaa000000000200000000000001, 0x157fffffffc0, 59122, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_5b0 : Block u41_5 0x408000001002000000140 :=
  leaf u41_5 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_5b1 : Block u41_5 0x401c0200000160000000008000000c00 :=
  leaf u41_5 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_5b2 : Block u41_5 0xffffbfe3fdfffffa97fffffeff5ffffff2bf :=
  leaf u41_5 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_5done : Won u41_5 :=
  joinBlocks u41_5 (blockOr u41_5b0 (blockOr u41_5b1 u41_5b2)) (by decide +kernel) (by decide +kernel)

def u41_6 : Frame := ⟨0x8000000000b20000000001, 0x9a000000000200000000000001, 0x17fffffffc0, 59040, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_6b0 : Block u41_6 0x20100200000900000001008000000140 :=
  leaf u41_6 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_6b1 : Block u41_6 0xffffdfeffdfffff6fffffffeff7ffffffebf :=
  leaf u41_6 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_6done : Won u41_6 :=
  joinBlocks u41_6 (blockOr u41_6b0 u41_6b1) (by decide +kernel) (by decide +kernel)

def u41_7 : Frame := ⟨0x8000000000a20000000001, 0x8a000000000200000000000001, 0x157fffffffc6, 44892, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_7b0 : Block u41_7 0xffffffffffffffffffffffffe7ffffffffff :=
  leaf u41_7 _ (by decide +kernel)

theorem u41_7e0 : Block u41_7 0x80000000000 :=
  link u41_7 _ u41_5done (by decide +kernel)

theorem u41_7e1 : Block u41_7 0x100000000000 :=
  link u41_7 _ u41_6done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_7done : Won u41_7 :=
  joinBlocks u41_7 (blockOr u41_7b0 (blockOr u41_7e0 u41_7e1)) (by decide +kernel) (by decide +kernel)

def u41_8 : Frame := ⟨0xc000000000920000000001, 0x92000000000600000000000001, 0xb7fffffff80, 68954, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_8b0 : Block u41_8 0x185004000004d5a000030000000cf200 :=
  leaf u41_8 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_8b1 : Block u41_8 0xffffe7affbfffffb2a5ffffcfffffff30dff :=
  leaf u41_8 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_8done : Won u41_8 :=
  joinBlocks u41_8 (blockOr u41_8b0 u41_8b1) (by decide +kernel) (by decide +kernel)

def u41_9 : Frame := ⟨0xc000000000820000000001, 0x82000000000600000000000001, 0xf7fffffff8e, 47614, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_9b0 : Block u41_9 0xffffffffffffffffffffffffefffffffffff :=
  leaf u41_9 _ (by decide +kernel)

theorem u41_9e0 : Block u41_9 0x100000000000 :=
  link u41_9 _ u41_8done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_9done : Won u41_9 :=
  joinBlocks u41_9 (blockOr u41_9b0 u41_9e0) (by decide +kernel) (by decide +kernel)

def u41_10 : Frame := ⟨0x8000000000820000000001, 0x82000000000200000000000001, 0x1f7fffffffcf, 30774, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_10b0 : Block u41_10 0xd01030000008102100000000100000000000 :=
  leaf u41_10 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u41_10b1 : Block u41_10 0x2fefcffffff7ef9effffffffcbfffffffffb :=
  leaf u41_10 _ (by decide +kernel)

theorem u41_10e0 : Block u41_10 0x40000000000 :=
  link u41_10 _ u41_4done (by decide +kernel)

theorem u41_10e1 : Block u41_10 0x200000000000 :=
  link u41_10 _ u41_7done (by decide +kernel)

theorem u41_10e2 : Block u41_10 0x4000000000000000000000 :=
  link u41_10 _ u41_9done (by decide +kernel)

theorem u41_10e3 : Block u41_10 0x4 :=
  link u41_10 _ u41_1done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u41_10done : Won u41_10 :=
  joinBlocks u41_10 (blockOr (blockOr u41_10b0 (blockOr u41_10b1 u41_10e0)) (blockOr u41_10e1 (blockOr u41_10e2 u41_10e3))) (by decide +kernel) (by decide +kernel)

def u42_0 : Frame := ⟨0x100000000008c0000000009, 0x200000000062000000000100000000000001, 0x8ffffffff80, 68914, 6, 173⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u42_0b0 : Block u42_0 0xfffffff73ffffeffff6ff004027fc0000220 :=
  leaf u42_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u42_0b1 : Block u42_0 0x8c000010000900ffbfd803ffffddf :=
  leaf u42_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u42_0done : Won u42_0 :=
  joinBlocks u42_0 (blockOr u42_0b0 u42_0b1) (by decide +kernel) (by decide +kernel)

def u42_1 : Frame := ⟨0x100000000008c0000000001, 0x62000000000100000000000001, 0xcffffffffe2, 44488, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u42_1b0 : Block u42_1 0x100083f81000c7fc200000107f00003f80 :=
  leaf u42_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u42_1b1 : Block u42_1 0xffefff7c07efff3803dfffffef80ffffc077 :=
  leaf u42_1 _ (by decide +kernel)

theorem u42_1e0 : Block u42_1 0x8 :=
  link u42_1 _ u42_0done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u42_1done : Won u42_1 :=
  joinBlocks u42_1 (blockOr u42_1b0 (blockOr u42_1b1 u42_1e0)) (by decide +kernel) (by decide +kernel)

def u42_2 : Frame := ⟨0x10000000000840000000001, 0x42000000000100000000000001, 0x1effffffffe7, 30614, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u42_2b0 : Block u42_2 0x9f8000000000000100000000212000000000 :=
  leaf u42_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u42_2b1 : Block u42_2 0x640000080800c000000000000000000010 :=
  leaf u42_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u42_2b2 : Block u42_2 0x201bff8ff4001006fe7c7880001ec000378c :=
  leaf u42_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u42_2b3 : Block u42_2 0x4000007003f7ef380183877fd6c13fffc863 :=
  leaf u42_2 _ (by decide +kernel)

theorem u42_2e0 : Block u42_2 0x80000000000 :=
  link u42_2 _ u42_1done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u42_2done : Won u42_2 :=
  joinBlocks u42_2 (blockOr (blockOr u42_2b0 u42_2b1) (blockOr u42_2b2 (blockOr u42_2b3 u42_2e0))) (by decide +kernel) (by decide +kernel)

def u43_0 : Frame := ⟨0x20000000000980000000041, 0x40000000032000000000080000000000001, 0x97ffffffe60, 69162, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_0b0 : Block u43_0 0x200080000000800000000018000000010 :=
  leaf u43_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_0b1 : Block u43_0 0xfffdfff7fffffff7fffffffffe7fffffffef :=
  leaf u43_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u43_0done : Won u43_0 :=
  joinBlocks u43_0 (blockOr u43_0b0 u43_0b1) (by decide +kernel) (by decide +kernel)

def u43_1 : Frame := ⟨0x21000000000980000000001, 0x32000000001080000000000001, 0x8fffffffec0, 69078, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_1b0 : Block u43_1 0x8000000000400000004200000000120 :=
  leaf u43_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_1b1 : Block u43_1 0xfffff7fffffffffbfffffffbdffffffffedf :=
  leaf u43_1 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u43_1done : Won u43_1 :=
  joinBlocks u43_1 (blockOr u43_1b0 u43_1b1) (by decide +kernel) (by decide +kernel)

def u43_2 : Frame := ⟨0x20000000000980000000001, 0x32000000000080000000000001, 0x9fffffffff0, 43980, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_2b0 : Block u43_2 0x100000000000400000001010000000000 :=
  leaf u43_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_2b1 : Block u43_2 0x80000800000000020400000108 :=
  leaf u43_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_2b2 : Block u43_2 0xf80607ffc0000023ff80000000ea0031fe00 :=
  leaf u43_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_2b3 : Block u43_2 0x7f8f8003f7fffc0007ffffefc11ffce00b7 :=
  leaf u43_2 _ (by decide +kernel)

theorem u43_2e0 : Block u43_2 0x1000000000000000000000 :=
  link u43_2 _ u43_1done (by decide +kernel)

theorem u43_2e1 : Block u43_2 0x40 :=
  link u43_2 _ u43_0done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u43_2done : Won u43_2 :=
  joinBlocks u43_2 (blockOr (blockOr u43_2b0 (blockOr u43_2b1 u43_2b2)) (blockOr u43_2b3 (blockOr u43_2e0 u43_2e1))) (by decide +kernel) (by decide +kernel)

def u43_3 : Frame := ⟨0x20000000000a80000000041, 0x4000000002a000000000080000000000001, 0x157ffffffea0, 69046, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_3b0 : Block u43_3 0x800210004000000000000000010000000080 :=
  leaf u43_3 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_3b1 : Block u43_3 0x7ffdefffbffffffffffffffffeffffffff7f :=
  leaf u43_3 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u43_3done : Won u43_3 :=
  joinBlocks u43_3 (blockOr u43_3b0 u43_3b1) (by decide +kernel) (by decide +kernel)

def u43_4 : Frame := ⟨0x21000000000a80000000001, 0x2a000000001080000000000001, 0x14fffffffea0, 69160, 6, 176⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_4b0 : Block u43_4 0x804000002000000000000 :=
  leaf u43_4 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_4b1 : Block u43_4 0xc000100001000020800000000000000028a0 :=
  leaf u43_4 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_4b2 : Block u43_4 0x3fffeffffeffffd77bfffffdffffffffd75f :=
  leaf u43_4 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u43_4done : Won u43_4 :=
  joinBlocks u43_4 (blockOr u43_4b0 (blockOr u43_4b1 u43_4b2)) (by decide +kernel) (by decide +kernel)

def u43_5 : Frame := ⟨0x20000000000a80000000001, 0x2a000000000080000000000001, 0x15fffffffff0, 43948, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_5b0 : Block u43_5 0x800000000080004000000000060000000000 :=
  leaf u43_5 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_5b1 : Block u43_5 0x780000000000000200000001000000000110 :=
  leaf u43_5 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_5b2 : Block u43_5 0x6040537c000000d0080000001c000000600 :=
  leaf u43_5 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_5b3 : Block u43_5 0x1fbfac83f7fffa0ff7ffffef83ffffff8af :=
  leaf u43_5 _ (by decide +kernel)

theorem u43_5e0 : Block u43_5 0x1000000000000000000000 :=
  link u43_5 _ u43_4done (by decide +kernel)

theorem u43_5e1 : Block u43_5 0x40 :=
  link u43_5 _ u43_3done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u43_5done : Won u43_5 :=
  joinBlocks u43_5 (blockOr (blockOr u43_5b0 (blockOr u43_5b1 u43_5b2)) (blockOr u43_5b3 (blockOr u43_5e0 u43_5e1))) (by decide +kernel) (by decide +kernel)

def u43_6 : Frame := ⟨0x20000000000880000000001, 0x22000000000080000000000001, 0x1dfffffffff3, 30434, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_6b0 : Block u43_6 0x1000000800000000000000000004 :=
  leaf u43_6 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_6b1 : Block u43_6 0x200000000400010000000000000000000040 :=
  leaf u43_6 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_6b2 : Block u43_6 0x5ff70203e2081017f000000000f800000788 :=
  leaf u43_6 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u43_6b3 : Block u43_6 0x8008fdfc09f7eee00fffffffcf07fffff833 :=
  leaf u43_6 _ (by decide +kernel)

theorem u43_6e0 : Block u43_6 0x200000000000 :=
  link u43_6 _ u43_5done (by decide +kernel)

theorem u43_6e1 : Block u43_6 0x100000000000 :=
  link u43_6 _ u43_2done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u43_6done : Won u43_6 :=
  joinBlocks u43_6 (blockOr (blockOr u43_6b0 (blockOr u43_6b1 u43_6b2)) (blockOr u43_6b3 (blockOr u43_6e0 u43_6e1))) (by decide +kernel) (by decide +kernel)

def u44_0 : Frame := ⟨0x40000000000900000000005, 0x400000000012000000000040000000000001, 0x13fffffffff0, 47336, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u44_0b0 : Block u44_0 0x8000fc200003384820000027000000048 :=
  leaf u44_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u44_0b1 : Block u44_0 0xfff7fff03dffffcc7b7dfffffd8fffffffb7 :=
  leaf u44_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u44_0done : Won u44_0 :=
  joinBlocks u44_0 (blockOr u44_0b0 u44_0b1) (by decide +kernel) (by decide +kernel)

def u44_1 : Frame := ⟨0x60000000000900000000001, 0x120000000000c0000000000001, 0xbfffffffff0, 47606, 5, 217⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u44_1b0 : Block u44_1 0x6400d0080013e00000002000000007040 :=
  leaf u44_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u44_1b1 : Block u44_1 0xfff9bff2ff7ffec1fffffffdffffffff8fbf :=
  leaf u44_1 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u44_1done : Won u44_1 :=
  joinBlocks u44_1 (blockOr u44_1b0 u44_1b1) (by decide +kernel) (by decide +kernel)

def u44_2 : Frame := ⟨0x40000000000900000000001, 0x12000000000040000000000001, 0x1bfffffffff9, 30238, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u44_2b0 : Block u44_2 0xff8000020000000020000000220000000020 :=
  leaf u44_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u44_2b1 : Block u44_2 0x10000101081064400002000100000000c0 :=
  leaf u44_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u44_2b2 : Block u44_2 0x6ffffcfed3001b9fffbc0000ffbf3f7f00 :=
  leaf u44_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u44_2b3 : Block u44_2 0x24ed80000041ffdc0040c0801b :=
  leaf u44_2 _ (by decide +kernel)

theorem u44_2e0 : Block u44_2 0x20000000000000000000000 :=
  link u44_2 _ u44_1done (by decide +kernel)

theorem u44_2e1 : Block u44_2 0x4 :=
  link u44_2 _ u44_0done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u44_2done : Won u44_2 :=
  joinBlocks u44_2 (blockOr (blockOr u44_2b0 (blockOr u44_2b1 u44_2b2)) (blockOr u44_2b3 (blockOr u44_2e0 u44_2e1))) (by decide +kernel) (by decide +kernel)

def u45_0 : Frame := ⟨0x80000000000a00000000011, 0x10000000000a000000000020000000000001, 0x15ffffffffe8, 47624, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_0b0 : Block u45_0 0x40040000008000000000000000000020 :=
  leaf u45_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_0b1 : Block u45_0 0xc02f1e7be400003fff8c000245ffe01e0008 :=
  leaf u45_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_0b2 : Block u45_0 0x3fd0a1801bffff400073fffdba001fe1ffd7 :=
  leaf u45_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u45_0done : Won u45_0 :=
  joinBlocks u45_0 (blockOr u45_0b0 (blockOr u45_0b1 u45_0b2)) (by decide +kernel) (by decide +kernel)

def u45_1 : Frame := ⟨0x90000000000a00000000001, 0xa000000000120000000000001, 0x13ffffffffe8, 47828, 5, 219⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_1b0 : Block u45_1 0x410000000009000000000000000000020 :=
  leaf u45_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_1b1 : Block u45_1 0xfffbeffff5fff66fffffefff5fffffffff08 :=
  leaf u45_1 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_1b2 : Block u45_1 0xa00090000001000a000000000d7 :=
  leaf u45_1 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u45_1done : Won u45_1 :=
  joinBlocks u45_1 (blockOr u45_1b0 (blockOr u45_1b1 u45_1b2)) (by decide +kernel) (by decide +kernel)

def u45_2 : Frame := ⟨0x80000000000a00000000001, 0xa000000000020000000000001, 0x17fffffffffc, 30030, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b0 : Block u45_2 0xffc000000000000000000001000000100000 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b1 : Block u45_2 0x60000000220000080000000000 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b2 : Block u45_2 0x101ff020800002000000000000c0 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b3 : Block u45_2 0x1000f0000000140000100000000040000 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b4 : Block u45_2 0x104000000a300000e0000000404000 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b5 : Block u45_2 0x4408000000400000000000c0000a000 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b6 : Block u45_2 0x4300000000000180001e403000081808 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b7 : Block u45_2 0xa00400040000000000004000030406 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b8 : Block u45_2 0x20000280000d008000000020200000100 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b9 : Block u45_2 0x38000000000000414000058180000200 :=
  leaf u45_2 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u45_2b10 : Block u45_2 0x3c800003800a00061cbc00b0007fa00021 :=
  leaf u45_2 _ (by decide +kernel)

theorem u45_2e0 : Block u45_2 0x10 :=
  link u45_2 _ u45_0done (by decide +kernel)

theorem u45_2e1 : Block u45_2 0x10000000000000000000000 :=
  link u45_2 _ u45_1done (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u45_2done : Won u45_2 :=
  joinBlocks u45_2 (blockOr (blockOr (blockOr u45_2b0 (blockOr u45_2b1 u45_2b2)) (blockOr u45_2b3 (blockOr u45_2b4 u45_2b5))) (blockOr (blockOr u45_2b6 (blockOr u45_2b7 u45_2b8)) (blockOr (blockOr u45_2b9 u45_2b10) (blockOr u45_2e0 u45_2e1)))) (by decide +kernel) (by decide +kernel)

def u46_0 : Frame := ⟨0x100000000000c00000000001, 0x6000000000010000000000001, 0xffffffffffe, 29814, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u46_0b0 : Block u46_0 0xffffffffffffffffffffffffffffffffffff :=
  leaf u46_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u46_0done : Won u46_0 :=
  joinBlocks u46_0 u46_0b0 (by decide +kernel) (by decide +kernel)

def u47_0 : Frame := ⟨0x200000000000800000000001, 0x2000000000008000000000001, 0x1fffffffffff, 17226, 3, 307⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b0 : Block u47_0 0x100000000000000000200000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b1 : Block u47_0 0x8000000000000000000000000004 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b2 : Block u47_0 0x40000000000000200000000000000000000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b3 : Block u47_0 0xf8000000001fc0008000003e400000000002 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b4 : Block u47_0 0x1000040000000000000001000000010000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b5 : Block u47_0 0x140000000200000020000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b6 : Block u47_0 0x800034000000800000000000180000000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b7 : Block u47_0 0x400002000001000006000000400004000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b8 : Block u47_0 0x380001000006000010000000000002000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b9 : Block u47_0 0x180000000410060000000240000000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b10 : Block u47_0 0x4000800000000008000001800089000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b11 : Block u47_0 0x2200200000028801000020000040000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b12 : Block u47_0 0x8050800400010000080000002020000000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b13 : Block u47_0 0x6000400100020005000200000000800000 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b14 : Block u47_0 0x20000000008000100800004010500480 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b15 : Block u47_0 0x90000000c0000200400040000000940 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b16 : Block u47_0 0x30000000080000000000100088008000230 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u47_0b17 : Block u47_0 0x602000024000c0910007000009 :=
  leaf u47_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u47_0done : Won u47_0 :=
  joinBlocks u47_0 (blockOr (blockOr (blockOr (blockOr u47_0b0 u47_0b1) (blockOr u47_0b2 u47_0b3)) (blockOr (blockOr u47_0b4 u47_0b5) (blockOr u47_0b6 (blockOr u47_0b7 u47_0b8)))) (blockOr (blockOr (blockOr u47_0b9 u47_0b10) (blockOr u47_0b11 u47_0b12)) (blockOr (blockOr u47_0b13 u47_0b14) (blockOr u47_0b15 (blockOr u47_0b16 u47_0b17))))) (by decide +kernel) (by decide +kernel)

def u48_0 : Frame := ⟨0x400000000001800000000001, 0x3000000000004000000000001, 0xfffffffffff, 29374, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u48_0b0 : Block u48_0 0xffffffffffffffffffffffffffffffffffff :=
  leaf u48_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u48_0done : Won u48_0 :=
  joinBlocks u48_0 u48_0b0 (by decide +kernel) (by decide +kernel)

def u49_0 : Frame := ⟨0x800000000002800000000001, 0x2800000000002000000000001, 0x17ffffffffff, 29154, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u49_0b0 : Block u49_0 0xffffffffffffffffffffffffffffffffffff :=
  leaf u49_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u49_0done : Won u49_0 :=
  joinBlocks u49_0 u49_0b0 (by decide +kernel) (by decide +kernel)

def u50_0 : Frame := ⟨0x1000000000004800000000001, 0x2400000000001000000000001, 0x1bffffffffff, 28934, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u50_0b0 : Block u50_0 0xffffffffffffffffffffffffffffffffffff :=
  leaf u50_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u50_0done : Won u50_0 :=
  joinBlocks u50_0 u50_0b0 (by decide +kernel) (by decide +kernel)

def u51_0 : Frame := ⟨0x2000000000008800000000001, 0x2200000000000800000000001, 0x1dffffffffff, 28714, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u51_0b0 : Block u51_0 0xffffffffffffffffffffffffffffffffffff :=
  leaf u51_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u51_0done : Won u51_0 :=
  joinBlocks u51_0 u51_0b0 (by decide +kernel) (by decide +kernel)

def u52_0 : Frame := ⟨0x4000000000010800000000001, 0x2100000000000400000000001, 0x1effffffffff, 28494, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u52_0b0 : Block u52_0 0xffffffffffffffffffffffffffffffffffff :=
  leaf u52_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u52_0done : Won u52_0 :=
  joinBlocks u52_0 u52_0b0 (by decide +kernel) (by decide +kernel)

def u53_0 : Frame := ⟨0x8000000000020800000000001, 0x2080000000000200000000001, 0x1f7ffffffffe, 28274, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u53_0b0 : Block u53_0 0xffffffffffffffffffffffffffffffffffff :=
  leaf u53_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u53_0done : Won u53_0 :=
  joinBlocks u53_0 u53_0b0 (by decide +kernel) (by decide +kernel)

def u54_0 : Frame := ⟨0x10000000000040800000000001, 0x2040000000000100000000001, 0x1fbffffffffd, 28054, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u54_0b0 : Block u54_0 0xffffffffffffffffffffffffffffffffffff :=
  leaf u54_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u54_0done : Won u54_0 :=
  joinBlocks u54_0 u54_0b0 (by decide +kernel) (by decide +kernel)

def u55_0 : Frame := ⟨0x20000000000080800000000001, 0x2020000000000080000000001, 0x1fdffffffffb, 27834, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u55_0b0 : Block u55_0 0xffffffffffffffffffffffffffffffffffff :=
  leaf u55_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u55_0done : Won u55_0 :=
  joinBlocks u55_0 u55_0b0 (by decide +kernel) (by decide +kernel)

def u56_0 : Frame := ⟨0x40000000000100800000000001, 0x2010000000000040000000001, 0x1feffffffff7, 27614, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u56_0b0 : Block u56_0 0xc140000c002810800000020020000000000c :=
  leaf u56_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u56_0b1 : Block u56_0 0x3ebffff3ffd7ef7ffffffdffdffffffffff3 :=
  leaf u56_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u56_0done : Won u56_0 :=
  joinBlocks u56_0 (blockOr u56_0b0 u56_0b1) (by decide +kernel) (by decide +kernel)

def u57_0 : Frame := ⟨0x80000000000200800000000001, 0x2008000000000020000000001, 0x1ff7ffffffef, 27394, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u57_0b0 : Block u57_0 0x804000000048000000000400000000000014 :=
  leaf u57_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u57_0b1 : Block u57_0 0x7fbfffffffb7fffffffffbffffffffffffeb :=
  leaf u57_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u57_0done : Won u57_0 :=
  joinBlocks u57_0 (blockOr u57_0b0 u57_0b1) (by decide +kernel) (by decide +kernel)

def u58_0 : Frame := ⟨0x100000000000400800000000001, 0x2004000000000010000000001, 0x1ffbffffffdf, 27174, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u58_0b0 : Block u58_0 0x800000000000000000080020000003a004 :=
  leaf u58_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u58_0b1 : Block u58_0 0xff7ffffffffffffffffff7ffdffffffc5ffb :=
  leaf u58_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u58_0done : Won u58_0 :=
  joinBlocks u58_0 (blockOr u58_0b0 u58_0b1) (by decide +kernel) (by decide +kernel)

def u59_0 : Frame := ⟨0x200000000000800800000000001, 0x2002000000000008000000001, 0x1ffdffffffbf, 26954, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u59_0b0 : Block u59_0 0x440000100100000000001000200000010044 :=
  leaf u59_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u59_0b1 : Block u59_0 0xbbffffeffeffffffffffefffdffffffeffbb :=
  leaf u59_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u59_0done : Won u59_0 :=
  joinBlocks u59_0 (blockOr u59_0b0 u59_0b1) (by decide +kernel) (by decide +kernel)

def u60_0 : Frame := ⟨0x400000000001000800000000001, 0x2001000000000004000000001, 0x1ffeffffff7f, 26734, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u60_0b0 : Block u60_0 0x20000200200120000002000200000000004 :=
  leaf u60_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u60_0b1 : Block u60_0 0xfdffffdffdffedffffffdfffdffffffffffb :=
  leaf u60_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u60_0done : Won u60_0 :=
  joinBlocks u60_0 (blockOr u60_0b0 u60_0b1) (by decide +kernel) (by decide +kernel)

def u61_0 : Frame := ⟨0x800000000002000800000000001, 0x2000800000000002000000001, 0x1fff7ffffeff, 26514, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u61_0b0 : Block u61_0 0x10000400440020000004000200000000004 :=
  leaf u61_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u61_0b1 : Block u61_0 0xfeffffbffbbffdffffffbfffdffffffffffb :=
  leaf u61_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u61_0done : Won u61_0 :=
  joinBlocks u61_0 (blockOr u61_0b0 u61_0b1) (by decide +kernel) (by decide +kernel)

def u62_0 : Frame := ⟨0x1000000000004000800000000001, 0x2000400000000001000000001, 0x1fffbffffdff, 26294, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u62_0b0 : Block u62_0 0x1000e40000000001000200000000004 :=
  leaf u62_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u62_0b1 : Block u62_0 0xff780620000818403cffa000100000020200 :=
  leaf u62_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u62_0b2 : Block u62_0 0x87f8dff1b7e7bfc3004fffcffffffdfdfb :=
  leaf u62_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u62_0done : Won u62_0 :=
  joinBlocks u62_0 (blockOr u62_0b0 (blockOr u62_0b1 u62_0b2)) (by decide +kernel) (by decide +kernel)

def u63_0 : Frame := ⟨0x2000000000008000800000000001, 0x2000200000000000800000001, 0x1fffdffffbff, 26074, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u63_0b0 : Block u63_0 0x1001800000000000000200000000004 :=
  leaf u63_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u63_0b1 : Block u63_0 0xff38000004c8120008010000040000140400 :=
  leaf u63_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u63_0b2 : Block u63_0 0xc7feffe337edfff7feffffdbffffebfbfb :=
  leaf u63_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u63_0done : Won u63_0 :=
  joinBlocks u63_0 (blockOr u63_0b0 (blockOr u63_0b1 u63_0b2)) (by decide +kernel) (by decide +kernel)

def u64_0 : Frame := ⟨0x4000000000010000800000000001, 0x2000100000000000400000001, 0x1fffeffff7ff, 25858, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u64_0b0 : Block u64_0 0x4002840000000020000000000000800 :=
  leaf u64_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u64_0b1 : Block u64_0 0xfe2802001488120000000000200000280004 :=
  leaf u64_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u64_0b2 : Block u64_0 0x1d7f9ffc337edfffffdffffdfffffd7f7fb :=
  leaf u64_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u64_0done : Won u64_0 :=
  joinBlocks u64_0 (blockOr u64_0b0 (blockOr u64_0b1 u64_0b2)) (by decide +kernel) (by decide +kernel)

def u65_0 : Frame := ⟨0x8000000000020000800000000001, 0x2000080000000000200000001, 0x1ffff7ffefff, 25650, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u65_0b0 : Block u65_0 0x1800006008000000040000000000000000 :=
  leaf u65_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u65_0b1 : Block u65_0 0x40019c0100000000000200001501004 :=
  leaf u65_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u65_0b2 : Block u65_0 0xffe7fbff8637effffffbffffdffffeafeffb :=
  leaf u65_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u65_0done : Won u65_0 :=
  joinBlocks u65_0 (blockOr u65_0b0 (blockOr u65_0b1 u65_0b2)) (by decide +kernel) (by decide +kernel)

def u66_0 : Frame := ⟨0x10000000000040000800000000001, 0x2000040000000000100000001, 0x1ffffbffdfff, 25454, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u66_0b0 : Block u66_0 0x8000008008000000080000000000000000 :=
  leaf u66_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u66_0b1 : Block u66_0 0x8007940100040000000200000a02004 :=
  leaf u66_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u66_0b2 : Block u66_0 0xff7ff7ff06b7efffbff7ffffdfffff5fdffb :=
  leaf u66_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u66_0done : Won u66_0 :=
  joinBlocks u66_0 (blockOr u66_0b0 (blockOr u66_0b1 u66_0b2)) (by decide +kernel) (by decide +kernel)

def u67_0 : Frame := ⟨0x20000000000080000800000000001, 0x2000020000000000080000001, 0x1ffffdffbfff, 25274, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u67_0b0 : Block u67_0 0xc000018000000080000200200000000000 :=
  leaf u67_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u67_0b1 : Block u67_0 0x3fc0000000100000100000000000000004 :=
  leaf u67_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u67_0b2 : Block u67_0 0xff003dfc7fdfefff7fe7fdbf5fffff7f7ef8 :=
  leaf u67_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u67_0b3 : Block u67_0 0x2020020000000080040800000808103 :=
  leaf u67_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u67_0done : Won u67_0 :=
  joinBlocks u67_0 (blockOr (blockOr u67_0b0 u67_0b1) (blockOr u67_0b2 u67_0b3)) (by decide +kernel) (by decide +kernel)

def u68_0 : Frame := ⟨0x40000000000100000800000000001, 0x2000010000000000040000001, 0x1ffffeff7fff, 25114, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u68_0b0 : Block u68_0 0x4000024148000000000000000000008000 :=
  leaf u68_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u68_0b1 : Block u68_0 0x100000200200000000000004 :=
  leaf u68_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u68_0b2 : Block u68_0 0xfd0c0001be1000085dcfd88037e00a801008 :=
  leaf u68_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u68_0b3 : Block u68_0 0x2b3fffc00a7eff7a210257fc81ff57f6ff3 :=
  leaf u68_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u68_0done : Won u68_0 :=
  joinBlocks u68_0 (blockOr (blockOr u68_0b0 u68_0b1) (blockOr u68_0b2 u68_0b3)) (by decide +kernel) (by decide +kernel)

def u69_0 : Frame := ⟨0x80000000000200000800000000001, 0x2000008000000000020000001, 0x1fffff7effff, 24978, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u69_0b0 : Block u69_0 0x807e0040040000000000000200000000000 :=
  leaf u69_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u69_0b1 : Block u69_0 0x400000000001000004 :=
  leaf u69_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u69_0b2 : Block u69_0 0xf7f80003ff18101ced9ff00015e7d40115f8 :=
  leaf u69_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u69_0b3 : Block u69_0 0x1ff800a7efe312200fffca182afeea03 :=
  leaf u69_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u69_0done : Won u69_0 :=
  joinBlocks u69_0 (blockOr (blockOr u69_0b0 u69_0b1) (blockOr u69_0b2 u69_0b3)) (by decide +kernel) (by decide +kernel)

def u70_0 : Frame := ⟨0x100000000000400000800000000001, 0x2000004000000000010000001, 0x1fffffbdffff, 24870, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u70_0b0 : Block u70_0 0x94140000000800000000000000000 :=
  leaf u70_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u70_0b1 : Block u70_0 0x40010100400000200200000000004 :=
  leaf u70_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u70_0b2 : Block u70_0 0xfffffff2beafeffbff7ffdffdffffffffffb :=
  leaf u70_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u70_0done : Won u70_0 :=
  joinBlocks u70_0 (blockOr u70_0b0 (blockOr u70_0b1 u70_0b2)) (by decide +kernel) (by decide +kernel)

def u71_0 : Frame := ⟨0x200000000000800000800000000001, 0x2000002000000000008000001, 0x1fffffdbffff, 24794, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u71_0b0 : Block u71_0 0x1a0010000001000000200000000000 :=
  leaf u71_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u71_0b1 : Block u71_0 0xdf780005ff48103bf660000000000404000c :=
  leaf u71_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u71_0b2 : Block u71_0 0x2087ffe000a7efc4089fffffdffffbfbfff3 :=
  leaf u71_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u71_0done : Won u71_0 :=
  joinBlocks u71_0 (blockOr u71_0b0 (blockOr u71_0b1 u71_0b2)) (by decide +kernel) (by decide +kernel)

def u72_0 : Frame := ⟨0x400000000001000000800000000001, 0x2000001000000000004000001, 0x1fffffe7ffff, 24754, 4, 262⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u72_0b0 : Block u72_0 0x8c00300010000000000000200008010004 :=
  leaf u72_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u72_0b1 : Block u72_0 0xff70000fff481077feff3000170180080000 :=
  leaf u72_0 _ (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem u72_0b2 : Block u72_0 0x3ffc000a7ef880100cfffc8fe77f6fffb :=
  leaf u72_0 _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem u72_0done : Won u72_0 :=
  joinBlocks u72_0 (blockOr u72_0b0 (blockOr u72_0b1 u72_0b2)) (by decide +kernel) (by decide +kernel)

theorem pass0 : Won (caseFrame 0) :=
  sameSound tight75done _ (by decide +kernel)

theorem pass2 : Won (caseFrame 2) :=
  sameSound u2_3done _ (by decide +kernel)

theorem pass3 : Won (caseFrame 3) :=
  sameSound u3_2done _ (by decide +kernel)

theorem pass4 : Won (caseFrame 4) :=
  sameSound u4_1done _ (by decide +kernel)

theorem pass5 : Won (caseFrame 5) :=
  sameSound u5_0done _ (by decide +kernel)

theorem pass6 : Won (caseFrame 6) :=
  sameSound u6_0done _ (by decide +kernel)

theorem pass7 : Won (caseFrame 7) :=
  sameSound u7_0done _ (by decide +kernel)

theorem pass8 : Won (caseFrame 8) :=
  sameSound u8_0done _ (by decide +kernel)

theorem pass9 : Won (caseFrame 9) :=
  sameSound u9_0done _ (by decide +kernel)

theorem pass10 : Won (caseFrame 10) :=
  sameSound u10_0done _ (by decide +kernel)

theorem pass11 : Won (caseFrame 11) :=
  sameSound u11_0done _ (by decide +kernel)

theorem pass12 : Won (caseFrame 12) :=
  sameSound u12_0done _ (by decide +kernel)

theorem pass13 : Won (caseFrame 13) :=
  sameSound u13_0done _ (by decide +kernel)

theorem pass14 : Won (caseFrame 14) :=
  sameSound u14_0done _ (by decide +kernel)

theorem pass15 : Won (caseFrame 15) :=
  sameSound u15_0done _ (by decide +kernel)

theorem pass16 : Won (caseFrame 16) :=
  sameSound u16_0done _ (by decide +kernel)

theorem pass17 : Won (caseFrame 17) :=
  sameSound u17_0done _ (by decide +kernel)

theorem pass18 : Won (caseFrame 18) :=
  sameSound u18_0done _ (by decide +kernel)

theorem pass19 : Won (caseFrame 19) :=
  sameSound u19_0done _ (by decide +kernel)

theorem pass20 : Won (caseFrame 20) :=
  sameSound u20_0done _ (by decide +kernel)

theorem pass21 : Won (caseFrame 21) :=
  sameSound u21_0done _ (by decide +kernel)

theorem pass22 : Won (caseFrame 22) :=
  sameSound u22_0done _ (by decide +kernel)

theorem pass23 : Won (caseFrame 23) :=
  sameSound u23_0done _ (by decide +kernel)

theorem pass24 : Won (caseFrame 24) :=
  sameSound u24_0done _ (by decide +kernel)

theorem pass25 : Won (caseFrame 25) :=
  sameSound u25_0done _ (by decide +kernel)

theorem pass26 : Won (caseFrame 26) :=
  sameSound u26_0done _ (by decide +kernel)

theorem pass27 : Won (caseFrame 27) :=
  sameSound u27_0done _ (by decide +kernel)

theorem pass28 : Won (caseFrame 28) :=
  sameSound u28_0done _ (by decide +kernel)

theorem pass29 : Won (caseFrame 29) :=
  sameSound u29_0done _ (by decide +kernel)

theorem pass30 : Won (caseFrame 30) :=
  sameSound u30_0done _ (by decide +kernel)

theorem pass31 : Won (caseFrame 31) :=
  sameSound u31_0done _ (by decide +kernel)

theorem pass32 : Won (caseFrame 32) :=
  sameSound u32_0done _ (by decide +kernel)

theorem pass33 : Won (caseFrame 33) :=
  sameSound u33_0done _ (by decide +kernel)

theorem pass34 : Won (caseFrame 34) :=
  sameSound u34_0done _ (by decide +kernel)

theorem pass35 : Won (caseFrame 35) :=
  sameSound u35_0done _ (by decide +kernel)

theorem pass36 : Won (caseFrame 36) :=
  sameSound u36_0done _ (by decide +kernel)

theorem pass37 : Won (caseFrame 37) :=
  sameSound u37_0done _ (by decide +kernel)

theorem pass38 : Won (caseFrame 38) :=
  sameSound u38_1done _ (by decide +kernel)

theorem pass39 : Won (caseFrame 39) :=
  sameSound u39_4done _ (by decide +kernel)

theorem pass40 : Won (caseFrame 40) :=
  sameSound u40_2done _ (by decide +kernel)

theorem pass41 : Won (caseFrame 41) :=
  sameSound u41_10done _ (by decide +kernel)

theorem pass42 : Won (caseFrame 42) :=
  sameSound u42_2done _ (by decide +kernel)

theorem pass43 : Won (caseFrame 43) :=
  sameSound u43_6done _ (by decide +kernel)

theorem pass44 : Won (caseFrame 44) :=
  sameSound u44_2done _ (by decide +kernel)

theorem pass45 : Won (caseFrame 45) :=
  sameSound u45_2done _ (by decide +kernel)

theorem pass46 : Won (caseFrame 46) :=
  sameSound u46_0done _ (by decide +kernel)

theorem pass47 : Won (caseFrame 47) :=
  sameSound u47_0done _ (by decide +kernel)

theorem pass48 : Won (caseFrame 48) :=
  sameSound u48_0done _ (by decide +kernel)

theorem pass49 : Won (caseFrame 49) :=
  sameSound u49_0done _ (by decide +kernel)

theorem pass50 : Won (caseFrame 50) :=
  sameSound u50_0done _ (by decide +kernel)

theorem pass51 : Won (caseFrame 51) :=
  sameSound u51_0done _ (by decide +kernel)

theorem pass52 : Won (caseFrame 52) :=
  sameSound u52_0done _ (by decide +kernel)

theorem pass53 : Won (caseFrame 53) :=
  sameSound u53_0done _ (by decide +kernel)

theorem pass54 : Won (caseFrame 54) :=
  sameSound u54_0done _ (by decide +kernel)

theorem pass55 : Won (caseFrame 55) :=
  sameSound u55_0done _ (by decide +kernel)

theorem pass56 : Won (caseFrame 56) :=
  sameSound u56_0done _ (by decide +kernel)

theorem pass57 : Won (caseFrame 57) :=
  sameSound u57_0done _ (by decide +kernel)

theorem pass58 : Won (caseFrame 58) :=
  sameSound u58_0done _ (by decide +kernel)

theorem pass59 : Won (caseFrame 59) :=
  sameSound u59_0done _ (by decide +kernel)

theorem pass60 : Won (caseFrame 60) :=
  sameSound u60_0done _ (by decide +kernel)

theorem pass61 : Won (caseFrame 61) :=
  sameSound u61_0done _ (by decide +kernel)

theorem pass62 : Won (caseFrame 62) :=
  sameSound u62_0done _ (by decide +kernel)

theorem pass63 : Won (caseFrame 63) :=
  sameSound u63_0done _ (by decide +kernel)

theorem pass64 : Won (caseFrame 64) :=
  sameSound u64_0done _ (by decide +kernel)

theorem pass65 : Won (caseFrame 65) :=
  sameSound u65_0done _ (by decide +kernel)

theorem pass66 : Won (caseFrame 66) :=
  sameSound u66_0done _ (by decide +kernel)

theorem pass67 : Won (caseFrame 67) :=
  sameSound u67_0done _ (by decide +kernel)

theorem pass68 : Won (caseFrame 68) :=
  sameSound u68_0done _ (by decide +kernel)

theorem pass69 : Won (caseFrame 69) :=
  sameSound u69_0done _ (by decide +kernel)

theorem pass70 : Won (caseFrame 70) :=
  sameSound u70_0done _ (by decide +kernel)

theorem pass71 : Won (caseFrame 71) :=
  sameSound u71_0done _ (by decide +kernel)

theorem pass72 : Won (caseFrame 72) :=
  sameSound u72_0done _ (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem allCases (i : ℕ) (hi : i ≤ 72) (h : i ≠ 1) : Won (caseFrame i) := by
  interval_cases i
  · exact pass0
  · contradiction
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31
  · exact pass32
  · exact pass33
  · exact pass34
  · exact pass35
  · exact pass36
  · exact pass37
  · exact pass38
  · exact pass39
  · exact pass40
  · exact pass41
  · exact pass42
  · exact pass43
  · exact pass44
  · exact pass45
  · exact pass46
  · exact pass47
  · exact pass48
  · exact pass49
  · exact pass50
  · exact pass51
  · exact pass52
  · exact pass53
  · exact pass54
  · exact pass55
  · exact pass56
  · exact pass57
  · exact pass58
  · exact pass59
  · exact pass60
  · exact pass61
  · exact pass62
  · exact pass63
  · exact pass64
  · exact pass65
  · exact pass66
  · exact pass67
  · exact pass68
  · exact pass69
  · exact pass70
  · exact pass71
  · exact pass72

end
end StickSearch

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1.H3 := by
  intro M m0 m47 _ h4 _ _ cover
  exact le_trans (by decide : 448 ≤ 449) (StickSearch.highFour M m0 m47 h4 cover StickSearch.allCases)
