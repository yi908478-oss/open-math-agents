import OMAReductions.R_oeis_a391205_R1_H2_R1

/-!
# Decimal powers of 2 + 10^p t

For p ≥ 12 the low 3p digits have one exceptional residue among
0 ≤ t mod 10^(2p) < 20*10^p with 10 not dividing t. There is a complete
test one digit further, and two more digits always suffice. The latter
window is optimal at every p. The high part of t is unrestricted.

The finite range 6 ≤ p < 12 is the independent H1 certificate.
For the underlying question see https://oeis.org/A391205 .
The quadratic-coefficient method is motivated by the earlier reduction
https://github.com/lefttosolve2/open-math-agents/blob/41bcd89efe521ad73f9a097a546d0af675473a15/reductions/oeis-a391205.R1.H2.R1.lean .
The public LTS failure record for oeis-a391205.R1.H2.R1.H2 describes
the 12-place split at a lower carry bound. Here the bound is 20 and
we prove rigidity, a sharp two-digit extension and the finite gap cases.
-/

namespace OMA.R_oeis_a391205_R1_H2_R1_H2_R1

/-- Linear and quadratic coefficients of (2 + X)^k, in increasing exponent order. -/
private def pairs : List (ℕ × ℕ) :=
  [(1,0),(4,1),(12,6),(32,24),(80,80),(192,240),(448,672),
   (1024,1792),(2304,4608),(5120,11520),(11264,28160),(24576,67584),
   (53248,159744),(114688,372736)]

private def coeff : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 => (2^k + 2*(coeff k).1, (coeff k).1 + 2*(coeff k).2)

private theorem expand (q t k : ℕ) : ∃ z : ℕ,
    (2+q*t)^k = 2^k + q*((coeff k).1*t + q*((coeff k).2*t^2 + q*z)) := by
  induction k with
  | zero => exact ⟨0, by simp [coeff]⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨2*z + (coeff k).2*t^3 + q*t*z, ?_⟩
    rw [pow_succ, hz, coeff, pow_succ]
    dsimp only
    ring

/-- The test includes carries from the entire linear term. -/
private def Safe (p t : ℕ) : Prop :=
  ∀ z ∈ pairs, ∀ i : ℕ, i < p →
    z.1*t / 10^i % 10 ≠ 7 ∧ (z.2*t^2 + z.1*t / 10^p) / 10^i % 10 ≠ 7

private def Hit (p t n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ ∃ i : ℕ, i < n ∧ (2+10^p*t)^k / 10^i % 10 = 7

private theorem digit_eq {a b d : ℕ} (h : Nat.ModEq (d*10) a b) :
    a / d % 10 = b / d % 10 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b]
  exact congrArg (· / d) h

private theorem drop_high (a b i p : ℕ) (hi : i < p) :
    (a + 10^p*b) / 10^i % 10 = a / 10^i % 10 := by
  apply digit_eq
  have hd : 10^i*10 ∣ 10^p := by rw [← pow_succ]; exact pow_dvd_pow 10 hi
  exact ((Nat.modEq_iff_dvd' (Nat.le_add_right a (10^p*b))).mpr
    (by simpa using dvd_mul_of_dvd_left hd b)).symm

private theorem safe_of_miss {p t : ℕ} (hp : 6 ≤ p) (no : ¬ Hit p t (3*p)) : Safe p t := by
  have entries : ∀ z ∈ pairs, ∃ k : Fin 15, 0 < k.val ∧ coeff k.val = z := by decide +kernel
  have small : ∀ k : Fin 15, 2^k.val < 10^6 := by decide +kernel
  intro z hz i hi
  obtain ⟨k,hk,rfl⟩ := entries z hz
  obtain ⟨u,hu⟩ := expand (10^p) t k.val
  have qp : 0 < (10:ℕ)^p := by positivity
  have ct := lt_of_lt_of_le (small k) (Nat.pow_le_pow_right (by decide : 0 < 10) hp)
  have e : (2+10^p*t)^k.val / 10^p =
      (coeff k.val).1*t + 10^p*((coeff k.val).2*t^2 + 10^p*u) := by
    rw [hu,Nat.add_mul_div_left _ _ qp,Nat.div_eq_of_lt ct,zero_add]
  constructor
  · intro bad
    refine no ⟨k.val,hk,by omega,p+i,by omega,?_⟩
    rw [pow_add, ← Nat.div_div_eq_div_mul, e, drop_high _ _ _ _ hi]
    exact bad
  · intro bad
    refine no ⟨k.val,hk,by omega,p+p+i,by omega,?_⟩
    rw [pow_add, ← Nat.div_div_eq_div_mul, pow_add, ← Nat.div_div_eq_div_mul, e,
      Nat.add_mul_div_left _ _ qp, ← add_assoc, add_comm ((coeff k.val).1*t/10^p),
      drop_high _ _ _ _ hi]
    exact bad

private theorem transfer {p t n k : ℕ} (hn : n ≤ p+k)
    (hh : Hit p (t % 10^k) n) : Hit p t n := by
  obtain ⟨m,hm,hm',i,hi,he⟩ := hh
  have h : Nat.ModEq (10^(p+k)) (2+10^p*(t%10^k)) (2+10^p*t) := by
    rw [pow_add]
    exact ((Nat.mod_modEq t _).mul_left' (10^p)).add_left 2
  have d : 10^i * 10 ∣ 10^(p+k) := by
    rw [← pow_succ]; exact pow_dvd_pow 10 (by omega)
  exact ⟨m,hm,hm',i,hi,(digit_eq ((h.pow m).of_dvd d)).symm.trans he⟩

/-- A quotient-free certificate. At most 20*c - 1 can be carried
into the quadratic block. All quantities here are exact integers. -/
private def blocked (d r : ℕ) : Bool :=
  pairs.any fun z =>
    let b := z.2*r^2 % (d*10)
    z.1*r / d % 10 == 7 || (decide (7*d ≤ b) && decide (b + 20*z.1 ≤ 8*d))

private theorem open_digit {p t : ℕ} (hs : Safe p t) (ht : t < 20*10^p)
    (j : ℕ) (hj : j < p) : blocked (10^j) (t%10^(j+1)) = false := by
  let d := (10:ℕ)^j
  let r := t % 10^(j+1)
  have hm : Nat.ModEq (d*10) r t := by
    dsimp [r,d]; rw [← pow_succ]; exact Nat.mod_modEq t _
  by_contra h
  have h' : blocked d r = true := by
    have b : blocked d r ≠ false := h
    exact Bool.eq_true_of_not_eq_false b
  unfold blocked at h'
  obtain ⟨z,hz,hb⟩ := List.any_eq_true.mp h'
  rcases (Bool.or_eq_true _ _).mp hb with l | b
  · exact (hs z hz j hj).1 ((digit_eq (hm.mul_left _)).symm.trans (eq_of_beq l))
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at b
    have cp : 0 < z.1 := by
      have ck : ∀ a ∈ pairs, 0 < a.1 := by decide +kernel
      exact ck z hz
    have cw : z.1*t/10^p < 20*z.1 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm 20 z.1,mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ht cp
    let v := z.2*r^2 % (d*10)
    have h1 : 7*d ≤ v := b.1
    have h2 : v + 20*z.1 ≤ 8*d := b.2
    have eq : Nat.ModEq (d*10) (v + z.1*t/10^p) (z.2*t^2 + z.1*t/10^p) :=
      ((Nat.mod_modEq (z.2*r^2) _).trans ((hm.pow 2).mul_left _)).add_right _
    apply (hs z hz j hj).2
    have h3 : (v+z.1*t/10^p) / d = 7 :=
      Nat.div_eq_of_lt_le (h1.trans (Nat.le_add_right _ _))
        (lt_of_lt_of_le (Nat.add_lt_add_left cw v) h2)
    exact (digit_eq eq).symm.trans (by rw [h3])

private def tails : List ℕ := [2,5,8,11,14,20,23]

private def numerators : List ℕ :=
  [0,10,13,20,40,80,88,90,100,120,130,160,161,170,188,200,210,
   213,240,256,261,280,288,290,320,336,370,388,400,410,413,420,
   440,480,488,490,500,520,530,640,656,661,680,688,690,720,736,770,788]

private def leaf (q r : ℕ) : Bool :=
  (numerators.any fun u => 800*r == 10400+u*q) || tails.any (fun v => 24*r+8 == v*q)

private def scan : ℕ → ℕ → ℕ → Bool
  | 0, q, r => leaf q r
  | n+1, q, r => (List.range 10).all fun b =>
    blocked q (r + q*b) || scan n (q*10) (r+q*b)

private theorem descend {p t : ℕ} (hs : Safe p t) (ht : t < 20*10^p)
    (i n : ℕ) (hn : i+n ≤ p)
    (start : scan n (10^i) (t%10^i) = true) :
    leaf (10^(i+n)) (t%10^(i+n)) = true := by
  induction n generalizing i with
  | zero => exact start
  | succ n ih =>
    rw [scan] at start
    have dig := (List.all_eq_true.mp start) (t/10^i%10)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rw [← Nat.mod_mul,← pow_succ,open_digit hs ht i (by omega),Bool.false_or] at dig
    rw [show i+n.succ = i+1+n by omega]
    exact ih (i+1) (by omega) dig

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem table12 : ∀ b : Fin 9, scan 11 10 (b.val+1) = true := by decide +kernel

private theorem low12 {p t : ℕ} (hp : 12 ≤ p) (hn : ¬ 10 ∣ t)
    (hs : Safe p t) (ht : t < 20*10^p) :
    (∃ u ∈ numerators, 800*(t%10^12) = 10400+u*10^12) ∨ ∃ v ∈ tails, 24*(t%10^12)+8 = v*10^12 := by
  have hlt := Nat.mod_lt t (by decide : 0<10)
  have hn0 : t%10 ≠ 0 := fun e => hn (Nat.dvd_of_mod_eq_zero e)
  have s := table12 ⟨t%10-1,by omega⟩
  dsimp only at s
  rw [show t%10-1+1=t%10 by omega] at s
  have L := descend hs ht 1 11 hp s
  change leaf (10^12) (t%10^12) = true at L
  simp only [leaf,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at L
  exact L

private theorem hit13 {p t : ℕ} (hp : 12 ≤ p) (hs : Safe p t) (ht : t < 19*10^p)
    (he : t % 10^7 = 13) : False := by
  have eq : Nat.ModEq (10^7) t 13 := by rw [← he]; exact (Nat.mod_modEq _ _).symm
  have qp : 0 < (10:ℕ)^p := by positivity
  by_cases h : t < 9*10^p
  · have bad := (hs (2304,4608) (by decide) 5 (by omega)).2
    have d := digit_eq ((((eq.pow 2).mul_left 4608).add_right (2304*t/10^p)).of_dvd
      (by decide : 10^5*10 ∣ 10^7))
    change (4608*t^2+2304*t/10^p) / 10^5 % 10 ≠ 7 at bad
    rw [d] at bad
    have w : 2304*t/10^p < 20736 := (Nat.div_lt_iff_lt_mul qp).mpr (by omega)
    exact bad ((show ∀ x : ℕ, x < 20736 → (4608*13^2+x) / 10^5 % 10 = 7 from
      by intro x hx; clear * - x hx; omega) _ w)
  by_cases h' : 5*t < 94*10^p
  · have bad := (hs (53248,159744) (by decide) 6 (by omega)).2
    have d := digit_eq (d := 10^6) (((eq.pow 2).mul_left 159744).add_right (53248*t/10^p))
    change (159744*t^2+53248*t/10^p) / 10^6 % 10 ≠ 7 at bad
    rw [d] at bad
    have wl : 479232 ≤ 53248*t/10^p := (Nat.le_div_iff_mul_le qp).mpr (by omega)
    have wu : 53248*t/10^p < 1003264 := (Nat.div_lt_iff_lt_mul qp).mpr (by omega)
    omega
  · have bad := (hs (11264,28160) (by decide) 4 (by omega)).2
    have d := digit_eq ((((eq.pow 2).mul_left 28160).add_right (11264*t/10^p)).of_dvd
      (by decide : 10^4*10 ∣ 10^7))
    change (28160*t^2+11264*t/10^p) / 10^4 % 10 ≠ 7 at bad
    rw [d] at bad
    have wl : 210960 ≤ 11264*t/10^p := (Nat.le_div_iff_mul_le qp).mpr (by omega)
    have wu : 11264*t/10^p < 214016 := (Nat.div_lt_iff_lt_mul qp).mpr (by omega)
    omega

/-- A tail near a rational boundary approaches it strictly from below. -/
private theorem floor24 {q a v c : ℕ} (hq : 10^12 ≤ q) (e : 24*a+8 = v*q)
    (hc : 0 < c) (hb : c ≤ 114688) : c*a / q = (c*v-1)/24 := by
  have vp : 0 < v := by by_contra! h; rw [show v=0 by omega,zero_mul] at e; omega
  have cv := Nat.mul_pos hc vp
  have h1 : ((c*v-1)/24)*24+1 ≤ c*v := by omega
  have h2 : c*v ≤ ((c*v-1)/24 + 1)*24 := by omega
  have h3 := Nat.mul_le_mul_right q h1
  have h4 := Nat.mul_le_mul_right q h2
  have h5 := congrArg (fun x => c*x) e
  apply Nat.div_eq_of_lt_le
  · nlinarith only [h3,h5,hq,hb]
  · nlinarith only [h4,h5,hc]

private theorem qmod {j : ℕ} (hj : 12 ≤ j) : (10:ℕ)^j % 5760 = 640 := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ,Nat.mul_mod,ih]

/-- The only two continuations left over by the linear test have
the same second-power digit, with room for the whole carry. -/
private theorem square7 {q a w : ℕ} (hq : 10^12 ≤ q) (hmod : q%5760 = 640)
    (h : 24*a+8 = 5*q ∨ 24*a+8 = 125*q) (hw : w < 80) :
    (a^2+w)/q%10 = 7 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, q = 5760*m + 640 := ⟨q/5760,by omega⟩
  rcases h with h | h
  · have e : 576*(a^2+w) = (576*(250*m+27)+368)*q+64+576*w := by
      have e1 := congrArg (fun x : ℕ => x^2) h
      have e2 := congrArg (fun x : ℕ => x*q) hm
      nlinarith only [e1,e2,h]
    have eq : (a^2+w)/q = 250*m+27 := by
      apply Nat.div_eq_of_lt_le <;> nlinarith only [e,hq,hw]
    rw [eq];omega
  · have e : 576*(a^2+w) = (576*(156250*m+17357)+368)*q+64+576*w := by
      have e1 := congrArg (fun x : ℕ => x^2) h
      have e2 := congrArg (fun x : ℕ => x*q) hm
      nlinarith only [e1,e2,h]
    have eq : (a^2+w)/q = 156250*m+17357 := by
      apply Nat.div_eq_of_lt_le <;> nlinarith only [e,hq,hw]
    rw [eq];omega

private theorem pair_bounds : ∀ z ∈ pairs, 0 < z.1 ∧ z.1 ≤ 114688 := by decide +kernel

private theorem next_cases : ∀ v ∈ tails, ∀ d : Fin 10, let u := v + 24*d.val
    (∃ v' ∈ tails, u = v'*10) ∨ (u=5 ∨ u=125) ∨
      ∃ z ∈ pairs, (z.1*u-1)/24 % 10 = 7 := by decide +kernel

private theorem extend {p t j : ℕ} (hs : Safe p t) (ht : t < 20*10^p)
    (hj : 12 ≤ j) (hlt : j < p)
    (per : ∃ v ∈ tails, 24*(t%10^j)+8 = v*10^j) :
    ∃ v ∈ tails, 24*(t%10^(j+1))+8 = v*10^(j+1) := by
  obtain ⟨v,hv,e⟩ := per
  let q := (10:ℕ)^j
  let d : Fin 10 := ⟨t/q%10, Nat.mod_lt _ (by decide)⟩
  let u := v + 24*d.val
  let a := t % 10^(j+1)
  have hq : 10^12 ≤ q := Nat.pow_le_pow_right (by decide) hj
  have eq : 24*a+8 = u*q := by
    change 24*(t%q)+8 = v*q at e
    have ea : a = t%q + q*d.val := by
      unfold a; rw [pow_succ]; exact Nat.mod_mul
    rw [ea];unfold u; nlinarith only [e]
  have eqm : Nat.ModEq (q*10) a t := by
    unfold a; rw [pow_succ]; exact Nat.mod_modEq _ _
  rcases next_cases v hv d with ok | rem | bad
  · obtain ⟨w,hw,hw'⟩ := ok
    refine ⟨w,hw,?_⟩
    change 24*a+8 = w*10^(j+1)
    change u=w*10 at hw'
    rw [eq,hw',pow_succ];unfold q; ring
  · have r : 24*a+8 = 5*q ∨ 24*a+8 = 125*q := by
      change u=5 ∨ u=125 at rem
      rcases rem with h | h <;> rw [eq,h] <;> simp
    have hw : 4*t/10^p < 80 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    have dig := square7 hq (qmod hj) r hw
    have ng := (hs (4,1) (by decide) j hlt).2
    change (1*t^2+4*t/10^p) / q % 10 ≠ 7 at ng
    rw [one_mul] at ng
    exact (ng ((digit_eq ((eqm.pow 2).add_right _)).symm.trans dig)).elim
  · obtain ⟨z,hz,bad⟩ := bad
    obtain ⟨hc,hb⟩ := pair_bounds z hz
    have e1 := floor24 hq eq hc hb
    have ng := (hs z hz j hlt).1
    apply (ng _).elim
    rw [← digit_eq (eqm.mul_left z.1), e1]
    exact bad

set_option maxHeartbeats 2000000 in
private theorem terminal_cases : ∀ v ∈ tails, ∀ h : Fin 20,
    ∃ z ∈ pairs, ∃ i : Fin 5,
    (z.2*33333^2 + (z.1*(v+24*h.val)-1)/24) / 10^i.val % 10 = 7 := by
  decide +kernel

private theorem rem5 {a : ℕ} (he : ∃ v ∈ tails, 24*a+8 = v*10^12) : a%10^5 = 33333 := by
  obtain ⟨b,hb,heq⟩ := he
  simp [tails] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem terminal {p t : ℕ} (hp : 12 ≤ p) (hs : Safe p t) (ht : t < 20*10^p)
    (he : ∃ v ∈ tails, 24*(t%10^12)+8 = v*10^12) : False := by
  have allj : ∀ j : ℕ, 12 ≤ j → j ≤ p → ∃ v ∈ tails, 24*(t%10^j)+8 = v*10^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => he
    | succ j hj ih =>
      intro hh
      exact extend hs ht hj hh (ih (Nat.le_of_succ_le hh))
  obtain ⟨v,hv,e⟩ := allj p hp le_rfl
  have qp := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hp
  let h : Fin 20 := ⟨t/10^p,(Nat.div_lt_iff_lt_mul (by positivity)).mpr ht⟩
  have eq : 24*t+8 = (v+24*h.val)*10^p := by
    change 24*t+8 = (v+24*(t/10^p))*10^p
    nlinarith only [e,Nat.mod_add_div t (10^p)]
  have hrem := rem5 he
  rw [Nat.mod_mod_of_dvd t (by decide : 10^5 ∣ 10^12)] at hrem
  have hmod : Nat.ModEq (10^5) t 33333 := by rw [← hrem]; exact (Nat.mod_modEq _ _).symm
  obtain ⟨z,hz,i,hit⟩ := terminal_cases v hv h
  have dv : 10^i.val*10 ∣ 10^5 := by rw [← pow_succ]; exact pow_dvd_pow 10 i.isLt
  obtain ⟨hc,hb⟩ := pair_bounds z hz
  have fw := floor24 qp eq hc hb
  apply (hs z hz i.val (lt_of_lt_of_le i.isLt ((by decide : 5 ≤ 12).trans hp))).2
  rw [fw,digit_eq ((((hmod.pow 2).mul_left z.2).add_right _).of_dvd dv)]
  exact hit

/-- A shift above u/800 has a small positive error. -/
private theorem smallShift {q a u b : ℕ} (_hq : 0 < q) (hb : b < q) (he : 800*a = b + u*q) :
    a/q = u/800 := by
  have lo := Nat.mul_le_mul_right q (Nat.div_mul_le_self u 800)
  have hi : u+1 ≤ (u/800+1)*800 := by omega
  have hi' := Nat.mul_le_mul_right q hi
  apply Nat.div_eq_of_lt_le
  · nlinarith only [he,lo,Nat.zero_le b]
  · nlinarith only [he,hi',hb]

private theorem shifts {q a u : ℕ} (hq : 10^12 ≤ q) (e : 800*a = 10400 + u*q)
    (c : ℕ) (hc : c ≤ 114688) : c*a/q = c*u/800 := by
  apply smallShift (b:=10400*c) (by omega) (by omega)
  rw [mul_left_comm, e]; ring

private theorem shiftSquare {q a u : ℕ} (hq : 10^12 ≤ q) (hd : 6400000 ∣ q)
    (e : 800*a = 10400 + u*q) {c w : ℕ} (hc : c ≤ 372736) (hw : w < 2293761) :
    (c*a^2+w)/q % 10 = 26*c*u/800 % 10 := by
  obtain ⟨b,hb⟩ := hd
  let y := c*u^2*b
  have ident : 800*(c*a^2+w) =
      800*(c*169+w) + (26*c*u + 800*(10*y))*q := by
    have ea : a = 13+8000*u*b := by
      rw [hb] at e
      rw [show u*(6400000*b) = 6400000*(u*b) by ring] at e
      rw [mul_assoc 8000]; omega
    rw [ea,hb];unfold y;ring
  rw [smallShift (by omega) (by omega) ident, Nat.add_mul_div_left _ _ (by decide)]
  simp

set_option maxHeartbeats 3000000 in
private theorem next13 : ∀ u ∈ numerators, ∀ d : Fin 10, let v := u+800*d.val
    (∃ a ∈ numerators, v = 10*a) ∨ ∃ z ∈ pairs,
       z.1*v/800%10 = 7 ∨ 26*z.2*v/800%10 = 7 := by decide +kernel

private theorem grow13 {p t j : ℕ} (hs : Safe p t) (ht : t < 20*10^p)
    (hj : 12 ≤ j) (hlt : j < p)
    (e : ∃ u ∈ numerators, 800*(t%10^j) = 10400+u*10^j) :
    ∃ u ∈ numerators, 800*(t%10^(j+1)) = 10400+u*10^(j+1) := by
  obtain ⟨u,hu,e⟩ := e
  let q := (10:ℕ)^j
  let d : Fin 10 := ⟨t/q%10, Nat.mod_lt _ (by decide)⟩
  let v := u+800*d.val
  let a := t % 10^(j+1)
  have hq : 10^12 ≤ q := Nat.pow_le_pow_right (by decide) hj
  have eq : 800*a = 10400+v*q := by
    change 800*(t%q) = 10400+u*q at e
    have ea : a = t%q + q*d.val := by
      unfold a; rw [pow_succ]; exact Nat.mod_mul
    rw [ea]; unfold v; nlinarith only [e]
  have eqm : Nat.ModEq (q*10) a t := by
    unfold a; rw [pow_succ]; exact Nat.mod_modEq _ _
  rcases next13 u hu d with ok | ⟨z,hz,hit⟩
  · obtain ⟨w,hw,hw'⟩ := ok
    refine ⟨w,hw,?_⟩
    change 800*a = 10400+w*10^(j+1)
    change v=10*w at hw'
    rw [eq,hw',pow_succ]; unfold q;ring
  · have bds : ∀ z ∈ pairs, z.1 ≤ 114688 ∧ z.2 ≤ 372736 := by decide +kernel
    obtain ⟨hc,hb⟩ := bds z hz
    obtain ⟨L,Q⟩ := hs z hz j hlt
    rcases hit with lin | quad
    · exfalso
      apply L
      rw [← digit_eq (eqm.mul_left z.1), shifts hq eq _ hc]
      exact lin
    · have hd : 6400000 ∣ q := dvd_trans (by decide : 6400000 ∣ 10^12) (pow_dvd_pow 10 hj)
      have hw : z.1*t/10^p < 2293761 := by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        have ha := Nat.mul_le_mul_right t hc
        omega
      exfalso
      apply Q
      rw [← digit_eq (((eqm.pow 2).mul_left z.2).add_right (z.1*t/10^p)),
        shiftSquare hq hd eq hb hw]
      exact quad

set_option maxHeartbeats 2000000 in
private theorem at19 : ∀ u ∈ numerators, u = 661 ∨ ∃ z ∈ pairs, ∃ i : Fin 6,
    (z.2*13^2 + z.1*(u+800*19)/800) / 10^i.val % 10 = 7 := by
  decide +kernel

private theorem rem13 {a : ℕ} (he : ∃ u ∈ numerators, 800*a = 10400+u*10^12) :
    a % 10^7 = 13 := by
  obtain ⟨u,_,e⟩ := he
  have eq : a = 13+10^7*(125*u) := by omega
  rw [eq, Nat.add_mul_mod_self_left]; decide

private theorem rigidity {p t : ℕ} (hp : 12 ≤ p) (hs : Safe p t)
    (ht : t < 20*10^p) (hn : ¬ 10 ∣ t) : 800*t=15861*10^p + 10400 := by
  rcases low12 hp hn hs ht with he | per
  · have hr := rem13 he
    rw [Nat.mod_mod_of_dvd t (by decide : 10^7 ∣ 10^12)] at hr
    have allj : ∀ j : ℕ, 12 ≤ j → j ≤ p →
        ∃ u ∈ numerators, 800*(t%10^j) = 10400+u*10^j := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base => exact fun _ => he
      | succ j hj ih =>
        intro hh
        exact grow13 hs ht hj hh (ih (Nat.le_of_succ_le hh))
    obtain ⟨u,hu,e⟩ := allj p hp le_rfl
    by_cases lt : t < 19*10^p
    · exact (hit13 hp hs lt hr).elim
    have qp : 10^12 ≤ 10^p := Nat.pow_le_pow_right (by decide) hp
    have hd : t/10^p = 19 := Nat.div_eq_of_lt_le (by omega) ht
    have dec := Nat.mod_add_div t (10^p)
    rw [hd] at dec
    have eq : 800*t = 10400+(u+800*19)*10^p := by nlinarith only [e,dec]
    rcases at19 u hu with h | ⟨z,hz,i,hit⟩
    · rw [h] at eq
      omega
    · have dv : 10^i.val*10 ∣ 10^7 := by
        rw [← pow_succ]
        exact pow_dvd_pow 10 (le_trans i.isLt (by decide : 6 ≤ 7))
      have fw := shifts qp eq z.1 (pair_bounds z hz).2
      have hmod : Nat.ModEq (10^7) t 13 := by rw [← hr]; exact (Nat.mod_modEq _ _).symm
      exfalso
      apply (hs z hz i.val (lt_of_lt_of_le i.isLt ((by decide : 6 ≤ 12).trans hp))).2
      rw [fw,digit_eq ((((hmod.pow 2).mul_left z.2).add_right _).of_dvd dv)]
      exact hit
  · exact (terminal hp hs ht per).elim

private theorem fourth {p t : ℕ} (hp : 12 ≤ p) (he : 800*t = 15861*10^p + 10400) :
    (2+10^p*t)^4 / 10^(3*p) % 10 = 7 := by
  let q := (10:ℕ)^p
  have hq : 10^12 ≤ q := Nat.pow_le_pow_right (by decide) hp
  have hd : 6400000 ∣ q := dvd_trans (by decide : 6400000 ∣ 10^12) (pow_dvd_pow 10 hp)
  obtain ⟨b,hb⟩ := hd
  let z := 75782524504*b + 1215996329932800000*b^2 + 12082997113561497600000000*b^3 +
    67989989478829916160000000000000*b^4 + 165906034326726353879040000000000000000*b^5
  have et : t = 13+126888000*b := by change 800*t=15861*q+10400 at he; omega
  have e : 50*(2+q*t)^4 =
      (50*(29947+10*z)+29)*q^3 + 234522*q^2 + 20800*q + 800 := by
    rw [et,hb]
    unfold z
    ring
  have q1 : q ≤ q^2 := by nlinarith only [hq]
  have q2 : 10^12*q^2 ≤ q^3 := by
    rw [pow_succ q 2,mul_comm (q^2)];exact Nat.mul_le_mul_right _ hq
  have h : (2+q*t)^4/q^3 = 29947+10*z := by
    apply Nat.div_eq_of_lt_le
    · nlinarith only [e,hq]
    · nlinarith only [e,hq,q1,q2]
  rw [Nat.mul_comm 3 p,pow_mul]
  change (2+q*t)^4 / q^3 % 10 = 7
  rw [h]; omega

private theorem long20 {p t : ℕ} (hp : 12 ≤ p) (hn : ¬ 10 ∣ t) (ht : t < 20*10^p) :
    Hit p t (3*p+1) := by
  by_cases early : Hit p t (3*p)
  · obtain ⟨k,hk,hb,i,hi,e⟩ := early
    exact ⟨k,hk,hb,i,by omega,e⟩
  have h := rigidity hp (safe_of_miss (by omega) early) ht hn
  exact ⟨4,by decide,by decide,3*p,by omega,fourth hp h⟩

private def Clean (a : ℕ) := ∀ i : ℕ, a / 10^i % 10 ≠ 7
private def smallClean (a : ℕ) := a < 10^8 ∧ ∀ i : Fin 8, a / 10^i.val % 10 ≠ 7

private theorem clean_of_small {a : ℕ} (h : smallClean a) : Clean a := by
  intro i
  by_cases hi : i < 8
  · exact h.2 ⟨i,hi⟩
  · have ha := lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide : (0:ℕ)<10) (le_of_not_gt hi))
    rw [Nat.div_eq_of_lt ha]; decide

private theorem join {r a b : ℕ} (ha : a < 10^r) (ca : Clean a) (cb : Clean b) :
    Clean (a+10^r*b) := by
  intro j
  by_cases h : j<r
  · rw [drop_high _ _ _ _ h]; exact ca j
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt ha,zero_add]
    exact cb i

/-- Splitting the contribution with denominator d leaves a top string
of digits independent of the gap. -/
private theorem split_digit {x q d h b a v : ℕ} (hd : 0 < d)
    (hq : q = d*b*10^h) (hx : d*x = d*a + v*q) :
    x = (a+10^h*(b*(v%d))) + q*(v/d) := by
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [hx,hq]
  have hv := congrArg (fun j : ℕ => j*(d*b*10^h)) (Nat.mod_add_div v d)
  nlinarith only [hv]

set_option maxHeartbeats 2000000 in
private theorem small_pieces : ∀ k : Fin 15, let c := (coeff k.val).1; let d := (coeff k.val).2
    smallClean (2^k.val) ∧ c ≤ 114688 ∧
    13*c < 10^7 ∧ smallClean (13*c) ∧ smallClean (125*(c*15861 % 800)) ∧
    smallClean (d*169+c*15861/800) ∧ smallClean (25*(13*d*15861%400)) := by
  unfold smallClean
  decide +kernel

private theorem highid {q t : ℕ} (he : 800*t=15861*q+10400) (hd : 6400000 ∣ q)
    (d w : ℕ) : ∃ z : ℕ, 400*(d*t^2+w)=400*(d*169+w)+(13*d*15861+400*z)*q := by
  obtain ⟨b,rfl⟩ := hd
  have et : t=13+126888000*b := by omega
  refine ⟨10*d*15861^2*b,?_⟩
  rw [et]; ring

private theorem cleanPrefix{p t : ℕ} (hp : 12 ≤ p) (he : 800*t=15861*10^p+10400)
    (k : Fin 15) (i : ℕ) (hi : i < 3*p) :
    (2+10^p*t)^k.val / 10^i % 10 ≠ 7 := by
  let c := (coeff k.val).1
  let d := (coeff k.val).2
  have hq : 10^12 ≤ 10^p := Nat.pow_le_pow_right (by decide) hp
  have h0 : 0 < (10:ℕ)^p := by positivity
  have hd : 6400000 ∣ 10^p := dvd_trans (by decide : 6400000 ∣ 10^12) (pow_dvd_pow 10 hp)
  have qa : 10^p = 800*125*10^(p-5) := by
    calc 10^p = 10^(5+(p-5)) := by rw [show 5+(p-5)=p by omega]
         _ = _ := by rw [pow_add]; rfl
  have qb : 10^p = 400*25*10^(p-4) := by
    calc 10^p = 10^(4+(p-4)) := by rw [show 4+(p-4)=p by omega]
         _ = _ := by rw [pow_add]; rfl
  obtain ⟨ca,hc,cl,cb,cc,cd,ce⟩ := small_pieces k
  have ct : 2^k.val < 10^p := lt_of_lt_of_le ca.1 (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨z,hz⟩ := expand (10^p) t k.val
  change (2+10^p*t)^k.val = 2^k.val+10^p*(c*t+10^p*(d*t^2+10^p*z)) at hz
  rw [hz]
  by_cases hi0 : i < p
  · rw [drop_high _ _ _ _ hi0]
    exact clean_of_small ca i
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi0)
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ h0,Nat.div_eq_of_lt ct,zero_add]
  by_cases hi1 : l < p
  · have e1 : 800*(c*t)=800*(13*c)+(c*15861)*10^p := by
      rw [mul_left_comm,he];ring
    rw [drop_high _ _ _ _ hi1,split_digit (by decide) qa e1,drop_high _ _ _ _ hi1]
    have hlt := lt_of_lt_of_le cl (Nat.pow_le_pow_right (by decide) (by omega : 7 ≤ p-5))
    exact join hlt (clean_of_small cb) (clean_of_small cc) l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi1)
  have hj : j < p := by omega
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ h0,
    ← add_assoc,add_comm (c*t/10^p),drop_high _ _ _ _ hj]
  have e0 : 800*t=10400+15861*10^p := he.trans (add_comm _ _)
  rw [shifts hq e0 c hc]
  obtain ⟨y,ey⟩ := highid he hd d (c*15861/800)
  rw [split_digit (by decide) qb ey,drop_high _ _ _ _ hj,Nat.add_mul_mod_self_left]
  have e2 := lt_of_lt_of_le cd.1 (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ p-4))
  exact join e2 (clean_of_small cd) (clean_of_small ce) j

private theorem sharp {p t : ℕ} (hp : 12 ≤ p) (he : 800*t=15861*10^p+10400) :
    ¬ Hit p t (3*p) := by
  rintro ⟨k,_,hk,i,hi,e⟩
  exact cleanPrefix hp he ⟨k,by omega⟩ i hi e

private def third : ℕ → ℕ
  | 0 => 0
  | k+1 => (coeff k).2 + 2*third k

private theorem expansion3 (q t k : ℕ) : ∃ y : ℕ,
    (2+q*t)^k = 2^k + q*((coeff k).1*t +
      q*((coeff k).2*t^2 + q*(third k*t^3 + q*y))) := by
  induction k with
  | zero => exact ⟨0,by simp [coeff,third]⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨2*z + third k*t^4 + q*t*z,?_⟩
    rw [pow_succ,hz,coeff,third,pow_succ]
    dsimp only
    ring

private def cubicDigit (k z : ℕ) :=
  third k * 13^3 + 26*(coeff k).2*15861/800 + (coeff k).1*z

private theorem fcarries {q t r z c d : ℕ} (hq : 10^12 ≤ q) (hd : 64000000 ∣ q)
    (e : 800*r = 15861*q+10400) (et : t=r+q^2*z)
    (hc : c ≤ 114688) (hb : d ≤ 372736) :
    Nat.ModEq 100 ((d*t^2+c*t/q)/q) (26*d*15861/800+c*z) := by
  have qp : 0 < q := by omega
  have cr := shifts hq (e.trans (add_comm _ _)) c hc
  have ct : c*t/q = c*15861/800+q*(c*z) := by
    rw [et,show c*(r+q^2*z)=c*r+q*(q*(c*z)) by ring,Nat.add_mul_div_left _ _ qp,cr]
  obtain ⟨b,hq'⟩ := hd
  let y := d*(15861^2*b + (2*r*z + q^2*z^2)*(640000*b))
  let w := c*15861/800
  have eq : 800*(d*t^2+c*t/q) = 800*(169*d+w) +
      (26*d*15861+800*(c*z+100*y))*q := by
    have er : r=13+1268880000*b := by omega
    rw [ct,et]
    unfold y w
    rw [hq',er]
    ring
  have hs : 800*(169*d+w)<q := by unfold w;omega
  rw [smallShift qp hs eq,Nat.add_mul_div_left _ _ (by decide),← add_assoc]
  show _ % 100 = _ % 100
  rw [Nat.add_mul_mod_self_left]

private theorem cubic_eq {p t r z : ℕ} (hp : 12 ≤ p) (e : 800*r=15861*10^p+10400)
    (et : t=r+(10^p)^2*z) (k : Fin 15) :
    (2+10^p*t)^k.val / 10^(3*p) % 100 = cubicDigit k.val z % 100 := by
  have hq := Nat.pow_le_pow_right (by decide : 0<(10:ℕ)) hp
  have hd : 64000000 ∣ 10^p := dvd_trans (by decide : 64000000 ∣ 10^12) (pow_dvd_pow 10 hp)
  have qp : 0 < (10:ℕ)^p := by positivity
  have dvd : 100 ∣ 10^p := dvd_trans (by decide : 100 ∣ 64000000) hd
  have modt : Nat.ModEq 100 t 13 := by
    obtain ⟨b,hb⟩ := hd
    have er : r = 13 + 1268880000*b := by omega
    have ht : t=13+100*(12688800*b+640000*b*(64000000*b)*z) := by
      rw [et,er,hb];ring
    show t%100=13%100
    rw [ht,Nat.add_mul_mod_self_left]
  have bounds : ∀ j : Fin 15, 2^j.val < 10^12 ∧
      (coeff j.val).1 ≤ 114688 ∧ (coeff j.val).2 ≤ 372736 := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := bounds k
  have s := fcarries hq hd e et h2 h3
  obtain ⟨y,hy⟩ := expansion3 (10^p) t k.val
  rw [hy,show 3*p=p+p+p by omega,pow_add,← Nat.div_div_eq_div_mul,
    pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ qp,Nat.div_eq_of_lt (h1.trans_le hq),
    zero_add,Nat.add_mul_div_left _ _ qp,← add_assoc,add_comm ((coeff k.val).1*t/10^p),
    Nat.add_mul_div_left _ _ qp,← add_assoc,add_comm ((_+_)/10^p)]
  have z0 : Nat.ModEq 100 (10^p*y) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd y)
  unfold cubicDigit
  rw [add_assoc (third k.val * 13^3)]
  simpa only [Nat.ModEq,add_zero] using ((((modt.pow 3).mul_left (third k.val)).add s).add z0)

private theorem residue_ok {p t : ℕ} (hp : 1 ≤ p) (hn : ¬ 10 ∣ t) : ¬ 10 ∣ t%10^p :=
  fun e => hn ((Nat.dvd_mod_iff (show 10 ∣ 10^p from dvd_pow_self 10 (by omega))).mp e)

private theorem samePrefix (p t : ℕ) :
    Hit p (t%10^(2*p)) (3*p) ↔ Hit p t (3*p) := by
  constructor
  · exact transfer (by omega)
  · rintro ⟨k,hk,b,i,hi,e⟩
    have eq : Nat.ModEq (10^(p+2*p)) (2+10^p*(t%10^(2*p))) (2+10^p*t) := by
      rw [pow_add]; exact ((Nat.mod_modEq t _).mul_left' _).add_left _
    have dv : 10^i * 10 ∣ 10^(p+2*p) := by rw [← pow_succ]; exact pow_dvd_pow 10 (by omega)
    exact ⟨k,hk,b,i,hi,(digit_eq ((eq.pow k).of_dvd dv)).trans e⟩

/-- Classification of every exception in the first three blocks. -/
private theorem firstThree {p t : ℕ} (hp : 12 ≤ p) (hn : ¬ 10 ∣ t)
    (ht : t%10^(2*p) < 20*10^p) :
    ¬ Hit p t (3*p) ↔ 800*(t%10^(2*p)) = 15861*10^p+10400 := by
  rw [← samePrefix]
  constructor
  · intro h
    exact rigidity hp (safe_of_miss (by omega) h) ht (residue_ok (by omega) hn)
  · exact sharp hp

private theorem firstDigit {p t : ℕ} (hp : 12 ≤ p)
    (he : 800*(t%10^(2*p))=15861*10^p+10400) (k : Fin 15) :
    (2+10^p*t)^k.val / 10^(3*p) % 10 = cubicDigit k.val (t/10^(2*p)%10) % 10 := by
  have de : t=t%10^(2*p)+(10^p)^2*(t/10^(2*p)) := by
    rw [← pow_mul, Nat.mul_comm p 2,Nat.mod_add_div]
  have m := cubic_eq hp he de k
  have md := congrArg (· % 10) m
  rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100),Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)] at md
  rw [md]
  exact (((Nat.mod_modEq _ 10).mul_left (coeff k.val).1).add_left _).symm

private theorem firstCheck : ∀ a : Fin 10, a.val ≠ 2 →
    ∃ k : Fin 15, 1 ≤ k.val ∧ cubicDigit k.val a.val % 10 = 7 := by decide +kernel

private theorem onlyTwo : ∀ k : Fin 15, cubicDigit k.val 2 % 10 ≠ 7 := by decide +kernel

/-- One more position detects precisely the other nine possible next digits. -/
private theorem nextPosition {p t : ℕ} (hp : 12 ≤ p) (hn : ¬ 10 ∣ t)
    (ht : t%10^(2*p)<20*10^p) :
    ¬ Hit p t (3*p+1) ↔
      800*(t%10^(2*p))=15861*10^p+10400 ∧ t/10^(2*p)%10=2 := by
  constructor
  · intro miss
    have no : ¬ Hit p t (3*p) := by
      rintro ⟨k,hk,b,i,hi,e⟩
      exact miss ⟨k,hk,b,i,by omega,e⟩
    have he := (firstThree hp hn ht).mp no
    refine ⟨he,?_⟩
    by_contra h
    obtain ⟨k,hk,hit⟩ := firstCheck ⟨_,Nat.mod_lt _ (by decide)⟩ h
    exact miss ⟨k.val,hk,by omega,3*p,by omega,(firstDigit hp he k).trans hit⟩
  · rintro ⟨he,h⟩ ⟨k,hk,hb,i,hi,e⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact (firstThree hp hn ht).mpr he ⟨k,hk,hb,i,lt,e⟩
    · have a := firstDigit hp he ⟨k,by omega⟩
      rw [h] at a
      exact onlyTwo ⟨k,by omega⟩ (a.symm.trans e)

/-- The fifth power resolves the last possible carry. -/
private theorem lastDigit {p t : ℕ} (hp : 12 ≤ p)
    (he : 800*(t%10^(2*p))=15861*10^p+10400)
    (h : t/10^(2*p)%10 = 2) :
    (2+10^p*t)^5 / 10^(3*p+1) % 10 = 7 := by
  have de : t=t%10^(2*p)+(10^p)^2*(t/10^(2*p)) := by
    rw [← pow_mul,Nat.mul_comm p 2,Nat.mod_add_div]
  have m := cubic_eq hp he de (5 : Fin 15)
  have mm : Nat.ModEq (10*10) ((2+10^p*t)^5 / 10^(3*p)) (cubicDigit 5 (t/10^(2*p))) := m
  rw [pow_succ (10:ℕ) (3*p), ← Nat.div_div_eq_div_mul,digit_eq mm]
  have c5 : ∀ x : ℕ, cubicDigit 5 x = 129118 + 80*x := by
    intro x; norm_num [cubicDigit,coeff,third]
  rw [c5]
  omega

/-- There is no restriction on digits above the specified residue. -/
private theorem longWindow {p t : ℕ} (hp : 12 ≤ p) (hn : ¬ 10 ∣ t)
    (ht : t%10^(2*p)<20*10^p) : Hit p t (3*p+2) := by
  by_cases early : Hit p t (3*p+1)
  · obtain ⟨k,hk,hb,i,hi,e⟩ := early
    exact ⟨k,hk,hb,i,by omega,e⟩
  obtain ⟨he,h⟩ := (nextPosition hp hn ht).mp early
  exact ⟨5,by decide,by decide,3*p+1,by omega,lastDigit hp he h⟩

private theorem exampleFamily (p : ℕ) (hp : 12 ≤ p) :
    ∃ t : ℕ, ¬10 ∣ t ∧ t%10^(2*p)<20*10^p ∧
      ¬ Hit p t (3*p+1) ∧ Hit p t (3*p+2) := by
  let q := (10:ℕ)^p
  have hq : 10^12 ≤ q := Nat.pow_le_pow_right (by decide) hp
  have hd : 64000000 ∣ q := dvd_trans (by decide : 64000000 ∣ 10^12) (pow_dvd_pow 10 hp)
  obtain ⟨b,hb⟩ := hd
  let r := 13+1268880000*b
  let t := r+q^2*2
  have e : 800*r=15861*q+10400 := by unfold r;omega
  have hq2 : 20*q ≤ q^2 := by nlinarith only [hq]
  have hl : r < 20*q := by omega
  have hr : r < q^2 := hl.trans_le hq2
  have hn : ¬10 ∣ t := by
    have hdq : 10 ∣ q := by rw [hb]; exact dvd_mul_of_dvd_left (by decide : 10 ∣ 64000000) _
    have hd' : 10 ∣ q^2*2 :=
      dvd_mul_of_dvd_left (dvd_trans hdq (dvd_pow_self _ (by decide))) _
    unfold t r;omega
  have hm : t%10^(2*p)=r := by
    rw [Nat.mul_comm 2 p,pow_mul]
    exact (Nat.add_mul_mod_self_left r (q^2) 2).trans (Nat.mod_eq_of_lt hr)
  have hz : t/10^(2*p)=2 := by
    rw [Nat.mul_comm 2 p,pow_mul]
    change (r+q^2*2)/q^2=2
    rw [Nat.add_mul_div_left _ _ (by omega : 0<q^2),Nat.div_eq_of_lt hr,zero_add]
  have ht : t%10^(2*p)<20*10^p := by rw [hm];exact hl
  refine ⟨t,hn,ht,(nextPosition hp hn ht).mpr ⟨?_,?_⟩,longWindow hp hn ht⟩
  · rw [hm];exact e
  · rw [hz]

/-- Finite small-gap certificate. Only the low 3*p+3 digits are needed. -/
def H1 : Prop := ∀ p t : ℕ, 6 ≤ p → p < 12 → ¬ 10 ∣ t →
  t < 20*10^p → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ ∃ i : ℕ,
    i < 3*p+3 ∧ (2+10^p*t)^k / 10^i % 10 = 7

/-- Only residues outside the two carry windows remain. -/
def H2 : Prop := ∀ p t : ℕ, 6 ≤ p → ¬ 10 ∣ t →
  (p < 12 → 20*10^p ≤ t % 10^(2*p+3)) →
  (12 ≤ p → 20*10^p ≤ t % 10^(2*p)) →
  (∀ k : ℕ, k ≤ 14 → ∀ i : ℕ, i < p → k*2^(k-1)*t / 10^i % 10 ≠ 7) →
  ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^p*t)^k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H2_R1.H2 := by
  intro small outside p t hp hn _ lin
  have useHit {n : ℕ} (h : Hit p t n) :
      ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^p*t)^k) := by
    obtain ⟨k,_,hk,i,_,e⟩ := h
    exact ⟨k,hk,OMA.R_oeis_a391205_R1.mem7 i _ e⟩
  by_cases lt : p < 12
  · by_cases w : t%10^(2*p+3) < 20*10^p
    · exact useHit (transfer (t:=t) (by omega : 3*p+3 ≤ p+(2*p+3))
        (small p _ hp lt (residue_ok (by omega) hn) w))
    · exact outside p t hp hn (fun _ => le_of_not_gt w) (by omega) lin
  · by_cases w : t%10^(2*p) < 20*10^p
    · exact useHit (longWindow (by omega) hn w)
    · exact outside p t hp hn (by omega) (fun _ => le_of_not_gt w) lin

end OMA.R_oeis_a391205_R1_H2_R1_H2_R1
