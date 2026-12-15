import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-!
# A degree-ten factor with a fractional coefficient of degree one

All product coefficients are zero or one. The term of degree ten from
P alone exhausts that coefficient of the product, so every other
complementary pair vanishes. We use low convolution coefficients to
rule out the prescribed support of P.
-/

open Polynomial
open OMA.R_Mathoverflow339137_mathoverflow_339137_R1
open OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1
open OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1

open Finset in
private theorem orthogonal {P Q : ℝ[X]} (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hp10 : P.coeff 10 = 1) (hq0 : Q.coeff 0 = 1)
    (h : (P * Q).coeff 10 ≤ 1) (i j : ℕ) (hij : i+j=10) (hj : 0 < j) :
    P.coeff i * Q.coeff j = 0 := by
  have mem : (10,0) ∈ antidiagonal (10:ℕ) := mem_antidiagonal.mpr rfl
  have rem : (i,j) ∈ (antidiagonal (10:ℕ)).erase (10,0) :=
    Finset.mem_erase.mpr ⟨by simp [hj.ne'], mem_antidiagonal.mpr hij⟩
  have le : P.coeff i * Q.coeff j ≤
      ∑ z ∈ (antidiagonal (10:ℕ)).erase (10,0), P.coeff z.1 * Q.coeff z.2 :=
    Finset.single_le_sum (f := fun z : ℕ × ℕ => P.coeff z.1 * Q.coeff z.2)
      (fun z _ => mul_nonneg (hp _) (hq _)) rem
  rw [coeff_mul, ← Finset.add_sum_erase _ _ mem] at h
  simp only [hp10, hq0, one_mul] at h
  exact le_antisymm (by linarith only [le, h]) (mul_nonneg (hp _) (hq _))

private theorem atMost {a : ℝ} (h : a = 0 ∨ a = 1) : a ≤ 1 :=
  by rcases h with rfl | rfl <;> norm_num

private lemma coeffTwelve (P Q : ℝ[X]) :
    (P*Q).coeff 12 =
      P.coeff 0 * Q.coeff 12 + P.coeff 1 * Q.coeff 11 + P.coeff 2 * Q.coeff 10 +
      P.coeff 3 * Q.coeff 9 + P.coeff 4 * Q.coeff 8 + P.coeff 5 * Q.coeff 7 +
      P.coeff 6 * Q.coeff 6 + P.coeff 7 * Q.coeff 5 + P.coeff 8 * Q.coeff 4 +
      P.coeff 9 * Q.coeff 3 + P.coeff 10 * Q.coeff 2 + P.coeff 11 * Q.coeff 1 +
      P.coeff 12 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private lemma coeff13 (P Q : ℝ[X]) :
    (P*Q).coeff 13 =
      P.coeff 0 * Q.coeff 13 + P.coeff 1 * Q.coeff 12 + P.coeff 2 * Q.coeff 11 +
      P.coeff 3 * Q.coeff 10 + P.coeff 4 * Q.coeff 9 + P.coeff 5 * Q.coeff 8 +
      P.coeff 6 * Q.coeff 7 + P.coeff 7 * Q.coeff 6 + P.coeff 8 * Q.coeff 5 +
      P.coeff 9 * Q.coeff 4 + P.coeff 10 * Q.coeff 3 + P.coeff 11 * Q.coeff 2 +
      P.coeff 12 * Q.coeff 1 + P.coeff 13 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private lemma coeff14 (P Q : ℝ[X]) :
    (P*Q).coeff 14 =
      P.coeff 0 * Q.coeff 14 + P.coeff 1 * Q.coeff 13 + P.coeff 2 * Q.coeff 12 +
      P.coeff 3 * Q.coeff 11 + P.coeff 4 * Q.coeff 10 + P.coeff 5 * Q.coeff 9 +
      P.coeff 6 * Q.coeff 8 + P.coeff 7 * Q.coeff 7 + P.coeff 8 * Q.coeff 6 +
      P.coeff 9 * Q.coeff 5 + P.coeff 10 * Q.coeff 4 + P.coeff 11 * Q.coeff 3 +
      P.coeff 12 * Q.coeff 2 + P.coeff 13 * Q.coeff 1 + P.coeff 14 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private lemma coeff15 (P Q : ℝ[X]) :
    (P*Q).coeff 15 =
      P.coeff 0 * Q.coeff 15 + P.coeff 1 * Q.coeff 14 + P.coeff 2 * Q.coeff 13 +
      P.coeff 3 * Q.coeff 12 + P.coeff 4 * Q.coeff 11 + P.coeff 5 * Q.coeff 10 +
      P.coeff 6 * Q.coeff 9 + P.coeff 7 * Q.coeff 8 + P.coeff 8 * Q.coeff 7 +
      P.coeff 9 * Q.coeff 6 + P.coeff 10 * Q.coeff 5 + P.coeff 11 * Q.coeff 4 +
      P.coeff 12 * Q.coeff 3 + P.coeff 13 * Q.coeff 2 + P.coeff 14 * Q.coeff 1 +
      P.coeff 15 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private lemma coeff16 (P Q : ℝ[X]) :
    (P*Q).coeff 16 =
      P.coeff 0 * Q.coeff 16 + P.coeff 1 * Q.coeff 15 + P.coeff 2 * Q.coeff 14 +
      P.coeff 3 * Q.coeff 13 + P.coeff 4 * Q.coeff 12 + P.coeff 5 * Q.coeff 11 +
      P.coeff 6 * Q.coeff 10 + P.coeff 7 * Q.coeff 9 + P.coeff 8 * Q.coeff 8 +
      P.coeff 9 * Q.coeff 7 + P.coeff 10 * Q.coeff 6 + P.coeff 11 * Q.coeff 5 +
      P.coeff 12 * Q.coeff 4 + P.coeff 13 * Q.coeff 3 + P.coeff 14 * Q.coeff 2 +
      P.coeff 15 * Q.coeff 1 + P.coeff 16 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

namespace InteriorPositive

private def bit (a : ℝ) := a = 0 ∨ a = 1

private lemma one_of_bit {x : ℝ} (h : bit x) (hx : 0 < x) : x = 1 :=
  Or.resolve_left h hx.ne'

private lemma small {x y : ℝ} (hx : x ≤ 1) (py : 0 < y) (hy : y < 1) : x*y < 1 :=
  (mul_le_mul_of_nonneg_right hx py.le).trans_lt (by simpa using hy)

private lemma impossible {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1)
    (r : bit (x*y)) : False :=
  (small hx' hy hy').ne (one_of_bit r (mul_pos hx hy))

/- After fixing the sums at slots 2 and 3, complete the square
   implicitly by using a²-b = u-t. The two orders of a and t give
   the same estimate with the two columns interchanged. -/
private lemma room {a t b u c v : ℝ} (ha : 0 < a) (pt : 0 < t) (pb : 0 ≤ b)
    (pu : 0 ≤ u) (pc : 0 ≤ c) (pv : 0 ≤ v)
    (ht : t = 1-a) (h2 : u + a*t + b = 1) (h3 : v + a*u + b*t + c = 1) :
    a*v + b*u + c*t < 1 := by
  have bu : b < 1 := by linarith only [h2, pu, mul_pos ha pt]
  have uu : u < 1 := by linarith only [h2, pb, mul_pos ha pt]
  have ev : v = 1-a*u-b*t-c := by linarith only [h3]
  rcases le_total t a with le | le
  · have e : 1-(a*v+b*u+c*t) =
        t*(1-u)+u^2+a*b*t+c*(a-t) := by
      have eb : b = 1-u-a*t := by linarith only [h2]
      rw [ev,eb,ht]
      ring
    have : 0 < 1-u := sub_pos.mpr uu
    have : 0 ≤ a-t := sub_nonneg.mpr le
    apply sub_pos.mp
    rw [e]
    positivity
  · have e : 1-(a*v+b*u+c*t) =
        a*(1-b)+b^2+a*u*t+v*(t-a) := by
      have eu : u = 1-b-a*t := by linarith only [h2]
      rw [ev,eu,ht]
      ring
    have : 0 < 1-b := sub_pos.mpr bu
    have : 0 ≤ t-a := sub_nonneg.mpr le
    apply sub_pos.mp
    rw [e]
    positivity

/- When both b and c are positive, j=x=0. A missing coefficient
   would leave a previous coefficient strictly below one. -/
set_option maxHeartbeats 2400000 in
private lemma filled
    {a t b u c v d w e z f y g i : ℝ}
    (ha : 0 < a) (pt : 0 < t) (tu : t < 1) (pb : 0 < b)
    (pu : 0 ≤ u) (pc : 0 < c) (pv : 0 ≤ v) (pd : 0 ≤ d) (pw : 0 ≤ w)
    (pe : 0 ≤ e) (pz : 0 ≤ z) (pf : 0 ≤ f) (py : 0 ≤ y) (pg : 0 ≤ g) (pi : 0 ≤ i)
    (fe : f ≤ 1) (ge : g ≤ 1) (uu : u < 1) (cu : c < 1)
    (vu : v < 1) (du : d < 1) (wu : w < 1) (eu : e < 1) (zu : z < 1)
    (ht : t = 1-a) (h2 : u + a*t + b = 1)
    (dw : 0 < w+d) (fw : f*w = 0) (gv : g*v = 0)
    (h5 : z + a*w + b*v + c*u + d*t + e = 1)
    (r6 : bit (y + a*z + b*w + c*v + d*u + e*t + f))
    (r7 : bit (a*y + b*z + c*w + d*v + e*u + f*t + g))
    (r8 : bit (b*y + c*z + d*w + e*v + f*u + g*t + i))
    (r9 : bit (c*y + d*z + e*w + f*v + g*u + i*t)) :
    y + a*z + b*w + c*v + d*u + e*t + f = 1 ∧
    a*y + b*z + c*w + d*v + e*u + f*t + g = 1 ∧
    b*y + c*z + d*w + e*v + f*u + g*t + i = 1 ∧
    c*y + d*z + e*w + f*v + g*u + i*t = 1 := by
  have h6 : y + a*z + b*w + c*v + d*u + e*t + f = 1 := by
    apply one_of_bit r6
    rcases pw.eq_or_lt with hw | hw
    · have dp : 0 < d := by linarith only [dw, hw]
      have h : 0 < z ∨ 0 < v ∨ 0 < u ∨ 0 < e := by
        by_contra! hn
        rw [← hw, le_antisymm hn.1 pz, le_antisymm hn.2.1 pv,
          le_antisymm hn.2.2.1 pu, le_antisymm hn.2.2.2 pe] at h5
        linarith only [h5,small du.le pt tu]
      rcases h with h|h|h|h <;> positivity
    · positivity
  have h7 : a*y + b*z + c*w + d*v + e*u + f*t + g = 1 := by
    apply one_of_bit r7
    rcases pw.eq_or_lt with hw | hw
    · have dp : 0 < d := by linarith only [dw, hw]
      have h : 0 < y ∨ 0 < z ∨ 0 < v ∨ 0 < f ∨ 0 < e*u := by
        by_contra! hn
        rw [le_antisymm hn.1 py,le_antisymm hn.2.1 pz,← hw,le_antisymm hn.2.2.1 pv,
          le_antisymm hn.2.2.2.1 pf] at h6
        rcases mul_eq_zero.mp (le_antisymm hn.2.2.2.2 (mul_nonneg pe pu)) with he|hu
        · rw [he] at h6
          linarith only [h6,mul_le_of_le_one_left pu du.le,uu]
        · rw [hu] at h6
          linarith only [h6,small eu.le pt tu]
      rcases h with h|h|h|h|h <;> positivity
    · positivity
  have h8 : b*y + c*z + d*w + e*v + f*u + g*t + i = 1 := by
    apply one_of_bit r8
    by_contra! hn
    have ⟨by',cz,dw',ev,fu,gt,ii⟩ :
        b*y = 0 ∧ c*z = 0 ∧ d*w = 0 ∧ e*v = 0 ∧ f*u = 0 ∧ g*t = 0 ∧ i = 0 := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hn,pi,mul_nonneg pb.le py,
        mul_nonneg pc.le pz,mul_nonneg pd pw,mul_nonneg pe pv,mul_nonneg pf pu,mul_nonneg pg pt.le]
    have yy := (mul_eq_zero.mp by').resolve_left pb.ne'
    have zz := (mul_eq_zero.mp cz).resolve_left pc.ne'
    have gg := (mul_eq_zero.mp gt).resolve_right pt.ne'
    rw [yy,zz,gg] at h7
    rw [yy,zz,gg,ii] at r9
    rcases pw.eq_or_lt with hw | hw
    · rw [← hw] at h7 r9
      rcases pv.eq_or_lt with hv | hv
      · rw [← hv] at h7
        rcases mul_eq_zero.mp fu with ff|uu'
        · rw [ff] at h7
          linarith only [h7,mul_le_of_le_one_left pu eu.le,uu]
        · rw [uu'] at h7
          linarith only [h7,small fe pt tu]
      · have ee := (mul_eq_zero.mp ev).resolve_right hv.ne'
        rcases pf.eq_or_lt with hf | hf
        · rw [ee,← hf] at h7
          linarith only [h7,small du.le hv vu]
        · apply impossible hf fe hv vu
          simpa only [zero_mul,mul_zero,zero_add,add_zero] using r9
    · have ff := (mul_eq_zero.mp fw).resolve_right hw.ne'
      have dd := (mul_eq_zero.mp dw').resolve_right hw.ne'
      rcases pe.eq_or_lt with he | he
      · rw [ff,dd,← he] at h7
        linarith only [h7,small cu.le hw wu]
      · apply impossible he eu.le hw wu
        simpa only [ff,zero_mul,mul_zero,zero_add,add_zero] using r9
  have h9 : c*y + d*z + e*w + f*v + g*u + i*t = 1 := by
    apply one_of_bit r9
    by_contra! hn
    have ⟨cy,dz,ew,fv,gu,it⟩ :
        c*y = 0 ∧ d*z = 0 ∧ e*w = 0 ∧ f*v = 0 ∧ g*u = 0 ∧ i*t = 0 := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hn,mul_nonneg pc.le py,mul_nonneg pd pz,
        mul_nonneg pe pw,mul_nonneg pf pv,mul_nonneg pg pu,mul_nonneg pi pt.le]
    have yy := (mul_eq_zero.mp cy).resolve_left pc.ne'
    have ii := (mul_eq_zero.mp it).resolve_right pt.ne'
    rw [yy,ii] at h8
    rcases pw.eq_or_lt with hw|hw
    · have dp : 0 < d := by linarith only [dw,hw]
      have zz := (mul_eq_zero.mp dz).resolve_left dp.ne'
      rw [← hw,zz] at h8
      rcases pg.eq_or_lt with hg|hg
      · rw [← hg] at h8
        rcases mul_eq_zero.mp fv with hf|hv
        · rw [hf] at h8
          linarith only [h8,mul_le_of_le_one_left pv eu.le,vu]
        · rw [hv] at h8
          linarith only [h8,mul_le_of_le_one_left pu fe,uu]
      · rw [(mul_eq_zero.mp gu).resolve_left hg.ne', (mul_eq_zero.mp gv).resolve_left hg.ne'] at h8
        linarith only [h8,small ge pt tu]
    · have ee := (mul_eq_zero.mp ew).resolve_right hw.ne'
      have ff := (mul_eq_zero.mp fw).resolve_right hw.ne'
      rw [ee,ff] at h8
      rcases pg.eq_or_lt with hg|hg
      · rw [← hg] at h8
        rcases mul_eq_zero.mp dz with hd|hz
        · rw [hd] at h8
          linarith only [h8,mul_le_of_le_one_left pz cu.le,zu]
        · rw [hz] at h8
          linarith only [h8,small du.le hw wu]
      · have u0 := (mul_eq_zero.mp gu).resolve_left hg.ne'
        have v0 := (mul_eq_zero.mp gv).resolve_left hg.ne'
        rw [ee,u0,v0] at h5
        rcases mul_eq_zero.mp dz with hd|hz
        · rw [hd] at h5
          have ez : z = 1-a*w := by linarith only [h5]
          have eb : b = 1-a*t := by linarith only [h2,u0]
          rw [yy,ff,ee,u0,v0,ez,eb] at h6
          have id : a*(1-a*w)+(1-a*t)*w = a+t*w := by rw [ht]; ring
          linarith only [h6, id, ht, mul_lt_mul_of_pos_left wu pt]
        · rw [hz] at h5
          linarith only [h5,ht,mul_lt_mul_of_pos_left wu ha,mul_lt_mul_of_pos_right du pt]
  exact ⟨h6,h7,h8,h9⟩

/- Letters in the names below give the coefficient at slots 2,3,4,5.
   P means the Q coefficient vanishes, Q the reverse, B both positive.
   Orthogonality fixes the opposite zeros at 8,7,6. Every displayed
   positive polynomial is an ordinary ring identity. -/
private lemma ratio {x y z : ℝ} (px : 0 < x) (py : 0 < y) (e : x+y=z) :
    ∃ U : ℝ, 0 < U ∧ 0 < 1-U ∧ x = U*z := by
  have pz : 0 < z := e ▸ add_pos px py
  refine ⟨x/z, div_pos px pz, sub_pos.mpr ((div_lt_one pz).mpr ?_), ?_⟩
  · linarith only [e,py]
  · exact (div_mul_cancel₀ x pz.ne').symm

set_option maxHeartbeats 6000000 in
private theorem excludeQQQP
    {a t u v w e y j x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pj : 0 ≤ j) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : v + a*u = 1) (h4 : w + a*v = 1) (h5 : a*w + e = 1) (h6 : y + e*t = 1)
    (h7 : j + a*y + e*u = 1) (h8 : x + a*j + e*v = 1) (h9 : a*x + e*w = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(a*u) := by linarith only [h3]
  have ew : w = 1-(a*v) := by linarith only [h4]
  have ee : e = 1-(a*w) := by linarith only [h5]
  have ey : y = 1-(e*t) := by linarith only [h6]
  have ej : j = 1-(a*y + e*u) := by linarith only [h7]
  have D7 : 0 ≤ 1-(a*y + e*u) := by linarith only [h7, pj]
  have ex : x = 1-(a*j + e*v) := by linarith only [h8]
  have D9 : 1-(a*x + e*w) = 0 := by linarith only [h9]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (1-(a*x+e*w))-2*a^2*(1-(a*y+e*u)) := by
    calc
      (0:ℝ) < 2*a*(1-a)^6 + 7*a^2*(1-a)^5 + 10*a^3*(1-a)^4 + 6*a^4*(1-a)^3 + 2*a^5*(1-a)^2 := by positivity
      _ = _ := by rw [ex, ej, ey, ee, ew, ev, eu, ht]; ring
  rw [D9] at pos
  linarith only [pos, mul_nonneg (show 0 ≤ 2*a^2 by positivity) D7]

set_option maxHeartbeats 6000000 in
private theorem excludeQQPQ
    {a t u v d z f j x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pf : 0 ≤ f) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : v + a*u = 1) (h4 : a*v + d = 1) (h5 : z + d*t = 1) (h6 : a*z + d*u + f = 1)
    (h7 : j + d*v + f*t = 1) (h8 : x + a*j + f*u = 1) (h9 : a*x + d*z + f*v = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(a*u) := by linarith only [h3]
  have ed : d = 1-(a*v) := by linarith only [h4]
  have ez : z = 1-(d*t) := by linarith only [h5]
  have ef : f = 1-(a*z + d*u) := by linarith only [h6]
  have D6 : 0 ≤ 1-(a*z + d*u) := by linarith only [h6, pf]
  have ej : j = 1-(d*v + f*t) := by linarith only [h7]
  have ex : x = 1-(a*j + f*u) := by linarith only [h8]
  have D9 : 1-(a*x + d*z + f*v) = 0 := by linarith only [h9]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (1-(a*x+d*z+f*v))-a^2*(1-(a*z+d*u)) := by
    calc
      (0:ℝ) < (1-a)^9 + 4*a*(1-a)^8 + 9*a^2*(1-a)^7 + 8*a^3*(1-a)^6 + 3*a^4*(1-a)^5 + 2*a^5*(1-a)^4 +
              11*a^6*(1-a)^3 + 7*a^7*(1-a)^2 + 3*a^8*(1-a) := by positivity
      _ = _ := by rw [ex, ej, ef, ez, ed, ev, eu, ht]; ring
  rw [D9] at pos
  linarith only [pos, mul_nonneg (sq_nonneg a) D6]

set_option maxHeartbeats 6000000 in
private theorem excludeQQPP
    {a t u v d e f j x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (ht : t = 1-a) (h2 : u + a*t = 1) (h3 : v + a*u = 1)
    (h4 : a*v + d = 1) (h5 : d*t + e = 1) (h6 : d*u + e*t + f = 1)
    (h7 : j + d*v + e*u + f*t = 1) (h8 : x + a*j + e*v + f*u = 1) (h9 : a*x + f*v = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(a*u) := by linarith only [h3]
  have ed : d = 1-(a*v) := by linarith only [h4]
  have ee : e = 1-(d*t) := by linarith only [h5]
  have ef : f = 1-(d*u + e*t) := by linarith only [h6]
  have ej : j = 1-(d*v + e*u + f*t) := by linarith only [h7]
  have ex : x = 1-(a*j + e*v + f*u) := by linarith only [h8]
  have D9 : 1-(a*x + f*v) = 0 := by linarith only [h9]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (1-(a*x+f*v)) := by
    calc
      (0:ℝ) < (1-a)^9 + 8*a*(1-a)^8 + 29*a^2*(1-a)^7 + 62*a^3*(1-a)^6 + 86*a^4*(1-a)^5 + 80*a^5*(1-a)^4 +
              50*a^6*(1-a)^3 + 20*a^7*(1-a)^2 + 5*a^8*(1-a) := by positivity
      _ = _ := by rw [ex, ej, ef, ee, ed, ev, eu, ht]; ring
  rw [D9] at pos
  linarith only [pos]

set_option maxHeartbeats 6000000 in
private theorem excludeQQBQ
    {a t u v d w z j x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pd : 0 < d) (pw : 0 < w) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : v + a*u = 1) (h4 : w + a*v + d = 1) (h5 : z + a*w + d*t = 1) (h7 : j + d*v = 1)
    (h8 : x + a*j + d*w = 1) (h9 : a*x + d*z = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(a*u) := by linarith only [h3]
  have ew : w = 1-(a*v + d) := by linarith only [h4]
  obtain ⟨U, pU, nU, ed⟩ := ratio pd pw (show d + w =
      1-(a*v) by linarith only [h4])
  have ez : z = 1-(a*w + d*t) := by linarith only [h5]
  have ej : j = 1-(d*v) := by linarith only [h7]
  have ex : x = 1-(a*j + d*w) := by linarith only [h8]
  have D9 : 1-(a*x + d*z) = 0 := by linarith only [h9]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (1-(a*x+d*z)) := by
    calc
      (0:ℝ) < ((1-a)^9 + 8*a*(1-a)^8 + 29*a^2*(1-a)^7 + 63*a^3*(1-a)^6 + 91*a^4*(1-a)^5 + 91*a^5*(1-a)^4 +
              63*a^6*(1-a)^3 + 29*a^7*(1-a)^2 + 8*a^8*(1-a) + a^9)*(1-U)^2 +
            ((1-a)^9 + 10*a*(1-a)^8 + 40*a^2*(1-a)^7 + 93*a^3*(1-a)^6 + 140*a^4*(1-a)^5 +
              145*a^5*(1-a)^4 + 104*a^6*(1-a)^3 + 52*a^7*(1-a)^2 + 15*a^8*(1-a) + 3*a^9)*U*(1-U) +
            ((1-a)^9 + 6*a*(1-a)^8 + 16*a^2*(1-a)^7 + 24*a^3*(1-a)^6 + 23*a^4*(1-a)^5 + 16*a^5*(1-a)^4 +
              9*a^6*(1-a)^3 + 3*a^7*(1-a)^2)*U^2 := by positivity
      _ = _ := by rw [ex, ej, ez, ew, ed, ev, eu, ht]; ring
  rw [D9] at pos
  linarith only [pos]

set_option maxHeartbeats 6000000 in
private theorem excludeQBQQ
    {a t u c v w z y x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pc : 0 < c) (pv : 0 < v) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : v + a*u + c = 1) (h4 : w + a*v + c*t = 1) (h5 : z + a*w + c*u = 1)
    (h6 : y + a*z + c*v = 1) (h7 : a*y + c*w = 1) (h8 : x + c*z = 1) (h9 : a*x + c*y = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(a*u + c) := by linarith only [h3]
  obtain ⟨U, pU, nU, ec⟩ := ratio pc pv (show c + v =
      1-(a*u) by linarith only [h3])
  have ew : w = 1-(a*v + c*t) := by linarith only [h4]
  have ez : z = 1-(a*w + c*u) := by linarith only [h5]
  have ey : y = 1-(a*z + c*v) := by linarith only [h6]
  have D7 : 1-(a*y + c*w) = 0 := by linarith only [h7]
  have ex : x = 1-(c*z) := by linarith only [h8]
  have D9 : 1-(a*x + c*y) = 0 := by linarith only [h9]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (3-2*a)*(1-(a*y+c*w))-2*(1-(a*x+c*y)) := by
    calc
      (0:ℝ) < ((1-a)^9 + 6*a*(1-a)^8 + 17*a^2*(1-a)^7 + 30*a^3*(1-a)^6 + 38*a^4*(1-a)^5 + 36*a^5*(1-a)^4 +
              26*a^6*(1-a)^3 + 12*a^7*(1-a)^2 + 2*a^8*(1-a))*(1-U)^3 +
            (2*(1-a)^9 + 14*a*(1-a)^8 + 41*a^2*(1-a)^7 + 76*a^3*(1-a)^6 + 96*a^4*(1-a)^5 +
              80*a^5*(1-a)^4 + 41*a^6*(1-a)^3 + 10*a^7*(1-a)^2 + 4*a^8*(1-a))*U*(1-U)^2 +
            (2*(1-a)^9 + 12*a*(1-a)^8 + 20*a^2*(1-a)^7 + 16*a^3*(1-a)^6 + 2*a^4*(1-a)^5 + 4*a^5*(1-a)^4 +
              8*a^6*(1-a)^3 + 8*a^7*(1-a)^2 + 2*a^8*(1-a))*U^2*(1-U) +
            (3*(1-a)^9 + 16*a*(1-a)^8 + 32*a^2*(1-a)^7 + 34*a^3*(1-a)^6 + 16*a^4*(1-a)^5 + 8*a^5*(1-a)^4 +
              9*a^6*(1-a)^3 + 10*a^7*(1-a)^2)*U^3 := by positivity
      _ = _ := by rw [ex, ey, ez, ew, ev, ec, eu, ht]; ring
  rw [D7, D9] at pos
  linarith only [pos]

set_option maxHeartbeats 6000000 in
private theorem excludePBPQ
    {a t b c v d z f i : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pc : 0 < c) (pv : 0 < v) (ht : t = 1-a) (h2 : a*t + b = 1)
    (h3 : v + b*t + c = 1) (h4 : a*v + c*t + d = 1) (h5 : z + b*v + d*t = 1)
    (h6 : a*z + c*v + f = 1) (h7 : b*z + d*v + f*t = 1) (h8 : c*z + i = 1)
    (h11 : f*z + i*v + t ≤ 1) : False := by
  have eb : b = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(b*t + c) := by linarith only [h3]
  obtain ⟨U, pU, nU, ec⟩ := ratio pc pv (show c + v =
      1-(b*t) by linarith only [h3])
  have ed : d = 1-(a*v + c*t) := by linarith only [h4]
  have ez : z = 1-(b*v + d*t) := by linarith only [h5]
  have ef : f = 1-(a*z + c*v) := by linarith only [h6]
  have D7 : 1-(b*z + d*v + f*t) = 0 := by linarith only [h7]
  have ei : i = 1-(c*z) := by linarith only [h8]
  have D11 : 0 ≤ 1-(f*z + i*v + t) := by linarith only [h11]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < a*(1-(b*z+d*v+f*t))+(a-1)*(1-(f*z+i*v+t)) := by
    calc
      (0:ℝ) < (4*a^2*(1-a)^10 + 21*a^3*(1-a)^9 + 62*a^4*(1-a)^8 + 102*a^5*(1-a)^7 + 118*a^6*(1-a)^6 +
              103*a^7*(1-a)^5 + 75*a^8*(1-a)^4 + 44*a^9*(1-a)^3 + 20*a^10*(1-a)^2 +
              6*a^11*(1-a) + a^12)*(1-U)^3 +
            (2*a*(1-a)^11 + 20*a^2*(1-a)^10 + 100*a^3*(1-a)^9 + 233*a^4*(1-a)^8 + 345*a^5*(1-a)^7 +
              361*a^6*(1-a)^6 + 290*a^7*(1-a)^5 + 184*a^8*(1-a)^4 + 91*a^9*(1-a)^3 +
              33*a^10*(1-a)^2 + 8*a^11*(1-a) + a^12)*U*(1-U)^2 +
            (4*a*(1-a)^11 + 28*a^2*(1-a)^10 + 73*a^3*(1-a)^9 + 108*a^4*(1-a)^8 + 112*a^5*(1-a)^7 +
              96*a^6*(1-a)^6 + 79*a^7*(1-a)^5 + 56*a^8*(1-a)^4 + 28*a^9*(1-a)^3 +
              8*a^10*(1-a)^2 + a^11*(1-a))*U^2*(1-U) +
            (2*a*(1-a)^11 + 12*a^2*(1-a)^10 + 26*a^3*(1-a)^9 + 33*a^4*(1-a)^8 + 29*a^5*(1-a)^7 +
              29*a^6*(1-a)^6 + 36*a^7*(1-a)^5 + 35*a^8*(1-a)^4 + 21*a^9*(1-a)^3 +
              7*a^10*(1-a)^2 + a^11*(1-a))*U^3 := by positivity
      _ = _ := by rw [ei, ef, ez, ed, ev, ec, eb, ht]; ring
  rw [D7] at pos
  linarith only [pos, mul_nonneg at'.le D11]

set_option maxHeartbeats 6000000 in
private theorem excludeQBPQ
    {a t u c v d z f : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pc : 0 < c) (cu : c < 1) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : v + a*u + c = 1) (h4 : a*v + c*t + d = 1) (h5 : z + c*u + d*t = 1)
    (h6 : a*z + c*v + d*u + f = 1) (h7 : d*v + f*t = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(a*u + c) := by linarith only [h3]
  have ed : d = 1-(a*v + c*t) := by linarith only [h4]
  have ez : z = 1-(c*u + d*t) := by linarith only [h5]
  have ef : f = 1-(a*z + c*v + d*u) := by linarith only [h6]
  have D7 : 1-(d*v + f*t) = 0 := by linarith only [h7]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have nx : 0 < 1-c := sub_pos.mpr cu
  have pos : 0 < (1-(d*v+f*t)) := by
    calc
      (0:ℝ) < (4*a^2*(1-a)^5 + 14*a^3*(1-a)^4 + 22*a^4*(1-a)^3 + 16*a^5*(1-a)^2 + 6*a^6*(1-a) + a^7)*(1-c)^2 +
            (2*(1-a)^7 + 12*a*(1-a)^6 + 36*a^2*(1-a)^5 + 60*a^3*(1-a)^4 + 63*a^4*(1-a)^3 +
              39*a^5*(1-a)^2 + 15*a^6*(1-a) + 3*a^7)*c*(1-c) +
            (a*(1-a)^6 + 8*a^2*(1-a)^5 + 21*a^3*(1-a)^4 + 31*a^4*(1-a)^3 + 26*a^5*(1-a)^2 + 13*a^6*(1-a) +
              3*a^7)*c^2 := by positivity
      _ = _ := by rw [ef, ez, ed, ev, eu, ht]; ring
  rw [D7] at pos
  linarith only [pos]

set_option maxHeartbeats 6000000 in
private theorem excludeQBPP
    {a t u c v d e f : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pc : 0 < c) (cu : c < 1) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : v + a*u + c = 1) (h4 : a*v + c*t + d = 1) (h5 : c*u + d*t + e = 1)
    (h6 : c*v + d*u + e*t + f = 1) (h7 : d*v + e*u + f*t = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(a*u + c) := by linarith only [h3]
  have ed : d = 1-(a*v + c*t) := by linarith only [h4]
  have ee : e = 1-(c*u + d*t) := by linarith only [h5]
  have ef : f = 1-(c*v + d*u + e*t) := by linarith only [h6]
  have D7 : 1-(d*v + e*u + f*t) = 0 := by linarith only [h7]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have nx : 0 < 1-c := sub_pos.mpr cu
  have pos : 0 < (1-(d*v+e*u+f*t)) := by
    calc
      (0:ℝ) < (2*(1-a)^4 + 6*a*(1-a)^3 + 8*a^2*(1-a)^2 + 4*a^3*(1-a) + 2*a^4)*c*(1-c) +
            (a*(1-a)^3 + 5*a^2*(1-a)^2 + 5*a^3*(1-a) + 3*a^4)*c^2 := by positivity
      _ = _ := by rw [ef, ee, ed, ev, eu, ht]; ring
  rw [D7] at pos
  linarith only [pos]

set_option maxHeartbeats 6000000 in
private theorem excludeBQQP
    {a t b u v w e y j : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pb : 0 < b) (pu : 0 < u) (ht : t = 1-a) (h2 : u + a*t + b = 1)
    (h3 : v + a*u + b*t = 1) (h4 : w + a*v + b*u = 1) (h5 : a*w + b*v + e = 1)
    (h6 : y + b*w + e*t = 1) (h7 : j + a*y + e*u = 1) (h8 : a*j + b*y + e*v = 1)
    (h9 : b*j + e*w = 1) : False := by
  have eu : u = 1-(a*t + b) := by linarith only [h2]
  obtain ⟨U, pU, nU, eb⟩ := ratio pb pu (show b + u =
      1-(a*t) by linarith only [h2])
  have ev : v = 1-(a*u + b*t) := by linarith only [h3]
  have ew : w = 1-(a*v + b*u) := by linarith only [h4]
  have ee : e = 1-(a*w + b*v) := by linarith only [h5]
  have ey : y = 1-(b*w + e*t) := by linarith only [h6]
  have ej : j = 1-(a*y + e*u) := by linarith only [h7]
  have D8 : 1-(a*j + b*y + e*v) = 0 := by linarith only [h8]
  have D9 : 1-(b*j + e*w) = 0 := by linarith only [h9]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (1-(a*j+b*y+e*v))+(1-(b*j+e*w)) := by
    calc
      (0:ℝ) < (4*a*(1-a)^8 + 24*a^2*(1-a)^7 + 69*a^3*(1-a)^6 + 120*a^4*(1-a)^5 + 139*a^5*(1-a)^4 +
              108*a^6*(1-a)^3 + 56*a^7*(1-a)^2 + 17*a^8*(1-a) + 2*a^9)*(1-U)^4 +
            (4*(1-a)^9 + 30*a*(1-a)^8 + 118*a^2*(1-a)^7 + 279*a^3*(1-a)^6 + 442*a^4*(1-a)^5 +
              475*a^5*(1-a)^4 + 352*a^6*(1-a)^3 + 173*a^7*(1-a)^2 + 52*a^8*(1-a) + 6*a^9)*U*(1-U)^3 +
            (5*(1-a)^9 + 42*a*(1-a)^8 + 154*a^2*(1-a)^7 + 358*a^3*(1-a)^6 + 553*a^4*(1-a)^5 +
              584*a^5*(1-a)^4 + 422*a^6*(1-a)^3 + 206*a^7*(1-a)^2 + 63*a^8*(1-a) + 10*a^9)*U^2*(1-U)^2 +
            (3*(1-a)^9 + 19*a*(1-a)^8 + 64*a^2*(1-a)^7 + 153*a^3*(1-a)^6 + 239*a^4*(1-a)^5 +
              250*a^5*(1-a)^4 + 170*a^6*(1-a)^3 + 75*a^7*(1-a)^2 + 19*a^8*(1-a) + 3*a^9)*U^3*(1-U) +
            ((1-a)^9 + 3*a*(1-a)^8 + 10*a^2*(1-a)^7 + 29*a^3*(1-a)^6 + 53*a^4*(1-a)^5 + 62*a^5*(1-a)^4 +
              46*a^6*(1-a)^3 + 22*a^7*(1-a)^2 + 6*a^8*(1-a) + a^9)*U^4 := by positivity
      _ = _ := by rw [ej, ey, ee, ew, ev, eu, eb, ht]; ring
  rw [D8, D9] at pos
  linarith only [pos]

set_option maxHeartbeats 6000000 in
private theorem excludeBQPQ
    {a t b u v d z f j : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pb : 0 < b) (pu : 0 < u) (ht : t = 1-a) (h2 : u + a*t + b = 1)
    (h3 : v + a*u + b*t = 1) (h4 : a*v + b*u + d = 1) (h5 : z + b*v + d*t = 1)
    (h6 : a*z + d*u + f = 1) (h7 : j + b*z + d*v + f*t = 1) (h8 : a*j + f*u = 1) : False := by
  have eu : u = 1-(a*t + b) := by linarith only [h2]
  obtain ⟨U, pU, nU, eb⟩ := ratio pb pu (show b + u =
      1-(a*t) by linarith only [h2])
  have ev : v = 1-(a*u + b*t) := by linarith only [h3]
  have ed : d = 1-(a*v + b*u) := by linarith only [h4]
  have ez : z = 1-(b*v + d*t) := by linarith only [h5]
  have ef : f = 1-(a*z + d*u) := by linarith only [h6]
  have ej : j = 1-(b*z + d*v + f*t) := by linarith only [h7]
  have D8 : 1-(a*j + f*u) = 0 := by linarith only [h8]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (1-(a*j+f*u)) := by
    calc
      (0:ℝ) < ((1-a)^8 + 6*a*(1-a)^7 + 21*a^2*(1-a)^6 + 40*a^3*(1-a)^5 + 46*a^4*(1-a)^4 + 30*a^5*(1-a)^3 +
              14*a^6*(1-a)^2 + 4*a^7*(1-a) + a^8)*(1-U)^4 +
            (2*(1-a)^8 + 18*a*(1-a)^7 + 70*a^2*(1-a)^6 + 146*a^3*(1-a)^5 + 168*a^4*(1-a)^4 +
              108*a^5*(1-a)^3 + 44*a^6*(1-a)^2 + 10*a^7*(1-a) + 2*a^8)*U*(1-U)^3 +
            (4*(1-a)^8 + 33*a*(1-a)^7 + 122*a^2*(1-a)^6 + 260*a^3*(1-a)^5 + 303*a^4*(1-a)^4 +
              208*a^5*(1-a)^3 + 87*a^6*(1-a)^2 + 21*a^7*(1-a) + 3*a^8)*U^2*(1-U)^2 +
            (3*(1-a)^8 + 25*a*(1-a)^7 + 91*a^2*(1-a)^6 + 200*a^3*(1-a)^5 + 236*a^4*(1-a)^4 +
              170*a^5*(1-a)^3 + 71*a^6*(1-a)^2 + 17*a^7*(1-a) + a^8)*U^3*(1-U) +
            ((1-a)^8 + 8*a*(1-a)^7 + 28*a^2*(1-a)^6 + 62*a^3*(1-a)^5 + 74*a^4*(1-a)^4 + 56*a^5*(1-a)^3 +
              24*a^6*(1-a)^2 + 6*a^7*(1-a))*U^4 := by positivity
      _ = _ := by rw [ej, ef, ez, ed, ev, eu, eb, ht]; ring
  rw [D8] at pos
  linarith only [pos]

set_option maxHeartbeats 6000000 in
private theorem excludeBPQQ
    {a t b u c w z y g l m o r s : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pb : 0 < b) (pu : 0 < u) (ht : t = 1-a) (h2 : u + a*t + b = 1)
    (h3 : a*u + b*t + c = 1) (h4 : w + b*u + c*t = 1) (h5 : z + a*w + c*u = 1)
    (h6 : y + a*z + b*w = 1) (h7 : a*y + b*z + c*w + g = 1) (h8 : b*y + c*z + g*t = 1)
    (h9 : c*y + g*u = 1) (h11 : l + g*w + t = 1) (h12 : m + a*l + g*z + u = 1)
    (h13 : o + a*m + b*l + g*y = 1) (h14 : r + a*o + b*m + c*l + w = 1)
    (h15 : s + a*r + b*o + c*m + z = 1) (h16 : a*s + b*r + c*o + y ≤ 1) : False := by
  have eu : u = 1-(a*t + b) := by linarith only [h2]
  obtain ⟨U, pU, nU, eb⟩ := ratio pb pu (show b + u =
      1-(a*t) by linarith only [h2])
  have ec : c = 1-(a*u + b*t) := by linarith only [h3]
  have ew : w = 1-(b*u + c*t) := by linarith only [h4]
  have ez : z = 1-(a*w + c*u) := by linarith only [h5]
  have ey : y = 1-(a*z + b*w) := by linarith only [h6]
  have eg : g = 1-(a*y + b*z + c*w) := by linarith only [h7]
  have D8 : 1-(b*y + c*z + g*t) = 0 := by linarith only [h8]
  have D9 : 1-(c*y + g*u) = 0 := by linarith only [h9]
  have el : l = 1-(g*w + t) := by linarith only [h11]
  have em : m = 1-(a*l + g*z + u) := by linarith only [h12]
  have eo : o = 1-(a*m + b*l + g*y) := by linarith only [h13]
  have er : r = 1-(a*o + b*m + c*l + w) := by linarith only [h14]
  have es : s = 1-(a*r + b*o + c*m + z) := by linarith only [h15]
  have D16 : 0 ≤ 1-(a*s + b*r + c*o + y) := by linarith only [h16]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < U*(1-(b*y+c*z+g*t))+U*(1-(c*y+g*u))-(1-(a*s+b*r+c*o+y)) := by
    calc
      (0:ℝ) < (4*a*(1-a)^15 + 52*a^2*(1-a)^14 + 293*a^3*(1-a)^13 + 1021*a^4*(1-a)^12 + 2550*a^5*(1-a)^11 +
              4968*a^6*(1-a)^10 + 7936*a^7*(1-a)^9 + 10587*a^8*(1-a)^8 + 11709*a^9*(1-a)^7 +
              10482*a^10*(1-a)^6 + 7362*a^11*(1-a)^5 + 3900*a^12*(1-a)^4 + 1478*a^13*(1-a)^3 +
              366*a^14*(1-a)^2 + 51*a^15*(1-a) + 3*a^16)*(1-U)^7 +
            (29*a*(1-a)^15 + 330*a^2*(1-a)^14 + 1733*a^3*(1-a)^13 + 5723*a^4*(1-a)^12 +
              13587*a^5*(1-a)^11 + 25251*a^6*(1-a)^10 + 38855*a^7*(1-a)^9 + 50751*a^8*(1-a)^8 +
              55818*a^9*(1-a)^7 + 50214*a^10*(1-a)^6 + 35611*a^11*(1-a)^5 +
              19115*a^12*(1-a)^4 + 7379*a^13*(1-a)^3 + 1892*a^14*(1-a)^2 + 282*a^15*(1-a) +
              18*a^16)*U*(1-U)^6 +
            (2*(1-a)^16 + 106*a*(1-a)^15 + 997*a^2*(1-a)^14 + 4848*a^3*(1-a)^13 + 15284*a^4*(1-a)^12 +
              35005*a^5*(1-a)^11 + 62979*a^6*(1-a)^10 + 94267*a^7*(1-a)^9 +
              120789*a^8*(1-a)^8 + 131569*a^9*(1-a)^7 + 118035*a^10*(1-a)^6 +
              83796*a^11*(1-a)^5 + 45160*a^12*(1-a)^4 + 17580*a^13*(1-a)^3 +
              4598*a^14*(1-a)^2 + 711*a^15*(1-a) + 48*a^16)*U^2*(1-U)^5 +
            (16*(1-a)^16 + 257*a*(1-a)^15 + 1820*a^2*(1-a)^14 + 7763*a^3*(1-a)^13 + 22668*a^4*(1-a)^12 +
              49222*a^5*(1-a)^11 + 85104*a^6*(1-a)^10 + 124194*a^7*(1-a)^9 +
              157717*a^8*(1-a)^8 + 172534*a^9*(1-a)^7 + 156402*a^10*(1-a)^6 +
              112317*a^11*(1-a)^5 + 61209*a^12*(1-a)^4 + 24137*a^13*(1-a)^3 +
              6441*a^14*(1-a)^2 + 1031*a^15*(1-a) + 74*a^16)*U^3*(1-U)^4 +
            (35*(1-a)^16 + 409*a*(1-a)^15 + 2396*a^2*(1-a)^14 + 8970*a^3*(1-a)^13 + 23789*a^4*(1-a)^12 +
              47705*a^5*(1-a)^11 + 76949*a^6*(1-a)^10 + 106213*a^7*(1-a)^9 +
              130477*a^8*(1-a)^8 + 141305*a^9*(1-a)^7 + 128652*a^10*(1-a)^6 +
              93323*a^11*(1-a)^5 + 51448*a^12*(1-a)^4 + 20560*a^13*(1-a)^3 +
              5586*a^14*(1-a)^2 + 920*a^15*(1-a) + 69*a^16)*U^4*(1-U)^3 +
            (16*(1-a)^16 + 216*a*(1-a)^15 + 1322*a^2*(1-a)^14 + 4977*a^3*(1-a)^13 + 12968*a^4*(1-a)^12 +
              25114*a^5*(1-a)^11 + 38670*a^6*(1-a)^10 + 51055*a^7*(1-a)^9 + 61286*a^8*(1-a)^8 +
              66628*a^9*(1-a)^7 + 61854*a^10*(1-a)^6 + 45901*a^11*(1-a)^5 +
              25839*a^12*(1-a)^4 + 10523*a^13*(1-a)^3 + 2914*a^14*(1-a)^2 + 491*a^15*(1-a) +
              38*a^16)*U^5*(1-U)^2 +
            (3*(1-a)^16 + 45*a*(1-a)^15 + 301*a^2*(1-a)^14 + 1199*a^3*(1-a)^13 + 3184*a^4*(1-a)^12 +
              6084*a^5*(1-a)^11 + 9030*a^6*(1-a)^10 + 11534*a^7*(1-a)^9 + 13937*a^8*(1-a)^8 +
              15909*a^9*(1-a)^7 + 15701*a^10*(1-a)^6 + 12289*a^11*(1-a)^5 + 7214*a^12*(1-a)^4 +
              3038*a^13*(1-a)^3 + 866*a^14*(1-a)^2 + 150*a^15*(1-a) + 12*a^16)*U^6*(1-U) +
            (2*a*(1-a)^15 + 22*a^2*(1-a)^14 + 109*a^3*(1-a)^13 + 323*a^4*(1-a)^12 + 649*a^5*(1-a)^11 +
              981*a^6*(1-a)^10 + 1274*a^7*(1-a)^9 + 1608*a^8*(1-a)^8 + 1956*a^9*(1-a)^7 +
              2048*a^10*(1-a)^6 + 1681*a^11*(1-a)^5 + 1027*a^12*(1-a)^4 + 449*a^13*(1-a)^3 +
              133*a^14*(1-a)^2 + 24*a^15*(1-a) + 2*a^16)*U^7 := by positivity
      _ = _ := by rw [es, er, eo, em, el, eg, ey, ez, ew, ec, eu, eb, ht]; ring
  rw [D8, D9] at pos
  linarith only [pos, D16]

/- When positions 2 and 4 are shared, positions 6 and 8 vanish.
   Here the third P coefficient is zero. The argument also works in
   the reversed orientation of the first nine coefficients. -/
set_option maxHeartbeats 1600000 in
private lemma sharedFour
    {a t b u v d w e z j : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pt : 0 < t) (pb : 0 < b) (pu : 0 < u)
    (pv : 0 < v) (pd : 0 < d) (pw : 0 < w)
    (bu : b < 1) (uu : u < 1) (du : d < 1) (wu : w < 1)
    (ee : e ≤ 1) (ze : z ≤ 1) (je : j ≤ 1)
    (ht : t = 1-a) (h2 : u+a*t+b = 1) (h3 : v+a*u+b*t = 1)
    (h4 : w+a*v+b*u+d = 1) (h5 : z+a*w+b*v+d*t+e = 1)
    (h6 : a*z+b*w+d*u+e*t = 1) (h8 : a*j+d*w+e*v = 1) (h9 : b*j+d*z+e*w = 1)
    (ez : e*z=0) : False := by
  have aj := mul_le_of_le_one_right ha.le je
  have ev : v = 1-a*u-b*t := by linarith only [h3]
  have eu : u = 1-a*t-b := by linarith only [h2]
  rcases mul_eq_zero.mp ez with he|hz
  · rw [he] at h8 h9
    have dt : t ≤ d := by linarith only [ht,h8,aj,mul_le_of_le_one_right pd.le wu.le]
    have wt : t ≤ w := by linarith only [ht,h8,aj,mul_le_of_le_one_left pw.le du.le]
    have ta : t < a := by linarith only [ht,h4,dt,wt,mul_pos ha pv,mul_pos pb pu]
    rcases le_or_gt b a with ba|ba
    · have bd : 1 ≤ b+d := by
        linarith only [h9,mul_le_of_le_one_right pb.le je,mul_le_of_le_one_right pd.le ze]
      have id : a*v+b*u-b = (a-b)*(1-u)+a*t*(u-b) := by rw [ev,ht]; ring
      have n : 0 ≤ (a-b)*(1-u) :=
        mul_nonneg (sub_nonneg.mpr ba) (sub_nonneg.mpr uu.le)
      have nt : -(a*t) < a*t*(u-b) := by
        have m := mul_lt_mul_of_pos_left (show -1 < u-b by linarith only [pu,bu]) (mul_pos ha pt)
        linarith only [m]
      linarith only [id,h4,bd,n,nt,wt,mul_lt_mul_of_pos_right ha' pt]
    · have id : v = a+t^3+(a-t)*(b-a) := by rw [ev,eu,ht]; ring
      have av : a < v := by
        linarith only [id,pow_pos pt 3,mul_pos (sub_pos.mpr ta) (sub_pos.mpr ba)]
      have part : 1 < t+t+a*a := by
        have eq : t+t+a*a = 1+t^2 := by rw [ht]; ring
        linarith only [eq,pow_pos pt 2]
      linarith only [h4,part,wt,dt,mul_lt_mul_of_pos_left av ha,mul_pos pb pu]
  · rw [hz] at h5 h6
    have en : e = 1-a*w-b*v-d*t := by linarith only [h5]
    have eq : b*w = a+a*t*w+(b-a)*d+b*t*v := by
      rw [en,eu,ht] at h6
      rw [ht]
      linarith only [h6]
    have ba : a < b := by
      by_contra! hn
      have dw : d+w < 1 := by linarith only [h4,mul_pos ha pv,mul_pos pb pu]
      have h := mul_lt_mul_of_pos_left dw ha
      linarith only [h,eq,mul_le_mul_of_nonneg_right hn pw.le,
        mul_pos (mul_pos ha pt) pw,mul_pos pb pd,mul_pos (mul_pos pb pt) pv]
    have wa : a+t*v < w := by
      apply lt_of_mul_lt_mul_left _ pb.le
      linarith only [eq,mul_lt_mul_of_pos_right bu ha,mul_pos (mul_pos ha pt) pw,
        mul_pos (sub_pos.mpr ba) pd]
    have av : t*v+a*v = v := by rw [ht]; ring
    linarith only [h4,h8,aj,wa,av,mul_pos pb pu,mul_le_of_le_one_right pd.le wu.le,
      mul_le_of_le_one_left pv.le ee]

private lemma twoSix
    {a t b c v d w z : ℝ}
    (ha : 0 < a) (pt : 0 < t) (pc : 0 ≤ c) (pd : 0 < d)
    (ht : t=1-a) (h2 : a*t+b=1) (h3 : v+b*t+c=1)
    (h4 : w+a*v+c*t+d=1) (h5 : z+a*w+b*v+d*t=1)
    (h6 : a*z+b*w+c*v=1) : False := by
  have ew : w = 1-a*v-c*t-d := by linarith only [h4]
  have ez : z = 1-a*w-b*v-d*t := by linarith only [h5]
  have ec : c = 1-b*t-v := by linarith only [h3]
  have eb : b = 1-a*t := by linarith only [h2]
  have id : 1-(a*z+b*w+c*v) = t*(1+a)*d+t^2*c+v^2 := by
    rw [ez,ew,ec,eb,ht]
    ring
  have n : 0 < t*(1+a)*d+t^2*c+v^2 := by positivity
  linarith only [n,h6,id]

/- If both slots 2 and 3 are shared and d is zero, w is positive,
   f is zero and the ninth equation first forces e to be positive.
   Comparing 7 and 9 then forces e > c. -/
set_option maxHeartbeats 1600000 in
private lemma bothShared
    {a t b u c v w e z y : ℝ}
    (ha : 0 < a) (pt : 0 < t) (pb : 0 < b) (pu : 0 < u)
    (pc : 0 < c) (pv : 0 < v) (pw : 0 < w) (pe : 0 ≤ e) (py : 0 ≤ y)
    (bu : b < 1) (cu : c < 1) (ee : e ≤ 1) (ye : y ≤ 1)
    (ht : t=1-a) (h2 : u+a*t+b=1) (h3 : v+a*u+b*t+c=1)
    (h4 : w+a*v+b*u+c*t=1) (h5 : z+a*w+b*v+c*u+e=1)
    (h6 : y+a*z+b*w+c*v+e*t=1) (h7 : a*y+b*z+c*w+e*u=1)
    (h8 : b*y+c*z+e*v=1) (h9 : c*y+e*w=1) (ez : e*z=0) : False := by
  have ep : 0 < e := by
    rcases pe.eq_or_lt with he|he
    · rw [← he] at h9
      linarith only [h9,mul_le_of_le_one_right pc.le ye,cu]
    · exact he
  have zz := (mul_eq_zero.mp ez).resolve_left ep.ne'
  simp only [zz,mul_zero,zero_add,add_zero] at h5 h6 h7 h8
  have ca : c < a := by
    have bound : 1 ≤ b+v :=
      by linarith only [h8,mul_le_of_le_one_right pb.le ye,mul_le_of_le_one_left pv.le ee]
    have bt : b-b*t = a*b := by rw [ht]; ring
    linarith only [bound,h3,bt,mul_lt_mul_of_pos_left bu ha,mul_pos ha pu]
  have ce : c < e := by
    by_contra! hn
    linarith only [h7,h9,mul_le_mul_of_nonneg_right hn pw.le,
      mul_le_mul_of_nonneg_right ca.le py,mul_pos ep pu]
  have h : 1-(1-a*t)*c > 0 := by
    linarith only [cu,mul_pos (mul_pos ha pt) pc]
  have id : 1-c*y-e*w =
      (1-w)*(1-(1-a*t)*c)+a*w^2+w*b*v+c^2*v+t*c*(e-a) := by
    have hy : y = 1-b*w-c*v-e*t := by linarith only [h6]
    rw [hy]
    linear_combination -w*h5 + c*w*h2
  have lt : 0 < t+e-(1-a*t)*c := by
    linarith only [pt,ce,mul_pos (mul_pos ha pt) pc]
  have wt : t*c ≤ 1-w := by linarith only [h4,mul_pos ha pv,mul_pos pb pu]
  have eq : t*c*(t+e-(1-a*t)*c) =
      t*c*(1-(1-a*t)*c) + t*c*(e-a) := by rw [ht]; ring
  linarith only [h9,id,mul_le_mul_of_nonneg_right wt h.le,
    mul_pos (mul_pos pt pc) lt,eq,mul_pos ha (pow_pos pw 2),
    mul_pos (mul_pos pw pb) pv,mul_pos (pow_pos pc 2) pv]

/- Only this branch uses coefficients beyond degree 12. Establish
   the nonzero terms before converting each bit to an equality. -/
set_option maxHeartbeats 1800000 in
private lemma high
    {a t b u c w z y g l m o r s : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pt : 0 < t) (pb : 0 < b) (pu : 0 < u)
    (pc : 0 < c) (pw : 0 < w) (pz : 0 ≤ z) (py : 0 ≤ y) (pg : 0 ≤ g)
    (pl : 0 ≤ l) (pm : 0 ≤ m) (po : 0 ≤ o) (pr : 0 ≤ r) (ps : 0 ≤ s)
    (ge : g ≤ 1) (uu : u < 1)
    (ht : t=1-a) (h2 : u+a*t+b=1) (h3 : a*u+b*t+c=1)
    (h4 : w+b*u+c*t=1) (h5 : z+a*w+c*u=1)
    (h6 : y+a*z+b*w=1) (h7 : a*y+b*z+c*w+g=1) (h8 : b*y+c*z+g*t=1)
    (h9 : c*y+g*u=1) (h11 : l+g*w+t=1)
    (r12 : bit (m+a*l+g*z+u)) (r13 : bit (o+a*m+b*l+g*y))
    (r14 : bit (r+a*o+b*m+c*l+w)) (r15 : bit (s+a*r+b*o+c*m+z))
    (h16 : a*s+b*r+c*o+y ≤ 1) : False := by
  have yp : 0 < y := by
    by_contra! hn
    rw [le_antisymm hn py] at h9
    linarith only [h9,small ge pu uu]
  have h12 := one_of_bit r12 (by positivity)
  have h13 := one_of_bit r13 (by
    rcases pl.eq_or_lt with hl|hl
    · have gp : 0 < g := by
        by_contra! hn
        rw [le_antisymm hn pg] at h11
        linarith only [h11,hl,ht,ha]
      positivity
    · positivity)
  have h14 := one_of_bit r14 (by positivity)
  have h15 : s+a*r+b*o+c*m+z = 1 := by
    apply one_of_bit r15
    by_contra! hn
    have ⟨ar,bo,cm,zz⟩ : a*r=0 ∧ b*o=0 ∧ c*m=0 ∧ z=0 := by
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hn,ps,pz,
        mul_nonneg ha.le pr,mul_nonneg pb.le po,mul_nonneg pc.le pm]
    have rr := (mul_eq_zero.mp ar).resolve_left ha.ne'
    have oo := (mul_eq_zero.mp bo).resolve_left pb.ne'
    have mm := (mul_eq_zero.mp cm).resolve_left pc.ne'
    simp only [rr,oo,mm,zz,mul_zero,zero_add,add_zero] at h5 h12 h14
    have al : a*(l-t) = b := by linear_combination h12-h2
    have cl : c*(l-t) = b*u := by linear_combination h14-h4
    have ca : c = a*u := by
      apply mul_left_cancel₀ pb.ne'
      linear_combination a*cl - c*al
    have lt : 2*c-a < t := by linarith only [ca,h3,ht,mul_pos pb pt]
    have eq : t = u*(2*c-a) := by
      calc
        t = c*(u-a*l) := by linear_combination -h5 + a*h14 + ht
        _ = c*(2*u-1) := by linear_combination -c*h12
        _ = u*(2*c-a) := by linear_combination -ca
    linarith only [eq,mul_lt_mul_of_pos_left lt pu,mul_lt_mul_of_pos_right uu pt]
  exact excludeBPQQ ha ha' pb pu ht h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15 h16

set_option maxHeartbeats 4400000 in
private theorem classify
    {a t b u c v d w e z f y g i l m o r s : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pt : 0 < t) (pb : 0 < b)
    (pu : 0 ≤ u) (pc : 0 < c) (pv : 0 ≤ v) (pd : 0 ≤ d) (pw : 0 ≤ w)
    (pe : 0 ≤ e) (pz : 0 ≤ z) (pf : 0 ≤ f) (py : 0 ≤ y) (pg : 0 ≤ g)
    (pi : 0 ≤ i) (pl : 0 ≤ l) (pm : 0 ≤ m) (po : 0 ≤ o) (pr : 0 ≤ r) (ps : 0 ≤ s)
    (fe : f ≤ 1) (ye : y ≤ 1) (ge : g ≤ 1) (ie : i ≤ 1)
    (ht : t=1-a) (h2 : u+a*t+b=1) (h3 : v+a*u+b*t+c=1)
    (dy : d*y=0) (ez : e*z=0) (fw : f*w=0) (gv : g*v=0) (iu : i*u=0)
    (r4 : bit (w+a*v+b*u+c*t+d))
    (r5 : bit (z+a*w+b*v+c*u+d*t+e))
    (r6 : bit (y+a*z+b*w+c*v+d*u+e*t+f))
    (r7 : bit (a*y+b*z+c*w+d*v+e*u+f*t+g))
    (r8 : bit (b*y+c*z+d*w+e*v+f*u+g*t+i))
    (r9 : bit (c*y+d*z+e*w+f*v+g*u+i*t))
    (r11 : bit (l+e*y+f*z+g*w+i*v+t))
    (r12 : bit (m+a*l+f*y+g*z+i*w+u))
    (r13 : bit (o+a*m+b*l+g*y+i*z+v))
    (r14 : bit (r+a*o+b*m+c*l+i*y+w))
    (r15 : bit (s+a*r+b*o+c*m+d*l+z))
    (h16 : a*s+b*r+c*o+d*m+e*l+y ≤ 1) : False := by
  have tu : t < 1 := by linarith only [ht,ha]
  have th : a = 1-t := by linarith only [ht]
  have bu : b < 1 := by linarith only [h2,mul_pos ha pt,pu]
  have uu : u < 1 := by linarith only [h2,mul_pos ha pt,pb]
  have cu : c < 1 := by linarith only [h3,mul_pos pb pt,mul_nonneg ha.le pu,pv]
  have vu : v < 1 := by linarith only [h3,mul_pos pb pt,mul_nonneg ha.le pu,pc]
  have h4 := one_of_bit r4 (by positivity)
  have dw : 0 < w+d := by linarith only [h4,room ha pt pb.le pu pc.le pv ht h2 h3]
  have h5 := one_of_bit r5 (by
    rcases pw.eq_or_lt with hw|hw
    · have : 0 < d := by linarith only [dw,hw]
      positivity
    · positivity)
  have h11 := one_of_bit r11 (by positivity)
  have du : d < 1 := by
    linarith only [h4,pw,mul_nonneg ha.le pv,mul_nonneg pb.le pu,mul_pos pc pt]
  have wu : w < 1 := by
    linarith only [h4,pd,mul_nonneg ha.le pv,mul_nonneg pb.le pu,mul_pos pc pt]
  have pos : 0 < a*w+b*v+c*u+d*t := by
    rcases pw.eq_or_lt with hw|hw
    · have : 0 < d := by linarith only [dw,hw]
      positivity
    · positivity
  have eu : e < 1 := by linarith only [h5,pos,pz]
  have zu : z < 1 := by linarith only [h5,pos,pe]
  obtain ⟨h6,h7,h8,h9⟩ := filled ha pt tu pb pu pc pv pd pw pe pz pf py pg pi
    fe ge uu cu vu du wu eu zu ht h2 dw fw gv h5 r6 r7 r8 r9
  have sides : (w = 0 ∧ 0 < d ∧ y = 0) ∨ (d = 0 ∧ 0 < w ∧ f = 0) ∨
      (0 < d ∧ 0 < w ∧ y = 0 ∧ f = 0) := by
    rcases pw.eq_or_lt with hw|hw
    · have dp : 0 < d := by linarith only [dw,hw]
      exact .inl ⟨hw.symm,dp,(mul_eq_zero.mp dy).resolve_left dp.ne'⟩
    · have ff := (mul_eq_zero.mp fw).resolve_right hw.ne'
      rcases pd.eq_or_lt with hd|hd
      · exact .inr (.inl ⟨hd.symm,hw,ff⟩)
      · exact .inr (.inr ⟨hd,hw,(mul_eq_zero.mp dy).resolve_left hd.ne',ff⟩)
  rcases pu.eq_or_lt with hu|up
  · have u0 := hu.symm
    rcases pv.eq_or_lt with hv|vp
    · have v0 := hv.symm
      rcases sides with ⟨w0,dp,y0⟩ | ⟨d0,wp,f0⟩ | ⟨dp,wp,y0,f0⟩
      · rcases mul_eq_zero.mp ez with e0|z0
        · simp only [u0, v0, w0, y0, e0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7 h8 h9
          exact excludeQQQP (u:=b) (v:=c) (w:=d) (e:=z) (y:=f) (j:=g) (x:=i)
            pt tu pg th
            (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
            (by linear_combination h5) (by linear_combination h6) (by linear_combination h7)
            (by linear_combination h8) (by linear_combination h9)
        · simp only [u0, v0, w0, y0, z0, mul_zero, add_zero, zero_add] at h9
          linarith only [h9,small ie pt tu]
      · rcases mul_eq_zero.mp ez with e0|z0
        · simp only [u0, v0, d0, f0, e0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7 h8 h9
          exact excludeQQPP (u:=b) (v:=c) (d:=w) (e:=z) (f:=y) (j:=g) (x:=i)
            pt tu th
            (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
            (by linear_combination h5) (by linear_combination h6) (by linear_combination h7)
            (by linear_combination h8) (by linear_combination h9)
        · simp only [u0, v0, d0, f0, z0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7 h8 h9
          exact excludeQQPQ (u:=b) (v:=c) (d:=w) (z:=e) (f:=y) (j:=g) (x:=i)
            pt tu py th
            (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
            (by linear_combination h5) (by linear_combination h6) (by linear_combination h7)
            (by linear_combination h8) (by linear_combination h9)
      · rcases mul_eq_zero.mp ez with e0|z0
        · simp only [u0, v0, y0, f0, e0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6
          exact twoSix (v:=0) (w:=w) (z:=z) ha pt pc.le dp ht h2
            (by simpa using h3) (by simpa using h4) (by simpa using h5) (by simpa using h6)
        · simp only [u0, v0, y0, f0, z0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h7 h8 h9
          exact excludeQQBQ (u:=b) (v:=c) (d:=w) (w:=d) (z:=e) (j:=g) (x:=i)
            pt tu wp dp th
            (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
            (by linear_combination h5) (by linear_combination h7) (by linear_combination h8)
            (by linear_combination h9)
    · have g0 := (mul_eq_zero.mp gv).resolve_right vp.ne'
      rcases sides with ⟨w0,dp,y0⟩ | ⟨d0,wp,f0⟩ | ⟨dp,wp,y0,f0⟩
      · rcases mul_eq_zero.mp ez with e0|z0
        · simp only [u0, g0, w0, y0, e0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7 h8 h11
          exact excludePBPQ ha ha' pc vp ht h2 h3 h4 h5 h6 h7 h8
            (by linarith only [h11,pl])
        · simp only [u0, g0, w0, y0, z0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7 h8 h9
          exact excludeQBQQ (u:=b) (c:=v) (v:=c) (w:=d) (z:=e) (y:=f) (x:=i)
            pt tu vp pc th
            (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
            (by linear_combination h5) (by linear_combination h6) (by linear_combination h7)
            (by linear_combination h8) (by linear_combination h9)
      · rcases mul_eq_zero.mp ez with e0|z0
        · simp only [u0, g0, d0, f0, e0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7
          exact excludeQBPP (u:=b) (c:=v) (v:=c) (d:=w) (e:=z) (f:=y)
            pt tu vp vu th
            (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
            (by linear_combination h5) (by linear_combination h6) (by linear_combination h7)
        · simp only [u0, g0, d0, f0, z0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7
          exact excludeQBPQ (u:=b) (c:=v) (v:=c) (d:=w) (z:=e) (f:=y)
            pt tu vp vu th
            (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
            (by linear_combination h5) (by linear_combination h6) (by linear_combination h7)
      · rcases mul_eq_zero.mp ez with e0|z0
        · simp only [u0, y0, f0, e0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6
          exact twoSix (v:=v) (w:=w) (z:=z) ha pt pc.le dp ht h2 h3 h4 h5 h6
        · simp only [u0, g0, y0, f0, z0, zero_mul, mul_zero, add_zero, zero_add] at h3 h7
          linarith only [h3,h7,mul_pos pb pt,mul_le_of_le_one_right pc.le wu.le,
            mul_le_of_le_one_left vp.le du.le]
  · have i0 := (mul_eq_zero.mp iu).resolve_right up.ne'
    rcases pv.eq_or_lt with hv|vp
    · have v0 := hv.symm
      rcases sides with ⟨w0,dp,y0⟩ | ⟨d0,wp,f0⟩ | ⟨dp,wp,y0,f0⟩
      · rcases mul_eq_zero.mp ez with e0|z0
        · simp only [i0, v0, w0, y0, e0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7 h8 h9
          exact excludeBQQP (b:=u) (u:=b) (v:=c) (w:=d) (e:=z) (y:=f) (j:=g)
            pt tu up pb th
            (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
            (by linear_combination h5) (by linear_combination h6) (by linear_combination h7)
            (by linear_combination h8) (by linear_combination h9)
        · simp only [i0, v0, w0, y0, z0, zero_mul, mul_zero, add_zero, zero_add] at h9
          linarith only [h9,small ge up uu]
      · rcases mul_eq_zero.mp ez with e0|z0
        · simp only [i0, v0, d0, f0, e0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7 h8 h9 h11 r12 r13 r14 r15 h16
          exact high ha ha' pt pb up pc wp pz py pg pl pm po pr ps ge uu
            ht h2 h3 h4 h5 h6 h7 h8 h9 h11 r12 r13 r14 r15 h16
        · simp only [i0, v0, d0, f0, z0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7 h8
          exact excludeBQPQ (b:=u) (u:=b) (v:=c) (d:=w) (z:=e) (f:=y) (j:=g)
            pt tu up pb th
            (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
            (by linear_combination h5) (by linear_combination h6) (by linear_combination h7)
            (by linear_combination h8)
      · simp only [i0, v0, y0, f0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h8 h9
        exact sharedFour (e:=z) (z:=e) (j:=g) pt tu ha up pb pc wp dp uu bu wu du
          zu.le eu.le ge th
          (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
          (by linear_combination h5) (by linear_combination h6)
          (by linear_combination h8) (by linear_combination h9) (by rw [mul_comm]; exact ez)
    · have g0 := (mul_eq_zero.mp gv).resolve_right vp.ne'
      rcases sides with ⟨w0,dp,y0⟩ | ⟨d0,wp,f0⟩ | ⟨dp,wp,y0,f0⟩
      · simp only [i0, g0, w0, y0, zero_mul, mul_zero, add_zero, zero_add] at h2 h3 h4 h5 h6 h7 h8 h9
        exact bothShared (z:=e) pt ha up pb vp pc dp pz pf uu vu zu.le fe th
          (by linear_combination h2) (by linear_combination h3) (by linear_combination h4)
          (by linear_combination h5) (by linear_combination h6) (by linear_combination h7)
          (by linear_combination h8) (by linear_combination h9) (by rw [mul_comm]; exact ez)
      · simp only [i0, g0, d0, f0, zero_mul, add_zero] at h2 h3 h4 h5 h6 h7 h8 h9
        exact bothShared (z:=z) ha pt pb up pc vp wp pe py bu cu eu.le ye ht h2 h3 h4 h5 h6 h7 h8 h9 ez
      · simp only [i0, g0, y0, f0, zero_mul, mul_zero, add_zero, zero_add] at h9
        rcases mul_eq_zero.mp ez with he|hz
        · rw [he] at h9
          linarith only [h9,mul_le_of_le_one_left pz du.le,zu]
        · rw [hz] at h9
          linarith only [h9,small eu.le wp wu]

end InteriorPositive

open InteriorPositive

set_option maxHeartbeats 2200000 in
theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro P Q mon monQ hp hq p0 q0 deg r ha ha' pb pc
  have p10 : P.coeff 10 = 1 := by rw [← deg]; exact mon.coeff_natDegree
  have p11 : P.coeff 11 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p12 : P.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p13 : P.coeff 13 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p14 : P.coeff 14 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p15 : P.coeff 15 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p16 : P.coeff 16 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have kill := orthogonal hp hq p10 q0 (atMost (r 10))
  have e1 := r 1
  have e2 := r 2
  have e3 := r 3
  simp only [c1, c2, c3, p0, q0, one_mul, mul_one] at e1 e2 e3
  have ht : Q.coeff 1 = 1-P.coeff 1 := by
    linarith only [one_of_bit e1 (add_pos_of_nonneg_of_pos (hq _) ha)]
  have pt : 0 < Q.coeff 1 := by linarith only [ht, ha']
  have pu := hq 2
  have h2 := one_of_bit e2 (by positivity)
  have pv := hq 3
  have h3 := one_of_bit e3 (by positivity)
  have q7 := (mul_eq_zero.mp (kill 3 7 rfl (by decide))).resolve_left pc.ne'
  have p9 := (mul_eq_zero.mp (kill 9 1 rfl (by decide))).resolve_right pt.ne'
  have q8 := (mul_eq_zero.mp (kill 2 8 rfl (by decide))).resolve_left pb.ne'
  have q9 := (mul_eq_zero.mp (kill 1 9 rfl (by decide))).resolve_left ha.ne'
  have q10 := (mul_eq_zero.mp (kill 0 10 rfl (by decide))).resolve_left (by rw [p0]; exact one_ne_zero)
  have boundP := coeff_le_one monQ hp hq r
  have boundQ := coeff_le_one mon hq hp (by rwa [mul_comm])
  have h4 := r 4
  have h5 := r 5
  have h6 := r 6
  have h7 := r 7
  have h8 := r 8
  have h9 := r 9
  have h11 := r 11
  have h12 := r 12
  have h13 := r 13
  have h14 := r 14
  have h15 := r 15
  have h16 := atMost (r 16)
  simp only [c4, c5, c6, c7, c8, c9, c11, coeffTwelve, coeff13, coeff14, coeff15, coeff16,
    p0, q0, q7, q8, p9, q9, q10, p10, p11, p12, p13, p14, p15, p16,
    one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero] at h4 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15 h16
  exact classify ha ha' pt pb pu pc pv (hp 4) (hq 4) (hp 5) (hq 5) (hp 6) (hq 6)
    (hp 7) (hp 8) (hq 11) (hq 12) (hq 13) (hq 14) (hq 15)
    (boundP 6) (boundQ 6) (boundP 7) (boundP 8)
    ht h2 h3 (kill 4 6 rfl (by decide)) (kill 5 5 rfl (by decide))
    (kill 6 4 rfl (by decide)) (kill 7 3 rfl (by decide)) (kill 8 2 rfl (by decide))
    h4 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15 (by linarith only [h16,hq 16])
