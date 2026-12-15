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

namespace PairedCoefficients

private def bit (a : ℝ) := a = 0 ∨ a = 1

private lemma one_of_bit {x : ℝ} (h : bit x) (hx : 0 < x) : x = 1 :=
  Or.resolve_left h hx.ne'

private lemma small {x y : ℝ} (hx : x ≤ 1) (py : 0 < y) (hy : y < 1) : x*y < 1 :=
  (mul_le_mul_of_nonneg_right hx py.le).trans_lt (by simpa using hy)

private lemma impossible {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1)
    (r : bit (x*y)) : False :=
  (small hx' hy hy').ne (one_of_bit r (mul_pos hx hy))

/- If the low coefficients are interchanged the argument through degree 9
   still applies. The first possible missing degrees are 6, 7, 8 or 9. -/

set_option maxHeartbeats 2400000 in
private theorem noGaps
    {a t u c v d w e z f y g x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hc : 0 < c)
    (pt : 0 < t) (pu : 0 < u) (pv : 0 ≤ v) (pd : 0 ≤ d) (pw : 0 ≤ w) (pe : 0 ≤ e)
    (pz : 0 ≤ z) (pf : 0 ≤ f) (py : 0 ≤ y) (pg : 0 ≤ g) (px : 0 ≤ x)
    (fe : f ≤ 1) (ye : y ≤ 1) (xe : x ≤ 1)
    (ht : t = 1-a) (hu : u = 1-a*t) (h3 : v + a*u + c = 1)
    (h4 : w + a*v + c*t + d = 1) (h5 : z + a*w + c*u + d*t + e = 1)
    (dy : d*y = 0) (fw : f*w = 0)
    (r6 : bit (y + a*z + c*v + d*u + e*t + f))
    (r7 : bit (a*y + c*w + d*v + e*u + f*t + g))
    (r8 : bit (x + c*z + d*w + e*v + f*u + g*t))
    (r9 : bit (a*x + c*y + d*z + e*w + f*v + g*u)) :
    y + a*z + c*v + d*u + e*t + f = 1 ∧
    a*y + c*w + d*v + e*u + f*t + g = 1 ∧
    x + c*z + d*w + e*v + f*u + g*t = 1 ∧
    a*x + c*y + d*z + e*w + f*v + g*u = 1 := by

  have tu : t < 1 := by linarith only [ht, ha]
  have uu : u < 1 := by linarith only [hu, mul_pos ha pt]
  have cu : c < 1 := by linarith only [h3, mul_pos ha pu, pv]
  have vu : v < 1 := by linarith only [h3, mul_pos ha pu, hc]
  have wu : w < 1 := by linarith only [h4, mul_pos hc pt, mul_nonneg ha.le pv, pd]
  have du : d < 1 := by linarith only [h4, mul_pos hc pt, mul_nonneg ha.le pv, pw]
  have eu : e < 1 := by
    linarith only [h5, pz, mul_nonneg ha.le pw, mul_pos hc pu, mul_nonneg pd pt.le]
  have dw : 0 < w+d := by
    have h₁ := mul_lt_mul_of_pos_left vu ha
    have h₂ := mul_lt_mul_of_pos_right cu pt
    linarith only [h₁, h₂, h4, ht]
  have h9 : a*x + c*y + d*z + e*w + f*v + g*u = 1 := by
    apply one_of_bit r9
    by_contra! hn
    have hax := mul_nonneg ha.le px
    have hcy := mul_nonneg hc.le py
    have hdz := mul_nonneg pd pz
    have hew := mul_nonneg pe pw
    have hfv := mul_nonneg pf pv
    have hgu := mul_nonneg pg pu.le
    have zero : a*x = 0 ∧ c*y = 0 ∧ d*z = 0 ∧ e*w = 0 ∧ f*v = 0 ∧ g*u = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hn,hax,hcy,hdz,hew,hfv,hgu]
    obtain ⟨ax,cy,dz,ew,fv,gu⟩ := zero
    have xx := (mul_eq_zero.mp ax).resolve_left ha.ne'
    have yy := (mul_eq_zero.mp cy).resolve_left hc.ne'
    have gg := (mul_eq_zero.mp gu).resolve_right pu.ne'
    rw [xx, gg] at r8
    rw [yy, gg] at r7
    rcases pw.eq_or_lt with hw | hw
    · have dp : 0 < d := by linarith only [dw, hw]
      have zz := (mul_eq_zero.mp dz).resolve_left dp.ne'
      rw [← hw, zz] at r8
      rcases pf.eq_or_lt with hf | hf
      · rw [← hf] at r8 r7
        rcases pv.eq_or_lt with hv | hv
        · have ep : 0 < e := by
            rw [← hw, zz] at h5
            rw [← hw, ← hv] at h4
            have h : e = a*(1-c) := by
              have hd : d = 1-c*t := by linarith only [h4]
              rw [hd, hu, ht] at h5
              linarith only [h5]
            rw [h]
            exact mul_pos ha (sub_pos.mpr cu)
          apply impossible ep eu.le pu uu
          simpa only [← hw, ← hv, mul_zero, zero_mul, add_zero, zero_add] using r7
        · rcases pe.eq_or_lt with he | he
          · apply impossible dp du.le hv vu
            simpa only [← hw, ← he, mul_zero, zero_mul, add_zero, zero_add] using r7
          · apply impossible he eu.le hv vu
            simpa only [mul_zero, zero_mul, add_zero, zero_add] using r8
      · have hv := (mul_eq_zero.mp fv).resolve_left hf.ne'
        apply impossible hf fe pu uu
        simpa only [hv, mul_zero, zero_mul, add_zero, zero_add] using r8
    · have ee := (mul_eq_zero.mp ew).resolve_right hw.ne'
      have ff := (mul_eq_zero.mp fw).resolve_right hw.ne'
      rcases pd.eq_or_lt with hd | hd
      · apply impossible hc cu.le hw wu
        simpa only [← hd, ee, ff, mul_zero, zero_mul, add_zero, zero_add] using r7
      · have zz := (mul_eq_zero.mp dz).resolve_left hd.ne'
        apply impossible hd du.le hw wu
        simpa only [zz, ee, ff, mul_zero, zero_mul, add_zero, zero_add] using r8

  have h6 : y + a*z + c*v + d*u + e*t + f = 1 := by
    apply one_of_bit r6
    by_contra! hn
    have ⟨yy,az,cv,du',et,ff⟩ :
        y = 0 ∧ a*z = 0 ∧ c*v = 0 ∧ d*u = 0 ∧ e*t = 0 ∧ f = 0 := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
        linarith only [hn, py, pf, mul_nonneg ha.le pz, mul_nonneg hc.le pv,
          mul_nonneg pd pu.le, mul_nonneg pe pt.le]
    have zz := (mul_eq_zero.mp az).resolve_left ha.ne'
    have vv := (mul_eq_zero.mp cv).resolve_left hc.ne'
    have dd := (mul_eq_zero.mp du').resolve_right pu.ne'
    have ee := (mul_eq_zero.mp et).resolve_right pt.ne'
    simp only [yy, zz, vv, dd, ee, ff, mul_zero, zero_mul, add_zero, zero_add] at h3 h4 h5 r7 r8 h9
    have hh : 0 < w := by linarith only [dw, dd]
    have hg : g = 1-c*w := by
      linarith only [one_of_bit r7 (by positivity)]
    have gp : 0 < g := by linarith only [hg, small cu.le hh wu]
    have hx : x = 1-g*t := by linarith only [one_of_bit r8 (by positivity)]
    have ec : c = 1-a*u := by linarith only [h3]
    have hw : w = 1-c*t := by linarith only [h4]
    have ht' : 0 < 1-a := sub_pos.mpr ha'
    have hpos : 0 < 2*(1-(a*w+c*u))-(1-(a*x+g*u)) := by
      calc
        (0:ℝ) < a*(1-a)^8 + 8*a^2*(1-a)^7 + 20*a^3*(1-a)^6 +
            27*a^4*(1-a)^5 + 18*a^5*(1-a)^4 + 5*a^6*(1-a)^3 +
            2*a^8*(1-a) + a^9 := by positivity
        _ = _ := by rw [hx,hg,hw,ec,hu,ht]; ring
    linarith only [hpos, h5, h9]
  have h7 : a*y + c*w + d*v + e*u + f*t + g = 1 := by
    apply one_of_bit r7
    by_contra! hn
    have ⟨ay,cw,dv,eu',ft,gg⟩ :
        a*y = 0 ∧ c*w = 0 ∧ d*v = 0 ∧ e*u = 0 ∧ f*t = 0 ∧ g = 0 := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
        linarith only [hn, pg, mul_nonneg ha.le py, mul_nonneg hc.le pw, mul_nonneg pd pv,
          mul_nonneg pe pu.le, mul_nonneg pf pt.le]
    have yy := (mul_eq_zero.mp ay).resolve_left ha.ne'
    have ww := (mul_eq_zero.mp cw).resolve_left hc.ne'
    have dp : 0 < d := by linarith only [dw,ww]
    have vv := (mul_eq_zero.mp dv).resolve_left dp.ne'
    have ee := (mul_eq_zero.mp eu').resolve_right pu.ne'
    have ff := (mul_eq_zero.mp ft).resolve_right pt.ne'
    simp only [yy, ww, gg, vv, ee, ff, mul_zero, zero_mul, add_zero, zero_add] at h3 h4 h5 h6 r8 h9
    have zp : 0 < z := by
      rcases pz.eq_or_lt with hz|hz
      · rw [← hz] at h9
        linarith only [h9, mul_le_mul_of_nonneg_left xe ha.le, ha']
      · exact hz
    have hx : x = 1-c*z := by linarith only [one_of_bit r8 (by positivity)]
    have ec : c = 1-a*u := by linarith only [h3]
    have ed : d = 1-c*t := by linarith only [h4]
    have hz : z = a*(1-c) := by rw [ed,hu,ht] at h5; linarith only [h5]
    have ht' : 0 < 1-a := sub_pos.mpr ha'
    have hpos : 0 < (1-(a*x+d*z))-(1-(a*z+d*u)) := by
      calc
        (0:ℝ) < a*(1-a)^6 + 2*a^2*(1-a)^5 + a^3*(1-a)^4 + a^6*(1-a) := by positivity
        _ = _ := by rw [hx,hz,ed,ec,hu,ht]; ring
    linarith only [hpos,h9,h6]
  have h8 : x + c*z + d*w + e*v + f*u + g*t = 1 := by
    apply one_of_bit r8
    by_contra! hn
    have ⟨xx,cz,_,ev,fu,gt⟩ :
        x = 0 ∧ c*z = 0 ∧ d*w = 0 ∧ e*v = 0 ∧ f*u = 0 ∧ g*t = 0 := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
        linarith only [hn, px, mul_nonneg hc.le pz, mul_nonneg pd pw, mul_nonneg pe pv,
          mul_nonneg pf pu.le, mul_nonneg pg pt.le]
    have zz := (mul_eq_zero.mp cz).resolve_left hc.ne'
    have ff := (mul_eq_zero.mp fu).resolve_right pu.ne'
    have gg := (mul_eq_zero.mp gt).resolve_right pt.ne'
    simp only [xx, zz, ff, gg, mul_zero, zero_mul, add_zero, zero_add] at h9
    have yp : 0 < y := by
      have ew : e*w < 1 :=
        (mul_le_mul_of_nonneg_left wu.le pe).trans_lt (by simpa using eu)
      linarith only [h9, ew, mul_le_of_le_one_left py cu.le, py]
    have ep : 0 < e := by
      rcases pe.eq_or_lt with he | he
      · rw [← he] at h9
        linarith only [h9, mul_le_mul_of_nonneg_left ye hc.le, cu]
      · exact he
    have dd := (mul_eq_zero.mp dy).resolve_right yp.ne'
    have vv := (mul_eq_zero.mp ev).resolve_left ep.ne'
    simp only [zz, ff, dd, vv, mul_zero, zero_mul, add_zero, zero_add] at h3 h4 h5 h6
    have ec : c = 1-a*u := by linarith only [h3]
    have hw : w = 1-c*t := by linarith only [h4]
    have he : e = 1-a*w-c*u := by linarith only [h5]
    have hy : y = 1-e*t := by linarith only [h6]
    have ht' : 0 < 1-a := sub_pos.mpr ha'
    have hpos : 0 < 1-(c*y+e*w) := by
      calc
        (0:ℝ) < 3*a*(1-a)^8 + 10*a^2*(1-a)^7 + 20*a^3*(1-a)^6 +
            26*a^4*(1-a)^5 + 32*a^5*(1-a)^4 + 32*a^6*(1-a)^3 +
            24*a^7*(1-a)^2 + 8*a^8*(1-a) + a^9 := by positivity
        _ = _ := by rw [hy,he,hw,ec,hu,ht]; ring
    linarith only [hpos,h9]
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
private theorem excludeQPPP
    {a t u c d e f g x l : ℝ}
    (ha : 0 < a) (ha' : a < 1) (ht : t = 1-a) (h2 : u + a*t = 1) (h3 : a*u + c = 1)
    (h4 : c*t + d = 1) (h5 : c*u + d*t + e = 1) (h6 : d*u + e*t + f = 1)
    (h7 : e*u + f*t + g = 1) (h8 : x + f*u + g*t = 1) (h9 : a*x + g*u = 1)
    (h11 : l + c*x + t = 1) (h12 : a*l + d*x + u ≤ 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ec : c = 1-(a*u) := by linarith only [h3]
  have ed : d = 1-(c*t) := by linarith only [h4]
  have ee : e = 1-(c*u + d*t) := by linarith only [h5]
  have ef : f = 1-(d*u + e*t) := by linarith only [h6]
  have eg : g = 1-(e*u + f*t) := by linarith only [h7]
  have ex : x = 1-(f*u + g*t) := by linarith only [h8]
  have D9 : 1-(a*x + g*u) = 0 := by linarith only [h9]
  have el : l = 1-(c*x + t) := by linarith only [h11]
  have D12 : 0 ≤ 1-(a*l + d*x + u) := by linarith only [h12]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < 3*(1-(a*x+g*u))-(1-(a*l+d*x+u)) := by
    calc
      (0:ℝ) < 3*(1-a)^10 + 20*a*(1-a)^9 + 74*a^2*(1-a)^8 + 172*a^3*(1-a)^7 + 266*a^4*(1-a)^6 +
              277*a^5*(1-a)^5 + 189*a^6*(1-a)^4 + 81*a^7*(1-a)^3 + 20*a^8*(1-a)^2 +
              6*a^9*(1-a) + 2*a^10 := by positivity
      _ = _ := by rw [el, ex, eg, ef, ee, ed, ec, eu, ht]; ring
  rw [D9] at pos
  linarith only [pos, D12]

set_option maxHeartbeats 6000000 in
private theorem excludeQPPQ
    {a t u c d z f g x l : ℝ}
    (ha : 0 < a) (ha' : a < 1) (ht : t = 1-a) (h2 : u + a*t = 1) (h3 : a*u + c = 1)
    (h4 : c*t + d = 1) (h5 : z + c*u + d*t = 1) (h6 : a*z + d*u + f = 1) (h7 : f*t + g = 1)
    (h8 : x + c*z + f*u + g*t = 1) (h9 : a*x + d*z + g*u = 1) (h11 : l + c*x + f*z + t = 1)
    (h12 : a*l + d*x + g*z + u ≤ 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ec : c = 1-(a*u) := by linarith only [h3]
  have ed : d = 1-(c*t) := by linarith only [h4]
  have ez : z = 1-(c*u + d*t) := by linarith only [h5]
  have ef : f = 1-(a*z + d*u) := by linarith only [h6]
  have eg : g = 1-(f*t) := by linarith only [h7]
  have ex : x = 1-(c*z + f*u + g*t) := by linarith only [h8]
  have D9 : 1-(a*x + d*z + g*u) = 0 := by linarith only [h9]
  have el : l = 1-(c*x + f*z + t) := by linarith only [h11]
  have D12 : 0 ≤ 1-(a*l + d*x + g*z + u) := by linarith only [h12]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (1-(a*x+d*z+g*u))-2*(1-(a*l+d*x+g*z+u)) := by
    calc
      (0:ℝ) < (1-a)^10 + 5*a*(1-a)^9 + 13*a^2*(1-a)^8 + 27*a^3*(1-a)^7 + 53*a^4*(1-a)^6 + 97*a^5*(1-a)^5 +
              129*a^6*(1-a)^4 + 120*a^7*(1-a)^3 + 74*a^8*(1-a)^2 + 30*a^9*(1-a) + 7*a^10 := by positivity
      _ = _ := by rw [el, ex, eg, ef, ez, ed, ec, eu, ht]; ring
  rw [D9] at pos
  linarith only [pos, D12]

set_option maxHeartbeats 6000000 in
private theorem excludeQPQP
    {a t u c w e y g x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pg : 0 ≤ g) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : a*u + c = 1) (h4 : w + c*t = 1) (h5 : a*w + c*u + e = 1) (h6 : y + e*t = 1)
    (h7 : a*y + c*w + e*u + g = 1) (h8 : x + g*t = 1) (h9 : a*x + c*y + e*w + g*u = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ec : c = 1-(a*u) := by linarith only [h3]
  have ew : w = 1-(c*t) := by linarith only [h4]
  have ee : e = 1-(a*w + c*u) := by linarith only [h5]
  have ey : y = 1-(e*t) := by linarith only [h6]
  have eg : g = 1-(a*y + c*w + e*u) := by linarith only [h7]
  have D7 : 0 ≤ 1-(a*y + c*w + e*u) := by linarith only [h7, pg]
  have ex : x = 1-(g*t) := by linarith only [h8]
  have D9 : 1-(a*x + c*y + e*w + g*u) = 0 := by linarith only [h9]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < -2*(1-(a*x+c*y+e*w+g*u))-a^2*(1-(a*y+c*w+e*u)) := by
    calc
      (0:ℝ) < 2*(1-a)^9 + 5*a^2*(1-a)^7 + 18*a^3*(1-a)^6 + 56*a^4*(1-a)^5 + 64*a^5*(1-a)^4 +
              44*a^6*(1-a)^3 + 2*a^7*(1-a)^2 := by positivity
      _ = _ := by rw [ex, eg, ey, ee, ew, ec, eu, ht]; ring
  rw [D9] at pos
  linarith only [pos, mul_nonneg (sq_nonneg a) D7]

set_option maxHeartbeats 6000000 in
private theorem excludeQPQQ
    {a t u c w z y g x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pz : 0 ≤ z) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : a*u + c = 1) (h4 : w + c*t = 1) (h5 : z + a*w + c*u = 1) (h6 : y + a*z = 1)
    (h7 : a*y + c*w + g = 1) (h8 : x + c*z + g*t = 1) (h9 : a*x + c*y + g*u = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ec : c = 1-(a*u) := by linarith only [h3]
  have ew : w = 1-(c*t) := by linarith only [h4]
  have ez : z = 1-(a*w + c*u) := by linarith only [h5]
  have D5 : 0 ≤ 1-(a*w + c*u) := by linarith only [h5, pz]
  have ey : y = 1-(a*z) := by linarith only [h6]
  have eg : g = 1-(a*y + c*w) := by linarith only [h7]
  have ex : x = 1-(c*z + g*t) := by linarith only [h8]
  have D9 : 1-(a*x + c*y + g*u) = 0 := by linarith only [h9]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < -(1-(a*x+c*y+g*u))+(-a^4-(1-a)^4)*(1-(a*w+c*u)) := by
    calc
      (0:ℝ) < (1-a)^9 + 2*a*(1-a)^8 + 2*a^2*(1-a)^7 + 4*a^5*(1-a)^4 + 7*a^6*(1-a)^3 + 6*a^7*(1-a)^2 := by positivity
      _ = _ := by rw [ex, eg, ey, ez, ew, ec, eu, ht]; ring
  rw [D9] at pos
  linarith only [pos, mul_nonneg (show 0 ≤ a^4+(1-a)^4 by positivity) D5]

set_option maxHeartbeats 6000000 in
private theorem excludeQPBQ
    {a t u c d w z g x : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pd : 0 < d) (du : d < 1) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : a*u + c = 1) (h4 : w + c*t + d = 1) (h5 : z + a*w + c*u + d*t = 1)
    (h6 : a*z + d*u = 1) (h7 : c*w + g = 1) (h8 : x + c*z + d*w + g*t = 1)
    (h9 : a*x + d*z + g*u = 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ec : c = 1-(a*u) := by linarith only [h3]
  have ew : w = 1-(c*t + d) := by linarith only [h4]
  have ez : z = 1-(a*w + c*u + d*t) := by linarith only [h5]
  have D6 : 1-(a*z + d*u) = 0 := by linarith only [h6]
  have eg : g = 1-(c*w) := by linarith only [h7]
  have ex : x = 1-(c*z + d*w + g*t) := by linarith only [h8]
  have D9 : 1-(a*x + d*z + g*u) = 0 := by linarith only [h9]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have nx : 0 < 1-d := sub_pos.mpr du
  have pos : 0 < (1-(a*z+d*u))-(1-(a*x+d*z+g*u)) := by
    calc
      (0:ℝ) < ((1-a)^8 + 5*a*(1-a)^7 + 13*a^2*(1-a)^6 + 23*a^3*(1-a)^5 + 35*a^4*(1-a)^4 + 40*a^5*(1-a)^3 +
              31*a^6*(1-a)^2 + 12*a^7*(1-a) + 2*a^8)*(1-d)^2 +
            (2*(1-a)^8 + 12*a*(1-a)^7 + 32*a^2*(1-a)^6 + 45*a^3*(1-a)^5 + 40*a^4*(1-a)^4 +
              23*a^5*(1-a)^3 + 13*a^6*(1-a)^2 + 4*a^7*(1-a) + a^8)*d*(1-d) +
            (2*a*(1-a)^7 + 12*a^2*(1-a)^6 + 29*a^3*(1-a)^5 + 40*a^4*(1-a)^4 + 32*a^5*(1-a)^3 +
              17*a^6*(1-a)^2 + 5*a^7*(1-a) + a^8)*d^2 := by positivity
      _ = _ := by rw [ex, eg, ez, ew, ec, eu, ht]; ring
  rw [D6, D9] at pos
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
private theorem excludeQBQP
    {a t u c v w e y x l : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pc : 0 < c) (pv : 0 < v) (ht : t = 1-a) (h2 : u + a*t = 1)
    (h3 : v + a*u + c = 1) (h4 : w + a*v + c*t = 1) (h5 : a*w + c*u + e = 1)
    (h6 : y + c*v + e*t = 1) (h7 : a*y + c*w + e*u = 1) (h8 : x + e*v = 1)
    (h9 : a*x + c*y + e*w = 1) (h11 : l + c*x + e*y + t = 1) (h12 : a*l + u ≤ 1) : False := by
  have eu : u = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(a*u + c) := by linarith only [h3]
  obtain ⟨U, pU, nU, ec⟩ := ratio pc pv (show c + v =
      1-(a*u) by linarith only [h3])
  have ew : w = 1-(a*v + c*t) := by linarith only [h4]
  have ee : e = 1-(a*w + c*u) := by linarith only [h5]
  have ey : y = 1-(c*v + e*t) := by linarith only [h6]
  have D7 : 1-(a*y + c*w + e*u) = 0 := by linarith only [h7]
  have ex : x = 1-(e*v) := by linarith only [h8]
  have D9 : 1-(a*x + c*y + e*w) = 0 := by linarith only [h9]
  have el : l = 1-(c*x + e*y + t) := by linarith only [h11]
  have D12 : 0 ≤ 1-(a*l + u) := by linarith only [h12]
  rcases le_or_gt (3*a) 2 with low | high
  · have L : 0 ≤ 2-3*a := sub_nonneg.mpr low
    have pos : 0 < 10077696*((3-2*U)*(1-(a*y+c*w+e*u))-U*(1-(a*x+c*y+e*w))) := by
      calc
        (0:ℝ) < (78732*(3*a)*(2-3*a)^8 + 498636*(3*a)^2*(2-3*a)^7 + 1373436*(3*a)^3*(2-3*a)^6 +
                2119932*(3*a)^4*(2-3*a)^5 + 1978020*(3*a)^5*(2-3*a)^4 +
                1117476*(3*a)^6*(2-3*a)^3 + 355860*(3*a)^7*(2-3*a)^2 + 51732*(3*a)^8*(2-3*a) +
                1728*(3*a)^9)*(1-U)^4 +
              (157464*(3*a)*(2-3*a)^8 + 1102248*(3*a)^2*(2-3*a)^7 + 3260088*(3*a)^3*(2-3*a)^6 +
                5316840*(3*a)^4*(2-3*a)^5 + 5197608*(3*a)^5*(2-3*a)^4 +
                3070008*(3*a)^6*(2-3*a)^3 + 1031976*(3*a)^7*(2-3*a)^2 + 167736*(3*a)^8*(2-3*a) +
                8672*(3*a)^9)*U*(1-U)^3 +
              (19683*(2-3*a)^9 + 190269*(3*a)*(2-3*a)^8 + 971028*(3*a)^2*(2-3*a)^7 +
                2691468*(3*a)^3*(2-3*a)^6 + 4313250*(3*a)^4*(2-3*a)^5 +
                4170366*(3*a)^5*(2-3*a)^4 + 2426868*(3*a)^6*(2-3*a)^3 +
                806508*(3*a)^7*(2-3*a)^2 + 133491*(3*a)^8*(2-3*a) + 7757*(3*a)^9)*U^2*(1-U)^2 +
              (19683*(2-3*a)^9 + 59049*(3*a)*(2-3*a)^8 + 131220*(3*a)^2*(2-3*a)^7 +
                335340*(3*a)^3*(2-3*a)^6 + 596322*(3*a)^4*(2-3*a)^5 + 605718*(3*a)^5*(2-3*a)^4 +
                334260*(3*a)^6*(2-3*a)^3 + 93996*(3*a)^7*(2-3*a)^2 + 11379*(3*a)^8*(2-3*a) +
                297*(3*a)^9)*U^3*(1-U) +
              (19683*(2-3*a)^9 + 85293*(3*a)*(2-3*a)^8 + 209952*(3*a)^2*(2-3*a)^7 +
                390744*(3*a)^3*(2-3*a)^6 + 554526*(3*a)^4*(2-3*a)^5 + 543834*(3*a)^5*(2-3*a)^4 +
                338904*(3*a)^6*(2-3*a)^3 + 122256*(3*a)^7*(2-3*a)^2 + 22791*(3*a)^8*(2-3*a) +
                1681*(3*a)^9)*U^4 := by positivity
        _ = _ := by rw [ex, ey, ee, ew, ev, ec, eu, ht]; ring
    rw [D7, D9] at pos
    linarith only [pos]
  · have A : 0 < 3*a-2 := sub_pos.mpr high
    have B : 0 < 3-3*a := by linarith only [ha']
    rcases le_or_gt (4*U) 1 with smallU | largeU
    · have C : 0 ≤ 1-4*U := sub_nonneg.mpr smallU
      have pos : 0 < 34012224*((5*a-2)*(1-(a*y+c*w+e*u))+(1-(a*x+c*y+e*w))-(1-(a*l+u))) := by
        calc
          (0:ℝ) < (3411584*(3-3*a)^12 + 33736896*(3*a-2)*(3-3*a)^11 + 138546432*(3*a-2)^2*(3-3*a)^10 +
                  296291520*(3*a-2)^3*(3-3*a)^9 + 327400704*(3*a-2)^4*(3-3*a)^8 +
                  155520000*(3*a-2)^5*(3-3*a)^7 + 152238528*(3*a-2)^6*(3-3*a)^6 +
                  678984768*(3*a-2)^7*(3-3*a)^5 + 1318918464*(3*a-2)^8*(3-3*a)^4 +
                  1342852992*(3*a-2)^9*(3-3*a)^3 + 782281152*(3*a-2)^10*(3-3*a)^2 +
                  249422976*(3*a-2)^11*(3-3*a) + 34012224*(3*a-2)^12)*(1-4*U)^3 +
                (7633504*(3-3*a)^12 + 76090944*(3*a-2)*(3-3*a)^11 + 318626352*(3*a-2)^2*(3-3*a)^10 +
                  725772528*(3*a-2)^3*(3-3*a)^9 + 1019009808*(3*a-2)^4*(3-3*a)^8 +
                  1217305584*(3*a-2)^5*(3-3*a)^7 + 2150176752*(3*a-2)^6*(3-3*a)^6 +
                  4141618128*(3*a-2)^7*(3-3*a)^5 + 5597635248*(3*a-2)^8*(3-3*a)^4 +
                  4831310448*(3*a-2)^9*(3-3*a)^3 + 2573591616*(3*a-2)^10*(3-3*a)^2 +
                  776612448*(3*a-2)^11*(3-3*a) + 102036672*(3*a-2)^12)*(4*U)*(1-4*U)^2 +
                (4374508*(3-3*a)^12 + 43159500*(3*a-2)*(3-3*a)^11 + 180198396*(3*a-2)^2*(3-3*a)^10 +
                  433816668*(3*a-2)^3*(3-3*a)^9 + 795713544*(3*a-2)^4*(3-3*a)^8 +
                  1612807524*(3*a-2)^5*(3-3*a)^7 + 3512047896*(3*a-2)^6*(3-3*a)^6 +
                  6038184528*(3*a-2)^7*(3-3*a)^5 + 7154954208*(3*a-2)^8*(3-3*a)^4 +
                  5614851312*(3*a-2)^9*(3-3*a)^3 + 2798450208*(3*a-2)^10*(3-3*a)^2 +
                  804955968*(3*a-2)^11*(3-3*a) + 102036672*(3*a-2)^12)*(4*U)^2*(1-4*U) +
                (172361*(3-3*a)^12 + 1093935*(3*a-2)*(3-3*a)^11 + 1862595*(3*a-2)^2*(3-3*a)^10 +
                  10240641*(3*a-2)^3*(3-3*a)^9 + 116627364*(3*a-2)^4*(3-3*a)^8 +
                  568423170*(3*a-2)^5*(3-3*a)^7 + 1530039780*(3*a-2)^6*(3-3*a)^6 +
                  2584850292*(3*a-2)^7*(3-3*a)^5 + 2879386704*(3*a-2)^8*(3-3*a)^4 +
                  2126866248*(3*a-2)^9*(3-3*a)^3 + 1007139744*(3*a-2)^10*(3-3*a)^2 +
                  277766496*(3*a-2)^11*(3-3*a) + 34012224*(3*a-2)^12)*(4*U)^3 := by positivity
          _ = _ := by rw [el, ex, ey, ee, ew, ev, ec, eu, ht]; ring
      rw [D7, D9] at pos
      linarith only [pos, D12]
    · have C : 0 < 4*U-1 := sub_pos.mpr largeU
      have D : 0 < 4-4*U := by linarith only [nU]
      have pos : 0 < 102036672*((2-2*a)*(1-(a*y+c*w+e*u))-a*(1-(a*x+c*y+e*w))) := by
        calc
          (0:ℝ) < (18842*(3-3*a)^10 + 6111*(3*a-2)*(3-3*a)^9 + 123930*(3*a-2)^2*(3-3*a)^8 +
                  3060126*(3*a-2)^3*(3-3*a)^7 + 14071320*(3*a-2)^4*(3-3*a)^6 +
                  30860028*(3*a-2)^5*(3-3*a)^5 + 38380392*(3*a-2)^6*(3-3*a)^4 +
                  27906120*(3*a-2)^7*(3-3*a)^3 + 11127456*(3*a-2)^8*(3-3*a)^2 +
                  1889568*(3*a-2)^9*(3-3*a))*(4-4*U)^3 +
                (721320*(3-3*a)^10 + 6932016*(3*a-2)*(3-3*a)^9 + 31148496*(3*a-2)^2*(3-3*a)^8 +
                  85563216*(3*a-2)^3*(3-3*a)^7 + 156666960*(3*a-2)^4*(3-3*a)^6 +
                  195628608*(3*a-2)^5*(3-3*a)^5 + 164462400*(3*a-2)^6*(3-3*a)^4 +
                  88809696*(3*a-2)^7*(3-3*a)^3 + 27713664*(3*a-2)^8*(3-3*a)^2 +
                  3779136*(3*a-2)^9*(3-3*a))*(4*U-1)*(4-4*U)^2 +
                (799008*(3-3*a)^10 + 8101584*(3*a-2)*(3-3*a)^9 + 37281600*(3*a-2)^2*(3-3*a)^8 +
                  101125584*(3*a-2)^3*(3-3*a)^7 + 176344128*(3*a-2)^4*(3-3*a)^6 +
                  202930272*(3*a-2)^5*(3-3*a)^5 + 152425152*(3*a-2)^6*(3-3*a)^4 +
                  71068752*(3*a-2)^7*(3-3*a)^3 + 18265824*(3*a-2)^8*(3-3*a)^2 +
                  1889568*(3*a-2)^9*(3-3*a))*(4*U-1)^2*(4-4*U) +
                (215168*(3-3*a)^10 + 2174976*(3*a-2)*(3-3*a)^9 + 9877248*(3*a-2)^2*(3-3*a)^8 +
                  25937280*(3*a-2)^3*(3-3*a)^7 + 42653952*(3*a-2)^4*(3-3*a)^6 +
                  44696448*(3*a-2)^5*(3-3*a)^5 + 29020032*(3*a-2)^6*(3-3*a)^4 +
                  10637568*(3*a-2)^7*(3-3*a)^3 + 1679616*(3*a-2)^8*(3-3*a)^2)*(4*U-1)^3 := by positivity
          _ = _ := by rw [ex, ey, ee, ew, ev, ec, eu, ht]; ring
      rw [D7, D9] at pos
      linarith only [pos]

/- The fourth slot fixes which side of the sixth slot must vanish.
   The last three cases also exploit the zeros at both ends of that pair. -/
set_option maxHeartbeats 2400000 in
private theorem classify
    {a t u c v d w e z f y g x l : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hc : 0 < c)
    (pt : 0 < t) (pu : 0 < u) (pv : 0 ≤ v) (pd : 0 ≤ d) (pw : 0 ≤ w) (pe : 0 ≤ e)
    (pz : 0 ≤ z) (pf : 0 ≤ f) (py : 0 ≤ y) (pg : 0 ≤ g) (px : 0 ≤ x)
    (fe : f ≤ 1) (ye : y ≤ 1) (xe : x ≤ 1)
    (ht : t = 1-a) (hu : u = 1-a*t) (h3 : v + a*u + c = 1)
    (r4 : bit (w + a*v + c*t + d)) (r5 : bit (z + a*w + c*u + d*t + e))
    (dy : d*y = 0) (ez : e*z = 0) (fw : f*w = 0) (gv : g*v = 0)
    (r6 : bit (y + a*z + c*v + d*u + e*t + f))
    (r7 : bit (a*y + c*w + d*v + e*u + f*t + g))
    (r8 : bit (x + c*z + d*w + e*v + f*u + g*t))
    (r9 : bit (a*x + c*y + d*z + e*w + f*v + g*u))
    (h11 : l + c*x + e*y + f*z + g*w + t = 1)
    (h12 : a*l + d*x + f*y + g*z + u ≤ 1) : False := by
  have h2 : u + a*t = 1 := by linarith only [hu]
  have h4 := one_of_bit r4 (by positivity)
  have h5 := one_of_bit r5 (by positivity)
  obtain ⟨h6,h7,h8,h9⟩ := noGaps ha ha' hc pt pu pv pd pw pe pz pf py pg px
    fe ye xe ht hu h3 h4 h5 dy fw r6 r7 r8 r9
  have cu : c < 1 := by linarith only [h3, mul_pos ha pu, pv]
  have vu : v < 1 := by linarith only [h3, mul_pos ha pu, hc]
  have wu : w < 1 := by linarith only [h4, mul_pos hc pt, mul_nonneg ha.le pv, pd]
  have du : d < 1 := by linarith only [h4, mul_pos hc pt, mul_nonneg ha.le pv, pw]
  have dw : 0 < w+d := by
    linarith only [mul_lt_mul_of_pos_left vu ha, mul_lt_mul_of_pos_right cu pt, h4, ht]
  rcases pw.eq_or_lt with hw | hw
  · have dp : 0 < d := by linarith only [dw, hw]
    have yy := (mul_eq_zero.mp dy).resolve_left dp.ne'
    rcases pv.eq_or_lt with hv | hv
    · rcases mul_eq_zero.mp ez with he | hz
      · simp only [← hw, yy, ← hv, he, zero_mul, mul_zero, zero_add, add_zero] at h3 h4 h5 h6 h7 h8 h9 h11 h12
        exact excludeQPPQ ha ha' ht h2 h3 h4 h5 h6 h7 h8 h9 h11 h12
      · simp only [← hw, yy, ← hv, hz, mul_zero, zero_add, add_zero] at h3 h4 h5 h6 h7 h8 h9 h11 h12
        exact excludeQPPP ha ha' ht h2 h3 h4 h5 h6 h7 h8 h9 h11 h12
    · have gg := (mul_eq_zero.mp gv).resolve_right hv.ne'
      rcases mul_eq_zero.mp ez with he | hz
      · simp only [← hw, yy, gg, he, zero_mul, mul_zero, zero_add, add_zero] at h4 h5 h6 h7
        exact excludeQBPQ ha ha' hc cu ht h2 h3 h4 h5 h6 h7
      · simp only [← hw, yy, gg, hz, mul_zero, zero_add, add_zero] at h4 h5 h6 h7
        exact excludeQBPP ha ha' hc cu ht h2 h3 h4 h5 h6 h7
  · have ff := (mul_eq_zero.mp fw).resolve_right hw.ne'
    rcases pd.eq_or_lt with hd | hd
    · rcases pv.eq_or_lt with hv | hv
      · rcases mul_eq_zero.mp ez with he | hz
        · simp only [← hd, ff, ← hv, he, zero_mul, mul_zero, zero_add, add_zero] at h3 h4 h5 h6 h7 h8 h9
          exact excludeQPQQ ha ha' pz ht h2 h3 h4 h5 h6 h7 h8 h9
        · simp only [← hd, ff, ← hv, hz, zero_mul, mul_zero, zero_add, add_zero] at h3 h4 h5 h6 h7 h8 h9
          exact excludeQPQP ha ha' pg ht h2 h3 h4 h5 h6 h7 h8 h9
      · have gg := (mul_eq_zero.mp gv).resolve_right hv.ne'
        rcases mul_eq_zero.mp ez with he | hz
        · simp only [← hd, ff, gg, he, zero_mul, add_zero] at h4 h5 h6 h7 h8 h9
          exact excludeQBQQ ha ha' hc hv ht h2 h3 h4 h5 h6 h7 h8 h9
        · simp only [← hd, ff, gg, hz, zero_mul, mul_zero, zero_add, add_zero] at h4 h5 h6 h7 h8 h9 h11 h12
          exact excludeQBQP ha ha' hc hv ht h2 h3 h4 h5 h6 h7 h8 h9 h11 h12
    · have yy := (mul_eq_zero.mp dy).resolve_left hd.ne'
      rcases mul_eq_zero.mp ez with he | hz
      · rcases pv.eq_or_lt with hv | hv
        · simp only [← hv, ff, yy, he, mul_zero, zero_mul, zero_add, add_zero] at h3 h4 h5 h6 h7 h8 h9
          exact excludeQPBQ ha ha' hd du ht h2 h3 h4 h5 h6 h7 h8 h9
        · have gg := (mul_eq_zero.mp gv).resolve_right hv.ne'
          simp only [ff, yy, he, gg, mul_zero, zero_mul, zero_add, add_zero] at h7
          linarith only [h7, h3, mul_pos ha pu, mul_le_of_le_one_right hc.le wu.le,
            mul_le_of_le_one_left hv.le du.le]
      · simp only [ff, yy, hz, mul_zero, zero_add, add_zero] at h5 h6
        have ed : d = 1-w-a*v-c*t := by linarith only [h4]
        have ee : e = 1-a*w-c*u-d*t := by linarith only [h5]
        have ev : v = 1-a*u-c := by linarith only [h3]
        have id6 : 1-(c*v+d*u+e*t) = a*(1+t)*w+a^2*v+c^2 := by
          rw [ee,ed,ev,hu,ht]
          ring
        have pos : 0 < a*(1+t)*w+a^2*v+c^2 := by positivity
        linarith only [h6, id6, pos]

end PairedCoefficients

open PairedCoefficients

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro P Q mon monQ hp hq p0 q0 deg r ha ha' p2 hc
  have p10 : P.coeff 10 = 1 := by rw [← deg]; exact mon.coeff_natDegree
  have p11 : P.coeff 11 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p12 : P.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have kill := orthogonal hp hq p10 q0 (atMost (r 10))
  have e1 := r 1
  have e2 := r 2
  have e3 := r 3
  simp only [c1, c2, c3, p0, q0, p2, one_mul, mul_one, zero_mul, add_zero] at e1 e2 e3
  have t : Q.coeff 1 = 1-P.coeff 1 := by
    linarith only [one_of_bit e1 (add_pos_of_nonneg_of_pos (hq _) ha)]
  have pt : 0 < Q.coeff 1 := by linarith only [t, ha']
  have u : Q.coeff 2 = 1-P.coeff 1*Q.coeff 1 := by
    linarith only [one_of_bit e2 (add_pos_of_nonneg_of_pos (hq _) (mul_pos ha pt))]
  have pu : 0 < Q.coeff 2 := by
    linarith only [u, ha', mul_lt_mul_of_pos_left (show Q.coeff 1 < 1 by linarith only [t, ha]) ha]
  have h3 := one_of_bit e3 (add_pos_of_nonneg_of_pos
    (add_nonneg (hq _) (mul_nonneg ha.le pu.le)) hc)
  have p9 := (mul_eq_zero.mp (kill 9 1 rfl (by decide))).resolve_right pt.ne'
  have p8 := (mul_eq_zero.mp (kill 8 2 rfl (by decide))).resolve_right pu.ne'
  have q7 := (mul_eq_zero.mp (kill 3 7 rfl (by decide))).resolve_left hc.ne'
  have q9 := (mul_eq_zero.mp (kill 1 9 rfl (by decide))).resolve_left ha.ne'
  have q10 := (mul_eq_zero.mp (kill 0 10 rfl (by decide))).resolve_left (by rw [p0]; exact one_ne_zero)
  have pb := coeff_le_one monQ hp hq r
  have qb := coeff_le_one mon hq hp (by rwa [mul_comm])
  have h4 := r 4
  have h5 := r 5
  have h6 := r 6
  have h7 := r 7
  have h8 := r 8
  have h9 := r 9
  have h11 := r 11
  have h12 := atMost (r 12)
  simp only [c4, c5, c6, c7, c8, c9, c11, p0, q0, p2, q7, p8, p9, q9, q10,
    p10, p11, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at h4 h5 h6 h7 h8 h9 h11
  simp only [coeffTwelve, p0, p2, q7, p8, p9, q9, p10, p11, p12, one_mul,
    mul_zero, zero_mul, add_zero] at h12
  have rr11 := one_of_bit h11 (add_pos_of_nonneg_of_pos
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hq _) (mul_nonneg (hp _) (hq _)))
      (mul_nonneg (hp _) (hq _))) (mul_nonneg (hp _) (hq _))) (mul_nonneg (hp _) (hq _))) pt)
  exact classify ha ha' hc pt pu (hq 3) (hp 4) (hq 4) (hp 5) (hq 5) (hp 6) (hq 6)
    (hp 7) (hq 8) (pb 6) (qb 6) (qb 8) t u h3 h4 h5 (kill 4 6 rfl (by decide))
    (kill 5 5 rfl (by decide)) (kill 6 4 rfl (by decide)) (kill 7 3 rfl (by decide))
    h6 h7 h8 h9 rr11 (by linarith only [h12, hq 12])
