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

/- Both entries at slot 2 are positive. Since v is positive and c=0,
   complementary vanishing gives g=i=x=0. -/
set_option maxHeartbeats 1800000 in
private lemma filled
    {a t b u v d w e z f y j : ℝ}
    (ha : 0 < a) (pt : 0 < t) (pb : 0 < b) (pu : 0 < u) (pv : 0 < v)
    (pd : 0 ≤ d) (pw : 0 ≤ w) (pe : 0 ≤ e) (pz : 0 ≤ z) (pf : 0 ≤ f)
    (py : 0 ≤ y) (pj : 0 ≤ j) (ye : y ≤ 1)
    (bu : b < 1) (uu : u < 1) (vu : v < 1) (du : d < 1) (wu : w < 1)
    (eu : e < 1) (zu : z < 1) (dw : 0 < w+d) (dy : d*y = 0) (fw : f*w = 0)
    (r6 : bit (y + a*z + b*w + d*u + e*t + f))
    (r7 : bit (j + a*y + b*z + d*v + e*u + f*t))
    (r8 : bit (a*j + b*y + d*w + e*v + f*u))
    (r9 : bit (b*j + d*z + e*w + f*v)) :
    y + a*z + b*w + d*u + e*t + f = 1 ∧
    j + a*y + b*z + d*v + e*u + f*t = 1 ∧
    a*j + b*y + d*w + e*v + f*u = 1 ∧
    b*j + d*z + e*w + f*v = 1 := by
  have h6 := one_of_bit r6 (by
    rcases pd.eq_or_lt with h | h
    · have : 0 < w := by linarith only [h,dw]
      positivity
    · positivity)
  have h7 : j + a*y + b*z + d*v + e*u + f*t = 1 := by
    apply one_of_bit r7
    rcases pd.eq_or_lt with hd | hd
    · have hw : 0 < w := by linarith only [hd,dw]
      have ff := (mul_eq_zero.mp fw).resolve_right hw.ne'
      rw [← hd,ff] at h6
      have : 0 < y ∨ 0 < z ∨ 0 < e := by
        by_contra! hn
        have yy := le_antisymm hn.1 py
        have zz := le_antisymm hn.2.1 pz
        have ee := le_antisymm hn.2.2 pe
        rw [yy,zz,ee] at h6
        linarith only [h6, small bu.le hw wu]
      rcases this with h|h|h <;> positivity
    · positivity
  have h8 : a*j + b*y + d*w + e*v + f*u = 1 := by
    apply one_of_bit r8
    by_contra! hn
    have ⟨aj,by',dw',ev,fu⟩ : a*j = 0 ∧ b*y = 0 ∧ d*w = 0 ∧ e*v = 0 ∧ f*u = 0 := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hn,mul_nonneg ha.le pj,mul_nonneg pb.le py,
        mul_nonneg pd pw,mul_nonneg pe pv.le,mul_nonneg pf pu.le]
    have jj := (mul_eq_zero.mp aj).resolve_left ha.ne'
    have yy := (mul_eq_zero.mp by').resolve_left pb.ne'
    have ee := (mul_eq_zero.mp ev).resolve_right pv.ne'
    have ff := (mul_eq_zero.mp fu).resolve_right pu.ne'
    rcases mul_eq_zero.mp dw' with dd | ww
    · rw [jj,yy,ee,ff,dd] at h7
      linarith only [h7,mul_le_of_le_one_left pz bu.le,zu]
    · have dp : 0 < d := by linarith only [dw,ww]
      rcases pz.eq_or_lt with hz | hz
      · rw [yy,← hz,ww,ee,ff] at h6
        linarith only [h6,small du.le pu uu]
      · apply impossible dp du.le hz zu
        simpa only [jj,ee,ff,zero_mul,mul_zero,add_zero,zero_add] using r9
  have h9 : b*j + d*z + e*w + f*v = 1 := by
    apply one_of_bit r9
    by_contra! hn
    have ⟨bj,dz,ew,fv⟩ : b*j = 0 ∧ d*z = 0 ∧ e*w = 0 ∧ f*v = 0 := by
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hn,mul_nonneg pb.le pj,mul_nonneg pd pz,
        mul_nonneg pe pw,mul_nonneg pf pv.le]
    have jj := (mul_eq_zero.mp bj).resolve_left pb.ne'
    have ff := (mul_eq_zero.mp fv).resolve_right pv.ne'
    rw [jj,ff] at h8
    rcases pw.eq_or_lt with hw | hw
    · have dp : 0 < d := by linarith only [dw,hw]
      have yy := (mul_eq_zero.mp dy).resolve_left dp.ne'
      rw [← hw,yy] at h8
      linarith only [h8,small eu.le pv vu]
    · have ee := (mul_eq_zero.mp ew).resolve_right hw.ne'
      rw [ee] at h8
      rcases pd.eq_or_lt with hd | hd
      · rw [← hd] at h8
        linarith only [h8,mul_le_of_le_one_right pb.le ye,bu]
      · have yy := (mul_eq_zero.mp dy).resolve_left hd.ne'
        rw [yy] at h8
        linarith only [h8,small du.le hw wu]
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
private theorem excludePQQP
    {a t b v w e y j i l m o : ℝ}
    (ha : 0 < a) (ha' : a < 1) (ht : t = 1-a) (h2 : a*t + b = 1) (h3 : v + b*t = 1)
    (h4 : w + a*v = 1) (h5 : a*w + b*v + e = 1) (h6 : y + b*w + e*t = 1) (h7 : j + a*y = 1)
    (h8 : a*j + b*y + e*v + i = 1) (h9 : b*j + e*w + i*t = 1) (h11 : l + e*y + i*v + t = 1)
    (h12 : m + a*l + e*j + i*w = 1) (h13 : o + a*m + b*l + v = 1)
    (h14 : a*o + b*m + i*y + w ≤ 1) : False := by
  have eb : b = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(b*t) := by linarith only [h3]
  have ew : w = 1-(a*v) := by linarith only [h4]
  have ee : e = 1-(a*w + b*v) := by linarith only [h5]
  have ey : y = 1-(b*w + e*t) := by linarith only [h6]
  have ej : j = 1-(a*y) := by linarith only [h7]
  have ei : i = 1-(a*j + b*y + e*v) := by linarith only [h8]
  have D9 : 1-(b*j + e*w + i*t) = 0 := by linarith only [h9]
  have el : l = 1-(e*y + i*v + t) := by linarith only [h11]
  have em : m = 1-(a*l + e*j + i*w) := by linarith only [h12]
  have eo : o = 1-(a*m + b*l + v) := by linarith only [h13]
  have D14 : 0 ≤ 1-(a*o + b*m + i*y + w) := by linarith only [h14]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (3*a^2-2*(1-a)^2)*(1-(b*j+e*w+i*t))-(1-(a*o+b*m+i*y+w)) := by
    calc
      (0:ℝ) < 2*(1-a)^13 + 17*a*(1-a)^12 + 73*a^2*(1-a)^11 + 172*a^3*(1-a)^10 + 255*a^4*(1-a)^9 +
              258*a^5*(1-a)^8 + 192*a^6*(1-a)^7 + 127*a^7*(1-a)^6 + 89*a^8*(1-a)^5 +
              61*a^9*(1-a)^4 + 33*a^10*(1-a)^3 + 13*a^11*(1-a)^2 + 4*a^12*(1-a) + a^13 := by positivity
      _ = _ := by rw [eo, em, el, ei, ej, ey, ee, ew, ev, eb, ht]; ring
  rw [D9] at pos
  linarith only [pos, D14]

set_option maxHeartbeats 6000000 in
private theorem excludePQQQ
    {a t b v w z y j i : ℝ}
    (ha : 0 < a) (ha' : a < 1) (ht : t = 1-a) (h2 : a*t + b = 1) (h3 : v + b*t = 1)
    (h4 : w + a*v = 1) (h5 : z + a*w + b*v = 1) (h6 : y + a*z + b*w = 1)
    (h7 : j + a*y + b*z = 1) (h8 : a*j + b*y + i = 1) (h9 : b*j + i*t = 1) (h11 : i*v + t ≤ 1) : False := by
  have eb : b = 1-(a*t) := by linarith only [h2]
  have ev : v = 1-(b*t) := by linarith only [h3]
  have ew : w = 1-(a*v) := by linarith only [h4]
  have ez : z = 1-(a*w + b*v) := by linarith only [h5]
  have ey : y = 1-(a*z + b*w) := by linarith only [h6]
  have ej : j = 1-(a*y + b*z) := by linarith only [h7]
  have ei : i = 1-(a*j + b*y) := by linarith only [h8]
  have D9 : 1-(b*j + i*t) = 0 := by linarith only [h9]
  have D11 : 0 ≤ 1-(i*v + t) := by linarith only [h11]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (4*a+1)*(1-(b*j+i*t))-3*(1-(i*v+t)) := by
    calc
      (0:ℝ) < 2*a^2*(1-a)^8 + 5*a^3*(1-a)^7 + 23*a^4*(1-a)^6 + 37*a^5*(1-a)^5 + 41*a^6*(1-a)^4 +
              24*a^7*(1-a)^3 + 12*a^8*(1-a)^2 + 4*a^9*(1-a) + 2*a^10 := by positivity
      _ = _ := by rw [ei, ej, ey, ez, ew, ev, eb, ht]; ring
  rw [D9] at pos
  linarith only [pos, D11]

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
private theorem excludeBQPP
    {a t b u v d e f j l : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pb : 0 < b) (pu : 0 < u) (ht : t = 1-a) (h2 : u + a*t + b = 1)
    (h3 : v + a*u + b*t = 1) (h4 : a*v + b*u + d = 1) (h5 : b*v + d*t + e = 1)
    (h6 : d*u + e*t + f = 1) (h7 : j + d*v + e*u + f*t = 1) (h8 : a*j + e*v + f*u = 1)
    (h11 : l + d*j + t = 1) (h12 : a*l + e*j + u ≤ 1) : False := by
  have eu : u = 1-(a*t + b) := by linarith only [h2]
  obtain ⟨U, pU, nU, eb⟩ := ratio pb pu (show b + u =
      1-(a*t) by linarith only [h2])
  have ev : v = 1-(a*u + b*t) := by linarith only [h3]
  have ed : d = 1-(a*v + b*u) := by linarith only [h4]
  have ee : e = 1-(b*v + d*t) := by linarith only [h5]
  have ef : f = 1-(d*u + e*t) := by linarith only [h6]
  have ej : j = 1-(d*v + e*u + f*t) := by linarith only [h7]
  have D8 : 1-(a*j + e*v + f*u) = 0 := by linarith only [h8]
  have el : l = 1-(d*j + t) := by linarith only [h11]
  have D12 : 0 ≤ 1-(a*l + e*j + u) := by linarith only [h12]
  have at' : 0 < 1-a := sub_pos.mpr ha'
  have pos : 0 < (2-U)*(1-(a*j+e*v+f*u))-(1-(a*l+e*j+u)) := by
    calc
      (0:ℝ) < (2*(1-a)^12 + 19*a*(1-a)^11 + 85*a^2*(1-a)^10 + 237*a^3*(1-a)^9 + 463*a^4*(1-a)^8 +
              678*a^5*(1-a)^7 + 776*a^6*(1-a)^6 + 706*a^7*(1-a)^5 + 504*a^8*(1-a)^4 +
              271*a^9*(1-a)^3 + 103*a^10*(1-a)^2 + 25*a^11*(1-a) + 3*a^12)*(1-U)^5 +
            (4*(1-a)^12 + 46*a*(1-a)^11 + 224*a^2*(1-a)^10 + 636*a^3*(1-a)^9 + 1203*a^4*(1-a)^8 +
              1642*a^5*(1-a)^7 + 1721*a^6*(1-a)^6 + 1444*a^7*(1-a)^5 + 970*a^8*(1-a)^4 +
              498*a^9*(1-a)^3 + 181*a^10*(1-a)^2 + 42*a^11*(1-a) + 5*a^12)*U*(1-U)^4 +
            (6*(1-a)^12 + 70*a*(1-a)^11 + 348*a^2*(1-a)^10 + 992*a^3*(1-a)^9 + 1829*a^4*(1-a)^8 +
              2347*a^5*(1-a)^7 + 2229*a^6*(1-a)^6 + 1647*a^7*(1-a)^5 + 961*a^8*(1-a)^4 +
              421*a^9*(1-a)^3 + 122*a^10*(1-a)^2 + 18*a^11*(1-a))*U^2*(1-U)^3 +
            (4*(1-a)^12 + 47*a*(1-a)^11 + 244*a^2*(1-a)^10 + 716*a^3*(1-a)^9 + 1315*a^4*(1-a)^8 +
              1631*a^5*(1-a)^7 + 1460*a^6*(1-a)^6 + 1007*a^7*(1-a)^5 + 559*a^8*(1-a)^4 +
              242*a^9*(1-a)^3 + 74*a^10*(1-a)^2 + 13*a^11*(1-a) + a^12)*U^3*(1-U)^2 +
            ((1-a)^12 + 12*a*(1-a)^11 + 72*a^2*(1-a)^10 + 221*a^3*(1-a)^9 + 389*a^4*(1-a)^8 +
              426*a^5*(1-a)^7 + 299*a^6*(1-a)^6 + 140*a^7*(1-a)^5 + 46*a^8*(1-a)^4 +
              12*a^9*(1-a)^3 + 2*a^10*(1-a)^2)*U^4*(1-U) +
            (9*a^2*(1-a)^10 + 34*a^3*(1-a)^9 + 63*a^4*(1-a)^8 + 66*a^5*(1-a)^7 + 41*a^6*(1-a)^6 +
              14*a^7*(1-a)^5 + 2*a^8*(1-a)^4)*U^5 := by positivity
      _ = _ := by rw [el, ej, ef, ee, ed, ev, eu, eb, ht]; ring
  rw [D8] at pos
  linarith only [pos, D12]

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

set_option maxHeartbeats 3200000 in
private theorem classify
    {a t b u v d w e z f y j i l m o : ℝ}
    (ha : 0 < a) (ha' : a < 1) (pt : 0 < t) (pb : 0 < b)
    (pu : 0 ≤ u) (pv : 0 < v) (pd : 0 ≤ d) (pw : 0 ≤ w)
    (pe : 0 ≤ e) (pz : 0 ≤ z) (pf : 0 ≤ f) (py : 0 ≤ y) (pj : 0 ≤ j)
    (pi : 0 ≤ i) (pl : 0 ≤ l) (pm : 0 ≤ m) (po : 0 ≤ o)
    (fe : f ≤ 1) (ye : y ≤ 1) (je : j ≤ 1) (ie : i ≤ 1)
    (ht : t=1-a) (h2 : u+a*t+b=1) (h3 : v+a*u+b*t=1)
    (dy : d*y=0) (ez : e*z=0) (fw : f*w=0) (iu : i*u=0)
    (r4 : bit (w + a*v + b*u + d))
    (r5 : bit (z + a*w + b*v + d*t + e))
    (r6 : bit (y + a*z + b*w + d*u + e*t + f))
    (r7 : bit (j + a*y + b*z + d*v + e*u + f*t))
    (r8 : bit (a*j + b*y + d*w + e*v + f*u + i))
    (r9 : bit (b*j + d*z + e*w + f*v + i*t))
    (r11 : bit (l + d*j + e*y + f*z + i*v + t))
    (r12 : bit (m + a*l + e*j + f*y + i*w + u))
    (r13 : bit (o + a*m + b*l + f*j + i*z + v))
    (r14 : a*o + b*m + i*y + w ≤ 1) : False := by
  have tu : t < 1 := by linarith only [ht, ha]
  have bu : b < 1 := by linarith only [h2, mul_pos ha pt, pu]
  have uu : u < 1 := by linarith only [h2, mul_pos ha pt, pb]
  have vu : v < 1 := by linarith only [h3, mul_pos pb pt, mul_nonneg ha.le pu]
  have h4 := one_of_bit r4 (by positivity)
  have h5 := one_of_bit r5 (by positivity)
  have h11 := one_of_bit r11 (by positivity)
  have h13 := one_of_bit r13 (by positivity)
  have du : d < 1 := by linarith only [h4,pw,mul_pos ha pv,mul_nonneg pb.le pu]
  have wu : w < 1 := by linarith only [h4,pd,mul_pos ha pv,mul_nonneg pb.le pu]
  have eu : e < 1 := by
    linarith only [h5,pz,mul_nonneg ha.le pw,mul_pos pb pv,mul_nonneg pd pt.le]
  have zu : z < 1 := by
    linarith only [h5,pe,mul_nonneg ha.le pw,mul_pos pb pv,mul_nonneg pd pt.le]
  have dw : 0 < w+d := by
    have cap := room ha pt pb.le pu (le_refl (0:ℝ)) pv.le ht h2 (by simpa using h3)
    linarith only [h4,cap]
  rcases pu.eq_or_lt with hu|hu
  · have hu0 := hu.symm
    simp only [hu0, mul_zero, add_zero, zero_add] at h2 h3 h4 r6 r7 r8 r12
    have th : a = 1-t := by linarith only [ht]
    have hb : b = 1-t*a := by linear_combination h2
    have hh := noGaps pt tu pv ha pb (le_refl (0:ℝ)) pw pd pz pe py pf pj pi ye fe ie
      th hb (by linear_combination h3) (by linear_combination h4) (by linear_combination h5)
      (by rw [mul_comm]; exact fw)
      (by rw [mul_comm]; exact dy)
      (by simpa only [mul_zero,zero_mul,add_zero,zero_add,add_assoc,add_comm,add_left_comm,mul_comm] using r6)
      (by simpa only [mul_zero,zero_mul,add_zero,zero_add,add_assoc,add_comm,add_left_comm,mul_comm] using r7)
      (by simpa only [mul_zero,zero_mul,add_zero,zero_add,add_assoc,add_comm,add_left_comm,mul_comm] using r8)
      (by simpa only [mul_zero,zero_mul,add_zero,zero_add,add_assoc,add_comm,add_left_comm,mul_comm] using r9)
    obtain ⟨hh6,hh7,hh8,hh9⟩ := hh
    have h6 : y + a*z + b*w + e*t + f = 1 := by linear_combination hh6
    have h7 : j + a*y + b*z + d*v + f*t = 1 := by linear_combination hh7
    have h8 : a*j + b*y + d*w + e*v + i = 1 := by linear_combination hh8
    have h9 : b*j + d*z + e*w + f*v + i*t = 1 := by linear_combination hh9
    rcases pd.eq_or_lt with hd|hd
    · have wp : 0 < w := by linarith only [dw, hd]
      have ff := (mul_eq_zero.mp fw).resolve_right wp.ne'
      simp only [← hd,ff,zero_mul,add_zero] at h4 h5 h6 h7 h8 h9 h11 r12 h13
      rcases mul_eq_zero.mp ez with he|hz
      · simp only [he,zero_mul,add_zero] at h5 h6 h8 h9 h11
        exact excludePQQQ ha ha' ht h2 h3 h4 h5 h6 h7 h8 h9 (by linarith only [h11,pl])
      · simp only [hz,mul_zero,zero_add,add_zero] at h5 h6 h7 h13
        have h12 := one_of_bit r12 (by
          rcases pi.eq_or_lt with hi|hi
          · rw [← hi] at h9
            have ep : 0 < e := by
              by_contra! hn
              rw [le_antisymm hn pe] at h9
              linarith only [h9,mul_le_of_le_one_right pb.le je,bu]
            have jp : 0 < j := by
              by_contra! hn
              rw [le_antisymm hn pj] at h9
              linarith only [h9,small eu.le wp wu]
            positivity
          · positivity)
        exact excludePQQP ha ha' ht h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 r14
    · have yy := (mul_eq_zero.mp dy).resolve_left hd.ne'
      rcases pw.eq_or_lt with hw|hw
      · simp only [← hw, yy, mul_zero, zero_add, add_zero] at h4 h5 h6 h7 h8 h9
        rcases mul_eq_zero.mp ez with he|hz
        · simp only [he,zero_mul,add_zero] at h5 h6 h8
          exact excludeQPQP (u:=b) (c:=v) (w:=d) (e:=z) (y:=f) (g:=j) (x:=i)
            pt tu pj th (by linear_combination h2) (by linear_combination h3)
            (by linear_combination h4) (by linear_combination h5) (by linear_combination h6)
            (by linear_combination h7) (by linear_combination h8) (by linear_combination h9)
        · simp only [hz,mul_zero,zero_add,add_zero] at h5 h6 h7 h9
          exact excludeQPQQ (u:=b) (c:=v) (w:=d) (y:=f) (g:=j) (x:=i)
            pt tu pe th (by linear_combination h2) (by linear_combination h3)
            (by linear_combination h4) (by linear_combination h5) (by linear_combination h6)
            (by linear_combination h7) (by linear_combination h8) (by linear_combination h9)
      · have ff := (mul_eq_zero.mp fw).resolve_right hw.ne'
        simp only [ff,yy,mul_zero,zero_mul,zero_add,add_zero] at h6 h7 h8 h9
        rcases mul_eq_zero.mp ez with he|hz
        · rw [he] at h5 h6
          exact twoSix (w:=w) (z:=z) (v:=v) ha pt (le_refl (0:ℝ)) hd ht h2 (by simpa using h3)
            (by simpa using h4) (by simpa using h5) (by simpa using h6)
        · simp only [hz,mul_zero,zero_add,add_zero] at h5 h6 h7 h9
          exact excludeQPBQ (u:=b) (c:=v) (w:=d) (z:=e) (g:=j) (x:=i)
            pt tu hw wu th (by linear_combination h2) (by linear_combination h3)
            (by linear_combination h4) (by linear_combination h5) (by linear_combination h6)
            (by linear_combination h7) (by linear_combination h8) (by linear_combination h9)
  · have ii := (mul_eq_zero.mp iu).resolve_right hu.ne'
    simp only [ii, zero_mul, add_zero] at r8 r9 h11 r12
    obtain ⟨h6,h7,h8,h9⟩ := filled ha pt pb hu pv pd pw pe pz pf py pj ye
      bu uu vu du wu eu zu dw dy fw r6 r7 r8 r9
    rcases pw.eq_or_lt with hw|hw
    · have dp : 0 < d := by linarith only [dw, hw]
      have yy := (mul_eq_zero.mp dy).resolve_left dp.ne'
      have h12 := one_of_bit r12 (by positivity)
      simp only [← hw,yy,mul_zero,zero_add,add_zero] at h4 h5 h6 h7 h8 h11 h12
      rcases mul_eq_zero.mp ez with he|hz
      · simp only [he,zero_mul,add_zero] at h5 h6 h7 h8
        exact excludeBQPQ ha ha' pb hu ht h2 h3 h4 h5 h6 h7 h8
      · simp only [hz,mul_zero,zero_add,add_zero] at h5 h6 h7 h11
        exact excludeBQPP ha ha' pb hu ht h2 h3 h4 h5 h6 h7 h8 h11
          (by linarith only [h12,pm])
    · have ff := (mul_eq_zero.mp fw).resolve_right hw.ne'
      simp only [ff,zero_mul,add_zero] at h6 h7 h8 h9
      rcases pd.eq_or_lt with hd|hd
      · simp only [← hd,zero_mul,add_zero] at h4 h5 h6 h7 h8 h9
        rcases mul_eq_zero.mp ez with he|hz
        · rw [he] at h9
          linarith only [h9,mul_le_of_le_one_right pb.le je,bu]
        · simp only [hz,mul_zero,zero_add,add_zero] at h5 h6 h7
          exact excludeBQQP ha ha' pb hu ht h2 h3 h4 h5 h6 h7 h8 h9
      · have yy := (mul_eq_zero.mp dy).resolve_left hd.ne'
        simp only [yy,mul_zero,zero_add,add_zero] at h6 h8
        exact sharedFour ha ha' pt pb hu pv hd hw bu uu du wu eu.le zu.le je
          ht h2 h3 h4 h5 h6 h8 h9 ez

end InteriorPositive

open InteriorPositive

set_option maxHeartbeats 2200000 in
theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro P Q mon monQ hp hq p0 q0 deg r ha ha' pb p3
  have p10 : P.coeff 10 = 1 := by rw [← deg]; exact mon.coeff_natDegree
  have p11 : P.coeff 11 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p12 : P.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p13 : P.coeff 13 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p14 : P.coeff 14 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have kill := orthogonal hp hq p10 q0 (atMost (r 10))
  have e1 := r 1
  have e2 := r 2
  have e3 := r 3
  simp only [c1, c2, c3, p0, q0, one_mul, mul_one, p3, add_zero] at e1 e2 e3
  have ht : Q.coeff 1 = 1-P.coeff 1 := by
    linarith only [one_of_bit e1 (add_pos_of_nonneg_of_pos (hq _) ha)]
  have pt : 0 < Q.coeff 1 := by linarith only [ht, ha']
  have pu := hq 2
  have h2 := one_of_bit e2 (by positivity)
  have h3 := one_of_bit e3 (add_pos_of_nonneg_of_pos
    (add_nonneg (hq _) (mul_nonneg ha.le pu)) (mul_pos pb pt))
  have pv : 0 < Q.coeff 3 := by
    have bu : P.coeff 2 < 1 := by linarith only [h2,pu,mul_pos ha pt]
    have uu : Q.coeff 2 < 1 := by linarith only [h2,pb,mul_pos ha pt]
    linarith only [h3,ht,mul_lt_mul_of_pos_left uu ha,mul_lt_mul_of_pos_right bu pt]
  have p7 := (mul_eq_zero.mp (kill 7 3 rfl (by decide))).resolve_right pv.ne'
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
  have h14 := atMost (r 14)
  simp only [c4, c5, c6, c7, c8, c9, c11, coeffTwelve, coeff13, coeff14,
    p0, q0, p3, p7, q8, p9, q9, q10, p10, p11, p12, p13, p14,
    one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero] at h4 h5 h6 h7 h8 h9 h11 h12 h13 h14
  exact classify ha ha' pt pb pu pv (hp 4) (hq 4) (hp 5) (hq 5) (hp 6) (hq 6)
    (hq 7) (hp 8) (hq 11) (hq 12) (hq 13) (boundP 6) (boundQ 6) (boundQ 7) (boundP 8)
    ht h2 h3 (kill 4 6 rfl (by decide)) (kill 5 5 rfl (by decide))
    (kill 6 4 rfl (by decide)) (kill 8 2 rfl (by decide))
    h4 h5 h6 h7 h8 h9 h11 h12 h13 (by linarith only [h14,hq 14])
