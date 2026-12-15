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

/- The degree-ten coefficient kills every interior complementary pair.
   If p₄ is positive, coefficient 12 goes over budget in all three cases.
   The identities below write the excess with positive coefficients in
   a and 1-a, after clearing the one positive denominator when necessary. -/

namespace InteriorFour

private lemma full {x : ℝ} (h : x = 0 ∨ x = 1) (hx : 0 < x) : x = 1 :=
  h.resolve_left hx.ne'

set_option maxHeartbeats 1800000 in
private lemma excessSingle {a c t u v w y z : ℝ} (ha : 0 < a) (ha' : a < 1)
    (ht : t = 1-a) (hu : u = 1-a*t) (hv : v = 1-a*u) (hw : w = 1-a*v)
    (hc : (t^2 + 2*a^2)*c = 1-a*(1-a*w))
    (hy : y = 1-c*v) (hz : z = 1-a*y-c*(w-c)) :
    a*t < a*(a-c*y)+c*z := by
  have h : 0 < 1-a := sub_pos.mpr ha'
  let D := t^2+2*a^2
  have hd : 0 < D := by unfold D; positivity
  have eq : D*c = 1-a*(1-a*w) := hc
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (pow_nonneg hd.le 3)
  calc
    (0 : ℝ) <
      (1-a)^18 + 14*a*(1-a)^17 + 99*a^2*(1-a)^16 + 457*a^3*(1-a)^15 +
      1511*a^4*(1-a)^14 + 3761*a^5*(1-a)^13 + 7269*a^6*(1-a)^12 + 11124*a^7*(1-a)^11 +
      13625*a^8*(1-a)^10 + 13398*a^9*(1-a)^9 + 10518*a^10*(1-a)^8 + 6508*a^11*(1-a)^7 +
      3168*a^12*(1-a)^6 + 1335*a^13*(1-a)^5 + 635*a^14*(1-a)^4 + 350*a^15*(1-a)^3 +
      147*a^16*(1-a)^2 + 37*a^17*(1-a) + 3*a^18 := by positivity
    _ = D^3*(a^2-a*t) + (D*c)*D^2*(1-2*a) + (D*c)^2*D*(2*a*v-w) + (D*c)^3 := by
      rw [eq]
      unfold D
      rw [hw, hv, hu, ht]
      ring
    _ = D^3*(a*(a-c*y)+c*z-a*t) := by rw [hz, hy]; ring

set_option maxHeartbeats 1000000 in
private lemma excessSix {a t u v c e y z : ℝ} (ha : 0 < a) (ha' : a < 1)
    (ht : t = 1-a) (hu : u = 1-a*t) (hv : v = 1-a*u) (hc : c = 1-a*v)
    (he : e = 1-a*(1-c*t)-c*u)
    (hy : y = 1-c*v-e*t) (hz : z = 1-a*y-e*u) :
    a*t < c*z := by
  have h : 0 < 1-a := sub_pos.mpr ha'
  apply sub_pos.mp
  calc
    (0 : ℝ) <
      (1-a)^12 + 8*a*(1-a)^11 + 33*a^2*(1-a)^10 + 84*a^3*(1-a)^9 +
      143*a^4*(1-a)^8 + 166*a^5*(1-a)^7 + 137*a^6*(1-a)^6 + 88*a^7*(1-a)^5 +
      55*a^8*(1-a)^4 + 32*a^9*(1-a)^3 + 16*a^10*(1-a)^2 + 5*a^11*(1-a) +
      a^12 := by positivity
    _ = c*z-a*t := by rw [hz, hy, he, hc, hv, hu, ht]; ring

set_option maxHeartbeats 1000000 in
private lemma excessFiveSix {a t u v c d e y z : ℝ} (ha : 0 < a) (ha' : a < 1)
    (ht : t = 1-a) (hu : u = 1-a*t) (hv : v = 1-a*u) (hc : c = 1-a*v)
    (hd : d = 1-c*t) (he : e = 1-c*u-d*t)
    (hy : y = 1-c*v-d*u-e*t) (hz : z = 1-a*y-d*v-e*u) :
    a*t < c*z+d*y := by
  have h : 0 < 1-a := sub_pos.mpr ha'
  apply sub_pos.mp
  calc
    (0 : ℝ) <
      (1-a)^12 + 8*a*(1-a)^11 + 29*a^2*(1-a)^10 + 60*a^3*(1-a)^9 +
      75*a^4*(1-a)^8 + 54*a^5*(1-a)^7 + 19*a^6*(1-a)^6 + 6*a^7*(1-a)^5 +
      15*a^8*(1-a)^4 + 20*a^9*(1-a)^3 + 14*a^10*(1-a)^2 + 5*a^11*(1-a) +
      a^12 := by positivity
    _ = c*z+d*y-a*t := by rw [hz, hy, he, hd, hc, hv, hu, ht]; ring

set_option maxHeartbeats 1400000 in
private theorem interior {a c d e t u v f g h y z l : ℝ}
    (ha : 0 < a) (ha' : a < 1) (ht : t = 1-a) (hu : u = 1-a*t) (hv : v = 1-a*u)
    (pt : 0 < t) (pu : 0 < u) (pv : 0 < v)
    (pc : 0 ≤ c) (pd : 0 ≤ d) (pe : 0 ≤ e) (pf : 0 ≤ f)
    (pg : 0 ≤ g) (ph : 0 ≤ h) (py : 0 ≤ y) (pz : 0 ≤ z) (pl : 0 ≤ l)
    (ne : 0 < c ∨ 0 < d ∨ 0 < e)
    (ch : c*h = 0) (dg : d*g = 0) (ef : e*f = 0)
    (r4 : f + a*v + c = 1)
    (r5 : g + a*f + c*t + d = 0 ∨ g + a*f + c*t + d = 1)
    (r6 : h + a*g + c*u + d*t + e = 0 ∨ h + a*g + c*u + d*t + e = 1)
    (r7 : y + a*h + c*v + d*u + e*t = 0 ∨ y + a*h + c*v + d*u + e*t = 1)
    (r8 : z + a*y + c*f + d*v + e*u = 0 ∨ z + a*y + c*f + d*v + e*u = 1)
    (r9 : a*z + c*g + d*f + e*v = 0 ∨ a*z + c*g + d*f + e*v = 1)
    (r11 : l + c*y + d*h + e*g + t = 1)
    (r12 : a*l + c*z + d*y + e*h + u ≤ 1) : False := by
  have tv : v < 1 := by rw [hv]; exact sub_lt_self _ (mul_pos ha pu)
  have av : a*v < 1 := (mul_lt_mul_of_pos_left tv ha).trans (by simpa using ha')
  have hw : 0 < 1-a*v := sub_pos.mpr av
  have ct : c < 1 := by linarith only [r4, pf, mul_pos ha pv]
  have h5 := full r5 (by
    rcases pc.eq_or_lt with hc | hc
    · have : 0 < f := by linarith only [r4, hc, hw]
      positivity
    · positivity)
  have h6 := full r6 (by rcases ne with h | h | h <;> positivity)
  have h7 := full r7 (by rcases ne with h | h | h <;> positivity)
  have h8 := full r8 (by
    rcases pd.eq_or_lt with hd | hd
    · rcases pe.eq_or_lt with he | he
      · have hcv : c*v < 1 := (mul_lt_mul_of_pos_right ct pv).trans
          (by simpa using tv)
        rcases pc.eq_or_lt with hc | hc
        · exact False.elim (by rcases ne with hp | hp | hp <;> linarith only [hp, hc, hd, he])
        · have hh := (mul_eq_zero.mp ch).resolve_left hc.ne'
          have : 0 < y := by rw [← hd, ← he, hh] at h7; linarith only [h7, hcv]
          positivity
      · positivity
    · positivity)
  rcases pc.eq_or_lt with hc | hc
  · have hf : f = 1-a*v := by linarith only [r4, hc]
    have fp : 0 < f := by rwa [hf]
    have he := (mul_eq_zero.mp ef).resolve_right fp.ne'
    have hd : 0 < d := by rcases ne with h'|h'|h' <;> linarith only [h', hc, he]
    have hg := (mul_eq_zero.mp dg).resolve_left hd.ne'
    have h9 := full r9 (by positivity)
    have yh : h = 1-d*t := by rw [← hc, he, hg] at h6; linarith only [h6]
    have yy : y = 1-a*h-d*u := by rw [← hc, he] at h7; linarith only [h7]
    have yz : z = 1-a*y-d*v := by rw [← hc, he] at h8; linarith only [h8]
    have gap : 1-(a*z+c*g+d*f+e*v) = (1+a^2)*y+2*d*a^3*t := by
      rw [← hc, he, yz, yy, yh, hf, hv, hu, ht]
      ring
    have : 0 < (1+a^2)*y+2*d*a^3*t := by positivity
    linarith only [gap, h9, this]
  · have hh := (mul_eq_zero.mp ch).resolve_left hc.ne'
    rw [hh] at h6 h7 r11 r12
    have low : c*z+d*y ≤ a*t := by linarith only [r12, hu, mul_nonneg ha.le pl]
    rcases pf.eq_or_lt with hf | hf
    · have ec : c = 1-a*v := by linarith only [hf, r4]
      rw [← hf] at h5 h8
      rcases pd.eq_or_lt with hd | hd
      · rw [← hd] at h5 h6 h7 h8 low
        have eg : g = 1-c*t := by linarith only [h5]
        rw [eg] at h6
        have he : e = 1-a*(1-c*t)-c*u := by linarith only [h6]
        have ey : y = 1-c*v-e*t := by linarith only [h7]
        have ez : z = 1-a*y-e*u := by linarith only [h8]
        linarith only [low, excessSix ha ha' ht hu hv ec he ey ez]
      · have hg := (mul_eq_zero.mp dg).resolve_left hd.ne'
        rw [hg] at h5 h6
        have ed : d = 1-c*t := by linarith only [h5]
        have he : e = 1-c*u-d*t := by linarith only [h6]
        have ey : y = 1-c*v-d*u-e*t := by linarith only [h7]
        have ez : z = 1-a*y-d*v-e*u := by linarith only [h8]
        exact (not_lt.mpr low) (excessFiveSix ha ha' ht hu hv ec ed he ey ez)
    · have he := (mul_eq_zero.mp ef).resolve_right hf.ne'
      rw [he] at h6 h7 h8 r11 r12
      have fw : f = (1-a*v)-c := by linarith only [r4]
      rcases pd.eq_or_lt with hd | hd
      · rw [← hd] at h5 h6 h7 h8 r11 r12
        have eg : g = 1-a*f-c*t := by linarith only [h5]
        rw [eg, fw, hu] at h6
        have eq : (t^2+2*a^2)*c = 1-a*(1-a*(1-a*v)) := by
          rw [ht] at h6 ⊢
          linarith only [h6]
        have ey : y = 1-c*v := by linarith only [h7]
        have ez : z = 1-a*y-c*((1-a*v)-c) := by rw [fw] at h8; linarith only [h8]
        have el : l = a-c*y := by linarith only [r11, ht]
        rw [el] at r12
        linarith only [r12, hu, excessSingle ha ha' ht hu hv rfl eq ey ez]
      · have hg := (mul_eq_zero.mp dg).resolve_left hd.ne'
        rw [hg] at h5 h6
        have ed : d = 1-a*f-c*t := by linarith only [h5]
        rw [ed, hu, ht] at h6
        have impossible : 0 < a*(1-c)+a*f*(1-a) := by
          have : 0 < 1-c := sub_pos.mpr ct
          have : 0 < 1-a := sub_pos.mpr ha'
          positivity
        linarith only [h6, impossible]

end InteriorFour

open InteriorFour

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro P Q mon _ hp hq p0 q0 deg r ha ha' p2 p3 mid
  have p10 : P.coeff 10 = 1 := by rw [← deg]; exact mon.coeff_natDegree
  have p11 : P.coeff 11 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have p12 : P.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have kill := orthogonal hp hq p10 q0 (atMost (r 10))
  have e1 := r 1
  have e2 := r 2
  have e3 := r 3
  simp only [c1, c2, c3, p0, q0, p2, p3, one_mul, mul_one, zero_mul, add_zero] at e1 e2 e3
  have t : Q.coeff 1 = 1-P.coeff 1 := by
    linarith only [full e1 (add_pos_of_nonneg_of_pos (hq _) ha)]
  have pt : 0 < Q.coeff 1 := by linarith only [t, ha']
  have u : Q.coeff 2 = 1-P.coeff 1*Q.coeff 1 := by
    linarith only [full e2 (add_pos_of_nonneg_of_pos (hq _) (mul_pos ha pt))]
  have pu : 0 < Q.coeff 2 := by
    linarith only [u, ha', mul_lt_mul_of_pos_left (show Q.coeff 1 < 1 by linarith only [t, ha]) ha]
  have v : Q.coeff 3 = 1-P.coeff 1*Q.coeff 2 := by
    linarith only [full e3 (add_pos_of_nonneg_of_pos (hq _) (mul_pos ha pu))]
  have pv : 0 < Q.coeff 3 := by
    linarith only [v, ha', mul_lt_mul_of_pos_left (show Q.coeff 2 < 1 by
      linarith only [u, mul_pos ha pt]) ha]
  have p9 := (mul_eq_zero.mp (kill 9 1 rfl (by decide))).resolve_right pt.ne'
  have p8 := (mul_eq_zero.mp (kill 8 2 rfl (by decide))).resolve_right pu.ne'
  have p7 := (mul_eq_zero.mp (kill 7 3 rfl (by decide))).resolve_right pv.ne'
  have q9 := (mul_eq_zero.mp (kill 1 9 rfl (by decide))).resolve_left ha.ne'
  have q10 := (mul_eq_zero.mp (kill 0 10 rfl (by decide))).resolve_left (by rw [p0]; exact one_ne_zero)
  have nz : 0 < P.coeff 4 ∨ 0 < P.coeff 5 ∨ 0 < P.coeff 6 := by
    by_contra! hs
    have p4 := le_antisymm hs.1 (hp _)
    have p5 := le_antisymm hs.2.1 (hp _)
    have p6 := le_antisymm hs.2.2 (hp _)
    obtain ⟨i, hi, hj, hn⟩ := mid
    interval_cases i <;> contradiction
  have h4 := r 4
  have h5 := r 5
  have h6 := r 6
  have h7 := r 7
  have h8 := r 8
  have h9 := r 9
  have h11 := r 11
  have h12 := atMost (r 12)
  simp only [c4, c5, c6, c7, c8, c9, c11, p0, q0, p2, p3, p7, p8, p9, q9, q10,
    p10, p11, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at h4 h5 h6 h7 h8 h9 h11
  simp only [coeffTwelve, p0, p2, p3, p7, p8, p9, q9, p10, p11, p12, one_mul,
    mul_zero, zero_mul, add_zero] at h12
  have rr4 := full h4 (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (hq _)
    (mul_pos ha pv)) (hp _))
  have rr11 := full h11 (add_pos_of_nonneg_of_pos
    (add_nonneg (add_nonneg (add_nonneg (hq _) (mul_nonneg (hp _) (hq _)))
      (mul_nonneg (hp _) (hq _))) (mul_nonneg (hp _) (hq _))) pt)
  exact interior ha ha' t u v pt pu pv (hp 4) (hp 5) (hp 6) (hq 4) (hq 5) (hq 6) (hq 7)
    (hq 8) (hq 11) nz (kill 4 6 rfl (by decide)) (kill 5 5 rfl (by decide))
    (kill 6 4 rfl (by decide)) rr4 h5 h6 h7 h8 h9 rr11 (by linarith only [h12, hq 12])
