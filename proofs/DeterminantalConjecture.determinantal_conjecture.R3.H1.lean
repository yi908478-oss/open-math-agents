import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R3

/-
One contact vector for all the slots of a finite family of complex
multilinear forms. Maximize the least real part on the product of unit
spheres. Homogeneity gives a comparison on the entire vector space,
with the product of the lengths as a penalty. A single separating
functional would increase every active form to first order after this
penalty, while the other forms already have a strict margin.
-/

open Finset Filter
open scoped Classical Topology

namespace JointContact

abbrev Form (ι : Type) := ContinuousMultilinearMap ℂ (fun _ : ι => ℂ × ℂ) ℂ

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

noncomputable def size (p : ℂ × ℂ) : ℝ :=
  Real.sqrt (Complex.normSq p.1 + Complex.normSq p.2)

def OnSphere (x : ι → ℂ × ℂ) : Prop :=
  ∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1

noncomputable def coeff (F : Form ι) (x : ι → ℂ × ℂ) : ι → ℂ × ℂ :=
  fun i => (F (Function.update x i (1,0)), F (Function.update x i (0,1)))

noncomputable def normal (x : ι → ℂ × ℂ) (d : ℝ) : ι → ℂ × ℂ :=
  fun i => ((d : ℂ) * star (x i).1, (d : ℂ) * star (x i).2)

noncomputable def pair (z h : ι → ℂ × ℂ) : ℝ :=
  ∑ i, ((z i).1 * (h i).1 + (z i).2 * (h i).2).re

noncomputable def test (F : Form ι) (d : ℝ) (x h : ι → ℂ × ℂ) (t : ℝ) : ℝ :=
  (F (x + t • h)).re - d * ∏ i, size ((x + t • h) i)

end JointContact

namespace JointContact

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

/-- A zero coordinate also admits a unit direction, with scale zero. -/
private lemma maxUnitPair (p : ℂ × ℂ) :
    ∃ q : ℂ × ℂ, Complex.normSq q.1 + Complex.normSq q.2 = 1 ∧
      (size p : ℂ) • q = p := by
  have h₁ := Complex.normSq_nonneg p.1
  have h₂ := Complex.normSq_nonneg p.2
  have hs : size p * size p = Complex.normSq p.1 + Complex.normSq p.2 := by
    rw [← pow_two]
    exact Real.sq_sqrt (add_nonneg h₁ h₂)
  by_cases hz : size p = 0
  · rw [hz, zero_mul] at hs
    refine ⟨(1,0), by simp, ?_⟩
    rw [hz, Complex.ofReal_zero, zero_smul]
    exact Prod.ext (Complex.normSq_eq_zero.mp (by linarith : Complex.normSq p.1 = 0)).symm
      (Complex.normSq_eq_zero.mp (by linarith : Complex.normSq p.2 = 0)).symm
  · refine ⟨(size p : ℂ)⁻¹ • p, ?_, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hz) p⟩
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
      Complex.normSq_mul, Complex.normSq_mul, ← mul_add, Complex.normSq_inv,
      Complex.normSq_ofReal, ← hs, inv_mul_cancel₀ (mul_ne_zero hz hz)]

omit [DecidableEq ι] in
private lemma maxNormalize (y : ι → ℂ × ℂ) :
    ∃ z : ι → ℂ × ℂ, OnSphere z ∧
      ∀ f : Form ι, (f y).re = (f z).re * ∏ i, size (y i) := by
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice (fun i => maxUnitPair (y i))
  refine ⟨z, fun i => (hz i).1, ?_⟩
  intro f
  have hy : (fun i => (size (y i) : ℂ) • z i) = y := funext fun i => (hz i).2
  have h := f.map_smul_univ (fun i => (size (y i) : ℂ)) z
  rw [hy, ← Complex.ofReal_prod, smul_eq_mul] at h
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

omit [DecidableEq ι] in
private lemma maxCompact : IsCompact {x : ι → ℂ × ℂ | OnSphere x} := by
  refine (isCompact_closedBall (0 : ι → ℂ × ℂ) 1).of_isClosed_subset ?_ ?_
  · simp only [OnSphere, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
    exact (Complex.continuous_normSq.comp (continuous_apply i).fst).add
      (Complex.continuous_normSq.comp (continuous_apply i).snd)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h := (show OnSphere x from hx) i
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    rw [Prod.norm_def]
    apply max_le <;> nlinarith [sq_nonneg ‖(x i).1‖, sq_nonneg ‖(x i).2‖]

/-- Maximize the least real part on the product of unit spheres.
Multilinearity gives the scaled bound on every input. -/
theorem maximum {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (F : α → Form ι) (hp : ∃ y, ∀ j, 0 < (F j y).re) :
    ∃ (x : ι → ℂ × ℂ) (d : ℝ), 0 < d ∧ OnSphere x ∧
      (∀ j, d ≤ (F j x).re) ∧
      (∀ y : ι → ℂ × ℂ, ∃ j, (F j y).re ≤ d * ∏ i, size (y i)) := by
  let f (z : ι → ℂ × ℂ) := univ.inf' univ_nonempty (fun j => (F j z).re)
  have hf : Continuous f :=
    Continuous.finset_inf'_apply (f := fun j z => (F j z).re) univ_nonempty
      (fun j _ => Complex.continuous_re.comp (F j).cont)
  have hne : {x : ι → ℂ × ℂ | OnSphere x}.Nonempty := by
    refine ⟨fun _ => (1,0), ?_⟩
    simp [OnSphere]
  obtain ⟨x, hx, hmax⟩ := maxCompact.exists_isMaxOn hne hf.continuousOn
  have hg (y : ι → ℂ × ℂ) : ∃ j, (F j y).re ≤ f x * ∏ i, size (y i) := by
    obtain ⟨z, hz, he⟩ := maxNormalize y
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' univ_nonempty (fun j => (F j z).re)
    refine ⟨j, ?_⟩
    rw [he (F j), ← hj]
    exact mul_le_mul_of_nonneg_right (hmax hz)
      (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  refine ⟨x, f x, ?_, hx, fun j => Finset.inf'_le _ (mem_univ j), hg⟩
  obtain ⟨y, hy⟩ := hp
  obtain ⟨j, hj⟩ := hg y
  by_contra hn
  exact (hy j).not_ge (hj.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn)
    (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)))

end JointContact

namespace JointContact

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Expand a single slot in the two coordinate directions. -/
private theorem slot_eval (F : Form ι) (x : ι → ℂ × ℂ) (i : ι) (z : ℂ × ℂ) :
    F (Function.update x i z) = (coeff F x i).1 * z.1 + (coeff F x i).2 * z.2 := by
  have hv : z = z.1 • ((1, 0) : ℂ × ℂ) + z.2 • ((0, 1) : ℂ × ℂ) := by
    apply Prod.ext <;> simp
  calc
    _ = F (Function.update x i
        (z.1 • ((1, 0) : ℂ × ℂ) + z.2 • ((0, 1) : ℂ × ℂ))) :=
      congrArg (fun w => F (Function.update x i w)) hv
    _ = _ := by
      rw [F.map_update_add, F.map_update_smul, F.map_update_smul]
      simp only [coeff, smul_eq_mul, mul_comm]

private theorem form_line_deriv (F : Form ι) (x h : ι → ℂ × ℂ) :
    HasDerivAt (fun t : ℝ => (F (x + t • h)).re) (pair (coeff F x) h) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add x
  have hf := ((F.hasFDerivAt (x + (0 : ℝ) • h)).restrictScalars ℝ).comp_hasDerivAt 0 hl
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  change HasDerivAt (fun t : ℝ => (F (x + t • h)).re)
    (F.linearDeriv (x + (0 : ℝ) • h) h).re 0 at hr
  simpa only [zero_smul, add_zero, ContinuousMultilinearMap.linearDeriv_apply,
    Complex.re_sum, slot_eval, pair] using hr

private theorem normSq_line_deriv (x h : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.normSq (x + t • h)) (2 * (star x * h).re) 0 := by
  have hr : HasDerivAt (fun t : ℝ => x.re + t * h.re) h.re 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const h.re).const_add x.re
  have hi : HasDerivAt (fun t : ℝ => x.im + t * h.im) h.im 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const h.im).const_add x.im
  have hs := (hr.fun_mul hr).fun_add (hi.fun_mul hi)
  have he : 2 * (star x * h).re =
      h.re * x.re + x.re * h.re + (h.im * x.im + x.im * h.im) := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [he]
  simpa only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, zero_mul, add_zero] using! hs

private theorem size_line_deriv (x h : ℂ × ℂ)
    (hx : Complex.normSq x.1 + Complex.normSq x.2 = 1) :
    HasDerivAt (fun t : ℝ => size (x + t • h))
      (star x.1 * h.1 + star x.2 * h.2).re 0 := by
  have hn := (normSq_line_deriv x.1 h.1).fun_add (normSq_line_deriv x.2 h.2)
  have hs := hn.sqrt (by simp [hx])
  simp only [zero_smul, add_zero, hx, Real.sqrt_one, mul_one] at hs
  rw [show (2 * (star x.1 * h.1).re + 2 * (star x.2 * h.2).re) / 2 =
      (star x.1 * h.1 + star x.2 * h.2).re by rw [Complex.add_re]; ring] at hs
  exact hs

private theorem product_line_deriv (d : ℝ) (x h : ι → ℂ × ℂ) (hx : OnSphere x) :
    HasDerivAt (fun t : ℝ => d * ∏ i, size ((x + t • h) i)) (pair (normal x d) h) 0 := by
  let f (i : ι) (t : ℝ) := size (x i + t • h i)
  let a (i : ι) := (star (x i).1 * (h i).1 + star (x i).2 * (h i).2).re
  have hv (i : ι) : f i 0 = 1 := by simp [f, size, hx i]
  have hp := HasDerivAt.fun_finsetProd (u := univ) (f := f) (f' := a) (x := (0 : ℝ))
    (fun i _ => size_line_deriv (x i) (h i) (hx i))
  simp only [hv, prod_const_one, one_smul] at hp
  have he : d * ∑ i, a i = pair (normal x d) h := by
    rw [pair, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [a, normal]
    rw [mul_assoc, mul_assoc, ← mul_add]
    simp [Complex.mul_re]
  rw [← he]
  exact hp.const_mul d

theorem test_deriv (F : Form ι) (d : ℝ) (x h : ι → ℂ × ℂ) (hx : OnSphere x) :
    HasDerivAt (test F d x h) (pair (coeff F x) h - pair (normal x d) h) 0 :=
  (form_line_deriv F x h).sub (product_line_deriv d x h hx)

end JointContact

namespace JointContact

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Real part of a complex separator, expanded in the two coordinates
at each slot. -/
private theorem realize (l : StrongDual ℂ (ι → ℂ × ℂ)) :
    ∃ h, ∀ z : ι → ℂ × ℂ, (l z).re = pair z h := by
  let u (i : ι) : ι → ℂ × ℂ := Pi.single i ((1,0) : ℂ × ℂ)
  let v (i : ι) : ι → ℂ × ℂ := Pi.single i ((0,1) : ℂ × ℂ)
  refine ⟨fun i => (l (u i), l (v i)), fun z => ?_⟩
  have decomp : z = ∑ i, ((z i).1 • u i + (z i).2 • v i) := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp [u,v]
    · intro k _ hk
      simp [u,v, Pi.single_eq_of_ne hk.symm]
    · simp
  calc
    (l z).re = (l (∑ i, ((z i).1 • u i + (z i).2 • v i))).re := by rw [← decomp]
    _ = _ := by simp only [pair, map_sum, map_add, map_smul, smul_eq_mul, Complex.re_sum]

theorem separate (F : α → Form ι) (x : ι → ℂ × ℂ) (d : ℝ)
    (bad : normal x d ∉ convexHull ℝ {v | ∃ j, (F j x).re = d ∧ v = coeff (F j) x}) :
    ∃ h, ∀ j, (F j x).re = d → pair (normal x d) h < pair (coeff (F j) x) h := by
  let S : Set (ι → ℂ × ℂ) := {v | ∃ j, (F j x).re = d ∧ v = coeff (F j) x}
  have fin : S.Finite := (Set.finite_range (fun j => coeff (F j) x)).subset (by
    rintro v ⟨j,_,rfl⟩
    exact ⟨j,rfl⟩)
  obtain ⟨l,t,lo,hi⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
    (convex_convexHull ℝ S) (fin.isCompact_convexHull ℝ).isClosed bad
  obtain ⟨h,repr⟩ := realize l
  refine ⟨h, fun j hj => ?_⟩
  rw [← repr,← repr]
  exact lt_trans lo (hi _ (subset_convexHull ℝ S (show coeff (F j) x ∈ S from ⟨j,hj,rfl⟩)))

private theorem right_increase {f : ℝ → ℝ} {v : ℝ} (df : HasDerivAt f v 0)
    (h : 0 < f 0 ∨ (0 = f 0 ∧ 0 < v)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  rcases h with pos | ⟨zero,pos⟩
  · exact (df.continuousAt.eventually (lt_mem_nhds pos)).filter_mono nhdsWithin_le_nhds
  filter_upwards [df.tendsto_slope_zero_right.eventually (lt_mem_nhds pos),
    self_mem_nhdsWithin] with t ht hp
  change (0:ℝ) < t at hp
  change 0 < t⁻¹ • (f (0+t) - f 0) at ht
  rw [zero_add,← zero,sub_zero,smul_eq_mul] at ht
  exact pos_of_mul_pos_right ht (inv_nonneg.mpr hp.le)

end JointContact

namespace JointContact
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

/-- If the proposed normal is outside the real convex hull, one common
variation increases every active form after the normalization penalty.
Inactive forms have a strict margin already. -/
theorem contact (F : α → Form ι) (hp : ∃ y, ∀ j, 0 < (F j y).re) :
    ∃ (x : ι → ℂ × ℂ) (d : ℝ), 0 < d ∧ OnSphere x ∧ (∀ j, d ≤ (F j x).re) ∧
      normal x d ∈ convexHull ℝ {v | ∃ j, (F j x).re = d ∧ v = coeff (F j) x} := by
  obtain ⟨x,d,hd,hx,lower,upper⟩ := maximum F hp
  refine ⟨x,d,hd,hx,lower,?_⟩
  by_contra h
  obtain ⟨u,sep⟩ := separate F x d h
  have along (j : α) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < test (F j) d x u t := by
    apply right_increase (test_deriv (F j) d x u hx)
    have unit (i : ι) : size (x i) = 1 := by rw [size, hx, Real.sqrt_one]
    have atZero : test (F j) d x u 0 = (F j x).re - d := by simp [test,unit]
    rw [atZero]
    rcases (lower j).eq_or_lt with hj | hj
    · exact Or.inr ⟨(sub_eq_zero.mpr hj.symm).symm, sub_pos.mpr (sep j hj.symm)⟩
    exact Or.inl (sub_pos.mpr hj)
  obtain ⟨t,ht⟩ := (Filter.eventually_all.mpr along).exists
  obtain ⟨j,hj⟩ := upper (x + t • u)
  exact (not_lt.mpr hj) (sub_pos.mp (ht j))

end JointContact

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R3.H1 := by
  intro ι α _ _ _ _ F hp
  exact JointContact.contact F hp
