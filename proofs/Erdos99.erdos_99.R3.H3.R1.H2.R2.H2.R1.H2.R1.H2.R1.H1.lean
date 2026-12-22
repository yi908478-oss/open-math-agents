import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1

open scoped InnerProductSpace
open Metric

namespace PinnedContact

/-- Move just one free point, perpendicular to a fixed incident bar.
If every incident bar is parallel to it, this preserves every squared
length to first order, yet the endpoints of that bar move differently. -/
theorem second_contact (A V : Finset (EuclideanSpace ℝ (Fin 2)))
    (rigid : ∀ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ p ∈ V, w p = 0) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q)
    (p) (hp : p ∈ A) (free : p ∉ V) (q) (hq : q ∈ A) (unit : dist p q = 1) :
    ∃ r ∈ A, dist p r = 1 ∧ (p - q) 0 * (p - r) 1 - (p - q) 1 * (p - r) 0 ≠ 0 := by
  classical
  by_contra! flat
  have ne : p ≠ q := by
    rintro rfl
    simp at unit
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(p-q) 1, (p-q) 0]
  let w (a : EuclideanSpace ℝ (Fin 2)) := if a = p then v else 0
  have fixed (a) (ha : a ∈ V) : w a = 0 :=
    if_neg (fun h : a = p => free (h ▸ ha))
  have edge (b) (hb : b ∈ A) (h : dist p b = 1) : ⟪p - b, w p - w b⟫_ℝ = 0 := by
    have bp : b ≠ p := by
      rintro rfl
      simp at h
    have c := flat b hb h
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [w,v,bp,dotProduct,Fin.sum_univ_two]
    simp at c
    linarith
  have bars (a) (ha : a ∈ A) (b) (hb : b ∈ A) (h : dist a b = 1) :
      ⟪a - b, w a - w b⟫_ℝ = 0 := by
    by_cases h₁ : a = p
    · subst a
      exact edge b hb h
    by_cases h₂ : b = p
    · subst b
      rw [← neg_sub p a, ← neg_sub (w p) (w a), inner_neg_left, inner_neg_right, neg_neg]
      exact edge a ha ((dist_comm p a).trans h)
    simp [w,h₁,h₂]
  have vz : v = 0 := by simpa [w,ne.symm] using rigid w fixed bars p hp q hq unit
  have c₀ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) vz
  have c₁ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) vz
  simp [v] at c₀ c₁
  apply ne
  ext i
  fin_cases i
  · simpa using sub_eq_zero.mp c₁
  · simpa using (sub_eq_zero.mp c₀).symm

end PinnedContact

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro A
  exact PinnedContact.second_contact A _
