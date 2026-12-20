import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R2

-- Credit: @yi908478-oss

/-!
# Latin tableaux on a square with four arms

This proves LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.H2.R2.H1.
The mathematical conclusion is covered by the result reported by Peiwei Wu and
Qian Peng, *The Latin Tableau Conjecture for at most five distinct row lengths*,
Zenodo, 5 December 2026, https://doi.org/10.5281/zenodo.24833809, as recorded
in Remark 1.5 of Samuil Petkov, https://hexagonmath.org/pdf/2612.01997v1#page=4.
The present diagram has at most four distinct positive row lengths.
See also Chow and Tiefenbruck, https://arxiv.org/abs/2408.04086.

We give a direct four-arm construction. The use of cliques for the upper
bound and the translation of color classes into independent-set unions follow
the parent reduction by @TheBeems (PR #285807) and the earlier hook reduction
(PR #230992). The proof here uses an injection within saturated cliques.

Codex and its subagents developed the construction and this Lean proof.

The four arms start outside the top left 2 by 2 square. Their lengths are
a > b (horizontal) and c ≥ d (vertical). A plan records the four colors on
the square, the last color in the right vertical arm if c = d, and the
assignment of each cell to a clique. Every clique uses an initial interval
of colors. This suffices for simultaneous optimality at every prefix.
-/

namespace FourArms20

open SimpleGraph

private structure Plan where
  u : ℕ
  v : ℕ
  w : ℕ
  z : ℕ
  peak : ℕ
  gu : ℕ
  gv : ℕ
  gw : ℕ
  gz : ℕ
  tail : ℕ

/-- The union of the two extended rows and the two extended columns. -/
private def board (a b c d i j : ℕ) : Prop :=
  (i = 0 ∧ j < a+2) ∨ (i = 1 ∧ j < b+2) ∨
    (j = 0 ∧ i < c+2) ∨ (j = 1 ∧ i < d+2)

private def paint (a b c d : ℕ) (p : Plan) (i j : ℕ) : ℕ :=
  if i = 0 then (if j = 0 then p.u else if j = 1 then p.v else a+1-j)
  else if i = 1 then (if j = 0 then p.w else if j = 1 then p.z else b+1-j)
  else if j = 0 then c+1-i
  else if c = d then (if i = c+1 then p.peak else c-i)
  else d+1-i

private def groupOf (p : Plan) (i j : ℕ) : ℕ :=
  if i = 0 then (if j = 0 then p.gu else if j = 1 then p.gv else 0)
  else if i = 1 then (if j = 0 then p.gw else if j = 1 then p.gz else 1)
  else if j = 0 then 2 else p.tail

private def noConflict (a b c d : ℕ) (p : Plan) : Prop :=
  p.u ≠ p.v ∧ p.w ≠ p.z ∧ p.u ≠ p.w ∧ p.v ≠ p.z ∧
  a ≤ p.u ∧ a ≤ p.v ∧ b ≤ p.w ∧ b ≤ p.z ∧ c ≤ p.u ∧ c ≤ p.w ∧
  (c ≠ d → d ≤ p.v ∧ d ≤ p.z) ∧
  (c = d → 0 < p.peak ∧ d ≤ p.peak+1 ∧ d ≤ p.v+1 ∧ d ≤ p.z+1 ∧
    p.v ≠ p.peak ∧ p.z ≠ p.peak)

/-- In the exceptional case of two singleton vertical arms we can put
both in one clique, namely the third row. -/
private def aligned (c d : ℕ) (p : Plan) : Prop :=
  (p.gu = 0 ∨ p.gu = 2) ∧ (p.gv = 0 ∨ p.gv = 3) ∧
  (p.gw = 1 ∨ p.gw = 2) ∧ (p.gz = 1 ∨ p.gz = 3) ∧
  (p.tail = 3 ∨ (p.tail = 2 ∧ c = 1 ∧ d = 1 ∧ p.gu = 0 ∧ p.gw = 1))

/-- Group g contains a cell with label t. -/
private def occupied (a b c d : ℕ) (p : Plan) (g t : ℕ) : Prop :=
  (g = 0 ∧ t < a) ∨ (g = 1 ∧ t < b) ∨ (g = 2 ∧ t < c) ∨
  (g = p.tail ∧ ((c ≠ d ∧ t < d) ∨ (c = d ∧ (t + 1 < c ∨ t = p.peak)))) ∨
  (g = p.gu ∧ t = p.u) ∨ (g = p.gv ∧ t = p.v) ∨
  (g = p.gw ∧ t = p.w) ∨ (g = p.gz ∧ t = p.z)

private def initial (a b c d : ℕ) (p : Plan) : Prop :=
  ∀ g s t, s ≤ t → occupied a b c d p g t → occupied a b c d p g s

private def works (a b c d : ℕ) (p : Plan) : Prop :=
  noConflict a b c d p ∧ aligned c d p ∧ initial a b c d p

private theorem group_bound {a b c d g t : ℕ} {p : Plan}
    (h : aligned c d p) (o : occupied a b c d p g t) :
    g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by
  unfold aligned at h
  unfold occupied at o
  omega

private theorem test_plan {a b c d : ℕ} {p : Plan}
    (hc : noConflict a b c d p) (hg : aligned c d p)
    (h : ∀ g s t, g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 →
      s ≤ t → occupied a b c d p g t → occupied a b c d p g s) :
    works a b c d p :=
  ⟨hc, hg, fun g s t le o => h g s t (group_bound hg o) le o⟩

/- Assign the two cells of the longer leading line together. The inner
corner joins the longer remaining arm. Equal vertical arms use a rotation. -/
set_option maxHeartbeats 3000000 in
private theorem plans (a b c d : ℕ) (hab : b < a) (hc : 0 < c) (hd : d ≤ c) :
    ∃ p : Plan, works a b c d p := by
  let p : Plan :=
    if c ≤ b then
      if c = 1 ∧ d = 1 then ⟨a, a+1, b, b+1, 1, 0, 0, 1, 1, 2⟩
      else ⟨a, a+1, b, b+1, c-1, 0, 0, 1, 1, 3⟩
    else if a ≤ d then
      if c = d then ⟨c, c+1, c+1, c-1, c, 2, 3, 2, 3, 3⟩
      else ⟨c, d, c+1, d+1, 0, 2, 3, 2, 3, 3⟩
    else if a ≤ c then
      if d ≤ b then ⟨c+1, a, c, b, 0, 2, 0, 2, 1, 3⟩
      else ⟨c+1, a, c, d, 0, 2, 0, 2, 3, 3⟩
    else if c = d then ⟨a, a+1, c, c-1, c, 0, 0, 2, 3, 3⟩
    else if d ≤ b then ⟨a+1, a, c, b, 0, 0, 0, 2, 1, 3⟩
    else ⟨a+1, a, c, d, 0, 0, 0, 2, 3, 3⟩
  refine ⟨p, ?_⟩
  dsimp only [p]
  split_ifs
  all_goals
    apply test_plan
    · simp only [noConflict]; omega
    · simp [aligned] <;> omega
    · intro g s t hg hs ht
      rcases hg with rfl | rfl | rfl | rfl <;> simp [occupied] at ht ⊢ <;> omega

private theorem ordinary {m u v j k : ℕ}
    (hne : u ≠ v) (hu : m ≤ u) (hv : m ≤ v) (hk : k < m+2) (hlt : j < k) :
    (if j = 0 then u else if j = 1 then v else m+1-j) ≠
    (if k = 0 then u else if k = 1 then v else m+1-k) := by
  split_ifs <;> omega

private theorem rotated {m u v peak j k : ℕ}
    (hne : u ≠ v) (hu : m ≤ u+1) (hv : m ≤ v+1) (hp : m ≤ peak+1)
    (hup : u ≠ peak) (hvp : v ≠ peak) (hk : k < m+2) (hlt : j < k) :
    (if j = 0 then u else if j = 1 then v else if j = m+1 then peak else m-j) ≠
    (if k = 0 then u else if k = 1 then v else if k = m+1 then peak else m-k) := by
  split_ifs <;> omega

private theorem rows_after {a b c d i j : ℕ}
    (h : board a b c d i j) (hi : 1 < i) : j ≤ 1 := by
  unfold board at h
  omega

private theorem cols_after {a b c d i j : ℕ}
    (h : board a b c d i j) (hj : 1 < j) : i ≤ 1 := by
  unfold board at h
  omega

private theorem row_ne {a b c d i j k : ℕ} {p : Plan}
    (hd : d ≤ c) (h : noConflict a b c d p)
    (hj : board a b c d i j) (hk : board a b c d i k) (lt : j < k) :
    paint a b c d p i j ≠ paint a b c d p i k := by
  rcases h with ⟨huv, hwz, -, -, hu, hv, hw, hz, -, -, -, he⟩
  rcases lt_trichotomy i 1 with hi | rfl | hi
  · have h0 : i = 0 := by omega
    subst i
    simp [paint]
    exact ordinary huv hu hv (by unfold board at hk; omega) lt
  · simp [paint]
    exact ordinary hwz hw hz (by unfold board at hk; omega) lt
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have hk1 := rows_after hk hi
    have hj0 : j = 0 := by omega
    have heq : k = 1 := by omega
    subst j k
    have ib : i < d+2 := by unfold board at hk; omega
    simp [paint, h0, h1]
    by_cases hcd : c = d
    · have hp := (he hcd).1
      rw [if_pos hcd]
      split_ifs <;> omega
    · rw [if_neg hcd]
      omega

private theorem col_ne {a b c d i j k : ℕ} {p : Plan}
    (hab : b < a) (h : noConflict a b c d p)
    (hi : board a b c d i j) (hk : board a b c d k j) (lt : i < k) :
    paint a b c d p i j ≠ paint a b c d p k j := by
  rcases h with ⟨-, -, huw, hvz, -, -, -, -, hu, hw, hn, he⟩
  rcases lt_trichotomy j 1 with hj | rfl | hj
  · have h0 : j = 0 := by omega
    subst j
    simp [paint]
    exact ordinary huw hu hw (by unfold board at hk; omega) lt
  · have kb : k < d+2 := by unfold board at hk; omega
    by_cases hcd : c = d
    · obtain ⟨-, hp, hv, hz, hvp, hzp⟩ := he hcd
      subst d
      simp [paint]
      exact rotated hvz hv hz hp hvp hzp kb lt
    · simp [paint, hcd]
      exact ordinary hvz (hn hcd).1 (hn hcd).2 kb lt
  · have hk1 := cols_after hk hj
    have hi0 : i = 0 := by omega
    have heq : k = 1 := by omega
    subst i k
    have jb : j < b+2 := by unfold board at hk; omega
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [paint, h0, h1]
    omega

private def onLine (tail g i j : ℕ) : Prop :=
  (g = 0 ∧ i = 0) ∨ (g = 1 ∧ i = 1) ∨
  (g = 2 ∧ ((tail = 2 ∧ i = 2) ∨ (tail ≠ 2 ∧ j = 0))) ∨
  (g = 3 ∧ j = 1)

private theorem cell_line {a b c d i j : ℕ} {p : Plan}
    (h : aligned c d p) (hb : board a b c d i j) :
    onLine p.tail (groupOf p i j) i j := by
  rcases h with ⟨hu, hv, hw, hz, ht⟩
  rcases ht with h3 | ⟨h2, hc, hd, hu0, hw1⟩
  · simp only [groupOf, h3]
    by_cases i0 : i = 0
    · by_cases j0 : j = 0
      · simpa [i0, j0, onLine] using hu
      by_cases j1 : j = 1
      · simpa [i0, j1, onLine] using hv
      · simp [i0, j0, j1, onLine]
    by_cases i1 : i = 1
    · by_cases j0 : j = 0
      · simpa [i1, j0, onLine] using hw
      by_cases j1 : j = 1
      · simpa [i1, j1, onLine] using hz
      · simp [i1, j0, j1, onLine]
    have hj := rows_after hb (by omega)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [onLine, i0, i1]
  · simp only [groupOf, h2, hu0, hw1]
    by_cases i0 : i = 0
    · by_cases j1 : j = 1
      · simpa [i0, j1, onLine] using hv
      · simp [i0, j1, onLine]
    by_cases i1 : i = 1
    · by_cases j1 : j = 1
      · simpa [i1, j1, onLine] using hz
      · simp [i1, j1, onLine]
    have hi : i = 2 := by unfold board at hb; omega
    simp [onLine, hi]

private theorem same_line {a b c d i j k l : ℕ} {p : Plan}
    (h : aligned c d p) (hx : board a b c d i j) (hy : board a b c d k l)
    (hg : groupOf p i j = groupOf p k l) : i = k ∨ j = l := by
  have h1 := cell_line h hx
  have h2 := cell_line h hy
  rw [hg] at h1
  unfold onLine at h1 h2
  omega

private theorem present {a b c d i j : ℕ} (p : Plan)
    (h : board a b c d i j) :
    occupied a b c d p (groupOf p i j) (paint a b c d p i j) := by
  unfold board at h
  rcases lt_trichotomy i 1 with hi | rfl | hi
  · have i0 : i = 0 := by omega
    rcases lt_trichotomy j 1 with hj | rfl | hj
    · have j0 : j = 0 := by omega
      simp [i0, j0, groupOf, paint, occupied]
    · simp [i0, groupOf, paint, occupied]
    · have j0 : j ≠ 0 := by omega
      have j1 : j ≠ 1 := by omega
      simp [groupOf, paint, i0, j0, j1]
      exact Or.inl ⟨rfl, by omega⟩
  · rcases lt_trichotomy j 1 with hj | rfl | hj
    · have j0 : j = 0 := by omega
      simp [j0, groupOf, paint, occupied]
    · simp [groupOf, paint, occupied]
    · have j0 : j ≠ 0 := by omega
      have j1 : j ≠ 1 := by omega
      simp [groupOf, paint, j0, j1]
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · have i0 : i ≠ 0 := by omega
    have i1 : i ≠ 1 := by omega
    by_cases j0 : j = 0
    · simp [groupOf, paint, i0, i1, j0]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
    · simp [groupOf, paint, i0, i1, j0]
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
      by_cases he : c = d
      · rw [if_pos he]
        exact Or.inr ⟨he, by split_ifs <;> omega⟩
      · rw [if_neg he]
        exact Or.inl ⟨he, by omega⟩

private theorem realize {a b c d g t : ℕ} {p : Plan}
    (hc : 0 < c) (h : occupied a b c d p g t) :
    ∃ i j, board a b c d i j ∧ groupOf p i j = g ∧ paint a b c d p i j = t := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨0, a+1-t, ?_⟩
    have h0 : a+1-t ≠ 0 := by omega
    have h1 : a+1-t ≠ 1 := by omega
    simp [board, groupOf, paint, h0, h1]
    omega
  · refine ⟨1, b+1-t, ?_⟩
    have h0 : b+1-t ≠ 0 := by omega
    have h1 : b+1-t ≠ 1 := by omega
    simp [board, groupOf, paint, h0, h1]
    omega
  · refine ⟨c+1-t, 0, ?_⟩
    have h0 : c+1-t ≠ 0 := by omega
    have h1 : c+1-t ≠ 1 := by omega
    simp [board, groupOf, paint, h0, h1]
    omega
  · rcases h with ⟨hcd, h⟩ | ⟨hcd, h | rfl⟩
    · refine ⟨d+1-t, 1, ?_⟩
      have h0 : d+1-t ≠ 0 := by omega
      have h1 : d+1-t ≠ 1 := by omega
      simp [board, groupOf, paint, h0, h1, hcd]
      omega
    · refine ⟨c-t, 1, ?_⟩
      have h0 : c-t ≠ 0 := by omega
      have h1 : c-t ≠ 1 := by omega
      have h2 : c-t ≠ c+1 := by omega
      subst d
      simp [board, groupOf, paint, h0, h1, h2]
      omega
    · subst d
      cases c with
      | zero => omega
      | succ n =>
        refine ⟨n+2, 1, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)), ?_, ?_⟩
        · simp [groupOf]
        · simp [paint]
  · exact ⟨0, 0, Or.inl ⟨rfl, by omega⟩, rfl, rfl⟩
  · exact ⟨0, 1, Or.inl ⟨rfl, by omega⟩, rfl, rfl⟩
  · exact ⟨1, 0, Or.inr (Or.inl ⟨rfl, by omega⟩), rfl, rfl⟩
  · exact ⟨1, 1, Or.inr (Or.inl ⟨rfl, by omega⟩), rfl, rfl⟩

/-- Each k-colorable subset injects into the first k color classes. In a
group already contained there use the identity. In any other group, use
the independent-set index to select a representative of that color. -/
private theorem optimal {V : Type} [Fintype V] (G : SimpleGraph V)
    (C : G.Coloring ℕ) (g : V → ℕ)
    (clique : ∀ x y, g x = g y → x ≠ y → G.Adj x y)
    (complete : ∀ (x : V) (t : ℕ), t ≤ C x → ∃ y, g y = g x ∧ C y = t) :
    G.CDSColorable := by
  classical
  refine ⟨C, fun k => ?_⟩
  let early : Set V := ⋃ i : Fin k, C.colorClass i.val
  have hsum : early.ncard = ∑ i < k, (C.colorClass i).ncard := by
    change (⋃ i : Fin k, C.colorClass i.val).ncard = _
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  let sizes : Set ℕ := {n | ∃ f : Fin k → Set V,
    (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}
  have hbdd : BddAbove sizes := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨f, _, rfl⟩
    simpa using Set.ncard_le_ncard (Set.subset_univ (⋃ i, f i))
  change _ = sSup sizes
  apply le_antisymm
  · apply le_csSup hbdd
    exact ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, hsum⟩
  apply csSup_le
  · exact ⟨0, fun _ => ∅, by simp⟩
  rintro _ ⟨f, hf, rfl⟩
  let U : Set V := ⋃ i, f i
  have pick_exists (x : U) : ∃ i : Fin k, x.val ∈ f i := Set.mem_iUnion.mp x.property
  choose pick hpick using pick_exists
  let full (x : V) := ∃ z, g z = g x ∧ k ≤ C z
  have lift_exists (x : U) : ∃ y : early, g y.val = g x.val ∧
      (full x.val → C y.val = (pick x).val) ∧ (¬full x.val → y.val = x.val) := by
    by_cases h : full x.val
    · obtain ⟨z, hg, hk⟩ := h
      obtain ⟨y, hy, he⟩ := complete z (pick x).val ((pick x).isLt.le.trans hk)
      have hmem : y ∈ early := Set.mem_iUnion.mpr ⟨pick x, he⟩
      exact ⟨⟨y, hmem⟩, hy.trans hg, fun _ => he,
        fun hn => (hn ⟨z, hg, hk⟩).elim⟩
    · have lt : C x.val < k := lt_of_not_ge fun hk => h ⟨x.val, rfl, hk⟩
      have hmem : x.val ∈ early := Set.mem_iUnion.mpr ⟨⟨C x.val, lt⟩, rfl⟩
      exact ⟨⟨x.val, hmem⟩, rfl, fun hh => (h hh).elim, fun _ => rfl⟩
  choose send hl using lift_exists
  have inj : Function.Injective send := by
    intro x y e
    have he : (send x).val = (send y).val := congrArg Subtype.val e
    have hg : g x.val = g y.val :=
      (hl x).1.symm.trans ((congrArg g he).trans (hl y).1)
    have sameFull : full x.val ↔ full y.val := by simp only [full, hg]
    apply Subtype.ext
    by_cases h : full x.val
    · have pi : pick x = pick y := Fin.ext
        (((hl x).2.1 h).symm.trans ((congrArg C he).trans ((hl y).2.1 (sameFull.mp h))))
      by_contra hne
      have hy : y.val ∈ f (pick x) := pi.symm ▸ hpick y
      exact hf (pick x) (hpick x) hy hne (clique x.val y.val hg hne)
    · exact ((hl x).2.2 h).symm.trans (he.trans ((hl y).2.2 (fun ha => h (sameFull.mpr ha))))
  rw [← hsum]
  change U.ncard ≤ early.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    Set.toFinset_card, Set.toFinset_card]
  exact Fintype.card_le_of_injective send inj

private theorem shape (μ : YoungDiagram) {a b c d : ℕ}
    (ra : μ.rowLen 0 = a+2) (rb : μ.rowLen 1 = b+2)
    (cc : μ.colLen 0 = c+2) (cd : μ.colLen 1 = d+2)
    (h : μ.rowLen 2 ≤ 2) (i j : ℕ) :
    (i,j) ∈ μ ↔ board a b c d i j := by
  constructor
  · intro hm
    have hr : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hm
    have hc : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hm
    by_cases hi : i < 2
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · have r := μ.rowLen_anti 2 i (by omega)
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
  · rintro (⟨rfl,hj⟩ | ⟨rfl,hj⟩ | ⟨rfl,hi⟩ | ⟨rfl,hi⟩)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (show j < μ.rowLen 0 by omega)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (show j < μ.rowLen 1 by omega)
    · exact YoungDiagram.mem_iff_lt_colLen.mpr (show i < μ.colLen 0 by omega)
    · exact YoungDiagram.mem_iff_lt_colLen.mpr (show i < μ.colLen 1 by omega)

private theorem color_shape (μ : YoungDiagram) {a b c d : ℕ}
    (hab : b < a) (hc : 0 < c) (hd : d ≤ c)
    (mem : ∀ i j, (i,j) ∈ μ ↔ board a b c d i j) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  obtain ⟨p, hp, hgroup, hinit⟩ := plans a b c d hab hc hd
  have hx (x : μ.Cell) : board a b c d x.val.1 x.val.2 := (mem _ _).mp x.property
  have adj (x y : μ.Cell) : μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    grind
  let color (x : μ.Cell) := paint a b c d p x.val.1 x.val.2
  let grp (x : μ.Cell) := groupOf p x.val.1 x.val.2
  let C : μ.toSimpleGraph.Coloring ℕ := SimpleGraph.Coloring.mk color (by
    intro x y hxy he
    change paint a b c d p x.val.1 x.val.2 = paint a b c d p y.val.1 y.val.2 at he
    have hy := hx y
    obtain ⟨hne, hr | hcol⟩ := (adj _ _).mp hxy
    · have ne : x.val.2 ≠ y.val.2 := fun e => hne (Subtype.ext (Prod.ext hr e))
      rw [← hr] at hy he
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact row_ne hd hp (hx x) hy lt he
      · exact row_ne hd hp hy (hx x) lt he.symm
    · have ne : x.val.1 ≠ y.val.1 := fun e => hne (Subtype.ext (Prod.ext e hcol))
      rw [← hcol] at hy he
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact col_ne hab hp (hx x) hy lt he
      · exact col_ne hab hp hy (hx x) lt he.symm)
  refine optimal μ.toSimpleGraph C grp ?_ ?_
  · intro x y he hn
    exact (adj x y).mpr ⟨hn, same_line hgroup (hx x) (hx y) he⟩
  · intro x t ht
    have ho := hinit (grp x) t (color x) ht (present p (hx x))
    obtain ⟨i, j, hb, hg, he⟩ := realize hc ho
    exact ⟨⟨(i,j), (mem i j).mpr hb⟩, hg, he⟩

end FourArms20

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R2.H1 := by
  intro μ h11 hlt _ hheight _ hr
  have hrow : 1 < μ.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp h11
  have hcol : 1 < μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp h11
  have hmono : μ.colLen 1 ≤ μ.colLen 0 := by
    by_contra! hv
    have h : (μ.colLen 0, 1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hv
    have h0 : (μ.colLen 0, 0) ∈ μ := μ.up_left_mem le_rfl (by decide : 0 ≤ 1) h
    exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp h0)
  let a := μ.rowLen 0 - 2
  let b := μ.rowLen 1 - 2
  let c := μ.colLen 0 - 2
  let d := μ.colLen 1 - 2
  have ra : μ.rowLen 0 = a+2 := by dsimp [a]; omega
  have rb : μ.rowLen 1 = b+2 := by dsimp [b]; omega
  have cc : μ.colLen 0 = c+2 := by dsimp [c]; omega
  have cd : μ.colLen 1 = d+2 := by dsimp [d]; omega
  exact FourArms20.color_shape μ (by omega : b < a) (by omega : 0 < c)
    (by omega : d ≤ c) (FourArms20.shape μ ra rb cc cd hr)
