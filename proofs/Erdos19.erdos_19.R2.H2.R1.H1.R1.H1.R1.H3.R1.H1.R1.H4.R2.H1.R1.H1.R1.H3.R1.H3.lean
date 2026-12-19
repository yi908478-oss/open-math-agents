import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1

/-
A covering argument for the eight-point remainder in the third window.

The integer bounds force the support after deletion to have size eight.
Three remaining edges meet in three distinct points. Their union contains
a labeled triangle on 012, 034 and 135. The labels specify subsets of the
three edges, allowing edges that are larger than triples.

The normalized candidate list consists of 40 possible internal edges,
nine possible deleted edges, and 63 possible uncovered pairs. We separate
25 rows in turn. For each row, one table covers all remaining possibilities
when the row occurs. A final table covers the case where none occurs.

Two rows assigned the same color never intersect in exactly one point.
The kernel checks this condition and coverage of each list. Restricting
the table to the linear completion gives a proper coloring. We transport
it back and use the original family itself in the coverage conclusion.
-/


namespace WindowEight
open Finset
abbrev Edge := Finset (Fin 13)
abbrev Family := Finset Edge
def completed (F : Family) : Family :=
  F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)
def Good (F : Family) : Prop :=
  ∃ c : Edge → Fin 13, ∀ A B : Edge, A ∈ completed F → B ∈ completed F →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B
def relabel (e : Fin 13 ≃ Fin 13) (F : Family) : Family :=
  F.image (Finset.map e.toEmbedding)
end WindowEight

namespace WindowEight

open Finset

theorem loose (R : Family) (A : Edge) (sz : A.card = 8) (num : 5 ≤ R.card)
    (inside : ∀ t ∈ R, t ⊆ A) (big : ∀ t ∈ R, 3 ≤ t.card)
    (lin : ∀ t ∈ R, ∀ u ∈ R, t ≠ u → (t ∩ u).card ≤ 1) :
    ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ i ∈ a ∩ b, ∃ j ∈ a ∩ c, ∃ k ∈ b ∩ c, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_contra no
  -- Without a loose triangle, neighbours at different points are disjoint.
  have sep (a b c : Edge) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
      (ab : a ≠ b) (ac : a ≠ c) (i j : Fin 13)
      (ia : i ∈ a) (ib : i ∈ b) (ja : j ∈ a) (jc : j ∈ c) (ij : i ≠ j) :
      Disjoint b c := by
    have fab : i ∈ a ∩ b → j ∈ a ∩ b → i = j := card_le_one_iff.mp (lin a ha b hb ab)
    have fac : i ∈ a ∩ c → j ∈ a ∩ c → i = j := card_le_one_iff.mp (lin a ha c hc ac)
    have bc : b ≠ c := by
      intro eq
      subst c
      exact ij (fab (mem_inter.mpr ⟨ia, ib⟩) (mem_inter.mpr ⟨ja, jc⟩))
    refine disjoint_left.mpr ?_
    intro k kb kc
    have ik : i ≠ k := by
      intro eq
      subst k
      exact ij (fac (mem_inter.mpr ⟨ia, kc⟩) (mem_inter.mpr ⟨ja, jc⟩))
    have jk : j ≠ k := by
      intro eq
      subst k
      exact ij (fab (mem_inter.mpr ⟨ia, ib⟩) (mem_inter.mpr ⟨ja, kb⟩))
    exact no ⟨a, ha, b, hb, c, hc, ab, ac, bc, i, mem_inter.mpr ⟨ia, ib⟩,
      j, mem_inter.mpr ⟨ja, jc⟩, k, mem_inter.mpr ⟨kb, kc⟩, ij, ik, jk⟩
  let I (x : Fin 13) := R.filter fun t => x ∈ t
  -- Three spokes cover at least seven points. Any fourth edge meets
  -- their union twice, so two spokes would have to be disjoint.
  have low (o : Fin 13) : (I o).card ≤ 2 := by
    apply le_of_not_gt
    intro many
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp many
    obtain ⟨ar, oa⟩ := mem_filter.mp ha
    obtain ⟨br, ob⟩ := mem_filter.mp hb
    obtain ⟨cr, oc⟩ := mem_filter.mp hc
    have meet : ((a ∪ b) ∩ c).card ≤ 1 := by
      have sub : (a ∪ b) ∩ c ⊆ ({o} : Edge) := by
        intro x hx
        obtain ⟨hu, xc⟩ := mem_inter.mp hx
        apply mem_singleton.mpr
        rcases mem_union.mp hu with xa | xb
        · exact card_le_one_iff.mp (lin a ar c cr ac)
            (mem_inter.mpr ⟨xa, xc⟩) (mem_inter.mpr ⟨oa, oc⟩)
        · exact card_le_one_iff.mp (lin b br c cr bc)
            (mem_inter.mpr ⟨xb, xc⟩) (mem_inter.mpr ⟨ob, oc⟩)
      exact (card_le_card sub).trans_eq (card_singleton o)
    have cover : 7 ≤ (a ∪ b ∪ c).card := by
      have h1 := card_union_add_card_inter a b
      have h2 := card_union_add_card_inter (a ∪ b) c
      have h3 := lin a ar b br ab
      have sa := big a ar
      have sb := big b br
      have sc := big c cr
      omega
    have short : ({a, b, c} : Family).card ≤ 3 := card_le_three
    obtain ⟨t, tr, out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a, b, c} : Family).card < R.card by omega)
    have twice : 1 < (t ∩ (a ∪ b ∪ c)).card := by
      have h := card_union_add_card_inter t (a ∪ b ∪ c)
      have bound := card_le_card (union_subset (inside t tr)
        (union_subset (union_subset (inside a ar) (inside b br)) (inside c cr)))
      have large := big t tr
      omega
    have spoke (x : Fin 13) (hx : x ∈ a ∪ b ∪ c) :
        ∃ u ∈ R, t ≠ u ∧ o ∈ u ∧ x ∈ u := by
      simp only [mem_insert, mem_singleton] at out
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with h | h
        · exact ⟨a, ar, fun e => out (.inl e), oa, h⟩
        · exact ⟨b, br, fun e => out (.inr (.inl e)), ob, h⟩
      · exact ⟨c, cr, fun e => out (.inr (.inr e)), oc, h⟩
    obtain ⟨i, j, hi, hj, ij⟩ := one_lt_card_iff.mp twice
    obtain ⟨it, ih⟩ := mem_inter.mp hi
    obtain ⟨jt, jh⟩ := mem_inter.mp hj
    obtain ⟨u, ur, tu, ou, iu⟩ := spoke i ih
    obtain ⟨v, vr, tv, ov, jv⟩ := spoke j jh
    exact disjoint_left.mp (sep t u v tr ur vr tu tv i j it iu jt jv ij) ou ov
  -- At least fifteen incidences leave room for at most one point of degree one.
  have total : 15 ≤ ∑ x ∈ A, (I x).card := by
    calc
      15 ≤ ∑ _t ∈ R, (3 : ℕ) := by simp; omega
      _ ≤ ∑ t ∈ R, t.card := sum_le_sum big
      _ = ∑ t ∈ R, ∑ x ∈ A, if x ∈ t then (1 : ℕ) else 0 := by
        refine sum_congr rfl ?_
        intro t ht
        have eq : A.filter (fun x => x ∈ t) = t := by
          ext x
          exact mem_filter.trans ⟨And.right, fun h => ⟨inside t ht h, h⟩⟩
        rw [← sum_filter, eq]
        simp
      _ = ∑ x ∈ A, ∑ t ∈ R, if x ∈ t then (1 : ℕ) else 0 := sum_comm
      _ = ∑ x ∈ A, (I x).card := by
        refine sum_congr rfl ?_
        intro x _
        rw [← sum_filter]
        simp [I]
  have good : ∃ t ∈ R, ∀ x ∈ t, 1 < (I x).card := by
    by_contra bad
    have priv (t : Edge) (ht : t ∈ R) : ∃ x ∈ t, (I x).card ≤ 1 := by
      by_contra none
      exact bad ⟨t, ht, fun x hx => lt_of_not_ge fun h => none ⟨x, hx, h⟩⟩
    obtain ⟨a, b, ha, hb, ab⟩ := one_lt_card_iff.mp (show 1 < R.card by omega)
    obtain ⟨i, ia, pi⟩ := priv a ha
    obtain ⟨j, jb, pj⟩ := priv b hb
    have ji : j ≠ i := by
      intro eq
      subst j
      exact ab (card_le_one_iff.mp pi (mem_filter.mpr ⟨ha, ia⟩) (mem_filter.mpr ⟨hb, jb⟩))
    have hi := inside a ha ia
    have hj := mem_erase.mpr ⟨ji, inside b hb jb⟩
    have s1 := sum_erase_add A (fun x => (I x).card) hi
    have s2 := sum_erase_add (A.erase i) (fun x => (I x).card) hj
    have bound : ∑ x ∈ (A.erase i).erase j, (I x).card ≤
        ∑ _x ∈ (A.erase i).erase j, (2 : ℕ) := sum_le_sum fun x _ => low x
    simp [card_erase_of_mem hj, card_erase_of_mem hi, sz] at bound
    omega
  obtain ⟨t, tr, shared⟩ := good
  have other (x : Fin 13) (xt : x ∈ t) : ∃ a ∈ R, t ≠ a ∧ x ∈ a := by
    have more : 0 < ((I x).erase t).card := by
      rw [card_erase_of_mem (show t ∈ I x from mem_filter.mpr ⟨tr, xt⟩)]
      have := shared x xt
      omega
    obtain ⟨a, ha⟩ := card_pos.mp more
    obtain ⟨ne, ai⟩ := mem_erase.mp ha
    obtain ⟨ar, xa⟩ := mem_filter.mp ai
    exact ⟨a, ar, Ne.symm ne, xa⟩
  -- Three pairwise disjoint neighbouring edges would require nine points.
  obtain ⟨i, j, k, it, jt, kt, ij, ik, jk⟩ := two_lt_card_iff.mp (big t tr)
  obtain ⟨a, ar, ta, ia⟩ := other i it
  obtain ⟨b, br, tb, jb⟩ := other j jt
  obtain ⟨c, cr, tc, kc⟩ := other k kt
  have dab := sep t a b tr ar br ta tb i j it ia jt jb ij
  have dac := sep t a c tr ar cr ta tc i k it ia kt kc ik
  have dbc := sep t b c tr br cr tb tc j k jt jb kt kc jk
  have bound := card_le_card (union_subset
    (union_subset (inside a ar) (inside b br)) (inside c cr))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dac, dbc⟩),
    card_union_of_disjoint dab] at bound
  have sa := big a ar
  have sb := big b br
  have sc := big c cr
  omega

end WindowEight

namespace WindowEight

open Finset

theorem transfer (e : Fin 13 ≃ Fin 13) (F : Family)
    (h : Good (relabel e F)) : Good F := by
  have liftEdge (A : Edge) (hA : A ∈ completed F) :
      A.map e.toEmbedding ∈ completed (relabel e F) := by
    rcases mem_union.mp hA with ha | ha
    · exact mem_union_left _ (mem_image.mpr ⟨A, ha, rfl⟩)
    · obtain ⟨hp, hn⟩ := mem_filter.mp ha
      refine mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp hp).2⟩, ?_⟩)
      intro B hB hs
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
      exact hn b hb (map_subset_map.mp hs)
  obtain ⟨c, hc⟩ := h
  refine ⟨fun A => c (A.map e.toEmbedding), ?_⟩
  intro A B hA hB hne hi
  refine hc _ _ (liftEdge A hA) (liftEdge B hB)
    (fun hEq => hne (map_injective e.toEmbedding hEq)) ?_
  rw [← map_inter]
  exact map_nonempty.mpr hi

theorem map_linear (e : Fin 13 ≃ Fin 13) (R : Family)
    (lin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1) :
    ∀ a ∈ relabel e R, ∀ b ∈ relabel e R, a ≠ b → (a ∩ b).card ≤ 1 := by
  intro A hA B hB hne
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
  rw [← map_inter, card_map]
  exact lin a ha b hb (fun h => hne (congrArg (Finset.map e.toEmbedding) h))

end WindowEight

namespace WindowEight

open Finset

theorem frame8 (R : Family) (A B : Edge) (sz : A.card = 8) (num : 5 ≤ R.card)
    (inside : ∀ t ∈ R, t ⊆ A) (big : ∀ t ∈ R, 3 ≤ t.card)
    (lin : ∀ t ∈ R, ∀ u ∈ R, t ≠ u → (t ∩ u).card ≤ 1)
    (bSize : 4 ≤ B.card ∧ B.card ≤ 5) (both : (A ∪ B).card = 12) :
    ∃ e : Fin 13 ≃ Fin 13,
      A.map e.toEmbedding = {0, 1, 2, 3, 4, 5, 6, 7} ∧
      (B \ A).map e.toEmbedding = {8, 9, 10, 11} ∧
      (∃ t ∈ relabel e R, ({0, 1, 2} : Edge) ⊆ t) ∧
      (∃ t ∈ relabel e R, ({0, 3, 4} : Edge) ⊆ t) ∧
      (∃ t ∈ relabel e R, ({1, 3, 5} : Edge) ⊆ t) := by
  obtain ⟨a, ar, b, br, c, cr, ab, ac, bc, i, hi, j, hj, k, hk, ij, ik, jk⟩ :=
    loose R A sz num inside big lin
  obtain ⟨ia, ib⟩ := mem_inter.mp hi
  obtain ⟨ja, jc⟩ := mem_inter.mp hj
  obtain ⟨kb, kc⟩ := mem_inter.mp hk
  -- Each side has a point outside the other two sides, even for larger edges.
  have extra (s t u : Edge) (hs : s ∈ R) (ht : t ∈ R) (hu : u ∈ R)
      (st : s ≠ t) (su : s ≠ u) : ∃ x ∈ s, x ∉ t ∧ x ∉ u := by
    have few : ((s ∩ t) ∪ (s ∩ u)).card < s.card := by
      have bound := card_union_le (s ∩ t) (s ∩ u)
      have h1 := lin s hs t ht st
      have h2 := lin s hs u hu su
      have h3 := big s hs
      omega
    obtain ⟨x, xs, out⟩ := exists_mem_notMem_of_card_lt_card few
    exact ⟨x, xs, fun xt => out (mem_union_left _ (mem_inter.mpr ⟨xs, xt⟩)),
      fun xu => out (mem_union_right _ (mem_inter.mpr ⟨xs, xu⟩))⟩
  obtain ⟨x, xa, xb, xc⟩ := extra a b c ar br cr ab ac
  obtain ⟨y, yb, ya, yc⟩ := extra b a c br ar cr ab.symm bc
  obtain ⟨z, zc, za, zb⟩ := extra c a b cr ar br ac.symm bc.symm
  let S : Edge := {x, y, z, i, j, k}
  have inA : S ⊆ A := by
    simp only [S, insert_subset_iff, singleton_subset_iff]
    exact ⟨inside a ar xa, inside b br yb, inside c cr zc, inside a ar ia,
      inside a ar ja, inside b br kb⟩
  have six : S.card = 6 := by
    have ne {p q : Fin 13} {s : Edge} (hp : p ∉ s) (hq : q ∈ s) : p ≠ q :=
      fun eq => hp (eq.symm ▸ hq)
    simp [S, card_insert_of_notMem, ne xb yb, ne xc zc, ne xb ib, ne xc jc, ne xb kb,
      ne yc zc, ne ya ia, ne ya ja, ne yc kc, ne za ia, ne za ja, ne zb kb, ij, ik, jk]
  obtain ⟨d, g, _, left⟩ := card_eq_two.mp
    (show (A \ S).card = 2 by rw [card_sdiff_of_subset inA, sz, six])
  have listA : A = S ∪ {d, g} := by rw [← left, union_sdiff_of_subset inA]
  -- The two support sizes already determine the number of new vertices.
  obtain ⟨_, _⟩ := bSize
  have four : (B \ A).card = 4 := by
    have h := card_union_of_disjoint (show Disjoint A (B \ A) from disjoint_sdiff)
    rw [union_sdiff_self_eq_union, both, sz] at h
    omega
  obtain ⟨u, v, w, l, _, _, _, _, _, _, listB⟩ := card_eq_four.mp four
  have all13 : (univ : Edge).card = 13 := by decide
  obtain ⟨r, _, hr⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∪ B).card < (univ : Edge).card by omega)
  have full : insert r (A ∪ (B \ A)) = univ := by
    rw [union_sdiff_self_eq_union]
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem hr, both, all13]
  -- List the vertices in the desired order and invert this enumeration.
  let f : Fin 13 → Fin 13 := fun n =>
    match n.val with
    | 0 => i
    | 1 => j
    | 2 => x
    | 3 => k
    | 4 => y
    | 5 => z
    | 6 => d
    | 7 => g
    | 8 => u
    | 9 => v
    | 10 => w
    | 11 => l
    | _ => r
  have surj : Function.Surjective f := by
    have mem (n : Fin 13) : f n ∈ univ.image f := mem_image.mpr ⟨n, mem_univ n, rfl⟩
    have cover : insert r (A ∪ (B \ A)) ⊆ univ.image f := by
      rw [listB, listA]
      simp only [S, insert_subset_iff, union_subset_iff, singleton_subset_iff]
      exact ⟨mem 12, ⟨⟨mem 2, mem 4, mem 5, mem 0, mem 1, mem 3⟩, mem 6, mem 7⟩,
        mem 8, mem 9, mem 10, mem 11⟩
    rw [full] at cover
    intro p
    obtain ⟨n, _, hn⟩ := mem_image.mp (cover (mem_univ p))
    exact ⟨n, hn⟩
  let e := (Equiv.ofBijective f surj.bijective_of_finite).symm
  have inv (n : Fin 13) : e.toEmbedding (f n) = n := e.apply_symm_apply n
  have side (t : Edge) (ht : t ∈ R) (p q s : Fin 13)
      (hp : f p ∈ t) (hq : f q ∈ t) (hs : f s ∈ t) :
      ∃ h ∈ relabel e R, ({p, q, s} : Edge) ⊆ h := by
    refine ⟨t.map e.toEmbedding, mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_map.mpr ⟨f p, hp, inv p⟩, mem_map.mpr ⟨f q, hq, inv q⟩,
      mem_map.mpr ⟨f s, hs, inv s⟩⟩
  refine ⟨e, ?_, ?_, side a ar 0 1 2 ia ja xa, side b br 0 3 4 ib kb yb,
    side c cr 1 3 5 jc kc zc⟩
  · rw [show A = ({f 2, f 4, f 5, f 0, f 1, f 3} : Edge) ∪ {f 6, f 7} from listA]
    simp only [map_union, map_insert, map_singleton, inv]
    decide
  · rw [show B \ A = {f 8, f 9, f 10, f 11} from listB]
    simp only [map_insert, map_singleton, inv]

end WindowEight

namespace WindowEight

open Finset

theorem apply8 (R : Family) (A B : Edge) (sz : A.card = 8) (num : 5 ≤ R.card)
    (inside : ∀ t ∈ R, t ⊆ A) (big : ∀ t ∈ R, 3 ≤ t.card ∧ t.card ≤ 5)
    (lin : ∀ t ∈ R, ∀ u ∈ R, t ≠ u → (t ∩ u).card ≤ 1)
    (bSize : 4 ≤ B.card ∧ B.card ≤ 5) (both : (A ∪ B).card = 12)
    (allLin : ∀ t ∈ insert B R, ∀ u ∈ insert B R, t ≠ u → (t ∩ u).card ≤ 1)
    (fixed : ∀ Q : Family, ∀ X : Edge,
      (∀ t ∈ Q, t ⊆ ({0, 1, 2, 3, 4, 5, 6, 7} : Edge)) →
      (∀ t ∈ Q, 3 ≤ t.card ∧ t.card ≤ 5) →
      (∀ a ∈ insert X Q, ∀ b ∈ insert X Q, a ≠ b → (a ∩ b).card ≤ 1) →
      X \ ({0, 1, 2, 3, 4, 5, 6, 7} : Edge) = {8, 9, 10, 11} → X.card ≤ 5 →
      (∃ t ∈ Q, ({0, 1, 2} : Edge) ⊆ t) →
      (∃ t ∈ Q, ({0, 3, 4} : Edge) ⊆ t) →
      (∃ t ∈ Q, ({1, 3, 5} : Edge) ⊆ t) → Good (insert X Q)) :
    Good (insert B R) := by
  obtain ⟨e, eA, eBA, h₁, h₂, h₃⟩ :=
    frame8 R A B sz num inside (fun t ht => (big t ht).1) lin bSize both
  have ren : relabel e (insert B R) = insert (B.map e.toEmbedding) (relabel e R) := by
    unfold relabel
    rw [image_insert]
  have mapped := map_linear e (insert B R) allLin
  rw [ren] at mapped
  apply transfer e
  rw [ren]
  refine fixed (relabel e R) (B.map e.toEmbedding) ?_ ?_ mapped ?_ ?_ h₁ h₂ h₃
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [← eA]
    exact map_subset_map.mpr (inside s hs)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [card_map]
    exact big s hs
  · rw [← eA, ← Finset.map_sdiff]
    exact eBA
  · rw [card_map]
    exact bSize.2

end WindowEight

namespace WindowEight

open Finset

theorem linear_completed (F : Family)
    (lin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) :
    ∀ a ∈ completed F, ∀ b ∈ completed F, a ≠ b → (a ∩ b).card ≤ 1 := by
  have pair (x y : Edge) (hx : x ∈ (univ.powersetCard 2).filter
      (fun z => ∀ t ∈ F, ¬ z ⊆ t)) (hy : y ∈ completed F) (ne : x ≠ y) :
      (x ∩ y).card ≤ 1 := by
    obtain ⟨hp, uncovered⟩ := mem_filter.mp hx
    have sx := (mem_powersetCard.mp hp).2
    by_contra bad
    have eq : x ∩ y = x :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have sub : x ⊆ y := by
      intro i hi
      exact (mem_inter.mp (show i ∈ x ∩ y from eq.symm ▸ hi)).2
    rcases mem_union.mp hy with hy | hy
    · exact uncovered y hy sub
    · have sy := (mem_powersetCard.mp (mem_filter.mp hy).1).2
      exact ne (eq_of_subset_of_card_le sub (by omega))
  intro a ha b hb ne
  rcases mem_union.mp ha with ha | ha
  · rcases mem_union.mp hb with hb | hb
    · exact lin a ha b hb ne
    · rw [inter_comm]
      exact pair b a hb (mem_union_left _ ha) ne.symm
  · exact pair a b ha hb ne

end WindowEight

namespace WindowEight

open Finset

def internals8 : List (List (Fin 13)) :=
  [[0,1,2], [0,3,4], [0,5,6], [0,5,7], [0,6,7],
   [1,3,5], [1,4,6], [1,4,7], [1,6,7], [2,3,6],
   [2,3,7], [2,4,5], [2,4,6], [2,4,7], [2,5,6],
   [2,5,7], [2,6,7], [3,6,7], [4,5,6], [4,5,7],
   [4,6,7], [5,6,7], [0,1,2,6], [0,1,2,7], [0,3,4,6],
   [0,3,4,7], [0,5,6,7], [1,3,5,6], [1,3,5,7], [1,4,6,7],
   [2,3,6,7], [2,4,5,6], [2,4,5,7], [2,4,6,7], [2,5,6,7],
   [4,5,6,7], [0,1,2,6,7], [0,3,4,6,7], [1,3,5,6,7], [2,4,5,6,7]]

private def eightPoints : List (Fin 13) := [0,1,2,3,4,5,6,7]

-- A list-only enumeration keeps the finite check independent of Finset equality.
private def subsequences8 : List (Fin 13) → List (List (Fin 13))
  | [] => [[]]
  | x :: xs =>
    let tail := subsequences8 xs
    tail ++ tail.map (x :: ·)

private theorem filter_mem8 (p : Fin 13 → Bool) (xs : List (Fin 13)) :
    xs.filter p ∈ subsequences8 xs := by
  induction xs with
  | nil => simp [subsequences8]
  | cons x xs ih =>
    cases h : p x <;> simp [subsequences8, h, ih]

private def compatible8 (l g : List (Fin 13)) : Bool :=
  decide ((g.filter fun i => l.contains i).length ≤ 1) || g.all fun i => l.contains i

private def admissible8 (l : List (Fin 13)) : Bool :=
  decide (3 ≤ l.length) && decide (l.length ≤ 5) &&
    compatible8 l [0,1,2] && compatible8 l [0,3,4] && compatible8 l [1,3,5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pool_check8 : ((subsequences8 eightPoints).all fun l =>
    !(admissible8 l) || internals8.contains l) = true := by decide +kernel

theorem in_pool8 (R : Family)
    (inside : ∀ t ∈ R, t ⊆ ({0,1,2,3,4,5,6,7} : Edge))
    (big : ∀ t ∈ R, 3 ≤ t.card ∧ t.card ≤ 5)
    (lin : ∀ t ∈ R, ∀ u ∈ R, t ≠ u → (t ∩ u).card ≤ 1)
    (ha : ∃ t ∈ R, ({0,1,2} : Edge) ⊆ t)
    (hb : ∃ t ∈ R, ({0,3,4} : Edge) ⊆ t)
    (hc : ∃ t ∈ R, ({1,3,5} : Edge) ⊆ t)
    (t : Edge) (ht : t ∈ R) : ∃ l ∈ internals8, l.toFinset = t := by
  let l := eightPoints.filter fun x => decide (x ∈ t)
  have sub : t ⊆ eightPoints.toFinset := by simpa [eightPoints] using inside t ht
  have eq : l.toFinset = t := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (sub h), h⟩⟩
  have size : l.length = t.card := by
    have nd : eightPoints.Nodup := by decide
    exact (List.toFinset_card_of_nodup (nd.filter _)).symm.trans (congrArg card eq)
  have compatible (g : List (Fin 13)) (nd : g.Nodup)
      (covered : ∃ u ∈ R, g.toFinset ⊆ u) : compatible8 l g = true := by
    obtain ⟨u, hu, gu⟩ := covered
    rw [compatible8, Bool.or_eq_true]
    by_cases same : t = u
    · right
      refine List.all_eq_true.mpr ?_
      intro i hi
      apply List.contains_iff_mem.mpr
      apply List.mem_toFinset.mp
      rw [eq, same]
      exact gu (List.mem_toFinset.mpr hi)
    · left
      have overlap : (g.filter fun i => l.contains i).toFinset ⊆ t ∩ u := by
        intro i hi
        obtain ⟨ig, il⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
        have h : i ∈ l.toFinset := List.mem_toFinset.mpr (List.contains_iff_mem.mp il)
        rw [eq] at h
        exact mem_inter.mpr ⟨h, gu (List.mem_toFinset.mpr ig)⟩
      have bound := (card_le_card overlap).trans (lin t ht u hu same)
      rw [List.toFinset_card_of_nodup (nd.filter _)] at bound
      exact decide_eq_true bound
  have valid : admissible8 l = true := by
    simp only [admissible8, Bool.and_eq_true, decide_eq_true_eq, size]
    exact ⟨⟨⟨big t ht, compatible [0,1,2] (by decide) (by simpa using ha)⟩,
      compatible [0,3,4] (by decide) (by simpa using hb)⟩,
      compatible [1,3,5] (by decide) (by simpa using hc)⟩
  have hit := List.all_eq_true.mp pool_check8 l (filter_mem8 _ _)
  simp only [valid, Bool.not_true, Bool.false_or] at hit
  exact ⟨l, List.contains_iff_mem.mp hit, eq⟩

end WindowEight

namespace WindowEight
open Finset

/-- A four-point exterior block, optionally extended by one inside point. -/
def outer8 : List (List (Fin 13)) :=
  [[8,9,10,11], [0,8,9,10,11], [1,8,9,10,11],
   [2,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11],
   [5,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11]]

/-- Pairs not contained in any of the three fixed triples or the exterior block. -/
def pairs8 : List (List (Fin 13)) :=
  [[0,5], [0,6], [0,7], [0,8], [0,9], [0,10], [0,11], [0,12],
   [1,4], [1,6], [1,7], [1,8], [1,9], [1,10], [1,11], [1,12],
   [2,3], [2,4], [2,5], [2,6], [2,7], [2,8], [2,9], [2,10],
   [2,11], [2,12], [3,6], [3,7], [3,8], [3,9], [3,10], [3,11],
   [3,12], [4,5], [4,6], [4,7], [4,8], [4,9], [4,10], [4,11],
   [4,12], [5,6], [5,7], [5,8], [5,9], [5,10], [5,11], [5,12],
   [6,7], [6,8], [6,9], [6,10], [6,11], [6,12], [7,8], [7,9],
   [7,10], [7,11], [7,12], [8,12], [9,12], [10,12], [11,12]]

private theorem extensions8 :
    (([0,1,2,3,4,5,6,7] : List (Fin 13)).all fun i =>
      outer8.contains [i,8,9,10,11]) = true := by decide +kernel

theorem in_outer8 (X : Edge)
    (cut : X \ ({0,1,2,3,4,5,6,7} : Edge) = {8,9,10,11})
    (lim : X.card ≤ 5) : ∃ l ∈ outer8, l.toFinset = X := by
  let R : Edge := {8,9,10,11}
  have sub : R ⊆ X := by
    change ({8,9,10,11} : Edge) ⊆ X
    rw [← cut]
    exact sdiff_subset
  have four : R.card = 4 := by simp [R]
  have small : (X \ R).card ≤ 1 := by
    rw [card_sdiff_of_subset sub, four]
    omega
  have recover := sdiff_union_of_subset sub
  by_cases h : (X \ R).card = 0
  · rw [card_eq_zero.mp h, empty_union] at recover
    refine ⟨[8,9,10,11], List.contains_iff_mem.mp (by decide +kernel), ?_⟩
    simpa [R] using recover
  obtain ⟨i, hi⟩ := card_eq_one.mp (show (X \ R).card = 1 by omega)
  have hm : i ∈ X \ R := hi.symm ▸ mem_singleton_self i
  have inside : i ∈ ({0,1,2,3,4,5,6,7} : Edge) := by
    by_contra outside
    apply (mem_sdiff.mp hm).2
    change i ∈ ({8,9,10,11} : Edge)
    rw [← cut]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1, outside⟩
  have listed := List.all_eq_true.mp extensions8 i
    (List.mem_toFinset.mp (by simpa using inside))
  rw [hi, singleton_union] at recover
  refine ⟨[i,8,9,10,11], List.contains_iff_mem.mp listed, ?_⟩
  simpa [R] using recover

private def both8 (i j : Fin 13) (a : List (Fin 13)) : Bool :=
  a.contains i && a.contains j

private def accounts8 (i j : Fin 13) : Bool :=
  decide (j ≤ i) || both8 i j [0,1,2] || both8 i j [0,3,4] ||
    both8 i j [1,3,5] || both8 i j [8,9,10,11] || pairs8.contains [i,j]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pair_check8 :
    ((List.finRange 13).all fun i => (List.finRange 13).all fun j =>
      accounts8 i j) = true := by decide +kernel

private theorem both8_subset {i j : Fin 13} {a : List (Fin 13)}
    (h : both8 i j a = true) : ({i,j} : Edge) ⊆ a.toFinset := by
  simp only [both8, Bool.and_eq_true] at h
  obtain ⟨hi,hj⟩ := h
  exact insert_subset (List.mem_toFinset.mpr (List.contains_iff_mem.mp hi))
    (singleton_subset_iff.mpr (List.mem_toFinset.mpr (List.contains_iff_mem.mp hj)))

private theorem ordered_pair8 (i j : Fin 13) (lt : i < j)
    (ha : ¬ ({i,j} : Edge) ⊆ {0,1,2}) (hb : ¬ ({i,j} : Edge) ⊆ {0,3,4})
    (hc : ¬ ({i,j} : Edge) ⊆ {1,3,5}) (hd : ¬ ({i,j} : Edge) ⊆ {8,9,10,11}) :
    ∃ l ∈ pairs8, l.toFinset = ({i,j} : Edge) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pair_check8 i (by simp)) j (by simp)
  simp only [accounts8, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((((ge|a)|b)|c)|d)|yes
  · exact (not_le_of_gt lt ge).elim
  · exact (ha (by simpa using both8_subset a)).elim
  · exact (hb (by simpa using both8_subset b)).elim
  · exact (hc (by simpa using both8_subset c)).elim
  · exact (hd (by simpa using both8_subset d)).elim
  · exact ⟨[i,j], List.contains_iff_mem.mp yes, by simp⟩

theorem in_pairs8 (t : Edge) (sz : t.card = 2)
    (ha : ¬ t ⊆ {0,1,2}) (hb : ¬ t ⊆ {0,3,4})
    (hc : ¬ t ⊆ {1,3,5}) (hd : ¬ t ⊆ {8,9,10,11}) :
    ∃ l ∈ pairs8, l.toFinset = t := by
  obtain ⟨i,j,d,rfl⟩ := card_eq_two.mp sz
  rcases lt_or_gt_of_ne d with lt|gt
  · exact ordered_pair8 i j lt ha hb hc hd
  · rw [pair_comm] at ha hb hc hd ⊢
    exact ordered_pair8 j i gt ha hb hc hd

end WindowEight

namespace WindowEight
open Finset

abbrev Row := List (Fin 13)
abbrev Rows := List Row

private def Covers (F : Family) (P : Rows) : Prop :=
  ∀ x ∈ completed F, ∃ a ∈ P, a.toFinset = x

private def Solves (P : Rows) : Prop :=
  ∀ F : Family, (∀ a ∈ completed F, ∀ b ∈ completed F, a ≠ b → (a ∩ b).card ≤ 1) →
    Covers F P → Good F

/- If the pivot is present, discard every different row sharing at least
two points with it. If it is absent, discard the pivot itself. -/
private def keep (p a : Row) : Bool :=
  decide ((p.filter fun i => a.contains i).length ≤ 1) ||
    ((p.all fun i => a.contains i) && (a.all fun i => p.contains i))

private theorem peel (p : Row) (L : Rows) (np : p.Nodup)
    (yes : Solves ((p :: L).filter (keep p))) (no : Solves L) :
    Solves (p :: L) := by
  intro F lin cov
  by_cases hp : p.toFinset ∈ completed F
  · apply yes F lin
    intro x hx
    obtain ⟨a,ha,e⟩ := cov x hx
    refine ⟨a,List.mem_filter.mpr ⟨ha,?_⟩,e⟩
    rw [keep, Bool.or_eq_true]
    by_cases eq : p.toFinset = x
    · right
      have h : p.toFinset = a.toFinset := eq.trans e.symm
      simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
      constructor
      · intro i hi
        apply List.mem_toFinset.mp
        rw [←h]
        exact List.mem_toFinset.mpr hi
      · intro i hi
        apply List.mem_toFinset.mp
        rw [h]
        exact List.mem_toFinset.mpr hi
    · left
      have sub : (p.filter fun i => a.contains i).toFinset ⊆ p.toFinset ∩ x := by
        intro i hi
        obtain ⟨ip,ia⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
        rw [←e]
        exact mem_inter.mpr ⟨List.mem_toFinset.mpr ip,
          List.mem_toFinset.mpr (List.contains_iff_mem.mp ia)⟩
      have b := (card_le_card sub).trans (lin _ hp _ hx eq)
      rw [List.toFinset_card_of_nodup (np.filter _)] at b
      exact decide_eq_true b
  · apply no F lin
    intro x hx
    obtain ⟨a,ha,e⟩ := cov x hx
    rcases List.mem_cons.mp ha with rfl|h
    · exact (hp (e.symm ▸ hx)).elim
    · exact ⟨a,h,e⟩

private def safe (a b : Row) : Bool :=
  a.all fun x => !(b.contains x) || a.any fun y => y != x && b.contains y

private def checked (P : Rows) (packet : Fin 13 → Rows) : Bool :=
  ((List.finRange 13).all fun i => (packet i).all fun a =>
    (packet i).all fun b => safe a b) &&
  (P.all fun a => (List.finRange 13).any fun i => (packet i).contains a)

private theorem by_colors (P : Rows) (packet : Fin 13 → Rows)
    (verified : checked P packet = true) : Solves P := by
  classical
  simp only [checked, Bool.and_eq_true] at verified
  intro F lin cov
  have has (t : Edge) (ht : t ∈ completed F) :
      ∃ i : Fin 13, ∃ a ∈ packet i, a.toFinset = t := by
    obtain ⟨a,ha,eq⟩ := cov t ht
    obtain ⟨i,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp verified.2 a ha)
    exact ⟨i,a,List.contains_iff_mem.mp ok,eq⟩
  let color (t : Edge) : Fin 13 :=
    if h : t ∈ completed F then Classical.choose (has t h) else 0
  have ok (t : Edge) (ht : t ∈ completed F) : ∃ a ∈ packet (color t), a.toFinset = t := by
    dsimp only [color]
    rw [dif_pos ht]
    exact Classical.choose_spec (has t ht)
  refine ⟨color, ?_⟩
  intro a b ha hb ne hit eq
  obtain ⟨u,hu,eu⟩ := ok a ha
  obtain ⟨v,hv,ev⟩ := ok b hb
  rw [eq] at hu
  have hc := List.all_eq_true.mp verified.1 (color b) (by simp)
  have good := List.all_eq_true.mp (List.all_eq_true.mp hc u hu) v hv
  have one := le_antisymm (lin a ha b hb ne) (Finset.card_pos.mpr hit)
  rw [←eu,←ev] at one
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  have mem : x ∈ u.toFinset ∩ v.toFinset := hx.symm ▸ mem_singleton_self x
  obtain ⟨xa,xb⟩ := mem_inter.mp mem
  have rule := List.all_eq_true.mp good x (List.mem_toFinset.mp xa)
  have here := List.contains_iff_mem.mpr (List.mem_toFinset.mp xb)
  simp only [here, Bool.not_true, Bool.false_or] at rule
  obtain ⟨y,ya,hy⟩ := List.any_eq_true.mp rule
  simp only [Bool.and_eq_true] at hy
  obtain ⟨hne,yb⟩ := hy
  have ym : y ∈ u.toFinset ∩ v.toFinset := mem_inter.mpr
    ⟨List.mem_toFinset.mpr ya, List.mem_toFinset.mpr (List.contains_iff_mem.mp yb)⟩
  rw [hx,mem_singleton] at ym
  simp [ym] at hne

end WindowEight

namespace WindowEight
open Finset

/- The order of the first 25 rows is the order of the case split.
Each positive branch and the final negative branch has its own table.
All entries, case coverage and color constraints are checked below. -/
private def rows25 : Rows := [[0,1,2], [2,3], [1,4], [2,4], [0,3,4], [0,5], [2,5], [1,3,5], [4,5], [0,6], [1,6], [2,6], [3,6], [2,3,6], [4,6], [1,4,6], [5,6], [2,5,6], [4,5,6], [0,7], [1,7], [2,7], [3,7], [2,3,7], [4,7], [1,4,7], [2,4,7], [5,7], [0,5,7], [4,5,7], [6,7], [0,6,7], [1,6,7], [3,6,7], [0,8], [1,8], [2,8], [3,8], [4,8], [5,8], [6,8], [7,8], [0,9], [1,9], [2,9], [3,9], [4,9], [5,9], [6,9], [7,9], [0,10], [1,10], [2,10], [3,10], [4,10], [5,10], [6,10], [7,10], [0,11], [1,11], [2,11], [3,11], [4,11], [5,11], [6,11], [7,11], [8,9,10,11], [0,8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [0,12], [1,12], [2,12], [3,12], [4,12], [5,12], [6,12], [7,12], [8,12], [9,12], [10,12], [11,12]]
private def paint25 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[3,7], [8,9,10,11], [0,8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [4,8,9,10,11], [5,8,9,10,11], [6,12]]
  | 1 => [[2,6], [2,3,6], [7,8], [0,9], [1,10], [5,11], [4,12]]
  | 2 => [[4,7], [4,5,7], [6,8], [2,9], [3,10], [0,11], [1,12]]
  | 3 => [[6,7], [0,6,7], [1,6,7], [3,6,7], [5,8], [4,9], [2,11], [10,12]]
  | 4 => [[0,3,4], [2,5], [1,6], [7,10], [9,12]]
  | 5 => [[0,5], [3,6], [1,8], [7,9], [2,10], [4,11]]
  | 6 => [[0,1,2], [4,5], [4,5,6], [7,11], [7,8,9,10,11], [3,12]]
  | 7 => [[0,6], [2,7], [2,3,7], [4,8], [1,9], [5,10], [11,12]]
  | 8 => [[1,7], [1,4,7], [2,8], [6,9], [0,10], [3,11], [5,12]]
  | 9 => [[5,6], [2,5,6], [0,8], [3,9], [4,10], [1,11], [7,12]]
  | 10 => [[4,6], [1,4,6], [5,7], [0,5,7], [3,8], [3,8,9,10,11], [2,12]]
  | 11 => [[2,3], [1,4], [0,7], [5,9], [6,11], [8,12]]
  | _ => [[2,4], [1,3,5], [2,4,7], [6,10], [6,8,9,10,11], [0,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready25 : Solves rows25 := by
  exact by_colors _ paint25 (by decide +kernel)

private def rows24 : Rows := [0,5,6] :: rows25
private def paint24 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,3,4], [6,8], [1,9], [7,10], [2,11], [5,12]]
  | 1 => [[0,7], [2,8], [6,9], [4,10], [3,11], [1,12]]
  | 2 => [[1,3,5], [7,9], [6,10], [4,11], [2,12]]
  | 3 => [[3,7], [2,3,7], [4,8], [0,9], [1,10], [5,11], [6,12]]
  | 4 => [[3,6], [4,7], [1,4,7], [4,5,7], [2,10], [0,11], [8,12]]
  | 5 => [[0,8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [4,12]]
  | 6 => [[2,6], [2,3,6], [1,8], [4,9], [5,10], [7,11], [0,12]]
  | 7 => [[2,4], [6,7], [3,6,7], [0,8], [5,9], [1,11], [10,12]]
  | 8 => [[1,6], [2,7], [2,4,7], [5,8], [3,10]]
  | 9 => [[2,5], [1,7], [1,6,7], [8,9,10,11], [4,8,9,10,11], [3,12]]
  | 10 => [[2,3], [1,4], [0,5,6], [7,8], [9,12]]
  | 11 => [[4,6], [1,4,6], [5,7], [3,8], [2,9], [0,10], [11,12]]
  | _ => [[0,1,2], [4,5], [3,9], [6,11], [7,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready24 : Solves rows24 := by
  exact peel [0,5,6] rows25 (by decide) (by_colors _ paint24 (by decide +kernel)) ready25

private def rows23 : Rows := [2,5,7] :: rows24
private def paint23 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[1,3,5], [0,7], [8,9,10,11], [2,8,9,10,11], [6,12]]
  | 1 => [[4,5], [2,6], [2,3,6], [1,7], [0,10], [8,12]]
  | 2 => [[0,1,2], [4,6], [4,5,6], [3,8], [7,9], [10,12]]
  | 3 => [[1,6], [1,4,6], [5,8], [0,9], [2,10], [7,11], [3,12]]
  | 4 => [[5,6], [0,5,6], [7,8], [3,9], [4,10], [1,11], [2,12]]
  | 5 => [[2,4], [0,6], [1,8], [5,9], [7,10], [3,11]]
  | 6 => [[6,7], [0,6,7], [1,6,7], [3,6,7], [4,9], [2,11], [5,12]]
  | 7 => [[4,7], [6,8], [2,9], [3,10], [0,11], [1,12]]
  | 8 => [[0,5], [3,7], [4,8], [1,9], [6,10], [11,12]]
  | 9 => [[3,6], [2,5,7], [4,11], [4,8,9,10,11], [0,12]]
  | 10 => [[0,3,4], [2,8], [6,9], [1,10], [5,11], [7,12]]
  | 11 => [[0,8,9,10,11], [1,8,9,10,11], [3,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [4,12]]
  | _ => [[2,3], [1,4], [1,4,7], [0,8], [5,10], [6,11], [9,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready23 : Solves rows23 := by
  exact peel [2,5,7] rows24 (by decide) (by_colors _ paint23 (by decide +kernel)) ready24

private def rows22 : Rows := [2,4,6] :: rows23
private def paint22 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,5], [4,7], [1,8], [2,10], [6,11], [3,12]]
  | 1 => [[6,7], [0,6,7], [3,6,7], [5,8], [4,9], [2,11], [1,12]]
  | 2 => [[2,5], [0,6], [3,8], [7,10], [4,11], [9,12]]
  | 3 => [[5,6], [0,5,6], [3,7], [4,8], [1,9], [10,12]]
  | 4 => [[0,3,4], [6,8], [7,9], [1,10], [5,11], [2,12]]
  | 5 => [[1,4], [0,7], [5,9], [6,10], [3,11], [8,12]]
  | 6 => [[2,7], [2,3,7], [2,5,7], [0,8], [6,9], [4,10], [1,11]]
  | 7 => [[2,3], [1,7], [1,4,7], [1,6,7], [0,9], [0,8,9,10,11], [5,12]]
  | 8 => [[5,7], [0,5,7], [4,5,7], [2,9], [3,10], [6,12]]
  | 9 => [[8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [0,12]]
  | 10 => [[0,1,2], [3,6], [5,10], [7,11], [4,12]]
  | 11 => [[1,3,5], [2,4,6], [7,8], [0,10], [11,12]]
  | _ => [[4,5], [1,6], [2,8], [3,9], [0,11], [7,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready22 : Solves rows22 := by
  exact peel [2,4,6] rows23 (by decide) (by_colors _ paint22 (by decide +kernel)) ready23

private def rows21 : Rows := [2,4,5] :: rows22
private def paint21 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[5,7], [8,9,10,11], [0,8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [6,12]]
  | 1 => [[1,4], [2,7], [2,3,7], [6,8], [0,9], [5,10], [11,12]]
  | 2 => [[6,7], [0,6,7], [2,8], [4,9], [3,10], [1,11], [5,12]]
  | 3 => [[0,1,2], [4,6], [5,8], [7,10], [3,11], [9,12]]
  | 4 => [[1,6], [1,4,6], [1,6,7], [0,8], [3,9], [2,11], [10,12]]
  | 5 => [[2,3], [0,6], [0,5,6], [7,8], [7,8,9,10,11], [4,12]]
  | 6 => [[0,7], [0,5,7], [1,8], [6,9], [2,10], [4,11], [3,12]]
  | 7 => [[0,3,4], [2,6], [1,10], [5,11], [7,12]]
  | 8 => [[1,3,5], [4,7], [6,10], [6,8,9,10,11], [2,12]]
  | 9 => [[5,6], [4,8], [2,9], [0,10], [7,11]]
  | 10 => [[2,4,5], [3,7], [3,6,7], [1,9], [0,11], [8,12]]
  | 11 => [[0,5], [3,8], [7,9], [4,10], [6,11], [1,12]]
  | _ => [[3,6], [2,3,6], [1,7], [1,4,7], [5,9], [5,8,9,10,11], [0,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready21 : Solves rows21 := by
  exact peel [2,4,5] rows22 (by decide) (by_colors _ paint21 (by decide +kernel)) ready22

private def rows20 : Rows := [1,3,5,7] :: rows21
private def paint20 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,3,4], [6,7], [1,8,9,10,11], [5,8,9,10,11], [2,12]]
  | 1 => [[1,4], [0,6], [0,6,7], [2,10], [5,11], [9,12]]
  | 2 => [[1,3,5,7], [0,8], [6,9], [2,11], [4,12]]
  | 3 => [[4,7], [2,8], [5,9], [6,10], [1,11], [3,12]]
  | 4 => [[2,7], [5,8], [3,9], [4,10], [6,11], [0,12]]
  | 5 => [[5,6], [0,5,6], [4,5,6], [7,8], [2,9], [1,10], [11,12]]
  | 6 => [[2,4], [2,4,5], [2,4,7], [6,8], [0,9], [3,11], [10,12]]
  | 7 => [[2,3], [4,5], [1,6], [0,10], [0,8,9,10,11], [7,12]]
  | 8 => [[0,1,2], [3,6], [7,9], [5,10], [4,11], [8,12]]
  | 9 => [[0,5], [8,9,10,11], [2,8,9,10,11], [4,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [1,12]]
  | 10 => [[2,6], [2,3,6], [2,5,6], [4,8], [1,9], [7,10], [0,11]]
  | 11 => [[4,6], [1,4,6], [2,4,6], [0,7], [3,8], [3,8,9,10,11], [5,12]]
  | _ => [[2,5], [1,8], [4,9], [3,10], [7,11], [6,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready20 : Solves rows20 := by
  exact peel [1,3,5,7] rows21 (by decide) (by_colors _ paint20 (by decide +kernel)) ready21

private def rows19 : Rows := [0,1,2,6] :: rows20
private def paint19 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[2,7], [2,3,7], [0,8], [4,9], [6,10], [1,11], [5,12]]
  | 1 => [[4,6], [0,7], [1,8], [2,10], [5,11], [9,12]]
  | 2 => [[4,7], [1,4,7], [2,4,7], [3,8], [5,9], [0,10], [6,11]]
  | 3 => [[3,6], [5,7], [0,5,7], [2,5,7], [4,11], [4,8,9,10,11], [1,12]]
  | 4 => [[3,7], [1,3,5,7], [3,6,7], [2,9], [4,10], [0,11], [8,12]]
  | 5 => [[0,3,4], [2,5], [7,9], [7,8,9,10,11], [6,12]]
  | 6 => [[2,3], [6,7], [4,8], [1,9], [5,10], [11,12]]
  | 7 => [[1,3,5], [6,8], [0,9], [7,10], [2,11], [4,12]]
  | 8 => [[5,6], [4,5,6], [1,7], [3,10], [3,8,9,10,11], [2,12]]
  | 9 => [[0,1,2,6], [5,8], [5,8,9,10,11], [7,12]]
  | 10 => [[1,4], [0,5], [2,8], [3,9], [7,11], [10,12]]
  | 11 => [[2,4], [2,4,5], [7,8], [6,9], [1,10], [3,11], [0,12]]
  | _ => [[4,5], [4,5,7], [8,9,10,11], [0,8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [6,8,9,10,11], [3,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready19 : Solves rows19 := by
  exact peel [0,1,2,6] rows20 (by decide) (by_colors _ paint19 (by decide +kernel)) ready20

private def rows18 : Rows := [0,3,4,7] :: rows19
private def paint18 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[1,3,5], [6,8], [4,9], [7,11], [2,12]]
  | 1 => [[4,6], [1,4,6], [2,7], [0,10], [0,8,9,10,11], [5,12]]
  | 2 => [[2,6], [0,1,2,6], [2,3,6], [2,5,6], [4,8], [7,9], [11,12]]
  | 3 => [[5,6], [0,5,6], [4,5,6], [2,9], [7,10], [3,11], [1,12]]
  | 4 => [[2,3], [1,4], [7,8], [5,9], [6,11], [10,12]]
  | 5 => [[0,3,4,7], [2,8], [1,9], [5,10], [6,12]]
  | 6 => [[0,5], [1,6], [1,6,7], [3,9], [2,10], [4,11], [8,12]]
  | 7 => [[6,7], [1,8], [0,9], [4,10], [5,11], [3,12]]
  | 8 => [[0,6], [8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [5,8,9,10,11], [7,8,9,10,11]]
  | 9 => [[3,6], [5,7], [0,8], [1,10], [2,11], [4,12]]
  | 10 => [[2,4], [2,4,6], [1,7], [5,8], [3,10], [0,11], [9,12]]
  | 11 => [[0,1,2], [4,5], [6,9], [6,8,9,10,11], [7,12]]
  | _ => [[2,5], [2,4,5], [2,5,7], [3,8], [6,10], [1,11], [0,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready18 : Solves rows18 := by
  exact peel [0,3,4,7] rows19 (by decide) (by_colors _ paint18 (by decide +kernel)) ready19

private def rows17 : Rows := [0,3,4,6] :: rows18
private def paint17 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[2,4], [6,7], [1,6,7], [5,11], [5,8,9,10,11], [3,12]]
  | 1 => [[0,5], [3,7], [2,3,7], [4,8], [6,9], [1,10], [11,12]]
  | 2 => [[0,7], [1,8], [3,9], [4,10], [2,11], [6,12]]
  | 3 => [[2,3], [1,6], [5,8], [0,10], [4,11], [7,12]]
  | 4 => [[1,4], [2,5], [2,5,6], [7,8], [3,10], [0,11]]
  | 5 => [[2,4,5], [2,4,7], [2,5,7], [4,5,7], [3,8], [0,9], [1,11], [10,12]]
  | 6 => [[5,6], [1,7], [1,4,7], [2,9], [2,8,9,10,11], [0,12]]
  | 7 => [[1,3,5], [2,6], [7,9], [7,8,9,10,11], [4,12]]
  | 8 => [[2,7], [8,9,10,11], [0,8,9,10,11], [1,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [6,8,9,10,11], [5,12]]
  | 9 => [[0,3,4,6], [2,8], [5,9], [7,10], [1,12]]
  | 10 => [[4,5], [0,8], [1,9], [6,10], [7,11], [2,12]]
  | 11 => [[5,7], [0,5,7], [1,3,5,7], [4,9], [2,10], [6,11], [8,12]]
  | _ => [[0,1,2], [4,7], [6,8], [5,10], [3,11], [9,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready17 : Solves rows17 := by
  exact peel [0,3,4,6] rows18 (by decide) (by_colors _ paint17 (by decide +kernel)) ready18

private def rows16 : Rows := [5,6,7] :: rows17
private def paint16 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[1,3,5], [4,7], [2,8], [2,8,9,10,11], [6,12]]
  | 1 => [[0,3,4], [0,3,4,7], [1,9], [6,10], [5,11], [2,12]]
  | 2 => [[1,4], [1,4,7], [3,8], [0,9], [2,10], [6,11], [5,12]]
  | 3 => [[3,6], [2,3,6], [1,7], [5,9], [4,10], [0,11], [8,12]]
  | 4 => [[2,4], [2,4,5], [6,8], [3,9], [0,10], [1,11], [7,12]]
  | 5 => [[2,5], [0,7], [1,8], [6,9], [4,11], [10,12]]
  | 6 => [[0,1,2], [0,1,2,6], [7,9], [5,10], [3,11], [4,12]]
  | 7 => [[4,6], [1,4,6], [0,3,4,6], [5,8], [2,9], [7,10], [11,12]]
  | 8 => [[2,7], [2,4,7], [8,9,10,11], [0,8,9,10,11], [1,8,9,10,11], [3,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11]]
  | 9 => [[0,5], [2,6], [2,4,6], [3,10], [7,11], [9,12]]
  | 10 => [[1,6], [3,7], [2,3,7], [4,8], [4,8,9,10,11], [0,12]]
  | 11 => [[5,6,7], [0,8], [4,9], [1,10], [2,11], [3,12]]
  | _ => [[2,3], [4,5], [0,6], [7,8], [7,8,9,10,11], [1,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready16 : Solves rows16 := by
  exact peel [5,6,7] rows17 (by decide) (by_colors _ paint16 (by decide +kernel)) ready17

private def rows15 : Rows := [0,1,2,7] :: rows16
private def paint15 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[4,5], [2,4,5], [4,5,7], [3,8], [6,10], [1,11], [0,12]]
  | 1 => [[1,3,5], [4,7], [6,9], [6,8,9,10,11], [2,12]]
  | 2 => [[6,7], [3,6,7], [4,8], [1,9], [0,10], [2,11], [5,12]]
  | 3 => [[2,4], [1,8], [5,9], [7,10], [6,11], [3,12]]
  | 4 => [[4,6], [2,4,6], [4,5,6], [3,7], [0,9], [1,10], [11,12]]
  | 5 => [[1,6], [1,4,6], [0,8], [2,9], [3,10], [5,11], [7,12]]
  | 6 => [[2,6], [2,3,6], [2,5,6], [7,8], [4,9], [0,11], [10,12]]
  | 7 => [[3,6], [0,1,2,7], [5,8], [5,8,9,10,11], [4,12]]
  | 8 => [[1,4], [5,6], [0,5,6], [5,6,7], [2,10], [3,11], [8,12]]
  | 9 => [[5,7], [8,9,10,11], [0,8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [6,12]]
  | 10 => [[0,3,4], [2,5], [0,3,4,6], [7,9], [7,8,9,10,11], [1,12]]
  | 11 => [[2,3], [0,5], [6,8], [4,10], [7,11], [9,12]]
  | _ => [[0,6], [2,8], [3,9], [5,10], [4,11]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready15 : Solves rows15 := by
  exact peel [0,1,2,7] rows16 (by decide) (by_colors _ paint15 (by decide +kernel)) ready16

private def rows14 : Rows := [1,3,5,6] :: rows15
private def paint14 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[2,7], [0,1,2,7], [2,3,7], [2,5,7], [4,9], [6,11]]
  | 1 => [[2,4], [2,4,5], [2,4,6], [1,7], [3,8], [0,10], [11,12]]
  | 2 => [[2,3], [4,5], [6,8], [7,10], [0,11], [9,12]]
  | 3 => [[1,3,5,6], [0,8], [7,9], [4,11], [2,12]]
  | 4 => [[1,4], [2,5], [7,8], [3,9], [6,10], [0,12]]
  | 5 => [[0,7], [0,3,4,7], [0,6,7], [5,9], [2,10], [1,11], [8,12]]
  | 6 => [[5,7], [0,5,7], [4,5,7], [1,9], [3,10], [2,11], [6,12]]
  | 7 => [[0,5], [4,6], [1,8], [2,9], [7,11], [3,12]]
  | 8 => [[0,6], [4,7], [1,4,7], [2,4,7], [5,8], [3,11], [10,12]]
  | 9 => [[2,6], [3,7], [4,8], [0,9], [5,10], [1,12]]
  | 10 => [[8,9,10,11], [0,8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [4,12]]
  | 11 => [[0,1,2], [6,7], [4,10], [4,8,9,10,11], [5,12]]
  | _ => [[0,3,4], [2,8], [6,9], [1,10], [5,11], [7,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready14 : Solves rows14 := by
  exact peel [1,3,5,6] rows15 (by decide) (by_colors _ paint14 (by decide +kernel)) ready15

private def rows13 : Rows := [4,6,7] :: rows14
private def paint13 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[1,4], [2,7], [2,3,7], [2,5,7], [6,11], [6,8,9,10,11], [0,12]]
  | 1 => [[0,7], [8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [5,8,9,10,11], [6,12]]
  | 2 => [[2,6], [3,7], [0,9], [5,10], [1,11], [4,12]]
  | 3 => [[1,3,5], [0,6], [1,3,5,7], [2,8], [4,9], [11,12]]
  | 4 => [[4,5], [1,6], [3,8], [2,10], [7,11], [9,12]]
  | 5 => [[5,6], [0,5,6], [1,3,5,6], [7,8], [7,8,9,10,11], [2,12]]
  | 6 => [[0,3,4], [5,8], [6,9], [1,10], [2,11], [7,12]]
  | 7 => [[0,1,2], [0,1,2,6], [0,1,2,7], [3,9], [4,10], [5,11], [8,12]]
  | 8 => [[2,4], [0,5], [6,8], [7,9], [3,10], [1,12]]
  | 9 => [[2,5], [2,4,5], [2,5,6], [1,7], [0,10], [0,8,9,10,11], [3,12]]
  | 10 => [[2,3], [4,6,7], [1,8], [5,9], [0,11], [10,12]]
  | 11 => [[3,6], [2,3,6], [0,8], [1,9], [7,10], [4,11], [5,12]]
  | _ => [[5,7], [0,5,7], [4,8], [2,9], [6,10], [3,11]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready13 : Solves rows13 := by
  exact peel [4,6,7] rows14 (by decide) (by_colors _ paint13 (by decide +kernel)) ready14

private def rows12 : Rows := [2,6,7] :: rows13
private def paint12 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[2,5], [3,6], [0,8], [4,9], [7,10], [1,12]]
  | 1 => [[1,4], [1,4,6], [3,8], [5,9], [2,10], [0,11], [7,12]]
  | 2 => [[0,5], [4,7], [1,4,7], [2,8], [3,9], [6,10], [11,12]]
  | 3 => [[1,3,5], [0,6], [1,3,5,7], [4,11], [4,8,9,10,11], [2,12]]
  | 4 => [[2,6,7], [4,8], [0,9], [5,10], [1,11], [3,12]]
  | 5 => [[0,7], [8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [4,12]]
  | 6 => [[0,3,4], [0,3,4,7], [1,8], [6,9], [5,11], [10,12]]
  | 7 => [[4,5], [2,4,5], [3,7], [0,10], [0,8,9,10,11], [6,12]]
  | 8 => [[0,1,2], [6,8], [7,9], [4,10], [3,11], [5,12]]
  | 9 => [[2,3], [5,7], [0,5,7], [4,5,7], [1,9], [6,11], [8,12]]
  | 10 => [[2,4], [1,6], [1,3,5,6], [7,8], [7,8,9,10,11], [0,12]]
  | 11 => [[5,6], [0,5,6], [4,5,6], [1,7], [3,10], [2,11], [9,12]]
  | _ => [[4,6], [0,3,4,6], [5,8], [2,9], [1,10], [7,11]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready12 : Solves rows12 := by
  exact peel [2,6,7] rows13 (by decide) (by_colors _ paint12 (by decide +kernel)) ready13

private def rows11 : Rows := [2,4,5,7] :: rows12
private def paint11 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,1,2], [5,8], [4,9], [3,10], [7,11], [6,12]]
  | 1 => [[3,6], [2,3,6], [0,7], [5,10], [1,11], [9,12]]
  | 2 => [[4,6], [1,4,6], [0,8], [7,9], [2,10], [5,11], [3,12]]
  | 3 => [[0,3,4], [1,7], [6,9], [11,12]]
  | 4 => [[6,7], [3,6,7], [1,8], [5,9], [4,10], [0,11], [2,12]]
  | 5 => [[1,6], [1,6,7], [4,8], [3,9], [0,10], [2,11], [5,12]]
  | 6 => [[2,4,5,7], [3,8], [0,9], [1,10], [6,11]]
  | 7 => [[2,6], [8,9,10,11], [0,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [5,8,9,10,11], [7,8,9,10,11], [1,12]]
  | 8 => [[0,1,2,6], [0,3,4,6], [1,3,5,6], [7,10], [8,12]]
  | 9 => [[5,6], [3,7], [1,8,9,10,11], [2,8,9,10,11], [4,12]]
  | 10 => [[0,6], [0,5,6], [0,6,7], [2,8], [1,9], [3,11], [10,12]]
  | 11 => [[2,3], [1,4], [0,5], [6,8], [6,8,9,10,11], [7,12]]
  | _ => [[1,3,5], [7,8], [2,9], [6,10], [4,11], [0,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready11 : Solves rows11 := by
  exact peel [2,4,5,7] rows12 (by decide) (by_colors _ paint11 (by decide +kernel)) ready12

private def rows10 : Rows := [2,4,5,6] :: rows11
private def paint10 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[2,3], [7,8], [1,9], [0,10], [6,11], [4,12]]
  | 1 => [[0,3,4], [1,6], [7,10], [7,8,9,10,11], [2,12]]
  | 2 => [[1,3,5], [1,3,5,7], [4,8], [6,9], [2,10], [0,12]]
  | 3 => [[1,4], [0,8,9,10,11], [3,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [7,12]]
  | 4 => [[2,4,5,6], [3,8], [7,9], [0,11], [1,12]]
  | 5 => [[0,6], [3,7], [2,3,7], [5,9], [4,11], [8,12]]
  | 6 => [[1,7], [0,1,2,7], [1,4,7], [1,6,7], [5,10], [3,11], [9,12]]
  | 7 => [[4,7], [5,8], [2,9], [3,10], [1,11], [6,12]]
  | 8 => [[0,7], [0,3,4,7], [0,5,7], [0,6,7], [2,8], [1,10], [11,12]]
  | 9 => [[2,7], [1,8], [0,9], [6,10], [5,11], [3,12]]
  | 10 => [[0,5], [6,7], [3,6,7], [8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [4,8,9,10,11]]
  | 11 => [[0,1,2], [6,8], [3,9], [4,10], [7,11], [5,12]]
  | _ => [[3,6], [5,7], [0,8], [4,9], [2,11], [10,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready10 : Solves rows10 := by
  exact peel [2,4,5,6] rows11 (by decide) (by_colors _ paint10 (by decide +kernel)) ready11

private def rows9 : Rows := [0,5,6,7] :: rows10
private def paint9 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[1,6], [1,4,6], [2,7], [5,11], [5,8,9,10,11]]
  | 1 => [[2,3], [2,3,6], [2,3,7], [1,8], [5,9], [4,11], [10,12]]
  | 2 => [[1,4], [3,7], [6,8], [6,8,9,10,11], [2,12]]
  | 3 => [[0,3,4], [2,6], [7,11], [1,12]]
  | 4 => [[0,1,2], [4,6], [7,9], [5,10], [11,12]]
  | 5 => [[4,5], [2,4,5], [7,8], [6,9], [3,10], [1,11], [0,12]]
  | 6 => [[1,7], [0,8], [4,9], [2,10], [3,11], [6,12]]
  | 7 => [[4,7], [1,4,7], [5,8], [2,9], [6,10], [0,11], [3,12]]
  | 8 => [[0,5,6,7], [3,8], [4,10], [2,11], [9,12]]
  | 9 => [[2,5], [3,6], [4,8], [1,9], [0,10], [7,12]]
  | 10 => [[2,4], [2,4,6], [2,4,7], [3,9], [1,10], [8,12]]
  | 11 => [[8,9,10,11], [0,8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [7,8,9,10,11], [5,12]]
  | _ => [[1,3,5], [2,8], [0,9], [7,10], [6,11], [4,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready9 : Solves rows9 := by
  exact peel [0,5,6,7] rows10 (by decide) (by_colors _ paint9 (by decide +kernel)) ready10

private def rows8 : Rows := [1,4,6,7] :: rows9
private def paint8 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,6], [0,5,6], [2,7], [2,3,7], [1,8], [1,8,9,10,11], [4,12]]
  | 1 => [[1,3,5], [8,9,10,11], [0,8,9,10,11], [4,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [2,12]]
  | 2 => [[5,6], [2,5,6], [0,7], [3,9], [3,8,9,10,11], [1,12]]
  | 3 => [[2,5], [2,4,5], [2,5,7], [3,8], [0,9], [6,10], [11,12]]
  | 4 => [[0,1,2], [5,7], [6,8], [4,9], [3,11], [10,12]]
  | 5 => [[2,4], [7,8], [1,9], [5,10], [6,11], [3,12]]
  | 6 => [[3,7], [2,8,9,10,11], [5,8,9,10,11]]
  | 7 => [[2,6], [2,3,6], [4,8], [5,9], [0,10], [1,11], [7,12]]
  | 8 => [[1,4,6,7], [2,9], [3,10], [0,11], [5,12]]
  | 9 => [[2,3], [5,8], [6,9], [4,10], [7,11], [0,12]]
  | 10 => [[0,5], [3,6], [0,5,7], [2,10], [4,11], [8,12]]
  | 11 => [[4,5], [0,8], [7,10], [2,11], [9,12]]
  | _ => [[0,3,4], [2,8], [7,9], [1,10], [5,11], [6,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready8 : Solves rows8 := by
  exact peel [1,4,6,7] rows9 (by decide) (by_colors _ paint8 (by decide +kernel)) ready9

private def rows7 : Rows := [2,3,6,7] :: rows8
private def paint7 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[2,4], [1,7], [5,9], [6,10], [3,11], [8,12]]
  | 1 => [[0,1,2], [5,8], [7,9], [4,11], [10,12]]
  | 2 => [[0,5], [6,8], [3,9], [1,10], [7,11], [4,12]]
  | 3 => [[7,8], [4,9], [5,10], [0,11], [1,12]]
  | 4 => [[4,7], [1,4,7], [3,8], [6,9], [0,10], [5,11]]
  | 5 => [[1,6], [1,4,6], [5,7], [0,5,7], [2,11], [2,8,9,10,11], [3,12]]
  | 6 => [[4,5], [2,4,5], [0,6], [4,5,7], [3,10], [1,11], [9,12]]
  | 7 => [[4,6], [4,5,6], [1,8], [2,9], [7,10], [0,12]]
  | 8 => [[1,4], [2,3,6,7], [0,8], [0,8,9,10,11], [5,12]]
  | 9 => [[1,3,5], [4,8], [0,9], [2,10], [6,11], [7,12]]
  | 10 => [[5,6], [0,5,6], [2,8], [1,9], [4,10], [11,12]]
  | 11 => [[2,5], [0,7], [8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [6,12]]
  | _ => [[0,3,4], [1,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [2,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready7 : Solves rows7 := by
  exact peel [2,3,6,7] rows8 (by decide) (by_colors _ paint7 (by decide +kernel)) ready8

private def rows6 : Rows := [4,5,6,7] :: rows7
private def paint6 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,3,4], [1,8,9,10,11], [2,8,9,10,11], [5,8,9,10,11], [7,12]]
  | 1 => [[1,3,5], [6,8], [0,9], [2,10], [7,11], [4,12]]
  | 2 => [[1,4], [2,6], [2,3,6], [7,8], [5,9], [0,12]]
  | 3 => [[2,5], [8,9,10,11], [0,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [7,8,9,10,11], [6,12]]
  | 4 => [[1,6], [0,1,2,6], [4,8], [7,9], [3,11], [10,12]]
  | 5 => [[2,7], [0,1,2,7], [2,3,7], [6,10], [6,8,9,10,11], [5,12]]
  | 6 => [[0,6], [2,8], [1,9], [7,10], [4,11], [3,12]]
  | 7 => [[0,5], [3,8], [6,9], [1,10], [2,11]]
  | 8 => [[2,4], [1,7], [0,8], [3,9], [11,12]]
  | 9 => [[2,3], [5,8], [0,10], [1,11], [9,12]]
  | 10 => [[3,6], [0,7], [1,8], [4,10], [5,11], [2,12]]
  | 11 => [[4,5,6,7], [2,9], [3,10], [0,11], [1,12]]
  | _ => [[0,1,2], [3,7], [4,9], [5,10], [6,11], [8,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready6 : Solves rows6 := by
  exact peel [4,5,6,7] rows7 (by decide) (by_colors _ paint6 (by decide +kernel)) ready7

private def rows5 : Rows := [2,5,6,7] :: rows6
private def paint5 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[6,8], [5,9], [4,10], [1,11], [3,12]]
  | 1 => [[2,4], [1,3,5], [7,8], [6,9], [0,11], [10,12]]
  | 2 => [[0,1,2], [7,9], [5,10], [6,11], [4,12]]
  | 3 => [[4,5], [0,7], [2,8], [6,10], [3,11], [9,12]]
  | 4 => [[0,5], [4,6], [1,7], [3,8], [3,8,9,10,11], [2,12]]
  | 5 => [[2,3], [1,6], [5,8], [4,9], [0,10], [7,12]]
  | 6 => [[4,7], [1,4,7], [0,9], [5,11], [6,12]]
  | 7 => [[2,5,6,7], [4,8], [1,9], [3,10], [11,12]]
  | 8 => [[0,3,4], [0,3,4,7], [8,9,10,11], [6,8,9,10,11], [1,12]]
  | 9 => [[3,6], [0,8,9,10,11], [1,8,9,10,11], [2,8,9,10,11], [4,8,9,10,11], [5,8,9,10,11], [7,8,9,10,11]]
  | 10 => [[3,7], [1,8], [2,10], [4,11], [0,12]]
  | 11 => [[0,6], [0,3,4,6], [2,9], [1,10], [7,11], [8,12]]
  | _ => [[1,4], [1,4,6], [0,8], [3,9], [7,10], [2,11], [5,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready5 : Solves rows5 := by
  exact peel [2,5,6,7] rows6 (by decide) (by_colors _ paint5 (by decide +kernel)) ready6

private def rows4 : Rows := [2,4,6,7] :: rows5
private def paint4 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[2,4,6,7], [0,8], [5,9], [1,10], [3,12]]
  | 1 => [[0,7], [4,8], [5,10], [3,11], [6,12]]
  | 2 => [[0,1,2], [3,6], [5,8,9,10,11], [7,8,9,10,11]]
  | 3 => [[1,3,5], [1,3,5,6], [1,3,5,7], [2,9], [0,10], [11,12]]
  | 4 => [[0,6], [1,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [7,12]]
  | 5 => [[3,7], [6,8], [1,9], [2,10], [4,11], [5,12]]
  | 6 => [[2,3], [5,7], [8,9,10,11], [0,8,9,10,11], [4,8,9,10,11], [6,8,9,10,11], [1,12]]
  | 7 => [[2,5], [7,8], [0,9], [3,10], [6,11], [4,12]]
  | 8 => [[5,6], [0,5,6], [3,8], [7,9], [4,10], [1,11], [2,12]]
  | 9 => [[0,3,4], [1,8], [7,10], [5,11], [9,12]]
  | 10 => [[1,4], [0,5], [0,5,7], [3,9], [6,10], [2,11], [8,12]]
  | 11 => [[1,6], [5,8], [4,9], [7,11], [0,12]]
  | _ => [[4,5], [1,7], [2,8], [6,9], [0,11], [10,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready4 : Solves rows4 := by
  exact peel [2,4,6,7] rows5 (by decide) (by_colors _ paint4 (by decide +kernel)) ready5

private def rows3 : Rows := [1,3,5,6,7] :: rows4
private def paint3 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,1,2], [3,8], [7,9], [6,10], [11,12]]
  | 1 => [[2,5], [8,9,10,11], [1,8,9,10,11], [3,8,9,10,11], [4,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [0,12]]
  | 2 => [[1,3,5,6,7], [2,8], [0,10], [4,11], [9,12]]
  | 3 => [[0,6], [4,8], [2,9], [1,11], [10,12]]
  | 4 => [[2,3], [0,5], [1,8], [6,11], [4,12]]
  | 5 => [[4,7], [2,4,7], [5,9], [5,8,9,10,11], [3,12]]
  | 6 => [[4,6], [2,4,6], [0,8], [1,9], [5,10], [7,12]]
  | 7 => [[0,3,4], [7,8], [6,9], [1,10], [2,11], [5,12]]
  | 8 => [[1,4], [2,6], [0,9], [3,10], [7,11], [8,12]]
  | 9 => [[2,7], [6,8], [3,9], [4,10], [5,11]]
  | 10 => [[2,4], [2,4,5], [0,11], [0,8,9,10,11], [6,12]]
  | 11 => [[5,8], [4,9], [7,10], [3,11], [2,12]]
  | _ => [[4,5], [0,7], [2,10], [2,8,9,10,11], [1,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready3 : Solves rows3 := by
  exact peel [1,3,5,6,7] rows4 (by decide) (by_colors _ paint3 (by decide +kernel)) ready4

private def rows2 : Rows := [0,3,4,6,7] :: rows3
private def paint2 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,1,2], [6,8], [7,9], [3,10], [4,11], [5,12]]
  | 1 => [[5,7], [2,8], [3,9], [6,10], [11,12]]
  | 2 => [[4,5], [2,6], [0,8], [1,10], [3,11], [9,12]]
  | 3 => [[1,8], [2,9], [7,10], [5,11], [0,12]]
  | 4 => [[2,4], [2,4,5], [3,8], [0,9], [1,11], [7,12]]
  | 5 => [[1,3,5], [4,8], [6,9], [2,10], [7,11]]
  | 6 => [[1,6], [7,8], [5,9], [4,10], [0,11], [2,12]]
  | 7 => [[0,3,4,6,7], [1,9], [5,10], [2,11], [8,12]]
  | 8 => [[1,7], [5,8], [4,9], [6,11], [10,12]]
  | 9 => [[5,6], [2,7], [8,9,10,11], [1,8,9,10,11], [3,8,9,10,11], [4,12]]
  | 10 => [[2,5], [2,5,6], [2,5,7], [0,10], [0,8,9,10,11], [3,12]]
  | 11 => [[2,3], [4,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [1,12]]
  | _ => [[1,4], [0,5], [2,8,9,10,11], [7,8,9,10,11], [6,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready2 : Solves rows2 := by
  exact peel [0,3,4,6,7] rows3 (by decide) (by_colors _ paint2 (by decide +kernel)) ready3

private def rows1 : Rows := [0,1,2,6,7] :: rows2
private def paint1 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,3,4], [8,9,10,11], [2,8,9,10,11], [5,8,9,10,11], [6,8,9,10,11], [7,8,9,10,11], [1,12]]
  | 1 => [[1,4], [6,9], [7,10], [5,11], [8,12]]
  | 2 => [[2,5], [4,6], [0,8], [3,9], [7,11], [10,12]]
  | 3 => [[1,3,5], [4,9], [2,10], [6,11], [0,12]]
  | 4 => [[3,7], [5,8], [0,9], [4,10], [2,11]]
  | 5 => [[4,7], [2,8], [5,9], [1,10], [11,12]]
  | 6 => [[3,6], [7,8], [2,9], [0,10], [4,11], [5,12]]
  | 7 => [[2,4], [3,8], [6,10], [1,11], [9,12]]
  | 8 => [[4,5], [2,4,5], [6,8], [1,9], [0,11], [3,12]]
  | 9 => [[5,6], [4,5,6], [1,8], [7,9], [3,10], [2,12]]
  | 10 => [[5,7], [4,5,7], [0,8,9,10,11], [1,8,9,10,11], [3,8,9,10,11], [6,12]]
  | 11 => [[2,3], [0,5], [4,8], [4,8,9,10,11], [7,12]]
  | _ => [[0,1,2,6,7], [5,10], [3,11], [4,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready1 : Solves rows1 := by
  exact peel [0,1,2,6,7] rows2 (by decide) (by_colors _ paint1 (by decide +kernel)) ready2

private def rows0 : Rows := [2,4,5,6,7] :: rows1
private def paint0 (i : Fin 13) : Rows :=
  match i.val with
  | 0 => [[0,8,9,10,11], [2,8,9,10,11], [3,8,9,10,11], [7,8,9,10,11], [1,12]]
  | 1 => [[2,3], [0,7], [1,8,9,10,11], [6,8,9,10,11], [5,12]]
  | 2 => [[1,6], [3,7], [5,8], [2,9], [4,11], [10,12]]
  | 3 => [[3,6], [8,9,10,11], [4,8,9,10,11], [5,8,9,10,11], [7,12]]
  | 4 => [[0,3,4], [7,9], [5,10], [1,11], [8,12]]
  | 5 => [[1,4], [0,6], [7,8], [2,10], [5,11]]
  | 6 => [[0,5], [2,8], [1,9], [6,10], [7,11], [4,12]]
  | 7 => [[0,1,2], [6,8], [5,9], [3,10], [11,12]]
  | 8 => [[1,7], [4,8], [3,9], [0,10], [2,12]]
  | 9 => [[1,8], [0,9], [7,10], [6,11], [3,12]]
  | 10 => [[2,4,5,6,7], [3,8], [1,10], [0,11], [9,12]]
  | 11 => [[1,3,5], [0,8], [4,9], [2,11], [6,12]]
  | _ => [[6,9], [4,10], [3,11], [0,12]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ready0 : Solves rows0 := by
  exact peel [2,4,5,6,7] rows1 (by decide) (by_colors _ paint0 (by decide +kernel)) ready1

end WindowEight

namespace WindowEight
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem base_covered :
    ((internals8 ++ outer8 ++ pairs8).all (fun p => rows0.contains p)) = true := by
  decide +kernel

theorem fixed8 (Q : Family) (X : Edge)
    (inside : ∀ t ∈ Q, t ⊆ ({0,1,2,3,4,5,6,7} : Edge))
    (big : ∀ t ∈ Q, 3 ≤ t.card ∧ t.card ≤ 5)
    (lin : ∀ a ∈ insert X Q, ∀ b ∈ insert X Q, a ≠ b → (a ∩ b).card ≤ 1)
    (cut : X \ ({0,1,2,3,4,5,6,7} : Edge) = {8,9,10,11}) (lim : X.card ≤ 5)
    (ha : ∃ t ∈ Q, ({0,1,2} : Edge) ⊆ t)
    (hb : ∃ t ∈ Q, ({0,3,4} : Edge) ⊆ t)
    (hc : ∃ t ∈ Q, ({1,3,5} : Edge) ⊆ t) : Good (insert X Q) := by
  apply ready0 _ (linear_completed _ lin)
  intro t ht
  suffices h : ∃ a ∈ internals8 ++ outer8 ++ pairs8, a.toFinset = t by
    obtain ⟨a,hm,e⟩ := h
    exact ⟨a,List.contains_iff_mem.mp (List.all_eq_true.mp base_covered _ hm),e⟩
  rcases mem_union.mp ht with old|young
  · rcases mem_insert.mp old with eq|q
    · subst t
      obtain ⟨p,hp,e⟩ := in_outer8 X cut lim
      exact ⟨p,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hp))),e⟩
    · have sublin : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (a ∩ b).card ≤ 1 :=
        fun a h b k => lin a (mem_insert_of_mem h) b (mem_insert_of_mem k)
      obtain ⟨p,hp,e⟩ := in_pool8 Q inside big sublin ha hb hc t q
      exact ⟨p,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp))),e⟩
  · obtain ⟨hp,miss⟩ := mem_filter.mp young
    have avoid (s : Edge) (hs : ∃ u ∈ Q, s ⊆ u) : ¬ t ⊆ s := by
      obtain ⟨u,hu,le⟩ := hs
      exact fun eq => miss u (mem_insert_of_mem hu) (Subset.trans eq le)
    have away : ¬ t ⊆ ({8,9,10,11} : Edge) := by
      rw [←cut]
      exact fun le => miss X (mem_insert_self _ _) (Subset.trans le sdiff_subset)
    obtain ⟨p,hp,e⟩ := in_pairs8 t (mem_powersetCard.mp hp).2
      (avoid _ ha) (avoid _ hb) (avoid _ hc) away
    exact ⟨p,List.mem_append.mpr (Or.inr hp),e⟩

end WindowEight

namespace WindowEight
open Finset

private theorem support_eight (s n t : ℕ) (few : n ≤ 10)
    (lo : 2328903525519295347110 ≤ (s * 16 + n) * 2^64 + t % (2^64))
    (hi : (s * 16 + n) * 2^64 + t % (2^64) < 2561793878071224881821) :
    s = 8 := by
  have tail := Nat.mod_lt t (show 0 < 2^64 by decide)
  rw [show (2 : ℕ)^64 = 18446744073709551616 by decide] at lo hi tail
  omega

private theorem cover (V D W : Family → Prop)
    (done : ∀ G : Family, V G → D G → W G → Good G) :
    ∃ T : Finset Family, (∀ F ∈ T, V F ∧ D F) ∧
      (∀ F ∈ T, Good F) ∧ (∀ G : Family, V G → D G → W G →
        ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding)) := by
  classical
  refine ⟨univ.filter (fun F => V F ∧ D F ∧ W F), ?_, ?_, ?_⟩
  · intro F hf
    obtain ⟨_,v,d,_⟩ := mem_filter.mp hf
    exact ⟨v,d⟩
  · intro F hf
    obtain ⟨_,v,d,w⟩ := mem_filter.mp hf
    exact done F v d w
  · intro G v d w
    refine ⟨G, mem_filter.mpr ⟨mem_univ _,v,d,w⟩, Equiv.refl _, ?_⟩
    have map_identity : Finset.map (Equiv.refl (Fin 13)).toEmbedding = (id : Edge → Edge) := by
      funext t
      exact Finset.map_refl
    rw [map_identity,Finset.image_id]

end WindowEight

open WindowEight Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H3 := by
  apply WindowEight.cover
  intro G valid dense witness
  obtain ⟨B, hb, _, lo, hi⟩ := witness
  have count := card_erase_add_one hb.1
  have minEdges := dense.1
  have maxEdges := dense.2.1
  have num : 5 ≤ (G.erase B).card := by omega
  have few : (G.erase B).card ≤ 10 := by omega
  have sz := WindowEight.support_eight _ _ _ few lo hi
  have both : ((G.erase B).biUnion id ∪ B).card = 12 := by
    have full : ((insert B (G.erase B)).biUnion id).card = 12 := by
      rw [insert_erase hb.1]
      exact dense.2.2
    rw [biUnion_insert] at full
    rw [union_comm]
    exact full
  have bSize : 4 ≤ B.card ∧ B.card ≤ 5 := by
    have bound := card_union_le ((G.erase B).biUnion id) B
    exact ⟨by omega, (valid.1 B hb.1).2⟩
  have result : Good (insert B (G.erase B)) := by
    refine WindowEight.apply8 (G.erase B) _ B sz num ?_ ?_ ?_ bSize both ?_ WindowEight.fixed8
    · intro t ht v hv
      exact mem_biUnion.mpr ⟨t, ht, hv⟩
    · exact fun t ht => valid.1 t (mem_of_mem_erase ht)
    · exact fun t ht u hu => valid.2.1 t (mem_of_mem_erase ht) u (mem_of_mem_erase hu)
    · rw [insert_erase hb.1]
      exact valid.2.1
  rw [insert_erase hb.1] at result
  exact result
