import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1

/-!
A single coloring for the seven-vertex remainder in this interval.

The key bound forces a five-point edge disjoint from the remaining
seven vertices. At least five large edges lie on these seven points,
so one point belongs to at least three edges. By linearity they form
three triples covering all seven points. Every additional large edge
takes one point from each of the three pairs outside the center.

The resulting short list of possible edges, including uncovered pairs,
has one common 13-color assignment. The kernel checks that each color
class avoids intersections of size one. This suffices because the
completion of a linear family by its uncovered pairs is linear.
-/

namespace WindowSeven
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
end WindowSeven

namespace WindowSeven

theorem three_spokes (R : Finset Edge) (A : Edge) (hA : A.card = 7)
    (num : 5 ≤ R.card) (inside : ∀ t ∈ R, t ⊆ A)
    (big : ∀ t ∈ R, 3 ≤ t.card)
    (lin : ∀ t ∈ R, ∀ u ∈ R, t ≠ u → (t ∩ u).card ≤ 1) :
    ∃ o : Fin 13, ∃ a b c : Edge, a ∈ R ∧ b ∈ R ∧ c ∈ R ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ o ∈ a ∧ o ∈ b ∧ o ∈ c ∧
      (a.erase o).card = 2 ∧ (b.erase o).card = 2 ∧ (c.erase o).card = 2 ∧
      A = insert o ((a.erase o) ∪ (b.erase o) ∪ (c.erase o)) := by
  let I (x : Fin 13) := R.filter fun t => x ∈ t
  -- Count incidences by vertices and by edges.
  have total : ∑ x ∈ A, (I x).card = ∑ t ∈ R, t.card := by
    calc
      ∑ x ∈ A, (I x).card = ∑ x ∈ A, ∑ t ∈ R, if x ∈ t then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [← Finset.sum_filter]
        simp [I]
      _ = ∑ t ∈ R, ∑ x ∈ A, if x ∈ t then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ t ∈ R, t.card := by
        refine Finset.sum_congr rfl ?_
        intro t ht
        have eq : A.filter (fun x => x ∈ t) = t := by
          ext x
          exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨inside t ht h, h⟩⟩
        rw [← Finset.sum_filter, eq]
        simp
  have high : ∃ x ∈ A, 2 < (I x).card := by
    by_contra bad
    have upper : ∑ x ∈ A, (I x).card ≤ ∑ _x ∈ A, (2 : ℕ) :=
      Finset.sum_le_sum fun x hx => le_of_not_gt fun h => bad ⟨x, hx, h⟩
    have lower : ∑ _t ∈ R, (3 : ℕ) ≤ ∑ t ∈ R, t.card := Finset.sum_le_sum big
    rw [total] at upper
    have bound := lower.trans upper
    simp [hA] at bound
    omega
  obtain ⟨o, ho, deg⟩ := high
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.mp deg
  obtain ⟨ar, oa⟩ := Finset.mem_filter.mp ha
  obtain ⟨br, ob⟩ := Finset.mem_filter.mp hb
  obtain ⟨cr, oc⟩ := Finset.mem_filter.mp hc
  -- The centre is the only possible common point of two spokes.
  have sep (t u : Edge) (ht : t ∈ R) (hu : u ∈ R) (ne : t ≠ u)
      (ot : o ∈ t) (ou : o ∈ u) : Disjoint (t.erase o) (u.erase o) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    rcases Finset.mem_erase.mp hx with ⟨xo, xt⟩
    exact xo (Finset.card_le_one_iff.mp (lin t ht u hu ne)
      (Finset.mem_inter.mpr ⟨xt, (Finset.mem_erase.mp hy).2⟩)
      (Finset.mem_inter.mpr ⟨ot, ou⟩))
  have dab := sep a b ar br ab oa ob
  have dac := sep a c ar cr ac oa oc
  have dbc := sep b c br cr bc ob oc
  have dabc : Disjoint (a.erase o ∪ b.erase o) (c.erase o) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.disjoint_left.mp dac h hy
    · exact Finset.disjoint_left.mp dbc h hy
  let U := a.erase o ∪ b.erase o ∪ c.erase o
  have sub : insert o U ⊆ A := by
    refine Finset.insert_subset ho (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
    · exact (Finset.erase_subset _ _).trans (inside a ar)
    · exact (Finset.erase_subset _ _).trans (inside b br)
    · exact (Finset.erase_subset _ _).trans (inside c cr)
  have count : (insert o U).card =
      (a.erase o).card + (b.erase o).card + (c.erase o).card + 1 := by
    rw [Finset.card_insert_of_notMem (show o ∉ U by simp [U])]
    dsimp [U]
    rw [Finset.card_union_of_disjoint dabc, Finset.card_union_of_disjoint dab]
  have enough (t : Edge) (ht : t ∈ R) (ot : o ∈ t) : 2 ≤ (t.erase o).card := by
    rw [Finset.card_erase_of_mem ot]
    have := big t ht
    omega
  have sa := enough a ar oa
  have sb := enough b br ob
  have sc := enough c cr oc
  have limit := Finset.card_le_card sub
  exact ⟨o, a, b, c, ar, br, cr, ab, ac, bc, oa, ob, oc, by omega, by omega,
    by omega, (Finset.eq_of_subset_of_card_le sub (by omega)).symm⟩

end WindowSeven

namespace WindowSeven

open Finset

theorem normalize (A B : Edge) (o : Fin 13) (L M N : Edge)
    (hA : A.card = 7) (hB : B.card = 5) (hd : Disjoint A B)
    (hL : L.card = 2) (hM : M.card = 2) (hN : N.card = 2)
    (cov : A = insert o (L ∪ M ∪ N)) :
    ∃ e : Fin 13 ≃ Fin 13, e o = 0 ∧ L.map e.toEmbedding = {1, 2} ∧
      M.map e.toEmbedding = {3, 4} ∧ N.map e.toEmbedding = {5, 6} ∧
      A.map e.toEmbedding = {0, 1, 2, 3, 4, 5, 6} ∧
      B.map e.toEmbedding = {7, 8, 9, 10, 11} := by
  obtain ⟨a, b, _, hl⟩ := card_eq_two.mp hL
  obtain ⟨c, d, _, hm⟩ := card_eq_two.mp hM
  obtain ⟨p, q, _, hn⟩ := card_eq_two.mp hN
  obtain ⟨u, T, _, hT, size⟩ := (card_eq_succ (n := 4)).mp hB
  obtain ⟨v, w, x, y, _, _, _, _, _, _, ht⟩ := card_eq_four.mp size
  have hb : B = {u, v, w, x, y} := by rw [← hT, ht]
  -- The unused point completes the list of thirteen vertices.
  have used : (A ∪ B).card = 12 := by rw [card_union_of_disjoint hd, hA, hB]
  have all13 : (univ : Edge).card = 13 := by decide
  obtain ⟨r, _, hr⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∪ B).card < (univ : Edge).card by omega)
  have full : insert r (A ∪ B) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem hr, used, all13]
  let f : Fin 13 → Fin 13 := fun i =>
    match i.val with
    | 0 => o
    | 1 => a
    | 2 => b
    | 3 => c
    | 4 => d
    | 5 => p
    | 6 => q
    | 7 => u
    | 8 => v
    | 9 => w
    | 10 => x
    | 11 => y
    | _ => r
  have surj : Function.Surjective f := by
    have mem (i : Fin 13) : f i ∈ univ.image f := mem_image.mpr ⟨i, mem_univ i, rfl⟩
    have cover : insert r (A ∪ B) ⊆ univ.image f := by
      rw [cov, hl, hm, hn, hb]
      simp only [insert_subset_iff, union_subset_iff, singleton_subset_iff]
      exact ⟨mem 12, ⟨mem 0, ⟨⟨mem 1, mem 2⟩, mem 3, mem 4⟩, mem 5, mem 6⟩,
        mem 7, mem 8, mem 9, mem 10, mem 11⟩
    rw [full] at cover
    intro z
    obtain ⟨i, _, hi⟩ := mem_image.mp (cover (mem_univ z))
    exact ⟨i, hi⟩
  let e := (Equiv.ofBijective f surj.bijective_of_finite).symm
  have inv (i : Fin 13) : e.toEmbedding (f i) = i := e.apply_symm_apply i
  have el : L.map e.toEmbedding = {1, 2} := by
    rw [show L = {f 1, f 2} from hl, map_insert, map_singleton, inv, inv]
  have em : M.map e.toEmbedding = {3, 4} := by
    rw [show M = {f 3, f 4} from hm, map_insert, map_singleton, inv, inv]
  have en : N.map e.toEmbedding = {5, 6} := by
    rw [show N = {f 5, f 6} from hn, map_insert, map_singleton, inv, inv]
  refine ⟨e, inv 0, el, em, en, ?_, ?_⟩
  · rw [cov, map_insert, map_union, map_union, el, em, en,
      show e.toEmbedding o = 0 from inv 0]
    decide
  · rw [show B = {f 7, f 8, f 9, f 10, f 11} from hb]
    simp only [map_insert, map_singleton, inv]

end WindowSeven

namespace WindowSeven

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

end WindowSeven

namespace WindowSeven

open Finset

theorem by_star (R : Family) (A B : Edge) (hA : A.card = 7) (hB : B.card = 5)
    (hd : Disjoint A B) (num : 5 ≤ R.card) (inside : ∀ t ∈ R, t ⊆ A)
    (big : ∀ t ∈ R, 3 ≤ t.card)
    (lin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (fixed : ∀ Q : Family, (∀ t ∈ Q, t ⊆ ({0, 1, 2, 3, 4, 5, 6} : Edge)) →
      (∀ t ∈ Q, 3 ≤ t.card) →
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (a ∩ b).card ≤ 1) →
      ({0, 1, 2} : Edge) ∈ Q → ({0, 3, 4} : Edge) ∈ Q → ({0, 5, 6} : Edge) ∈ Q →
      Good (insert ({7, 8, 9, 10, 11} : Edge) Q)) : Good (insert B R) := by
  obtain ⟨o, a, b, c, ha, hb, hc, _, _, _, oa, ob, oc, sa, sb, sc, cov⟩ :=
    three_spokes R A hA num inside big lin
  obtain ⟨e, ho, ea, eb, ec, eA, eB⟩ :=
    normalize A B o (a.erase o) (b.erase o) (c.erase o) hA hB hd sa sb sc cov
  have spoke (t : Edge) (ht : t ∈ R) (ot : o ∈ t) :
      insert (0 : Fin 13) ((t.erase o).map e.toEmbedding) ∈ relabel e R := by
    refine mem_image.mpr ⟨t, ht, ?_⟩
    have h0 : e.toEmbedding o = 0 := ho
    rw [← h0, ← map_insert, insert_erase ot]
  apply transfer e
  have ren : relabel e (insert B R) = insert ({7, 8, 9, 10, 11} : Edge) (relabel e R) := by
    unfold relabel
    rw [image_insert, eB]
  rw [ren]
  refine fixed (relabel e R) ?_ ?_ (map_linear e R lin) ?_ ?_ ?_
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [← eA]
    exact map_subset_map.mpr (inside s hs)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [card_map]
    exact big s hs
  · simpa only [ea] using spoke a ha oa
  · simpa only [eb] using spoke b hb ob
  · simpa only [ec] using spoke c hc oc

end WindowSeven

namespace WindowSeven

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

end WindowSeven

namespace WindowSeven

open Finset

theorem extra_edge (R : Family)
    (inside : ∀ t ∈ R, t ⊆ ({0, 1, 2, 3, 4, 5, 6} : Edge))
    (big : ∀ t ∈ R, 3 ≤ t.card)
    (lin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (ha : ({0, 1, 2} : Edge) ∈ R)
    (hb : ({0, 3, 4} : Edge) ∈ R)
    (hc : ({0, 5, 6} : Edge) ∈ R)
    (t : Edge) (ht : t ∈ R) :
    t ∈ ({({0, 1, 2} : Edge), {0, 3, 4}, {0, 5, 6},
      {1, 3, 5}, {1, 3, 6}, {1, 4, 5}, {1, 4, 6},
      {2, 3, 5}, {2, 3, 6}, {2, 4, 5}, {2, 4, 6}} : Family) := by
  by_cases ea : t = {0, 1, 2}
  · rw [ea]
    exact mem_insert_self _ _
  by_cases eb : t = {0, 3, 4}
  · rw [eb]
    exact mem_insert_of_mem (mem_insert_self _ _)
  by_cases ec : t = {0, 5, 6}
  · rw [ec]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have la := lin t ht _ ha ea
  have lb := lin t ht _ hb eb
  have lc := lin t ht _ hc ec
  have n := big t ht
  -- Three intersections of size at most one cover the whole edge.
  have unite : t ∩ {0, 1, 2} ∪ t ∩ {0, 3, 4} ∪ t ∩ {0, 5, 6} = t := by
    rw [← inter_union_distrib_left, ← inter_union_distrib_left,
      show ({0, 1, 2} ∪ {0, 3, 4} ∪ {0, 5, 6} : Edge) = {0, 1, 2, 3, 4, 5, 6}
        from by decide]
    exact Finset.inter_eq_left.mpr (inside t ht)
  have c1 := card_union_le (t ∩ {0, 1, 2}) (t ∩ {0, 3, 4})
  have c2 := card_union_le (t ∩ {0, 1, 2} ∪ t ∩ {0, 3, 4}) (t ∩ {0, 5, 6})
  rw [unite] at c2
  have outside : 0 ∉ t := by
    intro h0
    have sub (s : Edge) (hs : 0 ∈ s) (h : (t ∩ s).card ≤ 1) :
        t ∩ s ⊆ ({0} : Edge) := by
      intro i hi
      exact mem_singleton.mpr (card_le_one_iff.mp h hi (mem_inter.mpr ⟨h0, hs⟩))
    have small := card_le_card (union_subset
      (union_subset (sub {0, 1, 2} (by decide) la) (sub {0, 3, 4} (by decide) lb)) (sub {0, 5, 6} (by decide) lc))
    rw [unite, card_singleton] at small
    omega
  obtain ⟨x, hx⟩ := card_eq_one.mp (show (t ∩ {0, 1, 2}).card = 1 by omega)
  obtain ⟨y, hy⟩ := card_eq_one.mp (show (t ∩ {0, 3, 4}).card = 1 by omega)
  obtain ⟨z, hz⟩ := card_eq_one.mp (show (t ∩ {0, 5, 6}).card = 1 by omega)
  have pair (v i j : Fin 13) (h : t ∩ {0, i, j} = {v}) : v = i ∨ v = j := by
    obtain ⟨hv, hs⟩ := mem_inter.mp (show v ∈ t ∩ {0, i, j} by rw [h]; simp)
    simp only [mem_insert, mem_singleton] at hs
    exact hs.resolve_left (fun hzero => outside (hzero ▸ hv))
  rw [hx, hy, hz, union_assoc, singleton_union, singleton_union] at unite
  rw [← unite]
  rcases pair x _ _ hx with rfl | rfl <;>
    rcases pair y _ _ hy with rfl | rfl <;>
    rcases pair z _ _ hz with rfl | rfl <;> decide

end WindowSeven

namespace WindowSeven
open Finset

/- Each packet is a color class. Its entries may share two vertices,
since distinct edges sharing two vertices cannot occur together.
Only intersections of cardinality one are forbidden. -/
private def packet (i : Fin 13) : List (List (Fin 13)) :=
  match i.val with
  | 0 => [[0,9], [1,8], [2,6], [4,10], [5,11]]
  | 1 => [[1,4,6], [0,11], [1,6], [3,12], [5,9]]
  | 2 => [[1,11], [2,12], [3,10], [4,6], [5,8]]
  | 3 => [[1,4,5], [2,10], [3,11], [4,5], [6,7], [8,12]]
  | 4 => [[2,4,6], [0,10], [1,9], [2,4], [3,5], [7,12]]
  | 5 => [[0,12], [1,5], [2,11], [3,7], [4,9], [6,8]]
  | 6 => [[0,1,2], [3,9], [4,11], [5,12], [6,10]]
  | 7 => [[0,3,4], [1,7], [2,8], [5,10], [6,11], [9,12]]
  | 8 => [[1,3,5], [1,3,6], [0,7], [1,3], [2,9], [4,8], [10,12]]
  | 9 => [[2,3,5], [1,12], [2,3], [4,7], [6,9]]
  | 10 => [[2,3,6], [0,8], [1,10], [3,6], [4,12], [5,7]]
  | 11 => [[0,5,6], [1,4], [2,7], [3,8], [11,12]]
  | _ => [[2,4,5], [7,8,9,10,11], [2,5], [6,12]]

private def safe (a b : List (Fin 13)) : Bool :=
  a.all fun x => !(b.contains x) || a.any fun y => y != x && b.contains y

private def appears (a : List (Fin 13)) : Bool :=
  (List.finRange 13).any fun c => (packet c).contains a

private def together (i j : Fin 13) (a : List (Fin 13)) : Bool :=
  a.contains i && a.contains j

private def accounts (i j : Fin 13) : Bool :=
  decide (j ≤ i) || appears [i,j] || together i j [0,1,2] ||
    together i j [0,3,4] || together i j [0,5,6] || together i j [7,8,9,10,11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem safe_check :
    ((List.finRange 13).all fun i => (packet i).all fun a =>
      (packet i).all fun b => safe a b) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pair_check :
    ((List.finRange 13).all fun i => (List.finRange 13).all fun j =>
      accounts i j) = true := by decide +kernel

def Listed (e : Edge) : Prop := ∃ c : Fin 13, ∃ a ∈ packet c, a.toFinset = e

private theorem appears_listed {a : List (Fin 13)} (ha : appears a = true) :
    Listed a.toFinset := by
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp ha
  exact ⟨c,a,List.contains_iff_mem.mp hc,rfl⟩

private theorem no_single (c : Fin 13) (a b : List (Fin 13))
    (ha : a ∈ packet c) (hb : b ∈ packet c) :
    (a.toFinset ∩ b.toFinset).card ≠ 1 := by
  have hc := List.all_eq_true.mp safe_check c (by simp)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp hc a ha) b hb
  intro one
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  have mem : x ∈ a.toFinset ∩ b.toFinset := hx.symm ▸ mem_singleton_self x
  obtain ⟨xa,xb⟩ := mem_inter.mp mem
  have rule := List.all_eq_true.mp ok x (List.mem_toFinset.mp xa)
  have hit := List.contains_iff_mem.mpr (List.mem_toFinset.mp xb)
  simp only [hit, Bool.not_true, Bool.false_or] at rule
  obtain ⟨y,ya,hy⟩ := List.any_eq_true.mp rule
  simp only [Bool.and_eq_true] at hy
  obtain ⟨ne,yb⟩ := hy
  have ym : y ∈ a.toFinset ∩ b.toFinset := mem_inter.mpr
    ⟨List.mem_toFinset.mpr ya, List.mem_toFinset.mpr (List.contains_iff_mem.mp yb)⟩
  rw [hx,mem_singleton] at ym
  simp [ym] at ne

theorem large_listed :
    ∀ t ∈ ({({7,8,9,10,11} : Edge),{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,3,6},{1,4,5},{1,4,6},
      {2,3,5},{2,3,6},{2,4,5},{2,4,6}} : Family), Listed t := by
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using (appears_listed (a := [7,8,9,10,11]) (by decide +kernel))
  · simpa using (appears_listed (a := [0,1,2]) (by decide +kernel))
  · simpa using (appears_listed (a := [0,3,4]) (by decide +kernel))
  · simpa using (appears_listed (a := [0,5,6]) (by decide +kernel))
  · simpa using (appears_listed (a := [1,3,5]) (by decide +kernel))
  · simpa using (appears_listed (a := [1,3,6]) (by decide +kernel))
  · simpa using (appears_listed (a := [1,4,5]) (by decide +kernel))
  · simpa using (appears_listed (a := [1,4,6]) (by decide +kernel))
  · simpa using (appears_listed (a := [2,3,5]) (by decide +kernel))
  · simpa using (appears_listed (a := [2,3,6]) (by decide +kernel))
  · simpa using (appears_listed (a := [2,4,5]) (by decide +kernel))
  · simpa using (appears_listed (a := [2,4,6]) (by decide +kernel))

private theorem together_sub {i j : Fin 13} {a : List (Fin 13)}
    (h : together i j a = true) : ({i,j} : Edge) ⊆ a.toFinset := by
  simp only [together, Bool.and_eq_true] at h
  obtain ⟨p,q⟩ := h
  exact insert_subset (List.mem_toFinset.mpr (List.contains_iff_mem.mp p))
    (singleton_subset_iff.mpr (List.mem_toFinset.mpr (List.contains_iff_mem.mp q)))

theorem small_listed : ∀ i j : Fin 13, i < j →
    ¬ ({i,j} : Edge) ⊆ {0,1,2} → ¬ ({i,j} : Edge) ⊆ {0,3,4} →
    ¬ ({i,j} : Edge) ⊆ {0,5,6} → ¬ ({i,j} : Edge) ⊆ {7,8,9,10,11} →
    Listed {i,j} := by
  intro i j lt h0 h1 h2 h3
  have h := List.all_eq_true.mp (List.all_eq_true.mp pair_check i (by simp)) j (by simp)
  simp only [accounts,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ((((ge|yes)|c0)|c1)|c2)|c3
  · exact (not_le_of_gt lt ge).elim
  · simpa using appears_listed yes
  · exact (h0 (by simpa using together_sub c0)).elim
  · exact (h1 (by simpa using together_sub c1)).elim
  · exact (h2 (by simpa using together_sub c2)).elim
  · exact (h3 (by simpa using together_sub c3)).elim

theorem of_listed (F : Family) (coverage : ∀ t ∈ completed F, Listed t)
    (lin : ∀ a ∈ completed F, ∀ b ∈ completed F, a ≠ b → (a ∩ b).card ≤ 1) :
    Good F := by
  classical
  let color (t : Edge) : Fin 13 := if h : Listed t then Classical.choose h else 0
  have ok (t : Edge) (ht : t ∈ completed F) : ∃ a ∈ packet (color t), a.toFinset = t := by
    have h := coverage t ht
    dsimp only [color]
    rw [dif_pos h]
    exact Classical.choose_spec h
  refine ⟨color, ?_⟩
  intro a b ha hb ne hit eq
  obtain ⟨u,hu,eu⟩ := ok a ha
  obtain ⟨v,hv,ev⟩ := ok b hb
  rw [eq] at hu
  have imp := no_single _ u v hu hv
  rw [eu,ev] at imp
  exact imp (le_antisymm (lin a ha b hb ne) (Finset.card_pos.mpr hit))
end WindowSeven

namespace WindowSeven
open Finset

private theorem from_pair (x : Edge) (h : x.card = 2)
    (h0 : ¬ x ⊆ {0,1,2}) (h1 : ¬ x ⊆ {0,3,4}) (h2 : ¬ x ⊆ {0,5,6})
    (h3 : ¬ x ⊆ {7,8,9,10,11}) : Listed x := by
  obtain ⟨i,j,d,rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne d with lt|gt
  · exact small_listed i j lt h0 h1 h2 h3
  · rw [pair_comm] at h0 h1 h2 h3 ⊢
    exact small_listed j i gt h0 h1 h2 h3

theorem fixed (Q : Family)
    (inside : ∀ t ∈ Q, t ⊆ ({0,1,2,3,4,5,6} : Edge))
    (big : ∀ t ∈ Q, 3 ≤ t.card)
    (lin : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (a ∩ b).card ≤ 1)
    (ha : ({0,1,2} : Edge) ∈ Q) (hb : ({0,3,4} : Edge) ∈ Q) (hc : ({0,5,6} : Edge) ∈ Q) :
    Good (insert ({7,8,9,10,11} : Edge) Q) := by
  let B : Edge := {7,8,9,10,11}
  have dis (t : Edge) (ht : t ∈ Q) : Disjoint t B :=
    Disjoint.mono_left (inside t ht) (show Disjoint ({0,1,2,3,4,5,6} : Edge)
      ({7,8,9,10,11} : Edge) by decide)
  apply of_listed
  · intro t ht
    rcases mem_union.mp ht with old|young
    · apply large_listed
      rcases mem_insert.mp old with eq|hin
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert.mpr (Or.inr (extra_edge Q inside big lin ha hb hc t hin))
    · obtain ⟨hp, miss⟩ := mem_filter.mp young
      exact from_pair t (mem_powersetCard.mp hp).2
        (miss _ (mem_insert_of_mem ha)) (miss _ (mem_insert_of_mem hb))
        (miss _ (mem_insert_of_mem hc)) (miss _ (mem_insert_self _ _))
  · apply linear_completed
    intro a h b k ne
    rcases mem_insert.mp h with rfl|ha'
    · rcases mem_insert.mp k with rfl|hb'
      · exact (ne rfl).elim
      · have e := disjoint_iff_inter_eq_empty.mp (dis b hb').symm
        rw [e, card_empty]
        decide
    · rcases mem_insert.mp k with rfl|hb'
      · have e := disjoint_iff_inter_eq_empty.mp (dis a ha')
        rw [e, card_empty]
        decide
      · exact lin _ ha' _ hb' ne

end WindowSeven

namespace WindowSeven
open Finset

private theorem support_le (s n w : ℕ)
    (hi : (s * 16 + n) * 2^64 + w < 2328903525519295347110) :
    s ≤ 7 := by
  by_contra bad
  have h : 128 ≤ s * 16 + n := by omega
  have bound : 2328903525519295347110 ≤ 128 * 2^64 := by decide
  exact (not_le_of_gt hi) (bound.trans ((Nat.mul_le_mul_right _ h).trans
    (Nat.le_add_right _ _)))

private theorem split_support (G : Family) (B : Edge)
    (bh : B.card ≤ 5) (full : (G.biUnion id).card = 12)
    (a : ((G.erase B).biUnion id).card ≤ 7) :
    ((G.erase B).biUnion id).card = 7 ∧ B.card = 5 ∧
    Disjoint ((G.erase B).biUnion id) B := by
  have sub : G.biUnion id ⊆ (G.erase B).biUnion id ∪ B := by
    intro v hv
    obtain ⟨t,ht,hv⟩ := mem_biUnion.mp hv
    by_cases eq : t = B
    · subst t
      exact mem_union_right _ hv
    exact mem_union_left _ (mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨eq,ht⟩,hv⟩)
  have low := card_le_card sub
  have add := card_union_add_card_inter ((G.erase B).biUnion id) B
  refine ⟨by omega, by omega, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp ?_)⟩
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

end WindowSeven

open WindowSeven Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H2 := by
  apply WindowSeven.cover
  intro G valid dense witness
  obtain ⟨B, hb, _, _, hi⟩ := witness
  have supp := WindowSeven.support_le _ _ _ hi
  obtain ⟨a,b,hdis⟩ := WindowSeven.split_support G B (valid.1 B hb.1).2 dense.2.2 supp
  have n : 5 ≤ (G.erase B).card := by
    have := Finset.card_erase_add_one hb.1
    have := dense.1
    omega
  have result : Good (insert B (G.erase B)) := by
    refine by_star (G.erase B) _ B a b hdis n ?_ ?_ ?_ fixed
    · intro t ht v hv
      exact mem_biUnion.mpr ⟨t,ht,hv⟩
    · exact fun t ht => (valid.1 t (mem_of_mem_erase ht)).1
    · exact fun t ht u hu => valid.2.1 t (mem_of_mem_erase ht) u (mem_of_mem_erase hu)
  rw [insert_erase hb.1] at result
  exact result
