import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H3_R1

/-
Eleven-point remainders, the upper ranges.

Kirchweger, Peitl and Szeider (SAT 2023, 10.4230/LIPIcs.SAT.2023.13,
Proposition 9 and Theorem 14) cover the required 13-vertex colorability
range with at least 55 edges by a SAT calculation. We give an explicit
construction by minimal seven-edge covers and exchange certificates.

Every linear triple family on eleven points with full support and
at least seven edges contains a full-support seven-edge subfamily.
In a minimal cover choose one private point per edge. The remaining
pairs are distinct and avoid all chosen private points. Eight or more
edges would leave at most three vertices for the pairs.

We build representatives by deleting minimum intersection degree
triples. Choose the earliest representative of any full-support
seven-edge subfamily, over all relabelings. If a further triple would
produce a copy of an earlier full-support representative it can be
discarded. Lean checks a permutation for every such exclusion.
The remaining choices of one to three extra triples are covered by
explicit twelve-color palettes. The distinguished edge takes the last
color. The tables and witnesses are local data checked in the kernel.

ChatGPT 6.3 Astra Pro contributed exchange arguments and independent
calculations. Codex generated, formalized and verified the certificates.
-/

namespace Eleven20
open Finset
abbrev Edge := Finset (Fin 13)
abbrev Family := Finset Edge
def Lin (F : Family) := ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1
def n4 (F : Family) := (F.filter fun a => a.card = 4).card
def O1 : Edge := {11}
def I11 : Edge := {0,1,2,3,4,5,6,7,8,9,10}
def completed (F : Family) : Family :=
  F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)
def Good (F : Family) : Prop :=
  ∃ c : Edge → Fin 13, ∀ A B : Edge, A ∈ completed F → B ∈ completed F →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B
def relabel (e : Fin 13 ≃ Fin 13) (F : Family) : Family :=
  F.image (Finset.map e.toEmbedding)

def edge (n : ℕ) : Edge := univ.filter fun v : Fin 13 => n.testBit v.val
def fam (xs : List ℕ) : Family := (xs.map edge).toFinset

theorem bit_mem {x : Fin 13} {n : ℕ} : x ∈ edge n ↔ n.testBit x.val = true := by
  simp [edge]

theorem in_fam {a : Edge} {xs : List ℕ} : a ∈ fam xs ↔ ∃ x ∈ xs, edge x = a := by
  simp [fam]

theorem and_edge (a b : ℕ) : edge (a &&& b) = edge a ∩ edge b := by
  ext i
  simp [bit_mem]

theorem or_edge (a b : ℕ) : edge (a ||| b) = edge a ∪ edge b := by
  ext i
  simp [bit_mem]

theorem empty_edge : edge 0 = ∅ := by
  ext i
  simp [bit_mem]

theorem single_edge (v : Fin 13) : edge (2 ^ v.val) = {v} := by
  ext i
  simp only [bit_mem, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton]
  exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩

theorem eq_low (a b : ℕ) (e : edge a = edge b) : a % 8192 = b % 8192 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (a % 2^13).testBit i = (b % 2^13).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases lt : i < 13
  · have h : (⟨i,lt⟩ : Fin 13) ∈ edge a ↔ (⟨i,lt⟩ : Fin 13) ∈ edge b := by rw [e]
    simp only [bit_mem] at h
    simp only [lt, decide_true, Bool.true_and]
    exact Bool.eq_iff_iff.mpr h
  · simp [lt]

def tiny (v : ℕ) : Bool :=
  let z := v % 8192
  (z &&& (z-1)) == 0
def compatible (xs : List ℕ) (e : ℕ) : Bool :=
  xs.all fun f => tiny (f &&& e)
def safe (a b : ℕ) : Bool :=
  let z := (a &&& b) % 8192
  (z == 0) || !tiny (a &&& b)

theorem singleton_data (v : ℕ) (one : (edge v).card = 1) :
    v % 8192 ≠ 0 ∧ tiny v = true := by
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have q := eq_low v (2 ^ i.val) (hi.trans (single_edge i).symm)
  have lt : (2 : ℕ)^i.val < 8192 := by
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) i.isLt
  rw [Nat.mod_eq_of_lt lt] at q
  unfold tiny
  simp only [q,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self,beq_self_eq_true,and_true]
  exact Nat.ne_of_gt (Nat.pow_pos (by decide))

theorem compatible_ok (xs : List ℕ) (e : ℕ)
    (h : ∀ a ∈ fam xs, (a ∩ edge e).card ≤ 1) : compatible xs e = true := by
  apply List.all_eq_true.mpr
  intro f hf
  have small : (edge (f &&& e)).card ≤ 1 := by
    rw [and_edge]
    exact h _ (in_fam.mpr ⟨f,hf,rfl⟩)
  by_cases z : (edge (f &&& e)).card = 0
  · have q := eq_low _ 0 ((card_eq_zero.mp z).trans empty_edge.symm)
    simp [tiny,q]
  · exact (singleton_data _ (by omega : (edge (f &&& e)).card = 1)).2

theorem safe_ok (a b : ℕ) (h : safe a b = true) : (edge a ∩ edge b).card ≠ 1 := by
  rw [← and_edge]
  intro one
  obtain ⟨hne,ht⟩ := singleton_data _ one
  simp [safe,hne,ht] at h

def joinMasks (xs : List ℕ) : ℕ := xs.foldr (fun v z => v ||| z) 0

theorem joinMasks_ok (xs : List ℕ) : edge (joinMasks xs) = (fam xs).biUnion id := by
  induction xs with
  | nil => simp [joinMasks,empty_edge,fam]
  | cons v xs ih =>
    change edge (v ||| joinMasks xs) = _
    rw [or_edge, ih]
    simp [fam]

theorem iCode : edge 2047 = I11 := by decide
theorem oCode : edge 2048 = O1 := by decide

def pushBits (f : Fin 13 → Fin 13) (a : ℕ) (L : List (Fin 13)) : ℕ :=
  L.foldr (fun v r => if a.testBit v.val then 2 ^ (f v).val ||| r else r) 0

theorem pushBits_ok (f : Fin 13 → Fin 13) (a : ℕ) (L : List (Fin 13)) :
    edge (pushBits f a L) = (L.toFinset ∩ edge a).image f := by
  induction L with
  | nil => simp [pushBits,empty_edge]
  | cons v L ih =>
    change edge (if a.testBit v.val then 2^(f v).val ||| pushBits f a L
      else pushBits f a L) = _
    rw [List.toFinset_cons]
    by_cases h : v ∈ edge a
    · rw [if_pos (bit_mem.mp h),or_edge,ih,single_edge]
      rw [insert_inter_of_mem h, image_insert, singleton_union]
    · rw [if_neg (fun h' => h (bit_mem.mpr h')), ih,insert_inter_of_notMem h]

def perm (n : ℕ) (v : Fin 13) : Fin 13 :=
  if v.val < 11 then ⟨n / 11^v.val % 11, by
    have := Nat.mod_lt (n/11^v.val) (by decide : 0 < 11)
    omega⟩ else v
def applyMask (n a : ℕ) : ℕ := pushBits (perm n) a (List.finRange 13)

theorem applyMask_ok (n a : ℕ) : edge (applyMask n a) = (edge a).image (perm n) := by
  rw [applyMask, pushBits_ok, show (List.finRange 13).toFinset = univ by decide, univ_inter]

def validation (n : ℕ) : Bool := (applyMask n 2047 == 2047)
theorem permutation (n : ℕ) (yes : validation n = true) :
    ∃ e : Fin 13 ≃ Fin 13, e.toFun = perm n ∧ I11.map e.toEmbedding = I11 ∧
    O1.map e.toEmbedding = O1 := by
  have mapI : I11.image (perm n) = I11 := by
    rw [← iCode, ← applyMask_ok, show applyMask n 2047 = 2047 from eq_of_beq yes]
  have fix : ∀ v : Fin 13, v ∉ I11 → perm n v = v := by
    intro v hv
    have v11 : ¬ v.val < 11 := (show ∀ w : Fin 13, w ∉ I11 → ¬ w.val < 11 by decide) v hv
    simp [perm,v11]
  have onto : Function.Surjective (perm n) := by
    intro a
    by_cases ha : a ∈ I11
    · obtain ⟨v,_,eq⟩ := mem_image.mp (show a ∈ I11.image (perm n) by rwa [mapI])
      exact ⟨v,eq⟩
    · exact ⟨a,fix a ha⟩
  let e := Equiv.ofBijective (perm n) (Finite.surjective_iff_bijective.mp onto)
  refine ⟨e,rfl,?_,?_⟩
  · rw [map_eq_image]
    exact mapI
  · rw [map_eq_image]
    change O1.image (perm n) = O1
    simp [O1,perm]

end Eleven20

namespace Eleven20
open Finset

private theorem basePairCost (F : Family) (big : ∀ a ∈ F, 3 ≤ a.card) :
    F.card * 2 ≤ ∑ a ∈ F, (a.card.choose 2 - 1) := by
  calc
    _ = ∑ _a ∈ F, 2 := by simp
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro a ha
      have h := Nat.choose_le_choose 2 (big a ha)
      have c : Nat.choose 3 2 = 3 := by decide
      omega

private theorem fourPairCost (a : Edge) (big : 4 ≤ a.card) :
    5 ≤ a.card.choose 2 - 1 := by
  have h := Nat.choose_le_choose 2 big
  have c : Nat.choose 4 2 = 6 := by decide
  omega

theorem reshape (G : Family) (x : Edge) (hx : x ∈ G)
    (maxi : ∀ b ∈ G, b.card ≤ x.card)
    (size : ∀ b ∈ G, 3 ≤ b.card ∧ b.card ≤ 5)
    (cost : ∑ b ∈ G, (b.card.choose 2 - 1) ≤ 23)
    (many : 5 ≤ (G.erase x).card) :
    (∀ a ∈ G.erase x, a.card = 3 ∨ a.card = 4) ∧
    (n4 (G.erase x) = 0 ∨
      (n4 (G.erase x) = 1 ∧ (G.erase x).card ≤ 7) ∨
      (n4 (G.erase x) = 2 ∧ (G.erase x).card ≤ 6)) := by
  have splitX := add_sum_erase G (fun b : Edge => b.card.choose 2 - 1) hx
  -- A surviving five-edge would force two five-edges and at least four other edges.
  have small (a : Edge) (ha : a ∈ G.erase x) : a.card = 3 ∨ a.card = 4 := by
    have ag := mem_of_mem_erase ha
    obtain ⟨lo, hi⟩ := size a ag
    by_contra bad
    have a5 : a.card = 5 := by omega
    have x5 : x.card = 5 := by
      have h := maxi a ag
      have h' := (size x hx).2
      omega
    have ac : a.card.choose 2 - 1 = 9 := by rw [a5]; decide
    have xc : x.card.choose 2 - 1 = 9 := by rw [x5]; decide
    have splitA := add_sum_erase (G.erase x) (fun b : Edge => b.card.choose 2 - 1) ha
    have rem := basePairCost ((G.erase x).erase a)
      (fun b hb => (size b (mem_of_mem_erase (mem_of_mem_erase hb))).1)
    have n := card_erase_add_one ha
    omega
  refine ⟨small, ?_⟩
  by_cases zero : n4 (G.erase x) = 0
  · exact Or.inl zero
  -- Every four-edge costs three more than a triple, and x costs at least five.
  have pos : 0 < ((G.erase x).filter fun a => a.card = 4).card :=
    Nat.pos_of_ne_zero zero
  obtain ⟨a, ha⟩ := card_pos.mp pos
  obtain ⟨ar, a4⟩ := mem_filter.mp ha
  have cx := fourPairCost x (a4.symm.le.trans (maxi a (mem_of_mem_erase ar)))
  have rem : ∑ b ∈ G.erase x, (b.card.choose 2 - 1) =
      (G.erase x).card * 2 + n4 (G.erase x) * 3 := by
    calc
      _ = ∑ b ∈ G.erase x, (2 + if b.card = 4 then 3 else 0) := by
        refine sum_congr rfl ?_
        intro b hb
        rcases small b hb with h | h <;> rw [h] <;> decide
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [n4]
  omega

theorem tenEdges (G : Family)
    (size : ∀ b ∈ G, 3 ≤ b.card ∧ b.card ≤ 5)
    (cost : ∑ b ∈ G, (b.card.choose 2 - 1) ≤ 23)
    (num : G.card = 11) : ∀ a ∈ G, a.card = 3 := by
  intro a ha
  have lo := (size a ha).1
  by_contra bad
  have ac := fourPairCost a (by omega)
  have splitA := add_sum_erase G (fun b : Edge => b.card.choose 2 - 1) ha
  have rem := basePairCost (G.erase a) (fun b hb => (size b (mem_of_mem_erase hb)).1)
  have n := card_erase_add_one ha
  omega

end Eleven20

namespace Eleven20
open Finset

def Paintable (F : Family) : Prop :=
  ∃ packets : Fin 12 → Family,
    (∀ i, ∀ a ∈ packets i, ∀ b ∈ packets i, (a ∩ b).card ≠ 1) ∧
    (∀ a ∈ F, ∃ i, a ∈ packets i) ∧
    ∀ b : Edge, b.card = 2 → b ≠ O1 → (∀ a ∈ F, ¬ b ⊆ a) → ∃ i, b ∈ packets i

-- An uncovered pair cannot share both its vertices with a different
-- member of the completed family.
private theorem linCompleted (F : Family) (lin : Lin F) : Lin (completed F) := by
  have pair (a b : Edge) (ha : a ∈ (univ.powersetCard 2).filter
      (fun z => ∀ t ∈ F, ¬ z ⊆ t)) (hb : b ∈ completed F) (ne : a ≠ b) :
      (a ∩ b).card ≤ 1 := by
    obtain ⟨hp, uncovered⟩ := mem_filter.mp ha
    have sa := (mem_powersetCard.mp hp).2
    by_contra bad
    have eq : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by omega)
    have sub : a ⊆ b := by
      intro i hi
      exact (mem_inter.mp (show i ∈ a ∩ b from eq.symm ▸ hi)).2
    rcases mem_union.mp hb with old | fresh
    · exact uncovered b old sub
    · have sb := (mem_powersetCard.mp (mem_filter.mp fresh).1).2
      exact ne (eq_of_subset_of_card_le sub (by omega))
  intro a ha b hb ne
  rcases mem_union.mp ha with old | fresh
  · rcases mem_union.mp hb with old' | fresh'
    · exact lin a old b old' ne
    · rw [inter_comm]
      exact pair b a fresh' (mem_union_left _ old) ne.symm
  · exact pair a b fresh hb ne

theorem paint (F : Family) (x : Edge) (ox : O1 ⊆ x) (lin : Lin (insert x F))
    (h : Paintable F) : Good (insert x F) := by
  classical
  obtain ⟨packets, safe, large, pairs⟩ := h
  let listed (a : Edge) := ∃ i, a ∈ packets i
  let pick (a : Edge) : Fin 12 := if ha : listed a then Classical.choose ha else 0
  have ok (a : Edge) (ha : a ∈ completed (insert x F)) (ne : a ≠ x) :
      a ∈ packets (pick a) := by
    have found : listed a := by
      rcases mem_union.mp ha with old | fresh
      · exact large a ((mem_insert.mp old).resolve_left ne)
      · obtain ⟨hp, missed⟩ := mem_filter.mp fresh
        apply pairs a (mem_powersetCard.mp hp).2
        · intro eq
          apply missed x (mem_insert_self _ _)
          rw [eq]
          exact ox
        · intro b hb
          exact missed b (mem_insert_of_mem hb)
    dsimp only [pick]
    rw [dif_pos found]
    exact Classical.choose_spec found
  -- Reserve the last color for the exterior edge.
  let color (a : Edge) : Fin 13 := if a = x then Fin.last 12 else (pick a).castSucc
  have fresh (i : Fin 12) : i.castSucc ≠ Fin.last 12 := by
    intro e
    have val := congrArg Fin.val e
    change i.val = 12 at val
    omega
  refine ⟨color, ?_⟩
  intro a b ha hb ne hit eq
  dsimp only [color] at eq
  by_cases ax : a = x
  · have bx : b ≠ x := fun h => ne (ax.trans h.symm)
    rw [if_pos ax, if_neg bx] at eq
    exact fresh (pick b) eq.symm
  by_cases bx : b = x
  · rw [if_neg ax, if_pos bx] at eq
    exact fresh (pick a) eq
  rw [if_neg ax, if_neg bx] at eq
  have pa := ok a ha ax
  rw [Fin.castSucc_inj.mp eq] at pa
  exact safe (pick b) a pa b (ok b hb bx)
    (le_antisymm (linCompleted _ lin a ha b hb ne) (card_pos.mpr hit))

end Eleven20

namespace Eleven20
open Finset

-- Among edges of the needed size we can delete one of minimum degree.
-- Counting the edge itself is harmless and simplifies transport.
def rank (F : Family) (b : Edge) : ℕ := (F.filter fun a => (a ∩ b).Nonempty).card
def Preferred (F : Family) (x : Edge) : Prop :=
  ∀ b ∈ F, b.card = x.card → rank F x ≤ rank F b

theorem rank_map (e : Fin 13 ≃ Fin 13) (F : Family) (b : Edge) :
    rank (relabel e F) (b.map e.toEmbedding) = rank F b := by
  unfold rank relabel
  rw [filter_image, card_image_of_injective _ (map_injective e.toEmbedding)]
  simp only [←map_inter, map_nonempty]

theorem preferred_map (e : Fin 13 ≃ Fin 13) (F : Family) (x : Edge)
    (h : Preferred F x) : Preferred (relabel e F) (x.map e.toEmbedding) := by
  intro b hb eq
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  rw [card_map, card_map] at eq
  rw [rank_map, rank_map]
  exact h y hy eq

def hits (a b : ℕ) : Bool := !(((a &&& b) % 8192) == 0)
def tally (xs : List ℕ) (b : ℕ) := xs.countP fun a => hits a b

theorem hits_ok (a b : ℕ) : hits a b = decide ((edge a ∩ edge b).Nonempty) := by
  have key : (a &&& b) % 8192 = 0 ↔ edge (a &&& b) = ∅ := by
    constructor
    · intro h
      ext i
      have q := congrArg (fun z : ℕ => z.testBit i.val) h
      change ((a &&& b) % 2^13).testBit i.val = (0 : ℕ).testBit i.val at q
      simp only [Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and,
        Nat.zero_testBit] at q
      simp [bit_mem, q]
    · intro h
      exact eq_low _ 0 (h.trans empty_edge.symm)
  rw [←and_edge]
  apply Bool.eq_iff_iff.mpr
  simp [hits, key, Finset.nonempty_iff_ne_empty]

theorem tally_ok {xs : List ℕ} (nd : (xs.map edge).Nodup) (b : ℕ) :
    tally xs b = rank (fam xs) (edge b) := by
  unfold rank fam tally
  rw [nd.card_eq_countP,List.countP_map]
  simp only [Function.comp_def, hits_ok]

def leastTest (xs : List ℕ) (a : ℕ) : Bool :=
  let ys := a :: xs
  let r := tally ys a
  xs.all fun b => !((edge b).card == (edge a).card) || decide (r ≤ tally ys b)

theorem leastTest_ok (xs : List ℕ) (a : ℕ)
    (h : Preferred (insert (edge a) (fam xs)) (edge a))
    (sz : (insert (edge a) (fam xs)).card = xs.length + 1) : leastTest xs a = true := by
  have e : fam (a::xs) = insert (edge a) (fam xs) := by simp [fam]
  rw [←e] at h sz
  have nd : ((a::xs).map edge).Nodup := by
    have c : (fam (a::xs)).card = ((a::xs).map edge).length := by simpa using sz
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (((a::xs).map edge) : Multiset Edge))).mp c
  unfold leastTest
  apply List.all_eq_true.mpr
  intro b hb
  by_cases eq : (edge b).card = (edge a).card
  · have ok := h (edge b) (in_fam.mpr ⟨b,List.mem_cons_of_mem _ hb,rfl⟩) eq
    simp only [tally_ok nd, eq, beq_self_eq_true, Bool.not_true, Bool.false_or,
      decide_eq_true_eq]
    exact ok
  · simp [eq]

theorem lowChoice {F : Family} {d q : ℕ}
    (ex : ∃ b ∈ F, b.card = d ∧ n4 (F.erase b) = q) :
    ∃ a ∈ F, a.card = d ∧ n4 (F.erase a) = q ∧ Preferred F a := by
  obtain ⟨b,hb,hb',hb4⟩ := ex
  obtain ⟨a,ha,lo⟩ := exists_min_image (F.filter fun t => t.card = d) (rank F)
    ⟨b,mem_filter.mpr ⟨hb,hb'⟩⟩
  obtain ⟨hf,eq⟩ := mem_filter.mp ha
  refine ⟨a,hf,eq,?_,?_⟩
  · have same (x : Edge) (hx : x ∈ F) (hx' : x.card = d) :
        n4 (F.erase x) + (if d = 4 then 1 else 0) = n4 F := by
      unfold n4
      rw [filter_erase]
      by_cases u : d = 4
      · rw [if_pos u]
        exact card_erase_add_one (mem_filter.mpr ⟨hx,hx'.trans u⟩)
      · have no : x ∉ F.filter fun t => t.card = 4 := by simp [hx',u]
        rw [erase_eq_of_notMem no, if_neg u, add_zero]
    have i := same a hf eq
    have j := same b hb hb'
    omega
  · intro y hy same
    exact lo y (mem_filter.mpr ⟨hy,same.trans eq⟩)

end Eleven20

namespace Eleven20
open Finset

structure Deck where
  width : ℕ
  count : ℕ
  data : ℕ

def rows (K : Deck) (i : ℕ) : List ℕ :=
  let w := K.data >>> (11 * i * K.width)
  (List.range K.width).map fun j => (w >>> (11*j)) % 2048

def Moves (F : Family) (L : Deck) : Prop :=
  ∃ e : Fin 13 ≃ Fin 13, I11.map e.toEmbedding = I11 ∧ O1.map e.toEmbedding = O1 ∧
    ∃ i < L.count, relabel e F = fam (rows L i)

def Expands (K L : Deck) (S : List ℕ) : Prop :=
  ∀ i < K.count, ∀ a ∈ S, (∀ b ∈ fam (rows K i), (b ∩ edge a).card ≤ 1) →
    Preferred (insert (edge a) (fam (rows K i))) (edge a) →
    (insert (edge a) (fam (rows K i))).card = (rows K i).length + 1 →
    Moves (insert (edge a) (fam (rows K i))) L

def Complete (d : ℕ) (S : List ℕ) : Prop :=
  ∀ a : Edge, a ⊆ I11 → a.card = d → ∃ c ∈ S, edge c = a

def buildAll (d : ℕ) (S : List ℕ) : Bool :=
  (List.range 2048).all fun n => !(decide ((edge n).card = d)) || S.contains n

theorem buildAll_ok (d : ℕ) (S : List ℕ) (h : buildAll d S = true) : Complete d S := by
  intro a sub size
  let z := joinMasks (a.toList.map fun i => 2^i.val)
  have eq : edge z = a := by
    unfold z
    rw [joinMasks_ok]
    ext i
    simp only [mem_biUnion,in_fam,List.mem_map,Finset.mem_toList,id_eq]
    constructor
    · rintro ⟨u,⟨v,⟨t,ht,rfl⟩,rfl⟩,hi⟩
      simp only [single_edge, mem_singleton] at hi
      exact hi.symm ▸ ht
    · intro hi
      exact ⟨{i},⟨2^i.val,⟨i,hi,rfl⟩,single_edge i⟩,mem_singleton_self _⟩
  have eq' : edge (z % 2048) = a := by
    change edge (z % 2^11) = a
    ext i
    rw [bit_mem,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,←bit_mem,eq]
    exact ⟨And.right,fun hi => ⟨(show ∀ v ∈ I11, v.val < 11 by decide) i (sub hi),hi⟩⟩
  have ok := List.all_eq_true.mp h (z%2048) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  refine ⟨z%2048,?_,eq'⟩
  simpa only [eq',size,decide_true,Bool.not_true,Bool.false_or,List.contains_iff_mem] using ok

theorem fam_subset {xs ys : List ℕ} (h : xs.all ys.contains = true) :
    fam xs ⊆ fam ys := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := in_fam.mp ha
  exact in_fam.mpr ⟨x,List.contains_iff_mem.mp (List.all_eq_true.mp h x hx),rfl⟩

-- A code gives the destination index and the eleven base-11 digits of a permutation.
def matchNext (src : List ℕ) (L : Deck) (w : ℕ) : Bool :=
  let i := w % 2048
  let n := w / 2048
  let a := src.map (applyMask n)
  let b := rows L i
  decide (i < L.count) && validation n && a.all b.contains && b.all a.contains

theorem matchNext_ok (src : List ℕ) (L : Deck) (w : ℕ)
    (h : matchNext src L w = true) : Moves (fam src) L := by
  simp only [matchNext,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,he,hI,hO⟩ := permutation _ h.1.1.2
  refine ⟨e,hI,hO,w%2048,h.1.1.1,?_⟩
  have eq : relabel e (fam src) = fam (src.map (applyMask (w/2048))) := by
    ext a
    simp only [relabel,mem_image,in_fam,List.mem_map]
    have applyEq (x : ℕ) : (edge x).map e.toEmbedding = edge (applyMask (w/2048) x) := by
      rw [map_eq_image, applyMask_ok]
      change (edge x).image e.toFun = _
      rw [he]
    constructor
    · rintro ⟨b,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(applyEq x).symm⟩
    · rintro ⟨c,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,applyEq x⟩
  exact eq.trans (Subset.antisymm (fam_subset h.1.2) (fam_subset h.2))

def replay (xs : List ℕ) (L : Deck) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: tail, w =>
    if compatible xs a && leastTest xs a then
      matchNext (a::xs) L (w % 1125899906842624) && replay xs L tail (w >>> 50)
    else replay xs L tail w

theorem replay_ok (xs : List ℕ) (L : Deck) (S : List ℕ) (w : ℕ)
    (h : replay xs L S w = true) :
    ∀ a ∈ S, (∀ b ∈ fam xs, (b ∩ edge a).card ≤ 1) →
      Preferred (insert (edge a) (fam xs)) (edge a) →
      (insert (edge a) (fam xs)).card = xs.length + 1 →
      Moves (insert (edge a) (fam xs)) L := by
  induction S generalizing w with
  | nil => simp
  | cons b tail ih =>
    intro a ha ok pref sz
    rcases List.mem_cons.mp ha with rfl|ht
    · rw [replay, if_pos (show (compatible xs a && leastTest xs a) = true from (Bool.and_eq_true _ _).mpr ⟨compatible_ok _ _ ok,leastTest_ok _ _ pref sz⟩), Bool.and_eq_true] at h
      simpa only [fam, List.map_cons, List.toFinset_cons] using matchNext_ok _ _ _ h.1
    · by_cases hb : (compatible xs b && leastTest xs b) = true
      · rw [replay,if_pos hb,Bool.and_eq_true] at h
        exact ih _ h.2 a ht ok pref sz
      · rw [replay,if_neg hb] at h
        exact ih _ h a ht ok pref sz

def allMoves (K L : Deck) (S W : List ℕ) : Bool :=
  (List.range K.count).all fun i => replay (rows K i) L S ((W[i]?).getD 0)

theorem allMoves_ok (K L : Deck) (S W : List ℕ)
    (h : allMoves K L S W = true) : Expands K L S := by
  intro i hi
  exact replay_ok _ _ _ _ (List.all_eq_true.mp h i (List.mem_range.mpr hi))

end Eleven20

namespace Eleven20
open Finset

def Cert (m q : ℕ) (K : Deck) : Prop :=
  ∀ F : Family, F.card = m → n4 F = q → Lin F →
    (∀ a ∈ F, a ⊆ I11 ∧ (a.card = 3 ∨ a.card = 4)) → Moves F K

theorem relay (e f : Fin 13 ≃ Fin 13) (R : Family) :
    relabel (e.trans f) R = relabel f (relabel e R) := by
  unfold relabel
  rw [image_image]
  congr 1
  funext s
  rw [Function.comp_apply, map_map]
  rfl

private theorem takeForAdvance {m q r d : ℕ} {F : Family}
    (num : F.card = m+1) (four : n4 F = r)
    (shape : ∀ a ∈ F, a ⊆ I11 ∧ (a.card = 3 ∨ a.card = 4))
    (rem : (d = 3 ∧ r = q ∧ q ≤ m) ∨ (d = 4 ∧ r = q+1)) :
    ∃ a ∈ F, a.card = d ∧ n4 (F.erase a) = q := by
  unfold n4 at four
  rcases rem with ⟨hd, hr, hq⟩ | ⟨hd, hr⟩
  · -- At most m of the m+1 edges have size four.
    have triple : ∃ a ∈ F, a.card = 3 := by
      by_contra no
      have eq : (F.filter fun b => b.card = 4) = F := by
        ext b
        rw [mem_filter]
        exact ⟨And.left, fun h => ⟨h, (shape b h).2.resolve_left
          (fun e => no ⟨b, h, e⟩)⟩⟩
      rw [eq] at four
      omega
    obtain ⟨a, ha, h3⟩ := triple
    refine ⟨a, ha, h3.trans hd.symm, ?_⟩
    have same : ((F.erase a).filter fun b => b.card = 4) =
        (F.filter fun b => b.card = 4) := by
      ext b
      simp only [mem_filter, mem_erase]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · rintro ⟨hb, h4⟩
        have ne : b ≠ a := by intro e; subst b; omega
        exact ⟨⟨ne, hb⟩, h4⟩
    rw [n4, same, four, hr]
  · have pos : 0 < (F.filter fun b => b.card = 4).card := by omega
    obtain ⟨a, ha⟩ := card_pos.mp pos
    obtain ⟨ag, h4⟩ := mem_filter.mp ha
    refine ⟨a, ag, h4.trans hd.symm, ?_⟩
    have eq : ((F.erase a).filter fun b => b.card = 4) =
        (F.filter fun b => b.card = 4).erase a := by
      ext b
      simp only [mem_filter, mem_erase, and_assoc]
    have cnt := card_erase_add_one ha
    rw [n4, eq]
    omega

theorem advance {m q r d : ℕ} {K L : Deck} {S : List ℕ}
    (rem : (d = 3 ∧ r = q ∧ q ≤ m) ∨ (d = 4 ∧ r = q+1)) (width : K.width = m)
    (prev : Cert m q K) (complete : Complete d S)
    (step : Expands K L S) : Cert (m+1) r L := by
  intro F num four lin shape
  obtain ⟨a, ha, size, rest, best⟩ := lowChoice (takeForAdvance num four shape rem)
  have count : (F.erase a).card = m := by
    have h := card_erase_add_one ha
    omega
  obtain ⟨e, hI, hO, i, hi, eq⟩ := prev (F.erase a) count rest
    (fun b hb c hc => lin b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
    (fun b hb => shape b (mem_of_mem_erase hb))
  have sub : a.map e.toEmbedding ⊆ I11 := by
    have h : a.map e.toEmbedding ⊆ I11.map e.toEmbedding :=
      map_subset_map.mpr (shape a ha).1
    rwa [hI] at h
  obtain ⟨t, ht, et⟩ := complete _ sub ((card_map _).trans size)
  have ok : ∀ b ∈ fam (rows K i), (b ∩ edge t).card ≤ 1 := by
    rw [← eq, et]
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [← map_inter, card_map]
    obtain ⟨ne, h⟩ := mem_erase.mp hy
    exact lin y h a ha ne
  have ins : insert (edge t) (fam (rows K i)) = relabel e F := by
    rw [et, ← eq]
    unfold relabel
    rw [← image_insert, insert_erase ha]
  have pref : Preferred (insert (edge t) (fam (rows K i))) (edge t) := by
    rw [ins,et]
    exact preferred_map e F a best
  have sz : (insert (edge t) (fam (rows K i))).card = (rows K i).length + 1 := by
    rw [ins,relabel,card_image_of_injective _ (map_injective e.toEmbedding)]
    simp [num,rows,width]
  obtain ⟨f, gI, gO, j, hj, res⟩ := step i hi t ht ok pref sz
  rw [ins] at res
  refine ⟨e.trans f, ?_, ?_, j, hj, ?_⟩
  · change I11.map (e.toEmbedding.trans f.toEmbedding) = I11
    rw [← map_map, hI, gI]
  · change O1.map (e.toEmbedding.trans f.toEmbedding) = O1
    rw [← map_map, hO, gO]
  · rw [relay]
    exact res

end Eleven20

namespace Eleven20
open Finset

-- A point permutation preserves both the original edges and all uncovered pairs.
theorem recover (e : Fin 13 ≃ Fin 13) (F : Family) (h : Good (relabel e F)) : Good F := by
  have liftEdge (a : Edge) (ha : a ∈ completed F) :
      a.map e.toEmbedding ∈ completed (relabel e F) := by
    rcases mem_union.mp ha with old | fresh
    · exact mem_union_left _ (mem_image.mpr ⟨a, old, rfl⟩)
    · obtain ⟨hp, hn⟩ := mem_filter.mp fresh
      refine mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp hp).2⟩, ?_⟩)
      intro b hb sub
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
      exact hn t ht (map_subset_map.mp sub)
  obtain ⟨c, hc⟩ := h
  refine ⟨fun a => c (a.map e.toEmbedding), ?_⟩
  intro a b ha hb ne hit
  refine hc _ _ (liftEdge a ha) (liftEdge b hb)
    (fun eq => ne (map_injective e.toEmbedding eq)) ?_
  rw [← map_inter]
  exact map_nonempty.mpr hit

theorem lin_map (e : Fin 13 ≃ Fin 13) (F : Family) (h : Lin F) : Lin (relabel e F) := by
  intro a ha b hb ne
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
  rw [← map_inter, card_map]
  exact h s hs t ht (fun eq => ne (congrArg (Finset.map e.toEmbedding) eq))

theorem support_map (e : Fin 13 ≃ Fin 13) (F : Family) :
    (relabel e F).biUnion id = (F.biUnion id).map e.toEmbedding := by
  simp only [relabel, image_biUnion, map_eq_image, biUnion_image, id_eq]

theorem n4_map (e : Fin 13 ≃ Fin 13) (F : Family) : n4 (relabel e F) = n4 F := by
  unfold n4 relabel
  rw [filter_image, card_image_of_injective _ (map_injective e.toEmbedding)]
  simp only [card_map]

-- Choose coordinates on the eleven residual points and the new point separately.
-- The only remaining point is sent to 12.
private theorem place (A Y : Edge) (sa : A.card = 11) (sy : Y.card = 1)
    (sep : Disjoint A Y) :
    ∃ e : Fin 13 ≃ Fin 13, A.map e.toEmbedding = I11 ∧ Y.map e.toEmbedding = O1 := by
  classical
  have c11 : I11.card = 11 := by decide
  have c1 : O1.card = 1 := by decide
  let a : A ≃ I11 := Finset.equivOfCardEq (sa.trans c11.symm)
  let b : Y ≃ O1 := Finset.equivOfCardEq (sy.trans c1.symm)
  let f : Fin 13 → Fin 13 := fun v =>
    if h : v ∈ A then (a ⟨v,h⟩).val else
    if k : v ∈ Y then (b ⟨v,k⟩).val else 12
  have ma : A.image f = I11 := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      simp only [f,dif_pos hu]
      exact (a ⟨u,hu⟩).property
    · intro hv
      obtain ⟨⟨u,hu⟩,he⟩ := a.surjective ⟨v,hv⟩
      refine mem_image.mpr ⟨u,hu,?_⟩
      simp only [f,dif_pos hu]
      exact congrArg Subtype.val he
  have mb : Y.image f = O1 := by
    have no {u} (hu : u ∈ Y) : u ∉ A := fun h => disjoint_left.mp sep h hu
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      simp only [f,dif_neg (no hu),dif_pos hu]
      exact (b ⟨u,hu⟩).property
    · intro hv
      obtain ⟨⟨u,hu⟩,he⟩ := b.surjective ⟨v,hv⟩
      refine mem_image.mpr ⟨u,hu,?_⟩
      simp only [f,dif_neg (no hu),dif_pos hu]
      exact congrArg Subtype.val he
  have all13 : (univ : Edge).card = 13 := by decide
  have cy := card_union_of_disjoint sep
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card
      (show (A ∪ Y).card < (univ : Edge).card by omega)
  have onto : Function.Surjective f := by
    intro v
    have hv : v ∈ insert 12 (I11 ∪ O1) := by
      rw [show insert 12 (I11 ∪ O1) = (univ : Edge) by decide]
      exact mem_univ _
    rw [← ma,← mb,← image_union] at hv
    rcases mem_insert.mp hv with hv | hv
    · obtain ⟨na,ny⟩ := notMem_union.mp hr
      exact ⟨r,by simp [f,na,ny,hv]⟩
    · obtain ⟨s,_,h⟩ := mem_image.mp hv
      exact ⟨s,h⟩
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto)
  refine ⟨e, ?_, ?_⟩
  · rw [map_eq_image]
    exact ma
  · rw [map_eq_image]
    exact mb

theorem outer (G : Family) (x : Edge) (hx : x ∈ G) (lin : Lin G)
    (full : (G.biUnion id).card = 12) (left : ((G.erase x).biUnion id).card = 11)
    (sizes : ∀ a ∈ G.erase x, a.card = 3 ∨ a.card = 4)
    (colour : ∀ R : Family, R.card = (G.erase x).card → n4 R = n4 (G.erase x) →
      Lin R → R.biUnion id = I11 → (∀ a ∈ R, a.card = 3 ∨ a.card = 4) →
      ∀ z : Edge, O1 ⊆ z → Lin (insert z R) → Good (insert z R)) :
    Good G := by
  let A := (G.erase x).biUnion id
  have sep : Disjoint A (x \ A) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have both : (x ∪ A).card = 12 := by
    rw [← insert_erase hx, biUnion_insert] at full
    exact full
  have one : (x \ A).card = 1 := by
    have h := card_union_of_disjoint sep.symm
    rw [sdiff_union_self_eq_union] at h
    change A.card = 11 at left
    omega
  obtain ⟨e, hi, ho⟩ := place A (x \ A) left one sep
  have split : relabel e G = insert (x.map e.toEmbedding) (relabel e (G.erase x)) := by
    unfold relabel
    rw [← image_insert, insert_erase hx]
  have mapped := lin_map e G lin
  rw [split] at mapped
  apply recover e G
  rw [split]
  refine colour _ ?_ (n4_map e _) ?_ ?_ ?_ _ ?_ mapped
  · exact card_image_of_injective _ (map_injective e.toEmbedding)
  · exact lin_map e (G.erase x) (fun a ha b hb =>
      lin a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
  · rw [support_map]
    exact hi
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [card_map]
    exact sizes b hb
  · rw [← ho]
    exact map_subset_map.mpr sdiff_subset

end Eleven20

namespace Eleven20
open Finset

structure Palette where
  bags : List (List ℕ)
  need : List ℕ

def packet (p : Palette) (i : Fin 12) := (p.bags[i.val]?).getD []
def present (p : Palette) (a : ℕ) : Bool :=
  (List.finRange 12).any fun i => (packet p i).contains a
def clean (g : List ℕ) : Bool := g.all fun a => g.all (safe a)

def pairCodes : List ℕ := [3,5,9,17,33,65,129,257,513,1025,2049,4097,6,10,18,34,66,130,258,514,1026,2050,4098,12,20,36,68,132,260,516,1028,2052,4100,24,40,72,136,264,520,1032,2056,4104,48,80,144,272,528,1040,2064,4112,96,160,288,544,1056,2080,4128,192,320,576,1088,2112,4160,384,640,1152,2176,4224,768,1280,2304,4352,1536,2560,4608,3072,5120,6144]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem pairHit : ∀ x y : Fin 13, x ≠ y → (2^x.val ||| 2^y.val : ℕ) ∈ pairCodes := by
  decide +kernel

def verifyPalette (p : Palette) : Bool :=
  ((List.finRange 12).all fun i => clean (packet p i)) &&
    (pairCodes.all fun b => p.need.contains b || present p b)

def covers (p : Palette) (xs : List ℕ) : Bool :=
  (xs.all (present p)) &&
  (p.need.all fun a => xs.any fun b => (a &&& b) == a)

theorem present_ok (p : Palette) (v : ℕ) (h : present p v = true) :
    ∃ i, edge v ∈ fam (packet p i) := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  exact ⟨i,in_fam.mpr ⟨v,List.contains_iff_mem.mp hi,rfl⟩⟩

theorem covers_ok (p : Palette) (xs : List ℕ) (hp : verifyPalette p = true)
    (h : covers p xs = true) : Paintable (fam xs) := by
  unfold verifyPalette at hp
  unfold covers at h
  have valid := (Bool.and_eq_true _ _).mp hp
  have hit := (Bool.and_eq_true _ _).mp h
  refine ⟨fun i => fam (packet p i),?_,?_,?_⟩
  · intro i a ha b hb
    obtain ⟨u,hu,rfl⟩ := in_fam.mp ha
    obtain ⟨v,hv,rfl⟩ := in_fam.mp hb
    have hg := List.all_eq_true.mp valid.1 i (List.mem_finRange i)
    exact safe_ok _ _ (List.all_eq_true.mp (List.all_eq_true.mp hg _ hu) _ hv)
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := in_fam.mp ha
    exact present_ok _ _ (List.all_eq_true.mp hit.1 _ hv)
  · intro b cb _ missing
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp cb
    let a := (2^x.val ||| 2^y.val : ℕ)
    have eq : edge a = {x,y} := by
      unfold a
      rw [or_edge,single_edge,single_edge,singleton_union]
    have chk := List.all_eq_true.mp valid.2 a (pairHit _ _ xy)
    simp only [Bool.or_eq_true,List.contains_iff_mem] at chk
    rcases chk with nd|use
    · obtain ⟨r,hr,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp hit.2 a nd)
      apply False.elim
      apply missing (edge r) (in_fam.mpr ⟨r,hr,rfl⟩)
      rw [←eq]
      have sub := congrArg edge (eq_of_beq yes)
      rw [and_edge] at sub
      exact inter_eq_left.mp sub
    · rw [←eq]
      exact present_ok _ _ use

def correct (ps : List Palette) := ps.all verifyPalette

def accepts (ps : List Palette) (rows : List ℕ) (c : ℕ) : Bool :=
  if joinMasks rows % 8192 == 2047 then
    match ps[c]? with
    | none => false
    | some p => covers p rows
  else true

def checkLevel (ps : List Palette) (L : Deck) (z : ℕ) : Bool :=
  (List.range L.count).all fun i => accepts ps (rows L i) ((z >>> (6*i)) % 64)

def Colored (L : Deck) : Prop :=
  ∀ i < L.count, (fam (rows L i)).biUnion id = I11 → Paintable (fam (rows L i))

theorem checkLevel_ok (ps : List Palette) (L : Deck) (z : ℕ) (hc : correct ps = true)
    (h : checkLevel ps L z = true) : Colored L := by
  intro i hi hI
  have t := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have eq := eq_low _ 2047 (((joinMasks_ok _).trans hI).trans iCode.symm)
  have eq' : joinMasks (rows L i) % 8192 = 2047 := eq
  unfold accepts at t
  rw [if_pos (beq_iff_eq.mpr eq')] at t
  split at t
  · contradiction
  · rename_i p hp
    exact covers_ok _ _ (List.all_eq_true.mp hc p (List.mem_of_getElem? hp)) t

def Finished (m q : ℕ) : Prop :=
  ∀ R : Family, R.card = m → n4 R = q → Lin R → R.biUnion id = I11 →
    (∀ a ∈ R, a.card = 3 ∨ a.card = 4) → ∀ z : Edge, O1 ⊆ z →
    Lin (insert z R) → Good (insert z R)

theorem finishLevel {m q : ℕ} {L : Deck} (keep : Cert m q L) (color : Colored L) :
    Finished m q := by
  intro R nm nq hlin supp sizes z oz lin
  have sub (a : Edge) (ha : a ∈ R) : a ⊆ I11 := by
    intro v hv
    rw [←supp]
    exact mem_biUnion.mpr ⟨a,ha,hv⟩
  obtain ⟨e,hI,hO,i,hi,eq⟩ := keep R nm nq hlin (fun a ha => ⟨sub a ha, sizes a ha⟩)
  have cover : Paintable (relabel e R) := by
    rw [eq]
    apply color i hi
    rw [←eq,support_map,supp,hI]
  apply recover e
  have line := lin_map e _ lin
  have compare : relabel e (insert z R) = insert (z.map e.toEmbedding) (relabel e R) := by
    rw [relabel,relabel,image_insert]
  rw [compare] at line ⊢
  apply paint _ _ _ line cover
  rw [←hO]
  exact map_subset_map.mpr oz

end Eleven20

namespace Eleven20
open Finset

-- Keep each kernel computation local to a short interval of source rows.
def Prefix (K L : Deck) (S : List ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ a ∈ S, (∀ b ∈ fam (rows K i), (b ∩ edge a).card ≤ 1) →
    Preferred (insert (edge a) (fam (rows K i))) (edge a) →
    (insert (edge a) (fam (rows K i))).card = (rows K i).length + 1 →
    Moves (insert (edge a) (fam (rows K i))) L

def batch (K L : Deck) (S : List ℕ) (s n : ℕ) (w : List ℕ) : Bool :=
  (List.range (n - s)).all fun j => replay (rows K (s+j)) L S ((w[j]?).getD 0)

theorem beforeZero (K L : Deck) (S : List ℕ) : Prefix K L S 0 := by
  intro i hi
  omega

theorem pushBatch {K L : Deck} {S : List ℕ} {s n : ℕ} (w : List ℕ)
    (old : Prefix K L S s) (ok : batch K L S s n w = true) : Prefix K L S n := by
  intro i hi
  by_cases small : i < s
  · exact old i small
  · have lt : i - s < n - s := by omega
    have h := List.all_eq_true.mp ok (i-s) (List.mem_range.mpr lt)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt small)] at h
    exact replay_ok _ _ _ _ h

end Eleven20

namespace Eleven20
open Finset

-- In an inclusion-minimal cover each edge has a private point. After
-- choosing one per edge, the other two points give distinct pairs on
-- the remaining vertices. Eight edges would leave at most three vertices.
theorem sevenBase (F : Family) (many : 7 ≤ F.card) (lin : Lin F)
    (supp : F.biUnion id = I11) (triples : ∀ a ∈ F, a.card = 3) :
    ∃ S ⊆ F, S.card = 7 ∧ S.biUnion id = I11 := by
  classical
  let C := F.powerset.filter fun T => T.biUnion id = I11
  have self : F ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), supp⟩
  obtain ⟨B, hb, least⟩ := exists_min_image C (fun T : Family => T.card) ⟨F, self⟩
  obtain ⟨bp, cover⟩ := mem_filter.mp hb
  have sub : B ⊆ F := mem_powerset.mp bp
  have priv (a : Edge) (ha : a ∈ B) :
      ∃ v ∈ a, ∀ b ∈ B, v ∈ b → b = a := by
    have strict : ((B.erase a).biUnion id).card < (B.biUnion id).card := by
      apply lt_of_not_ge
      intro h
      have eq : (B.erase a).biUnion id = B.biUnion id :=
        eq_of_subset_of_card_le (biUnion_subset_biUnion_of_subset_left id (erase_subset _ _)) h
      have mem : B.erase a ∈ C := mem_filter.mpr
        ⟨mem_powerset.mpr (fun _ ht => sub (mem_of_mem_erase ht)), eq.trans cover⟩
      have le : B.card ≤ (B.erase a).card := least _ mem
      have sz := card_erase_add_one ha
      omega
    obtain ⟨v, hv, absent⟩ := exists_mem_notMem_of_card_lt_card strict
    have only (b : Edge) (h : b ∈ B) (vb : v ∈ b) : b = a := by
      by_contra ne
      exact absent (mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨ne, h⟩, vb⟩)
    obtain ⟨b, h, vb⟩ := mem_biUnion.mp hv
    refine ⟨v, ?_, only⟩
    rw [← only b h vb]
    exact vb
  let p (a : Edge) : Fin 13 := if ha : a ∈ B then Classical.choose (priv a ha) else 0
  have mark (a : Edge) (ha : a ∈ B) :
      p a ∈ a ∧ ∀ b ∈ B, p a ∈ b → b = a := by
    dsimp only [p]
    rw [dif_pos ha]
    exact Classical.choose_spec (priv a ha)
  have marked : (B.image p).card = B.card := by
    apply card_image_iff.mpr
    intro a ha b hb eq
    apply (mark b hb).2 a ha
    rw [← eq]
    exact (mark a ha).1
  have inside : B.image p ⊆ I11 := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    rw [← cover]
    exact mem_biUnion.mpr ⟨a, ha, (mark a ha).1⟩
  let D := I11 \ B.image p
  let pair (a : Edge) := a.erase (p a)
  have size (a : Edge) (ha : a ∈ B) : (pair a).card = 2 := by
    unfold pair
    rw [card_erase_of_mem (mark a ha).1, triples a (sub ha)]
  have distinct : (B.image pair).card = B.card := by
    apply card_image_iff.mpr
    intro a ha b hb eq
    by_contra ne
    have common : pair a ⊆ a ∩ b := by
      intro v hv
      have vb : v ∈ pair b := by rw [← eq]; exact hv
      exact mem_inter.mpr ⟨mem_of_mem_erase hv, mem_of_mem_erase vb⟩
    have h := (card_le_card common).trans (lin a (sub ha) b (sub hb) ne)
    rw [size a ha] at h
    omega
  have pairs : B.image pair ⊆ D.powersetCard 2 := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    refine mem_powersetCard.mpr ⟨?_, size a ha⟩
    intro v hv
    obtain ⟨ne, va⟩ := mem_erase.mp hv
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [← cover]
      exact mem_biUnion.mpr ⟨a, ha, va⟩
    · intro used
      obtain ⟨b, hb, eq⟩ := mem_image.mp used
      have same := (mark b hb).2 a ha (eq.symm ▸ va)
      exact ne (eq.symm.trans (congrArg p same.symm))
  have small : B.card ≤ 7 := by
    by_contra large
    have few : D.card ≤ 3 := by
      unfold D
      rw [card_sdiff_of_subset inside, marked, show I11.card = 11 by decide]
      omega
    have count := card_le_card pairs
    rw [distinct, card_powersetCard] at count
    have h := count.trans (Nat.choose_le_choose 2 few)
    rw [show Nat.choose 3 2 = 3 by decide] at h
    omega
  obtain ⟨S, bs, sf, sz⟩ := exists_subsuperset_card_eq sub small many
  refine ⟨S, sf, sz, Subset.antisymm ?_ ?_⟩
  · rw [← supp]
    exact biUnion_subset_biUnion_of_subset_left id sf
  · rw [← cover]
    exact biUnion_subset_biUnion_of_subset_left id bs

-- Choose the earliest attainable full-support base over all permutations.
-- A forbidden extra row would give an earlier base by composition.
theorem universal (K : Deck) (cert : Cert 7 0 K)
    (okSize : ∀ i < K.count, (fam (rows K i)).card = 7)
    (stop : ∀ i < K.count, ∀ F : Family, Lin F → F.biUnion id = I11 →
      (∀ a ∈ F, a.card = 3) → fam (rows K i) ⊆ F →
      (fam (rows K i)).biUnion id = I11 →
      (1 ≤ (F \ fam (rows K i)).card ∧ (F \ fam (rows K i)).card ≤ 3) →
      (∀ j < i, ∀ e : Fin 13 ≃ Fin 13, I11.map e.toEmbedding = I11 →
        O1.map e.toEmbedding = O1 →
        ¬ (fam (rows K j) ⊆ relabel e F ∧ (fam (rows K j)).biUnion id = I11)) →
      Paintable F) :
    ∀ m : ℕ, 8 ≤ m → m ≤ 10 → Finished m 0 := by
  classical
  intro m lo hi R num four line supp shape z oz lin
  have triples (a : Edge) (ha : a ∈ R) : a.card = 3 := by
    refine (shape a ha).resolve_right ?_
    intro eq
    have pos : 0 < n4 R := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, eq⟩⟩
    omega
  let Attains (i : ℕ) := ∃ e : Fin 13 ≃ Fin 13,
    I11.map e.toEmbedding = I11 ∧ O1.map e.toEmbedding = O1 ∧
    fam (rows K i) ⊆ relabel e R ∧ (fam (rows K i)).biUnion id = I11
  let choices := (range K.count).filter Attains
  have existsBase : choices.Nonempty := by
    obtain ⟨S, sr, sz, full⟩ := sevenBase R (by omega) line supp triples
    have zero : n4 S = 0 := by
      unfold n4
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hs, eq⟩ := mem_filter.mp ha
      have tr := triples a (sr hs)
      omega
    have fit (a : Edge) (ha : a ∈ S) : a ⊆ I11 ∧ (a.card = 3 ∨ a.card = 4) := by
      refine ⟨?_, Or.inl (triples a (sr ha))⟩
      rw [← full]
      exact fun v hv => mem_biUnion.mpr ⟨a, ha, hv⟩
    obtain ⟨e, hI, hO, i, ilt, eq⟩ :=
      cert S sz zero (fun a ha b hb => line a (sr ha) b (sr hb)) fit
    refine ⟨i, mem_filter.mpr ⟨mem_range.mpr ilt, e, hI, hO, ?_, ?_⟩⟩
    · rw [← eq]
      exact image_subset_image sr
    · rw [← eq, support_map, full, hI]
  obtain ⟨i, choice, minimal⟩ := exists_min_image choices id existsBase
  obtain ⟨ir, f, fI, fO, located, full⟩ := mem_filter.mp choice
  have bound := mem_range.mp ir
  have solved : Paintable (relabel f R) := by
    refine stop i bound _ (lin_map f R line) ?_ ?_ located full ?_ ?_
    · rw [support_map, supp, fI]
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      rw [card_map]
      exact triples b hb
    · have size : (relabel f R).card = m :=
        (card_image_of_injective _ (map_injective f.toEmbedding)).trans num
      rw [card_sdiff_of_subset located, size, okSize i bound]
      omega
    · intro j ji e eI eO earlier
      apply (not_le_of_gt ji)
      apply minimal j
      refine mem_filter.mpr ⟨mem_range.mpr (ji.trans bound), f.trans e, ?_, ?_, ?_, earlier.2⟩
      · change I11.map (f.toEmbedding.trans e.toEmbedding) = I11
        rw [← map_map, fI, eI]
      · change O1.map (f.toEmbedding.trans e.toEmbedding) = O1
        rw [← map_map, fO, eO]
      · rw [relay]
        exact earlier.1
  apply recover f
  have mapped := lin_map f _ lin
  have ins : relabel f (insert z R) = insert (z.map f.toEmbedding) (relabel f R) := by
    rw [relabel, relabel, image_insert]
  rw [ins] at mapped ⊢
  apply paint _ _ _ mapped solved
  rw [← fO]
  exact map_subset_map.mpr oz

end Eleven20

namespace Eleven20
open Finset

-- A packet colors a superset of some of the admitted triples.
structure Extra where
  useRows : List ℕ
  colors : Palette

def Extra.ok (b : List ℕ) (t : Extra) : Bool :=
  verifyPalette t.colors && covers t.colors b && t.useRows.all (present t.colors)

def coversThree (a : List ℕ) (ps : List Extra) : Bool :=
  (ps.any fun t => a.all t.useRows.contains) ||
  (a.all fun x => a.all fun y => a.all fun z =>
    ps.any fun t => t.useRows.contains x && t.useRows.contains y && t.useRows.contains z)

theorem coversThree_ok {a : List ℕ} {ps : List Extra} (h : coversThree a ps = true)
    {x y z : ℕ} (hx : x ∈ a) (hy : y ∈ a) (hz : z ∈ a) :
    ∃ t ∈ ps, x ∈ t.useRows ∧ y ∈ t.useRows ∧ z ∈ t.useRows := by
  unfold coversThree at h
  rcases (Bool.or_eq_true _ _).mp h with all | three
  · obtain ⟨t,ht,all⟩ := List.any_eq_true.mp all
    have u (j : ℕ) (hj : j ∈ a) := List.contains_iff_mem.mp (List.all_eq_true.mp all j hj)
    exact ⟨t,ht,u x hx,u y hy,u z hz⟩
  · have p := List.all_eq_true.mp three x hx
    have q := List.all_eq_true.mp p y hy
    obtain ⟨t,ht,r⟩ := List.any_eq_true.mp (List.all_eq_true.mp q z hz)
    simp only [Bool.and_eq_true,List.contains_iff_mem] at r
    exact ⟨t,ht,r.1.1,r.1.2,r.2⟩

theorem Extra.paint {b : List ℕ} {t : Extra} (h : t.ok b = true)
    {x y z : ℕ} (hx : x ∈ t.useRows) (hy : y ∈ t.useRows) (hz : z ∈ t.useRows) :
    Paintable (fam (x::y::z::b)) := by
  unfold Extra.ok covers at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨valid,all,sub⟩,extra⟩ := h
  apply covers_ok _ _ valid
  unfold covers
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · have a := List.all_eq_true.mp extra _ hx
    have b' := List.all_eq_true.mp extra _ hy
    have c := List.all_eq_true.mp extra _ hz
    simp only [List.all_cons,a,b',c,all,Bool.and_self]
  · apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨u,hu,inc⟩ := List.any_eq_true.mp (List.all_eq_true.mp sub _ hv)
    exact List.any_eq_true.mpr ⟨u,by simp [hu],inc⟩

private theorem upToThree (G : Family) (n : 1 ≤ G.card ∧ G.card ≤ 3) :
    ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, G = {x,y,z} := by
  have h : G.card = 1 ∨ G.card = 2 ∨ G.card = 3 := by omega
  rcases h with h|h|h
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    exact ⟨x,by simp,x,by simp,x,by simp,by simp⟩
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
    exact ⟨x,by simp,y,by simp,y,by simp,by simp⟩
  · obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp h
    exact ⟨x,by simp,y,by simp,z,by simp,rfl⟩

theorem useExtras {F : Family} {b a : List ℕ} {ps : List Extra}
    (sub : fam b ⊆ F) (few : 1 ≤ (F \ fam b).card ∧ (F \ fam b).card ≤ 3)
    (eligible : ∀ v ∈ F \ fam b, ∃ x ∈ a, edge x = v)
    (ok : ps.all (Extra.ok b) = true) (hit : coversThree a ps = true) : Paintable F := by
  obtain ⟨x,hx,y,hy,z,hz,eq⟩ := upToThree _ few
  obtain ⟨u,hu,eu⟩ := eligible x hx
  obtain ⟨v,hv,ev⟩ := eligible y hy
  obtain ⟨w,hw,ew⟩ := eligible z hz
  obtain ⟨t,ht,m1,m2,m3⟩ := coversThree_ok hit hu hv hw
  have e : F = fam (u::v::w::b) := by
    calc
      F = F \ fam b ∪ fam b := (sdiff_union_of_subset sub).symm
      _ = _ := by rw [eq]; simp [fam,eu,ev,ew]
  rw [e]
  exact Extra.paint (List.all_eq_true.mp ok _ ht) m1 m2 m3

def coveredBy (b : List ℕ) (v : ℕ) : Bool :=
  b.any fun e => (v &&& e) == v

-- Decode an ordered color list. Its low 27 bits mark the optional rows.
-- The checker validates the colors themselves, including all needed pairs.
def unpack (b a : List ℕ) (code : ℕ) : Extra :=
  let more := (a.zipIdx.filter fun p => code.testBit p.2).map Prod.fst
  let free := pairCodes.filter fun x => !(coveredBy b x)
  let rows := b ++ more ++ free
  let bags := (List.range 12).map fun j =>
    (rows.zipIdx.filter fun p => (code >>> (27 + 4*p.2)) % 16 == j).map Prod.fst
  ⟨more,⟨bags,pairCodes.filter (coveredBy b)⟩⟩

end Eleven20

namespace Eleven20
open Finset

-- The bit stream indexes compatible rows only. Both the selected rows and
-- the complement retain the order in the original list of triples.
private def selectRows : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: tail, bits =>
    if bits.testBit 0 then a :: selectRows tail (bits >>> 1)
    else selectRows tail (bits >>> 1)

def admitted (xs : List ℕ) (ts : List ℕ) (mask : ℕ) : List ℕ :=
  selectRows (ts.filter (compatible xs)) mask

-- A ranked permutation emits the digits of the same base-11 code used
-- by applyMask. The decoder never supplies a proof of bijectivity.
-- Both formats must pass validation before a permutation can be used.
private def unrankDigits : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, free, code =>
    let j := code % (k+1)
    (free[j]?).getD 0 + 11 * unrankDigits k (free.eraseIdx j) (code / (k+1))

private def swapCode (ranked : Bool) (ws : ℕ) : ℕ :=
  if ranked then unrankDigits 11 (List.range 11) ((ws >>> 9) % 67108864)
  else (ws >>> 9) % 549755813888

private def earlierRow (K : Deck) (i a j n : ℕ) : Bool :=
  let dst := rows K j
  let src := (a :: rows K i).map (applyMask n)
  decide (j < i) && validation n && (joinMasks dst == 2047) && dst.all src.contains

private theorem earlierRow_false (K : Deck) (i a j n : ℕ)
    (F : Family) (sub : fam (rows K i) ⊆ F) (ha : edge a ∈ F)
    (small : ∀ j < i, ∀ e : Fin 13 ≃ Fin 13, I11.map e.toEmbedding = I11 →
      O1.map e.toEmbedding = O1 →
      ¬ (fam (rows K j) ⊆ relabel e F ∧ (fam (rows K j)).biUnion id = I11))
    (h : earlierRow K i a j n = true) : False := by
  simp only [earlierRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨lt, valid⟩, full⟩, inside⟩ := h
  obtain ⟨e, he, hI, hO⟩ := permutation n valid
  apply small j lt e hI hO
  refine ⟨?_, ?_⟩
  · have inc : fam (rows K j) ⊆ fam ((a :: rows K i).map (applyMask n)) :=
      fam_subset inside
    intro b hb
    obtain ⟨u, hu, rfl⟩ := in_fam.mp (inc hb)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    have old : edge t ∈ F := by
      rcases List.mem_cons.mp ht with eq | mem
      · rw [eq]
        exact ha
      · exact sub (in_fam.mpr ⟨t, mem, rfl⟩)
    refine mem_image.mpr ⟨edge t, old, ?_⟩
    rw [map_eq_image, applyMask_ok]
    change (edge t).image e.toFun = _
    rw [he]
  · rw [← joinMasks_ok, full, iCode]

-- Each zero bit consumes one proof entry, with a nine-bit earlier index
-- followed by a 26-bit rank or a 39-bit base-11 permutation.
private def scanSwaps (ranked : Bool) (K : Deck) (i : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | a :: tail, mask, ws =>
    if mask.testBit 0 then scanSwaps ranked K i tail (mask >>> 1) ws
    else earlierRow K i a (ws % 512) (swapCode ranked ws) &&
      scanSwaps ranked K i tail (mask >>> 1) (ws >>> (if ranked then 35 else 48))

private theorem scanSwaps_ok (ranked : Bool) (K : Deck) (i : ℕ)
    (ts : List ℕ) (mask ws : ℕ) (F : Family) (sub : fam (rows K i) ⊆ F)
    (small : ∀ j < i, ∀ e : Fin 13 ≃ Fin 13, I11.map e.toEmbedding = I11 →
      O1.map e.toEmbedding = O1 →
      ¬ (fam (rows K j) ⊆ relabel e F ∧ (fam (rows K j)).biUnion id = I11))
    (ok : scanSwaps ranked K i ts mask ws = true) :
    ∀ a ∈ ts, edge a ∈ F → a ∈ selectRows ts mask := by
  induction ts generalizing mask ws with
  | nil => simp
  | cons b tail ih =>
    intro a ha mem
    rw [scanSwaps] at ok
    rw [selectRows]
    by_cases bit : mask.testBit 0 = true
    · rw [if_pos bit] at ok ⊢
      rcases List.mem_cons.mp ha with eq | ht
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ ok a ht mem))
    · rw [if_neg bit, Bool.and_eq_true] at ok
      rw [if_neg bit]
      rcases List.mem_cons.mp ha with eq | ht
      · subst a
        exact (earlierRow_false K i b _ _ F sub mem small ok.1).elim
      · exact ih _ _ ok.2 a ht mem

def noSwapWith (ranked : Bool) (K : Deck) (i : ℕ) (ts : List ℕ) (mask ws : ℕ) : Bool :=
  scanSwaps ranked K i (ts.filter (compatible (rows K i))) mask ws

theorem noSwapWith_ok (ranked : Bool) (K : Deck) (i : ℕ) (ts : List ℕ) (mask ws : ℕ)
    (F : Family) (sub : fam (rows K i) ⊆ F) (lin : Lin F)
    (small : ∀ j < i, ∀ e : Fin 13 ≃ Fin 13, I11.map e.toEmbedding = I11 →
      O1.map e.toEmbedding = O1 →
      ¬ (fam (rows K j) ⊆ relabel e F ∧ (fam (rows K j)).biUnion id = I11))
    (ok : noSwapWith ranked K i ts mask ws = true) :
    ∀ a ∈ ts, edge a ∈ F \ fam (rows K i) → a ∈ admitted (rows K i) ts mask := by
  intro a ha new
  obtain ⟨mem, outside⟩ := mem_sdiff.mp new
  have good : compatible (rows K i) a = true := by
    apply compatible_ok
    intro b hb
    exact lin b (sub hb) (edge a) mem (fun eq => outside (eq ▸ hb))
  exact scanSwaps_ok ranked K i (ts.filter (compatible (rows K i))) mask ws F sub small
    ok a (List.mem_filter.mpr ⟨ha, good⟩) mem

def noSwap (K : Deck) (i : ℕ) (ts : List ℕ) (mask ws : ℕ) : Bool :=
  noSwapWith false K i ts mask ws

theorem noSwap_ok (K : Deck) (i : ℕ) (ts : List ℕ) (mask ws : ℕ)
    (F : Family) (sub : fam (rows K i) ⊆ F) (lin : Lin F)
    (small : ∀ j < i, ∀ e : Fin 13 ≃ Fin 13, I11.map e.toEmbedding = I11 →
      O1.map e.toEmbedding = O1 →
      ¬ (fam (rows K j) ⊆ relabel e F ∧ (fam (rows K j)).biUnion id = I11))
    (ok : noSwap K i ts mask ws = true) :
    ∀ a ∈ ts, edge a ∈ F \ fam (rows K i) → a ∈ admitted (rows K i) ts mask :=
  noSwapWith_ok false K i ts mask ws F sub lin small ok

def noSwapRanked (K : Deck) (i : ℕ) (ts : List ℕ) (mask ws : ℕ) : Bool :=
  noSwapWith true K i ts mask ws

theorem noSwapRanked_ok (K : Deck) (i : ℕ) (ts : List ℕ) (mask ws : ℕ)
    (F : Family) (sub : fam (rows K i) ⊆ F) (lin : Lin F)
    (small : ∀ j < i, ∀ e : Fin 13 ≃ Fin 13, I11.map e.toEmbedding = I11 →
      O1.map e.toEmbedding = O1 →
      ¬ (fam (rows K j) ⊆ relabel e F ∧ (fam (rows K j)).biUnion id = I11))
    (ok : noSwapRanked K i ts mask ws = true) :
    ∀ a ∈ ts, edge a ∈ F \ fam (rows K i) → a ∈ admitted (rows K i) ts mask :=
  noSwapWith_ok true K i ts mask ws F sub lin small ok

end Eleven20

namespace Eleven20
open Finset

structure Guide where
  useMask : ℕ
  remap : ℕ
  colors : List ℕ

def emptyGuide : Guide := ⟨0,0,[]⟩

def okGuide (ranked : Bool) (K : Deck) (ts : List ℕ) (i : ℕ) (d : Guide) : Bool :=
  let b := rows K i
  if joinMasks b % 8192 == 2047 then
    let a := admitted b ts d.useMask
    let ps := d.colors.map (unpack b a)
    noSwapWith ranked K i ts d.useMask d.remap &&
      ps.all (Extra.ok b) && coversThree a ps
  else true

def GuidesThrough (ranked : Bool) (K : Deck) (ts : List ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∃ d, okGuide ranked K ts i d = true

def guideBlock (ranked : Bool) (K : Deck) (ts : List ℕ) (s n : ℕ)
    (ds : List Guide) : Bool :=
  (List.range (n-s)).all fun j => okGuide ranked K ts (s+j) ((ds[j]?).getD emptyGuide)

theorem emptyGuides (ranked : Bool) (K : Deck) (ts : List ℕ) :
    GuidesThrough ranked K ts 0 := by intro i hi; omega

theorem nextGuides {ranked : Bool} {K : Deck} {ts : List ℕ} {s n : ℕ}
    (ds : List Guide) (prev : GuidesThrough ranked K ts s)
    (ok : guideBlock ranked K ts s n ds = true) : GuidesThrough ranked K ts n := by
  intro i hi
  by_cases h : i < s
  · exact prev i h
  · have lt : i-s < n-s := by omega
    have q := List.all_eq_true.mp ok (i-s) (List.mem_range.mpr lt)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at q
    exact ⟨_,q⟩

def checkSeven (K : Deck) : Bool :=
  (List.range K.count).all fun i =>
    let xs := rows K i
    xs.length == 7 && decide (xs.map (fun a => a % 8192)).Nodup

theorem checkSeven_ok {K : Deck} (h : checkSeven K = true) :
    ∀ i < K.count, (fam (rows K i)).card = 7 := by
  intro i hi
  let xs := rows K i
  have q := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have pair : xs.length = 7 ∧ (xs.map (fun a => a % 8192)).Nodup := by
    simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using q
  have no (ys : List ℕ) (nd : (ys.map (fun a => a % 8192)).Nodup) :
      (ys.map edge).Nodup := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      rw [List.map_cons, List.nodup_cons] at nd ⊢
      refine ⟨?_,ih nd.2⟩
      intro he
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp he
      exact nd.1 (List.mem_map.mpr ⟨b,hb,eq_low b a eq⟩)
  change (xs.map edge).toFinset.card = 7
  rw [List.toFinset_card_of_nodup (no xs pair.2), List.length_map, pair.1]

theorem manyTriples {K : Deck} {ts : List ℕ} {ranked : Bool}
    (cert : Cert 7 0 K) (sz : checkSeven K = true) (all : Complete 3 ts)
    (checks : GuidesThrough ranked K ts K.count) :
    ∀ m : ℕ, 8 ≤ m → m ≤ 10 → Finished m 0 := by
  apply universal K cert (checkSeven_ok sz)
  intro i hi F lin supp sizes sub full few small
  obtain ⟨d,ok⟩ := checks i hi
  have h : joinMasks (rows K i) % 8192 = 2047 :=
    eq_low _ 2047 (((joinMasks_ok _).trans full).trans iCode.symm)
  unfold okGuide at ok
  simp only [h, beq_self_eq_true, if_true, Bool.and_eq_true] at ok
  refine useExtras sub few ?_ ok.1.2 ok.2
  intro a ha
  have mem := (mem_sdiff.mp ha).1
  have cont : a ⊆ I11 := by
    intro v hv
    rw [←supp]
    exact mem_biUnion.mpr ⟨a,mem,hv⟩
  obtain ⟨x,hx,rfl⟩ := all _ cont (sizes a mem)
  exact ⟨x,noSwapWith_ok ranked K i ts d.useMask d.remap F sub lin small ok.1.1 x hx ha,rfl⟩

end Eleven20

namespace Eleven20
open Finset

def ar3 : List ℕ := [7,11,19,35,67,131,259,515,1027,13,21,37,69,133,261,517,1029,25,41,73,137,265,521,1033,49,81,145,273,529,1041,97,161,289,545,1057,193,321,577,1089,385,641,1153,769,1281,1537,14,22,38,70,134,262,518,1030,26,42,74,138,266,522,1034,50,82,146,274,530,1042,98,162,290,546,1058,194,322,578,1090,386,642,1154,770,1282,1538,28,44,76,140,268,524,1036,52,84,148,276,532,1044,100,164,292,548,1060,196,324,580,1092,388,644,1156,772,1284,1540,56,88,152,280,536,1048,104,168,296,552,1064,200,328,584,1096,392,648,1160,776,1288,1544,112,176,304,560,1072,208,336,592,1104,400,656,1168,784,1296,1552,224,352,608,1120,416,672,1184,800,1312,1568,448,704,1216,832,1344,1600,896,1408,1664,1792]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete3 : Complete 3 ar3 := buildAll_ok _ _ (by decide +kernel)
def ar4 : List ℕ := [15,23,39,71,135,263,519,1031,27,43,75,139,267,523,1035,51,83,147,275,531,1043,99,163,291,547,1059,195,323,579,1091,387,643,1155,771,1283,1539,29,45,77,141,269,525,1037,53,85,149,277,533,1045,101,165,293,549,1061,197,325,581,1093,389,645,1157,773,1285,1541,57,89,153,281,537,1049,105,169,297,553,1065,201,329,585,1097,393,649,1161,777,1289,1545,113,177,305,561,1073,209,337,593,1105,401,657,1169,785,1297,1553,225,353,609,1121,417,673,1185,801,1313,1569,449,705,1217,833,1345,1601,897,1409,1665,1793,30,46,78,142,270,526,1038,54,86,150,278,534,1046,102,166,294,550,1062,198,326,582,1094,390,646,1158,774,1286,1542,58,90,154,282,538,1050,106,170,298,554,1066,202,330,586,1098,394,650,1162,778,1290,1546,114,178,306,562,1074,210,338,594,1106,402,658,1170,786,1298,1554,226,354,610,1122,418,674,1186,802,1314,1570,450,706,1218,834,1346,1602,898,1410,1666,1794,60,92,156,284,540,1052,108,172,300,556,1068,204,332,588,1100,396,652,1164,780,1292,1548,116,180,308,564,1076,212,340,596,1108,404,660,1172,788,1300,1556,228,356,612,1124,420,676,1188,804,1316,1572,452,708,1220,836,1348,1604,900,1412,1668,1796,120,184,312,568,1080,216,344,600,1112,408,664,1176,792,1304,1560,232,360,616,1128,424,680,1192,808,1320,1576,456,712,1224,840,1352,1608,904,1416,1672,1800,240,368,624,1136,432,688,1200,816,1328,1584,464,720,1232,848,1360,1616,912,1424,1680,1808,480,736,1248,864,1376,1632,928,1440,1696,1824,960,1472,1728,1856,1920]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete4 : Complete 4 ar4 := buildAll_ok _ _ (by decide +kernel)
def d0q0 : Deck := ⟨0,1,0x0⟩
def d1q0 : Deck := ⟨1,1,0x7⟩
def d1q1 : Deck := ⟨1,1,0xf⟩
def d2q0 : Deck := ⟨2,2,0x7001c0c807⟩
def d2q1 : Deck := ⟨2,2,0xe003c1880f⟩
def d3q0 : Deck := ⟨3,5,0x7001c0071c00640386203201c3081900e0a80c807⟩
def d3q1 : Deck := ⟨3,7,0x3800e003cc807001e7001880f1a00c4078c206203c6083101e1481880f⟩
def d4q0 : Deck := ⟨4,15,0xe003800c8076403800c8077001880c8073101880c8073081880c8071501880c8077001840c8073041840c8073021840c8071141840c8073800a80c8071880a80c8070c20a80c8070a80a80c8070680a80c807⟩
def d4q1 : Deck := ⟨4,28,0xc406403800fc206403800f5406403800fc807001880fe003401880f6803401880f6403401880f6203401880f2c03401880fe003081880f6203081880f6083081880f2a03081880fe003041880f6203041880f6043041880f6023041880f2a03041880f2243041880f7001481880f3401481880f3201481880f3081481880f1c01481880f1821481880f1481481880f1281481880f0c81481880f⟩
def d5q0 : Deck := ⟨5,44,0xc405087001900ea80c406203201f021880c406403a283081880c807860e003101900e6105406203201f00d801c006403e013101880c807c046103101900f808c106103201d441820c206403a843041840c807c026083081900f2058086103201d051810c206403e023800a80c8077002283081900ec804506103201d8208a0c206403b021141840c8073402283081900e6104506103201c9208a0c2064039221141840c8072282283081900e2904506103201c4a08a0c206403e403800a80c807a10c407001900ed006202a03201d880c4054064039501880a80c8077001841501900e6103082a03201cc1061054064039810c20a80c8071281841501900e2483082a03201dc0054054064039a00a80a80c8071c01501501900e1842a02a03201c30852054064039c00680a80c807⟩
def d5q1 : Deck := ⟨5,112,0xc20d00c807001fc01501900e003da02a03201c007e806803401880fc40d006803101f301221900e003f801902421c007f101880a80c807c20910c807001ee00b00d006203d881601a00c407d086803401880fcc07001501900f421410d006203e10a443201c007f043101880c807890d006803101ec80a80c206203d821501840c407aa02a03081880f5205406103101e680a80c206203f840a80c406403f201c00b00c807e046203101900f4090a0c206203f409c005406403c416023401880fc024486083101fc206202a03201f103011a00c407c416803401880f6405406083101ec08a80c106203d809501820c407aa02a03041880f5205406083101e680a80c106203f091880c406403e213101880c807c026802903101f828c106103201f025021840c407e0a3101880c8076804486083101ec80890c106203d821121820c407a602243041880f4a04486083101e910890c106203d211121820c407a242243041880f4284486083101e580890c106203ca21121820c4079242243041880fc486203101900fc22480e003201f101a00a40c407ac03401481880f824d006803101f880890d006203f841810c206403aa03201481880f4c06402903101f84ac00e003201f021a00a40c407e016883800c807c08c206103101ea80c205206203d481840a40c407a883081481880f4c06102903101f8c0e002a03201dc00e00a40c407b201c01481880f3203802903101e6107005206203f061c005406403b201821481880f6203042903101ec106085206203d810c10a40c407b011821481880f3403042903101e6406085206203c920c10a40c4079221821481880f2283042903101f84a840e003201da00a40a40c407b101481481880f6102902903101e7005205206203cc80a40a40c4079481481481880f1902902903101e3045205206203c608a20a40c407e01a243800c8076402502903101ec404a05206203d840940a40c4079601281481880f2502502903101e4604a05206203c700940a40c4078c11281481880f1281a02903101ee003205206203cc80640a40c4079880c81481880f⟩
def d6q0 : Deck := ⟨6,157,0x3024c03101880c807910c80c206203201f024303101880c8074a06105406203201cc21501501880c807920e006202a03201f082823101880c807c41440c106103201e812483101880c807640a20c106103201f011882281880c807c41210c106103201d842843041840c807904848c406203201e423013041840c807890a04c106103201f009882421880c807814c08c406203201f011842141880c807c04a04c106103201d5020a3021840c807448828c086103201d0a20a3021840c807a80c206202a03201e822443800a80c807920c206202a03201e80b801880a80c807c08a08c406203201f00c503101880c807842c08c406203201f00c823101880c807c026208906203201e482813800a80c807908850c106103201f011241880a80c807c05240e002a03201e482882823800c807860904c406203201e242443800a80c8076806804506103201d821a01141840c8075806804506103201f101812843800c807c03601440e003201ea02141880a80c807c044c06202a03201f012143041840c8076406104506103201d881841141840c8075406104506103201d811301141840c807c04980e002a03201e242143041840c8077004904506103201d881241141840c8076044904506103201d481241141840c8074a04904506103201cc81241141840c807842848c406203201e242882823800c807c054046202a03201d881221141840c8075204884506103201d281221141840c8074904884506103201d141221141840c8074284884506103201ca41221141840c807c206208a06203201e242303800a80c8077004504506103201d811141141840c8075404504506103201cd01141141840c8072444504506103201c910d01141840c8076042c04506103201f012303800a80c8077002904506103201d880a41141840c8073202904506103201ca80a41141840c8071a02904506103201f011c00680a80c8077002504506103201d900941141840c8076042504506103201cd00941141840c8072442504506103201ea03801880a80c807920980e002a03201f081882481880c807c20c806202a03201dc01501880a80c8075405406202a03201cd01501880a80c807a808846202a03201f00c143101880c807c05210c106103201d481840c20a80c807818e006202a03201f00a123101880c807c03028c406203201f022813081880c8075206083082a03201d441820c20a80c8075086083082a03201d281820c20a80c8074286083082a03201e2420c3800a80c807a028846202a03201e052123101880c807902c043082c03201d421810c20a80c8075046043082a03201d0a1810c20a80c8074246043082a03201cc10d00c20a80c8078188c0e002a03201dc00940c20a80c8076802503082a03201d820940c20a80c8073802503082a03201cc10940c20a80c8073022503082a03201ca20940c20a80c807c04830e002a03201da00920c20a80c8076202483082a03201d840920c20a80c8076082483082a03201ce00920c20a80c8073022483082a03201ca80920c20a80c8072882483082a03201c980920c20a80c8072282483082a03201c860920c20a80c8071882483082a03201e822303800a80c807c41421880e003201d601a00a80a80c8078910c1c006203201dc00e00a80a80c8077001842a02a03201cc10610a80a80c8073021842a02a03201c490610a80a80c8077001842902a03201cc40610a40a80c8073081842902a03201cc08610a40a80c8071901842902a03201c460610a40a80c8070c21482602a03201f201c00680a80c807⟩
def d6q1 : Deck := ⟨6,466,0xe01301501900e003f084c06806403800fd01481a00d006203e0c3405406403800fe01301221900e003f084c03204843800fe01300c80a80e003f084c04886403800fe00a80c81210e003d882a02c03401880f842d01411900e003e843405043401880fe088c0e002a03201e223405403401880fc40d00c20d006203f403403083401880fc20910c80a80e003e643203081880c807890d00c20d006203f804214886403800fa40d00c20d006203d822a02a03081880fd806108506203201e604184886403800fe00a08c81210e003f804183204843800f640a40a80c206203d822902a03081880f520980a80c206203f084214886403800fe204906202a03201f601500c40b00c807b40a406202a03201f411882281880c807908c107005206203e812284283081880f888c05500d006203f409c00680a80c807882c05500d006203e20c247021880c807a04a08d005206203e812821c01481880fc03410890c106203f80c843041840c807e02980e002a03201e40b013401481880f882d01500d006203f103403023401880fd01105a00d006203ec820a0c41500c807c41111808d006203f241882421880c807c906208906203201e422a83041840c807d034802a02a03201e222a03023401880fc41104c08d006203e20aa03023401880fc02a40890c106203f808e01141500c807c41105a00d006203d812a02a03041880f602a80a80c106203e0c3403202a03800fd404283082c03201f804183202a03800fd405203082c03201d902902a03041880f604a40a80c106203d80a902a03041880f520980a80c106203f084284906403800f883091c206203201d811a02a03041880fd026209206203201ea02823401481880fa04a40d005206203e223015043401880fc41408d005206203e483241880a80c807a02a407005206203f814143101880c807c414087005206203f10d403101880c8078a08b0c406203201e10a4c3101880c807c02c20c20c206203f243023101880c807c90848c406203201e823082243041880f888c04d005206203e822902243041880fc05500d005206203f211301880a80c807902c40d005206203e0a3503101880c807c146209206203201f241901501880c807a80c04d005206203f105011c01481880fc40c04d005206203dc02602243041880f608980890c106203f091882421880c807c426208906203201e413403023401880f904920c08d006203f051882421880c807c40c05410d006203e813103401481880fc606209086203201f181882241880c807904a80c08d006203e40a903401481880f700940890c106203d902502243041880f608940890c106203d502502243041880fa80a84c406203201e283213101880c807888920920d006203ea024c3101880c807c114047005206203e423082243041880f828a84c406203201e222902243041880f814a84c406203201d902442243041880f610910890c106203d482442243041880fc02a08d005206203f809882481880c807c04c04d005206203e813013401481880f904a40890c106203e422422243041880f904a84c406203201d482422243041880f910c48c206203201f015141880a80c8078a0930c406203201e283143101880c807c08a48c406203201e40a243401481880f888a20890c106203da02242243041880f610890890c106203d282242243041880f484890890c106203e4a2813800a80c807904a90c406203201f013241880a80c807c03448c406203201e0c3013401481880f830a40890c106203e422882243041880f850890890c106203f00a4c2823800c807680850890c106203d902142243041880f610850890c106203d281a02243041880f488680890c106203d211a02243041880fa80a047005206203e902c80a80a80c807882d00680a406203ea02821c01481880fe086208906203201f40a303800a80c807a02a087005206203dc01602243041880f608580890c106203d501602243041880f4a0580890c106203d0a1602243041880f448520890c106203d0a1482243041880fc04890d005206203f00c443401481880f888890d005206203f024483083081880f640510890c106203d841442243041880f540510890c106203d481442243041880f4a0510890c106203cd01442243041880f4284a0890c106203f011a00d01481880f9208d0e002a03201f009a00c81481880fc09409840c206203f054143101880c807680490890c106203d841242243041880f4a0490890c106203d241242243041880f484490890c106203ca41242243041880fd00d00910d006203f105403401481880fd01049a00d006203ea02903401481880f980a08c80a80e003f802823202a03800fc40a40d005206203ea03103401481880f680a80c805206203f104126803401880fc215007005206203e844445403401880f8a0a90c406203201ea83081880a80c807a11111410d006203f185403101880c807842d40c406203201e413503101880c807680a80c205206203e093403083401880f888a80890d006203e412482283401880fc61208c406203201e543013041840c807814d40c406203201f824213101880c807640a40c205206203f023083401481880fa08c20d005206203e222482243401880fc10c107005206203d882883081481880fc615006202a03201f041901c01481880fc115007005206203d482603081481880f520610b005206203d441842c01481880fd00d006806206203f105401c01481880fe208846202a03201f081902422a03800fa80a407005206203f081901c01481880f6406407005206203f185043800a80c807890d00680a406203e423401c01481880fc206207005206203f425086203800c8076406107005206203d481841c01481880fe10a405406203201ea02413401481880f844c40d005206203f121881421880c807c40604920d006203e413012483401880fe05084c406203201e814484283081880fe108c0e002a03201f041221c01481880fa04904d005206203f811882421880c807888888890c106203f80c908903800c807a049047005206203e0a24c3101880c807830888890c106203e40a413401481880f844a08d005206203f00c842243041880fc02908890c106203f209810a80a80c807a029047005206203f00a242243041880fc146208906203201e0524c3101880c807e104c06202a03201f102413401481880f6206806085206203d821a01821481880f6046806085206203d809a01821481880f828d00680a406203e20c126803401880fc204887005206203f101812243401880fc404887005206203da01901821481880f6406406085206203d821901821481880f6046406085206203d809901821481880f5406406085206203d301901821481880f3205806085206203f014443401481880fc43050c406203201e4a2123101880c807c15210c106103201e80a921880a80c807903091840c206203e50b801880a80c8077004906085206203da01241821481880f6204906085206203d841241821481880f6044906085206203d809241821481880f5404906085206203d481241821481880f5104906085206203d421241821481880f4c04906085206203d141241821481880f3204906085206203cc41241821481880fc04904d005206203e112413401481880fc03088d005206203e292303800a80c8077004886085206203d809221821481880f5404886085206203d481221821481880f5084886085206203d301221821481880f4484886085206203d0a1221821481880f3204886085206203cc21221821481880fc25084c406203201f10a123101880c807c43028c406203201e0c2413401481880f844890d005206203f0130c3800a80c807c15084c406203201dc01141821481880f6804506085206203d901141821481880f6104506085206203d811141821481880f6024506085206203d501141821481880f5204506085206203d441141821481880f5084506085206203d301141821481880f4904506085206203d221141821481880f4504506085206203d0c1141821481880f3404506085206203cc41141821481880f2c04506085206203ca41141821481880f2504506085206203c8a0c11501481880f980c50c406203201ea02243401481880f842c50c406203201e10a823202a03800fe09208c406203201e223083401481880fc02d40c406203201e8a4287001880c807c104907005206203f603203081880c807904c50c406203201d881c01481481880f6107005205206203e093401a02901880f814c50c406203201f084443401481880fc61028c406203201f101241c01481880f6806405205206203d901901481481880f6106405205206203d601901481481880f4c06405205206203cc81601481481880fc15411900e003201f00d806883800c807c026209a06203201dc01481481481880f6405205205206203d481481481481880f4c05205205206203cc81481481481880f8a10b1c006203201d880c81481481880f3203205205206203f062303800a80c8076203045205206203d840c11481481880f6043045205206203d808c11481481880f3203045205206203c910c11481481880fc187001a02a03201d880c11441481880f6083045105206203d808c11441481880f3203045105206203c8a0c11441481880fc48a08c406203201e0c2903401481880fc206804a05206203ec03445103800c807c034a0c106103201f014643800a80c807c60c206202a03201f183083800a80c807c41060d005206203dc01601281481880f6205804a05206203d841601281481880f5405804a05206203e222483401481880fc02c50c406203201e0c2243401481880fc02e08a08e003201da01281281481880f6204a04a05206203d601281281481880f4c04a04a05206203ce01281281481880fc03150c106103201e40b015901840c8074c04604a05206203f1840c3800a80c8076403804a05206203d880e01281481880f6103804a05206203c940e01281481880f2303804a05206203e10a343800a80c8076803044a05206203d900c11281481880f6203044a05206203d840c11281481880f6043044a05206203d808c11281481880f2c03044a05206203ca40c11281481880f2503044a05206203c910c11281481880f2303044a05206203c608a21281481880fc048d0e002a03201dc00940d01481880f6402503405206203d880940d01481880f3402503405206203c608940d01481880f8908d0e002a03201f101242243401880fc406803405206203d501900c81481880fe006103405206203f021a00d01481880f5206203205206203c910c10c81481880f⟩
def d7q0 : Deck := ⟨7,581,0xa411220a3021840c8074a0891051810c206403aa0428828c086103201d812c02602283081900ec09501301141840c807620b009208a0c206403b405204904506103201dc02502482283081900ec09281241141840c8076806409208a0c206403ac03204904506103201d811502482283081900ec41601221141840c807680a409108a0c206403b804a04884506103201dc02482442283081900ea81241221141840c8077008509108a0c206403b404284884506103201d842142442283081900eb010a1221141840c8075408509108a0c206403a143804884506103201d0a1902442283081900e850a81221141840c8074285209108a0c206403b405404504506103201d812a02282283081900ec09481141141840c8075806808a08a0c206403b082444504506103201d601222282283081900ea40911141141840c8074a04888a08a0c206403a482444504506103201d221222282283081900e8a0911141141840c8072904888a08a0c206403b022483404506103201dc01221a02283081900ed00910d01141840c8076204886808a0c2064039222283404506103201c911141882283081900ed00c80a41141840c8077005405208a0c206403b403402504506103201da01221282283081900ec40910941141840c8074a04884a08a0c206403a482442504506103201d221221282283081900e8c0910941141840c8074504884a08a0c2064039502442504506103201ca41221282283081900e510910941141840c807680a40c206105406403b405206083082a03201da02883041841501900ec81441820c20a80c807620a10c106105406403b085086083082a03201d422503041841501900eb010a1820c20a80c807540850c106105406403b105086043082a03201d882823021841501900ec21411810c20a80c807608a08c086105406403a824a06043082a03201d602143021841501900ea090a1810c20a80c807580848c086105406403aa04246043082a03201d442123021841501900ea11091810c20a80c807488848c086105406403a244246043082a03201d0920c3021841501900ea10c11500c20a80c807504604a806105406403a823024503082a03201d881821a01841501900ea10c10d00c20a80c8074286086806105406403a823023403082a03201d091811a01841501900e848c08c40c20a80c8076087004a06105406403b403042503082a03201d901821281841501900ec40c10940c20a80c8076106084a06105406403b043042503082a03201d601821281841501900ea80c10940c20a80c8075106084a06105406403a503042503082a03201d221821281841501900ed00c08940c20a80c8074246044a061054064039822a02503082a03201dc01441281841501900ec40a20940c20a80c8074a05104a061054064039822882503082a03201d881c01241841501900ec20e00920c20a80c8076087004906105406403b403022483082a03201d901811241841501900ec20c08920c20a80c8075406044906105406403a883022483082a03201d241811241841501900e910c08920c20a80c8074846044906105406403a243022483082a03201d061811241841501900ee00a80920c20a80c8076405404906105406403b082a02483082a03201d821501241841501900eb00a80920c20a80c80754054049061054064039a02a02483082a03201dc01441241841501900ec80a20920c20a80c8076205104906105406403b082882483082a03201d601441241841501900ea80a20920c20a80c8075085104906105406403a502882483082a03201d181441241841501900e680a20920c20a80c80730251049061054064039812842483082a03201d821301241841501900e604920920c20a80c8077004504906105406403b402282483082a03201d901141241841501900ec208a0920c20a80c8075804504906105406403aa02282483082a03201d441141241841501900ea108a0920c20a80c8074884504906105406403a242282483082a03201ce01141241841501900e6808a0920c20a80c8075804304906105406403a442182483082a03201d0a10c1241841501900e700860920c20a80c8073024304906105406403b401882483082a03201d880c41241841501900ec20620920c20a80c80760831049061054064039501882483082a03201c980c41241841501900e450620920c20a80c80721831049061054064039811482483082a03201d481820c21501501900ea20c10610a80a80c8075086083085405406403a823021842a02a03201d091810c21501501900ee00490610a80a80c8076402483085405406403b041241842a02a03201cd00920c21501501900e610490610a80a80c807248248308540540640390c1241842a02a03201c520920c21501501900eb00c40610a40a80c8075206203085205406403a883081842902a03201d241840c21481501900ea20c08610a40a80c8075086043085205406403a823021842902a03201d241810c21481501900e830c08610a40a80c80762032030852054064039841901842902a03201cc08c80c21481501900e4c0640610a40a80c8077002303085205406403b401181842902a03201d8808c0c21481501900ec10460610a40a80c80738023030852054064039901181842902a03201cc088c0c21481501900e510460610a40a80c80726023030852054064039141181842902a03201c5808c0c21481501900ee00308520980a80c8073081842904c054064039810c21482602a03201c4a0610a41301501900e1842904c0680a80c807c21501501880c406403e049808a0c406203201f024304906203101900f411902901880a80c807c21411900c405406403d10890a04c106103201f105105026083081900f20a0a3023101880c807c80c04c10b00c206403c824246209086203201e884846026083081900f442052823101880c807c03208c41210c406403e012422a03104c03201f085025046203101900f80a882813041840c807c05211809820c206403c486026085806103201f014485026083081900f806411882241880c8078188a1091880c406403d404284906202a03201e80a444602283081900f882422813041840c807c03241441411c006403d044887001a02a03201f025087002483081900f841241882481880c807d00c11180c405406403d04890a04e002a03201e182823104903101900f301209882481880c807a04a41240c405406403d08490850a10e003201e444126026103101900f80aa02813081880c807c05240920c405406403e048608a0c406203201f015409203101501900f80a483801880a80c807c09409241880c406403e409086085806103201f104843042c03081900f405c02141880a80c807c05500980c405406403c90620920a10e003201f104848906083081900f412482813800a80c807c81440c10b00c206403e10884c806202a03201f084c04826203101900f842a01141880a80c807c05411301c005406403e10a08c206202a03201ea04816406103101900f80a242143041840c807a05301209880c406403e02920c206202a03201f00c502142a03101900f50210a123101880c807c05405c00c405406403d409208506202a03201f083204903101501900f80a242813800a80c807980920c40a10c406403e02a09120e002a03201e422143042c03081900f2111090a1501880c807a81205480c405406403e045048a0c406203201e814816081501501900f40a40a901880a80c807c212048a0c405406403e10905085900e003201e842483025087001900f442422143041840c807c04c210a0c405406403c50842848c406203201f015205806203101900f42120a301880a80c807c214088a0c405406403e105806208a06203201e824484607001501900f806c00e01141500c807c05120c10b00c206403d086088c06202a03201f024304826203101900f121222303800a80c807c04c20920c405406403d014284c06202a03201f015012483101501900f809222303800a80c807c05121221c005406403d40902910c206203201f014905027001501900f80aa04813081880c807c05404980c405406403c50842c08c406203201e812414506203101900f80a882143041840c807a08a05181c005406403e04a11049c006103201e24424824e003081900f241301c00680a80c807a11241241811c006403e029207001a02a03201e242443800d01501900f241409c00680a80c807908e0120a240c406403e10a08c807003403201e824904c07001501900f842601882481880c807a81085480c405406403e20a206083082a03201f205103041841501900f0c1411881421880c807a048a0c40a10c406403c824506205086203201e824426403101501900f051091882421880c807824c11208c405406403d049029206202a03201f025405026103101900f9010a1820c20a80c807c40850c106105406403e045046205086203201ea040c6103101501900f805181811141840c807c03050c41210c406403e014605084506103201f00c0a3104843101900f211409821601840c807c41028908a80c406403c485026085806103201f00c826046203101900f812812823101880c807921031840c405406403c124886108506203201f00c824246203101900f0310a1301880a80c807a11105881811c006403c0c4424906202a03201f025406406103101900f812443013081880c807818c20980c405406403c904c0830e002a03201f00c146046203101900f411842303800a80c807c20620920a10c406403c905028c0e002a03201e10b082283101501900f810c41241421880c807c08a04c210a0c406403c0c6108c0e002a03201e122814886103101900f205809480c20c80c807c210848a0c405406403cc0504920c406203201f015018183101501900f422483104903800c807842911181c005406403c0c6108506202a03201ea03014886103101900f10a10b081880a80c807c05030980c405406403e02502910c206203201f104483041841501900f809109241880a80c807c05031181c005406403d404428506202a03201e40c446802903101900f42220b104903800c807c086083084a06806403d014428506202a03201e40c286023403081900f11210b401481880c807c03052051880c406403e02848910c206203201f009820c21481501900f205808610640b00c8079048a0c41240c406403e04905141900e003201e884484286083081900f221902813081880c807c41440c10b00c206403c246406108506203201f015404283101501900f812443203081880c807c2141210b201c006403c286106044506103201f00c508146203101900f80a80a211880a80c807c03051091880c406403e018846044506103201e182824826203101900f409241882481880c807a04a09141880c406403c908908c0e002a03201e242814286083081900f812091842141880c807a09085840c405406403e018a0848c406203201f00c0a3104483101900f221901842141880c807c03029091880c406403c904284c06202a03201f022823104903101900f902884843041840c807c04850980c405406403e028a0e012206203201e062142483101501900f9010a1821601840c807a20c04c10b00c206403e028907001a02a03201f012813042c03081900f0c1209881421880c807c08a09209880c406403e028908c0e002a03201f084216103101501900f806414143101880c807908a050a1820c206403c484286083082a03201f012142483101501900f406062141880a80c807890850c10b00c206403e023042c03082a03201f00c0a6046203101900f881409821601840c807c80a04c10b00c206403e40a20c04c106103201e242813041841501900f441809820c20a80c807c05406480c405406403c305048a0c406203201e80c904283101501900f086053023101880c807980a09141880c406403e04860a08c406203201f082823102843101900f80a481301880a80c807a050c1209880c406403c485028c0e002a03201e242814887001501900f8090a1821601840c807c20a08c41240c406403c14814c08c406203201e10c0a4246203101900f882242143041840c807814848c41210c406403c82842c08c406203201e424484286083081900f902422143041840c807905085091880c406403e04a05300c406203201f202813041841501900f502062141880a80c807c41210c80a80c406403c216409206202a03201e882143041841501900f80aa040c1880a80c807c41210c106105406403c88602910c206203201e80b802483101501900f842811882481880c807c04e01108c405406403d019208846202a03201f012814887001501900f601181421141840c807911049221840c406403e02890980e002a03201e482444607001501900f880c80a80c41300c807908c04c106105406403c846026085806103201e812413104903101900f20580a443081880c807c05241181c005406403c90890910e002a03201e883083804841501900f241441411c00b00c807c03602240e011406403d04610a406202a03201e242814c07001501900f2110a1820c20a80c807a08a05301c005406403c21828c08c406203201f204843041841501900f412242603800a80c807c20904c41240c406403c906108506202a03201e80c906103101501900f80a482603800a80c807c05242241c005406403c90890980e002a03201e80c907003101501900f50140a443081880c807a80c21480c405406403c90890a04e002a03201f102902142a03101900f501842141880a80c807c03601440e005806403d40910a04c206203201ea04816403101501900f241c01301880a80c807c05031501880c406403c42610a406202a03201e884816806203101900f241c02211880a80c807a81241840c405406403c48842a04e002a03201e063084423101501900f41210a813800a80c807c09221409840c406403e20a10c41240e003201f012212603101501900f809841301880a80c807842a05301c005406403c0c4424c06202a03201ec04485105047001900f031c02141880a80c807818e01108c405406403e02818e006202a03201e483804283101501900f242063801880a80c807818e00980c405406403d10842c08e002a03201e483082603101501900f809842211880a80c807891085181c005406403d016108846202a03201e80b082603101501900f8093020c3800a80c807c05085301c005406403c484187001a02a03201f0120c3800d01501900f1211820c3800a80c8078428c1061c005406403c214187001a02a03201f015044607001501900f80a422813041840c807c05411221c005406403c215204506202a03201f014843041841501900f80a422143041840c807a09121221c005406403d04502910e002a03201e824904607001501900f24210a0c3800a80c807842a05221c005406403c48842910e002a03201ea02212483101501900f80aa02211880a80c807a09241061c005406403c904187001a02a03201f2040c4607001501900fa02821481880a80c807902c81221840c406403e02a406208a06203201e482814187001501900f822822301880a80c807a80c21108c405406403d407004c06202a03201f015407003101501900f501c02141880a80c807c81411841c005406403e40a20c20e002a03201ea040c7003101501900f502483801880a80c807c046083084c06806403e403804841a02a03201f203083800d01501900f902822303800a80c807⟩
def d7q1 : Deck := ⟨7,1877,0x1842603405406403800fc21301a01901501c007f00980a81221900e003f084c0540910c807001f842812413202903800fc21301411902421c007e20890d00c20d006203fa02143041841501900fa02243403083401880fe01061502443201c007e80a40d00c20d006203e904486806106803101f061a02a03204843800fe01301221901501c007ec03024c02a02a03201e60418540910c807001fc020c2a03204843800f960c04c210a0c406403f00830a08c81210e003f601812241501501900fc02604185046403800fca0484850a80c406403b04520980a80c206203d482603405406103101f242243821c00b00c807c81205809601a00c407e20a04a08d005206203f105025043802903101f409412243401481880fa04a49141880c406403e01890d087005403201e812823401a02903101f806823082243041880fc41211820e00a40c407e81a40d002a02a03201e223503102903101900f981409c00680a80c807902c05241a00a40c407e01a08a40890c106203f80cc01421501501900f50240b013401481880fa04d01410e00a40c407e20902c04d005206203ec0a504488283101900f241c10e00a80b00c807c41111a01811a00c407e80882d00c20d006203f084846083802903101f211822901c01481880f910c20d00640a40c407e20882d00c20d006203e484486883804501900fc020c2443202a03800f888d01501811a00c407e883804841a02a03201f104416806046803101f105a02a03023401880f883092053810c406403e20882a08c08d006203e813105046802903101f842812821c01481880fa02a04c80e00a40c407e01610a40890c106203e40b013401a02903101fa04a11300a80a80c807d0148220b401a00c407d20882d00c20d006203f084886106802903101f029c21500c40b00c807d024483085405406403e81a401842a02a03201f601480c20c81601900fb00a41120c20b00c807d405208906105806403ec02904482a02a03201f409302181501501900f920c41212241880c807d08640850a80c406403e88a087009082a03201f40b402181501501900fa80850610640b00c807d405203083205806403ea06021841902c03201e40b015206802903101f3020c3403202a03800fe013020c1901501c007e902141841902c03201d812904c05406083101ec05482602a03041880f903109a80c405406403cb0482890c086203201e604184886405407001ea41301a02a03041880fc41501411a00a40c407e20a04a40d005206203f424483042c03081900f491482481880a80c807c41409480e00a40c407e108846c06202a03201ea04216286203101900f241c11411c00b00c807a04a41121a00a40c407e02a809c06202a03201f00c906443801601900f451842211880a80c807c10620920e00a40c407d406109c06202a03201f015106487001501900fa00c10b40c21280c807c84e00980c405406403c81620920d005206203f80c904c07001501900f50240a483401481880fa21121621820c206403d904605206202a03201e443083405102903101f44920a283101880c807c03242243441c006403c44602a40d005206203f214902483101501900fc08c08a80c41500c807a81051521880c406403e20a10920c08d006203f404416804886803101f105a02a02483401880f882d01411241a00c407d825209206202a03201e484486443801601900f88280a901c01481880fc21205a10c405406403f209802842a02a03201f104816206802903101f0860a3503101880c807981085b005405406403e20a80c04d005206203ea04816206802903101f20a0a3503101880c807b20a09208a80c406403e20a02d007005206203ea04826286203101900f909481141880a80c807c81211541820c206403e20a109208a0d006203f244823104843101900f921091882421880c807c85241c00c405406403e20888c04d005206203f505103041841501900f882413403023401880fc4111180a821a00c407e20920c40c20c106203e413405404486803101f209502482243401880fc41051a01841a00c407e104906c06202a03201f015405206802903101f88220a822283401880fa10e10a806205806403e20882d008a0d006203f503012241841601900f209a02a03023401880f904a81241811a00c407c48482620b00d006203f503012141841601900f061a02823202a03800fd01051a01841a00c407c145486208906203201f051882482843101900f50240a903401481880f981061411901501c007d40620a08d005206203e582813084283101900f882813103401481880fc21405a00e00a40c407e20882d00910d006203f804185046405407001f241910e00a80b00c807990c05221840c406403e20a046407005206203e80b403203802903101f882809901c01481880fc21408c80e00a40c407d026806407005206203f10d403104483101900f211a01241c01481880f888a09241811a00c407c824986209086203201f243023104843101900fc11091882421880c807a08c21481121820c407e427004906202a03201f104842483802903101f205482483401481880fc05501881a00a40c407c14814d40c406203201e20b405044486803101f50180a903401481880fe41206210c405406403e10a04d007005206203f103015206802903101ec11502502243041880fa030a1412413201c007cd05046209206203201e222a04904906803101f502483241880a80c807c11405480e00a40c407d08504920920d006203f1048a6205087001900f111412482483401880fa81051509880c406403e50640a04c206203201ea04146426203101900f842c0b201880a80c807c02c89440e00a806403e016443804505403201f00d449203801601900f541841241880a80c807c11404c80e00a40c407e089084907005206203f085415806203101900f805a12881c01500c807c85241840c405406403e01920d11440e003201ea040a5426203101900f142053213101880c807a80930c41210c406403d026086407005206203e423085204486083101f052052a13101880c807a80931091880c406403d016806207005206203f244146046203101900f88280c841c01481880fc11405a00e00a40c407d015206207005206203e414506606203101900f411842823401481880fc41404c40e00a40c407e10a026207005206203f184823104843101900f882883443041840c807949121409c005406403e24a80c206202a03201f80c904887001501900fa06a03081880a80c807a25301209880c406403e20608a087005206203ea04214986203101900fa06822303800a80c807c40c11408e00a40c407d405426208906203201e2840a6606203101900f141509882241880c807c40a09241121a00c407e10a04c107005206203e484644607001501900f051509882241880c807c20a04c40e00a40c407c0a5426208906203201d902904884486083101ec21482442243041880f909141850a80c406403ec0a11090a806203201e844245245403101900f80a40b103401481880fa81205411a00a40c407c81620a08d005206203e1240a5825403101900f40980a903401481880fe086049805405406403c24824b04a806203201f013015206802903101f5020a3303101880c807e03300c41240c406403d02910c04d005206203f025129806203101900f806822823401481880f860a48c41240c406403c44610890890c106203e923403021501501900f212142422243041880f908a04920e00a40c407f014906209206203201e414505426203101900f852a04211880a80c807a81209509880c406403c44850908890c106203e442823404602903101f1120c2422243041880fa09061441121820c407d02902c40d005206203e223015046802903101f421581500c40b00c807a24c81409840c406403d02902a40d005206203f244828286203101900f06180a823401481880f905105a01121a00c407d205905082a02a03201f014815206802903101fa12844120c40b00c807814c845406209806403d04520908890c106203e412a13104483101900f882452483023800c807830a21211121820c407c18510890890c106203e604306286203101900f409482483401481880fe03302181880c406403e02a288846202a03201e284214986203101900f422412482483401880fc29409900c405406403c504986209086203201e844445044486803101f502092a13081880c807a81205121a00a40c407d08882a08890d006203e284216286203101900f205882243401481880fa491210a1820c206403d08680a08890d006203f024c05606203101900f20a222482483401880fc09301491880c406403c44610a08d005206203f015047003303101900f4120c2242243041880fc41421411811a00c407e04860b04c406203201e422212a82a03101900f82a181882481880c8079051418a1880c406403d089049208a0d006203f244842422a03101900f512182483101880c807c91085091880c406403d02490890d005206203e40a484486802903101f821409241c01481880fa80a04920e00a40c407c50814c50c406203201e2824c3104483101900f882843015043401880fa04c41241a00a40c407cc86406108506203201e524484607001501900f841409241c01481880fc40a04920e00a40c407c81520890d005206203e414444904506803101ee01282242243041880f610941121121820c407c50604930c406203201e40a824486802903101f806222823401481880f888a09121a00a40c407e02902890d005206203e813014906802903101f112142882243041880f908909121121820c407c82850a40890c106203e142424484486083101ea41212242243041880fd02920c41240c406403c828a0a90c406203201f00d404586203101900f8062822c3101880c807928a05301c005406403d10908928c106103201e0a3025486203101900f541221811141840c807904a90c41120c406403ca8502850c106103201f00a4c3104843101900f06180a903401481880fc03602290e005806403d016086207005206203f023085046802903101f821822811c01481880f908a08c40e00a40c407e02a80a84c206203201f085449046203101900f061482242243041880f929085409c005406403e10a11091c206203201f103015049206803101f80a484643800a80c807c41061411a00a40c407c506288845406203201e822823404602903101f5020c3013401481880fc031099408a0c206403d046106c06202a03201e222823404602903101f209522123101880c807a408b0c10610a406403e48828848c406203201f185408183101501900f405251820c20d00c807929085221c005406403e04a14a04c206203201f009a02302502903101fc06602483101880c807c086804a0680a40c407c44830c04d005206203e824185204486083101fc06482303800a80c807c20a08920e00a40c407e10a80a047005206203e904416803405203101f842a02821c01481880fe09142109880c406403e10a02a087005206203f083405023802903101f841a02821c01481880f608940d01121820c407d40904cc0c406203201f045026803802903101f822a02821c01481880fc21091c21410c406403d02608a047005206203f042822483802903101f821411901c01481880fc20c11408e00a40c407b08488680890c106203d482443404486083101f80aa03013401481880fd81422121410c406403d40602a08d005206203f103015046802903101f105491500c40b00c807888a41121121820c407c82828a84c406203201d482423404486083101e941121a02243041880f484890d01121820c407e309046208906203201f024883404602903101e909121882243041880f484890c21121820c407e80882d00680a806203f105405043802903101fa12844122821880c8078c8a05181c005406403e20a02a087005206203f105084904906803101f501161882241880c8078a08b0c41120c406403f048426208906203201e443084486802903101f209261882241880c807908c05541820c206403c146806086806206203e242c43041841501900f882a02811c01481880fd00d00c20d00c80c407e206806106806406203e323084607001501900f405a02821c01481880fc40d01410e00a40c407b04540580890c106203ea02813203802903101f4116410a0c20c80c807a80a08c80e00a40c407e90a050846202a03201e812813203802903101f881411901c01481880fc40a04c80e00a40c407e105026407005206203dc02502c04486083101ec11281602243041880f540940b01121820c407d40904930c406203201e222824904486803101ea41221602243041880f908a41211121820c407c44520908890c106203d482422c04486083101f409409241c01481880fc05521809840c406403a50448580890c106203f844904283101501900f502412a43101880c807882d00910d01480c407c816844506202a03201f212142603101501900f805261882241880c807c41061809a00a40c407c815904283083203201e823083402502903101f0a1482242243041880fc03601261411c006403b80428580890c106203d842142c04486083101ea810a1602243041880fc03501981880c406403e01888c20d005206203e444444486802903101f111842243401481880fa08a21121121820c407e08a044907005206203e442824486802903101f112142902243041880fc81490c10b00c206403c84850a40890c106203e684214246203101900ee01121482243041880f520890a41121820c407a50448520890c106203ea03025426203101900f141812a13101880c807a89209241880c406403e018886808c05206203e0c2824486802903101f806411881681880c807828c09509880c406403c826046205a06203201f415044903101501900f029812a13101880c807700850a41121820c407b20428520890c106203d502142904486083101e9810a1482243041880f448680a41121820c407a14340520890c106203f055103042c03081900f501412243401481880f888c41121a00a40c407e40550850c106103201f105022483802903101f806a03143101880c807842c09261880c406403c82604930c406203201e223014906802903101fa06242443800a80c807a08890d01180a40c407e02a80890d005206203e40c446206802903101f42220a822483401880fa80c05241a00a40c407b08540510890c106203ea83084882283081900f051a01842443401880fa11105501141a00c407d08882a088a0d006203e813402483802903101f842811241c01481880fc40c05241a00a40c407e20a111048a0d006203d902902884486083101ec21481442243041880f520980a21121820c407e02620890d005206203e0a3403083405403101f44a243804821880c807c61028c41210c406403e20a11104920d006203e922813042c03081900ec81281442243041880f610940a21121820c407aa04a0510890c106203f842142483101501900f1220a3401a02a01880fc21111121a00a40c407e029288c0e002a03201d841a02884486083101ea40d01442243041880f4a0680a21121820c407c44510908890c106203f014945027001501900f1120c2823401481880fc05405920c405406403e01904a90c406203201e223083401a02903101f205121a00d01481880f680850941121820c407a604284a0890c106203f184848906083081900f501411a00d01481880fa08a08d00680a40c407e205046803405206203ea022c4246203101900f085262123101880c807c91209811880c406403c446026803405206203e822823401902903101f809481a00d01481880faa0e010a0c405406403c816206803405206203f083244826203101900f82a0a1882421880c807c41422411811a00c407d406026803405206203f185403104483101900f881809a00d01481880f902a40d00680a40c407b804a0490890c106203d842502484486083101ea81281242243041880fc05481a81880c406403e08a02c107005206203f00c883401902903101f121142143083081880fc03411841a00a40c407c885046803205206203f023083401a02903101f411841a00c81481880f700920921121820c407a90490490890c106203e824904687001501900f805411a00d01481880fc04c04d00680a40c407e01a086803205206203e414446104486083101f20a222242243041880fa04c04d00680a40c407c82888a40890c106203e422884844486083101ea81211242243041880f520908921121820c407a88484490890c106203d422422484486083101f8062824c3101880c8074848a0921121820c407e024486803405206203f014904687001501900f1120c2243401481880fc03110d00680a40c407b80290490890c106203d481482484486083101e940a41242243041880fb20905121280c406403f00980a08c80a80e003f105405206802903101f701808610640b00c807c21085a01901501c007e10980a08c80a80e003f105406206802903101fa02904146803401880fe208845406209806403f20884a406202a03201f084c06486203101900fc12241821601840c807910e01301501840c407f048908c0e002a03201f404486804886803101f806483441c02280c807830a09221902421c007c82842d40c406203201e483225103802a01900f882413402283401880fc41422222821a00c407ca8602850c106103201f014b03084283101900fa02093403083401880f8a1029521880c406403c825409208a0d006203f104446804486803101f029521882241880c807c41049a01841a00c407d405486208906203201e282a43104483101900f882243402443401880f843029a81880c406403e10a80c107005206203f284886406103101900f94240b203081880c807c05031a81880c406403e02950850c106103201f185407003101501900f821821901c01481880fc10c11480e00a40c407e08a812107005206203f104843103802903101f842421881c01481880f908a40c40e00a40c407e808c8c08e002a03201e84444680a806803101f822a01901c01481880fc41501820e00a40c407e10488640908a80e003f103043203802903101f841821901c01481880fc40c11480e00a40c407e106086207005206203e904486803405203101f842423401c01481880fc05321901840c406403e10a812107005206203f045406083802903101f822423401c01481880fc11210c80e00a40c407e20888920890d006203d882883085802903101f0860c3405406403800fc20d00c81211501c007e20a806407005206203f085403203802903101f881a02901c01481880fd00d00c20d00c40c407e20908d007005206203f083403103802903101f422223405043401880f9a0c08c41210c406403c846a06083082a03201e423405203802903101f812a42813081880c807a81211480e00a40c407e109086407005206203d902903083802903101ec41441841c01481880fd01049a01221a00c407ec08245403102c03201f305049207001501900f212243503041840c807842a90c41120c406403d507004906202a03201f044846083802903101f822421881c01481880f8a1085521880c406403e085204887005206203e484216187001501900f820c81221c01481880fa11091c09500c406403d087025403102c03201e113015206802903101f641a01240a80a80c807c11404c40e00a40c407c84608a087005206203e812284286106103101f11180aa02283401880f960b00c41140c406403d024826407005206203e812904826802903101f409209881c01481880fa04a41208e00a40c407d408288b0c406203201f814503104843101900fc0a0a1882421880c807890c05141841840c407c21828930c406203201f00c486106106103101f40a183243101880c807a08a08d00940a40c407c506286209086203201e424184444486083101f25140a303800a80c807a090a1111121820c407e14a050846202a03201f024818906106103101f4120c2222243041880fe10a405406209806403d40902904d005206203e113105046802903101f505482211501880c807a02c11408e00a40c407d02908a087005206203f405024a47001501900f40a40a413401481880f844c05411a00a40c407c82888888890c106203ea04225046802903101fc06241821601840c807a60941120a80c406403d014826407005206203e40b104826802903101f405209881c01481880fa04c05411a00a40c407d015209047005206203e814445046802903101fc050a1821601840c807a02a04920e00a40c407e01908c20890c106203e412424484486083101f90280a842903041880fc09409491880c406403d02504904d005206203f10501888a106083101f405409221c01481880fa05301491880c406403d025049047005206203f00d044444486083101f8060c3082243041880fa05061411a00a40c407c0a4986209086203201ea040a4586203101900f301411881681880c807c03412411121820c407c508148b0c406203201f00b084484486083101f0860524c3101880c807c034120c1121820c407f01908850c106103201e81481890c046103101f50210aa43101880c807c09221841a00a40c407e20888604920d006203f00c886106802903101f882209812483401880fc21085c08c405406403e02902c04d005206203f044842443802903101f821409221c01481880fc10a08910e00a40c407d02902c04d005206203e824824444486083101f805212242243041880fc41501209a00a40c407d40844a40d005206203e904906203043403101f502113103401481880fc25500920c405406403c82602a808a0d006203f014b03104503101900f821a01221c01481880fc41409209a00a40c407d40844c04d005206203f115109106083081900f882812411c01481880fa11209241121a00c407c82828a90c406203201f104814826802903101f105a01812483401880fc03111481121820c407d026026806085206203f105014823802903101f806142902243041880f844c04d00c10a40c407c81830c04d005206203f40441824d006803101f881a01812243401880fa80904c80e00a40c407e80824d006806206203ea02904826802903101fa0220b401a01881880fa80c41209a00a40c407c41824d00c20d006203f084842443802903101f881241812243401880fc41210910e00a40c407c21814a90c406203201e413015404906803101f211209881c01481880f908d00910e00a40c407e104826207005206203e20c146806106803101f841409221c01481880fc41110c09141a00c407e205024887005206203e223403024506803101f409882413401481880f908a04910e00a40c407d405024887005206203f085024823802903101f0860a3303101880c807830a41111121820c407c146806106806406203f082822443802903101f882209812243401880fc40a08910e00a40c407c41680604890d006203e40a904826802903101f211411221c01481880fc02a41211121820c407d405044887005206203f821882424483101900f20580a243401481880f903089809a00a40c407c0a4986208906203201f404146803405203101f842a01221c01481880fc41500910e00a40c407d405204887005206203f102904826802903101ed01501901821481880f608a80c80c10a40c407b025406406085206203d80aa03203042903101f4820a3401a02901880fc20904c80e00a40c407e20824d006806206203f881212142a03101900ec11301901821481880f604980c80c10a40c407b014c06406085206203f014814506106103101f121862603800a80c807830a21111121820c407e01888888890c106203e0a24c3104483101900f0a1482222243041880fc02a41121121820c407e0a3104848906203201e822243402502903101f920c10610640b00c807a08b203083205806403e103204887005206203d821902c03042903101ec08c81601821481880f602640b00c10a40c407aa03205806085206203f054213104483101900f811411881681880c807908850c114c0c206403e206206106086806203e814445206802903101f501412483401481880f904c05241241a00c407e21a812406202a03201f505408246103101900f049a01842443401880fa50850c10b00c206403c826029208a0d006203e292814c07001501900f882814443401481880f8a0a90c41210c406403c22520920d005206203e80a902483802903101f121542143041840c807a02a08920e00a40c407c826a06209086203201e053503104843101900f8c2a040a3101880c807c21412111a00a40c407c90618980e002a03201ea04944246203101900f901842a43800a80c807c04e00b08c405406403d40942e006202a03201e483802c23101501900f809a81821601840c807a09089841a00a40c407d409428506202a03201f043042443802903101f031c01611880a80c807c435020a1880c406403c22602920d005206203e522814c07001501900f841c0a481880a80c807888a21111121820c407e01a04850c20c206203e814444486802903101f11180a482283401880fc03121a10e011406403c84510888890c106203e892413104903101900f11180a243401481880fa08a21111121820c407d40828930c406203201e812412483802903101f0518124c3101880c807c40c04a40c11240c407c22504920d005206203f024225046802903101f10580a482283401880f982c08c41210c406403c82830908890c106203e80b044823802903101fc06242143041840c807a81029261880c406403e02888c40d005206203ea04224906802903101f422413402243401880f904920c09241a00c407ca17008506202a03201e814446206802903101f882844822243401880f680a80920c10a40c407b105404906085206203d842a02483042903101ec09501241821481880fc05501241a00a40c407e084826407005206203ec04486445047001900f8060a3503101880c807908c11208e00a40c407d40602890d005206203f824828426203101900f882809241c01481880fc40c11208e00a40c407f04843028c406203201da02902483042903101ec21481241821481880f604a40920c10a40c407b015204906085206203f064904c07001501900f886822901880a80c807c03141981880c406403d048a4980e002a03201f045012483802903101f806681882241880c807983051091880c406403b105104906085206203d812882483042903101ec05441241821481880fc05111809a00a40c407d02888c04d005206203e4230a5202a03101900fa0a9040c3101880c807908c21211121820c407d04904a40890c106203f244828426203101900f412412882243041880f620a10920c10a40c407b085084906085206203d812842483042903101f809482483401481880fc43050c41120c406403c826806048a0d006203e412483024506803101f211209241c01481880fc41208c09141a00c407d404824907005206203f102412483802903101ee01301241821481880f620980920c10a40c407b084c04906085206203d812602483042903101ea41301241821481880fc80c09521c005406403e21828c08c406203201e854905105047001900f812441a01281481880f909149809820c206403c18602890d005206203e422813044d03081900ee01141241821481880f6808a0920c10a40c407b104504906085206203d812282483042903101f1220a3401a02901880f883049a00d01480c407e103104887005206203f185043804841501900f880c41221c01481880fc83031181c005406403e083104887005206203da01902483042903101ec20c81241821481880f604640920c10a40c407b013204906085206203d501902483042903101ea20c81241821481880f508640920c10a40c407a603204906085206203d141902483042903101fa00c21411501481880fc41211a21820c206403e103085045405206203f014486026106103101ec40c41241821481880f604620920c10a40c407aa03104906085206203d481882483042903101fa01881881821a01880fa80a09209a00a40c407e20920e09240e003201f014814826802903101f205412413401481880fc03089411a00a40c407d414422a03104c03201e40c225046802903101f206112413401481880fc03111121121820c407e01904888890c106203f00c185104486083101f8090a1521880a80c807a40a48a405405406403d40844904d005206203f061812841501501900fc0a284213101880c807c40a09209a00a40c407e20602a08890d006203da02a02443042903101f80aa02413401481880fa02a40910e00a40c407c22520904d005206203f814218286203101900f106093402443401880fc21404910e00a40c407e20a024887005206203e40c225206802903101f8c0c41212241880c807680a40910c10a40c407b015204886085206203ea02922603101501900f886a01241880a80c807a11111241241a00c407e01a08888d005206203e824524607001501900f442423443041840c8078a1085981880c406403c81844920d005206203e40c246108506103101f285c01301880a80c807a11111241141a00c407c0c5244c06202a03201f015413104503101900f821209221c01481880f680a10910c10a40c407b105084886085206203d842842443042903101ec05421221821481880f602a08910c10a40c407e02520904d005206203e413403024486803101f211209221c01481880fc41208c09121a00c407e204824887005206203dc02602443042903101ea41301221821481880f508980910c10a40c407b014884886085206203e4a2814887001501900f84aa04213101880c8079a0a09241880c406403e018446804a05206203f014486108506103101f886414143101880c807942c20920c405406403e014486804a05206203f014a12603101501900f285c01241880a80c807942850920c405406403d016084887005206203f1048a3025087001900f82aa04213101880c807818850a90c405406403c818488a0c20c206203e414185104486083101f211809822681840c807700890910c10a40c407b404484886085206203d882242443042903101ec21121221821481880f520890910c10a40c407a884484886085206203d242242443042903101f40a0c2483401481880f888a08d00940a40c407e04524904c406203201e222824826802903101f42180a822243401880f903089121a00a40c407e10a826208a06203201e414186104486083101f421411812243401880fc05284920c405406403c305246205086203201f013213084283101900ee010a1221821481880f602850910c10a40c407aa04284886085206203d442142443042903101e9810a1221821481880f450850910c10a40c407c41828d00680a406203e902c80c21501501900f501412411c01481880fd028c1061c005406403b013204886085206203d501902443042903101ea10c81221821481880f4c0640910c10a40c407a243204886085206203d0a1902443042903101e890c41221821481880f428620910c10a40c407e02888890d005206203f00c444486802903101f806222223401481880fc09121841841840c407c524888c0e002a03201d501842443042903101ea40c21221821481880f510610910c10a40c407a603084886085206203d121842443042903101e850c21221821481880f602510910c10a40c407e24a046205086203201f104847802a03101900f40a0c2903401481880fa812c1901840c406403e40a04a044a05206203f00d0a9203802a01900f5020c2413401481880f844c41121a00a40c407c21548848c406203201e10a2c3104483101900f882814183401481880fc03429440e00a806403c944906205086203201e4a2413102843101900f111841a01281481880fc84e010a0c405406403c826286209086203201e053143104843101900f84aa03081880a80c807842c09521880c406403e12a02e006202a03201e113084486802903101f412292443800a80c807a05061121a00a40c407d044446808c05206203e4830c5027001501900fa06a02141880a80c807949121061c005406403e41818e006202a03201e814444826802903101f886a040a3101880c8078a08b0c41210c406403c22602890d005206203e813084286106103101f209161882421880c807c41506050a80c406403c444446804a05206203e814818488a06103101f2060c2483401481880fa09089121a00a40c407e02618980e002a03201e142884444486083101fa06a040c1880a80c8079091490a1820c206403e045246205086203201e0a22c3104843101900f806891882421880c807903111209a00a40c407d08882c048a0d006203e112823402502903101f029161882421880c807903061209a00a40c407c22504890d005206203e282123102d03101900f111121a01281481880fc032120c1121820c407d015085206086206203e81481848c046103101f0298124c3101880c807e11240980c405406403d08602a80890d006203ea04224486802903101f902113081281481880fa81085161880c406403e24504920c406203201f242213202a03101900fc82601881421880c807680a808a0c10a40c407b085404506085206203d812a02283042903101ec05501141821481880fc05061481a00a40c407e218146208906203201e0c2904826802903101f52240b013081880c807830c21481121820c407d02830c40d005206203f084223402502903101f842221a01281481880f903061481a00a40c407e308146208906203201da02902283042903101ec81481141821481880f610a408a0c10a40c407b025204506085206203d80a902283042903101f50150a123101880c807949121301c005406403c906105846202a03201e814d05046203101900f501841921880a80c807a08c21508c405406403c50542848c406203201f014a44c07001501900f501842521880a80c807c03601a22881c006403c0a542848c406203201e0a2a14246203101900ed01441141821481880f640a208a0c10a40c407b025104506085206203d80a882283042903101f80980a483401481880f904a90c41210c406403e21905140c406203201e923013042c03081900f211442242243041880fa05061809a00a40c407e048446804a05206203f00c443402502903101f112142242243041880f903061411a00a40c407c82830a40890c106203e424185104486083101f80980a243401481880fc02c09261880c406403e40428608a606103201e412a14246203101900ed01421141821481880f640a108a0c10a40c407b085084506085206203f015408306802903101f111882413401481880fa10d00c09121a00c407c14548848c406203201e842483024486803101f882841812243401880f882d00910d00c80c407c146804886806406203f104818306802903101ee01301141821481880f6109808a0c10a40c407b024c04506085206203d80a602283042903101ea41301141821481880f5109808a0c10a40c407a844c04506085206203e602b04906203101900f8822a1821601840c807844890d01180a40c407c216046209a06203201f10c426103101501900f842c09141880a80c807c83031840c405406403b204904506085206203d812482283042903101ec05241141821481880f5209208a0c10a40c407a844904506085206203e4230a2422a03101900f6022124c1141840c807c052060c1a00a40c407c224486804a05206203e10a123104d03101900f805851211501880c8075209108a0c10a40c407c88624910c206203201e814444906802903101f805812a43101880c807c02d40c41210c406403c84830c20890c106203f00c506286203101900f80a50b081880a80c807a25091409840c406403e02942e006202a03201e40c184486802903101f90a80a211880a80c807a09209841121820c407e019a1028c406203201dc02282283042903101ed01141141821481880f6048a08a0c10a40c407a904504506085206203d422282283042903101e911141141821481880f890c04c11340c206403c485026086a06103201f10c824246203101900f886053023101880c807c02c50c41210c406403c84602928c106103201e40b015904283081900f809409821a81840c8077008608a0c10a40c407b404304506085206203d902182283042903101ec090c1141821481880f5088608a0c10a40c407e20830920d005206203f104444826802903101f882843012283401880fc41061209a00a40c407f049046208906203201f014644607001501900f14210a2c3101880c8076806808a0c10a40c407b083404506085206203d811a02283042903101ea40d01141821481880f5106808a0c10a40c407a843404506085206203d301a02283042903101e920d01141821481880f4886808a0c10a40c407a283404506085206203d0c1a02283042903101f809242243401481880f888921121a00a40c407d025429206202a03201e2842c7009103101900f089242243401481880fa08c21121121820c407d04850890890c106203da01882283042903101ec80c41141821481880f6046208a0c10a40c407aa03104506085206203d481882283042903101ea10c41141821481880f4c06208a0c10a40c407a283104506085206203e0a3401a02903103101f882843012483401880f882d00680a40c40c407c126803405206206203f8240a3104483101900f25210a303800a80c807a49049180c405406403b802c04506085206203d841602283042903101ec08b01141821481880f6025808a0c10a40c407aa02c04506085206203d481602283042903101ea20b01141821481880f5085808a0c10a40c407a282c04506085206203d0c1602283042903101e620b01141821481880fc19409809c005406403e218a0848c406203201e222243401a02903101f141262123101880c8076405208a0c10a40c407b022904506085206203d809482283042903101ea80a41141821481880f5205208a0c10a40c407a842904506085206203cd01482283042903101f80a221a00d01481880fc054111a1c005406403c905028d0e002a03201f054844286083081900f804c41211681880c807c03409842141840c407c81891091840c206203dc01282283042903101ed00941141821481880f6044a08a0c10a40c407aa02504506085206203d481282283042903101ea20941141821481880f5084a08a0c10a40c407a602504506085206203d221282283042903101ec04911141821481880fc05091842141840c407e01830890890c106203d0a1221822a02903101f832482303800a80c807889089241a00a40c407e013104485a06203201e0c2414486802903101f82a423013041840c807a05121809841840c407b802283045405206203da01141822a02903101ec808a0c11501481880f604450608a80a40c407b012283045405206203d481141822a02903101ea108a0c11501481880f4c0450608a80a40c407a442283045405206203cb01141822a02903101fa020a3402443401880f842d01411901501c007f04920980e002a03201f104846a06083081900fc12482303800a80c807c02a90c41120c406403e018a0a90c406203201f014944c07001501900f821481241c01481880fc10640920e00a40c407e20680610910d006203f00d405486203101900f882a02483401481880f9050858a1880c406403e10504910c80a80e003f305045027001501900f806413503101880c807c11500920e00a40c407e80824d006806406203ea02904906802903101fa02243401a01881880f8430298a1880c406403d40520890d005206203f102902483802903101f501882243401481880fa80a40920e00a40c407c48828d00c10d006203f084446106802903101f842442243401481880fc03340c41210c406403c48680608680a406203f00c0a6a06203101900f80a80a701880a80c807e09085091880c406403e80824d00680a406203f085402483802903101f882a01241c01481880fc40a41241a00a40c407b205806405205206203d842c03202902903101f882093401a02901880fa41121a00d00c80c407e20828d006806206203e052212a82a03101900ec21301901481481880f902d810605405406403f104424906202a03201f081902483802903101ec20c81601481481880f580640b00a40a40c407e01b00d087002c03201f00d403102d03101900f942822813800a80c807920c89441411c006403e019046209a06203201ea03023102d03101900f942812283101880c807640b00a40a40a40c407e30a02e006202a03201f095805103801601900fc4210a603800a80c8079a1085811880c406403d024826205a06203201f504486026083081900f121912882823800c807c20c21121a00a40c407b205205205205206203e093403083405403101f806051882681880c807c21222221a00a40c407c0a6046205a06203201dc02602902902903101ea41301481481481880f891049a00d01480c407e103104907005206203f101882483802903101ec80c81481481481880f4c0640a40a40a40c407d40490890d005206203e814944826203101900f142163804821880c807c024286a0a80c406403c48824d006806406203d901901902902903101e980c80c81481481880f320580640a40a40c407d40482890d005206203e224226206802903101f892601881421880c807920c31181c005406403c216188c0e002a03201e812414486802903101f112113013401481880f908c21111121820c407d02910c214085206203e522814187001501900f411842222243041880f902905121a00a40c407e01888a20890c106203f00c844844486083101f406063241880a80c8078a1029261880c406403d02842cc06202a03201f084448446802903101f1060a3401a01881880f640640608a40a40c407b083203045205206203d811901822902903101ec04c80c11481481880f4c0640608a40a40c4079902c03045205206203d811281822902903101f80a0c2413401481880fc04905121a00a40c407c44844904d005206203e224224486802903101f405891241880a80c807c04c31181c005406403e0a8a1084c406203201dc01221822902903101ed00910c11481481880f620488608a40a40c407b082443045205206203d821221822902903101ea40910c11481481880f510488608a40a40c407a602443045205206203d241221822902903101e910910c11481481880f450488608a40a40c407a142443045205206203cc81221822902903101e620910c11481481880f290488608a40a40c4079442443045205206203f105801822483103101fc21482211501880c807a24910e003405406403e405247001a02a03201e8920c3800d01501900fa04c81211501880c807890c30e003405406403e01904908890c106203f111820c21481a01900f0520524c3101880c807c506083084c06806403f028890845206203201e20c126803403103101ec80c80c11441481880f608640608a20a40c407b013203045105206203d301901822882903101e640b00c11441481880fc05061241a00a40c407e01a15241440e003201f10c148146203101900f601420c11241881880fc04c30e003405406403c524c07001a02a03201dc01141822882903101ec808a0c11441481880f610450608a20a40c407b012283045105206203d481141822882903101ea208a0c11441481880f508450608a20a40c407a602283045105206203d141141822882903101e8908a0c11441481880f430450608a20a40c4079882283045105206203cb01141822882903101e4a08a0c11441481880fa21281261820c206403d04902b208906103201ea04185206802903101f601912881c01500c807c61211809820c206403e02a20a90e002a03201f844244886103101900f8c2413023101880c807d00d00910d01480c407d04602b203083203201f104185206802903101f5020c3103401481880fc40d00910d00c80c407d40548848c406203201f304905027001501900f121a01221a02901880f814a91091880c406403c50548848c406203201f403402443403203101f882a04183401481880f814c50908a80c406403b105405804a05206203d842a02c02502903101f141812a43101880c807c04d10c10b00c206403c0c6a08a0c406203201ea24824506203101900f901409822681840c807830a41121a00a40c407c0a604a90c406203201f084443404602903101f8c2053023101880c807c61501840c405406403d40830890d005206203f284215027001501900f892602483101880c807620b00940940a40c407c44520920d005206203e0a3402443405403101f805c11411c01500c807a80c09521880c406403e209884285406203201f094485105047001900f342053023101880c807700980940940a40c407b104c04a04a05206203f104444906802903101f806413143101880c807c04608a60b00c206403f04904848c406203201d881c02502502903101e980e01281281481880fc49409411880c406403c81602b203083203201f204183402502903101f881e01211501880c8077009808c0940a40c407e806803405206206203f103401a02903103101f8c2063801880a80c8078e1031841c005406403e30818c08e002a03201f00c0a6286203101900f121a00d01481881880fe09029091880c406403b402503804a05206203d881281c02502903101f8c2063083800a80c807c61031840c405406403e103404604a05206203d901181c02502903101f891411881421880c807c48a09209880c406403d404826803405206203f122413102843101900f840d00940c81481880fc25031c00c405406403e12a808846202a03201e243214187001501900f44a10a0c3800a80c807905085521880c406403c22830c04d005206203e483124423101501900f089809a00d01481880fa05205141841840c407d02902850c20c206203e4a2814187001501900f805262123101880c807c026804a0640a40c407e02903120c20c206203f00c144986203101900f42a40b013081880c807902904d00680a40c407e10a11105c086203201e112823401a02903101f806422882243041880fc03111211121820c407e02818c906202a03201f00c0a4986203101900f806142242243041880fc15050c41120c406403c0a498848c406203201d811a01822502903101ec08c40c11281481880fe10884980c405406403e20602490890d006203f102413401a02903101f849109241880a80c807700580608940a40c407b102c03044a05206203d841601822502903101ec08b00c11281481880f602580608940a40c407aa02c03044a05206203e224184906802903101f8064a40a3101880c807845061121a00a40c407e21828848c406203201e4a40a4246203101900f4120c3082243041880f700520608940a40c407b202903044a05206203d881481822502903101ec08a40c11281481880f602520608940a40c407aa02903044a05206203d301481822502903101e680a40c11281481880fc05111241a00a40c407e01928848c406203201f014846886083081900f405492211880a80c8078a5085221c005406403b402503044a05206203d881281822502903101ec08940c11281481880f6024a0608940a40c407a602503044a05206203d241281822502903101f80a222413401481880fc04904d00680a40c407c22830904d005206203e262244146043101900f806112243401481880fc09409841841840c407e0a843050c406203201dc01221822502903101ed00910c11281481880f620488608940a40c407b082443044a05206203d821221822502903101ec04910c11281481880f540488608940a40c407a882443044a05206203d301221822502903101e920910c11281481880f488488608940a40c407a282443044a05206203d121221822502903101e860910c11281481880f310488608940a40c4079482443044a05206203ca21221822502903101f08540a343800a80c807c43029091880c406403e12a028846202a03201e112243401a02903101f80980a284283081880f680460608940a40c407b202303044a05206203d811181822502903101ec048c0c11281481880f4c0460608940a40c407a482303044a05206203cb01181822502903101e4888c0c11281481880f604304540940a40c4079221822a04a05206203f064213800d01501900ec80608a21281481880f620304510940a40c407b081822884a05206203d820c11442502903101ec04608a21281481880f2c0304510940a40c4079281822884a05206203c920c11442502903101e460608a21281481880f428488608680a40c407c485028d0e002a03201e222903401a02903101f1120c2903401481880fa80890d00680a40c407e103402503405206203f185016103101501900f882224183401481880fc41420921121a00c407c94814c08c406203201da01a01281a02903101ec40d00940d01481880f5806804a0680a40c407e0c8428c0e002a03201d900c11281a02903101ec40608940d01481880f6043044a0680a40c407b011822503405206203cd00c11281a02903101e488608940d01481880f1822884a0680a40c407e02910e802a02a03201f102903401a02903101f501481a00d01481880fa80c40d00680a40c407b405406403205206203f403203081a02903101f942442813081880c807c21220d00640a40c407e84890c04c106103201f103142142a03101900ec81481880c81481880f843029161880c406403e124424c06202a03201e112413401a02903101f061209a00d01481880f8a5085181c005406403e04a05204c20c206203dc01221821902903101ea80910c10c81481880f520488608640a40c407a882443043205206203d141221821902903101e850910c10c81481880f320488608640a40c4079882443043205206203c910c11501902903101e304510940c81481880f⟩

theorem cert0q0 : Cert 0 0 d0q0 := by
  intro F eq _ _ _
  have h : F = ∅ := card_eq_zero.mp eq
  subst F
  refine ⟨Equiv.refl _,?_,?_,0,by decide,?_⟩
  · simp
  · simp
  · simp [d0q0,rows,fam,relabel]
def w1q0 : List ℕ := [0x656967a6c8001a42a80a0a0008cf9e928f8007b159e851e0006956a71b780023517c0712001eca28107c800240b5420f2001ef89e16f480082df3854de000695ccbdef80023530537f2001eca8a5cb4800240cdd51d2001ef900632c80082e0c185be000906e9720f8007bf2ca031e0020bbe27f0a800837aec0f92000695d48fa28002353247ebe001eca922e67800240cfc989e001ef90834df80082e0e0cc8a000906f143c28007bf2e949ea0020bbea50bd800837b0b565e0009073afcec8007bf4102e920020bc3409e7800837c323b060020e1b05ac28001a5754ae720008d4c9bba98007b2a4b29860009033fc2218007be42343660020b838cf1c800241bc77ef2001efcbaee7480082efabb2de0020dec37191800241cee639a001efd04a79e80082f0d297860020df0d2abb8008386c3daf2000907412eaf8007bf428f59e0020bc3a3baa800837c4b02120020e1b68c8580083879eca86000695d5376d8002353271dea001eca92d632800240cff37ca001ef908dcaa80082e0e36bb6000906f1eb8d8007bf2ebe9160020bbeaf888800837b0df58a0009073ba4b78007bf412cdbe0020bc34b1b2800837c34da320020e1b1028d800241d04ea02001efd0a493880082f0e91dee0020df12cc558008386da615a0020e1e7be72800241d0689f2001efd0ab13480082f0eabdde0020df1334518008386dc014a0020e1e8266e8008387ae0136000695d53849800235327215a001eca92d70e800240cff3b3a001ef908dd8680082e0e36f26000906f1ec698007bf2ebec860020bbeaf964800837b0df8fa0009073ba5938007bf412d12e0020bc34b28e800837c34dda20020e1b10369800241d04ed72001efd0a4a1480082f0e9215e0020df12cd318008386da64ca0020e1e7bf4e800241d068d62001efd0ab21080082f0eac14e0020df13352d8008386dc04ba0020e1e8274a8008387ae04a600090741aa6f8007bf42ae49e0020bc3ab76a800837c4cf1120020e1b708458008387a0b9860020e1eb88408008387aef0fa000695d538588002353272196001eca92d71d800240cff3b76001ef908dd9580082e0e36f62000906f1ec788007bf2ebecc20020bbeaf973800837b0df9360009073ba5a28007bf412d16a0020bc34b29d800837c34ddde0020e1b10378800241d04edae001efd0a4a2380082f0e9219a0020df12cd408008386da65060020e1e7bf5d800241d068d9e001efd0ab21f80082f0eac18a0020df13353c8008386dc04f60020e1e827598008387ae04e200090741aa7e8007bf42ae4da0020bc3ab779800837c4cf14e0020e1b708548008387a0b9c20020e1eb884f8008387aef13600090741aaec8007bf42ae6920020bc3ab7e7800837c4cf3060020e1b708c28008387a0bb7a0020e1eb88bd8008387aef2ee0020e1ebbf18800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv1q0 : Expands d0q0 d1q0 ar3 :=
  allMoves_ok _ _ _ w1q0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert1q0 : Cert 1 0 d1q0 :=
  advance (by decide) (by decide) cert0q0 complete3 mv1q0
def w1q1 : List ℕ := [0x2689fa519a0009a7c62c6880027702bcebe000bdb1d3ad78007c48b49ee20009a834c2278002771e625ba000bdb8bd0968007c4a6ef5de0009e0b2cfd68002f7f145bfa001f16d503df8003021b1729e001f3f7c498880082fb27fb9a0009a83db1cf800277209e45a000bdb94c03e8007c4a92b47e0009e0bbbf7e8002f7f381a9a001f16ddf3878003021d5313e001f3f85393080082fb4bba3a0009e111c22f8002f8090255e001f1733f63880030232d3c02001f3fdb3be180082fca3c4fe000c0bf643ce8007d0c18c2be0020c253e60d800837d76a8620009a83e67c880027720cbc3e000bdb9576378007c4a958c620009e0bc75778002f7f3af27e001f16dea9808003021d80922001f3f85ef2980082fb4e921e0009e11278288002f8092fd42001f1734ac3180030233013e6001f3fdbf1da80082fca69ce2000c0bf6f9c78007d0c1b9aa20020c2549c06800837d7980460009e1192be68002f80adcc3a001f173b5fef80030234ae2de001f3fe2a59880082fcc16bda000c0bfdad858007d0c36699a0020c25b4fc4800837d944f3e000c0c3b1d288007d0d2c28260020c298bf67800837e8a0dca0020e1bf26a680026a0f9d7da0009dc833d3d8002f6e561196001f12a571468002782f20e96000bdfcecacd8007c5b7adeba000c087610768007cfe17f55e0020bed3b2b580027844a195a000be024cd7e8007c5cd2e97e000c08cc13278007cff7000220020bf29b566800302fdc1fd6001f4306f4d6800830952a8d20020df5e6e3f800278464e852000be02b813c8007c5cedb876000c08d2c6e58007cff8acf1a0020bf306924800302ff6eece001f430da89480083096d77ca0020df6521fd8003030ecad5a001f434b1837800830a6336560020dfa291a08008386fcd3520009e119bc0f8002f80b00cde001f173bf01880030234d2382001f3fe335c180082fcc3ac7e000c0bfe3dae8007d0c38aa3e0020c25bdfed800837d968fe2000c0c3bad518007d0d2e68ca0020c2994f90800837e8c4e6e0020e1bfb6cf8003031009496001f43501206800830a771d920020dfa78b6f800838710ba8e0020e1e90b3880026a0f9dc260009dc833e508002f6e5615e2001f12a572598002782f212e2000bdfcecbe08007c5b7ae306000c087611898007cfe17f9aa0020bed3b3c880027844a1da6000be024ce918007c5cd2edca000c08cc143a8007cff70046e0020bf29b679800302fdc2422001f4306f5e9800830952ad1e0020df5e6f52800278464ec9e000be02b824f8007c5cedbcc2000c08d2c7f88007cff8ad3660020bf306a37800302ff6f31a001f430da9a780083096d7c160020df6523108003030ecb1a6001f434b194a800830a633aa20020dfa292b38008386fcd79e0009e119bd228002f80b0112a001f173bf12b80030234d27ce001f3fe336d480082fcc3b0ca000c0bfe3ec18007d0c38ae8a0020c25be100800837d96942e000c0c3bae648007d0d2e6d160020c29950a3800837e8c52ba0020e1bfb7e280030310098e2001f43501319800830a7721de0020dfa78c82800838710beda0020e1e90c4b8002784671a5a000be02c0dbe8007c5cefea7e000c08d353678007cff8d01220020bf30f5a6800302ff920d6001f430e351680083096fa9d20020df65ae7f8003030eedf62001f434ba4b9800830a65685e0020dfa31e228008386ff055a000c0c402fac8007d0d4072360020c29dd1eb800837e9e57da0020e1c4392a8008387a456fe000c0c407da98007d0d41aa2a0020c29e1fe8800837e9f8fce0020e1c487278008387a58ef20020e1eb9fa680026a0f9dc760009dc833e648002f6e561632001f12a5726d8002782f21332000bdfcecbf48007c5b7ae356000c0876119d8007cfe17f9fa0020bed3b3dc80027844a1df6000be024cea58007c5cd2ee1a000c08cc144e8007cff7004be0020bf29b68d800302fdc2472001f4306f5fd800830952ad6e0020df5e6f66800278464ecee000be02b82638007c5cedbd12000c08d2c80c8007cff8ad3b60020bf306a4b800302ff6f36a001f430da9bb80083096d7c660020df6523248003030ecb1f6001f434b195e800830a633af20020dfa292c78008386fcd7ee0009e119bd368002f80b0117a001f173bf13f80030234d281e001f3fe336e880082fcc3b11a000c0bfe3ed58007d0c38aeda0020c25be114800837d96947e000c0c3bae788007d0d2e6d660020c29950b7800837e8c530a0020e1bfb7f68003031009932001f4350132d800830a77222e0020dfa78c96800838710bf2a0020e1e90c5f8002784671aaa000be02c0dd28007c5cefeace000c08d3537b8007cff8d01720020bf30f5ba800302ff92126001f430e352a80083096faa220020df65ae938003030eedfb2001f434ba4cd800830a6568ae0020dfa31e368008386ff05aa000c0c402fc08007d0d4072860020c29dd1ff800837e9e582a0020e1c4393e8008387a4574e000c0c407dbd8007d0d41aa7a0020c29e1ffc800837e9f901e0020e1c4873b8008387a58f420020e1eb9fba8002784671d3e000be02c0e778007c5cefed62000c08d354208007cff8d04060020bf30f65f800302ff923ba001f430e35cf80083096facb60020df65af388003030eee246001f434ba572800830a656b420020dfa31edb8008386ff083e000c0c4030658007d0d40751a0020c29dd2a4800837e9e5abe0020e1c439e38008387a459e2000c0c407e628007d0d41ad0e0020c29e20a1800837e9f92b20020e1c487e08008387a591d60020e1eba05f8003031020c72001f43506ffd800830a78956e0020dfa7e966800838712326a0020e1e9692f8008387ae94660020e1ebbf18800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv1q1 : Expands d0q0 d1q1 ar4 :=
  allMoves_ok _ _ _ w1q1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert1q1 : Cert 1 1 d1q1 :=
  advance (by decide) (by decide) cert0q0 complete4 mv1q1
def w2q0 : List ℕ := [0x195a59e9b2004690aa0282801233e7a4a3e005ec567a1478011a55a9c6de0048d45f01c48017b28a041f2004902d5083c8017be2785bd20060b7ce15378011a5732f7be0048d4c14dfc8017b2a2972d20049033754748017be4018cb20060b830616f801241ba5c83e005efcb280c780182ef89fc2a0060debb03e48011a57523e8a0048d4c91faf8017b2a48b99e0049033f26278017be420d37e0060b8383322801241bc50f0a005efcba527a80182efa942f60060dec2d597801241cebf3b2005efd040ba480182f0d0279e0060df0c8ec18018386c16b0a004695d52b9c801235326eea6005eca92ca61801240cff0886005ef908d0d980182e0e33c72004906f1dfbc8017bf2ebb9d20060bbeaecb7801837b0dc6460049073b98e68017bf4129e7a0060bc34a5e1801837c34aaee0060e1b0f6bc801241d04babe005efd0a3d6780182f0e8eeaa0060df12c0848018386da32160060e1e7b2a18011a5754ddb60008d4c9c77a8007b2a4b58ca0009033fcdf28007be42372aa0020b838daed800241bc7ae36001efcbafa4580082efabe2220020dec37d62800241cee92de001efd04b36f80082f0d2c6ca0020df0d368c8008386c40a36000907413a808007bf42924e20020bc3a477b800837c4b31560020e1b6985680083879ef9ca00090741a27c8007bf42ac4d20020bc3aaf77800837c4cd1460020e1b700528008387a099ba0020e1eb804d8001a5754e1260008d4c9c8568007b2a4b5c3a0009033fcece8007be423761a0020b838dbc9800241bc7b1a6001efcbafb2180082efabe5920020dec37e3e800241cee964e001efd04b44b80082f0d2ca3a0020df0d37688008386c40da6000907413b5c8007bf42928520020bc3a4857800837c4b34c60020e1b6993280083879efd3a00090741a3588007bf42ac8420020bc3ab053800837c4cd4b60020e1b7012e8008387a09d2a0020e1eb81298001a5754e1620008d4c9c8658007b2a4b5c760009033fcedd8007be42376560020b838dbd8800241bc7b1e2001efcbafb3080082efabe5ce0020dec37e4d800241cee968a001efd04b45a80082f0d2ca760020df0d37778008386c40de2000907413b6b8007bf429288e0020bc3a4866800837c4b35020020e1b6994180083879efd7600090741a3678007bf42ac87e0020bc3ab062800837c4cd4f20020e1b7013d8008387a09d660020e1eb8138800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv2q0 : Expands d1q0 d2q0 ar3 :=
  allMoves_ok _ _ _ w2q0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert2q0 : Cert 2 0 d2q0 :=
  advance (by decide) (by decide) cert1q0 complete3 mv2q0
def w2q1 : List ℕ := [0x139d3664a28014f003ba5f20054ff7a55f58017fe97b75460053c2b2b57d80154087887da005ffd02a95280154656494ca0060143dac8e801834f921cf60053c2e3db9980154093d204a005ffd33cf6e8015466292d3a0060146ed2aa801835056b56600551b1fc5b580180581134460060d5ab27c0801838522a57a0053c2e7357880154094a87c6005ffd37294d80154663694b6006014722c898018350641ce200551b231f9480180581e9bc20060d5ae819f8018385300cf600551b3bb2a2801805880e7fa0060d5c714ad801838592592e0060e1ebbf1880141de8b60760011f6f08d7b8007ec238daba001213fa51868007f365feae60020cd211e4d80048585bd2ea001fcfb49ded800833cf706060020e0aa03ee8004858ef453e001fcfd97a82800833d8a785a0020e0cee083800838774c8760012163e0d398007f3f6ed9b20020cf64da0080083834471b60020e1df6e078008387aede3a001077a2df3480047dbc2524a001fb08e3dc5800484fe96276001fcd9801d0800833484959200121616fbd18007f3ed294120020cf3dc8988008382a82c160012163bd8668007f3f6606660020cf62a52d80083833b9e6a0020e1dd39348004858f85142001fcfdbbd83800833d93845e0020e0d1238480083877dd47a0020e1ebbea580041de8b7e8a0011f6f095008007ec238f8ce001213fa590b8007f366008fa0020cd2125d280048585bf0fe001fcfb4a572800833cf7241a0020e0aa0b738004858ef6352001fcfd98207800833d8a966e0020e0cee808800838774e68a0012163e14be8007f3f6ef7c60020cf64e1858008383448fca0020e1df758c8008387aefc4e001077a2dfa780047dbc25416001fb08e3e38800484fe96442001fcd980243800833484975e00121616fc448007f3ed295de0020cf3dc90b8008382a82de20012163bd8d98007f3f6608320020cf62a5a080083833ba0360020e1dd39a78004858f8530e001fcfdbbdf6800833d93862a0020e0d123f780083877dd6460020e1ebbf18800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv2q1 : Expands d1q1 d2q1 ar3 :=
  allMoves_ok _ _ _ w2q1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert2q1 : Cert 2 1 d2q1 :=
  advance (by decide) (by decide) cert1q1 complete3 mv2q1
def w3q0 : List ℕ := [0x16eeddcdab8035c2f9e46da00d80b70b54a803811e706b3e00d70e0434ea80360363561fa00e049b8be03803607be66bae00e05b250070803836ba648ea00d70e29117f8036036c8d44e00e049dd9a98803607c79de0200e05b49dd05803836c39bb3e00d8202cc91a803817160ba7e00e0dc1cc0698038387ae04e200cd2c5da3818023bae368712009f63e46cce8023c39989a7a009f86bcf1a88028318a17886008f1109f29f8027e2582f6a600a0c8cc2a2280283801cb57a008f113b18bb8027e26478f1600a0c8fd503e8028380e14dea00a0e1cdcde180234b1775dfe008eeb8dd5c28027d8f928332008f0e665a9c8027e1af4969a00a0c628921f8023c44289a76009f8960f1a7802832331788200a0e007615c8023c44ed32e6009f899217c38028323f610f200a0e0388778802838738077e008d2c5e55658023bae394ea2009f63e51eb28023c399b620a009f86bda38c8028318a44016008f110aa4838027e2585be3600a0c8ccdc0680283801f7d0a008f113bca9f8027e264a56a600a0c8fe02228028380e4157a00a0e1ce7fc5802241d046e42001efd0a2a4880082f0e8a22e0020df12ad658008386d9e59a0020e1e79f82800241d060e32001efd0a924480082f0ea421e0020df1315618008386db858a0020e1e8077e80034b179574e008eeb8e54168027d8f947c82008f0e66d8f08027e1af68fea00a0c62910738023c442a93c6009f89616ffb80283233371d200a0e007dfb08023c44ef2c36009f899296178028323f80a4200a0e03905cc80283873a00ce008907411c6c8007bf428ac920020bc3a2967800837c4ab9060020e1b67a4280083879e817a0009074184688007bf42a4c820020bc3a9163800837c4c58f60020e1b6e23e8008387a0216a000695d4fa788012353262a16005eca92993d801240cfe43f6005ef9089fb580182e0e277e2004906f1ae988017bf2eaf5420060bbeabb93801837b0d01b60049073b67c28017bf411d9ea0060bc3474bd801837c33e65e0060e1b0c598801,0x195a49b7d6010690a5f60b804233e6a1862011ec56394d08041a559995020108d45af54d8047b28901016010902d0fbc58047be26829f60120b7ca08c0804]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv3q0 : Expands d2q0 d3q0 ar3 :=
  allMoves_ok _ _ _ w3q0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert3q0 : Cert 3 0 d3q0 :=
  advance (by decide) (by decide) cert2q0 complete3 mv3q0
def w3q1 : List ℕ := [0x6902096256011a57bd5bd18046c5d90da02012094d67a2e80469654b58e2011b18f9b0e78048259afd256011b24973285804828825d8ce0120e1ebbf188045c38a0c5aa00d80db154fe803812772ea0e00d81f1d976b803816d23f3c200e0db0d8eba8036080afa41600e05c574e8a80383706f815200e0e1eaa1238035c38a53d7e00d80db272f380381277761e200d81f1eb560803816d286b9600e0db0eacaf8036080b41bea00e05c586c7f803837073f92600e0e1ebbf1880341de8b60760091f6f08d7b8027ec238daba009213fa51868027f365feae600a0cd211e4d80248585bd2ea009fcfb49ded802833cf7060600a0e0aa03ee8024858ef453e001fcfd97a82800833d8a785a0020e0cee083800838774c8760012163e0d398007f3f6ed9b20020cf64da0080083834471b60020e1df6e0780041de8b7cd20091f6f094928027ec238f716009213fa589d8027f3660074200a0cd21256480248585bef46009fcfb4a504802833cf7226200a0e0aa0b058024858ef619a001fcfd98199800833d8a94b60020e0cee79a800838774e4d20012163e14508007f3f6ef60e0020cf64e1178008383448e120020e1df751e80041de8b7e8a0091f6f095008027ec238f8ce009213fa590b8027f366008fa00a0cd2125d280248585bf0fe009fcfb4a572802833cf7241a00a0e0aa0b738024858ef6352001fcfd98207800833d8a966e0020e0cee808800838774e68a0012163e14be8007f3f6ef7c60020cf64e1858008383448fca0020e1df758c80041de8b7e9e0051f6f095058017ec238f8e2005213fa59108017f3660090e0060cd2125d780148585bf112005fcfb4a577801833cf7242e0060e0aa0b78801,0x4e74d9928a0193c00ee97c80653fde957d6019ffa5edd518064f0acad5f60155021e21f68057ff40aa54a0155195925328058050f6b23a0160d3e4873d8054f0b8f6e660155024f48128057ff4cf3dba0155198a4b4e8058051bb4aaa0160d415ad598054f0b9cd5e201550252a1f18057ff4dca5360155198da52d8058051c8b2260160d4190738805]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv3q1 : Expands d2q1 d3q1 ar3 :=
  allMoves_ok _ _ _ w3q1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert3q1 : Cert 3 1 d3q1 :=
  advance (by decide) (by decide) cert2q1 complete3 mv3q1
def wseg4q0end5 : List ℕ := [0x1a407ea1d7804695ee6944e011b17607fc280482534b0dc2011a594f1f7a8046c63d7e8a6012096683dd78046c924def1e0120a205bf758048387a0216a01170e2598a18036036baf0d600e049da21ba803607c6bfa8a00e05b466427803836c2bd7c600d82029503c803817152d70600e0dc19478b8038387a0216a00d70e27d4958036036c3e0a600e049dc5dae803607c74ea5a00e05b48a01b803836c34c79600d8202b8c3080381715bc6d600e0dc1b837f8038387a9113a00d21637cc948017f3f55d71e0060cf5e995b80183832b6f220060e1d92d628014f0b8428620155024c76918057ff4c3f7b60155198779cd8058051b004a60160d412dbd8805546c73d0d2016016017b908058356a158fe0160e145d7dd8055c38a0c59600d80db154f9803812772e9fa00d81f1d9766803816d23f3ae00e0db0d8eb58036080afa40200e05c574e8580383706f813e00e0e1eaa11e8034858e09b42005fcfd5d003801833d7bce5e0060e0cb36048018387661e7a0052163dbcad8017f3f6d97820060cf6489748018383432f860060e1df1d7b801838795127a0009073f47988027bf421594200a0bc385493802837c4365b600a0e1b4a56e8024f0b8587020155024cce398057ff4c5565601551987d1758058051b163460160d4133380805546c752f7201601601d3388058356a2b79e0160e1462f85805241cfb0622009efd07d04080282f0df3a0e00a0df10535d8028386d07d7a0093c2e6f7988055409499046015ffd36eb6d8055466359d3601601471eea9805835063256201551b22e1b480580581da4420160d5ae43bf80583852f15760149073b67c28027bf411d9ea00a0bc3474bd802837c33e65e00a0e1b0c598802,0x76471b3e2a021da33311f7808788bde8f060220e1b0c59880869642e4cc601db18b26de0807825892c63a01db244fef7e807828708ccb201e0e1a47c1180769645f72e201db18beb7678078258c3ec5601db245c3905807828739f2ce01e0e1b0c5988076964d4066601db18dbdc488078259387fda01db24795de68078287ae865201e0e1cdea79807607f96a7d201605c110f79805836f56850e0160e1a46212805607fc7cdee01605c1d5900805836f87ab2a0160e1b0ab998056964d46e6201db18dbf647807825938e7d601db247977e58078287aeee4e01e0e1ce0478807607f970fce01605c112978805836f56ed0a0160e1a47c11805607fc835ea01605c1d72ff805836f8813260160e1b0c5988056964d65c8601db18dc71d080782593ad5fa01db2479f36e8078287b0dc7201e0e1ce8001807607f98067201605c116721805836f57e3ae0160e1a4b9ba805607fc92c8e01605c1db0a8805836f8909ca0160e1b103418056080b2bb9201605c58146980583707298ce0160e1eb6702805838691876e00a0e1b0ab628026080b3238e01605c582e6880583707300ca0160e1eb8101805838691ef6a00a0e1b0c5618026964d65d6201db18dc720780782593ad6d601db2479f3a58078287b0dd4e01e0e1ce8038807607f98074e01605c116758805836f57e48a0160e1a4b9f1805607fc92d6a01605c1db0df805836f890aa60160e1b103788056080b2bc6e01605c5814a080583707299aa0160e1eb6739805838691884a00a0e1b0ab998026080b3246a01605c582e9f80583707301a60160e1eb8138805838691f04600a0e1b0c5988021a5668fb620188d48ecee58067b295f767601890304d55d8067be337905601a0b7fde258806,0x7647922896031da350cc9280c788c5579720320e1ce803380c4f0a0bc58a02d501ee5ddb80b7ff34b94de02d51929611780b805037a1ce02e0d3b4c32280b4f0a3ceba602d501faa76280b7ff37cbafa02d51935aa9e80b805068c7ea02e0d3c10ca980b4f0b9b766602d502524a1280b7ff4db45ba02d5198d4d4e80b8051c752aa02e0d418af5980b241b80b44a025efca93bca80982ef64e8360260deb1bee7809241c454cba025efcda61e680982f02980a60260dee2e5038094f0b9bde6202d50252641180b7ff4dbadb602d5198d674d80b8051c7baa602e0d418c95880b241b82bc36025efca9bdc580982ef66f0220260deb240e2809241c4754a6025efcdae3e180982f02b88920260dee366fe80934b1045a02028eeb7114c380a7d8f1f7f36028f0e49999d80a7e1a81929e02a0c60bd12080a,0x5bbb7736ae038690604a6180d233d5369ba035ec51de92680d1a49f3b6560348d1717da280d7b1cea316a034692a1ca2a80d23465968de035ec75f68ef80d,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg4q0end5 : Prefix d3q0 d4q0 ar3 5 :=
  pushBatch wseg4q0end5 (beforeZero _ _ _) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv4q0 : Expands d3q0 d4q0 ar3 := seg4q0end5
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert4q0 : Cert 4 0 d4q0 :=
  advance (by decide) (by decide) cert3q0 complete3 mv4q0
def wseg4q1end7 : List ℕ := [0x7647d5fdfa021da361c1eb808788c994ed60220e1df758c80869651a32b201db18ed675b80782597eac2601db248ae8f98078287f4b29e01e0e1df758c80769654b58e201db18f9b0e78078259afd25601db24973285807828825d8ce01e0e1ebbf18807608082f5ba01205c4c22f3804837042d2f60120e1df758c80469651a32b2019b18ed675b80682597eac26019b248ae8f98068287f4b29e01a0e1df758c80669651a293e015b18ed64fe80582597ea2b2015b248ae69c8058287f4a92a0160e1df732f805546c56cc7600a015fa3a7980283568454a200a0e13e96c6802546cea3ef200a0161f1718802835717c71e00a0e1637365802838743a24600121631c3ad8017f3f3db3820060cf5890748018383134b86005a59468cac8056c63b59d6e0160965fab098056c922ba3e60160a1fd2ca780583877dd63201551b15b7d78028057e8fcce00a0d5a119e28028384fa6e0200951b3a947680280587c6f4a00a0d5c5f68180283858de07e00a0e1d0efa88004858c72b12005fcfcf73f7801833d625e2e0060e0c4d9f88015c3811cb1602580d8d96598098126e3ef7a02581ef9d8c6809816c94f92e0260dae9d0158094858ef635200dfcfd98207803833d8a966e00e0e0cee8088035c38a53d7e02580db272f380981277761e202581f1eb560809816d286b960260db0eacaf80948585bf11200dfcfb4a577803833cf7242e00e0e0aa0b78803,0x20e0aa0b7880e768694bc2a035e2169c0d480d83808b8aae035da22c57d780d7887c3a6860360e0aa0b7880d768db3b60a035e23317f4c80d8387aa848e035b22cd382380a8280fdef4602a0e021c4b680a6c8d5183c202a0a0c6a49e80a8382a3b60e029da36e0b7780d788cca75060360e1ebbf1880d6c8b39586202a0a04099c680a83808b8aae029b23557ee580a82831f0a4e02a0e0aa0b7880a7688b14b9a031e21f0e4b080c8382a81a1e031b22ce512780982810253560260e022ddba8096c8d55e7d20260a0c7bda28098382a81a1e025b24960f9f8098288214d360260e1ea9c32809838086ff1600e0e0a8e8928036c925cb6520260a20971428098387aee89e0260e022ddba8038382a81a1e00dda22c57a080c7887c3a5aa0320e0aa0b4180c6c8b3957860260a040998f80983808b89d2025b23557eae80982831f09720260e0aa0b418096c925851660260a20858078098387aa83b20260e021c47f8038382a3b53200db2497324e809828825d7f20260e1ebbee180983808b89d200e0e0aa0b418037688b15f5e031e21f0e9a180c8382a82de2031b22ce5618809828102671a0260e022e2ab8096c8d55fb960260a0c7c2938098382a82de2025b2496149080982882160fa0260e1eaa12380983808712da00e0e0a8ed838036c925cca160260a20976338098387aefc620260e022e2ab8038382a82de200d076612c0780b47d6bb859602dfaf4c8a9880b,0x20e0aa0b73812768694bc16045e2169c0cf81183808b8a9a045da22c57d28117887c3a6720460e0aa0b73811768db3b60a045e23317f4c8118387aa848e045b22cd381e80f8280fdef3203e0e021c4b180f6c8d5183ae03e0a0c6a49980f8382a3b5fa03dda36e0b77811788cca75060460e1ebbf188116c8b39584e03e0a04099c180f83808b8a9a03db23557ee080f82831f0a3a03e0e0aa0b7380f41d98491e20411f5aed9d68107ebd320c26041076612b8f81047d6bb83b6041faf4c8a20810,0x8387aefc6205dda2e6e2aa816788aadd1d205a0e164964b816768db82dde059e23329d418168387aefc6205970e28316a8156036c553fa056049dcba83815607c765dae04e05b48fcf0813836c363aea04d8202be90581381715d3a2a04e0dc1be0548135c38a53d7e05180db272f381481277761e205170e294a6e8116036c9b80a046049ddd387811484fe9461a03dfcd97fab980f833484793603d21616f4ba80f7f3ed277b603e0cf3dc18180f5c38a53ca204580db272bc8118127776106045213fa589d80f7f3660074203e0cd21256480f48585bef4603dfcfb4a50480f833cf7226203d70e294f5f8116036c9cbce046049ddd878811484fe9642e03dfcd98023e80f833484974a03d21616fc3f80f7f3ed295ca03e0cf3dc90680f,0x1a40825895818695ef56f46061a5952d638818,0x1a317b549181b68f46358be06da5939253581b53ecd3181a065ff6194d628195449bf250a06600d54509e819696546e10e06d4fb65ec228197fd929cdfa065512a0ef5e819803615daea0653b5147d9881a41a74080f6061069d0275481841a7409f0a061069d027c7818,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg4q1end7 : Prefix d3q1 d4q1 ar3 7 :=
  pushBatch wseg4q1end7 (beforeZero _ _ _) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv4q1 : Expands d3q1 d4q1 ar3 := seg4q1end7
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert4q1 : Cert 4 1 d4q1 :=
  advance (by decide) (by decide) cert3q1 complete3 mv4q1
def wseg5q0end3 : List ℕ := [0x1a407bde1b800695edb855e001b175dbc0680082533ffed2001a594c5bbe8006c63ccd9b6002096657a1b8006c9242e02e0020a202fbb9800838795127a0013c2de45e4811540926c976045ffd2e39b9811546612d666046014693cf58118350405e9204551b1a30008118057fadd720460d5a5920b81183850c4ea60453c2df63e881154092b4186045ffd2f57bd8115466174e760460146a5af9811835044d6a204551b1b4e048118057ff55820460d5a6b00f811838510c6b60453c2dfb2f881154092c7dc6045ffd2fa6cd8115466188ab60460146aaa0981183504612e204551b1b9d1481180580091c20460d5a6ff1f81183851202f60453c2dfa6f081154092c4da6045ffd2f9ac58115466185a960460146a9e01811835045e2c204551b1b910c81180580061a20460d5a6f317811838511d2d60449073df0788017bf41bfcc20060bc36fd73801837c3e09360060e1b34e4e8014f0b80a6420455024b96098117ff4c075960455198699458118051ac82860460d411fb50811546c704eb2046016009b0881183569dd6de0460e144f755811241cf5bc8a005efd067dda80182f0d9f0760060df0f00f78018386cb33e20053c2e6dd62811540949276e045ffd36d137811546635345e04601471d473811835062bc8a04551b22c77e81180581d3b6a0460d5ae298981183852eac9e0449073a155c8017bf40c90520060bc332257801837c2e9cc60060e1af7332801,0x7647d49db6015da36169da805788c97ee920160e1df1d7b805696518d26e011b18ed0f4a80482597d4be2011b248a90e88048287f3525a0120e1df1d7b80469654a6162011b18f973078048259aedad6011b2496f4a5804828824e14e0120e1eb8138804608081957600e05c4bcae280383704172b200e0e1df1d7b8034f0ac7ac5a0595021d578f8167ff4077bae059519585acb8168050f3889e05a0d3e3bcd68163c44b64772049f89845ce68128323bf257e04a0e02acc9b8124f0b8d18320595024eb2858167ff4cce78605951989b5c18168051b8f47605a0d41517cc8163c44233ed2049f895f9abe81283232c1cde04a0e0060a738124f0ac9343a0595021db9878167ff409038e05951958bcc38168050f5107e05a0d3e41ece8163c44b8bc82049f8984fa2a8128323c19a8e04a0e02b69df8124f0b8f6e520595024f480d8167ff4cf3da60595198a4b498168051bb4a9605a0d415ad548163c44261b02049f896051ca81283232ef90e04a0e006c17f8124f0b6a4f6e04d5024600548137ff4aa1ec204d5198103908138051962bb204e0d40c659b813,0x76471b3e2a02dda33311f780b788bde8f0602e0e1b0c59880b69645f72e2029b18beb76780a8258c3ec56029b245c390580a828739f2ce02a0e1b0c59880a69645f72e2025b18beb7678098258c3ec56025b245c3905809828739f2ce0260e1b0c5988096964d46e62029b18dbf64780a825938e7d6029b247977e580a8287aeee4e02a0e1ce047880a607fc835ea01e05c1d72ff807836f88132601e0e1b0c598807546bc85d4201a015d69eac8068355f5e56e01a0e11afaf98066964d46e62025b18dbf647809825938e7d6025b247977e58098287aeee4e0260e1ce0478809546c77d68201a016027cfc8068356a55eae01a0e146d9498066964d65d62029b18dc720780a82593ad6d6029b2479f3a580a8287b0dd4e02a0e1ce803880a607fc92d6a01e05c1db0df807836f890aa601e0e1b10378807546bc94a7201a015d6d9f88068355f6d29e01a0e11b36458066080b3246a01e05c582e9f80783707301a601e0e1eb8138807838691876e00a0e1af7332801546ce8df6201a0161ebf34806835716678e01a0e1631b8180683870bc9ca005a593597588096c6371c81e0260964eb5b58096c91e7ce960260a1ec375380983873a00e202551b1e8dbc80680580c546201a0d5a9efc780683851dc59601951b3a94a880680587c701201a0d5c5f6b380683858de14601a0e1c33aa280169645f72e2021b18beb7678088258c3ec56021b245c3905808828739f2ce0220e1b0c598808]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q0end3 : Prefix d4q0 d5q0 ar3 3 :=
  pushBatch wseg5q0end3 (beforeZero _ _ _) (by decide +kernel)
def wseg5q0end9 : List ℕ := [0x4ead47838e03dda2e5c4b080e788aa959ea03a0e163785180e768db3b5f6039e23317f4780e8387aa847a03970e25b79180d6036bb6c96036049da40aa80d607c6c764a03205b46831780c836c2c5386031820296f2c80c81715352c60320dc19667b80c5c38a445fe03580db2351380d8127766a6203581f1e778080c816d2774160320db0e6ecf80c6080b3246a03205c582e9f80c83707301a6030d2a7958088203ba6a5592e081f62002155820,0x20d5c599e381083858c6e060420e1ea444e810,0x177e5fb45381c768db7365e06de23325f6181b8387ae04e206dda361841081a788c98576a06a0e1df37b181a6c922aac7a05e0a1fceecc81783877cdec605dda36dcd9781a788cc97d8606a0e1eb813881a6c925bd29605e0a20938538178387ae04e205dda36dcd97819788cc97d860660e1eb81388196c925bd29605a0a20938538168387ae04e205982002e8d48158170b939660560dbf2e02381583870683ca0498200f325b8158170ea5f820560dbff29aa815838737a9e60493c00e53ef81853fde701a2061ffa5e47c48183c3f83354e051f8837985d814831e8c135a050f1011f36f8147e21a2f9e60520c7d42af2814768db82dde065e23329d418198387aefc62065b24973285816828825d8ce05a0e1ebbf1881660800df97205605c2ee3e1815836fcdd6ae0560e1c2367a81260803f1f8e05605c3b2d68815836ffefcca0560e1ce80018126080b2bb9204e05c58146981383707298ce04d3c00ee97781853fde957c2061ffa5edd4c8183c3f86117e051f88384f69814831e8eef8a050f1012aa7b8147e21a5d6160520c7d4e1fe814,0x175d38d0d481f5d8c1e468e07d79483b05481f77cda6d8ae0760b222d80281d77e4e1dbea0760b7f198d181d5e523fe76e07ddf375ffb281d82c8bc8626075df944c08181d82dff78962075794ad1ebc81f77ce4c924e0760b24c466a81d77e587958a0760b81b073981d7853ec2e6e0760d3b42d7281d82c88af80e0220b7f17ed280878541d548a0760d3c076f981d82c8bc1e2a0220b7fdc8598085e52b4e2ee07ddf3933e9281d82c93181a6075df961ff6181d82e06c84e2075e14fb259a81d834ed11dc60760b222d80280882dfc66346021e15076f2181d834f0243e20760b22f218980882dff78962021794ad9a7c81f77ce4ee86e0760b24cdbf281d77e589ebaa0760b81b9cc181d7853ee848e0760d3b4c2fa81d82c88c56ae0220b7f1d67a80878541faaaa0760d3c10c8181d82c8bd7cca0220b7fe200180878557e352e0760d418af2281d82c9a70bce0220b83883c2808838691876e0220e1b0ab6280878557e9d2a0760d418c92181d82c9a773ca0220b8389dc1808838691ef6a0220e1b0c5618085e52b66ace07ddf393ba5281d82c93370a6075df9627b2181d82e06e73e2075e14fba15a81d834ed30cc60760b22315e280882dfc75ac6021e1507eae181d834f0432e20760b22f5f6980882dff880e2021e155f8d8281d835062bd660760b269c32a80882e0e20fe60220e1a462128088386c2ae66021e155fa78181d83506325620760b269dd2980882e0e277e20220e1a47c118088386c3166202182003645d81e,0x43c05a36f20950f5e54e8b8254ebb107f8e091b18b2abc0821825893bdba085b24502d5e821828709c4320853aed0696a8246c62fbd51e0860963138f58216c9171db960860a1ceba938214ebce46d8e091b18f959088218259ae72da085b2496daa682182882479520853af3935628246c63e5cc1e0860966bb6b58216c925bd2960860a20938538215dc411377208db18dc71d082082593ad5fa081b2479f36e8208287b0dc720820e1eba519822,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q0end9 : Prefix d4q0 d5q0 ar3 9 :=
  pushBatch wseg5q0end9 seg5q0end3 (by decide +kernel)
def wseg5q0end15 : List ℕ := [0x17d483b40b82769548493520a1b14c7ff838288248e90cc60a1a562fd0aa8286c575aad660a209348ef078284847c0fe92031fcb8de8d780c832c5c31ae0313be98400282153f80eb1ee085ff8e833d7821695a4533fa0a1b163827ad828824ea9ad6e0a1212284d8680c7f2f17dae60320cb4f1a4d80c3c3ec42d3e099f8807d659826831dcd0b4a0993becf15fa82153f8ea09ce085ff91f09cf8216964d65d4e0a1b18dc720282882593ad6c20a0f0c869c918267e13759e6e09a0c448d41482648554f7e62031fcef188cb80c8339eab17e031215b693e080c7f3d50f44e0320cedd60a780c4f07eaaa820855016617198217ff12a79d60853c25fcecb82154072ced12085ffcafc2a0821,0x68a7bab9da0a5a2fbd6f458296964a537320a5a5935975382969654af0e60a5a5952d638829,0x833a60a5960ae0da35ab0382b8300c516460ac8cb1f586b82a7b03a19c8e0a88e25a5ba782a7b608da97e0aa0c049d89f82b232d73203a0a9ec125d6c682a238a5f2d2a0a9ed860da0282a83506325620a60e1ebbf18829,0x0,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q0end15 : Prefix d4q0 d5q0 ar3 15 :=
  pushBatch wseg5q0end15 seg5q0end9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv5q0 : Expands d4q0 d5q0 ar3 := seg5q0end15
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert5q0 : Cert 5 0 d5q0 :=
  advance (by decide) (by decide) cert4q0 complete3 mv5q0
def wseg5q1end3 : List ℕ := [0x76479be66a009da3533c07802788c5f374600a0e1d0efa88026964e01b22005b18dee1778018259449496005b247c63158018287ba9b0e0060e1d0efa88016965114152005b18eb2b03801825975bac6005b2488aca18018287ebc13e0060e1dd393480169651a32b2005b18ed675b80182597eac26005b248ae8f98018287f4b29e0060e1df758c8016964e01b22001b18dee1778008259449496001b247c63158008287ba9b0e0020e1d0efa8800608048d3c600e05c3d9a76803837008b10200e0e1d0ed0f803608079fa0a00e05c49e407803837039d74600e0e1dd36a0803608082ec4600e05c4c2096803837042c98200e0e1df732f8035c37cec3de0e180d7cd48b8388126a0e8420e181ee916f8838816c51f1f60e20dad90e478384858c72b12011fcfcf73f7804833d625e2e0120e0c4d9f88045c37dc2c360e180d802ea18388126ae509a0e181eec710e838816c5f5a4e0e20dadc685d8384858b9c472011fcfcc1a4f804833d54f78e0120e0c180508045c38a0c4ce0e180db154c7838812772e9320e181f1d9734838816d23f2e60e20db0d8e838384858577862011fcfb3874b804833cf2ab7e0120e0a8ed4c804,0x13af66863980c76891c995e02de220bb82180b83831367e202dda2ce4f5b80b788a4b849602e0e14c02fc80b6c8dc135960220a0e2911380883831367e2021da2e6e27380b788aadd0f602e0e164961480b6c8df25bc60220a0eeda9f8088383448e12021b248ae8f98088287f4b29e0220e1df758c80883831367e2015da247265780a78882ee08602a0e0c4d9f880a76891c995e025e220bb82180983831367e2025b23704d6580782838a444e01e0e0c4d9f88076c8fddd9a601e0a169ba178078385300bf201e0e0c4d9f88036c9040260601e0a1824d2f807838592585201e0e0d1238480383877dd63200d2151728198067f3ad3453201a0ce3df4e08065c2f6e165e0ed80b64a92b83b811e403ac20ed81e72af86817816a78542e05e0da62a6d5817607a2d0a6605e05ab6a81e8178369ece7a205e0e0c4d9f88045c35c400d60ed80cfa23c983b812496253a0ed81ef9d88a817816c94f83e05e0dae9cfd9817608082f5ba05e05c4c22f3817837042d2f605e0e14c02fc8045c3688996e0ed80d2b49ef83b81255abdd20ed81f1eb529817816d286aba05e0db0eac788176080b41bea05e05c586c7f817837073f92605e0e1649614804,0x10f018ba1a816768b9711fa055e22aa564881583858de07e055da36e0b77815788cca75060560e1ebbf188156c903bae3204a0a1812f3a81283858de07e049da2e5c47e814788aa959220520e163781f8146c903bae320460a1812f3a81183858de07e045da36e0b77814788cca75060520e1ebbf188146c925cca160460a20976338118387aefc62045da2e5c47e813788aa9592204e0e163781f813607a24106e04205ab469a08108369e3edaa04182020bb11810817130825a0420dc10b260810838086f2d203d70be3574f841602db1eb8e10604797e068841485605363a0e5fcf1ef6c1839833aa069560e570e0472c58416036365966106049b8fbde841484fb83d220e5fcd8bb87b839833453703e0e570da1086683c6034a8afea0f204955917f83c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q1end3 : Prefix d4q1 d5q1 ar3 3 :=
  pushBatch wseg5q1end3 (beforeZero _ _ _) (by decide +kernel)
def wseg5q1end9 : List ℕ := [0x1a3d2d3e7b8217688b15f5e081e21f0e9a18208382a82de2081da22c57d781f7887c3a68607e0e0aa0b7881f768db82dde081e23329d418208387aefc62081b23557ee581b82831f0a4e06e0e0aa0b7881b6c8d55fb9606a0a0c7c29381a8382a82de2069da36e0b7781f788cca750607e0e1ebbf1881f6c925cca1606a0a209763381a8387aefc62069da22c557a81e7887c39d1207a0e0aa091b81e6c8d55f2220660a0c7c0368198382a8246e065b23557c8881782831f00da05e0e0aa091b8176c925cc0a20660a20973d68198387aef2ee0660e021bfc580e8382a3a24a011b24973028817828825cf5a05e0e1ebbcbb817838592456a011da22c57d781e7887c3a68607a0e0aa0b7881e6c8d55fb960660a0c7c2938198382a82de2065b23557ee581782831f0a4e05e0e0aa0b788176c925cca160660a20976338198387aefc620660e021c47f80e8382a3b532011b24973285817828825d8ce05e0e1ebbf188178385925852011da22c57d781d7887c3a6860760e0aa0b7881d607bb1c52a06205b17d6cf818836b71a26606182020bd6e8188171308bce0620dc10b4bd8188380b838e2035da22c57d781c7887c3a6860720e0aa0b7881c,0x5bf382993a099da361c1eb825788c994ed60960e1df758c825768d8707ae091e232653b582483877dd632091da36e0b77824788cca75060920e1ebbf1882469651a32b20bdb18ed675b82f82597eac260bdb248ae8f98238287f4b29e08e0e1df758c82369651a293e09db18ed64fe82782597ea2b209db248ae69c8228287f4a92a08a0e1df732f822546c56cc76046015fa3a7981183568454a204551b3a8fbc81180587c5c620460d5c5f1c781169651a32b209db18ed675b82782597eac2609db248ae8f98228287f4b29e08a0e1df758c822546c56df5e046015fa3f33811835684678a04551b3a947681180587c6f4a0460d5c5f6818115c3811cb1610980d8d96598428126e3ef7a10981ef9d8c683a816c94f92e0ea0dae9d01583a5c38a53d7e10980db272f384281277761e210981f1eb56083a816d286b960ea0db0eacaf83a,0x43c062e86a0b90f5e77ae982e694ddf2f760b5e1d5792e682a837042d2f60a9e232653b582a83877dd6320a9a5384156982d78758f71ca0aa0dc1cfe4982a788cca75060aa0e1ebbf1882a50b2795b320ad1f53518128287ebb4b05160a1200d299b08287ee9c10b8e0a1b17643649856,0x1acb5d43308336b44b00ffe0cde1c30ae3e83278755e4b9a0c20dc10b4bd830788c994ed60c20e1df758c8307871562b620c9e1d63dc72830837073f9260c1e23329d418308387aefc620c1e232653b582f83877dd6320be0dc10b4bd82383877dd63208d385460b9f8314482d9aa960b1b18ed64fe82982597ea2b20a5b248ae69c8298287f4a92a0a582020bb11814817130825a0520dc10b26081183877dccbe0458202d049d814817161a88a0520dc1cfbec8118387aef2ee045120b66f5f82c6c63b59d6e0a60965fab098296c922ba3e60a60a1fd2ca7829608082f5ba05205c4c22f3814837042d2f60460e1df758c8116080b41bea05205c586c7f814837073f9260460e1ebbf1881168ddb006ee11980d8d965983f8126e3ef7a0fd81ef9d8c683f816c94f92e0fda378494d38466036c9cbce0fe049ddd87883f607c7ad5820fe05b4a1ae583f,0x68a6b43d860dda2f7bd03083743315cc9560d9b18ed675b83482597eac260d1b248ae8f98348287f4b29e0d1e1d63dc72835788cca6b920b5b18f9ae8a82a8259afc8e20a9b2497302882a828825cf5a0a9e23329d4182d6c63e6c39e0aa0966bf49582a6c925cca160aa0a209763382a,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q1end9 : Prefix d4q1 d5q1 ar3 9 :=
  pushBatch wseg5q1end9 seg5q1end3 (by decide +kernel)
def wseg5q1end17 : List ℕ := [0x5db048656212577d70f44e848788aadd1d210e0e164964b8435df7e0746e121e23329d418438387aefc6210da3ffb2fc8847788cca750610a0e1ebbf18842788aadd1d21020e164964b840838592592e0e9e23329d418408387aefc621020e1ebbf1883a4374c33522119e22ab747483f838592592e0fde23329d4183f8387aefc620fd06ffcb570845788cca6b921060e1ebbcbb8416c8b39449e0fa0a04094d583e83808b76ea0e5b235579f483e82831ef68a0fa0e0aa06878396c92583e7e0f20a208534d83c41bff2f21e115e23329d418418387aefc62105b22ce55e183e828102663e0fa0e022e2748396c8d55faba0fa0a0c7c25c83e8382a82d060e5b2496145983c828821601e0f138e9e5da5844481cd7cb160f5fc0d39bf883d48254a57e60f5fc2f03f2c83d,0x16d7ba1ed18525c2c7671b2145e21f0e9a184f8382a82de213dad348a7338505c36840eb2145e23329d4184f8387aefc6213db22cd382384c8280fdef461320e021c4b684a6c8d5183c212e0a0c6a49e84b6b4132725e141b241009b884b828609359a12d47295d1e18557887c392c213a0e0aa068784e6c8b39449e1020a04094d584083808b76ea0e9b235579f483f82831ef68a0fdb24960f9f8408288214d361020e1ea9c3283a6c925cb6520fe0a209714283f51ca5763e2155e21f0e96a84e8382a82d06139b22ce55e1840828102663e1020e022e27483a6c8d55faba0fe0a0c7c25c83f6c925851661020a20858078408387aa83b20e9b2497324e83f828825d7f20fd47295d9668557887c3a68613a0e0aa0b7884e6c8b3958621020a04099c684083808b8aae0e9b23557ee583f82831f0a4e0fdb2496149084082882160fa1020e1eaa12383a6c925cca160fe0a209763383f,0x5c2c7ae98615180aa7ddf58545c2e978cba15180b2f06c28545c38a0b1e615180db1500d8545f4a3dd976151f6ee1faf184d7ebb110f5a1357d4ac19918547dbda48efa135faf4b6ca384d5c38a529ba15180db26e028545f4a42514a151f6ee318e684d7ebb15872e1357d4ad37868547dbda906ce135faf4c8a9884d659d41c1fe14d9a732b9648536c8b39449e14df6ee313f581c7ebb15736a071b235579f48537dbda8f30a071faf4c85a781c6c92583e7e14df70aad26d81c7ec2346d4a0720e021bfc581c8382a3a24a071b24972d948537dc2afc18a071fb08e394781c83808b76ea0720e0aa068781c659d41d4e614d9a732be1e8536c8b39578614df6ee318af81c7ebb158652071b23557eae8537dbda905f2071faf4c8a6181c6c9258516614df70aad72781c7ec23480320720e021c47f81c8382a3b532071b2497324e8537dc2afd472071fb08e3e0181c83808b89d20720e0aa0b4181c659d41d5c214d9a732be558536c8b39586214df6ee318e681c7ebb15872e071b23557ee58537dbda906ce071faf4c8a9881c6c9258524214df70aad75e81c7ec234810e0720e021c4b681c8382a3b60e071b249732858537dc2afd54e071fb08e3e3881c83808b8aae0720e0aa0b7881c,0x344e9e56a615ce1330b93d8573452d79d0e15ce143f0ad7857345d11e85615ce16cd9da9857345d1ad7fe15ce16cfd99385771accdd732159cab15beb185671accde0a6159cab15c10e856,0x49d1428b4e1652b432ebb885949d57bd1b61652b5413d528590c89a86c46160421f33ea5858584c63cda215d652fb3c4d857584c63d71615d652fb3eaa857584c63d8ce15d652fb3f18857,0x0,0x5dd345a5de1853978110938607887c3a67217a0e0aa0b7385e7648070f8a17d39b1df51d860788cca750617a0e1ebbf1885e6c8b34e07a1720a03f7bcc85c83808712c6169b235460eb85b82831a926616dd8f05b93785f6c904026e216e0a1824d6685b8240582be61891f5aed9d685d7ebd320c26175518d1f76a82a804ed9fb1a0a951b3a8fbc82a80587c5c620aa09016089c86247d6bb83b6175faf4c8a2085d546347f0920aa013b6838082a546cea51da0aa0161f1bd282a4e6056f5be15d39b1f2faa857,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q1end17 : Prefix d4q1 d5q1 ar3 17 :=
  pushBatch wseg5q1end17 seg5q1end9 (by decide +kernel)
def wseg5q1end28 : List ℕ := [0x74120c351a191d4465562b8647416457b82191d4573a7c5864,0x0,0x5b615990d61a16e9c6008186878758af9f619a0dc1be054866695ba8d7ce19de1c2343fc869607c765dae19605b48fcf0865785944a53a1a580db272f386581277761e2195a2e99b06a8636036c5403617a049dcb59285e607c7ac1be17a05b4a15f485e831d44fe261692104715f685b7f2792fca616da2e99b9de8636036c5531e17a049dcba4c85e607c7ad4a617a05b4a1aae85e831d451a82169210471d0d85b7f2793190216da2e99ba838636036c553fa17a049dcba8385e607c7ad58217a05b4a1ae585e831d451c3a169210471d7b85b7f27931aba16d4129a13e2858,0x1a56630d2686a6c58279f561a9a56ea35f386a6c5a44428a1a936990387686950a4dc4c961a54d90725ce8698025d19b1a19604956afab865536a7280d61a6009fb8f9386581277761e21950647c3e3c85f44908c63ae17d1c747585c85f803d0c8a9216e08f07b46e85b4723734b0e17e01051743e85b824058182216d4dad11e0a8354191f1026617d124231b4885f471d1d6ae617e00f43275e85b823c1ee4a216d1c8dcd52085f804145e3e216e090160ac285b536b448b120d50647c410785f44908c6eda17d1c7475b2785f803d0c9e5616e08f07b95f85b472373563a17e01051792f85b8240582be616d4dad122fb835,0x6b90b7034e1adb241009b886b6b92d3a6821adb2497328586b,0x8387aefc621b20a209763386c8387aefc621ae0a209763386b828825d7f21920e1ebbee1864828825c50a1920e1ebba27864828825c42e1920e1ebb9f0864,0x0,0x0,0x20e1ebb78986e835063fea61ba0146ecb1b86e7dbda48efa1b5fc0dda21086f7f3ac167c21be0ce3df55886f41d9e2665a1b11f5c9a8d386c484120cfae1b107678a0ad86c47d726bfaa1b1210483b0286c41d9e2846e1b11f5c9b05886c484120edc21b107678a12086c47d726c1761b1210483b7586c,0x78557f775e1be0d418ffae86f783e4474221be0ce4a3edf86f78554e51421be0d40cb62786f783e134e061be0ce3df55886f,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q1end28 : Prefix d4q1 d5q1 ar3 28 :=
  pushBatch wseg5q1end28 seg5q1end17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv5q1 : Expands d4q1 d5q1 ar3 := seg5q1end28
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert5q1 : Cert 5 1 d5q1 :=
  advance (by decide) (by decide) cert4q1 complete3 mv5q1
def wseg6q0end6 : List ℕ := [0x20d5c599e380083858c6e060020e1ea444e800,0x764765125201dda3458701807788c28632e01e0e1c33aa28076964a9470a019b18d12c7180682590dc07e019b246eae0f806828783c6f601a0e1c33aa280669650c633a019b18e9f37d806825970dcae019b2487751b8068287e6e32601a0e1dc01ae8066964e3c4ca019b18dfcbe18068259483e3e019b247d4d7f8068287be44b601a0e1d1da12806241c7b484200defce7e0c880382f05f7c2e00e0def063e5803696546e0fa019b18f892ed8068259ab5a6e019b2496148b80682882160e601a0e1eaa11e806241b86c1aa00defcaabf2280382ef6af59600e0deb3423f8036964a9470a015b18d12c7180582590dc07e015b246eae0f805828783c6f60160e1c33aa28056080120a1200a05c2fe809802836fd1e74e00a0e1c33aa2802608075264200a05c48af15802837035037e00a0e1dc01ae80260804c87d200a05c3e877980283700c650e00a0e1d1da1280283875f0c7a0058202be90080281715d3a1600a0dc1be04f8028387aa847a00a0e19aa1788016964a9470a011b18d12c7180482590dc07e011b246eae0f804828783c6f60120e1c33aa28046964a4cf4a011b18d00e8180482590948be011b246d901f80482877f4f360120e1c21cb2804,0x7646e9af3602dda326ae3a80b788bad001202e0e1a461db80b69642de3ee029b18b253aa80a8258925d62029b244fd54880a82870863da02a0e1a461db80a69645f72e2029b18beb76780a8258c3ec56029b245c390580a828739f2ce02a0e1b0c59880a6964a2df6e029b18cf928a80a82590758e2029b246d142880a82877d5f5a02a0e1c1a0bb80a607fc835ea02205c1d72ff808836f8813260220e1b0c5988086964d46e62029b18dbf64780a825938e7d6029b247977e580a8287aeee4e02a0e1ce047880a607f96a6f602205c110f42808836f5684320220e1a461db8086964a4ce6e029b18d00e4a80a82590947e2029b246d8fe880a82877f4e5a02a0e1c21c7b80a607fc92d6a02205c1db0df808836f890aa60220e1b103788086080b3246a02205c582e9f80883707301a60220e1eb81388086964d65d62029b18dc720780a82593ad6d6029b2479f3a580a8287b0dd4e02a0e1ce803880a607f979e7602205c114d22808836f577bb20220e1a49fbb808608081957602205c4bcae280883704172b20220e1df1d7b80869642de3ee025b18b253aa8098258925d62025b244fd54880982870863da0260e1a461db809,0x5f3ec7612a035da36169da80c788c97ee920320e1df1d7b80c4efe3a06722414fef9ee158907fe779d5c62413bfb415ab89053fc7e0892241ffa0409808904f0ac7ac5a1b15021d578f86c7ff4077bae1b15193d575d8628050877ae618a0d3c8b9688624f0b8d18321b15024eb28586c7ff4cce7861b15198779cd8628051b004a618a0d412dbd88624f0ac9343a1b15021db98786c7ff409038e1b15193d7b758628050880b4618a0d3c8dd808624f0b8f6e521b15024f480d86c7ff4cf3da61b151987d1758628051b1634618a0d41333808624f0b6a4f6e1555024600548557ff4aa1ec21555198103908528051962bb214a0d40c659b852,0x510d1f317e04144ee54dfd8105046ca51de03db18ed0f4a80e82597d4be2039b248a90e880e8287f3525a03a0ce35d305892,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end6 : Prefix d5q0 d6q0 ar3 6 :=
  pushBatch wseg6q0end6 (beforeZero _ _ _) (by decide +kernel)
def wseg6q0end9 : List ℕ := [0x68f4611572075da2e5c4b081c788aa959ea0720e163785181c768db82dde071e23329d4181c8387aefc62071b240eebbe818828604bdb20620e1637851818768b9712c206de22aa567a81b83858de14606db240eebbe816828604bdb205a0e1637851816768db82dde06de23329d4181b8387aefc6206db24973285816828825d8ce05a0e1ebbf18816241a5e9bae051efc60b5a381482ee42cf9a051da2e5c4b081a788aa959ea06a0e163785181a54661d74d604e0146be49181383504afd0204d51b1df5a0813805809f3f204e0d5a957ab8138382fa49e2021da2e5c4b0819788aa959ea0660e16378518196c903baefa0560a1812f6c81583858de146055b24973285815828825d8ce0560e1ebbf1881583858de146045b240eebbe813828604bdb204e0e163785181383832cd812021b24973285813828825d8ce04e0e1ebbf1881383877c75ee02151ab0d31781280565569ce04a0d53c3522812695ef0f75e09db1763188682782535570d209d51b1e8dbc81780580c546205e0d5a9efc781769654b58e209db18f9b0e78278259afd25609d5198d8b2e8178051c84a2a05e0d418ed39817,0x5e04f9d88e095da36dcd97824788cc97d860920e1eb8138824768db7365e08de23325f618238387ae04e208db2496f4a5821828824e14e0860e1eb813882169645f72e20c1b18beb7678308258c3ec560c1b245c3905826828739f2ce09a0e1b0c598826768db7365e089e23325f618228387ae04e20898200f4c5a81e8170eac77e07a0dbff43a981e69654a61620bdb18f9730782f8259aedad60bdb2496f4a5820828824e14e0820e1eb8138820768db82dde089e23329d418228387aefc620898200fc81a81e8170ecb67e07a0dbffbf6981e69654b58e20bdb18f9b0e782f8259afd2560bdb24973285820828825d8ce0820e1ebbf18820,0x1a407ec0c782e695ee7100e0b970d3f347e82d7874a38bca0aa0dbe204c982a788bde8f060aa0e1b0c59882a5dfbb5db7e0b1e1d28e2f2829836f8813260a5e22f7a3c18298386c316620a570da1e8b282d787518874a0aa0dbff43a982a788c538a860aa0e1ce047882a788bde8f060a20e1b0c598828833795b28e07e0d3b42d7281f788bde8f0609e0e1b0c5988278337c6d8aa05e0d3c076f98175dfb851d5e0b1e1d4621d2829836ffd0ea60a5e2314e2a182983873811e20a5e2314e2a182783873811e209e0ce02c582817834f46194605d70da2269282d78751a764a0aa0dbffbf6982a788c5579860aa0e1ce803882a788bdf86860a20e1b1037882883379808ae07e0d3b4c2fa81f788bdf868609e0e1b103788278337c92eca05e0d3c10c81817788cc97d860a20e1eb8138828833927b94e07e0d418af2281f838691876e025e23325f618278387ae04e209e0ce4a0852817835063248605d77ee05cbb82c78751a764a0a60dbffbf69829788c5579860a60e1ce8038829788c55798609e0e1ce803882783380dfc8a05e0d3d23ff1817788cca750609e0e1ebbf18827833928b1aa05e0d418ed39817]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end9 : Prefix d5q0 d6q0 ar3 9 :=
  pushBatch wseg6q0end9 seg6q0end6 (by decide +kernel)
def wseg6q0end19 : List ℕ := [0x6b438dfe060ddacb14beb283768f52581460d9e1d469d92833836ffefda60cde23155e6183383873a00e20cd3aed0696a8356c62fbd51e0ca0963138f58326c9171db960ca0a1ceba9383268f6b531e60d9e1d63dc72833837073f9260cde23329d418338387aefc620cde23155e6183083873a00e20c20dbffbf6982683873a00e20993af3935628356c63e5cc1e0ca0966bb6b58326c925bd2960ca0a20938538324369edb8020d1e1d469d92831836ffefda60c5e23155e6183183873a00e20c5e23155e6182f83873a00e20be0dbffbf6982083873a00e2081e23329d4182f8387aefc620be0dc1cfe498208387aefc6208139365cf44889,0x208f07b95f83b825359e8ba0ed3aec41fac83a6c62fbd51e0e20963138f58386c9171db960e20a1ceba938384ebce46cb20e9b18f973078388259aedad60e1b2496f4a5838828824e14e0e139928461e839,0x0,0x8320d9024e1020d9a37030840477f80af220f9f997dd4fb83e768b9b8aaa25d44347eb4f83f6c4a8932060f609014902f83d6c903baefa0f60a1812f6c83d82aca044320f08e5c23aa38937b6e2d256e24cd12a89973891768b9b8aaa20cd241606f0891762eae863a20d3b2f979e1881,0x682ecb42ce105acb59ab628416835212c6a105accef25c9841,0x768db82dde109e23329d41842742f9c3f12105d8baba18e841742f8ed75a105d8ba847a0841,0x0,0x0,0x177e5fb4538484ef6ee29de11d4fd26f6f08477fe02df93211dda36169da846788c97ee9211a0e1df1d7b8465459fa75821120116324bc844834427fdae111da36db361846788cc914ae11a0e1eb6702846545a8de7d61120118801518448344bb70021113c00e1f1584553fde62e3a115ffa5e12ea845546344c7fa10e013b5b95a843834d72502610d518f60e93843804f6a57be10e0d381709e8434f00394fbe1154ff79c0688457fe9791f12115518d166d8843804ed7b8d210e0d35cc8e38435463d90db610e013dacac9843834e0695e210d3c00e810d84553fde7b61a115ffa5e74e28455463464fda10e013b61b52843834d73d80610d518f6708b843804f6bdf9e10e0d381d2968434f003ba5de1154ff7a55f08457fe97b7532115518d1fc60843804eda0ef210e0d35d5e6b8435463db63d610e013db6051843834e08ec0210d3c2e6dd62886540949276e219ffd36d137886,0x5df97d5e0e139da350cc6084d788c5578aa1360e1ce800184d768d433182131e23155e2a84c83873a000613151678089284b8045723fba12e0d1036a9d84b768ccd3e8213de22f7e16a84f8386c40d0613dda36e0b7784c788cca75061320e1ebbf1884c545a8abd7212e0118736b884b8344b8459e12db2479f36e84a8287b0dc7212a0e1ce800184a837653201a125b245c5caf85082873a81761420e1b0e942850768db7365e13de23325f6184f8387ae04e213db248aab1e8508287f3bb321420e1df37b185024154fabee161efb1cf9b385882e933dfda1613bfee024d85453fd65bb1a151ffa3df62285454632ff8b6082013b08589820834d5d80e2081518e6b326851804f2cea0a1460d37215318514f003ba5de1514ff7a55f08547fe97b7532151518d1fc60851804eda0ef21460d35d5e6b8515463e4537e082013dd9c3b820834e11dbaa081a593597218876c6371c74221e0964eb57e887]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end19 : Prefix d5q0 d6q0 ar3 19 :=
  pushBatch wseg6q0end19 seg6q0end9 (by decide +kernel)
def wseg6q0end25 : List ℕ := [0x43268cbd4215d0ec7c50c985778758e11721560dc1ca633855693b93abee159e1d573ad585383704172b214de232615da85383877cdec614e0dc105cac852693c58445e159e1d63845c85383707298ce14de23325f618538387ae04e214e0dc1ca63385250ff55696e1e94289a22b387a50ff56dcae1e94289a7f8387a,0x176e9df17e8615e5c78e29e185e091bc02785c831f5387fa1717924f2a0786178246f009e1760c7d4e1fe85d78532464a617a0d3823b0085e831f5387fa1403c7c439e38606bdafc282616e074314db785b5e0507cfca185e091bc02785e831f5387fa179e14c9192985d834e08ec021760d3823b0085078751a764a1720dbffbf6985c836ffefda61420e1ebbf188506c62fb6d2216e096311ef685b82e933b69a1603b6a3848e8606c2130ccca16e085be76e085b6c922aac7a16e0a1fceecc85b832f76faae1608e6a745a885a7b71c15182169446c0311585f78246f009e1660c7d4e1fe85978532464a61660d3823b00859830378115e079e1d469d92859836ffefda61660c7d4e1fe843834e08ec021454ee559be58327fa4e88d060c9e23329d418598387aefc621660c7d4e1fe851834e08ec0210e0dbf35bac81e5445e6b75e0ca00c5e35338324ee19af8be22d3ace40b9388b,0x5df97d5e0e1a57724ba20386978751a756e19e0dbffbf32867694cf3d90e1a1e1d469d5b864836ffefcca191e1d469d5b866836ffefcca19a0dbffbf32862524dcbaf9e1f1e1d29209b86a836f8909ca1a9a5946349b868788cca750619a0e1ebbf18866788cca75061920e1ebbf188648387aefc6218981a16e8ee86381590939ce18d47604038987c788cc97d861aa0e1eb813886a435bafc3661ed4f98aadf78657fd1bcd54e1950f406c47387b53fde957c2195ffa5edd4c865,0x783d57b3ee1c93b49241118718218b049661c1e232653ba86d83877dd6461b54f68f793986b7fc5d002561ae086385be0870788cca75061b60e1ebbf1886d53db027d561adff1a526b186b50ff55696e1bde23329d4186c8387aefc621b1b248aab1e8648287f3bb321920e1df37b18626c925bd2961920a20938538648387ae04e21893af39352b87d696519c9ee1b8efc22b2638657dd1e5f5b6194efc53d87f8657dd2aa8e26195e07551f3187a,0x19fd2a43be8790f13c7458a1e17981dd0d7877788cc97d861d60e1eb813887523895ac4de1cded81fbfef873693c58445e1d9a37689873880788cc97d861d20e1eb81388743be624e5f61adf71e0048786b60800ba35219a05c2e4e59866836fcb808e18981ff1f37b86a81707564021a93b4bbc94187e53fde701a21a9ffa5e47c486a68dda5484e201e23329d418748387aefc621d0ef989c9dd86b7dc782539e1ad820037e5c8668170bb8f8619a0dbf375ab862607fc92c8e1aa05c1db0a886a6c925bd29614e0a209385385383707298ce1493b4bca6f987e53fde957c21a9ffa5edd4c86a,0xf6e20ea1f87c3eb80ccc121f16159d6ef287f5955fedf5e1fd9f1c97bcf87e7ee9c12b821a9ffa5293c586a5856a6e1e61fd6558c015e87f67c757155a1f9fba7c946786a7fe97b75321a9919e7d1b687e6567286a6e1f96edb70ce487d43de5c2e621f20a1fd2cac86a83877dd6461a90f7a3551f87c828825d8ce1aa0e1ebbf1886a696519c9ee1edb18ed4d2a87b3b39a702821e99afd1df2d87b7ee9c12b82195ffa5293c586566bfdaef0a1edfba7c94678657fe97b7532194deb81612687a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end25 : Prefix d5q0 d6q0 ar3 25 :=
  pushBatch wseg6q0end25 seg6q0end19 (by decide +kernel)
def wseg6q0end38 : List ℕ := [0x512dc2fbd620d50b1799a4883750a49c526209d02b02864882750aac115e209d02c8bb728826469f1ee4220595a5ec475881,0x5c28a70772215809b2e5708854025e21f8e2110495ad0c8884511b62190e2094c69d180d882511b63108e2094c69d55ed882,0x8017bee226216045d2016e8858017f00842216045de4af58858117792bd620e005fc0210883811779a79620e005fc2100883,0x0,0x64b69bc50623d93f1333ae88f6491bf300623db18b26da988d82c88b600a221b244fef4788d82dfc6634622192494a89688f6c62fadcc22360b22f21898886c9170e33a2360b7fde25888880e5cd8622239411f46b1d88c830166e7aa21d417c32bec88c8318a1eae621d4493f4a9d88c83870683ca21d4494b942488c838737a9e621d674bcaa3888b59ea2dac1e22d665c30db088b59973d5cde22e039743a1888e5047d107762320c05a4f72887505f0c0ab22320c62910418875124fc85762320e1c2367a88751252dab922320e1ce80018875a060d31a222a0d418af2288682362f3fe2225674bbbf9c88b59ea2a01ae22d665c2231488b599739b26e22e08d8ca5f4889,0x1bdcf4aa860ac7371f738682b0fcb4bfc5a0ac432b547fb82b1bdd25d0a20ac7372bbd0d82b0fcb7d22760ac432c1918282b1bdda423c60ac7374b51d682b0fcbfb759a0ac432e1264b82b22d9b233aa0ad8c06b089782b620222feca0ac5b202615f82b22d9e359c60ad8c077521e82b62025424e60ac5b20eaae682b1bdda48bc20ac7374b6bd582b0fcbfbdd960ac432e1404a82b22d9b29ba60ad8c06b229682b62022366c60ac5b2027b5e82b22d9e3c1c20ad8c0776c1d82b6202548ce20ac5b20ec4e582b1bde07e1860ac73764414682b0fcc5f335a0ac432fa15bb82b22d93f79aa0ad8c04e5a1782b6201b044ca0ac5b1e5b2df82b22d9709fc60ad8c05aa39e82b6201e16ae60ac5b1f1fc6682b22dac56aaa0ad8c0afd65782b62033635ca0ac5b2472f1f82b6964a3476a0ada59351b6182b22dac5d2a60ad8c0aff05682b6203369dc60ac5b247491e82b6964a2df6e0ada5935016282b1bde07e2620ac73764417d82b0fcc5f34360ac432fa15f282b22d93f7a860ad8c04e5a4e82b6201b045a60ac5b1e5b31682b22d970a0a20ad8c05aa3d582b6201e16bc20ac5b1f1fc9d82b22dac56b860ad8c0afd68e82b62033636a60ac5b2472f5682b6964a348460ada59351b9882b22dac5d3820ad8c0aff08d82b6203369ea20ac5b247495582b6964a2e04a0ada5935019982b,0x0,0x176b35730e892788c994eea245da361c1b9891788cca7506245da36e0b40891788c55118a245da350b2618915a78659aaa21169e31f9b8884788c557986245da350cc608915a7866d29e21169e3247b5884,0x3fcacdba2225de1d5778ec8957576c1e8962560564268a98937e7c89675a251e1d63c2738957576f30eb22560564eb2308937e7c58413e251a536640ca89181ff18de5a2590fc59b1c688243f197ed36209f803c3b728966b4cada0722451bc019b2988246f03792c220a07fc63796881,0x0,0x0,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end38 : Prefix d5q0 d6q0 ar3 38 :=
  pushBatch wseg6q0end38 seg6q0end25 (by decide +kernel)
def wseg6q0end44 : List ℕ := [0x5daca50c6226938b445a8d8965e5285ac9a269e058fb23d89983112350522653c28f3ae98965e532b664e269e05abb9338998311936c2a265e202a4527899837b8d9bfa2660ab2bbfff8984f0b9bde6225938aa97edc8964efe9a5b122593bffaaba6896,0x0,0x68a7892bc2271a2fb10bbf89c83013816be26e0c61cc67e89b8300f3d94a26e0c60bb72189b,0x0,0x194a0987ca10468cae4986841733f36f62a271e0f90e6b289c2230bdd1e6105d7aff0b0f89c788c994eea271da350b29389c22e475bfe6104879b63a5d841,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end44 : Prefix d5q0 d6q0 ar3 44 :=
  pushBatch wseg6q0end44 seg6q0end38 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv6q0 : Expands d5q0 d6q0 ar3 := seg6q0end44
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert6q0 : Cert 6 0 d6q0 :=
  advance (by decide) (by decide) cert5q0 complete3 mv6q0
def wseg6q1end6 : List ℕ := [0x20e1df732f803837042c98200db176313639ae,0x1a40100646807695d2c260a01d708284a3e8066c637ffe8e0120965243518046c91f605060120a1efc4ef8045c2165c192019b18f892bb8048259ab59a6011b24961459804828821601e0120e1ea9e5880583706f7626009b18ed675b80182597eac26005b248ae8f98018287f4b29e0060e1ea9e589146035f3522e43e049a83a1090f607ba45be243e05b147c7d90f788c63aff644980d8d965990d8126e3ef7a43581ef9d8c690d816c94f92e435e23317f159126036c9cbce436049ddd87890d607c7ad58243605b4a1ae590d,0x0,0x5e05c6a03a035da361c1eb80c788c994ed60320e1df758c80c768d8707ae02de232653b580b83877dd63202db248ae8f98098287f4b29e0260e1df758c809768db82dde02de23329d4180b8387aefc6202db24973285809828825d8ce0260e1ebbf18809768d8707ae029e232653b580a83877dd63202970df3a9e090e6035f335d243a049a832f990e607ba43f8642a05b14756690a836b641cc242970bdb8597931602d92a4ae4c6047900eb093148560e1b7e1b1fcf21301286c833aa94e9a1b1215b4ad0586c7f3d4958e21b20cedb79cc86c5c3811cb1645580d8d96599158126e3ef7a45581ef9d88a86b816c94f83e1ae0dae9cfd986b5c38a53d7e45580db272f391581277761e245581f1eb52986b816d286aba1ae0db0eac7886b,0x147eb6b3af81a768b9b89ce065e22ab743d8198385925852065da36e0b77819788cca75060660e1ebbf18819768b9b89ce061e22ab743d8188385925852061b2410098181382860934be04e0e16496148136c925cca1604e0a20976338138387aefc6204dda2e6e273817788aadd0f605e0e1649614817768b9b89ce059e22ab743d8168385925852059b2410098181282860934be04a0e16496148126c925cca1604a0a20976338128387aefc62049b2410098181182860934be0460e164961481183808b7f820220e0aa091b8086c9040260603e0a1824d2f80f838592585203dda2e6e273815788aadd0f60560e16496148156077787d0a00205a0984c78008367385a46001b2410098181082860934be0420e16496148108384f17d92039da36e0b77815788cca75060560e1ebbf18815607bb1c52a00205b17d6cf800836b71a266001b24973285810828825d8ce0420e1ebbf188108380b838e2039da2e6e273814788aadd0f60520e1649614814,0x5df2c5fd1e081da247265781f78882ee08607e0e0c4d9f881f768b393d6e07de2292e12581f8385300bf207dda2e6e27381f788aadd0f607e0e164961481f76891c995e079e220bb82181e83831367e2079da247265781d78882ee0860760e0c4d9f881d6c8dc135960720a0e2911381c83831367e2071b23f7766981c8285a6e85e0720e14c02fc81c6c904026060720a1824d2f81c838592585207170bdb8597932602d92a4ae4ca047900eb09326079cabe1a1b605a9e150b86d83698a9b561b581e8b429986d816adaa07a1b60da7b39e886d5c35c400d64c980cfa23c9932812496253a4c981ef9d88a86d816c94f83e1b60dae9cfd986d608082f5ba1b605c4c22f386d837042d2f61b570da2265b9326034ad27be4ca04956af74932607c7ad4a61b605b4a1aae86d836c3ab1e21b58202d06fa86d817161b1fe1b60dc1cfe4986d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end6 : Prefix d5q1 d6q1 ar3 6 :=
  pushBatch wseg6q1end6 (beforeZero _ _ _) (by decide +kernel)
def wseg6q1end13 : List ℕ := [0x1a1faafbc2823693884548a08de0f84d3098218338f7d382085a4f2f672a82378402ff0360860cec51de4821786ea609960860da62a43c8218338f7d38206da4f608d5a8237840923c960860ceddb0fc821786f0855f60860da7b3754821833928f9b206de1d579089821837042c9820860cf58907481b83831367e206c68969e3f782244f77b9a624d180595e0d2870810705195e1c1806a432a3870810b3e60a21c20ce3df4e080f601b243d0a1c2042f474c7870833928f9b203e0cf58907480f4525f1bd364d180b64a3fe870811e40260e1c18181079ca8708150ef7d3e1c20d40cb80c80f6060d559a61c205460bbee870835064066203e0e0c4d9f880f451729435a4d180cfa1ed387081249611621c181897a2ce87081530c214e1c20d51b0a1480f606947e90a1c20567d5fc78708356b9f29203e0e14c02fc80f451664aaae4d180d2b44fe87081255aaa0e1c1818c8c8f98708153d0b9fa1c20d53fe6b880f6069790f3a1c205689a95387083571c3ef203e0e164961480f,0x177b64bff082c43b1d0710a0ade22ab743d82883859258520a10f1348cf882b788cca75060a20e1ebbf18828788aadd0f609a0e16496148268385925852091a5384130c82a788aadd0f60960e1649614825788cca75060960e1ebbf1882550c081a87e5e12073ff86a91a7f03768676469209e3c4d991a7f0e05b8324693abb466af939602dc3cade4820479c583c9204ebd9a18e64e580d8d96599208126e3ef7a4817017c590a9356034a89c2625a049558c8e896,0x16da146b008335b682085d20c9e232653b583083877dd6320c1a5129ffb88316c8fddd9a60b60a169ba1782d69459dbdaa0c5b2410098182d82860934be0b577416253b834788c994ed60ba0e1df758c82e6c8dc1359609a0a0e2911382683831367e2091b248ae8f98258287f4b29e095b24973285825828825d8ce0954757be21f93c602d92a4ae4ce047900eb093350a505adb64e980d8d96599228126e3ef7a48942966481193a6036c9cbce48a049ddd878922,0x3072abcd160d8c5c8d3c2a83630817442a60d8c603f598e8363081d68ea20d8c6057ec8d836,0x69434ff36a0e1ad0988ea4838694ddf26020e1ad33c5b4a8386b92a280520de0a0e2911382f83831367e20bda5384130c8386b4d22935a0e1ae4b4e9a08378283bb6a7e0be0e0d1238482f6b90b702720de0a1fd2ca782f83877dd6320be0e0c4d9f881e55edf05eea0d55bb5e609f83540257b506a0a60a0e2911382783831367e209d00b7b77858298285a6e85e09e0e14c02fc82783831367e202900b4a514682982860934be09e0e16496148278383448e1202a0e1df758c80a511b6304724dd4c69d52e6937510c33d51220605a9e150b87783698a9b561dd4434a64f1881816adaa07a1de0da7b39e88775125f2370a4dd4c9411f8c93750ff8800fe20605b253e0f877836ba73f661dd442c33c5b8818171308bce1de0dc10b4bd877512685a9724dd4c965fc2693750ff56daf620605b4a1aae877836c3ab1e21dd44279832c881817161b1fe1de0dc1cfe49877,0x6462dea5820e595899f2458396460c1fede0e595812c89c8390c928d8dd20d84242c8708836,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end13 : Prefix d5q1 d6q1 ar3 13 :=
  pushBatch wseg6q1end13 seg6q1end6 (by decide +kernel)
def wseg6q1end18 : List ℕ := [0x1a3d2d3e7b83f7686c16a5e0f9e2174ec6183e8380b838e20f9da2c0e81b83e788a15e7960fa0e13e9bbc83e768944d19e0f9e2215c63183e83833ba0220f9b23ea0f2983b8285714b5e0ee0e13e9bbc83b768d8707ae0f9e232653b583e83877dd6320f9b22d981a583b82812f154e0ee0e02e0e3883b7686c160ea0f5e2174ea0483d8380b82f6e0f5b22d97f4883a82812f0bda0ea0e02e0bdb83a6c8fa833320ea0a15c507a83a8384fa657e0e9b237a591883a8283b2731a0ea0e0cee5ab83a8384fa657e039b248ae69c83a8287f4a92a0ea0e1df732f83a8380b82f6e039da1b05a9783d7885d3b1860f60e02e0e3883d6c8b6606960ea0a04bc55383a8380b838e20e9b23ea0f2983a8285714b5e0ea0e13e9bbc83a6c8de96dd60ea0a0ec9f2383a83833ba0220ea0e13e9bbc80e6c922ba3e60ea0a1fd2ca783a83877dd6320ea0e02e0e3880e7686c16a5e0f1e2174ec6183c8380b838e20f1da1a4111583c7885a28b7e0f20e021c4b683c,0x1a3d2d3e7b846768690437a115e2168a2a884583808711fe115da22c57d78457887c3a6861160e0aa0b78845768b9711fa115e22aa564884583858de07e115b240eeb8c841828604bcea1060e163781f841768db82dde115e23329d418458387aefc62115b22cd37ec8418280fdee6a1060e021c47f841768690437a111e2168a2a884483808711fe111b22cd355886a8280fde41a1aa0e021c1eb86a6c8d55f2221aa0a0c7c03686a8382a8246e1a9b240ee8f886a828604b29a1aa0e163758b86a6c925cc0a21aa0a20973d686a8387aef2ee1a9da1a410de8437885a28aa210e0e021c47f8436c8b34dfb21020a03f7b9a84083808711fe101b240eeb8c840828604bcea1020e163781f8407688b15f5e10de21f0e9a18438382a82de210db23557ee584082831f0a4e1020e0aa0b788406c925cca161020a20976338408387aefc62101da1a410de8427885a28aa210a0e021c47f842,0x1a5001a019849768690244e121e21689add848838086f2d2121da22c500c8487887c3875a1220e0aa03ad848768944c596121e2215c32f84883833b941a121b2355771a84782831eeb2211e0e0aa03ad847768d86fe3a121e2326515884883877dccbe121b22cd30218478280fdcf3e11e0e021bcb48475c2c76656e4fd80aa6bcef93f811b4889d24fd70b42785293f602b2e6f9a4fe046f7016b93f5c358e4ffe4fd80cecb79393f81246074624fd70da1086693f6034a8afea4fe04955917f93f,0x142c915ac1851509980fd7e145e1d57908984e837042c982138cf021123185078755e42261360dc10b26084d341ec88636141e23329d4184d8387aefc62135e16254ca284f41d7ca392e5ed20719fddb9517f02de9c3a54505e9efa5997b47d719437a545faf63fa119514f07f0913650d3b66ae78b943,0x1acb5d433085c43fdca072e16da5377cbdd85a788cca750615e0e1ebbf18857788cca75061520e1ebbf188545d8905e0e2165e23329d418568387aefc62159b240eeb8c853828604bcea14e0e163781f852787151b2b2161e1c546cac861788cca75061560e1ebbf18855607a24106e12e05ab469a084b6c925cca161320a209763384c837042c98212a0e021bcb4847607c76528209605b48fa258255d88d4c44e5e580b6c7ae3925811e5f81a249581e6e37b791b816a6674f246e0cea81a559165e609ab2c65f180d8d965995d8126e3ef7a575213ee0f489177f362ee1ee45d6eac334d69466036c9cbce4fa049ddd87893e6080b41bea27e05c586c7f89f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end18 : Prefix d5q1 d6q1 ar3 18 :=
  pushBatch wseg6q1end18 seg6q1end13 (by decide +kernel)
def wseg6q1end26 : List ℕ := [0xce7835f9986043fdca072e17d102a0d1c285f4e5c3804fa195e22aa564885e83858de07e179398aa30ad865788cca750617a0e1ebbf1885e5f12e24eda189e22aa564885d83858de07e17581e89041b84d816ad1a68213582020bb1184d817130825a135797abe95997d602db1eb8e5ae04797e06896b5e62ed655a5f580d8d965996b8126e3ef7a5ad3bf54e1449476034a8afea50204955917f940,0x5e486286b61917d1faea928645e52faa81a1917d4a0f2eb864,0x2094d55c028688153cc4c761a13c159f399867540315804a19cddb55a41a865828825d8ce17a0e1ebbf1885e65b4b26b861999ecf12cab8663dc289c19618cfb084b94a863412597db621420a1812f3a84d83858de07e1354da70c38984f3094825e0a5e8ca4e5294c97a,0x7feea79dba1a5fbbc79e898697647d5fdfa191d52133699864,0x0,0x176c12180e88568f0a85e9a211e23329d4187e8387aefc621f977df81c08883788cca75061f60e1ebbf1887d69654b4f6e209e23329d4187c8387aefc621f1e23329d418788387aefc621e20e1ebbf1886f788cca75061d20e1ebbf188748387aefc621b579263793a881788cca75061de0e1ebbf188775c2b561ce2201e23329d4187b8387aefc621ede23329d418768387aefc621da0e1ebbf1886e6c8d55f2221ce0a0c7c0368738382a8246e1b1e23329d418718387aefc621c60e1ebbf1886b8387aefc621a977275858287f788cca75061d60e1ebbf1887548254a561a1c9fc2f03eb9872601d40fd761ea0437ba4e287a83858de07e10144f4b4e918c5788cca75061ea0e1ebbf1887a607bb1c52a22605b17d6cf889836b71a26610182020bd6e8888171308bce22177775f6988bc6036c9caf21e6049ddd841879,0x68e8779c9a24da56ea3b9389378755e4b9a23e0dc10b4bd88f694ddf2602249e1d5792e688d837042d2f6235a5952d3db892788cca75062360e1ebbf1888d78755e4b9a22a0dc10b4bd88a68ffe8474e245e1d5792e688c837042d2f6231e23329d4188c8387aefc622320dc10b4bd8875e3f5184d2241e1d57908988b837042c98222de23329ae488b8387aef2ee22e0dc10b26088678755e42262260dc10b260889837042c982101e23329ae48898387aef2ee2260e1ebbcbb84078755e42262220dc10b2608885e3f51aaa2241e1d5792e688b837042d2f622de23329d4188b8387aefc6222e0dc10b4bd88678755e4b9a2260dc10b4bd889837042d2f6101e23329d418898387aefc622260e1ebbf1884078755e4b9a2220dc10b4bd8884e3a6797462f581eec714a88e816c5f5b3e2393ab415dae8bd6036c553fa23a049dcba8388e,0x177add9e718a85df5bf551a29de23329d418a18387aefc622850f70352818a6788cca75062820e1ebbf188a04e6f9ebd5e295e23329d4189b8387aefc6226e08d8935ef8a4788cca750627e0e1ebbf1889f76205fa9ce28de23329d4189e8387aefc62279b23557c8889982831f00da2660e0aa091b8946c925cc0a225a0a20973d6896761fd73f62289b23557ee589882831f0a4e26177b1ce8a68c6788cca75062760e1ebbf1889d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end26 : Prefix d5q1 d6q1 ar3 26 :=
  pushBatch wseg6q1end26 seg6q1end18 (by decide +kernel)
def wseg6q1end34 : List ℕ := [0x1d89d8f0698b56b44b00ffe2d1e1c2346c28b3788cca75062c20e1ebbf188b0785a1b1eb22c9e23329d418af8387aefc622bde23329d418ab8387aefc622adb23557ee58aa82831f0a4e2aa0e0aa0b788a978708d1b0a2c60dadc68998cc788cca6b922ba0e1ebbcbb8ae6c8d55f22225e0a0c7c0368976c8d55f2221d20a0c7c0368748382a8246e1b5b2497302889a828825cf5a26a0e1ebbcbb895838086ff16105b24973028877828825cf5a1de0dadc663c8cc788cca75062ba0e1ebbf188ae6c8d55fb9625e0a0c7c2938976c8d55fb961d20a0c7c2938748382a82de21b5b2497328589a828825d8ce26a0e1ebbf1889583808711fe105b24973285877828825d8ce1de094035c4d8c7788cca75062b60e1ebbf188ad607bb1c52a22a05b17d6cf88a6c925cca162320a209763388c837042d2f621e094035c4d8bf788cca75062b20e1ebbf188ac,0x505e02efe62eda56ea3b938ba78528c79b6345e21f0e9a18b98382a82de22e5a5952d3db8ba785a16af76345e23329d418b98387aefc622e56d598ff0f8cd7887c39d122e20e0aa091b8b86c8d55f22226e0a0c7c03689b6c925cc0a226e0a20973d689b5b56640f26335e21f0e9a18b88382a82de22e1b23557ee589b82831f0a4e26db2497328589b828825d8ce26c3b529291f8c87887c3a6862de0e0aa0b788b7,0x1a56ea3b938c46c5a44590a311a5377c9808c36b4cf16d2a30da5952d3db8c46c63e6ba2a311138b1990e8c082831f0a4e2da0e0aa0b788b660697918ae2fe0a0c7c2938ac8382a82de22b1a511c98b48c36b4384a9fa30d817f5ade38bf828825d8ce2b20e1ebbf188ac659b20a6f63099a6aa72a28c268f35ba71e2fa006f0fa9589c811b4d0dea27113ddee6988bc801de08d8a1e60475a6c47879690204d6be2fa009fa6cad89c812772d64a2720e021bfc584244e97344922f2009fb8aa28798127774e1e1e5966c82e778c2669aa9dd72309a3cd6ee818be801bc3fd3e272046d3483489c44f77bb6be2f200778281c879811d69c4061e5a40813a698be8027e9c59e272049dcba4c89c83808711fe10913a5cd83b8bc8027ee3d721e6049ddd841879659d41d5c23059a732be558c15bb5a574de2f6006f0ff8688e811b4d21ae2396e9bf114f8bd8027e9c67a23a049dcba8388e,0x1798311c198cb605fd6b78e32cd14b5e7438ca3850fc2b5e32979a99b4618cb60697918ae32cf6fb48b2a8c882831f0a4e2de0e0aa0b788b7345d1ad7fe328e16cfd9938ca80275ac272326049b8f9818c944e27c813a31a0a0c7c03689d8382a8246e27513e03c3328c6828825cf5a2760e1ebbcbb89d80275acbe6326049b8fbde8c944e27c9d9631a0a0c7c29389d8382a82de227513e03ca498c6828825d8ce2760e1ebbf1889d,0x513196751234150c0c77f38d0513dbc3d7234150f15ea0b8d071accdd49e339cab15be0c8ce,0x1798311c198d4605fd6b78e351794beaa068d35f5283cbae34d917e7e54f8d2655f28b8d23494dad122c48d1828825d8ce2e60e1ebbf188b9584c63cda233d652fb3c4d8cf66bdc4b51629a0a0c7c0368a08382a8246e281512e0180f8a4828825cf5a27e0e1ebbcbb89f584c63d71633d652fb3eaa8cf66bdc4d17229a0a0c7c2938a08382a82de2281512e01cc98a4828825d8ce27e0e1ebbf1889f584c63d8ce329652fb3f188ca,0x19db5438ba3547b6407aa78d5812772d64a342009fa6cad8d0812772e932342009fa71678d0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end34 : Prefix d5q1 d6q1 ar3 34 :=
  pushBatch wseg6q1end34 seg6q1end26 (by decide +kernel)
def wseg6q1end49 : List ℕ := [0x16fceced7d8dc768b96ff1236dae4b4e9a08da788c994ed635e0e1df758c8d76b92a28052369e23329d418d78387aefc6235de232651588d978755e4b9a3960dc10b4bd8e54314ea9bc2361e1d5792e68e4837042d2f6391200d299b08ea7ee9c10b8e3a9ae4b4e9a09af4eaf439aa660180d8d96599528126e3ef7a5493ac020cf29806036c9cbce54a049ddd878952,0x16d63d1ae08e1834de0aa76381b249732858df788c994ed63760e1df758c8dd6c922ba3e637de23329d418dd8387aefc62375e23329d418de788c994ed63a1b18ed64fe8e682597ea2b2399b248ae69c8d68287f4a92a35951b15b31d8568057e8e9e615a0d5a11528852546cea3ef215a0161f1718856835717c71e149e232651588e86c63b59d6e39a0965fab098e66c922ba3e635a0a1fd2ca78d6546c56df5e15a015fa3f33856835684678a14951b3a947685680587c6f4a15a0d5c5f6818526c922b9a7260580d8d965995e8126e3ef7a57981ef9d8c6923816c94f92e48db249730289816036c9cbce57a049ddd87895e607c7ad58248e05b4a1ae5923,0x838748384238e0a1efc52b8e3788c994562389da361bf8e8e2788c994ed63fdda361c1eb8ff788c994ed639dda361c1eb8e78287f4a92a36a0a20973d68d78387aef2ee35de232651588e7768d86fe3a39e0a1fd2ca78da828825d8ce35e0e1ebbf188d76c925cc0a25fdae4b4e74397f6c925cc0a25b9ae4b4e74396e,0x67edf0442a3a5a3b5e59ef8e967edf03ab63a5a3b5e57928e9,0x0,0x5769fbee0e3a55e61c7d218e9694ddf26023ada59468a4f8eb,0x5aadd4b5723ad79a8d6ad58ee606947e90a3b979a99b4618ee6069790f3a3b979a8d68788eb,0x7429474cf63d9d5c89d38f8f563204aaaaa3ce0e1df758c8ef23a516b25a3c5d5caeb0298f5632019842a3ce0e1ebbf188ef23a66ebd6e3c5365cadbce8f083877dd63239605b4a15f48f4509ba51bee3b60965fa8ac8ea68dad5fdca3b15d03e158c86383568454a21355d0941856863835717c71e135ef28617a899c57260e2f365e95c95eaf2997a68dad5fdca565a36a935f0959,0x74ee5849d23f9f803610f88fd570c6f02263ea0dc10b4bd8f77b7d92f84e3e1d3b9612748fb817161a88a3ba05c586a22864,0x0,0x0,0x0,0x0,0x6b2d750cc2401ad12c03ff90069654b58e23fda538415698ff69651a32b23fda5377cbdd8ff694ddf2f763656de5c15288f082597ea2b23956e42ad5f78f08287f4a92a395a5377c9808d95b79705e163c20965fab098e55b90ab61523c20a1fd2ca78e5,0x1acb1fd388907828825cf5a4194fb34c2ff904837042d2f640605c586c7f902828825cf5a40d794beaa068ff57420cd8723f20d53fe9838f58259afc8e23bcfe65ba1508f15c2e36e64e19e05c4c209685e76216bab7e1995d0833f908fc8354ffaf823d60966bf4958ef3f996ea19e3c570b8dbbf08678171308bce179d885aed3c866828825d8ce61605c586a22973]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end49 : Prefix d5q1 d6q1 ar3 49 :=
  pushBatch wseg6q1end49 seg6q1end34 (by decide +kernel)
def wseg6q1end59 : List ℕ := [0xf69f53a52160957ef92428580f6a26606e160957fbdbc98580e5149a5660146530b8b308050fa659979a16096708a9948581b807d5ae63783e9a2af6d858259c53cc6e1606e02ba0408de0f6aa625f61609581bcd2b8585fdcfaf4f63ca0336a22c28f22681afbc465840a2de00fd9055fdd2c1b123ca033766c498f2268212087e5840a30f27199050fa70a833e16096734e47d8581b80f34d0a378098696bf390502626a483e4149a7f87aba96126a04437225843daa989b485825606f358a1617f73ebd748f280cda88be63c89a06befed961028b7807664157f74b06fb8f280cdd9b2023c89a08482fb961028c3c9fd64143e9c2a106858259cd392d21606e03cd3798de0261a5b33e4140989a92eb905269fe1ee5a5849a8110ea4961,0x0,0x0,0x20db0d8eba9097576c2e0de421e1d63dc7290864f411cf663f5afc7e2b558fd8159f57f1e3dd1e56de8788f864f411e24e3f5afc7e300f8fd8159f588923dd1e56def8f8f8,0x69654b58e242179a99b461908694e1055a6421794caf392908,0x0,0x0,0x1a3a202310914516c8a169244de22aa564890f83858de07e43d45cb8000b913788cc5fc5643e0e1eaa0ec90f68ffecbf22449e22aa564890d83858de07e435e23317f1590d8387aa83b2435a3ffa119c912788aadd1d24360e164964b90d788cca75064360e1ebbf1890d41bffbc48e445e22aa564890c83858de07e431e23317f1590c8387aa83b243138e99e3e2910601676e85242e041c91f9990b601cccd1ee42e0435e9a0090b4e3a797696441805a2325690b8107365f6e42d80737acbd90b810d8c490a42d3ac0465e29a6,0x177b67039691f68f573e566479e21f0e96a91b8382a82d0646d7743dfba691d68ffecbf22479e23329d4191b8387aefc6246de21f0e96a9198382a82d064660e0aa0b419167887c3a5aa4620e0aa0b419185dd37b56b6475e23329d419188387aefc62461e21f0e96a9178382a82d0645cd9f785ece91c7887c3a5aa46a0e0aa0b4191a7887c39b5a4860e0aa08ad9217887c39b5a4820e0aa08ad920788cca6b924860e1ebbcbb921838086fe3a251e23329ae49208387aef2ee48175b30ca4994560158129c62760418baff689d601a1844924f6042b176a993d5d609d5fea515805a2325693d8107365f6e4f5807503fcb89d810dee9542275442c45a509a7,0x2090160af992d81cf79be764b1e23329d419268387aefc62499d9200a62492b6c3106508e4a9e23329d419248387aefc62491381940a7e929788aadd1d24c20e164964b930788cca750648e0e1ebbf1892351c54c01324a1e23329ae49258387aef2ee495e22ab721792f8385924fba4be0e022ddba9166c8d55e7d25420a0c7bda29506c92583e7e4fa0a208534d93e788cca6b9248a0e1ebbcbb92251c54c1d8e4a1e23329d419258387aefc62495e22ab747492f838592592e4be0e022e2749166c8d55faba5420a0c7c25c9506c925851664fa0a208580793e788cca750648a0e1ebbf189226c3106508e49de22ab747492e838592592e4b92095295f99487f0bc0fcb2521b0c4194239a8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end59 : Prefix d5q1 d6q1 ar3 59 :=
  pushBatch wseg6q1end59 seg6q1end49 (by decide +kernel)
def wseg6q1end67 : List ℕ := [0x3fd8888dd64f0c3c86993a93b36ef513cf64ee0a1824d2f93330fca994ee4ecdbe781b3e93b828825d7f24ccd2a89aaf593a3ba6e6a8524e980d2b47c993882860934be48a0e164964b9226036c9c25a4e20a20975fc9228387aefc624896330a16ac9395ec95f35524e5b22cd32fb93682860934be4820e164964b9206c8d516f224da0a20975fc9208387aefc62481ae4b3c683935828604a92625a0a20853168966c3bece4c2525b0f8261fd949683dc854ba525a0ff93dfb949,0x1f353d8b359473e3fee51ce51110f4ca4fa944828604bcea500f921837a79444445a520ba5120a208580794064f9a8790250dafd9c59809436b8bb0210a505ae373310f941,0x177b67039694d4a035fd0fa5399fd7bcc4394f7f0bc0fcb24b97c19f361794c69020958e253d341b31b1194e810d8c490a4b980d2b4a2694d82831f0a4e4ba0e1ebbf1892e6036c9cbce531fc2f03f2c9485afe4aad0e53170ba5e81f94c810d8c490a521e22ab747494b810d8c3f96529fc2f03ccf94a7dd952da762620e1ebbcbb94a7f0bc0f33e42e043630fe593d5444273c0e5260a0c7c03694a7f0bc0f33e4f6043630fe590b8280fddb8226149286f0d9949810d8c490a529fc2f03f2c94a7dd952ed5e2620e1ebbf1894a7f0bc0fcb242e04363124293d54442761de5260a0c7c29394a7f0bc0fcb24f604363124290b8280fdee6a26149286fa4d949,0x200bee5fd395b5c1505d91e55e046aeef5295a82831f09725497bb234cfb95980162bc8a25697c6f315489578387aefc6254a00bee5fd395559ea0e4ee6565da22b39ab956788aadd1d255a0a0c7c25c951788cca7506505da22c57a0941478a629e1e560fa17e83c2958,0x176c12195896a5df5c3d13a5a550c0b5a359658387aefc6257d7c19f3617964745688fdd65a15c64120d89638387aefc625795d79ffbce9628387aefc625720e1ebbf189306b33caecea5820e1ebbf18923745688fdd6585d15a241d29678385924fba5da0e1ebbcbb95d8385924fba5520e16493ee9508385924fba46151109cf039538382a81a1e45d48fd87c549428387aef2ee4fa0e1ebbcbb90d83858dcd9626dd15a23f75967838592592e5da0e1ebbf1895d838592592e5520e164964b950838592592e46151109d8779538382a82d0645d48fd8810e9428387aefc624fa0e1ebbf1890d83858de07e26d38e9e5da596651319675ee532041cd97db948838592592e52d348164d398ca,0x5deb7f6b265d5970d5dfa4974210b3899165c20e1ebbf1896c81277761e25bd7c6f3154896e762eaf74465ccf91e22130972812777586e5de0e1ebbcbb96b54420a98da554f91e2284797281277761e25de0e1ebbf1896b54420abeaa555772758960971,0x177d70f44e97e1dbff5681a5e977df81d1b97e1dc867f4ea5e9fe27c071397d6034ad289a5de0e164964b96b6036c9cbce5de0e1ebbf1896b51009cf3965ee0e1ebbcbb95682810253565460e16493ee95682831ef68a54607b0ea1e89437e72f5e61e561f9c3650ba958,0x7d8a5e77ae609d3f11776897f7d8841d47a609d3e0325ce97f7515ceaa425b9d446558f696e584c5addfa601d4573aced9578385924fba549d44655b539578387aef2ee54961316b9db9807515ceaa4255e0e164964b95275119563da55e0e1ebbf18952]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end67 : Prefix d5q1 d6q1 ar3 67 :=
  pushBatch wseg6q1end67 seg6q1end59 (by decide +kernel)
def wseg6q1end77 : List ℕ := [0x13b126224a98774fc45e71660e089b3d5749865f024388825fd8bd419483970838592592e5b180db272f396f74fc45e7166160077708019843eb915652e5e9809fc5ea395a8281025356549d389595639595a3b6e25fe5120a208534d940801ddc297a610fae4562bf97a6027f1840256a0a040998f95274e25642a656568edb8bdc944828821601e50138e9e6002971,0x222f080eca561bc2d1f093958228bf41bba561bda0cf3cf958222fcca73a561bc30316af958228cb8b42a561bda3e19eb958783e439aca5c5e155fa781971783e1274ae5c5e15535dfa971788c994eea5c5e1d5792eb971788cca75065c5e1d63dc72971,0x0,0x1ac6fdf62564329d519af95901f220e91656433b415c1c95901ad0351b6564329f9f64495901f2b45b6a56433b6638b195927537182e66149e079e2579852753d3cf1e6149e09275659851c3f35d0da5cc72139b6a39731c3f66f6f65cc72146002a973,0x0,0x0,0x0,0x17744b5df598a293a099b52624a4f03f9d89892951e9f032625b235460f098b82831a927a62ca51d7ce009896c8b39586262e0a04099c698b51ca5747866b1e21689dee988838086ff16621b22cd333295c8280fddb82571b235579f495c82831ef68a571b240ee6d295c828604aa02571b24972d9495c828825c50a57147295d8f89ac7885a28aa26220e021c47f9886c8b34dfb25720a03f7b9a95c6c8d55faba5720a0c7c25c95c6c903bae325720a1812f3a95c6c925cc93a5720a20975fc95c51ca57659a6b1e2168a2df98883808712da621b22cd382395c8280fdef46571b23557ee595c82831f0a4e571b240eebc395c828604bdc6571b2497328595c828825d8ce570d0ce02bf59aa,0x1d89d8ed99992652546558e6458892391e7991762763b666641d09060a35990828609359a63994951956398f828102671a62d8892391e798f8382a82de262e013b6816499a834f92138266a0a182487598d5330ad204a5820e022ddba9235233409fea5820a0c7bda2923543c5795465b60a1812a809248387aa70ca4920d3e48215961804eda0f0666a0d3e4873d99a82860934be6354cc2b4a6f96083808b89d248d48cd02a5796082831f097248d50f15ea0b96d828604bcea4920e1eaa0ec924834f9211ca586013b6838a99a834f921c1a66a0a1824d6698d5330ad2b765820e022e2ab923523340ab165820a0c7c293923543c57a90a5b60a1812f719248387aa848e4920d3e484e0961,0x43b242e32a659a516654409956b4d229cce655a4ffc6a2c9956b4132725e6559ae5bd95f99b67bb19a41a66e0a03f76e099466b96f492266d9eec661ef99b8280fdee6a6519ae5bd21199b67bb1986e266e0a03f7bd1994]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end77 : Prefix d5q1 d6q1 ar3 77 :=
  pushBatch wseg6q1end77 seg6q1end67 (by decide +kernel)
def wseg6q1end90 : List ℕ := [0x7854ad81d6665d8f05bc1199872abc38886661e170dede59997648071ab6661d9201c4199997dbb87ebc664dfaec443d698c785c37c1e6662007770a5e98c72b0297d36661e152b63099988025d19b1a63135cb45af19a4669cc66dbe65d4cc2b48499a47dbb8c4fd62d9faec55cda8ac6c8d516ffe65e0077823628ac533eeb14e6691f70aad26d8b67ec2346d4a2b20e021bfc58b68382a3a24a2b1b241004c79978027ee2a8a2b20e164915a8ac4d72d17eae6919a731a0299975330ad340e691f6ee318af8b67ebb1586522b1b235460b9997801de0a0722b14cfbac9f39a47dc2ab5c9e2d9fb08d200c8ac83808711fe2da0e0a8ed4c8ac6c9040260665e009fb8f5c8ac83859258522b135cb45fe29a4669cc6818265d4cc2b4d3a9a47dbb8c639a2d9faec561cb8ac6c8d5183c265e0077828538ac533eeb28aa691f70aad75e8b67ec234810e2b20e021c4b68b68382a3b60e2b1b241009b89978027ee3e4e2b20e164964b8ac,0x5c2c7671b267c76ffd5aab99d19ca43692e67970da103ac99f1dd0ec639e675471541e0a99b8280fdef46650674b66d2799e5bac24fef269533d03b61199c5a2a0a27fe5ca0a04094d596b5a3a95e50e5ca0a208534d96b5bac2511da69533d03bf8599c5a2a0a31725ca0a040998f96b5a3a95ee825ca0a208580796b38cc877fc65c4e36bec45d971,0x834f92138268919b6bf3ff9a06b4d22890a68d7914348559956b4132725e6860097346069ad3ec199d14e67576fe33cdd97482810253565b14cfbac5029738025cd0ea66b4fb0667dc799d5dbf8d19465d20a040998f96c533eeb1d7e5ce0097343e09ad3ec199f9b267576fe346f6974828102671a5b14cfbac7cd973,0x8387aefc626860a20976339a18387aefc626560a20976339958387aee89e68e0a20971429a337af791b7a5b8e2bc08fc396e31a7e3936e678ca9db2dc099e745bf20e3e5bde1685a72396f37af7924ee5b8e2bc0922096e31a7e3b93e678ca9db373499e745bf221265bde1685abdd96f37af7926a65b8e2bc0928e96e31a7e3bbd2678ca9db37d999e745bf222025bde1685ac1496f,0x0,0x0,0x5f024391f66a5d3e03282b9a95f067cd85e6a5d3f1179c59a95f024391f66a1d3e03282b9a86c2ccd0a266a1b0c4194239a88385924fba69de22ab72179a7510d2e030269d442c457f39a7296236cc7669a0e164964b9a7788aadd1d269d4434b831d9a7510b11694269ca588db0c09a6,0x11c8dcdac59ab4623ea47826ac73940c70f9aa8387aefc626ae0a20976339ab3a253ebf526a1c6fb434159a973bde3177e6a5da2512cab9a83a253ed23a6a1c6fb438cf9a973bde32a666a5da25131659a83a253ede426a1c6fb43bd19a973bde3366e6a5da25134679a8,0x0,0x0,0x821849ddde6c60864fe71a9b1,0x81688790266ca05c3e873d9b2,0x120e5be4389b17f1fe635ae6c6087a0681a9b181697f96ea6ca05c2eca149b2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end90 : Prefix d5q1 d6q1 ar3 90 :=
  pushBatch wseg6q1end90 seg6q1end77 (by decide +kernel)
def wseg6q1end106 : List ℕ := [0x1774d169779b45b41ac01a66cd6d203d4af9b35b3ca532d66cdb235460eb9b582831a92666d56d0c220fb9b36c8b39584e6d60a04099c19b55080a871567151f52693149b67ebb10f11e6d9518d0d9758ef804ed583463bd5195920378ef8050f69e4e3bd51ab366ef8ef80565fb92e3bd51b3badb18ef805880d4363bd4202a210f9c547d49a68ae6d9faec4435e9b654634378be3be013b5658b8ef54656493c63be0143dac4d8ef546acdaea63be01597f3058ef546ceec9ae3be0162039c78ef4e605bdff26c139bb3dc869b0,0xceb93524c9bb66dbc3ad426e9a39e071e89ba4dee0e907a6e54fbdfab169b9828609359a6ddd4427e8d69b882810267066d5d02b0258a9b88382a82dce6d507019bfda9bf46c03154826fe0097461d59b65fc0f11cd63c55ef9485a68f15fc5c24d8e3e601597ee4b8d7835717c71e35d07019c2379bf46c0315df66fe00974668f9b65fc0f1264a3c55ef9488038f15fc5c257023e601597f3058d7835717da0635d764458c1999d578b6cce1e6754c964e08e9835d939997e26795e37c0d6699e,0x1774d169779be785c37b7966f5d16fc838f9bd7854ad81ae6f5d1519f6159bd313957896e700e8f6dc95a9c07dbb87cd8a6f0c4e55f2e69c03a3db76796701f6ee1fa799bc,0x1c977b0f699c0725449dc36701c490b83189c07dbb87e9e66f1b12a3c74b8fb6b4d229bf23edad04c9c568fb,0x20d3e482429c3820d10d4d6705ad348a2429c4834f92090a6f608da00b309c66b4d229bf23f9fcd7d2bbc8f7823680234e719ad348a2428fe7f35f4cb4e3ddc49a76f2b9b1,0x5c2165b8fa6f57c80048ed9bd8387aef2ee7120a20973d69c44517fc812a3e1205a5faf98f84517fc82063e1205a5fb308f8,0x0,0x0,0x0,0x0,0x0,0x785b96d25e72d9a584a8e39ca695ba8d7ce72936a175ee69c95463a5b15a72600f4209a09c8417ae2a412709cb7b7839d9ba484f82804270a00f4322a49b7820468abf66d5d8f208a559ba7f3ed277b66d551b3a8f85903417ae2ad86709cb7b77ee39ba484f8289b670a00f43275e9b7820468c8526d5d8f20859b9ba7f3ed294126d551b3a91e2903417ae2b01a709cb7b77eac9ba484f828c4a70a00f4327959b7820468ca0a6d5d8f2085649ba7f3ed295ca6d551b3a9250903418fd475c66851876517799a1,0x1e165127289cc418ff81472735069d01fca9cd7ee9c10c9271e09014ea399c48286092a6e711fba7047de9c78240539f727120a182483e9c47ee9c1220e71e09014e8139c482860921d67119545949979b2,0x5e6a359f4e731794bea7049cc4ef430a3167053c2dae9949c1694ddf2616705a59468a549c14ef43098c67053c2dae7009c1694ddf1bc6705a594687c09c14ef430989e7053c2dae6f69c1694ddf1b9e705a594687b69c1,0x0,0x3678d6514273505ceeb6279cd484120cde26f5fc9e5dcab9bd484120ebf66f5fc9e5e4309bd484120ecd26f5fc9e5e4679bd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end106 : Prefix d5q1 d6q1 ar3 106 :=
  pushBatch wseg6q1end106 seg6q1end90 (by decide +kernel)
def wseg6q1end112 : List ℕ := [0x8387aefc62735214edd6c19ce471ce7e38a734ef71250f39c4599d6209de421b0c31e9019c43bdc4962be71166758850b9086c30c7c2f6710ef71258b49c4599d621456421b0c31f0c29c4,0x1708596baa9cf,0x1ae42dbbe29cf,0x11c739f1589d046c0c050e2741070c5c5b49d07dec7cdfde73a03ac96c859ce810291db6e73a0566edc459ce8171279a6e73a0dc10b44f9ce7dec7cc38273a03ac9656e9ce810291bf1273a0566ed52e9ce8171277e1273a0dc10ad389ce7dec7cc2a673a03ac965379ce810291be3673a0566ed4f79ce8171277d3673a0dc10ad019ce7dec7cc27e73a03ac9652d9ce810291be0e73a0566ed4ed9ce8171277d0e73a0dc10acf79ce,0x37af79111673cdebde4b939cf37af79300673cdebde46de9cf,0x8159bb72e274203ac96cf89d0659a5c216e74506ad22fda9d068f6b57bba731a5952ceae9cc78554e5142731a3dad66059cc69654b5716731e15539b679cc68f6b599ce731a5952d6339cc78554e6f56731a3dad61879cc69654b451e731e155396e99cc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end112 : Prefix d5q1 d6q1 ar3 112 :=
  pushBatch wseg6q1end112 seg6q1end106 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv6q1 : Expands d5q1 d6q1 ar3 := seg6q1end112
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert6q1 : Cert 6 1 d6q1 :=
  advance (by decide) (by decide) cert5q1 complete3 mv6q1
def wseg7q0end4 : List ℕ := [0x0,0x1d91b0ab6a978768c73b75e5e1e22e17fa197883866a85e25e1a5901b8989766c62a24d1e5da0961ad6f59766c911853965da0a1b8589397683866a85e25d9a58fe2b429776c629417c65de09617499f9776c910a1e3e5de0a1b4cb3d97783865c508a5dda590185089776c62a17ede5de0961aa3659776c911785565de0a1b82503977838669b7a25dd81fda8344975817017a3265d60dbca7a93975838664ed8a5d5a590e1c1e9766c62d3db365da096273a7b9766c9149e1ae5da0a1c4bc1997683869c13fa5d9a5901b8989776c62a24d1e5de0961ad6f59776c911853965de0a1b8589397783866a85e25dd81fdacb74975817018c3e65d60dbcac2c39758386660e4a5d581fdbe95a97581701d3b7e5d60dbcbe0a997583866a85e25d60e195a8629746964373b1a5d9b18b4a97597682589bb48e5d9b24522b13976828711bb065da0e1a6b7a697669642e4bea5d9b18b26da9976825892c55e5d9b244fef47976828708cbd65da0e1a47bda976,0x1a403e4e4d825768db3b5f660de23317f479838387aa847a60dda36ced7d982788cc5fd1e60a0e1eaa11e9826c9258522e5fe0a208583997f8387aa847a5fdda36ced7d981788cc5fd1e6060e1eaa11e9816c9258522e5fa0a208583997e8387aa847a5f9da36e0b77981788cca75066060e1ebbf189816c925cca165fa0a209763397e8387aefc625f9a57b9a5139f56c5d81ff0a7d6094d2c3709f5768db3b5f6601e23317f479808387aa847a60182004828497c8170bfa0265f20dbf479d397c60807526425ea05c48af1597a837035037e5e982020a37497a81713023e65ea0dc109ac397a696546e0fa621b18f892ed9888259ab5a6e621b2496148b97d82882160e65f60e1eaa11e97d69654b58e2621b18f9b0e79888259afd256621b2497328597d828825d8ce5f60e1ebbf1897d,0x1a3f8a26e88226953c40056635b1497dac498d82482879ca635a54f100159896c525f6b126260920a1e729897680d1c2e261de1ff90282987837ac8916661d81c5da19c97b8162241c865ee0d84d98eb97b7680d63a7a61de1ffa2068987837acd08fe61d81c60fb7697b81623183ee5ee0d850f2c597b607176867261205889072198483613663ae611a54fd639b9896c5290f92a6260921681f89896964a9470a635b18d12c7198d82590dc07e635b215eb5ac986827b43e56a61a0deb3423f9866c857ad6b261609ed0f95a985837acd08fe6158201d499097b817122bc565ee0dc0d40df97b837ac4197e5e58201321f497b8170fa1de65ee0dc03194397b837ad180e65e5b216b1932985827b7573826160debfa5c59856964a9470a625b18d12c7198982590dc07e625b246eae0f985828783c6f66160e1c33aa29856964a4cf4a625b18d00e8198982590948be625b246d901f98582877f4f366160e1c21cb2985]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end4 : Prefix d6q0 d7q0 ar3 4 :=
  pushBatch wseg7q0end4 (beforeZero _ _ _) (by decide +kernel)
def wseg7q0end10 : List ℕ := [0x1a404757ef826695e096cae09977e96f2338a77874e8e8326320dbf35be398c788c23eb6e6320e1c21cb298c5dfbb5db7e29de1d469d9298c836ffefda6631e23155e6198c83873a00e263177ea321bb8a778755de3b26320dc109ac398c788c98e6ee6320e1df5b9298c5dfb851d5e29de1d63dc7298c837073f926631e23329d4198c8387aefc62630d18ac1b568c27874e8e83262e0dbf35be398b788c23eb6e62e0e1c21cb298b788c23eb6e6220e1c21cb2988836fcd6f8e5f60e1c21cb297d788c5579866220e1ce8038988836ffefda65f60e1ce803897d788c98e6ee6220e1df5b929888370426b0e5f60e1df5b9297d788cca75066220e1ebbf18988837073f9265f60e1ebbf1897d694d9b5a26305b18d12c7198a82590dc07e629b246eae0f98a828783c6f66298200302d38c0,0x20d4e9eab0802836ae2adfe00a0dbf375ab803,0x1482c13d448125250b5fec6048d24f331928c46c6344b1c664209643701f9906c91bab83e6420a1e0f1bd9904ebb3f264a30db18e9f37d98f825970dcae63db2487751b98f8287e6e32663d3aed3233f8c36c63b5358663e0965f910f98f6c922b3bfe63e0a1fd12ad98f4e4d944c420817792545bb8b36c63e24bb663a0966ad69b98e6c9258522e63a0a208583998e,0x0,0x1a407ec0c7823768d85a76a661e2325fba499883877c75ee661da36169da997788c97ee9265e0e1df1d7b9976c922a43a26560a1fcd49699583877c75ee655da36e0b77997788cca750665e0e1ebbf189976c925cca166560a20976339958387aefc62655a577e3cf89f66c5c945e9e7da094975b559f6546c14b7be67a015e9b54b99e8356423fea679da36169da996788c97ee9265a0e1df1d7b9966c922a43a26520a1fcd49699483877c75ee651b248a90e89938287f3525a64e0e1df1d7b993837e36181e645da36e0b77996788cca750665a0e1ebbf189966c925cca166520a20976339948387aefc6265182003645d9938170bb278a64e0dbf35bac993837e5fde2e645b248a90e89928287f3525a64a0e1df1d7b992695ef0f75e7d9b176318869f682535570d27d951b1e8dbc99e80580c546267a0d5a9efc799e696518d26e665b18ed0f4a99982597d4be26655198103c79a78051962c8e69e0d40c65d29a7,0x6901fb031e091a57b9c4038245c34fcd1fa319e1d1c7f3599a836f568432669e22eb400499a838691876e66970d3282c48c67874a38bca66a0dbe204c999a788bde8f0666a0e1b0c59899a5c3687a2ca319e1d39be1599a836fcb7fb2669e23087ee499a83870682ee66970d70a8608c6787518874a66a0dbff43a999a788c538a8666a0e1ce047899a5c36889a4a319e1d3a39d599a836fcd6eb2669e2308faa499a83870871ee66970d70e6408c678751a764a66a0dbffbf6999a788c55798666a0e1ce803899a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end10 : Prefix d6q0 d7q0 ar3 10 :=
  pushBatch wseg7q0end10 seg7q0end4 (by decide +kernel)
def wseg7q0end20 : List ℕ := [0x823b59e43632a094a539dc8ca6ad914baa6325b18b2918a99d82589354e2675b2450132899d8287095b5a67510cf103688c86c62fbd51e6720963138f599c6c9171db966720a1ceba9399c6ad8d07d46325b18ed0f4a99d82597d4be2675b248a90e899d8287f3525a67510ce87bbc8c86c63e5cc1e6720966bb6b599c6c925bd2966720a209385399c5e69c0af0e31db18d00e4a99b82590947e266db246d8fe899b82877f4e5a66cd0acccc65963,0x0,0x0,0x0,0x17816f1477800787147cc2a029d5c60f65980a,0x0,0x0,0x5e03ade98e32dda2e5c4b09a6788aa959ea69a0e16378519a6768db82dde699e23329d419a68387aefc62699da2e5c4b09a5788aa959ea6960e16378519a56c903baefa68a0a1812f6c9a283858de146689da36e0b779a5788cca75066960e1ebbf189a56c925cca1668a0a20976339a28387aefc62689da2e5c4b09a4788aa959ea6920e16378519a454661d74d66b20146be4919ac83504afd026b151b1df5a09ac805809f3f26b20d5a957ab9ac768b9712c268de22aa567a9a383858de14668db240eebbe9a0828604bdb26820e16378519a06c925cca166820a20976339a08387aefc62681b240eebbe99f828604bdb267e0e163785199f695ef0f75e7ddb176318869f782535570d27dda5952d6389f76c63e6c39e7de0966bf4959f7,0x1a3f8a26e882b6943dc62960ade1683134b9ab8354f0d48a6ada4ee482ff82b785c31e0326ae0d5c599e39ab788aa959ea6ae0e16378519ab8354f0d48a6a170b3e1f288cc785a0c4d2e6aa0d53c35229aa787147cc2a6aa0db0b14e19aa8354f0d48a67d70d5be06a8cc785c31e0326aa0d5c599e39aa78758e7a4a6aa0dc1cc0699aa835716678e67d70578fb0d8945c06fcbe82331e22aa567a9aa83858de1466a9e23329d419aa8387aefc626aa0e163785199f5bb8f93de62516edb072e4894,0x1a40392c838285c285c1a0a0e5e23329d419b78387aefc626dd77038f259827788cca75066da0e1ebbf189b6788cca75066ce0e1ebbf189b38387aefc626b570179e459836788cca75066d60e1ebbf189b5788cca75066ca0e1ebbf189b28387aefc626b170dd3c4c785d6c3a5e21167e608c09cbf39f93434050db2339e23329d419b48387aefc626d1b0eb01b539b18230897c066c551b1df5a09b0805809f3f26c20d5a957ab9a0688df93a26335e23329d419b08387aefc626c1e23329d419af8387aefc626be0e1ebbf189a06c903baefa6ba0a1812f6c9ae4ee19958ce2a50f7b5063e897540949276e77dffd36d1379df]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end20 : Prefix d6q0 d7q0 ar3 20 :=
  pushBatch wseg7q0end20 seg7q0end10 (by decide +kernel)
def wseg7q0end24 : List ℕ := [0x16d83c33b282c5c2874bd260b1af752af0c9bd81d313caea6f570d3f347e82c6bdf62e77e6f60754afd8d9bd785b115e126e60d57d795b9b982ee42cf9a68570b3e1f288e653b332e806749fe7b1415d9d25c356f81aa3994ee6352719d27fa51f6736749446bfd9368d55406a3bbd26a5ffc8d76509a954334108666a6007b4c9759a98338ddf0165e950ee98b699a98027384b166a60cebc68de97a836b84bf86649701bf2fa082c77f35e483e6e60bb90b3e69b96c543fce4a6f60928237409bd834960691e685b18beb7679bd8258c3ec566f60d57d795b9a183858de1466855152391cd9d280402064a674a0d2e72e1299e5445e5176e74a00c5dcd379d28356423fea67951ab0d3179a980565569ce6a60cf5e995b9928369d8b2d25ea0dc0cc51f97a5ba1c2a45a3994fe4a2fde9d27fe4badcea74951b1e8dbc9d280580c546274a0c14616cd99e5b9fb368de399501fa11b29d27ff37a643a7495198d8b2e9d28051c84a2a74a0c03c3d2a99e,0x1482a6655581819f52f37760e9e23329d419c58387aefc627154935a3eda80d788cca75067060e1ebbf189c1694d256726259e23329d419c48387aefc62711acfd2a7438d0788cca750670e0e1ebbf189c35109b71b0a33de23329d419c28387aefc627090d6ae333981c6c903baefa6fe0a1812f6c9bf,0x16db4384348294363cf517e0ede23329d419cc8387aefc627303b05c55d3835788cca75067220e1ebbf189c834326ace56345e23329d419cb8387aefc6272db240eebbe9c7828604bdb271e0e16378519c6837c414d76249a354f68eb8b5788cca750672a0e1ebbf189ca54661d74d66d20146be4919b48331c3060e68151b1df5a09ae805809f3f26b97769db4908aa788cca75067260e1ebbf189c96c903baefa7020a1812f6c9c083858de1466f1b249732859be828825d8ce6fa0e1ebbf189a26c903baefa6ca0a1812f6c9b283858de1466b151160b2cd9f9803114e8a67e58202cc91a9aa817160ba7e6aa0d5c599e399f5c04d3dea63a1b176318869fa82535570d27e93acd7f6af8916c63e6c39e7b60966bf4959ed,0x5b5a1d7d5a0a970a1d2f4983d5c34fcd1fa0a9e155fcb629d6835063b4e6759e155fcb629d5835063b4e675570179e45983d788cca75067560e1ebbf189d578557f2d8a74e0d418ed399d35e453b6f7a1f5e155fcb629d1835063b4e6745e155fcb629d4835063b4e67520c61c31329b878557f2d8a74a0d418ed399d28300f0f4aa67977ee1475787d788cca75067520e1ebbf189d4788cca750674a0e1ebbf189d2788cca75067460e1ebbf189d1836ffd0ea66e20d3d1865199e510c1837262d1e155fcb629d0835063b4e6741e155fcb629ce835063b4e6739e23329d419d08387aefc627420d418ed399bb835063b4e66e1e23329d419ce8387aefc6273a0e1ebbf189b8835063b4e6679e155fcb629cd835063b4e67360d418af5997d835031974a69de23329d419cd8387aefc627360dc1cc0699a78387ae04e25f570134f7a98d26c58efff8273e093ae438e9cf6c903baefa73e0a1812f6c9cf8302e3d0026e9704de0ba28a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end24 : Prefix d6q0 d7q0 ar3 24 :=
  pushBatch wseg7q0end24 seg7q0end20 (by decide +kernel)
def wseg7q0end33 : List ℕ := [0x1780d105118d36943dc6296059a4ee482ff8164eca3da1da261e22aa567a9d983858de1467653b4af65bb898788cca75067660e1ebbf189d95daa992002289e22aa567a9d883858de1467603b56373a48d4788aa959ea75e0e16378519d76c903baefa7060a1812f6c9c16c925cca167060a20976339c1,0x68016a6972051a403ce34181467f4d9651e051a3d18a22c814,0x1a3fa49c3a83267ff094d560c9a3d0bfbd583267f4a6cbc20c8b3056542b8a2828604bdb27620e16378519d867f4a6cbc21c1a3d0bfbd587067ff094d561c1a3fa49c3a8706469be35de26d95a51d65c89b67f4a6cbc233e0a1812f6c9c283858de1467099ffc253558cf828825d8ce70a0e1ebbf189c2,0x20092e209e815812441a60e055a40821ab583368027f47420cd9f1c88418898828825d8ce7660e1ebbf189d918a1d83542358727ff30e48d65c049ba2661c1780eb7a63870510c1837261ad482e856ae86b76364d72f225a0a1812f6c9c483858de14671179154f3a28d0828825d8ce70e0e1ebbf189c3,0x5c2874bd2602d809a652dd80b5bfa6bba2e05177e5f8055814,0x0,0x5071f2b6260e144b70372d83878751a764a7760dbffbf699dd510950030235de1d469d929dc836ffefda6770d0c9ae75c84c6c62fbd51e78a0963138f59e26c9171db967be0a1ceba939ef836f890aa677944892dd3f8d7788cca75067720e1ebbf189dc34a82c1dde131b18f973079ef8259aedad67bdb2496f4a59e2828824e14e78a0e1eb81389de43e6b4c9b65a141de173fd8b76c6371c81e7860964eb5b59e16c925cca167860a20976339e18302e3ce367690f0ff8e818ac,0x5c05e715a636944b70372d8e35c28743df6369e155f8d4b9e0835062bc8a781df97318649f382e0b0e8ee7cd4488f64618e37874a38bca7ce0dbe204c99f377e5fd87ae7ba0b83883c29ee347a17fe36365e076f58ab9ec8318a1ea0a7b1e155343c49f2835031966e7c9e22f7a3c19ed8386c316627b4d2a0b07778d978758e7a4a7ca0dc1cc0699f277e5fd87ae7b60b83883c29ed788c538a867b20e1ce04789ec347a1c2eb6365e076fd46b9ec8318a3d90a7b1e155381a49f28350328dee7c9e22f7e1a19ed8386c40de27b5e23325f619df8387ae04e277cd2a0bac778d978758f71ca7ca0dc1cfe499f277e5fe7f2e7b60b838c1a29ed788c5579867b20e1ce80389ec78557e352e77e0d418af229df,0x20c606db8e8df76273782260c14425400c0899788cca75067aa0e1ebbf189ea788cca75067960e1ebbf189e551784ae4f2379e23329d419e98387aefc627a5e23329d419e48387aefc6279144892dd3f8dd788cca75067a20e1ebbf189e8788cca750678a0e1ebbf189e28387aefc6277a0c606db8e8dc788cca750679e0e1ebbf189e760803d316a71205c3ab1df9c44369edb80236d4fee55d389e67fe7279252799e23329d419e18387aefc627860c0b8f38d9da2946f75a8e571d89cde0898eb]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end33 : Prefix d6q0 d7q0 ar3 33 :=
  pushBatch wseg7q0end33 seg7q0end24 (by decide +kernel)
def wseg7q0end42 : List ℕ := [0x5e04f9d88e04543eb8395e80c5c28743df6380d0a4872a88f96c62fadd9e81609630fb15a054ebb8293b2385e23325f619eb8387ae04e27ada595298588f86c63e5cc1e8120966bb6b5a044ebb8671b2385e23329d419eb8387aefc627ada5952d6388f86c63e6c39e8120966bf495a04,0x6709b150d8061dc090e2860197924ea7d58565f48c3c2ea1596ed5f500d8e1828825d8ce7ae0e1ebbf189eb58548a3cfa18565504d8238617511956d4e079d0483126e81e5e6a65da061c581a5e084b87169654b58e2161b18f9b0e7858,0x695dd0befe389b171b0a6e8e2,0x8152ac14de38a0948d4e1c8e2,0x0,0xa29061a958e551224c6c7e0b944822c18f8ab788c5579867c60e1ce80389f169645f72e23ddb18beb767a038258c3ec5680db245c39059e4828739f2ce79144892dd3f8ab788cca75067c60e1ebbf189f16964d46e623ddb18dbf647a03825938e7d680db247977e59e48287aeee4e7910da7b54018e478751a764a7d20dbffbf699f4788c5579867c20e1ce80389f0788c5579867be0e1ce80389ef836ffefda677981ff24b5a9c2817076c37e709e23329d419ef8387aefc627be0dc1cfe499de6080b3246a70a05c582e9f9c24352b2b5b65913990d43968ed,0x19ffa88d5383e682d183bc60f99246f4a068e966e0183d860d20dc1cfe499fb66c8dd3a4a0d20e1ebbf189fb66e0183d863a1b18bef54788d837073f9267e9b245c76e588d8387aefc627e9674bbf43f88859ea2ad43a221665c257b7891837073f9267b60e1ebbf189ed1a041062f6175aee6b3837890837073f9267e5af439f9068908387aefc627e57c51979d88a94352a95d4a1819b2374e92874837073f9267e19b8060f618748387aefc627e1199584ad78e78387aefc627de0dc1cfe499ec8387aefc627b1d423586328a96c292db50a25e0ce49ee539df835062bc8a77d17bdbb0d48944b4320376a2d92edd1d1e58b6,0x52094f19960f148df1480383c34402f3b123b208d8c71bf8ad83707301a67f6087bdb0f08ad8387ae04e27f4d102464668ed750a976a6a3a9d3cd719cb8ea5efd224f962b14484b45f18eb750a9a31fa3a9d3cd7cbaf8ea5efd2604562b14484a96a18eb,0x19ffc51ce383764dc1454061de0a209763387583873a00e280605c3b2d9f88c5dfbb5db7e1ed42e94fb348f1836f890aa6800cd405a5678ef64dbc657061de0a1ec37538758387aefc6280605c586c7f88c81c75543823ba0e1ce80389fe83873a00e27ce0b7f17ed29ee8287b0dd4e2360e1b0c5989fa5dfb851d5e1ed42efdc72c8f183707301a6800cd428fc0b8ef828825d8ce2360e1ce04789fa817161b1fe18dafcae236989c83873a00e27fe071d550e089d81c755438223e0e1ce80389fc83873a00e27ca0b80f533a9ed81c75543822420e1b103789f981c6af89e223e0e1ebbf189fc8387aefc627ca0b838c1a29ed83873a00e266a071abe2788908387ae04e27e6071d550e08f01fca035ad62d87f2ed4a898b6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end42 : Prefix d6q0 d7q0 ar3 42 :=
  pushBatch wseg7q0end42 seg7q0end33 (by decide +kernel)
def wseg7q0end51 : List ℕ := [0x1a0018e6e3817510ba244261a942e88b1768f3836f890aa6809a2192bd218f234943229361e94434b453d86a50bbf6b3da3ce0dc1cc069a02688734eb863c9b0a86e5168ad8386c316627f4d2548400187a4d6517f4e60757bf4981158ea5efd9620063a970703b8788f5,0x1495673c9e3d05653c180c8f420a70feaca3d0869a643978f42cc1be30fa2c8b7051d5238b238d366df262c8e74bc00ae8b214960cf63e3d05656586748f420a7b5a46a3d0869cfb1ff8f414c8b3673a361e894c21018d87b24b9a79a3608369705598d838aff3890e2853752a5eaa8a152d2572c8e285d420fbbfa8a12cc27769da2c8b7080235b8b238d42018062c8e74ea4ee68b238add19e0e285374a1e3ea8a152d035418e285d4187413a8a12cc27adf022c8b708100a58b238d4238d2e2c8e74eb2c308b238add0cc5e285374a1af7e8a152d0346fde285d41870cce8a138af913b1e28537511cb2e8a152d1f4de9e285d41f7287e8a169645f0a0a3005258411658f4159599692a3d0829ee3cf08f421a74217563d05322d50d48d87a2532601e361ec92ee0ec8d820da5df17e360e2bfdd04f8a14dd4ad32da2854b496b92f8a1750842a81a284532766e048d87a2656d4de361ec977fe1c8d820db82663e36057202d8f58c569654a6162300e2be5713f8a14dd44bb69a2854b47e5a1f8a17507e12bda285a59181a988c0,0x7def0b6d1a3adf75f41a778eb7dd79f43c23d480bdafa8c87a7deeda46fe3d4811a9bb5b87a7dd7d069de3d480be7441387a7def0b6d1a3d4811b604e287a7f0822b8de3ac85200a2698ed7ef0e7b5a23ac857cf63388ed1f1652d4ee1e87cb63760a87a1f1683fb0a1e87cb6fbf9187a,0x0,0x0,0x12dd8ee32c82d4bbbec96660b60e1ebbf188f87e9cdcd7c61ba0dc1cfe49a047eb417db021ba0e1ebbf18a048387aefc621c60dc1cfe49871837073f9261620e1ebbf18858,0x1d8f8e01e882f7626fd04660bcea3ad00668613aeba00e8a184ea401152a8613aecf0619a1850da7b6e008f93859b8d9ae07e0dbffbf69a0538882ee02607e0e1ce8038a05,0x763e728562015e23329d4185571a0d38cce3f60e1ce8038a07729fe26df23e9e23329d4186f788c557986155c68229be78fd8387aefc6281dca81712508fa5978dc763a07e0e1ce8038a05788c5579861bda5166543b8fb788c557986161e23329d41858,0xff2a725018315c0431cd1e1c9780d1b461872828824e14e825fe5680dd28ff64f5fd737a401afcafd97590081593ac8c2821d7ac77bc28fe5dfbae201e3f207fc63796885817160ba7e81875cde809e85b658c4483e61a605c3ab1df9e98287aeee4e80e0a1ebbb939e438db0898be1c1f803c3b728855bfc9e8be63f20dc1cfe49a0622712b169e16d9a2f3c18686983873a00e280e0dbffbf699e983873a00e2790e76a582f087081ff18de5a3da05c582e9f9e7837073f92679e0a209385399c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end51 : Prefix d6q0 d7q0 ar3 51 :=
  pushBatch wseg7q0end51 seg7q0end42 (by decide +kernel)
def wseg7q0end69 : List ℕ := [0x510c4209de04de1d63dc729016bf25cb1a22c60dbffbf69a0a71d36706662c1e1d63dc7290240e375945e06dc74d9c199861694d996b261bdc74d9c19986c3a8b9dc45a3f60dc1cfe49a0746b4ca2bd23e91f35c1e0586e83873a00e2811e1d63dc72871,0x0,0x29b694d006408a67d6733290229b663a9ea408a67ca29ab90229680cfe4a1bca5fd2006186f2967dbd82e1bca5fc5b6da86f29b663a9ea1bca67ca29ab86f29b694d0061bca67d6733286f,0x0,0x0,0xff2b2d1b2804753ebc4bc640dd8f92490690381593ac8c282e08ec2440b84035d14c250a01cc34e78301807,0x7bbb1e904201d41c8a625d8077bbbe328b201d41cbb88798077bbb20303201d41c8aca598077bbbe4c8a201d41cbbf075807,0x0,0x0,0x137e23476a9594e0fc9dc5656538614b008959513b9537f65bd44f6eb2be96f4f0b83b602565449a04ebf96f4ef44a82d65653bc09e4f8959,0x1e097d1ebc904466664e05e0fcf98eac2bb83f543a30a2b25c144f6eb2be970,0x1d0483126e90572806e10660fdc947dbf7383f768b9b8aaa0fdd8baba18e83f,0x0,0x0,0x0,0x0,0x68f430bf4e279a3104aa498666c1ede22ba84e08529cc5ca13693b93302e279e14c91929a15834e08ec02855e14c91929a14834e08ec028520cb61fedda0e522b2a9b76421b0e19bbd1a10822e2ffdfe841a261687e2866788cca75068520e1ebbf18a146c922a43a284e0a1fcd496a1383877c75ee839b2496da6fa108288247876840d1df3e0e49076c2130ccca84a085be76e0a126c922aac7a84a0a1fceecca1250894fc6f6419b08e0e72aa1182194cab62845b248acec8a118287f449da8460c0b8f38da0c239a9d6242821edc706748a084ee19af8be1f93ace40b9387e,0x147fb7a34090a1a0eabcce656d48aa57ba690a7849d6e8a685a0d12edc00a16544067d48e90a00afe7c7fa42695802baae4243cd12312090b53f6ee1d22851ff8a00ea4a14546344c7fa852013b5b95aa14832d22989e839510e220b1a10802f1aa0368403cd13026290b53f6ef5962851ff8a05db4a145463459b62852013b5ee34a14832d23d4de839510e26fc1a10802f1bdc768403cd12a7b890b53f6ef2942851ff8a051aca145463464fda852013b61b52a14832d23a4be839510e263b9a10802f1bac568403cd13456a90b53f6f133c2851ff8a0d44ca14546347f182852013b683bca14832d25af3e839510e2e659a10802f1db6d6840674b9fc5d95b540949276e909ffd36d137a42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end69 : Prefix d6q0 d7q0 ar3 69 :=
  pushBatch wseg7q0end69 seg7q0end51 (by decide +kernel)
def wseg7q0end80 : List ℕ := [0x68205e05d2431ac7be5c2390c6820f17826431ac7e338b890c,0x8017f00842006045de4af5801,0x3db18f17e2104fac460edd8413db2228a36104fac6aeb72841,0x0,0x75484be21e435a53d28564a436c4de5804e90e090eba3c1a434ef74262f68a14fd3c0536a287fe082324a8a13bdf605b2a2853f585c8ae8a1ff845f987a284ef7c5ff9e8a14fd5cec60a287fe105cef28a090545caed9c67bec3b669671a0ba3ed7e89c64ef8da72028a14fda208f9a287fe21a41568a0904901b2b9c67be964a78e71a0b98928269c6606dd5aba687e057a0d06ea1f835d9588e287d3be3c429da2853f69ebc5a8a1ff88c3672a28241485fae2719efaea8d709c682e86a2ece71981b5004d4a1f815deda96687e0d73ffc23a1f2413f71f3e719efac6d6879c682e7db532a7193be4fc282a2853f6ecbbee8a1ff89fb657a28606d0f57c687e0576f3b76a1f835ccf350287c904da71999c67bea8e014671a0b9d37e949c62415e012ba719efb4113669c682e9c446a6719a590b78fba436c62c94eaa90e096249758a43,0x50ff868f8a0853aa7e7b2290e788c5578aa85e0e1ce8001a1734a6611f8603de1fc40d39864788bdf1dae87a0e1b0e942a1e34a7fa925a03de1f95be25864788c98576a87a0e1df37b1a1e6c59b12fc24914ff596ec6a297fe8f7d88a8a5b16aba9b792453fde957c28a5ffa5edd4ca29,0x51fd36e39617da55d689aa95f5177b4fe6a17de1274ef90a188344b8459e861510147e4aa44802be4169a9110ec12ba019105fd55adee68e6031821d3ea39435207dbd244182002e8d4a398170b939668e48feefe156a347bd2e3c03a8d17098474ed8a353f6ef59627a1ff8a05db49e85463459b628b6013b5ee34a2d832d23d4de7796fe9b22898a353f6d45a4a8b5ff8999deea2d54632ff8b67a2013b085899e8834d5d80e2779445fb163792353f6ecbbee891ff89fb657a24546347f182892013b683bca24832d21376a869a3b5244de95f5409499046911ffd36eb6da44,0x524d69636643d5131eeaa390f,0x2005efd779848811748817a1206726d2cc784a1dc7d9416e12a005bde089848811680a5ba1216e8fc2ec390e8287b0dc7285e0e1ce8001a1719c99c5936128771f039e184a811748817a14a005efd779852811680a5ba14a005bde089852,0x0,0xf6e397d2d84a3eb86f184a1297924f2a079125f48c5cbb24497982a1a5e911605fbab0a24446270186168871c9a2aa6aa21d44681308c86d531917095a1b5009fb8f3a81a412777607e069ae1177f4c8648287f4b2b287a0e1df7591a1e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end80 : Prefix d6q0 d7q0 ar3 80 :=
  pushBatch wseg7q0end80 seg7q0end69 (by decide +kernel)
def wseg7q0end89 : List ℕ := [0x5df73efefe4617724b8872917788cca75068760e1ebbf18a1d34323a11ee459e23329d41a1c8387aefc628710d67a9a339283b862e4e128d1f59e25e8ea3467ce4e40c2455e23329d41a1b8387aefc6286d518b27b5b9e4804e5c0ade790a49a22c1c91453f9427f328c5ff9352728a31511b00c45644de091bc027a2e831f5387fa8b9e14c91929a2d834e08ec028b60cb61fedd9de607f979e768b205c114d22a2c836f577bb28394fb95e571a067fd9e9b33681982020655da2381712f2b8a88e0dc105caca1a5463b1ba2279e013d0f5e49e7434df411825a53b8fe5b09960,0x5b6d9b716646da3104aa4989a78246f009e88e0c7d4e1fea23693b93302e269e091bc027a24831f5387fa891e091bc027a25831f5387fa8960b4221bd1a1a505a3ff5ca469e091bc027a22831f5387fa8896fe9ac5b991b788cca75068920e1ebbf18a24788cca750688e0e1ebbf18a2383704172b286942f9d68d191a788cca750688a0e1ebbf18a2250bd1c20f6465803e22b56a21810036436e88581a34a38ea21815980244e8860c0d3c285a1950a29b242a2554234ce9b7895,0x16db2c48af91e5c0f4fdcc24797981dd0d791d78758e117289e0dc1ca633a27788cc97d8689e0e1eb8138a27693c58445e471756a1bac994e6c63b43d2a8c20965f52f8a305d88ff66ae539b248aab1ea308287f3bb328c1756a1d9b994e6c63b534aa8c20965f90d8a305d88ffe26e539b248ae8fea308287f4b2b28c1398bd7f1e965,0x43268cbd424891761366249205e40af2492484dcfb1c4688b883704172b28a9ad30dad7c91f50ff55696e53d43fd5b72b94f,0x1703bb6422924693b93abee208e5f25363488766829a695e2e60e1df7591a29693c58445e208e5f3dc9428876682cb8f7a2e60e1ebbf18a294e2326bbca149388ee8b87852717db07fae1b5c5f5fd66486d786c127f7a2a1e1b10e9658a8,0x3477f1639a4959b819bbc992066c92c54c2480d1e14ebf492566e035c90a4819b23ecba9920,0x0,0x0,0x16db66dc599275e5c78e29e4994dfba70ba9e37f6a7be05a78d6e6e98f0992753b1989dce899fe74aaecfa265b9b417ade49d4ec979853a267f9df07ebe89978141f3f292653838dd2d2899fdbc7fc10a2678349273528ae0cbddbeaba2b82cab61b4a6894ee23f4e19e37fa421f0f678e0ba2c910a9a253ee56b2e6899ff67a3415a2682e933b69a87ddf6da6e049665e041180de4994e0fc7e5aa267f6f8416da899e0d3d878aa2b832fdaa5868ae0b2eb55d99a253edf515fe899ff661ccdba2682e86f476a87d4ee559be59e37fa4e88d0678e0ba76e7789a2788c98576a8ae0e1df37b1a2b82ba647c6e87e0cbddbeaba0d836f56843268a0dbe228739a2542c2cc4b6802005efb889a0077dc2fd86259950b1799a4a008017f08402801e1624f5ea966546604771a80201465a522a00]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end89 : Prefix d6q0 d7q0 ar3 89 :=
  pushBatch wseg7q0end89 seg7q0end80 (by decide +kernel)
def wseg7q0end98 : List ℕ := [0xcea30d9608764e600f2eaa2f115f6626d292f8387aefc628cd42f29bf7b851639b4740062ba0e1ebbf18a326c9140b49e24e0e1ebbf18a3019efee69122ece4a2f260992e45ca8521c6149cf769117392c3499cfc70e1b5d0906120092d7e23c89d162a0707df75a392a,0xceb30ab388ba345022bc062e8e139246998ba7b71c1518283cd125d45818ba374811b6222e9e8fb9aea59db823a90d15e4c1ee9b0b7eba207fa4e87a1e881d4573aced8ef3490bf8ffa2ea0738edcf39307b71c15182880df567dd0a8ba7a9c7d60f676e00c5bc091a2038fd8d8cbe2e9ee9b0b7eba0f7fd9ea084a882013dacac9a20753a9079aa3bdd5c76a2518ef74de7124da3bdef44158919303a8dfafd122e9f5c3507aea203ad43e41262e9f796aaa09a208099b6256e76cebf28a6dd8ba7ddad73b12881fe93a1e87a0f834e08ec02881d8e857cb38ef3b42e5df8a2e9f8868be79a20831f5387fa88200c5bc091a0f81590939ce76dd7cdd84928ef78707322223bdc77f4f0338ef71f553351a3bde06c8ca778ef721ded2cf63bdc590f04658ef,0x67f4da35164d17724b887293259caa539524ca0a1fceecca351cbae4828a4cdb0dfeecd99317e20de61768d066f4ff60a9336839721b9e4c60c7d4e1fea3468985a1f8a13d3af756b9088b7e20de61768bd172a148718897f33a3c8fe772013b5ee34a31457625eeee16dff661605c9e41e22035e9a4a60564e9831a101eee28024627d42f47083d88b6399e706f613e0c7d4e1fea2f43cae2258a2260d3823b00a3183322d7566770748498390929825893bcde840fddf1bab385b7ddad7d2527911bcf7c1b192b8287f3bb3288a0e1ebbf18a228287f3bb3284867c38024a89f,0x10c7c2607a84643652aa74e11a0e1df7591868831f5387fa8d9a0e7a415584762c6800b5a1720d24b0104849626a041a1a1719da12236a84782eb86be421255e8813b5193566cbc9590a4be0c7d4e1fea336711ef5e3e4be0d3823b00a3353336ab1ee4b14bb3dabee92c,0x176e9df17e93851d0e7558211d7924f2a07938672535d40a4da0c7d4e1fea376c37fbb366200cf8b34ff993b6c63e5634620145c9fdfbc8477f339edfba07942f47083d937211a2e30de2ba0c7d4e1fea32672535d40a148879cf69658ae836ffefda68c99aeccadf6852,0x144b64567e93a14e38ad296171428306d3293a81b9fa4e62201b24502d278a0831f5387fa8e1e0968f1449398259ae71fe2005637119a585c784e477cb64e4d1793bc1f8a5656977af964ba06e7e9398893834e08ec028c20966b9c7f893836ffefda68c194513ad6592e,0x0,0x5e065fd9b22ed19c05684186d67a8fe1a0e4e57b4a4fdb18bb462b3de6f64ed8e168575c849440c1b5b8e1b596772fb5e8496aac047e3e079a23a25d659395e065fda8e2ed19c05687886d67a8fe19324e57b4a4fde88bb462b3de7d24ed8e1685793849440c1b5c6a1b596772fb958496aac04828a079a23a25d2e939,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end98 : Prefix d6q0 d7q0 ar3 98 :=
  pushBatch wseg7q0end98 seg7q0end89 (by decide +kernel)
def wseg7q0end113 : List ℕ := [0x141cbc780693e33b6c026a24f579483d46c87c788cca75068ee0e1ebbf18a3b788cca75068ea0e1ebbf18a3a6bdf34332a54c8dcc7c1cfa407b4a43421e901a5946349b93c60800ba3528f205c2e4e59a3c297e2aeb06541518d166d8a33804ed7b8d28cd68a724c9395253ef08e88a81dff6a6c17ea074ec180f7ae545820037e93a328170bb90628c939356204496c,0x5bfa3b640a4fd6e715afbc93f599cdddc224fe056424e73a3d,0x760b2dca8611596fdae8fb8435e6073f5be14dfc6844a7a808836ffefcca8f92e527d44584475c101ea96179a4f67bfdf867,0x1892577f2e13841fb83177847695b587d1a505acea97cc584a5aa6dcb1662f5ffa5edd4ca3c684394be5612886936e2ef88a5e6a344b122f47bc46edff88a474dd03d76501ffa5edd4ca1e21b88a3e4e13a0e1ebbf18a3c8387aefc6287857ac13c1184718a30ed952124905b78e858494e56944ac216114706b71992d52d844c1ba1611c87066ba92d,0x68c4130f6a1414edcf952285a6af94444ea5098fe2be3c28be836ffefcca8fdab18758ce85e5d9d7734ae151269ea3bec873,0x8017bf5de612ce5d6749d68438017bf5de6169abe51113a8427fa2d071fa12dfe8b41c7e85a39d3d9867e10ce2b0c118393f81590939ce8f5ad004015d8423070234222150c21c06bbc854,0x0,0x0,0xf6e20ea1f9441c907c0d7e16561509e29f8836c4157006e205bc3f257109437ee9c12b82905ec70bf1dda40693c58445e165f4f6eabf68bf836f87ab2a90187d481e3d94962e47db17a229aca3620a88fa5ab75377fa4e5bc3f257108bb696519c9ee1e4aba46942694948339e39de521fb9e7e9e39eb66bf477cb61e20a1fd2caca3c7fe94a4f168a608b8e3ba585c4cf0fc878e4b8ed04217a686f,0xf72bedeb084d694cf348ae5154a433ddfb8847c2e3678068ed03900523e88150ff55696e2108cb55e6c99467e7a6750368e90fc3c727884d8170b939668ee0e1df37b1a3a483a12e986205ed29078dfa407e00021542229ee5a029168875243a90ce6201393488ff68807b9680a45a229f800085508877b9680a45a4b942af8e6758717e000215424b9518eccb58871,0x676d821eb2194fecbcba078a4676e159106194fece1969c8a47637c33f5e19dd8de48650867,0x13b7de5ada8435177b90ffa065cd9896f1d80e5bfa39f0ca51ca6f6f52ee8a481506846b614e05c2e4e59a3e73821080561120541a11ad9543d883ed7ce179e07551f3194f,0x48a227be2178139c3a23485e048b7a86a617813a19a4e585e6897cf3a0a179a4e9b142b85e689893d27a179a4ecc3a4785e,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end113 : Prefix d6q0 d7q0 ar3 113 :=
  pushBatch wseg7q0end113 seg7q0end98 (by decide +kernel)
def wseg7q0end134 : List ℕ := [0x7be37b45b210def8eb1af384302a102e0e210c0a84d01bf8437be37b468e10def8eb1b2a84302a102e1be10c0a84d01f6843,0x0,0x786810a6ea0417d00e120981b5e4173bd0206de22f7e16a94a768c9c1866529ed81fbfefa2773982f4052525c2658abde949788bdf85aa525da3270619949788bde270a529da326ae7194a7b607f7b7e89dce60b94c8949709961c24a525ca7aca2c18108287f3bb3289e0e1eb8138a275a76bb41be06de22f789c2949768c9ab9c652569daebe6381b,0x3fb2d256b2531f635df5e587f67f4a90efa530fed708c6294d6469f1ee42219654bf14d294b5e45532b4250a05c2e4e59a3f74b2529866555cd985df5687367f4a90efa53d9428a66bf873,0x584ffefa0e03970a29c1dc8078237200f2615d47fb7a34094c75360156de151d4d8036c795682372106a615d47fb8001094c753600db1e151d4d8055b792181712f2b8a8a9d4d8055b7956,0x785a1b282601de1c558ad880783706f813e179b431ab2f994d8387aa847a179b4eb8349794d837073f926179b431f2ac894d8387aefc62179b4ebcac6694d22cf8a82ce47c8b9b1618291f,0x0,0x3350d33852480e4a5d6e2e94c6515076e2e530db56f762785a41d0a2c7f61694b0aa937280e3350d33776480e4a5d6e9c94c6515076fe6530db56f75f085a41d0a2c71a1694b0aa944e80e,0x0,0x8387aefc6253de23329d4194f838592592e53de22ab747494f,0x7e9cdcd7c619d8b6eafe8f8737e9d0dfde219d8b7286e328735eb374584e1517ad0e3c2f854,0x36bc265aaa109e22a7dca685436a2ceb43a109e1c51f30a85477f3666046111e16313e81844,0x5fcd2bc5aa55202f7656ef9545fcd5cebc655202f82a076954,0x1888433f965546225a890f95512642a8ab65584992335bb95682af47342a1ce0ac02f326873,0x23cfdabd925588fa5984f39547002a622061110cc7bdb558444e64c508de55d1c2e87d779562b907393ba53dc87f8b0648676b8b3a677653d17a1f85b8867,0x0,0x0,0x1d0be3b5d683f,0x828825d8ce0fe0e1ebbf1883f,0x20d2448e5580a,0xa8887c03180a8387aa847a0fe0e1ebbf1883f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end134 : Prefix d6q0 d7q0 ar3 134 :=
  pushBatch wseg7q0end134 seg7q0end113 (by decide +kernel)
def wseg7q0end143 : List ℕ := [0x44bfe6a9de56d13b972c1595b444a678eee56d62f0ffe1d95a8338f6933290963aad7fbb95a835031966e909112b276c995b58bcd36aca56a0ce49ee53a4258eb49714256a0d418af22a4259d2efcf461f967a8ab4a087e5997095d261f9665cea0d087e59d2f2a8e21f967a8b6b0787e59970c36c21f9665cf573787e59d2ee28761f967a8a4aec87e599707b6561f9665ce371c87e59d2eefe721f967a8a806b87e5997088c521f9665ce6c9b87e,0xce88796da8af33d09461e22bd29bbab84a95f7cbe78d6ca57a0cdf24bb2a447cd5b3da0657a0d3c10c81a444a5d0a55b22992a8aed7d98a64a6fd4d4ba57df2faa650395e8339282226911f357925d295e83506325629117e003610f95d833795b1b280a0d3b42d3ba0270a47bae2a58129738d6718a64aa294637a299c2992aff29605fa5afad7a2397ef3aac2d88e6bf0f655b6571f2f9e35b28955fa624a9d62397ef57eb4488e7cbea9940e255afc84432395c,0x80aef0b46218a05c1db0a8862811d1bc7e258a0b222d802a426bd1d65212585b18beb730961811d1865a218a05c1db0a896b82c93119aa911417c32bec96780aef0b4625ae0d3b42d72a4482c88af80e7f54494b942496750bac668f259e05c1d590089f5095e9d3f259e02bbbd57089f811d1bc7e218a05c1d590096b82c9336fca911417c302ac96780aeef55c25ae0d3b4c2faa4482c88c56ae7f54494b6ae4967817076c2a258a0d418af22a42833927b94e7f60e1df1d7b9fd6c091b4ff258542eb277f4967817076c2a227d4257b52b496780aef0b46227db02477668961,0x1a593597589646964a53746591a59468cb19648387ae9466585a5952bc3996183877d6e4a585a594672b2961696519caca5920e1ebbf1896169654b58e25860e1df759196169651a32c658579a8d50db9637bc9edafea5718af938cce95c7bca1ed6065718af9fd65595c7bc9784c6e5718af7633ef95c3441c87b32074d107e685381d7bc978b46a5718af764dee95c3441c81336074d107e4e5481d,0x306f2b29259463f2ef0529654ec8c86b325953b24aadda965,0x7b04aa913a1f810a40ad0e8ea707ded4746239c00a988818a6042a2998e23a9c1f6f084a88e700339945a298158be83078957b0479dd7e5a1bc44158069696f1136863623885fc6da9e9672f01abc02227c7d4a1c1e096a6f1105601a23885fd324259672f01dce63e27c7d4c69e7596a0579fbe3f62b025437b3ac895215f3d8ce258018b2e5ef28ea1ceb5994e63c88c69245b0967062de060723a873ae2aec08f2231a7a3cde59e0e1ebbf1887e20ed6682d6581c1f6f084a9697870c158b6299e1c5532c28a62b62c74c4a27cad8be1c9989f,0x349a3e54265b4a67d6733296d44040aae9a5b10ed55f82496c,0x660c5f579a5b9ef25e131b96e7bca1ed6065b99cb1b92d396e,0x2cf645b00a5b0b3d9db58996c2cf595cece5b19b3e0759896e66cfe4229a5b8b3d658db296c66cf823e5e5b99b3f922a596e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end143 : Prefix d6q0 d7q0 ar3 143 :=
  pushBatch wseg7q0end143 seg7q0end134 (by decide +kernel)
def wseg7q0end157 : List ℕ := [0x8e29c98d296c2778518e8a5b8bc9f0c21a96d277820686e5b8bc9fd0ba196d22715bfc465b08e29cb56a965277820686e5b49de1463a296d,0x788cca0d0a291da36df1418a46f4e816f6a481e232639bb8a4768d869eea291bd387c8cc92037aca72356024deb425be38097eb40eeb5a55dfacf7714f95747b635dcd619d1edb253ca86740b975e2ee19d02e825550867,0x46b52ce0065c11ad4b1e02970,0x5379164cc6029fd92a1a8d80a53797898fe029fd942ad9b80a,0x100aa1e0f685a412a0ed75e1691e56be99794b40a0b81ff61691dfa9585094b41b69f1f26169e99d62148958480b9ce4c655920e5b4c679563e82d1e15e52d1a77c5d3385a46b451207a169f995fae90958440d7c1586559f9f16104f95881590939ce82d0f80968ff956463a5d4ae6559177cda321956,0x1520fbfcae291889ac6abc8a4580d943436290b1935046d8a46f8b0c201a52c58ea215f28a44e2cd3f4b21007f8b1d70094b44c23881da290d74de961f94b22146f7cf652d6900c83808a43b514cae5a52c547f0701d8406e726cfb7a29105da301fe94b668bed5e8a291176f1373d8a42e97ecc7ee291c2942b5518a4,0x10279f277c9700ef791451e5c9c68165260970,0x4f0b6a504a5c93c2e6dd99972,0x1a1c6087a0fc167faa5b283f6e53b7a04a0fdc94770ba683f,0x176dcc5d359715e43bb3cde5c5794a16b269715e69f16df65c5794cad9939715e6a35ab6a5c5792ae12479715e61c2271a5c57980c9d8f971,0x652e584c697368bef5bd165c9973c8004d97265ce5d08665c9a2df6c53a972,0x0,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end157 : Prefix d6q0 d7q0 ar3 157 :=
  pushBatch wseg7q0end157 seg7q0end143 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv7q0 : Expands d6q0 d7q0 ar3 := seg7q0end157
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert7q0 : Cert 7 0 d7q0 :=
  advance (by decide) (by decide) cert6q0 complete3 mv7q0
def wseg7q1end9 : List ℕ := [0x5b6929ecf20396fce5908280e78755e4b9a0260dc10b4bd809694ddf2602035e1d5792e6808837042d2f6021a5952d3db80d788cca75060220e1ebbf18808694da98632031e1d5792e6807837042d2f601de23329d418078387aefc6201e0dc10b4bd8035e3f5184d202de1d5792e6806837042d2f6019e23329d418068387aefc6201a0dc10b4bd80278755e4b9a0160dc10b4bd805837042d2f6005e23329d418058387aefc620160e1ebbf1880178755e42260be0dc10b26082f837042c9820720e1ebbcbb81c41bddf3e92029b0c31f08184f822690d0be13db235460b984f82831a919e13e0cf553de384960690ddaee0120566edc408045dc8f876a603d81eec714a9ac816c5f5b3e6b177dcf55ca80f6036c553fa6b2049dcba839ac,0x20dc1bdd898156b4cf1769e04dad348a733813768db3b52fc8d5c33b17dbcfb768d5168cf3e5da36ced4bcf9,0x0,0x0,0x4d11874fde069d5da22fba818787528a2560620566edc408165f80f0d67605e0a20973d68198387aa7962064f93ae1d2a814454b97b9aa052056888d84810801cdf11220460a20973d682d8387aa7963421e1d4a2895d10802748eadf3f9d5da22fbad02757688beeb4420a20973d6d088126e3ef7b3f9e1d4a2895d02817161a88b41a0dc1bdd89d068027e9c59f3f20a20973d6cff,0x5e52c0733e065a53693ea68195e69fb767a065a5937ff758195e532bce4a065a538415698195e6a66d186065a5952d6388194e4b8442860490d427eeca8124e62bf45c20490d9f6af998125e52c0733f439a53693ea6d0e5e69fb767b439a5937ff75d0e,0x5e0724dafa04da408258958135e050837c604da3ffb2fc8813,0x0,0x68ec425cca089da22c557a8217887c39d120860e0aa091b8217688b155ea081e21f0e7448208382a8246e081da36e0b77821788cca75060860e1ebbf188216c8d55f2220760a0c7c03681d8382a8246e075da36e0b77820788cca75060820e1ebbf188207688acd3c60ede21efc6bb83b8382a3a24a0edb23545bff83a82831a7eb60ea0e0a8e89283a6c92583e7e0060a208534d8018387aa70ca005da2e6e27383b788aadd0f60ee0e164961483b6c8b3957860060a040998f80183808b89d2005b2410098183a82860934be0ea0e164961483a7688b155ea07de21f0e74481f8382a8246e07db23557c8881c82831f00da0720e0aa091b81c6c925cca160720a209763381c8387aefc62071da22c557a81e7887c39d1207a0e0aa091b81e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end9 : Prefix d6q1 d7q1 ar3 9 :=
  pushBatch wseg7q1end9 (beforeZero _ _ _) (by decide +kernel)
def wseg7q1end16 : List ℕ := [0x1417a92ab282969428b5ad20a14496bc73a827788cca75060960e1ebbf188256c922ba3e608e0a1fd2ca782343f3096cb2099e23329d4182a788cca75060920e1ebbf188245e6095fd1343180d891700cfd8126d1f2173f581ef5596dcdc816c82fbcb371e23329d41dbf602dc3cadf5960479c583cd6551c943b2b346580d8d9659d138126e3ef7b44d81ef9d88a9b4816c94f83e6d1425b4299ad176036c9cbcf44a049ddd878d12607c7ad4a66ba05b4a1aae9ae,0x1a50d3fcda82c6b42623a920b20966ad17882b815a22224e0adae4a8a01482a8287f4b29e0920e1df758c824825948f96e0ae0566ff57682b6b92d3a6820aa0a20976338248387aefc62090c241e7e03d0b328f8c3f3742e0966ad178ce2816c51d59b37a0dad90730cde511b6304736f54c69d52e6dbd8159bfd5db452096523e5bd14545cd67e366e2056888893d148259ab45e3451516f82fe59b8,0x684675437a0b9b1126747282e694dd620de0b5ad33a1a0182d76479bc91f429d5204a962d0a19cbb6ad0370077276ced4dc064616425434599583b5235d1676479bc91f455d5204a962d15,0x0,0x0,0x68f4b4f07a0e5da1b05a978377885d3b1860de0e02e0e38837768d8707ae0e1e232653b583883877dd6320e1da1b05a978387885d3b1860e20e02e0e388386c8b6606960ce0a04bc5538338380b838e20cdda361c1eb837788c994ed60de0e1df758c8377686c16a5e0d9e2174ec618368380b838e20d9b22d981a583082812f154e0c20e02e0e388306c922ba3e60ca0a1fd2ca783283877dd6320c9b22d981a583282812f154e0ca0e02e0e388328384fa657e06db248ae8f98308287f4b29e0c20e1df758c8307686c16a5e0d5e2174ec618358380b838e20d5b248ae8f98318287f4b29e0c60e1df758c8316c8b6606960c60a04bc5538318380b838e20c60e03c93368007686c16a5e0d1e2174ec618348380b838e20d1da1a411158347885a28b7e0d20e021c4b6834,0x147eb6b3af8485df5c3a7fa11de22ab743d843838592585210d77df81294847788cca750610e0e1ebbf188435bfb2077ca119e22ab743d8428385925852109e22ab743d83f83859258520fe0e164961483d788cca75060fe0e1ebbf1883f8387aefc620f5a511c98b48455c2e9314e6111e22ab743d83e83859258520f9e23329d4183e8387aefc620f9806c90f429fc810bd1d31e7f20e163732e8018387aa70ca0050d9bd45f1890788aadd0f61060e16496148416077787d0a01605a0984c78058367385a46005b2410098184c82860934be1320da7b375483c4371844f86241e23329d418418387aefc6210581eec714a805816c5f5b3e0160dadc68998016c925cca161320a209763384c837042c9820f177775ef81886788aadd0f61020e1649614840]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end16 : Prefix d6q1 d7q1 ar3 16 :=
  pushBatch wseg7q1end16 seg7q1end9 (by decide +kernel)
def wseg7q1end23 : List ℕ := [0x177b64c7ac860695ba8ee4e17de23329d418598387aefc62165a5377c98085e788cca75061620e1ebbf188585dc8524e66175e23329d418538387aefc6214de23329d418518387aefc62145a3ffa11d385c788cca750615e0e1ebbf188574178c18ac216de23329d418568387aefc62159e23329d418528387aefc6214a0e1ebbf1884b788cca75061420e1ebbf188508387aefc62129e23329d4184e8387aefc6213977dee2a5e85a788cca75061560e1ebbf188556c904026061360a1824d2f84d41bdd6472f0e53ab415dae887788cca75061520e1ebbf18854,0x177b64bff086b43cb280d2a1a9e22ab743d86683859258521990f7034b6a86a788cca750619a0e1ebbf188662938c84fae1a5791b6eea48675ddfc7adde245e22ab743d864838592585219177b1ce18f891788cca75061920e1ebbf18864,0x68e781c86a1e50f2804a02878788cca75061ce0e1ebbf18873694ddf26021dd77cb54136876788cca75061ca0e1ebbf18872788cca75061ba0e1ebbf1886e8387aefc621b1e23329d4186d8387aefc621b53b0a4dbae875788cca75061c60e1ebbf1887150bf8be9ca1d12071b1c119c27f02e31512709b24973285861828825d8ce185777835595894788aadd0f62120e16496148846c9040260614a0a1824d2f852838592585212cdaa5a3cd1892788cca75061c20e1ebbf188706c925cca161420a20976338508387aefc6212977af804f5889788cca75061be0e1ebbf1886f,0x5063f2149a20d44c659d44882788cca75061fe0e1ebbf1887f69598c49622056fdb9cb458806c904026061ea0a1824d2f87a788a4b8496281e23329d4187e8387aefc621f97052b86ac89c788cca75061f60e1ebbf1887d6c904026061ba0a1824d2f86e83859258521b1b2497328586d828825d8ce1b5b24973285862828825d8ce1894757be21f895788aadd0f62160e16496148856c9040260614e0a1824d2f853788a4b849624de23329d4187c8387aefc621f1b24973285851828825d8ce14542966481188a788cca75061ee0e1ebbf1887b,0x1a56ea3b9388f6c5a44590a23da5663125888f6c5827b41e23cf6e8a9d9d88e3eb9b39a0a238de89b0b3d88a82860934be1ee0e164961487b37b134a6d222a0a209763387b8387aefc621eda511c98b488d6b4384a9fa2359674f525388c669cc66ce22311391e75e288982860934be1be0e164961486f44f77b9a622260a209763386f8387aefc621bda3ffa0cab88882860934be18e0e1649614863659b2531b222d9a6ab955188b5ba2c2f8d221e0a1824d2f854838592585215196750757088b669ccaf95622d6e9bf114f887828825d8ce1520e1ebbf18854,0xd1a76afb489b39678870b626d794bea7a989a5f5283c23a26944cd5d2498995431f2b3e2265cab14a31989771acc968d225d13e03c332891828825d8ce1920e1ebbf1886471acc968d2259cab14a319896,0x5bfb2077ca27977e8cafbc89e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end23 : Prefix d6q1 d7q1 ar3 23 :=
  pushBatch wseg7q1end23 seg7q1end16 (by decide +kernel)
def wseg7q1end34 : List ℕ := [0x17983119bc8a2605fd6ae1a289797a9f0818a2605dba092e289917e7e54f8a1655f28b8d2285ae38e04808a082860934be1fa0e164961487e6b9054b6122820a209763387e8387aefc621f9709b8b03c89d6025074f422759ef53762a87582860934be1c60e164961487167b6f7e82e1d60a20976338718387aefc621c5512e0180f86882860934be1960e1649614865763a2fe85a261d4ea9b131898520cb2b75a1720a1824d2f857838592585215dd8f9a4c55898753ee00dc2261482a5854085c828825d8ce15e0e1ebbf18857753ee00dc2235d8f9a4c5588d,0x67f58e22ba279a3d45d19389e,0x19186df0278a4656140e432291917da7ce38a3655ef3172228da3a54eee289f67e9ca97f627d9b2f342b986a828825d8ce19a0e1ebbf188666468afcee626d95a0e3c9e89b7647d5f486269d5213343c89a,0x0,0x5bf3b3b5f62a143e33cba68a778882ee0862960e0c4d9f88a550f6b2871a29de2292e1258a58385300bf229543d940e9a8a7788aadd0f62960e16496148a55232db791374d80595e0d29fe810705195e7f9806a432a39fe810b3e60a27f9806c90f429fe810bd1d31e7f9e15539635dc1602d928ffa7f60479009839fd6079cabe1a72605a9e150b9c9607a2d0a6672605ab6a81e9c9785987a0f770580cfa1ed39fd81249611627f581ef9d88a9c9816c94f83e72582020bd6e9c98171308bce725e1686c4e1dc16034ad13fa7f604956aa839fd607c7ad4a672605b4a1aae9c96080b41bea72605c586c7f9c9,0x16fce0a3f18ae43b1d0710a2b5e22ab743d8aa83859258522a90f1348cf88ad788cca75062aa0e1ebbf188aa6b926ce2622b13ac643a0d8ab788aadd0f62a60e16496148a98384a4d23bba12073ff86ad237f0376867748d209e3c4d9d237f0e05b83348d7753389b8dc6602dc3cadf52a0479c583cd4a5dd907734f71980d8d9659d4a8126e3ef7b5290ddc32c65dc26034a89c26d3a049558c8eb4e,0x0,0x1ae42ca2a78b16c903bae322c5ae4b3cbab8b16c925852422c5ae49b38988b16c91f605f62c578fdbc08c8af5f3ef825c62bd6ea7fa1d58ab82838a444e2a60e0c4d9f88a95bac1b29ae2ae0a169ba178a98385300bf22a56eae1edae8ab82860934be2a60e16496148a95e59b63c5b7118163220e0dc45e5def847b7118174072e8dc45e5e82f733711817654f96dc4,0x6b901f18222c9b23ea0eed8b26b8be5d0de2c9b22dbbd1c8b268eb2b904a2c19fae89b2d8b0825236662b71e054ab50a5dc7824dfd1e0b71e0539cfe9ddc767e985c8a7715a3a43bb0edc5,0x0,0x33aac49b9e2dcd0d89b2d88b76b42623a922d60ce3df4e08b332e606db1e2d0ce229012a8b432e63801122d0ce2354aa78b464f971f7437219272175dadc8443843269359d10e295cc1d67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end34 : Prefix d6q1 d7q1 ar3 34 :=
  pushBatch wseg7q1end34 seg7q1end23 (by decide +kernel)
def wseg7q1end45 : List ℕ := [0x48e57e98a6114c9a5455578456127290422299e4c47cc0b845326928b6ee115849bba1988a67930f691be114cda202d198456d1f1cbd76114f85b913c88a66ed1dd542e11523ea374d08a67be30f25ee1152396c09af8453368dae0ee115b47ddba7f8456467ecdb16804ddbd17ddd8b63b06cf18368059f2f2ea27a014720cf1c3e8051486f01478b64025672df6805ffbc70d3f8b6376f45f776805148c481fd8b640250411c6805ffc1c8df58b6376ee2db46805ffbc70d3fa016964a4ce6e2d99f32fa3d1a014721c202e6805ffc1c8df5a016467ecdbf2804ddbd17e148b63b06cf19128059f2f2ea5ea014720cf1d1a8051486f017e8b64025672ed2805ffbc70d768b6376f45f852805148c482348b640250412a2805ffc1c8e2c8b6376ee2dc22805ffbc70d76a016964a4cf4a2d99f32fa408a014721c203c2805ffc1c8e2ca01,0x0,0x177b64bff08bd43b1d0710a2f10f1348cf88bc8366ddddbe2ede22ab743d8b883859258522e1e23329d418b88387aefc622e1392db6d818ba5094e528c7ba52073ff86ad2c7f037686774b1209e3c4d9d2c7f0e05b8334b177e55568ede4602dc3cadf5220479c583cd485e0601329b79180d8d9659d488126e3ef7b520d200a7262dd66034a89c26d3e049558c8eb4f,0x68e877871e319d1783ae828c53b98e7a39630e0e1ebbf188bf392e361f2a30915c50f78d8c18387aefc622e1bde19362c8c050c081a87fa5d80027e5aad3f810724612f4b1d5c89d0badcd3b9d8d08bf5560479c583cd4b5dec73863f5b1ab797d621d5047fb6d6a12a754434a6037d68768b393d6ed514acdd09f5a13,0x15d676dca48cb39211e9cfe320e4a644aaa8c85e532bc4d63295ef7d5ffceea,0x20dac5c9778d03b98e7a39633a0d9304ed98d03ba59379623397e03e722c8cd838592585231e0e16496148b9694e104c3233d5b47db0918cc83859258522f95b36f5e1b8cc8387aefc622fa0e16496148a97b227d525763ceffba1132d3e7f03768677474f025dde0fd3e7f0e05b8334760d9be6b9ccde5ddfc7addf774ee763422fd4c510c33d512a854434a64f1a2b5dec73863f774ee97fe676d4c50ff8800fea85442c33c5ba2b512685a9737520dac5c977b5156e0c8ab2285d5bbe44976a17,0x7d86eea58a351c5c26ec5d8d1651523481a320a4e3213eb8d33fc2a85ddfb0d77e55568ede57d86eea58b785c5c26ec5ddd5,0x15656e6cc8d205595edb123480d176090b8ba5e4996a972349792667a548d2,0x5a789e546234d69858d4498d3533899a242329facfb94b48d353215e9f06329fa72cd3e58d3,0x0,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end45 : Prefix d6q1 d7q1 ar3 45 :=
  pushBatch wseg7q1end45 seg7q1end34 (by decide +kernel)
def wseg7q1end59 : List ℕ := [0x20dc034d058d95f472ff70a36179270dde18d8801448c5b235d93b00621e8da6bf56d575236a0a1824d2f8d521720b7d8e3060e0d123848b81e82388d8a3060a1fd2ca78b8468b6e25fe300f85f61ca0d7181180b270373a007ba0f57d66801448bb4f7390c913a835d718126e3ef7b59902e5f4975d6e47bc9306c75ba00974668fd64,0x81ebfaff06379e170cd4aa8dc19a063623a37466849feaf8dd80bd295ba7ba9a39350d3fddb4d74e513eb76535d458e8bdd9,0x1ec9c4ffa08e25f47f48fa2381a5129ffb88e16077787d0a37e0a169ba178d669459dbdaa38581df6b24b8df82860934be358c1ec709e38e56bf631f04e36d8bf3dae6b8c982838a444e31e0e0c4d9f88b9402dedde163120a1fd2ca78be8385300bf209100b4a51468c4828825d8ce2fa0e16496148246f0cb8fb8f7815b8c8172cdcb510c33d512abd4434a64f1aaf61fbf8339f7798c0f0ad44d6a6b2306c5e6aa51bdf569c4a3b61fb0274c37798c0fcf6dad6a6b22422d12aa51bdd08d34a3b,0x835717da0638e0d5a119e28e351be1c7da639a0d5c5f6818dc753dbd9e5a3299f2ee25cdde36453916a93799914b3347ede6,0x37e5823dbe38cdff2f503e8e333bb194422374cf49511d78dd5d5e29344632176ec5504d8c8,0x0,0x0,0x0,0x75eb6ab416391d7ac72dc58e443695086fe391da36df1418e734acddc3e639cd2b17c2318e7,0x2ab1866fce3a1fc8fb03708e8,0x17d25326c68e9753f15a9d23a40a4b4f8e18e418889cf23e3910d22a838f8ba,0x7bc9e23b7e3a94ce2668908e93f67079a4e3a91df9f2ec08d22724be73be39d7e981d4dc8d2,0x11d4bd6fa63a1bed6c14f08eb,0x68e663e67a3fd0cff2bb5a8fe788c994ed63e60e1df758c8f95df7e070223f5e232653b58f883877dd6323e177debd24f8fd788cca75063e20e1ebbf188f882831a927a3f170b12f6e08fb788c994ed63de0e1df758c8f76c8b65fd223d20a04bc2f68f48380b82f6e3b9b23ea0ccc8f182857141ea3c60e13e995f8ec6c903ba59a3c60a1812d148f183858dd7e63b1b248ae69c8ef8287f4a92a3bd78ec3dd248fa6c8b6606963ce0a04bc5538f36c8fa83ca63c20a15c52d78f06c903baf0e3c20a1812f718f05ddfc3578e421e232653b58f683877dd6323d977775f698908788cca75063da0e1ebbf188f6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end59 : Prefix d6q1 d7q1 ar3 59 :=
  pushBatch wseg7q1end59 seg7q1end45 (by decide +kernel)
def wseg7q1end65 : List ℕ := [0x686f0695fa41dad0ee9457905295ee9d6b2419e232653b590483877dd632410a56467dfb9067885d3b1864120e02e0e389047885d3b1864060e02e0e389018380b838e2401ad002e3689055c0d23e4f2435e2174ea049038380b82f6e40db22d97f488f582812f0bda3d5b23ea0ccc8f282857141ea3ca0e13e995f8ed6c8de964623ca0a0ec9cc68f283833b96ae3b5b248ae69c8f58287f4a92a3d570348fdf690d7885d3b18640e0e02e0e389036c8b6606963d60a04bc5538f56c8fa83ca63ca0a15c52d78f28384fa6ef23b5b237a5b758f28283b27c8e3ca0e0cee8088ed6c922ba3e63d60a1fd2ca78f55dab147f72425e2174ec619028380b838e240976af6460c9097885a28b7e40a0e021c4b6902,0x49d1758f764312b43facc290c49d7cff0e64312b5d6451e90c49cc0385164312b2e32a2a90c49ce2d8fc64312b36dacd690c5c2dd9842242d80aff849c90b44e467fe3e4220a03f79748f683808709663d913ddee69890882831f00da3da0e0aa091b8f644e0d8814e4220a1812d148f683858dd7e63d913a5cd124908828825cf5a3da0e1ebbcbb8f65c2dd98d9642d80aff86f990b44e4681a9a4220a03f7bd18f683808712da3d913ddeedaf90882831f0a4e3da0e0aa0b788f644e0d89daa4220a1812f718f683858de15a3d913a5cd83b908828825d8ce3da0e1ebbf188f641ab13216642916a4debed90a,0x802f885ad643a08ba6a87f90e,0x7887bf253e445da22b378591119e3cfb5324407b85f59c591019e527bf7e4407b8b55c589105c106be4a243d7c3c1d3d790f5c106bf78a43d7c3c1d89190f,0x0,0x68e8779c9a4a1798311c19927788cca75064860e1ebbf189215e52faa81a499e23329d419208387aefc624817914f9169925788cca750646a0e1ebbf1891a512f15191a491e23329d4191f8387aefc6247de23329d4191c8387aefc624720e1ebbf189155c22d1aabe48de23329d4191e8387aefc62479e23329d4191b8387aefc6246e0e1ebbf18914788cca75064660e1ebbf18919837042c98244de23329d419178387aefc6245de23329ae49a98387aef2ee6a60dc10b26084a5d9243b896489e23329d4191d8387aefc62475b22cd37ec9188280fdee6a4620c85230b99126c903bae3245a0a1812f3a91650bbdd39d311181eec714aab7816c5f5b3eadd7754f44eb9336036c553fab4e049dcba83ad3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end65 : Prefix d6q1 d7q1 ar3 65 :=
  pushBatch wseg7q1end65 seg7q1end59 (by decide +kernel)
def wseg7q1end75 : List ℕ := [0x5b58aaa7864c9ad12c03c8930694ddf2f764c5e2168a2a892f83808711fe4bda5008b340931788cca75064be0e1ebbf1892f7885a28aa24ae0e021c47f92b83808711fe4a9acfc573ca9305127ed23624f9e2168a2a892e83808711fe4b9b22cd355899d8280fde41a675b23557c8899b82831f00da66e0e0aa091b9996c903ba3e266e0a1812ca699b83858dd62e665b2497302899d828825cf5a675469cd82939397885a28aa24b60e021c47f92d6c8b34dfb24720a03f7b9a91c83808711fe455b240eeb8c91a828604bcea46946bed7f38939788cca75064b60e1ebbf1892d6c8d55fb9646a0a0c7c29391a6c925cca164720a209763391c8387aefc62455425b54a239347885a28aa24b20e021c47f92c,0x695ba8f7c24ddb1691189f93769597eec364ddb160695bc93769654b58e24ddb18f9b0e7937695ef0f6964ddb17631854937659b251eca4d99a6ab909793667f3d2838a6a99fd7aab839aa68027bb32a6a9a0018e1bb9aa659b20b9de4d59a6aa775c935659d41d5c24d59a732be55935,0x5e60c470664f5817f5ade393d5e52faa81a4f17d4a0f2eb93c5e6a66d1864f581a5e462b93d5e498de4ea4f17d245c21f93c8126e3e6064ee009d6b09c93b4174260a1a4e90dcce145093a,0x0,0x825355700a50a054f3131d9425e52faa81a5057d4a0f2eb941645f9f8bca501957ca2bd7940512a708aa24fd50a42fd5793f825355700a4f6054f3131d93d763e693aca4f1d4fb805cd93c,0x0,0x6936566e82521d8fa7b3d1946788239fd1e51de21689add945838086f2d2515e20cbf6159477885d39b1a5160e02e089d9457885a26b765120e021bcb4944838086f2d250dd8e7e8d9f946688387e39f80d80aa6bcefdf3811b4889d37cd21512b04a9e17f3ac165f6785a20ee52eae03602b2e6f9b7ce046f7016bdf34853b75836785fce8b7f409e16885da5ee380d80d8d93fcdf38126e3e6077cd2163bd8d49e17f3f66081e785a2182da4be036036c9cbcf7ce049ddd878df348585be79e785fcfb4a31a9e1,0x5e61ba22d6529818331a7f94a43f3484d425251bc78edff94943f3aa7d465251bc917a0094982525f9e6f80a054b59eb6e02825355700b80a054f3131de028152d67adb80609497e79be018153cc4c77806094d55c02e01,0x0,0x1acb5d433094f6b43ba47ea53de165480fd94e78755e42265320dc10b26094c787151b2b2539e23329d4194c8387aefc62531e1d57908994b837042c98252de1c546cac94d787151b2b3bad20719fddbe507f02de9c3b941209fc57b5d4b7f0e6803a352de165480fdeeb47d719437b941faf63fa11e504856052bd752dfcf1ef428d4b507ff2ded786d42bfc9184e1b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end75 : Prefix d6q1 d7q1 ar3 75 :=
  pushBatch wseg7q1end75 seg7q1end65 (by decide +kernel)
def wseg7q1end86 : List ℕ := [0x742f98b392555d175ecf819556b4259553a54e0dc10b260951785ae7e51e549e227012b7952785895328a551818c7ad989576033b2de4e55e0dc10b26094b41ad890213a6d97e0c6715e6381062ea27b941076f37d5fe9b65b314218f98e04797ddd4e50572fead27b5cd428f762d4baf524b0638935760d50da2d4b3857475718575cd46fd06f2ad5d5118982a42ebe0db0d8e83b38,0x4b61045612579bed5fe81a95b4ec7e5de165760e129348e95a578ca72dcfbb9662d12317e627dc7369242ed2049181d18d60,0x3db8c75a7e5920e129348e9617d7ef9452e58d5b45321eb960837042c98257de1c0ca7a09627889c04ade56987dddf05cec75841ccfe73992043483bc0ee1740b10f7fb8195b7f71109d63750a9a25f3864f0e518bcbbb3,0xcf6847d4896634211b38ca599e16b9f947965199a4d2c47b946724974f8ee57408c32eab871cf0871738e1c,0x8339282226595e0f90e6b2965,0x8387ae938a59a0e1ebbee1966,0x0,0x5f905096925ad6d055c6ea96a5b435d644a5a9e22aa564896783858de07e59de1c546cac96978758f71ca5a5e1d63dc7298f788aa959225a20e163781f9686c903bae325420a1812f3a9506c925cca165420a2097633950838086f2d250d81f1d94a08be816d23e8962f98202d049d8be817161a88a2f942ae0f71deec602db1eb8f5f204797e068d7c6079b8dedf49205a999d3cd2450bc7662bbbb180d8d9659d7c8126e3ef7b5f181ef9d8c6d24816c94f92f49142c0a12ffe1e6034a8afeb5ca04955917fd72607c765cd2d6e05b48fcb9b5b6080b41bead6e05c586c7fb5b,0x68352b12f25c1ad12c03c896e694e0bddd25b97dd4f6ca196d754817289e5bdd8ebbffa496f587ced16225dd6de5c1528977828604bcea5b144c89567b957816ad1a68252d50e514cd7957837042c98252d61f3b4a42e985b79705e1764a007b59783db3587ced20736496de5c1a50e988126e3ef7b6ccc507ee05adfa3a37971fab7ea00973489ada0,0x6b2d750cc25d9b18ed64fe973787151b2b25d5e1c546cac97f8387aefc625c9d5ac1b04f96d787151b2b25d1e1c546cac9875d89de03465e20e1ebbf18971535d3fde86548764be2512958837042c982531c7aec475f8c2816d23e8962e1762353113ec4605dc1ec8f64e04797e068d86836c363a0f4c5021426e20ec8836c363a0fa72049b8fbdee8c8169b22c23825e1c546cacdff81277761e37d17ef3b5efcbb9,0x763e9ec4e25f9794beaa0697d78532462da5e9a5952d63897c6884c28aa3bb935ba4e851e68669612a37ba119a5785f5ce10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end86 : Prefix d6q1 d7q1 ar3 86 :=
  pushBatch wseg7q1end86 seg7q1end75 (by decide +kernel)
def wseg7q1end107 : List ℕ := [0x13be2ba3a29838259afd25660a05689abb0980836c363a0e5fe0e1ebbf189725f524e19e65be0db0d8e83981836c363a0e640fb216da09979535d09ce4a5515b7f689e195c828825d8ce55a0e1ebbf1894c44811f65f7b7e05689abb0d43816a6674f34b60966bf495eef328f3c1a93a6605689abb0e14836c363a0eef605c586c7fb8a,0x6b44b00ffe61a0965fa8ac98567bf082aa66460d3823a8d97a67bc4a578a575425b6821ceed8159f57f1fb9a0965fa8ace20,0x1da35458129846b926cd8ee6120e1ebbf18974788cca75065d1ae49b33a296f768d5155e65bde23329d419818387aefc626043c721b2fe9591a176b53565643ce5d09bf97b1a3458ae5a5ee0e1ebbf1894d6b32dd6f6a549d8b707db19526b061943aa301d803f72c18c08387aefc63505e23329d41d416019fbf03b642042aa6193d90,0x20bbf79db656883a9b690b95a04120499425f010a4fe71f97c0f2ae1bdd66143d655f113985,0x0,0x55b271d8125f96027ec15e9862046a6ed6e56d56ca8bf8b97e5809c9df5e618811b604e295b,0x0,0xced54894898933b98fe43a624d2007fd4898d3477b1dcb6634628b269eee8518a4e1dad7a158fc0bc6bbe11,0x5e61ba22d66313c159f39998b834dd34c5a63a0817b590998a6461688876648fb084b94a9882389d5077658e05ab469a095f5369c30e26589f22a8f1498d37d84fde273bc0ca5789907ec5724f9b142bb88a6ceed6e3e18,0x12965513da6244a5a18e7d989,0x0,0x0,0x0,0x8338f6fc0a634a67d67332995,0xc1c824aad996,0x205a67b4e6634816a636c098d,0xe2b6bab3e98e59fcd180b6639e155fe55c9978387aefc6265d3b51477f898a64d2310f56524ae266475d96260db57f9ea57425cb25fa095d4caaa8370658a00b6fdbbd993,0x4bf1555d42660df1123093966,0x1e1685ac149984aa71ea806595603ac64b4995,0x3ce1a0444996,0x147db782779a85e48626a5a69de23329d419a28387aefc6268a0d2847cb89a6788cca75066860e1ebbf189a169654b4f6e695e23329d419a08387aefc626810dca9a3319a45134a8b8aa4e1e22aa518e92983858dcd964a506f77cfa49a36c8b34cbee6720a03f76a999c4826400a6a895fc32dabcda255101c3cea26ade23329d4199f8387aefc6267d442c457859aa]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end107 : Prefix d6q1 d7q1 ar3 107 :=
  pushBatch wseg7q1end107 seg7q1end86 (by decide +kernel)
def wseg7q1end112 : List ℕ := [0x177add975a9bc5088e047ae6ede23329d419b58387aefc626d545cbb4f9a9ba788cca75066d20e1ebbf189b44e6f9e84a66e5e23329d419b28387aefc626c9e23329d419ae8387aefc626ba0c125a18b9b85bfb817bce6dde23329d419b08387aefc626c1b23557c88a2282831f00da889d8817e5b99b6788cca75066be0e1ebbf189af513d2d3a4719181eec714aae4816c5f5b3eb910ed4a2382c3a,0x16fe0eaead9c75df5c3d73e719e21f0e7449c38382a8246e70d7743df4219c55df2d504da719e23329d419c38387aefc6270de21f0e7449c08382a8246e7020e0aa091b9bd7887c39d126fe0e0aa091b9bf5dd37b413a715e23329d419bf8387aefc626fd75b30ba9a9c46015810d6a6ce0418ba8df9b37887c39d126fa0e0aa091b9be838086ff164517582746259c4788cca75066fa0e1ebbf189be601d40fd766ce0437ba4e29b383858de07e450d9ebcb89ac657887c39d1270a0e0aa091b9c2607bb1bbb6b3e05b17d472acf608082f5bab3e05c4c22f3acf8384fa657e3b1442c45785c3b47d6bb70f6705faf4c85709c1,0x1d8b85e4a39d95c2c7ae986761e23329d419d28387aefc62749ad347893e9d76b4cbbd8ae759e23329d419ce8387aefc627393819408c69d5788cca75067360e1ebbf189cd51702e7f22751e23329d419d18387aefc62745e23329d419cc8387aefc627320e1ebbf189c86c8d55f22288e0a0c7c036a23788cca750672a0e1ebbf189ca8387aefc62665e23329d419c98387aefc6272540f5516a09d3788cca750672e0e1ebbf189cb48254a561a86dfc2f03eb9a1b601d40fd767420437ba4e29d083858de07e455421c481fec66788cca75067420e1ebbf189d0607bb1c52ab9605b17d6cfae5836b71a26645582020bd6ead08171308bceb4177775f698c3c6036c9caf273e049ddd8419cf,0x1a3680fd5b9e85dc88543b679e08bb2ed519e6788cca75067860e1ebbf189e15dbb327d32795e23329d419e08387aefc62781e23329d419de8387aefc62779e23329d419db8387aefc6276d79263793a9e4509b73ec7278d208296de29df7f071c5c5677de23329d419da8387aefc627696e76019b29e248034a704a771fba7045459dc601d40fd7682e0437ba4e2a0b513aa9d30719de23329d419df8387aefc6277d81eec714aae1816c5f5b3eb85b24973285ad1828825d8ceb456fe593626c3d,0x1a3967d3789fa5e60c470667e570ba5e32e9f8788cca75067ce0e1ebbf189f369654b4f6e7dde23329d419ed8387aefc627b537f7765929f65d5fd751ba7d5e23329d419f28387aefc627c9e23329d419ef8387aefc627bde23329d419ec8387aefc627b1e23329d419ea8387aefc627a97724949729f4788cca75067ba0e1ebbf189ee601d40fd768ca0437ba4e2a325167bc11431a1e23329d419f18387aefc627c581eec714aae6816c5f5b3eb99b24973285ad2828825d8ceb4977dd9640cc3e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end112 : Prefix d6q1 d7q1 ar3 112 :=
  pushBatch wseg7q1end112 seg7q1end107 (by decide +kernel)
def wseg7q1end118 : List ℕ := [0x1feeea6008a0768f0a85e9a8159fc47c2f0a05828825cf5a7fd77df81c08a045bf8ce032a8120a20973d69fe4aa182127a80d4e7552536a03828825cf5a7f5f6f7bcc58a02828825cf5a7a60e1ebbf189e97ca5d309a68020a20973d69c98387aefc62725aaccb20eaa066c3becce6a905fbc3a3d4a9fb4bbb0019268712e842cb26a88828604aa0245d8adb8cdf1a06683dc82d32905ffc1c888c9fb53b74981668714a772deaea8883858de07e45d6330a0da6a885ec95f44caa21feeea6008ae8816c5f51ca45e0dadc6899917602a0e24a2b560a1fd2a4a8ef5dddd7da629f16b7cf14d2a7c,0x1f34b65660a1a5b0415f5ea86510f4ca11ca158387aefc62834d12f9dcd9a1870c0fa9b1a84dacb5d4065a1168265730ee8493bb72315da0f50be14ab22859927650723bcc,0x68e663e67a87db0ac44affa207fa2db9ed6885fc2f03eb99eb6b4cf1769e879ee73067b9a21672644803a8820436311cf9eb6b2d75019687e0a0c7c2939eb8387aefc627adb128b33fca1e7f0bc0fae686da511c9b11a1e684737111287a0436311cfa1b58d478f1c28757b22b8ffaa1d7f0bc0fae6669809cee72fa1d7f0bc0fae66b60436311cfa087b9cc19ee687170dc7d90fa1d7f0bc0fae68220436311cf9ad82831f0a4e669fe8b6e7b5a1c5a02782542a117fed24182a84816818aba2add93bdb9096ad66bf6717656b5a00935d8ed8f0637286e68ab5a00f0499bc84d823b5a4c0a4599e07602eead68040adf99245a08ffd77aa84d8285714b5e3c177dd9640ca845c065b9edaa11f6f6a417cab7,0x6566d7914a2d5bf3c7683a8a5aab25b52aa2c82831f00da8997d4a0f08ea2b62a60a317a8b177df81d1ba298387aefc628991b9b7de0aa2882831f00da7b20e1ebbf189ec5e498de4ea8ad7b22b8ffaa2a52390c07b6a45fc1c717159df598762936a90e0a0c7c036a2258d478cbf28a96a0a177aaa438387aefc628894cc27f324a91810dee938a77da3928cd1da8b66d752d3bea2e0a0c7c036a253ad2644c56b5cdf7e0d46fad7,0x177adfd7c7a3d5e60c470668f1d15a12180a388387aefc628d1d521e61f9a377548173b868d9acb5d4065a358387aefc627b5d15a12180a3b649c85ea528e99b68820aca9a8387aefc628cdb0efb339aa558387aefc628be0e1ebbf189db3f777329b683a0e1ebbf189ae74568486028e544c647f4fa448387aefc628b8e122bc4b0a93513aa9d306f619b024b338a8c8387aefc628ca08ffd77aaaf2,0x5ae084163e9417c090e17ba4b34ad6f299e93dad33c5da7a4a8387aefc6290190a3b5c83a4e6b1a1101d69260e1ebbf18a3f6b2d75019691e0e1ebbf189ee5c2c76849a9120e1ebbf18a2e294a4578ce93596ad0495aa4c68c5ed3bc69220e1ebbf18a3e66c2367242915fba7045459dc448cbccff290e0e1ebbf18a22601c4e995a90a0e1ebbf18a098387aefc626be0a03f76a999c4ee6744a030fd44f4b4e91bdb67aef7f916a35ff5acf315ab973dcacdb36ba5cf72b36cdad98171308bceae1cf72b36cdb96]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end118 : Prefix d6q1 d7q1 ar3 118 :=
  pushBatch wseg7q1end118 seg7q1end112 (by decide +kernel)
def wseg7q1end125 : List ℕ := [0x208c6d7748a60802fb96e1e96cc47dfc9f5a5f81625df3de978e4a22a785a598387aefc6294cc7abde429a5781489f17de9610fcb90f86a0f804915fdbe970dac3ccc9ebdd,0x68e663e67a9bd7c090e17ba6a5df7e070229b9ad33c5da7a698387aefc62995a5952d3dba6d6b1a1101d69a20e1ebbf18a646b2d75019699e0e1ebbf189f057582a015299a0e1ebbf18a308387aefc62734f7a60bd4ba6c659decb582a6e0e1ebbf18a636c3becce6a95a0e1ebbf189dd5ad893c18689e0e1ebbf18a238387aefc626fd6712e551fa108387aefc6282a0e1ebbf189b18387aefc626760e0aa091b86d50be14ab229ad4baffd148a4652516e025a87a0436311cfa1b513b9f9a3ea5a0437ba4e2a6283858de07e46944f4b4e91bfb50a29bf40ea3e0e1ebbf18a624818d3035abae0dadc689991a52390c1b7ab6e05c4c22f3ac5837042d2f615d77775f698bee51b92ef4d6a0a049ddd841a61,0x12d8154d23a7b3921041a329d944cecc3eba7a32d25efbe69d1ad33c5da7a7866be7633fea720e1ebbf18a7210fa49fa9295dd8a16623ca115dc92525ca9dd923f68aeec1e,0x1a56ea3df0a875a7fc57e6ea1970ba5e32ea866c31064ed6a15a5952d3dba836b1a1101d6a01acb5d4065a8381277761069c2049ddd841a316c4a2ccff2a020e1ebbf18a31812777610673da511c9b11a8267aef8038ea0a049ddd841a616403cbfb26a059a4c7e532a7f6c3b36f40aa06049ddd841a517ec01c4a828919fd7aab83a7f82831f00da891faf4c85709c171b1071bf69fa049ddd84199e7ec238edb61be0e1ebbf1899e8382a8246e1bd13a5cd124a7c5dc9d6160af35a3cd6ee81c2c7ec01c54d2be9442ddc5dfa847dbda905f2add4cc27f324a7d81277761063da04956af74ad36595b7a0030b14e7977f12a845bb5a574def360a0c7c293afa811b4d21aeadd35cb10603a7d828825d8ceb4e0e1ebbf188f6,0x1798311c19a997f89f019baa5177df81c08a985ef7698a42a4dfe27c066ea976b1a1101d6a49acb5d4065a908387aefc629c60e1ebbf189f145cfe536cea320e1ebbf18a3241bddf2236a55c69e33f18a9158ff6b89daa3a0e1ebbf18a528387aefc6277d179a94f6aa8b82831f00da89607b0ea143a8a8387aefc6282e0e1ebbf1899f33cb776952bc146e4bba97a8d7fd6b3cc56ae544302a279a89590506b9d2e4d06913610ac3f,0x16fce59082aa45f024385eea7cd1fbe440faa351003be6faa8a00748a13ca9d45cdc89deaa720e1ebbf18a726057f181ca96148c23888da123fc14e2ed2a8144f4b4e91c69,0x10cff2bb5aaab7f88e6b24aa99cddcf83a0aaa1cdc95ed2e9d1d853d624caa85431906782a75945072ee1a598387aefc6294cbb7e7dbbca133fc3527d0aa9dfe239ac92c6a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end125 : Prefix d6q1 d7q1 ar3 125 :=
  pushBatch wseg7q1end125 seg7q1end118 (by decide +kernel)
def wseg7q1end135 : List ℕ := [0x10cfb54b94ab15f024385eeab179a99b204ab0539d5494daa958bd41963ba758387aefc629ce0e1ebbf189f35f52b0792e8dd79263793aaaf6468afbbfeaba0567d5fc7a9e6c3becce6a96a0e1ebbf18a548387aefc62785d5213343ca2b52308e22368520e1ebbf18a0c8387aefc626d20e1ebbf189a15dc92525caab5d91f57f7ea4a8387aefc629020965fab09a92810dee938a7c6089b3d763c6b74ed3298faa4dd91f57f7eaf6816c5f5b3eb8e089b3d763adf8171308bceb4977775f698c42,0xd1e0042daab630704e9c06ad54e7552536aa6650c9637a29d891cb52a07ab374f80c94a6a7d51109d42ba5b5a32fb932a8560e1ebbf18a0d6c4a8f1c52ac95f8aa7f01c6c,0x38b08b4906970e435dd57da5c7d8615b78ea81f6d22ef81aa01c8765c9faac87163bf0e0ab20f0909750a8583bc739c73a1622e7c04de29dc8b42152a9a7753cce2706ea9d4fed61db9aa7,0x0,0x3e2cec9f4aaa4f9ca76a3faa930de4ce9ce7da0e1ebbf18a794ebee79502ad20dc1cfe49a794eed5d9b7aad180d8d93fca3b8387aefc62abd81ef9d669a3b837073f926abd93a66cb7c9b8477e7c9ea685e0e1ebbf18aa14795b7a1e285e0dc1cfe49aa11d32c0672e6920e1ebbf189e4723698f82a975c9943bfa8a5d8387aefc628ae0dc1cfe49a2b73b909d4ea935ce873b46ba4d67b2303d1ebbda0995d352aef,0x0,0x202f6bea32a8c811a9bb5baa37b051dd86697ded8827955a5f22619d31eead889e360d4aab6202eec22a286081189c977a183bf950422eaa8f0fc052f8aaa0f09271b5a9e83bc7b0607a7a,0x0,0x0,0x1777c6c4ddac25dc873827ab0977e1dccaaac178755e4b9aaf60dc10b4bdabd5dcaf6ea96b05e23329d41abd8387aefc62af5781c818c9ac078755e4b9aaf20dc10b4bdabc788cca7506af20e1ebbf18abc4173bf325eafde1d5792e6abb837042d2f6aede23329d41abb8387aefc62aede1d579089ac4837042c982b11e23329ae4ac48387aef2eeb11e1d579089ac3837042c982b0d78fd46aa8abe78755e4b9aae60dc10b4bdab9788cca7506ae60e1ebbf18ab978755e4b9aae20dc10b4bdab85c358e63d71157020386ffc45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end135 : Prefix d6q1 d7q1 ar3 135 :=
  pushBatch wseg7q1end135 seg7q1end125 (by decide +kernel)
def wseg7q1end141 : List ℕ := [0x1d89d8f069ace763f948396b39af4540549acd78755e4b9ab260dc10b4bdac96bb9e3eb92b35e23329d41ac98387aefc62b25e1d5792e6ac7837042d2f6b1db1691189facc51c333d5d2b2de1d579089ac8837042c982b21e23329ae4ac88387aef2eeb21e1d579089ac6837042c982b1a0dc10b260915788cca6b92b1a0e1ebbcbbac68387aef2ee455e1d579089ac5837042c982b15470ccfc8bacb78755e4b9ab220dc10b4bdac8788cca7506b220e1ebbf18ac878755e4b9ab1a0dc10b4bdac6837042d2f6455e23329d41ac68387aefc62b1a0e1ebbf1891578755e4b9ab160dc10b4bdac56c5a44627f119e1d5792e6aca837042d2f6b29b0b31069fc46788cca7506b2a0e1ebbf18aca,0x16bb07d6f2ae05b041ef79eb81b0b31069fadd837042d2f6b519ccd6273cadf54324e7a6ab720dc10b4bdad2671bec7386b7d501338c9aadc8387aefc62b4993de5315dade4670354bbeb6a0dc10b4bdad146fb6639aab6a0e1ebbf18ad1837042d2f6b0d4b4be8496ad753301745cab5d3afc098fead94eeddab6d2b660dc10b4bdab8,0x3fdc999dcabe56078710fcaf867f11ab8e2bd20e1ebbf18ae719004b3be2bddd08313e0eaf38387aefc62b99d08313e0eaef68ffe8474ebd9a009ef184af25f7c28a196bba0e1ebbf18ae341a66a085abd54a8107574af18387aefc62b91c560cc9ebaed8387aefc62b8a0e1ebbf18ac474214d62a6baa0dc10b260ae17420c4f83ab5dd08313e0eaf05937331d56bb20e1ebbf18ab943f4024526ba4c386bd176b93,0x68e8779c9ac09a56ea3b93b027456848602bfe0dc10b4bdafd8171308bcebfa05689abb0afe7456848602c055c6383130b18837042d2f6bf15d7982a1bb188387aefc62bf20dc10b4bdac7817130825ac0205c4c22f3b08837042c982bee05689abb0b088387aef2eebee0dc10b260aba601bec3a12bae0dc10b26091a6079096d5abae0e1ebbcbb91a8050f23a66b620dc10b260ad0837042c9821460e1ebbcbb8518171308bcec0205c4c2096b08837042d2f6bee05689a953b088387aefc62bee0dc10b4bdaba601bec4cfabae0dc10b4bd91a6079098042bae0e1ebbf1891a8050f230f2b620dc10b4bdad0837042d2f61460e1ebbf188514e3a679746f5948c45a819b2d816c5f5b3eb293ab415daebd651bd51dc5ecb6049dcba83aca,0x802f885ad6c54a88017fb7b105b9bb0f9d6c51678e9a17eb135e07206326c4978fd46134b11682ed52956c360dc10b260b0572e6f87ceac25d06ef8a6eb0c,0x177b64c7acb2075400b73c6c71d5c7c6c13b1f7571f1b04ec6e0e1ebbf18b1769654b4f6ec79d8a1544b5b195f20012d2ac6961e919844b1d7628551c4ac3a0dc10b260b065443f62a7ec2a0e1ebbcbbabc52516def72bc9d5c7c69b6aee8387aef2eeb8d61e919aa1b1d76285512d6c3a0dc10b4bdb065443f63d66c2a0e1ebbf18abc52516e025abc9d5c7c6c13aee8387aefc62b8dd5c7c6c13c48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end141 : Prefix d6q1 d7q1 ar3 141 :=
  pushBatch wseg7q1end141 seg7q1end135 (by decide +kernel)
def wseg7q1end151 : List ℕ := [0x2087ae26d0b276c5a44590ac8d794beaa06b2654324e7a6ac8a0dc10b4bdb215de328d84ac957c8004b4ab1b837042d2f6c5dacb5c22deb195814d1702ec915c3949b8ab0f837042c982c1d141286527b0b8387aef2eeaf54b4be8496af3837042c982b994cc05d172aef7ff060594eb720e1ebbcbbad25814d179a2c915c3949de7b0f837042d2f6c1d141286784b0b8387aefc62af54b4be8badaf3837042d2f6b994cc05d889aef7ff0604fdab720e1ebbf18ad236b064370b125da36e0b77c17,0x1a56ea3b93b316c5a44590acc19a716cf0bb305ef76515decb9a5952d3dbb2c67aee1ae22cbe049dcba83b1667b31aeb16cb6049dcba83aca6944726c46cbdad0e12a7eb2d6b2d708b7acb20e1ebbf18b168387aefc62b299656cc51ab2b6693240bc2ca5a3cd6e9c7b2b812772e09ac12049dcb826afa67f5eaae0eca60e1ebbcbbafa812772e09aadd81e425b56b28812772e09a152049dcb826ad35a6f1dd502ca20e1ebbcbbad38387aef2ee1519656cc9d4b2b6693241536ca5a3cd6ee81b2b812772ea0ec12049dcba83afa67f5eab782ca60e1ebbf18afa812772ea0eadd81e426010b28812772ea0e152049dcba83ad35a6f1de7eaca20e1ebbf18ad38387aefc62151964e5a13eb2a67f3d2974eca9f74bd0542b03,0x20c9006d46b3483808b760ecd2088a347f0b3318969d8f92cc8feea74eb3b104015cef13ac40625a7746fb323fba9d572ac4100573c365b10,0x0,0x36b2a4906ecccdb846a5b9b33788cca6b92c49e1d63da15b1237c56096dec48deb8964e8b12788cca7506c49e1d63dc72b1237c560a052c48deb896745b12,0x6602a06456cd198676d9e4b3465ae7890cec51caa653be0b1365c5b3940ac51cbbd17e4db1365ae78875ac51caa653e3db1365c5b38a96c51cbbd180aab13,0x0,0x20dc1cfbecb3c29207cbeeecee0da47d855b3a7887c39d12ce20e0aa091bb382938c86c0acee0dc1cfbecb3a788cca7506ce20e1ebbf18b3841abdc12bace50699a86d0b393694de03b31b5e21f0e744b378382a8246ecdd395acc8e8c4b,0x1d89d8f069b4c6b44b00ffed2e0dadc663cb4a788cca7506d160e1ebbf18b455b58a0d4fed25e23329d41b418387aefc62d05e23329d41b3e8387aefc62cfa0dadc663cb485dd72f2c42d1de23329d41b448387aefc62d11e23329d41b408387aefc62d01b23557c88a2f82831f00da8bde23329d41b3d8387aefc62cf60dadc663cb46788cca7506cfe0e1ebbf18b3f6c8d55fb968ba0a0c7c293a2e5dec73a29b1b9e23329d41b438387aefc62d0db24973285ae3828825d8ceb8cdb31af7d9c4c,0xc2d47a9ebb575df5bf551ad596fdab3a08b56828825cf5ad410d0fc9520b553f45cd8406d560a20973d6b4f66cdbb5772d519f351211eb546034a8afead497d1993789aa043eb8fa64ada1791b6f818aa046ea2b2d62da177b1ce8a6b9c5aedd81b82e717bd5220f6b09]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end151 : Prefix d6q1 d7q1 ar3 151 :=
  pushBatch wseg7q1end151 seg7q1end141 (by decide +kernel)
def wseg7q1end160 : List ℕ := [0x68e8779a06d9177d6fd546b637456848e9ad7e0e1ebbf18b5c815a26aec2d7a05689abb0b5d7456848e9ad897d245c21fbb78387aefc62d6d366b332b6b7e8387aefc62cf9d15a123a6b61786b929512eb20e1ebbf18b5a6b0943c686dce0a0c7c036b408382a8246ecd54afc44ef3b516366bc33fa83a0e1ebbcbb9ae815a26aec2d818d22ecccbb6982831f0a4ecfc814f4ef38a935dec73a29af6605689abb0b9d8387aefc62d65b1016f241b0a8382a82de2af0ea0da730ab97,0x177add9e71b6f5f023aa096db8c3ba8fb2ab6c7f9e906ecedb60a0c7c293b675afa087546db9ee5118607b6d36f3d033c2db20e1ebbf18b678107247416dadfc0d03f17b6b7dd2f3fe9ed99cf726c18db6872d5bd4ad283dcb56f52b4b6873dc9b063683d77b1ce8a6b9e5ad845ac4ee79f74bd04cfb65,0x19fd4af339b7951f86c0472de143f7a697ab785f4664de26dd978fd46aa8b76,0x5ded9312aae1e04955917fb82373ee089f2e04cf9c18186b853e36b0d1c2e1205b17d6cfbad8387aefc62df204955917fb528150844da2e0e04955917fba0,0x5deb7679c6e497c08ea825b8d5e52fa9ea6e45cf726bef9b8c8387aefc62e2dcf726bef9b901feb804cbeee20e1ebbf18b8a745467eb66e3dac93cae01bae8387aefc62e25bd99cf48fb7440ea494e4295d48e441faba116b24f2b806e39cf726bef9c1f5ec9565522e860e1ebbf18b88,0x20e0a8eb26b9b6c2cc40e76e69a5377c980b9a5a8833936ae616a2257cd9b9567aee1ac6ae65c5a781c3db976944726c46e65bc266db87b97605fd6b78ee55579424cf3b9460297aab32f716a95cfc75b947dbb87d726dc1642307d97bdc46c4a39a52f2d209dccc24bcb6595b32752f694bafb5c08c2d46f29dafe2e5913a5cd83bb93513d2d43bb0b516a4de990b9668f35bbae2f69036905fc6b93,0x5df5bf551aead7c08ea825ba55e52fa9ea6ea980b2f06c2ba433c89e3a76ea5d2fc7d8f6ba18387aefc62e20f721368c8ba86034a8afeae8200935d6ccba78024d75b32e8a00935d6ccb9f82831f00dadc60e0aa091bb376593967b72f7513e03c332b9c51a6668206f314402741d6ba644e27c9d96e79f74bd04cfb65,0x811a284146eda0d99dc71bbb143dc0d4a06ed4c208343a5bb48366771c6eecdd4f0b7b37b76761fd73f62eca006efdc69c6f,0x1f61c91688bbf7b248b4cbaee9a5377c980bbe7b248b4cbaee5d45728ec1bbd56d1f6f18aee20e1ebbf18b8a6204a0b52aef1d4fb805cdbaf7515ca3b06dd60e1ebbf18b728387aefc62ce19469a6d5ea5f51d77b75c2d51d45728ec1bbb4ce999427adb20e1ebbf18b67584c63d8cf1c0e280da406b14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end160 : Prefix d6q1 d7q1 ar3 160 :=
  pushBatch wseg7q1end160 seg7q1end151 (by decide +kernel)
def wseg7q1end172 : List ℕ := [0x2478b8d5b6f157c08ea825bc074157c7fcaf114bafb5974b8c8387aefc62e2dbc369ac2bbc3234d6711daee534d2a662ab81811d69b11ef09ec6aa9802bb056deb57faedde0a0c7c036b728382a8246ece079547fb7cb55828825cf5ad3d35012f67ca18693a3631fef054ecbf9457b6d82831f0a4ed9d610882777c71811d69b11ee9143fa01940b12,0x83808b760ef29d3e00ebd3bc982228d1d2ef22046d3437abc7786b929512ec59fb8d44cab7867ee3509b6f1978180561ac72,0x828825d8ceeca0e1ebbf18bb2825353fd92dda054f2b67fb76742f9c3f12f19d8baba18ebc6,0x0,0x768b9712c2ece0a1812f6cbb363d2c4578af21ef1e7eb5abc8,0x46b481769ede11ad141420b7857cb9b10d6ed0716233ee2bc957cc5fa946ed07163bd1f0bc9,0x8387aefc62ed4452e07b4fbca83877dd646ed4452ecc4d6bca,0x0,0x0,0x175cfb01f5bd46bba14ff02f4de1c2346c2bd26bbda47bf2f4de21f0e9a1bce8382a82de2f39e1d5792e6bd2837042d2f7201e21f0e744bd18382a8246ef45b23557c88b5882831f00dad61b23557c88a3082831f00da8c1b24973028b58828825cf5ad620e021bfc592a6c925cc0a28c20a20973d6a30837042c983201e21f0e9a1bd18382a82de2f45b23557ee5b5882831f0a4ed61b23557ee5a3082831f0a4e8c1b24973285b58828825d8ced620e021c47f92a6c925cca168c20a2097633a308259afd2571cde21f0e9a1bd08382a82de2f41b23557ee5afc82831f0a4ebf1b24973285afc828825d8cebf20966bf495c527887c3a686f3e0e0aa0b78bcf,0x1d89d8f069be46b43ba515ef89b1691189fbe3694da99186f892da258a24be169654b58e2f8da5952d638c066c5a44627f01a0a0c7c036be05b8fe6becedfa0a0c7c036b3e59953a6c56dfa0e1ebbcbbb3e69654b4f6f019b16911642c0682831f0a4ef816e3f9b210b7e82831f0a4ecf96654e9d72b7e8387aefc62cf9b1691189fbfd69654b58e2ff60a0c7c293bdf,0x6b2c7f4d32fb5e1c2346c2bec78708d1b0afaa0e1ebbf18be86c63e6ba2afa47df4102c8be178708d1b0afae0dadc6899c24836b7198f301e0e1ebbcbbbe76c5a44590ad7548cccce1ba3582831f00da7b5b16911642b7f8387aef2eed060dadc663cc24836b71a26701e0e1ebbf18be76c5a44627ed7548cccd078a3582831f0a4e7b5b1691189fb7f8387aefc62d05b1691189fc2078708d1b0affa0e1ebbf18be6533895359ac65b1691189fc19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end172 : Prefix d6q1 d7q1 ar3 172 :=
  pushBatch wseg7q1end172 seg7q1end160 (by decide +kernel)
def wseg7q1end181 : List ℕ := [0x763e9ec4e2fea0dadc6899bf9785a1b1eb2fd9e1686c7acbf86c63e6ba2afd60dadc6899bf28387aefc62f9541f71cfe2bf182831f0a4ef7a0e0aa0b78bcf836b71a266fde0dadc6899c2f836b7198f2fd19fcf4a0e2bd7801bc3ea56d09514200da6bd582831f00da8c60475a6c479cf543a3af212fc20a20973d6b7a8387aef2eed0a0e021bfc592c8382a8246e1ed13a5cd124bee8027ee2a8a9860dadc663cc2f836b71a266fd19fcf4a59cbd7801bc3fd3ed09514201260bd582831f0a4e8c60475a71019cf543a3b04fafc20a2097633b7a8387aefc62d0a0e021c47f92c8382a82de21ed13a5cd83bbee8027ee3d7298535ba4f053c2e669540c396fcd6ed695d37bd6801bc3fe1ab294ce254d66bef828825d8cec5a0e1ebbf18aca,0x763f9483970160dadc6899c04785a1b274b005e1686c9d2c0360697918af0020dadc6899bfe8387aefc62f9979a99b461bfd82831f0a4ef7e0dadc6899c02836b71a2670c20dadc663cbff44e27c813af660a0c7c036b5980275acbe6f620a0c7c036a325b42c7a5aeff20a20973d6b7b8387aef2eed0e0dadc663cc30836b71a266ffd1389f2765bd982831f0a4ed66009d6b09cbd882831f0a4e8c96d0b1ebc8bfc828825d8cedee0e1ebbf18b43836b71a26712135b98a6c7c53,0x763f94975b039e1c2346c2c0d8354ffa60f03150f15ea0bc0978708d1b0b0c5b1691189fc085a29b0c8dae120a20973d6b7c6c5a44627ee0e0940359f0c74,0x1ad0ee9457c128259afc8e304544cbd3f31c818027e9b2b702473c6ce20bb855132f5063b206009fa7167c091cf1b3d3cee160966bf495c75,0x6b44b00fff0560d53fe983c1460697918af03e0dadc6899bea8387aefc62fa2094035c4dbe382500d713704e0dadc6899c82656838df9302a0d53fe6efb6282831f00dad6e0d53febe0a3b82500d7136e1a0a20973d6b7d8387aef2eed160dadc663cc82656838f27b02a0d53feba9b6282831f0a4ed6e0d53fe983a3b82500d67c2e1a0a2097633b7d8387aefc62d16094035c4dc768354ffaea70060dadc6899b1f828825d8cec5e094035c4dc56,0x768d5169bf041ae49b3898c108387aefc62fade23329d41beb5ded931eb2f8da3a1de983be36c922ba3e704e0a1fd2ca7c1350a4dc43d6e016e7f032ccb808387aef2ef02de23329ae4c0b788cca7506d21b248ae69cb5e8287f4a92ad79ae49b33a2a37768d5155e68dd4293715afb805b9fc0de1ae020e1ebbf18c0b788cca750702de23329ae4b486c922ba3e6d7a0a1fd2ca7b5e6b926ce1728ddda3545a33a3750a4dc57aec696e7f037c2b1a788cca750700a0e1ebbf18c02,0x0,0x6c2cc4110b046088a347f0c112962315b42e04d174578a7b818387aef2ef035e23329ae4c0d29623164b6e04d17457b04b818387aefc63035e23329d41c0d,0x4723dea6e30491891560d3c12828825cf5b03a0e1ebbcbbc0e745bf20e3ee09e1685a723b82828825d8cf03a0e1ebbf18c0e745bf22126e09e1685abddb82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end181 : Prefix d6q1 d7q1 ar3 181 :=
  pushBatch wseg7q1end181 seg7q1end172 (by decide +kernel)
def wseg7q1end193 : List ℕ := [0x0,0x695ba8ee4f075e14a31e6dc34785a16af77071a5952d3dbc1d5e6a66d187065e1685abddc3478528c79b7071798311c19c194ad16ab3b70cd9a6ab9097c1b67f3ce0adb0614ccaf1700c1668005f0f1b0614ce266890c164ad16abd2b0cd9a6ab9551c1b67f3ce144f0614ccaf195dc1668005f188f0614ce266aedc164d70a774db0ca0e1ebbf18c1a8382a82de305e0e1ebbf18c17,0x5e60c4706708de14a31e6dc365f5283cbaf08979a99b461c23785a16af770d97d245c21fc224d70a75fff0d52aca7010ec2146ea2b102b07e0a0c7c036b88518d92af3f0791bc5fe9fec1f828825cf5ae214662b187bc1e4d70a769730d52aca70a82c2146ea2b231307e0a0c7c293b88518d92d50f0791bc5feeb8c1f828825d8cee214662b21efc1e,0x16fce58e25c27347ef923270e16fec81b95c273475f79bd70e135c29d791c37736a44f223095cda913c88c77,0x5e60c470670add4fb805cdc2a5f5283cbaf0a1da36ce85ac29645fae34af20e009fb8aa2c26753ee01736e460a0c7c036b8b8027ee3e4e9e91bc5fe9feb90828825cf5ae29917eb91e5c838027ee3d73099d4fb80370b9182831f0a4ee2e009fb8d36a7a46f17fbae2e420a2097633b8a8027ee2a8b1e1d4fb805cdc22,0x66c78ef8af09d9b7b27efac2766c78eef3b09d9b7b27c9dc27,0x0,0x15a82e4902f2c57b77d4adbcb8387aefc62e4e0dc1cfe49b931583e269170ea0e1df7591c417177e17f2f1020dc10b4c2c4171ec088f5b100fd5d20f139aa3f77c35473059ec1477619bdc3f8efe57af059ed8827955bdc63805f1be2e598f1840965b9683877dd6470f9ea2d24ad8c3d4b71f681a310d2e81b2206c437071857d670fdc22302028c3f8387aefc6310a0dc1cfe49c42,0x222f080ecae4dbc2d1f093b933b052f9e5711dc7ae990c8c47222fcca73ae4dbc30316afb933b0591ea8f11dc7b0223d6c471be90b608b1206fa5b6b30c481beda208f71149ba21a414c451bed70e2daf689ba155a8dbda1c0c19807b05c9b8762509c4a1beda208f6f689ba21a414bda1c0c4aa69705c9b88eb817c4a10282d04e7124409fef7b2c49,0x1b0b334289c516c3106508f145afd9c5980c4b50fe805063139440273ce5c4e,0x5b1c77f283155fc2f03cd4c558387aefc63065ae4b4e9a0c196b92d3a68315a0e1ebbf18c566b92d39d0ee560e1ebbcbbb956b92d3a683150e256ce46ec4c8387aefc631509ba67bd4bb9732e40ca01ee5dae4b4e9a0b958387aefc62e55ae4b4e743c543895b388471320e1ebbcbbc5426e99f118ae5ccb9032f1eb973bf198e8e314d4f99d0fb0c53,0x6aa21c69eb161d67403c51c586ab9576d27161d6d0efd20c58]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end193 : Prefix d6q1 d7q1 ar3 193 :=
  pushBatch wseg7q1end193 seg7q1end181 (by decide +kernel)
def wseg7q1end210 : List ℕ := [0x4ac4d2552c5782229618df14d7c19f3617c5341ab05b08b171fc828316bc5b6034ad289b0c9d08da7f50c5c4dc11d42fb16d076612c07c1a73e302c767135e22ab7217c3f5c08128a5e4d6043630fe5c4d510b115fcf0fd96cecefccc2d65b3b3bf33169cb78f4dd8c2d810d8c490ae59cf8c0b436b9673e302d0db135e22ab7474c3f5c081293d24d6043631242c4d510b1169430fd96cecf229c2d65b3b3c8a7169cb78f5035c2d810d8c3f96e59cf8c0b1d9b96,0x4eb011978b161d44655b53c5f6c4a8f1d2f17e0e1ebbf18c4e5c081293d3138a9b3968f1c5d,0x71d28f8827180df950ee9dc348387aefc63165d52133699c62607bb1b15307120990033fc56510b0cf16f1860e1ebbcbbb993add893b9713dc69ef8115c5e3f7f65ef82e5cf0a38ed229378387aefc62e68ae450efaac507f0340fd12e60e25014277c428387aefc62e64eb762539fc4f71a7be20b3178fdfd98554b973c28e3c7724de0e1ebbcbbb9a2b9143d193141fc0d03ce7b98389405263b108eb762517ec488387aefc6316d97ddf6e4fc49,0x6141a4529c633bf198d53317dc6a6a6060c513bf198e81b17dc6a6a6777c51,0x50651f4ff1b0514dee835c6a4ce51a25df078143b12073c6c145bee2da71a933bea5578c1e8387aefc631a5ac9e94922bdd537b9e54f2f320e164964bc696b25888156f754e18b613dbcc,0x83877dd6471c8c8688a438c6f837042d30b1c8c9dc3a774c6f,0x672e20aa231d5fc8bf0000c754ded4575e6e81f75bf0869ba06b92d3a6831d20e1ebbf18c744ded4588cee81f75bf0d23ba06b92d39d0f1d20e1ebbcbbc74,0x36d196f80f1dcef3d12a7cc7736d196faa31dcef3d12b21c77,0xc5d563fa71dd446885470c7b53193c88931ed774ded314c6f59d544deb31bd103f87539c79,0x268463b1aeea86e25fca94baa036ffc564f1e89182a7b18c7a8387aefc631c5e23329d41c7174672380c71f86e2026a39c7d25a170b892e903eae9ea76ba45d5b6e7e6eea1a1594c172ba81b897f2a524f09a118ec6b93c0fa1f1c88b0da0e1ebbf18c70788cca75071c17fd7dec32c7c25a170b8931e06e25fca94c22,0x8d232130fc7f3ac1b2a4cb1ed59fe1e774c723ac1b2ae3f1ed59fe1f0e8c72,0x0,0x0,0x7f0cbfa92f215cc40d56c2c85,0x20ea5a2fa2ed46133a60dac843b109828c72210f6039f1cbb322d0854aa70e14f8804e53c86,0x2955a8db7b224e82ed7f77c85,0x28c980c0370e0cf11951e4c3828c980d4d70e0cf119570cc38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end210 : Prefix d6q1 d7q1 ar3 210 :=
  pushBatch wseg7q1end210 seg7q1end193 (by decide +kernel)
def wseg7q1end228 : List ℕ := [0x686115b3bbca0f1d60e592f28ee949aa52c867d8681d5732189db43ab88c8b,0x3fb58a79a3229482a58540c2a510b0cf16f0a20dc1cfe49c2a62da23ae6f22957b94aad2bc3477e7c9ea6ee5482a58540bbe4c3e172f8f21d442c339fe941837073f926ef95bbfcdc98bb952909cb11af0d57b94af8cbc3477e7cbb02ee5482a582e3bbe4c3e17427721d442c33c5b941837073efb2ef95bbfce3afbb952909cc402f0d482a58540c7d,0x180d802eddc8b11d4fed4e7221f8168d0bebc811d4fede5b221f8168d578bc8,0x43f16a31cb225cf6c83762c89,0x1eebfb5880c926b92d3a683245ae4b4e9a0c8f83877dd633235ae4a8a014c916b92a2805323e0e1ebbf18c8d768d8707af238f79502fc7c90768db82ddf27e0dc10b4bdc9d6b92a280532bd5d03e158c97983568454a25315d0941856979835717c71e531ae4b4e9a0f2457260e2f37a655c95eaf29e993de545d293a8e0e1df732fe6a8126e3ef7b944f79452b22ea38387aef2ef9aa049ddd878e51,0x838748384325dae4b4e9a0c966f0ce1a44f24e0e1df732fc95768d8707af28906477c66dc94768d8707af2c9ae4b4e9a0cb14723616bbe5f98bcda8e648dd6b92d3a683ccde132e5070ef283877dccbf9b900b86c23eed3,0x0,0x788c994ed729a0e1df758cca6,0x8387aefc632820a2097633ca0,0x36944a87eb284e24d733c4ca1,0x0,0x834de0a10326de232653b5c9a6c925cc0a3261e232653b5c99788c994ed72b1b24973028ca78287f4a92b2460a20973d6c8d5bba0fd62260e015fa3a799726c925cc0a2605e23265158cac6c925cca1729e0a1fd2ca7c91828825d8cf2356ee83f7e59838057e8fcce5c9b249732859816c925cc0a3bce0e1df758cea16c925cc0a3b520e1df758ce9e,0x8387aefc63265e23329d41c9983877dd633265e232653b5c99788cca6b932a20e1ebbcbbca88387aef2ef239e23329ae4c8e38f960af4a5bd67a83915796f38fa566dea5bd67ac100ff96f788cca75072a20e1ebbf18ca88387aefc63239e23329d41c8e38f960b8be5bd67a8393b496f38fa56775e5bd67ac1035c96f,0x768d86fe3b2a60a1fd2a4aca9768d8707af2a60a1fd2ca7ca9,0x788cca75072aa0e1ebbf18caa788cca742b2aa0e1ebbee1caa,0x0,0x5e49a89f1b2712b54007b6cd38287f4a92b2ac3ce5d09bfc93788cca6b93259da361bf8ec968287f4b29f2ac3ce5d1333c93788cca7507259da361c1ebc96768d8707afb29e23329d41eca,0x44902127cf2b5124084c50cad]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end228 : Prefix d6q1 d7q1 ar3 228 :=
  pushBatch wseg7q1end228 seg7q1end210 (by decide +kernel)
def wseg7q1end248 : List ℕ := [0x16ab8dc06fca16b4d229ccf281ad33c5da7ca0837042c983299ad348a733c858203c7e433a1a080fe4289e86,0x762eaaf223295ad348a733ca46b4d229ccf289ad33c5da7ca46b4cf1769f288c48c018bbca36b4cf1769f2c1faed2c145c8c68dad5fdcb2794945b7bdc97c525263ae265f1ad348a733f2582eab1bc2faea0bab8b897eba,0x1f887b83a1caa8171308bcf2a605c586c7fca98171308bcf2d1a59468a4fcb369651a293fa1da5952d3dbe87,0xda5a61183cad6b92d39d0f285e23329d41ca0,0x0,0x1e22aa567acb5,0x72d62ce04b2c5cf56d8354cb172d62ce04b2c1cb572a509cb173d553c12f2c5cb572a509cb03b0f0ee3fb2b9fba7042e3c8c54ca0f98f39b55325f0998e6d56c92222479b55b223abede6d72d5ca9427211cb58b3812c84,0x147e09cd5ccb5,0x78403005db2793c1898ceecb375e7bd64272d9abb363e49cb6788cca6b93279188fa8c40c9e671497bda3279d86b3bf59cb66b1fea92672da08f07b702cb3,0x139d1caba2ca657dd817e7b2e0afc7be670cb8,0x15f7605f9ecb9,0x1f632c4cedcbd5f1f3c8b332f1f632c4cedcbe606947f27f2ea05b4a15f4cc23ec85b68272dd8eeebd002cb64bde4bb4c66520ceaa4eec95f7d8cb133b664d6aea1af00ef1812772d64ba25b86cab111c86,0xfa68dbfcb2980e4bdede4cbf,0xc23dea44f97a49f04ec4632c4e999888accbe714cd8c77e585302505303cc28338f6fc0b30c857cf6338988231a4916c3b152f3d69c92cc46101b78cc32c9bbf62a3fde6e57e35fa84f305c02d1eb1cca2,0x5de3058eb25ecee9f2b6bf95271eba4020764177919204c97b3ba91b2e0e549c7b30e5bdd905aba2314c2048b2f7c3336ca82dbd79ef93238869aed87cd0e3094ad42e7314293205ab0caf7b1fe47cafbe95b99166ea97b7b24ba1073319e02ecefafcc078689f63b36415b9e9238a97b7b252f0bf3319e03410473cc07869bef8a3640c08b0c3ecca8061b41728b2bcec39e24bd95271f4ef37c3300ec3f2398195271f63f8ad3300bc8ce7b3ec8e,0x1cb88656c898d1a039d465f31c10fa62d37cc8,0x38a68fb20331ce36685302cc7,0x8338f7f28732115f91c87dcb8,0x11c8f7a9b8cbf48147b67a2654bfb239e20995,0x7e05d4863b32c99fb0a4fecb82722b7b59f2e09a609033c9952725719dae655f4c65714c8e8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end248 : Prefix d6q1 d7q1 ar3 248 :=
  pushBatch wseg7q1end248 seg7q1end228 (by decide +kernel)
def wseg7q1end267 : List ℕ := [0x3ca792bf1b280f29722e88ccb56c82c352b3358406de330ca0,0x8f3f6af649894724a247e7340efdf6d4d4989,0x884d8678acd1,0x5190638dccd1,0x1b24959b239664c36ed328b2e1a1208ba4fcd2,0x1ac4428344cb9,0x1365c9bb7c996,0x5c1d30e01735067ad77c00cd38387aef2ef2ea0e1ebbcbbca2788cca6b93291e23329d41c958387aefc632ea0e1ebbf18ca2788cca7507291e23329ae4c95,0x4723de9d6f2fd1c8f7a9b8cbf,0x182020bd6ecd560697918af3556d06e5557cd34469e44fd333195a0e37e4cc3660bfcdb1b30dff61945a1997803615bbbe65d11a7918aeccc656838f27b30d982ff3b80cc37fd865296e65e00d8573a99978027251a1fb6201597ee4bed8,0x19eccc5025cd75f5283cbaf3560e1ebbf18cd52d823917332f48e29a1e5ecc981fefcbf4b2f6081ac83d598a51bf4abe5e628b608e4a86cbd238a68bba732607fbf348ccbd8206b1fc6e62946fd2aadd98a5f5283c23bb360e1ebbcbbecd,0x69654b58e336579a99b204cd5837073efb33551b0301401ccf602c5b749e62d3b00641e798b46c0c062ef33d80b16df8498b4ec019111262da5952d3dbef6,0x5b58be28433496d62f89d4cd2,0x3678d63e833699b1fae100cd65afa6aaf5f264597218e97cd872efb1411f2653b5147870cd636a96d72c26104dddd8ac1cc666938f5a62611678d11136974802dbf6ef730149354f8ee98168431cf28606608ddd72d6981683919b707301c763d849e97436a96d74a26104dddd8b75cc666938f5c42611678d111ae974802dbf70d730149354f96698168431cf37606608ddd734e981683919b8e7301c763d8516974,0x816c94e55732205b253e0fcc8,0x8387aee89e6620e1ebbee1998,0x3bd5cea95cdb43691c51eb3410da47121dcd0,0x0,0x1a3a202310ce2516c8a1693385e23317f15cde8387aa83b33797743df48fce05e05082e5337de23317f15cdd8387aa83b3375e23317f15cdc8387aa83b337178140ed31cdf788cca75073760e1ebbf18cdd788cca75073720e1ebbf18cdc5b9ecb02578318055f252eb4d81062a2aced35758209267ce4601676e85338e041c91f99ce3480bb40d72889fbc8aac8fa225d609d1dbf391805a23256ce38107365f6f38d202ef3feba227ef233a47a889440273ce5f34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end267 : Prefix d6q1 d7q1 ar3 267 :=
  pushBatch wseg7q1end267 seg7q1end248 (by decide +kernel)
def wseg7q1end279 : List ℕ := [0x5ded9c04e73bd422393cc4cf16c2ccd00b33c2043631242ce85f067cceeb3ada40825638cf06034ad1f273be0e1ebbf18ce86036c9c25b3ad78140efc5cee5ee8b64ca73b9da22b39e2ced7f0bc0f33f3a5cb78f5035ced7f0bc0f33f3987613fa2d0e2482831f00db3a60a0c7c036d1a65cd410c173b1ae2ec0cfccec7dd2f4133f3960a0c7c036e23,0x614a74a1ecfb5c150ec02f3e9a3ffb2fc8cf968ffe846733e5ffc976877c797ff25da1df3e1ffc91d209cf8,0x1a3a202310d083e37056d7341dd15a23f75d038387aefc633fa049dcb7b8d02762eaafabb4195d79ffbced0183858de07f3f1accf2bb3acff5808e30b93416049dcb7b8d0a80f461458f3d60e164964bcf274e2b8a1c73d203d185163d1574e2b8a1c7426049dcb7b8cef83858de07f3a2049dcb7b8ceb4e3a797697411d38ae2871cee,0x7f8c0c99b3435fe27bfd9fd0d6034ad1f2742980db27096d0a6034a8a59b42980db15233d0a7e72f5c9c39bdf9c3649a3e6f481cca57933a52094f3918ce9481cd7c1a33a520952939cce9,0x18726cb000d118226cf55d343a089b3d574d105363ba4b0340e0e163781fcfe6036c9c25b40a089b198e5d105363bec48f40e0e164964bcfe6036c548cf40a089b3d574d0f50fe8050633de0e163781fcf38226cf5f473d933be0465ad164cefa955e345a089b3d7d1d098226c663973c2041c91f99ce874fc3ceb673ae089b19b79d098226cf55d33c2041cd97dbce874fc45dda33add3f117768f35,0x1cb48492f3e008a0d1587cf801cb796f4b3e008a195f0ecf8,0x0,0x837073f9273e5e1d63dc72cf98387aefc633e5e23329d41cf9,0x0,0x2bf14f7b0f3ed5f738661fcfb2c1fc581873ed602d5e7bdcfb,0x672f1f4c3b460dbbd44f3dd1667335892a3460dbe781b3ed1660019280af455800ebc8f8d156c8b34cbef3a5b23545bc8ce94ed420c4038cd3b616829ae336c8b395863469b23557ee5d1a,0x16d5990400d2175f2f5a5074817743dfba6d1f75f43756ef481e21f0e96ad1c8382a82d07471774ded5add1f788cca75074720e1ebbf18d1c7887c3a5ab46e0e0aa0b41d1b5167bbf933479e21f0e96ad1d8382a82d07475e21f0e6d6d478382a822b751de21f0e6d6d468382a822b7519e23329ae4d478387aef2ef51de23329ae4d468387aef2ef51975b30ca49e1d60158129c6d660418baff6b596c925851677a20a2085807de8480eabb4da901fbd489669a405d609d5feb875b22ce5618de8828102671b7a1202ef44a5a407ef233b762901807503fcbb59810dee9542d651072ca202f36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end279 : Prefix d6q1 d7q1 ar3 279 :=
  pushBatch wseg7q1end279 seg7q1end267 (by decide +kernel)
def wseg7q1end290 : List ℕ := [0x177b670396d2a73de672a634a55c75a9cbad278382a82d07491cf8987827d29571904836349e0e1ebbf18d245f4496304b49a0e0aa0b41d228382a82d0746cb91553c88d252e4230b63b4957b1d0a487d2850a3e682b74ee0e0aa0b41d236358f26fab5660e0aa08add568382a822b737151109cf03d4c6366fac20b5660e1ebbcbbd568387aef2ef3720e021bf8eb3654492e08d753175b30ca49dfd41d8bcbd16e8e0418baff6b43523f62043b7c6042b176a9de883808711feaf57582757fadfd52312411577c6041cd97dbde841cc96f74ae8e0437ba550b4383858de15aaf54434b80c0f16,0x157e1129d9d355efc6f39a74c5cf712a685d3475400b60034cd7c19f3617d308387aefc634b580b2deaf3d2f5f46b2d37f4ba0e0aa0b41d2b75400b60034c99ae5cf006d3c8387aefc634b1ae2eaea4dd5a659e0f39af5360e0aa08add4870238be26356e0e1ebbcbbd575dbf92db1b8211412cdf58ba452390c1a9f7ba0a2085807d9f75400b6a53859fb85aa2faba8,0x5ded9c0e5b4e9d889f1340d39762859941f4e5d4e97cfc0d386b8bb0210b571ae4b3c683d5c199a4d813387c6674f0acce1f,0x3d8d30777f501f9a10b546d3f3d8e06eaf350180d2b47c9d3d8382a82d074d9173f94930d3c8382a82d074b1f9c3649a3d3f45c8c62a074f20e1ebbf18d2c7e6842d51b7c9f9c3649a3df2838086fe3acdccf0d1eb97a127e6842d51ae71806861124de933c95a9b26849805a23256de97e70d9268ee7207b0e9d2ef37,0x2087cf0e09d4474fc45e717505398164af0d45602cb7abcf4ddd3f1179c5d315dd37b56b750dd3f1179c5d308387aefc634b58745f4e36d4274fc45e71757a0e0aa08add58821f3c38275460e0aa08add4b821f3c38275760e1637365b38526d1b94d754175b30ca49e1a65141cdec2ea60418baff6b8874fc45e7175d2087cf0e09def8107365f6f67e087cf0e09f38,0x0,0x5aecdb0f0b4e56c1058491d39837073f9275860e1ebbf18d608387aefc635860dc1cfe49d60,0x0,0x4dbb29ad3f4e9368fbaa80d3a539277f5f358d4ea6cbe4bd6357f6a06af758d60376db8cd63,0x200d300e4bd558034c0392f551b0b33402cd518387aefc6352cc461c588bd535e05082e53549cd772485dd508034c0392f53e0e1ebbf18d4939be37a1035360e1ebbf18d485d6cc2f06f7c9b22cd32fbba27f02e31512cddb24960f9fde96b8bb033f38d9da36e08ace34768b9b7f7f1a5da2e6dfdfa1651d2bc2f9b889fdc6fe63cbcc,0x195214db9b58d77ea3d2c8d6268cbdc599b585da36ceab7d5c5dd37b43cf58193de2f573e0f768b9707ab8f20a1812f3ad5f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end290 : Prefix d6q1 d7q1 ar3 290 :=
  pushBatch wseg7q1end290 seg7q1end279 (by decide +kernel)
def wseg7q1end302 : List ℕ := [0x14199d5a3cd7130f21a64eb5c1a307cb9aed6d8387aefc63599d9200aaded6f80e9e99fa35b970da223c7d6b82860934bf59142b0d4c50dbc478a6281c35b1cf8c0b161d9d82860934bf525cf8ccfd81d69828825d7f3521b240ee6d2d6833244817b38ddcf8c0b161e3568c1f2e6baa9da0f72152eda2,0x8240582be7615ee328efa6d848226cf55d36020e1ebbf18d7d8226cf55d360e090160af9d7f8387aefc635ee090160af9d7e4b099fb46760994d6e919bd8d8387aef2ef5f2089b3d7d1dac8385924fbb6a60e16493eed1c5444273c0f94948fd87c54df68288214d375ca0e1637365b417b8ca3be9b5a92c267f1d3d826535ba59576360e1ebbf18d7c8226cf55d36b20e164964bda9838592592f47151109d877e52523f62043b7da0a2085807d7283858de07ed05ee328f460d6a8240582be760550c0b5a35da5838592592f684ee3bc382ae2747112d5607006090160af9f17,0x1b12a3c74bd8c8226cf55d361e0c9018b77d8b8324062ddf62a089b3d7d1db45d6a66889f6260c9018e10d8e8387aef2ef619b12a3c4eee5b5444273c0f95144ee8ff93d6b82860921d759175a99ab9bd8983240641b763a0e1ebbf18d866c4a8f1d2f96d51109d877e54513ba407c35ae0a1824d2fd648226cf55d36214cc27f0fee2e,0x59800b32cb655f9c3650bad907f89f01c4f651fe27c0713d93782921ba5b63a0e1ebbf18d864e065029fb64a089b3d7d1dbb838592592f6cd35d394720d918226cf5f476b60e16493eedaa480bb404ef5e60a0c7bda2e5035f7a0b5c35cdf9c3650bad6c590506baaf975642500045e738226cf5f46eed2f4342975e2f7fd6e4f34ed9d35d4595d9f38,0x6b4d1e19cf669b0c419423d996c3106471b61d0c36f94d4d988240582be76d5a1952c3fed97478a6281c3641b0c4191c6e5e56d87178d39660a0c7bda2e515a32fb992f7fa0a208534ddf45dc70e398f5b60e1ebbcbbd6668654b35cb65d1e298a787d906c3106508f9795b61c6091e5982831f097394568cbee8a8dfe828821601f7d1771c397d7d6d8387aefc63599b0c419423d9653309fcd6f8c9b0c419423f39,0x6b92a276df6ba0e1df732fdae6b92a280536ba0e1df758cdae,0x0,0x74aeb486436bd7ae3adde2daf74ae8360276bd7ae2e945bdaf,0x8387aefc636c1ae4b4e9a0db08387aef2ef6c1ae4b4e743db0,0x3696a137976c4e256cdfafdb13696a14c376c4e256ce4d7db1,0x0,0x38f0cfc836c86e0fa1498db2038f0d2bc76c86e0fa2069db2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end302 : Prefix d6q1 d7q1 ar3 302 :=
  pushBatch wseg7q1end302 seg7q1end290 (by decide +kernel)
def wseg7q1end313 : List ℕ := [0x5ae4bd68af6a0cf4015f8cda774236a06b78ca007770a5eda6742369fd438ba0650ad24fe30801ddc20078c4aba2558f6e2f7fdb1e26ced9d14c1e3187e2d82831f00db3a2007770a5ee2c6c92583e7f68e0e1ebbcbbd9f524a1bc36768a007770a5ee312ae8959c938bdff6c78e6db67453078e27b8b60a0c7c293ce8801ddc20078b1b24961459da38387aefc6367d49286fa4dda2,0x614a77282db25afe41b15f6c5b0b33402cdb029475f38036bd470cbd77fe5c6c4655cd5376208f07b95fdae,0x6c4655d6c76e9d8fe402f0db96c4655d6c76d5b0b334289db86c2ccd0a276d15ffe4d5c3db76c2ccd00b36ee0e1ebbcbbdb36c4655d6c794e0a04094d5d786c4655cd536adb11957354df8828604aa036815ffe4d820db76c2ccd0a276ee0e1ebbf18db36c4655cd5394e0a040998fd786c4655d6c76adb119575b1df8828604bceb681b0b334289db6,0x43b0264b2370112bebdb76dc043b242ee5770112c730443dc06034ad1f276f980db27096dbe59050681f79bd6424ff217e6f788cca6b938cde22ab7217e33768db822b38cdda2e6dfdfe33,0x561ffd7dab71d647a63a50dc7562436c41371d648b48beadc754b519a7c771552e54bb8bdc56679d27a5b70d9a00a18fddc36679666e838e199ee0c46de38647a5422338e191f1c3159e38,0x19cbc7d30edcf6c2ccd00b373d68edb897fdce563d4991ab73930af3f0f0dd282860934bf59a0e164964bd666036c9c25b732089b3d574dcd7f2833e8837358ff19ee0add082860934bf52e0e164964bd4b49a8d0295b72a089b3d574dc9828604a926d420a2085316b4f6c3bece4c38e6089b3d574e355a3b6e2f731a9a0f72152ee397f2833e8838d558f5266fec6a,0x8387ad9c0b59e0e0c4825ad67033a52e31f720d1e512038d670345d7d1af720d1d2a3b90d67033a53a1e7720d1e500e82d670345d89077720d1d2929dad674efd7bb8f37213c24029e0dc8,0x5d554ef0f754f2ef2ee6add505dfe41f13754f3196ba6bdd5,0x1bf511149376db0c4191c6dd98226cf5f477657c6f31548dda7511956d4f76a09016089cdd8,0x260e8dbf7f7812eb5f0b58dcb051117355377d50c928302dd14cefa955e377ccc7e747c7dde47d91e74e37112c51e2267dde3f99b6e72f5a9edf76d20bd6a57582a0f1367944f702860ddc4b5dbc309367a08cf4a0f1e2570238bcf7a935ac93b83cdaef12a51a9b7f775ae4b4e478dbd7e72f5e61f775b0efb3930d4c54471165a35302a3a25d11d4e672bce673375d49b46e535d4e52390c1a9f451ae4b4e478dd4762855111f450bb25db095b5146a679e4d2d4c414078e86a4d524a1bc3678954cc04b37daef,0x39e3d7aa437885609c2283de345f79d1a93789b024cf0dede17dbbb911077614f86a3ddede1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end313 : Prefix d6q1 d7q1 ar3 313 :=
  pushBatch wseg7q1end313 seg7q1end302 (by decide +kernel)
def wseg7q1end329 : List ℕ := [0x783e439acb795e0f849d2bde543b557e0937850ed9fb14ede1,0x320ec6063799ec1280149dd9032b7b9067799ec23652e3dd9,0x5e52fa40337548b009efffde27a4912d37f76a0e1ebbf18de636877ad327794ed974ae97de7,0x5325969a9376e0d53fae00de3533eee410376e0e1eb8138de3,0x19b7c9a6f2dee672f1666e37bdb0b334289df07f0bc0fcb367d7c19f33baded65cfb2932b7bdacb5d4330dee8387aefc6367d70ba5e5c2ded7f0bc0fcb37a59eccc4db9dec6c8b34cbef7b2043630fe5d9c66cee2473388a0e1ebbf18de96b90b6eeaf8899ed5fc503deb6b8babbc1f7adf75e3e977d9b,0x8041416c0f7fcf8ffb9473dfe54302d5f637f20e1ebbf18df45f067cceeb7edbdbceedc1dfa8041416c0f7e20a1812f3ada03df4122b375cd853bd1d02df98041416c0f8020e164964bd57450d2600bf7d60e164964bd688041416c0f5d20e164964bda3828604bceb67dc303232e7e3d,0x5b041607f78097c090e220e025b084f4e5f8097c19f33bae026b2d750cc3805accf2bd97e01682ed52957805a0d4ac4bce0146fb6ab17f9e51bf61d52ce79838592592f8fa0e1ebbf18e3e828604bceb8fa0a2085807e3e,0x3e3fee51cf81d10f4ca4fae075363ba4b0382d518d1fa08e0b41917cce478191240849f3e066c225f1b2f82964177be0be043cc65ae9af754ff1444a22dd550fe7bec5390147f826225e40,0x65450d6f3e11,0x46ea965fe382e0e1ebbf18e172bdd05e93b86148e430413d5c8387aefc63805cb7447614e19,0x560c9f21978715834ca4fae1c,0x83877dd647885b3cfa4547e1c,0x70c08ab70b57dc2a53ecf3d5f466625a57f87d049ef089ce0f467d60a8bb87d066f8cca7e0f,0x48e1a0ca7580125a3265dd6005c5640e23880b8ac88f32e1005c99d548b880b8c5e0999e10,0x54fc810478441542f73b4e11,0x1a3998fa43e2975400b6a538ad24054ad30e2873dcacddcb8adef1d7b50fe2a810d8c490b685acb5d40d3e298387aefc6368536a3f6d91e287f0bc0fcb35d5edba0301ee27810d8c3f975de0e1ebbcbbe267dd952da76cfe0e1ebbcbbd77810d8c3f977a20e1ebbcbbd767ef233a47a7ba043630fe5e268387aef2ef7a2043630fe5ce78280fddb82cfe0a0c69fad9ee524a1bc367896043631242d778387aefc63899f7654bb57b3f8387aefc635de043631242de88387aefc635d9fbc8cedd89ee810d8c490b89a0e1ebbf18de8810d8c490b39e0a03f7b9ab3f82831a919e7b949286fa4de25513b9f91a716d46e4bbb46c5b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end329 : Prefix d6q1 d7q1 ar3 329 :=
  pushBatch wseg7q1end329 seg7q1end313 (by decide +kernel)
def wseg7q1end339 : List ℕ := [0x7bcab7ac82da1efa2add7ce338387aefc638dd61644c27ee363f3122aa87888fd92cce55e2c6c2b3c61df8920e1ebbf18e3970d0044c1f8d8ed974ae97e3a3f4b264a0b88d8f667298fe353f4b264a0b8d161644c27ed1a22715bfc47689efa2add7ce2216ae0825238e0fcc48aaa1e3322715bfc478e60e1ebbf18da24b2bcfa8deda12d85d024ee2c22715bfc478dd2e4dcce55e35,0xe565a100f911a40825895e404d06cc62d390dae2ec0cfce3e2ed1278b3f9060a0c7c036e3c,0x44eabb138f9148dcc3bce7e4623a36c71cf6912f9cc9f98e470ffa276f5b91d1e8662e00da42f7506d44f919809fc5ea3e273003cc290f69144c647f86e456bf67178eb69150a1f4047e2737d9f469d78edae2eaece1b6a73c31f8f078ed4baffd1edcea6842927c0b8ed4baffd44adea46ea3896977aa00f4204afe3b46ea388d233a91ba8e2348b6a37d9f47cbf8edae2eaef3eb6a73c31fa1ef8ed4baffd44acea6842928ef38ed4baffd1eddea46ea388d237aa00f420969e3b46ea3896973a91ba8e25a5b6a,0x3ec8a0c6979246230ed7f7e304374e9bb53931e1d63da15e4b4377378e178c939c934c8be2e78758f685792939b873938e4837789088e73ba0e1ebbf18e4255adebc8f38f60e1ebbcbbb6e8387aefc637b5ffc585cfee3f8387aefc633ade1ba97dabe353778909bcf3ba0e1ebbcbbe4255adebf8378f60e1ebbf18b6e8387aef2ef7b5ffc5861b8e3f8387aef2ef3ade1ba98265e35,0x922052f93e4d53a9b2f92f9115f6b27672e4453a9b31eff9115f6b27fe6e44,0x20e1ebbf18e43788cca750790e0ad0db69de4377b952531b90d7dd0ea342e4e,0x13c18142f0e4f8387aef2ef90136da384bde408387aefc6390136da3871ae40,0x208cf4a5abe5a8233d296af961ffc1c8bcae571a0c6ebc5f9657c19f3617e568387aefc6394608cf4a5abe5480376dda8394e0a0c7c25cd787ff0722f2b5e585685df97e558387aefc63941d3cdc4347df54eeca1e8775a60e0aa0650d483aca6be41f8360e1ebbcbbcf23818926b035e98495020a3e2d8387aa83b33a0c43b58c3ee734eeef433d78d59caf399ccc7a,0xd19fed548e6229c4eefb0f990933120469e643976d5a23398912d2c6c67e6145cfe542d79810f26d0005e603ea64c31a383cf2a9789cfe0f39d93c56971bdd2f42e835e4170b6bbfdcf904e3925d227c6f,0x1705417647e6b1ff1fadd7b9a5d4573aa90e6e7515ceaa4399dd4573aa90e663dc210acdf9b5fc82830c6e687f20a0c31b839d4573aa90dda71ded7da17841fc82830c6dd97515ceaa431ecdc22431d2e43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end339 : Prefix d6q1 d7q1 ar3 339 :=
  pushBatch wseg7q1end339 seg7q1end329 (by decide +kernel)
def wseg7q1end352 : List ℕ := [0x70d0044b439c5c41407c74e7183506325639d5d91d8269fe5f4753734aa39cd199896928e735692fd1d577d5616370580e72560d259f333d20dc1cfe49e7470d0044b4356889859e4ffe655626b43026e915d81ed5f2ceb5626b430277d60d40c7fd1e74710501f1d3569630b60c58e725692c720033d08b5260343e6557c140b50b3ad5a4bf4755ba483506325639c08357e965fb747cb0781feb6adf395d9322dab,0x4d17ff2c079fd379116441e7e5f20059b8b99966f4bd123e774ec49887739820e1ebbf18d5c,0x20d418c958e83,0x59866112f3a18eac859469e85,0x542f969e6ba219c9ef5331e86,0x31421e802b3e0a4d4cfa40b7640237b74176b91bda1e96be0f835031ff4783d30d59e3e5dae71a05562eadd8ea3ad7942e8123481e77af9e57b160f77ce81,0x13317471776bd0f60c0729e8758a850906fa09cc0a83939e8a6615325977a260437968f8e6e37e04a5b1b3e454df3b81cb7871c55c57bb5860e1ebbf18e108387aefc63a11d3b4b4f19e04,0x786e234acfa14cab42ffdae8b,0x88bc203eee112213619e2b8460d418c958e83,0x177b670396e9381255abeafa40cb7c9650fe8f5f02438883a38f8da8dac8e9281255ab53bb7a0e1ebbcbbe8c10fa49fc4b9da0e022ddbad2b5444273c0f9c1ffd2adfc1e1283858dcd973f0f8da8e1dfe9281255abeafb7a0e1ebbf18e8c10fa4a35039da0e022e274d2b54442761df9c1ffd2add64e1283858de07f3f1ffd2add64e9181255abeaf92204956afabc7d,0x177d70f44ee9d7e70d942eba6877219fd3ae9973c9758b8ba71341b2e1ebe9839d38c1abba5a0e1ebbf18e8c8387aefc636cdaccf2bb3ae948050f6a8c7a6e0e16493eee9773c9758b8b9ea0e16493eee508385924fbb4b20e16493eee7158863c5bb784e0e1637365b89410c7658179e1f9c3650bae737e70d942eb86a0e163781fb885131966c7b909348164d39c70,0x7d3dc48d8fa91d3f1179c5ea27515ceb3b7a85d4573acedea074fc45e717a78c4a17062fea3108582128bb7dd4573acede7b8385924fbb9460e16493eed2d74fc45dda39c948fd87c54e1483858dcd96e28c4a1716baea31085824b43b7dd4573aa90e7b838592592f9460e164964bd2d74fc45e7179c948fd8810ee1483858de07ee29b091ef452e49,0x5f067cd85faa2088a583daeaa5f1bcc5523a9d7d28f7b4eea6523ec583efa9527c349fd6ea95ec742921fb8156ab60689e7c602a0e1dc39d168cbee64be158387aef2ef7d20e1ebbcbbcfe83858dcd96e2d27c34aba7ea95ec742a507b8156ab60ffde7c602a0e27379d168cbee8a8e158387aefc637d20e1ebbf18cfe83858de07ee2d38f2588cfead52312407e3929b94f231d3c7c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end352 : Prefix d6q1 d7q1 ar3 352 :=
  pushBatch wseg7q1end352 seg7q1end339 (by decide +kernel)
def wseg7q1end364 : List ℕ := [0x682de3e277abe08d4a0573ea58387aefc63ab208d4a0573eb0606947e90b6d205c4c2096e9e2e0ecbe3e7950efc66354ce5b81e7c1bc0fab8f02afd52ad2f8387aefc63a512c4823fa5ec18387aefc633fcb83b2fdb3e543bf198e81b96e079f073bdeae3c0abf5e1f4be0e1ebbcbbe944b1208f523b060e1ebbcbbcff8387aefc638b94401c7dcdead,0x112e0e1ae0e9f625327f05bad51ba80bbcce9f803d082683ad1472fb6925d7e659dcec63bac5d837c54f9eab625327f05bac54ff6e0a11d7e73dc4a8ed7aacdf023d6fae95509ba0a60f4019ea9ee970df73b0b3f2173a5600f4209a0eb36c0e07bd7b7dc5a3f88585d2568c38d95e2d754ea7e13c1e520ffa8ff28349545e0eccb4e526c0e3d5b6ad74df023dbb4e95509ba0af834019ea9eee2adf73b0b3f345ba5600f420743eb36c0e07d0637dc5a3f88a3fd2568c38da8cad754ea7e187be520ffa90056b49545e0ed16ee526c0e3d6e52d759ea9eec04c028286092a6fac9b0381f1f2c023c051e465b89cccf8b9357e27,0x20ad20b53bedd77b99e4d93b743fd69e60beb825eb70a6e7ae09c6c5bc5feb9,0x9bff6243ce661c04f40997999756db9f9beba68565305cbae899acd40ffebb,0x47db5b8f07af95b22b078ae8f8126e3dba3ada009fb8d36ebd8387aefc63aa182020bd6edb58159f58893a84b60a94deae583ac14769db9b2009fb8f93ebc8387aef2eee360e1ebbf18dfb391ecbc9af814eb7624c51d3135d3886933a65d5205c9ebd022d82a54a93960eb051df30e6c8027ee34dbaf20e1ebbf18b8d8387aef2ef7ece47b2f00ee053add894da34c4d74e223c0e99754817312340a0e1ebbf18e328126e3e607a45d4fb805cdc22,0x14434a62cbec08387aef2efafd442c33c5be0b8387aefc63afd442c339fee0b,0x2213612bcb9cdbbbe837d3e7351b8365f579f59eb7fdb83e7d228cb8b42b9cdbda3e19ebe7347cdd99c92e39fad141057b8e273825eb7785870f505906e16783e439acbab579c569c83eb7273825eb77a449c82e18dfe161c25d3dc2385921605d2acb8e7f3e8def7ee389c82e18dfe915ee20f4953adde1d63dc72ead8338f6fc0b411e0f849d2bd041c6b5e0e036d8721c0c080db6,0xe4e9b0f3bae97017c5bd5ebf6b0c666e87ae137584d583ee14835f9ca23865a35c68d9ae77,0x20e1ebbf18ec04ab16ef483b89fe49ca62ee7e4ab16f10dfb89fe49cad45e7e,0x17b9aede30ee374dc84877bb8c40ee47405e1726315adecf85c9811559bdebb,0x1168942367e7f6692fe23b39fd7e0211baae1875764d7d638609cd77a388eb9,0xf634c2e6aec95a7f94565fb187721b189bec56034ad289bb09970d5dd47edd30fc19ecd7b1d970d5dd47ec34ee03e4b6ba01970d5dd47e774410752a17865329eaa062de16027f18403a0559153e626e44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end364 : Prefix d6q1 d7q1 ar3 364 :=
  pushBatch wseg7q1end364 seg7q1end352 (by decide +kernel)
def wseg7q1end387 : List ℕ := [0x1ed3b89b97b2d7c6f31548eca762eaf7447b34f91e22130ecc762eaf7dbbb909a25470ffe827dca372ecb9f9d8babdd11e1747d91e74e3788f91e22847ecc762eaf7447b909a2547f2de827dca3725579f9d8babdf6ee1747d91e913f788fee9f65d1ed6,0xceeab470fed28387aef2efb09794caf135ec28387aefc63b09794caf392ec2,0x542f039e27b560e1ebbf18eca6b92a280536c4a4e323808ed38387aefc6399dae4a89db7db12938c8d6afb4e0e1ebbcbbe67,0x785a16b053b6488c572d9decb785a169c8fb6135ca6f33ee67785a169c8fb5d96ada54d6db01c985078d3b1535ca6f59be67785a16af77b5d96ada5990db01c9850952fb15ca220924fed6,0x5ebb6b9f77b6dd2c4d2b8bedb,0x11d4dcd2a8e81733f056813a0519f3d0541bc67268863276f19aa85d492ae1f759c59ac0787dafd02b22bed60ef58a46c7b69b05bfb1c5ed6,0x8338f6fc0bb6c8809f775dee5,0x1009364d83edc8387aefc63b360db0d8e83ed83dc375ad37a0a0e1ebbcbbd398387aefc63b98f70dd74c1e828387aefc634e60e1ebbcbbee6,0x788cca7507b9e0e1ebbf18ee7,0x1a4f881d1fa0c693e210bbe83,0x6526f1e2ebb8c679f9704fee239d7c557afb74d9e505bbeee14ec4986b1798148e4301ede01,0x6674bd0ba3b9d2b43225e8ee5,0xc66f94793ba831c621de5eea39d38c1147b0d96fc78e0aec339d7c557afb0d970d5dfa4ec3,0x7ef0e7b5a3989fc208ae37e6203c00cfb3f9a00fba0c06de68627bdaf1e7bb589927fbaaeed,0x92c2d86c8e024331be473aec5bc44da18de640f29ee8e5fb183ca7ba397e063b44fa62fbbb9d88706d15ef08387aefc639b466cece404ee4717591f6afbc5e1d63dc72ec5,0x29623253c7b94a588db2e6ee5,0x30e2a4bcd7a10c4a1571a2e84639cf46f0bb98e2c22b842bb463e2a578bfb98e435dbb7ebb4,0x33a1f2da63a14cf41a3836e85,0x642b4483e860190ad120f871e21833d66ee7,0x5315ec5277bd1ae4a8a014eca6b92a280539adae4a8a014e6e80490254efbc80a44f9659e696b92a276df9adae4a89db7e6e8049025e63bc80a44f98b6e69,0xe53ab93bfa183950377fde86,0x8387aefc63a1dae4b4e9a0e878387aef2efa1dae4b4e743e87,0x828825d8cfa220e1ebbf18e88]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end387 : Prefix d6q1 d7q1 ar3 387 :=
  pushBatch wseg7q1end387 seg7q1end364 (by decide +kernel)
def wseg7q1end398 : List ℕ := [0x7369a2c403b2c3cec93450ecb5e532bc4d7bdda5952d638ef64369526227bd60474242ace074f05ca115381d0da54962cef5811d09142781d3c17286b1e07,0x959308f1cedb483c854ef3870f2895c673e85,0x4d638b58a3b72049ab8f6ced85f80f9c8b3b360e1ebbf18ef6250f050e37a2a0d53ecdb4e893ac1b2a4cb9ba0e1ebbcbbbc98387aefc63880943c151bbe8a8354fb23eba24eb06cab8fe6e8387aefc62f260e1ebbcbbe20,0x47d904d6ffa2d1f6413362e8b,0x6aa17524ab885d67166b01e21,0xfecea8a36efb3fc6c23cd3becfed55c616efb3fc00e7ed3beda16505b94f306400924f33be968a8289ffe928280fddb83a31688e41ff0e9282831ef68ba3168ea57943e92828604aa03a3168a68d8fce92828825c50ba31a16506508f306400926b8fbe968a828c5ce928280fdee6ba31688e4224de9282831f0973a3168ea57ba0e92828604bceba3168a68db59e92828825d7f3a31200d06366e91480bbd0a13a452029821dee91480eabad33a4535d47d231f3a,0x0,0x0,0x1d0bbf0f65f00742efc3d97bfdd09060a35eff4b8254f02fbfa0e021c4b6ef87424183c9bbe52dff47ed3f1e8382a81a1fbf544c647a95e8d83808b76eb5edd09060c5beab513b9f8757a360e1ea9c32d7b742efc462faadd09060cc9ef94b7fd20e37c7a0e0aa0b41efd513191fd3fa360e022e274d7b74241827fbaad44ee7e68fe8d8387aa83b35edd0bbf0f2eeab742418316fbe52dff48432f1e8382a82de3bf544c647f86e8d83808b8aaf5edd09060a35eab513b9f9b1ba360e1eaa123d7b742efc3d97aacd8a881a8bf1b,0x6321fac7ffc11909f6754bf046427d9d52fc0d8c87eb1fff03652546558fc0dfaec443d6efc62248e479fc0df6f6923beefc4d72d16aebc0539c0f7ad2f015330ad204bc05faec55cdabcf5233409febc05f6f6a3cc2bcf533eeb14e7ca9f7023a9a0be57ec2346d4af960a03f76e0be58382a3a24af95909f6735cf024d72d1745fc0539c0f7d2ff015330ad29bfc05faec56194bcf523340a95fc05f6f6a417cbcf533eeb27cfca9f7023ae5abe57ec2348032f960a03f7b9abe58382a3b532f95909f675b9f024d72d17617c0539c0f7d9df015330ad2b77c05faec561cbbcf523340ab17c05f6f6a41b3bcf533eeb28abca9f7023ae91be57ec234810ef960a03f7bd1be58382a3b60ef95909f6754bf02,0x76ffd5aabf0819ca43692fc2126920d4dcf07489c87a30fc1d17372277af0543d0d2f9f7c1545fe785d5f064b79f4b50fc19463f2885aeae4c8fffcc53ab968ea57943ed0828604aa0361a0e1ea9c32d86517f9e2a3fc192de7d31fdf06518fca473bab9323fffc88eae5a3a95ee83b420a1812f3ad868387aa83b3618e3321dff1ead39d049e9c3ab55c9daa89aecf]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end398 : Prefix d6q1 d7q1 ar3 398 :=
  pushBatch wseg7q1end398 seg7q1end387 (by decide +kernel)
def wseg7q1end409 : List ℕ := [0xf218ad2ddf0a3d90439f0fc294715425c6f094ec498892bc26013b68164f1f834f921383c7d0faffd60ceaf46f7469627abd4cfbac502ed1804eda0f07c7e0d3e4873df1f43ebff61a7abd1bdd1a7e6eaf533eeb1d7fb46013b6838af1f834f921c1bc7d0faffd90eeaf46f746a22fabd4cfbac7cded1,0x7514df9defc160d504266ef058126884c1bc140ae9b64e9db424c1df508b6d09bbd9e78adb4810c5871b3c25abe0c3bbef105dcfc419ffc417b9a21033f10033990160f6d09504074bcdb4276e8a20936d1d3eabf0e1f058339e0bf53c160b4fda840f0b810c5871b3c16049a21306f09,0x20e1ebbf18f208387aefb87c820e1ebbea0f20,0xee74f380bb3897cf71b64ece270aa09463b38887619db9f2162e81d7c3fc85aa1dea2fbf21044e3aa6d762c346e5b824d8b74960eefe3c30417f8d540d8b02bb1036bba78930a07ce7e9e26f00a413fa7a04315e5a3f0974960eefe3c34114150f37d87192f5924c761c71ce9664dd8752a593d8abc21fe9fa873af0882ec36915bc220432a1be5f0a,0x16e4024222ed25b900906d3b496e40241e6ed2,0x645430fe37c3d95576cf34f0f645e3e9b37c3d9af9d8d6df0f655fe8d9d3c3d9f0081d14f0f66b96f657fc399eec66906f0e61f900307fc398beaa9bc6f0e61f3f961ffc398bd68e826f0e66b96f4923c399eec661eff0e61f9001423c398beaa94aff0e61f3f945a3c398bd68e10ff0e66b96f4847c399eec661b8f0e61f9001347c398beaa9478f0e61f3f944c7c398bd68e0d8f0e,0x754006e82fc49d9201c419f12753a5f3fdfc49d8f05b97df124d72d16aafc4539c0c20e4f11693ff19f3fae1ad04c9a3aeb8694599478fae1ad348a4d6eb84d72d17423c4539c0c2341f11693ff1a8b3ae1ad04c9c97eb86945995103ae1ad348a733eb8,0x828825c50bc4c7e5b5a69ff14828825cda3c4a0e1ebbc4df22828825c42fc4a0e1ebb9f0f22828825c50bc4a0e1ebba27f22,0x0,0x17c090e47df1941be772113c6a089b3d7d1f195f067cd85fc61d44655b53f17823c1ee57fc5cd1a9faad6f0e6c3106508fc620e1ebbcbbf2e8387aefc63c59442c45a50f16510b115fcf06d442c457f3f2e8387aefc63062049558c8ef15510b1169430620e1ebbf18f2e8387aef2efc59442c457f3f16510b11694306d442c45a50f2e8387aef2ef062049558eebf15510b115fcf060db7a80a30c1a513b9f9b1b05dda36ced82c17,0x475432c22fc760e1ebbf18f1c51772cf723c3d1d50cb0c2f1c360392774fc6cdf81294e6f2c51b47cf83f075faed0859cf2b4f0873fed7c651d50cae65c1c68c38d95e3066015990c40f1737e04a6683cb146d1f406cc1d7ebb42295bcad3c21d06ccf19475432c30b071a30e36a32c1980566443ebc5cdf812977af2c51b47d0cdf075faed08d58f2b4f08741377c651d50cabd1c1c68c38da033066015990ed4f17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end409 : Prefix d6q1 d7q1 ar3 409 :=
  pushBatch wseg7q1end409 seg7q1end398 (by decide +kernel)
def wseg7q1end427 : List ℕ := [0xde9684373f2d37a5a0fae7cb4de96840dff2d,0x1da1b28ebbf202cefda054bcc5426e82983ec22cefda0f9bcc5426e82eabec2,0x788c97ee93cc9d5212de88f32,0x2cc2ac042f0960e1ebbf18ec757928445bbc45ae4b4e969ec783873a00e3b1d5e4afb0def116b925eaa27b1d62a521b22f257aceb73e67c8d928ed85a7f25,0x3aec043e33b25c749eb8bfec96a89fedf47b31d6138d9a8ecc6c390a366bb58415fa4d55f33264db2440fccdd7e8e0aaaf2825c77dcc97c9c3fa389671f12,0x3ababbe69b09dc684ca2d9c271be56ca70fb5c9b8144b9aed76ba0f563d7b59d88706d15f28519adcf51fb4d9e42980f5ed30fd1a7568bc8a0e1ebbf18ec5788cca7507b143f469d5a2f12,0x246538ef9fb6c9194e4637edb,0x4bf35fd6aecd1ee00a9d5fb347c3a028f5ecd0cf66cddc7cf1b38454e20f3c6d83b24f27cf0592547adcecd222c849327b34896bea667ecd803b906cbbca5fc8baa294f29,0x8387aee89fc4c794fbc7bbf296cf5295093b2e0e1ebba27ed96cf529894bb2e0e1ebbee1ed96cf5298cbbb2e0e1ebbf18ed9,0x0,0x1f5378246fca48657a3567f1437af791c57b2872915225eed57c18af5c6fca20e1ebbcbbed837af792f3fb287291532e9ed57c18af9e9bca20e1ebbf18ed837af7926a7b287291536feed57c18afaeefca20e1ebba27ed8,0x7372ba00cf2d78758f71cbcbe0e1ebbf18f2f78758f6857cbe0e1ebbcbbf2f,0x20e1ebbf18ee58387ae04e3b957dea8dff1f32,0x4dd338ea3f1740a3166173f354dd39b36771740a32ef481f354dd339ba371740a3169571f354dd39c066f1740a32f287ff35,0x1d3e03282bf3874fc45e717ce0d9e4f4300f2f377b140247ce0d9fe4bd67f2f377f4d48afce1e23329ae4c4e0293a91edfcdde22ab7217c4e0297e26547cdc0a2fb75e8c4b36ab8a0cab138daa5b5a5dc4e,0x8387aefc63ce5ae4b4e9a0f396b92a276df17e0e1df732fc5f3bf851008fce14fb4b159bf386b92a2805317e0e1df758cc5f3bf8511cebce14fb4b1cb2f38,0x25c1149647cb5e1d63dc72f3a5e532bce4bce5a5952d638f394c4cc7a41f1620e1ebbcbbc5178758f6857145e1d63da15f388387aef2efce20e1ebbf18f354c4cc79aab1620e1ebbf18c5178758f71cb145e1d63dc72f388387aefc63ce20e1ebbcbbf35,0x54df2f6d7bce95f772b60df3a570cb7bb1bce9537cc0f5cf3a57ddcba82fce95c32e22c4f3a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end427 : Prefix d6q1 d7q1 ar3 427 :=
  pushBatch wseg7q1end427 seg7q1end409 (by decide +kernel)
def wseg7q1end452 : List ℕ := [0x8286092c27cecda0ac51c4c633c2451067bce59ea9ee6a0f393682b1508718cf09144658f3967aa7bad6bce4da0ac4f30c633c2451256bce59ea9eee5cf39,0x0,0x54ca07ac5bb9d53281f566ee7,0x0,0x83877dd6332160a1fd2ca7c85,0x0,0x523f65856b225d8baba18ec89,0x0,0x0,0x0,0xf7712a497f4145d188d3bfd011771b3a15f4021a6f0593fcfe0e021c4b1f3d4a7dfc513bd0d1b00c5520f4c7dbda470bfcf97f03c4735cbb834d7565d723537709f33ecc05fc5c24d8f2ee0d5c5f1c7c8d4def0153bf30129f7f201ff4346c0315df7d31f6f692346f3e5fc0f1264b2ee0d35d5e2fc8d4ddc27f2cb3017f17095c0cbb835717da0723537bc05e63cc05d91163067c211b125d553f26532593823baa1764e665f8f0846c03160c7c994c5c7fc1dea8,0x137b83a41ef4253ef7eac5bd0944640d730f425324c17723d09965018b24cc26699e539c3309a09bb45a1cc26b27a5247730969c7eab9dcce658c3cd47bbd5923b415abef5,0x19b6f0eb50f4568e781c7a3d1544640d730f445324c17723d1157dcd90d4f4d57fa81d0e3d350faffd67acc446f74697df3120a04099c1ccf55f736563bd355fea078f2f4d43ebff76473111bdd1ad0ecc48281025d9333df61f58bf5f287c8630690fca14c964e08eef6,0x10dcc1c60ff44668abc7ea7d1a0e1ebbf18f447f279772afc4a0e1ebbee1f423b450d659f289667ee3349f494373071763d096adce2739ca28387aefc63d08ed1435a0cca2599fb8ce03d250dcc1c60ff425ab7389f7b289667ee338ff12,0x38acb8e22bd38e2b2e3ae7f4e,0x1b247d79f3f44471ce7e38bd1e0e1ebbf18f45708cda5957b2c2e0a5fa33f2840795303c3329029f24289c9367331a05bf25d1203e007ef4d40795303d7329029f24298c9367331a05fb25d1203e0083f4d,0x6b32aa68c3341d8b63bc07cd0,0x6c4a8f1d2f31da120b3428cc76b4d229bf331da51665409cc76b4132715b31da4ffc69ebcc7,0x1124b33467f4b5e072059b3d39781c813d8f4e,0x0,0x20e1ebbf18f4e593f5f865e6260542112f0ccb,0x11042dbbc2cd1,0x5de495ef43d41779257bd5f50,0x6b90b6ef8b335ae42dbe76ccd,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end452 : Prefix d6q1 d7q1 ar3 452 :=
  pushBatch wseg7q1end452 seg7q1end427 (by decide +kernel)
def wseg7q1end466 : List ℕ := [0x2054210e6df4b8387aefc632b60e1ebb9f0cad,0x0,0x1284619f6a996,0x0,0x66dbb645c7d45a39dd1809f517dd7d2ac4fd21ff6c78e77f48816826140fd220c7513f89f3d836b71a19fd21f897b4d77f3d7139266133361c59ecafb3cd87dd7d29967d21ff6c789bdf488168260127d220c75146a0f3d836b718eb7d21f897b548ef3d71392657bf361c59ecad56cd87dd7d2988bd21ff6c78986f48816826004bd220c751470ef3d836b718ddbd21f897b54fcf3d7139265977361c59ecadc4cd864564ae9b7c35954edda85f0d62f37fcf97c3587d84d3cdf0d,0x1b247d8141f52484120cf9bd2935ba3d227f448387aefb87d11210483afdf4a4d6e8f35b7d120e1ebba27f44484120ecd3d2935ba3cd36f448387aee7c3d11190828959f13,0x13bd0c2631f53471ce7e38bd495195922d5f4571c9f37b1f3560ce3df4e5f4f471ce7e38bd14fc2a1b565f295465648107d15c727ce15bcd58338f7f287d3d1c739f3baf4554656480dfd15c727ce165cd58338f7f2afd3d1c739f3abf45,0x0,0x0,0x1b247d7f25f4b6c91f5f247d2db247d7c87f4b,0xa7c35b301cdb29f0d6cdbf36ca7c35b2c5cdb,0x0,0x78554e6f6bd520ce3dfce2f545e532bce4bd4da5952d638f5378758f71cbd4e0e1ebbf18f535e532bc4d7d4da5952d3dbf5378758f6857d4e0e1ebbcbbf535e532bc31fd4da5952d36df5378758f669fd4e0e1ebbc4df535e532baf1fd4da5952ce6df5378758f529fd4e0e1ebb74df53,0x0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end466 : Prefix d6q1 d7q1 ar3 466 :=
  pushBatch wseg7q1end466 seg7q1end452 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv7q1 : Expands d6q1 d7q1 ar3 := seg7q1end466
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert7q1 : Cert 7 1 d7q1 :=
  advance (by decide) (by decide) cert6q1 complete3 mv7q1
def palettes : List Palette := [
  ⟨[[7,40,4112,320,640,3072],[25,1604,130,1028,2080,576,4352],[98,1172,257,20,4104,1152,2560],[392,1569,513,4098,68,2064,1056],[1537,1546,308,1796,1584,10,260,48,4160,2176,1536],[770,801,848,33,2052,1032,80,4224,768],[530,1345,1794,65,514,132,2056,4128,1280],[1034,1154,289,1554,816,1026,4100,528,288,2112],[1057,1217,1025,18,12,192,2304,4608],[1044,1104,673,1298,129,258,1040,544,6144],[556,1344,180,1608,1232,4097,2050,36,520,144,1088],[676,588,274,788,2049,516,72,272,160,5120]],[3,5,6,9,17,24,34,66,96,136,264,384]⟩,
  ⟨[[15,1344,144,2080,1088,4608],[49,514,2052,136,320,5120],[82,1153,548,264,544,1152,6144],[416,1025,4098,20,520,2112],[1568,1538,1665,1560,129,24,4160,2304,1536],[577,584,1058,836,1026,260,2064,576,4224],[642,712,1680,2049,36,72,1040,640,4352],[784,1092,769,1796,34,1028,4104,2176,768],[1048,1224,257,2050,516,1032,4128,192],[656,1124,4097,258,68,2056,528,1056],[1282,1345,65,132,40,4112,1280,2560],[104,513,130,4100,272,96,3072]],[3,5,6,9,10,12,17,18,33,48,66,80,160,288,384]⟩,
  ⟨[[15,224,528,2304,5120],[49,772,832,1800,2050,1032,4224,768],[82,1025,4100,264,544,2176],[1544,1568,1552,1794,1668,2049,258,132,4160,1536],[1281,1282,1344,1300,1416,20,136,2080,1280,4608],[642,641,656,36,4104,320,640,3072],[1156,1409,1666,257,514,40,4112,2112,1152],[292,1348,4097,130,260,24,1088,2560],[577,1172,1604,34,1028,2056,144,576,4352],[392,513,4098,68,2064,1056,384],[400,65,1026,2052,520,272,4128],[290,1556,804,129,516,72,1040,288,6144]],[3,5,6,9,10,12,17,18,33,48,66,80,96,160,192]⟩,
  ⟨[[15,208,1312,1568,1056,6144],[49,514,132,4104,2112,1280],[832,129,34,2052,24,5120],[1664,1576,65,2050,4100,40,272,1536],[1042,1666,1026,260,2080,4160,640],[386,388,1096,2049,1032,4112,544,384],[1089,18,516,2056,288,1088,4224],[1044,513,130,1028,72,4128,2304],[290,4097,258,68,136,528,3072],[100,1409,1188,1672,257,4098,36,520,2064,1152],[168,164,66,1040,160,4352,2560],[98,1025,20,264,96,2176,4608]],[3,5,6,9,10,12,17,33,48,80,144,192,320,576,768]⟩,
  ⟨[[15,1376,288,1088,2176,4608],[49,1026,4100,72,384,2560],[193,34,516,264,2064,5120],[274,1124,1192,513,68,136,1056,6144],[1537,1556,1696,1856,2050,20,4104,160,320,1536],[1154,776,1156,1920,2049,80,4128,1152,768],[648,1680,257,4098,2052,1040,96,640],[656,1025,66,36,2056,528,4352],[578,836,616,4097,260,40,144,576,3072],[548,546,1824,24,544,2112,4224,1280],[1284,1092,130,1028,520,4112,2080],[1064,1048,514,132,1032,4160,2304]],[3,5,6,9,10,12,17,18,33,48,65,129,192,258,272]⟩,
  ⟨[[15,1568,1808,272,2112,4224,1536],[49,1346,836,1026,516,4104,320,2176],[208,1025,4098,36,520,2304],[1154,832,769,788,1920,20,2056,4128,1152,768],[1288,1793,1298,1440,513,18,2052,160,4160,1280],[1092,1089,672,1632,2050,24,544,1088,4352],[274,129,258,68,40,4608,3072],[276,1316,4097,66,260,136,1056,2560],[385,898,1412,514,1028,72,4112,2080,384],[642,1304,360,2049,4100,264,1040,96,640],[292,418,1320,65,130,1032,528,288,6144],[584,833,257,34,132,2064,576,5120]],[3,5,6,9,10,12,17,33,48,80,144,192]⟩,
  ⟨[[7,896,776,1808,1040,4128,2112,768],[25,66,36,384,2560,5120],[42,1601,1025,4100,144,576,2304],[196,1569,513,258,2056,4112,1056],[1344,1281,1300,1800,20,520,160,1280,6144],[1538,1665,1584,129,2052,264,48,4160,1536],[1036,338,658,4097,18,1028,2080,320,640],[1168,1185,33,2050,516,72,1152,4352],[532,353,1554,624,257,1026,4104,528,96,2176],[304,786,1602,1360,2049,514,12,272,1088,4224],[545,804,4098,260,136,80,544,3072],[292,65,130,1032,2064,288,4608]],[3,5,6,9,10,17,24,34,40,68,132,192]⟩,
  ⟨[[7,448,560,1032,528,6144],[25,66,132,288,2560,5120],[42,1793,513,68,2064,4224,1280],[1538,1665,1796,1616,129,260,2056,80,4128,1536],[641,1298,1026,4100,72,272,2080,640],[1057,580,1632,264,4112,1056,576,2176],[1284,1548,1172,1124,2049,4098,1028,520,144,96],[524,564,1025,130,516,48,2112,4352],[1168,801,780,1808,33,2050,12,1040,4160,768],[1096,1106,257,18,2052,160,1088,4608],[608,4097,258,20,136,544,3072],[52,1188,65,514,36,4104,1152,2304]],[3,5,6,9,10,17,24,34,40,192,320,384]⟩,
  ⟨[[15,416,1040,576,6144],[49,1800,130,2052,520,4160,1280],[82,548,516,136,4352,3072],[1552,1537,1540,1794,258,2056,96,4224,1536],[1058,513,132,4104,2064,1056,320],[642,100,280,2049,36,264,640,5120],[1284,1220,4097,514,1028,24,2080,192],[1092,1217,1128,129,4098,40,272,1088,2560],[776,1025,34,4100,144,2112,768],[1160,1680,257,2050,68,528,4128,1152],[546,1576,65,260,1032,4112,544,2176],[148,104,1026,20,72,2304,4608]],[3,5,6,9,10,12,17,18,33,48,66,80,160,288,384]⟩,
  ⟨[[7,1192,1032,272,160,2112,4608],[25,1316,1856,2050,36,576,4224,1280],[97,1546,1026,2052,520,144,4352],[386,1025,12,528,2080,4160],[1538,1600,1568,1793,1668,257,132,2056,4112,1536],[641,1074,332,708,1320,1696,18,68,264,1056,640,6144],[1156,586,4097,514,72,2064,288,1152],[532,836,129,34,516,4104,320,3072],[769,1108,1796,848,10,1028,80,4128,2176,768],[1296,1106,680,1584,2049,66,4100,136,1040,544],[1096,176,308,4098,260,48,1088,2560],[42,212,513,20,40,192,2304,5120]],[3,5,6,9,17,24,33,65,96,130,258,384]⟩,
  ⟨[[15,1696,544,2112,1152,4352],[112,513,1026,132,4104,2304],[400,65,4098,516,1032,2080],[1792,1552,129,2052,72,4128,1536],[642,672,17,264,4160,640,3072],[832,1793,808,1025,2050,20,40,4224,768],[1057,1576,712,18,260,520,1056,192,6144],[1048,2049,130,36,1040,320,4608],[580,834,33,258,24,576,2176,5120],[1216,1345,257,34,4100,2056,528,1088],[168,674,1794,4097,514,68,2064,160,1280],[289,66,1028,136,4112,288,2560]],[3,5,6,9,10,12,48,80,96,144,272,384]⟩,
  ⟨[[7,1616,424,1328,136,1040,288,576,6144],[25,66,260,1056,2176,4608],[97,514,1028,4104,144,2304],[769,1068,1800,848,2050,36,1032,80,4224,768],[385,1066,1410,404,1026,20,40,4160,384,2560],[712,1284,210,1298,1472,2049,18,520,4128,192,1280],[1153,596,1680,10,68,528,2080,1152,4352],[1696,274,1608,432,1808,4097,2052,72,272,160,1536],[266,676,1025,258,132,4112,544,2112],[328,129,4098,516,264,48,3072],[50,1728,897,257,34,4100,2056,1088,640],[44,450,332,513,130,12,2064,320,5120]],[3,5,6,9,17,24,33,65,96]⟩,
  ⟨[[7,1824,72,2064,1056,4224,768],[25,804,130,516,288,2112,5120],[98,1540,1552,1665,129,2056,4352,1536],[392,1025,2050,68,48,4608],[642,705,65,2052,1032,272,4128,640],[584,1072,577,1298,1172,708,1616,258,132,1040,576,6144],[1216,257,4098,20,40,1152,2560],[1282,1793,513,12,4112,2080,192,1280],[552,1572,1348,4097,18,1028,544,320,2176],[1154,1546,33,1026,4100,520,80,2304],[161,788,688,10,260,528,160,4160,3072],[292,658,180,1232,2049,514,36,4104,144,1088]],[3,5,6,9,17,24,34,66,96,136,264,384]⟩,
  ⟨[[15,912,272,2080,640,5120],[49,258,68,1032,2176,4608],[194,1304,808,4097,2052,264,1040,544],[776,769,1188,1796,928,1028,2064,160,4160,768],[1540,1537,1538,360,1608,1824,72,144,288,1536,6144],[1282,1409,1316,1360,129,36,4104,80,1280,2560],[552,404,904,65,4098,20,520,384,3072],[1153,514,4100,24,96,1152,2304],[1060,513,18,136,1056,2112,4352],[532,1345,836,1025,34,516,2056,320,4224],[388,2049,1026,260,40,4112,576],[1096,1616,257,2050,132,528,4128,1088]],[3,5,6,9,10,12,17,33,48,66,130,192]⟩,
  ⟨[[7,1200,72,144,1056,4352,2560],[25,1538,1540,2080,320,4224,1536],[98,1025,4100,136,528,2304],[388,65,514,2056,48,5120],[641,801,513,4098,12,80,288,3072],[1153,800,1160,1696,2050,68,4112,544,1152],[580,1298,1616,2049,258,4104,1040,160,576],[1344,1290,129,10,36,2064,1280,4608],[1042,257,1026,516,40,4160,2176],[1060,650,4097,130,1028,520,272,2112],[769,786,1224,1800,18,2052,1032,4128,192,768],[266,673,1352,1728,33,20,264,1088,640,6144]],[3,5,6,9,17,24,34,66,96,132,260,384]⟩,
  ⟨[[7,40,4112,576,384,3072],[25,836,898,1824,130,68,1056,768,6144],[224,1546,1298,4097,1026,2052,520,272],[1537,1554,396,1668,1800,18,132,264,4128,2112,1536],[1408,1793,1290,1300,513,10,20,2080,4160,1280],[834,321,658,514,36,2056,144,320,5120],[1168,588,33,2050,516,72,1152,4352],[1096,1066,129,34,4100,1032,528,2304],[648,308,1348,2049,4098,260,48,1088,640],[802,84,338,1025,258,4104,80,544,2176],[44,1106,257,66,12,1040,4224,2560],[138,65,1028,136,2064,288,4608]],[3,5,6,9,17,24,96,160,192]⟩,
  ⟨[[7,712,520,1040,2080,192,4352],[25,676,66,132,544,2304,5120],[42,1728,833,257,4100,2064,576,1152],[84,33,514,264,4224,3072],[385,1548,1416,2050,516,1032,48,4160,384],[1312,1345,1292,1424,65,4098,12,144,1280,2560],[832,1796,129,18,1028,2056,4128,768],[322,328,480,2049,4112,160,320,1536],[1665,304,292,1025,72,288,640,6144],[274,1601,1346,513,258,36,4104,1088,2176],[268,658,1316,4097,130,260,528,1056,2112],[97,1298,1026,2052,136,272,96,4608]],[3,5,6,9,10,17,20,24,34,40,68,80]⟩,
  ⟨[[7,800,776,848,80,2176,768,5120],[25,834,514,36,320,4224,3072],[42,897,1680,257,2052,1040,4160,640],[196,1025,4098,264,48,2560],[1282,1284,1344,673,1409,1824,129,2056,4112,544,1280],[1552,1569,1666,33,130,12,2112,4352,1536],[656,594,1556,1316,816,2049,66,1028,4104,528,288],[1153,1410,258,4100,520,2064,96,1152],[1057,402,1572,1440,18,516,72,1056,384,6144],[276,432,65,2050,1032,272,160,4608],[584,1602,4097,1026,260,144,2080,576],[1090,513,20,136,4128,1088,2304]],[3,5,6,9,10,17,24,34,40,68,132,192]⟩,
  ⟨[[7,2056,272,1056,4160,640],[25,1220,258,1028,2080,192,4608],[98,1800,129,4100,520,2064,1280],[168,340,4097,514,20,320,3072],[266,1568,1537,212,1668,1616,132,264,80,1536,6144],[289,1345,257,130,12,4112,1088,2560],[400,960,1608,2049,4098,36,1032,576,384],[76,545,68,144,544,2304,5120],[1034,564,65,1026,516,48,2176,4352],[1156,801,1665,1170,513,18,4104,288,2112,1152],[1104,778,1808,33,10,2052,1040,4224,768],[656,788,1025,2050,260,72,528,4128]],[3,5,6,9,17,24,34,40,66,96,136,160]⟩,
  ⟨[[7,1672,520,272,4128,2112,1152],[25,1026,68,160,2304,4608],[42,1601,1025,260,144,576,6144],[448,513,2050,36,1032,4112],[1538,1664,1600,1800,1584,4097,2052,264,48,1536],[560,676,2049,258,132,4104,544,1088],[776,1057,770,1136,4100,80,1056,2176,768],[1036,1124,129,514,1028,2064,96,4352],[1296,65,4098,12,1040,2080,640],[1284,658,33,130,2056,528,4160,1280],[289,804,18,516,72,288,4224,3072],[52,257,66,20,136,2560,5120]],[3,5,6,9,10,17,24,34,40,192,320,384]⟩,
  ⟨[[7,688,264,528,160,2112,5120],[25,1728,2050,4100,288,576,1152],[98,897,1668,257,1028,4104,2064,640],[1288,1345,658,180,1316,65,514,36,144,1280,6144],[1552,1604,2049,130,68,40,4352,1536],[1034,1800,129,2052,1032,48,4160,768],[1060,4097,258,520,80,1056,2176],[1042,332,1300,33,260,72,1040,4224,2560],[336,404,1025,10,132,272,2080,4608],[1089,900,18,516,2056,4128,1088,384],[321,340,680,456,4098,20,136,544,320,3072],[44,705,204,513,1026,12,4112,192,2304]],[3,5,6,9,17,24,34,66,96]⟩,
  ⟨[[7,1200,2056,48,320,1152,4608],[25,2050,36,192,768,5120],[98,513,2052,1032,144,4352],[392,1025,514,68,4112,2080],[1538,1552,132,72,4128,2304,1536],[704,1666,4097,1026,12,2064,288,640],[672,552,258,4100,1040,544,2112],[530,129,260,40,528,4160,3072],[1312,1345,65,18,516,4104,2176,1280],[1344,33,130,20,520,1088,6144],[1036,257,4098,1028,80,160,2560],[276,848,2049,10,272,1056,576,4224]],[3,5,6,9,17,24,34,66,96,136,264,384]⟩,
  ⟨[[7,1320,264,144,1056,2112,4608],[25,1316,2050,1028,288,576,4224],[224,513,1026,12,272,6144],[1288,1360,2049,4098,36,80,640,1280],[784,1162,898,65,130,4100,1032,2080,768],[1568,1602,129,66,260,4104,2064,1536],[584,554,1025,34,20,520,2176,4352],[1168,1554,257,514,2052,72,1040,4128],[1089,10,132,4112,544,1088,2304],[322,836,1668,4097,516,2056,48,320,1152],[532,33,258,136,528,4160,3072],[385,18,68,40,384,2560,5120]],[3,5,6,9,17,24,96,160,192]⟩,
  ⟨[[7,264,1040,4128,2112,640],[25,1570,1026,260,544,192,6144],[97,4098,1028,2056,144,768],[386,1025,68,4104,528,2080],[1537,52,136,48,4160,2304,1536],[1160,1320,513,2050,4100,1032,80,288],[1312,586,2049,10,132,4112,1056,576],[1296,1281,66,2052,160,1280,4608],[1184,4097,514,12,2064,320,1152],[1108,42,129,20,40,1088,4352,2560],[588,34,516,72,272,4224,3072],[556,82,257,18,36,520,2176,5120]],[3,5,6,9,17,24,33,65,96,130,258,384]⟩,
  ⟨[[7,1032,80,160,4352,2560],[25,66,132,288,4608,3072],[97,776,20,1152,768,6144],[138,513,260,1040,4128,2112],[1408,1281,580,4098,2056,48,576,1280],[1537,34,12,144,4160,2304,1536],[322,1025,258,2052,40,528,4224],[1090,1360,2049,36,4104,272,1088,640],[385,588,18,516,72,2080,384,5120],[257,1026,68,520,4112,2176],[560,808,4097,2050,1028,264,544,192],[1064,129,514,4100,2064,1056,320]],[3,5,6,9,10,17,24,33,65,96,130,136]⟩,
  ⟨[[15,544,4160,384,3072],[49,66,1028,264,2176,4608],[193,1304,4098,516,1032,272,2080],[1537,1568,1600,1794,258,4100,136,2064,1536],[1281,1408,1856,2050,20,4128,576,1280],[769,848,1026,2052,40,80,4224,768],[1092,2049,514,24,160,1088,4352],[644,658,4097,18,72,1056,640,2304],[328,1025,34,132,528,320,6144],[98,356,513,260,2056,4112,96,1152],[146,257,36,520,144,2112,5120],[130,68,4104,1040,288,2560]],[3,5,6,9,10,12,17,33,48,65,129,192]⟩,
  ⟨[[7,1104,136,1040,2080,4608],[25,66,36,1152,4352,2560],[224,4097,258,2052,1032,528],[800,129,2050,12,80,5120],[260,2064,4128,1088,640],[1552,1546,33,10,4100,2112,384,1536],[1154,2049,1026,516,40,4112,320],[1284,513,130,2056,48,4160,1280],[1540,1300,65,34,1028,4104,272,2176],[1057,1025,4098,68,520,144,2304],[18,132,264,1056,576,6144],[52,257,514,20,72,4224,3072]],[3,5,6,9,17,24,96,160,192,288,544,768]⟩,
  ⟨[[15,160,4160,1280,2560],[49,258,516,72,2176,5120],[193,18,2052,1032,544,4352],[784,4097,130,1028,40,2112],[1168,1664,4098,36,2056,320,1152],[1568,2049,66,260,24,4224,1536],[1312,513,2050,4100,136,80,1056],[392,1025,514,68,264,2064,4128],[388,4104,1040,2080,576,384],[20,288,1088,640,6144],[104,1026,144,96,2304,4608],[257,34,132,520,4112,3072]],[3,5,6,9,10,12,17,33,48,65,129,192,272,528,768]⟩,
  ⟨[[15,1600,1696,272,160,1536,6144],[49,1160,2052,576,1152,4352],[82,4097,1028,136,544,2304],[769,1058,776,1824,20,1056,2112,4224,768],[416,1025,4098,68,2056,528,384],[1282,2049,516,40,144,4160,1280],[641,898,258,36,4104,2064,1088,640],[193,1026,260,520,4112,2080,192],[1048,257,514,4100,1032,96,2176],[324,513,130,24,4128,320,3072],[129,2050,72,1040,288,4608],[148,65,34,132,264,2560,5120]],[3,5,6,9,10,12,17,18,33,48,66,80]⟩,
  ⟨[[7,40,4112,320,1152,2560],[25,1156,1284,514,1028,4128,2112],[98,1025,516,2056,272,4224],[896,2052,72,48,5120],[1104,513,2050,12,160,1088,4352],[1072,1298,65,258,4100,520,1040,2176],[1096,1068,129,4098,36,1032,528,2304],[1064,2049,18,260,1056,192,4608],[1538,33,132,264,80,1536,6144],[548,257,10,144,544,4160,3072],[580,204,4097,1026,68,136,2064,288],[577,1300,130,20,4104,2080,576,1280]],[3,5,6,9,17,24,34,66,96,384,640,768]⟩,
  ⟨[[7,1544,1664,48,320,1536,6144],[25,258,516,4128,1088,2176],[42,65,1028,2064,640,4352],[196,1025,514,2056,4112,288],[1284,560,1288,2049,130,544,4160,1280],[772,33,18,1032,2112,4224,768],[904,4098,36,520,80,384,3072],[257,2052,72,528,160,5120],[328,129,1026,20,264,2080,4608],[1042,1136,513,4100,136,1040,96,2304],[1424,4097,66,12,272,1152,2560],[577,1316,2050,260,4104,144,1056,576]],[3,5,6,9,10,17,24,34,40,68,132,192]⟩,
  ⟨[[7,1328,2056,1040,288,192,4608],[25,1794,258,36,4160,2176,1536],[98,2049,516,136,272,5120],[642,900,712,4097,260,72,2064,1056,640],[385,402,1100,18,12,4128,1088,384,2560],[548,1424,1345,65,2050,4104,144,544,1280],[168,673,833,513,1026,20,160,320,6144],[592,33,10,132,528,4352,3072],[522,1409,1200,257,4100,520,48,2112,1152],[296,1025,514,2052,264,80,4224],[577,1068,130,1028,40,4112,576,2304],[84,129,4098,68,1032,2080,768]],[3,5,6,9,17,24,34,66,96]⟩,
  ⟨[[7,136,80,2080,4352,1536],[25,130,260,544,2112,5120],[98,4097,1028,264,528,2176],[642,65,4100,2056,1040,288,640],[1153,4098,516,72,48,1152,2304],[392,513,18,68,4128,384,3072],[832,801,1794,912,33,1026,2052,4104,144,768],[1296,2049,514,12,160,4160,1280],[1092,1217,129,258,40,4112,1088,2560],[164,848,1025,10,132,272,576,6144],[1034,257,36,1032,2064,192,4608],[1057,1076,2050,20,520,1056,320,4224]],[3,5,6,9,17,24,34,66,96]⟩,
  ⟨[[7,136,48,576,4352,3072],[25,928,1026,2052,544,4160,384],[42,257,4100,528,1088,2176],[84,1696,2049,4098,264,1056,640],[1153,1216,1160,2050,516,272,4128,1152],[1824,1538,353,65,132,2056,4112,288,1536],[864,772,129,18,1032,96,768,6144],[1793,1282,513,36,4104,2064,192,1280],[33,258,1028,72,4224,2560],[161,514,260,160,2112,5120],[1057,1025,66,12,144,2304,4608],[524,4097,130,520,1040,2080,320]],[3,5,6,9,10,17,20,24,34,40,68,80]⟩,
  ⟨[[15,544,2112,4224,1280],[49,258,516,136,1088,6144],[82,257,36,4104,1152,2560],[388,513,1026,24,2080,4160],[1552,1792,1664,4098,2056,96,1536],[800,65,130,4100,1032,2064,768],[1128,4097,2050,72,272,1056,640],[168,68,1040,160,2304,4608],[129,20,264,4128,576,3072],[808,1025,2052,520,4112,288,192],[321,34,528,320,2176,5120],[104,2049,514,1028,40,144,4352]],[3,5,6,9,10,12,17,18,33,48,66,80,132,260,384]⟩,
  ⟨[[7,4104,2064,160,1088,768],[25,1026,260,544,192,6144],[97,2050,4100,264,1040,640],[386,2049,1028,40,80,4608],[1538,1540,1664,4097,2056,48,320,1536],[10,68,528,4128,1152,2304],[1576,66,2052,520,272,1056,4224],[44,180,1025,514,36,144,2112,4352],[74,513,132,72,4112,2080,1280],[50,257,34,516,136,4160,3072],[52,1608,4098,20,1032,576,2176],[76,129,18,12,288,2560,5120]],[3,5,6,9,17,24,33,65,96,130,258,384]⟩,
  ⟨[[15,608,272,544,1152,6144],[49,514,260,136,2112,5120],[82,513,2052,1032,160,4352],[776,2049,130,68,4112,1056,768],[388,912,1025,34,2056,528,4160,384],[1120,20,264,1088,2176,4608],[1044,2050,1040,288,576,4224],[129,4098,516,40,320,3072],[536,257,1026,4100,520,2080,192],[1172,258,1028,72,144,4128,2560],[1920,65,36,4104,2064,640,1280],[1632,4097,132,24,96,2304,1536]],[3,5,6,9,10,12,17,18,33,48,66,80]⟩,
  ⟨[[7,40,272,192,4608,3072],[25,34,132,1088,4352,2560],[97,2050,260,520,1040,4224],[896,2049,4098,20,72,1056],[1540,4097,258,136,48,2112,1536],[1060,130,1028,4104,2064,576],[1096,514,36,1032,4112,2304],[1042,513,1026,12,4128,320,2176],[1288,129,66,4100,528,2080,1280],[146,257,68,2056,144,544,5120],[1025,18,2052,264,160,4160],[10,516,80,288,1152,6144]],[3,5,6,9,17,24,33,65,96,384,640,768]⟩,
  ⟨[[15,544,1088,4224,2304],[112,132,264,4608,3072],[400,33,66,1028,4104,2560],[1552,1601,65,258,4100,40,2176,1536],[577,513,4098,2052,24,288,1152],[164,584,257,2064,160,576,5120],[642,2049,514,260,72,4112,1056],[1281,18,516,136,4128,2112,1280],[1064,17,2050,68,1032,640,4352],[1282,129,1026,36,2056,528,4160],[324,1560,4097,130,520,1040,2080,320],[1025,34,20,192,768,6144]],[3,5,6,9,10,12,48,80,96,144,272,384]⟩,
  ⟨[[15,1040,4128,640,2304],[49,1026,132,72,4352,2560],[194,513,20,4104,288,3072],[896,776,65,34,2064,768,5120],[1160,1696,4097,272,544,2112,1152],[336,129,2050,4100,40,320,1536],[608,1025,4098,2052,24,576,384],[258,36,2056,528,1088,4224],[1298,18,516,136,2080,4160,1280],[2049,260,1032,80,160,4608],[257,1028,520,144,96,6144],[514,68,264,4112,1056,2176]],[3,5,6,9,10,12,17,33,48,66,130,192]⟩,
  ⟨[[7,1032,4112,288,576,2176],[25,66,132,544,4352,3072],[42,129,68,272,2560,5120],[448,513,1026,20,4104,2080],[1548,1664,2049,4098,12,48,1536],[769,4100,2064,96,1152,768],[1282,65,36,2056,144,1280,4608],[18,1028,264,4128,2112,640],[594,257,514,136,80,1056,6144],[33,2050,260,520,1088,4224],[4097,130,516,72,1040,2304],[1025,258,2052,528,160,4160]],[3,5,6,9,10,17,24,34,40,192,320,384]⟩,
  ⟨[[15,544,2112,1152,4352],[49,514,132,72,2304,5120],[208,2049,258,516,1032,4128],[352,4097,18,1028,520,2176],[1600,129,2050,4100,40,272,1536],[769,577,513,4098,20,136,3072],[257,2052,4104,1040,160,576],[1096,130,1088,768,6144],[1026,260,24,2080,4160,640],[34,68,2056,528,4224,1280],[1153,1025,66,36,264,4112,2560],[392,65,2064,1056,384,4608]],[3,5,6,9,10,12,17,33,48,80,96,144,192,288,320]⟩,
  ⟨[[15,2176,768,5120],[112,132,520,4352,3072],[400,65,1026,4128,2560],[672,1025,4098,20,72,2304],[34,2052,24,576,4224,1280],[4097,18,516,264,1056,2112],[257,66,2064,1152,4608],[513,258,4100,136,2080,1088],[2049,1028,4104,528,288,192],[832,129,2050,36,1032,4112,320],[17,130,68,40,1536,6144],[1554,33,514,260,2056,1040,4160]],[3,5,6,9,10,12,48,80,96,144,160,272,384,544,640]⟩,
  ⟨[[7,264,528,160,4160,3072],[25,130,68,1056,2304,4608],[97,10,20,4224,1280,2560],[4098,36,520,1040,2112,384],[1153,2050,516,72,272,4128,1152],[769,34,4100,136,2064,1088,768],[4097,66,2052,144,288,1536],[1064,513,258,132,1032,80,6144],[208,2049,1026,260,4104,544,192],[1025,514,40,4112,320,2176],[129,1028,2056,48,576,4352],[257,18,12,2080,640,5120]],[3,5,6,9,17,24,33,65,96]⟩,
  ⟨[[15,272,544,2176,5120],[49,130,2052,4104,576,1280],[82,257,132,520,1056,6144],[896,4098,68,3072],[1044,2049,34,1028,72,4224],[513,1040,160,2112,4352],[4097,36,264,144,1088,2560],[1128,129,514,1032,4112,96,2304],[1026,260,40,2064,192,4608],[65,258,20,2056,4128,1536],[2050,516,24,288,4160,1152],[1025,4100,136,528,2080,320]],[3,5,6,9,10,12,17,18,33,48,66,80,384,640,768]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem paletteOK : correct palettes = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered7q0 : Colored d7q0 :=
  checkLevel_ok palettes _ 0x54c3114492402402600123092492405466093c794c78730c45638e18c1863092461962472513111d138930648018644730725244c85145a58918055e4551cf25e3071861871ce1ce1803091e59475871c775a1cc44924c30c44079138924c19801800948900c18e00658638e18701330744c39338b44c1961c639118e2464c68168c6ae000e5cb31a24e24e18e69800601830c30724e44000e00630919d18924724c30744024918624900924924918c18030c3063071c930000900024900c24649124624e18c1861d83871d224930e1c74cf3d11c91c02473061871c718e4474863ce4465518061871873961861c63c61861861931861c61871c71c71c71c91d12491c71c71c71861c74de3951de1861864d31868d34d3 paletteOK (by decide +kernel)
theorem done7q0 : Finished 7 0 := finishLevel cert7q0 covered7q0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered7q1 : Colored d7q1 :=
  checkLevel_ok palettes _ 0xa28a2a62832432830ca29028a38a40a48000fa4108130f0440908070448410817cf1430822033ca1531455050420840500c32144102cb2d040049340b2cb04a28b00045f28004125109100f0463c60864e31811c125e70c3c119f0050c51513c24610408410407c201124500018124515b1450d10455052c51692ca0c030128138108328f38208208200214000010608104014144204098c14608558500e0113cf3c608254f18f0000021000020020820080820091d11c63020070800001421c008000049450104150141404031c30830440408c01100420410105438100115005448401610430130600544014e04500124530530874414c48c00548c00104208000504e1c20811400000480410441041003000001c90180090013c220208e3041d41470522016112005c01971ce20c2011070820c20020820000825020820800015010541000000002000030941c21400002002432420c34c208008b0910820820000001401040023801800d118004b2043c00000082081022042440000000003080400004400000000002410490800000472010450406031450820450000010dd0052400001832070000041c118020100024120100000120118130014100104000054220d2082080001c80481040441000000000011c12000007ca04b28a0434913099c70cf2803c51493830051400c000300238e54918208208209314208a0820820c238208208500a2820820c208500908e0820000d41c90060820021c251405008234554204208000034034c200107111344481052082a010440497c204204204908411930164230210404000c1001001093402052054410820811040416c11855420415c214004511c0847010c50830430430850801420820c21421410820801030850850421020010400c20820400000030834800003471040041002232c200000000c25b0411463832451c10010890800002070131861892060860011d110d0453c43011000806412050040890010451460450000000423c00810020800000001d10070800000000414951040040000010051421420800000004c03c82412400000030c24c24c200000000000002226234000001b0560412120411041064014000450010810030820400001861481c90013461465420000000011421420000001c030834018818618258018d10900000000000120c04505510518c3800000000034021c000000000000120834700000000000c48139c3c10400013cc3081800060062070481c61c604000134048834120710624c00004520004100811934018505c00c48c00000004004e1012080400000000001c63114401d13c00000000010002440482040441010090000000411401450c304000000000030920045118000000049804801200e0400040063860461000000000002490000092c90000000010450401c00000000000000000010517411040000000000000c50c3007780000000000000000a000400000000000011c724034d0000000000000003440070400493400000000000000032872470001c208300100a1c00830430010810832080030060030820400030c348084608000f0073c000c0063c700c24f2000c02000000c208000131d48300000104c1c704111c1c40441060112030000000000010410461c00000000000000000000000006521d31d21c45c08e00c000000004f0191c70000000000000000000005cb04f2533800cb0410c01c30000c14800002553090402001811cc0010cf0123c000004024000030b7120030c64d300300001318800c3013081861c700118134d1c020d00e0540441060040000001850460000000000400400040000000000000402461c00000000010417c834000000000000000000000000000700604d0000000000000001c000000000000000704104818114000000700000000002104104088e2094800060411cd000000000000000 paletteOK (by decide +kernel)
theorem done7q1 : Finished 7 1 := finishLevel cert7q1 covered7q1
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sizeOK : checkSeven d7q0 = true := by decide +kernel
def g1 : List Guide := [⟨0x7ffffff,0x0,[0x1282403ad23048b54a580b259c5994c3d3cdab1d242d31cdb9dbd48ac5ab382a3024bd30ba4298910815cc6dff,0x13083c228d4dac9dad03d45b9b22954b9d84b0a2c4b01dc5239d0b25c4cbdb33a8d32c438cac21910816ffba69,0x3100a84b2dd4dbc55b81d1c20b493dc1ab88242dd2449db829a2c530c8b4a352553cabb345bb2191081333dfbe,0x1589c44805308bbacd1835b8a4d192a4dcb5c2a53a0535ac1aa44bd9b3ab0c045432bacb8d5b21910813beb5d7,0x5138c40385b53cc982bc1b2a0da159cc2a8ca05bb5ac031d4b24d8a9d33d523433c24d5ad53c2191081571e7df,0x3920c34b852b28c831dc1ad8cd2152dc4c5a0bd31db3d4182518cabda2cdc33cb2bd2bc4a322418110817cf7797,0x558941cb89183802bdd12590b533cd12441ac8b3daa55b3cc4b28a59c351ccb4d2a5b18443c25201a8813bffb4e]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through1 : GuidesThrough true d7q0 ar3 1 :=
  nextGuides g1 (emptyGuides _ _ _) (by decide +kernel)
def g3 : List Guide := [⟨0x16ffbfbf,0x3032fd400605682000c0cc0d001815a3800,[0x3c2180c821c8d5833a514b0dc2392d1c212b5458bdc14a81d490b1ac5bdbc84d35bd4abdd2c293188217fce1f,0x4c5183a280bc8952db420130bcada5cd45c00d12b339d844d29b50db95cabbcb32c4534943a1198821b6f1f5,0x4831a23cd1dcb55c1382a09435a4c2a35a8bc30151055ac1bbd8d19434c4d83d4d32bb9cd2a9098820cf3fea,0x2854b89b415b34d5c049a1b25a8bba2d45c0a3cd3201452dc90cd5a2bc320dbacb2c53b43a99010819f9b6d3,0x38a00a459b04155294ba05caa310c5bca494580b2b0529dcba9cb0d5c5b43bb545393cd133c19298821717dfd,0x3a9500b5188412b25c9d049a5ab8c5cad0430cdba5d42014b248abb5c5cd3d32bc42bb3b2bd419210819e9ebef,0x49b8858b0155c1ad831bd2359d0cb449dd28cc203922d4c33bd12a48c03535a3c5bbc5c324a12908199adf3e]⟩,⟨0xf87c,0x3f7385803172c4b005174dd300c8fb0a6013f7b3cc03173bb980517515900c8fb7b2013f7c1e403173d7c805174d5a00c8fafb4013f7b1e803173b7d0051750e000c8fb6c0013f7c00003173d40004fde88f00c5ce61e01,[0xd3cd920c2133449dd39132a44dabc9350a2c5d1b818b43dd055ba8cc5b00003cd1a80a1900003ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through3 : GuidesThrough true d7q0 ar3 3 :=
  nextGuides g3 through1 (by decide +kernel)
def g5 : List Guide := [⟨0x30,0x4c2d518020015630054a162600833174c014c6942802008d450054b05ea00834f6d4014c608f002007bde0054ae31c00834b1380145cbc000523dcc000800056001032cc80024c249e0020003fc00549f35800832d1b00145dd2700523ff8e008004afc0103357b8024c6a70402008fa08054b0aa1008350042014c24d480200046900549f43200832d36401,[0x11bb5240b80d5d5824bab14048849dab5a4029d42b4994990c3bcd8d243ab18a100000003]⟩,⟨0x3d77fff,0x9700658009fe159000fd0eda014712f30003ce38880521f2f1002d107a601,[0xac02a25cd5a314d0c28533a9db989542b39dca10415c8250984d3143c1d44dccb89c38bbb9018b22866b7bf,0x4d2da40c3523b28193a410ab1d815cabd45b02539b9a5015c9b38d584dc44b3b4c3548c94c10188a287d6f5b,0x12c45bd2ca23cb9a2dd30b13ac80dd4a9dcd2401b3018a5c51d48095c5bd013b340cbc380c3101892285bfde7,0x15aac4d34225b81bd8d2b8b2c4cd1882b34d05a1408423d9d1b8d41034cbba159da31cd35c101892286fdafc,0x35424aa8c2ba35d3044a89534993cd831859c213d49a15b841858c953aadb23cc55340b3bc10188a283ef3fc]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through5 : GuidesThrough true d7q0 ar3 5 :=
  nextGuides g5 through3 (by decide +kernel)
def g8 : List Guide := [⟨0x1fee7e7,0x26ae93a0070f70bc085a15e7011359384003877aa4042d8e71c0823971880186f2d1000840176015a0ec0c080a1471811685a06020288fcc04,[0x40b39498949b5d51da1280210c53ca3adb14add3b2853241ddd244b8b42cd38c4c1dbbc328280209900f7edf,0xd3183dd4da91b41259d3ba10ab482ba4c5b2d3cc049c23d5a45c80ab2803598c442b54ab53881209900ffbef,0x31409555818bcb22c99405824b10d2bc2594538da9a584bac48aa035bb5531cb53b43c535bc182a09900fbffe,0x58b90b041b5515a511d82a845210cca394332c8c3b9c855c344aa3083cccd9dd3dc25a55b3b982a09900ff7bf]⟩,⟨0x34ae5cf5,0x102ec440107232f9002b187a4015c818e80b02dc2001074b3440015044c0003f7288400b9035381647b42000aa79ef40474bddc80ac36a69015f0ea9a022a7a77004,[0xa9d3db4230a2b105c5495c2b19cc3d3d5b280a49044a515bc85295c39d3240c858c8b30bbb9081aa1803ffff]⟩,⟨0x2b6c50a1,0x40bb01e047c505f40102dc99011f160640014f1c58003f7230000ac8dc8805725cfb02ae4f7d40591ef3a002c37968814fdc9b2032a81140067c581280928e8b001953ed83021fbd11e0654fa6e40cf8a0ad81251b279032a8190c04,[0x305a9940ba3525c98a0418cbd2833d415a2c5cd13493a5d0c4055acb93334503dcb04b9081aa18001fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through8 : GuidesThrough true d7q0 ar3 8 :=
  nextGuides g8 through5 (by decide +kernel)
def g11 : List Guide := [⟨0x1e4c080,0x9fd7d002497500002db653c08e1dea9010470f400008e5c620761bcb440e9aba3d814001ef10288e20640661b53480cb41d8181135938403ad0ac400605110000c23978781986f3af0311947b6000511f98089aba4e81d683739030284a3206,[0x1448db2a3a8532a05c8b45d2b14b9b895d031a4d4041bd4d8c8d405b9b9435cbd1180aa100000ff]⟩,⟨0x1c00400,0xf7881135bcd1020000000044d677800914b6ce8011c6abd0008e1e800761b4f800e9ac9b50200a1c4a04013fab6054d5d1ec1004fead8200a1c4a02cb7bc260000000000a9acef001535938403ad0ac400605110000c23978781986f3af0326ae8f604027f56c089aba4e81d683739030284a3206,[0x549dc80bd89319a825d3a05d490c4132d05abc09934b23cc28c2392d34c3d12b2098000000f]⟩,⟨0x1004000,0x25c0196000007bc4089ade68811300e9e000000000044d677800823971881d86f2d103a60c278014d6f34410000f78821359de00400000000800000000a9acef0015359de00488e20640661b53480c9ac9b50100a1c4a022d0ac400605110000c9ade68824472f0f0330de75e064d5d1ec0804fead811683739030284a3206,[0x5131cc35a3cba2a9d5c05c230c811bc358a8123d4c0ad4d93c85a1940bc0811a2b0000003]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through11 : GuidesThrough true d7q0 ar3 11 :=
  nextGuides g11 through8 (by decide +kernel)
def g12 : List Guide := [⟨0xebf6badf,0x40b1db6042bb1ac0009cbc9381108376e02ba52756045b0edb00ce966f10108e40f902a3a865602,[0x5102cd8089c159a04351bcb91c2b5a5acd3a58b904b4c233850b3ad4939c52a5c540dd28c4b20a9018afeb57,0x45918551821bc38ca34ad00ac14b1bcda8c148b05a533828da52d214dc4113b99dbdcc5d4320a90187ed4ed,0x105d9d0c34a01bab1bcb55aa094b9c489c5232cd853d0343aa5c53a94a53b28142c2c0cda12089018d23ffa,0x5104a9bc0db1281b2359d3993d5c2cb4c1dc0ad9033aba034d0da54b953c4c4a854825c328a0a101875bcbb,0x1dcab9cd81258d0134539c932c548d8ac39a50c903b3883455a4212b3a1c429b85c052ca320a9018dd57ac,0x1d24d843d8431011b4a9d3ad1449da0a9bc10cd583b243a84d0bb5aa4c51325c24bb0888c1320a9018f09fbf,0x3a0c5049993d8903ad9d048a91ba43532cdda4103c8844adb0d34dac2559a3c54b353a53c320a9018597cbf,0x141bb508cdc122ccda03c353949dad9ad3394db50c43055a8a2a5433bc129a32c82d3a591a0810185b37eb]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through12 : GuidesThrough true d7q0 ar3 12 :=
  nextGuides g12 through11 (by decide +kernel)
def g14 : List Guide := [⟨0xffe9652c,0xa78dbe02944f4bc0569108900a96b48d811b37c4402a50ab76044b5a28816942aa102da4237902a5b0fb4046cd76640a943a3d0112d876b05a50e8160b,[0x3a4aa400dc0ba3104d89bcad55c1b3ca95200d5cb135c548a9d15b02c25320395bc1b04bb1a9180a006fdbf,0x3413a18cdd4844828d548a1b82b3a5a3dab0dc29c91d5ab44ac5d139b0c3a24452b0d3c85b181100a00fcffb,0x4508a83dd994d485a09a3ab52304c1ac923390455b5ad4093954bb045b38c59d44a2b3a4a9a1280980bbbdf,0x380d294a192400c3854230dcb5d1aa2344ac809c5ad1338dcd9c4b392ddbd5039d3c5c981a9300a00ff7e4]⟩,⟨0x2a4f2dae7,0x721401c0911d663811da51420236d934404119bf280a41ac250155716b2032671e2406233c79418214f4602c7f870c0591c10aa0c2a752b41643268682d2c30c202a11524405,[0x3d1dc8994330904a0adbd044c55892528bd8233d1cac582a13b2b14d23b444c34d9804d3dc219298080effed,0x405238b1c015d12b3812a4c18cd3d8b3dd4da9c82344a5d13832cb3dd0ac2c2c9b53dc29124219098080fffd7,0x390da0531aa149b8a85438d8cb5a1c5c8b5055a434b9ab4c5953424a93c31b9c843d41515a990200807e9ff,0x302cc0995813c5ba58152cb09dcd3d0ca32aa1bd84324d34012bd434a0d3b9c4d35bac112a19098080d5ffe]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through14 : GuidesThrough true d7q0 ar3 14 :=
  nextGuides g14 through12 (by decide +kernel)
def g18 : List Guide := [⟨0x41af942c5,0x1889488182c3d2904aad3b82060e628a418b50a5483062fdb9060bf36f20c93f94ac0a8cb75d8151cd0fb02aec1f440d11614881a116b090342eadf20688ac2c80d93f8f380a8cb6af01422b25406a399f3c05,[0x1dc3053592cb8d391a43cda5ad4488132c22c8c1db538cd35ca50c0329b953ac9ba1c03b5a108019000ffff]⟩,⟨0x28280445,0x80293a0606616760e2f4f8e41026360d838ff6e480614057ac0e2e632d81c1983ae838bd707f04098d07a0e3fd5c50185013fc038b988d80723d40c60d88a11780a5c7170836229b920297260720d45f7a341a3fcca683499aa6e0016442160d82134d40a4cd726000b26e6306c10c8d205,[0x55bc8a14b285b98d235cb82955b419902bd4c242d3d8a51c14b433ad88b04c5bd1810aa000000ff]⟩,⟨0xc0000,0x3855f80f5eb5a6c1aff672d835848a9c0783720220f5edc5081affb48103583efb10783bfce80e3e30ef814bbd3a1015865e14073f73e040553aad2818a7084d8301ddbfc07af8c96c0d80171d81ac31dce03c1dfe7f0745c92a2075e1ef240ac32f0f839fc7389028379bf20f5ef288c1affe0f1835842d990783954240e8b8a9800ebbf0a00158509b2073f7b20005,[0x3c935c2c9d3042924d0093081d13a590dbcda29c55309dc3ca9c0a05bc3a018ab10000003]⟩,⟨0x336f9f9,0x54ce62c0c9cec5581953d41e03274e67c06289b0000a448590015bd16dc06b7611da0d938ed50171a6d3a02e50494d05c6dd0da0b,[0x49052dd290c5b823940b2a3b015b5a42d2b424bdd18a5cd42c1d3384a138c84cca3b43b58528999809003ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through18 : GuidesThrough true d7q0 ar3 18 :=
  nextGuides g18 through14 (by decide +kernel)
def g21 : List Guide := [⟨0x24fdb935,0x53c1a2002a4f9940048a9d5d08bb4a2840422aab8818db64d1010283d2f030096b1e062ad97f01643ef2e02c89c5ac08bb96e6a04238215418dc97ca810f93a3d0110837120d,[0x2389ac05b14d25948d4db243b1dc22c20bd1353ac0813d5acc39d4b029334cc32bd2c8da80018992003ddff,0x39cad95058b29a0bc942a355da31c0b24c2c153c98543a8b4c98d4583a4dbdd15bb3ac2b00010992003ffd7,0x418b21584d4b0a14292a4c03d3da4bdb0a529d13d8d3c2d8304d9bd0b53cc4c14c04302dc32818992003ffef,0x45a14881c55021933b58293a231bdc8ba5d3d1d94ab944b050ad5b1c4aac3430cc45b3d42808992003febd]⟩,⟨0x926acf35,0x447598e0422713082244e923831b6c9a2020507c1a06012d9b40cab8b59019338f12030ff0e180b000000024d52e7082e05b9a1059417f601200000001a84549101489c5ac0090eb4160d,[0x4154a283589ba838a5b154c1bb2d8594c533cb52c30dc204d5281cda3d093adc43ac999b3c0a01189001ffff]⟩,⟨0x2065695b,0x4fead81181e04f09bcec79e1368fa960085b6dfc844e97d8800170f40a0c3a876b0162b3d9282cbdbf3d05978d89a13487bf3426c35580019d1beec0321eb822006071758245ea4aa0488e40f902978d89a0d,[0x1c235d08390a488522cc05dc93ad1b055c3b4933ca509cb95a42c559ba81c43c0d9ad0c9b128a00003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through21 : GuidesThrough true d7q0 ar3 21 :=
  nextGuides g21 through18 (by decide +kernel)
def g25 : List Guide := [⟨0x18304c20b,0x41fb2cc040511f9808c0f02784da3ea5802238bef2114f99b60088efec2832520ca505a46857a0b0000000165e362684cf4e2e509a43df9a1320fea000ce8df7601922ccd4090000000147ee46002879e23c8148e40f902bcec79e0d21268b0288e2017004ea1dac0a243df9a0d,[0x39b548dd1c923840a09dc3a03a8dcb32c5b8805d314aa0449b5144b55aac4a153da3102291880007ff]⟩,⟨0xa9020823,0x2ee8dec0877329d81135bdaf09a9e3d1e137381664225099f381087d3070249ad3d80b8d0243016dd1a8684dd395ed09aa7d280064ea21800c58d310054e467e00a844a01806023bcb00ca7820b04a4d69ec0ac681218153919f80292b885c814b1a6200a47b5fb2058d1b14c051a04860524d69ec0a3a72bda0d,[0x3da308212984bd8841cdd3d28bcc122d9521543985b4c3501599b40acc8a20d3c5992b08200001ff]⟩,⟨0x280010208,0x317b818089aded784dce05990894c43300473e8e941874d4108564d69ec05c6812180b6d50e702d1d6413854b1a62005b746a1a133919f801600000005953e9400327510c0062c698802a7233f005422500c03011de580653c105824ea397a04a4d69ec0ac681218153919f80292b885c814b1a6200a29e3d1e0d73ba70c031a04860524d69ec0a3a72bda0d,[0xa4103ad819953d1d4da040258cb92c2b4bd849940bb55b2d0ca433d4cd5bc0a2b118000001f]⟩,⟨0x29000800,0x7ed3b68091c1bad0108aaae2061153aea0023ec35400ab8b59019338f1203124b4b2172351be42e00000004c2387a0099f831520b24969642c7b82a482daa5ce10ac0b7342150008ee82443ad0584ca9d4ad05a756542162ab86ac2643268682c8a9de4089f83152153dc15242b02dcd085000000006b54b9c214,[0x2c8189148da18453c823450d33a158bb1dab45b9029bda5049c592d3a44bd29a3100800000f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through25 : GuidesThrough true d7q0 ar3 25 :=
  nextGuides g25 through21 (by decide +kernel)
def g29 : List Guide := [⟨0x2a3bad54,0x53c716000a299bd08920602a152df77c02651492c818b6e6610493cf9441311149d41c630c5781c9930cc0a08c25ce0f31853400ceeb292054750ec10a2f95e0813,[0x31c55b0985bc80b9aa0434c2db24d130dc83c151a955ab842392a49d5b93d1345b4c3b224210a980800ffff]⟩,⟨0x2202a3413,0x504abd84dc10e260cbac66b613284c08826e13131865727b950891a77c80027598881039edb38640a351e044bcdd720f6915f041ca0a5c685143597c0b91a77b21917da89028e67e770548d3bd90003cd4a2061cf6dc832aa041881dcd97cf0aaa7d28006,[0x20b94a55b3840312885b9531d00ac49adc050c95c23c51a94bddc34a9a54c5d24bbd289a31000007ff]⟩,⟨0x11058e0b05,0x3c96c00128255ec26e087130648b70460c942604413709898c3246624186572835c0494f5b160735568cc0e3cbdbc0386c1dd50b0dc57781610456b82aaa1888868001ef10d2a8106206079a9440c6b07e481c41b08f0aaa824401a000000034a9f4a00181e4b60031aaea8007,[0x3b42b5a2d00b95cd59c0230a2cdb13c923c41d8d31d00b4bc10538ac49c8153ddc15cb1081a9a0001fff]⟩,⟨0x480200e05,0x7c51eac2c3a5c86851f8e4bb0b0f8ac3a147ec55e42ce5597906d7e8ffa03bfaa3181a73854c836c0f91d01e00b3cc0d2922160111fb430c2ce5729c06c80f98003a92209a0043f1b4432e723bc06c845bc003a93d1ba004427d8432fe4516021fbb19c0442ba9d61a853f16c3487e39a065109fc40c880557a0f,[0x4a3d301b0ac490c0299adb903905d4a581a43d0b54dc145bd0b0a4dd12bc2ccd5909a32800000ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through29 : GuidesThrough true d7q0 ar3 29 :=
  nextGuides g29 through25 (by decide +kernel)
def g32 : List Guide := [⟨0x4900200008,0xaef89d84d11ce9b09bb513d61537304ac2aae80bb84d10ded709b9520481b2031ce80ebf47fd01cccc7640db9be4c81b8b9321c0cd7b413818d029a40dbc01ae21538912c42ae5729c06e2d32390335c9bb20633471e03664f2fc80507a6a80caa7929019854d97434cb28fe869109fc40cab984c8197f1cbe01517264381e15138f0d32c5e5e1a8b4c8e40f0a89c786c1982eb0832c5e5e1b,[0x105a042b4aa459a3139b5100cb9ad00d8c4bdd03cd8d421b54150b9a5ccd3c091aa30000001f]⟩,⟨0x408420,0xc8892a19572fa78268367f40656c339c0c88181a4012a3a9241d0f8deb06c8068ae07035cb380e7fd18d02721713f86c6e4ef80301196140612ae4f832189e3884c6e4ef8039d0619c196d21068347bad7504db4841a0d917eba6151cd113c0e3c1c5f81a42e27f0d2af5e08131cd113c0c76ab9b86552baeb0c8d044b81590b9970349ed81a8561f1be00d36908481a,[0x4a143b052909d5980cc3250c5b8d94dc389a29581ad52cdb0242b2493bbcc1aa3100800000f]⟩,⟨0x2000,0x28255ec26e087130648b70460cbac66b613284c08826e131318648cc4830cbad9c04137b21104105b73308225bb91e0ccb7723e004986cf832aa091006da4f298070f2f6f00e0000000360f25b00446e2bbc0b9a224fa1d15cada434aa041881de312a90d081b02a14550488034000000069ccbf550a2a7d280060792d800d2ddc8f8665bb91e0024c367e19,[0x1b382a04ad4390a4dab51842059cd0d14c583dc23930cadc33b1d10dc3909b2280000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through32 : GuidesThrough true d7q0 ar3 32 :=
  nextGuides g32 through29 (by decide +kernel)
def g36 : List Guide := [⟨0x1,0x3add3961635db5f438ed2605858d8460d0e3b5d5321636001c438d8977606c80c73a03aca5d84073331d9036da489606c84297a03ad1220407340a69036ed9bf8858d8044f0e362c2641b203e6000eb2b08401cccf9aa0db6986e41b2116f000eb461a401cd05bea0d92e41b4031c7a7703923fcde07072c26c0e491a4981c1c9f340392446580701a6510038331900071ca02b8392448470701a7c440383347680765bc22c36cb0bfd86d9707bf0db2c5e5e1b,[0xd19b943dacca4305258448bb5cd40a82c8b15bd921bd04401b153522bab021188000001]⟩,⟨0x50,0x7bc4320299288640000000c80a26c019180df2038e167608689010de0a3a411c21a27d2bf82849af60820b6e66104282972a1a5934cd4348508360650f23cc0c93cf94418428320c32878ff186571e1100e016135e140690f3c282362d303cf8b88504238804a087379af030b7817b070750ec10a1312cc214,[0x3c9928922014d0a035d4c2ad45895c3539c835d1bc8c21abb1c83d5c0bc0a9b0210000003]⟩,⟨0x781fc0ff,0xc5f45080a0acd010145ca942020289b00249d68c40482387a0092a864d012079d10024a78f840480a2b9b09275655a1208e31ec24aa09c68481e791b0929e005a12,[0x2a19c88d2c0253c05acb259d5b9522b30cbc2143b59bdc318c8515cb0c3a92cdad3b4502cc3a801091a007ffff]⟩,⟨0x71feabf,0x37ddbb2187613ae430e99dac8600a26c00c0470f4018079d10030df564e061d80d7c0c3a5f4381823930f43053d68e860a299bd0c36b4fcc22,[0x44ab8813450814d93c548b29dd03caa5cd30533c0da318a2dd423b5a8413bc2b224a2da2bcd4c191980900fffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through36 : GuidesThrough true d7q0 ar3 36 :=
  nextGuides g36 through32 (by decide +kernel)
def g38 : List Guide := [⟨0x772dcb7,0xa6c65d0b91acafa1753c7c202e9adf1405d4f00210ba6b3e821728d930c2e4501f185c89568711913e2bc2322697484651473d05c892d9a0b91233d823231b5ac465137c985c890eb30b80a26c023,[0x5b5429a993b94d90352382d80c4b3cb450cdb451a1c04da2d23a8d044b19a3ba4db2d5b42100899003dff9,0xc9aa33293990d94543dca2a050bb3d5b54a9c3b585c1a54adb3c54881a0c5b9ab448d22a1000990037aff,0x18135c8859bc1d2c8a53c31c0d4a01355cbc28d5b5232b845da8a34b829aa31ac3da53c4a101099002ff7e,0xa04c3ba0a849a359c1d0339ab4d0d31c594d3a2c2b9535c01540da84b2438b254dd8db3a9010a1801ffb7]⟩,⟨0x555ffaa7,0x55dd9c844925a590894328f21102929e82411d5ad0481e97fa0914f4c9a1123915b4224ebfc68440004db11109741c22,[0x380d290438a15cd20dc3a5314134a83b1d5caadca5324b3dd1b5c0a84b14d8c12c283c452818198a100ff9bf,0x1259c8812530a90b535a3cc42cbb58343d953dd42a1ba44d0c9d2bd814c10bc30b585328428198a101f8fef,0x4a53390bc0a4d382902c25b52900b3dc1dd13543258db04249d8ac843d945392bcabcaacb518198a10177ef7,0x3950c21cb825cc8b9d932528280943dc31ad135a0c2d481a31a8358d43c915cdbcc3c3dbcd428318a101bfff9]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through38 : GuidesThrough true d7q0 ar3 38 :=
  nextGuides g38 through36 (by decide +kernel)
def g39 : List Guide := [⟨0x2cbcb3967,0x154311100a75a0620101470a04a0515d3848238c870900a76322502929e82411d5ad0480513601281457361208e31ec24028c23888a293b20900a64a22502929b82411d5a704805183b11146151e12,[0x2d10da040aa1bcc81bb1d20598b45d3dc99455c8a124b3dc03381528c2cd2cbbad14945a8310a180fd8bb,0x83d1b200a9254195bada185431cbd8cc59adcc0a34a152b85d10cbc343ccc5145d282c828310a1805ffe6,0x90351c24ba1d1010cc25ab9db0a9839b94d2b8c23db252cc2cdc00d35ddc94d049403d28310a180e27df,0x5ca1d120c3b3d49022c1b48381d8ac35495ba8da4c13582d48b02d145b2388c53a53cc55a8190a180bfa7d,0x204b8b09bc195a945add184a481d2b8d35c32c20d5b94d2034509483b41c55a5c24a92dba8310a180bff39]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through39 : GuidesThrough true d7q0 ar3 39 :=
  nextGuides g39 through38 (by decide +kernel)
def g41 : List Guide := [⟨0x57fd740ff,0x9d68c404d54326809a75a21e13550c7bc26dd52788611d056605a07490c0b73a06bc2ca792bc895bb0d5b093a7719c23,[0x54ac351818c20bd95c3c1a8a04b3a355cc213b4a8558da8d23cb3add202a31dcb44aabd48210990118fed65f,0x5a449a80a0983db54230d433ca1492a35d11cd4385a8b3d42dab3dd403cad4bcb2c38cd8109901a0997beb,0x23ddad0c80853cd2b12d841a14b513a31c0ab05413c8d9cbac5c1cdb11b4b5440409dbb0109a02a067adb6,0x342bc811a1a4b58a25c55038b4494c528dbad0438b4d909dbd293d4843255b2183d91344b109a81a0a5ed7d,0x2bcc813820b1dc13253384251c8d9a28dd3d0db4102bcb5d44ad9c48522348d341dc13c18909a81207b7f94,0x2358c04c2b8ad12843a5d01a14bb5d24b98c9d00942db2b1c58993584c494bba2555b944d109b02a0df69e9,0x3adb2481aa2b054a1545c105bcb258cd23c01d4b43a890c59ad1b4155b83c9d3c358b1139b0109882a0be97fd,0x2dd424823994585cbcd20c0312a5a3b0acd50b81b144db1dd43935402a92b2c4b1bbb2953d909881a05ffaab]⟩,⟨0xa9c307fb,0x3986200600d88c00c979f6605115ddec0a13c3f8e0c2f0aa402a77762805554326813a75a310275282ea04e87b942094a6a7d90c25865042744b46884e9105e109c05136012b74afdc23,[0x3d995a0d01cc5020c293a083b42cd314dbacd02dc325318bdac33c858c29542bdc2cb4b534a2189019003ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through41 : GuidesThrough true d7q0 ar3 41 :=
  nextGuides g41 through39 (by decide +kernel)
def g45 : List Guide := [⟨0x145d39203,0x3deef90c08604b218110326830ca9c338a19025071425c2e4e1111034204e1f7cd409d9b40510632049322811030b04e21d7af8143e9d070987d37fe0510ec19c26b7ba3288c3d34c3128ca1df62717fee6c4e2124118a03d34c314145b68222,[0x20b1d150bda0c04c2343ab4d3184adcad13905c48bb594ba80d2c5b1022aa542c5bc34d181198a0003fff]⟩,⟨0xa48329010,0x1dd22ac273a5f7d84f1509a00a64d9ae0148bff670252b91ea42844a9820a0bd81c90a1087f48288e2ad8846516da0888650e98140bff670283ba41e84f2be02b0a4a8a078069087e6c2817feb2850c79e7a08cad301f0ab2a7194270af2554525e351f85590256a1387606ea29210fe904a51c68c08d95385c0bb2049f817,[0x231bcaa8db843104d585249c4c59d10a9b50b894303a5d5884233c2ca1d91d4cb43920a90180003ff]⟩,⟨0x10000038,0xf9070f05624cfde0aba72bda286e8d43450ec661709dbf6b4e13cae7d0a152efe704171eeed2854eebb81059084afa165b8960454d073a08a9b0216115373b4f2235464324529c17f48a5331c891480a26c0239714b304f2178f609db9993c11a4cd6ce282922408528685438a08b28221490c2984296e9e41c446195f78a8f5edaf1520a4f9e2a,[0x54390c8c82d851cac2d9b8812dc53b5421c5820bd31218b395cb25d484bc5192300a800000f]⟩,⟨0x40000000,0x15d0a3a0b2f6fcf4162ee719094a971c813a1eb8fe2b29179a04e85248f8ad2ea6c00a1235b842a3247c281694c9b0050a0e7e21518817540b429247c461f808e894c93dfb139885536278b8dad45528df2a8a8a45d8c0b152e1d82742922c4569619ae834a5f61a15188537e16324f47c4f2df1e58a8a8a078141471a30280f7a9644635bc748a466658914b1e79e82389e1428529619ae8a236bf2a14a4e3ffa28,[0x3592a05288245a3d48d5c4b810b844d9c1cd11cb39255cc2132ba89b439b128a00000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through45 : GuidesThrough true d7q0 ar3 45 :=
  nextGuides g45 through41 (by decide +kernel)
def g47 : List Guide := [⟨0x17dfb6db3,0x3e0cf00987df27418658b3c4180299288a59b15eb03087eae02611034204f11d1ae000425bd21387e031612,[0x290a44adbd0224490559bc331d3c3a1590b4c05d5cbab1d41b55bc8a81b49bcb03154590c89928820b5ef6e,0xac4d1358a4881822cd1843ddbb0c153382b23cd5bb4855c2125bc2d32422a0c15d2c38acab19910818ee9ef7,0x3a04b10a59cbc29ba555c82c455b12c2580b42b9d341d05cbd952cb09b8223acdb1504bb0b409910820df79bb,0x20d2880429bd5949c0d0324bd9babacb5b144bd8d45b94ab54b15a0d29a42c24c03335c53a19008183bf3cd,0x4538290a2bc88581a44b045ab5d0a14ad18b3cd2dad4359bc918dd34bc1a3043b1033dd4c2a191082073f75d,0x3a0b594d3504289d281a485b448d932cc02dd43b25c04bb2529438a4d42ad48d92a223b8bdb199108185d77fb]⟩,⟨0x6a83c1ff,0x5639a800ca9e9a0019d4d95a16bb3d9742d5630f480ca9d839019d8a94d142a863de28752da305aece4f60b5bbf4ea16cb84832056db86285b2b885c815d8adad0b2705ee02d4cc70405aa4f666849ce86f9092a8270216,[0x33980dc81a2b8d34dc1bb2d134d842cd583ac941da538a3d41895a35448031532408a434dbca0a9118003ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through47 : GuidesThrough true d7q0 ar3 47 :=
  nextGuides g47 through45 (by decide +kernel)
def g50 : List Guide := [⟨0x66fe5b96,0x1215060000003de20597609c45a228fb181a5f90741688a00e40666c67241616edd78b42dbcbe05bbd211a2866beb601616de5f0b42ddbaf05bc13cf828,[0x3b09a340aa4c8d4294da8b9ac051513cb5dbcd43252d8433c59d38235d142ac8c85b9cab0012198900df7df,0x453105b10b8c0a9d42548d904a415dba4ab29cdbb4dbaa3051a2b54b84491d40c388455c3b001aa18900ffdef,0x1588340cba9d3da9d4c3589201cbc523c5cc509bb33a2840d9acd58323155ca2504c3cb50012a18900e3fbf,0xc2d05d9b83a4a132b10ac59cd42815245ba348d5ac488353bdb1d4c008d132ac5ca3b1b22812198900ffefa]⟩,⟨0x103fb1b0e,0x8a5034808e1dea90125d827116beffde22d11cb8c4265658d884c7e876d0303207da061960e005e0000000bc14712e130e9bbd0278df01b05ee91e760bdc72c43148e97e022771cb10c5b1657e18b62b0065060d00c220c,[0x4bd10c501c19b8c9014d40daa5bc3243b5d0b1dacb5a00cad5ab24d03db49541bc203b1a43902a189001ffff]⟩,⟨0x49c9b29aa,0x1960e0008000000011df64a216c3890d02d06f08545a0e8d21848fc2c1a17c2fc5562d0759e6c5af07a61048658380183c1ed4c2d87405b85a464ffc8be2940d2180f16142271f6a6d44e48d9e901491b79e0992d96d005,[0x2392c212b54c82ba0558bc31d8d28b4dd2c31c4a058d04314c39d015c8b3b4bdbd23c31d8901909a2801ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through50 : GuidesThrough true d7q0 ar3 50 :=
  nextGuides g50 through47 (by decide +kernel)
def g54 : List Guide := [⟨0x2103f9b0e,0x57dffbc45a000f788c0472e31069596362137e833d05a32c1c00c0470f4009cbcadda0b6ea39602832d1388bc001ef117bf5b0fa2e1e7579c4c0eb9478c469371b1481e77022720b5d68620ea9ed0c5de99b40913091b827,[0x3a33089d84c183d1142db54cd013d8a2da40b52849c41235ada54812bc88d45b43bb543b3992a018800ffff]⟩,⟨0x1083f10e4,0x1960e000a0a23f3011f7fef1168cb44e2302b2c6c4272fc83a0b5fa0cf4168cb0700307e781ac1a56496004c937a320598bf4ea2f7eb61f45c3ceaf3898000000190cb07003203d69a04e3536b38c404e9e718bc14f22121a4dc6c5232d1388c80f3b811380a11fc31,[0x1cbd9308290c531c3c584ba3a12d98d2d09dc845134a4d3c05b32dd49008c3b4dd2c1c221a9008001fff]⟩,⟨0x421e41102,0x65a271028003de20597609c45afbff788b465a2711808e5c62134bb85e416fd067a0b465838018159258013880c2842a0000000bdf810e4170000000321960e006526c17109c82f60f1883ae51e3178211402432d1388cc69371b148003de23219689c464079dc089c6a8c731800a11fc31247d9940c0000000cc658380198fe527228,[0x54a0bc14084930d4999284dc385a528c35d0badbb59bd0314a29b5c03d5c49b331b829a21080003ff]⟩,⟨0x1300200086,0x2a632420c1f7624c2cd4ada109d9d836213b6c6b94294c54a844cd94f290c8b193ef16b711484326e22908667816c78b5b88a4d17c8037ee316ca79740adc545d04c83241718b657994136e2290868d94f290d1b29e5d191632a1a2d6e2293464dc45268ccf02ead16b7114842f900713c62d94f29015b8a8c50990648de316caf35426dc45268d1b29e5d1a3653cba30,[0x2481dd5cb33932a9dcd0430a1dbc1030a9bc5a154d0a02cbc15bd410a08bd4c590a182b000007f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through54 : GuidesThrough true d7q0 ar3 54 :=
  nextGuides g54 through50 (by decide +kernel)
def g58 : List Guide := [⟨0x40c0030000,0xa273380988e820a0b317e9d45e53c34c04c567b2505981ce2a2f18236d44edea1880c45b639619b705f6031181dbd8661ef70e898c0e7151a0b6c72c34317e9d468303b7b0d154379d1733e0f1235110601c1a303b7b0148b45c51684b478c2d16d8e580a4319328b42090661688459a82729f2f181a60738a8c8c5fa75193acf1e42988c7c346060738a8ce1e0bad1818bf4ea33,[0x4b22c0d145983948a83991cc5451325dbca512083dc85d1b2a3bb28dc5bcd41a2b081000001f]⟩,⟨0x8008080000,0x9d786f02bb3d9742d4eb462026e045ed0b484180818108301034275e3a0680cb0e909c84178f1914b36fa31275e1bc64db686a8d9da69a316a75a21e13704230c5a420bc78c084178f1a13af0de346d6d2fc2e4ebc740bc84180817bb1985c2e4d697004ce9c899048849ff614908301033275e3a0660e4ff00d41960e013908301032296a75c624ebc740c9b6dcb11b3a5f334122118d5452420bc78cc9d786f19839458235,[0xd91b1d10d09d94a4c3ac23c851ba2cdc04ac58120b533d0228dc32bbc3822b1098000007]⟩,⟨0x2ae5f9b3,0x172b3af17adb409e2f0007bc45a0299288b40000001680a26c02d0fb6ba45c30aba28c060bc641800a26c02968029680ccd7b7d0184320501408828fa25,[0x5402a20c9b3da89ac83ad8d23423854932584d359ac5bb4c19598543b0cdd3a8bd2c4d42cbc3119100a007ffff]⟩,⟨0x6a365665,0x23a08282c451b751c0acf64a0b1002054708683070cd07f2ae19add2ee0280fc04744a303be90c85b6472191dd21081111088f4710230328d40000001b04b4f5e38082513c70424d160a97289851a2daec4a34,[0x40d5ab2291300d81238acb3d25cd2c185b524b894c582cb845b51c3caba0c253c95342b589819892000ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through58 : GuidesThrough true d7q0 ar3 58 :=
  nextGuides g58 through54 (by decide +kernel)
def g61 : List Guide := [⟨0x13813813,0x1728b1e2c92cb24c4ac850998cdf4b551193d655c0397d2d35c225a8c7e8e0c0f4bb1c327d87e347c79e9072c850940cdf4b546193d657fc397d2d330225a8d0d8e0c0f5d91c327d868347c7a308731181628d58e734f1b3d6583639,[0x5285aa49b592c8c38c043d0293a4d312398d5cc11b4c55ba0858a3414b984d583433190821a80007ff]⟩,⟨0x4406080,0xe51b160e899abad1d392bb383a2634c7474e0ccd689cca88f815a2dd07e3391d8f146520cb8c045160faf19c8d166a32902fa20222604ce09506fde11caa641183843a6bc472ad5ece0e110cec21a21fec6434728d884744cd5d10e9c945f21aa2264443691b31b81a8892038e55c6e171c2f94de2258de6cd8721154708e23f38461c8548be238,[0x2a5481bb41201aa15d5ca8c3103d48a40da538cc1db3c0d5a985b44b84c53c918832a000001f]⟩,⟨0x19cc6ccc7,0x54fa6e40c53cf978c1da69a316baaab9438755e2601800007905dec9f440a3b4d3462900003c85d294cdb0bd53e940033b057d628755590c709d68c4099da692a14aa864d0289711b9c60ed34950b5becb0b1330de5a214,[0x1448b98192895d203dc249a45cd00b50328bc9a343d15cb55c1abb2cc588ba0144d2382a82311880339ff,0x45b3818248991538c8d9d2a90d5823b4d28c01b95cc3225cb529c5295a3ba43d404dcbc02823118801ffde,0x498bad4190dc813ca5409dda30812bb025d2893b024d45358241cac5d13bab9dd443cc2a823118802ef3f,0x40955998104c3d20a32d9c5abb4148c8d3a5a91cd03a332583a9d2bd13c88cc540585c4a823118803f6ed]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through61 : GuidesThrough true d7q0 ar3 61 :=
  nextGuides g61 through58 (by decide +kernel)
def g64 : List Guide := [⟨0x1448fc4805,0x21a9754332ba147416841c250ccbdbf3d058bb9b882831cd240646110980c8ca72b113a68c1d03a2b91ea428526c8b8f0bd81c90a153d8ee3c86c7504541ef70e89a5be3cb152ece7b43b2b4c07c2a522efd0f0bc6a3f0a952e2b43c21268b072421f9b098a3e8e21214840303c2a4cde078eb3c790a8c6b8211a183498234,[0x93cb039558218828d9b52dc49dc0a153a449524482c1cb82a32cdb54419513d8cbbd899aa30810003fff]⟩,⟨0x4a1288905,0x1f20e1e0a94f3e5e326db43546cdb686a8e40000f21e08e20641453c7c201a7af6d78a9a066851ecb980ec3494699c0760000000f056496005800000016423018050d2fd508f5ba350d1226a9e783a6d50e7078ec659e0f135a5c0131196a182a4e47eb47a7c555c0aa5c241919b77f3063d078b7c06adced3c898a19b2d13a7211763d,[0x5b844d141b53b011b1ab8498c15aa50a5c9a2d881344d2b482453cd2db5a5bc4d25ba8a090180007ff]⟩,⟨0xf15ff3b1,0xd1f71184ca390700980000002d17e0b5c18c0e0b9064bdddfc05ba566ee314f7948c5a893b7780023cf2009b43e9982d,[0x33dd8c219d034929054c218ab543c3a2d841a4add2cb53da1d24b8c35cb1baab4b9c05d23a9811088100fffed,0x25d04a8d9bdac0549c3381389b4d344d592844a5bd133842a2b0a54bdab3224353dc48a241191088181afbbf,0x328d203d8d1a81394bc205c3b509c9a5b5850cb2c1ab5c4d2245c8b2d44045bb2c9d03c9cba991208101ffe5f,0x2958d49a3b0440b4841ad151a3cddba4981544bb2a433d5a934ad895219ab5bc35d485baac009208181fbff2]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through64 : GuidesThrough true d7q0 ar3 64 :=
  nextGuides g64 through61 (by decide +kernel)
def g69 : List Guide := [⟨0x84645e37,0x1960e00080c913c011df64a21f837842a3f20a770c2674ff5e0110d05a01814f8f78305ee0b287f0bf1558fe4160800994f8f78043a7faf06053e4150c42c341e098cb07003087405b87e568b970c02282801fc5281a430,[0x58a949b045380dc19c3a8341abca2a35c9d21030cd3bb505ca0cd2133db454d38d42dc59120a9018007fff]⟩,⟨0x12f0a6e5,0xa231b80fddc766a1f881b3640b4e4c78066a220510fc5a3e7005ba352cc337714e707ebb63b68fddfd8b500965889a0e5758abc7ed189c782dc352771fb79838e0b6a7b6e47f03cbb98ce210f871989ec1e20e,[0x48b01915313c5c8a3d0c5dab491b82a3118bc4a5285ac1d8d3cd24d9b4d443a45435d32420298090007fff]⟩,⟨0x526e65662,0x969a5d1fc90e0ba0e2f1ac501cccec5b8fdff836a1fc00c68e04246b8c07e4933f28121ce1a2178899a762f7affa4c662fd0fd0cde80117208b832e841935a4542a48d71802c56e6bf0abff06d40b,[0x51439c8a3809dc4d19da8d1330545babb4a5b044a15212b54caa583143ab1ab980cbddbd040922809801ffff]⟩,⟨0x428b78e85,0x4ce70c814175a2320cbcc6122f5d859f8271371620bdb55adb1f9debd823f4e0d9c8847aa747908f54ab1059ea9dfc046a345881b1fe1740b56103c2059ea9dfc318da0bb85e82fc370c151f0361fc9ab43c33,[0x490b1ba55dc29ab4c08dcad038c9dc033a525284bb12bb52441251b03d0dc4dc381349d8181a1128800ffff]⟩,⟨0x8731c1f2,0x6073d300000000001244e8221f9028b2a3f57cafc8168b1c6910c420a3e17a9e46c206783d308260000000c4000000179247df0420248f2c861859db90822842c218841b523e70ef54860dd1c0602d0d05a0180d00b300c,[0x38ad84255c9109cc2cba433455d5a0b2b81d12dcc1b13cdd2c24b03ad19cbb9341359a85018a0108007fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through69 : GuidesThrough true d7q0 ar3 69 :=
  nextGuides g69 through64 (by decide +kernel)
def g73 : List Guide := [⟨0x22e58f05,0x48c23ee4250955a05a3048340fda383b5220c25cfa436036f3888df2ed7855d1beed05b87836c3f7cfd1ec4e6130888b580e3d7223d55db63320fe7f8000fa93f064608fef0597c9c662d,[0x348093c52ba590d39c30059c8d3a242b185d2144db39cd59432da9bc4cd3001434da13ca0a98900003fff]⟩,⟨0xe2c10e87,0x37a71324383da9c07ecb0700104193a581fb525fe64583d1e887e6ef6570a16413bd223946c583a727b7b486bee5a6838dd136322a09225214332c194866e66e39160f47a205958dad842064e9605aadda37908d6ea25190326cf42d,[0x489a45c0353009d9a48d3abd11c4db5acd05ac4a1339503a28c3935c2914c50d38584cd2900b218003fff]⟩,⟨0x2c618b08b,0x5dee2f00c5491f283441fcdd22c6daf984280311b47f00b14110db29e521a2a60d9a3098213e08c393a5a10dda9be91822b9d220b3f728045e20fdf5914d0c2b82140187e83f1c6706486ed4e520bd0b893c06aea32484491ec89c869b0ac4105db8c68199fd04da2f,[0x125548a2b8044d959834b592398c4ad9b98a845b54309049bad2bdc50a4244bd5bbcd149b0a9020003fff]⟩,⟨0x84dca651,0x40b1db6088e269208a5743d986459ec59070b60d7e4300000007e1605e51096d815e178bb578e46010eb6c865584bd0fc5fd925234014c84475b9594c649ad07d0a1d2ecef222cef25a3a80314cc8e5edf9e82cab0985168eaf7fa2f,[0x229ca853415ba859884d41abd218cb1c3cb34885adbd3480c10c25b53d22dc3b2a442cb90921018003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through73 : GuidesThrough true d7q0 ar3 73 :=
  nextGuides g73 through69 (by decide +kernel)
def g77 : List Guide := [⟨0x216887790,0x380bde85ac5973f914fe5d7c21ae1aa80063c11240867f40250384486f124257e3bc3e38253d0682243410fc4b4b71229c029a4433710a000cc92ba00bc44891821c5dbeae411121a089022437882e3fd52a2204cad2e2f0c833748e10de268157d718523324ed1c33,[0x91849d895c4d4d2c23c12a3848b2a39b3ac5b0151cd358943053c1dca30b30545cd8baa2809920003fff]⟩,⟨0x446898a30,0x1e9488030e977644653868385e6f0e991187989e50a8e8ed0a0b09a24849310ea470bdb358562401e611e448f93b248881bdc7021b358561fa94de02446930ef08adc26630fc2387a006c39e6bc434fa97bc8e6e9c0510dc3e00d23b7098c83176f8a38660000000f826e58121445990a49,[0x3d01dbdd3089cb04215385a8cc1314aa4212c03d49d82ca153db45ca28b43449d5b43a0929808000fff]⟩,⟨0xb018b11,0x2389a48228003de23f0b9b880842d835f90d6d815e178b4d8c20e246b7347e000f789216b9909250017344435b0ce70942ed5e4105d2cde2220890d044980299088eb72af28c9d2ecef22084f0fe4980314cc8e00000002c91adcd168eaf8ec2f,[0x123d4d5caba0b5d98a833b15bc224d41c0b11d4d9c0348d2ab9c35148c3b05d40ca89810200003ff]⟩,⟨0x45455e403,0x12957ab8c17fec56139f9e8064725dc20c8ee4f8e590cff390216911cb6c433f3df848e4bba3091dc9eded219fed6902d223876087272929835251b0c1b2ffd8962772fbc848a0c9d2c0b5cbebb0239ae19e63073019548a0c9b3d0b5cbe7d2239ae484e30,[0x3a5405d3205b594cc0b0218bc950291828bc53249458a93cc5b2c9bb58d32bd3bacd40da9099a00003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through77 : GuidesThrough true d7q0 ar3 77 :=
  nextGuides g77 through73 (by decide +kernel)
def g81 : List Guide := [⟨0x102685e6a,0xcb070004913a0887e5b6ca78fc1bc2151f910e09a11074690c2632c1c01100000002222c71a4436c6f24099233c2104e2940d2223877aa44400000006209969089c658380181100f584308a10b086349b8d8b4ad361e200d00c220c,[0x3a158414d405cd30a811b3b5239428dcc119a535cabc9b0d02dc31ba5bc5354bc428bd589a8a010003fff]⟩,⟨0x4c84f193,0x6a77b0000e66c178549fa37a0c94b36fa344e648504e8be9599088658f51f83945b0454e3cad892426c549342619a92210800324d2351be42e9aa9ef911359f412513d41462d428d2189902dc99114de1d322338117b42d,[0x1dcd428153950ab4a3ab30dcb843c9ab8120cdd4325b043950aa3584c2909432ac4d3dc181a0918003fff]⟩,⟨0x1094884fa2,0x7063a2c784495b41340000002725617700f6f882c41ad3f81c935a2dcda1837098c8346a973848ad9c8b910dbeef301a26aa6e00693591ac84df1058929399214272b9387444692234c9a88654605590032d24a7d4bde476ede1e8528456ee81635d48c2137c41484a,[0x542228c1811cab09bcb10585d2925cc3d38a9db4d41304c53c935d3c2b33d98434bd00a908209a0003fff]⟩,⟨0x98645b1,0x7063a2c332047e883da7f039268470f404f901b40c980000001388658f51fb7a96703f6fbbb04641c46031151de1d41fb4911a64d74e44c8308aeef605155a4e425a643a8848816e4c88a00102413c1960e013c80da0646,[0x34930dd4d124c243920d8a994bac591d21dd3b02c0aa44bb1d2c03b5cbbb54b33845881a8210000fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through81 : GuidesThrough true d7q0 ar3 81 :=
  nextGuides g81 through77 (by decide +kernel)
def g85 : List Guide := [⟨0x8c637819,0xcb07003f3219290a0b8bfb9919b6c4e82697c75aa450e1f8cc9632c1c00b4440d0813b3bfb1e4e6eb7c409a643025914429f5d2433bfa424e6ddf7b89a5f1d6511463d5382318f9de23211033f44ecfd552938ae47a90a0c7aa704c,[0x12541b3c8b2c05c51aa388595abd4c53ac8c81db50c30c85d3a1c23b4849adbb282c2d309121810003fff]⟩,⟨0x306ae1161,0x1960e007e0000000fd2c36e327c1c953a3f87121a0884eddc8124bdc1de2114a7ab62d00000005ae12f098c0429f5d2425865de4f87405b88864ac5c118c04b62210c496e2321960e00a2000000144f7f4df1945cabec0f81164989c5723d4850d3d20a0340a6c0247,[0x118c4b03c8abc4d01dd2409daa1d34b4203add0bcd82a350c3b5d249059abc54bb4411292821098003fff]⟩,⟨0x65f82628,0x215104e3f4902c10940678a58b5b18c5519a95065c114964b5c8a0df7b58e5e0427b22c947d9a385f5ef507e91f48394038e3d62924816084f2cc1f1c5a836c0f05c3000271d2fa2b1834,[0x1228b404905922c89b4d029dc38d350c3a59bd4c5ab323dd481b9db540b38c03944d3c5982a1108003fff]⟩,⟨0x2d83ab,0xbbb83e80230aa8f0a3afef5e5127e80087e00000013886429a283ae3e3e510865e7c9e3577af914a59b72193afef5e2d6d0b2e01c035d051200812b32190af1222d92b03648cdf4bf6949359f412526b3e820d246164026a7801094186d3e022bb4d3462d,[0x1235391cdc009da3dd22c8d83d292c353b5259cc082cc0a3b09ba84c301c3c3535c8328091a10000fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through85 : GuidesThrough true d7q0 ar3 85 :=
  nextGuides g85 through81 (by decide +kernel)
def g89 : List Guide := [⟨0x106620b79,0x853d4589ccb08601395c212e1fa2fd7dc4b42fac307f19c3741408e43fd0aaf9fc821430125148ccb2af715157407516a9345bc0056373fc3291096114d7d7efd1ca1786f84e8cb04608b1c4d2409e15138f2a429ea2c50,[0x2c10558d3cc13b15184a431258c8428dbb024d1c325baa3b4dd34a5aba02a854baab0c598989180003fff]⟩,⟨0x284432db1,0x73c1ab08afbd7d692099d63000061ba8c19764347832fbd0e1151f7825b2821001ee550590e9c5b2efb4f1564936171688df734078e67054aa26e4c08fc849e9e13960e3ba4595f30c0a870eb2994c326b1e1d3ef04b64e,[0x483ac190a995cdaa3d43059d230c384c5310a0a35a9bcd1c0dabdd4a34d045b43acbbb409201180003fff]⟩,⟨0x466d9815,0x1db46bb0c93f40043f709898ca0eb68e38fc6aef5f22832c3a4500000000a8a1acc811485789116a8ba03a5553c00849ce31a7494c1961d2273a5f3341361bcb4428c6760e159183d122b3b4d3462d,[0x51184a9bd0b05c54ad85403192cbaa4c5b83959ac2330a3cd9525c29b33944d24a32dd3090a1880003fff]⟩,⟨0x203250871,0x149e8e80021786f84e2cb5eb4ac797e3c0fe1535ef2b80088d64565957b8a0cb08601515d01770cc6dcb2045933e120aaada2c78b52d86f229af6795e5365957b89c3fc0df855646d58068131da8565607e107efdec7b138995c492b2213f88196e270008a3f73221159610c02bbf7b1ec50,[0x338902049445d5a80d4d24da8a1598431bd4b2a09b945cc29b3ad435b8d484038dbbb2a190800007ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through89 : GuidesThrough true d7q0 ar3 89 :=
  nextGuides g89 through85 (by decide +kernel)
def g93 : List Guide := [⟨0x808813839,0x550c4440c39e256031b3774f0a832c1c04e27e8234aa6f0e99118fe5b922a8432f3e4f020dafc9e52cdbe8d00000002a22fa566420658380a8a929cb12538f2b624b7057760e3cbef08a8130cd49108c680e212942432544d6f8a07cebfc669494f00212537d2fda5253c00841a8617c78c0e97b4b23b6da1aa36,[0x25b0854d099c03da9cb9509b922b42ca50145ab8d4b13ab04c5b4a455bc44a3d5a4392a308180007ff]⟩,⟨0x244f0a560,0x5ff7f0838f5ab33231235c6052246b8ec7e9a4d92951ff46342a268f858590fbe6a05c314fad91891ae3028c0b0d1c59246b8eca448d7180fd3478362a2dcaaee3218a7d408ccf2b2191d9b0ea72a43eba3a5030cb7e42848d71d8b4055ae0240008f004b,[0xd4032b9a903329959da504c14bc52ca5c3a04bb2dd4a2b80c3b5a548a4259bb20ad1490989018001fff]⟩,⟨0x61e2080613,0x70b5d001a9475bb83a019db82d2ba43d0306ff757c7d013b241699d836d273395774474186144a4ce553d1659d83622a2b55a76448ea143c5cd94f338159d836d2cb85ae804a93d4ee8848b7a3c854211cec27c71eb98496760d889c830c861499d836d2a2b55cb24476a729068cc458b019c2d7352549ea9b042,[0x1b3d002cda3a40b294dc45235903cb4209481d42b0bb8c11cd28d94b84b3a5a55b55b4289181a0001fff]⟩,⟨0x427018052,0x459ec7c50342e84c5b09a3be830d0ba1328c26aefc503426c8c5b00fc8a850d09b2328c3d4928324433ab890684d91948378f8f2c9ee5fdc481b0dc34b6685d0994910cfcc259a174263f79cc808a81bc7c21660e34282d1bb4b945a4d8ddbc1c7b988612cd09b231f83bd9cc54675a37c8d09b71c96d10cfe92d33a93de4c,[0x348aca23d1ba9102c0d45ac59053d1b5b843b4d8a5a150b184c1903d49dd1c88bc4183210a80003ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through93 : GuidesThrough true d7q0 ar3 93 :=
  nextGuides g93 through89 (by decide +kernel)
def g97 : List Guide := [⟨0x1a210897010,0x289b0018000000032a862224e53c76c49c22f2ab05440d1f60aa7b6b5c4f533bf389ee139920d1d1ad441a29e8f143353c76c4a8aa2d750cd5431112a081df640f4d887c0889887481100ecfef2483c141e4953d1e287aaa1888965ec765223a9e3b6259774f0c88eabf7580d557eeb02daa5b6a05b0291c209449810214819812825144784852,[0xdd2cb329b951029c24905a338c2cc3ad39c5930d020120bdb4d58243b4cbc4dd308b18209928000fff]⟩,⟨0x2105c1104,0xbbc2840036fcdbe2d870d914a6439c2b0fca130220cab43124454c67fe4780cb12095db84c6319384c4c6196df9b7c88292682154d1127d2c00000004f4eb40c4ae9aa9ef910a10caa16abe35d2557f1caacb0f0e68894cc053a82980000004a00000002c84572b0160bfe1f2b1fdd9ca56,[0x3dd01490a18cb2c4a32d59a5c4909b3ac428313d4b03d5a4ad195bab42885b3d4c18a010080001ff]⟩,⟨0x3681c1607,0x8e1e809e00000013c0000000c8474fd0501e2dd709811c3d0064002048283746a1c2757280609accc44c135c237d414a14be4818108ea808a3f91901153ea9b22718bda8a511e2e288989ccb29139214a0528cbcf6de23,[0x55b4ba4bc01d2a1909235cbc1b12d2035988294d45bc5ab853041dabd3cc35b444ab52c890098a0003fff]⟩,⟨0xf144518211,0x22795e21b8be177c17839eaa44e0da15a9311899e2169cb6bb44e0f7cc88a313c9020dc5f07e00bc1ced962706dd3ec988c66140b4e5e8202707c4ad0516ed30d8be724b43135bb48582f9c991984d4624c18ba4026e3175c2569e229cb6b9e4e0fb1ecca2e12960114e5e8152707dbdce51,[0x3113d4da2cc4501889cdb85c0b53aa3a59ad341b2d48a0c2b59cd2cb04b803a5b02c3d18a11100003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through97 : GuidesThrough true d7q0 ar3 97 :=
  nextGuides g97 through93 (by decide +kernel)
def g101 : List Guide := [⟨0x8a842010,0xbebdea12d7d7bd4243ddb9982f56d70c816b093339197d7bd41fad1ed2e19235dea80c19b6a690c0d178d07109afd8447ea952c8525209b12960a9a1172dfe0864956e66bc2cbebdb892db0b3ba19afaf6e2485f5edc47eb771b39151bb98f19bdcd39e2f2a7a9f8845af1391282fc22e23133c7d23e07cea009212bc9090c9aa17a1f312785247,[0x141b3da89b80ccad3ddd28b0a4d318405940bd4a02c39a3295d1c34d2534c5b901211a8800007f]⟩,⟨0x1006400255b,0xcda92a169a93a842cc2411885c853e10cb708f2fb172153ddf2da778e106129bccd82cd6a7548d59b2f862d350f25059802cd78182d665c0b946011e30949d248166a584c46acda961169a93a162cc2412645c853e2c4b708f332172153e4d2d81677586166cbfd0b4d43c5d1641575c2309953a000e88d4fecc11578859821661cd3042d282660,[0x314a8203d9895185ac4c1bd25bd108a5344badd49a3414131c8adbac54303bb0b4d3da8a01180000fff]⟩,⟨0xa288904741,0x853d458a023647594a14f51627b53df9c5b854eac8a022ec93948e627f708a959574370036240c44721fe8555b452114800000062854eac89ed4b05c16c7f81bf0aaae80ea290011670c4fdc9ad141aa0e672ebf726b44f7ef63d8a0d424f8975fbd8f627a2e975610512bcd49b0a7a8b17d48b3e126c2a75645f,[0x520c59bc1590035149aa049b8bda84a34830aa41cd33c15b1c3ad12bb54dddb55240ba2a089180001fff]⟩,⟨0x33e43001,0xb3976414c36a44829b33e110531a59820a6f3171d94cb5a3bb29a7795f05a02d01e0b529463e9292201fd2534834fc531ce3ff8a69afe538e40572271cca4e9be3a7c17fd4a65feaba94e2321b5299e52e6a534d86e5c7002c88b8e112df3e1ac04345439,[0x4b4459a9559ba2d2039215d24bdb3b1ca13a9834c0859352c00d2c4b3c8052b4c4bd888189200007ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through101 : GuidesThrough true d7q0 ar3 101 :=
  nextGuides g101 through97 (by decide +kernel)
def g105 : List Guide := [⟨0x40580104,0x1c853de00378ef9e3f276144c6502dcd09141962412b911761c510000000bc5b7330824395c0d22b846fa82d5660948a068893e9600020482814f1d34573921b448a9acf691781962412a2be35d2557f1caacb115f3cf94cc053a829a6b7b5e4e21015089a5b73308520bfe1f2b1fdd9ca56,[0x33894d4835c1a512054a5baa1ca2dc5388c0152bb5bc28c831dabc0b134dbd4118a982000003f]⟩,⟨0x2c0026300,0x399afae146cddbdc280cb070138000000270432f3e4e020dafc9c2078468c873b24d1900000005445f4acc840cb070150fe71d32100677063a5494e58929c795b125b3572307caa581a3f8ef2cb47e0000000a039864b2a0d89016544eb40c4babb85081181960e02cb5397a0460000000b20cb07009c38a4802d0d6cc805a,[0x1aa104bdd5283c10d92c03509dabdc2a1b0c59201cd3cc152253c049b08d4cbc598a301280000ff]⟩,⟨0x2416,0x16302ea29a363df2498fcc958a680218e93899aa6f000fee2d8198a1c378ae71625d95500431d27b3d2ae0586f0a6e88b113eda141fbe93c16c439a024388a9134bd115e0215cb348a826c46b3524e4011b8c7914386f151186a9c0a2210f1e5558c5cb45ade24558553de5252b0f16042456df4fb0ad106a8c0c6212d7a0b445489a65,[0x9cdadd4344922c95d3841a9a038c314083da8d15cbb22d1b12389d4d3dc4b11a0a8000001f]⟩,⟨0x4d00a03f,0x1addd8f22a8969264e40bda489cb2e9789156263992724d23104e50f9f88a09fb75b8fd5329431fa7f5a101945cc54432a9f1aa04ce46f021fac9250a422c7cb787ecdfdae908fe160d09aa7c6a8193f85834329fd68404c8435201d22e62a213,[0xa112b04db00c58251bdd42b4bd9cc53ab25a0d33ac91bd41aa51bcc2d03a4142c35c98091080000fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through105 : GuidesThrough true d7q0 ar3 105 :=
  nextGuides g105 through101 (by decide +kernel)
def g109 : List Guide := [⟨0x851cbf1,0x58d31011528bce73426b7b5e5e1ce6e04860cc094140a625631e47f4b524c8ea4ad4991217d2820092d6b16a192d34452041b50c2050e97911a9c4852300000001a1ce6754287ee1328e022483c270e2c2702d06604a04e39ced40c80000000b8c0e04055,[0x3dc42a90a4b555a0813d2494ad00c19884b13824badb4254bb5b1bdac3b055b34400c0c9809aa10003fff]⟩,⟨0xe4912a606,0x2b4d87880fb2f931a14ab2852333bfa143a67b77640e776b7909ceed6841415c8f52143bb5a10cc7748ab1a51c40242abc1a5a468328c964ac74fd6f8c9125bdc0d1dd21d0694999668aa5500aa851719e63302f6ee0e524720a70c6676eb48b4eed6f2283fcea604e,[0x1d0492840bb55d8cb9250c840ac1b5c39da8a123832d4adb25404b4ad3cc3b52bc5b321a1199008003fff]⟩,⟨0x3112da3a0,0x4fead8110f84d51c8cb44e24d11cb8c4ae868307100e97e003296e001c134499d8428228dba8e10356562b1d2fc005f2399eb8900a125001d2ca8ad2b1d2fc001942125f0ac0000000c95268bd350674b023c3a876b0d5236989148ad361e351a78c4c67,[0x195b840cb2c0c3ab231d48050da3cc2a043dd4951dab0d498dadbb2d1184b8532db43b3a10a1180003fff]⟩,⟨0x12fb10606,0x75d7fa3c75ef59cacc49c520c838417525ac7ffca401322c30d659f34a99401705e08b1270844d94ebfc4d282472f96d19b44d1c2e93fd86a059091ca4b7d8598690f9b7c03a611500535f5ef507ec50b319a9d7e3352b099161833,[0x2598d9cd00c1ba94b52c505b03940953c0b4b23a855d39322c1322bdccc58cbb1a4454a28211988003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through109 : GuidesThrough true d7q0 ar3 109 :=
  nextGuides g109 through105 (by decide +kernel)
def g113 : List Guide := [⟨0x4265a682a,0x1be7f281056496015c65a2711896db29e3f0943a348ae1dea91119842a929854542a630943a54340cb42e178d4553b21810dc9e4d0943a34287968fa9b065a27119057a8d24f21f9c34ca1513260f02bdc1d0315e9cb66c19689c4d6349b8d8b4895304349311cf03c,[0x54c40d3c8da320bd1bab45dab1248093028d421bdc4815cb29ba8234d281483c35d1bbc11812188003fff]⟩,⟨0x1612ca8ac,0x4650cdc9080237195ddc4aed0441b2dcc5f20c4f5cac7fb5a417c463408099d54640653fdad2032d4476a16e5d88422b43e3c0e3842ca3dcd67f86cd1ad3de5252b1d6c88c2783cbd74aeb18b9694a254d352b9cd0aaa6d,[0xca2d1c5b5b051d8231024b82bc094d1032bda4ac353c14a5599bd2c09b9953dbc30cc40909aa00003fff]⟩,⟨0x1615099415,0x49a0e3c9aa5181c934cb8bdd2cc6ae7e059487aba032a5882b15d6890941e3b5f4246d43dfe74a4a5067e9ac00219d0a2accfb42d000867412910bbe14e1535ef2baf95df43f0a2fcccd5137dec15a18b1d836370e2ec69514e118dca5181c9b400dc6e2a800000063,[0x59501435889cac23cda0544a450313d4b5ab838c1b4da1bcb52b2ba1538093081d142dc9aa09180003fff]⟩,⟨0x1195332481,0x2a5da508535f2ba04ba9d68c41ad9b405126c363988555a07fc4628d725c96dd203b90d3342dd85188dce50c10d7eee98d86f2d10d3fe7a8c6e75dcd90b10d8e6816026f19d3528150c23c86c7310dedec47e9b622fb4733a4b0564524d67780d6000000051883b663626ffa542d,[0x33aa481945b0c8901a15ad39453885cabd5935d2bc350b2c2485c522b083caccd434d8b9a098190003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through113 : GuidesThrough true d7q0 ar3 113 :=
  nextGuides g113 through109 (by decide +kernel)
def g117 : List Guide := [⟨0xb88d08893,0x457ca140d243b370fce546692b3bf596661788d0c8b49a660298a2e552437b1eeeec5b52309e8a64999d81592aa4120e2ba02ee197d3977cae5903679b633cfa7379fc1cb87045e38b0642f04ce9a49f21003712666845604c4198c08cc23f8f128f2fc2a8be2c366d,[0x4251a8b5b80c3134d8aaa5854d83d451bcc20091cd435cbac233cb5293d8bcb002b8d4112199080003fff]⟩,⟨0xdc38267,0x4485900a840d701919f6c5a02aa0d4bc44616fda34ca4fe31492c9fc62921374a63e4b27f18a4b42bddd990d8e5844141035ce246960840c86da651713dba531f2d475f7ea3927f2848711577419c21f3abd34b8803f86f5386a60b52e228d9549fc5ba28b31db8c47,[0x5ba44b3151098389cc28251d12dc3b4b42d83d90ca55403a4b0a2dcd1439bb4c080dd3c09a29018003fff]⟩,⟨0x1808cd8d3,0x25290672822fbe245736b9d20ab058632158da81e42b493d7e27036b8be8b09e04781604a0e3032133a72819608a3dca242d854145a4c8ed289b5c5f41c4c22a00c86d739e9be4e22b7381fcaef850503f318b03df4c71c50051b72a424acfe4d,[0x35d0800c33a44483ad95bd1cab44ab59a23949b5d192d5b23ac3ca19503ac1454a2315a18900880003fff]⟩,⟨0x49ce20941,0x102c76d820001ef102c3639885886bf774aac0f0278665b485d0a47458945c73d5bd0d6e708a59c000000024303c09e5f0000000e10d7eee9bdbe50b22c3e07404677330b24b6e9ece99ad6e565335b3648f4287f7a3dcdc012bbb9ba5634fd1cb99c3385b9607f34ac750ed605423cf162a26ffb4638,[0x5934c382298a9429551a0d840d43cdb33a4d9bad144d31b82201db53c82b8345115ab4881a2908001fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through117 : GuidesThrough true d7q0 ar3 117 :=
  nextGuides g117 through113 (by decide +kernel)
def g121 : List Guide := [⟨0xc02306128f,0x7989281196055732345d9fbe4700300809318da749711c5d48278251f1449512c8ccb62389329d22e9c78391fc23f07291ff560e4f119ab140b1c74f2a000000055559331ce67ee4601a47ede051c197b1ba391e71960a279bf479313d71213a0fdb37051958d4f4e412fba20a00c96641423707fa72,[0x2108329d38d9c9401d3584d038cab434055ba5bc48d1a12c2c9d5bcdb3b45bb2124b8b529209180003fff]⟩,⟨0x228c5a178,0x3ec1bf82905d6a448c16003d979feb0e021b3fd4ce705779c0496fb06fe1455de701212bbce025a5f8491056b75a039c9d6351d34bec23b4426caa8b49efb06fe0a9fb329031bac711e75589d6549287b1a410d54f25623a8b66f859,[0xdc38321a5484c12b4d414daa09d391a0bd9bcdb04542db94d11abb58d23c204330b45c900a9820003fff]⟩,⟨0x1ae3002078,0x3783a5e638a37980d509d87f981c3bfa4233ba41084672659489ede096f9a949cfc92dc2769ba606efdf34d4485680145c0e25935442b2ae716fa69a0d455736f8e15bb2963b284a36c76242b40052bc20539c9ab02673939d1a90696d4b1a0d2ee90420edbbf3ef1502f65f64c6c0d5c8cce319cc8a9e7d6f43ac35316875,[0xb4dad1a00c1ba0414d2bb50143db0c812458bd59c1322ccb1555cba2b03d5841ab08c89229980001fff]⟩,⟨0x77308407,0x128f24b270874f20733bda0b4b8bb67fd9b94a37c62bb513da65a5958268a88d400f0650c652d2845fb99e7306ea774dd13ea341599706c23a32c5c6474714af10b0ee27be1b800dc6e3780007bc557225a78e31bcf919ce160e7f2ba1786f84e,[0x4839dc21b38d5811a9dbd012c3cd3510a8234345aa48b54c15ba5294c3cb00835d4cb4210a8980001fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through121 : GuidesThrough true d7q0 ar3 121 :=
  nextGuides g121 through117 (by decide +kernel)
def g125 : List Guide := [⟨0xbe34925,0x4dcc060e0f02a00e6d8255a16400d8903c361dd58536c24140ae77b4169721d33833636120a0591fd30f022b4616d151aa4c2d3537984fe3872b94e0370e99c194daa4c2d28c3a671c6c4c2e24ce0000000161b090501bb62c1b44b,[0x433c81815ba9d0adcb3d4218122d4bb5092dca5c1ab1b4c50dbdca30c53c302dcc4290d100a1180003fff]⟩,⟨0x32b700000b,0xbf0b7d1e441089c3d7f46c7c7cda88800f47826f90dbc54f807470055d8b2e30a549c9c995d92ccba43ce76573b904e50a05db955bcf55d2a8c59e8e56562be788c9ebd771d89dc4f51908a56fc778a6a708e52be61815220844e25a9333c842032d744a8a4ccf212e5c56bf19c68817c472f80b6086a4ccf2169f67fa22c90281343e,[0x5c4d03013ca1b085c90acb411a288559d5bc22b99432548bb41240d5babad580439cb89229b00000fff]⟩,⟨0xd4a118c9,0xbf1d4cb881f6ee918381abc3412d7756477884de0f47f7ea591910705139066a7ce77278ee3892e3ed041e93150992d8666910496da5c68d4199a7b9dde0fe553d48ef5fc6a4a0fc04b91da43c9e1c3056d3c9005db03c4a74154b2e42b549e89e65381f38efc327a70c1df8d44007f40f0aae6df1ebc1fd847a48d2be8eaa147c1175e474b43a9541bc03d,[0x4b928801a31b5bc5293815b4c3045d0aa45180ad41259cbdbd1521dcb38d4c234a5bbc89a8a100001fff]⟩,⟨0x1e1e3f0,0x6851b05619baa60ad249aac9222fd4792422fb8ec6e3f9ee58dcc3b8bc15e0655d82b83472e0780036240f00058f21b81a12c43749e711e288bf51e4e86497489ba4935593a1f7e0a26e,[0x20a93bb44d14d842d1cd9c35228d941d0a358322bd498dc33caacd25b140da3a2b24bd381180810003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through125 : GuidesThrough true d7q0 ar3 125 :=
  nextGuides g125 through121 (by decide +kernel)
def g129 : List Guide := [⟨0x10087081060,0x1e8bcdb31c36fd3663919115cc0e020330ca5fa537303b3428c320cdb6c0ee3317b81ddc9965227b606ae44f6d86d54d4e7be1a9a819cef03b800dc2077242b400a2e001069a8aa0de028bb2c5da6a24617fc70add94b1d94251b63b1541bc0295e1029ce4d581339c9ce8d4834b6a58d06970efe9076e7aea28a9c97ea52e87e8790771c81620eeef5a168a9e7d6f43ac35316875,[0x14ba5b401d01d28d58243438cd4c28b82a41dda90ba49b53b4918cdbb05839144d209b29000001ff]⟩,⟨0x1226c409c00,0x17e16fa575ffbd3ce016bd83064be32ed2bb0f18be700c37518323bba8c19a5b2cf92d4bd1e725a2994ffce854db1f9d09a829c2a09b24086f7fa2e54e64ef26e1504cb97437c0c514a736cbc0d0e2df640a1c65af21a0e12f6a18640036240ad2d0cc51e4403d053acb43314780000000ad2d790d1e43f64753acb5e43478,[0x5d3018c8410a54392b0252c0c893545bb2c8dac3a5c813a2c9cbdab51224adb3d3c5c18119a08000fff]⟩,⟨0x187200c00,0x1bc5eee535a32fd49678d9169cc4c8b0c269ed4592732f147c8f2aad85d1b038609732a95065c11377e774a20d37d09c65391da2825222d86d928fb345aba4ff61aa59aa022f09916186d5f58b903498454014d23e907280a356225010b6164dce9c34f9bd68cbf53830451ee32,[0x4c3b5040a2d85a13b522d1b91d884884c2b38a4c1b51b5d43d11dab4c33c94255a9190a000000ff]⟩,⟨0x212b00746c,0x32cbe583f89025acbc0291579b5f8e4bb2f190fa146d66cedbcd4bf32b70b9241041290fbf066691385528bc667cd517a5339433626b9ffa6b51be3d85b006b4d01e00b3cc0d40167985702cc03cfe7d3d5294c0b571f374c222461c4d73e10283561e09c5a2783a37a6b9f0870,[0x53d80a04489839aa40d431dd148adcc155ab0b14bc02a5a3851abd21dcc113354bdbbc4a9b21008003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through129 : GuidesThrough true d7q0 ar3 129 :=
  nextGuides g129 through125 (by decide +kernel)
def g133 : List Guide := [⟨0x1d1e2431,0x1911a6f034665ca4805386838884416061c535bdaf2f3963c98763cc55a0a64395d20b4000000250e7b6e4071d9c7e4c200000006874724f0a91a32425e023ad145c98571717876725c3d0000000691cee290bc39cece9b63d90e802aa863de2e11fbe34df24d2bb2000000000b3c7c9707a,[0xcb1ac5010a5b940154a8dabda4d343cd32dd23c3194203dca931aa53a40b2b1cc5d3389019808001fff]⟩,⟨0x30752179,0x1307aca1a5386838889adf142057951f93380000004a3eac9e0325e0c5b10c8b338a0711a324281762b1c4bed9c8ef9d9cc33f03090924e42455003849639d1a49d8f0475b36b9867e07639120dcf24584bb8a4f5edaf1545d674076,[0x3d0b2c5a39c5a89d2819549d4a94235c9c9200bab5d04d9423b143525c833b0c3d2b3bd90a00818003fff]⟩,⟨0x73608809e,0x162759539b29979c800632798884cf1f496499e3e94116815e8646a92510a0c8759494db0b3ba1999962a06f27bed50a00000001853163102b133c7d24a4f19f04ae8ddcc78cc2cd9a42313ea2963f62f6e9cd87d352f1e9c3c3161db17796e7a,[0x4b200c2c3c34d90522d5b4a1d15bc09acb95b9a89344d22d1b5b95d0ad3a5abb3243c8c90180a00003fff]⟩,⟨0x1852a7c42,0x222e6f2028180b6624feac9dd520d0132923126115003800000005a0fa8d59b1a1ec1241a9e03ca7168b301ce6ac9e0c20e574cd239343d9006110fe599046c21599213de1452d0d10a6c5e5409bf4c89acef00e50d060e19c4354d883,[0x1a40b2b81d03892385348d91d944c0dd34acd9a953a3ada4305324c5ab8cb85415c4cb912a30188003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through133 : GuidesThrough true d7q0 ar3 133 :=
  nextGuides g133 through129 (by decide +kernel)
def g137 : List Guide := [⟨0xecc80047a,0x65b04f096331b5e12d4b32003639499086c37d6934f2b7e72a9b071e69938a79473a508bcbeb8a61d9da49b8d797b3353cf58ee7091edff8d8c1147b8c8d797b32682c4d0a7502c0738b4aa0b7da124e98432dc947d9a8441fc1f4728b96bf1e8df48e7418fb7a963b,[0x34a10813d2c525928c8cda45d30baba8b0541aba5b014d3c5c91835cc53c3adb54b43d298191a08003fff]⟩,⟨0x101796ca1,0x9fdd092ccc909f4129587e0761cc0714f08565d7a082804061f8e871f4793b119c10665c9caa08307bc225bb1d2624690e1c24ecc4673d2007227833739c76ce5f08ac7f0ae9c81f412c958a29390b8fdaa79,[0x811439d2355d03389abd485b2814cdb84342dba0d124ab419a4b142d8c55a4ba343cbc1a0a9080003fff]⟩,⟨0x116009119d,0x78c5612b1b4396e3221264290cae451511097c85333aa67fb0843ce917ce466484fa09fd3649321d3bf1e86231125c66a5981d145035da9400efda7e833d022047a7670b49942578930d0efd7fc6d5505bec8866484f965ca5d3d1e3b5319e5a576934d08adf85d204cc909f25144dfa84f,[0x123d98c5132cb2b85302b80d41d94bdc48c32bd59a04a2dbb185ca354114cb24c0d25b98208a90001fff]⟩,⟨0x7401240d03a,0x21adbd33805908be3118f1b1d06e7471d205487bd62236bf8ca1573e6fc8e098b18820dce8e3a2cc2abba26a920f164ea0037081e9c995d940b932bb28258317550e6c215a99de8bce52c13505384e5318b0092b062eaa147f50aa1980000005618f6ca09205f059939ce8e3a414b8ad7e3373a38e8942301d021ddeb42d1e8c59e8e7a,[0x34bd141da94d8a884b385342881bcd25a41d3c1d28a14b5dac13a5d1c035b4320a3cd0b10a01a80003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through137 : GuidesThrough true d7q0 ar3 137 :=
  nextGuides g137 through133 (by decide +kernel)
def g141 : List Guide := [⟨0x240ee6a,0x18a1787ea4f849bc0cf887931aa10a96b4f3fb8e5b2e5a80e6bf5070b9a52a11e1a93127c08c1d84b5358d9c6e87ce16a0dc23c293900000005180e7b6d070bf155a12052e4332009480e7f3cb48010a6371dda0dc3bd52291da2792528a210088e7822900e400000035424de0679,[0x3ddac89a44b050a15b450c981243acbc5291a50315992853b5ab424dbd434bbb4345909aa008000fff]⟩,⟨0x42143e03,0x252b288e27883d09c4ccb2223c13dae9a6f00000010e15ffd51ac8c0c59422fbc4605a49998a8d4000000218b2685c4191ef210586c2cee89a77f67e96117afd03ca0fe5ce4a4f0399910b008f41261a375043c2c42da4844d367cc4752019a04ad6e3238c2b3912872569de8bc93331522565032d3c32eb6e672,[0x129c8b8d42c0583b15a233cd4c3399c4d3a05c8c1ab5ad203b5a502cc209dd434a3a918108900007ff]⟩,⟨0x6486a092b,0x4d80b6624fee427841f1c72d972d3b5c962507ff12850d071ab91e419be8f2d8000000847213c4cf0000000144d4f7c04540a5c9c7368b301ce6e33bea95d93817c430000000898a2eb54dce427529e126652137b3f9a3487768f9f0f6ade0a89dce421523a80000006a,[0x35a1481a083da1053c5bad4b5403489d48c32b8d42925ca950dabda41cb304039495d4b18a9a100003fff]⟩,⟨0x10828051a37,0x7ef56584c1a210024bf7b4946a0b3354912d803cb9e990fb9239031c8c01b068084092b795a72219668d74445caa486f0ce171c92064104a1518de89358018902745bcaef0d80022ce18ca53eb13cc5ca6808b0b23160dc2f1c4c1ec46a1624190998fc321e9be40682f8b0d9b55bfe5e36860090a8a55aef2cf60a83911d18f7e522d97f40703d,[0x245b109398838ab04dc82d34032d23bd4d82454a1db10c2d9bc54ac14d5b4209398bca11a299080003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through141 : GuidesThrough true d7q0 ar3 141 :=
  nextGuides g141 through137 (by decide +kernel)
def g145 : List Guide := [⟨0x2408a58220a,0x89e466f336aaa207cc5c524bc6e3207005d84b0924b4dd818249690935832c1c08c46daae068338778a01dd3ede0f392e2d4898bbe34512d9d5512201960e031bc5a9ce130008674e4e751039acf1f43a42bc5203e6f5042614691bd1bb9b53b6dea36392e2d4318ca4e48646cb5ea1dcd96bd43d45cacc88c4581e5d1843f48ba309104aa1a2f7540c8c,[0xd9c32a10cb04d39b11a85c3ac3398cd3cd59cd4105ab208238c595d384951405ba34a2289018000fff]⟩,⟨0x1d4204800c9,0x215aa8c2d3ea14a07071aa4888eae6ed9a1d38cd9d45490b992482ff7ff4b0f7dfb1a192072a0292ae9b6a7e5c00f4d149f55dca1db5532042099e8fa8418f668d045f973d9b41d9f993931f4ada897bc8bc914b801e9a19573a6b2428945786500564e48eb1e63d939efbf63452acea4a888ba8158e52569cea1c00d89046034420049,[0x2311dc9d38945100c4a3abb45c8105cc1b50498da3b52a885259bdabc115acd3444bc2a031890000fff]⟩,⟨0x182f44529,0x117b9ad9e0fee8db3c1c2c0ee7b8bdcd6d1c3f6f02a2d5c1b2a3b17e620a8606592f91d178d721b62fdea6371cc21968941c56785a00263315c71ee28388f38cb08b02cecfcd27f765c9d47dd98a288fd7ad26e5128af0be3f609e130d7300c45b8b182e8b254065d166b95dfa2cdc3f1f45800000075,[0x1183881ca5d22394d2d9c0a34bc44d158b24dbd0c1b28340dd483ab155b41bb35101814a82909a0003fff]⟩,⟨0x1002b008cb,0x2850585109ef1f0e70080c99c4e160773dc5d35968e82c23e8d66d3f3d1ad12ac933945d3d528e50bc66d0e3f6cdc1a518aad93802b037c8500371b91e3d7ed51ed35ac481926b58a6701c6a078ea70be071d20ff843459bedb868b3d89b2ce06dbacea2508bef7391fc28528f55d74b8629e807d9d0fe104b3aa8e05948a059e12914006e371d471a82946231f6104f,[0x40dd31812021d9b92d238b0a3c49505baa4bac9dc3500c95009dc2cb54c145b53c4128b101a00007ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through145 : GuidesThrough true d7q0 ar3 145 :=
  nextGuides g145 through141 (by decide +kernel)
def g149 : List Guide := [⟨0x2807e21815,0x15da1094397c1a2e8e31784a51ab081a4a1cbee5a74719286d28d89b9fa8ba1fb3bb238a56d3945cbecb886f3164f4478202003238a494a945cc07ca86f323d844791e7e2314a53ae0b36ca954586f9126558a52a434d9b653d19c3780000007e3314e58c0b188c62096238fc4114a70e07d0b184591415c44322a603e54484becb8890,[0x4d5d8ac2011a8bac95903558c5030b9cba4019b3a54c2d932c121cd3403853ca43a0bd8909b2280003fff]⟩,⟨0xc06060893,0x261b7426b0014484d6d29285a04749a8b40c01ade48134131c903005a12204d029a440afccadc2e66ca448e0354f491c1ae82b3408fbf066810610e511ca4670a2397ca6670309837ce06340a69037005a1206d314a332b0017f66564c6b22900009105201fbeb643eb369c82711ab0f04e2fdf4480359b46dd2c0d578ba58059e65d22af7ac607163448546065740a8c,[0x3d34c305aa4c0828dcd45293908523d9a05310d92429cb3aa44994b0bbdcb1d443c3991a0a800007ff]⟩,⟨0x2034027,0xf2117912e16e4b2258685a488319bbb91060cb0701f1b0eeac299eab1447c3414a8d0d24791ca1535f2b643492a0ec3278f33d8e00cb0701e40000003ca6b9fe4844ea87b5128c27c9a19312cf71c8000000804d73e3d091aabfa9901162c9278f5760e8f1d69e9d1e99161421935cffd1c1e9002478,[0x2108298b45ad38d44a159044b5c93c99543b851db28c3dd1a2b1ca3ab5d4c33b32a0188100000ff]⟩,⟨0x2006174983,0x6ab5d1380cb44e23219689c4e0355ae88c9d72d7d48bf2c19a8875dd1406489e7c20f9f44d6d443b90f603248c26907c000000225fb91804480a26c089802938112eba8b6225dc64cc4488abe3a7d35cf81d20733c13a41b6150948bb90f607097462a510ebba281c2580549443acf1e48976e3149123f4cfa240b66f144847cce607d,[0x50b812a0d9830c29c3915d44b83b2048aca532ddad334123d4dc4b5d24d2c34a94d838181a1908001fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through149 : GuidesThrough true d7q0 ar3 149 :=
  nextGuides g149 through145 (by decide +kernel)
def g153 : List Guide := [⟨0x353d80800,0x1224ca9fd54d4143603e6c6a7f53f02d0d83062cf20c244995428b7647c8307cd8d50aaf1ce914981c17229048177c8507be1790aaf7be3a11827f674247e034e94551d0a508a7b064a103ea62b3e9f6ae969447b7bad28884bffa443d3df5472212ffe880902ef8fe2128aaa390b849f4403df0bc7f6460a5d2477c97e250478774418ad832883,[0x4b29828bb39428430bd558422954a581821d58923dc8c1cdbd9d4c320cc4cbdc5113a091b2800007ff]⟩,⟨0x403ee0,0x947aa80b50f9470168685a488319bbb91060cb0701f1178e2c1c3c6e320703f8b530710b19a81c000000038832c1c0713f8b531088bc7162101960e0498000000936ceaa8910e685c12201960e02c0000000585500b35129d50f6a262e98dc49022e2b23a5c22cb11e0cb070235a34cec4780000008d,[0x8194c202dbdd0ad04132ca1842149b39b53cd930a3d44c0bdd53db12bcd00c00da2b090180001ff]⟩,⟨0xdac000508,0x35a0840f0000000f0925b448f03c0a8039801b120784a063247821d3c81cc727cdb400e348968091994fcc80000001e5af3ca70d1ed040a324e70d9d20006c481e5ae64170d1eeb52a3250581dd207232c2200e38cf44042816587d65c1b08e8cb17191d00000000e372a7c858714af10b0e7cdd2a45319123382617126703906e4524006c481600000002c3b884247e,[0x24983a9c8a45a84315153581da8538c893c305ad0d9c4b411c8a53b5c543b3ba4dd2092a1800003ff]⟩,⟨0x12560440,0x4500ff48d7c25c2ccaddccaa99e272f6a46bf06836656f1c794cf29f08f8d93131a91d3d57d446c822f39912f92dd91b207e45644a4889026c48dafc4d89ebe060ea55461e38347188c714f28df0752c542f1c1a2b3b638c9308ee849339add091d18819756f2d344b293d6c0919020a4d06d1ab84a26415b2341b44fcf289,[0x51b8b5c5285910b59d3a5980a040abca90a4d42ca1833c9d15834bc21444dccbd021329880000ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through153 : GuidesThrough true d7q0 ar3 153 :=
  nextGuides g153 through149 (by decide +kernel)
def g157 : List Guide := [⟨0x76000,0x8f63b048b1c3db0914f5ca1a23194de966541410e88c62adf5995f16ca42abed0008550fb69ec3024ccf69b858d40d3744f9f366a8dc26ecd50d24de97cca72b13318ac0705f25f5f38f062adf5864ca73982f976bedc78329bd2c326539588a12fb84e34a5549dc694a73120e8fb40021d52edfa83a3e2d94875,[0x290598bb18d40041c94a3c2dbd990b5343a2128d04dc54825bab495a53d544a0ab101800001f]⟩,⟨0x8c0011,0x29e3e10694d6f8a0d20cb07013c000000278bd83ae9337698dd26e90470869b3eb452337150021a73530948c8425350adccb49b3b366a77676450dcb0be96cc0617d2884ac2f9145e44236301e20eb0575f41d5c98b283bb605490777262ca0fb2d6d7b24c40e1893b482f42c931ce8d24ecdccc9e08c1ebd783900ab93072,[0x520b3d84082bc1a58b51cc29dc903c1d24104a0abd34d950b94b03dd2cbdd42923009800001f]⟩,⟨0x360600,0x4cf231208cc909f410fd231e8652b0fc0ec3edc49184ecdcbc09967ce9074509462c3646f68c9c8fd7876358e871f47941d7c290c83af539dcfbf4d40982c040e1b3b5b7dd189328472091018694111883fe6b1e1ba5cf28677d70ac8d1502392417f0e764c58c40ee9017309d0f1a7674616b35747983ec6291b228bdb8905c7ed53c8e25db88d,[0x4d042b21520cad359bc5b09118cbd028123c48dcb38251b3c58dba841c5cbc5180aa31000003f]⟩,⟨0x1242041,0x7378701a906d3393f96d21b67a268fcd506520a25210ba72b936026ee9e702d22a9d0a9cef7c22652c2c029201b75e858bb08b920764bb024d9bd722351029a4c5188c3980fee50a4d0d0d0af38469ab74f46307cf5f5082a57c01b00e63973834b3a403b73b24f4a4d856b32622ec1cb48232dabc3462ef2dcf46857232341960e041b4b385c3b14f6b0d0a09bdf9a26366fef429fc9f6c98,[0x409a835cc15125a539c1bc24dd01b10d18482138cab45bb04d28c32cbbcd3dc28b0121800003f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through157 : GuidesThrough true d7q0 ar3 157 :=
  nextGuides g157 through153 (by decide +kernel)
def g161 : List Guide := [⟨0x82a040081,0x1c2ad82690b63c5ce0d29285a05e2c3063d1a098e4817b83eb8f46814d220471a81e46afccadc2e35d6a2cd218dd379c1ae82b340a21e26e723f9fa090a38f6dd2357d14fc1726b596c0534130680e6814d206c71a81e2a8e3db74584d73e10e838d40f1bd35acb6380cb9fcc751c7b6e8de9ae7c21c0658a4a3a80a5910151c7b6e8aa38d40f16135acb63a22c07721d03d9a782a009105248d81fda3d800000092,[0x5943a2548c3084b9921ba32b284dd0835bd44c9d105b40ad0d839295c5425b3ca81909a000007f]⟩,⟨0xa0810160,0x14f1f0834a6b7c50690000000cc0cb07013d4a12192800000004f4c2c4e4a011d5ad07c0a4a7a0fb95c2a2796cfa9a482d8c0389e5cd4b492080a26c0256301e20eb0575f41d4246d8b3501619566a7262ca0fb2d8de61a241baec3426b8932252764cfc22c88f2d1561002ba2ab6300e296,[0x41b9085a50a05d1cb489bac5943c984aa1d385b290c230c5d2d3043a155bcc5ca932009800007f]⟩,⟨0xd00521,0x1f7145988000000470b6aa085b03749ed14006c482388324003d17e4906782a83b48c455c55625440425f41897c05279190b4dd22cb346b9f830e76e408dfb1446f5699901186d8f45a0e153ddf2daacea4a7e5d5337116a2f6ae13c5986e346131f2268c5bcad3922f18705a3098f9084735675ce790fd178cf4003b78a2941ca1827ac75b1659802d0910259e80096556752544129f9b68c263e44d1c1929ab9bc00d8904632cd1ae88,[0x1850b1c1384db294da13dad54102cbd194220b3c9d4284d8c381b5a2c55c88bc202b189000007f]⟩,⟨0x214081468,0x63d68c95cfee8db3c0a0ed668b77eab150c5f9882a19a2c1b543037dcca863fd5098dc8d400f17c75af5b373365fe8570000000f077b8121e113250149979b772933c16094dc00c53a1b944a2bc2fa41cb865f1d68f20f0e2c60ba2c75a3c847c8c09a08651be3b0be5f954ea2daa50d8459fdd1b68f,[0x29599cbc0c5ac293cd8b5521dcb3a48d59bd4aa30423538ac110c534bad343cdb808120180001ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through161 : GuidesThrough true d7q0 ar3 161 :=
  nextGuides g161 through157 (by decide +kernel)
def g165 : List Guide := [⟨0x40003fc008004,0x1aad744e80289b01d00000001a0cb44e2740000000e80289b00d01ef85d48848177a88109c0ed180f7c2ea203d5cdb4610d13c09122e75011054a40f2308689e044148697c8c19689c5280f7c2e9f9b6150948948697c8e4e3c3f9212e8c54a20a9481e47267bb3c9096015251094108d24842703b4f87ab9b69f21a2780fc0000002521e60544887ab9b68e7ddd9d1106a60eba4042703b473e4c6288833eb9dd20c62829a48a9481e4f948697c9f,[0x33a8814152054a9a8c4ddb9d414a085d35430b9959cb5b902a1dc4b3820c3328cdbd01aa21080007ff]⟩,⟨0x7002680c7,0x22dd1826e4c12684dc9258401550b4fa02a9004ab87226618f0e47ff9699f254feda4a2fa3234867eff5e90cfd92a28e62de7051ca04bb646e46efa48dc3a613d97d1972982aa00237055429dc3cf89258401d50b4fa03ac60b25c72926e838e48cb94c1d50011b83ac377d0e5f,[0x1cb50412128a3dd38d43485a3b28c3cd5b1b25c8142dc8bd22d43824daacd3c280db211988118000fff]⟩,⟨0xa0c00,0x178a7eb3f8cb44e26d61f882cfe355ae89b43cf982419e0e5ba8910833890675afbea240000004200a26c084630ce10600289b00e084d538419193188890236bc10e44f44c20c878564448078f2087001fe8122a848c4a4556322f422a23d9e849719031212ba856241728d003691947c26b092bf74c8b6bcd01b48790813583f38fa6434f57946a0000000e52923b944a5c6e3289,[0x1a33828b94bac55d4a00905a44290184dd18bb255cc15c30cd40b4da9bc3c98b12a0000000f]⟩,⟨0xc24008000,0x3eb8730b97a72b2382349bb01951794bcded44f699694c006a36c90b992485d57d4c12a519f415defbf63432f4e564145d57d4cd72ada1194c1f462b362ed9ff66e4c5afe0d20001ef1e16f2a1016c5ff3864978ad464bcef91601a9daee792bc6f368a7376eedb8da0001ef155daee791e46f3e46730036240deae10970fd2072a0291c83ef480,[0x545c883521329dd12c8239ca43d8a343dc9b3acc095382d8c515c5190d3c4d9081b2a000001f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through165 : GuidesThrough true d7q0 ar3 165 :=
  nextGuides g165 through161 (by decide +kernel)
def g168 : List Guide := [⟨0xa40000,0x4b44caa82527ad80ec66484fa0916511b3b325c7085c10c9b64f239149aa0000d8904325db2d68618857290036acb9170000000430f7ac14795295ea9168b5eb2a2c09f1743bb2361708f1dfb4fcec94dd5e23d75b5fe3b85e546a7623134bd1e65eb49a3de0c51c400873d529381ecb68f2d886c4a0926508e410a9c38a7900b3d5d00d81a7ca091336ea4d8f89aee93,[0xa112385b4b0344ad583ac9d48c19059dc03d4538a95ab43a29d59420c3c98aa1300000007]⟩,⟨0x4400000080,0xd0f64014c00000018a42a0c0198391aa90487ce16985a2f63344000c1608768f4a84ecc8a3720c000000016c24de068d69f834d190bfe9c21c8785644a9efc4a480709784c685437f9a20a86ff33d15272228d000000108797fd0a00475be6240e54fec8171933153ecc975392837fb7321c510804473ed3ab51069e9052090f9c2d41887f2cc822328f8466b6bcd01b4fb4ead2b146b928838e1f148688683070cda70f92469a7a41481,[0x5209bb2c22d4d98ca915850a233c3b1485cc58b9b90dd1845cab03d444b901b28a0000007]⟩,⟨0xe40,0x25a931d31a5dc1b472904c8f4c68abffd1ca59ba8d31a5f72d47290166b4c68b2c451c95bf0d12ea851fe25d216ceb4fb2323e29aa5fa8a535109b63a7d91c8154d530409a9a88782743e91e3f087d6dbc028c0a48b4ca89d050ea302c4eef2a2242b401324d31d70a10ac2aa2aa484714552461641324ee2f70a109ea1a2aa4695f45506fbddc7211c6438e4aa10083f155d1307e4908e28ea8561551d5234afa3aa13d43475,[0x3b49280952150c1835c885c239dab80d4c021ad25c99343d31dda42bcc4c398a3290000000f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through168 : GuidesThrough true d7q0 ar3 168 :=
  nextGuides g168 through165 (by decide +kernel)
def g171 : List Guide := [⟨0x8000045,0x62c197338adf61250201b850ca2bd63b1457a457c2c41b2dcc501332fd8a2a8989f19c3994be3faf48af8797ee5578e65032751f92ecb1a322c1c938780811bcc1ef3d82a94457c3270d2eadfe4780cf1774c817e9f3144eb4b5c28a7f5bae515d5bfcd2f206f791fcdd705148aeadfe6582635f68a103ba1c1c1756ff33cbc01ea0706f08c64a0520a5c19453308f48a90128073,[0x3db498449a040d4ab1b28d98c23d10125c1a923055cd5b8ca841523dcc3bba908231800000f]⟩,⟨0x100000f,0x25bd51d453c426f088982558911114d288fa5f375d453c275d08897ef3491112fe488f9752e373f0eead565d5f408d51f24790e2424604e437afbb58a8f920663121236eba1bc99c20445131d2e88a76d411922b5237325ccc6ea8303b71d1e5895974985ac1d4c11a635d8b4373b56bfe58977e8d85ac168791a6350024372de5a68960fa8ad12ced5affa5986008f4b323b0de96215ac34fca803bb23d50e00647832c1c091,[0xbacc5011a11d91c0b49b885d44da052b23dc83254c2938dd2b2da0bc4bbc53028a11800001f]⟩,⟨0x8000100,0xb65458391d22c307245a8918be97dcb51c93003262fa2cb114724b8f0a8e88a6da51d1169e682fa5ff6d49a8be2118be5ed8d19ba48e9262f9e0e6c66e9308cb84685615515524238a2ac6f51689927717b8512884fb85237a9170a3c98fd09385e26a12655736f8aa2f84682fc91c2d6664ff1910384f8a469dc85b3ad3b90b675a7d4908e28ea8561551d5250eb73a2175bae74,[0x5d3a830c1830da1404c1dd4bba152954b3a0ab4d95041cc039d9cd458c3918ab020000003]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through171 : GuidesThrough true d7q0 ar3 171 :=
  nextGuides g171 through168 (by decide +kernel)
def g174 : List Guide := [⟨0x30000,0x2c2d7041c5ff7f0838001ef12d43e36e44f014c944b50d040913e1a49bd2fbb9731e4d87d7474a0f8b652155d7a62f26c34937a507da0010aafdd83883043205014332d120a2679efc144e2e653989e954473143e37c05d8682048beee79ac1361f1b72283f7277a5b75f7fe09b0d040914200a71d2d810eb56983a97524229a5d000d57c25d330b16bfe6611a9a270b90fae8e93c6f7bfc2e434937a4f,[0x580bc91c104588bd84a30dad2a345193c54a1d2984dc9ad03a5b123d443a1ab1008000003]⟩,⟨0x900,0x318c60a2440cca23cc455fd47964111d4782fdb40a24442ee23cc4c24547964e9ad478fa7594246412b0b5184bee5c765c08a2518a5970ba3c26cfbe3b2de93f28c529561d1ebb52ab2442cbc2751bde158e8c923ead51f1d33091d9ee323746490444a8f8ecfa88ece54c8da51cdfb5b4a2fdf3ee9460970dd283f70bf2844bcb064945b5c9c927287845052a4fc1a197e2db7412aeb47e8672516050529e379a197d5527412ad035e86,[0x9221814d9c854dd2b1455818b04ba42d33c584bc09522b935ac0d39b43b1a8a100000003]⟩,⟨0x40000001,0xf2117912c342d24419f7e0a26e4a066ec2e480d0b9d5ca4f8c29828489c82397b7f50b17c8aca15cf977b0f8e3489693000000126797c3aa0917ed661a39507841d1c691011ae560dd12c0000003ca96638a834ea87b512ef408a9b89019253aa82881c273cbdff1046c48f7a362f16401a0e348807922408a51266582194c94d6fd1382847aa82397b7c90a38d22024cf1f1d24680000008d,[0x5a009d9cd3421c8a95390d05ad40bdb13a5cc542a339803139ca532cbc3b012a188000003]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through174 : GuidesThrough true d7q0 ar3 174 :=
  nextGuides g174 through171 (by decide +kernel)
def g177 : List Guide := [⟨0x4080,0x16d73000cdbf3750e1adc38e3737098c8348469d38f8000000065aa5ce122b6722e4430000000bd102f5d24d68e02a36b4d32aa796e2fdbd084eb3b6209b1dd453611a8df2176c77518a70421ca23400000027a6aa7be444d67d050302dcd092205b9a13a354b9c2744d67d04d2d609dc99c00000025366afe66d6e8d43450a7d10f1ada69b693ca951d7c6b,[0x22dcd081c138ada84304950c5c9bb2450338dc21494d5b823311a548bbc211b0828000003]⟩,⟨0x50000000,0x3df2bfa3c65799fc7ce52e9e8f0cbb80f1f0f015de955ee1b79243ecf282017c7e5f421164ea08064e1141144ad34fa54000000450fede7c923ec31b8ee4ac4771dcdee83a3545feb90403c974a8d4a5981d1a878c5ce3bbe710546a5d6d7f8ee3bf69f1dcefee44240321ec652557ac3c9477f721948190f6424182101e4a35e9fe8c44c1ae5188f6e1123d922bb247b7cfd1c0f40d1cb81e93163103d32557807a1d269c8f60cb0701e97a00423d8f86f047b,[0x11ad4235cc8b2339ad5c841a9cdb9050815c25b12cb8d3d2403c1558a43882a1318000003]⟩,⟨0x100080004,0x638fab0bd0b2d72959918ad0173607eb6145f60e40aa4030929b17d3a182f11069f4045bf4f90e2c24edba348322ef03ab4c7ca9b5f58f08debd13a71b15c6f094905e54529b71e1c5c2859a3809b18e04aa35b1a682a2e5f50fd0deb7dd7a1558852c740ab86172925295ea8d4bbb2b29e8338bb8352dfe3ec7118e19a51b0b3c7b9588873c203c96fc8e81571bc253abe9cda86d7d39b440afab9ce6b,[0x18cb8a2c1939d324584dd34015cb89ac011d3285ba0a2db54dd3c0c904c382a10b18000007]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through177 : GuidesThrough true d7q0 ar3 177 :=
  nextGuides g177 through174 (by decide +kernel)
def g180 : List Guide := [⟨0x60008,0x231acfcde7309809bc9a3f35419da5466831cc071948bef11816939def8449fb6a345a3947a0948933315224000000430f18b9e6c2c175dc6478d3b39c5caed35191b7ec3c8620120a4e26dd853a10fb72684c060efc63f868dd410e0b9dbb8e9b5685d1fb6968823a52d1281300913d321d3163103d059b9a6899368cd51307d8c523451c9e6469b7ec3c9c,[0x495c01854239d0a834aa594195483d8bcd03423895d29a3adc3530bdccbc30929a00000007]⟩,⟨0x610020000012,0x1436c7c4647a865aa14fcc6b118a1ffb81d5b0d5cd50c5ff18c758211455431de6642314326e046408148aa14fbb04118a222861d63bd0a63ac5fe9d08c50fad85431dd8db2323d5e3f50a7f6122a16c3c37d4317eceb2322e5684482635f9c8f429f3893e98d7e724131afce4ea14f8e8908b95bc93f23942727514a2424e48e509c8f91ca139209e9b3c2414b526c47a96f8089c4f4d9e13a0cae3424260caec47832b9ac9f52d49b121172b422753d36e64fcc195d89004d851142a3a702284d7baf850c174f70a1,[0x841d5abb349ab9c90215584404953d8d30824295b09d24abca3c1b2bc4d5bd2289318000003f]⟩,⟨0x200,0x3d3fa78b142a16d8ab0e5f7e2c523e6962abdabef8b1426b498ab10109e2c5230e062aa47cd2c7542a16d8ea9187031d509ad263a955d13098482f4bd2c5508042612c950f4b2907c12a25867ba54497ffa40950ac2aa2aa484714554bc9ae04a84f50d155234afa2ab98a22896760a3d12c4f8a46a6085b3ad4c10b675aa74908e28ea8561551d5234afa3aa13d43475,[0x3a94a81da0db514d043c00d921c315aa34909dd4081cbd203cdb0d423b9a0ab010000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through180 : GuidesThrough true d7q0 ar3 180 :=
  nextGuides g180 through177 (by decide +kernel)
def g183 : List Guide := [⟨0x4,0xea1dac351de62186a3d0c0c0ee4756581dd036a503b93bcda07743a44c8540000001a8fa08ca3b9de1c7e140144d80d48ec8351dce9fadf0a21a135423226b6305484ca831a90ea86635328a0a8237851ec8ee7d2b111ddf65b52353e103a4774777708eefdb7591a8c367544ca10b2547d28b56a8fafa27511f52796823eaa337a61c2108e3132fa5b861f527feec3e87b84a07d3a5f7d8be7748ab17df4c7fa2fbf3b6b45f,[0x43dd232804d5a18c2c93b5ad09a35104580cc19212b8cdd2d3c5ccb3a3918b2280000001]⟩,⟨0x1000,0x13b69b21c0e0c5643ca978f68f7cceb45051dadcda3e25fc914149d8a8c528d59198a4db3c5128e603e5437c8dbae86f02f6349220658b1245f616ee47bb6a1666e8a362b91ee0f7e99b9c1efd22647692986f952a8b0df2efd3b9f52fb3d43e3c6e7902d858d6205b1be3e4a59e4c7e849c2f13509376d42ccc0d9f65aaa55927244b87eceec8e1c8a4d91c4f8a469f57d023547bf7cd2a8f4908e291e85615523db6971a45b9feff48b,[0x5a11884b44b393a28d11add22d4a00b42580ac51d83b4c0391dd3d8c4b818ab120000001]⟩,⟨0x40,0x71bfcf1754234961a0bd81ca8865cb4a520a0bcc9aa629fd24464b08bcc4d0c66f0d00094428a5018138a38826c1c27411a688908f4022ba294234964a19046b8817a0118911243bb0a4411c7623a8affbb691806009952a0bbd22341288511a282ef487556b6630f69c6b19975424f4246093b24c9f4c4e9d518a4aa47a11313a6a473c5e7c287033ddb4e2f1abc2934330b4540a84692ca1343d9dcf6d654fba3059ac924449990e49109b04e91815944727de2f3e1453d008ae870c74f8510ce88a02024877614402510a2a1,[0x585521a3443a490b849995d2ac8b935c09c3428d854a3c85c3b0d3a933b2892018000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through183 : GuidesThrough true d7q0 ar3 183 :=
  nextGuides g183 through180 (by decide +kernel)
def g186 : List Guide := [⟨0x10,0x4f52610dca641d21ba2ceabc47920e9e65e97359210128392e23c9faf132f4af85d0803613998dc73c4431ba1f60ab404349a96800f48d112e61ac22a647c79c42b9689dc85728c2f512ee3db36a3df755a94005602445e7acf8351ef92124a003a3b422f0bb12ce9905b8110ae275ab215c3d25284bbe484921c308b29cf82e7fff1f243806716ca5750e2d35c9980f09e54771e0e660803c297c61c78,[0xbab5abd042b5b1481c24db9d4530210b8240ad94c9250dc28191a44d3898122b0000001]⟩,⟨0x80000,0x94d03c8c82bd7b91928720dc3290564b8652b472b94d0c803c29ab145b85303b68dca6a4049b19245d1f63206204ca644bb2c94c896ce531463d769728a861fa29c6ed26307503b6160ea6095fb2996480ec4f0cd70589e0c70ed94c31025a3225d963464132c1f4744c698e8ea2357b927a19ba1053563fea0a6d239ac93d4809353248ba3ea64,[0x12a0acdb3cc01c4d5c510345d0120d8b394a33a9c1b8dad4a5049c20db81a0b290000001]⟩,⟨0x10000000,0x9fd5b0425da5085395749641e350bbf9f1e763cf0cb3680a24d578e7487ecd03dea1d87e20b3fb36490a50950d708e6000000120f2d95139a2ac9a0510236bc10e733c13a01b609353483e6c6a7f0000000e00fb62e9bd3a68d63284de33a6a66c91e850997e84a440257773737b11fa6d733f2b474ff9ea319d25824428cb03f9a560000000282e472695937fd2a169fc1cb871,[0x1da249540ab8250280c93c5ab059c54bc3050c5d4a1b90b24b4152cb9b9b092a00000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through186 : GuidesThrough true d7q0 ar3 186 :=
  nextGuides g186 through183 (by decide +kernel)
def g189 : List Guide := [⟨0x10000000,0x5f541b0d029489b8e1e7ac7714a970e149306bfe2526640de11d97562ee393ee6a264631a9c948c12bdba9195608e8232de8622a6172fa58ee0c442d9d9e7b05528b69df14470c0799d00ab06631196f4311293e3ec387715e90cc52551dda9c83eb96f533bbd5187509b4ba51a12bdbb0edb041723a8ff67e6757773e0cd2244daf1a5ddcbb127ac528e276122e8d8ea517d3111c57a4342884af6ec4651d680100abb0d3a343eb96f290b97d2a77,[0x29c0dab15021324882c5bd518148bc10dd4b1c04d5a3b49aa4d243d983b2181288000001]⟩,⟨0x10000,0x27bc7c39c16482a32341dc4ce2fa738e0f25932392434ca4f233385b42105249aac92135dac629a8dc0ee847cc868d0c0a29de8f65938ac292ee20e47043ac90950d8f870211f351fe2489b9a1a84332593cdab795a1a28df6dc345c01660c8d6aceb9cf2f9b7cd90d474a7e2f2839430194d73b50c6d0891021df351f3249bee66c8c8bde398e5293856a1c324f7a522bba7f60e66d4dc91a006c48238fe104b471c2c0ee7b,[0x1cd409235933b5c038abca34d04a2d41b0c5d02291bd01248bdba85c1b98a82130000001]⟩,⟨0x80,0x118b3542f41ed4e03f8365b693ced517019477d80a229332ac84e0e652f8fe696aa31a857025a521c2abb4713b57460de26a0669cc98d31d1d1bbd88057377b10034f3d82a94543937e1092b27bc6e839bda89e71800c9360d96f013a6306164683ffca10071800c9b5619096340efaffe45067bfe0986bf2539a8e24690382904878a88365b9450de118c940dd142934a90128073,[0x22cb0b9345bd4598201a4c2d11b0d984d2bbd82154b490d5abc0d34bc39280b218000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through189 : GuidesThrough true d7q0 ar3 189 :=
  nextGuides g189 through186 (by decide +kernel)
def g192 : List Guide := [⟨0x10000000,0x21767b5218685a488319bbb9107249aac9219304903c225ee524a8be45650a682951a19b7e572309bd7a4493759a0405af4e8549bdb122e22c0000000795500b3512eb437b211d740a045bad53a2763422d10927f88c09da0464bd433ad0d26387ec55e502eb4349a124eb8d5323acd020446551b9d20564fa31d52134844300000007175a1bd87216c297209c2678d440e34880ad,[0x1d104b2054d890d41aaa18db90c3b3458d4c3d90352daba0449bb42c9baa1b1008000001]⟩,⟨0x20000000,0x4ae56f9b80c33bb2b92a496e7f0327094ae4fe6fd15c00b0ed284b2cb7e5101a7fd8ca930b3a1f156a4292b9a245246e0f47fa8f00fa66d940d154d83732eb2927c6c4b9fce65ced709b85457613715b39ac6e174fbdcfe96dbbd9ccec24bf2baa3507e572cdd8c4ca00510d9e1d1772528c2f6446730be9864f05c59159e129beee39c3b38628f,[0x2db304a1d59b1cd4014b9a0288d3c5901a394dc52c09533ca14248badb8812a318000001]⟩,⟨0x4000000,0x31097d9bc8f76a93c353911a7315ec4a8d8d43bdfa0e272d4939b79abe4a431b3a68800bab229c6300bf239c2d032278562462516665fd91cc149cf24621a07a48a91d1f951671fdd2a2dbccf172004a4c746c8261b28d6181d84a9149530539c0ff470871468a14deea16191ece5db453b88a56fc776a1defd14afa4791ec259aff39981c70a870c8ab14d60bab221c5b0d68738a1a07a483562c1dd16cbbad39c5ece77f46145db2890,[0x50dbc9ac0310dc1354bc9a41810dca382c1b25285c3a343d0dbc8150aba9208318000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through192 : GuidesThrough true d7q0 ar3 192 :=
  nextGuides g192 through189 (by decide +kernel)
def g196 : List Guide := [⟨0x0,0x9890940e8661a281d2c7c5d03a2636fa074b27cb659099f26cb22646f596419cc2b2c84cfb0f4e964fd1e9d0ce68bd3a4c8ed7a745664733f43e68667e6e6c2ccfc1e81c99f84cf6d94e964f4b29d0ce57e53a4c8cbca7457030c3f43fa5987e6e93d30fc1ed1161f84cf6604e964f3c09d0ce56013a4c8c80274564aa03f43e34c07e6e65b80fc1e74e01f9afb5fe49163da7c92131a6f924cb2a8f248c95d7b10099f52c9d2c9f8593a19ccdb274991d364e8aca18a7e87c8214fcdcce829f83cefe53f35f7468922c7c5d1242636fa24996595449192b28a20,[]⟩,⟨0x0,0x2544d5c3d24785b87a8ebb1f0f48530fe1ea54bd823d24866047a8ed7288f48569111ea5e1b2a3d25b21547a912e928f48a17e51e800e3d51ea62dcaa3d8bcccd87b244a0b0f65681f83d24beef07a8f48460f4864b4c1e80106a31ea6322463d8bde3487b246cd90f5606f3c2085fc9784151c3970820b41ee1063bda672ea169fce5d5631a48ba9fb2d91763afdf92ea14e6f25d582c3e8baa3a80d17647270f2ea2d391e5d5628f10ba9fa17217404460a53c8c95425d4570084bab04716175472d4c2e8022c20a7,[]⟩,⟨0x0,0x24d535912c67e4f22594cfd244b1cef348961a6e37351cd02ee6a79eb1dcd459dfdb9a91bba5c4c20d4dae6a4801edcd44fafd62623ece67354b05e8e6a869c854d47342aa9a9e7b05535167872a6a4701ed13083555a9a9200b953513f5a08988fb4914d52c19929aa534a4f31c73d2de6394df254c71d0dda98df2f6083e9759cf07d896df20fa76c81c1f51c172853969c5107d39e9120fa4fde3c29ded0a183ec3f97b07d,[]⟩,⟨0x0,0x25bd51d4e24a96f26c909d0f53885f54c9b25f375d4e2515b726c91759f53887a66c9b14a92891d26263523a26eba9130f561401b21d84403614f0d08987c97e40d91290a81b02539b23f04c24847e0fd0f55303902caa6156dcec1d3e191786c88e29f0d8ab022e0e9f865cc364564f186c09849094ee6288a259d828f44b00000007e0658380fc00000029d6f2d344b343dde89695748390b1e389721659344e42c7fa6dc85,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through196 : GuidesThrough true d7q0 ar3 196 :=
  nextGuides g196 through192 (by decide +kernel)
def g201 : List Guide := [⟨0x0,0xbba4da330ac42b4666e896fcab0fd49f955bb4e67331bd019641510112c832433ae2ae1c881c3936e0938726e88784ab0fd2b0955bb4a89331bcf9da4151001b4832431bf2ae1c8bfa3936e10f472198c9c8e40057791c86636503900165a07294d070872f6df210e648691f59942d8fa660efa3f4ccf57c050e5fc634c2ab2dbf98550254dbcccf595280e5fc672a2ab2dc754550253e44cd269a9aaade7b1b555c9a661ca7,[]⟩,⟨0x0,0x924691d28f1cb63a506614f54a00122ea9494e48f528f7075ea51121c7d4a2ef3ffa941c8d93d28065967a50e8a50f4a29c511e948bf867538e52f0ea70cbd4014e262af029c924d2792911a430a71bdc4e14e41a651a9c69ebc353832fc9425257cc524a4582de69c71a4dcd392e03912520f6b074e353cf0e9c1b7eb112834dffa2522fe1924e394bc249c32f4fd93898abbb27249361f4a44690ac9c6f7135939069941271a7af024e0cbf5529495f374d29160b74271c693684e4b811469483dabf138d4f3be2706dfc454a0d382ea94,[]⟩,⟨0x0,0x21268b0d4750ed61a889ad8c351de62186a81c764cec05c6099da1657b33b0358c66760000000d4fdc8c01a80513603540149c06a3a876b054424d160a89465065196fd94ca37ee4600540000000aa08e2093b12ee464a30354224ed0c0e149d8baf9d251839155276435b228fa53f4851f63e67303e885ab607d4b2a788fa6393311f4f8b560318de93a25d24cc780c68e1e8018c6a36712e96d7300634bedc38fa6519c71f46f27032e8d427465d,[]⟩,⟨0x0,0x78e6e84a659889094e165d61299cba5c25358f6b20a619a82414d969c88298cc2410535c00f78a61fbcaf14da2c59e298e4763c53563d3e87414353d0e92d81711d22841223a7b82f6ca65ec0ad94e20cd9b299e08636535644030741442c60e92d9c831d22877463a52b1574c898b23e9914b0af9322635432648b96258c87ee70b1922e9e32321fc27646478ed6a93859959527216776a4e1cbd9d49c,[]⟩,⟨0x0,0x7b012d872f596130e5b834ba4b39fc8f49694724b92cdcb96eab91be3fd37bd6583684206bb2522f4d576ab91b0b6d37bd8095684746b70072f7de411bc9bb0744b3e12a246f3688bc9268e7bb124e51caaf4b372e5a4ae46f9020def5961321081aed448bd355c4ae46c2de0def6025b211d1adb51cbdf78ee6f26ec9612cf84a839bcda24d649a39f28c9323353392c404bb82449e989e4b102e00091,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through201 : GuidesThrough true d7q0 ar3 201 :=
  nextGuides g201 through196 (by decide +kernel)
def g206 : List Guide := [⟨0x0,0x2ccc1084e26d66109e2702a122b82fe42452659d2c8619f1e590c0397f13037f12845f87bced886dcb81b10e26fec322b82f686452658db48619eff690c03e5493037f0ac85f87bbf6086dcb62c10d1fd1e528b0aaaca514807cf4a2c2d15e94655a96a1b3e04bd436285b040be1df44817e51541a1b13366d6450d0bfac8ad25e5309e5186601b133953e450d11c7c8ad25c6409ca38d863007c140c60,[]⟩,⟨0x0,0x83f6598080a23f3010c1e49109a4ed0221368fa960089f336c012520ca5058acf64a0b369231c305bbd6e0592342bd0597b7e7a0b307070c267a717286127454309ac69880167ee46002a000000054ea1dac0a909345815000000028fdc8c005127681100243df9a18307924400f3b1e7834849a2c0a1d43b581479d8f3c3090f7e6835c8cfc00bac6988017,[]⟩,⟨0x0,0xa77f600a1359de014293d6c02875a155052de923a0a5d171f4149869c562a3d83fac548f55758a823a7e8138148e102700081204eeb992c8adbdd17915ba43df22b972f4084f21ae1109e39356213a9fc4262a4da04cc54a567598a9f677c51618bd1f0298a4e614587c555c0a651d485162428b702973d6b6c452caef20a23ffd04144a8950828,[]⟩,⟨0x0,0x289b0050000000358000000140144d80d632d138a246ab5d144c7acd6c98429229d3474fd6f8cd0f5c114121f09aa143bc38fc66852458a090a71750a47541ee24426541912875433224e97d244d21491622b3ba41e9046362c4a6d0a7175359d2fa3482306c8a53687c26a9ac5be4b7491d4ff38948e7b91d2884b1e3a508e63c73a13b3bce74184ba3cfa87ae03a090a48a74114fd2147d3ba421104896d921d0e97d24412442a8874,[]⟩,⟨0x0,0x1a146c15866ea982b4926ab2484af6658ad17ea3c9211278b62b243d5d00d45f71d8dc7f3dcb1ba2f28e448c911388916ceaa8910e685c122130ac1d35a9419fa1452833f4d698560e8509ac7401c28aeedc7957b6138f2af6c2716145776e2c4a54f5c5f0658380f8b0e8b481948708903261583a39066e77532e685c11f64a29973a461916e7440aa444fc006a59245b161322ec728db25d8bf51e4e80cb0702364935593a00000008d,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through206 : GuidesThrough true d7q0 ar3 206 :=
  nextGuides g206 through201 (by decide +kernel)
def g211 : List Guide := [⟨0x0,0x928d860d8f7929d1c9e6b4107c0c8cad8767b5d06a8d248db535a54811485377c078d243f2a21c44d75ba42998b434853fce4085a3c7670a2524427c1919703f26c492275cd69546f1214ddec403490fd244711370c490a6653b9214ff6b48168f1ab5a8949119686465e7a89b0ed90383ebc2df468f0a2ca4d20f0f98fa3c29360f4825431ec831c625cd1295259e20c71a0a7449fe5c905d3cd58a92ca441e32b0ff7767321e5857a92,[]⟩,⟨0x0,0x144d80e0000f788bc0000003800a64a22f710d074ec3806ce985e7bbbd3b0fe8f7a6195d3348e438b1001865c6032391013840610000000706b9f03a4d3ca296481ccf04e9352f72d92020d74a25d361d805380a26c0a38ffff78eb1d763f1d63fe0ee3ac759b1c7516e0c4d450d8e679f1a34700140e58dde69752a358a6d940900a082010f34bb3786c536ea395c720289b00da0b113c4b45d31b896,[]⟩,⟨0x0,0x8a45d0888e1c9e11108ec7242885287485166776288effb08511cca73982f8c9e0305f79f980d3326b48a855e7e5950acb80708557da0010ab004cb58199b15eb033eeb13e7c66c4834bed7a93a9823d637826bafbff04d2a08b70a2214fae145b8ebb913986d81a45177a2348b00399719a00996b2ec00b1184e66b54309c6292f40d05fa2681a026f45e382aa2c0c922283c1924abfa9c2d88cee385b,[]⟩,⟨0x0,0x28518912c8c373d0e05a3cbd4cada94529a520f8a4ec8ca38a920b3bfb72896b2f347746267885a5b4bc69c16d70bf3a97f7fb448520e92cec8ca19b920b3c3952896b27787746330a05a5b57609c16d6ce13a97f77f8489354d60504e9b141d445ee613913a9ab875117aa0ce462686e8e45a3cc84cbc7324aaa5b5b358aa4e99299a56d70b43aa7c38364a5b5c2d0aa4e973a9a56d6cd63aa7c669e4a0000f78c05acbcd1f4a26450492da94405d,[]⟩,⟨0x0,0x7bbafe1280513602420d60384a00000009054b9e99f5bcbe4830155d528488880020f4ed59460f8a5d73424439d9507a7567cb07c52fadd9f80000002937936a27a0144d80a4dbc3f89e889e8a33e94bae523d213550cf644f4519eca5d73450952e7907d10a5dc0fb055e84128a460683db7aaa067a867dca09454b9e41edb841a33d113d1307d2975cd07a426a9c1ec89e8983d955c53a7d1157c74fa52eb9a148a5cf3d3d880977a7b2abaa50a455714e9ec455f1d3d80135647e00000007a32c1c00f6240def3d43df51e7a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through211 : GuidesThrough true d7q0 ar3 211 :=
  nextGuides g211 through206 (by decide +kernel)
def g216 : List Guide := [⟨0x0,0x17746f6043b994ec0874d410850b6e6610a36ccb260c8fb3914245b733082dba350d099d350420b74e57b4264ec32e858b6971f021d2b1be042c698802a7233f00550d0a870c3a5f0c8056e65e100add890a0490d0a8709a4cd6ce136e8d434307233f0052573387029634c40148f74a9c0adb6e268324daa6501468121814935a7b028dd1a86834b6e6610a9d3504215,[]⟩,⟨0x0,0x38c98b02c7211e2140462d97a2e0777de4c36f09ee8b3996711305f2eea95ddfaa572bb124a58866bab5fd1e2f85b81d0b6608947b294ae474721210d40462e26a2e0777d34c36f0c2a8b39966e5305f2f1695ddfaaaf2bb124c94866bab5d11e2f85e41d0b6607e47b294b9474688f93144466a67258e6f3804c3706974968211ef930dfe8df9f09e98933e1cc35e098,[]⟩,⟨0x0,0x1900a26c03263c0f694432d138a2dd678f2191a89b029b1aad74516edc6290c8cf3a214da52c236a2000000116692973a6e39ee471900a26c08b334fe1d371f80d38ca3aa3e23ea511fc0a216e0c4d44fb2da90c9fb6eb2191460f207d96ff70d16fb2da922e61112345bf6dd648b106ba512f1cf6cfa5c6ab5d14a4c2224694759e0192ecb12a025dd7745045bb90f608b96e3a34faeb3c7922ddb8c5245c75d34a8b8fff41516fa5b861f639ee4745c7e034e8b,[]⟩,⟨0x0,0xf18ac256204db2cacb015ca9ba04b8bd4101dfe3a8257228a888740572158d9f60a1ea0488a8834fcb6f10a7471ba1b13e54393b81dfe3a3e332427d046f19aaa0dfd3bc442b2ee54e776bf6ca8886cfc42958d91ff5361d0a0da3d6801770d645876a99cf372dc09b3289288867cb4a91076c15b04ccc909f2c999213e81332427c7c077f8e9640eff1d408f18ac28851100a50f025c5ea04cc909f251d015c888802519902077f8e92a04b8bd2c9b3f10a88,[]⟩,⟨0x0,0x47358fe560b1db300d1f5fef9583bb0ec034344dde5f7747c9090e238939b9ec5944243cff18e6e7b16510e8ee8f921d1f5e9d1138000000996ef8f1cd72150d91c556ca972bb6da0ce6b9476f48e2a8db9b95d2bdc40494414efa7e87d85f0bafb0f292a99032543e44ccbb2718a4ff80b10d1377866359ff938c998f005887ce93c3203f7299bc02daf33780fdd383a0ba2f60dcb0cffda345213783730a4f368d,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through216 : GuidesThrough true d7q0 ar3 216 :=
  nextGuides g216 through211 (by decide +kernel)
def g221 : List Guide := [⟨0x0,0x302551ce8539a339d226281747b5ce704908331cdd1ee3ea31242215e3147b5ca1689081ff5451ee3d8ca2404c151747180c7e47e195d7dd1c62831d9d0aba55b3a427b0248e3213968fd169c79239a397fd568caf3aa756f3e3755a260c7a9d62e094d478b65902a1852a1b51efb67b19d1124c66508c5a962910527b0ce8f92f379d1123154508c859be91040b73ce8d9ec121fa2e4ee9478b68f26a1853b8251edd27a61fa2d57e23ab907998b284fdc08ead76df62c84c18ea48205632e91195e7292025fb0e241170ab1488caadf890,[]⟩,⟨0x0,0x22afe107527292983633f27814467ecac2722c0770f32215a015a4d7d4f0d29165f0684004558aa8cc8539c5000996349d967947b53cbe008d0fb7861dc8b05ba3cc884ec456936520c34a480281a100439c2aa334fb67140016e0d2765bd41ed4f61c62343f78c8773b640e0fa71ec650708dd6474c830c4f07d22030808a7d361c13a33f656281c2187c5d22021088a7d342d13a33f278281c210c05d06592f8c0e7fef51fa4d52f72ebda14307d,[]⟩,⟨0x0,0x14c94422000f78845d98ab11c3762ce2386d80c4470edcc5a0e1bd24741c3702228380291c206e0cc0940dc42523d1d8e0013a3b1fceaf4762176760ec709b4c1d8ffaad83b30d38ac54a97d7f8e93ead7f1d38606ba375379e7c74e91ebe8ddd16d7112aa4d336394f8706c72a6ab1d8e4c55c42152a634543a4fb32a874e01de20dd4e06ca1d39eebc83773d7e504aa7d10f0e53b549e1ca951d7c39,[]⟩,⟨0x0,0x3274b05264e8d05132a570b19c1861c82932082028994f5618cebaaa041f17d55981ac8d34500d96ae3dcac0c999092cfd832f0d03236d071967819cac0c2d4892cfcaa9f0d03085b071571b85c711eac0a9b0ed82583c81e099285913d494d87a8fb41e416a1d942864da9c7f0c652f8fe26dcda9c04ce1253841dc6847e0000001587e91e72491726142eaf781c67d8c809251c1d25921d23dda2947072e52874,[]⟩,⟨0x0,0x4b44caa4a4a66f5494afda54a182f2a2943062233a535867074a602d1eb9bd362e5737b2539526e18848a4dd05f6da9f00e63ef18434c2128f3a75a251f0ddd2320ceb2fc641a78c6a48502f63490a17308c29cdb63354b3253952600b984612305f6da9e4db63353cb59afee931f135dd27232a219a515c9c3348642178b557ee3cc7017973f2115fb8fe422e852529610e7aa52d2b6d8720926508e4105e5cfc39,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through221 : GuidesThrough true d7q0 ar3 221 :=
  nextGuides g221 through216 (by decide +kernel)
def g226 : List Guide := [⟨0x0,0xd52dc048573e5f09432c1c01216c339c251b6212e4687f69f0e47f4c1b91a1ac71c3900000009967b56989c255c9f06599c246270b3e6bc196d3173c4eccb4482899e7bf051442161e6a86fdebcd432c1c02ad2bdc40490d663247e54dbf043852e79eaa862fbed22c527fc058113a07cd02ef4469164cc7802c07fa97e685db26252c463a8e8e55feee74b306ed0e96175b240e6dccbc21a4627ff039b69084869,[]⟩,⟨0x0,0x3d29100606604a00d09a81b90a0e3cd72127ec4ee3a08e1e809455d359148000000251103e24528324fb8f80000000653ad10f270470f40194d6f6bc9cd481021314f82612235171a691529bc0488abf34a93d345ef527c8865fa3000000001a7ce1f60fc1e94882e9e961183f1e2e288989d68879661f3ccd23a6b7b5e5970f80348e9f456e96d39777d2d9f387d82d3d2c2305adfa4368a0f4b08c291f387d852,[]⟩,⟨0x0,0x30451ee2f14679dc5f01f38b0b4d35c9616c02b04a2e1322c3060af75680442e605008afa4420371325e406e2645860c97d158c190a33cee33608a3dc66a54197044db53d61b4b30c2c359666060629486cc0c519b44d148991618335f456306628cf3b8c98228f7194a8e7a8353819fc46d2a434e0c523fc1c188a33cee34608a3dc682645860d17d158c1a0a54b0c25,[]⟩,⟨0x0,0xa27acc0014f1c58000007bc4320299288640000000c80a26c01911bdc8c3a20f1e187479af0d0493a6d5a095052e5434b2699a86943597c0d2cdc2381a11bdad43a20f1aa874654b280e35427b607107134838e6cdbd81c46d8320e3a7b3ba165d8902c383ad4960509930cc0a0cad4321c6a5e5480e20f1e1871cd00f20388dee461c74cfd002cba0b2b070750ec10a1312cc214,[]⟩,⟨0x0,0x15da10943c84254e710b5ec1832b081a4a1e4574e738861ba8c19266ae886a52b69ca2d65e3873ccb6e8f24b29252a516b6c04b9e65ed6b925a5e96c26c0b5dca15c9811f89b030d968571633ea07c32adc887226c9021be3cfe552c193bd2439132e5d0df224db2960c42c384b365e068716fb2050e31d1881976134dc64900000007e980f95120591e7a1e25f65c4481662b0878,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through226 : GuidesThrough true d7q0 ar3 226 :=
  nextGuides g226 through221 (by decide +kernel)
def g231 : List Guide := [⟨0x0,0xb9423900164fb5c000a0f8340cab8b590193ab2a10ba6b3e821700000002611c3d004dc421110a1f831520b2351be42cd52e7085605b9a10a8470f401245777b02843ad0584daa5ce105a6b3e82162ab86ac265570d5848fc18a90a9ee0a92152ab86ac307a6bb680205b9a10a0470f400d422a4880a11c3d0060f705490a155c3560d,[]⟩,⟨0x0,0x11032682eb94a5f0bc3ef93a0badb02bc2f0fbe4e81a000f788b55414691f00a64a22d53c04247c1f6d3d83400000016aa866a03e0144d805aa78ff80f8a822dc1e955d5123d0000000700299288a5a0294b0307db4f63c10ebfe47ccd8af581843eddb1e07d39323e10c05f45021902809843eddb1f07db4f63e0007bc4700289b00a5a00a5a0307df2743c1096d907ccd7b7d018440c9a1e07a90083e10c8140502180be898440c9a1f07df2743e,[]⟩,⟨0x0,0x5a3e694c14cc2129817682a53054e1a4a61dae359139ba353227902f5fcac864be49b958ba6937285e97e56906583cac8a1a6c9b9605779372879a9e5641bf7b508a99046a110e9afd422b57b3a848f4093527224faea4c27af614e05623429c7704839306f24a726226e2f43e18743b67c112f5ecf8d3ff4a1f111240751aba8d4ea372cda891266b6f1225ce98e2449a1a04489,[]⟩,⟨0x0,0x1ec2ef80918ef8b0124a6726c652d7fd58c9299c9b19a7458102d96bfeac660abcb40b529a079194b60712324a681e4669d2f270b65b03891982b575c2d96bfeac6894ce4d8d25b03891a25340f23462b9aa84e2edf3509dc64dcd18924c21a3117709206e94d03c815c6650118924f08231176f9a86e94ce4d8162d32771b1fb010e36289b3f46b2d81c48c1cb5a6d1aa5340f230,[]⟩,⟨0x0,0x3dae574b21a97546b3bcc4302a0000000cd08384a359d43b58150144d8066b9a5fd2316e389a46445f6be606d5e9752c1279c2980ea1dac19aeffd1a3e29e0a38d67798860cd8738ad1f144de5c6b86c75047a6fbcfea31174f1d4607b17fa3d24e457d18ed2b08230b718ff463aa85608c2136539431cf723a51dcd3c85607b36707e8880ef0daeaa158238250e7436c39e0b86d76958411c0ffd8a1b61d87c43f1d4bc4a5d07aeb8d28b71c4d239734bfa4747cce607d28b56a9111ca9e8220a7e90a4447cce6088,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through231 : GuidesThrough true d7q0 ar3 231 :=
  nextGuides g231 through226 (by decide +kernel)
def g235 : List Guide := [⟨0x0,0x329920cc861d001991b834ba4b39fc8f49635b8340fc404bb8244c74ad92ea7d99fe8987480a8e8d8b347238bf7e17363cce080907ce082cd8f577640f1d1adb5423a35b80396c90bf1202d4aa321462325642ba1aa60386c8fc791ed91f949d5930a2e42a7d994e8987486ace8d8b34ca38bf7f35363cce096907ce0ca4d8f577900f1d1adc0423a35b6a396c90c1d202d4b3221462337442ba1aa4a386c8fca51ed91f8f1d5930b4c42b1ce6b4a1,[]⟩,⟨0x0,0x18252dcc87911be0680513603a00000002f3b44070340000001d005136017c3c0dda4c31b9fb0f43806ce984c1d48c3d0fe8f7a612a1bfccf451ae499e8a5d7291eb75d526776f0fc28f6daeb999ddb72baa3d8000000a390829112edb0a84a459e42071f0e54fec6931ed3f4f4cc97538f881e21634985433a7a6e011f07ad3ecc71edcb612e3da663032a70000001281ee8039759f1a7e1e0e58dde694dd4ba4f6cd038f0f082010f34a647f127b34bc6a46acf83c48d5382b793da6630327b,[]⟩,⟨0x0,0x45be6e2634bb8368e48abffd1ca2d1ae131a5f72d4724596228e4d1c57f98085b3ad3bc5a22de6a23209f8f6426d8e9de2de9ff3511fc97c7b89ff314c443c13a1de2724353111e3f087768e2a48c09197c9a507ed2445137d34d06a2040b385085615515524238a2ab8c6ef06a21194385084f50d155234afa2a80000009868d55112e9b3f1c28c028e971c814574e3968e39c0c042d475aae2d4d273545c4b6e6a4908e28ea8561551d5234afa3aa13d43475,[]⟩,⟨0x0,0x10fd244798af48acd4b6a6ff1a5a00be927899d5cc5355b7a14dd2c538e868a14a023c0ee4c5a0618f8140df2376d89e97b1cb7383b6e9768c2819764c2bdfada8c8863fd72e215b7d26c58c5cb45a3cce391517bf5b5358d486d26d7cd14a41ac965c79c545f06d39aedc4964d760586900b7b1ad9c4fe4d382911bb3c0745a66fa51ceae4d5160a14a022c378d19458654e3e07e7f9c89a2176e24b36813bd0e70051174038c7b58495d62b65f48ab7e4967f,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through235 : GuidesThrough true d7q0 ar3 235 :=
  nextGuides g235 through231 (by decide +kernel)
def g239 : List Guide := [⟨0x0,0xcb07003f00000007e64325214062e1242811d8f265a0a5104cb5305c2a2b09e01b325870fc664b8116650a8cf6b0a1506583801680000002d6f84c214654116e920429f5d240000000521960e00a4ce95ef1765f271c31bf347386334fa7a8b89cb6b51719b15eb2e992b1704618f54e08c63e7788c8624b7119065c854911960e00a2000000146435b572e3bbafae5c12d33a01efbf9389e25d75f13c4b7c712602b91ea42824621485063d538263f9e4fe64,[]⟩,⟨0x0,0xf8453c153ec1bf82a3ee9df054fcb81e0a87301c54bae1950a978debca4ec9042c49d9f9703c351f74ef86a90e1c24ec962eb49d9f60dfc351f08a786a7c4e078ee79b7af1ddf8d52e3b9f618dc775da3a38ee3c62e71dd75b5fe3b8efda7c774611f34c117b8b6981fb4fc431bf4ee686378884a8c4f0a44d188915d9253bb691e4a78dfa49cec905fc39d854e1c53cc08a14a7990f041cec964bb39d85c7ed53cc17db6a79,[]⟩,⟨0x0,0x24691c01ea5ed0403d91da9407a9820580f5a38c464b880800c978a10110f6627a021edc20f1e3d155cafc7a89d9ed0f6620dba1edc1368e3d15419dc7a8a11088f6627bf11ee276b923d9883ea47b96a70294488585528a22e7aa3517f36d46a1010018e2d1c6231c62649ea35185fb546a0fd9dd8e2d159db1c63a31032ea460ec65d07d5261469b3f1c28c3f677656880800cad8e8b494ba9181c2974b196aa311617c346210762c8f6d292791ec4975c23db5984047b,[]⟩,⟨0x0,0xe35052637965340ec3f6cdc1a6177d02231b642ae381fadba8d30b27af118cb7ecd1c497e2b4323c7cb3d2ef1d6c61da495076191cbd90e9732e674ca29ae7c20bc9814720f8e610c0771e2c16098a598e29847941a83b82847aa4f0048829269d80481a4194e69278000000934ee7c78d31949c90d077eefc2629fb1ba611cc1208ef178b200d110f137391db09527273a32194c6b733d8a5d150385319733a62900488291a7938ae9c8000000468fbd3e875,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through239 : GuidesThrough true d7q0 ar3 239 :=
  nextGuides g239 through235 (by decide +kernel)
def g243 : List Guide := [⟨0x0,0x6af679ce12311a41a5e3c134384aab9de697ff3140b714432093c243054449979dc28e90cad70e5178f7f234e02f7a5345e3dfc7557c03c5211bd168a2e0b0c5942c5df92c8b36a079110685e4923150b2b7481a179248e94a1d60e4c1390c24228864145c5dbeae8582db7711a8c373d29a0b6ddc3ac16d2348b69718dcf6356bc21dc52eb0918c73b8764f8fbc0509f1c412ca84cbcee14fa76201e92741b8c5187f2c5aa20cbcee1462ac9cf290342f2493ea52cb2a49c151a1464af8566b611fac7d3f2e67052d857cff64f9b4860a7b,[]⟩,⟨0x0,0x14872020a2f260a3cdee9db3bb56d0988f0000001203dfc0a1edfb918b480024414901ef7408f6fe59caa40e34301462930dac1b1f6ff6518a07c06a3cdd99693bb4cf7308f1cc2180eea3e6fd040d88a5f3b8f341eeb2391942d18a4175406c7ee1e3460d54a0c1b5179305206bb8a8231ab68574b8fc12a692699ee8d2e3ee1dba48d770e249281f01a9035caed11838e4529ecd72b46491a053481b1c7b71518d5b426240e38c7b4928bca5e9738d1b7d24a07c3da5c71edba490e350528c699ee61206ba60d1ec71a81e490fb0104b2,[]⟩,⟨0x0,0x22af4de8e918139118ecc07f9ec80028d3ba4847148e952a8b118bb63b69d098be012dca7a3388d06768689edb4b8d22c2976f545cbecb886f9181390c691a57d23c61067945c8dbae86f094e6c92329e8ce2412edb4f478b9da188b70a9f21161c457122e5f65c44684b37f44f8ed2530df2a551618e1a6e373a056ca385b94f4670df2c9a27215929d4549ac3f4928516facf11e30fa5e23e481e4942a5db69e75094e6c9531c3dcc2a65f65c448032c1c09148d2be8eacab3dbaa41960e054c84a6d0b2,[]⟩,⟨0x0,0x27b2f82684248338b2cfa25193d225b022ccbc8880303a72f7cb8a354b4108b7a0f12e480e4d830530d2a88470b1a796c07080624ada42e24f42473c0b2cfa06293c07fd5a2d89e4a225b0822ed09293b7311390e2c0f23a12419c4e489896c8e0761fe811225b022722f884833488df700c851b6c035225b022a0ebb7e2524a186781a1cde44949091cf02a06952525242473c09c89e7780cd0330a8031a86c84151d3ee94a48198541752237dc2eab1ed8434,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through243 : GuidesThrough true d7q0 ar3 243 :=
  nextGuides g243 through239 (by decide +kernel)
def g248 : List Guide := [⟨0x0,0x2d70414897c268409d1e37849ea421e413534baca68989435a49c2e65878e6465d961a4ab2f6c7417328cd3b21012b12e53d57a478c42d46798f564850609bbf49e1d88c7944ca7a3389097d973d1f22c2519d254bec31a0b753ee798ef94f896308e2c0e46102224ea5db69e758cd1ef110ec147a2596fbcb944cbecb88909056c8d0672eba21e1234afa3aade5a6896838d515112c9a272146212c5499aa4646ad,[]⟩,⟨0x0,0x78d42ed5a4c5dd70d14445fe3a81d52208c4b67ab868a14ae82312d83913a2912a2e8893d5f943a4c50489d00d0b474428625a2744a6c871108a823e27116fc354e81e4c22744c4d6953a2673a62216428b956a4727f67582382006884f688a314b0cf15693176963496cb3e55b0252d80d12d9e4b1a22f7836753f854c5188a112c9d00096b14e01b110e9d1fcfd64e90411811d10a6389442ab89841d350d908e87f45d4a2143ebc41a2469c928c5111430ea0730c82313fb0f41a2849ca08c45dd9a518e39cd9a211895244e805498688,[]⟩,⟨0x0,0x40b5b940a8e269208a000f788fc001ef12585288264216c1afc871c3db09140000001f80000004b0b02f28842d35f910de83c9731948bbf6175b6813c5f2f467a2b5e83c96310003de2485ae6424940000001216c339c250bfb0924188dce50c0e966f11105fd925230890d044980299088ef42db998cbdddfc05adcaca6331e3f5005ec08dff18620abf1303a5d9de441772c608c213c3f92600c53323bd0792c632f6fcf416b6dde50cc757bfd17afca91661,[]⟩,⟨0x0,0x283b3964b02c1bd88e66484fa0877ecd04329587e076457c3d85ab0ce0e94c7d9e504ea8141f04b1dbe4d9003f69a79b80ea5d11b80000008636d8cd5260ac87d1a543e37d419d65f8c83048a0510a05ec692140a6c67400d7f7628d1f135dd260c099a14cdb63354b27993b6471e3173cec9efb21a0c1227a642c17db6a791f13794f2102cb1a3e422a9d44af5ffbc9d1f135dd2cd886c4a08712edc4684563f837,[]⟩,⟨0x0,0x124b6892b9fc20806f42d56a4ae8bb8901bc00000038832c1c071048df58980d1cb828000d890500c112c68b37db70d16b793b2a192c85f945343d24a8644c9465140cb0701f1221d2e2fa2570a26e4b064c4dcf13a1795e1535ef2ba2fd53a7c13736490c6658f921921ddee48210fa1c9090cf365460058f21b81a12c43712beb3e980b1c518c0895bf224400d4b248c908642a25f12251165602d222daf0a544592549888b,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through248 : GuidesThrough true d7q0 ar3 248 :=
  nextGuides g248 through243 (by decide +kernel)
def g253 : List Guide := [⟨0x0,0x15ebbf522a491cc25c5156c548a8596c097248766e1fc5e2b1c3f141dacc9a67ad89935dd42bd4cac0b3985f51be3b0bebd03d612c497d2c2d35992d84b1f0fbb0b410711612007814c2424a48b84e42f0df09c90087e13906b01c27392df4e7c0bbc184640ac7c08c9d82a973e05cd3842705423884e83c267199dc7dde3029cbebc605de3c60a2605e67931aa50d8289e6fd1e4c,[]⟩,⟨0x0,0xfd7ca91b0fd3092365f85da874e51d050e8ede7ca2d0de06d45a064e9607e477f611411703181f9b642c4505f84e3074e51b160e8ee1a102d0de6b605a064d9e87e477d7214116ff3a1f9b63b085003804a5388b818c1440e4e814e22dfe745122e5e6c746bdd1d8e916ff3a2903274b02d064d9e8a48b818c0b5170318290326cf42d064e960a48b7f9d0b55e3630324b7fde064,[]⟩,⟨0x0,0x87fee9063c43bce592f53a347ed213a613547542b203ae0e4a597c626c484ed9f6191ddd0a872a3c43bce4e51da34c18d014f28c1e21de72a3d94590433ae2fe808c370b10fda029f026bb9e5b4060306058c495fd9e90cba24b4293ba150e662e49a44b65f7dd18fda4274126b4053e0405de6ff4b6d213a0911e0701419b4053ca0461ed7cc7ed014f29357d900f09bec9fb85c774f990b65c1b6804d8857951f34053ca31,[]⟩,⟨0x0,0x8a88b3c0850c475801d3d96f02105adc2096e9cf7800fbae2f00229617302144948e002852c8412e98c09811f69ed703470f958096e6d95c0c353a5d818a684c1020d338820429d74ec0c34d9af818a77485020d5180a047dd80cc0d1cac8d024a69bdf03374ef660693328b01451252381ca188eb03beeb8bc0720eae4c14dd39ef01e4da69a04472b234081a65370030f9cf08064cca2c04470f95808,[]⟩,⟨0x0,0x5f8ea65c58f7cd48a7f8c6706496bbab23be134204e3fbf52c8d2cbe6b95452061b3c13c771c4989435a49c91f34b1d59e94b9232135a4c7558f6d5c8a9774e214128f2af2c12efa0e5b0cd2d38d0257cdaa8a402e512a97328e6150a5d998b49479579bc9dff7e144beee8669981058caa970df21c25f7365348864b4c7b70cb8a8d4e183bf1a9234afa3aa8fd1ac4e0a4b569212f53379d0a0c1ec1cc81e90e1d,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through253 : GuidesThrough true d7q0 ar3 253 :=
  nextGuides g253 through248 (by decide +kernel)
def g258 : List Guide := [⟨0x0,0x2058e8f08b6a08f238668e594deedfdc615dff86d925b3406b24b75c8794df0bb53d9b0610a5f2dbac2e4e5e67f9dd148028ace96ca28bcf45bafb05c5479f8db8f2f63b289683a23ba44ba3e1084b76085fcf279c1b3275b37c443a2bab4a47566b7ebc3ac4ca4a2345cc60e1d366f8887067f9dd0aacd1cb29613a63f437ba3e1087085da9f0d8f6de18a5a05b84037931179c71,[]⟩,⟨0x0,0x179654d29df9129a4daa97534c23138a6904ed6d1106090822207fa78442a6c638c690c2dca062d7244f27484990a42c18702c696b6a1510ad202f72422ec22e48131a03c9d3bd3c08f6a1594a214df9d08349ca1ac0858501da920de678b8c40b47d8349d3bf088550f9ae53a81cdfca743387ea4802b95f869804ea00d2d0d1781a41169f6440eac5186924ec25910a10b629ecef2fa53d8cc71c47b1986614f6d651529ee3a70bc48181c7208829083f93b1802aea741378404429b267890,[]⟩,⟨0x0,0xfa4ebc381d2fa4a4920fe69492e53e4e1b4135d3635b931114830171a9502d4c4969c0175648202c305966c26eb140dc0877111c536eb664dc1637b48c03e2969186070991e95ceb963611d3b28717804ce8da35b48b26d4104460991e70b2a45f8491436422d99a160131794688fa3808d3a6edd4924edf871b88437f524a86d53a6b23be82548d5584f8f4b71d563d16e3aac771f0de08f6bdd01a2bd45e9c53d9b59f4e8c1d5309d1900a7fd234cbdf3b1eaa3a2a08d,[]⟩,⟨0x0,0xe4148a6f02d9e94d265dce19be0b1cc1349b3f10a882c8c8dd102245ec1b48c0c5942050080c5236fd8791529616014a1bb94a369cbd47e8400000011400000021877ecd04289442ce4e39165611cdb525193a245d74571b7ec3c861c44d1cc668537c98d7d44e2471f533ae8a198ef94950d1ba821e2f4790239af5cf24a248ec388e98f1dfa281227a6438f86f047b3947a091c3980e323909ea1a47bc18a389d2c96015106d0b4ba20dbf61e4e03a11788f,[]⟩,⟨0x0,0xd16eb124fe486023ac231064695a32480eb09b1d839f412d92220fdf005f125f4b084aeecfd10e4876dd25b16bdc84a921db74912aeb360fd5c212e1fc90ecdc4b62a350c95243b37121d44820308ff723a2f630b5c066a0ff6d82e48766e1fbf7a67e45921e41086b801e9ac6567798512e007a68655a071050d6df648515b3dca20a58b09663726c3acc60d1080124fe455f23ac0aae646,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through258 : GuidesThrough true d7q0 ar3 258 :=
  nextGuides g258 through253 (by decide +kernel)
def g263 : List Guide := [⟨0x0,0x7f08201bdc94f5f2ca2ee2406f45108a436fa18e4910fe104038b36a6e48d7253d7c94be98fe928fe74cd42c926ab2489719058ad2c30ad21dc94f5f412fa63fa590000000de9845401be5860f64185918b06e5885329071783d21b9549533442fa63fa3e0000000e2bd9bf711000219d4205b649272584e1750ebe98fea095661db242a92a66567bf0024d92e320b221c94f5f1f18da9968d8bde398e4000000230fe10404649099ae77,[]⟩,⟨0x0,0x10fed3e12e1f1be02f3690910545c2489c5b0a9239160f7314d1680000004b6ee2128b10fb082151b4ca9c2f1eeb5d4191cd8cd4010fb08215e1aa82c19ba36e38ae5b0ce703314b3cc955e85b7d2aa6b3bc0336d21220af0f8df0194fa6e1c36382000c675b1e6307e798c590fc6ccb89363699538653953e10ce9845401aa1f5d8b2736947ba4e,[]⟩,⟨0x0,0x16d33624558ffc408aa8835419d7d21262f23f454e198f9a13ca2264bc815d82764f2b9cd02ee4b826421ca2b22d8c9617d44d22f2d197ea45466d1645aebdeb3959979281361bc5eee535430b34acc11a8c139825777271d71870535be38e0ce61db309160a8cdd0cb2f62e25360952053ce739cb960e5173e25c07ce2c2d,[]⟩,⟨0x0,0x709898c26c401911581961d2280bd52d45383c32b484000000139dbe16209c0dce3e564faa3f0cb0bcba399d86e3b5338000000136a715c4aa7f60c195800000028321150e423748dc4a60cb0e91381961d209aede9bc55460f448acbb3c79941dbe16228384c4c6506dc4c1c5ae045ed0b5c26263273b7c2c44e,[]⟩,⟨0x0,0x27a93086e5320e90dd03d5129cc721fa52a07a46887985b9114e640ace29504236a43c9967b9e603613998dc73c4431b8c358454c8f8f388572d13b90aed13aeb1cca2a36a3c8191aa4546c6bfd8e653db651e41bc7722a261744460176259d320b702215c4eb5642b9a0a25e0f308b29cf82e7fff1f23da89733c712a6e6731d1f84fc307512170d726603c27951dc7816f5b10b87330401e14be30e3c07a468897,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through263 : GuidesThrough true d7q0 ar3 263 :=
  nextGuides g263 through258 (by decide +kernel)
def g268 : List Guide := [⟨0x0,0x21cd5247c64a0ee8cc9079b31e49309e22993f79b279853bcb093044beea0e1463564311189268624cc02d0a90a05f1e4930dc02993f71f679853ad389304729aa0e145f7843111816a8624cb0b50a5110628e5761ed13c90a90ac8d5da1cecf242cad72362d0a971c93f79b27c1fb884c92756627a350e6a923c8f99a60831fb78d492758cd3a350e66b43c8f9c8c8838b27a50c92e35d6a9c60d9ca5380b0674ac,[]⟩,⟨0x0,0x32235d0018b9ce200205238a27873a44f20a6b7b5e541e2debc829d6887950ab368c0990f5dd8134eb443cccedea330fcab87c21fb70998c3f22000887e9d5ccca788e453926b7d9fa24d224c7649adcde38935bb73010611c10aa0c541c894800f4a441754b5ec520275a3109e014de4ca8d101481040a4af32a34e2be0410292bcc4c9f456e96d39777d2dbb7c00a136e16194269d68878980e54db2d81282f65b,[]⟩,⟨0x0,0x5b7bb1009b4c0220100023213c0cbfe897949f0472f0003de25e4c23d9cbc0013dca781960e02f2941e345e0000000bc98571d17930ae2e0da941e1c1b0002320360cb4d406e49a5804ec6089409d00000013c0cc44c97949f03b2f0004f725e4c23d6cbca791798481e7829092a6db3cb04e832f96118224b248001ef14f032d3505e5283c38bc00046417930ae2e2f29e3d1e12079f26424a83667ac1370bef58460894092,[]⟩,⟨0x0,0x23ae59278470f40504eb5fe53c00135c93c000000281820f001047191002011c3d013c23ae592827562809e00000009e00135c94023ab5a278474fd0504eb53e93c0011dd13c002048282a86bb425000000024e1e83d2c53fa9b34c43e5a74b157c7b20c6fe3bb418c23a7e82784756b4504eb46213c00102413c0023ba282a871b225000812024e1ea5c2c53b75b64c43e62f0b1,[]⟩,⟨0x0,0x123c9a133316230e7c39bce0130406b1caa9437ecb3e01af6f0987211e214050bf241ce0850633f36f09ee8b206bb5114ed6c27281dfaa572bb124a58868392a410c1fbb859ac07718c45196eaa8732d982251ebbc0c39f9c8484350142fe067382141b8fcdbc30aa2c81aec9453b5b212a077eaabcaec4932521a0e4bae4307eee006b01dc6051465bb079ccb6607e47aef03247e688f93144404bb8245f624a8512bc47387e,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through268 : GuidesThrough true d7q0 ar3 268 :=
  nextGuides g268 through263 (by decide +kernel)
def g273 : List Guide := [⟨0x0,0x9acdf9003831d161927e8de8329847eb279c582fa2996e5796536e6f3809a42000c93530ad504f30dc76a6711cf7a0ce432c7a8fdbd4b381fa9e3b621208e1e8024114a549b20be3222b1fd8306560000000a0aa0d3c95c4717081fa6b3e825e0658748a8028ba48995f1a0b2abf8e712584d6f344a0c37d4c8fc1e9b802ba75a21e540008120bc9856a8098517c8e2a9a0c3c058,[]⟩,⟨0x0,0x2031ce9321a524d26467665a4cc9451609a72d114134d8f1b826908af234cb0f270699819df8d3240a1d526435210a4c8cfc5949944f7b5532c9619aa6611a7954cb9ded5a23974544934ef1859269c4cfd24d49b1bfa9a73aa67534daa45ea6884aafc4c87110b8991ad28713286451ba658b6e974cc14a5ee9906888f047232acbad1fa32f75a459e96eb4,[]⟩,⟨0x0,0x2427b392048bbaf24020291b0a21a675b10c6743971f9080d58510e0c3d8863552eb8fc4c1226274c2059e4412ce6589d30151f910b18127273f67d1c442c2a25c9cfd32ff11195f95013ca96ba699003860c2600047984e46c4ba4f4c0547e319840b3c624d53f790c1bc4c328804c00a3f27828bc860f938194405c2451fa60f89a277bb8f4932337dbe84c6622ed09c1234a860,[]⟩,⟨0x0,0x53c716000001ef10c9f56cae190000000320289b0064a299bd08883c7861c6a823f8347d593c0651d43790c13acc44084f0f230347d5b6286543597c0d2cdc2381a307df04289fb644068fab2e60ca1420d82118e85dc1e7c6bb6020c614d00023cb24e21738161430b8885587075a92c0a18c323a11732fd5410f64fa205150a6bb0e1312cc214,[]⟩,⟨0x0,0x41f7bc35baedca25691ec10d0024ca661addf0b612b48daf6680003624100000000201307e7e1448d969e2e1fb430d34fd8abca04b35b145c89c2a945e588585832fd1e74a04b6bd545c8a2ef145e58bba9832fd8abc85976cf983729343ce805f0c464bcbd18ec1b948c957402f6b1125e52c40a874b79508264c36f7c3e2f8615a075ed60740efd1a5f9d1fb0d4f3a001b120710000000e2b801ef24549a1e7490e3488097,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through273 : GuidesThrough true d7q0 ar3 273 :=
  nextGuides g273 through268 (by decide +kernel)
def g278 : List Guide := [⟨0x0,0x8023e41b4eb75b936af5d5da44643bc1d06545dbda050343df0c92819b4305ee80d4ecc5dc6ca1cb7d39a410000000830c0734092166c901592c50a23d133c7d2820b364550e7287fe8655ceb973b3942934305f849110213e31720d8bbcb72b2dfe0864949992c906bf2cc614d17d30716a2fa60e442a4554ca6424e788b4b8b3804113542f44a2d789c87c98b1881e8a1bdfb1f17167004a27b59814c845a1c8f42cd92044197be763d,[]⟩,⟨0x0,0x8b84c721e3526ac1fc36570e6d72b45ac32524a540e16d79c03882c806c2d7265764b253b5a5178b24fef42362f08e5f75463f900f155cf1221568a4001669a02456d8ebf088a1289e9fc7f50aa19b6ac4d6441365434dc20108a9f249043f2228d1d2e457603d5816dab1358bde2a7c00408c07408755ddce0dcf153e01d013a6d036b9f37e47078a9f014d270bee8a062cf474449b4e643c,[]⟩,⟨0x0,0x31c9bf3e0aaa2be7c19689c516bc40a39206ab5d145b0f76ce48000000108ba41f3208051360422dee10c820144d8052bb836ba4cd73e753e3ecb6a48b5c7cddd26733c4a9f1fb6eb2458bcfc167c768a2216a5168981f1359de05180a26c0a3637d235447549279f17706d74b25829b28f49c05e51e037dc222401e82444a6290006e4d96d80dc44d6c60a9df1b1e47bdcaa7c8f,[]⟩,⟨0x0,0x170d6321a9868cf09e89d21ad46624baca1214670736affdf94a45f8471d06d4bbb0a2640c89429b042ab2846fa1638f26264cfa1214632936b000dfca45f8569506d4b016a2640cc7229b048f3e846fa06c0f2dda4c58d561e0c81db7d03607c86b9861128e8cbc9b50132c844b9860dc4986bf531128e8acd9b50149fc44b985920499071bd50b03cb4ba2641c31742c0f5b968931352ed46df42c7259e3dcb3323107dac91,[]⟩,⟨0x0,0x20d5cd6210470f4050849c0d884000000140ab3a6a0690f65940d1ce9508983c676c10c73bb7821a73251e472ae9ac8a49f52f791c881f12290f282a0bc912e424983a16f82f23fa5a926373b6c2304b457c01b22cf0d90cfdc6434ac8115764308e9fa0bed4ce19935a488d326a6b7c509e3e2aae05211c3d0036459a3d2183302505d9021b74869f456e96d39777d2dbb7c51c346e16bb868ddbc3d0a41ef0df23833bafe47,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through278 : GuidesThrough true d7q0 ar3 278 :=
  nextGuides g278 through273 (by decide +kernel)
def g283 : List Guide := [⟨0x0,0x1e56fd81710052740c1fdd52cbf13caf11651943372d1677f6e514c9b180c0132b7c118810a9422b05da305181b08189b13c9021651947152d167872a514ca7a98c0132d6b118813cda22b063ebc5181bd1309a8004cb09c8026482db819c5e61200a898b6e0803a985bb4d691aaffd0da162013714bf1140c8138810a8922b08fe385181e5a5c9b113ed9138813ccf22b0998e85181eb72c9a0001ef1816d4a293329e8e384c,[]⟩,⟨0x0,0x197fd12f24b0108680007bc4bc860fd21a01960e027c6d61f25200000009f2808ec94a332e480e032c1c09a497dde88a864b4d115cdb0b62607df424971c6ef492e00000006c1960e00d83c51203a732d26cecd9a9dd9d907e7e94c876d3f84a1b8aef0940cb0702798c07883ac15d7d07555df3ecd49f0e0d9a9b02a483ec934aec800658380d318224b20000000034832c1c01606604a050303810154df54802ac9388ce92,[]⟩,⟨0x0,0x197fd1328003de2658d0bc19320cc094140002048281387df84c5dc0b148c74d4109d1a9c4852316dccc2740658381345b7330820e9a8210424289d62c2cf99892673541124d04e70b4c84490784e0239d709c00102409d1f5e933c20bfb667855df3ecd49f0e0d9a90b43a63e944e6f8650658380d244894e19400000034a432b44666e8d43430303810154df54802ac5ff948aa,[]⟩,⟨0x0,0x3680a26c06d19689c5127c6a979486ab5d144a38b99e527edbac946c9c0be2182e2ede413f4a2f052639b8710c28db3f209f53e182947f52329a1aad745472dfee19b661112336b2a6fdc9a68c83154a11e52aa19f65b5244b64b5caa507adbd50cfdb75922641227f488000000958fc069d2879749a2452c14d947a4e02f28f633eb0cfac8dc87a198ca5af432e94254865be37290c516ad51f5df1b1e47bdcaa7c8f,[]⟩,⟨0x0,0xf2237c0d085d3aa843b44070341eeb3aa1258609d2faa86d82825e2051c90a791b0a0987bb672421f385a8342a233507304fd526805136014aa865c48222f0e8cda44f44c26d4f1f824110d60866d21354e1366592f8a55db8c524a40149c0940144d8146ba41bc269920773248e54fec1a5d21d5d04c67a0992481e2160d2dee7ee825d239e8485437f4214a35c884295298d66c290e42cd844d6c60a944df38462f968b08c,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through283 : GuidesThrough true d7q0 ar3 283 :=
  nextGuides g283 through278 (by decide +kernel)
def g288 : List Guide := [⟨0x0,0x15c5ee9252d732124a19689c4a27a93841c86ab5d128a08c25072640a1b934214fae920d8ea873b217b9f4460f62ff4907412539d910f05a23188537e9a19689c45295faf61b526e28c3695035e07728c1e40ee9acef02540513604a95035e07d4b05364ea9380bc9d465a2711540a3544768001d08ecc81247269a51ab5251b2cb8e7610ddea50ada2a6a928e89fe73b07cc892858681e91348524588ad2c335d34a4e3ffa69,[]⟩,⟨0x0,0x550c4440e9d681881c197fd12f0003de25e0658380bc000000179cb3e2642b63ba8c8529eb62c0e47265581c84068c4d072b82a811b07755024212bea683b69fc408dc57788172cf4f50ad8ee2ea140000004d13b0cba5e2996b81024212be9788cfa00408003de21692906693718705d26e304496490003de29a2759db0bc533d00a0484068c2f11a32428121095f42ce619f826db2d3104dc608a1c92,[]⟩,⟨0x0,0x2679189044041c120926510741219e04e82315c75cf87c19cb9f034cb8b3e0cf1a967c9324d95464f6b3028c9a3f3543101bcaa864994239048677d72086404e33e1c5d2867c499423856a5a25026019ff9351933c7d282482ffa90c404184a09075f0a43133c7d22b5438f90f89bc1821f260dbde51a5eb4d0982d66b1526742e42a4cb9d5a0499d92ec093,[]⟩,⟨0x0,0x7876c601cf88a9c03930a9712d1dd29a44f4d6f344b474c0b913d308a802d1dd675e4f4d67780b474d02793c9523363117155ac62766939d2aee3645254ee94d22f9dd29a4502b1a3649a65849e96ce981722814eaaf24d3407274b6ea83608583eefc51489736a66116b55ccc27759d797ceeb3af281590fe04d32ca090b674d027940a77490269a077085b753a0302c1f876e0a4498d62308b18f0461,[]⟩,⟨0x0,0x72b94e1023a4d45a05f8e0dd409a098e4817ec55e5026814d2205ca102c171a0431c2e72b09a9023efc19a05ca843017196af502e802cf300e3552ba000d04c720db62c264078cbd2488b23fcde2022e98dc40263591480004882900a293a7115308a80400000000804ee9b608a9adb8402e36abe622c91211c808bcbeb90118508202c186662474c2148c8e570904ce52297272c531ac8a4ea22189272,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through288 : GuidesThrough true d7q0 ar3 288 :=
  nextGuides g288 through283 (by decide +kernel)
def g293 : List Guide := [⟨0x0,0x49506b01c02f5888259cba1452001b8dc478c3c148932ffbe89195c49632206c51b64570b5d0094fea57c921fd7cc621ca56bf4427f52be496fea57c8fd9c9c0b52001b31a478c387e0932fd8231195c8604223b565483345bd1e4169b9b19a88fdca011786c4fd24570b031c94fea540121fd4b9e21ca656a6427f52a0096fea5400fdda9ca419a2d3b700b4dbe649447ef1ea0bd5384ee312beb99c62,[]⟩,⟨0x0,0x29928800001ef10c80000001910713483a4a922485c79cdfc0494f5b16075052e5434b2699a86943597c0d2cdc2381a28d930c2e9fb64407dd208e10d148eaa60e30434840c7d688c865ccf5ef0d4afb1e0157364278363cfafe84c9930cc0a3a547201a29251a81c607718018fab2780cb9b213c1a95cfa142ae67af786c79d75c099312cc214,[]⟩,⟨0x0,0x42e1d3c8629777412c5d83f2213f893080a02c35dcc686336710c52eb0925a44d43042557151cbe1620841121a6e3722a5033764934d5fac892d9d1982c8d15ad149d094d0618e1ec245e297774120880f7b252170f900e039ac78c6297584920870b1b254b66ff80b2346b1452aaf58d17c2c3d292206f688461739e7c88a2efcf51258cfa6f179a6b92c44,[]⟩,⟨0x0,0xacb1b12b977d7a25774e5440f901e306a1c303cf7410c97666787facab50e29e24ba085fa7d33c420072e8a91f62dd140fa8e1aa99ee8f0450dcbce087578f01540cceac8228694b1043b03874aa08faef4922c82e91a542619cb549e042d291456b2a1149273642292e071847a51e7708f11588252cfd29cc2817324f03c2f4e368937d500e140b708c81e189abd449bec3ca4aa17e9f50f8ba390b259939c9e2bb1d127c57,[]⟩,⟨0x0,0xf8abcf22126509e444c2a5c484cb1678908d007a72c8d5084e597086570a2ae4aee14468b8632399c77c6471fb2008c0867c08134a77490269d29baa4a20f295494edba8a14575f1942899fdff45d7d2d0fc9ec7985f93dddbb75229e71f129e5e0dfd48aed3b7896d74f3712dbdf78c415628e3882aa28bce9f1cd0f601b19e67084e1a6c0109ce9d96789d6e2f4f13a8105fa38,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through293 : GuidesThrough true d7q0 ar3 293 :=
  nextGuides g293 through288 (by decide +kernel)
def g298 : List Guide := [⟨0x0,0x5b87f9086345d0a10de9dc23433f1b848433bdd68d0c79bb2a10dcfd5043090a2228612cb20ac8d0a9ded919f3137105a49f836463b6b684171fc3fd9190b2db222ca88104450b0f4a412a1471c8264868a2229feaba445003624086a4f5b010e5f63e021a2ca220430cfd4015acb34582b4808f8c24b9344b8498da0bb866867e7612522bb8e19cbd0ab849,[]⟩,⟨0x0,0x1230bfe512ab9b7ca2e1dfd2119dd2084232b9172a7650caad4ec8f70451d5057faa3aabac4804c203f4e132e744b526a48e16b4d1215a00516d4b1a0425506f0145ce8d4810955cdbe2956eca58eca128db1d8aa0de014b6760cc4673445188ce746a41a5b52c6834b952c5c230c44f6c98aff6df03d1edd8a4d0013e449927c5234ee42d9d69dc85b3ad3ea3dc2d0694160220d326cc0908de7d6f43ac35316875,[]⟩,⟨0x0,0xa26c048000000090938fc7a78aaea94241ea4e10723c8acb4ec52eb9a121046128391da2f9a76227a28d5496197793d0bdcfa2324e3f1e4f443c1688c6214dfa680513601c15417d0a8293e2215054b9e41dca460683b9db8bb44c7fcf5189855754a254a973c83e8652b0c721587498e432d1388a915c6b846a4a01b08d49c7e3d34649e8f93d14ee344681e7996a8310a6fc9e92142a23432c46b5408abe3aaa297d8685455754a0e10c5d2d23222e11a46,[]⟩,⟨0x0,0x176cffb370781500737724ff490bd191d9b843a79039bbfec7a4877fd8f4e8ee49fe9d163bd631a987635c5f570a39cbe0000001e5dc93fd043c31fbc484f9ee64e6006c481e5dff63d043c16e9c485077764e6a987d39ad5aacb735b52a294284c8161cd698967b9adfb15790b3dfe3605657405dccaf9a9f81595c28e732a632246704c2e24ce0ea55628e0c36f033e2b851ce1957405dc320cfbd91817003de48800000097,[]⟩,⟨0x0,0xcac7d401cd7d844d06f189cd69c03fa2b8e6f3804c1035d928a0a0eecd12c0abe2989380786421d3021c76544a81516aa0721a102bfa6b45902dfea873c577e0e6b633b61ed8af668459d532f07355cb11d191df08d934eb739a3b04b1da26b5113744da03b8c6228cb755439a37c810902ce5c793e40b7faa28cd62234383976167093680410e1aa3961b5813628400436d9c8952212b0e065bb079cd1be3fd483df78ee9058c08dcc4404bb2a456336f13d836af3a8a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through298 : GuidesThrough true d7q0 ar3 298 :=
  nextGuides g298 through293 (by decide +kernel)
def g303 : List Guide := [⟨0x0,0x1f6c4b90e36ab5768006da7c0bced7befa721ada5d4027948187f88b99c11e409d6413c1bb7482f4bf30388f7dd56d100157f9f13e4fc9bc4e1727eee7f0e8e578bc12340813e1f60ab403fae46c7f689d758e6daab6e8708a02c42f048fe885e1d6d6f4bc4c9eae978a31d06473e48492800e8ed08bcfb644ba021a4d404000073629797120e5003151531fc993e1827a5046a873254a6652e971b771ce09148c398a93a368e,[]⟩,⟨0x0,0x74dde8273cec79e4e4b81ad4f9168e7d9e205b46e2b9b7d148bb6913998f10dba82aed233a8f3b4839fc45782f68b1172d36daa3822ca795140b4b0e4e1b979c1149f5a06a8199d590450d29620866070e94f1105db8a2c08ede2472a6a2008f026eb5d20fd29cc280429a703c22b59508a17ebe7d452ab8a422924e6c843483f4844e192eccd1f2da11d24214abd247a0b68349c6f9954d1eaf8b2c1b9a81a6349ae6cd726e,[]⟩,⟨0x0,0x20d5c721692665a43f7dbf5648e3667b390d5ee2562d3aa6cb85071ed4708706ae390fe196563181f9fe225c7db79a48e36583b90dc7962c21badc7f4461b32e24863c35e39720d5c042938f627c434c2ab4cb906ae020b46e888c281f16ca42d1c99f588e4999690b6236f59191f16ca452693feec8ceab3128c87263f823adf876a303b1dbb4b4d7ca9197000b9a2261dae7700d83571c8a27d01732704793ae06c28ebfa4c,[]⟩,⟨0x0,0x1f57cdc3690570b84e53a6ef092802ba592a11d6b94985cad14496c666250c5c8192938393e6f23bb1529c93107ef81123a00e111cc0e04044b8b7aae822f355a492ee69e3a25a14193248673e8676244a5610cacd1bd20995cd3a3b1d1496e6d76f900d12c87604129c543ca4408a77668e754255528ce1c34a20e345d731be7c8488e007ee2d0cfc4d59a40146e2d414123b9e8e6a2b6912063c199219c1c788412c723b863,[]⟩,⟨0x0,0x3c62b021949eb603b199213e821dfb3410c65dc07a095bb19a26ac4e95a6c05ec2f4fe77d45820d0acb294784a73647f1d0e3e8f2000000219569cc23627a77c46c211fb512aa5981d22c77ecd04d8000000a55194f2536a859e4a113752e94226324184f1e3173cec423f33254fb0c6e3b9ed336a62654e539084534f3a50d76a1940062233a854341a79064ad3bd204ed6df746045ef30593a95cd906d81a7ca085c7ed53c817b1a485,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through303 : GuidesThrough true d7q0 ar3 303 :=
  nextGuides g303 through298 (by decide +kernel)
def g308 : List Guide := [⟨0x0,0x1e763cf2f00000004550917ccd4dec37090dbda40f349a79438495f3e558ed1f04ff925d2ecef222ac0994792cfd2b0ecdf2ed7855c8cfc00d1a49e125370cad6cf90a35789159a1b8b1438656b6933631f5cd0df0bfda59a02a5e189c428405b6f623f4dacd0dc594143f6f235236b8b6466f69010d2cf3a6d96e0ce14c42c2957a4756686e584e5b7f6384423cc0b27197c8c090,[]⟩,⟨0x0,0x1bc17a152b456d82a541202ad74b26a4f2e95075e049a81f8ae804e340f8b8aebfa0a2d1341eb5d2e87c82ba3d300dd2670a8c3970d0de134044ce140a53e2e52526a5c2a724e0d0fc052ac4e7608b5299088ee75188122ce53c93458795700776ae59954a75face970f8b9494013bcb648f541d78100ad6f409720c484352931669e8f0fae95d1e1cc40d23cdaa45a4587447f28f37e53b11617df7c9dc19cc5347a769c828b29f30791e9b2ed7a2d3b8cc83b909a7288f,[]⟩,⟨0x0,0x1ad042078000000784a72b6c9e1e05401ccec05ed2e001b12078699ee8cb021d3c81cddc93fd3a3675d007701468551923329f991a67b983cb4cf7307802d5af0c00000001e40b56bc07c199da24f0263b50fc006c481e5ae64170d2d185b4546a5811d18ad65d31c1a76a3e3bb2e0d8474658b8c8e90059e6069b94de62a10295c673699ee60b04258122a1c313933a263224670699ee8cf2d33dd19e000d8902c00000005806b4108c0edb4c11fa11e6642e34cf74697,[]⟩,⟨0x0,0x1d2a38e28cbcac186853c7c20ae0000001524d46602e00000004f550c9a0a0a78f84141dd4a213a3a411c21a8d7522ca330545d1165b955a22b95c2a4971d09a948cda165c0380000000dc6d61f4386cd4eececa5ca74a15cae1513c3cffed249536fd709ce570a89e554326813c15d7d0757262ca0ee043f1d9a8036adb3529e3e10595504880d23a39d71ce5962e95429e3e102823af7b4260f5ebc1c9aaa36e2a45ca68055,[]⟩,⟨0x0,0x102a952269026d965665b87c0e3004a33208df5a4d3cb3cc72c843a02b90ac43ec8c0ccd68db51aa0488a8834d8a9e5124d5b4da0d46744b1e9d65f8c83514769d76006a59a101415a1461d015c87a6bf6ca88868537c96140929336859b192787fe778892a7ed9c910114e7a461cb563a9f1bec0e43c409b659e93ca2cc46a8b67a84a3a02b650e13092121cd9f8854426c54f2524fe47548e2094101b40c3c38469026d96888595c1d0e5a85d81e89ab69b309d015c888,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through308 : GuidesThrough true d7q0 ar3 308 :=
  nextGuides g308 through303 (by decide +kernel)
def g313 : List Guide := [⟨0x0,0xa70d07111b42d2639a6b7c50690000000b20cb07013d3ad18827a7d4bde47075717c8f29fd7715473a3493b1fb84ca4b93cd5aca20021c310c930204530e8e75c7303cc23c889adf14164000000349fb84ca38940476870e65a4d9d9b353bb3b0e73df8766d0c0a8ec8a771a1565011da25a6d3a52433f6f860a200000027a35d48b152b0d8fa7282bafa0eae4c5941ddb02a483b8e439787774829c94c7c555c0a81ebd78391fb918075,[]⟩,⟨0x0,0xaf1ce9140b756721698d50d65047b243c5a9779b9140b737821690d04c4ba45d205064906dbe850b7567228a3f433e517b1d944b52c1dfc9685d45282d0fe16305c27ebcac988343791318f06272447b58a45c259d018f08fd0cf8fcb7378229009e13e542821eec8c52061c16cb75672293e8d5bc482dd59c87e7e493d9e041fbeb2e401421c5447b243ca48352f11190c57492da3f433e52,[]⟩,⟨0x0,0x233df94e3f7476b70cae10d589b9e250e80cb47d4b03f67bf29d4ce4f0e59ae2d80ed2100000003f607813cbe046d7d959c3bd525cb9ed4dc6b68fa9614ccf7e539d169d37435b47d4b0b970ef5487ec37a1417dadf5c62b0d44d8e425b9594cd6d1f52c1d1ccc7032fb8ae9326e7894c3c74a12ab90e1d1dadc2fcb03f9a5667bf29c08e8eb74065a72afa1c165095256,[]⟩,⟨0x0,0x32d13893598dd583f96db29e3f6232e6500000000135fdc6293fa46cdd880144dbc87eea7a03084972e1e3e063937e7c04cd5554858d2ba99607c8874032c02d6ba399e258f0a5ee979e0d3c62637122afd25e0000000da9bfaab9b865a27136858ddf85e5d367b0ce0000000c8efa5a437aaa147a6f08a1970daa9345e9a9a6286d388d26e362d21fac74da750ed61aa0b113c38804be942d,[]⟩,⟨0x0,0x55736f8fcece6941fac9a180432ab9b7c96eb7596910665fee2492d37bc4772900048cab4e6110d81b00625155cdbe48456aec8be236f16a90aae6701f9f6ea6c4548324ac5e012db690884a65a0c2fc3850432ab99c0968ac66117d6b18e630a7e57f22d46df0e06658fe7a82caae9062193e25c03f5a041e49455733812213b0ff3048c88ae60168f9d0c24563c28bca1c5b71390b667c49,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through313 : GuidesThrough true d7q0 ar3 313 :=
  nextGuides g313 through308 (by decide +kernel)
def g318 : List Guide := [⟨0x0,0xe1add6a915a01353cc6da12484432f284bc06bc7495163f90f3898ef2786c92687fcd802da8c8fd5ad9c52c2119d8a587906e1c5a40a9689bd4a725426966234c535838b8cb89db73c15e561c7a0d21d6dee0e6c2e91cdcff34e71ce585214292b5b38a7814b37382600528a01d5fed193ca89b67479817807550ed2b60a020180483026223003257133a91865caa21a843cccf468344a8a3c582ba04e8c041a79a54a725436a6223006b,[]⟩,⟨0x0,0x7e3170921408ec7932d05288265a887da549a4f00d992c387e3325a4e40d64f3102ea87e355ae88a400000016c4f8f407f9439c40c6e12f099360450a62615045ba4810a7d749096197793c658380291927a3e6697c9c70c69cb6b517063d53823390216a29310aa689e000000144d842b329452c71a5c12d33a01e7419da2e927206b2818855345f4ba9b002821cc47044c958b826188553450,[]⟩,⟨0x0,0xae876f8b45ce6ed413fa729048643bc1d0616003d979feb0e021ac93eb28c00000010675bccb9b5be7e3b293b7f33652204fea0944cf1f4a04eb75b93680000007650eb67108ae876fa114b2c5c1ea875b382d76ff054a6bebdea1219c8641411d2e32c83578161832c4f95890c0cb26c2f237731e335b5dba4da4d50bd1293fac16071347f30885b5cc2cda4092200f5076cf619b2ec2f88c4c58c41104d50bd0f8e9529b3d317796e7a,[]⟩,⟨0x0,0x1308891a0247b0434049fae0653980e24d011b3b1194e46d7b3403f62af2818b75ce5031b3b119b24fd7033636968a49e065838100000000201320d383b296dc307672a10c05c28bbc5178d05bea2f36308b01b72b94e03727eb819fe3676233fca8a5327c72b94e0bcd8c22c17a48908e4045e5f5c80066a1ac231797d724a5c3eab4bc5d31b89291fe6f13a1f71401e62e98dc4e8e3488079,[]⟩,⟨0x0,0xdf42dd8317e39d7221c41fd43f523b1207e1581469305dc3882395031425c5f8d7e4887121180fd48e86a1f85633824c176fea88e5425739722d2e991b10052740c15bfb984f2edd5004cc7aca01fb001e4a4d181e478872ee8ea04cc7c3d41fb00168e4d18241488661a14d279be195026291d8902d70ddabc86a4743514a136ee506a91d0d42d70dcb4486a4762414a1386190696b7b56ab,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through318 : GuidesThrough true d7q0 ar3 318 :=
  nextGuides g318 through313 (by decide +kernel)
def g323 : List Guide := [⟨0x0,0xe084dd934f5ca1a232735d0c4e7410f6c9a82821d119349b262725dc1e4554a73648aa216d6705934b5e552273928aa481f9df0c10b90ce180ef390926194e5626670ae9049a48a6a2145398b97273a3e8c24d2821d90a29a3c1b9394f009013af84ba66162d7fccc302d2c39386a689c2e3f765485b802489c9c37bdfe17200c6042dc34937a5f2a5c3b02c9aaa5c8d60b0e3d0cc5d2bba19,[]⟩,⟨0x0,0xeda35d8649fa0021f800000050550c9a0a0eb68e38fd4f1db1328432f3e4e41203cc84a78ed89795432682b9638cd0450000000a8432e73064e4e9543e033015e657ee19e884a6dfae1394a12194f2a864d02737dd320aabee2121618cec1c2b27729266a460f448acaa193415186d3e02280000005706602bcbc00000009c517c8e2c415974055,[]⟩,⟨0x0,0x25b85be0007bf0065667987d87e8a52d994d5f48c62b248651e3f7233f00ca7efb0499e387b6122b168436484d4e6d89ab1a6d095dc8cfc02f43f3a806779d13c8cb0d7eee96129f29416bd8eca25779d13c8bd2da129935fbb07122ad99af0484e547a85b179a359605d5b431c3cec79e4e97a44d4f8aae48c0e1c8f0082747d7fbe565b0edb00c9a30932b98ab02503198564a56,[]⟩,⟨0x0,0xa1e651111ffc83e499347e6a61958bf05044e40ff9e4813fa82c84c24847621264290cffe41f1e49c81ff498f1c2c286595a6d4964e40ff9f084a2f54f32f62e2530658380a6ae63d49119967623b0051d16397ff20f8f84041c1164e97196309347f308865ed53ca6c87783a0e16827a429fd4a5c850d035f9069e369c225bd79c144c2cfd388596a0a4904d962368e563ff7c259d2a53688,[]⟩,⟨0x0,0x85daba4a71b8df614d9a03c81f8a964a2571e859090058f1c29b5b3a2d40d48432707c8e263c8b8d9d16a15cb737822946fe8f87f668e594df0ce0881c02720293c8d59a527986697f86476aea120219c1042592ce80c78863b148d4c664a49d63cf1fe1c2ebd9127c889e38d3c7e493d9e24d66ee5ec64c200710e8d934d92c20991a4757204374334bfc6b,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through323 : GuidesThrough true d7q0 ar3 323 :=
  nextGuides g323 through318 (by decide +kernel)
def g328 : List Guide := [⟨0x0,0x7c285fcdd2ae7fc92cd01f3b510d5d5de865fb16c1069bdba3a82485cc92422fe532577c25ff93000263315145e52f37a020dac737674890f128bca921db55320420d5dbfa79133d1f5087f746da801d9f99393ebe16a785e8e4b0aeab9d35921449e23282970aae3f58ec754aef7dfb1a29daaabe5d92a032e8b4ff2d551f2569cea1d25f661399fdd1a07141fbe00be000000238fee8db471c2c0ee7b,[]⟩,⟨0x0,0xc369f0011f94d783fb84bd303f85448bc7ee13131941c2626309906b9dc1100000003213449092403018124ab00b08662ae9ac8a400000012986d3e01fb84c4c6191e351101e9e202a98d4a6f01222b012c65f4d17bd49e47229c9340000000683d29105d3976cb49b2f997baf194eff9213867d8655816e4c87e0cb0e904d3e8add2da72eefa5b5601610500000000f1c26263278e93d4c68,[]⟩,⟨0x0,0x1a146c15a2784592ac926ab2488e87b98af17fa6495121eae809bca4546563f9ee58dd1311a421db8be0d39c4cd1f8876c24140b2a79fb71ae0b8c7635bc845fa0726b1d0070e5424f2ba266cda2b44d57927892186bc0edeb23e8e22784593c001b8dc7889bef60ac98690b0a21dcaae3738eab487172b94e0a8006e3715635dc5a2cc7e78667352833f4d70b83891d1b183a8241c68dbe71,[]⟩,⟨0x0,0x8085c7cca25a8681f0e659b94c089179a720db244cf82d6077260407cc94306be106782316cbd1657fde02edbc729d2d17cbbaa5727306410c1fd741a0213586f473372ee45a405adb1000e3fa61b836ebe15d8c96360782ed725d40a99eb721cbe5e2d2b9948a4ea2273064115107bc7a10415c304537d54c25a204ed1144b5cc571681c302d439035d928a101f3251427f86c15ca5240850262860c84,[]⟩,⟨0x0,0x12c4fa1a126544f1a5ea6b79a2445cde405026927849fd359de0222db409e2f81f23d4f2b446e592d5ad8ff259ccf04e8061bcb4434db049a9a5ff3d463733680a26d61f882cfe0000001c135bcd11783ed8ba6f983c57504c379688f10f566e4730bb7be7c6f623f4da397e8991587e27929adb02bc445c24a54702b3d9282d37fd2a169fc1cb871,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through328 : GuidesThrough true d7q0 ar3 328 :=
  nextGuides g328 through323 (by decide +kernel)
def g333 : List Guide := [⟨0x0,0x6807f5014ac92c02bc52bf5e447f98360a65b6ca78fca4fd9040800000031929108cf855a9ea93c8c9ffc0d085d3aa841af1a794879690014c91f27c253444c2c801bd18589acaf0c421c1d679b421e5a4007f3cb47d4d832d1388c8d03951380cb44e26d25f88f09248f93e13937f557338450cb86d340e5442832d1389ada6286d388d26e362d216b92c70750ed61a876659b3c80007383c,[]⟩,⟨0x0,0x108857414427bc7c39a8bc534605dc41c8e02551c4aa20b08fa35a43d5d01952c4158ae006e3729044c6ad39b52eec65a6e2f834e6a2f14783d4b0c782b804eb5c7e52ab6e4f43563ea068e6cbae32356cfbc7956b2d0ce8006c481e226ffb62b42215d08900371b8f0ae36a815222682e3cb41e5207b5229a28e4d5b3f49e1c313f63847e70aa7300371b8aae3df071c490ca3139801b120550000000df137fdb1fa1208c42e000000090,[]⟩,⟨0x0,0x65841ccb911a66f1cd45e52f37c6322ac7306ca48ce2f7ddc2a1a2845cb433513da65a55c1f290c02b7c21f8ff542637235003c19015be3cad1eb2400660cd6e23746f3e466432d6085160000001e145e4c12aa8bc534a28bf82b4e713ea3415943012b2e35e88f68b09f09c144a2f2609e145e52437c6f368a7300371b8dee44b4f1c6379f2339801b1206f0000000ab13ec231f99b52542d28bc9828f,[]⟩,⟨0x0,0x765f578bd04b0a4a096975b590432c3383a6c2719340e676dc3d101fa6c8445aab88646c5704c1cd8badac829549eb604324230d6735de1154fee7351a2542352494dcbfa06a8b0bca8a536a4f5b029427682741901ab6a735d6d7fcec0a292d9680080324a9e6debc772838d54eebdb351a1162d72342a025d7c83587f894d928a53526d5cec0442ab8260c6c9748929364c85aca082cb9dd41a41b41e73,[]⟩,⟨0x0,0x8efb2510fe3916de2e1028b2a3f06f08547e414ee184d160f02060cb0700440000000880011061517bbc5221c7235785c422bcb0b8113db4969e0f4c2098fb8c365b8a5034888e1dea911000000018c8cf44c2d03d69d0a832c1c00c2139a192dabd6b005908a10b08611d46299a2940d21800000004d919ea50a314a069135c3bd5226b8af9ca0c43418388023d94f1021113593100505220c,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through333 : GuidesThrough true d7q0 ar3 333 :=
  nextGuides g333 through328 (by decide +kernel)
def g338 : List Guide := [⟨0x0,0x897694214e4223c940010dc126c68fa9607ecf7c71065a3ee2309b0da7c0195cde40502cb8f6b9bc0000001fa2ac99e526a74cf4e31fd453a01a3ee230cb6c126a6960705c832b98500a040000005cad867385e79da0ccbc0000001c186d3e00983ed8ba6f68fa930d6a7f0d79a5a3ea58384896e988037b3e68d0d3ec798b52582b22926b3bc06b68fa96008e2ba8e1b137fd2a169fc1cb871,[]⟩,⟨0x0,0x9739fa50c91d257a4e43870943214879e930affea8d6094f651ac9e18da4c04a73647f02f6348fee7fe07252603c7b4348db736869201ff51f17538ea3d50b3c94226ea5d2844c6c1a8be89aabfa55fb451445832c1c0868b81b511600000021a4808db4d32a729c8485076b9084efcf5a4526677e4195adc64714341a79064a06a91c656db0e4d13dacc0a3486ddc0ae842b4815c2539b242817b1a485,[]⟩,⟨0x0,0x70ef54888b98500a059d5609298db57d88368c47210833f59e92c43dd1b4316351ae0e692ae8488774a3220a087e0142412ea0e7610a7d7490af5caf2040a0fb141b785bca4f674dc6506cf6cc09fc0000004acbc9328885cc28047ccf7e232154f9f101e345dd1476184ba38ecc9c0be2195eb95e41412502e49556560496af5caf12a3fa3ec49c057cee568ff9a450474fd6f8cd9e00f1428a4157c32,[]⟩,⟨0x0,0xf8375c279b0230718157d7d4480000f788c76f3e5169e56fcb2c83274b03f3d209089ec10aac911fc0c0a3f9583c604800000008c770d08169e56bed2c8326cf43f3d1f9909ec123cf911fc59623fa4a3dd436924f6fc1a7d799d1f1d73930292092252146002b388ef2b7e5939d75064292091a96146003ab08ef2b5f693819367a291add44a32064e960a46b80ac8c9eb5b4f2eb04a576a3,[]⟩,⟨0x0,0xe778eb1e56d6cd63c0e8f41c5773f2998f2bca25b1e07c171e2bc1cdeec5f93a593cae1dc7391e1387ac73749b7b7e5710cae08f09dee839b9cef1d63c064ba805a73f2998f018c25816a27bb843e39f94cc584f79494ace778eb1613d0c952b47619887c7278d64e0e485649c1cfca660e3c50b6a7878d7914f048acda1f80167a83039f94cc977999d6cdc050c229c5f23f3b3702be04a71,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through338 : GuidesThrough true d7q0 ar3 338 :=
  nextGuides g338 through333 (by decide +kernel)
def g343 : List Guide := [⟨0x0,0x83ac4299c1c9eb735a3e108a6706f189cd650cbac92c12aa863c9389a32972e51c64961e7b531e60ea244399d6e050843adc0a1471c77321ccec48b8420a9d2f06c1570820d82898009f10756c30d0ab84105347c1a0c342a74bc14e40330e172a5602a795a97f54f29c54e49d14a6d993a216fb18110efa88c704dba449e08895ca2c1d6e73476207d078c04e268c9e0b8cdda2c1d8985476,[]⟩,⟨0x0,0x12f359f90c62d9bf2191ae770543cbdce0a867d5af1346a27de268d44fbc4033ead7880eeb4f30fd77e6661f963d6d80c377bd1cb83c35e3970d8e6aa2a0e6c654543cb632c0c67d5af0c08d554b031ceb0564420752ac88797b9c19881d4ab189ceb056313cb632cbaf0e86896d7c4d512db8f627c43588b6f88673ac1593481d4ab2699f56bc044ae66646c3513ef011d6e3fa26164c4de99,[]⟩,⟨0x0,0x58cdfa8ae8cb48e9213e96892332f62e253634cfe01c15b4d615c13774f1f84a058087268fcd506409fd42095667ba24b4a71083f2020e0902cf96d1a1c8083824127ddc00873a5c659067707ff920813fa840939a49e3e56ce37c92a1b3dd1189a3f984403e7afa2d5f5ef50905cea7921077ed3f41b40508a7607c6c785a1c71eb1213e5c545dac2436ebb26024a5060f9f33a1d19ab521f1d2a53688,[]⟩,⟨0x0,0x4a737a7319b9d257ab477e39c42c3e043f8efda7e831cc071948da48bd20d7de2302d44862a08a94b86c4b49fd4b01ccff7d943980000008a00000010d0a4123a2db4d18532918439065331cf8c903060e0a2c720ce043c2c42da486d61d389048a6029201bb09b503ed9adc723947a091caab7a3a2956257f39bc18a3880121c18900f6459ca915c8aad3f9009052715417f8940664c68968958a29392fa89c48e,[]⟩,⟨0x0,0x1d1ce8ce6e65c06169bc12cc3880000005472b09a8f2ec04f01340000002526b7c504a8694b74a07d593c06579c2e64336724ae876bf37c8963130bb2000000000d3df0892877602780dad9c92c15876725c2b39867e0611d244a10ea7801695dd315711930de5a2701d1ceb8e64975c5949a95a3c36bd2a96c7875aa86c5a48c2c804c47ef8d388fcc1c86b00aee6cd80000000f1cd0c753d3c5a6186a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through343 : GuidesThrough true d7q0 ar3 343 :=
  nextGuides g343 through338 (by decide +kernel)
def g348 : List Guide := [⟨0x0,0x5b739e801935fc60c89498361385d5e183242121986994b4030c895cd8413862af0c324202a1069e1db18071dd39fc1b6d030181c890b2006d4e88f407441401a1588ab8402a4202a106d1235310d08d85101387b45e83276d4370543c9ffe0c9aa081c061be00800c49a20b878df4a91032242c801a1189f84270f1b73864ee434f0a8780ad6193548bac0c37cf7e8189363420f1be574006,[]⟩,⟨0x0,0x47c1f34da8fd15386563b88a1f9cbd1fa4248f8134d68ff00d84cda507a4047cd09e6a133b2607e79994e20168eb172f295065c1180605648480318b9bd05c4a335100c24a6c4c22a00d8733ea29fc0000003f901002a6c2018494fe8fefd68f11fa19f36a3e167c6b47f806c328fd15384c8080152989c9262694658784dcc6568b97909184a3785cc0a011,[]⟩,⟨0x0,0x773a9c880f026591026102cf2695861305c0d33ad88730151f934af92d82e07061ec4313048c4a93081679104b39a12a4c0547e442c5f524a8fd9f47110b0a4b92a3f4cbfc44980a8fc600070c184c0008f30992ebdd66604a93ec5a08e6358b5fb3e8e269354fde4311b23c0b8fd32ff1349e0a2f2189456605c7e997f860337dbe84c6622ed09c113b1aac,[]⟩,⟨0x0,0x1beb2ce0100023203e504abd84dc10e260c916e08c19758cd6c260013dc87ca1302209b84c4c619233120c32eb670104d02e4e8082a835d01b693ca381c3cbdb70380008c80d9a225121d00000003e510fdb04dc3744c0c91bacd81975ef65826a9f4a50181e4b6a032a9ef521e54fa5280e0072c4878001ef10f9430a1e1370b66e432469dec865d722ef09aa8104e06079a91c0caa2ea40795408270380096501e,[]⟩,⟨0x0,0x19bd620330d68f84664433fd1561bdefb8d46bfd840b26c313c66905794956b3f0068d59c8be20b00bb6ec667ee2740cc658197199864446312d06286590de3e3cb3071a0e968dda5bf2d00b860a0e442f8747c130c8c1981decf12cc82bc8e5a906c41c7cab5d661994ea9b72ca219fd25a7ee2714cc65819199986443b312d06270590de3e10b3071a14168dda5ca2d00b88460e442f8487c130c869981dece62cc82bca45a906c3f07cab5d609994ea9ac2ca219fe85a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through348 : GuidesThrough true d7q0 ar3 348 :=
  nextGuides g348 through343 (by decide +kernel)
def g353 : List Guide := [⟨0x0,0x1f5667c4c2e7d2296e71a37520033a012471c6860271487aba032a5882b15c00d890478e58d868000000012071a186200339c34471c68dbe7148874b832a5863c15c00dc6e478e585ca800000f79203961728723f3855320fdc3c6921f8254d24006c481e226ffb62b1affff09d3f850a4ea006e371e226fbd82b1b007ac9d3f8412cea723285a49fbd7274bb8eab48718fce154e6006e371540003de37b8f7c1c718fcf0cce6006c4815400000037c4dff6c7e,[]⟩,⟨0x0,0x811ce6421cd40cc84480c9010c5d576021927431b431837f368678691d904be107b208e6a4441c10241883820ffa0124409062210e6a444422e14db08f758a9611eea55721d56f27643abc226e2825ee3fc50474c0fa8e083fe751c1024944925f85ec91ef1cd9923ceea3873244307da74097c9b4e85931d525883fe75421d303ea84758a960eab8536c1d56f276447ba955c88f886a8d8e8130c5b1d0b286204b165e8b0a1,[]⟩,⟨0x0,0x19b16ea0426ae8f60579d8f3ccac0f02786587586e3733680a23170ef5494cb4f3771ad5085a136a6b973a695a817a4e0ffe62d90c0000002422afab6484cf95bc9aaad8629c483dec84000000007407cd8d4fea842da9a5a423a0329178e4675551d0a45ab5cc8493dd3d9d335adcaca66b4d683e850350bbfa3550899d2ba6b3bc06d4a73781044a87660d15899c43630a392a499607f34ac0000000559d81231c2c9e79a6f,[]⟩,⟨0x0,0x9185ff29155cdbe52279e7e15655748310dd04ded21923104c436dbb4348655083b10c90af9621bc196123071da8a4605790a0254989dcd238fe79da478babed8ba4cbb2e91c80157d238feb7ba5b262f2f4b6826fbe8c143e22023aba86004750c26408eae353811d4fdf181b26cfc703652c54a05caea1800d52cec00312271640622a0f2e8c0bb18c0036485a6c26351e6800d8bbe630980c45c59309aa17a06908bef05a2770160b40bd97d93016baad2e060371a5c,[]⟩,⟨0x0,0x25bd51d45256953a8a04ed6a50f2f9baea292eacdd4502e2fd2876b8a34124de4b6ca2e1681924704df734746eef925170ad4812382a5dda3a39499088a267081114e4b9fa22898e9744544ecf68913145cf92b13b3da1f9a8964033859b8ca65099ce3ce6d1c6231c5a96ed0338607d4a650966bfce6d159db1c56f2d344b0c7bdcc9214867292229792d2205219ca4445a0f3092216a3ad56a1c55b22942b22645293d6c0916523c9d52a805a9a419567b754aa1c7c690,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through353 : GuidesThrough true d7q0 ar3 353 :=
  nextGuides g353 through348 (by decide +kernel)
def g358 : List Guide := [⟨0x0,0x1cae53840c7ab57e614bb54a0d715d14ea063d7d8d30a604b346b8b75ce502e508160b8283dd5580e58c948d73b0b24360b6d872155d605058a2218927272b09a902e542180b830056f580e348808d1e3db681ce5610901dcae5380d8e3db749791fe6f101174c6e201160797388e58c94796c242ccae9dfb128c9164d33388e34880796c12c5cae9e4a598c9cc33fc09831012a1d1c6a0792f2448472022f2fae4039499701345934cd18a193701dd1607974648ff3789d,[]⟩,⟨0x0,0x1f71459888e15aa4219073327f119fe1506646c139fc40425f41c97e2b4325fcf461124c08f0212495076192fa660c8912f6c05702c68d82c40000003115f1460102971254a226d3a3a353aa1ed423ee22407f100125526ad35328d1f922ee3f87dc51693557e5c46925f87b8c8ac01bb288b35b1e8d512788d0924a8098ca2f09025896653948d4fbb04106576b3f0d1322c2841954cb143492c758d125f98092364859b144a64600c9c,[]⟩,⟨0x0,0x577c4ec1a88e74d83561537b06a2a61b60d570a39c1a88032383446313c071ff57080552f38900a628ace0384558ac072061b880553cc1900a621e860395c763f06a20a73e0d118d4681c7feee50154c006a0298a32f40e11572281c81a0050154f62aa0298881d40e119fc5c1e62b1bb83c49e157079918b6e0f100aaf41e5f878e83daf49390535ce1520a10107c41e5f932883daf455b0535cd9960a0699c54200cc7428401a7e49080334b7210,[]⟩,⟨0x0,0x195d034922e4b869206211cd248b2699a497003de3d3ddd07c7a5bcad38f4f707d71e9621617174bfbdae2e8f5f634c2462ee99a4288b2d309b100e6699146a74c245c2a19a430283d309af4fc6695f0c4642cfd8abc859304107401e3a05a3c526879d003975e68f12f6877401e1ef3a3c523255d0039099e8f071a4404b9e11140975ed622436be188c86db108d7260e3503c97136f25c9878463f25dfb150d03bf478fa0720ce90cf649a6799ee54fb633bca845a677,[]⟩,⟨0x0,0x201c7747c66484f8f87f994d1f197701e3e7d4a0d52a7bafbaa55f44fa54a9ed0dca955dab0fd2a3c71bfa5575d3af4a8f015de9563b997528ed9da1a51f025ea351e4ba546a5c4f6b0d439ba761a9f3882a351eb7ed46a5d27fb0d43b6b961a9f527c84a9eebe10956573110c4ca79da18976abd24a8f1c6249578884a8c4f0a44d1898ee8104a3b679ec94068e5c0f498b1881ea2f2fae3d2300c1c7a0658380f49845401ea2e571e3d22e5afc7a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through358 : GuidesThrough true d7q0 ar3 358 :=
  nextGuides g358 through353 (by decide +kernel)
def g362 : List Guide := [⟨0x0,0x3254e7a6d18872f4daf5abbba1cbaccf743c78d57aaf42f80f55e9b127f8c18d55b00d0b996601a903d7f0da8835be1b40154fa3249f41368747c586d0e2942ab25536d562182bdfb2e880b9cc5d11056778220da4470442643b966d0064d2cdb2f6c122392e4da44705e5dbc95682d7c9183815b92314b29e1248353ec2498c9bcb1229bab6424a2e89711ea960d7649069f0ec932f8edaa392e9335472ac9cf2927efdf88da65b6b11b62f0147489c068269568346fd1838239fa3186b4f21ec92205ca1,[]⟩,⟨0x0,0x8abd37a39aa49f2451a85c7a5905c5fa50ebb63b69d0625aab2e345676c806f2c5c9170b40c928192a1234033bc8bc5c6eef9251630814da2e0ad2ce3f30382fa9f20184917e91a38e2405beb47460498f268b97d973d1f20adc89f9bccf1735ad197227f099ce3ce6af3f3e189bbf687358adab426f68aced8e320ad91a0e1661c43c292f36c6c0931e4d08c13a8d21a158af142cbecb9e7552dbbdcb8a1c55b2294f6ab144092eb847b48d2be8eacab3dbaa549eb6048a2ca5e890,[]⟩,⟨0x0,0x20dee9a3f13d080086ae45151110e945d1f8adbe204356ec6688914163d18a418d5a3144ea7d462902d328c4ae45151355bb19a26ca895baac76bce0956edddc9175cb17d71fab91454047413afcc4cc2b0b84dce7a171fab763340473dd8bcc4cddc2b84dee2a8c55ac56a8c305917f6486b1c3a490de87fdc302c56a8c4d58772d89afa7f5d1755c8a2a183b77a725d58ad51888766e5e04dd04ec0312b763343158772d888781f7e04dcf7630312b9145431,[]⟩,⟨0x0,0x12072a02935aa432474a03ec0a4d4f7ec91ce2f2e51714b20681585859bcb6525bd2056153ddf2db523ee4662aac8712aae80bb929c2843d03297ba5c346a47dc8b2ae1473929c1abad0329e7edc346a11b88b2d42371151aa12452eb523ee4546b5d214bab801ef2444d51f224898f2c44950f729146ab8dbd8f5946b742132a880842570a39c1a6245fd189a91f722718766d4626a11b889d0ac49e98216172027c2a7d204f5276724610addc1980011e2c318008b3863,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through362 : GuidesThrough true d7q0 ar3 362 :=
  nextGuides g362 through358 (by decide +kernel)
def g367 : List Guide := [⟨0x0,0x17e3a9970381abc3412d7756476a927c9146d017c9662c40a035350eea27a4c54264b6de58b91a9ae29ad57b5c527e7a2136c74ee47f25f1ed4b6ef723a79470e5c6bcea11144bbe8396da877bf57c5c43b46a6b91bc4b4317aff255ae489c3d37d34d06a27d06987819ab0c169a9504e3d38c6ef06a279a45878d43bdf1e9c32e2a35148534c926b8a6b0f44006050f07f337a1f3529d465a216c800b50c39ce2543327384924695f4751c81620f6f23a5a1d48083091f0dc94ac7b,[]⟩,⟨0x0,0x62b0d49e00000004703472e0907beee150c18eb991686aeaef45046e650857ff38d4fc25220515e2fdea6371666fae894c35b98aecda92a168f74dc63f18acfb26e0b2389d15297e7b218eee4fa4297e553a89698b921405f954ea2d56d2013a26b5a5e728f574797c599beb945573a6b3a1666fae4d2fcaa74a23ce9521d0448a6b471526ab6907054339164a80cba2d33324e45a8f8e38a00c33f04e4599beba2c79d4253a0933b968f,[]⟩,⟨0x0,0xa4ccf18b57feb0319411f49c14523054c5ac3c4098ca0821be0a377b6ec4c2e65ff4b4a9a0229725b2cf92d179f47a5a57c6094b92f479c96a5391613329182a6522e7291090a4ccf1948bd2c84241cb0c1a60266a994a026c90218d4999e328931a3aa50132e5d0c6a460a994485c7dc55b9180946271f9ee8c51d1881975d4ad832e86452ca64940bc80a85ceae712dbcb4062316479e87895f30c0a85e9c0712dbbdb76231662b0878,[]⟩,⟨0x0,0x23879ad010b418e1691878933a1b386ce7b38581dcf6c7516211ddc757c23b94631e433c705c4aa0c80c51695cf7983b325f7e85944b0f1ce42309f7968e346ea401ec4d808446254bc783e9672a1131f7011e2de56868a198ed747c458b6a9ed3c98913a3f06a1c7a0b6c924e4874a4796a5e44c13b3063174431dfab14aab213701aa5c6bbe233e643468a3cd71907c458c2b1ee2f78e6390fe80ec7b76b8284b20c898f9c958b8632349099ae77,[]⟩,⟨0x0,0xf30c9c929ca318f2183240f4481f68dc48e8104ec0cc0d47432483240f44b8593d788cae7e5190dd6681016bc6e6fe0e5d453acc07b8299189f009ec0737b3e8a613b973dc5ee6b89f128d4dd2719c2d27e64345ef6442e0c9000920cbd606058000000ad4f262445f1949c38cc192001259ee0a7a630648aac866ed2a798dd6679716c7afb1a613b8f924664b829c11d17f3aa0592209542f1e361349266467e118f705323192d376060,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through367 : GuidesThrough true d7q0 ar3 367 :=
  nextGuides g367 through362 (by decide +kernel)
def g372 : List Guide := [⟨0x0,0x7ec3b48acfafdb9159937d632b31cd406565c9fb8548bbc920a905bde2739bf2f9f25a965f6f8e63078c39cdf469992d4bd223c737ec3b48fc9855642dddcf6d137cb30b0e735de4904aaebf1b89be5e98e739ae4fdc255641e0d13235aa301586641002b3b9eda05516f97e8e6bbc9201bdd7e3702a8c1f2b4735c9fb80def9f6f0a64d459192b19e8b7256,[]⟩,⟨0x0,0x1b1ce461910ae8f90ecd0f5295dd6e82c2b8fc2156875c6994548cff7b02909027b3230c4279673183e5a1503738d6218aebada230e82b1c73654e564fcb8d328a3860f95a323b86a8a6f5dac714deffc36c92d9fe7743c0c5a98a4690e07ace223f8359c580efad242e33cca781cd8d208c9d31fa1bdf06ba8258e4830e644d54250df0fed3e12075042e38931179c71,[]⟩,⟨0x0,0x11ba53441a0488a88327d29e50642f4cca0d619c1d36290767a6c55710c8d89e31a91b0b5485f419d0143e830a8d65d4a086a5ba949ad0ec41902e0188352c35b1340040192557aaa7c529730960836b5b0f14a76233820d2f22e74d175ed48833b6e19106dadf7b2551a8f9e41bbbf9386c404baf906e24dde1b1ce33ab4d3b022086c6fac090d92e94cea68b86e06419d65f8c83,[]⟩,⟨0x0,0x28689f242b8aa0e480c44674fea241001b078fead25901497486094e6c8ff21c384a193e96683628146f04b55fe7ccb4afda54a1a40c5754128904f27f045a5f1060ed04b96944dce72414f046e8e5779c04b42301d0218cc909f413b5319e5a24617fc909f4b709fc1755c441822d59c8e4999df906169ce812d448278429010704822de55d907228bdba095b3aab25a7d2dc085,[]⟩,⟨0x0,0x25390d03b214fc0076592d314ec3309ba9d8aed31a4337cbf54862cefedc96cc15ba92e1a6e372587082ea4b148596097012ee412d0b62eb5ecb16116bd6d5e730964f945e12de562305e9de6d00bd23eb22d04e8fd6da092eec6f49c8ddd3e935226a9d261924cba4d291f82414824364826038f7926e6852e24cdb159e4991dedb893,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through372 : GuidesThrough true d7q0 ar3 372 :=
  nextGuides g372 through367 (by decide +kernel)
def g581 : List Guide := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through581 : GuidesThrough true d7q0 ar3 581 :=
  nextGuides g581 through372 (by decide +kernel)
theorem allHigh : ∀ m : ℕ, 8 ≤ m → m ≤ 10 → Finished m 0 :=
  manyTriples cert7q0 sizeOK complete3 through581

end Eleven20

namespace Eleven20
open Finset

-- The requested family of representatives may contain every admissible
-- input in this interval. Each such input then uses the identity permutation.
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
    rw [map_identity, Finset.image_id]

-- The final 64 bits cannot affect the support and edge count beyond
-- the two boundary values of the interval.
private theorem keyBounds (s m t : ℕ) (few : 5 ≤ m) (many : m ≤ 10)
    (lo : 3376910112002978253309 ≤ (s * 16 + m) * 2^64 + t % (2^64))
    (hi : (s * 16 + m) * 2^64 + t % (2^64) < 3435132700140960636987) :
    s = 11 ∧ 7 ≤ m := by
  have tail := Nat.mod_lt t (show 0 < 2^64 by decide)
  rw [show (2 : ℕ)^64 = 18446744073709551616 by decide] at tail lo hi
  omega

private theorem levels (m q : ℕ) (lo : 7 ≤ m) (hi : m ≤ 10)
    (shape : q = 0 ∨ (q = 1 ∧ m ≤ 7) ∨ (q = 2 ∧ m ≤ 6)) : Finished m q := by
  rcases shape with rfl | ⟨rfl,small⟩ | ⟨_,small⟩
  · by_cases atSeven : m = 7
    · rw [atSeven]
      exact done7q0
    · exact allHigh m (by omega) hi
  · rw [show m = 7 by omega]
    exact done7q1
  · omega

end Eleven20

open Finset Eleven20

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  apply Eleven20.cover
  intro G valid dense witness
  obtain ⟨x, hx, _, lo, hi⟩ := witness
  have n := card_erase_add_one hx.1
  have loG := dense.1
  have hiG := dense.2.1
  have mn : 5 ≤ (G.erase x).card := by omega
  have mx : (G.erase x).card ≤ 10 := by omega
  obtain ⟨support, bound⟩ := keyBounds _ _ _ mn mx lo hi
  obtain ⟨sizes, shape⟩ := reshape G x hx.1 hx.2.1 valid.1 valid.2.2 mn
  exact outer G x hx.1 valid.2.1 dense.2.2 support sizes
    (levels _ _ bound mx shape)
