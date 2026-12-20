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
def d0q0 : Deck := ⟨0,1,0x0⟩
def d1q0 : Deck := ⟨1,1,0x7⟩
def d2q0 : Deck := ⟨2,2,0x7001c0c807⟩
def d3q0 : Deck := ⟨3,5,0x7001c0071c00640386203201c3081900e0a80c807⟩
def d4q0 : Deck := ⟨4,15,0xe003800c8076403800c8077001880c8073101880c8073081880c8071501880c8077001840c8073041840c8073021840c8071141840c8073800a80c8071880a80c8070c20a80c8070a80a80c8070680a80c807⟩
def d5q0 : Deck := ⟨5,44,0xc405087001900ea80c406203201f021880c406403a283081880c807860e003101900e6105406203201f00d801c006403e013101880c807c046103101900f808c106103201d441820c206403a843041840c807c026083081900f2058086103201d051810c206403e023800a80c8077002283081900ec804506103201d8208a0c206403b021141840c8073402283081900e6104506103201c9208a0c2064039221141840c8072282283081900e2904506103201c4a08a0c206403e403800a80c807a10c407001900ed006202a03201d880c4054064039501880a80c8077001841501900e6103082a03201cc1061054064039810c20a80c8071281841501900e2483082a03201dc0054054064039a00a80a80c8071c01501501900e1842a02a03201c30852054064039c00680a80c807⟩
def d6q0 : Deck := ⟨6,157,0x3024c03101880c807910c80c206203201f024303101880c8074a06105406203201cc21501501880c807920e006202a03201f082823101880c807c41440c106103201e812483101880c807640a20c106103201f011882281880c807c41210c106103201d842843041840c807904848c406203201e423013041840c807890a04c106103201f009882421880c807814c08c406203201f011842141880c807c04a04c106103201d5020a3021840c807448828c086103201d0a20a3021840c807a80c206202a03201e822443800a80c807920c206202a03201e80b801880a80c807c08a08c406203201f00c503101880c807842c08c406203201f00c823101880c807c026208906203201e482813800a80c807908850c106103201f011241880a80c807c05240e002a03201e482882823800c807860904c406203201e242443800a80c8076806804506103201d821a01141840c8075806804506103201f101812843800c807c03601440e003201ea02141880a80c807c044c06202a03201f012143041840c8076406104506103201d881841141840c8075406104506103201d811301141840c807c04980e002a03201e242143041840c8077004904506103201d881241141840c8076044904506103201d481241141840c8074a04904506103201cc81241141840c807842848c406203201e242882823800c807c054046202a03201d881221141840c8075204884506103201d281221141840c8074904884506103201d141221141840c8074284884506103201ca41221141840c807c206208a06203201e242303800a80c8077004504506103201d811141141840c8075404504506103201cd01141141840c8072444504506103201c910d01141840c8076042c04506103201f012303800a80c8077002904506103201d880a41141840c8073202904506103201ca80a41141840c8071a02904506103201f011c00680a80c8077002504506103201d900941141840c8076042504506103201cd00941141840c8072442504506103201ea03801880a80c807920980e002a03201f081882481880c807c20c806202a03201dc01501880a80c8075405406202a03201cd01501880a80c807a808846202a03201f00c143101880c807c05210c106103201d481840c20a80c807818e006202a03201f00a123101880c807c03028c406203201f022813081880c8075206083082a03201d441820c20a80c8075086083082a03201d281820c20a80c8074286083082a03201e2420c3800a80c807a028846202a03201e052123101880c807902c043082c03201d421810c20a80c8075046043082a03201d0a1810c20a80c8074246043082a03201cc10d00c20a80c8078188c0e002a03201dc00940c20a80c8076802503082a03201d820940c20a80c8073802503082a03201cc10940c20a80c8073022503082a03201ca20940c20a80c807c04830e002a03201da00920c20a80c8076202483082a03201d840920c20a80c8076082483082a03201ce00920c20a80c8073022483082a03201ca80920c20a80c8072882483082a03201c980920c20a80c8072282483082a03201c860920c20a80c8071882483082a03201e822303800a80c807c41421880e003201d601a00a80a80c8078910c1c006203201dc00e00a80a80c8077001842a02a03201cc10610a80a80c8073021842a02a03201c490610a80a80c8077001842902a03201cc40610a40a80c8073081842902a03201cc08610a40a80c8071901842902a03201c460610a40a80c8070c21482602a03201f201c00680a80c807⟩
def d7q0 : Deck := ⟨7,581,0xa411220a3021840c8074a0891051810c206403aa0428828c086103201d812c02602283081900ec09501301141840c807620b009208a0c206403b405204904506103201dc02502482283081900ec09281241141840c8076806409208a0c206403ac03204904506103201d811502482283081900ec41601221141840c807680a409108a0c206403b804a04884506103201dc02482442283081900ea81241221141840c8077008509108a0c206403b404284884506103201d842142442283081900eb010a1221141840c8075408509108a0c206403a143804884506103201d0a1902442283081900e850a81221141840c8074285209108a0c206403b405404504506103201d812a02282283081900ec09481141141840c8075806808a08a0c206403b082444504506103201d601222282283081900ea40911141141840c8074a04888a08a0c206403a482444504506103201d221222282283081900e8a0911141141840c8072904888a08a0c206403b022483404506103201dc01221a02283081900ed00910d01141840c8076204886808a0c2064039222283404506103201c911141882283081900ed00c80a41141840c8077005405208a0c206403b403402504506103201da01221282283081900ec40910941141840c8074a04884a08a0c206403a482442504506103201d221221282283081900e8c0910941141840c8074504884a08a0c2064039502442504506103201ca41221282283081900e510910941141840c807680a40c206105406403b405206083082a03201da02883041841501900ec81441820c20a80c807620a10c106105406403b085086083082a03201d422503041841501900eb010a1820c20a80c807540850c106105406403b105086043082a03201d882823021841501900ec21411810c20a80c807608a08c086105406403a824a06043082a03201d602143021841501900ea090a1810c20a80c807580848c086105406403aa04246043082a03201d442123021841501900ea11091810c20a80c807488848c086105406403a244246043082a03201d0920c3021841501900ea10c11500c20a80c807504604a806105406403a823024503082a03201d881821a01841501900ea10c10d00c20a80c8074286086806105406403a823023403082a03201d091811a01841501900e848c08c40c20a80c8076087004a06105406403b403042503082a03201d901821281841501900ec40c10940c20a80c8076106084a06105406403b043042503082a03201d601821281841501900ea80c10940c20a80c8075106084a06105406403a503042503082a03201d221821281841501900ed00c08940c20a80c8074246044a061054064039822a02503082a03201dc01441281841501900ec40a20940c20a80c8074a05104a061054064039822882503082a03201d881c01241841501900ec20e00920c20a80c8076087004906105406403b403022483082a03201d901811241841501900ec20c08920c20a80c8075406044906105406403a883022483082a03201d241811241841501900e910c08920c20a80c8074846044906105406403a243022483082a03201d061811241841501900ee00a80920c20a80c8076405404906105406403b082a02483082a03201d821501241841501900eb00a80920c20a80c80754054049061054064039a02a02483082a03201dc01441241841501900ec80a20920c20a80c8076205104906105406403b082882483082a03201d601441241841501900ea80a20920c20a80c8075085104906105406403a502882483082a03201d181441241841501900e680a20920c20a80c80730251049061054064039812842483082a03201d821301241841501900e604920920c20a80c8077004504906105406403b402282483082a03201d901141241841501900ec208a0920c20a80c8075804504906105406403aa02282483082a03201d441141241841501900ea108a0920c20a80c8074884504906105406403a242282483082a03201ce01141241841501900e6808a0920c20a80c8075804304906105406403a442182483082a03201d0a10c1241841501900e700860920c20a80c8073024304906105406403b401882483082a03201d880c41241841501900ec20620920c20a80c80760831049061054064039501882483082a03201c980c41241841501900e450620920c20a80c80721831049061054064039811482483082a03201d481820c21501501900ea20c10610a80a80c8075086083085405406403a823021842a02a03201d091810c21501501900ee00490610a80a80c8076402483085405406403b041241842a02a03201cd00920c21501501900e610490610a80a80c807248248308540540640390c1241842a02a03201c520920c21501501900eb00c40610a40a80c8075206203085205406403a883081842902a03201d241840c21481501900ea20c08610a40a80c8075086043085205406403a823021842902a03201d241810c21481501900e830c08610a40a80c80762032030852054064039841901842902a03201cc08c80c21481501900e4c0640610a40a80c8077002303085205406403b401181842902a03201d8808c0c21481501900ec10460610a40a80c80738023030852054064039901181842902a03201cc088c0c21481501900e510460610a40a80c80726023030852054064039141181842902a03201c5808c0c21481501900ee00308520980a80c8073081842904c054064039810c21482602a03201c4a0610a41301501900e1842904c0680a80c807c21501501880c406403e049808a0c406203201f024304906203101900f411902901880a80c807c21411900c405406403d10890a04c106103201f105105026083081900f20a0a3023101880c807c80c04c10b00c206403c824246209086203201e884846026083081900f442052823101880c807c03208c41210c406403e012422a03104c03201f085025046203101900f80a882813041840c807c05211809820c206403c486026085806103201f014485026083081900f806411882241880c8078188a1091880c406403d404284906202a03201e80a444602283081900f882422813041840c807c03241441411c006403d044887001a02a03201f025087002483081900f841241882481880c807d00c11180c405406403d04890a04e002a03201e182823104903101900f301209882481880c807a04a41240c405406403d08490850a10e003201e444126026103101900f80aa02813081880c807c05240920c405406403e048608a0c406203201f015409203101501900f80a483801880a80c807c09409241880c406403e409086085806103201f104843042c03081900f405c02141880a80c807c05500980c405406403c90620920a10e003201f104848906083081900f412482813800a80c807c81440c10b00c206403e10884c806202a03201f084c04826203101900f842a01141880a80c807c05411301c005406403e10a08c206202a03201ea04816406103101900f80a242143041840c807a05301209880c406403e02920c206202a03201f00c502142a03101900f50210a123101880c807c05405c00c405406403d409208506202a03201f083204903101501900f80a242813800a80c807980920c40a10c406403e02a09120e002a03201e422143042c03081900f2111090a1501880c807a81205480c405406403e045048a0c406203201e814816081501501900f40a40a901880a80c807c212048a0c405406403e10905085900e003201e842483025087001900f442422143041840c807c04c210a0c405406403c50842848c406203201f015205806203101900f42120a301880a80c807c214088a0c405406403e105806208a06203201e824484607001501900f806c00e01141500c807c05120c10b00c206403d086088c06202a03201f024304826203101900f121222303800a80c807c04c20920c405406403d014284c06202a03201f015012483101501900f809222303800a80c807c05121221c005406403d40902910c206203201f014905027001501900f80aa04813081880c807c05404980c405406403c50842c08c406203201e812414506203101900f80a882143041840c807a08a05181c005406403e04a11049c006103201e24424824e003081900f241301c00680a80c807a11241241811c006403e029207001a02a03201e242443800d01501900f241409c00680a80c807908e0120a240c406403e10a08c807003403201e824904c07001501900f842601882481880c807a81085480c405406403e20a206083082a03201f205103041841501900f0c1411881421880c807a048a0c40a10c406403c824506205086203201e824426403101501900f051091882421880c807824c11208c405406403d049029206202a03201f025405026103101900f9010a1820c20a80c807c40850c106105406403e045046205086203201ea040c6103101501900f805181811141840c807c03050c41210c406403e014605084506103201f00c0a3104843101900f211409821601840c807c41028908a80c406403c485026085806103201f00c826046203101900f812812823101880c807921031840c405406403c124886108506203201f00c824246203101900f0310a1301880a80c807a11105881811c006403c0c4424906202a03201f025406406103101900f812443013081880c807818c20980c405406403c904c0830e002a03201f00c146046203101900f411842303800a80c807c20620920a10c406403c905028c0e002a03201e10b082283101501900f810c41241421880c807c08a04c210a0c406403c0c6108c0e002a03201e122814886103101900f205809480c20c80c807c210848a0c405406403cc0504920c406203201f015018183101501900f422483104903800c807842911181c005406403c0c6108506202a03201ea03014886103101900f10a10b081880a80c807c05030980c405406403e02502910c206203201f104483041841501900f809109241880a80c807c05031181c005406403d404428506202a03201e40c446802903101900f42220b104903800c807c086083084a06806403d014428506202a03201e40c286023403081900f11210b401481880c807c03052051880c406403e02848910c206203201f009820c21481501900f205808610640b00c8079048a0c41240c406403e04905141900e003201e884484286083081900f221902813081880c807c41440c10b00c206403c246406108506203201f015404283101501900f812443203081880c807c2141210b201c006403c286106044506103201f00c508146203101900f80a80a211880a80c807c03051091880c406403e018846044506103201e182824826203101900f409241882481880c807a04a09141880c406403c908908c0e002a03201e242814286083081900f812091842141880c807a09085840c405406403e018a0848c406203201f00c0a3104483101900f221901842141880c807c03029091880c406403c904284c06202a03201f022823104903101900f902884843041840c807c04850980c405406403e028a0e012206203201e062142483101501900f9010a1821601840c807a20c04c10b00c206403e028907001a02a03201f012813042c03081900f0c1209881421880c807c08a09209880c406403e028908c0e002a03201f084216103101501900f806414143101880c807908a050a1820c206403c484286083082a03201f012142483101501900f406062141880a80c807890850c10b00c206403e023042c03082a03201f00c0a6046203101900f881409821601840c807c80a04c10b00c206403e40a20c04c106103201e242813041841501900f441809820c20a80c807c05406480c405406403c305048a0c406203201e80c904283101501900f086053023101880c807980a09141880c406403e04860a08c406203201f082823102843101900f80a481301880a80c807a050c1209880c406403c485028c0e002a03201e242814887001501900f8090a1821601840c807c20a08c41240c406403c14814c08c406203201e10c0a4246203101900f882242143041840c807814848c41210c406403c82842c08c406203201e424484286083081900f902422143041840c807905085091880c406403e04a05300c406203201f202813041841501900f502062141880a80c807c41210c80a80c406403c216409206202a03201e882143041841501900f80aa040c1880a80c807c41210c106105406403c88602910c206203201e80b802483101501900f842811882481880c807c04e01108c405406403d019208846202a03201f012814887001501900f601181421141840c807911049221840c406403e02890980e002a03201e482444607001501900f880c80a80c41300c807908c04c106105406403c846026085806103201e812413104903101900f20580a443081880c807c05241181c005406403c90890910e002a03201e883083804841501900f241441411c00b00c807c03602240e011406403d04610a406202a03201e242814c07001501900f2110a1820c20a80c807a08a05301c005406403c21828c08c406203201f204843041841501900f412242603800a80c807c20904c41240c406403c906108506202a03201e80c906103101501900f80a482603800a80c807c05242241c005406403c90890980e002a03201e80c907003101501900f50140a443081880c807a80c21480c405406403c90890a04e002a03201f102902142a03101900f501842141880a80c807c03601440e005806403d40910a04c206203201ea04816403101501900f241c01301880a80c807c05031501880c406403c42610a406202a03201e884816806203101900f241c02211880a80c807a81241840c405406403c48842a04e002a03201e063084423101501900f41210a813800a80c807c09221409840c406403e20a10c41240e003201f012212603101501900f809841301880a80c807842a05301c005406403c0c4424c06202a03201ec04485105047001900f031c02141880a80c807818e01108c405406403e02818e006202a03201e483804283101501900f242063801880a80c807818e00980c405406403d10842c08e002a03201e483082603101501900f809842211880a80c807891085181c005406403d016108846202a03201e80b082603101501900f8093020c3800a80c807c05085301c005406403c484187001a02a03201f0120c3800d01501900f1211820c3800a80c8078428c1061c005406403c214187001a02a03201f015044607001501900f80a422813041840c807c05411221c005406403c215204506202a03201f014843041841501900f80a422143041840c807a09121221c005406403d04502910e002a03201e824904607001501900f24210a0c3800a80c807842a05221c005406403c48842910e002a03201ea02212483101501900f80aa02211880a80c807a09241061c005406403c904187001a02a03201f2040c4607001501900fa02821481880a80c807902c81221840c406403e02a406208a06203201e482814187001501900f822822301880a80c807a80c21108c405406403d407004c06202a03201f015407003101501900f501c02141880a80c807c81411841c005406403e40a20c20e002a03201ea040c7003101501900f502483801880a80c807c046083084c06806403e403804841a02a03201f203083800d01501900f902822303800a80c807⟩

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
def w2q0 : List ℕ := [0x195a59e9b2004690aa0282801233e7a4a3e005ec567a1478011a55a9c6de0048d45f01c48017b28a041f2004902d5083c8017be2785bd20060b7ce15378011a5732f7be0048d4c14dfc8017b2a2972d20049033754748017be4018cb20060b830616f801241ba5c83e005efcb280c780182ef89fc2a0060debb03e48011a57523e8a0048d4c91faf8017b2a48b99e0049033f26278017be420d37e0060b8383322801241bc50f0a005efcba527a80182efa942f60060dec2d597801241cebf3b2005efd040ba480182f0d0279e0060df0c8ec18018386c16b0a004695d52b9c801235326eea6005eca92ca61801240cff0886005ef908d0d980182e0e33c72004906f1dfbc8017bf2ebb9d20060bbeaecb7801837b0dc6460049073b98e68017bf4129e7a0060bc34a5e1801837c34aaee0060e1b0f6bc801241d04babe005efd0a3d6780182f0e8eeaa0060df12c0848018386da32160060e1e7b2a18011a5754ddb60008d4c9c77a8007b2a4b58ca0009033fcdf28007be42372aa0020b838daed800241bc7ae36001efcbafa4580082efabe2220020dec37d62800241cee92de001efd04b36f80082f0d2c6ca0020df0d368c8008386c40a36000907413a808007bf42924e20020bc3a477b800837c4b31560020e1b6985680083879ef9ca00090741a27c8007bf42ac4d20020bc3aaf77800837c4cd1460020e1b700528008387a099ba0020e1eb804d8001a5754e1260008d4c9c8568007b2a4b5c3a0009033fcece8007be423761a0020b838dbc9800241bc7b1a6001efcbafb2180082efabe5920020dec37e3e800241cee964e001efd04b44b80082f0d2ca3a0020df0d37688008386c40da6000907413b5c8007bf42928520020bc3a4857800837c4b34c60020e1b6993280083879efd3a00090741a3588007bf42ac8420020bc3ab053800837c4cd4b60020e1b7012e8008387a09d2a0020e1eb81298001a5754e1620008d4c9c8658007b2a4b5c760009033fcedd8007be42376560020b838dbd8800241bc7b1e2001efcbafb3080082efabe5ce0020dec37e4d800241cee968a001efd04b45a80082f0d2ca760020df0d37778008386c40de2000907413b6b8007bf429288e0020bc3a4866800837c4b35020020e1b6994180083879efd7600090741a3678007bf42ac87e0020bc3ab062800837c4cd4f20020e1b7013d8008387a09d660020e1eb8138800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv2q0 : Expands d1q0 d2q0 ar3 :=
  allMoves_ok _ _ _ w2q0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert2q0 : Cert 2 0 d2q0 :=
  advance (by decide) (by decide) cert1q0 complete3 mv2q0
def w3q0 : List ℕ := [0x16eeddcdab8035c2f9e46da00d80b70b54a803811e706b3e00d70e0434ea80360363561fa00e049b8be03803607be66bae00e05b250070803836ba648ea00d70e29117f8036036c8d44e00e049dd9a98803607c79de0200e05b49dd05803836c39bb3e00d8202cc91a803817160ba7e00e0dc1cc0698038387ae04e200cd2c5da3818023bae368712009f63e46cce8023c39989a7a009f86bcf1a88028318a17886008f1109f29f8027e2582f6a600a0c8cc2a2280283801cb57a008f113b18bb8027e26478f1600a0c8fd503e8028380e14dea00a0e1cdcde180234b1775dfe008eeb8dd5c28027d8f928332008f0e665a9c8027e1af4969a00a0c628921f8023c44289a76009f8960f1a7802832331788200a0e007615c8023c44ed32e6009f899217c38028323f610f200a0e0388778802838738077e008d2c5e55658023bae394ea2009f63e51eb28023c399b620a009f86bda38c8028318a44016008f110aa4838027e2585be3600a0c8ccdc0680283801f7d0a008f113bca9f8027e264a56a600a0c8fe02228028380e4157a00a0e1ce7fc5802241d046e42001efd0a2a4880082f0e8a22e0020df12ad658008386d9e59a0020e1e79f82800241d060e32001efd0a924480082f0ea421e0020df1315618008386db858a0020e1e8077e80034b179574e008eeb8e54168027d8f947c82008f0e66d8f08027e1af68fea00a0c62910738023c442a93c6009f89616ffb80283233371d200a0e007dfb08023c44ef2c36009f899296178028323f80a4200a0e03905cc80283873a00ce008907411c6c8007bf428ac920020bc3a2967800837c4ab9060020e1b67a4280083879e817a0009074184688007bf42a4c820020bc3a9163800837c4c58f60020e1b6e23e8008387a0216a000695d4fa788012353262a16005eca92993d801240cfe43f6005ef9089fb580182e0e277e2004906f1ae988017bf2eaf5420060bbeabb93801837b0d01b60049073b67c28017bf411d9ea0060bc3474bd801837c33e65e0060e1b0c598801,0x195a49b7d6010690a5f60b804233e6a1862011ec56394d08041a559995020108d45af54d8047b28901016010902d0fbc58047be26829f60120b7ca08c0804]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv3q0 : Expands d2q0 d3q0 ar3 :=
  allMoves_ok _ _ _ w3q0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert3q0 : Cert 3 0 d3q0 :=
  advance (by decide) (by decide) cert2q0 complete3 mv3q0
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sizeOK : checkSeven d7q0 = true := by decide +kernel
def g1 : List Guide := [⟨0x7ffffff,0x0,[0x1282403ad23048b54a580b259c5994c3d3cdab1d242d31cdb9dbd48ac5ab382a3024bd30ba4298910815cc6dff,0x13083c228d4dac9dad03d45b9b22954b9d84b0a2c4b01dc5239d0b25c4cbdb33a8d32c438cac21910816ffba69,0x3100a84b2dd4dbc55b81d1c20b493dc1ab88242dd2449db829a2c530c8b4a352553cabb345bb2191081333dfbe,0x1589c44805308bbacd1835b8a4d192a4dcb5c2a53a0535ac1aa44bd9b3ab0c045432bacb8d5b21910813beb5d7,0x5138c40385b53cc982bc1b2a0da159cc2a8ca05bb5ac031d4b24d8a9d33d523433c24d5ad53c2191081571e7df,0x3920c34b852b28c831dc1ad8cd2152dc4c5a0bd31db3d4182518cabda2cdc33cb2bd2bc4a322418110817cf7797,0x558941cb89183802bdd12590b533cd12441ac8b3daa55b3cc4b28a59c351ccb4d2a5b18443c25201a8813bffb4e]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through1 : GuidesThrough false d7q0 ar3 1 :=
  nextGuides g1 (emptyGuides _ _ _) (by decide +kernel)
def g3 : List Guide := [⟨0x16ffbfbf,0x3075ebbefa003075f036e2003075e105fa003075e57de200,[0x3c2180c821c8d5833a514b0dc2392d1c212b5458bdc14a81d490b1ac5bdbc84d35bd4abdd2c293188217fce1f,0x4c5183a280bc8952db420130bcada5cd45c00d12b339d844d29b50db95cabbcb32c4534943a1198821b6f1f5,0x4831a23cd1dcb55c1382a09435a4c2a35a8bc30151055ac1bbd8d19434c4d83d4d32bb9cd2a9098820cf3fea,0x2854b89b415b34d5c049a1b25a8bba2d45c0a3cd3201452dc90cd5a2bc320dbacb2c53b43a99010819f9b6d3,0x38a00a459b04155294ba05caa310c5bca494580b2b0529dcba9cb0d5c5b43bb545393cd133c19298821717dfd,0x3a9500b5188412b25c9d049a5ab8c5cad0430cdba5d42014b248abb5c5cd3d32bc42bb3b2bd419210819e9ebef,0x49b8858b0155c1ad831bd2359d0cb449dd28cc203922d4c33bd12a48c03535a3c5bbc5c324a12908199adf3e]⟩,⟨0xf87c,0x69653fa862015e6a5b210601694df73d6e015e5312b6120169653240aa015e6a4db94e01694df66bbe015e5311e462016965316efa015e6a4ce79e01694df7b92e015e531331d201696532bc6a015e6a4e350e01694df6e77e015e5312602201696531eaba015e6a4d635e0169653cf9aa015e6a58724e01,[0xd3cd920c2133449dd39132a44dabc9350a2c5d1b818b43dd055ba8cc5b00003cd1a80a1900003ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through3 : GuidesThrough false d7q0 ar3 3 :=
  nextGuides g3 through1 (by decide +kernel)
def g5 : List Guide := [⟨0x30,0x788c13bf6e018386f846ca017874d8bc3201836fbd438e01788bb2432e01838696ca8a017874773ff201836f5bc74e01788becc0ee018386d1484a017874b1bdb201836f96450e01694dce9f4e025e52ea17f20283876d460a0283703242ce02788c4e3d2e01838732c48a0178751339f201836ff7c14e01694d1f260e025e523a9eb2028386bdccca02836f82c98e02788b72e86e018386576fca01787437e53201836f1c6c8e01788c7efd2e01838763848a01787543f9f201837028814e01,[0x11bb5240b80d5d5824bab14048849dab5a4029d42b4994990c3bcd8d243ab18a100000003]⟩,⟨0x3d77fff,0xc6b0af75e003cba21345e00319d523c160157a2ff8e22003db11a92e6014b8f3e4e52006c4a7604f601,[0xac02a25cd5a314d0c28533a9db989542b39dca10415c8250984d3143c1d44dccb89c38bbb9018b22866b7bf,0x4d2da40c3523b28193a410ab1d815cabd45b02539b9a5015c9b38d584dc44b3b4c3548c94c10188a287d6f5b,0x12c45bd2ca23cb9a2dd30b13ac80dd4a9dcd2401b3018a5c51d48095c5bd013b340cbc380c3101892285bfde7,0x15aac4d34225b81bd8d2b8b2c4cd1882b34d05a1408423d9d1b8d41034cbba159da31cd35c101892286fdafc,0x35424aa8c2ba35d3044a89534993cd831859c213d49a15b841858c953aadb23cc55340b3bc10188a283ef3fc]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through5 : GuidesThrough false d7q0 ar3 5 :=
  nextGuides g5 through3 (by decide +kernel)
def g8 : List Guide := [⟨0x1fee7e7,0x361c8b400a0053388b57aa0431c15933b204361c82503a00533898bf620431c1787aa604751190f566005f20012d16008125595e56011dc61e1a3e043eb075c6b6041dc610b2fe043eb0685f7604,[0x40b39498949b5d51da1280210c53ca3adb14add3b2853241ddd244b8b42cd38c4c1dbbc328280209900f7edf,0xd3183dd4da91b41259d3ba10ab482ba4c5b2d3cc049c23d5a45c80ab2803598c442b54ab53881209900ffbef,0x31409555818bcb22c99405824b10d2bc2594538da9a584bac48aa035bb5531cb53b43c535bc182a09900fbffe,0x58b90b041b5515a511d82a845210cca394332c8c3b9c855c344aa3083cccd9dd3dc25a55b3b982a09900ff7bf]⟩,⟨0x34ae5cf5,0x5f7ce2d6f6043de3e718020035d05180aa01119b8cf6f2055f7cf1b1ee043de3ff7cc6007ba54969ae006965456dba00119b881812055e532bce4a0129be6e34ca04543c5b295e055f2004ad7e05048a5b25320429be5f982a04,[0xa9d3db4230a2b105c5495c2b19cc3d3d5b280a49044a515bc85295c39d3240c858c8b30bbb9081aa1803ffff]⟩,⟨0x2b6c50a1,0x5f7ce352b604048a587076005f7cf0ba6e04048a4f80a6007ba54a4bc60069654b58e20035d045bfea01119b9025a205119b8bade2055e53165c4a015f20012d160569654a61620629be668ffe06048a59dc2204028ad11abe0629be6f21fa0469653cf9aa0629be6f7fce06048a5e53e204028ada0a8e0629be61baba04,[0x305a9940ba3525c98a0418cbd2833d415a2c5cd13493a5d0c4055acb93334503dcb04b9081aa18001fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through8 : GuidesThrough false d7q0 ar3 8 :=
  nextGuides g8 through5 (by decide +kernel)
def g11 : List Guide := [⟨0x1e4c080,0x4115532432004b8f620d0600742f8ed75a04533898bf62047511956d4e00751190f566075f20012d1607361c912376058387aa847a0575119475ce065f2004ad7e061dc61e1a3e04361c82503a071dc6158842063eb06d34ba067511870e16065f1ff745c6066e54a0ed22003eb0685f7604361c8b400a071dc61e7812063eb076248a06,[0x1448db2a3a8532a05c8b45d2b14b9b895d031a4d4041bd4d8c8d405b9b9435cbd1180aa100000ff]⟩,⟨0x1c00400,0x8387aa847a04788aa959ea048387aefc6204788aadd1d20420b411e49e0057a2fb163a007511956d4e075f2005a4fe07361c8cabb6084115548fde08411559079e05361c91237608411559079e084115548fde05017269f1d6008387aefc6205788aadd1d205361c82503a071dc6158842063eb06d34ba067511870e16065f1ff745c606361c91237604411559079e04361c8b400a071dc61e7812063eb076248a06,[0x549dc80bd89319a825d3a05d490c4132d05abc09934b23cc28c2392d34c3d12b2098000000f]⟩,⟨0x1004000,0xc6b0af75e008387aa847a04788aa959ea040c6b214e32008387aefc6204788aadd1d204751190f566075f20012d16070c6b2db5d201788aa959ea088387aa847a08788aadd1d2088387aefc62088387aefc6205788aadd1d205788aadd1d20975119475ce065f2004ad7e06361c8cabb6044115548fde041dc6158842063eb06d34ba06788aa959ea097511870e16065f1ff745c606361c91237604411559079e041dc61e7812063eb076248a06,[0x5131cc35a3cba2a9d5c05c230c811bc358a8123d4c0ad4d93c85a1940bc0811a2b0000003]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through11 : GuidesThrough false d7q0 ar3 11 :=
  nextGuides g11 through8 (by decide +kernel)
def g12 : List Guide := [⟨0xebf6badf,0x29207db1be0460e315461a004692bf4fc2044bc03aceae0506d5a1852a041fe38a00220606d1082fe60472f3d02756055570dca71a02,[0x5102cd8089c159a04351bcb91c2b5a5acd3a58b904b4c233850b3ad4939c52a5c540dd28c4b20a9018afeb57,0x45918551821bc38ca34ad00ac14b1bcda8c148b05a533828da52d214dc4113b99dbdcc5d4320a90187ed4ed,0x105d9d0c34a01bab1bcb55aa094b9c489c5232cd853d0343aa5c53a94a53b28142c2c0cda12089018d23ffa,0x5104a9bc0db1281b2359d3993d5c2cb4c1dc0ad9033aba034d0da54b953c4c4a854825c328a0a101875bcbb,0x1dcab9cd81258d0134539c932c548d8ac39a50c903b3883455a4212b3a1c429b85c052ca320a9018dd57ac,0x1d24d843d8431011b4a9d3ad1449da0a9bc10cd583b243a84d0bb5aa4c51325c24bb0888c1320a9018f09fbf,0x3a0c5049993d8903ad9d048a91ba43532cdda4103c8844adb0d34dac2559a3c54b353a53c320a9018597cbf,0x141bb508cdc122ccda03c353949dad9ad3394db50c43055a8a2a5433bc129a32c82d3a591a0810185b37eb]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through12 : GuidesThrough false d7q0 ar3 12 :=
  nextGuides g12 through11 (by decide +kernel)
def g14 : List Guide := [⟨0xffe9652c,0x7ba5805b26057ba9b9a18e0516768c1dce0519eef6070e04167efeaa9e0519f112aa42041a08b9cd1a0b1a0cf313820b16769096420519eeed16ee04167f0323120519f109ba22041a08b0dd0e0b1a0cea23760b,[0x3a4aa400dc0ba3104d89bcad55c1b3ca95200d5cb135c548a9d15b02c25320395bc1b04bb1a9180a006fdbf,0x3413a18cdd4844828d548a1b82b3a5a3dab0dc29c91d5ab44ac5d139b0c3a24452b0d3c85b181100a00fcffb,0x4508a83dd994d485a09a3ab52304c1ac923390455b5ad4093954bb045b38c59d44a2b3a4a9a1280980bbbdf,0x380d294a192400c3854230dcb5d1aa2344ac809c5ad1338dcd9c4b392ddbd5039d3c5c981a9300a00ff7e4]⟩,⟨0x2a4f2dae7,0x4b49306620404e7425342040a036dbeda040a68cc589a043e9e13f682053f037290420544165d0ec60644490c5ba6067980cb950e0c7d6ebbec2a0b7ded722c5a0b6158d5b66e0c7a238620160b7aa23c60460b4ebccafd0e054eef7a49ee05,[0x3d1dc8994330904a0adbd044c55892528bd8233d1cac582a13b2b14d23b444c34d9804d3dc219298080effed,0x405238b1c015d12b3812a4c18cd3d8b3dd4da9c82344a5d13832cb3dd0ac2c2c9b53dc29124219098080fffd7,0x390da0531aa149b8a85438d8cb5a1c5c8b5055a434b9ab4c5953424a93c31b9c843d41515a990200807e9ff,0x302cc0995813c5ba58152cb09dcd3d0ca32aa1bd84324d34012bd434a0d3b9c4d35bac112a19098080d5ffe]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through14 : GuidesThrough false d7q0 ar3 14 :=
  nextGuides g14 through12 (by decide +kernel)
def g18 : List Guide := [⟨0x41af942c5,0x68a7b84f06067f7e36178209780651248e0682269dd0660c6c30d4c1ae0c5bb95b22220c5bb8f8d5ea0c052c755f72053e44debe62053e45a356d2053b7169fec20d7d52c52aea0d675c99cffa0d675dc0b4a20d7d85e08c120d054603134e053e5e6c723e05678fb531220d3e5f310aae05,[0x1dc3053592cb8d391a43cda5ad4488132c22c8c1db538cd35ca50c0329b953ac9ba1c03b5a108019000ffff]⟩,⟨0x28280445,0x7f3e8def7e0c82593a6ec60e54d48d9ed208764791c09a0e4eec4f891e0c7cdbe0bc6e0e70ca380e420e82593ad6c20e54d48f3ec20876479228960e4eec4eb9260c7cdbe1246a0e70ca38763e0e320081d7ba0d14b6a02876054a23d2641a0d14b6a1c866054a23d4d4020d3432a5bfb60d7c9c99d4be0d7ca7cc0b86004c55f64c160d461654d826057ca7cba38a004c55f8bbfe0d461656781605,[0x55bc8a14b285b98d235cb82955b419902bd4c242d3d8a51c14b433ad88b04c5bd1810aa000000ff]⟩,⟨0xc0000,0x75bba078f60f119a62f5920d2aa1c92bda0d455ba619d60f75bb9310ee0f119a6be5120d2aa1d21b5a0d455b98b1ce0f6889c1ff060e57b41ab7220a5eb5801556052bfec74b4a0e6b91e5f702054668c307220c4668b127be0c75bbaec4f60f119a8072520d2aa1e6a89a0d455bb465d60f6889bd14e60e029becb61e075eb58f45ee052bfec2612a0e6b91f5279a0575bb8f7dee0f119a6e93520d2aa1d4c99a0d455b951ece0f6889ab35460e029bfa1dae075eb581ded6052bfeb0818a0e6b91e7c08205,[0x3c935c2c9d3042924d0093081d13a590dbcda29c55309dc3ca9c0a05bc3a018ab10000003]⟩,⟨0x336f9f9,0x29be5706420629eccd0cba0629be646d6e0629ecda73e6068027ee3e4e0580566444c6053c26d902c60d3c26c723620d20bc9b867e0b20eb118cf60b20bcb1ddca0b20eb27e4420b,[0x49052dd290c5b823940b2a3b015b5a42d2b424bdd18a5cd42c1d3384a138c84cca3b43b58528999809003ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through18 : GuidesThrough false d7q0 ar3 18 :=
  nextGuides g18 through14 (by decide +kernel)
def g21 : List Guide := [⟨0x24fdb935,0x785c3281c20178758a28320171f427603a110a036dbeda046158ae5b5a0c0a68cc589a0440cb3129260640fde07606067a239ec6020b7aa25506320b71f4188542110a039519ee046158d5b66e0c0a68f3b3ae0457b419675a027f233aec4a0d,[0x2389ac05b14d25948d4db243b1dc22c20bd1353ac0813d5acc39d4b029334cc32bd2c8da80018992003ddff,0x39cad95058b29a0bc942a355da31c0b24c2c153c98543a8b4c98d4583a4dbdd15bb3ac2b00010992003ffd7,0x418b21584d4b0a14292a4c03d3da4bdb0a529d13d8d3c2d8304d9bd0b53cc4c14c04302dc32818992003ffef,0x45a14881c55021933b58293a231bdc8ba5d3d1d94ab944b050ad5b1c4aac3430cc45b3d42808992003febd]⟩,⟨0x926acf35,0x4e742534204730d395136116271c04c560c0a68cc589a0440cb2741d60640fdd68eb60644165d0ec60644490c5ba6067ded722c5a0b8387aefc62125f4a3c79e60b5f7cebc6c60b7f0c2ad92a128387aefc620d4eef7a49ee0571f4188542017f23673b060d,[0x4154a283589ba838a5b154c1bb2d8594c533cb52c30dc204d5281cda3d093adc43ac999b3c0a01189001ffff]⟩,⟨0x2065695b,0x411559079e046b33bc972613533ee14146131676584b020466e660bf92117344bb7efe00565163527a0c661559df1e0b593bd6969e0b55f0abbdd20b66cf5e1786134eda82c1a6131c985a47860607eeaeaa4206193986500e006b33bf45de126151ebdeaa1272f3d027560566cf5e17860d,[0x1c235d08390a488522cc05dc93ad1b055c3b4933ca509cb95a42c559ba81c43c0d9ad0c9b128a00003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through21 : GuidesThrough false d7q0 ar3 21 :=
  nextGuides g21 through18 (by decide +kernel)
def g25 : List Guide := [⟨0x18304c20b,0xec6b1b3b6043eb0685f76046b33bc9726131676584b02045aebf314a21146600ef6c2044a56f5a78a0c1d57b23fee0b1a0c8767220b8387aefc620b66cf5e178613494f237a56134eda82c1a6137e23bfa77e0607eeaeaa4206495d1088ca128387aefc62146b92d3a682145afef4d1760572f3d0275605533ee141460d7e0a3534fe1459d537e72a01661559df1e144eda82c1a60d,[0x39b548dd1c923840a09dc3a03a8dcb32c5b8805d314aa0449b5144b55aac4a153da3102291880007ff]⟩,⟨0xa9020823,0x30a89fbe320430d715c4aa04788a9f729a13785c296c2213470c77504e116d0c7cab22046d3af2b19a0438e48d94660b3913039ade0b483aaed58a13480c38cf121335d26fcaae063600e5d1260675487e0096157576f4070e155a0e4d195e065a3cc31fd606785c2c1ada1238e48d9466153913039ade157576f4070e1443c3f195760575487e00961443f2679bee0514d96103da023913039ade1438e48d946614480c38cf120d,[0x3da308212984bd8841cdd3d28bcc122d9521543985b4c3501599b40acc8a20d3c5992b08200001ff]⟩,⟨0x280010208,0x184de6075204788a9f729a13470c77504e116cd9cc5222041586cc4d220c6ff967de321538e48d94660b3913039ade0b3b0fc3a0e2160f599f03221575487e00960b483aaed58a137576f4070e0b8387aefc621635d26fcaae063600e5d1260675487e0096157576f4070e155a0e4d195e065a3cc31fd606785c2c1ada120ba84ff16a1238e48d9466153913039ade157576f4070e1443c3f195760575487e009614785c296c220d0aa89c034e013913039ade1438e48d946614480c38cf120d,[0xa4103ad819953d1d4da040258cb92c2b4bd849940bb55b2d0ca433d4cd5bc0a2b118000001f]⟩,⟨0x29000800,0x253f02c420402b94ec602046158ae5b5a0c6fc1f996f2006fa8a1f0820044165d0ec60644490c5ba60671dae49dc21771f43c4432178387aefc62138354ffaf821359cce2c78e0b71dae49dc21659ff92146e0b5f4a3c79e6155f7cebc6c6158387965fea127f23673b06137a238620160b787150403a167ef0b7ee26137aa23c60460b6fc1f4a34a1159cce2c78e1559ff92146e155f7cebc6c6148387aefc620d5f4a3c79e614,[0x2c8189148da18453c823450d33a158bb1dab45b9029bda5049c592d3a44bd29a3100800000f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through25 : GuidesThrough false d7q0 ar3 25 :=
  nextGuides g25 through21 (by decide +kernel)
def g29 : List Guide := [⟨0x2a3bad54,0x7ba54a4bc6007ba7627712116258750e2615616ad445ba1371c5959aca066fcaf1d7ba09798e91c0d2137b208683960e65b48f1abe0765ae46c4fe1479e8d4ad660f66cdaad4e20622b7cb5a6e1565a3aa2e1e146b4cabb24e13,[0x31c55b0985bc80b9aa0434c2db24d130dc83c151a955ab842392a49d5b93d1345b4c3b224210a980800ffff]⟩,⟨0x2202a3413,0x6d0c69c836130a31e4b106190a07b1b91a136d0c72b7b6130a31f6901a191daf7d2586116d36b23236007bdcd50d2e086e33ed8d5619834916b13e080eda7d13c20f203e915cea0e3a81d303c2143b9b04ad0e176d36b71c5619317f213e7214164be423be156d36b71c560040e69e90ea066e33e8a3361935d262631e07164bf18bb21535d26fcaae06,[0x20b94a55b3840312885b9531d00ac49adc050c95c23c51a94bddc34a9a54c5d24bbd289a31000007ff]⟩,⟨0x11058e0b05,0x40e6abf87a016d0c69c836130a31e4b106196d369cc022196d0c72b7b6130a31f6901a196d36ae9f36191daf76f922096f914a731e077569560c6e07570bbdc3260e7daef45746167daf0f2616166dd7016b4e15785a16b03e1a8387aa847a1a35d262631e0640e69e90ea06756969b4ee076dd70ed34215785a1b28261a8387aefc621a35d26fcaae0640e6abf87a0675695c4dd607,[0x3b42b5a2d00b95cd59c0230a2cdb13c923c41d8d31d00b4bc10538ac49c8153ddc15cb1081a9a0001fff]⟩,⟨0x480200e05,0x48a227be2163de3c9f9ca14048b7a86a6163de4bfb85614048b29b1c21622cf4e651e1b5071ef0bb607512c01a3561a22d012fd8e1b5072b3a42607512cc63bc61a28d7930bb6113de4dc85c61622cf50050e1b7bbae5b2720729ee5731aa002645e877161922d0149d7e1b7bbbaa4ae20729ee260b8e002645b750fa195f7b77211e085f7c3bb98e08536c1f8abe1a536ce4232e1a252f24512219252ef32b06196f0be8c6da0f,[0x4a3d301b0ac490c0299adb903905d4a581a43d0b54dc145bd0b0a4dd12bc2ccd5909a32800000ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through29 : GuidesThrough false d7q0 ar3 29 :=
  nextGuides g29 through25 (by decide +kernel)
def g32 : List Guide := [⟨0x4900200008,0x2e211ef376130d01fb56ea130a03dc944a15263c8d822e152e21806fb6130d025cd32a1322cf88e2de1b7bbae41282075071ef0bb607693a6ab0be1b22d04d7b4e1b04e8194a320611f94b1bf206693b2f492e1b0a049aacfa15263d4b9ade1522cf50050e1b04e8bf03d20611f9f0d59206693a31d2ee1b307765145201252e2b52b619464d4eef4219536cab455e1a6c8f85c54a1a252ef32b0619464e16c792195f7b75812e0a04e8194a3207536ce5c31e1a6c8fc0430a1a04e8bf03d207536ce5c31e1b823b32e2e6106c8fc0430a1b,[0x105a042b4aa459a3139b5100cb9ad00d8c4bdd03cd8d421b54150b9a5ccd3c091aa30000001f]⟩,⟨0x408420,0x194eba9dea193a39e540f213191549c46e192215c169ca1979ed11799a016cef6b63ca0e4754ba0bc61b6fa237a6060e749d92a5560e36b5d1ea7a13450e4825761b7dac7d15f2067eae58ec1a06499ea7fb56194dfe584192137dac7d15f2074a7e1852fe194858e894821a31396d9b96134858e894821b7aced4429a157b7aba94ba077b63b52f6e06450e4825761a5261dc18f2137b7aba94ba064965376a0a195265af0f66197e19749d061538fa4cce3e1a5e88336102153b40beb48e1a3c44ed3d4a1a,[0x4a143b052909d5980cc3250c5b8d94dc389a29581ad52cdb0242b2493bbcc1aa3100800000f]⟩,⟨0x2000,0x6d0c69c836130a31e4b106196d369cc022190a07b1b91a136d0c72b7b6130a31f6901a196d36ae9f36190a07baa89a1322bc02d756086fcaf1d7ba08019578f3b6190195788156000ca9b5218219785a1b28261b203e9ec4ca0e570bbdc3260e8387aefc621b40e6abf87a117daf0f26161776825587021d74af919b0e1a35d262631e075f51d672f61a6dd704ff0214785a1b28261a8387aefc621a164be7b7721435d26fcaae0640e6abf87a06019578815619019578f3b6000ca9b4af2219,[0x1b382a04ad4390a4dab51842059cd0d14c583dc23930cadc33b1d10dc3909b2280000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through32 : GuidesThrough false d7q0 ar3 32 :=
  nextGuides g32 through29 (by decide +kernel)
def g36 : List Guide := [⟨0x1,0xb1c062d5a1657a7456b821c0b1d5e381e1657a71445661c0b1d3e89561657a78940e61c23e3fa55621b7bbae4128207529f77579e07693a6ab0be1b23e4beedd21b7bbba8aaf20752a03bf00e07693b2f492e1b0b1d41613a1657a788d8ea1c23e3fbf5521b7bbae5b27207529f78f78e07693a6c50ae1b23e4c08dc21b7bbbaa4ae20752a03d8ffe07693b30e91e1b3cb784330e037bc9a9da861c5e52b6d2ca1c7bc978b46a1c5e5285acae1c7bc9edafea1c5e52faa82e1c836f296b1e07836fee038e077bc9ed47ee1c5e52fa40321c836f2b0b0e07836fefa37e076c8efa0aaa1b6c8fbea31a1b6c8efbaa9a1b6c8fc0430a1b,[0xd19b943dacca4305258448bb5cd40a82c8b15bd921bd04401b153522bab021188000001]⟩,⟨0x50,0x8387aa847a1983858de146198387aefc6219838592592e1932914e170e1c07ffcb4b821a7a8074bfb21408083dd8521a7a8b03efb6146fc27f4aea086fcaf1d7ba083b9ae9de3e1a3ba35c6b0e1a1905fc89ce191903dfe69a19798e91c0d2181a1f13cc0a191a1cf728d6193a40eb9ee61c83492a59be148353b989c21456c60ce4ba0f5ae5dbb7d6085aee4e44a6083af884e8e6182d13aff5f61c65a3aa2e1e1465ae395e2214,[0x3c9928922014d0a035d4c2ad45895c3539c835d1bc8c21abb1c83d5c0bc0a9b0210000003]⟩,⟨0x781fc0ff,0x5e071eefd2025e640afcc2025e6a60e65e02836c3ab2be12787147506a128354ffaf8212785a0c4d2e1283571c52b612785c28f06212836c3952661278714ae3ba128354fe4f2a12785a0fe07e1283571af25e12785c2c83b212,[0x2a19c88d2c0253c05acb259d5b9522b30cbc2143b59bdc318c8515cb0c3a92cdad3b4502cc3a801091a007ffff]⟩,⟨0x71feabf,0x3c0d55142a183bf61a10ee183bf836b42218836c3ab2be188354ffaf821883571c52b6183af44ba27e183add109f42183adf2d4276187bbc80d71a187ba545d3de187ba76277121816d3c96e6a22,[0x44ab8813450814d93c548b29dd03caa5cd30533c0da318a2dd423b5a8413bc2b224a2da2bcd4c191980900fffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through36 : GuidesThrough false d7q0 ar3 36 :=
  nextGuides g36 through32 (by decide +kernel)
def g38 : List Guide := [⟨0x772dcb7,0x6f93996bf2176fc20f726a17785c28f06217788a9ef6da17785c31e03217788aa7e6aa176e7a698d8e176ea8df9406177abcc211d6237abccb01e2237f213440862372deb154ee17730d275b66177bd5dcf572237f214a97d22372deba44be17730d304b3617838592592e23,[0x5b5429a993b94d90352382d80c4b3cb450cdb451a1c04da2d23a8d044b19a3ba4db2d5b42100899003dff9,0xc9aa33293990d94543dca2a050bb3d5b54a9c3b585c1a54adb3c54881a0c5b9ab448d22a1000990037aff,0x18135c8859bc1d2c8a53c31c0d4a01355cbc28d5b5232b845da8a34b829aa31ac3da53c4a101099002ff7e,0xa04c3ba0a849a359c1d0339ab4d0d31c594d3a2c2b9535c01540da84b2438b254dd8db3a9010a1801ffb7]⟩,⟨0x555ffaa7,0x71c3a99a861171dae49dc21171df1de42a11836c221646128354e7130a12835703b63e1271c37d7b0e1171dab87e4a1171def1c4b2118387ad9c0a226fc402bea622,[0x380d290438a15cd20dc3a5314134a83b1d5caadca5324b3dd1b5c0a84b14d8c12c283c452818198a100ff9bf,0x1259c8812530a90b535a3cc42cbb58343d953dd42a1ba44d0c9d2bd814c10bc30b585328428198a101f8fef,0x4a53390bc0a4d382902c25b52900b3dc1dd13543258db04249d8ac843d945392bcabcaacb518198a10177ef7,0x3950c21cb825cc8b9d932528280943dc31ad135a0c2d481a31a8358d43c915cdbcc3c3dbcd428318a101bfff9]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through38 : GuidesThrough false d7q0 ar3 38 :=
  nextGuides g38 through36 (by decide +kernel)
def g39 : List Guide := [⟨0x2cbcb3967,0x785a16b03e01787151b37a0183857ce72e25836c33f5e6128354f8f2aa128385786f4625836c221646128354e7130a12838592592e25836c395266128354fe4f2a1283858b9c56227ef2a709ce1283858de14625836c2772c6128354ec6f8a12838590f8d6227ef2b95b2e12,[0x2d10da040aa1bcc81bb1d20598b45d3dc99455c8a124b3dc03381528c2cd2cbbad14945a8310a180fd8bb,0x83d1b200a9254195bada185431cbd8cc59adcc0a34a152b85d10cbc343ccc5145d282c828310a1805ffe6,0x90351c24ba1d1010cc25ab9db0a9839b94d2b8c23db252cc2cdc00d35ddc94d049403d28310a180e27df,0x5ca1d120c3b3d49022c1b48381d8ac35495ba8da4c13582d48b02d145b2388c53a53cc55a8190a180bfa7d,0x204b8b09bc195a945add184a481d2b8d35c32c20d5b94d2034509483b41c55a5c24a92dba8310a180bff39]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through39 : GuidesThrough false d7q0 ar3 39 :=
  nextGuides g39 through38 (by decide +kernel)
def g41 : List Guide := [⟨0x57fd740ff,0x787147506a13785a0c4d2e13787147cc2a13785a0cc8ee130bd6d1d166183e2705bdfa0b3e3e40c1360b48259a5cd216785c2e09da250bd6d4a94a1222b730617623,[0x54ac351818c20bd95c3c1a8a04b3a355cc213b4a8558da8d23cb3add202a31dcb44aabd48210990118fed65f,0x5a449a80a0983db54230d433ca1492a35d11cd4385a8b3d42dab3dd403cad4bcb2c38cd8109901a0997beb,0x23ddad0c80853cd2b12d841a14b513a31c0ab05413c8d9cbac5c1cdb11b4b5440409dbb0109a02a067adb6,0x342bc811a1a4b58a25c55038b4494c528dbad0438b4d909dbd293d4843255b2183d91344b109a81a0a5ed7d,0x2bcc813820b1dc13253384251c8d9a28dd3d0db4102bcb5d44ad9c48522348d341dc13c18909a81207b7f94,0x2358c04c2b8ad12843a5d01a14bb5d24b98c9d00942db2b1c58993584c494bba2555b944d109b02a0df69e9,0x3adb2481aa2b054a1545c105bcb258cd23c01d4b43a890c59ad1b4155b83c9d3c358b1139b0109882a0be97fd,0x2dd424823994585cbcd20c0312a5a3b0acd50b81b144db1dd43935402a92b2c4b1bbb2953d909881a05ffaab]⟩,⟨0xa9c307fb,0x40e689ac660640fdc4afa20619ef41b91a141a1db7bf92146262f7d5ea0c72e39383a61573407f909615785a0c4d2e27787147506a2778758096d227312be2fbba2571c5c63dba18344685b2a227345dc0b5de273461f9fc4627838592592e2522e5a667ee23,[0x3d995a0d01cc5020c293a083b42cd314dbacd02dc325318bdac33c858c29542bdc2cb4b534a2189019003ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through41 : GuidesThrough false d7q0 ar3 41 :=
  nextGuides g41 through39 (by decide +kernel)
def g45 : List Guide := [⟨0x145d39203,0x7d3dbef342187d3ba2500e186f0f4393fa183629d6d8fa28362e101f6228199fbe1096116f0f0d849a276f112a27ce276c903baefa0c362e462ec2286f1196468e277d8d6b9a3a0571767b5556137d8f883d6e0571745eb222132336ca843e237e72acd47e253291b9579e273293d5fad2277e6e738e16287e72acd47e286e2d7270fe22,[0x20b1d150bda0c04c2343ab4d3184adcad13905c48bb594ba80d2c5b1022aa542c5bc34d181198a0003fff]⟩,⟨0xa48329010,0x73404c293627734268cc6a2710fe3f954e291108cec55229329623c34625584d154faa147bef9e0c3a2858514e9612147bf3d752a2281d8628458a236e2d7270fe223291ea7cde28329623c346287342d4eb2a271109a702d2297a7059b9520d7bf40d620228329659d2a6281ba0bb635223584d70e5ae153629a5b3ba277d3269d11a295855e3727e15362bc256ee277d3cf9011e297bf3d752a2257a7492ffba233629dbc31a17362e15098217,[0x231bcaa8db843104d585249c4c59d10a9b50b894303a5d5884233c2ca1d91d4cb43920a90180003ff]⟩,⟨0x10000038,0x2089ddb1c61520e6c9beb615480c38cf1228483aaed58a2822b513be422722cc4ec17e271d3e918d9e156f98428ada0b1d9b7d9a8e156ff52e97ca0b7bd7f520be163b8f78b84a2a3c039fc8762a3c0c1255462a3c26acba9a2377f3852b66297867ac3b922978701ec86229838592592e231d37997506271d4ed47842273b0da348ee234175b58676286e11a12f5a2941a42b8cee286e85c83f86296e8e3acc562917ead10bda2231adb87b7e2a3221df8baa2a322a52187a2a,[0x54390c8c82d851cac2d9b8812dc53b5421c5820bd31218b395cb25d484bc5192300a800000f]⟩,⟨0x40000000,0x55e83931020b55f0abbdd20b329608818a256e0f8dc386271937339d7a2b6e11aa66ba27193b6ce3e22b189dea32aa1479345559262a30933192aa0b18a223791214793ee4892a2a309ba41f7a0b193b6ce3e22379f4d34dca25309290467a273094ace9ae270fcbc75eea2a0fd6568eee2a6e143328ae166e1216857a27193ba2f3422b342aa5bc9e0d793fbcc6aa2a309735aba216309519086e270fd72ecc6e2a7a7059b952287a7492ffba287e72c07cfe23827cb829e22982874759e6291ba0bb635223104b73b0c629342aa5bc9e28105602e0ca29342edf030628,[0x3592a05288245a3d48d5c4b810b844d9c1cd11cb39255cc2132ba89b439b128a00000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through45 : GuidesThrough false d7q0 ar3 45 :=
  nextGuides g45 through41 (by decide +kernel)
def g47 : List Guide := [⟨0x17dfb6db3,0x7d40433d12136f137cda62186c9258522e0c83858de1462944b1e7a7f20679f09e7ee6266f0f0d849a27087f34e1b20071744cd2322779f2809b3612,[0x290a44adbd0224490559bc331d3c3a1590b4c05d5cbab1d41b55bc8a81b49bcb03154590c89928820b5ef6e,0xac4d1358a4881822cd1843ddbb0c153382b23cd5bb4855c2125bc2d32422a0c15d2c38acab19910818ee9ef7,0x3a04b10a59cbc29ba555c82c455b12c2580b42b9d341d05cbd952cb09b8223acdb1504bb0b409910820df79bb,0x20d2880429bd5949c0d0324bd9babacb5b144bd8d45b94ab54b15a0d29a42c24c03335c53a19008183bf3cd,0x4538290a2bc88581a44b045ab5d0a14ad18b3cd2dad4359bc918dd34bc1a3043b1033dd4c2a191082073f75d,0x3a0b594d3504289d281a485b448d932cc02dd43b25c04bb2529438a4d42ad48d92a223b8bdb199108185d77fb]⟩,⟨0x6a83c1ff,0x29bc51b18a0629be6e54be060b3f9b97e62d0b3d7ef4b22d35d05180aa0635d26e23de06480a1c2bde28785a0cc8ee2817539b67062d17517ec3d22d17c7c69d622d43c1d4f2420517d0392a322d43c3f195760523ce25328e167867acb7522d78701f44222d7875842a221217d59e103212785a153cfe16,[0x33980dc81a2b8d34dc1bb2d134d842cd583ac941da538a3d41895a35448031532408a434dbca0a9118003ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through47 : GuidesThrough false d7q0 ar3 47 :=
  nextGuides g47 through45 (by decide +kernel)
def g50 : List Guide := [⟨0x66fe5b96,0x5c216a3a42008387aa847a0502dde89c362d55aabb20ba0602de0c5b122d55aabf98a20644b1e2c8220b74a69f46fe2d74a6a3bee60b39c472e5ae2844b1ebb7de0b74a6a3bee62d74a69f46fe0b39c484c51228,[0x3b09a340aa4c8d4294da8b9ac051513cb5dbcd43252d8433c59d38235d142ac8c85b9cab0012198900df7df,0x453105b10b8c0a9d42548d904a415dba4ab29cdbb4dbaa3051a2b54b84491d40c388455c3b001aa18900ffdef,0x1588340cba9d3da9d4c3589201cbc523c5cc509bb33a2840d9acd58323155ca2504c3cb50012a18900e3fbf,0xc2d05d9b83a4a132b10ac59cd42815245ba348d5ac488353bdb1d4c008d132ac5ca3b1b22812198900ffefa]⟩,⟨0x103fb1b0e,0x52390f9bce04533898bf620402dde89c362d06dc0d2a862d751190f56613741207d1d213319d523c1606329cdb5faa06828825d8ce2f8387aefc622f763f815762268153c1ea2e2738f9966b762f3af8a8b29e2f1463dc0d62298153cad9fe271463dc0d622d136452e9ce2d1363d32f860c67ee0211960c,[0x4bd10c501c19b8c9014d40daa5bc3243b5d0b1dacb5a00cad5ab24d03db49541bc203b1a43902a189001ffff]⟩,⟨0x49c9b29aa,0x828825d8ce048387aefc6204059fea96ca2d09b5ec56762d7251dc2e9a2d7251ed3df21231f20a424e2f15c9c58e362d7251efadda2d059ffe3a2212828825d8ce30059ffe3f4a2d09b5fffef62d7a68ab031e2f52390f9bce307a15013f7627319e6088f627793637992a056d2237576e133cd35ca57a05,[0x2392c212b54c82ba0558bc31d8d28b4dd2c31c4a058d04314c39d015c8b3b4bdbd23c31d8901909a2801ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through50 : GuidesThrough false d7q0 ar3 50 :=
  nextGuides g50 through47 (by decide +kernel)
def g54 : List Guide := [⟨0x2103f9b0e,0x8387aefc620506dc0d2a862d8387aa847a30751190f5660d741207d1d21306dc30e9622d828825d8ce307511956d4e130ef1f24aae0b17ead233661482882160e62f8387aa847a2f20859824662e754004b6ee267e65eb431a3180164530ee29825353fd92277a67cfa4fe317e65f4334e31097471ba2e127410bd21ba27,[0x3a33089d84c183d1142db54cd013d8a2da40b52849c41235ada54812bc88d45b43bb543b3992a018800ffff]⟩,⟨0x1083f10e4,0x828825d8ce053eb0685f760406dc0d2a862d82882160e630741207d1d21302de0c5b122d06dc30e9622d828825d8ce3044c1bb8e820d74120c49ba136fa8f35e9a0b4d708fc1aa2f20859824662e754004b6ee268387aefc6232828825d8ce3282534b0dc2274c457522c2314e448769ea3109749578921280164530ee2982882160e632825353fd92274e447e7aa631,[0x1cbd9308290c531c3c584ba3a12d98d2d09dc845134a4d3c05b32dd49008c3b4dd2c1c221a9008001fff]⟩,⟨0x421e41102,0x82882160e6058387aa847a0502dde89c362d06dc0d2a862d82882160e630751190f56613332df4f3f20b06dc30e9622d828825d8ce3074120c49ba1315ebb6fc32158387aefc622f20857d55462e8387aefc6232828825d8ce322b98d708f2277a67c6b4ca317e65eb431a3145d87e56b21282882160e63380164530ee298387aa847a3282882160e632825353fd92274c45711d9e304e447e7aa6316cea727f66068387aefc6233828825d8ce33803be61dfe28,[0x54a0bc14084930d4999284dc385a528c35d0badbb59bd0314a29b5c03d5c49b331b829a21080003ff]⟩,⟨0x1300200086,0x3a3905f3f20c31b7e6dd3e161742b57206272f9d51adde2730305902762946b0cd8646261795b30a9a323c86501c262d0b6864ecae320b6864ecae33618de674a62d0b6864ebd22f37f850adae311795b309be050a4f4fd9d213742819ab7631167c9df7be130b6864ecae341795b30a9a341795b309be323c86501f962d0b6864ebd2320b6864ebd233618de678162d0b6864ecae2f37f850af66311795b30a9a050a4f4fd8f613742819ad2e31167c9df6e2130b6864ebd2341795b309be341795b309be30,[0x2481dd5cb33932a9dcd0430a1dbc1030a9bc5a154d0a02cbc15bd410a08bd4c590a182b000007f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through54 : GuidesThrough false d7q0 ar3 54 :=
  nextGuides g54 through50 (by decide +kernel)
def g58 : List Guide := [⟨0x40c0030000,0x7dbd8864d21359336409ce0b4d708fc1aa2f7dbb6bc19e13593bd6969e0b4d72ac64de2f33e04647362709658d99f6314e7235161233096e0026c6314e701872de337d4047b536264d72ac64de344e72351612344d708fc1aa344e701872de3478245de25a2e399b4cf53e357b233f1eea0d4e701872de057acce063062d82c92828862d4e72351612057ad552efd62d82d19ab5562d715d415e46277b896b41760d4d72ac64de324d708fc1aa3216873e09162907800bb7ce304d72ac64de3307887e449e304d708fc1aa33,[0x4b22c0d145983948a83991cc5451325dbca512083dc85d1b2a3bb28dc5bcd41a2b081000001f]⟩,⟨0x8008080000,0x8041378586050b3d7ef4b22d787147506a130b9a6b01a22d8058720d02308058720d023480413709c63483707301a62780587288c23278edb5ae9e3180413785863217d02f0a2a360b3d829f222d787147cc2a130b9a6eac122d80587288c23080587288c23480413785863416d3ca8ade1780413709c62f8058720d022f22b513be422e788a9dcf3a26480c479542127aa2292a26298058720d023380413709c63371367637d235837073f926278058720d023278edb6d9ae3180413709c63217d02ec1fa36480c43ead2127aa2276eb62980587288c233804137858633713677b56235,[0xd91b1d10d09d94a4c3ac23c851ba2cdc04ac58120b533d0228dc32bbc3822b1098000007]⟩,⟨0x2ae5f9b3,0x53b80e541e2f53bc479a862f8387aa847a2d83858de1462d8387aefc622d838592592e2d6f113317ee2e4e236a6ece304e23617eae30838592592e2944afcf7ca60644b1ec1fda067d3e2699de2879f09a076225,[0x5402a20c9b3da89ac83ad8d23423854932584d359ac5bb4c19598543b0cdd3a8bd2c4d42cbc3119100a007ffff]⟩,⟨0x6a365665,0x59336409ce0b79e6e3570a38593bd6969e0b79ef55e3da384dedcbf90e334defe89c42333b5ee810ea2879f4d34dca254e6d8fb0ea324e6fac541e327229be1b4e1179f06430ba3836b63e32ca358387aefc623682af9a09de3882b80c96ae387e0a3534fe2a540490086e345406acaba234,[0x40d5ab2291300d81238acb3d25cd2c185b524b894c582cb845b51c3caba0c253c95342b589819892000ffff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through58 : GuidesThrough false d7q0 ar3 58 :=
  nextGuides g58 through54 (by decide +kernel)
def g61 : List Guide := [⟨0x13813813,0x70971a9fca2c1bf10fb902251b9bc4e8fa33038d76b5b63205fb4a22f63903946ecf3e116468f3fd8238402e8b287e380f6f6741ce342a38c559ba391b9bc4e9d633038d76b6923205fb4a27423903946ed01a116468f400f238402e8b2bee380f6f6742aa342a38c55e06392cf5a46f2e3536335250123605fb4a279239,[0x5285aa49b592c8c38c043d0293a4d312398d5cc11b4c55ba0858a3414b984d583433190821a80007ff]⟩,⟨0x4406080,0x2fb203125e3a7c8e42bb7e3a2fb2655e963a7c8ea507b63a0b4bb52cd6273076bbc8de2b19afe16e5a3302ba8efea632022103138a1119b01294763302bac024c23202213439a6113e9e7ef202252514906b7a39453425fa52382515862a06394534ea92c2380d1c2148c2340d1c526ede342fb239229a3a7c8e78cbba3a2fc7515e9a35348e3698d2360eb52ab84a0d251568ac6a394535344b7e381dadd1af0e250423e32886396624d3e386380424d8e712396625987bf638,[0x2a5481bb41201aa15d5ca8c3103d48a40da538cc1db3c0d5a985b44b84c53c918832a000001f]⟩,⟨0x19cc6ccc7,0x29be6f7fce068025c33be2300b3d829f222d17539f8d363815217255520c8387ae04e21722bc04a0d6140b3d829f22298387ae04e22e37c94bae462f35d26fcaae06480a19e00e280b3f9f425638787147506a26175182ea0229785a0c4d2e2837add5232230175182ea022d482154e34a265f20012d1614,[0x1448b98192895d203dc249a45cd00b50328bc9a343d15cb55c1abb2cc588ba0144d2382a82311880339ff,0x45b3818248991538c8d9d2a90d5823b4d28c01b95cc3225cb529c5295a3ba43d404dcbc02823118801ffde,0x498bad4190dc813ca5409dda30812bb025d2893b024d45358241cac5d13bab9dd443cc2a823118802ef3f,0x40955998104c3d20a32d9c5abb4148c8d3a5a91cd03a332583a9d2bd13c88cc540585c4a823118803f6ed]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through61 : GuidesThrough false d7q0 ar3 61 :=
  nextGuides g61 through58 (by decide +kernel)
def g64 : List Guide := [⟨0x1448fc4805,0x4bbb9569863355e83931020b4bbdb20cba3355f0abbdd20b32963e90ea2848f01ac9563248f2376c8a3230952eedaa27600b8e9a523a584d154faa146e13f5f2ae3c58514e9612146e0fbcac463c15edd39f662a7d4047b536260fd72ecc6e2a3ba48d2eaa3b584d70e5ae156e13fd194e3c5855e3727e156e0fc3d2e63c7e0a3534fe397bf40d620226794221cf622470794556b63c70750c104e3c16873e09162a4a22b7c16a344a24d4649e34,[0x93cb039558218828d9b52dc49dc0a153a449524482c1cb82a32cdb54419513d8cbbd899aa30810003fff]⟩,⟨0x4a1288905,0x2089ddb1c6158025c33be23217d02f0a2a3617d02f0a2a398387ae04e23c75119475ce14785c28f0620d3221df8baa2a3c039c85263d37add764a23404f276281a3b8387aefc623c7515ceb3b60b8387aefc621641a64ce6b2283bea4822063d483aaed58a24383525c5023a3b0fc3a0e23c3add1454023c788a9dcf3a267a99dbb37a2a6c53b764063d3e35fa960a2a43c1d4f2423317c7c638d63d65229d3df2353c26acba9a2671df1e892a276c53b643463d,[0x5b844d141b53b011b1ab8498c15aa50a5c9a2d881344d2b482453cd2db5a5bc4d25ba8a090180007ff]⟩,⟨0xf15ff3b1,0x16764e8b261379421eaec2138387aefc622d256aeb9fb20c6b33c9fede1955f0a745860b06d0fc2002316c091ea8be2d4ef01644de0082eeb52fc21323d96b255e2d,[0x33dd8c219d034929054c218ab543c3a2d841a4add2cb53da1d24b8c35cb1baab4b9c05d23a9811088100fffed,0x25d04a8d9bdac0549c3381389b4d344d592844a5bd133842a2b0a54bdab3224353dc48a241191088181afbbf,0x328d203d8d1a81394bc205c3b509c9a5b5850cb2c1ab5c4d2245c8b2d44045bb2c9d03c9cba991208101ffe5f,0x2958d49a3b0440b4841ad151a3cddba4981544bb2a433d5a934ad895219ab5bc35d485baac009208181fbff2]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through64 : GuidesThrough false d7q0 ar3 64 :=
  nextGuides g64 through61 (by decide +kernel)
def g69 : List Guide := [⟨0x84645e37,0x828825d8ce042688db9a2604059fea96ca3f7251dc2e9a3f6e53c8afa213722954ce6e044dee02086e307ba58224a63010815a38d63f15c9c58e363f032058f336137ba58224a604722954ce6e307ba54c15463171205be5be13828825d8ce3009b5fffef63f6f91beada630711f8641663f52390f9bce30,[0x58a949b045380dc19c3a8341abca2a35c9d21030cd3bb505ca0cd2133db454d38d42dc59120a9018007fff]⟩,⟨0x12f0a6e5,0x383420c4363f07ed7c6b963f6dd4765bd20b47ac00d63a33444a6e5ca63f256a81dece0b0b53b6a752331403ca04063f3a8be393ea3f07ee41032a017547d7dee60e469d8caa123f3c1fa142ca0b0a32ad322a3f300dfa348e0b16445648523f3a003865d23309b9974d12333ec6f612ce0e,[0x48b01915313c5c8a3d0c5dab491b82a3118bc4a5285ac1d8d3cd24d9b4d443a45435d32420298090007fff]⟩,⟨0x526e65662,0x647677ed1a3f3679f83d7e0e4c3d10a0b60e483557c0063f37ead4e06e3f43cbeaf8c60479341f49c63f623ecca5420409baa5641e2f6dda5a3b722f147319122a334e257853a2332b65bba022414128d5c91a412b9d77218a1579341f49c60b59556c96121537ead4e06e0b,[0x51439c8a3809dc4d19da8d1330545babb4a5b044a15212b54caa583143ab1ab980cbddbd040922809801ffff]⟩,⟨0x428b78e85,0x7c84f4055a05580c7243fe41018d1af75a2f232d8d7d0e13079cc139162f4858f852323f3e3562297e3f6c1d60a07a4230eefd3ba24231088ae7fe0b30eefc57d2043bce560bb20d03440190ae2d4433f7f1da0b30eefc57d231055d3e168a2f3148d033fa306ba49b4f463f12739eed3e33,[0x490b1ba55dc29ab4c08dcad038c9dc033a525284bb12bb52441251b03d0dc4dc381349d8181a1128800ffff]⟩,⟨0x8731c1f2,0x5da036639a008387aefc620401a1c6087a3f6e53b7a04a3f35efd6540a0b1896f8422a437fa3a4e9762f782903478206059ffe3a22138387aefc62318387aefc622f610e3ed806427fe1051552433e99c31a4a42650bbb8daa43715d45d58e3e533898bf62303c26bd65a20b4dee02086e3067ee3d0b160c,[0x38ad84255c9109cc2cba433455d5a0b2b81d12dcc1b13cdd2c24b03ad19cbb9341359a85018a0108007fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through69 : GuidesThrough false d7q0 ar3 69 :=
  nextGuides g69 through64 (by decide +kernel)
def g73 : List Guide := [⟨0x22e58f05,0xeed581d2a4247cdcf6d4e2d68ffdde42a3f3b065674da445bb6b30562431b9ad67c06440a4b2df7261507eeaeaa2e0b53388e06623f44c625fb062748c3be404a2d1b9ad633d64421bc39e09e337f3f2da1ae008323ff0ad61968ffde5fea0b3c90bd0a7a2d,[0x348093c52ba590d39c30059c8d3a242b185d2144db39cd59432da9bc4cd3001434da13ca0a98900003fff]⟩,⟨0xe2c10e87,0x17ae13f7de431d40aa039a3f6c925cca16414e2c7438423f175cc17852451e5c1314ae3f3f7fd263e22846a5300d9a442fb203125e3a6068d2f6fe436b4c7c7b1e0e3f8034ad86456733270fca145bfb2eb2ae4341b706cfae451e5c1314ae0b54c9bf64fe424e2c7438422d5ffcf941c2426707339456324e2c74a03e2d,[0x489a45c0353009d9a48d3abd11c4db5acd05ac4a1339503a28c3935c2914c50d38584cd2900b218003fff]⟩,⟨0x2c618b08b,0x5f1bc7e4f6066cef01dcb60d812559c65245129f75b906426b90a824e63f5e477d461e431795b30a9a343b521b9792300ed5c17616467be37b45b24323ce7e8b86301a042463be0b5c1c1c436e2f81255abdd2454ef7a23c4e426b90a8a0a63f7be3ac6caa4323ce7e8ef62f3161268dd20d53b8353ab64402a102e1be4352dc3706f24123ce4f08ca335c1c2064762f,[0x125548a2b8044d959834b592398c4ad9b98a845b54309049bad2bdc50a4244bd5bbcd149b0a9020003fff]⟩,⟨0x84dca651,0x29207db1be08513db1db2a4560e574ea5a194adc17180e0e329586eed6438387aefc623f7e64e30caa4253bc4c126e2f3ec835a05a46763e9ed7f243793da023763f3ec3ac6186466b90b0a5c64753ba089072326c5a959bc62806d103b862442113ad31a63a6b90a33e364755f0abbdd20b793d9b39562d740a970b662f,[0x229ca853415ba859884d41abd218cb1c3cb34885adbd3480c10c25b53d22dc3b2a442cb90921018003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through73 : GuidesThrough false d7q0 ar3 73 :=
  nextGuides g73 through69 (by decide +kernel)
def g77 : List Guide := [⟨0x216887790,0x670c719d5a2d518a4cbc8e4534adc07a42435406cb985a0673409580ea433491e08cc20e7fd6e380fe4819b4ca549a3e404aa33402347ff07141323f67aef6920645343aded14a433e7e7f4cae06503e96c7c22f72a743294243440f58644a417ff0714132487fd6e380fe0b02075b31424475874129662f687912ff524775a540775a054373b42826465055d24a9233,[0x91849d895c4d4d2c23c12a3848b2a39b3ac5b0151cd358943053c1dca30b30545cd8baa2809920003fff]⟩,⟨0x446898a30,0x83570d77be0657251230e6462af0cb9ea22f2755bf4146466e1aa26b82156e33fa11f20b67393852ca49079b7311e22f16631cc68a484bdd53b28a4437de78e766445b1cbe188e0816631cc68a3f7858c4fa0644142aa1c122450a68e4b98a3f8354ffaf820d09cfc38baa432e37d92c8a473f9a0353f24353388677da470b81f6a7de310b1ca22962338387aefc623e4df82dd3d64207660f38aa49,[0x3d01dbdd3089cb04215385a8cc1314aa4212c03d49d82ca153db45ca28b43449d5b43a0929808000fff]⟩,⟨0xb018b11,0x513db1db2a458387aa847a3f66752c5f8e42329586eed64353bc4c126e2f329321ea420e7934506f063f8387aa847a482215af8aca4a763e8408d2432215c169ca4a3ec5e2ecd64106d1082fe6447ff0714132496b90b0a5c64753bc5b43063206d103b862447ff05671fe496b90a33e36478387aefc620b7934506f062d74083f6eb22f,[0x123d4d5caba0b5d98a833b15bc224d41c0b11d4d9c0348d2ab9c35148c3b05d40ca89810200003ff]⟩,⟨0x45455e403,0xed48470be301dd3f149e22740536d4a96474c4ddaf586476068d28f02434eee2b07222d4901596cea4340536ce29a474c4dda8d8a476068d2f6fe434eee2c3f162d490159d4e64311100567c20d348018bc9e361dd3f6340227175001d4fe454e2c7438422d1754a71eba4765ebca83423017500374ee454e2c74a03e2d1754a786b64765ebcc233230,[0x3a5405d3205b594cc0b0218bc950291828bc53249458a93cc5b2c9bb58d32bd3bacd40da9099a00003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through77 : GuidesThrough false d7q0 ar3 77 :=
  nextGuides g77 through73 (by decide +kernel)
def g81 : List Guide := [⟨0x102685e6a,0x828825d8ce0401a1c6087a3f742f8ed75a3f7251dc2e9a3f3cd1a735ce117251ed3df213828825d8ce448387aefc62441896f8422a4323fd86f99a4c01a1d9abd21352390f9bce44533898bf62448387aefc62317b148a630a27828825d8ce30610d96ff5a43650bbb8daa4380164530ee2d637dc3be564067ee0211960c,[0x3a158414d405cd30a811b3b5239428dcc119a535cabc9b0d02dc31ba5bc5354bc428bd589a8a010003fff]⟩,⟨0x4c84f193,0x11df1c9ac600164bd8d3ce156d0c5f31d21978edb5ae9e342f6a566ae6273f46ddb28a426d3ad6d6463f590e800d7e45517400099a497bf428a9224d82ec4d0f8e4480587069a24d71f43c4432172b081cf8ee44788aa7e6aa4a7971da135e2d1a548cd4c64c5f7cf0ba6e452755bf4146460b9a6b01a22d,[0x1dcd428153950ab4a3ab30dcb843c9ab8120cdd4325b043950aa3584c2909432ac4d3dc181a0918003fff]⟩,⟨0x1094884fa2,0xa31ecd25a3c80565569ce4d8387aefc624e19d79f21da0f0a64b95e1a0d1f0e9e24ce4d1f414d70be300b81f6a7de345f4a3c79e645215dfe924a43240175557e342e5361852e062a82126662420a64b95e1a4a2f6a566ae64e3b6c92c2b2441f4165eb3a4d1a50670c72154377378c4a492e37d92c8a470bb3c2a812294eef6b83be051252c22306420a64b95ffa4a,[0x542228c1811cab09bcb10585d2925cc3d38a9db4d41304c53c935d3c2b33d98434bd00a908209a0003fff]⟩,⟨0x98645b1,0xa31ecd25a190f399808ee0f1f0e9e24ce4d8354ffaf824f0f5577f66e4c8387aefc624e6d3ad6d6463f0a64af9cd63f24017a492632713e033f864530f9f8768e3f1f4165eb3a4d480c479542181a1db7bf92146ac446f1664b6b42fd3196485f7cf0ba6e458387a0216a4f837073f926270f5577f66e46,[0x34930dd4d124c243920d8a994bac591d21dd3b02c0aa44bb1d2c03b5cbbb54b33845881a8210000fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through81 : GuidesThrough false d7q0 ar3 81 :=
  nextGuides g81 through77 (by decide +kernel)
def g85 : List Guide := [⟨0x8c637819,0x828825d8ce3f30950fa68e503ba6a55a32460ab5757a0a4d49d7cdbf2e457e6d31da764b828825d8ce2d6f0f0d849a2739cbd4946e4e0ab64db78a4d49d8a5fcae457e6e4027564839cc0aa3ce4e0ab589228a4d49d7d2a94e4541252704e64648f028301e326f0f126eba2739cbe83cee4e584d154faa1441252704e64c,[0x12541b3c8b2c05c51aa388595abd4c53ac8c81db50c30c85d3a1c23b4849adbb282c2d309121810003fff]⟩,⟨0x306ae1161,0x828825d8ce3f8387aefc623f342cee9af24f1d42b11a023f09b5ec5676447cf546f42a4960e9782086426ce127017a2d8387aefc622d0b64a9d48a307e6e40275648342cf86f324f09b5fffef64440259de1524660e98bc906424cee4cbe6e32828825d8ce518387aefc625133239b8c7232513d13b2ba0f36b3eb56a64e584d154faa1441caab71d60636671aec0647,[0x118c4b03c8abc4d01dd2409daa1d34b4203add0bcd82a350c3b5d249059abc54bb4411292821098003fff]⟩,⟨0x65f82628,0x1a5205aaca3f190a481eda4a75b32890822d3c4420d25a335dc6a3fa7e113445fd09524583546adcd6391f16400bde455125f1483638386194cdc23f1a0c54a1165080d80fa6d252190a481eda4f70c979a7ea2d262b4dccc6174dfc2a865a3a6b1992af8e34,[0x1228b404905922c89b4d029dc38d350c3a59bd4c5ab323dd481b9db540b38c03944d3c5982a1108003fff]⟩,⟨0x2d83ab,0x11996d9f0200116a01b7c61408eeb51bce516d0c5f145e3f8387aefc624e6d3ad5384a500a07c70bee5172363522964f719aec84e64578edb5af7a3208eeb51bce2d2044f4ae660e72982b76b2487f91c72a7a43798917392a2d1c3b19990a46094ba12c2e52788aa7e6aa4a788aa7e6aa0d7f07f192c213785c31e032505f2005a4fe450b3d829f222d,[0x1235391cdc009da3dd22c8d83d292c353b5259cc082cc0a3b09ba84c301c3c3535c8328091a10000fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through85 : GuidesThrough false d7q0 ar3 85 :=
  nextGuides g85 through81 (by decide +kernel)
def g89 : List Guide := [⟨0x106620b79,0x536a9c005a4e607b97cc424e2e21e29cc23f5c04348a5e4b0d017abdfa3f525692a52e507deee56af21550a0be6fc21449d7e88f52466c8f1e3182545f8c5e99122d35e908b12200464915b4f6193e43be63de5350a0c1b312390d0629d8364e299218c7d245513db1db2a27536ce5c31e54536a9c005a50,[0x2c10558d3cc13b15184a431258c8428dbb024d1c325baa3b4dd34a5aba02a854baab0c598989180003fff]⟩,⟨0x284432db1,0xbddc0633e452c9976e2ea48645d36f08a004bc77e618a1917d655ce021908600297da540979225fe250278446fca255676bb14fd62d02f9a8c68a552b9c9ef53a2d499b7ada02072d01ca378e555a6af206e23f7bd78caab62749e9001e86452cd13a15c6543305bfff9e5340cece929e3a0979225fe24e,[0x483ac190a995cdaa3d43059d230c384c5310a0a35a9bcd1c0dabdd4a34d045b43acbbb409201180003fff]⟩,⟨0x466d9815,0xa037872b2196d0c5f145e3f0a31f6901a500a07c49c063f719aec84e64583707301a6508387aefc62543a81edd2f645798917392a2d6b3b6a0c5655785c31e0324e1449c93b3e5383707301a64e480c43ead2135f20012d16145057ba9d5a565c040ec2a6560b3d829f222d,[0x51184a9bd0b05c54ad85403192cbaa4c5b83959ac2330a3cd9525c29b33944d24a32dd3090a1880003fff]⟩,⟨0x203250871,0x29d49854e2000d0629d8364e67fee4f96a563d51e6fc1a3f5f80a6a61e57836b4a41c6456c8f1e318250607b97cc42542e21806fb619116a79c2f24521eebcf4f2555379658e622d1a08b6389e531fff0c327a536c8f1e31824e7deda8972215540564d45e0d74ffba099a56464907c6523f6b91e3489a4e7410572f7256252ef32b061916638a8c42458170eac77e45607b97cc42576b91e3489a50,[0x338902049445d5a80d4d24da8a1598431bd4b2a09b945cc29b3ad435b8d484038dbbb2a190800007ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through89 : GuidesThrough false d7q0 ar3 89 :=
  nextGuides g89 through85 (by decide +kernel)
def g93 : List Guide := [⟨0x808813839,0x785a16b03e066e33e2e9fa0c166313d70a15837073f9264e60f863b3ee552755bf414646274b088f6e5572363522964f7264ab290e4f78edb5ae9e348387aefc62543f46ddb28a42837073f9265451458a032249517400099a490ba0387f920e58ca34ce3e5482ec4d0f8e446122ad086242787585b04a54788a9ef6da3e08eeb51f3e52785c31e0324a094ba12c2e52785c31e0320d4dd67c6eaa30745e133c2e4717d02f0a2a36,[0x25b0854d099c03da9cb9509b922b42ca50145ab8d4b13ab04c5b4a455bc44a3d5a4392a308180007ff]⟩,⟨0x244f0a560,0x30940fa31a0e313959eb824679341f49c65279341a5fa63f3b9c730f1e5436b5d1ea7a543b9c807672596f112a27ce2e3ec46878b24679341f49c65138cc9cc1065979341a5fa65279341f49c63f3b9c86b79e5453bc915266323ec46d62d2463c1797a25e4739d05ab356543b40e75c365055f11043a61479341a5fa62d837c33e65e488386c316624b,[0xd4032b9a903329959da504c14bc52ca5c3a04bb2dd4a2b80c3b5a548a4259bb20ad1490989018001fff]⟩,⟨0x61e2080613,0xa17fb39ea0d18a250df060e6b877103165a1ec18f93b6300a501133523e6b873fdcfa5a2f9d51ad024e2e846aa47a4731604722fa522f9d8273ba592f9d51adde543b52e1bf9e440f4054b5f62e167c9ca1de052f9d51ad02590a17fb39ea4a2a9bb6029a421a03c3b7761583218750924f441075474e492f9d51adde4e316047266a522f9d51ad02543b52e1c30e4423ce7e8ef6342e9fe59476060a17fb3ba24a2a9bb6060a42,[0x1b3d002cda3a40b294dc45235903cb4209481d42b0bb8c11cd28d94b84b3a5a55b55b4289181a0001fff]⟩,⟨0x427018052,0x3b6181bd6506724aae2fa2d36a30e8bbe0c6724aae2fa511bde0dfa76507338a5d24a2d3680b2938a147338a5d24a51061e5bcaba320d1c5bc65a487338a5d24a5266924b37de593d6c47839a4871e51537a25b6724aae2fa520d1c5bcaa64b6724aae2fa3f20509429ea5466924b38ba5936d5bdd7c25a41d0a2c71a5a52c2aa513a0e3d6c4787e64b7338a5d24a3f74d8735fee542e9dc6636e461d5b0958c65b0d1c5bcaf65a3ab1c152be4c,[0x348aca23d1ba9102c0d45ac59053d1b5b843b4d8a5a150b184c1903d49dd1c88bc4183210a80003ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through93 : GuidesThrough false d7q0 ar3 93 :=
  nextGuides g93 through89 (by decide +kernel)
def g97 : List Guide := [⟨0x1a210897010,0x838592592e068387aefc6206785a16b03e4e785c3353724e6dd4e267aa156dd6ff0ade15465fc5dd164f4663ff237e4f0b4b0e1496340b5380a166346bdf6928e633785c335372546bdd4c85b233785a16b03e5479eaf662a60f7867887cca44786ffb099a44675090b8d6496754c9ff3e496bdf6928e63d785a16b03e59532593813647785c3353725953215a3ace473a34a31e2a353a34a31e2a5b3a36bfc15e5b836c2bd7c64a60f01a9266528370651e2e4a60f88d1f3652,[0xdd2cb329b951029c24905a338c2cc3ad39c5930d020120bdb4d58243b4cbc4dd308b18209928000fff]⟩,⟨0x2105c1104,0x30a890eaf600300fe6dad62d149c24292a536d3ae0d25e3f6d0c72b7b6193a53597c1a4546b2f0413e3c83706e0dfe570b81f6a8ce320a31f6901a19300fe6dad64475c8747d52557682558702588387aefc624f787151b37a572b081cf8ee447972017caa2d6ac737f41a556b91ff0eea5814043900ea5355ebe88ece538387aefc624a8387aefc62164dd64fc03a0551118f60ee565c1b3b3df656,[0x3dd01490a18cb2c4a32d59a5c4909b3ac428313d4b03d5a4ad195bab42885b3d4c18a010080001ff]⟩,⟨0x3681c1607,0x8354ffaf824f8387aefc624f8387aefc62198354f0d48a506f33b065564c8354ffaf82198387a0216a50483aaed49a273b6c8de2e24d3bd1ec7ca24d0b9a837b2e29312dff9eee18810bbf1a264581711db3e6452f50f5111a4e3094bc6afa516f33b069164c2f6a4cb78a4e30fa1b04ba510ef181c14e23,[0x55b4ba4bc01d2a1909235cbc1b12d2035988294d45bc5ab853041dabd3cc35b444ab52c890098a0003fff]⟩,⟨0xf144518211,0x2ac3a49e56373ec84c949a171ea8ad31822782ef64ddd24c4ed6f003e62d64faf330864e712c4c6bd2512ac3a50652373ec84cfc96171ea8ad997e2782ef667dc24c4ed6f13bda2d64faf4d0764e712c4e0bc251302a07a3aa5f722af8d72e4d302a0873a25f722afa771e4d3498ab66765d7d029f7b7e5d17c84394b64564faf81aa64e712c6014525117c843fcb24564faf9ba964e712c61b44251,[0x3113d4da2cc4501889cdb85c0b53aa3a59ad341b2d48a0c2b59cd2cb04b803a5b02c3d18a11100003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through97 : GuidesThrough false d7q0 ar3 97 :=
  nextGuides g97 through93 (by decide +kernel)
def g101 : List Guide := [⟨0x8a842010,0x386194cdc24b386194cdc24811d3649fb22f4762e29ea20b391f8b1a5246386194cdc23f52a079c5aa19552ae17272067fbdd411fa43747dc5b0920e70c10d4c1a44048b224d2e423695e8b4e64a4300a4b2f62e2000005b0249453084a7c21644758b44624b4858174ab23344758b44624844758b44623f3a431470c6454da28b40b2330a477dae962f632be206424266e5e9e0664a75836055924672f702ed323e6877d5e1224981b05096be437ba63a60023e12c08ddeb647,[0x141b3da89b80ccad3ddd28b0a4d318405940bd4a02c39a3295d1c34d2534c5b901211a8800007f]⟩,⟨0x1006400255b,0x5f3f9964365a175cc710fa591e40b2d4565c536a658ff25b1e40ed52165c5369f094725b507546701a6161fb3e8a66161644b90c76355f3fd3e1f65a175d60331659535ef3ee8e0c4ad776b99e2e50765015e26161fae93dae161643a1ff3235532b9e03765a2370c271ba59122cb773965c47566a2f325b122cf1f1565c4755f533b25b74b138925a61532bd881365a23715b93d65974b2423822612483bd690e0e462238df52604622cc51a660462144c0b660462145f8aa60,[0x314a8203d9895185ac4c1bd25bd108a5344badd49a3414131c8adbac54303bb0b4d3da8a01180000fff]⟩,⟨0xa288904741,0x536a9c005a5061c12c7a2252536a9c005a4f2271df6fae5b5369ec871a5061c15378a25257cbd58e96116c292ac43a3783877dd646627deee56af2155f8d60ef22298387aefc62625369ec871a4f22712b169e5b7deda89722155f8c5e99122983873a00e2626b9292c1da502259cd0f2a5d6b9292c1da4f6b91e3489a50225a5a69ba5d6b91e3489a4f5c0726913a102b08f728f24d536a9c005a5f2b09f97f024d5369ec871a5f,[0x520c59bc1590035149aa049b8bda84a34830aa41cd33c15b1c3ad12bb54dddb55240ba2a089180001fff]⟩,⟨0x33e43001,0x3ba7ee0056537d89492c7e533c04da0d46537de635396e532c699b74e65358552d9256536c1e2670de5a8213ef7f965a0edbb21ec24a19d696a61e4a3c061e8dda537de779ba02537866ea2ab6398361ceb212390ef0992a423a2c6a3de3f2535855d00162532cf59ff75a5358e13214ca53784d5ce656388348416db23819cb658e5e35512a1028f639,[0x4b4459a9559ba2d2039215d24bdb3b1ca13a9834c0859352c00d2c4b3c8052b4c4bd888189200007ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through101 : GuidesThrough false d7q0 ar3 101 :=
  nextGuides g101 through97 (by decide +kernel)
def g105 : List Guide := [⟨0x40580104,0x4b4893b46000a649c022a3f7bdcd09546325f7cebc6c64583706e0dfe576d3afe113e518387aefc625e6fcaf1d7ba09713e0ce87e450b9a837b2e2d6c2a71d86a507682558702588387a0216a506f914eeb06577576ef8f2645788aacda525e83706e0dfe546ac737f41a556b91ff0eea580fe56e7a0e5355ebe88ece53788a9f729a4e7bf410106a4d6fcaf1d7ba1451118f60ee565c1b3b3df656,[0x33894d4835c1a512054a5baa1ca2dc5388c0152bb5bc28c831dabc0b134dbd4118a982000003f]⟩,⟨0x2c0026300,0x164bd8d21614166313d55214837073f9264e8387aefc624e72363522964e7264ab290e4e79eaf108e2327a47dd15d2328387aefc62543f46ddb28a42837073f926543fa3c9bf7a426539b6bfea3a51458a032249517400099a49177c340eb60f01fb2c4b723f0212674eae3f8387aefc622882269e38625482838a455254787151b37a5d211750485246837073f9265921743c5542468387aefc6259837073f92627713e04133e5a719af0202e5a,[0x1aa104bdd5283c10d92c03509dabdc2a1b0c59201cd3cc152253c049b08d4cbc598a301280000ff]⟩,⟨0x2416,0x431ac05186533f4704c97e4902ed1d418e534ba2f66c224e7ca7cc0122007d02968bfe1914b716163a573f67200c32554ba2f66c224f30062fad92581801dfc7da452e0eee00b6504403b3c9ea2d08868558024309d2fbfa965e14c93be1aa5766cbcc91ba4d2df7ed8efe4e4dd33d98223c14b716163a54671b3cfb22143f8ba563c25542fe7406ee2d0beb922506156c091ea7ba567a485d0e72450a9bfdfdea5615e970f0fe3109b4e80e821609d2fbfa9665,[0x9cdadd4344922c95d3841a9a038c314083da8d15cbb22d1b12389d4d3dc4b11a0a8000001f]⟩,⟨0x4d00a03f,0x51fa6bac6e451ca6b6b76a4e33928ebf1e4e51844c87a6451c907c6a4e4e334de75b324e384d6623be50457ca7c6023f454db3d4623f434a6c377e194ebbb3b9ce19431b8e9d0213672bae3a2a3f6bfc58ef4a4266ce4d31ba3f6c894b834a424ed279c18a13431b8e9d02194ed279c18a19434a6c377e135763a03e663a4ebbb3b9ce13,[0xa112b04db00c58251bdd42b4bd9cc53ab25a0d33ac91bd41aa51bcc2d03a4142c35c98091080000fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through105 : GuidesThrough false d7q0 ar3 105 :=
  nextGuides g105 through101 (by decide +kernel)
def g109 : List Guide := [⟨0x851cbf1,0x75487e0096451a0cec163668788a9f729a5e633907223a438370651e2e506cd9c292463c0f5568fc4a4c0f59a244924c4522c1f5fe0870328d877a2d3495058e8e457ad4e520d2614bf6ab58fa442174374cd2468387aefc621a6e33f10bf21430ef8bd4b63872364d91be4e7e1aef4e062d8370651e2e277a47ec0592328387aefc621768ffecbf2255,[0x3dc42a90a4b555a0813d2494ad00c19884b13824badb4254bb5b1bdac3b055b34400c0c9809aa10003fff]⟩,⟨0xe4912a606,0x637dc3be5640038afb31c2686ac2ef09b6463c17c60f0e3a387fa7560e076ff4fa51ea276ff530614a28584d154faa146ff530614a6673404c2936695aee4eb7065506d4fee3ba685ab7530f225673426b9e4a3259eafa64521a7340823896695aeef0e526556460de895a143a8d8ef23e6012b3523116526602f8fc1a635b0de0e85a2d6ff4fa51ea5046151204664e,[0x1d0492840bb55d8cb9250c840ac1b5c39da8a123832d4adb25404b4ad3cc3b52bc5b321a1199008003fff]⟩,⟨0x3112da3a0,0x411559079e04347727dd9a3982882160e64d751190f566574dedcbf90e40722951fc8e656fcb2f20021333449d87d61479e6e3570a384a8a30970e56722951fc8e5f6fa8873fda483eb0b11e0a074c8a9b556a56722951fc8e194a8b08d48e568387aefc62326c12ab837a6a750fdeb0e63c661559df1e6a01a1a64fda52637dc3be566a6957033bba67,[0x195b840cb2c0c3ab231d48050da3cc2a043dd4951dab0d498dadbb2d1184b8532db43b3a10a1180003fff]⟩,⟨0x12fb10606,0x7b0f3084663c16381808be561ef0331e5e32820cc7d5ce4b3ba5dfeb124076147736ea6b6f63bdc8ba6568d8925efa111ed6db6cae4d0563613d4e696619d4a1465b5c20d5cf92383bac1354926a75b1e921be522338e48a761a1a4dcc653e07788cca750653386194cdc23f1ed1d3d2e66a2c60fc97de5676147736ea33,[0x2598d9cd00c1ba94b52c505b03940953c0b4b23a855d39322c1322bdccc58cbb1a4454a28211988003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through109 : GuidesThrough false d7q0 ar3 109 :=
  nextGuides g109 through105 (by decide +kernel)
def g113 : List Guide := [⟨0x4265a682a,0x4015cb6c4a0874120c49ba5782882160e631742f8ed75a3f7252b46c1a45533898bf62446076cde386537120453116637e66afcdf21a762709875e5e69428b663a434e44d67e4a4d7252b46c1a1457978e4b966c82882160e6326ee97cb17e4f793566e92e657120451c8a3c56c18528620654e3d8d0be6c82882160e66b80164530ee2d7bef9e0c3a69741048263a3c,[0x54c40d3c8da320bd1bab45dab1248093028d421bdc4815cb29ba8234d281483c35d1bbc11812188003fff]⟩,⟨0x1612ca8ac,0x66022b0a26484dd33d9822572e9175e8fa081e8f86887a5f633f8f942a564eee2c3f165f55af7121d61361b04f5c6a654eee2c3f16191f0ea1c07a5b2a652e3ed656536b4246ea381a4f40b0e66b67327796626b6c091ea7ba565699993eba2737ce5452b25742fe7406ee5214b6f08eba57722b0e53926d,[0xca2d1c5b5b051d8231024b82bc094d1032bda4ac353c14a5599bd2c09b9953dbc30cc40909aa00003fff]⟩,⟨0x1615099415,0x5c0804349a4d6c452f566e4d75715fa29e590541522cd65919ed9a5702196c28b5c8ba575eb43750ce3c0b1d7b049e6d0ce8b40fa65278596534ee6b836b84bf86145fa61d75da2d836b84bf86091a07cc419e535f80a6a61e576b4ce1b8263f823c05cd466a2cf676d626562cdb6e84466c177cab1bd2695dc3b82b466e6c452f566e6d83877d6e4a558387aefc6263,[0x59501435889cac23cda0544a450313d4b5ab838c1b4da1bcb52b2ba1538093081d142dc9aa09180003fff]⟩,⟨0x1195332481,0x8387aefc620519d2e7f04a536b4d1cb1a65d787147506a6b6c903baefa4d231d73face551edf2fa2623125d041ea7e5b082237ace21a2ea280a3925121e3bd654660231d7cea9e635f20012d161a5e5e3b57926e15388ce48258231d6e9e4e58820657eefe6a5f0d69cef63c231d73face6f0b643f7f4a6d1298f70922670ca71a073a52788aadd1d26b8387aefc62142c015f6f4a6c6022f23bfe2d,[0x33aa481945b0c8901a15ad39453885cabd5935d2bc350b2c2485c522b083caccd434d8b9a098190003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through113 : GuidesThrough false d7q0 ar3 113 :=
  nextGuides g113 through109 (by decide +kernel)
def g117 : List Guide := [⟨0xb88d08893,0xc99ff037a0651095003023f682d58e7a2562e967da59a615209816aae5a52e394cb1e625e69efe7066f1ca266e55e5b444b43b54a5373102a160a56405cc1038a1c2e21806fb61910c3d9570a57742f28a2fa6d2205faab1e6f6964d65d6270683484f2323240fadc786a697df2d059926e742940ef6e567eb417db02604b7222e2f63c405f3b133a553181a7e7ea6d,[0x4251a8b5b80c3134d8aaa5854d83d451bcc20091cd435cbac233cb5293d8bcb002b8d4112199080003fff]⟩,⟨0xdc38267,0x5c1d30f3da547bd4b7b7ae4621ba99615655252de5701646269b8a2fa2656247260cf64b6247260cf6424721a254e64b6247260cf65a4abd50ef26431ca0758232287bd265051a46062adbafb243241cb78faa4f4721a254e65a297e5ff97239611481865a38075472b4d2704754b11bf6693b109a18a26f52cc4fb8425a2ccf0b94aa556e5d74213a515441adcbe647,[0x5ba44b3151098389cc28251d12dc3b4b42d83d90ca55403a4b0a2dcd1439bb4c080dd3c09a29018003fff]⟩,⟨0x1808cd8d3,0xedb7b342a50343018086257346b040f8e5544008ddf12564efb72666e56127527e94e7034a072262e585fd6a4650658499a2a8a626472db97b9f6196b003b0842517e26269806511f419385225134a072262e1c788cca750664346b3a1fca6f1276002a3e70347851c10e505fd7b2b632586f81891af2713e3de2b9ce54125fd550d64d,[0x35d0800c33a44483ad95bd1cab44ab59a23949b5d192d5b23ac3ca19503ac1454a2315a18900880003fff]⟩,⟨0x49ce20941,0x29207db1be088387aa847a05231d73face58231d7cea9e556b33bc9726191d39e70c2e1436e36a158e5c23e9acf7b26b22d07f093e708387aefc62486b33bc97265f8387aefc6270231d7cea9e6f096a3efa265805e258c2de6716325924765b23d051e4b26b53ba0890726b606027f0d6285e5e29782e6e824d7278fe6e1d533eb29e3916324bbcaa5b2b9c0a628a56661559df1e1582eeb0b7da5460209a9f4a38,[0x5934c382298a9429551a0d840d43cdb33a4d9bad144d31b82201db53c82b8345115ab4881a2908001fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through117 : GuidesThrough false d7q0 ar3 117 :=
  nextGuides g117 through113 (by decide +kernel)
def g121 : List Guide := [⟨0xc02306128f,0x4a634fab2a465160fc0a9246513d117d1a47750943075a490eeb308d8e5c683520b0aa4f714ce5094e49444a707e5a5b67c897831e7451208848fe725c1b6cd05a7251094d45c2725324eaf6a650742f1d52ba548387aefc625577ce0ee70a7369654b58e2694b11ef7836385bf892475e3957419a12ba5130d2dba0124c6c22e531e6744b2dd4c15a511fa1834a7672685a274d6e2868b7135a5e285c045de15672,[0x2108329d38d9c9401d3584d038cab434055ba5bc48d1a12c2c9d5bcdb3b45bb2124b8b529209180003fff]⟩,⟨0x228c5a178,0x2a36689c3629580c3c349e467e9cda465a5e1fc07202ba432024a49856702d083def024b2a36689c36512d083def02422d083def025a46a9a866ce2b47c2266e6672174e51bc0a692a3668343a42167a4a96024f2a36689c362a0fa47d3ba263151c241a4a755daca314ca490d06f03986435dae35c09e4751c9890bd259,[0xdc38321a5484c12b4d414daa09d391a0bd9bcdb04542db94d11abb58d23c204330b45c900a9820003fff]⟩,⟨0x1ae3002078,0x1595230dca630ffe7447c26a1c10f03a126039bfc07dbe4639a8857a82463af7a1aafe4f159523596a6a28d6eb8c065b1bf7628db66017adc27cf66a7f0822b8de5117c8684a9a6a2f27f42e8671157be934f66a7dd79f43c238469d4364927646b47e67ce767f0822b8de29395e2398167239d24aa842723bf7db5352693c265159ca6939a8857a823b17c75029522a5a78c555764c3b0edcae3a6615963b7ab22a39ca5235ba753a273e42aa75,[0xb4dad1a00c1ba0414d2bb50143db0c812458bd59c1322ccb1555cba2b03d5841ab08c89229980001fff]⟩,⟨0x77308407,0x4ec17fff524e62dca1b8ca737342e3b15a5c2119d74ce26e6c28e6eed6573aba149aca5a5eb374584e5419ed08849e1924e1ddd1c2502991ef40067375a42261b26e2cf645b00a565f485bb3c6745f49204c36742dab96874a5821800e27926e83877d6e4a6f8387ae946655146a70e9fe7103083e3752735f7fe20dae570d0629d8364e,[0x4839dc21b38d5811a9dbd012c3cd3510a8234345aa48b54c15ba5294c3cb00835d4cb4210a8980001fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through121 : GuidesThrough false d7q0 ar3 121 :=
  nextGuides g121 through117 (by decide +kernel)
def g125 : List Guide := [⟨0xbe34925,0x68a69f367a0e62dbabfa3e734839e22d1e5983877dd64678483bc23b2e5348396d319e577342e3b15a5c08b8cb231e6c48396d319e597ded6bf3b2115eb438f0be5421743a3a1e6a0b99d1318a3822cf50050e1b08b8cb231e5321743a3a1e51089f3d6c726c6b4351e056708387aefc625848396d319e3722e472d0064b,[0x433c81815ba9d0adcb3d4218122d4bb5092dca5c1ab1b4c50dbdca30c53c302dcc4290d100a1180003fff]⟩,⟨0x32b700000b,0x3dc80f176a3c09b9134a3a3d36d424c75e3e16ceaff07a3d7db48bbe061b2c9c58115a7417b58d8c825915967118a272470ba1f5de591371ec70d2762f3b09582a721bf4d71602550980fb6e66554d3b65513e566a8723c372466ab87f742a767e0ea3477e326ef0afa2da7715cbc5c246722cd13a15c65409b9134a3a4b35e8cd0c8a428331fdfcfa5435e8cd0c8a4b37ae1a3cbe332e1a77d6d2476cff8d8b2a4335e8cd0c8a5a45f6945516597bd4b0667a3e,[0x5c4d03013ca1b085c90acb411a288559d5bc22b99432548bb41240d5babad580439cb89229b00000fff]⟩,⟨0xd4a118c9,0x673ae984fe5c3e8b615bf646820d33e38668627c0c180247202f6bea327a41a2e3e976463377a93c6a727ea4f1f572777bc324fae2492046d8138a7a6b409c00625b7fd9e8c6ba4916b75175526a7fbe085d66771dfd9ebb127a1254239f9a6a32329bbd6a5c107039b1c678169c6642867970d9bae5563c33344fce8e591f2d8dd82a7a6e79bd609a3e1f2dbefe467a16b87d3f6a6a71f2d14d4a3c7dd79f43c23d1dfd6d95e67a349a3dec2a754795d553225d39c9efe982757ef0e7b5a23d,[0x4b928801a31b5bc5293815b4c3045d0aa45180ad41259cbdbd1521dcb38d4c234a5bbc89a8a100001fff]⟩,⟨0x1e1e3f0,0x7d89260726567de6121416562a9d164276482acb8c48ee484ebfe68fee6e4f059799a26e2a049c10de572abe742abe57837042d30a7883877dd64678811d4c86026e81061182c66e052a506ba6282acb8c48ee742463518e666e2a9d1642767424c03d9b566e,[0x20a93bb44d14d842d1cd9c35228d941d0a358322bd498dc33caacd25b140da3a2b24bd381180810003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through125 : GuidesThrough false d7q0 ar3 125 :=
  nextGuides g125 through121 (by decide +kernel)
def g129 : List Guide := [⟨0x10087081060,0x15a7b856ca6315ed69607e631c1a3ade92600aa4669e56321c02ffdb56600a8d2b9b1a327d8bdc6f6e777e00037f9a773af7a1aafe4f3b0edcae3a4f159e6dfdea6a158732faae6a83094c773277837d73875e777f0822b8de5117d1b2ef1a6a7ef0e7b5a25117ba77ebde6a7deeda46fe38469d4364927646b47e67ce767ef0e7b5a229395e2398167239d24aa842723bf7db5352693c265159ca6939bfc07dbe3b17b95fca962a4808d808565d7d8ccd3ff2777e00f4501e7715884b1bf62a39ca5235ba753a273e42aa75,[0x14ba5b401d01d28d58243438cd4c28b82a41dda90ba49b53b4918cdbb05839144d209b29000001ff]⟩,⟨0x1226c409c00,0x3dc80f176a571dd3f5d39a704bc6b9c91a193dc8403d86571dd4ba6c0a704bc77e618a197b6209e5566643c41d800a5a43c47fcc425a78ee053eaa7478eefafd36747a75ad094a5467cbca70826f2f2243fd22737a7671a1ba5467cbfb969e6f2f2339bbae73545014137a7154516c1e3e710fdb8e276e1c564507df826483877dd646560fdbbf4d8a796f12e21702750fdbbf4d8a788387aefc62560fdb8e276e796f13133d1e750fdb8e276e78,[0x5d3018c8410a54392b0252c0c893545bb2c8dac3a5c813a2c9cbdab51224adb3d3c5c18119a08000fff]⟩,⟨0x187200c00,0x3f9966f1ba536c16fec7164b4a493910327376147736ea4d25417fbfaa736235229d2679502f98b3de6c7d74db7242655dc6a3fa7e113e7df15e2651823adac01671299f520e0e5031028531166d5125f148362d3bac1354926a02af2079d25e76147736ea6d50bd1c1ff21a788cca7506531a0c54a116506880e8ff0650810bd1894a6e239f424e8e6f6c16fec716706b003b084232,[0x4c3b5040a2d85a13b522d1b91d884884c2b38a4c1b51b5d43d11dab4c33c94255a9190a000000ff]⟩,⟨0x212b00746c,0x51fd339f6a3f04e70e88d25e761b9861066d048b7a86a65e30766aefea6d3be9713eb26a50a5b102ce2e40943f2166523de50dabe2696897cf3a0a5e693a6c50ae5e0449c7fa0e6c6b20795bea6b50430952022d512c8bbe0607512cc63bc61a512cc63bc65782f803b1027f3f521f432a5380debd2a5e6e292fa8889e1c6c531debfa14827c6e72027123f28537aa6f6c531debfa70,[0x53d80a04489839aa40d431dd148adcc155ab0b14bc02a5a3851abd21dcc113354bdbbc4a9b21008003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through129 : GuidesThrough false d7q0 ar3 129 :=
  nextGuides g129 through125 (by decide +kernel)
def g133 : List Guide := [⟨0x1d1e2431,0x5e04f9d88e061d3171d402802af0cb9ea2445512f4b38671788a9f729a5e23b0ddd82a7656774aa236537cec1ba49a2d8387aefc624a6e33e8a336077de7cf61fa618387aefc621a6e33fae03215794ab1f7065e7264b9ce462e788cb7350e5e71d3d8eb5a7a8387aefc62697a47ed52265e7a47f0efb26d43f275037e05785a0cc8ee2e74de7e8c566f21ee38f1f2808387aefc621639c79aa1fe7a,[0xcb1ac5010a5b940154a8dabda4d343cd32dd23c3194203dca931aa53a40b2b1cc5d3389019808001fff]⟩,⟨0x30752179,0x30a01e65a61a2af0cb9ea244788a9ef6da813977c5b01a678387aefc624a56784060c219624f1a45b243796496031a0e794ab1f7068123ce2a22765f2044e7b9d6763c11170082617f2350e3ba2442ff796b2e4b621feaff3e7658c7c7fc166d3c111700827625d63cd65a796e85d12fce293221df8baa2a37c3d0a35e76,[0x3d0b2c5a39c5a89d2819549d4a94235c9c9200bab5d04d9423b143525c833b0c3d2b3bd90a00818003fff]⟩,⟨0x73608809e,0x5daca314ca731b83766bde804e2ca2ce964472f702ed325972f702ed3282563c0dbaaa64152ad09a4650362e13eb42534858174ab2335bf82ffad66f6d606a3222508387aefc6261788c994eea5672f702ed324a78374a9bba574da28b40b2335a60b283aa467ac2cf27263f3744a20c266c671379809a7a3ad8d672623b3744a683fa7a,[0x4b200c2c3c34d90522d5b4a1d15bc09acb95b9a89344d22d1b5b95d0ad3a5abb3243c8c90180a00003fff]⟩,⟨0x1852a7c42,0x8387aefc62442f5ac7bd0a815f75281cbe7f3b869b48828341bcf98ae662788cca7506388387aefc622d833d9225d26c3c3993a6d2836c2c1aab2e71240c954da6733b86653922832969d2f1ee723c395d9772617b23480f4682721fe2c296486c0923888e5a7302b75e7e5e77c22ee88664788aadd1d2394dedcbf90e332cdc04462a83,[0x1a40b2b81d03892385348d91d944c0dd34acd9a953a3ada4305324c5ab8cb85415c4cb912a30188003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through133 : GuidesThrough false d7q0 ar3 133 :=
  nextGuides g133 through129 (by decide +kernel)
def g137 : List Guide := [⟨0xecc80047a,0x542f63b50e4b801af5d27e4b780e05a39e6c3c1055a87e6c6940ed2f16793bab7211ea6c7e1a81946a715fbd911b22505e6a35436e53810b3e16f66e4b77a0566e6a3b16845c82705e532b664e6c6b003b0842324b77a0566e4d68b7ec95b2758218d460b25a785a19c7ce8421ef11a01a5b5125f14836845c38a4452239694e0fedaa7a418391d66e833dcbf4a5de3b,[0x34a10813d2c525928c8cda45d30baba8b0541aba5b014d3c5c91835cc53c3adb54b43d298191a08003fff]⟩,⟨0x101796ca1,0x6405ef970a4b41cf094eba8278755e4bae766f9c677472780cf19e6d0a826755d3381e3f6239bc93467962ad6d730a8373383974ba82746a61296e4b2fc685c0d246138925aa8e763a9774c1a280575a9e0ffa6e17b9188c125f678fb52f6a5751c8536b5e4b6272b0cc267268b55be49279,[0x811439d2355d03389abd485b2814cdb84342dba0d124ab419a4b142d8c55a4ba343cbc1a0a9080003fff]⟩,⟨0x116009119d,0x7b6165780e5631e9a04086327b9fcba8ca8647b69e9956443ccde4dbc6676adaf8d88e84661152e7267241cf094eba8237a0585c826463c8ec0b36867a7f9a1556337841cdf672514bbf2945ae806f4d9b3d6a8362c15cf2aa3d672e8b7d2a6582c9a6e23e1a7a48ecc76a6d785a19c7ce4441cf094eba592fa8edf7e23c3bf6753db65a5260046016844665be70de8141cf094eba4a659592000e4f,[0x123d98c5132cb2b85302b80d41d94bdc48c32bd59a04a2dbb185ca354114cb24c0d25b98208a90001fff]⟩,⟨0x7401240d03a,0x20b2d15aa6707002a62206314127393bd28323cfdabd92814331ef6d564417d09acdd2152daf2f1b7e70788c994eea8323cfdabd92592e14e8ef4e6a45113430fe75837d73875e7a470ba1f5de81470ba1f5de824584cebbe287721fe2c192670993f3057e587a75ad094a4e5d7c2cc156494584cebbe2857f3ebf159a338387aefc62565b50d51d7a49832d89cef64e23cfdabd928237ae1a3cbe3323cfdabd924a7b0479dd7e8715884b1bf63d4d3b65513e7a,[0x34bd141da94d8a884b385342881bcd25a41d3c1d28a14b5dac13a5d1c035b4320a3cd0b10a01a80003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through137 : GuidesThrough false d7q0 ar3 137 :=
  nextGuides g137 through133 (by decide +kernel)
def g141 : List Guide := [⟨0x240ee6a,0x8387aefc62310d06295c764f36bc926d4e7c0d0750411e8460f97b0cbe7f13312db52e5a474828d64e8315c9b20ef68406d492b2ee4f3680cb13e24b3b85434656373fa59e95e6830b67633a36728387aefc6251474823f67e8315c9c58e368437b34d1f26646787e6444a7f5797896176853f0c33c51683533898bf625256b3a6c4da52111784896a47710c14a69a398387aefc626a36bc926d4e79,[0x3ddac89a44b050a15b450c981243acbc5291a50315992853b5ab424dbd434bbb4345909aa008000fff]⟩,⟨0x42143e03,0x49009492c6714963a6d6767159c3e5a4c6786114ac77666f8387aefc62877e9d153e226b613e8f9c2a844370f272d25a41ade2d54e6a8387aefc628667fea234228379508215c6584858174ab24d619037bfc65841a9d33c467941bfd642ae4a78163ed26a88503304db2e492201529d2e87452108d21e48264fc332c662567dde232a81708f00fd5271463b0463ee87550fbfbc565e41ade2d54e896c16a3e48678605f125f5672,[0x129c8b8d42c0583b15a233cd4c3399c4d3a05c8c1ab5ad203b5a502cc209dd434a3a918108900007ff]⟩,⟨0x6486a092b,0x8387aefc624d5f75281cbe7f06e731d88a7c13312db52e5a0906b6932e5043d0f3f89a8636bbbf19ee798356a2b79e5b8387aefc628405ce1afe4a788387aefc62515bf1cab4068a37b348350673240c954da673081cb709a25712bc90047e868387aefc6289054dea34f26e05ce510daa785c080ca8aa6f2d850cd9da872faf5849527b3a6d9cf67e7726d88d92ae758387aefc626a,[0x35a1481a083da1053c5bad4b5403489d48c32b8d42925ca950dabda41cb304039495d4b18a9a100003fff]⟩,⟨0x10828051a37,0x5c359c97b21374f208041e495e6282d3ca6a63eea2e84a892ef3e805ae7a5e050740467240e375945e1b810602f36e493ba91b2e0e885f43d3c2ee885e69efe7066f73dad7d19e4981ff18de5a854da27102066b68f4a5804a743a900454aa6c83873a00e2636e11795fca795e6a66d1868b7e9cac19a66e4adce646567b6eeee0d06e8365c62829323267f7113e56343181a7e7ea6d3b4f2f56866d5b42d05ffa8a77d7dc72527b68f669a3ca741ca270e1765b55f08a89fa3d,[0x245b109398838ab04dc82d34032d23bd4d82454a1db10c2d9bc54ac14d5b4209398bca11a299080003fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through141 : GuidesThrough false d7q0 ar3 141 :=
  nextGuides g141 through137 (by decide +kernel)
def g145 : List Guide := [⟨0x2408a58220a,0x763e7285623339e140ea6e886f4e7cf3c24938ab819cc670714d8ac2ee494c4e46aede6037aca7f34e6b837073f9268c41aa6dbf5a34801d1c48768046f16eb30a1e480908782e89440a77de2e895337a300d688837073f9266345f6f4f8b213836b84bf86722daf5100d66b4ccd2e7b6e853afc8007966f6c23797432342bc9c377ca6d5095cfe8f26c480908782e3143d7f60b42324db0e5f422774db0e5f4227a513ac100268c34426e34d28c7cb90e1d128c61238c733a34374100affa8c,[0xd9c32a10cb04d39b11a85c3ac3398cd3cd59cd4105ab208238c595d384951405ba34a2289018000fff]⟩,⟨0x1d4204800c9,0x2aa8e4b5565a038f9491a6700a35620752475392a05092875ebaadbc728a2a9d47689248309b03078e582d83c19f1686189ec389a6525fdde7e7027e3bab3cbb628a466010e9328739da9673be845b9ba63a6e844124e73532823dc117f6de6d7627636cba720f7302a59e89168e6d2b228a3bab3cbb62866bf471335a485177b9128e65836a86fb12476035dab6064e2d83c19f168a5fde190d1e88512087e102720ef6ccacae8783877dd6468c74f208041e49,[0x2311dc9d38945100c4a3abb45c8105cc1b50498da3b52a885259bdabc115acd3444bc2a031890000fff]⟩,⟨0x182f44529,0x5e6949c48e7869642e4bea78578c7717927b5e6949c48e8e4b11ef78368b2d0896091276646a3913da86837073912a8e2ab23029ce6d440a81ec2a6e406b9c75e28918e4742b5e2d8235eb00ca576fb5ae11ca7157419a12ba8b689d73400a6969642de3ee7559793ffc46513dcb1d6a926e5177b9128e5f3de4aab9424c578bd4b5e28b1f46cb04b68b4b325d22268b57a7b9ff068b4b93f4ada68b8387aefc6275,[0x1183881ca5d22394d2d9c0a34bc44d158b24dbd0c1b28340dd483ab155b41bb35101814a82909a0003fff]⟩,⟨0x1002b008cb,0x5924d0003e516509a5519a7343b04836ce71578c7717927b5e697aeaaa8e293f54723a6b343a38f9966b19e376bebe725e697a82ae8e53aa0e19da874b2dd4c15a694092df512e704e5d7a3a9a8583877d6e4a8f719a19224a7b786753ca7a32784dc613ce707bca1e6e0a753e4b9b081e742a5947ed1a8b404f10fbd28b30ef07243270407ce5c38a891a19f5ddc67269645f0a0a8f6ad9082322316c23185fee7469645f7206755d89a974e68a68848dfc428a83877d6e4a757bb090b75e8c68342af21e4f,[0x40dd31812021d9b92d238b0a3c49505baa4bac9dc3500c95009dc2cb54c145b53c4128b101a00007ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through145 : GuidesThrough false d7q0 ar3 145 :=
  nextGuides g145 through141 (by decide +kernel)
def g149 : List Guide := [⟨0x2807e21815,0x4665610d0e87707ded47468e3dc45c34ae8d466625a57e87707dbc212a8e3dc4be80e68d056a2293125d6f113686368e60e1a38f3a8b29680cfe4a6f3dc45a94be3c6f1105601a8e60e205db728b2967dbd82e6f3dc4bce0f63c032c6cb72a521276b0206a6d299f28a6ae6f032d00297e5212767efa4e6d299f59ccca6f8387aefc627e695b5a91c26035ed0b98de8235edd0314e827944957a827d7d327726c68a7d32a84ce28a2967dbd82e9029680cfe4a90,[0x4d5d8ac2011a8bac95903558c5030b9cba4019b3a54c2d932c121cd3403853ca43a0bd8909b2280003fff]⟩,⟨0xc06060893,0x5df7a14b366b68f285d2926b11f8405a92813de3d27802815e4010441281693af4cb6e815e404ac1d281693b2f492e8150a5b102ce2e51fde318aa7067f3ac27627011f97b8e72813de50dabe2814e2d0c24ea8e4332279d8e8e119c5f0f02063d87f12c7206693b2f492e1b5e404ac1d21b6b273f491256762223d06e56788c23eb6e8083870872ca805e48f5d34e7d6c86a5634a71827c6e7202715249a6d8ee0d6077503962588167fdcf76584e29fd666a914351ee57021c43520c941a8c4e4cf11b768c,[0x3d34c305aa4c0828dcd45293908523d9a05310d92429cb3aa44994b0bbdcb1d443c3991a0a800007ff]⟩,⟨0x2034027,0x2088747da64b20e5608a964b71752a3e6a8371d2164b5a83837073f9267c483bc23b2e5358e418eede7c5c0dac99e686523e14c982856b1df11f168636aebf57c23239ad5ac27e70837073f926798387aefc62796b3a0712968451c34f7f9e89683452fb42866c5c7b03d6398387aefc62806c3990354e8415f1af162e646651bdfa4e4f70d002224a8f7ce3c773aa8f6b27532126866b20795bea3858e666b82e78,[0x2108298b45ad38d44a159044b5c93c99543b851db28c3dd1a2b1ca3ab5d4c33b32a0188100000ff]⟩,⟨0x2006174983,0x828604bdb27082882160e63282882160e670828604bdb2322d7a052f92912b4d5359b2880940a37d4a323360d07cce3e2b4f6ffce688093e86da1632336509c3363e8387aefc62896b92d3a68289838592592e896b90b7034e89168747dd568916852b3a22897ff0401a3a7d6fe9a1f186906ff86a67f29021b2a3cbb291093e86da16701f85f1f5d2880940a37d4a701f880e99068816873e09168916852165e28932d2fba59a9032e1c41c069037de7ef85e7d,[0x50b812a0d9830c29c3915d44b83b2048aca532ddad334123d4dc4b5d24d2c34a94d838181a1908001fff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through149 : GuidesThrough false d7q0 ar3 149 :=
  nextGuides g149 through145 (by decide +kernel)
def g153 : List Guide := [⟨0x353d80800,0x688f7c874a7f5d9498724e6c6891992a7e7f5d96b515826c410b3d1cd283688f7c874a85411193066e836891992a7e856b2d741542526b33c9fede5282e9a010428582ebbcb3768550817ff13a845087d5dad6841286eaf7b6947808b5587684780f0b421284715f7b08ce7d3e3b2ef5c6943e45be25ca943142f357aa917d6e4db9768e3142f357aa8882e9a010427f7d6c3116428e31450ffade8882ebbcb3767f3849b1b26a9261955573c294581a1d8cde83582073767a83,[0x4b29828bb39428430bd558422954a581821d58923dc8c1cdbd9d4c320cc4cbdc5113a091b2800007ff]⟩,⟨0x403ee0,0x4b763b8cb22d4bbbec96662d71752a3e6a8371d2164b5a83837073f9267c683484f2323838ab819cc670684bbff56e3838d9f7a33e708387aefc6271837073f92671684bbff56e84683484f23284837073f926938387aefc62935337a300d688532067fd9a88837073f926588387aefc625851666372ae8951c34f7f9e895e69f1d606927e7c7935423a234fb762e68f837073f9268d23f254798a8f8387aefc628d,[0x8194c202dbdd0ad04132ca1842149b39b53cd930a3d44c0bdd53db12bcd00c00da2b090180001ff]⟩,⟨0xdac000508,0x760afb6d520f8387aefc62784edaa777263c62dbabfa3e7383877dd646784edb09c35e3c62dca1b8ca737bb05ff93e807bb0911f5a80030a31d41a648387aefc6279388830181a1a3d4dd118c23252a6bd0f3a9083877dd6467938889264521a3d4d9ff2a63252a81519fe9026ef8aa1368026efbbc752801d0dedee3a7d5f485bb3c6745f49204c36748387aefc621c2daaa0c8be582dab96874a583af85cbcae916b428d47e6706b4351e05670331d891c1e9283877dd646588387aefc625807ed35f72e7e,[0x24983a9c8a45a84315153581da8538c893c305ad0d9c4b411c8a53b5c543b3ba4dd2092a1800003ff]⟩,⟨0x12560440,0x550a11c428d45dc867622650ab43f62fe670550d2425e8d45dd19e876650ab40e3ce267298590d1da366c59b268563a1328bb569e6c1f8baa95a68913297fef0e6c1f8c0ce1de890d11f947826c0d12bddff26c6bd160419e3a125aa1d45e7022c027bffe716bd1c28dd63a125b0420967022c058e61a713a1665c99e843a172a620e8429b6577dd25d53bc9fa73a9678758f71ca91033cd77b728322d6f078f289033ca655568322d752c52a89,[0x51b8b5c5285910b59d3a5980a040abca90a4d42ca1833c9d15834bc21444dccbd021329880000ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through153 : GuidesThrough false d7q0 ar3 153 :=
  nextGuides g153 through149 (by decide +kernel)
def g157 : List Guide := [⟨0x76000,0x513b9e27c645513dbacafa453139557386463dbfe98296653141c80056463dc422c8fe6539e4b5a2ca5539e298ff96556f1385ca821873dcabeef66e73e301d8926e127d7b8b826a1285ee18526a3b4520a29e5f30952eedaa663094bde4ca5f48c8bf4cce783dc422c8fe193092a141965f48d787c33a783dbfe982961930952eedaa28342d1b49c669342f37ecfa6934340e79f67439e298ff9675342fd5338e7439e4b5a2ca75,[0x290598bb18d40041c94a3c2dbd990b5343a2128d04dc54825bab495a53d544a0ab101800001f]⟩,⟨0x8c0011,0x785c28f06269788a9ef6da69837073f9264f8387aefc624f412d9a04169341d0371aba9308083dd8521a2196018012460836b3deca1a217ec67cd6462632ff511a2b225fe2024e7622771d058a7618ea88402a5f18d34d3cee5f18d569e0225f79a3b020da235e07160002755e64020cf2753af7e1524e773b0f1c558a773af7e1524e7d017e6a12d69361c2fef24e76022107297a93621feaff3e763b0da348ee2375c136d6de7276355de70a72,[0x520b3d84082bc1a58b51cc29dc903c1d24104a0abd34d950b94b03dd2cbdd42923009800001f]⟩,⟨0x360600,0x71ddb603928241cf094eba823de5520efe8678755e4bae7649f97e237a61493461bec6136f96e38afe7447cdcfcae61b6271bb0d9a7231098e7a8a6b6239bc9346793e5a4f9776864a6e460e1677406d60510a135b9197603e1b498154113e8c1a07c27d4e8219307afa46827a9927c5726b6f676c1322791a1efd808a2b79805b12f2724a570b0ada76788c994eea774060c2b56e7471091e34928c32e65f4862791e75a34af68d0310dd46be2468b55be492797ce2bd33968d,[0x4d042b21520cad359bc5b09118cbd028123c48dcb38251b3c58dba841c5cbc5180aa31000003f]⟩,⟨0x1242041,0x4b66859f2e6a25455d0d767f32df3ccd3e7a7bbfc5b63e836cf58df5ba845509e6b74e6c72a059cabe70634d4c19b2856b096edf06891274120ac6522782b7774a852be75adc429056abfa107a935316fdd1da6a6fa277c16e512bdc8856827f4840dc47763466090fa1128d71045bbaa66375beb0e152845ba112005a6c74d21b5d0e70399c37b0ce3b17f1ba59f65247226eeff6982e19527ece903e5e6c723e343744a683fa7a683ba974528d837073f926833bced1840e3b67b2b5d06e8567becc838e892be8212e068541a568d17a98,[0x409a835cc15125a539c1bc24dd01b10d18482138cab45bb04d28c32cbbcd3dc28b0121800003f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through157 : GuidesThrough false d7q0 ar3 157 :=
  nextGuides g157 through153 (by decide +kernel)
def g161 : List Guide := [⟨0x82a040081,0x4b5eb7beee693fb4d091727011f8405a92812c69729fda7a693af4cb6e812c6a610eae7a693b2f492e817bca1e6e0a8d50a5b102ce2e4b5e113556693fb5a4314e7011f97b8e72811a4da8c066724eec7fe046857bc9a9728a8d50a564a5be2e6c535869ba055c2770456207693b2f492e1b7bca1e6e0a557bc9a9728a586c531debfa747bca1e6e0a6f6c535869ba708036d8b9a2757bc9a9728a6f6c531debfa7080374db522758248b58716157bc9a9728a557bca1e6e0a586c535869ba7434426e9cce1d8249f532ca1583870872ca92721fec1b167b8387aefc6292,[0x5943a2548c3084b9921ba32b284dd0835bd44c9d105b40ad0d839295c5425b3ca81909a000007f]⟩,⟨0xa0810160,0x785c28f06269788a9ef6da698387aefc6266837073f9264f787585b04a508387aefc624f788cc0b386508354e7130a1f836c2216461f22cf8192fe7922af1d42ba4122e6bc963a792297e23f7e41838592592e255e07160002755e64020cf27581d31e17f26a82300a24e26a3af7e1524e7d02ae873fa6680322ae4fd268788aa410522571deed242a115e04ef9b4e555e4aa0a5025522e6bc963a96,[0x41b9085a50a05d1cb489bac5943c984aa1d385b290c230c5d2d3043a155bcc5ca932009800007f]⟩,⟨0xd00521,0x7b252f0bf2628387aefc628e4d3a663b225b81ff60c3968a83877dd6468e7428502eee7a55ee2ae07e787c8b9e95826278e9c2a2ba9562f7ee9e0e833d85a680167932946dcdee915f43d3c2ee7e58f71efa328165bd00da2a6f52622bc8ca8c695ca6459e835369f094725b5fde190d1e7e20f9037ca28b4348d658c24f56ef8fea3a8c7c8a0524668c3ba91b2e0e915f52826b6a8c7c8a0525428e45cee46be6796f10bf9a4e7a7fe585e0168a4660d404b24f6c49d5a556595e404ac1d281639a22ceb6595fde190d1e884b32ff5b9a8c7c8a0524668e640b6dc35a6f83877dd6468c5f43d3c2ee88,[0x1850b1c1384db294da13dad54102cbd194220b3c9d4284d8c381b5a2c55c88bc202b189000007f]⟩,⟨0x214081468,0x638282902a5769642e4bea783ff09bbe028b2c5f34f5ae86646a3913da863c1f649b868668c20f8c8e864f056673866e19ed08849e5f7cb040048e6e532bd88136578387aefc627862c7fe67ce784ca210d56293626b137b9e934a989ebd3e6e811d1b5fe66e5177b9128e5f18d1f52c265f802f0be46a781f46cb04b68b802f0be46a8f36ac59c09e86505c60f85e5f3dc118c6d68b205b236dee8b69642e4bea8f,[0x29599cbc0c5ac293cd8b5521dcb3a48d59bd4aa30423538ac110c534bad343cdb808120180001ff]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through161 : GuidesThrough false d7q0 ar3 161 :=
  nextGuides g161 through157 (by decide +kernel)
def g165 : List Guide := [⟨0x40003fc008004,0x828604bdb274838592592e748387aefc623482882160e6748387aefc6274838592592e3482ebbd25d69182e9a082a288703f1f56ee8c82ebbd25d68870413bfa228c7bef20eba6917bed044872886f3fa39b128c7bef20eba6886f41c03e468c82882160e69482ebbd25d67e21b2a3cbb2916f41c03e468e51901b6aa2901f85f1f5d2886f3fa39b128e5192380dd6901f880e9906882753d1c2be92703f1f56ee9f70413bfa229f7bef20eba67e8387aefc629420b330ffce9170413bfa228e20857f91c6884c928887de90703f1f56ee8e20879c34fa884c94a52b12902d50e95192926f3fa39b129f6f41c03e469f,[0x33a8814152054a9a8c4ddb9d414a085d35430b9959cb5b902a1dc4b3820c3328cdbd01aa21080007ff]⟩,⟨0x7002680c7,0x19e7ddb2d26e19d0a2af966e1a073d853a551a1e788876557f3e8e577a727f2753543e724a6dbd28127c0ef076c466945086fb81928650fb2291be862a344b902a392a91379d1a39320e2228f26e31f6e725b66e8153cf64ce5f3e428c1fa6553e59c722e2551a1ea9af827c1a073d853a751a1e78887675128a138426721272d880ea723e428c1fa6753e59c722e2752cc6e0fc025f,[0x1cb50412128a3dd38d43485a3b28c3cd5b1b25c8142dc8bd22d43824daacd3c280db211988118000fff]⟩,⟨0xa0c00,0x2bf70412c67f82882160e66d2c03afe5fe7f828604bdb26d7d735de22e83618df1bece897d71413efa8361922b0536898387aefc6284838592592e84432a999a8630838592592e387e2656407e8361415739fe897fc527990e877e24399d4a836145908066897fc960df7687836b908046915d96c822629177b4b582828477bd280f52842983c85bde902985e4ff129053eb37f9266d7a822eefee6b82b4a0e3126453ef713f8e6d7a844b93226b82bd136fe26441b122ba26358387aefc62393e2f613b46893e2b27f4de89,[0x1a33828b94bac55d4a00905a44290184dd18bb255cc15c30cd40b4da9bc3c98b12a0000000f]⟩,⟨0xc24008000,0x3ee4588ac22e15ff0650da7019ed06e4ae19469486fd0a6f3aba149aca5a6bde33e34e6d2a9d476892481717e7107a096c28e756d2572d83c19f168615ff0650da141717e7107a6b0194bc5f4e5368754d471a6c2119d74ce26e786fd9faa2698387ae9466783baba8ce062d43f0f50eea49532441ced25e08f01383166a0a03ecbee25703083e9f4e730b1d483e926d8387ae9466550a03ecbee23c03083e37527383877dd6466f2e21e29cc23f189ec389a6523303fafd7680,[0x545c883521329dd12c8239ca43d8a343dc9b3acc095382d8c515c5190d3c4d9081b2a000001f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through165 : GuidesThrough false d7q0 ar3 165 :=
  nextGuides g165 through161 (by decide +kernel)
def g168 : List Guide := [⟨0xa40000,0xeab330a9a8278758f71ca7641cf094eba824ed420cf6a761db58a51565c7125865f1a796f9c989a8e8083877dd646864ebd16f24a864e211c5ff6807dc605030e5c8387aefc6286623ab251d2797841ff1c8e8b347557fda68b4e5c29798a7728e0bf014a8f6f4d9b3d6a7619a1730f868f22146fef56774e009504fe76623e14d7828f419c1fea368f2d7d6e7ed6807125897fba933b3a11d846794722abd2fe821a07c27d4e8268b466260679836696b16e804722dcf91a823e5bd8c8569b623ab5727293,[0xa112385b4b0344ad583ac9d48c19059dc03d4538a95ab43a29d59420c3c98aa1300000007]⟩,⟨0x4400000080,0x3c395d9772538387aefc62315c216a3a42191d75d15cc6823fa59e95e66123bd1f3b1a8883851dc4a687228a7f9e9e7643287cf752308387aefc622d36bc926d4e8d228d73cce28c21f9a2336e876145908066954c9cdfb82e800b64a9d48a347b6d274d52887b6d274d527a6f77d9bf3e8d8387aefc628458b0a721ce805a32ed94e6487e00c6d0da812ea9096f6e9f471720c9264a67adedb57e43111784896a474b9def9da28841caab71d6823fa59e95e6837b23480f46827a822eefee3353ef713f8e6d4b9def9da2566f5b488ed68337fca84f7e344dedcbf90e3322740d86128d41caab71d681,[0x5209bb2c22d4d98ca915850a233c3b1485cc58b9b90dd1845cab03d444b901b28a0000007]⟩,⟨0xe40,0x125d682d46633446d5bca27212a31936fa63345e10bfde72125d995362633446a496867212a34a5d1663345ddf99c27246658304225d467cbe075e5d7bd7dc1b0a7d10225600ea6a100b1afdae6a7bd80d41267d1021f3b4b26a100ab8b1766a79a587f69e7d79a67db52a7d207d40ea8260436943af06a2206605e74660435208abcaa27f0822b8de997aa6746c262834b147c94a55349a0cc60e557f07f192c2997aa73904962834b178ef6655349a3dec2a558354345a3a398354f8f2aa397dbbb4fe727e7dbb83d8567e349a0cc60e7534b147c94a75349a3dec2a7534b178ef6675,[0x3b49280952150c1835c885c239dab80d4c021ad25c99343d31dda42bcc4c398a3290000000f]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through168 : GuidesThrough false d7q0 ar3 168 :=
  nextGuides g168 through165 (by decide +kernel)
def g171 : List Guide := [⟨0x8000045,0x57ebee4236673ec532afe2507c9c2e8ea26556d65e7f5e5145565e119a581e8f86887a504e575c5e9a5177d6f1f696677f8d55da0e7f45565e119a796b92d33e86736d1397b96a7e0c705d94e664516806bfc67882ee2b01da0f3b1683f486514cf248c21a1a2f75128906788258654412644e1581104251722bb9bd0e514330def5da512f751216a6970306f5227a7f3383049c8a912f751216a65864620804d250463013a9ae702f751216a67907edd69846702dc200830a5060e19294fa655b4f12c29e912aee0bdf4273,[0x3db498449a040d4ab1b28d98c23d10125c1a923055cd5b8ca841523dcc3bba908231800000f]⟩,⟨0x100000f,0x2927a30de8a202f6bea3288294bc223fa883a27c6bd563e0293a115868a202f9d104e88294bf34a16883a2829098e3e2c2955beaa7e6f69b3821e5d5e060d65a68f523e14c93290297f4801866f5e05dc3f8a8f523e45ef4e90297f16db6a6f7df1b0d4a68a7df21320de8a202eec22a2915fe730eaa29774563f811a6022991c5bfe58031531b3ee2d5d8616597a69126ed841a66e22994d821a580315c526422d5d86477f9669126f0967c26e53bc9fa73a967fa831c4aa9622994d821a965dd12b4b1e965dd1efe38e967e0a3ef2be7e77dbc67bce8f77db9555b28f837073f92691,[0xbacc5011a11d91c0b49b885d44da052b23dc83254c2938dd2b2da0bc4bbc53028a11800001f]⟩,⟨0x8000100,0x31ac957b02723220bc8b2e72345e1c944e5f3446a49686723446e191125f345ddf99c27230fddfb77674312c55bdee743477aa40aa5f3462c1e68e9a368e3b87465f6d1918bd3a6e367700840a5f6dbbb5d3de6e1c1f551cb22334b147c94a55349a0cc60e552a7b39379e997aa7390496282a63f94bfa142a7b344f361422baaf42c29323179b4fb2937dd79f43c22a36a7c933a25f3692e0d89666602d73b58a1c7bc0a117ce777bd7dc1b0a777bd7dc1b0a7d349a0cc60e7534b147c94a750cc115c782740cef8bcdfa74,[0x5d3a830c1830da1404c1dd4bba152954b3a0ab4d95041cc039d9cd458c3918ab020000003]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through171 : GuidesThrough false d7q0 ar3 171 :=
  nextGuides g171 through168 (by decide +kernel)
def g174 : List Guide := [⟨0x30000,0x308b9d164a0e30940fa31a0e8387aa847a5a3b40f4c3ee4f83858de1465a3b452e0a564f3b4520a29e5f06d1d45d824d3b40e75c365039e4b5a2ca5506d60da3ea4d3b4520a29e5039e298ff96556b92cf2e9a0c7d3e2699de2845e98f0c62a245e772692ea216c90a42f66216d9ef5c96623b40beb48e5d3b452e0a565f06d1e06d664d3b40f4c3ee506b9044f9665b06d619b3ce4d3b452e0a56506b8e2856325b825078ac3a986ff9b19612113a835d23b235385c4120be613862970a5a6166bbb085de5c3b40e75c364f66b993e2aa5c3b4520a29e4f,[0x580bc91c104588bd84a30dad2a345193c54a1d2984dc9ad03a5b123d443a1ab1008000003]⟩,⟨0x900,0x5b9fce4686897c1fbb8fbe790684f8c01679372dcfc7ae3c5b9f6bfa4e897c20b14e4a790685ee7ea279372e3213e63c1cea6a783e910424b76e7aa3685a27589a763b75cff0028c780e3cebce8f6859f6327e763b7601161e8c780e6e11ea8f2c2928a776916625b0bb76a314423a12c68c2e0221649a8f05426a4cca7614426b38e28c2e02528ab68f05423926ae763adb9f5dce943adc63f63e9450a2f5a5ee9450a3ba3e5e943de4a15afaa1590046b00a920754cce132922ffc8e598282052afe190e865db8bebf8e825d5f1138c2862ffcbf7f9e82052b2f3f2a865db8efe5aa825d5f425ede86,[0x9221814d9c854dd2b1455818b04ba42d33c584bc09522b935ac0d39b43b1a8a100000003]⟩,⟨0x40000001,0x2088747da64b71752a3e6a8324c03d9b566e4edb08cbde177ab407403e7548248737f2535924d0683a824cb2b255ee8552554fccbe852ffd3d97b21f7bb0911f5a938387aefc6293619097ff768241a9d5053a343bf9c8567e1d7bca1ed6068d22b5fcc98e4b8387aefc6279780e060a328351c34f7f9e892eada8c10a6e7ceada59e6755feeb9aa522762ac018c4a82660c5f579a8d43d75d5122347bca1ed6067948ff3e1b5e894182609e6a535613e4201e275a4039f50e824ccc400c9a857bca1ed60693672c6e4b4e8d8387aefc628d,[0x5a009d9cd3421c8a95390d05ad40bdb13a5cc542a339803139ca532cbc3b012a188000003]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through174 : GuidesThrough false d7q0 ar3 174 :=
  nextGuides g174 through171 (by decide +kernel)
def g177 : List Guide := [⟨0x4080,0x690209625606300fe6d9fa3839d4c56c7e6e0b81f6a7de341d4344688e7c8387aefc62195f4a3c79e645215dfe924a438387aefc625e0ae99f20ba9360032b6ab66d2e9ed4cd5e792ef6d4eab6847bc0be956a82207ccef1ca6c71f43c443217207ccef0da5346348839aa8d8387aefc624f2b081cf8ee44788aa7e6aa815f7cebc6c6485f7cebc6c6745f4a3c79e674788aa7e6aa6939d4b1bd0a678387aefc624a177c2eb5ce6d483aaed58a286bdf6b74b66b2e9ed4d3ee796c44ca0e766b,[0x22dcd081c138ada84304950c5c9bb2450338dc21494d5b823311a548bbc211b0828000003]⟩,⟨0x50000000,0x11dc7cf9fa3c1b975728fa3e2fa8edf7e23c41cf3a74d63e6e34f1d72a951dae36ed2e924af9066f6e801dadd028328479b3c832968050be77039e8a6123f12b86958387aefc628a64aa0c1fa2923d03de8fa67748fe4c3a967741b71c79ee6a43f347b7ba4064f53113ca6a7841cdf6726a6f4d6a89ae772d841cf4066a22146fef56776f4d9bafca7761903751264840e3b206465277b9d458a64a619037c3865240e3b193e64865b6aae9ae4a65f28bb4da624c4e19b91a62313beecd0e7b6d201323be7b44c625fbe27a837042d30a7a788c994eea7a51d788f3be7a4b2ade8b3e7b837073f9267a1ecc1b1c2e7b4b2bd449ca7b,[0x11ad4235cc8b2339ad5c841a9cdb9050815c25b12cb8d3d2403c1558a43882a1318000003]⟩,⟨0x100080004,0x38653f010e5e4753734aa25628d0e33bf62e2c7511781614385f41bca6557e08ebd6f26c3a9613ca065e70d830160204234d97477e71392ddc801e8d5995f9c8c607514b67a5429b50bca62cca6f52ebfee9426c2d0ae5ec6e924e00cb879a9b2d900495ee144c533e5ed26c397e8a9ef66b2b0277ad762e51d63287e66f3a925a72de5545921641b2812f3d83c63a927841ff1c8e6a20fba826067a73dd2f89966a2234f6d2b2713299418c7a8d4521bc6de256564a8569de071d3d044372812d0ae5ec6e9d46aa0a40a61b46aa0ab30681374acfb7ce6b,[0x18cb8a2c1939d324584dd34015cb89ac011d3285ba0a2db54dd3c0c904c382a10b18000007]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through177 : GuidesThrough false d7q0 ar3 177 :=
  nextGuides g177 through174 (by decide +kernel)
def g180 : List Guide := [⟨0x60008,0x6271319b326f58ad217ee66f7bbfc5b63e8356b0b2277e836f9c677382a44370f272d25a6b096edf068930d36fc3d25a5afdb29a46a441ade2d54e898387aefc62866f4d6a174e6c645f40377e3271091e3492713c2ce5cf1e326843954dda867f39e96e26714edf628e22843d395386be987483eed6ba3f2201529d2e8759255ce2f63a1808f55d323f22cb6d964a3a6b0f6f6d8a987d611e535a87788c994eea7a6790567d16892cd09846f6891e75a34af68d6781d15a728d6843954dda9c,[0x495c01854239d0a834aa594195483d8bcd03423895d29a3adc3530bdccbc30929a00000007]⟩,⟨0x610020000012,0x5ff5d2cb8e8c01f1f8d106a16af0862cce8c5f1480b66e75300eea3646a143f16b02c6754634883df6a1299a0f28e68c602d92a68e8c512f3b9f36a16b284607ce8c5edcc0db6e752997bc7fc67543f3bdabe68c454798db36a129b149c4268c01dabe35c6a150424c3c76a12ff7af9b06a1440af847268c440d78be72906c3ff0cdae8f3494efe6e29f6c3ff0cdae906c3ff0cdae9d34ae7d9cb29043f3eb08a29f0eecfc130e9d349162a2da9c0eecfc130e8f0eecfc130e904330cbfb92906bf0f6576e8f52afe9d0669c4330cbfb929d33d1d0d9d2900e9e019cce8f33d1d068629f6bf0f6576e90440d78be729d4330cb8a229f0e9e019cce906638460a2aa15042df47aaa1670dfad1aaa15118940f2aa1,[0x841d5abb349ab9c90215584404953d8d30824295b09d24abca3c1b2bc4d5bd2289318000003f]⟩,⟨0x200,0xa6009b6dab133982eb406550aeb6bca42b13380f3b0ca550a60ff7566b133985fda22550aec6188ceb1338124d6e6553380f3b0ca7533982eb40675338124d6e67533985fda22757dbb83d85698493df3ad96967dbbb4fe7298493f4bb85a96436974d522a2435239d1e6a23449343a322534b147c94a55349a0cc60e55344965604e2534b178ef6655349a3dec2a555438d9103e96543a311b02967bc0a117ce987bd7dc1b0a987bd7dc1b0aa7349a0cc60e7534b147c94a75349a3dec2a7534b178ef6675,[0x3a94a81da0db514d043c00d921c315aa34909dd4081cbd203cdb0d423b9a0ab010000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through180 : GuidesThrough false d7q0 ar3 180 :=
  nextGuides g180 through177 (by decide +kernel)
def g183 : List Guide := [⟨0x4,0x661559df1e6a66133d3bea6a3370c22f2e776f54e685de77337b515f32776f5f75b5e27740a4ab318e2a8387aefc626a3d05efd12e7773404efb1614838592592e6a3d107f01327773426b9e4a1441d77d7a4e237e081891ca2a40a6c8a4ba6a40a4ac01866a1b9c821cea2305b958021e773d05f1d91a772a3152c74e6a05c3e73222773d1081091e772a2f36241a6a3c8f15861699337c299cb27d6f604df3627d05c4bd67b67d3d11573eb27d7824146a4e1c71f62782669905c4bf6fa27d3d1159469e7d73c4bff2427d734268cc6a5f73404c29365f039004b77e5f038de8144a5f,[0x43dd232804d5a18c2c93b5ad09a35104580cc19212b8cdd2d3c5ccb3a3918b2280000001]⟩,⟨0x1000,0x711da312b687714c19192e8702e3ad91b28f39cb3cfc9e820340999ea28f3a2829098e820760f3da2e5207a6a4e3e252098a43b316a32967dbd82e6f297f16db6a6f835063256291835031ff46910378dff1628f202eebb2226e041b7d08068f204626b55e6e215f3d8fb24c29b663a9ea6f299f28a6ae6f0f0da4b0527d3462c05f8a7c2ee81d24a22d2f2dce2e562d07743fa5229622baaf42c29323179b4fb293202eebb222602c90affa3ea9601638b24e976f113686368e6f9c98999e8e7bc0a117ce7d5e060d65a68f5e62f972968f349a0cc60e8f34b147c94a8f16b75175528b16a01672168b,[0x5a11884b44b393a28d11add22d4a00b42580ac51d83b4c0391dd3d8c4b818ab120000001]⟩,⟨0x40,0x19c26e4d865d5ed5b6c536345955fce60e886c9140b49e9051af5e104aa91e4736d5f28c0fde024a7a4d3fb5a8aab2806638779766945a5841ca1e71663846714a746eeeaa9792841f54098e9a8a5ed5b6c5369431b335c44e811f54098dbe8838e15442ae9173d2f0123e7559557d1ece915f758c78b2a96c09f87a268d6638779766346c09f87a267553ca86d0127b5fed8906325d602dc2d52a8c6f0fc762f29f5ff468918e8c5ddd6dbdb2845ff468926a8e39e0dd66428782de5f8c4e71533d9d1d1e4d82593a6dfe815ed5b6c536a169401f244a7b2b591994328c67cf0b61f288523f65856a9180965f1fa68c810735f7869f39e0dd66428a1f54098e9a8758f6f2fdf6886c8693dd6e8038e15442ae886638779766a1,[0x585521a3443a490b849995d2ac8b935c09c3428d854a3c85c3b0d3a933b2892018000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through183 : GuidesThrough false d7q0 ar3 183 :=
  nextGuides g183 through180 (by decide +kernel)
def g186 : List Guide := [⟨0x10,0x6ab842db966e6ac0b568666e04e8470b3e8f79317c91565e1be657f6328004f70f81aa8f7939ef1e265e1be87499668063bb863a7a6e63c3f8c74a6e231b47d76680231d647a9a807173dad20e973c8f0c63429974042b2f325774151048d257707454004e9705e7d1d5a28f1ce5e1aa26807d2fa07aa65e05f69a4c0e8f1ce7fe4d5a807d381307765e3d8e929606997503b23a86577514975426577173dad812971ce7fe4d5a1c30971f8b7e7c32963470f67c2a9845e3be2d2a9e9bcd5a2d6fe9b4d3e67877e5fee806786ff87d4a527877f4c75e7278,[0xbab5abd042b5b1481c24db9d4530210b8240ad94c9250dc28191a44d3898122b0000001]⟩,⟨0x80000,0xc790576c2327c168f010a322f524389b6320221773efe3202c0ae26fe5318cdecb6ee5343001d96ea534e293da6c2532aee417d1e6401bb99c0b6644bc70e5642640c702784aa6419d0b9c942510eec17aeda515290f7ae629c3027b0d9823a3b39d0641a3a02c18667ee534c3a11563a4f594b4327fa4f4e2a15e7b2534bc744667e640c705d94e664717c857d1e3a7c8ea507b63a2b8fdca2ca4f18cdee806e5343001f606a5338a10e748a4f2aee41ef7e6401bb9a331664,[0x12a0acdb3cc01c4d5c510345d0120d8b394a33a9c1b8dad4a5049c20db81a0b290000001]⟩,⟨0x10000000,0x411559079e0819d2e7f04a5301974fe60e0f65bc1fe9167c533ee14146196c903baefa4d6b2d7415423f2e88c6eff6872c03afe5fe7f60602306b6500ef58412a6738387aefc624857927855a27318cc2a9b32517fc527990e876ff86a67f28017989f209a696891992a7e7f8387aefc627082f0ea421e6f4692c9e99665820657eefe6a606027f0d6286b3e97e22291824d7278fe6e0b643f7f4a6d15193f86b63a5e5e3b5792670ca96cb9ce512b9c0a628a568387aefc62145b85c10e4a566022f23bfe2d6964d65d6271,[0x1da249540ab8250280c93c5ab059c54bc3050c5d4a1b90b24b4152cb9b9b092a00000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through186 : GuidesThrough false d7q0 ar3 186 :=
  nextGuides g186 through183 (by decide +kernel)
def g189 : List Guide := [⟨0x10000000,0x5e0599117e68664effd6ce383b16845c82296af866fed293760cd95b2a9330770ad762761719f4fdfa7210d2871ca64631a9a6e8224682b4bff1da46780684b57e4653efbd4352a64ac33bc42e7768f68472ea763b1683f4865118084c2c9e475b2b2e8052807806844d824653efbd4352521f576ecfbe7771308d293e297a38a6d742727fa833e05aa61dfd171d1a75759bbfa0028d82b4bf7f7a3b2dc149aa36756474a4c436751dfd81892a693ea185f36a691dfd4bd6864f5d7bdb3f52763ea11bb0ea757a2774e1624771308cb6de5182b4bf7f7a465096812356806a874d82028d7fa833e05a524ac33c368e77,[0x29c0dab15021324882c5bd518148bc10dd4b1c04d5a3b49aa4d243d983b2181288000001]⟩,⟨0x10000,0x6509a5519a7329a338e2ae324eab2cbe2a710faa8799ca3c017c2e9cb2482fb7ea18f2333e65287802822a9d1642764852def513025345485f789a842d8423eb4e867607c815363d017bf8bba65215fea404a27018e31c1ebaa839da3427868404ab965e1a495b9b43ee36845c14459b4a6d3bab6de17e8a404f10fbd28b5e404abe628d45cee46be6790496e48d3e435dc3ce31165e4660d404b2196b3a070f2663607a2bacb68704ab965ef649404ea4eafa8c512056bae6720ef791451e87652484925aa42bf16f385e0e5f3f9967a68d83877dd6468e69645f72068e578c7717927b,[0x1cd409235933b5c038abca34d04a2d41b0c5d02291bd01248bdba85c1b98a82130000001]⟩,⟨0x80,0x34323a799a5e1d40aa039a3f1e8f8be4fa9e16365026f6657a2f5de0d6456478db68ca4e7f8d55da0e7f72184a32c66a3ec08c8166a44b923f4a2a71323cfb71926f764761027a737c8ea507b63a3f996019b2573f996019b21a3b1683f486512f6db27f4a213ccea224e26e1e8f5abede4f3f33c686724d1e8f50ea9e27788bc0eece465101b26176803f33c686726d2ad6d1df7a687a2f93f1124583383eb9a64c72192273b66a3336cb9f12703702081b26a81e8f86fada282dc200830a503f7ffe9fde692aee0bdf4273,[0x22cb0b9345bd4598201a4c2d11b0d984d2bbd82154b490d5abc0d34bc39280b218000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through189 : GuidesThrough false d7q0 ar3 189 :=
  nextGuides g189 through186 (by decide +kernel)
def g192 : List Guide := [⟨0x10000000,0x139c35abce4371752a3e6a8371d2164b5a832a9d164276481085b4c4827857b8d8b5024a52554fccbe855c0dac99e686483cef9f96613f4cc0aac29316380a7df22d2d9a4c11b26f3c3f796032588387aefc627951666372ae890a262c31c284151ef88dd28b0a07c3806e76744f68df8a495b1e7c3f3e7637eb70efc2860b3cf057b638048b29b1c2810b3cf057b68415da7412f26416380a7df2441ba176a1269071dfce2d127533109e0582868387aefc62710a262c31c23958f65a61c282081ba9d0c6887bca1ed606ad,[0x1d104b2054d890d41aaa18db90c3b3458d4c3d90352daba0449bb42c9baa1b1008000001]⟩,⟨0x20000000,0x623f60248e6e724bbebcb2575644b8abf67f724bc1fc92576d25f42eae577d7db616ba5001af87a0ea51727e65e83e65344ab001ca7c77f168883257694febd27e6e7173da4bfe78833d93854e50694fed726e6e39d03045267c241715b69e73624e2bf3c66e664c5082166e611880e2326e57f05a32627f19f180e066736ff73e2de65777f3874a8657742f054c566573d414c542780b6f9ace625120ab10f04273759d024fe6786eb12678fa781888c875da73079da383668f,[0x2db304a1d59b1cd4014b9a0288d3c5901a394dc52c09533ca14248badb8812a318000001]⟩,⟨0x4000000,0x33aadbf3b66f6227a7697e783aed77da8a7372636317826c22715b89e6830450d229967316ae7e41daa46481fd42ca40580ec4ed1e7137dfc2864a734507b8666278525f622f628b6826653efa735b734c51de8c5c3687a2ca8a297a73764a8b419dc4d2a28b17ad91531a405b2a7d3b3a6c3a20631d2a6b667545cda2a4517822c77e7321d9e5b23a8775c78ce0aa6f239f865fca7b6846b8fba6776ef0afa2da7722715b89e68a50354e61de7b82b00bcc9a734d74ff779e874e15683dba6b580ec55f7e71485372615e715c3687a2ca83525f6314228b54651b0f8a7122887e27be8c7b5cd8fd4290,[0x50dbc9ac0310dc1354bc9a41810dca382c1b25285c3a343d0dbc8150aba9208318000001]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through192 : GuidesThrough false d7q0 ar3 192 :=
  nextGuides g192 through189 (by decide +kernel)
def g196 : List Guide := [⟨0x0,0x81593580e21d8258bea4761d75478cd2b61d764715f64a1d585066307ab2594fef540eb264620edea6b2656198023ab24123523e7e9d4023c91aea9d4d34faecaa9d4c3571c9169d67cca0e9327e46221b393e7e4721a45cd27e73de49975e7e4123530cbe9d4023c9e92a9d4d34fbbaea9d4c357297569d67cca3bf5e7e46221e0f6a7e4721a732fe7e73de4c6d8a7e412353887e9d4023ca64ea9d4d34fc36aa9d4c357313169d67cca010a27e46221a60ae7e4721a384427e73de48bece7e607fc3bc4a9275478da0f692764716c48a926c916c6a769240255e135620412352ba3e9d4023c996aa9d4d34fb686a9d4c357244d69d67cc9f46ae7e46221996ba7e4721a2ba4e7e73de47f4da7e607fc2ee0a9275478cd2b692764715f64a926c916b9c369240255e799a20,[]⟩,⟨0x0,0x29834031827a347e24b8de7a299a7b34be7a34955fbc1a7a29830d037a7a347df18ad67a299a4806b67a34952c8e127a2983dc2b827a347ec0b2de7a299b172ebe7a3495fbb61a7a763dac4d023d6b42c7c5a63d51210633fe3d5109cb30c23d2982e604fa7a347dca8c567a299a2108367a3495058f927a763d71cf423d6b428d47e63d51201c3cfe3d5108e139c23d527a18a5b641736ac63bca41529153a8f2417382013f06410f07b397765d1a02981ed25d504688037e5d505dc306ba5d0f07e5258e5d1a02c9acea5d5047b1580e5d505eec5b4a5d0f091289f65d1a03f711525d5046c2813e5d505dfd847a5d68f5035fc6a70f0944180e5d1a04289f6a5d5047ebd5ce5d505f26d90a5d68f47fc4d6a7,[]⟩,⟨0x0,0x1ea3457ae2251eba807e1e25044996f7e2250460d1fb1e253b44fa62fa6a722b0ebb8e6a3b16845c826a71fc98b5166a330ffdea7a9840c254139a6a4093de0d226a6d420cabde982acd80c36e6a2a9f0abcf66a3b44f9fafe6a722b0e53926a3b1683f4866a71fc984d1a6a330ffff2669840c253ab9e6a4093dda5266a6d420eb3ca982acd805b726a2a9f0a54fa6a2a9c160212632ab351054e632a9c173a06632ab3523d426305f9e31a767d3cdf9526d27d066e0a2aa27d3d53bc36fe7d330fffb3faa74b254d32567d4b997442827d6d420e755ea71f3ab0d3727d1faed7e39e7d,[]⟩,⟨0x0,0x2927a30de9c0c8fe240966c0306a1410a9c0d040950c26c0293a115869c0c90a6d9066c0307c825b29c0d04cde9326c6c2b3c61de3a6c59b268563a7dbaab976698132668ad7e6c139a8fbdaa6c7dbba155f29813272d45ee6c139b54561a6c83392822267e8338f6fc0a7e7d8ccd3e12987e00f44e3e986bba253e623a13087642ae6c1365624f9e6c6bba878a9a3a13096c013a6c1366580e2a6c8338f6fc0aa75438d9103e96543a311b02968387aefc627e837073f9267e8387aefc62a753bc9fa73a96545f3cbdde960ec467887e850f4fc99be6850ec55d470a850f50bf5a7285,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through196 : GuidesThrough false d7q0 ar3 196 :=
  nextGuides g196 through192 (by decide +kernel)
def g201 : List Guide := [⟨0x0,0x2478c37886662677d5bfae662413695eba552313e03b26552dc230d92e665c15e3eb5a415f147f56164137b101bd76ab13672e85ea721466b7a97e72241369c6b6552313e0a322552dc231a926665c15e45356415f147fbe124137b1022572ab13672e1dee721466b7418272801af6389a72811a7f5c2e72801af5d09e72811a7ef4327205491ac64e3909473f549e39367e26a322b36cf08f33da666eefa17b02660860c7bea23944e97c4dc65545e905715a55763a2db12a660860c95e923944e97be5ca5545e905095e55763a2e81226615da8dd192ab16da16f526ab20bbe49126a7,[]⟩,⟨0x0,0x299d8cb6e6942e9b3a68ca947e19596842948317071a2694299f4d25a6942e9cfad78a9441c300ce369446c0ae801a947e1a56de829483180490669465f6a335f2946af450e7d69443f16a31f29c46f0059cae9c5c14ed845e9c5f1388ef1a9c2b9c9efb7a942bc2f7033a9c2ec1926df69c37d5012da69c3ad39c98629c80186bacd6942b9e5f6a3a942bc407f8ba9c2ec2a363769c43c21312ca9437d54f2aa69c3ad3ea95629c80196923169467f5b57a869443f16a32ce9c46f0059d8a9c5c14ed853a9c5f1388eff69c2b9c9effc6942bc2f704169c2ec1926ed29c37d5012e829c3ad39c993e9c80186bb122942b9e5f6e86942bc407f9969c2ec2a364529c43c21317169437d54f2b829c3ad3ea963e9c80196927629467f5b57ed294,[]⟩,⟨0x0,0x7e0a3534fe6a661559df1e6a7e081891ca6a66133d3bea6a21d78990ce7675b0893d5e7621dffc1d9e7675b8fbca2e768387aefc626a6b92d3a6826a838592592e6a6b90b7034e6a661559df1e2a7e0a3534fe2a553286a682a35538dc901ea36b92d3a6822a8387aefc622a20be8b87ea76587df5bcaea374978b347a7620c6fe14ba7658844ba64aa3749ffdc14a76337a0cf97e7d6f5e31502e7d37de7ef85e7d73c2a34f0e7d3d0f3a9b7e7d4909a8466e7d682ed9a20663587363c57e5d7429474cf66368352f8ba26358758068b25d742f9d3692634173b659fe7d4d6e2404ee7d598c7f0d425d598e9bb0765d,[]⟩,⟨0x0,0x2c691052c6535854a27036532cf472662e5358e004839e533ba82d2736537d8988535e533c05193426537de674604e533ba8ea07f2537d8a45341a533c05d614e2537de731410a5350468eeb3a3a5b417372963a19ec9eca4a3a1a03d9cd863a2c6a61ddca535855f3fb3a532cf5c3f1325358e1560ea2535046c079523a5b41a500ae3a19ecd058623a1a040b5b9e3a7874f0b7ce64788c2bbb0a647874384ee664788b735222645e6a5b21066469653fa862645e693f9bee64696424234a642d825f05aa9c6468d5aa769c2e0dc119129c64f437bdde9c,[]⟩,⟨0x0,0x5f8fc5d663905fb4a26b6390b9e1b8cfe960ba9a07b8e9603f53bd29e962c918a60f2ae26e4f9b8066f05fb4a2792847bebedd35e912c9ac18632ae26e74781566f05f8fc5e4284093d6ecf76392b51289af26f7eef36c9be962b4edad1a26f404e2e1dc693405e4e9ef69303f53bd6ea962c918a61ceae26e4f9b72a6f05fb4a26b6847bebedd282912c9ac1870eae26e747807a6f05f8fc5d6684093d6ed052392b51289bce6f7eef36cfc2962b4edad27e6f404e2e23ca93405e4ea4fa937966d06026967e2583c5c2917976f0e156967e2335fc7291,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through201 : GuidesThrough false d7q0 ar3 201 :=
  nextGuides g201 through196 (by decide +kernel)
def g206 : List Guide := [⟨0x0,0x402a5571f6274129de958a27127dde014a45167c028f9a4581598025164382590948aa437169a37a3e602dab26fb325f0620751d2e43071ffe40c243127dde694645167c02f796458159808d1243825909b0a6437169a51a2e602dab27cb2a5f062075852a43071ffea8be433200ce9cc65135fef32b16513200d03cb65135fef4cb0651298533cd46362d83585b963679048a8a365f7b039cd15e5f075ef0d1be367c8749e4d2457d86d308664521a752715a27075ef271ae367c874b84c2457d86d4a8564521a752d956277a72404d26607e7064db7660,[]⟩,⟨0x0,0xec6b1b3b6043eb0685f7604553e31cc1e134943c4212e131676584b020446600ef6c2041d57b23fee0b593bd6969e0b4ecc9861ea1865cd569446161a0c8767220b55f0abbdd20b56574d13e213494f237a56184a5cdf68f2136c63e6c39e166b92d3a682158387aefc6215661559df1e157e0a3534fe158387aefc62146b92d3a682144943c4212e004eda82c1a618553e31cc1e00533ee141460d7e0a3534fe14661559df1e14533ee14146184eda82c1a60d60697918ae176c63e6c39e17,[]⟩,⟨0x0,0x785c37cb5a28788aadd1d22878758f71ca280b3fb41172290bb3db219e290ba512ab32293dc1baa46a2a3e35e1b4962a3e27193e2a2a8354f0d48a27836c2bd7c6278387a0216a273adf4f98ee2b3b0dc59f662b3af8a73f5e2b294ba12b46272962dc2e8227297e507826276bdf768ffe2a6c539da02a2a6c44d529be2a04a92a4d8a2c3dc1d385de29051d515db62c3e35fa960a29050e88e74a2c3e27321f9e290bc1b64942220511dad7d228054050de4a28052b327e4228,[]⟩,⟨0x0,0x838592592e148387aefc626b8387aefc6214838592592e6b82882160e689828604bdb2892962612c32981a54b9c31e9a73426b9e4a33193986500e82347727dd9a1473404efb1633193ba2f3428234794480ce14022cc0f7fa2440a6c8a4ba8940a4ac018689722bdabe829a193ba2f3422b7342d4eb2a823df52ee1da9b34794480ce6b7344f18e5e823df74b850e9b347727dd9a6b593c7bebb29261977216f6941289079aea943e7499b85a9471dab4df927471deee25fa744e6d84f15a7d1a529d1fea821a54b9c31e826f5e31502e7d7229be1b4e823e3f84b29674722bdabe82823e43bdf8fe74,[]⟩,⟨0x0,0x7d89260726567de6121416562a9d16427648347ea7fa0a562acb8c48ee483495e2fd465619ed9a57020d4ebfe68fee6e4f059799a26e43d798218a9143c05d1e4e915337a300d688532067fd9a887870a0382a6b78596534ee1478596534ee6b7870a0382a1465ae8b41ba385dfbabf33e795de470f002795de470f002585dfbabf33e580ef2b76f965f837073f9267c504ef4b26e0650abe0bf5e067870a0382a3976270c181699532067fd9a7d123d686a7e74126bde70f67433273f74427e68f5563f669123e3fbf5525d0f079fbf625d2acb8c48ee74837073f9268d2a9d164276748387aefc628d,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through206 : GuidesThrough false d7q0 ar3 206 :=
  nextGuides g206 through201 (by decide +kernel)
def g211 : List Guide := [⟨0x0,0x348018bc9e36253f07076a393d4f608b967c68a7892bc23b253f9a79bea319f2543bfa6b1888638b02853f995fb1b6697cb90e8356714e54a15b06854ec8c86b32854eee2b07222d71a05a1a7e893499a1892a324eaf9cf7366c19f254a3f66b188865faea853f996019b2697cb90e1b5a714e54a3caee854ec8cadb1a854eee2c3f162d71a0594a86893499a1212e324eaf9eff226c3d53bc36fe7d1dfcd347de8f7e9c8703be901dfcd61fc28f7e9c89dba29019bff1be8a8371e6382e328919bff35e7a8371e639ce228934afe6d1ae5d3d4f60f392965dc410cdbeac4c9fe2d38a644949f6e8ba92,[]⟩,⟨0x0,0x838592592e708387aa847a2f8387aefc627083858de1462f11fe322eb2767e1a9df46661120cfaa51e767e23108136612969d2f1ee727e1ab8c39a612967b64eba727e232b506a618387aefc62386fe9a1f1869377e5f875b6906ff86a67f29377f4c0ec229071740e85c297786e8f55b6a7838592592ea329985e908675299a7b33ba7529b1ebd4e67529b408781a754e6f9eebeea2231d6f10ae7c17dc46b5f6287e00c2592e693bdec4a1a25317e4b942c6287e04fb9f96693bdca7fe6e5317ead2a5c639838592592e365e5f62a602965e69f1d60696,[]⟩,⟨0x0,0x2ceaa5b2e4406cccee97e447a66d14116517e64f5cf66513c19c1ace6473a1aaf65be473092a141965f3291b388be5f2c9aad928a992b9d77218a152c9d00451e1538e30fdc025539e298ff965543b25e845e0644b1e7a7f2062dcea2873e7c45cafe77e25f1cdcbe35866002d7f5257e4d06d619b3ce4d7a701c0b66517e6e4099b6511599ac924e274c401b65f2454d3fa489864538d0d6076e6643b25e845e5d36b5e2e4924e3ab40772e24e4a250112be344e2325a10e347507f540b63879063fc13e497b055208664961f95355425b62f8dc78d65b,[]⟩,⟨0x0,0x7ca1d3801a96671b3c932638318110cdba991daf1a00fa9a5dfbd0a9ae7666022aa22a4871fc98b516514b41775452774ed6f003e62d32da874c1a701daf10bdf6753c957e20c6485dfbd111aa7666022b0a264871fc984d1a514b4177bc4e774ed6f13bda2d32da881c12701daf1125f2753c957e88c2481ea3458546283eec6b087a7579eb710182723eec6ca86a7579eb71697e72246df3ea4e3931810be39a9946f6873db2aa1daf161012553eec74c842691daf15a816756c3a5e9cd64a1daf15a816553eec75983a691daf161012756c3a603cc64a8387ae9466604b417754527d5865dd6a5e921daf1e6e565d,[]⟩,⟨0x0,0x19117c9cc64a838592592e481919ef29964a8387aefc6248790cfb141a7d169707eef2607a703f580a4821de9e7fd27a3bf6777f363e7a725bfb3e4821e0bb23067a3bfab0c59e3e793d2a9fde7e8387aefc625222de232b2e7a838592592e5222e03fce627a7e2434b32a7d7a7260e55e3d7e2651565e7b7e2434b32a7b7a725bfb3ea1790cfffe3a7d7ff020d31e7d1f8e7f9bfa4a790f1ca16e7b23ddba28da7a1f96f228ca4a790cfffe3a7b23dfd6cc0e7a7e24399d4a7d7a725bfb3e3d7e2656407e7b7e24399d4a7b7ef0b6f6a67d7ff0401a3a7d7a725bfb3e527ef2d399da7b7ff25cbd6e7b7a703f580a527ef0b6f6a67b7ff0401a3a7b82527ef8227e8387aefc623d828825d8ce3d1e46b780367a1e48d4236a7a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through211 : GuidesThrough false d7q0 ar3 211 :=
  nextGuides g211 through206 (by decide +kernel)
def g216 : List Guide := [⟨0x0,0x30a89fbe320430d715c4aa046ff967de32146fcaf1d7ba14098a07813e0c054040008e126fcaf1d7ba0b483aaed58a136ff967de320b480c38cf12137bc0ba1d821632dabd5b7a0433093361f20475487e0096157576f4070e1541a42b8cee183c145a939e053c42d09a16050bd6c5f7e21241a42b8cee134175b5867613483aaed58a187576f4070e1437aff1c6560575487e00961437de67ccce050bbc33dc320c20d625cfbe023913039ade1438e48d946614483aaed58a0d6fcaf1d7ba156ff967de3215,[]⟩,⟨0x0,0x2ea91337922c05ce10f45ea06d835640be8b230cfd6d6a980ab58455028b6ff3cdf0e29858536f4752572c5f6b050e571ed6e0f282861cdcf005de8f317f1e744e7432df66efba8f1085feb9667405ce10f7cea06d8356442e8b230cfd6e46980ab58458728b6ff3cdf1be9858536f490a572c5f6b06c6571ed6e0f6ce861cdcf006ba8f317f1e76067432df66f0968f1085febb1e74178f8ca626a27966d06026967228c85182980b9e1b8cfe963b39de4fee980b9f73989e7c7976f0e2327c722b161ad298,[]⟩,⟨0x0,0x8387aefc6232838592592e321b87618d5aa282882160e68b16873e0916324ec9bbdcc29b828604bdb28b16852165e2324ecbd87ff69b1888ca99bea28387aefc628b756aec4ba69b1289079aea32838592592e8b756d08eeda9b1286eaf7b6320f40503dd27d0ca7e0facaa24e6f9eebeea22a3152c74e322a2f36241a327ef2b452be7d2931c52bd28b2a3152c74e8b292fa8889e8b2a2f36241a8b71740e85c2971d9aec33fa97828604bdb294292fa8889e94239839606e97606245cdca970940a37d4a8b093e86da168b02c6316bae7d16873e09168b16852165e28b05426d0f1e8b0540506bea8b05c4bf6fa27d1289079aea8b1286eaf7b68b,[]⟩,⟨0x0,0x7b6165780e567b9f070f6a565160cf34366e1d72a0228a8240fe89d7828247b69e9956444bb59cc11e56324fd6f2e63d3f8a6b466683505e296842854b9c13f4926c53a97351ca7740fe89d7823e41cf094eba823f996689be8350ffd4373a855464a5845e7748584870ce444b93a30e92564bad2bdb1e6c326fb518ae3d1e0c09ed7a6b6d8648253a673d005fa37e1323be9830fa882389696e9e883d5133ac5a1341cf094eba5941cf094eba8141cf094eba3e40fe89d7825940fe89d782817b6165780e88467c9c104a871d72a0228a8141cf094eba4a4bb59cc11e881d0e9a4d2e8140fe89d7824a1d72a0228a594b93a30e9288,[]⟩,⟨0x0,0x13a49c76765656c18e181e0613a27fd3425656ca00a4ee0647592071be5f3af95d2666481200bc51626e3afd966cce48120f84c7ce6e3afd966cce743af95d26667404abb9736e278387aefc629917e14a332a6b51224b74fe716bbc3c3e625717e9bcbffa6b512684bb66716bbe58e196574b8d87f356922cde8712ce7e2318bf164e5d11d8c8765eaa28e7aa663e7c14c9ccdfde71523910934e5847592071be1914d895564a71523f667cea584754e72b5619834ae7190e6f834d03bc426f81f9987c1a3a75f54133ca6e5de494aef28d75fb971d666e5ded073bc28d,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through216 : GuidesThrough false d7q0 ar3 216 :=
  nextGuides g216 through211 (by decide +kernel)
def g221 : List Guide := [⟨0x0,0x307f3ab286746cd78619627415e2ec36da8f376f40488a9021f494e5068f2b5d979a5e9015e241356e8f376f7ac64a9021f3e9e39a8f2b5dd2181e9032a482911a8e3ca5f0fc3a7e2692d9e2ee8e307f9dceb6746cd7e9359274366fbb9cca8e3ca72340727e2a5e12ee9e8e544c7ba9b2ad2692a3dd0275483ad2fb86ad32a44c8b2e750fcbc5cba28f49a21598b6a11bdd6e79ce8f38aff6086e744ed434b67ea13ea636292a917508416f4a7438af92ec3e744ed4032866a13ea6167a62917507de531a744720e9ea467e0fcb4c584e8f49a24726cea11bdcf5067a8f4721a732fe7e2a5e0e76ca752dc2ee626eb2366fb724f67539d497109ab232a44c8c0a904189ec37de912692a3ddde9032a48709ca90418af5dda6912692de5b9e90,[]⟩,⟨0x0,0x7cea2cd15e3a11100567c20d1eba808882281eba802086277d0432692e792a7c68da165637af5fff321a2b076bc39e683f72d907c2554b722cec92713faa9a4446694967b316767b77f50edeaa461faed61a1e777d04320132792a7c6942125637af60cf2a1a2b076dcb8a683f72da3fb6554b722dbc8a713faa9aac42694967b2ae7a7b77f5107e9a461faed8220a773d53bc36fe7d59c5bb1b1e1c6122f9cada9940fd67452e7d7a4eaa1a364564def7b0824e1eba8020865059df694c3e5d7a4eaa82324564def8807a4e1eba8088825059df69b43a5d837073912a600aa7c5f7fe7e1d8a3317865d1f3ab0d3727d,[]⟩,⟨0x0,0x83858de146118387aa847a110b3d73af62380bb3b762c2380bbc29ef92380b3d976e3e380bb3db219e380bbc4dae6e38836c2bd7c6378370651e2e37652aa7b3e23b65a0eb67423b65a95df4123b652ab51b723b65a0f8ced23b65a96b5ba23b3dc1baa46a2a380489152a3a3819a775323a22cc78187637381de0bb9a3a22d0b15ede370bc1cb563e256bdf8f331a396c3a5e9cd6396c44edccda393dc1d573c62a3804849de23a3819a2fdea3a22cc5d495637381ddc44523a22d0968fbe370bc1a797da256bdf6b74b6396c3a3ade72396c44ca0e7639,[]⟩,⟨0x0,0x4e2c7438425250a4e9bf2a89299f283ce6674e2d07aa965250a48772f289299f596302672f4448fc427c4477e247f6350eb528b05e0d29392d4116563fe42edd664b4053afb62e1a4e2ca9d6327129395e6732563fe491299e4b40541202661a4e2d0c226a714535344b7e3802d8253dc26c3d6acba92e794e297f16ca8502d91afc4e6c3d6c23b3f2794e2aa5fb72854dfc16ef1e7f4dfc48153a7f5bb4dab2c6705bb59f4b36701d737ce5da7e8387aefc62ac4936280d5a9219afa7cae25d1ecbf485d27d1eb33c61868e6746f9f062741eb463462e8e6747be88d274,[]⟩,⟨0x0,0xeab330a9a4a19a61791f64a4305e7003e864e00cb879a8668df799e4a535de49516ee53834872e7b66f784d8e605a6f28c9546d926e33c438f4ee6e5e5d1473da7c75eafc28ca3015d1415b0e8f62ad810e928f2ce06f80ee8358cc019e5e8378557e9e06858350632562854e33a6d20aa76957f8fb369628c9546d92604e33a6d20a915e5d1473da796957f8fb3679155e75beee93623ab5727293296369312e69345e4db88a69687911c66eb55030a1a9de385b2b5020fe8450306b99a2843a3f12daee967125897fba960f0cddf5f2821a07c27d4e825b2b5020fe39,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through221 : GuidesThrough false d7q0 ar3 221 :=
  nextGuides g221 through216 (by decide +kernel)
def g226 : List Guide := [⟨0x0,0x828609359a48220d4edcfa4a828825d8ce482215c169ca4a3351eebdba463a0e1dda1a72335a614a8a463a103a7d4e728387aefc62993ab20fe4f64e499ea7fb56193ab6492b5e4e49a71a8826193c44dfd5922745e98f0c62a245e772692ea215e23f84ee6a15eab211be6a828825d8ceab4b8d87f356928150d9315a7e5db07176e61c7ef2d399daaa4d3d87e65245523910934e587b05560bd2684d3fa4898645523f667cea587b0fe53bd668529ef2210a967e083360ae396af80eed82966b00817a52966304ce6b4a733c42d09a16696302b1c816733c44ed3d4a69,[]⟩,⟨0x0,0x83570d77be068370651e2e061e434d3fc6421ea8abd986423932d112ce3a8354ffaf824a60c190d216528387aefc624a6126ef6bd6521d5c9c0efe7c8387aefc6219787147cc2a4e8354ffaf8219788a9f729a4e1643692f224c77f36660464423a6635faa917858c4fa064446489e555a4f467b4da23a4f37c52b0096308387aefc620d3d393fdb463f83570d77be5d3d529781b63f6f33b069164c787147cc2a59536b35c4ba47788a9f729a5953388677da473a4bcf3c0a5b3a6526e27a5b3d393fdb462d3d529781b62d4821572f1a283d529781b6523d393fdb4652,[]⟩,⟨0x0,0x6b003b08422f75fb1f8f9e2f1fa4c3adde2d4b9055cb4e2d512c8f04122e76147736ea30509b87f1d6115b966c7932115dd2778c4e3768cd5c13aa3776147736ea326b1992af8e3275fb1f8f9e336b003b0842335dc6a3fa7e115c0c814cf6360edca9120e351243cf350a313e2f61527a315c20d5cf922976147736ea336b1992af8e3375fb1f8f9e326b003b0842320f28b008ce355bf329a9f63612767e87ee313e6210a55e3175fb1f8f9e346b003b08423476147736ea346b1992af8e346765f5e11a25,[]⟩,⟨0x0,0x7ba766eefa007ba54a4bc6008387aa847a1983858de146198387aefc6219838592592e193e9e0de9221d3ea02a8c561d3ee3bd6d76093eec2ffa46093b9ae9de3e1a3ba35c6b0e1a3b9b04ad0e1a3ba37739de1a4ab20949e21d4ab425ed161d328f3173da1c16437ea0d2073ea037f3e61c164bf12da2073e9e1b50b21c23d0565c9a162d11ae212e1c65a3b794fa1465ae46c4fe14328f240c4a1c16436cc1e6073ea02a8c561c164bdf4eb6073e9e0de9221c23d04005b2162d119352c21c65a3aa2e1e1465ae395e2214,[]⟩,⟨0x0,0x4665610d0e870f3e4b9202714bc6b9c91a19466625a57e870f3eadde3a714bc77e618a197c8e78cbba3560e1a38f3a8b53bb2a1fb6790f0fd4940a4b60e205db728b53bc822a7a790f1036e0424b0c7332e2de6c4bc90c723aae0c7301bcc26c4bc9d10aaaae48b5f122167c3095676c3e3967cbca70826f299a8cab3658309598925a3967cbfb969e6f299b201d8a5848c1bf95d296545014137a7154516c1e3e7129b6577dd25d38d2e9bcb2928387aefc627e2967dbd82e9066cc72730a7829680cfe4a9066cc414cee78,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through226 : GuidesThrough false d7q0 ar3 226 :=
  nextGuides g226 through221 (by decide +kernel)
def g231 : List Guide := [⟨0x0,0x30a87886320032da9c674e0040cb2741d60644165d0ec606787150403a17788aa7e6aa178387aefc62138354ffaf821322e6473dfe1459cce2c78e0b71f43c4432165f4a3c79e6155f7cebc6c6158354ffaf82121a1db7bf92147f23673b06135f4a3c79e60b788aa7e6aa167ef0b7ee26137ef0b7ee261259cce2c78e1559ff92146e157ef0b7ee26186613b2358a005f7cebc6c6148354ffaf820d4eef7a49ee058354ffaf821859ff92146e147ef0b7ee260d,[]⟩,⟨0x0,0x6f0f4393fa1753b812cc062f6f137cda621753bc4c126e2f6f137cda620d8387aa847a2d783e2f781a3e83858de1462d784268be823e6f1385ca820d8387aefc622d783e26884a3e838592592e2d78425fceb23e7a701c0b663d7a7044422a3d8387aefc623883858de1462944afcb04be066f1385ca823c717494c1823e44b1e7a7f2066f0f4c841a3c7178ce07ea3e7d3e2b1202287d3e2699de266f0f4c841a3e6f1385ca823e8387aa847a38838592592e2944afcf7ca6066f137cda623c717482e1923e44b1ec1fda066f0f4393fa3c7178bc27fa3e7d3e2699de287d3e2b1202266f0f4393fa3e6f137cda623e,[]⟩,⟨0x0,0x3297cf922e986cf108b1e2983298c550ba986cf1fe706e980b1d3e56662726566620b6270f5326e9ba560d08bc5ace6e525cda01de6e479612bf0a560f52f5c39e560d0a1465926e525e320ca26e4795e198ee5625148b0efa8445342587f28425154fa76a844534ea2062840f40322c66930f40f6c4d693736960cfca9c736a568e569c0a1f63735a9833694632fe980685c7800e7c3cc9a1422a7c7c208813c27c2fb86f3c767c251568ac6aa34535032562a33adc0f260e895c126dc5d6893adc717246895c12d0120e89,[]⟩,⟨0x0,0x38a63a08212247c9a6776120c7905debe32017df03146320c7905debe334579ac53822d017df0314633666be31a762d0c790576c232017defc94a320c790576c2334579adf3722d017defc94a33666be4ba662d017df03146340c7905debe34017defc94a340c790576c2340f76fe9ed227256d29f9c2273af4d0ea2e3171dae542c231256d2991c6370c790576c2053af4d1ba263171dae612ba31256d29f9c2370c7905debe0504e8838e063630d3e4855a368027ed45f235017defc94a30543bc7b62e350c790576c230,[]⟩,⟨0x0,0x715f620c2a964bbb9569866b66133d3bea158387aefc62334bbdb20cba6b661559df1e15838592592e332c2b98faf68c2c2db59e2a8c1298ec502260241d060e32967f7fc55b7660661559df1e33395df0fabe3e7dd782a4ce6b66133d3bea3339622a41263e7dd99f48026b15edd39f663d5c13cd11528c5c2078e48a8c7e705cca8a3d70bd6a0f268c237c7d27528c70ca15e25e8c237e99ca868c6eaafb09aaa11289079aea942e910d2b9eac715a4f428e7e16fd4ca36a6d237e99ca868e7f7fc72f1e6d16ff69469e6d237c7d27528e7f81e3d2526d20ccb9cc5a7e6ff728d41e5d75a7a4ab06942c2db59e2a8e2c2b98faf68e37de7ef85e7d6f604df3628837e09b9b92886f5e31502e8837de7ef85e88,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through231 : GuidesThrough false d7q0 ar3 231 :=
  nextGuides g231 through226 (by decide +kernel)
def g235 : List Guide := [⟨0x0,0x2479fadfaa6424833204ea640b9e1b8cfe960ba9a07b8e96722086eace7e7e2583c5c29131ccbe8efa5d3835b97a368909cf89afde74241bc7b1e28e48a9b29d9a6c5209a36ece9006c94e67f26c134219772e3c093d6ed05284093d6ecf76392419798096904ad991a446854adab888ee85093fbc98c638241979e8928f241979e7b6751eef28736a853835b9787e8909cf89b42a74241bc7b1068e48a9b2a10a6c5209a36df29006c94e6b626c13421978e63c093d6ecf7684093d6ed052392419797fba904ad991a892854adab88d3a85093fbc99a238241979e7b68f241979e892751eef2877b6853633524f36a1,[]⟩,⟨0x0,0x68ccb844aa643e8481b7c21a838592592e748387aefc622f3e869e5af61a8387aefc6274838592592e2f129b04edf64c5738cf92c27a7e1a9df46661573aec35f67a7e23108136617b6d274d527a7b6f43f0867a7a7260e55e3d23fc3cc5067723fc4ea4ba7b23fe59683a7723fe6b47ee7b8387aefc62a31038c28f6a9721b2a3cbb29147150425f23e7e00c6d0da694b0b4b30a67a471720c9263e7e05001742694b0d67d3da7a17ed027f1a3d5431030f9a7b543b923f9e7b7870c25036a78387aefc62947e70631c5a5d46e704146e3c7e00c2592e6978882e798e7b46e920b7a23c7e04fb9f9669788a4b1cc27b65ed14b56a35399b4cf53e35786ea5ad027b7870c250367b,[]⟩,⟨0x0,0x124ad2e446633446d5bca272345e10bfde72124b040a62633446a4968672345ddf99c272218d0caee6607bd7dc1b0a7710190b5c6a6a7bb4dc75aa7b7bd80d4126771018a910326a7bb5d234367b10654d51d26279a587f69e7710657e77ee6279a67db52a772073f64602603132dc2c16943dcb4f4f26a2157be934f66a7abdaf6f622834b147c94a55349a0cc60e55157cadcd666a7abe7407d22834b178ef6655349a3dec2a558387aefc62983b06505cee9778860cf59aa3836b6f5d7639836c33f5e639205a6899a6607f3f3dd0e2ab1231ad9be66a12314b4fae6a349a0cc60e7534b147c94a75349a3dec2a7534b178ef6675,[]⟩,⟨0x0,0x7cb90e1b5a7920cdc6fcc66a1daf1e065a691e0c060dea4f4e52b7dc525377b9aa44626e37cc29e57e1a7ca1d3181e78560c48a122064ad87e572a6f1c17b562467a4572484d627023ce4de49a8c7cc24f682261456fc474b2326ea7d371725c193d2f19f26c42fe7406ee2d560c6b9a0654456fc474b26b719a7d7d126d1329c07e3e0d518ae02ee2716b1f75fd2a733a74a9e7564d2ffe3ce492802f80af938a714eee20f48a52550efe72ee74539d82c9368e2fb39a1766587ca1d3181e583027c12792584372c904c23f41a501d3da883a74a9e7566d6683e9734a705a77f16e5a1c3732752cd6575032ae22ca91537bcc3b1a7f,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through235 : GuidesThrough false d7q0 ar3 235 :=
  nextGuides g235 through231 (by decide +kernel)
def g239 : List Guide := [⟨0x0,0x828825d8ce3f8387aefc623f30950fa68e50329421edb6507a669abf565a7e64bf4da65a1e51198f1aac7a6f0d4c264b7e6d31da764b36b3b54746543ab1d9d59654828825d8ce2d8387aefc622d085121def6a37a701b9906487e6e402756488387aefc6252828825d8ce5244afaf51a65d0fd7f76a526310d7808de663660424dffa5c6c015bb5725c44b1e7a7f25d40259de1524641252704e64648f028301e324cee4cbe6e3267c74f25de91828825d8ce518387aefc625137c5173b7e5c39c42982a65c4d369e8cf60f133cbaf15e78123d31cdca781be89722f660584d154faa14594c9e733e1441252704e64c5f7689ff3264,[]⟩,⟨0x0,0x40a058bb1a2a2a36689c362a40a0bb07522a2a36cae86e2a6f9c677472972234c5ad86971387cd9fca764a5709415a762a36cae86e6a40a0bb07526a138925aa8e764a58614c1e762a36689c366a40a058bb1a6a05bf861f5e773d02e8d11a7705c07bddea773d03de8fa67722143ec93a776f4d6a89ae7722146fef56776f4d9bafca77694d6a33f6605e69c0afd6602a2f6bc106632a2f9ce722632b46311fca622b466245e6626d201323bea70a1f945b0aa71387cf694a764a570b0ada7668b4662606795e5c1eb54e79138927740e764a5863159e7668b55be492795e5d1473da79,[]⟩,⟨0x0,0x1a43787963d0c87e10bb63d01a406617a3d0c87afe59a3d22c027bffe976f1105601a9705502bf17e7b309920f84a7b48217be5767a7ef0b787067a05505d179a7b3099521e667b4821ad0b927a7ef0e8ad227a05502b89827b309920904e7b05505caf9e7b309951b66a7b0ef859ac52a21a502a409ea22e0eba6efe6a6469cf00626a6f1105601a7122c027bffe712e0f7f076e6a646a9398d26a6f113686367122c058e61a7129b6577dd25d349a0101f25d8324057006a378860cf59aa36f11368636ad6f1105601aad29b657e5ce5d349a0169ee5d4c36deb5de624c370fdbfa624ab6b77b127b1f3f4c6dce7b4ab7ad399e7b1f40422c5a7b,[]⟩,⟨0x0,0x7bb090b75e6339e38eb2e2764b2dd4c15a69536ab499ee464eca4a989a384b2e0f3f1a695369c1b346464ec92a9bae3836af899ffa3264f59b30ca9739e2cd5a527636aebf57c23264f437c6769759dda22be6516c531debfa2f54dcc174661f575a6c98ee777a48939d024c780e060a3261636f565f0e775a4039f50e4f83870872ca936beb370666695a40a189124f8387aefc62936beb09f0226943d7f60b42347a48f6b9324c780f57953661636e67f03a7743d75d5122341a4da8c0667256b0b4e55e7217b91b1afea659de8c22e62917b9aae576a659dda22be62983870872ca8d56b19174e2728387aefc628d4b2e363d9a75,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through239 : GuidesThrough false d7q0 ar3 239 :=
  nextGuides g239 through235 (by decide +kernel)
def g243 : List Guide := [⟨0x0,0x2a2189fed6701f9d7b2d9a692a348c7f9a701fa3d192f6695e49c382ee5b38f55d26c64f81b220fbe6894ee2bade128e0f04735c86722994aa048e8d670c719d5aa62994aa048e75433670cb0e9038f994f9ee8b44008ddfee852aadc4677e8b4efb72666e884ee09cc79e8c780a46114e904ee09cc79e8e0f1120273e7243431bda569038f55d26c68b440f58644a85298c366b9e8d671b3c9326a6298c366b9e752aa55222de8b2fd6bd73327b81635d487a777614f5223a31032bd549c64f03257ee46a4f513db037caa14ee2bade129f7801c1a16e923c1406fa868c4f0a3c83aa884ee2bade128c78060fbbb6904ee09cc79e9f780e6cd9f6923c0db2842a8c0ebdeb9e86b65a661c8d5e9f0ebbcf4dd2b65a6e927c6e9f695a4533fa7b,[]⟩,⟨0x0,0x83623851d61052a8825dca8f273c3ba70a772eb9395c1e8f8387aefc62906387164fbe7b6b92d3a5a69083870872ca906386e4c1a67b6b922d1c0e90331dba423a8c44829c8bf21b4b129599d28c52a811da1e8f273bef49fa772eb8c8d8728f575a6c98ee7746b52c780a104b5ffee9b2776339b9659eb2331d13b8a28c4482c0b28e1b4b11ef103a8c75359cf0ae1b52a8825dca9057c0d2ba328c2e9faba572974b12203656922e9f3b21c6974b129531d69263d4ce1af29252a811da1e9057c147b5b28c7be419b5da7b63d543167292693b2f492e1b7bb01bbbde8c2eb9395c1e90331d44debe92469486fd0a97331db9da3e92469416795e977bc9a9728a927bb090b75e8c2eb8c8d872906fe9ac0bc67b7bca1e6e0a924b2dfdb92ab2,[]⟩,⟨0x0,0x347a2c88068e297f4801868c2fe23924367b8170bb904e77349a0cc60e8e299f28a6ae8c3a8be393ea7472f732735e5b299f59ccca8d75f37641664f16b75175528b73a43545d68b29680cfe4a6f297f48018663349a3dec2a8f33de2bc2aa8b297f16db6a6f833928222691299f59ccca903462f184ca8f33cafa52fa8b16646265c28b73c1fa5e3a8b29680cfe4a8d7582c310f24f29b663a9ea6f299f28a6ae633b44fa62fa747251508ade5b299f59ccca6f0ec55d470a8543288a848a932d252736aa8533e740deb68f33c98034b28f2e02534f5a853462f184ca758339282226a944106d93e6a929680cfe4a90837073f92691349a3dec2a75435977eb0aa9837073f926a929935fe2bab2,[]⟩,⟨0x0,0x7839394be2683147405a06593880156fae4f3132c8839659019663fc4e3062c744a3ca5c6b21e1433a42626a978c6e5c020a27f04a306ac2cb939642670a2b74765b8376d3b09a49380bc1493e4f3149930326593884bac1ee4f68bb19451e5b6665aca05a5b82bcb8295249311970dd264e315f1d6e2a473147405a064e310193c74a4775cc954902043132c883964e34478da8ee333e48692e82061a4f708e920d3132c88396548148257cc65219f36588fa0d80a4c22dc252314993032654810a20c7825231499303264e34778fb82a333e8da53cb6065c12e94012158151702146523e8da53cb65d3e48692e825d502adf440234,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through243 : GuidesThrough false d7q0 ar3 243 :=
  nextGuides g243 through239 (by decide +kernel)
def g248 : List Guide := [⟨0x0,0x221ca26a5a8921a0946d6e4e03223ff69a7a0f2235369a6a225a73b4928922027ddd764e33cd81b8063901bfdb523e3401c6313bda7433cdb8aa469d126d738bd64b299f5964ce8f4e211c62c679030febe58a83668bed5e8a782263be591289299f59ccca9029680cfd6e8f01d96485ea7401dfba6f86344e3edb326a79128917dad64b33e0b5d0563933e3072e9a9d3462f184ca7543d82bb99a88543a311b0296221d7aab4a8929680cfe4a90033ca65556836711f256a278349a3dec2a7553bc9fa73a9643eb5a23da880ec55d470a854e236f0be6934eab266b6aad,[]⟩,⟨0x0,0x5f5197e4e6ad7ca5a8cbaa345ea50008ee7575b3a8ea2a8c0ca8831eea345fbe4227aa8c0ca85191ae743834b89676882ab790b4561d71aac3dd2e7475b0a51d76884547ca015274189fd21c4a88349165034a9c19e7e361fa9d5b3d30c3d2746c4024bb5a9d4e6c41126a886c63b534aaad1a09bf6f627546348bf2b6341a3afd23ee8c5efba3f5b6ad7cbce3ce0a3443c41d800aad512f3f53f6340cbfbe214a3434636df262754eee5a29ee8c0cd6c7966e7473b8021c929c4e2b7e0f629d71d939e1ee74461d827d92741921e95cca887808d56f9e1d5c12e94012744eee5852ea884547987416341a0c871f2e8c5edcc0db6e7576232a8f2a8c50424bd55634602dc3ccaa8c4ebfe4252e8c38a68ceee6884ed9b8a1329d76227975e688,[]⟩,⟨0x0,0x29207939fe0a513db1db2a458387aa847a3f8387aa847a4b7e64bf4da642329586eed643513dbacafa458387aefc623f8387aefc624b7e64e30caa423295750f364316db0626e6636e13fca6ee1753bc479a862f2a678bcf22ad16db069946628387aa847a482215af8aca4a8387aefc62482215c169ca4a3ec603fd5e4121e3bd65466006d1082fe6443ec3ac6186467ff0714132496b90b0a5c64716db0221366355f0a745860b53ba08907233740abf42162f38615156fa6121e39e1e3e6006d103b862443ec3960a12467ff05671fe496b90a33e364716db0699466355f0abbdd20b53b9fb295a33740a970b662f38612d98aa61,[]⟩,⟨0x0,0x53a774a8ce4b68d7904e724741cf094eba827b6197108a8678755e4bae7618e6328ce22d5de49516ee534af9066f6e9d51c8e6ddb24b7a7bfd926a803dcb4f525a6e6883a142da378387aefc62866957f8fb3693689e482392692d3b0bfa1e8358cc019e5e83714d22f29a8583506325628583678c6ffa8080453c509e8d623ab5727293580c8ad5c2536957f8fb36966bb5a7ae92476f4d6a174e765d8af97d1e837d611e535a855e5d1473da795626ba11b27982d42734de8f10506a9c2a8951d2ecf9229d623ab57272964722abd2fe827ce2bd33968d678fb52f6a37,[]⟩,⟨0x0,0x4edaa777265769645f72e26f4f091d7d9e57694d246fa66f8387aefc6271837073f926717eb449011e4c837042d30aa083877dd646a03ff224eee28b404f10fbd28b3bab6eb176864a58a738e68a3c1f95c1a2864a6fe23c228a837073f9267c19ed9bf6f25f34420bb1ea6e342ad0aeae6e5f52309fa6575f80a6a61e574ebb727e1e7c4e549f1256864ec8c62282861a3eea1746901a56251a82902a7c59c1b6a3811d4c86026e81061182c66e64921a92b6987e9cdcd7c660344241c05a9168f5563f66912966323716a23859b8db8e8b6e0fdc1afe8b38882ee2068b6e6cc827ee8b,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through248 : GuidesThrough false d7q0 ar3 248 :=
  nextGuides g248 through243 (by decide +kernel)
def g253 : List Guide := [⟨0x0,0x458481f73a450c91ec16325c459bbcfa76450d1d4e299a5c51095003023f51208b063e3f3ff09bbe024d404d87caf24d3add6e718a99502deaf1e65f505c60f85e5f1ee53db4964b4ad0cfd2065a1f4229c1864b4b2dbbdef65a5b48184b76485ba5045866480ca93dcb464e0d0629d8364e18bd031ca64e1919ef29964e5438e4bd127c685ab4359e3268b7a0428e32482634cf927c5b7a1b27e2275b91562b1e2719050baf4a661301b91fea604350ce656a601ffe3760fe513075ef93224c205b236dee5130d2dba0124c,[]⟩,⟨0x0,0x30d3e4ed56363de516bf16363a95ac2e823a2fb202aa623a4934ad0dea5a598a2b541a5a4e2c7438423f64919d9ffe5019e7acf1423f4eca4a97be503a95ac967e3a2fb203125e3a4934aeadda5a598a2cf40a5a4e2c74a03e3f64919e6ff65019e7ad593e3f4eca4b67b650738099631e9c19e7acf1425173809bd3069c19e7ad593e517d038e4b323a721fe4c7123a19e7ad593e524e2c7438422d4e2c74a03e5219e7acf1422d19e7acf142524e2c74a03e2d4e2c7438425219e7ad593e2d2ad5cd0f6e640174af4c8e64,[]⟩,⟨0x0,0x6d215c9fb60c07ede7aa0a5948c31c122a3f178fa708864d2d202bdbba40174c04baf659520cb2b822420b1f8f5c9e470906c8740e5407ede7aa0a4e459c08ef260c2b52dcf3b63007ede7aa0a54158c6847fe4362ad5aac16045eb9b95bbe3f2b52d809964d1403ce2a360682e0dcfd12623f46718c36435656b9972a520906c8740e665637d4891e5b48c32fbaaa3f178fabf2a64d2b52d809964052ee3d5cde5b178fabf2a6442d7886255e332b52dcf3b6045eb9cd043e3f2b52dcf3b64d5f1ebf7f3e1311d89885b65c46f3c6c21e5b615149b08a13455ebafcea3e2b52dcf3b631,[]⟩,⟨0x0,0x20cdb7bad6046d260812160023d2a90f2e047a6a2741b2093c42d989960039e2a1ef160045099c593e0454fe1a532600793a0b747209480e8dad960445f68fdebe064410720f16094856c7793e06585bbe6c26066cf35296f2047083a5feb20454cb6b0466067083ac2b160648b7706872044c47c3d0320421baab40560637fc7b2f9e096cf358c35606241ae2dad606451217d5de0a54fe1a5326076d260812160739e2a1ef16076e563132320a3c42d989960738fe20f6660837fc7b2f9e087dae6b422601475739ddea01451217d5de084410720f1608,[]⟩,⟨0x0,0x673ae984fe5c54060d7f96454089cd625619627c0c18024721a0946d6e4e41a2e3e9764637b29fa3fa554e2220db3e787bc324fae24922027ddd764e3380f3b0ca753acdf3d9b64633985fda227554086028b64533304c4b0a504da868b46a58637911045e5b7fd9ea0822683e9ee47b72a236dcadc20e5570b0a58202157fb89cc7ea5a4da868b46a6f7bc051a77a2836793f8536693694ed2cb655417636f10270367b922e56697fbd43c8b67b16af329aea6a16b87d3f6a6a349a3dec2a7539343475a24e7d67f8b29290367b5268ca747cbdabb4423937f81f87921d,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through253 : GuidesThrough false d7q0 ar3 253 :=
  nextGuides g253 through248 (by decide +kernel)
def g258 : List Guide := [⟨0x0,0x2920adddb21130294f91163846e921ef826f1749f57f165743ff0171ae4b47fd25fffe4b2e9321464a6f20b23e1c1e6c269491a2b65b163ca9703e5e46e70e3c0aa4838303ac125b8027dfdf168b090d22d5565445f80826f27953259382265a7259451836890a53fe56024b2e90e32132793f376516229d167efeaa9e742d23db98867545d00ec76e1d455ed083c68d329b0e33d23a167efeaa9e7046e70e3c0a5546e921ef825852e17be6fa6f0a53fe56027020b23da9be6c0a6091a0c2965f7cf1b1ee6f81593bc04271,[]⟩,⟨0x0,0x68ee4fd132695dbc1df546694daecfa83669379b15d57e6972682e2cde884b42fee1d28871f55334ca856c39ce02a2694be38e872e311df3e7f6e29d7b9fcba8ca8543fe0bb6e2692158f2084a8523bcfe0562902be75adc4290647b96192a9d4b9a6b14ea7b3a66ac4dce854ec88d287e694de7d63442851d277c0e229017ad91531a318213f00f6a6963c9221b72852d38f9a6ae9d3f736df5269d67ad4ebeba905a71ae10b6694516400cee693bfec85cfa69714f2b6cde887dafc2aa9269572d2a15968847937624767b57c5a106867b72d45567a67b7eff8b59427b205989b97a7b29b694d006904d74c96762887ef55319a69d52563e3b929d5a77f75b26886c120aa9be90,[]⟩,⟨0x0,0x30d83291ce70722bdab41e497e26485f0e492b4493dc3e6d4bf739a57e6b2d76f1f07e83811645afd2813aba599a62704bfac98a6a4036ed1fbaf26c80250ba32e6e7fcd89f696716c510d7db29b37ec8d54c28c7fcb1f56628c68027f47427a3b511bfa9e6c7b68b08f36712e91db1bb26d67ec73fa1a9b5ed5a0ec8e136e7362ba06a446a9a7f46e1b7bf0e2ccb685535ebca3f28d652b4cdbba8d6ff96e006e497aa73950366e7bf3dbab5e4953a7c2637a6b70a5cf6db6a451fef3e6b63d639cfec78e7a639cfec78e774b2bd449ca7b1fe329a92aaf50a97576ba7b34a0e2e85a8c7c7f74e9fa8c5245e135928d4eb1bb65de3d6bc0765d0a8d,[]⟩,⟨0x0,0x7bb09389de6f68b7027ca2695c2e046e626f37b905c986694b93a30e928872e24ae93a887d8681d5726d613e8f9c2a846755d3381e526843954dda8a1274120ac6522f30cfdee26d4c9b41383a848387aefc628a8387aefc62867b6197108a8561c1f15f4a4e3303864a628e0abc727be64e20c88e2626ae6843954dda867e137a565263744f6a3a0663448cc491f68e494d800e8a8a72d202c70a4a2201529d2e8737c3a28c3a474b912f44324a6340a2fa82476c3fc14b1a8a7d611e535a874b2bd449ca7b5afdb29a468e6f9c6773828e34b178ef668f2d7d6e7ed69d5abaca2dca884d975b9fa2886843954dda9c8207d3b8768f,[]⟩,⟨0x0,0x74f216fb72495c37fb0b064751610fe2a646018b8a39aa072bf202aab20e0fa16dfef6445c38a53d7e5f4ad0cfd206422d0af744464351094b0f5a4b11a72a62ba4a51094b0f5a48017b3423363f2e21e29cc23f51095003024b11a716dfba4a5109500302480a40053a3a6166df08f4262f5da0d65b523353a9f982d60b51095003023f6b9294b0da4543c021eb12433bab3cbb62b10411c5daeaa23bab3cbb62865d5f42c6122851ff0fb166145279aba2364157a19e30f6636068a481166374f208041e495c37f60476475160fc0a9246,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through258 : GuidesThrough false d7q0 ar3 258 :=
  nextGuides g258 through253 (by decide +kernel)
def g263 : List Guide := [⟨0x0,0x69645f72e26f543bb1ef5659694d246fa66f0c9efcef5e1b038d730fa64469645f72e2715f3f9967a68d543bb1ef564a5f1eaa86f64a34adc14a8a852a9d164276482983c372ae56029281e22a87543bb1ef56825f1eaa86f6598387aefc626f788cca75066f029065487e837e9cac19a66e2bf247a05e8329abadbe466e6ad8e9380e885f1eaa86f63e8387aefc62711ec781d5d644836b84bf86847628592b46722d0b8f957a875f1eaa86f6826bf4a25976486ad8e9380e562c67e6fc6a6c2983c372ae88543bb1ef563e639c0bdbe68d512056bae6728387aefc628c69645f72e28c298213439e77,[]⟩,⟨0x0,0x3a0e1dda1a4b3b40beb48e5e4858b2852254171f9fd4322d3a0f4f7ff6583155be6d662d8387aefc624b16c87104a6582318f0adc654241a64dd165e31396d9b96196e4da8d566002318f0adc6573a29c7c1ae330a20e613eaae2215c169ca195238f6a9665516dafda97655788aadd1d2334858b28522573b40beb48e654c8152eb766c15627780726722111902f23f6188fdb7a63f81655ed6666c241a64dd16655ae42b5e9667788cca75066a3b40b14cd64e485656e2be4e,[]⟩,⟨0x0,0x259194429a4553e9b2a97a4552659a6dae675dec8020565e405e633352192acd7dddca5168cd5c13aa5750a3c478a657722b0ebb8e4b129186ffc6516032fbfdfa5851d5bc94be5e6c16fec716455c209fb4f22d16381808be563c1e46064a6c3f9966f1ba536ac5bda4d6565d9fc83db64e5189b59eda4e63e28cf72653221de6246a673dc6d30816450ff9284c96193b052f9e5653517209885a9e23d1f19d265859fe24ec0a4b1fa4c3adde2d,[]⟩,⟨0x0,0xa31f6901a1336fec629c65683707301a650317f4e36025336bc350c12428387aefc624e0a038162321337e714b13e562e37d93e966546211abfe667397e0d793a678387aefc62132e9efbcbde555c1b49d032568387aefc62503630d6464a4232505e76ee5383707301a64e83707301a6132e2ad39af2555c040ec2a6561716d52956500a03816232500a31f6901a50300fdd1d162d0b9a6b01a22d0a31f6901a4e0a038162324e,[]⟩,⟨0x0,0x6ab842db966e6ac0b568666e230cfe9afa736e4d9d6e42547173dad20e7923178dcafe736e560ffb12547171be2eda796958f26c526063bb863a7a6e63c3f8c74a6e3c8f0c63429974042b2f325774151048d257240c89d6ce73707451286a79724bc06a625424171906d273707234853679725432f732546c578d3c5e603d8e929606997503b23a86577514975426576956d5c91e0f30971f8b7e7c32963470f67c43f26b8d9e6743f48830d267308ff176aa7e3ebf46c50a5c6fe9b4d3e67877e5fee806783ec3800b725c6ff87d4a527877f4c75e72787173dad20e97,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through263 : GuidesThrough false d7q0 ar3 263 :=
  nextGuides g263 through258 (by decide +kernel)
def g268 : List Guide := [⟨0x0,0x40bea47ffa7c1b7eab8f4e6624ca067f36793c9a5f691a53795609d8da791bdb18604a491fa56dc45e8338d50d833e86610da9cb9e8648ae1b76868524ca088722793c9a5f011e5379560a40d6791bdb18c846491fa56f644e8338d50deb3a86610daa339a8648ae1bde828560f634b0d23947bb0ab466796eaab924fe8d47bb0cbc52796eaabac4ee8d2a91692b3239795609d8da7c319d8ff326496196fe906e8d40bea47ffa796e023f936283319d905b2249619700305e8d40bea4e7f6796e02413352830ffeca298a641c3ad077f2a75937d597caa77634b75d5eac,[]⟩,⟨0x0,0x5e04f95cce015e6a57f68e01836c267b469e6f82e24f2241788a9f729a546f698aa8b241787147cc2a546cd593111e136d3af1aade13787147cc2a660a03861fca3f6cd58bc1663f0a68e4b98a3f6d3aea5b263f787145ad0a9e803d02dcd64d54516606664d80565a83464d546abdacd64d098199cdae0c6158d5b66e0c6bdf7ef0364083570d77be5d6c44dd89f640787147506a9e83857940f65422a68bd27e41836c219a8654228d342c0e41836c219a86263a4bcf3c0a5b3a6526e27a5b0a03864982130a68e4e34213787147cc2a26713252d5b65b714baa7c265b,[]⟩,⟨0x0,0x690204ea6e01695ef0f75e018387998a629e83706f813e5e787588b4f25e8387aa847a5e788cc3b82e5e838795127a9e837073f9265e787576d5525e8387aefc625e788cb1d88e5e788cb7350e1b78757c31d21b8387998a621b83705e87261b21ee347a329d22056f7d6e9d8387aefc629e83705a0f3e5e78758e11725e838795127a5e788cc914ae5e785c1eb3221283571be9de125e77ccbbceb05ed4b8c8beb0220573f52e928387aa847a9e83705e87265e78757c31d25e8387998a625e788cb7350e5e785c296c221283570bd45e125e77a1d7ceb05ed48de4beb022056f7d6e92,[]⟩,⟨0x0,0x8354f5ee024f8354ffaf825078714c69e29e8387a53ae24f8387aefc6250680266d09a106835161d7a108354ffaf824f8354f5ee02507871562b629e8387aefc624f8387a53ae2508354e7130a4f8354f0d48a5078713d8eea9e8387965fea4f8387a0216a50785a028bae258387aefc62122d8fdf0f4ab15dd822ee9a982e0e954f7ab16ac733135a636b91f046da638354f0d48a4f8354e7130a50787147506a9e8387a0216a4f8387965fea50785a1166a6258387a0216a122d8fda4532b15dd7f6cffe982e0e908562b1,[]⟩,⟨0x0,0xca98ef746663749487d6e7c7228c85182987bee3b9caeaa3b7f1b076e7c75b0634f229805ce10f45ea06d0c7533e273230ccc482a7e0ab58455028b7bebedd2828a0906b17bbea02c5f6b050e571ed6e0f282861d75cc8782867ff4aa1ec26b7fc4d5ef828a744ec5b7e27332df66efba8f1ec909c76a7e05ce10f7cea06d0c75375273230ccc474e7e0ab58458728b7bebedd35e8a0906b17f2ea02c5f6b06c6571ed6e0f6ce861d75cc8bce867ff4aa1f9e6b7fc4d5f05e8a744ec5bb527332df66f0968f1ec909c68e7e178f8ca626a27e2583c5c2910fa1573ee6a2391ef50aee7e,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through268 : GuidesThrough false d7q0 ar3 268 :=
  nextGuides g268 through263 (by decide +kernel)
def g273 : List Guide := [⟨0x0,0x3dd301fe62000a31ecd25a196d0c5f31d219788cbec4869e1449c4d72e535637be6efe53546ab8b92e4d80587069a24d788cc11c5e9e397e0d793a6765634534ea676d3ad6d6463f0a64af9cd63f785c335372128354ffaf8212746d8f46666c511193e24a565c1b49d032568387aefc6250785a0aa9ce5775119023b63f788aa7e6aa5e83707301a654838591f056266ac741db6a556b91f5279a58788aa959ea505f1ffbe37e3f835702e48e57787147cc2a548387a0216a5e788cc11c5e2675c865f57a5576823d17da58,[]⟩,⟨0x0,0x7bbae41282997fa1cd9d96998015f4adc29913700d6bfe9a15865ab6629a159d95b99e9a27300201e6992b16eb8cfa992b8b129d26997bbb22b672997fa20c41869980163351b2992730eb1002992b17d49b16992b8bfbab429909736edbca231371fa90c29a158847db269a159f82de629a1370a088629a1586edd2c69a159e28d6029a7bbbabf0d6997fa2957bea998016bc8c1699272ff6cf06992b16e05a1a992b8b076a469976270e20de2302f548e9eeb406dc327502b4075059852eb4,[]⟩,⟨0x0,0x1a0e0e1324001a207c5da407bbb1e9042517258db9bc24380162f2aa63f7bbbe328b2517259a03432438016f3c3163f316ee8f4e64e01733ee29244316fad8d564e01737008ae44306f5ea9b24e03724f4da24430702342224e03728073be440f6a3114e627299eed5716998251a7a7be1382526c402e130ed10ff8229e01737008ae3101733ee292316e5ab99ede4380b8d003ca518115bc78b63f6e5b7e374e4380b9949c3a5181168111263f0c6b95543a272e9c98f42a9981522275ee138152e70e5e131e41c7d7a660,[]⟩,⟨0x0,0x7ba54a4bc6008387aa847a19555f24a69e198387aefc6219838592592e197ba7627712113ea02a8c561c141146da0a1a56784060c2194942e1fc5e187bdcd50d2e08469344d2d21a494b2945de193b9b04ad0e1a3ba37739de1a5657455166144461345d0a1a4a64450002191905fc89ce212680a120420f5ae5d2c8060866cdaad4e2004a75212946213af88070ae182d13cac4621c65a3b794fa1459a093b9fe11164be7b7720822bc04a0d614464fad45c21c65ae395e2214,[]⟩,⟨0x0,0x3d86d891366b05ba9dee4a562946e38bda803d879d29a66b05bb6286ba56294714b1f68083877dd646808387aefc62801998a796f62802ba86fa9e2e3de4dc85c69a048b29b1c281599cdeac1ab96897cf3a0a5e29bfda09ce19048b5ad7de81599d40f852b9689893d27a5e29bf77bd9619048b29b1c21622309b72d66e4369bc2ada80119c5b83825e22312ee52a6e4369ed50f680119c8ca99e5e785891954e3a3baba8ce06994c59a8be2a7c119c20927207119c51b88e07048bcbccfa74048b6980c27483877dd646718387aefc62713ba8ea07f2914369bc2ada927bca1ed60697,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through273 : GuidesThrough false d7q0 ar3 273 :=
  nextGuides g273 through268 (by decide +kernel)
def g278 : List Guide := [⟨0x0,0x4ba0a3c6c26d569968ceba6d14e5ae1c3644362bc142228379220aba368156b7ba42ea1970d956faaa301fe329a83a763746f92d1a876281d43076828387aefc62834cfbff9f36495a60bc57ea565aece308fe7a72f702ed32826674b7b9868764fb25ee0e193b511b883e764840dc47763046a9a866ce815b799838aa833744a683fa562000005b02495c08119c5283362a908fb6534c8d7db16a2d4c8d7db16a4455fc06ae3a537aa25f32e22d626a05d936827ba63a60024a66e5e9e0663e788c994eea7a70c5d21b4a3e626a05d9364a7972123f9aa6322ae77c263d5a60bc57ea884eb1bb65de3d,[]⟩,⟨0x0,0xc80154f6e8713bad572763f14b8a0acea6d17d4656f3a1960e205dc623847db3fd73e71676dd2d3ca2d470ba1f5de5954b20f16f65e4c55f27abe8417cfc01cfa5f0b285d8242802c97b2bf1a482e125b012200586bdfbfba452edf80f9d64447cdcb516e7f7f3ebf159a332edfb29252444d396e50ba6e7b2500505a7c2b9a4aa2b6445ef6a4349a45480a580bd60b2edfb292522f2c9c58115a087b0479dd7e8753c9f7cbf66e2c9c58115a745940a8ad1a6d2daf2f1b7e702c9c58115aa6062a084a5a284d3b65513e882bb74687223c,[]⟩,⟨0x0,0x32860412ea7c3292afe6227c82882160e68b443d2d764e48828604bdb28b4445a0031e488387aefc6284234c23d46682838592592e8423505d1ace82838592592e293a908bccd2936fe96be2267c2a3152c74e8b3a92a87006936ff617b55e7c2a2f36241a8b329646f4f67c0a26f2ac9eb56f79db93027c788aadd1d2a3838592592ea311a59324d2a26ff9aec4327c3a908bccd296342b10fa5e8f343383872e8f8246e86a8e89824f5af75e896b439aa1a66e6b417dfe726e7e081891ca2a151ff497268f15286723f68f,[]⟩,⟨0x0,0x5406caa0da35246dd681de9e044eec7baea3246b9efbda841e42b63c2a6d1dcf4b78fea452f0f5509e833ab9e375b2890322d4c9fa53455bb91f9a8405e92559ba79246ba09bca841e42b6a4266d1dcf4cb0f2a452f0f4e8a2833ab9e2a5ba890322d461fe53455bbabf8a8405e925c1b6793027b0e3e6355dacd6327e3b05e925c1b67c3b45736e6689671c1d32aa6d5c358d922689151dd5f43a493b45743e5e89671c1d9aa66d5c358e621e89151dd65c364902ed361286853b32dcf5068902ed367a82853b32de94f689246df38252a305e92559ba962b48fece32642c03b1b9e291,[]⟩,⟨0x0,0x36bc265aaa428354ffaf825036a2ceb43a428387aefc62506cd589517e0d6d3ae7eb3e0d6f4d080f864c7b7d81f102437b96d99772432e5130d2fa4760c190d216522e37d92c8a476126ef6bd652635597816abc0f22b9af6a4c636eef27dabc0f5568fc4a4c241ad1ef963030fb3cd2ce0d02edd0f4c24330ef8b6cba950307289b32438354f0d48a5f1f0eb69e5a4d1f4165eb3a4d788a9ef6da9e3e35fa960a298354ffaf820d02edd5d492438370651e2e5d03072d7b02433a4bcf3c0a5b3a6526e27a5b0b1ca22962340b8200c322340bb3c2a81229833af8d00a47835450767a47,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through278 : GuidesThrough false d7q0 ar3 278 :=
  nextGuides g278 through273 (by decide +kernel)
def g283 : List Guide := [⟨0x0,0x11d983222e2e7f3e8def7e0c7d0295b1a25f2ac3a49e565966022b0a265a71fc98b51651787fdd7fbe6083013816be467aa1ca3a2a453a499e7d6a513b32c94c864d2ac3a506525966022aa22a5a71fc984d1a51787fdf1fae60830137aec2467aa1cbda1a453a49a01d5a513b32caec764d3faa9a4446277e24cafcfe5b2ff4cd9c76617e24ca95025b2ff4ced46a613027b07bea351dd3f69bfe167d029f85e25f2e0eee157e4e7aa1cf244a453a49b225ea513b32dcf5064d2e0eee7d7a4e7aa1d0c43a453a49b3c5da513b32de94f64d8387ae9466601daf1a00fa6677f36489a64c,[]⟩,⟨0x0,0x83706f813e5e18bd9e316e688387aa847a5e191a8a3e5e68837073f9264f0525b4dc8a528387aefc624f050e79d94e521d31764bc21c837073f9269a347dca8b52453495058e8e4511e79113264c6f13b2ed82976fb6500426978387aefc621b837073f9261b65229e13263a225fe2024e7622771d058a763e3e683f4a997d522319264a7daf0f26164a837073f9269e5e07160002755e64020cf2756bdd728fe66a6c3a5e9cd66a3b0f1c558a7d21ee38f1f280837073f92669220573f52e808387aefc6269837073f926168370651e2e2868ffecbf225569459dc8d65521ee2b8a6292,[]⟩,⟨0x0,0x83706f813e658387aa847a651252aea3c6998370651e2e508387a0216a506f3c22f2264c21174b3fe2466ff967de32742174374cd2466fcaf1d7ba74837073f9269a6fcaf1d7ba086ff967de32083e27321bde2c71c97d5c72937226696962933d253a9d029972364d91be4e7264c398364e8387a0216a272501b97c8a782518f47fc6786bdd728fe66a6c3a5e9cd66a190566e04a7d71c5a3028265837073f9266971f41908fa658387aefc62694075e95cd666483aaed58a1868ffecbf225569459dc8d65543d7dd566aaa,[]⟩,⟨0x0,0x8387aefc626d838592592e6d82882160e689682ecb42ce52828604bdb2896835212c6a522a2f36241aa312bc90047e8674f35066ae8211d717e02e5212beaca7b28674fbc2f37e8211dd6dc9ca520f57b6cf0e9a828604bdb2a32931c52bd26d292fa8889e6d362c2e75ae9a23f04665eaa58321cc7ffa862a3152c74e8923f8b8f2baa58323e9232e862a2f36241a890557613a3a918387aefc62951286eaf7b69457978b016691342b10fa5e8f343383872e8f430e97031e7d4372a069fe864374bd0d3286221bce6a7a86221deb0dae866f604df3627d151ff497268f15286723f68f,[]⟩,⟨0x0,0x3e8481b7c21a702600d07a843e869e5af61a702c56ba16840292b862465f7826e6a44e82443d2d764e487829034782824445a0031e483fa59e95e6833fabf47f828302aa8683b29a838592592e297840793ade826e87bc3bb26d7e24399d4a9b784295de12826e89d8dee66d7e2656407e9b768db3b5f69516852165e2946b90b7034e94838592592ea3234e7686fa9a36fd86370e497e00c6d0da1a2334e3f06a8236ffa2da42497e050017421a233700939e821720e8b7fa247b6d2757a2857b6f43fad6855717ac70a66c5719c913da6c7e081891ca2a50b2bf93c28c50bf6b66fa8c,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through283 : GuidesThrough false d7q0 ar3 283 :=
  nextGuides g283 through278 (by decide +kernel)
def g288 : List Guide := [⟨0x0,0x220d3cfdfa4a2215af8aca4a82882160e65131559f3aea72828604bdb25131602e6aee72362e4a34229a7e6e402756483e4a6971ce7634a9e9d8d2467e705cca8a483e52dbfe9e7634a7cd359e46309735aba29a82882160e629342d2cb7e26d343165fe4a6d7ef097af8a777ef2b452be77788aadd1d295838592592e957ef097af8a7d342b10fa5e75343383872e7582882160e62a43ae52e8827643b6c5755276362e4b18e29a218d965b464a3e4a6c926e767d391ca64a85219608e8164a3e52df1f3e767d3b39497e853b456419b69a193ba2f3422b342aa5bc9e69342edf030669,[]⟩,⟨0x0,0x785a16b03e07787151b37a0783706f813e5e8387aa847a5e837073f9265e8387aefc625e206593ed9e85207ccef0da856f914a731e076fa885765a077bd7f998a69a7d52084a56817daef45746817bd7f520be9a7d52231926817daf0f2616812297c76f468522af027282858387aefc629a7bc0ba1d825e78edced946817bd7f520be5e794abae636818387aa847a1636939590ce9b36aad0940a9b220573f52e928387aa847a9a7bc0be956a5e78edc5ea16817bd7f998a65e794ab1f706817bd7f520be163c111700829b3c285203be9b20ec58a40a92,[]⟩,⟨0x0,0x71ddb603928271f4f106ce8218ee7593ae821905b096ea82307af9ef667c31065c02ce7c725b2e3cea7c72e69050527c10090a67b6a37972123f9aa37bbfc5b63e867bd700b97a861a07c27d4e821a1efd808a8233c74cccbe7c3452aee0267c1a07c27d4e2b6b0f6f6d8a98823b352b32a372f702ed32823e4314943a86730e3df06e823e5a4f97768672f702ed322b77d942ac927c7864a4bffa7c123ce89c5ea324cbb7ffb29832e65a5e42933388f774e69356095cf9d69356abfa107a93,[]⟩,⟨0x0,0x4a01860ba0e04a88aed8a0e788cc5fd1e5a72276a83fa4f788aa959ea5a722ba3ca624f788cca75065a72275d1c424f788aadd1d25a722b9662aa4f6ea03be566626eb120ff06620a5778b30e950a57a0e9be9572276a83fa5f72276a83fa5048b33b272e4d768b2980c25b722ba3ca625048b7746d964d76890cdd8e5b163d0a756e1679f28a359229594ceeb6d261595344a06e6172275d1c425f72275d1c425048b33237ea4d768b2090f25b722b9662aa5048b76b7e524d768903edbe5b163d0eedce1679f281464e29594cd85fc26159532e495e61,[]⟩,⟨0x0,0x22cf50050e813de3d2780281048b7aeea281693af4cb6e81048b29b1c281693b2f492e813bf47378162e5c2c59e9ca2e22cf8a82ce813de50dabe2813bf522f1562e5c2baa708a2e512cc63bc607741c86174a00693af4cb6e1b23e3fbf55207105804e72e455e52b6d2ca805e69f1d60680788c23eb6e8083870872ca806ad2c25d0245788cca7506808387aefc62806ad1f334fa456c52ec785e0b10585f13b6455e52fa4032805e6a35436e8020e9fe543e0b4e2cd1a72a8e0ed58959528e477ed6875e7243f2f5d396b1788c23eb6e9d1a4dda4e7e72,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through288 : GuidesThrough false d7q0 ar3 288 :=
  nextGuides g288 through283 (by decide +kernel)
def g293 : List Guide := [⟨0x0,0x18a18abeb60e4117afcf1e0946dff4724aa483877d6e4a47440fdfcd0e490ed62553a2461ec1f1df1244812494c5e6450a17fb39ea4a6b8fb0c66a485e468447b2432a9c4974ee426b8fb0c66a4b6b8fb0c66a3f46dff3851aa483877cddea47440fde3ade490ed6235a52461ec1f39a824423ce80a736331a03c3b7760b5dd5469866a25c1c1c436e2f812495bd66450a17f99d6a4a6b8fb1422a485e468326f2432a9c4ba1ce426b8fb1422a4b6b8fb1422a3f23ce7e8ef6331a03c104860b5dd544dcf6a25c1c1d8d6e2f6aac18279a626aada1587a62,[]⟩,⟨0x0,0x83858de146008387aa847a198387aefc62193ea037f3e61d5644eebb56173ee3b8f5b6096f914a731e073b9ae9de3e1a3ba35c6b0e1a3b9b04ad0e1a3ba37739de1a6e7a698d8e174461345d0a1f08083dd8521a78f0736a5e0e63847d397a065678377066191419b0771e1a1d3e9ef47a151419b966da1b66db9b1dbe1365ae46c4fe14080846c80e1a78f06ef2ee0e638481b1620656784060c2191419b966da1a1d3e918d9e151419b0771e1b66dba40e1a1365ae395e2214,[]⟩,⟨0x0,0x193194f1a24375fb6774ee4b3d958aab2e4236ba8d640e0a760028f3ae6318cb5e3c72437614f5223a4b3e61f812be42780647504e5f7f64a86a36443b44fa62fa454edb08cbde494ba9e373ea440ebe1899ae0b794a7b55022958e02811ce61513dbac9422f75fb6774ee486d1f04d2564a19180251b20e76005044ae637614f5223a486d853b80064a0ed7a64baa0b79176000fa2977b99e486a5f7f7e361782445813bab2ae613adec3b36a454e41b6bee649503e320bca2f4b9055cb4e44,[]⟩,⟨0x0,0x741207d1d257741641183a57480c42b5727c2deb27b82a8774d9e184be8233e07254ca782def60fe928774e254118e8233e28ef7fe785e45facd7a8a5e52a6a0b28a8323ff0842aa3be4ba25be8a7dc61551e6875de4772292a03be8f36c268a7dca4e984e875dece9af62a00570d1e69a9129cb13e1b69582e9bf575ea9579774a9b69118ccd88f268a18d984625e8a343222fcde8f34343fa0128f7ff040a9be96038e964182a0540493bd2e782219faafba93039708ce52a05406b060627822226d3c8a9311d8c8765eaa33e28eed9a7c3a43cd6a4a9628ceab61ce5728d2e4a83657,[]⟩,⟨0x0,0x18c46ef2624448ae259e2244788cc5fd1e426c9258522e4259c17f25d65965bbecd0c6591794ebcb7e51477ea2773e517dfb0f71ba476606341bda4732d281755e6018cdb4d2924d48b76b7e524d4b8288be5e4a637764143e4a179e3695ce514787ed418e514ead4783a25d04aba38e324f1ca07ee4124f2b460d201645567748ead69e37407acb0645151cfd4a0e5b21176af4fe5b2c6a7513ea153864e2beda156b3da925ba7c532067959e3641b0b992764e719a703e364e2e9587618a273a8ff50c7a275f1457204238,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through293 : GuidesThrough false d7q0 ar3 293 :=
  nextGuides g293 through288 (by decide +kernel)
def g298 : List Guide := [⟨0x0,0x234b35b93e437b95bc6bda43168d52736e86048e040e2e436ed96256ea8630ec340aea4317bda105de617ad5ee4422617547d776ea465f80b594c64604a8d1ba620b348083f96e463107c64f8e0b29b477c4c2461a335f6e26450edbbffff6457f7e3617820953aa4149860929356e82f645348d0df1264583877dd6464378758f71ca4343c2326bca434ed420d0464374dc84877aad5f43d8abcead64a759199a492d7b93b75249055d3e168a3318e4efeea649313259c92e3302aa6b94c649,[]⟩,⟨0x0,0x7deeda46fe517dd79f43c25139bfc07dbe4639a8857a82464583faf2b276459b35f5ee76333363b08a7533904fbd7a755ec583ddf24c7aa1cee12e993c1168ffae9a3692e0d8969a7f0822b8de513c265159ca217ef0e7b5a2513bf7db5352217dd79f43c229469d4364927646b47e67ce767ef0e7b5a2293ad77e679e463ac0436462463bf7db5352693c265159ca6923cf084b82235a618a523a4c507f7849be0f33484be2f69a82523534da997bc0a117ce777bd7dc1b0a777bd7dc1b0a7d332ebe369a69335d343d12691d38e584c22339ca5235ba753a273e42aa75,[]⟩,⟨0x0,0x838592592e488387aefc6248342f1512669e7a703f580a4831559f3aea723e5161898a767a725bfb3e4831602e6aee723e537e2cbe767e2434b32aaa342cf86f324f34a9e9d8d246342f1512664f34a7cd359e46309735aba29a838592592e387c86ef4752a87c8f61d422a8790cfffe3a77790f1ca16e7757ae27a4064c5e5e3b57924c7a703f580a95790cfffe3a7d33bb150b1e7233c5a43b227282882160e62a1a1db6ef9a8d1a26297c6a8d342f1512669a309519086e4f191e286f868d811e5cbbcaa8309735aba24f19269afc568d8126cf489aa87ff0401a3aaa793fbcc6aa2a7a703f580a38314519cf46463142fd2c1246,[]⟩,⟨0x0,0x2119d74ce26e62dbabfa3e730a043658d648211a6abf366e62dca1b8ca730a0498a50e480a0498a50e740a043658d674601be5243e353c942e5f6a5f2e21e2bbee5f8387aefc62790a043658d60805bb4ec62a48527441a5b67383877dd646790a0498a50e0805bc135e9a485275063e2673476653824a6b4767181aba6b23712a6dba286c5c49ddba6b6c5c7b03d66b048b29b1c21606e1a4fc4e562e21806fb66506e26994be562e21e2bbee656b428d47e6706b4351e056702fcac9452e384d75124afe7c2e21e2bbee192e21806fb619760b2c936e603ba8ea07f2918387aefc6297,[]⟩,⟨0x0,0x4e295ce15e803e85e53f764d7e682f4eaa6b518d87b782ae7228c85182987bebedd35e8a685528056a892afeccd9266252a69e90e684722bd9e34a766a8d8d42928b5080ceeab684650a783e2a8b7e2335fd4e877109939656733b56c665f67b1db8c2685e8b7112cabb967377b45995128c440e37fec24d6dc1a04d427681b0564da26b528eb122fa6d7fc4d5ef828a744ec5b7e27326e4f9b72a906fca01c7529f7e2335fd4e8a41b0a002de875a437cfa9a70462b70056e874d1b41c95a6d518908981680673dae7ae6895d8c4ffd0a70744ec5bb527326e4f9b806902b51289bce9028c02f3012627e2583c69e9138061441c67b83233371d28a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through298 : GuidesThrough false d7q0 ar3 298 :=
  nextGuides g298 through293 (by decide +kernel)
def g303 : List Guide := [⟨0x0,0x21ba9a57fa1c1f4834f05a807e682ca2ae5e0a1db6e1ae9c1e48ac34c2805d8b62f5fa7f079b8882b68f7a6a0aec424f7e682f7a925e028f10b7068f1ce5e1a94a807d2fa074a24f042d2b4fea9c5651678c5a7f7d381301725e82eecc7aba4f231b47d766805f7442f3467f240c89d6ce731f483558561c7bf20e219e5e82eece1aaa5e814a8ac17e5e81595337ea5e61f5fdafbe8e1ce7fe4d5a807d381307765e21ba99effe80231d647b768073d411ed5e9720bb1134668057ee40844a7f8159533b5a4f19f39a36d6736ea04256da971886a7b5ea7320a4bf26d27368e7ebc31e8e,[]⟩,⟨0x0,0x8153c1ea2e4e533ee141464e344babc88e7c03cf2c02c27843b54e20f2572755696316bb155d3a01a2780783f03f22bb18bd8b70ba76296036e122572aa11ae76e8b0ea44154768e4e32871cc2a238cc98495a4e7dc61551e68a53a6b1d5f6a03be8f36c268a7dca4e984e865dece9af627809b6c742368b5a58d9979a8e5d91d0e1c28f6785ff487a90038e964182a07ff025da9e7818ccd88f268a33dd73a652a202e3bb53a68a18d984625e8603098d97564e33e07254ca8f0ea6ddc0b6901bdda90b528f4aa60292de9c154865510a8f6afa5cac6e6e228daba5c29360019645d66e,[]⟩,⟨0x0,0x36d5af98ba2d74294655763f2a319b45aa47816559f69643431ac519aa5a090cff14ae5005e807d7ce4336d5af98ba3f1e45e0701e303e1cd94dce5c2b4ab1ad9e47827e705e8a4307011e3fc2432fac3c26ee4681655ed666437a48fd4f0e5c36d5e5a81a5205e80cb79e43788cb6afee5c36d5e5a81a2d7c7c35dbd250682ed8aa862d7bc75ec44e4774294655762d1e46b3cdce32682ed8aa865216769a7f22460940919d6e327bc763a41e473a435eb1223061a6b1f0965a53374136da5c763e8408d24c327011d5620d36d5af98ba51567f2b456e9c738fe33bf60d10f9bee8ee4c,[]⟩,⟨0x0,0x37d075abe6d6e5180a9de4e515f018b36495c38106ad24a21db3da692936756b820aa49159d8e726a865504eea5124e7d3f365f4e47480a1c2aee9381255abeae894b2d29429e476802803ec28909826e16ae826d330358c2492e910d2c8e893c321c7c3a49825941d4c27679347f41468647b67edfb2821085d496d67659e4fa860e6d2e91390ade891dd301bb524a07218cc2e28856dfb8435a8e0a5c2fe476945f401abdf688416adb09ce6311d623c61a8e76343226168612f263595290763adfee3a8237ee2994628e3bd2fb6662903cd9cdd19a861761f62426826c6371c81e63,[]⟩,⟨0x0,0x7b6165ea6e8678758f71ca7641cf094eba827b6197108a8641cf3a74d68247b6cfbf724d5de463f0d26c68f6b4a1867f62ae63319683193d5aa22a8f83392822267f6239bc9346798387aefc6286783e1274ae6c78554d77ea6c6ea5d38f6a957841cdf6728b7b6197108a9b8387aefc62a54362d30d2e9b78427d6fda8478882e798e8478892db9764f6f4d6a174e767ab9cef02a953d03de8fa677265b4786a66250bbf7ac368479b82e850694722013e97a8068df799e4a8541bdba139283550fbfbc5681498154113e8c675c2e9ad25958cc32c47a834722dcf91a8268b55be49279835063256285,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through303 : GuidesThrough false d7q0 ar3 303 :=
  nextGuides g303 through298 (by decide +kernel)
def g308 : List Guide := [⟨0x0,0x533ee141465e8387aefc62452d1f539e3a6a09345a99ba430b6436f79e696838dae44a4952f0e8b2c676440c321b4e4906d103b862446aa170b136794b415f5a5a760a4b2df7261560697918ae1a756af12b765316af320bb67c1d2747ce96452f9f8bd30e2816af320bb6933f7d0d7c0a6816c889b226962b52a1fa3631335088dc9e5b0b643f7f4a6d2f9f8bd30e502d1f6746ba6a26e4b60aa2460b643be1be693afeb2555a5b3a212cfe6a851bdda90b52752f9f86e8ee2765cd4577ce11831f434e764e768d85a84690,[]⟩,⟨0x0,0x2dc2358faaa539d3de3dd6a5314484f70eba3ba7cc4deeba6bf90cc6d6936bebae8952806bce28e6665c5ee3b86ebe8b3148540456ba3ba76a9f36ba64fce8c7f29362a11eab0a5c681f591082802bdd1bc8d6a5682ed9392e936b2bf872629337eec47702a55de464e92e8b6b1224590a7759e547c46e8b5ae49b49fe8b677b060c2e7739cdad8cbea562ad66fe765c682ed9392e807b8f5279f68f6bf90cc6d6806bddd4d89a5c37e782d056a57cf4db10de8f7e8f1c18d68f81f34bbb7e8f59dc8eb8828b7e8709371e8f5adc5259d68b67727432167781eb9575fa8f5ed9a06fda8b7b896b432e8f5dd9dcce868b6b09be5df6777cee973de28f,[]⟩,⟨0x0,0x760afb6d520f8387aefc62784ec14ed9364f62dbabfa3e7373428165225c83877dd646782e9f3b21c65862dca1b8ca730a043658d6745337a298da77834d59c1d28c030a31d41a642eb8c8d872792eb8c8d8727881de464d16608387aefc627981de464d160f1e73666f8e4f74ffba099a7e83877dd6467938889264521a5eb438f0be54228d467a768c464e37c31670228b4a4d2e775f485bb3c6745f49204c3674512cc63bc61a16639846f2546f8b062a2a732eb8c8d872586f8bcfbfb6a80a6a6d3386746b428d47e6702e9f3b21c6792e9f3b21c67883877dd646588387aefc6258760afb6d526007ed671d4a7e122cf1f1565c2e9f3b21c697,[]⟩,⟨0x0,0x921628c96510f0ddd0ea268785c28f062578387aefc62542a845f4dd65c8387aefc624f785a0c4d2e50785c28f0625022b7c990ee7408083dd8521a1252c223f6512934c26d72452936df10a64522cf81209e97636eea1f6a462044f4ae660e8387aefc621b0525b4db9a3822771d058a765de28fffee8522cf8192fe782dcd57d92e494664131abe4e22cf8192fe79785a0c4d2e275e64020cf2753af7e1524e7782497f51fe6a8251f1dece6a785c28f06259785a1b2826695725159326730edc9ec006a8785c28f062287f07cdd3e61375c136d6de72532ce8917e545e6a66d18655,[]⟩,⟨0x0,0x25de4c51c24d7b9f070f6a5644b40e27fe711d0e9a4d2e826940ed2f167922a35f189a844bb59cc11e567a4ea382f23373395bdebe353f8a6b466683784d8ec856896f73d11cde834594c6b1763d58cc019e5e836b4001cd3abb68f5563f52844bf78203fa8c4bb59cc11e7a48584870ce44744f6a3a065852dfa01aae6d6674b25b4e781d5b335cde497842ae95f6447498584d668c71114113a69f7421a1cf121e7b9f070f6a7a6ab8abb1028d51c9890d8a4a4bb59cc1fa878338f6fc0a874b93a30e9288784d8ec8565235e7beb96a4773de65ded26d75b1391ada8d7b9f070f6a88475373b29e874d7404cef27a6f73d11cde614bb59cc11e88,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through308 : GuidesThrough false d7q0 ar3 308 :=
  nextGuides g308 through303 (by decide +kernel)
def g313 : List Guide := [⟨0x0,0x2af0cb9ea2442044efc52273788a9ef6da698387aefc6259837073f9264f787147506a4f2e37d92c8a47701d77a596470330b94a8255621feaff3e7630ef8bd4b64b123b8720ba518386f431ca4360f01a9266a65725159326734bdd53b28a44788a9ef6da598387aefc626930ef8bd4b638050e79d85e38225fe2024e7622771d058a766f4d021a2276154a0fbd2e76191e286f8655050e79d85e4b7883bab462433e1ca2ef9a518387aefc629e1252c223f62a6ac461c086725e64020cf2753af7e1524e773b0f1c558a7771ed34468a770921552a7ea63e35fa960a2a75c136d6de7269654b58e275,[]⟩,⟨0x0,0x6b2d74154250648300695e2d25938e7f165040ad63f40a2d1999372b22507096fb58ae2d7f3cef10eeba34295857023224cc93d69a14648300695e514093db277e5153259382265a03e3fbba625a3fc82d78a25a817157f0925c6d25f2d6ee4c3141e05f664c0f7841bebe48513b9f9a165c3cb4abfe6e784093db277e3f7096fb58ae525bac4a91c6546d0c6a0a62466cfa6940da5b648300695e52037dd88c0648648300695e3f24bfd998d67881255abdd25c43b76ac4265440ad63f40a52252de5701646192191caaa5b4093db277e52,[]⟩,⟨0x0,0x8387aefc62042e9de3f9e23f0a1c36da82651562831f366e5f52a616e6191676584b023f2e9de3f9e2a62fa8b597766b2a9134b776428387aefc623f6b33bc97265f7fc522aeee56533898bf62b90b6d6939266b1676584b02a62e9de3f9e2745fcdd14e626b1676584b02b9533898bf623f5f1ff6ca065f1f26f691be567307d7ed564253ba0890726b1676584b0274162ffca7a25f2dc3090ede6e52097cf29e3a47cdcaf58e380a1c36da825f2b9c0a628a562e9de3f9e2040a1c40aec21923bdbc5dfa3867fee2e12a56,[]⟩,⟨0x0,0x82882160e64d6076d6d3427f742f8ed75a3f223c62f9ea808387aefc624d5f7744bff27f1a4015652680762eae863a3f1755ef6fde213086f6431e7c32860412ea7c56d85d63baa4245b90103a65230d623e02800f6a000fc2ba6ff61742fe7877f2694f6e786957033bba6e6cea6a6a565e8387aefc626d6c558cc7126e82882160e66d6ee98e907e5e3ba9905652678387aefc62326ff7970b1e6f77f3e9178e6f7d337d35a66d6c12ab837a6a605e8254927180164530ee2d7935660f4a6d661559df1e6a5e5f62a602718115bc75462d,[]⟩,⟨0x0,0x7dd79f43c23f63e3459aba3f3baa1ef70e437dd79f43c24b0b1bf5fd4a448287f44ab64965c751168e4746f1e1eb7246783e1274ae431cb1ae403e4a7dd79f43c248311307d53e5f4999318bcea47ef0b68f863f4c9d75439e454a596349aa2f822ed34522427bbbac553a183745c1c7fe437ef0b68f864b334534a5265f3b607fa9ae615ea4925e8e2d4da252f4963359a13b1afa0b71a7887796437ac3a59e963f211607dc4e4a7ef0b68f86481c10f03a12601c1a3ade92603297caa80e616ea690a4062f70a9f1c5ce277bf169db3e49,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through313 : GuidesThrough false d7q0 ar3 313 :=
  nextGuides g313 through308 (by decide +kernel)
def g318 : List Guide := [⟨0x0,0x5b3e1a10aa45fe3271d82792a94bd1ae6840cea89caaa5e68698d262a543ba5dbc8667130931ef79e6c1e53b8297a6c7fe3a05cfe3f5fe0d954325840c4f71282581f533c50f62d5760f2e2366f5edff597664d66ce93f60e535e977108225c51ac8ea9f657294d7579721a3490e7c4020e30287694ce6e3a01118506732a6befcc4e525fe0d95432785b51ca61ae137fe7da2886075dc8a5e936795ddfd22e1279474fcf7d3aa8176b0fdd2280536155aa5a605dde14d62e323b8645beda8c59dda291626a7fa6173d268d67a8ae32aa3c502ba4ab8e7429ff39ec1a695edff597666d5dde14d62e6b,[]⟩,⟨0x0,0x8387aefc623f329421edb6507a669abf565a7e64bf4da65a09b1bc00064d7a6f0d4c264b7e6d31da764b342c8c50724f309ba41f7a3f828604bdb2298387aefc622d0569b69aae7f0fd646ef52630b64a9d48a4d5e5c1eb45e4c7a701b9906487e6e40275648342cf86f324f828825d8ce52309519086e660fd7f76a52636c015bb5725c41252704e64611fdf0eeca293094ad5c0e4f8387aefc6251721fe2c296525238fd54465c4d369e8cf60f57c71073eeba342c8c5072503094ad5c0e5f189dea32aa147127a6093a1140259de1524c3094ad5c0e50,[]⟩,⟨0x0,0x2e214af5de2d32981aac968236ba5d0dea48362bc14222837e9cda465a5e1fc07202ba4346a05bfb9e8c8387aefc628356996866be6d06e6212342520b1c72a2d2527e074a39ba4a72f702ed3281569968ceba6d8387aefc62762f5166c242842e214af5de847841ce5e6e3d2f5166c2422d174f0cedae53386194cdc2483c3178745a82333c24617e832ad60c33061921222ec91a4383183a9eea5e4da28b40b2336036c962f66d7ba63a60024a371a5ac0160e6fabcf3f9e886036c9caf26d6ea50f92ea3d4a6e4ba7863344b41562c68c788c994eea887ba63a60023e333c28da2e7a3744a683fa7a,[]⟩,⟨0x0,0x292fa8889e802946e38bda800448d23b8253292fd9aeba8004600d3ebe53294714b1f680048b29b1c28104e815beb28104600d3ebe6c0448d23b826c22e74e00ca9e837073f926808387aefc62806c4069891a766c292e85de763bf522f1562e689893d27a5e693b30e91e5e22e68b084a1b22cf50050e1b0448d23b827f04600d3ebe7f02f8faae1a7c22cf50050e5e22e68b084a5e5e52fa4032805e6a35436e80836f88124a115e6a35436e92292fb91772975e69f1d606925e52b6d2ca9d7b2781bf62795e69f1d6069d7bca1ed60679,[]⟩,⟨0x0,0x5e6cd3e9e0c36314cd2ba443337360ad23f433223233a3f711e646cfe4c256ad5e956476e08b38b0e5c36314d3ab644333737aac23f4332238b363f711e653cf64c256ad65152476e08b5faf65c04e883f602367f3e8def7e0c3ec532524a271fa215989a136382830bea3f1dccf9ac1a4d5bb6aea152431fa217388a13638284abda3f1dccfa14164d5bb6b0414243246dd6e9da9e157beb4d864c433223233a2d0801f09b2e434332238b3652379b9b48120d4332238b362d0801f1032a43433223233a52379b9ce8020d31cab167aeab,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through318 : GuidesThrough false d7q0 ar3 318 :=
  nextGuides g318 through313 (by decide +kernel)
def g323 : List Guide := [⟨0x0,0xb648a1b364d3139557386463b9a55f98a4e0b6cfca8064d3141c80056463b9c729cbe4e342af4d5c25534314abf5e557ea3f45dd61652e38f9a72a452e172f73ea421da1bed6e6021e28e7a3e6057abe1e5624c30952eedaa660b649dc3b64d79340ec10a513b9a69a20a4e0b6d1050864d793c814dda513b9c86453e4e7842a3b80227385c4120be613862970a5a6138cc98495a4e66bbb085de5c6b903c09965b38d0d18fc24e66b993e2aa5c6b8e1f66625b3b4520a29e5f6e1216857a163a83737afe355e61ab67be195e6a1df48e19,[]⟩,⟨0x0,0xa037872b2196d0c5f145e3f8387aefc6250785a0c4d2e500a07c49c063f785c3353726572363522964e3111337aba42785c3353725e785a0c4d2e5775486f259e458387aefc62546d3ad6068a1972265092527c83706599ee6504a7128666424664131abe4e787585b04a9e785a0c4d2e2769458eedde556b4c463626585057ba9d5a566c3a45f9ba6a5c040ec2a656785a0c4d2e545f2005a4fe458387aefc625783706599ee5e8387aefc622775c865f57a585e6410e7ea55,[]⟩,⟨0x0,0x172596a0a007d3b3baeee562e9dd21aa63f3493b47b12534305e8fe8e560ca95f53063f60697918ae654eee545a6e67513dbacafa4529cf56e7e648434c24f11e4d6c63e0d8765760697918ae5e21e38e27ae67533eeea8fe65231d7cea9e5818da2b53662d532593822657533eeea8fe5e0ea1fd54ee4d6b92cf2e9a453a3e2d3156486020b0f6462d5e699239ee58656a21346238533ee141464e2950c741327c78067d75523860696a3db64e13a27fd342561fe38a00220646975ac17eae11a23be562066943a812f256,[]⟩,⟨0x0,0x2f515803e2441d41a1d53e937bbfc5b63e610eb8d12fce8271de7bbf92797e074a39ba598338f6fc0a767b9fcba8ca861d41a1d53e7971de7bbf92936f834f900a866c169c7ade4b71de7bbf927c7abbed17f69e3b052f9e5653837073f926535392a3fa1244228bf41caa76836ba5e012391d41a1d53e7c71f4f106ce59333c24617e616fabcf3f9e883aeba1f1fa53362bc14222832cdae62d9e85696519caca857ea4c4d4b6836c1e6ef1a6890b82a95442892cf473d9fa8502aeef53b68216ad61f1de3953e9b2ab5a4b333c28da2e88,[]⟩,⟨0x0,0x20afeb698a53057238b32e533be8f48eee3f33cc7fe932575aab4ebd2a804023c18a0a6d2195fab0521a01d45bc0227c513dbc3d4a5c2195fab052577096fb58ae520558afe6a27f46e921ef826f1f946d0ce670809e09f7ee798150c78fc27920ad7e950a3256b3ae14a6801f96f5d0a64b3cb4abfe6e781fb079bd626a5da0e7c2527502d81909da385404ae8c4e7c0881ad466e9e24bfd998d67844f87f035ebd1d99f72a36717d3a66920e6c03df20516a697c7cb1ba726e20ad7e950a6b,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through323 : GuidesThrough false d7q0 ar3 323 :=
  nextGuides g323 through318 (by decide +kernel)
def g328 : List Guide := [⟨0x0,0x12f1704a966e017b38de264b768b9a2a52a27f2e6ba19a86528a90b212835dd4a1c7aaa02a9d476892484058fcf236572d8173d4ea988235eb00ca54469486fd0a6f1a4c467be673151aa1df227802a4660e768739da9673be848014311a8e795b9ba63a6e8469642e4beaa07627636cba7205a8b97d1678211364026a576bf471335a4851c462150e506b2bf8728a3f6c49699b5e572d83c19f168a1518541f5abb4b325d22268b53fdcd9fe68f0ef6ccacae870cc2d5a3c67369642e4cc6715c38a53d7e5f8387aefc628e69642e4bea8e578c7717927b,[]⟩,⟨0x0,0x5f2005a4fe042c68f81f8a7f0a32004ff63f5f811c991e3f0a31f6901a500a31f6901a133f0368c8e6118387aefc621967393852ca49676be79faa492f39bf510e6660c190d216528387aefc624a5f2005a4fe3f0a31f6901a197a2e861e3a0f469344e75e637858c4fa06442e209eb71a5f467b4da23a4f803d02dcd64d8387aefc620d83570d77be5d68472530e64d0291581f72bc1dcf2e666a420918ee8916555f7cf0ba6e3f83707301a6133a4bcf3c0a5b3a6526e27a5b2f39bf510e288387aefc623c0a31f6901a4f3efd151b7a68,[]⟩,⟨0x0,0x7d8926072656041b2b3972552a9d16427648030f8a190e572a7a3dc09e5419ed9a5702131309ddbabe564f059799a26e2e0f88c646874723ddae9a7313b0b60c7e8748396d319e5977f32e5a3e6b293f581a166b2088747cca0765ae8b41ba383adc0c17f2ae13b0b5a4825605343d299278294ec1941e0717ada803b238041b2b39727883877d6e4a782cf676d6265678898bdaba2809cfd2b81e6e146ad05e527122cf50050e5483877d6e4a550541556cb659030933f5de7378596534ee6b231753bf9e7422e438524648331db9da3e71,[]⟩,⟨0x0,0x2a9fd31a16654d369e2e827c6ff3cdf1be987d8681d64e727d6b07d21a7c3ea50c31b6986ef71149da867d6d559b6a786d835640be8b4c3746310abb0bca60dcba5a58536f475257637c01a0ba8662e33d5536801bdd9808668e47fae03b565a3f8cb424ba8081cab358a26e703df612dabb4124f58056783cc1343fcaa06b13273fca8758536f490a572592e4ff72a2637c01a0ba8a0ae794c0ae844ab6b9bfb28a54517495be5a7a6a099522a23b5ba2f22e5a8320e5a882877bebedd35e8a6ef71149da8a4bf1c3b6525760e42ad3eea052ab3a238684,[]⟩,⟨0x0,0x8387aefc620912bd971772490f2911d306bd788aa959ea442f5ac7bd0a81756af12b767f788aadd1d24453bc479a862f230d2c2ea2795eb4a35fee4b6bf2b326c24b6ff86a67f2805f20012d161a17989f209a695e5e3b57926e6c903baefa6d2c03afe5fe7f8387aefc6270788aa959ea2f82f0ea421e6f0e9d5f8a7e825f20012d163c34acd05c428e1c9ce6d76a7c0b643f7f4a6d71ecc839d6452c015d336a5353bc4c126e44171d4d219e38593bd6969e0b6022f23bfe2d6964d65d6271,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through328 : GuidesThrough false d7q0 ar3 328 :=
  nextGuides g328 through323 (by decide +kernel)
def g333 : List Guide := [⟨0x0,0x341d7a648e0574120c49ba575239023416445f774dafae53742f8ed75a3f7ba9dc888e818387aefc623136cb5ae3ba7c6cd340ca5a4f7a68a60e721a702600d07a8472cb4348c2a45797896176536cea7c49564a240cf8c926804c45da8e1e4d1b7e6c1ca6877251efadda8457978961767f57978e4b966c82882160e632768b9712c27082882160e66d48af363e52496cea7c49564e6c558cc712677d337d35a66d768b9712c21482882160e66b605e8254927180164530ee2d7d0cd3510638661559df1e6a706669dc1a79763e456f5a3c,[]⟩,⟨0x0,0x2a87bec3c6516509a5519a735da330ba5a6015fea404a27056c7141a4aa8293f54723a6b19ed9a5702196c28b5c8ba5783877d6e4aa47b20ff083e733ab9e374ae5a4723ddae9a735dbcbe71060f6c28b630b65768eb3356367e6b2bb3a5a67a75356272ee1a4bb54ad84a643acd34bcde793a53ca174a7483877dd646782cf6766e2a562a87bec3c68983877d6e4a78464e4b2d8e5415c88877ea793aece1272a7b459c1a87ea723ab3a70632781664dadf52700309345dda7383877d6e4a55146ad33636717ba0c3999a7383877dd646558387aefc626f2cf6766e2a7e1e40b2d4565c8387aefc6290,[]⟩,⟨0x0,0x607945171a5c053637f5ce73469486fd0a6f0f5161f48a73688c265922712d83c26f0e8604016b1a66863aba149aca5a5d57ab4e928668ebc388aa7e4f056673866e19ed08849e1968d235d1fe5601a2c6e3b6191278c2deba6e03083e3752645bf88f040e8b8387aefc627852a8825dca555da330ba5aa22991ee700e732cf645b00a563b65fba81a5c1f424717fe8b760bef8beea252a8825dca7846ae14b3b66f03083e9f4e7383877d6e4a6f146a70e9fe7103083e37527383877dd6466f8387aefc62552cf645480e7e5f3f9964365a52a8825dca8f,[]⟩,⟨0x0,0x8387aefc62763631b8d6d6822d0933ad8e5a232d86c8ba865de49516ee6c5714587d827364ddc26b124004a7b3c9ea8b783e439aca6c3b514cae5a6c232d86c8baa578758f71ca8624ca48470e7320fba3ae327f1688fe4ad6954dff4256ba9b2934f392b28b4e00cb879a9b78758f71caa57d4b27a452837bf2e5ecd27322146f7cf676763f9337025a836b4b9cce953d02e8d11a77798e4cf272771fe0da20be842bf251fe1e8541bcf57b22832d0b99fd9e6c12578276ca9b3a3805213a853b514d20ba6c12590ba7aa9b72f734134e82640a479bae833131e38f7a73,[]⟩,⟨0x0,0x8387aefc6204059fea96ca3f29b135d6465c6e53b7a04a3f7251dc2e9a3f6e53c8afa2130c8330f5d60c828825d8ce448387aefc624482526d73c2541c951cd07a4329b130f6765c34928839725c711f812e065a059ffe3a2213258a2a84ba5b52390f9bce44533898bf62448387aefc623101a1d9b0fa2d825345b14254828825d8ce300fc7771ef25b5efd8c37c659650bbb8daa4383390ff9c66652390f9bce308387aefc624d01a1a3a19a5152390f9bce4d533898bf624d14635c531a0c4dedcbf90e40677be84ca6403668a4419e6268ed8b352a0c,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through333 : GuidesThrough false d7q0 ar3 333 :=
  nextGuides g333 through328 (by decide +kernel)
def g338 : List Guide := [⟨0x0,0x8387aefc620419d2e7f04a5302d6071eb68068d220bed66c1676584b023f2e9dda06761916764e8b26135f2005a4fe192f5ac7bd0a8146e60b8cea6f8387aefc623f18cc2b0d92521411850ad2710f5a4077a28016764e8b261917989f209a696b33c9fede1953b8166c26818387aefc62b92215c169ca5e533ed688465e8387aefc62705f2005a4fe1382f0ea421e6f178f6f2fa66b77f37668a6691676584b02700f40f7976280336957c64a683bd35cd83e2d0ca71a073a52788aadd1d26b1676584b02042c902e78f66c6022f23bfe2d6964d65d6271,[]⟩,⟨0x0,0x1371eaa7528618d9aa2fde93138925aa8e861936963cce937e9d153e226b7eb450415e6b6f7495b63e9883392822267f83506325627f0ba4c06dea9443c20144d28643d93c480e8636cb03f7768f36e23efab28f78427d6fda8478882e798e847889d1414a5f24feb02c0a9504a782a3ce8b837073f9268605046eb0be8b8387aefc628636934324ce9a50bbf7ac36845101a8b5ea847b8890a49e9141780909de83708f00fd527141bdba13928370a63c008e710f0cddf5f29a7972123f9aa3263a2e0ed6572668a4154e57833928222685835063256285,[]⟩,⟨0x0,0x533898bf624453b8166c26816074b14052537f2e1faf1a8316c2f2b0a6845974b6cff64b6ef80be21e867415981a5a0e1f3f0eca46447229bd368e821f8ba92fea84125ed7545e767e6e402756485efd8757f68168ebbd0aa28316c80821664f6c88ac2fa2833bcb21e9f27f8387aefc6295294e3822ba8853b8166c263e2d84f95a9a855ec9278a763c22d72d83be764e6d8563ba7612bc90047e865efd8757f68221f3fa39f2496ba2d4253e4b5efd8757f64a0f5a4f3dd2936b891e2c3e560343bd41568273426b9e4a333be4aab67e855b9c56bef232,[]⟩,⟨0x0,0x37c9579769e2fc02013323054c9bc1f1a488387ae9466464934ad0dea5a11d9888912594e2c7438423f4c9cc24a1e4f455bb91f9a4443ce46300e7f54c9bdbf0a488387aefc62464934aeadda5a11d988f10e594e2c74a03e3f4c9cc31a164f455bbabf8a4443ce489ff67f34801854a236293790e2360d3d50b8fe567c22b758943e526733270fca141dccff6fa64711d98889124e22b75a342e5267332777c6141dccfe9fae4711d988f10e4e4e2c74a03e526707339456324e2c7438425267073534463204af037d625d455e0da612a3,[]⟩,⟨0x0,0x2ffdab64fe791daf1610127855f240019e572ffd7a3ee2791db06e1ad67855f3c9327e571e8f243c425f1e5207a6aa577c21653ed27877fbb3fa926e1e5238ccc6577c22bd49967877fc7893026e2ffdab64fe785a612a96a65a2ffd7a3ee2785a618ce2de5a06859659f27c2ffd7a3ee2586c091ea7ba562ffdab64fe586c094fcdd6561fd493470e7c45d649676a7045d70dffda702ffd7a3ee21c520b9fbab678520b6e949a786d20138bba7e834f4896c6602ffd7a3ee2971ce9913fa66e67b918913a711cea55d8166e67ba709bfe71,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through338 : GuidesThrough false d7q0 ar3 338 :=
  nextGuides g338 through333 (by decide +kernel)
def g343 : List Guide := [⟨0x0,0x3e57f7de2a677e65e1855a6b3e5ee13a1a677e682f4eaa6b72f83558524b726858c80e796e3ee260e29772fcd0eaf24b727879493e791c76450b86736dc42d7f76846dc42d7f76a31c81c9fa16736dc1dfb626845b8753fea26c5b850635526c33def2a91a7c569e2632621a5b850635525356a2c1c5021a5b8753fea2531d821123ae2e6bbe321bf6796bc9b70a867978180213e6747821393926743147983906117e6d547d1a386e41302a3278615ca0845e586dc1a04d42766272e0735e606e3ee260e27861682572ee586dbf5283f276,[]⟩,⟨0x0,0x18cdebb824331769567424361586a75f254555dfccb025464d3a14b124d70ce0ef6024d70ce0ef6024064d3a14b124014536dda6e3f443d24862e3f5ab83096620c326a6b4d6e5c7a48fd4f0e5c3e63f713c6546e4dadbf86544a49bb41ba0664d3a14b1230564428ecaa0662a60541ba446ea072ecaa44555dfccb02666ea072ecaa3162a60541ba314a49bb41ba5d14043421ba5b1ffea1ccaa5b05e80cb79e4335d1c3635e4362a60541ba4d6ea072ecaa4d64d3a14b12044ebcb9799e3670ce0ef602042fac3c26ee4c599f21483e99,[]⟩,⟨0x0,0x28a3df6346573e60baa2ae483a659d888a463b052f9e565344460efe0e0e7d32a6f5fe5772a059cabe3f81b98f1002877bbfc5b63e837e074a39ba8253763c419a4911f83737323f71f4f106ce8122704dab1a8771f4f106ce826af084328e87333c24617e83567fef7506487e074a39ba816f8fcc9b3e3e6ba161f3de49467c923b2e466fabcf3f9e8875beb0e1522d386194cdc2486d3199efd2846f4d9b3d6a831df273c3ea7681d4c3802e2d80d80fa6d248527471daf6bb2e3e399a1abb572d22091e8375a25f63ca87332e4c47423e333c28da2e88,[]⟩,⟨0x0,0x833928214a738050ad94f6bd478b95ed22717e64e9a11e7f6f4d9b3d6a836f9c677382a422e7be8462834370f272d25a525266da428a05470041225a371cacfb4a734dd58bfcfe738387aefc628a8387aefc628636a2e0b3428b17ec33e10a657acc42bcd2655af65250ca48410d8fbb8e8b63550a6f1e87452108d21e480bf4fa6cf248794b84bc0e48822153fb76a015406172fe725afdb29a468e77b952531a8a77b527453e732d7d6e7ed68063fb34b67e802288456942a447b62e01fa7f7f39e96e26716ba95a3c9aa04ec8c9babe5a6272b0cc2672448cc491f68e,[]⟩,⟨0x0,0x57251a7d4673164be71b825a083267eafa718387aefc625422cf8a82ce79543a3f7daa4d8387aefc624a788a9ef6da4a15d1ad35c25056784060c219211c80721686215df9389a873c440c75124b6302ba4766808387aefc621a06e1d4172287543a3f7daa6d2044e25e465671d3d8eb5a563c111700826163391747d287785c2c83b257543c57a8f6325f20012d167057251593267360f0195d0652175c831f126d16c0613466781753b16c722d7f07f192c21374de7e8c5671599269bc7a6b74d0c3fcd66c8387aefc623c3af805113e7a520ba15aba6a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through343 : GuidesThrough false d7q0 ar3 343 :=
  nextGuides g343 through338 (by decide +kernel)
def g348 : List Guide := [⟨0x0,0x639d68c12a000f6cd0dfce193d85f5130213127e6e075e197bf40b98821a0f6ce2bee2193d85fe028213127e7fe672197bf410106a1a04a01860ba0e6ff4fd00521b21ad0bd38e0e5c1d30f3da1b5d8edd77aa0e127f47149a15127f61e3ce157bf410106a1b5c1d2c7bf21a6eee3f9366130551b99ffa19313d3e41261571243a079219341b92d76e0640185334f20663769190ea1e19c1d19216065c1d30f3da1a6eee36a3e6130551ac38ce19313d4ba91a1571242ca06619341b8e5f5e0640184ebce20663768d19a21e19c1def9a606,[]⟩,⟨0x0,0x3e6138646e6d405e633352196c30566e623f64f64f60ea4234999e3aae6b3e2bcf2c0e134ee176f1ee802acd7dddca6a67cb86db6a3f49635adc4e803b9380461a5e5dc6a3fa7e116b8e68d1264234affc377e6f2667b887966a7e08ebd6f26c788cca75066c63c85d10a27f8387aefc627f71f4f0e7a26c7e08ebd6f27f3e455ce1de3c4093db277e6d314db3e89e6b3e2bcf2c0e19405e6333521371f4f0e7a2536880558f82693e4286e9e66e384946768a5e3165aec2de6f5b966c793211,[]⟩,⟨0x0,0x59f0448be4005a02b2d664001733ee2924d60bf194da65c7258db9bc24301737008ae4d60c040324e5c7259a0343243316ee8f40a5401733ee29244316fad8c7a5401737008ae44306f5f11ae5403724f4da244307023aa1e5403728073be4401737008ae308251a7a7be1382526c402e13308732cf0a66811746e18a2d81177807a62d03724f4da24d6e5ab99ede4361bea339765c03728073be4d6e5b7e374e4361bfca1e1e5c03728073be3081522275ee138152e70e5e1320bec030c6ac,[]⟩,⟨0x0,0x6945970bfe018387998a621f6d0c69c836130a31e4b106196d369cc022190a07b1b91a13838795127a1f6d0c72b7b6130a31f6901a196d36ae9f36190a07baa89a13684c551cde10785a05b6261b203ea33c8a0e570bc23ae60e8387998a621b7682502a821d8387aefc621f6d0c8829b6130a320c7466196d36c48382190a07d01a9a1335d26b52ee0640e6a780ba066ac43dc60e1e35d26b52ee07763dd88d9a1e8387aa847a1f6d0c7f3a36130a31ff0d3a196d36b71c56190a07c72b1a1335d266dade0640e6a308aa066ac4305f461e35d266dade07763dcb26d21e,[]⟩,⟨0x0,0x2f9fcefd5a667c7c1050ce660d1c5bca1aab67adb10912357cf985455a1646aeae0c0a66022176dac2ab51b7e5f26e35301d4529da16729a43015e662a2f321276664024fab932664324e1ddba6245a19e71c25966924b37de5936d5bdd89e5a41d0a2c7f65a7eae3e0b2a0e3490c220b23e831f69dd666674d8735f1259022176db9e5a2995dfa1423e7824862602665ee2ab884e590d1c5bcaf65a2a2f32142e664024fabaea664324e1de966245a19e729e5966924b38ba5936d5bdd7c25a41d0a2c71a5a7eae3e0e9a0e3490c2218e3e831f69df1e6674d8735fee59022176dac25a2995dfa21e3e78248627ba665ee2ab892a590d1c5bca1a5a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through348 : GuidesThrough false d7q0 ar3 348 :=
  nextGuides g348 through343 (by decide +kernel)
def g353 : List Guide := [⟨0x0,0x4a644501ba4c309a8c2ecab733042c23928082590759be8e331dba423a7119ed9a5702196c28b5c8ba5783877dd6468f6f9bef3502808387aefc629033042c8b8e80825907c1ba8e331db9da3e7119ed9bf6f2196c28b630b65783877d6e4a8f6f9bef9cfe808387ae9466906f9bef9cfe1c0309345dda644b11ef103a924b122036569283877dd646782cf6766e2a5663d51258529d69645f0a0a7583877d6e4a782cf676d6265663d511f0569d69645f720675331d13b8a2926b925eaa2697146ad05e52710309345dda7383877d6e4a558387ae94666f146ad3363671030933f5de7383877dd646558387aefc626f2cf6766e2a7e,[]⟩,⟨0x0,0x7e232a256e847228bc7a7e844060bdd4ae864c5b2b7f9e8640617f0ade864c5becb5ce8612eb209fa6821ee58e4a9682722669d15e387e20d77c4e387e2136089a927e20d77c4e84722669d15e843bab40edae8f2fb0d342be8f2fb10110ea753bab6ebbda7512eb84e52e821ee5f2901e827226c85e86387e21360976387e20d7145292397ccae76a8f2d825d3c7a8f6ff021b866643a0bd9ce8a7475effe253a7467ff4e2c6e967e21360976847226c85e86842fb0d342be753bab40edae753bab6ebbda8f2fb10110ea8f3a0ba4256e7475efc87c1e7467fee75d36965887b9048aa1,[]⟩,⟨0x0,0x2a221f00c608361c91237605533ee14146656b33bc972619455c5d65be6e6c903baefa31533898bf62a63b571fe4e66b478255d6826d6c5389f7aa693a3e0972a2705e49c38212438387aefc62484ed450960a48434c0e9a224d502f984192714b30f52712808387aefc62746891992a7e7f478255cc5a69178f764aca657d0618349e757808b558762d2215af8aca4f23d051e4b26b53ba0890726b6c5a959bc62865bc1fe9168d46693e948257788aadd1d26d4b760a669682615e0a9442345046f8611e6c1ed1640fa6492b9c0a628a568387aefc621554262cf45a383a8c5e3d7a6f,[]⟩,⟨0x0,0x7deeda46fe527dd79f43c25279727c2432ab71a7887796433af861354a4371bec37ad2433b0f9c38864371a7b99db24371bef4a0ee4306bdc3436230071aaf50523072dd2264429565925df2264765a998f56247368e9dd37e5d65922ccc0a4765a967cf46476490828d6e5b6479478a325b4970c60b1a30394f42c4b647393807c17a47394f73ead247393838e79647782920e8aa3678860cf59a3678590891b22e393807c17a3531f8e3363e6232101e397a625715189e326023497428920d44f81cded64c23a66035820d452692e54e4c5a7863093e4c7ba63a60020d7aa293799e5a7a8b5876625a5a78c555764c653b9e679a5c652463645e5c,[]⟩,⟨0x0,0x2927a30de8a1888433f968a72682e2dba870293a115868a18896a243e8a7268f2c62a871f0d7451fe9209676b614a8b4507b865728e81b2132cfa740967cdad828b4507e98b8e8e81b308eb86743c1055a87e8a7df1b0d4a68a3c10b7f4b68a7df21320de8a05505d179a9140296525b69505505d179a7e21584605c26773a451ddd66582af47342a7322c027bffe71215814dfa66773a4e5502a6582b00bcc9a7322c058e61a7153bc9fa73a965938353f5e926898dbeb46916898aac52a886898dbeb46880769e86776927f3f3dd0e2ab3b7f9201168a3b7fc327328a78758f71ca914359a91126a977d973d39e90435977eb0aa977d942ad8290,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through353 : GuidesThrough false d7q0 ar3 353 :=
  nextGuides g353 through348 (by decide +kernel)
def g358 : List Guide := [⟨0x0,0x22cf50050e8102d825457e6118819959826b04e866fb928102d7e64fea611881e13ebe6b04e815beb2813bf47378162e4dfac2be0eb07bc9784c6e8d2ffd6e55d21b750aaba962855efd45b332b11a4dda4e7e7222cf8a82ce813bf522f1562e4dfbf97a1ab07bca1ed6068d631fe229c60e23ccc0f2160722cf50050e1b7bc9a9728a975e52b6d2ca805e69f1d6068034426e34d2717bc9784c6e794722a90baa5778373ec592323441f93952717bca1ed6067947231e072a57783711af4e323bf788d776134e645d44ce1d7bca1e6e0a975e52fa4032805e6a35436e803bf6c30712133441f939528c602d92a68e7734426e34d28c5e52b6d2ca9d,[]⟩,⟨0x0,0x7b252f0bf26248c77d4726843097cd76b27f62f8e184b6833097a950167f62f7ee9e0e8336af899ffa3246c3f2071a8948c88fdc968436aebf57c23246c3623ca2893d86131046b83ec0d23dfab18387aefc62626cd6a330ca106e110649d65165685ed6a28d51c34f7f9e84377affb30e7f7b2488825a936bf5036dba34377adb8c727f7b252f0bf2936bf4a0518a3437af12c2b2326e122f366a516569c240f68d51c462150e8437ae487a7a3243f19b58eab166ce1ed40a8d6b284607ce8360c703827a346b275321268360c6a0664a3443c5569ef28966cf823e5e8d43c4c6d47a895f1357c9da9c,[]⟩,⟨0x0,0x2e211ef3760d0d01fb56ea0d2e2245d81e0d0d03223b920d2e21e2bbee0d0d02bf1f620d62da31880e0e57d0407892056bde32435e052482d3da0a0e62da62ae2a0e57d1051102056bdef6dbce0524830500260e2e21e52bd60d0d02c18f4a0d62da3120120e57d0421882056bde33e34e052482d3720e0e62da62462e0e57d106b0f2056bdef87bbe05248304982a0e6f0cdce5760f3dc6b109320f6f0d7057ca0f3dc7447b860f6f0be8c6da0f3dc5bcea960f11f91d88ea0a11f9e2215a0a6f0be9fece0f3dc5be228a0f11f91e58e20a11f9e2f1520a823a322cc610823af6c53610823a33ccb610823af8652610,[]⟩,⟨0x0,0x4e642bb6b6923441c81336924e645cdcd2923441f93952923ba8ea07f27a2c6a2fe8927a3ba91b2e0e7a2c6a610eae7a29bfa3f97e2e028c0e843e2e02d7e64fea61552a95e65e694dfac4c5fa614b5db0890e6902d8aae85a61552af83296694dfb895e6a614b5e12d54669119c5b838216048b29b1c216342b020b7a804a62c79f463c4369bc2ada80636e671bf63c342b333196804a62f8c5623c4369ed50f680636e9842123c7bca1ed6069762be7f595697119c8ca99e1b119c5b83821b53371d1caa4c7bca1e6e0a9768fe7024ea4c62be7ef15a97048aeec0b207048b1fe6ce0766df23c3e67b66e01982727b2982d2eda27729830413be77,[]⟩,⟨0x0,0x7c9c68aea23e41cf094eba3e7c9c99d4be3e41cf3a74d63e049408d822953139730f729504949c4a7695313a0681c69516004e1d06956e345e64d6951600e18f5a956e34f1d72a950f78157692940b1d061346942d83585b966a64f53113ca6a3bab4ebc226a7e00d0f8766a2d841cf4066a64f5f5ac3a6a3bac1354926a7e019590e66a049439fd4e953139a4349e953629d96bf662362a0a92126216007f4232956e348f8a02952b46311fca622b466245e6620f78157b42940b1d0617f694837042d30a7a788c994eea7a5e6a35436e7a694ddec78e7a837073f9267a788cca75067a5e6a66698a7a694e0fedaa7a,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through358 : GuidesThrough false d7q0 ar3 358 :=
  nextGuides g358 through353 (by decide +kernel)
def g362 : List Guide := [⟨0x0,0x28c701e1826d33c1e668de6d04af094c7e87309a9b69ee87033bce1466af193197231eaf6b0464fdce3028d26715421a33cd4b9c9e1a29ad16852e6d34a7fb0c8a6d836648bf366405485dc31e873133efe08e875b3a4d176a956b1dfbfca63043385753b6884e333bdb12884404d01702884effb49e5e885f1093b8b26d75065cc76a6d0ed86c3a5e8e19d350c1ba8e5b2b863d7e953c3684621a8c7e17df8e428c785aab096e4983558f90ca4943f1b48626917885dbcf7e92513ac239be3d7874420bb649836f269312490ea547f2da8e19a02c7a368e78060fbbb6925f76ba2d566d756c833c0e6d440b296d2e915bf803e40a953c036ebbbe8c7de4c9e7e68c50a18fdf3a3d5125745466a1,[]⟩,⟨0x0,0x347a2c88068e213f020fb68a3368693142597268f2c62a873a8be393ea743ea637ed0a5c22c058e61a8016ae06d0d28b4507b86572a0432637db6a803be4a9d8c65c0967cdad828b33e07e6bca8b4404cf470a7e6b33c9fe029f7e08ebd7e2bf349a3e54269033e70ace7a8c82b43ae5b28b29680cfd6e8f0323189f867e17ad91531a6b5eb4398fe27f82af47342a736afa50c4626217adc279366b7163d08a666f22c058e61a71033ca6555683462144c08e782c0739e3fa6c82b43ae5b28443456e2e62862df463589a8529680cfd6e756c28b892a25c3b7f9201168a6ac5e23e0e884ab7ad399e7b349a3dec2a75435977eb0aa978758f71ca913479fb62c690,[]⟩,⟨0x0,0x18e47353463f4adaf1030e4347b69e99564418e537ebb63f4adbb59b7e4347b6cfbf72441d94026d66621c7d3e4696621d94339382621c7d6f6cb26247b69e99564d47b6cfbf724d04121b3daaac164d573452ab0a03bb650e5d22b5fe817a3f47b69e99560422d06a60ce62532b1740a21322b6c319ea3f47b6cfbf720422d09b86ea62532bdbd9121315754b18c6ab431a8343fe3051d0b7125a4351d17baaca43158bd623f660431a8343fe4d431ab46a1a4d04b01953165d47b69e9956300a03bb6aae5d431a8343fe44493461bec61322d06a5fde6247b6cfbf7231431ab46a1a4449352657361322d09b85fa6247b69e995631,[]⟩,⟨0x0,0x189ec389a6522258b4053a47189f88221652225851b9024726ef7d2fba2e61fab607ea155369bf6e565b61fae72e06155369f094725b175d2d6d0a6678e9f3c8d6952e21806fb64a0a3232821e0677f269c1ce34175d2d6d0a592e21e2bbee4a0a3263a83a0677f32e5a3e34175d5e932659175d5e9326542259cca72e5d175d2d6d0a54225af38bd65d3ba8ea07f2915bb7212eca495bb7837b024946b4505082a378086c22aa3d1dcef508a2421dcec3e286422e21e2bbee0d58567553e262175d2d6d0a4e5856a679fe62175d5e93264e462175e6d2605369896aea4f5369ebb7224f2b09cac8ce304621771ec660838708dac66383873a00e263,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through362 : GuidesThrough false d7q0 ar3 362 :=
  nextGuides g362 through358 (by decide +kernel)
def g367 : List Guide := [⟨0x0,0x673ae984fe5c820d33e38668627c0c180247213f020fb68a321c7a7602590fff38e0326a238a72634a7a6b409c00625b16ae06d0d26a1f0d346f26af1f0d6a7e867a7bd80d4126777bb5d234367b6c28b892a2476bd18c7d9a5c203fb369e28a637911045e5b22715b89e6af124ad8fb1a6a12f974e81e5a4d3af943ae951df422f1667a157be934f66a6e7739915e3c7fbdd342f25a22712ad62a7a157cadcd666a6e776ab77a3c22715bfc467a16af329aea6a7b76f1dbc2921f0d39595a7a71f523f66a3c71f5551c863e17768144b65a7adae0a1d25a52516e019295823f32a9c692349a3dec2a757e00f4501e7b39c9efe98275730e3df06e3e80193a171a7b,[]⟩,⟨0x0,0x55eeded192788387aefc628e837042d30a902d83c26f0e8658f6f31be25a7f2e6ba19a8a4dff083caa855e44b0fb6a7e62f9726d5a57440a81ec2a6e4025ea343a896c4021f212575f3f9964365a58e1d7657e7e3dc1d52af66e7d2fbdf50e8a2cea8f3362864a81515e2a853dc118c6d689544379c6faa03dc118c6d68b6bf46f2b6e746b20b3d9aa7201d8306e6ebe4025ea343a516bf471335a744025ea343a4d3dc118c6d65167f70d854a747ff070d85a8e7ef3357e16902046237dee8b4b325d22268b509538c36e8b52916764aaa0663d880baa724025ea343a8b67f70d89967473dcab86fa8f,[]⟩,⟨0x0,0x35e8cd7eea2d1dd648ee2a321e8e701e2e1435e8fea5062d1dd70d869a321e8ea1444a1416ae387b464c611b4a12fe5a52b30221725c43c41d800a5a611c0eab6e5a52b429061a5c43c47fcc425a2ab86dd1926635e8fea50652611b4ba88a4835e8cd7eea52611c1040fa4875764de55e607ca7d078e25067cbca70826335e8cd7eea517ca832c51a5067cbfb969e6335e8fea506517e262767feab2b5d6c2306622b5d9d49226229b6577dd25d2fb38e534a5d6756b0d2fa642cd0757d5654611b4bdc7e4b16ae07552a4666cc72730a782cd13a15c654611c1074ee4b16ae387b464666cc414cee78,[]⟩,⟨0x0,0x3ccf8856e2802aa8b38f3a5a4092dd494274578b8159067b578c7717927b1b89813b8a470a1dc37fea472ffeac92a643497cd1d006555925365c4e5a2d08647afa7611a8826d7e5919e377f6b2727171e3430a5a33042c239280310894dade844ed9b8a0563c57261715ce846c3ff2c5463c3bab6de17e8a65a4f568ba3e6158bf2c967b6c23165802742d8207473e7a7628592b467218e537eb3e5a017a4805fa765ed2f23236437b9528ea8655603362e66e6a0ef3f9f73e462d8423eb4e8a4c9a24554a3e6158bf30e27b512056bae67266de8b6e527b0a08cce78e594bfa770c7272515fa3ffce46298213439e77,[]⟩,⟨0x0,0x10dc69874a4a2ffeac92a6434d113b6cfe48597943a3464741c1a8c2963375eaeb90fa494d113b6cfe4b5369c1b34646477ea561424316380a7df22d2f0175b0360e5404debaea605b18a8f9ee6205af00aafa0e0b97524d4a61556239bc022f15377a1f1a4a59d6d79ba2332b91065f56434ed973d372174e2ca4f9d2484db01b551e0b8387aefc62ad6c231658022f43f183c1ee334e2ca4f9d24b5b18a8f9126340e376e20a4359f89a063a631753740ac62d02d7e64fea6156973090a633562bac63aa474ed72263220b61238c733a2f6f4d6a5e52494de304a692465b18a8f9ee634c4e46aede60,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through367 : GuidesThrough false d7q0 ar3 367 :=
  nextGuides g367 through362 (by decide +kernel)
def g372 : List Guide := [⟨0x0,0x4a48b823a5604a6a8256e561c9947913a561c9b64346e561ffb3d9922a41ff920f5eea45956097c527303799f41ca5a296c768f96735953ecd91e73037dd888325a296a59ec627304a48b823a7e788cbb9a0eb713febc3aa66f0ef8c475aa731ff920f5ee551400d8ddda6f0ef6a7d276731ffb3d99225511a327cd1a99753cd9623a56753ef6056e5613febc3aba554adcc50d6a731ff920f6026f1400d8ddee554adaa86a36731ffb3d99366f05a89adbae9969428afe3e566944a7a17256,[]⟩,⟨0x0,0x3e63bc1a461973dc2103fe872fa205642e57174c12224a5767f6f9efda8721144f8942a42d6dd34be6a46d1d7e42324626801cdf62734ad81f29b2a870b290a2ea863c88b37b02466385bcc3967350bbf7ab5a7e21144f89428e4adaa86a36642e9104a3166f3a8b724e066f43ff0171ae4b46e70e3c0a783176954f0a4620d2628f667174ab623bf6715e03dc0b3e483a8d8ef13a786e4da8d5a24652e17be6fa6f12f60f9a8e4b7be3b988866452e3988a2e6f3a0e1dda1a48814a7349d67181593bc04271,[]⟩,⟨0x0,0x3f44ba3cb2833f8a6b4666837a8fa9c8f6837ad55ad2aa835de49516ee6c5dfbd01a2a6c783e439aca6c78557e9e066c576ca6b7928357b257c14683746e802522a574cb6c3212a57ddb31ccee837e20e2d6a2837874e8e72e9a836b4b9cce9513ceb21402a56267bc695683142b9e20f2a562ad6d730a833462f30aca9a649a6415aa8364e0151f5e8316b7829d4e95417744716e832d948e1c8e6c41bcf57b22832dabc91fca6c17d4f8e18e9a3bda4629ca6c3bf1812d066c0412dcdfaa9a58865094aa8358cc019e5e83,[]⟩,⟨0x0,0x40cb68b1de482e2137be064868df799e4a7f2d38d01a6e6c71a0d03f2e4b6fc308795a8683392822267f138925aa8e863b7eb94dc66c6c23768db24b4761ec6db65a4305e7003e860f4dd0213e822c1fb456ea7f7d635d503a8376272bf29e5a6b44a95326487dbbd83fae8e2d083def025a7b0479dd7e8641cf094eba823bf6753db65a7deeda46fe483a659d8a427f6422c0bf1283653b300f028e41780909de8358f65853d24b2c1fb4c94a8571f4f106ce82588681bac6830310dd46be825378fea2564b3a659dfca285,[]⟩,⟨0x0,0x43f97bebce764f0b6a504a765407b90f72768050685fee766e103196be86169503aa428671fc98b5164b6c8ac38b0a4b3b44fa62fa4b820cc7d5ce4b75fb989b0a4b6b8be500fa4b1a384bbdeabd0f0fb5c886bd3c44fd61f24b7e0eec64c24b140bbb6a6abd5690a96bc2bd6d1fc96ac6820a1e8609a28219b99583be930f0430dffa9338370bca6a9359104d37269318a4e9888a8203231663e2821cb63fc1d69314001e235a93333860a282935610e5148693,[]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through372 : GuidesThrough false d7q0 ar3 372 :=
  nextGuides g372 through367 (by decide +kernel)
def g581 : List Guide := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem through581 : GuidesThrough false d7q0 ar3 581 :=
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
    (lo : 3435132700140960636987 ≤ (s * 16 + m) * 2^64 + t % (2^64))
    (hi : (s * 16 + m) * 2^64 + t % (2^64) < 3493355288278943020665) :
    s = 11 ∧ m = 10 := by
  have tail := Nat.mod_lt t (show 0 < 2^64 by decide)
  rw [show (2 : ℕ)^64 = 18446744073709551616 by decide] at tail lo hi
  omega

private theorem levels (m q : ℕ) (eq : m = 10)
    (shape : q = 0 ∨ (q = 1 ∧ m ≤ 7) ∨ (q = 2 ∧ m ≤ 6)) : Finished m q := by
  have zero : q = 0 := by omega
  rw [zero]
  exact allHigh m (by omega) (by omega)

end Eleven20

open Finset Eleven20

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
    (levels _ _ bound shape)
