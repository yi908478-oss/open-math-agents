import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1

/-
Ten-point remainders, explicit completion colorings.

Kirchweger, Peitl and Szeider (SAT 2023, 10.4230/LIPIcs.SAT.2023.13,
Proposition 9 and Theorem 14) treated the required colorability range
for 13 vertices and at least 55 edges using SAT. Here we construct and
verify colorings in Lean, including a uniform statement for each retained
level, without testing the tie-breaking rule at the coloring stage.

A level records the number of large edges after deletion and the number
of those having size four. From the empty family, add all legal edges
one at a time up to relabeling. For every transition Lean checks a
permutation of the first ten points and checks the whole image family.
The target representative already uses the coordinates of a palette.
A palette contains twelve color classes plus the list of pairs that
must be covered by a large edge. The deleted edge takes the last
color, and the pair of outside vertices is covered by that edge.

The numerical tables below are witnesses. Their generation need not be
trusted. ChatGPT 6.3 Astra Pro contributed combinatorial arguments and
finite computations. Codex constructed and formalized the certificates.
-/

namespace Ten20
open Finset
abbrev Edge := Finset (Fin 13)
abbrev Family := Finset Edge
def Lin (F : Family) := ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1
def n4 (F : Family) := (F.filter fun a => a.card = 4).card
def O2 : Edge := {10,11}
def I10 : Edge := {0,1,2,3,4,5,6,7,8,9}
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

theorem iCode : edge 1023 = I10 := by decide
theorem oCode : edge 3072 = O2 := by decide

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
  if v.val < 10 then ⟨n / 10^v.val % 10, by
    have := Nat.mod_lt (n/10^v.val) (by decide : 0 < 10)
    omega⟩ else v
def applyMask (n a : ℕ) : ℕ := pushBits (perm n) a (List.finRange 13)

theorem applyMask_ok (n a : ℕ) : edge (applyMask n a) = (edge a).image (perm n) := by
  rw [applyMask, pushBits_ok, show (List.finRange 13).toFinset = univ by decide, univ_inter]

def validation (n : ℕ) : Bool := (applyMask n 1023 == 1023)
theorem permutation (n : ℕ) (yes : validation n = true) :
    ∃ e : Fin 13 ≃ Fin 13, e.toFun = perm n ∧ I10.map e.toEmbedding = I10 ∧
    O2.map e.toEmbedding = O2 := by
  have mapI : I10.image (perm n) = I10 := by
    rw [← iCode, ← applyMask_ok, show applyMask n 1023 = 1023 from eq_of_beq yes]
  have fix : ∀ v : Fin 13, v ∉ I10 → perm n v = v := by
    intro v hv
    have v10 : ¬ v.val < 10 := (show ∀ w : Fin 13, w ∉ I10 → ¬ w.val < 10 by decide) v hv
    simp [perm,v10]
  have onto : Function.Surjective (perm n) := by
    intro a
    by_cases ha : a ∈ I10
    · obtain ⟨v,_,eq⟩ := mem_image.mp (show a ∈ I10.image (perm n) by rwa [mapI])
      exact ⟨v,eq⟩
    · exact ⟨a,fix a ha⟩
  let e := Equiv.ofBijective (perm n) (Finite.surjective_iff_bijective.mp onto)
  refine ⟨e,rfl,?_,?_⟩
  · rw [map_eq_image]
    exact mapI
  · rw [map_eq_image]
    change O2.image (perm n) = O2
    simp [O2,perm]

end Ten20

namespace Ten20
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

end Ten20

namespace Ten20
open Finset

def Paintable (F : Family) : Prop :=
  ∃ packets : Fin 12 → Family,
    (∀ i, ∀ a ∈ packets i, ∀ b ∈ packets i, (a ∩ b).card ≠ 1) ∧
    (∀ a ∈ F, ∃ i, a ∈ packets i) ∧
    ∀ b : Edge, b.card = 2 → b ≠ O2 → (∀ a ∈ F, ¬ b ⊆ a) → ∃ i, b ∈ packets i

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

theorem paint (F : Family) (x : Edge) (ox : O2 ⊆ x) (lin : Lin (insert x F))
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

end Ten20

namespace Ten20
open Finset

structure Deck where
  width : ℕ
  count : ℕ
  data : ℕ

def rows (K : Deck) (i : ℕ) : List ℕ :=
  let w := K.data >>> (10 * i * K.width)
  (List.range K.width).map fun j => (w >>> (10*j)) % 1024

def Moves (F : Family) (L : Deck) : Prop :=
  ∃ e : Fin 13 ≃ Fin 13, I10.map e.toEmbedding = I10 ∧ O2.map e.toEmbedding = O2 ∧
    ∃ i < L.count, relabel e F = fam (rows L i)

def Expands (K L : Deck) (S : List ℕ) : Prop :=
  ∀ i < K.count, ∀ a ∈ S, (∀ b ∈ fam (rows K i), (b ∩ edge a).card ≤ 1) →
    Moves (insert (edge a) (fam (rows K i))) L

def Complete (d : ℕ) (S : List ℕ) : Prop :=
  ∀ a : Edge, a ⊆ I10 → a.card = d → ∃ c ∈ S, edge c = a

def buildAll (d : ℕ) (S : List ℕ) : Bool :=
  (List.range 1024).all fun n => !(decide ((edge n).card = d)) || S.contains n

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
  have eq' : edge (z % 1024) = a := by
    change edge (z % 2^10) = a
    ext i
    rw [bit_mem,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,←bit_mem,eq]
    exact ⟨And.right,fun hi => ⟨(show ∀ v ∈ I10, v.val < 10 by decide) i (sub hi),hi⟩⟩
  have ok := List.all_eq_true.mp h (z%1024) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  refine ⟨z%1024,?_,eq'⟩
  simpa only [eq',size,decide_true,Bool.not_true,Bool.false_or,List.contains_iff_mem] using ok

theorem fam_subset {xs ys : List ℕ} (h : xs.all ys.contains = true) :
    fam xs ⊆ fam ys := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := in_fam.mp ha
  exact in_fam.mpr ⟨x,List.contains_iff_mem.mp (List.all_eq_true.mp h x hx),rfl⟩

-- A code gives the destination index and the ten decimal digits of a permutation.
def matchNext (src : List ℕ) (L : Deck) (w : ℕ) : Bool :=
  let i := w % 1024
  let n := w / 1024
  let a := src.map (applyMask n)
  let b := rows L i
  decide (i < L.count) && validation n && a.all b.contains && b.all a.contains

theorem matchNext_ok (src : List ℕ) (L : Deck) (w : ℕ)
    (h : matchNext src L w = true) : Moves (fam src) L := by
  simp only [matchNext,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,he,hI,hO⟩ := permutation _ h.1.1.2
  refine ⟨e,hI,hO,w%1024,h.1.1.1,?_⟩
  have eq : relabel e (fam src) = fam (src.map (applyMask (w/1024))) := by
    ext a
    simp only [relabel,mem_image,in_fam,List.mem_map]
    have applyEq (x : ℕ) : (edge x).map e.toEmbedding = edge (applyMask (w/1024) x) := by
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
    if compatible xs a then
      matchNext (a::xs) L (w % 17592186044416) && replay xs L tail (w >>> 44)
    else replay xs L tail w

theorem replay_ok (xs : List ℕ) (L : Deck) (S : List ℕ) (w : ℕ)
    (h : replay xs L S w = true) :
    ∀ a ∈ S, (∀ b ∈ fam xs, (b ∩ edge a).card ≤ 1) →
      Moves (insert (edge a) (fam xs)) L := by
  induction S generalizing w with
  | nil => simp
  | cons b tail ih =>
    intro a ha ok
    rcases List.mem_cons.mp ha with rfl|ht
    · rw [replay, if_pos (compatible_ok _ _ ok), Bool.and_eq_true] at h
      simpa only [fam, List.map_cons, List.toFinset_cons] using matchNext_ok _ _ _ h.1
    · by_cases hb : compatible xs b = true
      · rw [replay,if_pos hb,Bool.and_eq_true] at h
        exact ih _ h.2 a ht ok
      · rw [replay,if_neg hb] at h
        exact ih _ h a ht ok

def allMoves (K L : Deck) (S W : List ℕ) : Bool :=
  (List.range K.count).all fun i => replay (rows K i) L S ((W[i]?).getD 0)

theorem allMoves_ok (K L : Deck) (S W : List ℕ)
    (h : allMoves K L S W = true) : Expands K L S := by
  intro i hi
  exact replay_ok _ _ _ _ (List.all_eq_true.mp h i (List.mem_range.mpr hi))

end Ten20

namespace Ten20
open Finset

def Cert (m q : ℕ) (K : Deck) : Prop :=
  ∀ F : Family, F.card = m → n4 F = q → Lin F →
    (∀ a ∈ F, a ⊆ I10 ∧ (a.card = 3 ∨ a.card = 4)) → Moves F K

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
    (shape : ∀ a ∈ F, a ⊆ I10 ∧ (a.card = 3 ∨ a.card = 4))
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
    (rem : (d = 3 ∧ r = q ∧ q ≤ m) ∨ (d = 4 ∧ r = q+1))
    (prev : Cert m q K) (complete : Complete d S)
    (step : Expands K L S) : Cert (m+1) r L := by
  intro F num four lin shape
  obtain ⟨a, ha, size, rest⟩ := takeForAdvance num four shape rem
  have count : (F.erase a).card = m := by
    have h := card_erase_add_one ha
    omega
  obtain ⟨e, hI, hO, i, hi, eq⟩ := prev (F.erase a) count rest
    (fun b hb c hc => lin b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
    (fun b hb => shape b (mem_of_mem_erase hb))
  have sub : a.map e.toEmbedding ⊆ I10 := by
    have h : a.map e.toEmbedding ⊆ I10.map e.toEmbedding :=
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
  obtain ⟨f, gI, gO, j, hj, res⟩ := step i hi t ht ok
  have ins : insert (edge t) (fam (rows K i)) = relabel e F := by
    rw [et, ← eq]
    unfold relabel
    rw [← image_insert, insert_erase ha]
  rw [ins] at res
  refine ⟨e.trans f, ?_, ?_, j, hj, ?_⟩
  · change I10.map (e.toEmbedding.trans f.toEmbedding) = I10
    rw [← map_map, hI, gI]
  · change O2.map (e.toEmbedding.trans f.toEmbedding) = O2
    rw [← map_map, hO, gO]
  · rw [relay]
    exact res

end Ten20

namespace Ten20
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

-- Choose coordinates on the ten old points and the two new points separately.
-- The only remaining point is sent to 12.
private theorem place (A Y : Edge) (sa : A.card = 10) (sy : Y.card = 2)
    (sep : Disjoint A Y) :
    ∃ e : Fin 13 ≃ Fin 13, A.map e.toEmbedding = I10 ∧ Y.map e.toEmbedding = O2 := by
  classical
  have c10 : I10.card = 10 := by decide
  have c2 : O2.card = 2 := by decide
  let a : A ≃ I10 := Finset.equivOfCardEq (sa.trans c10.symm)
  let b : Y ≃ O2 := Finset.equivOfCardEq (sy.trans c2.symm)
  let f : Fin 13 → Fin 13 := fun v =>
    if h : v ∈ A then (a ⟨v,h⟩).val else
    if k : v ∈ Y then (b ⟨v,k⟩).val else 12
  have ma : A.image f = I10 := by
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
  have mb : Y.image f = O2 := by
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
    have hv : v ∈ insert 12 (I10 ∪ O2) := by
      rw [show insert 12 (I10 ∪ O2) = (univ : Edge) by decide]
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
    (full : (G.biUnion id).card = 12) (left : ((G.erase x).biUnion id).card = 10)
    (sizes : ∀ a ∈ G.erase x, a.card = 3 ∨ a.card = 4)
    (colour : ∀ R : Family, R.card = (G.erase x).card → n4 R = n4 (G.erase x) →
      Lin R → R.biUnion id = I10 → (∀ a ∈ R, a.card = 3 ∨ a.card = 4) →
      ∀ z : Edge, O2 ⊆ z → Lin (insert z R) → Good (insert z R)) :
    Good G := by
  let A := (G.erase x).biUnion id
  have sep : Disjoint A (x \ A) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have both : (x ∪ A).card = 12 := by
    rw [← insert_erase hx, biUnion_insert] at full
    exact full
  have two : (x \ A).card = 2 := by
    have h := card_union_of_disjoint sep.symm
    rw [sdiff_union_self_eq_union] at h
    change A.card = 10 at left
    omega
  obtain ⟨e, hi, ho⟩ := place A (x \ A) left two sep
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

end Ten20

namespace Ten20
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
    (pairCodes.all fun b => b == 3072 || p.need.contains b || present p b)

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
  · intro b cb ne missing
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp cb
    let a := (2^x.val ||| 2^y.val : ℕ)
    have eq : edge a = {x,y} := by
      unfold a
      rw [or_edge,single_edge,single_edge,singleton_union]
    have chk := List.all_eq_true.mp valid.2 a (pairHit _ _ xy)
    simp only [Bool.or_eq_true, beq_iff_eq,List.contains_iff_mem] at chk
    rcases chk with (ho|nd)|use
    · exact (ne (eq.symm.trans ((congrArg edge ho).trans oCode))).elim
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
  if joinMasks rows % 8192 == 1023 then
    match ps[c]? with
    | none => false
    | some p => covers p rows
  else true

def checkLevel (ps : List Palette) (L : Deck) (z : ℕ) : Bool :=
  (List.range L.count).all fun i => accepts ps (rows L i) ((z >>> (6*i)) % 64)

def Colored (L : Deck) : Prop :=
  ∀ i < L.count, (fam (rows L i)).biUnion id = I10 → Paintable (fam (rows L i))

theorem checkLevel_ok (ps : List Palette) (L : Deck) (z : ℕ) (hc : correct ps = true)
    (h : checkLevel ps L z = true) : Colored L := by
  intro i hi hI
  have t := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have eq := eq_low _ 1023 (((joinMasks_ok _).trans hI).trans iCode.symm)
  have eq' : joinMasks (rows L i) % 8192 = 1023 := eq
  unfold accepts at t
  rw [if_pos (beq_iff_eq.mpr eq')] at t
  split at t
  · contradiction
  · rename_i p hp
    exact covers_ok _ _ (List.all_eq_true.mp hc p (List.mem_of_getElem? hp)) t

def Finished (m q : ℕ) : Prop :=
  ∀ R : Family, R.card = m → n4 R = q → Lin R → R.biUnion id = I10 →
    (∀ a ∈ R, a.card = 3 ∨ a.card = 4) → ∀ z : Edge, O2 ⊆ z →
    Lin (insert z R) → Good (insert z R)

theorem finishLevel {m q : ℕ} {L : Deck} (keep : Cert m q L) (color : Colored L) :
    Finished m q := by
  intro R nm nq hlin supp sizes z oz lin
  have sub (a : Edge) (ha : a ∈ R) : a ⊆ I10 := by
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

end Ten20

namespace Ten20
open Finset

-- Keep each kernel computation local to a short interval of source rows.
def Prefix (K L : Deck) (S : List ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ a ∈ S, (∀ b ∈ fam (rows K i), (b ∩ edge a).card ≤ 1) →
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

end Ten20

namespace Ten20
open Finset

def ar3 : List ℕ := [7,11,19,35,67,131,259,515,13,21,37,69,133,261,517,25,41,73,137,265,521,49,81,145,273,529,97,161,289,545,193,321,577,385,641,769,14,22,38,70,134,262,518,26,42,74,138,266,522,50,82,146,274,530,98,162,290,546,194,322,578,386,642,770,28,44,76,140,268,524,52,84,148,276,532,100,164,292,548,196,324,580,388,644,772,56,88,152,280,536,104,168,296,552,200,328,584,392,648,776,112,176,304,560,208,336,592,400,656,784,224,352,608,416,672,800,448,704,832,896]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete3 : Complete 3 ar3 := buildAll_ok _ _ (by decide +kernel)
def ar4 : List ℕ := [15,23,39,71,135,263,519,27,43,75,139,267,523,51,83,147,275,531,99,163,291,547,195,323,579,387,643,771,29,45,77,141,269,525,53,85,149,277,533,101,165,293,549,197,325,581,389,645,773,57,89,153,281,537,105,169,297,553,201,329,585,393,649,777,113,177,305,561,209,337,593,401,657,785,225,353,609,417,673,801,449,705,833,897,30,46,78,142,270,526,54,86,150,278,534,102,166,294,550,198,326,582,390,646,774,58,90,154,282,538,106,170,298,554,202,330,586,394,650,778,114,178,306,562,210,338,594,402,658,786,226,354,610,418,674,802,450,706,834,898,60,92,156,284,540,108,172,300,556,204,332,588,396,652,780,116,180,308,564,212,340,596,404,660,788,228,356,612,420,676,804,452,708,836,900,120,184,312,568,216,344,600,408,664,792,232,360,616,424,680,808,456,712,840,904,240,368,624,432,688,816,464,720,848,912,480,736,864,928,960]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete4 : Complete 4 ar4 := buildAll_ok _ _ (by decide +kernel)
def d0q0 : Deck := ⟨0,1,0x0⟩
def d1q0 : Deck := ⟨1,1,0x7⟩
def d1q1 : Deck := ⟨1,1,0xf⟩
def d2q0 : Deck := ⟨2,2,0xe00706407⟩
def d2q1 : Deck := ⟨2,2,0x1c00f0c40f⟩
def d2q2 : Deck := ⟨2,2,0x3c00f1c40f⟩
def d3q0 : Deck := ⟨3,5,0x1c00e0073801901c62064071841901c2a06407⟩
def d3q1 : Deck := ⟨3,7,0x3801c00f6407003dc00c40f3403103cc20c40f3043103c520c40f⟩
def d3q2 : Deck := ⟨3,6,0xe007103d821c40f6047103c921c40ff003103dd00c40f⟩
def d4q0 : Deck := ⟨4,14,0xc80e006407e006206407620620640761062064072a06206407e0061064076086106407604610640722861064077002a064073102a064071842a064071502a064070d02a06407⟩
def d4q1 : Deck := ⟨4,22,0xa81901c00fd00d00c40fc80d00c40fc40d00c40f580d00c40fc40c20c40fc10c20c40f540c20c40fc40c10c40fc08c10c40fc04c10c40f540c10c40f448c10c40fe00520c40f680520c40f640520c40f610520c40f380520c40f304520c40f290520c40f250520c40f190520c40f⟩
def d4q2 : Deck := ⟨4,16,0xa41821c40fa11821c40fa09811c40f849811c40fe00921c40fc10921c40fc08921c40f610921c40f604921c40f490921c40f488921c40f290921c40fd40c20c40fd40c10c40fe80520c40f780520c40f⟩
def d5q0 : Deck := ⟨5,32,0xc81881881901e846406206407610a81881901e286206206407c088c1881901e21604490e007849881881901e416206206407a110a1881901e0a62062064076808a1841901d8422861064074908a1841901d2222861064074508a1841901ca422861064072508a1841901e907002a06407851881881901d503102a06407849c00a81901d841842a06407608610a81901d811842a06407250610a81901c921842a06407891c00a81901da01502a06407380540a81901c611502a06407184520a81901dc00d02a06407⟩
def d5q1 : Deck := ⟨5,68,0xf00340a81901ed04902a06407849e00a81901e14620e206407a11a81881901e287406206407905a81881901da0540c20c40f891e00a81901e12620e206407849c20a81901e247082a06407831c20a81901da0540c10c40f8a18c1881901e1462862064078b1881881901f423102a064079058a1881901f2062862064078a18a1881901e847046206407829881885901d60448c10c40f511123043103d24448c10c40fd10921243801e416306206407c04d40a81901f206306206407905883881901e90700590a807951c00a81901f303102a064078498c1881901d90380520c40f610e01483103e1463062064078298c1881901e0c700590a807c30c40a81901e126286206407680c11483103d90304520c40f490c11483103d22304520c40f450c11483103e546206206407941811243a01e146206216407700a41483103d90290520c40f520a41483103cc8290520c40f304a41483103cc1288520c40fc09a41881901e21604490e807849881885901d60250520c40f4a0941483103d18250520c40f380941483103cc1250520c40f250681483103e347002a06407640641483103d88190520c40f⟩
def d5q2 : Deck := ⟨5,50,0x951e00a81901f41a81901c00fcc0d40a81901e347802a06407a51883881901e2c62062164078498c3881901e54620e206407b41241243a01e14630e2064079058c3881901e1263062164079518c1881901f303842a064078298c1885901ea2610520c40f8b18a1881901f24620e2064078b1883881901f20630e206407c11583083103d88490921c40f605242487103f247082a064078298c3881901e146286216407c918a1881901e12620e2164078498a1885901e0a620e216407701222487103d84488921c40f605222487103d22450921c40f488c42487103e54604490e8078d1c01642a01e946286206407620a42487103d81290921c40f520a42487103cc8290921c40f8d1c20a81901e546286206407c91881885901f143842a06407d108c1243a01e546a06206407d11811243a01de0250520c40f⟩
def d6q0 : Deck := ⟨6,90,0xa12286406206407611502a06206407c09903206206407c0990230620640788581248490e007c2092230490e00794221604490e00794181490490e007c0a843206206407c0a282306206407c824162062064078a21462062064078a1884486206407c2181248490e007c821262062064078a1903206206407c820a6206206407905902306206407851884846206407641242286106407a122842862064079058844862064078498848462064078298848462064079050a3206206407a12414286206407521222286106407c20c42c02a06407c05243102a06407a12416406206407681142286106407489142286106407488d022861064079062862062064078a2126206206407906286406206407640a42286106407540a42286106407340a42286106407c20c40d02a06407d00c40d02a064078520a6206206407680942286106407488942286106407d02a03102a06407c82146206206407681503102a06407a41c01842a06407c0a4164062064078a1884846206407c0a412306206407c20c42482a064078518844862064079058848462064078a10a2306206407c04c41842a06407829884486206407608d01842a06407a420c7002a06407906146206206407a41c02302a06407700941842a06407608941842a06407604941842a06407510941842a064079061262062064079060a6206206407c0a849046206407891c01842a06407700921842a06407604921842a06407540921842a06407510921842a064074c0921842a06407450921842a06407430921842a06407310921842a06407d01303102a06407a42247002a06407892127002a06407608611502a06407604611502a06407248611502a0640784a0c7002a06407620611482a06407610611482a06407604611482a06407320611482a06407230611482a06407184521302a06407⟩
def d6q1 : Deck := ⟨6,180,0x84a0c7802a06407a12287406206407a420c7802a06407a12416a06206407a06127802a06407a42247082a06407892127082a06407892127802a06407a420c7082a0640784a0c7082a06407b21120d02a06407d20c40d02a06407a42247802a06407c8212620e20640790628630620640790614628620640784988484e2064078520a620e206407c82146286206407c0a18510c10c40fc82416286206407906286286206407a122870462064078a2146206216407a12417406206407c4524248490e007c0a287046206407951c01842a064079062c6206206407906287406206407a0624700590a8078a21462862064078a21263062064078b188448620640785188448e206407a060c7082a06407c918844862064078a144448c10c40fc0a54320620640795181248490e0078a1884486216407d0aa03102a0640795181490490e00782988484e20640768144448c10c40f8520a62062164078a18c44862064078b2126206206407c820a620e20640792124448c10c40f90924448c10c40f52124448c10c40fc06d04902a06407c8214620e206407c82416306206407c09d0230620640790614620e206407c0a287406206407c92907002a06407906126306206407c82126306206407c0a416a06206407d1092230490e007d21303102a06407c30c42c02a06407d08c42482a064079060a630620640790614630620640790612620e206407a41c22302a06407906126286206407831c21842a06407891c21842a0640764160304520c40fc821463062064078a1c12306206407c820a6306206407a420c700590a807951903206206407c82126286206407c2250604490e807c91c01842a06407851884846216407a0912304640c40f8a188484e206407c09c1230620640764124304520c40f62124304520c40f8a21463062064078a2126286206407d09884902a06407d08c41842a06407951902306206407a05c22302a06407a05c0230590a80789181250520c40f64122304520c40f61122304520c40fc0a2869062064078298c48462064078518a4846206407a058835062064078b18848462064078498a48462064079518844862064079058a4846206407849884846216407829884846216407c2221388490e007a0588250520c40f8a18a484620640785188448621640782988448621640768114304520c40f62114304520c40f58114304520c40f52114304520c40f4a114304520c40f450c12a0520c40fb4181490490e007c82146206216407951884846206407c51881842a06407a11d04286206407905a432062064078a1d0428620640764160290520c40fc82546206206407c8241620e206407c92817002a0640790628620e20640764148290520c40f952286206206407640c8290520c40fa51884486206407c08c1260640c40fc31303102a06407c1212488c20c40f640c1290520c40f488c1290520c40f8520a6306206407c08c1260680c40fc30c40d02a06407640c1288520c40f450c1288520c40fd1221248490e0079058c4846206407c921262062064078498c4846206407a5228620620640790588484e206407a52416206206407c920a620620640770128250520c40fd1221604490e007c0a416906206407c04d41842a06407c92127002a064074a0e0250520c40f460e0250520c40f8518c44862064078d1c01842a064078298c448620640784a0c700590a80785124448c10c40fc0524448c10c40f580c1250520c40f520c1250520c40f4a0c1250520c40f488c1250520c40f460c1250520c40f304a2250520c40fa06347002a064079520a620620640794221604490e807680941a0520c40f304941a0520c40f9058c4486206407c92416206206407488c1190520c40f⟩
def d6q2 : Deck := ⟨6,130,0xa5188484e2064078a2126306216407a5241620e2064078b212620621640789212780590a80795188484e20640790612630e206407c8212630621640784a0c780590a807951c21842a064079518c4846206407e0612580d00c40f8d1e02302a06407c82546306206407e0a41290520c40fa5228620e206407c21843a0520c40f952286306206407a5188448e206407951a432062064079062c62862064078298c4846216407a6148290520c40f8b1884846216407b0548290520c40fc8212630e2064078b188448e206407c8254620e206407c8214630e2064078a214630e206407c12a8540c20c40fc05c8290520c40f90628630e206407a0612780590a807c8241630e2064078b188484e206407a51884486216407b0628610520c40f95124388490e0079062c620e206407c4ac84902a064078520a630e206407c8214628621640795188448e206407c22d0490490e807c9212620e206407a420c708590a807c8212620e216407c92127082a064078298c448e206407c9188448e206407a8a54490490e007c818c448e2064078518c448e206407c924162862064078a18c448e206407c21a4304520c40f8518c48462164079060a630e206407d12a2230490e0078498c4846216407c09a4304520c40fc92126286206407a060c708590a807a8960304520c40f9520a63062064079518c4486206407c11a2304520c40f8b2126286206407c5181290520c40f84988484e21640782988484e216407c91c21842a064078518c44862164078518a4846216407d09243842a06407c2164304520c40f8a188484e2164078498a4846216407a05c2230590a80762122450921c40f60522450921c40f52122450921c40fc0568290520c40f48914320921c40fc0a547046206407c920a620e206407c46a2490490e007c820a630e20640785188484e216407a522862862064078298c484e206407a520a62062164078a188448e21640762122310921c40f60522310921c40f52122310921c40f48914310921c40f8498c484e206407d12a2604490e007a518a48462064079058c484e206407c0a546906206407d1221388490e0078298c4486216407e014c2a861064078b18a4846206407c9241620e206407c8294628620640760548290921c40f48914290921c40f95221604490e8079522a6086106407604c8290921c40fa06347082a06407c82546286206407952286286206407c920a6206216407c4524388490e007c9290700590a807c91c0230590a807c49243842a064079518a4846206407d1221230490e807c48e10d02a06407c92126206216407c0a546a06206407d1221604490e80778118250520c40f8d1c21842a06407⟩
def d7q0 : Deck := ⟨7,209,0x301608d02306106407c10c8290540a81901e5088581248490e007e0212490a81881901ec0611502286106407e0250490a81881901f40a81303102a06407e0228510941881901ea0621503102a06407c1288700540a81901f02a11903206206407a21c0290540a81901f80849412a06206407829c0450a81881901e909110a2a0620640784930310a81881901e0c490a82486206407889845408a1841901e84905904286206407e01242a0921881901e848a1904286206407c2181490921243801e418a1902306206407849824a08c1841901f80884c42a06206407906286410a1881901f20a41443802a06407e020c4c0a81881901e428c1c01502a06407c0a286408c1881901e84906284286206407a12418a1901881901e84905903206206407941242488c1243801e42700a41502a06407e02502a0921881901e849050a3206206407521224508a1841901f04a09c01502a0640783130310a81881901e418a1884486206407c0a848a0c81881901d22450d02286106407489143108a1841901e828c1c01502a0640798181540c40a81901f01a41882906206407d02a0310340a81901e5088524248490e007c22a0310340a81901e14829884846206407c8214829881881901e0c505242a06206407942214908c1243801d50488942286106407521222508a1841901d44488942286106407c8290608e01301901e84921824a06106407c0a41640c81881901f204510a2a06206407c0a416408c1881901e48609143406106407a1248608610c81901f0894124248490e00784941310a81881901f04700a41502a06407c22212488c1243801e418a10a2306206407942216048c1243801e848a10a3206206407909c0448a40a81901f0849092230490e007c2221604921243801e2160492230490e007c21812488c1243801e887010c1502a06407c06126088c1841901f01609142306106407c2250885811243801f04a22307002a06407c22504908c1243801e286410a3206206407c2250604921243801ec06808a18434064078a214621121881901ec0831482286106407c0582450611281901f0894181230490e007a1248609141841901f20906146206206407a09c0290540a81901e486092845061064078a214621211881901e84609141844a0640792212609281841901e0c504c42a062064078a212621211881901f08a80c42482a06407c8214621121881901e41851884846206407c820a621121881901d82540941842a06407d02a0310920a81901f0894181490490e00790590428c81881901d82510941842a06407c1288700920a81901e48609283406106407a4224700610a81901e418498848462064079060a621211881901f02a12418a0620640790628428c81881901e0a62121448620640790588485121881901e81891c01842a06407c22216048c1243801e418a1884846206407c0524310610a81901e5060524230490e007921823408c1841901f02a12413206206407c0a418a1901881901f0290628230620640794130428a81881901da0540921842a06407a420c700610a81901e48849824506106407a09c0430540a81901f02a12416406206407a41c0230610a81901e41851884486206407c8242621413801901e4884982340610640791121428a81881901da0510921842a0640760544248610a81901d81508921842a06407891c0230610a81901d81490921842a06407c2130310920a81901f20906126206206407a21c0248610a81901f804910a2a062064078c1c0430610a81901e48608d0184320640785188485121881901e84609141843206407c8241829881881901e2862121448620640770114248610a81901da0450921842a06407849c0230610a81901e42700a41842a0640785181310920a81901dc0430921842a064076050c248610a81901f20831143802a0640790628851881881901e828c1c02902a06407a42247008c0a81901d50310921842a064074c0c4248610a81901d14310921842a06407430c4248610a81901d81290921842a06407a09c0184540a81901e416410a2306206407c8242620e00a81901e286410a2306206407e00c12a0921881901e24849c01842a0640790628849881881901e81891c02302a0640768092184540a81901d84248611502a0640749092184540a81901d0c248611502a0640729092184540a81901f0894221248490e007c8290608e00c81901f20a4242608e006407a0612831c00a81901f0894221230490e007a11821844a0c81901f01608611283206407c0612609141841901e148298844862064078c1c0485120a81901d84320611482a06407604c8184520a81901d30320611482a0640784a0c700610a81901f08310920d02a0640790614829881881901e848498245061064077008c184520a81901d90230611482a064076048c184520a81901d44230611482a064074c08c184520a81901d14230611482a064072c08c184520a81901f801844c0d02a06407610611484c0a81901d81184521302a06407250611484c0a81901c611484c0d02a06407⟩
def d7q1 : Deck := ⟨7,399,0x360a048c1502a06407a0612831e00a81901f48310920d02a06407c0660681503043103f10a8181580d00c40fd22a0310340a81901f2090614628620640790628621123881901f60a04a41502a06407952286410a1881901f1149092230490e007906287408c1881901f448a188250620640790614621123881901e418a2146286206407a12418a1d01881901e5460524248490e007a2224511123043103e8289144448c10c40f8a214621123881901e418a2126306206407905e0230540a81901f01b21120d02a06407a8214609503043103ea084982540c10c40fa05e0230540a81901f04981a0250520c40f9062c621121881901f2085188448e206407c0ab0540c40a81901f828c1483102a06407a12417410a1881901f0895181248490e007c0648620d41881901f20a52416206206407c8241621123881901f01ac1243102a06407ac20a620621501901e94921884906206407c5188310610a81901eb0921813102a06407d0988310340a81901e307808c1502a06407905d04288c1881901e1482988484e206407c42816092c1841901e6061150488c10c40f906287410a1881901f02a12287046206407c8214829881885901e418a18c448620640793212620a11881901f208520a620e206407a8a50605241243801f01b42246206206407ac150490c40a81901eb0621211885406407a0a48491123043103e8490924448c10c40fc2254490921243801e5488581248490e007a520a621241881901f0860524388490e007c12c8608610c81901f20906126306206407c0a287408c1881901e24849e02302a06407a420c708610a81901e418c1e01502a064078520a621123881901e90891c21842a06407a42247088c0a81901e24849c21842a06407b2182184320b01901e6084950488c10c40fa0612831c20a81901ec8448610d02a06407a9188448621301901ed0621242846206407c0624620d41881901f88904c42c02a06407e8212310700a81901f24a41c01842a06407c2250490e21243801f424c0c42482a06407c06b0540c40a81901e848a144448c10c40fc0618610c11883103ed0621442846206407c0a18620c11903103f0285184304620c40f8a214621213881901f209060a6306206407c0a417408c1881901eb0605243102a0640790614829883881901f0498188250520c40fc0a287048c1881901ed089188284620640794181490e21243801e418a1a43206206407c22a2941811243801e546410a3206206407c82418498a1881901ed0621121842a06407c0ab0310610a81901e2884988484e206407c0a418a1d01881901f24a41c02302a06407c0ad0620a11881901f02951903206206407c2250605241243a01f02621243506206407d80c8290540a81901e90891e02302a06407c0614540c12903103eb0605503102a06407c22a2941241243801f0286184304640c40fc0684448c11883103f01a0912304620c40f906288518c1881901f42310610d02a0640793188284941881901f04a0541250520c40fac188540c40a81901eb0621243102a06407ac188304621501901e844a112304540c40fac150310610a81901e81621303506206407c0a548a0c81881901f21520c42c02a06407951242488c1243801ec089181250520c40f952286408c1881901e1254124304620c40f85128448c11903103e418a2126286206407a06247808c0a81901e546410a2306206407a06247088c0a81901e81891c0230590a80785150488c12483103e848a112304540c40fc2224604941483103ea4621211884c06407d0988310610a81901f02951902306206407c91c0230610a81901f04a0522250520c40fa0a24448c11503103e288498a4846206407d12212488c1243801f48a81303102a06407a51884c0621301901f42a80c42482a064079060a631211881901e418518a484620640790612621213881901eb0604c41842a0640790612629211881901ea294124230490e007c22c0488941483103f08a0522250520c40fc22504908c1243a01f04b0141250520c40fc12c0488941483103e24621303506206407c4988310610a81901f2090612620e206407a0660488941483103f0888524388490e007c06c8184340a81901f0898122250520c40fac188310610a81901eb0921503102a06407a0588510941483103e8162141250520c40f90588485123881901e48620d4284620640790628629211881901e94921884c06206407a12287050a1881901e28851884846216407c06b0310610a81901e4862130350620640789188488941483103eb0921883102a06407b0218504941483103e81951c01842a064079062c621211881901e1862122250520c40f8a212631211881901ea4829881885406407b0224504941483103e81831c21842a06407c21a0504941483103f0468141250520c40fb41814908c1243801e949062862062064078a214629211881901f20851884486216407861a0504941483103ec062141250520c40fb0188488941483103e8162122250520c40f95228621121881901e4182988484e206407c0a548a08c1881901e6062122250520c40f8a214621121885901f0290628690620640790628849883881901e2c62121448620640782988485123881901e54621214486206407a0624708610a81901f24849c01842a06407951c0230610a81901f02a12417406206407c920a621121881901d8858114304520c40fa520a620a11881901e28621214486216407885243888c1243801f01a51881884c06407952216048c1243801e5488524248490e00768148450c11483103f02620d42846206407c22a2605241243801e2c849884846206407c8254829881881901f24a05c01842a06407a0928448c11903103e14829884846216407c8241829883881901e5088524230490e807a0912304621503103e28448c1288540c40fa5228621121881901e94905884486206407c8294621121881901f02490c1260620c40f89188510941483103e418a188484e206407a0912304a81503103f24a05c02302a0640790912304a81503103d60450c12a0520c40fb4188490610a81901f60a05821502a06407a12287410a1881901f02a12416a06206407849e0230540a81901f028a1883506206407c8241851883881901f40ac1881884c0640790628851883881901e2862154284620640782988550a11881901e548a188484620640798190320a41483103d90580c8290520c40fa5188485121881901e4888984380520c40fa41c2230610a81901e127088c1842a06407891c2230610a81901d90580c1290520c40fc32a04c0c40a81901e288518c4846206407c4988490c40a81901ec051122250520c40f8a184448c11503103e8151122250520c40f951812488c1243801e82931882506206407a05c2230610a81901e81849c0230590a807c1181488941483103f0895092230490e00789181488941483103d90488c1290520c40f62122304a41483103d48488c1290520c40f51122304a41483103e418520a6306206407b2182184540b01901f0c310920d02a06407a8150304921883103d90580c1288520c40fc4988310340a81901e148298c4846206407c0924304981a03103f0ca80c40d02a0640785150304921883103f0850522250520c40fc1141488941483103f0894221388490e007a0624620941483103e2450522250520c40f94221604e21243801d88450c1288520c40f58114304a21483103d28450c1288520c40f90612631211881901f08981a0250520c40fa5241621211881901ed0829884906206407ac20a620621301901e0c6c1483102a06407d120a620a11881901f4488581248490e007a5228621211881901e287410a2306206407c22d04908c1243801ec8608b01842c06407c2254884921243801e418518c44862064079058c485121881901f24906126206206407ac188450620b01901f2082988448e206407c06d0621120a81901e948a1882846206407b4228621301881901e287050a2306206407941813888c1243801f0894221230490e807a5241829881881901f0894221604490e80768148304941483103e948a1884c06206407c06d0620a11881901e4885124448c10c40fc0512304a81903103f249060a620620640790912304a81903103e288518c4486206407c8214631121881901f208298c4486206407a1128448c11883103e8249112304540c40fa1124448c11503103e2863121448620640793212620941881901ea4620c11884c0640785188485121885901e84448c1188540c40fc1281620941483103f04a0582250520c40f8520a621121885901d88488c1250520c40f52122304941483103d44488c1250520c40fd12216048c1243801e818d1c01842a0640789218504941483103e2160524388490e0079520a621121881901e0a62121448621640758118304941483103d22460c1250520c40f9062c849881881901d22304a8250520c40fc8612830c40a81901e148298c4486206407e00cc184340a81901f02304981a0520c40fc0614491123043103d60304a2250520c40f4a0c1288941483103d24304a2250520c40f460c1288941483103e28448c1188540c40f9520a621211881901ed088581490490e007905a4428c81881901e818d1c02302a06407a520a621121881901f0230498190520c40fc0618491123043103da0304941a0520c40f488c1250681483103cc1288941a0520c40fc06d0621240a81901f01b418849062064078d1c0230610a81901e0a6312144862064078518c485121881901e8184a0c700590a807a0618620941483103e24448c1188540c40f64122304641483103d88488c1190520c40f488c12a0641483103cc128894190520c40f⟩

theorem cert0q0 : Cert 0 0 d0q0 := by
  intro F eq _ _ _
  have h : F = ∅ := card_eq_zero.mp eq
  subst F
  refine ⟨Equiv.refl _,?_,?_,0,by decide,?_⟩
  · simp
  · simp
  · simp [d0q0,rows,fam,relabel]
def w1q0 : List ℕ := [0x1f708a4fc0020a587dfc002b601cdfc008940b49fc0020c0ff1fc002b7b941fc00895c2bdfc002c6be78fc008a4c7f4fc0092586f0fc0020c3665bc002b7dfb5bc00895e931bc002c6e4ecbc008a4ee68bc00925ad64bc002c82e83bc008a637ffbc00926f6fbbc00931b190bc0020c39b17c002b7e3017c00895ec7d7c002c6e8387c008a4f1b47c00925b0b07c002c831cf7c008a63b4b7c00926fa477c00931b4dc7c002c84d46bc008a656c2bc0092715bebc00931d053bc00932ac0dbc0020c39f7cc002b7e347cc00895ecc3cc002c6e87ecc008a4f1facc00925b0f6cc002c83215cc008a63b91cc00926fa8dcc00931b522cc002c84d8d0c008a657090c0092716050c00931d09a0c00932ac540c002c84fbf8c008a6593b8c0092718378c00931d2cc8c00932ae868c00932bf014c0020c39fd6c002b7e34d6c00895ecc96c002c6e8846c008a4f2006c00925b0fc6c002c8321b6c008a63b976c00926fa936c00931b5286c002c84d92ac008a6570eac00927160aac00931d09fac00932ac59ac002c84fc52c008a659412c00927183d2c00931d2d22c00932ae8c2c00932bf06ec002c84fef5c008a6596b5c0092718675c00931d2fc5c00932aeb65c00932bf311c00932c04a5c0020c39fdd8002b7e34dd800895ecc9d8002c6e884d8008a4f200d800925b0fcd8002c8321bd8008a63b97d800926fa93d800931b528d8002c84d9318008a6570f1800927160b1800931d0a01800932ac5a18002c84fc598008a659419800927183d9800931d2d29800932ae8c9800932bf0758002c84fefc8008a6596bc8009271867c800931d2fcc800932aeb6c800932bf318800932c04ac8002c84ff298008a6596e9800927186a9800931d2ff9800932aeb99800932bf345800932c04d9800932c05ba800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv1q0 : Expands d0q0 d1q0 ar3 :=
  allMoves_ok _ _ _ w1q0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert1q0 : Cert 1 0 d1q0 :=
  advance (by decide) cert0q0 complete3 mv1q0
def w1q1 : List ℕ := [0x2fd8f2218002ff7d849800310a80c98003a6dc3298008ae520a98002ffa9769800310d3fe98003a7082498008ae7dfc9800312548418003a888aa18008affe8218003b5689018008bcde681800928283a18002ffad4ef800310d7d6f8003a70bfcf8008ae81d4f800312585c78003a88c8278008b0025a78003b56c6878008bce24078009282c1278003127951f8003a8ad77f8008b0234ff8003b58d5df8008bd0335f8009284d07f8003b6a00678008be15de78009295fb07800931f4f478002ffada35800310d82b58003a70c5158008ae8229580031258b0d8003a88cd6d8008b002aed8003b56cbcd8008bce294d8009282c66d80031279a658003a8adcc58008b023a458003b58db258008bd038a58009284d5c58003b6a05ad8008be1632d8009296004d800931f548d8003127c6578003a8b08b78008b0266378003b5907178008bd06497800928501b78003b6a319f8008be18f1f80092962c3f800931f807f8003b6b912f8008be2eeaf80092978bcf8009320e00f800932b2cc78002ffadaa6000310d83260003a70c5860008ae8230600031258b7e0003a88cdde0008b002b5e0003b56cc3e0008bce29be0009282c6de00031279ad60003a8add360008b023ab60003b58db960008bd039160009284d6360003b6a061e0008be1639e000929600be000931f54fe0003127c6c80003a8b09280008b0266a80003b5907880008bd06508000928502280003b6a32100008be18f9000092962cb0000931f80f00003b6b91a00008be2ef2000092978c400009320e080000932b2d380003127ca4c0003a8b0cac0008b026a2c0003b590b0c0008bd0688c000928505ac0003b6a35940008be1931400092963034000931f84740003b6b95240008be2f2a400092978fc40009320e404000932b30bc0003b6baf820008be30d020009297aa220009320fe62000932b4b1a000932bfae20002ffadaaf000310d832f0003a70c58f0008ae8230f00031258b870003a88cde70008b002b670003b56cc470008bce29c70009282c6e700031279adf0003a8add3f0008b023abf0003b58db9f0008bd0391f0009284d63f0003b6a06270008be163a7000929600c7000931f55070003127c6d10003a8b09310008b0266b10003b5907910008bd06511000928502310003b6a32190008be18f9900092962cb9000931f80f90003b6b91a90008be2ef2900092978c490009320e089000932b2d410003127ca550003a8b0cb50008b026a350003b590b150008bd06895000928505b50003b6a359d0008be1931d0009296303d000931f847d0003b6b952d0008be2f2ad00092978fcd0009320e40d000932b30c50003b6baf8b0008be30d0b0009297aa2b0009320fe6b000932b4b23000932bfaeb0003127ca988003a8b0cf88008b026a788003b590b588008bd068d8800928505f88003b6a35e08008be1936080092963080800931f84c08003b6b95708008be2f2f0800929790108009320e450800932b31088003b6bafce8008be30d4e8009297aa6e8009320feae800932b4b66800932bfb2e8003b6bb1908008be30f108009297ac3080093210070800932b4d28800932bfcf0800932c05ba800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv1q1 : Expands d0q0 d1q1 ar4 :=
  allMoves_ok _ _ _ w1q1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert1q1 : Cert 1 1 d1q1 :=
  advance (by decide) cert0q0 complete4 mv1q1
def w2q0 : List ℕ := [0x1f708a4fc0120a587dfc012b601cdfc018940b49fc0120c0ff1fc012b7b941fc01895c2bdfc012c6be78fc018a4c7f4fc0192586f0fc0120c3665bc012b7dfb5bc01895e931bc012c6e4ecbc018a4ee68bc01925ad64bc012c82e83bc018a637ffbc01926f6fbbc01931b190bc0120c39b17c012b7e3017c01895ec7d7c012c6e8387c018a4f1b47c01925b0b07c012c831cf7c018a63b4b7c01926fa477c01931b4dc7c012c84d46bc018a656c2bc0192715bebc01931d053bc01932ac0dbc0120c39f7cc002b7e347cc00895ecc3cc002c6e87ecc008a4f1facc00925b0f6cc002c83215cc008a63b91cc00926fa8dcc00931b522cc002c84d8d0c008a657090c0092716050c00931d09a0c00932ac540c002c84fbf8c008a6593b8c0092718378c00931d2cc8c00932ae868c00932bf014c0020c39fd6c002b7e34d6c00895ecc96c002c6e8846c008a4f2006c00925b0fc6c002c8321b6c008a63b976c00926fa936c00931b5286c002c84d92ac008a6570eac00927160aac00931d09fac00932ac59ac002c84fc52c008a659412c00927183d2c00931d2d22c00932ae8c2c00932bf06ec0020c39fdd8002b7e34dd800895ecc9d8002c6e884d8008a4f200d800925b0fcd8002c8321bd8008a63b97d800926fa93d800931b528d8002c84d9318008a6570f1800927160b1800931d0a01800932ac5a18002c84fc598008a659419800927183d9800931d2d29800932ae8c9800932bf075800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv2q0 : Expands d1q0 d2q0 ar3 :=
  allMoves_ok _ _ _ w2q0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert2q0 : Cert 2 0 d2q0 :=
  advance (by decide) cert1q0 complete3 mv2q0
def w2q1 : List ℕ := [0x6199c88e801624571de80167a2bc5e8018fde6b1e80162532d7e80167b077fe8018fec26be8016817772e801905325ee8019301cb2e8016254352a80167b17faa8018fed2e6a80168187eda80190542d9a8019302d2da801681f5caa801905b0b6a8019309b0aa801932c05ba80151f01b2040058a4b8404008e49a140400592e0c804008ed2f58040092d8ed60400593859384008edd423840092e33a184009327e438400593909004008eddf20040092e3e9e040093289400400932c02e840051f01dc340058a4bae34008e49a3e3400592e0f234008ed2f82340092d8f00340059385bdb4008edd44db40092e33cbb4009327e6db40059390ba34008eddf4a340092e3ec83400932896a3400932c058b40051f01df040058a4bb104008e49a410400592e0f504008ed2f85040092d8f03040059385c084008edd450840092e33ce84009327e70840059390bd04008eddf4d040092e3ecb0400932896d0400932c05b840051f01df280058a4bb128008e49a412800592e0f528008ed2f85280092d8f03280059385c0a8008edd450a80092e33cea8009327e70a80059390bd28008eddf4d280092e3ecb2800932896d2800932c05ba800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv2q1 : Expands d1q1 d2q1 ar3 :=
  allMoves_ok _ _ _ w2q1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert2q1 : Cert 2 1 d2q1 :=
  advance (by decide) cert1q1 complete3 mv2q1
def w2q2 : List ℕ := [0x2fd8f2218012ff7d849801310a80c98013a6dc3298018ae520a98012ffa9769801310d3fe98013a7082498018ae7dfc9801312548418013a888aa18018affe8218013b5689018018bcde681801928283a18012ffad4ef800310d7d6f8003a70bfcf8008ae81d4f800312585c78003a88c8278008b0025a78003b56c6878008bce24078009282c1278003127951f8003a8ad77f8008b0234ff8003b58d5df8008bd0335f8009284d07f8003b6a00678008be15de78009295fb07800931f4f478002ffada35800310d82b58003a70c5158008ae8229580031258b0d8003a88cd6d8008b002aed8003b56cbcd8008bce294d8009282c66d80031279a658003a8adcc58008b023a458003b58db258008bd038a58009284d5c58003b6a05ad8008be1632d8009296004d800931f548d8002ffadaa6000310d83260003a70c5860008ae8230600031258b7e0003a88cdde0008b002b5e0003b56cc3e0008bce29be0009282c6de00031279ad60003a8add360008b023ab60003b58db960008bd039160009284d6360003b6a061e0008be1639e000929600be000931f54fe0002ffadaaf000310d832f0003a70c58f0008ae8230f00031258b870003a88cde70008b002b670003b56cc470008bce29c70009282c6e700031279adf0003a8add3f0008b023abf0003b58db9f0008bd0391f0009284d63f0003b6a06270008be163a7000929600c7000931f5507000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv2q2 : Expands d1q1 d2q2 ar4 :=
  allMoves_ok _ _ _ w2q2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert2q2 : Cert 2 2 d2q2 :=
  advance (by decide) cert1q1 complete4 mv2q2
def w3q0 : List ℕ := [0x7223e65d80372ad3a9d80376b3327d8039185a6fd80372b7875580376bd7f35803918ff3b58037702295580391d49dd5803932bf075803418bb80ec024997a7cec028ca5cb0ec024a43511ec028d51745ec0292aebedec024a510cbec028d5f2ffec0292bc7a7ec02932379aec02418bc9a2c024997b962c028ca5dca2c024a4362b2c028d5185f2c0292aed072c024a511e52c028d5f4192c0292bc8c12c0293238b42c02418bf4f74024997e4b74028ca607f74024a438e074028d51b14740292aefbc74024a5149a74028d5f6ce740292bcb7674029323b6974022c84ce2e4008a6565ee400927155ae400931cfefe400932aba9e4002c84f1564008a658916400927178d6400931d2226400932addc6400418bf5244024997e4e44028ca608244024a438e344028d51b17440292aefbf44024a5149d44028d5f6d1440292bcb7944029323b6c44022c84ce884008a65664840092715608400931cff58400932abaf84002c84f1b04008a65897040092717930400931d2280400932ade2040020c38a988012b7e1f98801895eb7588012c6e73088018a4f0ac8801925afa888012c830c788018a63a438801926f93f8801931b3d48801,0x1f6f457100420a443010042b5ed801004893f6fc100420c0df1d4032b7b741d403895c0bdd4032c6bc78d4038a4c5f4d40392584f0d40320c23ead4032b7cd3ad403895d6b6d4032c6d271d4038a4dbedd4039259ae9d40320c2590b4032b7cee0b403895d85cb4032c6d417b4038a4dd93b4039259c8fb40320c39f7cc032b7e347cc03895ecc3cc032c6e87ecc038a4f1facc03925b0f6cc032c82aa574028a634217402926f31d7402931adb274022c8409e74028a64a1a740292709167402931c3ab74022c8424454028a64bc054029270abc5402931c551540220c39fd6c032b7e34d6c03895ecc96c032c6e8846c038a4f2006c03925b0fc6c032c82aac7c028a634287c02926f3247c02931adb97c022c840a57c028a64a217c02927091d7c02931c3b27c022c8424b5c028a64bc75c029270ac35c02931c5585c0220c39fdd8032b7e34dd803895ecc9d8032c6e884d8038a4f200d803925b0fcd8032c82aad0c028a634290c02926f3250c02931adba0c022c840a60c028a64a220c02927091e0c02931c3b30c022c8424bec028a64bc7ec029270ac3ec02931c558ec02]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv3q0 : Expands d2q0 d3q0 ar3 :=
  allMoves_ok _ _ _ w3q0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert3q0 : Cert 3 0 d3q0 :=
  advance (by decide) cert2q0 complete3 mv3q0
def w3q1 : List ℕ := [0x82ad270a8048314263a80485c2cb7a804932c05ba80472b744b680376bd3c96803918fb1168037701e6b680391d45b36803932badd680372b79c9a80376bd947a803919008fa80377023e9a80391d4b31a803932c05ba80351f01b2040258a4b8404028e49a140402592e0c804028ed2f58040292d8ed60402593859384008edd423840092e33a184009327e438400593909004008eddf20040092e3e9e04009328940040051f01dc340258a4bae34028e49a3e3402592e0f234028ed2f82340292d8f00340259385bdb4008edd44db40092e33cbb4009327e6db40059390ba34008eddf4a340092e3ec83400932896a340051f01df040258a4bb104028e49a410402592e0f504028ed2f85040292d8f03040259385c084008edd450840092e33ce84009327e70840059390bd04008eddf4d040092e3ecb0400932896d040051f01df280158a4bb128018e49a412801592e0f528018ed2f85280192d8f032801,0x6199c88e806624571de80567a2bc5e8058fde6b1e80562532d7e80567b077fe8058fec26be8056254352a80567b17faa8058fed2e6a80551f01b2040458a4b8404048e49a140404592e0c804038ed2f58040392d8ed60403593859384038edd423840392e33a18403593909004038eddf20040392e3e9e040351f01dc340458a4bae34048e49a3e3404592e0f234038ed2f82340392d8f00340359385bdb4038edd44db40392e33cbb40359390ba34038eddf4a340392e3ec8340351f01df040458a4bb104048e49a410404592e0f504038ed2f85040392d8f03040359385c084038edd450840392e33ce840359390bd04038eddf4d040392e3ecb040351f01df280458a4bb128048e49a412804592e0f528038ed2f85280392d8f03280359385c0a8038edd450a80392e33cea80359390bd28038eddf4d280392e3ecb2803]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv3q1 : Expands d2q1 d3q1 ar3 :=
  allMoves_ok _ _ _ w3q1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert3q1 : Cert 3 1 d3q1 :=
  advance (by decide) cert2q1 complete3 mv3q1
def w3q2 : List ℕ := [0x931f550700583003fd300485aee51300493181f5300483071da300485b5c2e3004931efd230048307758700485b61ac7004931f55070048314246200485c2c9a2004932c03e200476ee565a80291c0cada80293181d7a80276f5342a80291c7a8aa802931efb4a80276f58c0e80291c8008e802931f532e8028314262400485c2cb64004932c05a400476ee581c80291c0cc9c80293181f3c80276f535ec80291c7aa6c802931efd0c80276f58dd080291c80250802931f54f08028314263a80485c2cb7a804932c05ba80476ee583300291c0ccb300293181f5300276f5360300291c7aa83002931efd2300276f58de700291c80267002931f55070028307758700385b61ac7003931f5507003,0x5083a5e900150eaa51900150f182e900150f1dacd00151f01b2040157f6fa470008d9be347000585df9770008e02e2770005864d7470008e09c04700058652f2b0008e0a182b00051f01dc340157f6fdcb0008d9be6cb000585dfcfb0008e02e5fb0005864dacb0008e09c3cb000586532af0008e0a1baf00051f01df040157f6fe0e8008d9be70e800585dfd3e8008e02e63e8005864db0e8008e09c40e800586532f28008e0a1bf280051f01df280157f6fe130008d9be713000585dfd430008e02e6430005864db130008e09c413000586532f70008e0a1bf7000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv3q2 : Expands d2q2 d3q2 ar3 :=
  allMoves_ok _ _ _ w3q2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert3q2 : Cert 3 2 d3q2 :=
  advance (by decide) cert2q2 complete3 mv3q2
def wseg4q0end4 : List ℕ := [0x82abff704048312fea040485c1a3e0404932ade2040472b6750040376bc6ce0403918ee1604037701170040391d38b80403932ade2040372b724ccc0376bd1cacc03918f912cc037701c6ccc0391d43b4cc03932b8decc03593717400018edc004000192e1f8200019326a24000162524a7240567af94f24058feb43b240568169422405905242e24059300e82240572b744b440376bd3c94403918fb1144037701e6b440391d45b34403932badd4403593736300018edc1f3000192e217100019326c1300015938edad0018eddd6ad00192e3ce8d001932878ad001932a002f4002c844189c028a64d949c029270c909c02931c7259c026252686ac0567afb2eac058feb61aac056816b21ac05905260dac059301061ac052c8414194028a64abd940292709b99402931c44e940262541fe580567b16a658058fed192580568186995805905418558059302bd958052c830c788028a63a438802926f93f8802931b3d48802,0x931b3d4880882ffeee080785ae94208079317ce6080783035dc880785b20308807931b3d48807830ba3f280785ba49328079323837280776edfe7680591c072f68059317c59680576f16d5e80591c3e1de805931b347e805830bacbc80785ba51fc80793238c3c80776ee074080591c07bc08059317ce6080576f1762880591c3eaa8805931b3d48805830bd73000785ba7c700079323b6b000776ee1c6f00591c090ef0059317e38f00576f18b5700591c3ffd7005931b52770057702207500591d494f5005932be7950059317c580002931b34680027702293f00591d49dbf005932bf05f0059317ce4a002931b3d32002830bd74680785ba7c868079323b6c680776ee1c8580591c091058059317e3a580576f18b6d80591c3ffed805931b528d8057702208b80591d4950b805932be7ab8059317c596802931b347e8027702295580591d49dd5805932bf0758059317ce60802931b3d4880220b2d76b8062b6d6c6b806894e042b806,0x9323b6c440c6237c41ac0b67950e9ac0b8fd0bd5ac0b623b3302c0b67987d82c0b8fd42c42c0b6254171b80b67b1619b80b8fed105b80b2c696337c098a49faf7c099255eab7c092c771ed7c098a57b697c099263a657c0962541fe580b67b16a6580b8fed192580b2c698f29c098a4a26e9c09925616a9c092c774ac9c098a57e289c099263d249c094183a60100a498f95c100a8c9db90100a4a42d5730038d50f8b300392ae43330034a49b3430038d57d68300392b521030034a5251534038d60749340392bdbf134039318e22480193269dc48014a5262e74038d60862740392bdd0a74039319054c8019326c0ec8014183a630407498f95f04078c9db9304072c80a8e6c058a6140a6c05926d3066c052c80dda2c058a617562c05926d6522c05418bf5268074997e4e68078ca608268072c6e884d8058a4f200d805925b0fcd8052c8321bd8058a63b97d805926fa93d805,0x1f5b8fa640d1fe4e3e640d1fef309e40d418bb80ec0c2b75954a40b89562d0a40b2c213e9a40b8a01d65a40b2c2efa3a40b8a0f91fa40b418bc9a2c0c2b75b87240b8956503240b2c2161c240b8a01f98240b2c2f1d6240b8a0fb52240b418bf4f740c2b75e588c0b89567d48c0b2c218ed8c0b8a022698c0b2c2f4a78c0b8a0fe238c0b2c84ce2e4048a6565ee404927155ae403931cfefe403932aba9e4032c84f1564048a658916404927178d6403931d2226403932addc6403418bf52440c2b75e5e2c0b89567da2c0b2c218f32c0b8a0226f2c0b2c2f4ad2c0b8a0fe292c0b2c84ce884048a65664840492715608403931cff58403932abaf84032c84f1b04048a65897040492717930403931d2280403932ade2040320c38a988082b7e1f98807895eb7588072c6e73088078a4f0ac88072c830c788078a63a438807]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg4q0end4 : Prefix d3q0 d4q0 ar3 4 :=
  pushBatch wseg4q0end4 (beforeZero _ _ _) (by decide +kernel)
def wseg4q0end5 : List ℕ := [0x1e720f48c0c23cf59c8c0c243658f8c0c1e73c6bcc0c23d1113cc0c2438106cc0c1e73e9e4c0c23d13464c0c24383394c0c1e75313740c23d27bb740c24397ae740c2c82aa5740c86c0f019c0a8c1e3a99c0a8c8539c9c0a2c8409e740c86c2a78dc0a8c1ff20dc0a8c86f13dc0a2c84244540c86c2cab5c0a8c201535c0a8c871465c0a1e7531a7c0c23d27c27c0c24397b57c0c2c82aac7c0c86c0f0a0c0a8c1e3b20c0a8c853a50c0a2c840a57c0c86c2a814c0a8c1ff294c0a8c86f1c4c0a2c8424b5c0c86c2cb3cc0a8c2015bcc0a8c8714ecc0a1e7531b0c0c23d27c30c0c24397b60c0c2c82aad0c0c86c0f0ac00a8c1e3b2c00a8c853a5c00a2c840a60c0c86c2a82000a8c1ff2a000a8c86f1d000a2c8424bec0c86c2cb4800a8c2015c800a8c8714f800a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg4q0end5 : Prefix d3q0 d4q0 ar3 5 :=
  pushBatch wseg4q0end5 seg4q0end4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv4q0 : Expands d3q0 d4q0 ar3 := seg4q0end5
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert4q0 : Cert 4 0 d4q0 :=
  advance (by decide) cert3q0 complete3 mv4q0
def wseg4q1end5 : List ℕ := [0x932896d04088310b75040785bf5c90407932896d04078314263a80785c2cb7a807932c05ba80776fecfb040491d14430404932896d04048310b75040685bf5c90406932896d04068310b66f40585bf5baf405932895ef4056814b631802905064f180292ff0a31802681f02ee002905ab1ae002930956ee0029324754e00059359a160018eda831600192e07af60018310b75040585bf5c90405932896d04056814b7f3802905066b380292ff0bf3802681f04b0002905ab370002930958b0002932477f100059359cb90018eda85b900192e07d9900172ad4fe040976b347c04099185bc4040959385c084038edd450840392e33ce840372b79c9a80976bd947a809919008fa809592e0f528038ed2f85280392d8f032803,0x92b69b2280d92d8f03280d932badd680d854d08fe80a92b6433e80a856f5e0e80a92d8984e80a932c05ba80d854d60e280a92b69b2280a856fb5f280a92d8f03280a92d8ee5a00c854d5f0a00992b6994a009856fb41a00992d8ee5a00985c271be009932babfe00992b6416600392d8967600385c2c9a2009932c03e200992b6994a00392d8ee5a00392d8f01c00c854d60cc00992b69b0c009856fb5dc00992d8f01c00985c27380009932badc000992b6432800392d8983800385c2cb64009932c05a400992b69b0c00392d8f01c00392d8f03280c854d60e280992b69b22809856fb5f280992d8f03280985c27396809932badd680992b6433e80392d8984e80385c2cb7a809932c05ba80992b69b2280392d8f032803519d086a80b,0x92b69b2041092d8f030410932badd6810854d08fc40e92b6433c40e856f5e0c40e92d8984c40e932c05ba810854d60e040e92b69b2040e856fb5f040e92d8f03040e519d059600f589d828a0058e426b8a00558e22caa0058e8715aa005593859384058edd423840592b9af5200292fe5972002593909004058eddf20040592ba5f1a00292ff093a002519d083900f589d852d0058e426e2d00558e22f4d0058e87184d00559385bdb4058edd44db40592b9b1f500292fe5c1500259390ba34058eddf4a340592ba61bd00292ff0bdd002519d086840c590e79604098eb36260409590fd8f04098eb4c1f040951f01df280c58a4bb128098e49a412809592e0f528098ed2f852809,0x9309b0aa814932c05ba81472b744b681376bd3c96811918fb1168117701e6b681191d45b3681172b79c9a81272b79ac201058a4b84040e8e49a14040e592e0c8040e8ed2f58040e681f02ee007905ab1ae00792e33a184049327e438404593909004068eddf20040672b79c8401058a4bae340e8e49a3e340e592e0f2340e8ed2f82340e681f04b0007905ab37000792e33cbb4049327e6db40459390ba34068eddf4a340672b79c9a81058a4bb1040e8e49a41040e592e0f5040e8ed2f85040e681f04c6807905ab38680792e33ce84049327e70840459390bd04068eddf4d040672b79c9a80d58a4bb1280a8e49a41280a592e0f5280a8ed2f85280a,0x72b744b681476bd3c968147701e6b681472b79c9a81476bd947a81477023e9a81451f01b2041058a4b840410592e0c80410593859384088edd423840792e33a184079327e438407593909004088eddf20040792e3e9e04079328940040751f01dc341058a4bae3410592e0f2341059385bdb4088edd44db40792e33cbb4079327e6db40759390ba34088eddf4a340792e3ec83407932896a340751f01df041058a4bb10410592e0f5041059385c084088edd450840792e33ce84079327e70840759390bd04088eddf4d040792e3ecb0407932896d040751f01df280d58a4bb1280d592e0f5280d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg4q1end5 : Prefix d3q1 d4q1 ar3 5 :=
  pushBatch wseg4q1end5 (beforeZero _ _ _) (by decide +kernel)
def wseg4q1end7 : List ℕ := [0x60a60636815660350b681560b3c1d681566110c5681551a8021841455adf9f8414592e0c804148d3389d8411913981b8411593859384148d3dd6904119143ce7041155fa31b041251a804bb41455adfc9b414592e0f234148d338c7b4119139845b41159385bdb4148d3dd9334119143d11341155fa345341251a804e841455adfcc8414592e0f504148d338ca84119139848841159385c084148d3dd9604119143d14041155fa348041251a804ea81455adfcca814592e0f528148d338caa8119139848a81159385c0a8148d3dd9628119143d14281155fa3482812,0x4704c5a84136f40746841371ef19a8413471281484136f4e300841371fcd548413471388f44136f4f37b441371fddcf44134704c84b4136f40770b41371ef1c4b413471283eb4136f4e32ab41371fcd7eb41347138b974136f4f3a5741371fddf974134704c8784136f40773841371ef1c78413471284184136f4e32d841371fcd81841347138bc44136f4f3a8441371fddfc44134704c87a8136f40773a81371ef1c7a8134712841a8136f4e32da81371fcd81a81347138bc68136f4f3a8681371fddfc6813]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg4q1end7 : Prefix d3q1 d4q1 ar3 7 :=
  pushBatch wseg4q1end7 seg4q1end5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv4q1 : Expands d3q1 d4q1 ar3 := seg4q1end7
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert4q1 : Cert 4 1 d4q1 :=
  advance (by decide) cert3q1 complete3 mv4q1
def wseg4q2end6 : List ℕ := [0x5b614984c015e0feec4c015e3243d4c014afe48ba8034f04409a8034f48eaba803681f02ee0018697eea10008a9de6810008ae290a10004f4cb1868024afe4d1f8034f0444ff8034f48ef1f803681f04b00018697f1440008a9de9240008ae293440004f4cb5eb8024afe4d798034f0445598034f48ef79803681f04c68018697f1710008a9de9510008ae293710004f4cb64580251f01df280258a4bb12802592e0f52802,0x593859384018edd423840192e33a184019327e438401593909004018eddf20040192e3e9e04019328940040159385bdb4018edd44db40192e33cbb4019327e6db40159390ba34018eddf4a340192e3ec83401932896a340159385c084018edd450840192e33ce84019327e70840159390bd04018eddf4d040192e3ecb0401932896d0401,0x931f550700b931be61f00a85b2abdf008931be61f008931f550700a85b61ac7008931f5507008931f5507009932c04d980a85c2ca99808932c04d980876ee565a80691c0cada80693181d7a80476f5342a80691c7a8aa806931efb4a80476f58c0e80591c8008e805932c05ba80a85c2cb7a808932c05ba80876ee581c80691c0cc9c80693181f3c80476f535ec80691c7aa6c806931efd0c80476f58dd080591c80250805932c05ba80976fb08e680591cd7d668057701e6b680591d45b368058307758700c85b61ac7007931f5507007,0x91c0ccb300d93181f5300d91c7aa8300d931efd2300d91c8026700d931f550700d91d4b14200d932c03e200d93181d7a80c91c0cada80793181d7a807931efb4a80c91c7a8aa807931efb4a807931f532e80c91c8008e807931f532e80791d4b30400d932c05a400d93181f3c80c91c0cc9c80793181f3c807931efd0c80c91c7aa6c807931efd0c807931f54f080c91c80250807931f54f080791d4b31a80d932c05ba80d93181f5300c91c0ccb300793181f53007931efd2300c91c7aa83007931efd23007931f550700c91c80267007931f5507007,0x83003fd300f85aee51300f83071da300f85b5c2e300f8307758700f85b61ac700f8314246200e85c2c9a200e76fb070e00a91cd7b8e0089324ce2e0087701e4de00a91d4595e008932babfe00877023cc200a91d4b142008932c03e20088314262400e85c2cb6400e76fb08d000a91cd7d500089324cff00087701e6a000a91d45b20008932badc000877023e8400a91d4b304008932c05a400876fb08e68097701e6b680977023e9a8098314263a80d85c2cb7a80d,0x76ee565a80b91c0cada80b93181d7a80b76f5342a80b91c7a8aa80b931efb4a80b76f58c0e80b91c8008e80b931f532e80b76ee581c80b91c0cc9c80b93181f3c80b76f535ec80b91c7aa6c80b931efd0c80b76f58dd080b91c8025080b931f54f080b76ee583300b91c0ccb300b93181f5300b76f5360300b91c7aa8300b931efd2300b76f58de700b91c8026700b931f550700b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg4q2end6 : Prefix d3q2 d4q2 ar3 6 :=
  pushBatch wseg4q2end6 (beforeZero _ _ _) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv4q2 : Expands d3q2 d4q2 ar3 := seg4q2end6
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert4q2 : Cert 4 2 d4q2 :=
  advance (by decide) cert3q2 complete3 mv4q2
def wseg5q0end4 : List ℕ := [0x82ab217f400831220af40085c0c5ef400932a002f40062516c4fc0f67aeb6cfc0f8fea658fc0f6815b5ffc0f905164bfc0f930009ffc0f6251c43a80f67af0eba80f8feabd7a80f68160dea80f9051bcaa80f930061ea80f6251df0900f67af298900f8fead84900f681628b900f9051d77900f93007cb900f6251db6e80f67af25ee80f8fead4ae80f6816251e80f9051d3de80f9300791e80f2c83d6208018a646de080192705da0801931c06f0801625207a400f67af522400f8feb00e400f6816515400f9052001400f9300a55400f2c83aa720018a644232001927031f2001931bdb420016254170500f67b1618500f8fed104500f681860b500f90540f7500f9302b4b500f2c82a2d14018a633a91401926f2a51401931ad3a1401,0x82accf244058310992d00485bf3e6d004932878ad004831410f580485c2b635804932bf07580476feb18d00391d1260d003932878ad00362452cb0c1467a27730c148fde25f0c144a4d3b210108d5b5e6101092b8a8e10106252fa3ec1467b044bec148febf37ec144a42f7600108d511aa001092ae652001062454e8741467a299074148fde47c74144a4d71450108d5b948501092b8df050102c84f1564068a658916406927178d640662532d7c41467b077fc4148fec26bc4144a4336378108d51597781092aea3f78102c815fa04068a61f760406926de7204066250a81d01167adf29d0118fe9a15d011681860b500790540f750079302b4b5007681f4765807905af62580793099b658079317c580002,0x82accf2440b83035dc880a85b2030880a931b3d4880a83035dc880985b20308809931b3d48809830bacbc80a85ba51fc80a93238c3c80a76f1762880791c3eaa8807931b3d48807680a6bdb40690461a9b40692f4bfdb406830bacbc80985ba51fc80993238c3c8096816e2494069052910940693013649406830bd74680a85ba7c8680a9323b6c680a76f18b6d80791c3ffed807931b528d807680a8028c0690462ee8c0692f4d428c067702295580791d49dd5807932bf0758079317c580002931ad3a1401681ee4dcc06905a939cc06930938dcc0693207dd3401830bd74680985ba7c868099323b6c68096817167e4069052c53e40693016a7e406681f04c4406905ab384406930958c4406932096f640183035dc880885b20308808931b3d48808,0x8155bf2580e819a694580e829d532d80d76bc7782c0c918eec02c0c770121a2c0c91d39622c0c829f628a00d76bd7f3580c918ff3b580c7702295580c91d49dd580c681e35104049059e3d040492e1f8200039326a240003622aecef01967af94f24158feb43b241568169422415905242e24159302d2c401b49fd72c10148d0b960101449ff2a374148d0d4d774149300791e80f2c844189c098a64d949c096250c6428174993c61b8138ca1e95b8134a1d1a5b8138d2b3d9b8134a52518040a8d6074c040a927160aac07931d09fac07624f66b0417499475e80138ca299280134a1dca280138d2bed680134a5149d680a8d5f6d1680a926fa93d807931b528d807]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q0end4 : Prefix d4q0 d5q0 ar3 4 :=
  pushBatch wseg5q0end4 (beforeZero _ _ _) (by decide +kernel)
def wseg5q0end8 : List ℕ := [0x91d45b3440e932badd440e930958c440e91d4b31a80e932c05ba80e9309b0aa80e932bf0758058edc004000492e1f8200049326a240004416296ac418481733cc41848a0880c41891d49dd580e932bf07580e93099b6580e932c05ba8058edc1f3000492e217100049326c130004932badd44058eddd6ad00492e3ce8d004932878ad004932a002f400932bf07580b8a64d949c0a9270c909c0a931c7259c0a4162b97a4184817569a41848a0aada418932c05ba80b8a64abd940a92709b9940a931c44e940a416159ec8184815f70c818489f4b4c818932badd440b8a63a43880a926f93f880a931b3d4880a,0x822f7646419826ff02481885bf474d8159328818d81582735f0c81885c2b635815932bf075815913c06bfc1785c2b635814932bf07581476f64d6a81391c8c1ea8139320148a81076f9bc5281391cc30d28139323837281082559aec41649f717a4c128d053ae4c124a04d344c128d12f684c12913c43a841785c2cb7a814932c05ba81476f680a801391c8f528013932047c801076f9ef9001391cc64100139323b6b00107702207501191d494f5011932be79500f932878ad007932be7950074a0a29f7c098d184d37c0992feebf7c06930938afc0682555458c1649f7567c4128d0579bc4124a05121c4128d13355c4124a0a38784098d185bb840992fefa78406930947304068244d46b81a2b7e1f98808895eb758808,0x447386aa81a49d0d12a81a447dd36281a49db1de281a4486c95481a49e413d481a48a8387481a87f339d9808894a8c7980848b5f41481a87f6a8c1808894dfb618084486e3b281a49e42e3281a48a852d281a87f342a3808894a954380848b60e7281a87f6b18b808894e042b8084486bad401a49e4055401a48a829f401a87f357d2008894aaa7200848b5e59401a87f6c6ba008894e195a0084899d02001a88075bd8008895eae780089317c580008931b34680084899f34801a880764a2008895eb7420089317ce4a008931b3d320084486bb1781a49e4059781a48a82a3781a87f357e8808894aaa8880848b5e5d781a87f6c6d0808894e19708084899d06381a88075bee808895eae8e8089317c596808931b347e8084899f38b81a880764b8808895eb7588089317ce60808931b3d48808,0x5b48c992c1c5ca01c32c1c5b568532c1c5cadd7d2c1c5b535c9ac1c5caaaf3ac1c5792a44b81891c072f68159317c596815579cf10381891c3e1de815931b347e8155b537fc2c1c5caad262c1c5792ad1581891c07bc08159317ce60815579cf9cd81891c3eaa8815931b3d488156d8582bc41b6edcd55c41b4a1dca0f41791c8f528014932047c80144a2ef49741791cc64100149323b6b00144a27fc6941791d4aa3a014932bfcda01493203efe00a9323ade600a4a28285b41791d4b304014932c05a4014932047c800a9323b6b000a48929712c16489974e2c1648aa61e4c1693203f148099323adfc80948aa7378c16932047de8099323b6c68098e497b7781a8cf228d781a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q0end8 : Prefix d4q0 d5q0 ar3 8 :=
  pushBatch wseg5q0end8 seg5q0end4 (by decide +kernel)
def wseg5q0end13 : List ℕ := [0x39bd949ec197ccbb7dec198229025ec1939cebf26c197cdce266c19823a2ce6c1939bda632c197ccbc972c19822913f2c1939ced0bac197cdcf3fac19823a3e7ac1939bdd1874197ccbf4c741982293f4741939cefc0f4197cdd1f4f419823a69cf41939c3dc674197cd1ffa7419822f4a27419829b92db40b82acbd6340b39c408594197cd22b99419822f7619419829ba46f40b82accef740b39bdd1b44197ccbf4f441982293f7441939cefc3c4197cdd1f7c419823a69fc41939c3dc944197cd1ffd4419822f4a54419829b930840b82acbd9040b39c408864197cd22bc6419822f7646419829ba49c40b82accf2440b,0x6124e46681e6237c40201e581c953380c8dc17e3380c830bd74441c6254170501e582c71c400c8dd15ac400c49e96aa4c1d8cf78de4c1d920d16350032be626a841589c6be684158314263a81c2bd466bac1589b4fe7ac156231d73a01e491b99b541d8c29bcf541d58faa64800c8e9f8f4800c922f9c938032c2b16644158a0bae244155916989d00c8ebb819d00c924acd880039318e22480392b78f524102c3c15034158a1cacc341592a5cf64c1082ad11c581c2b6d81a5415894e19654152c80a8e6c158a6140a6c15923eb04d4102beb4a0bc1289cbe1cbc1282911f72c1c2b7e1f98815895eb7588152c6e884d8158a4f200d8159238a5788102be6613ec1289c6f8fec12,0x830bd74441e85ba7c8441e8308685c41e85b70d9c41e8314263a81e85c2cb7a81e81036e9401e86bb133141d8c185db141d810a4c6401e86cc3db941d8c29883941d83141d7081e85c2c2b081e810365ca01e86bb47ed41d8c18926d41d810a439a01e86cc727541d8c29bcf541d80f278c381780f5e7ab817810a439a0178fd26ba88118fe70518811810a4c640178fd2a0648118fe739d48117c5fbda50177db7104501785c2c2b081788bdad6c01190c99d2c01185c2cb7a81788bde22801190c9d1e80117c6bd3674177dc3260741785b70d9c41788afb44f01190bba40f01185ba7c8441788c44dbf01190d03d7f011,0x932896d281f91d1443281f932c05ba81f91d4b31a81f4c6c2caf80e4dc37f4f80e8fe9aa2701e8862cb5e00c8dc015de00c8fed190f01e8873f5e600c8dd1406600c932896d281c932c05ba81c91d4aa5081e932bfcf081e5757132600e8a284b3c80c90dce85c80c575a820e00e8a3606dc80c90eaa3fc80c932c05ba80d8a1d4ce64048f7a9766404931d09a0c04932ac540c048fed19258198fd6a9bb4148feb432b4148e95c68581c8fed192581c932c05ba8198a6140a6c14926d3066c14932c05ba8168fed19258188e95c685818932c05ba81888af9f2081390bb8ee0813932896d281888c4389081390d02850813,0x18a153f081e5baf773081e610cc1b081e18b95c4881e5bc77f8881e6124ca0881e18a16e4e81e5baf918e81e610cdc0e81e18b976a681e5bc799e681e6124e46681e39bdd18740d7ccbf4c740d82293f4740d39cefc0f40d7cdd1f4f40d823a69cf40d39c3dc6500d7cd1ffa500d822f4a2500d829f628a00582ad1e2a00539c4085700d7cd22b9700d822f761700d829f6b5400582ad26f40052c5a76fb4178a3b0ebb41790efabdb4172c5a9a234178a3b31e341790efcf034172c436d89c178a240549c1790d8a269c172c512929c178a31c0e9c1790e65e09c17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q0end13 : Prefix d4q0 d5q0 ar3 13 :=
  pushBatch wseg5q0end13 seg5q0end8 (by decide +kernel)
def wseg5q0end14 : List ℕ := [0x342fa43ac0e4f0218bac0e34744e5ac0e4f46c2dac0e342fd02cc0e4f0244acc0e34747a4cc0e4f46eeccc0e342fc80040e4f023c8040e3474722040e4f46e6a040e4a4ee26b40e8d5d05ab40e80e41edb40e818fc82b40e93007920c1b4a4ef3ff40e8d5d173f40e80e4306f40e818fd9bf40e9300a512c1b342fc870c0e4f023cf0c0e34747290c0e4f46e710c0e4a4ee29840e8d5d05d840e80e41f0840e818fc85840e9300797ac1b4a4ef42c40e8d5d176c40e80e4309c40e818fd9ec40e9300a56cc1b284c764ec1b6b5a998ec1b28d5ca8ec1b6be3edcec1b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q0end14 : Prefix d4q0 d5q0 ar3 14 :=
  pushBatch wseg5q0end14 seg5q0end13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv5q0 : Expands d4q0 d5q0 ar3 := seg5q0end14
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert5q0 : Cert 5 0 d5q0 :=
  advance (by decide) cert4q0 complete3 mv5q0
def wseg5q1end5 : List ℕ := [0x82949c29802830c987100185bb3db1001932477f10018310075b40185beac9b4019327e6db4018310b75040185bf5c90401932896d0401830c987100085bb3db1000932477f100076faafd740391cd2457403932476f740376fe1ec3c0391d09343c039327e5e3c0376fececf40391d1434f403932895ef40372a8813902a76ae791902a9180ed9902a59359cb90048eda85b900492e07d9900472a988fb82a76af80db82a9181f55b82a593495238048ed97e2380492df760380472b744a002a76bd3c8002a918fb10002a592db7580048ed2a05800492d89838004,0x4037e2a140b416ce0b840b8577435900892e07d9900841817a2f00b857ab24340892e3ec8340885bf5c90408932896d040892e07d990058312db7cc0a8285bf920098577435900792e07d990078599987f8079302d2bf80792e07d9900385a076540079309b09400792e3ec83403932896d040358ed80dec068e9269dec06830f148602d7690f281015916367010157697d053415916a44d341592e07d990048285c08982d76b347a78159185bc2781576fecfb041591d144304159302d2bf804826db82ac2d76bd9464015919008e401577023e9a81591d4b31a8159309b094004,0x82297471814826e76a281485a01e70011930958b00118212bdadc1385a01e70010930958b0010830520b941385c2cb7a810932c05ba810828567ae01276971f93c0f91699413c0f76fececf40f91d1434f40f92b6403ac0e67fcadc780790385c878079327e421c03681f5ad2007905b099200792e3e9e040382536a8603359079b6102b8eac846102b5916b6934158ebb9f9341582986cb703358a14c0f82b8e46350f82b59385c084158edd4508415417e6dd202e76bd3c80017918fb10001777023e9a81791d4b31a81792b6432800d,0x61054c5f01e62383a94c1d6242874f01e856fb5f281992d8f032819856fb5f281892d8f03281861779ff0c1d85c2cb7a818932c05ba8188304c9ccc1c856fb51181792d8ef51817856fb51181592d8ef5181585c2ca99817932c04d981792b6416600d92d8967600485c2ca99815932c04d98159309aed20048304c80ac1c856fb5f281792d8f032817856fb5f281592d8f03281585c2cb7a817932c05ba81792b6432800d92d8983800485c2cb7a815932c05ba8159309b0940047203cfe7c1b76af80f44169181f57441676fecfb041691d1443041692b9b22440c6242e8f6c1a,0x718ff5bb82262383a94c216242874f02192d29f6e82785bf5c90420932896d0420826e73ff82385bf5baf41f932895ef41f6814b631810905064f1810681f02ee010905ab1ae01076fececf40891d1434f40892e07af6005826e76a282385bf5c9041f932896d041f6814b7f3810905066b3810681f04b0010905ab37001076fecfb040891d1443040892e07d99005623c0b2243476b347c042c9185bc4042c59385c084188edd45084186242e8f6c3476bd947a82c919008fa82c592e0f528188ed2f852818]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q1end5 : Prefix d4q1 d5q1 ar3 5 :=
  pushBatch wseg5q1end5 (beforeZero _ _ _) (by decide +kernel)
def wseg5q1end11 : List ℕ := [0x623839b3c2667958433c266242866e026679fd0ee026578422a282391d1443041f932896d041f41677dc0425481c1ae0425830f168b82485bdbbcb824577f9f080128ead316d40f915bd6ad40f579b16510128ebaed11c0f91699251c0f9324754e000579b6e350098eda831600792e07af60074893f02f43348a889a60339180ed9902a9326f40602d623c0a41430679954c14309326f44981c8edd450841792e33ce84176242e815c3067a03295c30931ca78ac1c8ed2f85281792d8f032817,0x54cf0054c2858d4f834c2854d94d0f02858df44ef0285927be8e82791d14430420932896d04207c69b3024257dc105a2425932abafcc1391d1434f410932895ef410931cff5841391d4b239810932c04d9810932895ef401932abbddc0a7c69b1404257dc103e0425932abbddc1391d14430410932896d0410931d003941391d4b31a810932c05ba810932896d0401932abafcc0a54d2d0e243158d8c8c2431456cbefb01d91d14430418932896d041854d9aeb6c3158dfa696c31454dd8d0c1d91d4b31a818932c05ba818,0x518e41d9829559439b98298fdb808f0218fdb808f0288e842def0288e842def0268fdb808f026577d422b014905064f181192ff0a318112ae6bf89c139327e4384018c9b8e1000b8eddf20040892e3e9e04088e842d0e0268fdb7fae026577d44ce014905066b381192ff0bf38112ae6c30dc139327e6db4018c9b8d2f00b8eddf4a340892e3ec834088e842def0358fdb808f0358fdb808f01d4fad4cd943251049f794328fdb808f01e8ed2f85281992d8f032819,0x292487fb8226c32ab3b822718ff5bb82239acd7bb8147cbafafb8148218457b81439be024c8147ccc258c8148229700c814829498a5802068cfd5c40b3c31e65c40b4037de3c40b39acdc208147cbaff60814821849e081439be06b18147ccc29f18148229747181482949c29802068d01c140b3c31eac140b4037e2a140b18b8c4c4c1e5bc6e804c1e61243284c1e1899de9f01e5ba801df01e61054c5f01e,0x5bc84794c355c519bd4c358d0ae7e6c34468eb4994329309b0aa82c46d35eb9432932c05ba82c8d0ae7e6c318ce892d6c315c331498c338ce892d6c3092b6994a02b8d0ae7e6c3092d8ee5a02b8e347cb102e932babfe02a930956ee017932babfe0174ecbccdcc2d9309aed2015932c03e20155c33181cc338ce891f5c3092b69b0c02b8d0ae705c3092d8f01c02b8e347d9202e932badc002a930958b0017932badc00174ecbcb1ac2d9309b094015932c05a40158ce892d6c2f8d0ae7e6c2f5199b38201b9169953841691d094684168d0ae7e6c1a,0x3c14966f43b3cfaf50b43b8cdd212e43892b6433e8368cdd212e4378c6080e24377d155c68c3a6e931a2543292b6994a02c49527627c316f0fba71432932babfe02c92b6416601992d8967601849da6ad7c319309aed20187d155b87c3a6e931cc843292b69b0c02c49527a8cc316f0fbd14432932badc002c92b6432801992d8983801849da6f3cc319309b0940187d155b5ac3a6e931cf543292b69b2282c49527ae6c316f0fbd41432932badd682c92b6433e81992d8984e81849da6f96c319309b0aa8188cdd212e439]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q1end11 : Prefix d4q1 d5q1 ar3 11 :=
  pushBatch wseg5q1end11 seg5q1end5 (by decide +kernel)
def wseg5q1end17 : List ℕ := [0x4989a4064398c97c74643949ce4e264398cdc7166439498a53ce4398c98770e43949cefdee4398cdd212e439490e23ebc1a8c1c472bc1a4952ce0bc1a8c60f14bc1a49fc101fc1a8d0a335fc1a61968b1fc1a6242346fc1a49fcbfe7c1a8d0ae327c1a61973ae7c1a6242e437c1a490e2850c1a8c1c4b90c1a4952d270c1a8c60f5b0c1a49fc1484c1a8d0a37c4c1a61968f84c1a624238d4c1a49fcc44cc1a8d0ae78cc1a61973f4cc1a6242e89cc1a490e28aac1a8c1c4beac1a4952d2cac1a8c60f60ac1a49fc14dec1a8d0a381ec1a61968fdec1a6242392ec1a49fcc4a6c1a8d0ae7e6c1a61973fa6c1a6242e8f6c1a,0x395adf02c3a7c690242c3a3a068852c3a7d14ab92c3a395b8ecac3a7c69b20ac3a3a07381ac3a7d155b5ac3a17ea1abe4335af83dfe43318736efe4335b81923e43319238ee24335c31b222433821310ffc1c8303646fc1c1924ee724335c3311b24338214708fc1c8304c3ffc1c17ea20e54335af84425433187375254335b819865433192395094335c31b84943382131483c1c830367f3c1c1924f4994335c3317d943382147413c1c8304c783c1c71791c17c1b72027057c1b717a7ba7c1b7203cfe7c1b,0x66508d343b3c09f1d343b07555c4343b3cfa454343b17ea68ca4355af88c0a4351873bd0a4355b81e04a43549fc101fc348d0a335fc346196815c01e62422aac01e60ee45fa41d61779a3a41d17ea6e104355af891504351873c2504355b81e59043549fc1484c348d0a37c4c34619685c101e62422f1101e60ee4b4041d61779f8041d17ea6e80c355af891c0c351873c2c0c355b81e600c3549fc14dec348d0a381ec346196861b01e62422f6b01e60ee4bb0c1d61779ff0c1d,0x8c61a3a94408d4f8feac4089daf13703e92b6433c43c89b229bbc3d8a01787c43d8a01779b43f44930f700268e426b8a01f8c61a3a942545f60e658268edd423841f92b9af5201192fe59720108d4f8feac2592e3e9e04108a01787c43f449312f40268e426e2d01f8c61a2c842545f611e98268edd44db41f92b9b1f501192fe5c150108d4f8f09c2592e3ec834108c61a3a943a45f6133b0358eb3626042c2c0dcde24318d4f8feac3a44931450c358e49a41282c2bd16126c31,0x2b73d7dc43f89546f9c43f2c1f812c43f8a0018ec43f2b75376c43f8955cf2c43f2c20e0bc43f8a01787c43f16cbfe4cc124c70e74cc1217bc51bcc124d613abcc1217a708828124d4bf18281281de31bf012826785ff01217a96fbe8124d4e58be81281e098fb0128269ed3b01240826d6f02e4172c0df02e4083ccff02e4174206f02e2bdb426c82e89bbda2c82e2bdca1fc82e89bd39bc82e2b71842a02e89521bea02e2bfad86a02e89db702a02e,0x49951392c408ca336d2c404a40bce2c408d4ee022c4017ea68a88265af88be88261873bce88265b81e0288263573604c8235045d4cc82381dd366101482668aa101482abdb554138312da8541317ea6d0d8265af8904d8261873c14d8265b81e48d826357364b18235045d93182381dd3c88014826690c801482abdd174138312dc474132c2ec3624348a0f5b22434065eef654323c03d865432070a98b54323caf81b5432]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q1end17 : Prefix d4q1 d5q1 ar3 17 :=
  pushBatch wseg5q1end17 seg5q1end11 (by decide +kernel)
def wseg5q1end22 : List ℕ := [0x7efa379104289b055034418c5faa0b4417d14aca0c4085214c28c408cf1f6bc43c4952a6fcc3d49d9b14c02892e33a18420447cbeb00288eddf2004207d14abbfc4085214b47c408cf1f95f43c4952ab61c3d49d9b5b102892e33cbb420447cc3150288eddf4a34207d14ab92c4085214b1ac408cf1f98c43c4952abbbc3d49d9b60b02892e33ce8420447cc36f0288eddf4d042089b0550343b8c5faa0b43b8cf1f98e836588f8ace437,0x490cdcab4418c1affeb441495186cb4418c5faa0b4416700bc5c43d8f3c6b1c43d6723116c43d8f5ec02c43d49fc065c0218d0a299c0216196815c02162422aac0216700beff43d8f3c6dbf43d6723140f43d8f5ec2cf43d49fc0ac10218d0a2e01021619685c102162422f110216700bf2c43d8f3c6dec43d6723143c43d8f5ec2fc43d49fc0b1b0218d0a2e5b0216196861b02162422f6b0212b47efa2437892887624372bd143e243789b1dba2437,0x5819a92e83e8dbe922e83e583bfe3e83e8de0e73e83e928d9a9a82792d244ba827359dae2e827507022ae8275819aaf083e8dbe93f083e583c000083e8de0e90083e928d9d3d82792d2475d827359db0d1827507025518275819ab0703e8dbe940703e583c001703e8de0e91703e928d9d6a82792d2478a827359db0fe8275070257e827586d35be4388e121ebe438588f8ace4388e3473ce438,0x569c33c10427ed7e2810422b490daa4408929a56a4403541caf582950143f75829716ea4900226236d54e42117c9cb2e4284d6eb42e4282b49120f4408929a9cf4403541cd9882950144218829716ea8140226236da9442117c9d0744284d6eb9744282b4912694408929aa294403541cdc582950144245829716ea8578226236db04c2117c9d0e4c284d6eb9e4c2832d3a91f43b403ce35f43b,0x50f1dacd0432cfac24c042395f0fac0427c6d8ad0042894a5aad0418b354e450413abd98e10412cfac6b1042395f14110427c6d8f35042894a5d500418b3550e80413abd9b840412cfac6f4842395f14548427c6d8f78842894a5d7d0418b3551150413abd9bb10412cfac6f9042395f14590427c6d8f7d042894a5d7f4418b3551174413abd9bb3441]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q1end22 : Prefix d4q1 d5q1 ar3 22 :=
  pushBatch wseg5q1end22 seg5q1end17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv5q1 : Expands d4q1 d5q1 ar3 := seg5q1end22
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert5q1 : Cert 5 1 d5q1 :=
  advance (by decide) cert4q1 complete3 mv5q1
def wseg5q2end8 : List ℕ := [0x75a9a21dc017700f4bdc016d76d6a20056ece2942005577d422b00657841fff8067066ad588018693780ac008a996feac006d76d7830056ece2a23005577d44ce006578422a28067066ae3980186937aadc008a99728dc0054d2d0e240658d8c8c2406705fd06080354d9aeb6c0658dfa696c067066ae39803,0x577d422b0027fb8f0eb0028267962b002829498a580734db23a98014fad98298015104eac9801577d44ce0027fb8f38e002826798ce00282949c2980734db264c8014fad9acc8015104ed6c8014a41777c8048d4f9abc80492ace53c804,0x4989a4064078c97c746407490dcc07c068c1bef47c0649d9bb0fc068ce7de4fc06928a3670004518de725803507dfdc5803490dd06cc068c1bf3acc0649d9bf74c068ce7e2b4c06928a3832004518de9c8803507e0068803490dd0c6c068c1bf406c0649d9bfcec068ce7e30ec06928a3848804518de9f5803507e0095803,0x2b73d7dc40289546f9c4025f87044e00544b48fce0056074f08f80545a27c0f80581dd366100282668aa100681b1445c8065f8707d200544b493520056074f41380545a27f9380581dd3c88002826690c800681b14a838062c0c6e5240689ed06124062b480ce6c068928a4a6c06,0x81c8957880e81e2150500d85b5c2cc80b931efd0c80b60fa94bbc0c60fb44b0c0c81ee5a6800d85c2738000b932badc000b85b5c2cc809931efd0c8099317c58000885b5c1d500f931efc1500f85b619e600f931f542600f60fecfa240c85beacb400f9327e6f400f76f58dd081091c8025081060ff7f9740c85bf5c9280f932896d280f76f5360301091c7aa8301081db98dcc2c85b5c2cc80a931efd0c80a,0x40378b1081a89e5787a4188ded7fb241891d45b368134923c79d4193d1188194193ca2f89581744aff00181791d45a5581284f8192701691d45a5580f932c04d980f84fb880f01491c7a9a20107b973e03014931f54260103ca2fc1981744aff38581791d45b3681284f8176501691d45b3680f932c05ba80f84fb864d01491c7aa830107b973c41014931f5507010584f74824153ca2fd7642144aff4e242191d45b36811,0x4038af26c203cfea5c341e49129d1541e91c7aa6c81c47aa201ec1f3cef32b3c1f3d0995b1c1e491cdd68c1e91d45b2001c916a43edc1d91c072e000993181d7a8098a5c20c5016931efb3400f926a202081691c8008e80f47a02dd741f8a57c89a0169324780c00f8a57c89a0143ce38968c1f9264c08d01691cd7d6680f9264c08d01460b3c1a74226611bc1c42291c7aa6c81b,0x4c19769f02558294ee4c234c23c35702558227114c231fda559d4244c2048eb82558322640c2380dd51eb42291c0cada81b93181d7a80a80e42fbb42291c7a8aa81b931efb4a80a5f7f4fa4c2191c8008e8114c204b8e8255832247ec2380dd52cc42291c0cc9c81b93181f3c80a80e4309c42291c7aa6c81b931efd0c80a5f7f5328c2191c802508111fe2deed4245f74adc242191cd7d668115f82696242191d45b36811]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q2end8 : Prefix d4q2 d5q2 ar3 8 :=
  pushBatch wseg5q2end8 (beforeZero _ _ _) (by decide +kernel)
def wseg5q2end16 : List ℕ := [0x7bcaabf082a49129c344277bc3ce2082a4923c6bc4278c2b050dc2b7a55c4c382958322640c268c279625c1e91cd7b8e01c9324ce2e00b8c2b050dc1e91d4595e01c932babfe00b5858421cc1891c8008e8137d4885bf41f7d4516d741f8c2b050dc198c2b050dc285f74ac6581791cd7d668125f82680581791d45b368127bc6db60c2d8dd70d7ec23,0x49129d1542b8c20c05542b4923c79d42b8c31eadd42b491cdd68c288c2b00a8c28072d6fb9c1f3cd258b9c1f60ee50aa40c073e9a41c1f3ce38341c1f60ff7b3240c07660bd14193d0af4d1419491ce1cdc288c2b050dc28072d75e0c1f3cd25ee0c1f60ee550f40c073ea068c1f3ce38968c1f60ff7f9740c076611174193d0afa174191279a4ad4241fe2deed424,0x38b2a3c502a7bc0c70502a38c3ce4d02a7bd1f18d02a29de63bf8297a55c13f82907538148c1e3cf86a48c1e81e09c2500d0764abd0c1e3d0994d0c1e81ee57c500d2c1695afc1889f72d6fc1860e6c74a40c60fecfa240c06e60ac18173c8af3c181706fe13198173ca2fc19817167b628e8254c204b8e825,0x32cc06dfc204035411fc2081be46fe80e32cf75c7c204038b007c2081c893b680e32c705ee01a4030402e01a32cc05fec204035403ec2081be48c080e32cf74e6c204038af26c2081c8957880e32c7097201a403043b201a32c0953081a4029cf7081a32ce50d081a40378b1081a,0x5bc60cd42d0c70fded42d05cd8b5542d0c82287542d05c26ffbc2d0c770d1bc2d1bf5eba8c2c7e271d2442280d5c2644221bef0dd8c2c7e34d8c442280e37e044225a22023e4215f7f4cbe42105c27460c2d0c771180c2d1bf5ef2cc2c7e271fc742280d5c5074221bef115cc2c7e34db6742280e380a74225a2208654215f7f52e54215a0c0ede4215f69595e4215a2417364215f8161b6421,0x1375f28a02f1383ae2a02f1384b5d602f04bffddf42e0c648114c2d4ab66a44825581bcf8fc230c75ab9cc2d4ac794cc825583068ffc230c770b2cc2d4ac8f45c82558322073c2304c0024442e0c64873bc2d4ab66ea9825581bd313c230c75b1c3c2d4ac7993182558306c83c230c771153c2d4ac8f8c1825583223f7c23227efa154242290249d4242291842d424,0x2e47fd608312e524a188312e52f9e0831706719a50300c52a6f8829779c7952829581bcfbcc260c5cf3b082977a6c60a8295830692cc260c5d4b9482977a71dee829583220a0c2686bb305f42886cc5ae742886cdba774280e082435c280e194ebdc280e1aae4dc282e5303a442e,0x4b15b9d03104c286250312cfba2db8310c696b8202a77ae04f482a490ed173c270c8173da02a77bbc09482a49236ae3c2786cdb53142b2cfba7408310c696f0602a77ae0b1b82a490ed4f7c270c81775e02a77bbc6bb82a49236e67c2786cdba7742b0e0ca2c942b0e213c3942b2cffd7b602f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg5q2end16 : Prefix d4q2 d5q2 ar3 16 :=
  pushBatch wseg5q2end16 seg5q2end8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv5q2 : Expands d4q2 d5q2 ar3 := seg5q2end16
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert5q2 : Cert 5 2 d5q2 :=
  advance (by decide) cert4q2 complete3 mv5q2
def wseg6q0end5 : List ℕ := [0x72b67fa2c3176bc7782c31770121a2c3172b7875583176bd7f358317702295583172b77e7503176bd76550317702207503172b79c9a83176bd947a83177023e9a8315792c2440068a646de080492705da0804931c06f080472b793ba03176bd8b9a031770235ba0315792b9908068a644232004927031f2004931bdb4200472b6e3ed83176bcdbcd831770185ed8315790aa364068a633a91404926f2a51404931ad3a1404,0x82acaf3cc068308b77640585b75cb6405932096f6405830fa6da40585be4c1a4059327865a405830cdef040585bb84304059324be704052c7aed740028a5b8534002926774f40028313ce5440585c27394405932badd44052c69dd4a0028a4a750a002925664ca0028308b77640485b75cb6404932096f640476f6cfd640191c94456401932096f640176fdbf3a40191d033ba4019327865a40176faf75040191cd6bd04019324be70401932630970007701e6b440191d45b34401932badd44019315206d0008308b77640385b75cb6403932096f640383085f9480385b704d480393203f14803,0x82accf2440a82ffe60000985ae8b400099317c58000983035dc880985b20308809931b3d48809830834f400985b6da340099320147400976f1762880791c3eaa8807931b3d48807830bacbc80985ba51fc80993238c3c80976edfe6000791c072e00079317c58000783085f7e00985b704be00993203efe00976f18b6d80791c3ffed807931b528d8077702295580791d49dd5807932bf075807830bd74680985ba7c868099323b6c680976ee13a500791c088250079317dac500776feb18d00791d1260d007932878ad00782ffe60000885ae8b400089317c580008,0x81557c8440b6239d318c56625207bcc56829c522b04e679ad7d34468fd686934462c7b444e8398a5bdc0e839828e7b8f84e67af94f24468feb43b24462c6da3230398a4e3ae3039829c8e1c04e679ae464c468fd69324c462c7b822e8398a5c19ee8392c84f1564148a658916414927178d640d828e94b284e67afb2eac468feb61aac462c6dcf9c0398a4e675c0392c815fa04148a61f760414926de72040d930893b2c3e67adf29d03b8fe9a15d03b2c6e6a280208a4f01e80202c830c788208a63a438820,0x90379962c0c918eec02c0c8feb00fcc564128f17104f46863bf104f489a62690388feae20cc488e938f6cc482ac9c0aec368d511aa003492ae65200344128f73e04f468641be04f489a68360382ad8a0e54188a658916411927178d64118feb00fcc488e93ae5cc482ac9b9ea4368d51597783492aea3f78342ad8746c4188a6570eac11927160aac1133f1276803c394e71e803c5758b8c4c1f90540f7501c9302b4b501c5934348e426931b3d48809]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end5 : Prefix d5q0 d6q0 ar3 5 :=
  pushBatch wseg6q0end5 (beforeZero _ _ _) (by decide +kernel)
def wseg6q0end9 : List ℕ := [0x47517e46c0b48a8d0e6c0b48867bd6c0b250f4d2f4362a6c97af4362ad396df43633f95c6c4363956a6ec43639bda61c436250faad74362a6cf5574362ad3f4874369059e3d041593088910415932ade20415416009b081e4814a6d081e489dfb1081e48a8d0e6c0a5046517441e56faee9441e578442d441e33f7d72a036395521aa03639bc20da03645d7d696c1548867bd6c1548a8d0e6c15,0x822bdb6c418826fd5c681885a01e84414930958c4414827344ae81785a01e84412930958c44128251f74841785c2cb7a812932c05ba8122c5897854108a392f454104133ab46c1667af8b2e80f8feb39ee80f6816e24940f9052910940f92de894e807830bacbc81585a01e84411930958c441185c2cb7a811932c05ba811930958c440d85a01e8440f930958c440f92e2171000785c2cb7a80f932c05ba80f932878ad007931ad3a140267fbe00040e90378ec040e93088910401932b8decc016145997c4216817167e4139052c53e41361ee83b0c2167b176e08138fed25a0813,0x81453b94c1f826fd5b001e85c2b63581c932bf07581c93016a7e42685b20308820931b3d488208191734cc1d76f9c51c81991cc399c81976f1762881291c3eaa88126209f76602585c2b63581b932bf07581b76f9c51c81191cc399c8119301364940d8191545cc1d76f9efa681991cc642681976f18b6d81291c3ffed8127702295580f91d49dd580f9324afefc016209c61782585c2cb7a81b932c05ba81b76f9efa681191cc642681193016a7e40d77023e9a80f91d4b31a80f9324be704019323b6c682267b1618501a8fed104501a,0x6d80ab7c8246ed7fe1c824625207bcc2367af523cc236d84d2f68246edc2596824770229558228e79376d81a8fd08a0d81a72223b624218e7ca6558138fd3f8f5813624ea19ec2367abec1ec23721ed5444218e818f2b8138fd8e1cb8136d8495168246edbe7b682477023e9a8228e796aab01a8fd0bd4b01a7221fd824218e7cd9930138fd42c3301376f9efa68228e95bda501a8fed104501a9317c580008931b346800372066be44218e95c66f0138fed190f01393201d3e003624e79fb42367abc47b423721e8eb0c218e81cefa8138fd9219a81372066330c218e95d3008138fed25a081393203f14803]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end9 : Prefix d5q0 d6q0 ar3 9 :=
  pushBatch wseg6q0end9 seg6q0end5 (by decide +kernel)
def wseg6q0end14 : List ℕ := [0x6ed95daa4296d820b0a4295b567c68c285cadcf08c286ecce73c4296d75949c429681ee4dcc2691cc64268209323b6c682057808c7581790461a9b41292f4bfdb4125b5010dac285ca7637ac285792ad1581790529109412930136494126d820b0a4276ed95daa427720a3b7382591cc642681b9323b6c681b6ed95daa4168e8fe77800f8fe73a1800f7221a59782591d4b31a81b932c05ba81b9323b6c6809931af004c056ecce73c4168e940ef200f8feb619200f932b8decc05277ec650421279ab89c421932096f64038e90209b4238fe7733b423,0x831410f582a85c2b63582a33bcd88ec2937c2d06ec298303730d82a85b2184d82a5792a43501e91c3eaa881c931b3d4881c57808c5f01890461a9b41492f4bfdb41433ca7106c2937d068e6c295792acff018905291094149301364941492fc5f02c1d48996b91c179300867cc1d93203efe009931ade43c0548a70409c179324afefc054140646a427469daeea427931b3d488159052c53e41193016a7e41193238c3c815905ab384411930958c4411932096f64044142ee7682446a038f6824,0x47549580c1f48abe820c1f48899310c1f23933e9b0182a47dbbb0182ad12ffb01841602f650184814cc85018489e20c501847530e4b01f48aa60eb01f48880bdb01f2adcfdda80a563967ed01f5790ba8d01f576e657d01f23939d3cc182a483a5cc182ad18e9cc1857900ac08062adcfdda8065046c480c1856fb61a0c185784b5e0c18416159ec8184815f70c818489f4b4c8182ade85104065047906681856fc2d86818578581c6818,0x85a01e8442d753418ed82c7285227782c864ece9c82b8de30a48c576b089d2bc5224da276ac4f8f6cdb808466206309a04b516abff00518b4a4e39046679ca8e844c746c0df3c5228e06bab44f8a0fe23684626b1b17484490521f3342e28bf99534298a65891641b5419b09905164b49ae084b8ca1e95b846623f38b3c4c23620650c29927160aac1b8de30a48c4a89dcd58044a8803ecf0034281c3e578432b2bcf1d82a8a63a43881c926fa93d81c91c3eaa8819,0x8e95c68582c8fed192582c8e92579d82c8fe9aa3d82c8d443c7304a92a186f304a8d4b1a4304a92a864c304a932896d284e932c05ba84e867b136c04a8929b8ac04a8688cf0c04a8937744c04a8fed19258258fe9aa3d8258e95c68584e8fed192584e932c05ba82591d4b31a8258fed19258308fed192581e8e95c68581e932c05ba81e8e95c6858478fed1925847932896d281e8e92579d8478fe9aa3d847]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end14 : Prefix d5q0 d6q0 ar3 14 :=
  pushBatch wseg6q0end14 seg6q0end9 (by decide +kernel)
def wseg6q0end19 : List ℕ := [0x76bd7f3582d7543d78582d88927a688488e79192884833d7075c44839bda61c44876bd1cacc2d754374fcc2d932ade2040b754374fcc0c8f46a2b345676bd1cacc0c8894c4bc4488e7b637c44876bd1cacc31932c05ba81f90378ec042a932c05ba81d932ade2042a366069b10523acd60c10523f24ce40c27468514b0c2733d5821a04839bc20da048932ade2041f9038b65a82a932ade2041d932c05ba82a,0x9297ac1583292943d2d83166e7963fc2f8f2344ffc2f9297ac1583166f1e2f7c2f8f2d91b7c2f8255660343067802220c2e8fbbd0e0c2e678a6ed8c2e8fc61d98c2e82559aec4306780340ec2e8fbbe2cec2e678a80c6c2e8fc62f86c2e8255423dc30678043f742e8fbbf2b742e678a90af42e8fc63f6f42e2c3cd84e4058a1d700e40592f75e2e401930888b640182555458c306780674c42e8fbc160c42e678ab40442e8fc662c442e2c3cb5804058a1d4d4040592f73b60401930865e84018244d46b8532b7e16b8003895eae78003,0x822f2ebb4378273168a03666e5918a4358f21404a4358273168a038826ac75283666f1a7774358f2d563743585ba7c700349323b6b0034920d16e6c3385b20f6d039931b49ad039826ac75283885bf474d8399328818d8392c04e3a0c3f89e57b60c3f7223fba283d677e8c8341b8fba3b4341b6786115143a8fc1c01143a92fa722340d2c166f2e81289f706ee81292d0f50e807720f362a03d6780674c43a8fbc160c43a2c10c54001289f15d00012678b63cc41b8fc7128c41b92fefa7840d92e1f3e8007924302dcc542b75e5d301389567d93013,0x64485882c3e82735f0c83c7fc49f5803c91d1260d03b826ff02483c7fc1307003c91d494f503b499374cf03d7fc0f9548408fb3ce4d43a7fc4683c8408fc189ed43a41878d9583d826fa7a20408d053ae4c3a8273168a0408d12f684c3a4993c60503d7fc130700408fb4047143a7fc49f580408fc1c01143a7fc49f58016917a479640e918ee10640e4187bbfd83d826ff0248408d0579bc43a82735f0c8408d13355c43a82735f0c8169022d22840e90376b9840e4143d33e02246a1269e82288075bd8008,0x74c63c064437506b5e48446fa3f689c458d13355c4396f99a9344427669923fc45711828288448fc662c443972b793d084391cc6426839932c05ba83976adb7ee84289e5787a43f74ec60ac44272b79c9a8428df6036243f711830f2841766660404406fbbf57a4408b6ffa05819711830f28408d13355c42e8fc662c443a76ad7a0e82889f15d00012750a24cc8408d13355c43a8fc662c442e91c8ec5e01991c3f70d012729f333a8288dfcff12012932881770128a397416c106fa3f689c237669923fc23904bcd104136c3e539142371b063734238b466692813]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end19 : Prefix d5q0 d6q0 ar3 19 :=
  pushBatch wseg6q0end19 seg6q0end14 (by decide +kernel)
def wseg6q0end24 : List ℕ := [0x74c5f47b44b82735f0c84829e130c4c4a91cc6410046589b6af384c20a04c2844a7fd8bdbc048932c05ba84672b793ba04791c072e00349320148a83467e4ac77843931b346803951d6f13104c6544004704391c8cab4839917fee8e8426f7dd07bc497fd8bdbc0278fb35d7341b5788f0980408fc63f6f42e91c8ec5e01190204cb7028904be74140f74ec1a18c49563b6fba8408d0579bc42e917fee8e82882735f0c8278d185bb841b93288e088119309473040f90204cb7024917fee8e82487ff2af301a,0x75066d6204f9112723a44d7509dc4a04f9115e12244d5b535c40c4e5caaaee0c375792a44b8489328818d8468f1f8649c35579cf103848932bf0758468f2d41e9c35205116bc438563b5a5f0448fbbe2cec395645a7170448fc62f86c39473b43ebc49474221bbc498ca1e94503d93288df201b932bfcda01b2646f7584178fd6c7de80f8feb614e80f4c201f3741d476f1c324408b65ad4d819478046ba4408b6ffa058199115e1224258d185bb840992fefa784119309473041150c320bcc549115e122421,0x8ce938420526ebf2c0cc50413399b2c517643aa8244d7a66378644a91c8c1ea8468f16aeedc358e4093c284c206ab99dc4c47617b60c458d053ae4c39475dcef2c424133edcf45176436ca244d7a6649e4c4a91c8f5280468f16f3924358e4053f384c578581b003c91d494f503b8f2d91b7c2f932878ad01c931b3468020562e00be8298d184d37c2092feebf7c14930938afc12206ade5ac4c476169f9c458d0579bc439475dfa74442562e2f268298d185bb842092fefa78414930947304128244d46b85580710f2cc23,0x8e95c6858498fed19258498e92579d8498fe9aa3d849202a6bb181d2587b63181d1a4709fb03d5b43624e84c5c9ab4ee84c1a4a78e303d5b46d13684c5c9e23d684c1415080803d156c5aa803d2aa4205a81d6021bb8304c61790e2304c2ab1dbfa81d60252a6b04c617c7d0b04c8fed19258303d85f8b6c383edd4b56c3848965b9a4384899ca824388fed19258218fe9aa3d821932c05ba82191d4b31a8218fed19258178e95c685817932c05ba8178e95c6858428fed1925842932896d28178e92579d8428fe9aa3d842,0x183aa5f684a26fb32d684a1848619684a2708ee7684a0fecdc4ec4e59af9caec4e395188d105181363ac2c36481215b1051394e19e90518139a9aac36480ea6c9051932896d284575a77d12845932c05ba84575aaebfa8455a3242970255a4a4aef0257859905bc306f4bcb9c43d6f4f3a8443d481215b1016480ea6c9016608eada44226f4f3a844222dd8452b82568da78ab825932c05ba84079cb665f41575aaebfa840932896d284079ced54741575a77d12840]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end24 : Prefix d5q0 d6q0 ar3 24 :=
  pushBatch wseg6q0end24 seg6q0end19 (by decide +kernel)
def wseg6q0end29 : List ℕ := [0x932c05ba84f91d4b31a84f2972b6bc0482aca095c0482aca12260442972bf86044932bfcf0836163d93730521cf23093052932c05ba8382972b6bc03c2aca095c03c2aca095c0292972b6bc0291d8289778312aca122604f2972bf8604f2aca122601e91d4aa50848932bfcf08482aca12260182aca095c0360ea48687c262aca12260172aca1226038932bfcf082991d4aa50829932c05ba818932c05ba84491d4b31a844932c05ba8172aca12260242972bf86024,0x932896d284b91d1443284b932c05ba84b91d4b31a84b2ad98ef284329823c528432adcfdda8432985ab3a843932896d2837932c05ba83747135a48c3e45bc07a8c3e0cd68ab9c1f2ad98ef284b29823c5284b0ce44659c1f2adcfdda84b2985ab3a84b55fa167382654a2c3d38262adcfdda8182ad98ef28181d9e1b110322ad98ef28372adcfdda83747135a48c2645bc07a8c26932c05ba818932896d284391d14432843932896d2818932c05ba84391d4b31a843,0x140bd30d022156325ad022867945c6c218927eb06c216f1b3009c54707282a9c545cacebf385360378cbdc54618edf5dc543c0cbf7cc213ebb64bcc214c5dd7768244db52a168241d953a6d0223d7912208243ed064c082477f120f64237d4e6b764238fdc87894217700f9a54545b55993d0555cacebdd055681d56594544570013f42186d5859e4238c32d01e4234c5dd7ba0244db52a5a0241d953a838223d7912640243ed0650402477f12166c237d4e6be6c238fdc87b64217700f9bbc545b5599538555cacebf3855681d566fc544570016c42186d5860ec238c32d08ec23,0x202b259085212c1eb508522027b6a885212be7c68852855077b505692b9b1f505620c3954ac52135a5b0ac526196597505620c02662c521356ec22c526199c85d05654308e1d0506199c85d050542d1f35050619659750506199c85d02754308e1d02761965975027542d1f3502749e3902701d8cf1b36701d80f7d41f01d8108fea701d202b2590853492504c241d8c33280241d620c1c2282754a2e1e2827803948ba41d6208ad3a827549f72fa827804a734241d,0x5b489c0bc4f5c9feeabc4f2ea1e85f02a2ff93aff02a48998febc4e5938f68d85157e1a3ed8512788bde902926316b490292c7741060512b1fee660512788bde90562b1fee660572c77410605766b3193484c680a6bd484c932c05ba84e3d80a19344f3ed7f43344f8fe9aa2705648998febc38680a6bd48543c0512ebc4d3eb3b82bc4d48998febc3759d8e05a84d5c87859a84d8fe9aa270298e925787029932c05ba83857e1096a84c59385c0a84c48998febc2847423d4bc28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end29 : Prefix d5q0 d6q0 ar3 29 :=
  pushBatch wseg6q0end29 seg6q0end24 (by decide +kernel)
def wseg6q0end32 : List ℕ := [0x830bd7444597ef252f845184feb5c6c518314263a8597edeaf9745181036e94059864ff3498588f12258883b7d3f43abc5188232b2d83b84fa8e460517d4ebf8c051881592bc43b7fb2f9c405180f5d6178457f9e950b8518fd26ba883b9113fc1783a81036e94045910663a643a85bf5c928517db6feb10457db3a15d05188bdad6c03b8f2908d983a8314263a84589cbe1cbc3a85ba73ba4517dbc48374457dc31d3d45188afb44f03b8f16879b43a830bd74444589c6f8fec3a,0x3bf5431e42c3c02febe42c2b120f9e0512b1fcb3e0512e527711c0b394e19e9059599c89eb42c56954537451395188d105959aa458b42c56a300d74518fe9a15d04a8fed104504a48035856040481482de0402705c5e0c36395188d103c394e19e903c3c0855e1c4e156c0b8e03d18497ad683e59af9caec4e8c2f447443d8fed1045036932c05ba83c270256f8c4a569dd2b8840932896d283c2705c5e0c4a56aefd40840,0x2cef1dd680c0f74d04e00c203f5ebe82c203f5ebe84b5b5657abc2c203f5ebe84f5b5657abc4f1e7d88c182c12f87a5900c1e7d88c184f623b2a38c2c1e7d88c184b8e92579d82c3c032ab044f6b94b47e00c729bd27000c41263b8dc4f3c032ab044b6d85573ac4f1e7d88c1849623b2a38c4f41263b8dc4b203f5ebe84975a29d0444f8e92579d8498e92579d84f932c05ba84f5b5657abc496d85573ac4b623b2a38c49]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q0end32 : Prefix d5q0 d6q0 ar3 32 :=
  pushBatch wseg6q0end32 seg6q0end29 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv6q0 : Expands d5q0 d6q0 ar3 := seg6q0end32
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert6q0 : Cert 6 0 d6q0 :=
  advance (by decide) cert5q0 complete3 mv6q0
def wseg6q1end6 : List ℕ := [0x4120968b401467de10b4014135300200146927a820014135878c0014692d20c0014893eae949748a8846009748a8dbea09772abf02348276b1e803482579b6e350108eda85b900b92e07d9900b72ad4fe048276b347c0482579b16678108ed97e2380b92df760380b72b79c9a88276bd947a882577f9f20c108ed2a05800b92d8983800b,0x54ceff73c0258d4f753c0254d94c2e00258df440e0026d772e2c0016ece80cc001577c39e180691cd7c51c049324cef1c045778caee40691d45a28804932bacc88042ae8cecb4058e83d4b98858fdb27598858fdb27598111e8b817948323e8cbf94838fcd6bac0138edd450840d92e33ce840d1e88129ec8323e55d1ec838fdb27598138ed2f85280d92d8f03280d,0x91d38b80407932ade20407930889104079059e3d041293088910412932ade2041291d39622c07932ae8c2c07930893b2c079059ee72c12930893b2c12932ae8c2c1291d49dd5807932bf07580793099b65807905af62581293099b65812932bf075812,0x813d4605807826e19e900685bf5c90404932896d04048263cd2140685c2cb7a804932c05ba8048214cc0e40582980f0608476ae76760809180eaf608059359a160098eda83160098253be8c09759084a2f43f8ead332f43f591605d3c3f8ebaeed3c3f8285c08988676b347a783e9185bc2783e59385b2740c8edd442740c92e33c07403826db82ac8676bd946403e919008e403e592e0e7180c8ed2f77180c92d8ef51803,0x61054b7e01360e2f5fd813821c725441285a0765400d9309b09400d85c2cb7a80d932c05ba80d61779f0fc118304c9ccc1085a0765400c9309b09400c85c2cb7a80c932c05ba80c85a0765400b9309b09400b92b69a1480392d8ef5180385a076540099309b09400972208c8900f766ad6a7400913d4b2740085a0765400a9309b09400a92fe5c1740872878bcf80f76af80f44009181f57440085c2cb7a80a932c05ba80a92b9b2244087211718a80e,0x4037e2a1418416ce0b841841817a2f01892d29f6e81771e3cdb20168577435901592e07d990158599987f8159302d2bf81585a076540159309b0940158577435901492e07d99014826e76a28987690f281040916367010407697d053440916a44d34408229cc5589876b347a78409185bc2784076fecfb044091d14430440821c10ac89876bd9464040919008e404077023e9a84091d4b31a840]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end6 : Prefix d5q1 d6q1 ar3 6 :=
  pushBatch wseg6q1end6 (beforeZero _ _ _) (by decide +kernel)
def wseg6q1end12 : List ℕ := [0x439bb32c8194425079981946d3abf88198e9269dec14441e29c081946ccce1f8198e95d8c9014464379420198eda831601492e07d9901476fd2c0504376962d020438e9269dec09768193890438e95d8c90098eda831600975a5da460437138e5250438fe9bd5fc0971244bac0438fed2c4a00992e07d99009751c86498437116902b843902e67acc097033f7f884390542bbd8099302d2bf80975047deac4370fe87ccc439038b46b80970308912c43905b09920099309b094009,0x5bc3081381e5c2a071681e57571d8501c9309b09401a46212decc1b46ef2c9041b9309b09401541753b2fc1d9154080908b90ed085208b9138d1bec80915408090436da4993908d800c19cd84e9163670104192e07d9904692e3ec8340c6e0b98ac88d7f3e1b2a04e9185bc278419302d2bf846932896d040c417e6cf105e90ed0852044919008e403d9154080904491d4b31a83d9309b09400b,0x6e7f280202267958433c1f679fd0ee01f8fb92a2d8216dbb80680207f32aa7901c92e07d9901a6f35281801b9302d2bf8046f2adb5041b9309b0940046e7f28020198eda83160144083cc078998fab6e800508fb92a2d8506dbb815f88f679954c144f9185bc2784247f65845047932896d040d6dadc5b208f67a03295c4f919008e404247e1bed7447932c05ba80d,0x5779479a8495621f4fa84941263b8dc204683860dc202adcfdda8492985ab3a84948998febc840598e8a0c200af63320c202ad18f188109313fdaf04991bcab0f049380f1d2cc165ef3794cc206450c3ccc202ad6e2f7049297f905704957792d3c8100d0c3cfec846666cdaac84578b34c28495633e2228499314009c410932c05ba84991d4b31a849,0x1942f9578211d48f13782128294a2f84a2c2f420f84a7c5062ee01d7da7b58e01d66829e8e80522fd949601d2454e73601d54d494c184a58da8ca184a193f240b0211d451beb0211d8d979001745e82a8902149ee2269021282574e304a2c2b6cc304a8fcd3fe04116667e76f8052301660481d2458b8a481d2adb9e5380509d2edc241145ebfa1f04a49f1f1ff04a54dc379e84a58e22f7e84a09bfe044c1145f7724884a49fd6a2884a,0x12adac4ec0706636ce1c1e36ecc5d0422620c135885181f1c029c1e932bfcf0851066398d3c1e36ece02e422620c1c2285181f1ec1bc1e932c05ba851134643648120467c46a84b54ca887a84b0467e79284b54caaba284b1356ec22c191356e358c1903a9399a406620c1c228188a23a3a4413540bfdaa40605a6c8cc413]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end12 : Prefix d5q1 d6q1 ar3 12 :=
  pushBatch wseg6q1end12 seg6q1end6 (by decide +kernel)
def wseg6q1end18 : List ℕ := [0x61054c5f02760e13fdb0276242874f0278595d1cc42492ff0c0c4246196861b027855077e442492b9b224424932babe78268550770342392b9b1434238595d0eb42392ff0b2b423857a01c742392e33c0742392ff0b2b40885bf5baf423932895ef42392b9b143408932bacc8826855077e442392b9b2244238595d1cc42392ff0c0c423857a02a842392e33ce842392ff0c0c40885bf5c90423932896d042392b9b2244087203cfe7c25720e1ca2025,0x612058ba82d6211b44702d60e7b2c682d85a01e70029930958b0029615119a302d854d08e802992b64328029932babfe02c854d07f083d92b6423083d856fb51183d92d8ef5183d85a01d7883d930957b883d932babe780385c2ca9983d932c04d983d92b6993380371791b90c2b854d08e802892b6432802885a01e70028930958b00287203cfe7c2b856fb5f282892d8f03282885c2cb7a828932c05ba82872a9891442a,0x8229747182f826e76a282f8267962b02f856fb30542e92d8ed4542e81dd39a182f854d05fac2e92b6403ac2e828567ae09c58ec21510418e910a51041590fd61e0418eb4bf1e0418269f30809c58e1d577c418e86be77c415916b6934418ebb9f9344181de374889c589d8368c418e426c68c4159385c084418edd450844181d3e54cc9c58a462208418e494b20841592e0e718418ed2f771841,0x74c03a318343f0b923d433407e61610333fc8661543140fe965943245192a5c03291d1434f43055a2fd784a0562ccd5f88d92d29f6e84e9163645e03e51a754f10a0577d44ce08d8ec5c8d904e8ebb9f9343e4d3ac6fa86676b347c048e8ceb19c8c5c29b21baf8498edd450843d72b79bb988e56af392ac668e494b2085c2c48b98604992d8ef5183d,0x75053c6283a49101a44c37611c882d0392bf5e1cc036930958b0035892b7fd703823e55856c315feb9edc03291d1434f43092b6403ac2e5f79480e41b90385c87815932babe78048c8f4d4ec1d74ea30460925784227588c8eac84610872c2cb28084a8c8f4d4eca38c8f4d4ec88456cbe1a0508edd45084404c5a292289b8c8f4d4ec5f454dd7efc6791d4b31a85d92b64328029,0x132609a083c8c86f49943712c011d903c8c1e3d84c37751c2d6e03b23d2765ac3324391dbd43380ea1ee501e90385c8781a9327e421c04805fc25b81e905b099201a92e3e9e04041e75303fca61a8837e00895fd400e60518ebb9f934421e5283d2ca61974dff20895f6a42528518edd4508442417e6dd209d498a5d9206849ceafb7868]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end18 : Prefix d5q1 d6q1 ar3 18 :=
  pushBatch wseg6q1end18 seg6q1end12 (by decide +kernel)
def wseg6q1end24 : List ℕ := [0x44682f0188e49c5798188e578b34ac03b5633e20c03b711ee82888e767c32a888e578b34ac09c578b34ac0445633e20c0444ee34370838584685d0838578b34ac086046b3cfd8380dce7f5d838932c05ba84491d4b31a844932c05ba886134751f90611caa945906176f3528682c6cb88bb0861761bce10861,0x7c6bcacc8337dc31d6c8335a0593c1c1b5f62de41c1b932c05ba86391d4b31a8634db1a0fd83c4c5a4e5d83c70b64f3e039720da1de0391bdfddd442f5e9621800325fed7420032577d1d2cc06563000e208c5787538208c3685e0d142d6d7a86280626ed1d8c806257875382089563000e20892c6a87e94472b133549447932c05ba805,0x932c05ba83491d4b31a8347c6adb0408a7dc22da408a932c05ba82f6abd007046971719d904698fe9aa3d82d8e92579d81e8fe9aa3d81e932c05ba84b91d4b31a84b932c05ba8068fe9aa3d81c8e92579d81c6ca7612884f760aa38884f48800476807932c05ba83a91d4b31a83a,0x3c31eac1451623839b3c508d0ae69544f7037cc0a04b932c05ba8427ad80297447932c05ba8408d0ae69544a4d3f0871c4e76fd2c05049932c05ba841819a7e7404692d8ef5183f71244909044932c05ba83e932c05ba83d92d8ef5180c4ea97772c439309aed200976fd2ce60488d0ae6954456f308b2b44d930958b002891d0943b4005c10c2c944d569ebd098559181f574428905b0b5405491d1443040a932896d04236242e815c4c,0x61054c5f05b3cb240988594612142045949ce4e0fc564127cd1e058468f646145891d144304534d4af9bf057569633cb85791d1434f452801b6f4785591d1434f42885642050c55932c04d982891d1434f400681f5ad205491d1434f40a932c04d980a4d4afc620575696366e85791d14430452801b6d8585591d1443042885641e8ec55932c05ba82891d14430400681f5c9405491d1443040a932c05ba80a5d44604245a612b71fec5a,0x61054b7e0698e3425978686c9d93adc633ff8d2f7c5f61779f0fc674681a8b8462932c05ba85d8269f320c6690ddee6606192d8ef5185c90ddee6604992d8ef518418e34259785e930956d783d92d8967600c5651d72c044932c04d983e9309aed200b932badc006090ddee6604846f4dc6b44d9309b09400a4d4afc080657fbfd1628579181f57445292cd58cec5592e33ce8423612b711dc64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end24 : Prefix d5q1 d6q1 ar3 24 :=
  pushBatch wseg6q1end24 seg6q1end18 (by decide +kernel)
def wseg6q1end30 : List ℕ := [0x54cf0054c7154d94d0f0708c98770e46c8c98770e46b92d8f03286a7c69b30246f23e55856c5f2b121f4544792d8ef518406ebd5697462932c04d985d92b6416602992d8ef5180d49fcbfd144a7c69b14046f23e55cbbc5f2b12248b44792d8f0328406ebd5778462932c05ba85d92b6432802992d8f03280d49fcc35544a8c1bd6abc6e8c1bd6abc566ecb132145891d1443045392b9b22442454d9aeb6c6d,0x518e41d98754951adda46c50a055a5875498a53ce46c6b833851c742855f8c5c635625ef8b04b92d8ef51842298f6ce9c6392d8967600d556554e704b932c04d98429309aed200d6b833af4c742855fc49c635625f22e04b92d8f032842298f706dc6392d8983800d5565578a04b932c05ba8429309b09400d649a95a7c736eca632c4596e4dc2e04594fad4cd9472,0x932896d286491d14432864932c05ba86491d4b31a8642ad98ef284c29823c5284c2adcfdda84c2985ab3a84c932896d285a932c05ba85a7ac024f882a7c17779882a0ea7db044722ad98ef286429823c528640eaeb8d44722adcfdda8642985ab3a86489a6f55800e8afe47f800e2adcfdda86d2ad98ef286d1d9e1b110252ad98ef285a2adcfdda85a4e0c04ad00e4f63574d00e932c05ba86d932896d284c91d1443284c932896d286d932c05ba84c91d4b31a84c,0x2b702a574658950c2174652bf97e9746589da16574652b72e980465895381404652bfc3dc046589dcd58046585c2739442b932badd442b932badd4473930958c4473932badd44252b7576a904d89560e6904d2c211ff904d8a01b7b904d1484c50740f2f57398740f80e33b0906e818ee45906e2b767e6704d8957162704d2c2227b704d8a02bf7704d14846d2580f2f56e1a580f80e18392c6e818d2ce2c6e,0x41d982c8740ad2354c8740b5b898c82b91d4b31a866932c05ba8664a3bcb4082c563b6fa40665792c2440662393673606f2a48045606f91717a0040f887285e684e8dcfd06684e5792c244010416009b086f4814a6d086f55d836fa40f932c05ba810798c355204e7ee97fd204e0256812905707b3cba90574a3bc17cc26798908430577ee652c3057,0x932896d286791d14432867932c05ba86791d4b31a86783141d7082d85c2c2b082d76fa7f9d87545d354b30684881f9f306876fdee8587545e11053068488fb59306859292661858592c95498580d0fbe5bc27769e9f99c5976ac5b39c59932c05ba81191d4b31a811059c966b8130af9e0eb813932c05ba871932896d285091d14432850932896d2871932c05ba85091d4b31a850]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end30 : Prefix d5q1 d6q1 ar3 30 :=
  pushBatch wseg6q1end30 seg6q1end24 (by decide +kernel)
def wseg6q1end38 : List ℕ := [0x932896d286991d14432869932c05ba86991d4b31a8695d6fbf9ac5164245cbac515d7d7b3ac516432185ac51932896d285b932c05ba85b046b335282d0dce75b282d932c05ba81391d4b31a813932c05ba8273422877c0123ad7249c012932c05ba8705efe890a04f645bd38a04f932896d28705f0fb39204f646cfe1204f,0x623839b3c776242866e0771e64244b87a23e7f5fa476647a93720798dbd8c4487c583af67c0388ead316d4305837878b0388ebaed11c3064583b650208eda831601a92e07af60152bd0aedb4a32bdafb97ca3245a04e7899623c0a414a123ddd04189f2a3b379906f8edd450845d6242e815ca123e81d0949f2a2d7c0446f8ed2f85285d,0x54cf0054c7854d94d0f0787c69b30247b3eba66f6476720a4b33839905064f183572036d5f039905ab1ae03549fc5e298217c69b14047b3eba6a7a476720a4c14839905066b383572036e40039905ab37003549fc61ad82154d2d0e24a450f4e6d249044156c5b0718edd450846a54d9aeb6ca4510cef37c9043f68630c718ed2f85286a,0x932896d287791d14432877932c05ba87791d4b31a87791c8f53c437932047dc43791cc64244379323b6c4437932896d2893932c05ba89309bac1ef09109d2ca47091489ca965c6c48b4b1bdc6c9323b6c441891cc6424418932c05ba878932896d281f91d1443281f932896d2878932c05ba81f91d4b31a81f,0x29fca2d0c227a740050c222acaa130c227b41feb0c2228e1ee634186bf011a3418499228bb43a8ca04bfb43a4a1b7cfb43a8d29a03b43a81de53304708267a7704704993885683a8ca1ab9683a4a1cdc9683a8d2affd683a81ddfb6087082674fa0870,0x918f912cc7990383e8cc7947549553c9548abe7f3c95918f912cc3290383e8cc324754b53b49548ac07db49590383e8cc62918f912cc62918fb11443290385e7443290385e74462918fb1144624161116a01c4815ae8a01c918f912cc165047593487b56fbf65487b932bf075898,0x2ce39f278792575c93b0664da6239706651af1b20c822ce4614bc792575699f86645b58186c79608bbcd2c798dccfb0347c917117778824da5c3fb86676a9f75b882932c05ba86685bb3de28668dce7dbb45e1e514b8587c2437ea4585e3f24ce5985e51afe12c082932ade2046685ba16484668dcdc17185e,0x932c05ba8331795c94587d0aebfa2ac922678ab3589f3b4866c04384fac1f3547c8952e14a4314fac1f3547a0de637ca4853e008e4a4681a8fdd528012aca12260332aca122607b444db10807d645f9a3d4922aca122606f590e2a734385fe653c54768952e14a45f7a73cffe431204ddd5ac68932c05ba86f444db11e89f7a73cffe45f2aca122601d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end38 : Prefix d5q1 d6q1 ar3 38 :=
  pushBatch wseg6q1end38 seg6q1end30 (by decide +kernel)
def wseg6q1end45 : List ℕ := [0x12ac1424c7958ed65d38340272844787e203f5ebe8a66dc2564f03b203f5ebe833058cd451ca114018f3c495932c05ba869729bd27007420248c3146316b70182c32932c05ba877203f5ebe88375a29d04401932c05ba86703ab21ec41e932c05ba87d75a29d0448f75a29d0442075a29d0441b,0x3afa040c7a1e8214c0c7a04169f70c7a1ee913f0c7a132fb0058962098ea4589658eb5f3ec368e90483ec36590db44ec368eb29d4ec36132f96e28962098d12289633f987f006b4162c23006b58eb379b4368e90209b436590d8cab4368eb275ab43633f954b286b41628ef286b93099b65817932bf075817,0x932c05ba87d91d4b31a87d54eadcdb83a58f0d4bb83a8a49f9fe0379255e9be0372926a0ad87f163d937303c1cf2309303c932c05ba8a509bfe8564a2932c05ba87048a0aac606c592b8dc8475134e9ef0c391cb1e150c39932c05ba878932c05ba80291d4b31a802932c05ba871932c05ba82191d4b31a821,0x17eb8ab287e5af9adf287e80ac4d874a77700a1c143c91d3164143c806868744a7932c05ba87575f0a9e0c3c90c31e60c3c92d139ff875290986db8026c17aa1b80292d139ff8228567ffbf822932c05ba82285c2cb7a822719bd6df07f292f7f9881f6c3da2d881f,0x5bc846b3c855c519af3c85478fb093c8347d45ab3c834791bfbec8347d669dec835c331498c849309b0aa882930958b0080932c05ba882932badc00804ec90d62c86930956d783e932babe783e4ecbccdcc869309aed203e932c03e203e930958b0081932badc0081932c05ba80f916a44d340a91d1440340a9309b0aa881932c05ba881932badc000f9169953840a91d0946840a932c05ba80e,0x78467a9008c7802809208c468eb3b848a92d8f01c0876cf0b75e8896e0bf4f588948ea1a37c8820b83d08c8b92d8f01c08e92b6993388077faf29b88d932c05ba88e932babfe08092b6414f85c92d8965f841784e085088d9309aed204192d8ee4383f784e085086570b30ca209a913c437b452266dc6c3c48913d4b274286ff2725809a269edfa6c4877faf29b8659169953845291d094684281ec8f72dc4c,0x5bc84794c938ae2d5aac9122827da289649cefdd7c905c10bf88c927fd71d0b89592b6994a0874952cdf549f3071f15709b930956ee05d5a803e3e08f9309aed2042932c03e20405c10c30cc927fd71b4989592b69b0c0874952d17949f3071f4db09b930958b005d5a8041c208f9309b094042932c05a40405d45bfd24944952d2cac9e4be9524a46e916995384531ea6a2fec6d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end45 : Prefix d5q1 d6q1 ar3 45 :=
  pushBatch wseg6q1end45 seg6q1end38 (by decide +kernel)
def wseg6q1end51 : List ℕ := [0x200d3321055256a7da105541263b8dc8f4683860dc8f22f7752985e244ec7c985e9313fdaf086500cbb78c8d556a05f8c8d4133f69708f4691411708f55dfd62640f9313fdaf04891bcab0f0485780a6b409822f77529899244ec7c9899932c05ba886502a7bdf08d5587c65f08d4899ca824979174e70d80e9313fdaf04391bcab0f0432023b4f08552580ff7085555dba40780f932c05ba84891d4b31a848,0x1e7d966c49c7a65cc9688e592df4f489a5770646a09d8990c7a508e7671424e09a7a65d56088e592e0f5289a57706d3409d8990d06f08e76715cac09a4b76b8f64864b7498080445e121a048543953f5fe09b4b74d58e0445e1222ce8543954192609b1e7f1d024862ad4a52089b68da3b258448ae761b30542ad4c84889b68da78ab8448ae76a7d054401e8d9142a,0x4e0f2e410814f6680e10814e0f247d4604f66771d46048998febc9466bf8fa949a6816e24949a2779b54484824cb10048482b2bca57c9a2c831cf7c9a2ad3ad1bc947ab7e845c607c0f3ae5c608fadf9110488cff53d1048932c05ba8946be1137f8816d38661f88166834aa58942ad3ad1bc9e2ad3ad1bc5a48998febc5a5428ba20c48517a14e0c4866834aa589e71eec4944486f401f544482ad3ad1bc45297c5a7bc45,0x79144c728827a7403500a041263b8dca17e90e7684658acc502c88e84fe929ec8d7ab479768817a74033748e4f9ad366c957e911b9d4576dc2a7f58618cff53d1049932c05ba8a188297df94818afe47f808280e4309c49541263b8dc9f046609fbc6554ca54a1c5780e4309c45541263b8dc64065e5c9e48d932c05ba89f4f9ad366c556dc2a80e4495b46dde0c46,0x932c05ba89f91d4b31a89f381a475e8a336c2f4be8a346fd294e88845a5d6ae888668341db8a56fbca52e0897671424e089932c05ba89e2972b6bc09b2aca095c09b46fceb6e85f45a598ce85f454b70ca4a26f258727863707cd9c7863932c05ba8a443f41e2a483454b70ca483487926a68902aca095c0960ce386fa46e487926a685649e9f5fc459932c05ba86d932c05ba84a91d4b31a84a,0x932c05ba88a85c2cb7a88a7284d4508a6651b9a108a633f29e01495415bd84149580dad6d00a7828ca806c946753c2e80898f8f71a80892c0c862f04b89ed1def04b2c31428408f8a11da4408f62279283ca264286c4cc477191a68cc47932c05ba8727284de14483651ba3d44832c60b7688628a414f28862616907b3891932c05ba858]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end51 : Prefix d5q1 d6q1 ar3 51 :=
  pushBatch wseg6q1end51 seg6q1end45 (by decide +kernel)
def wseg6q1end58 : List ℕ := [0x338baffb8a034e3029b8a0025d19bdc6607ba643dc666662fd1d49c59c2c0254a65c7165654a691d13b6886593288e088653891a9b78603b404ef786091d13b6885793288e0885791859e1d02b623ac3b288b67980e3288b932c05ba884932c05ba89291d4b31a892415a1b6e84e480eb88e84e932c05ba89760c394fb0a36778321b0a3932c05ba84d91d4b31a84d,0x932896d28a191d144328a1932c05ba8a191d4b31a8a1818b14c548c85910ca548c8191f29548c8597ea7548c932896d2894932c05ba8945d6fe646c6764248366c675d7da1e6c6764323f06c674a3f9c4e4584a50c6d64583422877c0983ad7249c098932c05ba8a4932896d284f91d1443284f932896d28a4932c05ba84f91d4b31a84f,0x593b221ca10af0fca1ca1059adf02c690af82982c691bb8945d4a7475dcef2c9d48b52192c9d475dcef2c6848b52192c680d070ae4c940d0e37c5c5b681860b507376ad9d75859135a5b0ac8c1cbd9d6ac8c932c05ba893932c05ba88591d4b31a8859323b6c445191cc6424451932c05ba8a548b52192c99475dcef2c998a39ae3a85090ee4b5a850,0x7a4062c4ca97acb1694ca96c0dec21ca87dc055f0ca27e8f0418ca27d349a74ca292d8967606a7d7b53ecca292b6994a06a6c0deec4ca87dc0550fca27e8f0337ca27d349993ca292d8983806a7d7b530bca292b69b0c06a6c0deef1ca87dc054e2ca27e8f030aca27d349966ca292d8984e86a7d7b52deca292b69b2286a506145fe4aa,0x381dbedf09136c66c3f0913681c21f0914753673d0ab48aab9dd0ab488864cd0ab0d0efa02cac9185b378891902e60d88918fe9b6b889145d9bf8d06c488864cd06c48aab9dd06c4753673d09048aab9dd090488864cd09085c2b6358a948aab9dd0aa91d4b31a890932c05ba8909309b0aa8902c5ac16a8a9905b0b6a86c9309b0aa86c932c05ba86c,0x47517e46cae48a8d0e6cae48867bd6cae250f4d2f4962a6c97af4962ad396df49633f95c6c4963956a6ec49639bda61c496250faad74962a6cf5574962ad3f4874969059e3d046b9308891046b932ade2046b48a8d0e6cad33f7d72a096395521aa09639bc20da09645d7d696c6b48867bd6c6b48a8d0e6c6b,0x2836bda04722c3cb5804722c815fa047223933e9b06d2a47dbbb06d2ad12ffb06d41602f6506d4814cc8506d489e20c506d2835f9888722c3bf1688722c809b888722adcfdda8ad54e9066e87258eefe4e8725933a86e87223939d3cc6d2a483a5cc6d2ad18e9cc6d57900ac08aa2adcfdda8aa5046c480c6d56fb61a0c6d5784b5e0c6d416159ec86d4815f70c86d489f4b4c86d2ade85104aa5047906686d56fc2d8686d578581c686d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end58 : Prefix d5q1 d6q1 ar3 58 :=
  pushBatch wseg6q1end58 seg6q1end51 (by decide +kernel)
def wseg6q1end66 : List ℕ := [0x932896d28a6932c05ba8a62ad98ef28a32adcfdda8a309bac66a89209d2cec28922c6279784ae0962ad17c73470feb60c742ad98ef28a647135a48c742adcfdda8a65916adf88ab5916adf886e2adcfdda86f2ad98ef286f47135a48ca87209ce4a8927221d6a28922c6279784ab2c62797846e932c05ba86f932896d28a3932896d286f932c05ba8a3,0x91d4b31a8a7932c05ba8a79309b0aa8a70a679fdd8750e6d97bd8750eb241dd8753fe2cf260a547eebee60a5489a68360a53fe2f24e07147eee20e071489a8b5e071416009b08704814a6d0870489dfb10870932c05ba8ac504651744a456faee944a4578442d44a40448365cc930c54261cc930cffcf6cc93,0x251b200ccaf23e6d244caf3cfc153ccb044930f7007d44b404f007d45f60e6587d92fe5972035456d120987d92ba5f1a0353cfc19a1cb0449312f407d44b4087407d45f611e987d92fe5c15035456d158d87d92ba61bd0354f49cee24ab45f6133b0a5456d16df0a5506145e7cab44931450ca544b409d0ca5,0x41439f06c7746a0e986c778eda67db83792e05fbb83748b50ffec932972bf860b02aca12260b02aca12260762972bf860761d8289778a80ce2a0874b15f01c19ec77645f0c1ec772aa0d700caf66733296c930ce2c3af4ab486e4b6f490932c05ba87691d4b31a876489090c84af444d7a30037485372100372ac33b9ac90,0x297c5a7bcb22ad3ad1bcb23988d4984ae2adb9b6647a298448c647a39a100280ae2ad3ad1bc962ad3ad1bc7a297c5a7bc7a2adb9b66496932c05ba87a91d4b31a87a9323b6c44962ad3ad1bc36297c5a7bc369323b6c447a91cc642447a932c05ba8969323b6c443691cc6424436,0x1e6c5e3983b1e81e4fe43b394e2b7d0b268ca8a9fc3b478cc137c9d1bc6b364c9d1bc1ca9c49d575f77638385777423a038481227450b0394e2b7d09b395da75d49b394e2b7d0386623732b8b093288e08838575f776389b93203f1249b395da75d4386637d7e40b093203f124385777423a09b93288e0889b,0x397bc35d07e3978547507e59e4fad747759f6255f47715598c4347d156ab6cb47d14121c8583c141c693d83c651a8aaf439652bb5374392c62791e4a7932c05ba891932c05ba8a22c62791e4b1258872238a4932c05ba87b6abc9edf03a932896d287b6ad4a73703a,0x41602f650784814cc85078489e20c507847530e4b0b148aa60eb0b148880bdb0b12adcfdda8ac2985ab3a8af2adcfdda8af2abaa8ca8af85c209ed0a92adcfdda8b35046c480c7856fb61a0c785784b5e0c7891d4b31a8af932c05ba8af9309b0aa8af0e8c632d8a9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end66 : Prefix d5q1 d6q1 ar3 66 :=
  pushBatch wseg6q1end66 seg6q1end58 (by decide +kernel)
def wseg6q1end68 : List ℕ := [0x932ade2047f75a9c46047f7542c53047f268f069c8787f1253dc8787fbdfd2c8784d474d9fcb17988f43fcb179ab494fcb17cd01ab0cac932c05ba87f75aaebfa87f7543ecca87f268d22b88787f106ff88787fbc1948878,0x578f3fdb4b37fcaee9b4b3827993db4b3829be8eb4b3578f3727cb37fcae5e7cb382798b27cb3829be037cb3578f8f194b37fcb3dd94b38279e3194b3829c38294b3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q1end68 : Prefix d5q1 d6q1 ar3 68 :=
  pushBatch wseg6q1end68 seg6q1end66 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv6q1 : Expands d5q1 d6q1 ar3 := seg6q1end68
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert6q1 : Cert 6 1 d6q1 :=
  advance (by decide) cert5q1 complete3 mv6q1
def wseg6q2end11 : List ℕ := [0x75a9a13cc0275a5d9650046ece294200c6f35281800c6f2adb5040c6f0f5ab8802864b5ed380175a5da4600c6e784a2b4066e7f2802006751c864980c6ebcf4a54066f087cdf80675047deac0c6ecab0550066f0f5ab8806,0x3eae0d0b40374ffd44d0073eaf6c9b4037500dbf900750f4b94480f7507772a00775087ed60078c8f8ca2000510f725280f8c9b02dc800931cc1ef802931c6a0b802,0x932c05ba80391d4b31a8036cae2d5940776116fb94072ac33b9ac0f9323b6c440391cc64244036ca76128807760aa3888072ab1dc5d80f,0x606c7ecfc09459a0a4fc0971a27738c08606cd6b3c09459a6233c0971a2cf1cc0884fd421640892667c5640871a2cf1cc05498169620008c8f8ca20005189f4c60064420ba86006822f158400051899ce2006442062a20068230ccf8000,0x49944a7ac078ca26dbac074a1d9ebac078d2bc1fac0782143f69c00830492d9c00499475fc4078ca2993c4074a1dca3c4078d2bed7c407821411f940083046569400,0x679505d0c0e9314009c40a7501a61600e459ea402c09750a0a5380e23d8eaef8039313fdaf00441263b8dc0c6ce02e24c039313fdaf00c679d6a0e40e45ab3a5f009,0x932c05ba80e91d4b31a80e6fb4563580b7668f35580b932c05ba80d44661a41c0949c364c1c0991802c53808542c2908c0c517d83c8c0c45cb1f840064879c4c40064880047680f932c05ba80791d4b31a807,0x91d38b8040f932ade2040f9308891040f9059e3d040093088910400932ade2040091d4b31a80f932c05ba80f9309b0aa80f905b0b6a8009309b0aa800932c05ba800,0x81c8957881281a9b67a41181b7759e41181b8259341181adf160c1176f16d4802f91c3e1c802f76f21d2682f91c491a682f81bbb084c1176edff4102f91c073c102f76f58dd082f91c8025082f81bc6079c1176ee575202f91c0cbd202f76f5360302f91c7aa8302f81ee58bec7e85ae8b400109317c580010,0x4035411fc164795878fc5a60fa94bbc1560fb44b0c1547a3977945a2c772d5603b2c78352f03b60fecfa24152c6dcd6503b76715c9103591c8025082d60ff7f974152c6e7d7083b7671b48b83591c7aa8302d92bdcfc1c714924ed8e418931efd0c814,0x2ced308b01b58294e03c19402fe17381a402e814601a2cf833fc81b582eb758c198c3310ce418931efd0c8149317c58001034689ca202c931efc15022346b5c5f82c931f54260224035410701a345dfabf82c9327e6f40225f816037c1791c802508304032d97101a346062af82c932896d28225f82688141791c7aa83030]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q2end11 : Prefix d5q2 d6q2 ar3 11 :=
  pushBatch wseg6q2end11 (beforeZero _ _ _) (by decide +kernel)
def wseg6q2end20 : List ℕ := [0x4029019741e49129d1541c8c29a091c1f8c2b00a8c1f7d48807945a8c29a091c268c2b00a8c2660fecfa241d7eed4f680259327e6f40238dd3a058c3891d4b30403160ff7f9741d7eeae7e8825932896d28238dd190a6c3891d45b368317bc36813c7f8dd3a058c19,0x932896d2815932c05ba8156faa097d82a6fb4563582a932896d2827932c05ba8275d6fe646c295d7da1e6c29917cbd6b83691802c538366254352a81136c2f4be81f932896d281d8295cd3f81a36d41f4681f932c05ba81d82993c2781a,0x134a5b83c281cad9de3c286cb391930377616d3f30375e8d5e07c1e5fe4b0a7c1e2ac9e0f941168d29718c1b6cd88ef8c1b134b218f0281cae63ef0286cb0ec8483776142ee4837,0x6d66f2048166ebe44a48165a0593c1c2b5f62de41c2b1e8acd2842b23e817a842b5a1c759442b5f79c01442b6d7a86280396ed1d8c80391e87027e42b23e44cfe42b6d6770ee8396ebec38e839577faeb6012,0x3c2ce122c2b5e2ebebdc2a4923c79d4263d1188194298a63aea0828569e0ea0825932c05ba8238a54025502491c072e00218a63aea083b91c7a9a202f766ad5c1c2e931f542602d60e6c74a4278a63aea083a8a63aea083491d1441c0202bf7243943380ed2debc6b4f4401b782c932c05ba822,0x3c308b848394d6d5973c388ded7ed1437931f55070313f2319ba0364d7421fec388df9ba72c37932c05ba8318d3dd947835931f550702f931f550702d2b1fdae303491c7a9a20208df9ba72c333f2d9e580362b172a8d03491d1441c02089f730ed032931efd0c8138ded7ed14333ca2fc954176b20d472c6a931f5507030,0x4c19769f0404ac06c8b0407e34db9444180e4309c4414c1cda0383f4ac3cfef83f8fc711ab43e91d45a55822932c04d9822620abab583c91c7a9a203064babf8583c931f54260304c1cdca683f4ac3d29283f8fc7128c43e91d45b36822932c05ba822620abc7783c91c7aa8303064bac14783c931f55070305f74adc243d,0x402903594463c20fc214464923c6bc4473d118738447887444bec458dd39e96c458fc7127384991d45a55823932c04d9823887444bec4891d45a558318dd39e96c48932c04d98318fc712738444ef2ee58842585840108425f74ac65843887444bec6c8dd39e96c6c,0x86c1667d44c8c20c05544c3ca2f89584b44aff00184b8c20bf7444a8c20bf7444d91c7a9a203186c1659c44d931f54260313ca2fc1984b44aff38584b8c20c05544a8c20c05544d91c7aa8303186c1667d44d931f55070318c20c0554503ca2fd7646d44aff4e246d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q2end20 : Prefix d5q2 d6q2 ar3 20 :=
  pushBatch wseg6q2end20 seg6q2end11 (by decide +kernel)
def wseg6q2end29 : List ℕ := [0x562c213443c3c032ab044d179991870488529f2904344a42f76002e2a91904883b3bfdd2eac4f25cbe91cc4253a1963503c7775a2c885b1cf685af0487c6b7b8344e49dfe35f04d7780f72c84e2bc1c03f43a2be7843743b2bdd3735033268044048332c5bbed04422c5bbed04327a7061164342a919a0c43a,0x5779479a8335621f4fa83341263b8dc434683860dc432adcfdda8332985ab3a83348998febc3d0598e8a0c430af63320c4309be88fe8509313fdaf03391bcab0f033380f1d2cc515ef3794cc436450c3ccc432ad6e2f7033297f90570338fd399ca8500d0c3cfec3d6666cdaac3d578b34c28335633e22283345524e9a450932c05ba83391d4b31a833,0x441ca617c69932c05ba8522adcfdda83b8577438a8240598e8a0c5449332933c4449557e43c3e7fb7833b469497eb123c492adcfdda852590fd028853892fd39f4347632d2354350e450b1e84a2c0eee118242c5b9ba84537a4934bfc34497eb13c835932c05ba83b,0x71d2ec8d82836b7e4eac5241263b8dc577b8d949ec6e6f2587278557671424e04e296e9edbc276dc2a7f58376447047404d8fccbbfa8569022f4f6436932c05ba84323e4adb0c25932c05ba84b6ca2811a43f6dc2a80e4456cea9a22438,0x29371ba84e0a9f617a84e932c05ba85791d4b31a8575c0fff9282a641bef5282a1becfb32c70578b34ac0385633e20c03845c0d2ffc46486f783fc465787c4cec40578b34ac0485633e20c04829302a2ec59932c05ba83791d4b31a837,0x932896d2829932c05ba82957e1a3ed85985c2c2b086f85a06da0856517a5b4505385998fd0856517dca2d0532942ab7843629461a604360d0fbe5bc58517a5b45042517dca2d042932c05ba850059c966b84c4936b292841932c05ba847932896d2826932896d2847932c05ba826,0x7fcbb9808547fa964708548eb4b92884f8e92641884f7fce711a82b7fac1c0a82b8eb26be784f8e9016d784f93088910439932ade20439932ade204517fcbc34442b7fa96e3442b9309b0aa839932c05ba839,0x4d472b7a85d56ab75f705d47aa201ec5e3cef32b3c5e4d53846085d56b87e7805d7f5fe37185c91c072e001493181d7a8147e0f1788069931efb340227f66c22286991c8008e82247a02dd745e7df621718699324780c02277c3545385b3ce38968c5e7f4dcc0c06991cd7d668227bcaabf085b,0x3cfea5c345f49129d1545f4923c79d4613d1187bf4618e49a1254624ef2ed1d85358583f2f8532b7e29bd0602c69753a0529324780c02377c3516644e20c2e5388602b11cb3d05291cd7d668237bcaa90344e7bc6d6fbc7277bf7eee472]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q2end29 : Prefix d5q2 d6q2 ar3 29 :=
  pushBatch wseg6q2end29 seg6q2end20 (by decide +kernel)
def wseg6q2end39 : List ℕ := [0x3c86a096c6386baad26c623e719449c623de211ff8623de5918645c3e53169dc5c7acef1e445c92b9b1f50626ca2b88482e6be9ab7402e4603a24b8628730832802e3e2e5d3a82e4568cba406286bb707642e3e72579942e,0x65e15be47485a06da0866203f5ebe852058cd451c157ca8f8b7028932c05ba8658afef74f8498ca01f55448932c05ba868932c05ba84d932c05ba8297c6bca9d45d932c05ba85f7c6bca9d425,0x2d128d09c152cf3f5f2c6507ba643dc532c83d62506259c2c025468371b491cc737794090cc27777571f5c6443552dd9c423b6a319f8447a75080142a8577438a84a59d8e05a8674a2fedefc602b767eaa826932c05ba85a8577438a861932c05ba85e,0x895650324541eafed5c0635b5657abc545b5657abc16652c0d3404f652c0d34054652c0d3402b932c05ba8545b5657abc4f932c05ba82b8956503242b652c0d340165b5657abc2b,0x29a6656286b2c550aa286b29b2dbd50692c6181150696675863b8707e90e76846e8545848846e6fbca52e05b7671424e05b8faa8a2906a8cfbe4e906a3a0eb78343c3b660a2343c8fccbbfa86f932c05ba83d93203f1242c91c8ec7242c932c05ba86d71eec49446c6f401f5446c932c05ba81791d4b31a817,0x623839b3c743483415bc733c092bfbc721500006247138ffc9c285c70f8640b07492ff0a318698ebaed11c6b3a80af11c3e590568b401859aee2e1c726cdd767d42c1b552525c6935de6f0103c22f4f6a302c07decec186b77023e9a83e7fc6e3828738fbc15f803c,0x829614af85e813ec20f85e194f8a1cc771d5581fcc7783141d7085d85c2c2b085d4f637ca547679a74b24c72805be844c724075f6fec4157890af18780d0fbe5bc4048b6663b86d932c05ba81991d4b31a819059c966b83f0af9e0eb83f1bc6f5fd075932c05ba86c91d4b31a86c,0x29fca2d0c1a7a740050c1a2acaa130c1a7b41feb0c1a7493205f07381fc5a9f07374b5756f073821eafaf073614ce5c486f623d393486f4a5242ffc788d60663fc7880e380a5075818f29f507518485928c5e5b567c68c5e1938ac98c5e5c46cfd8c5e30dccad8441312174f8441,0x932c05ba87491d4b31a87491cc642446e9323b6c446e932c05ba870046b335285d0dce75b285d932c05ba83f91d4b31a83f932c05ba8409323b6c441b91cc642441b76fdee8581a75a69be581a6d34bcdb876932c05ba87791d4b31a877,0x91bcadfc4609314009c460578b34c287a5633e22287a297f93444602ad6e5e4460578b34c288009bac1ef04c9314009c47d8fd7605304c578b34c28455633e2228459314009c479932c05ba84591d4b31a845]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q2end39 : Prefix d5q2 d6q2 ar3 39 :=
  pushBatch wseg6q2end39 seg6q2end29 (by decide +kernel)
def wseg6q2end50 : List ℕ := [0x932c05ba85f381a474807c36c2f4a80814428076e06185998fd087c4428076e05f932c05ba861652c0d3404b4428076e07b4428076e04748f1593844602eee826c46932c05ba87b444db11e84b932c05ba8474428076e01c,0x932896d2865932c05ba8652340dd4fc60234b2a07c60932896d2864932c05ba864076a4cf9c59932c05ba84c932c05ba8588d184d37c791d2f7b7c4754428076e07b5efe890a01d443931f607b5f0fb39201d,0x932c05ba85575aaebfa8552c61cf3544576248f954450fe0189f46559a2d8ff46570b5f77085941750e7e87c8b37cede87c282574e301d8f694f0301d347aa342876,0x932c05ba86659f6255f468156ab6cb45f6bee31434577e0f6f82846621b0265057932c05ba85624573f5d04b621b026747a2b79e4c881f6abc9edf0777e0f6f8281e932c05ba87c,0x932896d2868932c05ba8683e2dfe62c613e4297d2c61857ab2728678577438a86708636f4f056087b77a70564423defec474438786ec478d184d37c7d58f0ea00878932c05ba87b932896d281f932896d287b932c05ba81f,0x19184e5246b1bc6f39246b7593f57e47176eb481e471903fd90e06b92ee7e4e06b9313fdaf06a91bcab0f06a90489eda86b92f7441a86b41492c2c87f47fdc94c87f9313fdaf07e5033438647f56e7e0a647f1924831f86b1bd3285f86b932c05ba86a91d4b31a86a,0x3bf56f104743c032ab047435f0751cc7335ed0634c73932896d2872932c05ba87287fc51c846e88069e8046e4980fd7f46c4992280746c3c0881d3c70932c05ba86f24573f5d06d616f5917480932c05ba87f5efe890a081932896d287f5f0fb392081,0x881419da0768ac2bf1a0768ae5142a07691d4b31a875932c05ba8759309b0aa8758814247c8768ac2c9bc8768ae51ecc87691d49dd5875932bf07587593099b65875044826e4c800c5416a4c800cffbff4c80,0x37e06e3ac776d85573ac77388c178ac776e31008ac772c844189c788a64d949c7818485928c815b567c68c811938ac98c815c46cfd8c81499388568778ca1ab968774a1cdc968778d2affd687782131f9d8788303730d878,0x628994107904d4b5890792d13236907906289be407904d4b82c0792d13260c07906289c1107904d4b8590792d132639079,0x1351912c87c1cb4d38c87c4ec9ada547b56d59d6547b1351a76907c1cb4e9c907c4ec9812c47b56d570ec47b0414a74cc7a0ac9446cc7a39c3aef6c7d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg6q2end50 : Prefix d5q2 d6q2 ar3 50 :=
  pushBatch wseg6q2end50 seg6q2end39 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv6q2 : Expands d5q2 d6q2 ar3 := seg6q2end50
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert6q2 : Cert 6 2 d6q2 :=
  advance (by decide) cert5q2 complete3 mv6q2
def wseg7q0end5 : List ℕ := [0x932896bc00482fd40ed00285abe62d0029315206d00282fc27e540385aacd254039314076540382fd2f8600385abd4c600393150f0600376eae94440191bd5dc44019314b0644018300b89f00285af5ddf0029318981f00282fd40ed00385abe62d0039315206d00376eb016fc0191bd75efc019314c88fc0176eb594d00191bdcdcd0019315206d0019313953780083009e8480285af43c480293187e0480282ffeeca00285ae940a0029317ce4a002,0x82acaf3cc0f92fa46e540e85c2739440b932badd440b8273164680d85c2739440a932badd440a8272be4e40d85c2cb7a80a932c05ba80a85c27394407932badd4407926b448c40520674a9f4812c6d54fc0118a4decbc011616c162140c76f6cfd640891c9445640876fdbf3a40691d033ba40676fec6e880691d13b688069326309700161f1a36181485c27394409932badd440961ee8c6441485c2cb7a809932c05ba809,0x81555c9cc19614f18ff41572ad47188137605c85f80790d83cdf80772ab8fa24137606d00940790d944894077605c85f81090d83cdf81092c74a298016160be9341580f22f3781984ed2a8a012925664ca01284ed2a8a011925664ca01176fdbf3a40791d033ba4079255b50680576faf75040791cd6bd04079256bcb040593228f2c40184f0a23c0119259dc7c0116206309a01585b75cb6411932096f6411620897df01585b704d481193203f14811,0x12ef29eb41819a3c70b4181303ba9141819b857b141813014a8b41819b5e7ab4187223dd7d01591cc64268119323b6c681112fe105f41819b2ad7f4187220775f01591c8ec7481193203f1481191d3fa86417932b4d26417720d527e41491c8ec7480993203f148097221fd8241491cc64268099323b6c680971ff595841491d13b6880993288e08809931b346800272066be441491d4b31a809932c05ba8099317ce4a00275aae330816770235d0816,0x1e46f3a641a224ceb8641a1e5ef33441a2264eb1441a1e58b39841a225eab7841a576293f58198a5b8534012926774f40121e55823641a225b7a1641a575f2dd78198a4a750a012925664ca0123676ab4340c3687cd0140c3685051740c932630970033681c22140c9315206d00383141d7081785c2c2b081783136da641785c212e6417]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end5 : Prefix d6q0 d7q0 ar3 5 :=
  pushBatch wseg7q0end5 (beforeZero _ _ _) (by decide +kernel)
def wseg7q0end11 : List ℕ := [0x6a2a0aff41c6b815d9f41c2d248e2e41b2fd3336e41b2d25edc2c1b2fd49302c1b917cfb0a4138a392f4540790edcc6540736766a934152d160f1641a2fc4b45641a680a6bdb40e91c9445640b932096f640b5780735280d91d033ba40a9327865a40a57817aea40d91d13b6880a93288e0880a932642580036b815d9f4819318981f0026b81b575c186a2a62d5c186b815d9f4186a2a0aff418,0xa3ec2fdc0f0ced683dc0f0d0fbd4dc0f45d9669b00f48880bdb00f48aa60eb00f280c589e80f2abafdde80f2add52ee80f2986004e8192add52ee8192abafdde8194a5077fd8040bb86aadc190d0fbd4dc190ced683dc193b69cf5a404905af62580f93099b6580f932bf07580f,0x82accf2442481fd893cc2385bf3e6d021932878ad02182046f0c42385c2cb7a821932c05ba8216240f99a882680ff2a1c2a904ba161c2a80d5a1f382285bf3e6d020932878ad02085bf3e6d01f932878ad01f9290396281d80e33b0902285c2cb7a820932c05ba82076f677de01f91c8ec5e01f92931b0d01d85bf3e6d01e932878ad01e92f73b06405624f05e98826817167e42a9052c53e42a926899cbc2567adf2b38338fe9a173833,0x6239d318c2667971d98c26625207bcc2667af523cc26623d3936c26679a83b6c262c77765d4258e7ca6558338fd3f8f5833624ea19ec2667abec1ec262c6d5e8e4258e7940210338fd092c1033623d2badc26679a762dc262c779266c258e7cd9930338fd42c330332c754e52c258e95c66f0338fed190f033624e79fb42667abc47b4262c6d57c9c258e7961f78338fd0b4978332c7c124bc258e924ed38338fe9a173833,0x8314263a82985c2cb7a82954e8cd7cc2858eec55cc28830bd74682985ba7c868292adb1ff2c2391c3eaa8821931b3d4882154e5675ec2858eb5f3ec282ac9c0aec2391cc399c82193238c3c8213c09532ec273eb7f86ec27486f784b02291c8ec5e02093203efe0204881f99902291d13b5202093288df20208fec26a38828fe7ff298828e90209b4268fe7733b426,0x280c038a8242abaa8ca8242adcfdda8240a3df03ac240cec957ac240d0eea8ac24280d8ac04242abc30004242ade85104249059e3d042493088910424932ade204240a3e55b0c240cecfaf0c240d0f5000c2445d7d696c2448867bd6c2448a8d0e6c24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end11 : Prefix d6q0 d7q0 ar3 11 :=
  pushBatch wseg7q0end11 seg7q0end5 (by decide +kernel)
def wseg7q0end17 : List ℕ := [0x24ecf81f4ba2ad396df4ba33d7075c4ba39bda61c4ba24ed55c74ba2ad3f4874ba90378ec046348a8d0e6c2f932ade2046391d43b4cc80905a939cc8029841b0dc80280a735dc8033d5821a0ba39bc20da0ba45b58186c63932ade2042f48a8d0e6c63,0x932c05ba8ca932badd44ca1256b149cb6791bc3ce09106c114b94aa06c27444caa2c83dfe44911fe61ad48276cb86d6b8ca4c0e21ee8aa4a50c75d45180db9a1b05140627cc444b6cb815854ca4c0d722f8aa4a511f4c85180d9e2a4c511fe61ad484b,0x721e84ed03272847c6ec3281de533043185a01e8442e930958c442e82674fa083185c2cb7a82e932c05ba82e85a01e8442d930958c442d80c01e61c3067af8b2e8388feb39ee8386816e2494389052910943880e33b0902f85a01e8442c930958c442c85c2cb7a82c932c05ba82c931ade43c0585a01e8442b930958c442b616bea5c4836817167e4449052c53e44461f3df0e88367b176e08448fed25a0844,0x82accf244378314263a83785c2b63583790378ec0434826135a04367e5b2f3fc3690378ec042b830bd7468367e9e79c6c36905a939cc2b62541fcf0358edc004001e49937d990594a1b1a5e45990378ec043385ba51fc8368552fadd436930958c442b67b176e083592e2171001e6817167e435932878ad01e931ad3a14104187d65b859476c8a63459918eec02c334143dc0805946a0f34a85991d49dd5833,0x5d9397e0c436d34088cc4276bc7782c3f932c05ba8398097b5d044185b2183703e932c05ba83858df5c71c858f754a5305e3ca4b95a84064b89ca603d8e2342528208f9d4c8b43c9052910942c930136494205ec4836b03c6eb180b3c3b932c05ba82c67e4952d03a911d9aed81f9052c53e4359308891040791d12ed70068f754a5305d28da869f45a930958c444461ee83b0c6b91cc399c8598fed105b809,0x8f761170c4990205b3784985c2b6358458a392f4542d5d449703c5e5dcd935485e504eef920355874f723c358e9064fe80658dca62b8358eb20a4200691830e55c1e80e33b09045918012108498f79d3a882d913c17b644990461a9b42d930958c442d67e4952d05e8f9e409042a67399b9305e904ba161c2a54eae58f0358edc004001e9168b21580691d009304066145997c45e65440cd885e8b896879c2a61ee83b0c5e64b9012245e8b461df982a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end17 : Prefix d6q0 d7q0 ar3 17 :=
  pushBatch wseg7q0end17 seg7q0end11 (by decide +kernel)
def wseg7q0end22 : List ℕ := [0x82ac0a12c51859f5972c4d5489180885055f3e84c04c932c05ba8489161c0f404f2a7f264504a7669a33644990461a9b42d33846744c4e90461a9b4438feb39ee8392b16508303e930136494213f0fb42b84b3711214143c930958c44204675d1f3c3b91c38ba3c0792bc351d436930893b2c0a9161c0f40844664500145a50c30064c7848172c1285c8fed25a0847,0x8d0d4d8b8586e9e6e60c54797c19f0c5789fdb1b0453930958c44522828aa5485e40eda184c568d1e17eec408e1ba16482c76aa2ea883a910e97e901f6e9e6e60c55710dc61504c930958c44487af683c504a932c05ba82e9271609203e930958c4438930958c44218e844571c85927031f201148f990c6c36905a939cc2b9308891040a91c92b334088e844571c863fca65c605f548a5a5d0796e9e6e60c608ca265ea844,0x6d80ab7c8626ed7fe1c861750a0a6e86123e289acc5f6d84d2f685d4662bfa0c608ca265ea84472223b6245e8b461df982a40eda184c607643875a45e76aa2ea885d91cc399c8448fd8e1cb82a830bacbc85c6ebf94bc85a7dbc151285c8fed25a08478fed25a08446b80a30e85a932c05ba8448fed25a082a76f9c51c8598fed105b8098fe9a173833931b34680116edca20a85991d49dd5833895eb742011932bf075809446a5f5385b3d7b5c0185b8b659bd2446,0x65c5415046546835d4ec5466b32d88c654662bfa0c54932bf0758458a392f4542d20767968c64932c05ba841930958c4441830bacbc863932bf07584d930893b2c4d91d49dd583f930958c443992e21710021918eec02c3f932c05ba839932878ad021931ad3a1412932bf07583790378ec04349308891040b932b8decc0b206766a8c874749583a46120016f2b887469c4f5c861,0x47517e46c6348a8d0e6c639308891042f47517e46c5c48a8d0e6c5c33d7075c45537dcff3c4559308891042224ed55c745528f34da74554887a3710229059e3d044593088910445918f912cc132adb6dadc3f29841b0dc3f48a0aada40d48a8d0e6c24932bf07583f91d49dd583f578442d440d91d4b31a85c932c05ba85c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end22 : Prefix d6q0 d7q0 ar3 22 :=
  pushBatch wseg7q0end22 seg7q0end17 (by decide +kernel)
def wseg7q0end28 : List ℕ := [0x2016e68ec2213834b2c430932c05ba84e7b8df644440932bfcf0856932bfcf08601b9ba80284e3b6078dc064932bfcf084e7b8e196c440932c05ba856932c05ba8601b9b9f3884e3b6081a6064416f63f7013023aa065c224e7f75adc402818b903c351b9b9f388564e7f98d5c402818ca97c351b9ba8028561b9b9f388601b9ba8028603c0885bac142de2778c41403868d24425,0x932c05ba83b91d4b31a83b1ac1fc0003c1d70a14003c3e4b72d6c5747aeb536c572aa420bd822486c904a46545bdeb0a465562e498243657859c2243645bdeb0a441486c904a441279e40e880c0bd75b2bc4f0e86006bc4f932c05ba80d279e40e88502646ee4885048965b9a4234899ca82431279e40e881518b27157082501f6dfa45d557cb87a45d932c05ba86191d4b31a861,0x932c05ba84291d4b31a842819382ab84985997a8b8496fbca52e0587671424e058932c05ba8233866764c83739bdc8ec8375eec9b7cc426449e5fcc4239bdc8ec80f1a9170638511be8c3038514e8352ca84353e09d4a843487926a681939bdc8ec8244a5262e740e665fefdac230b658a8cc325f0fb3a8862646cfe28862,0x8597fc0946919a3c70b4688597fc0946e64b4752c07b91c3ffed86a13014a8b4684edadee8c6756d68abe84a91c3eaa882e6209f76607b81858dbb46e932bf07586a4eaf096084a93238c3c82e67aed23bc856242cd39c856209c61786d64a1013386d8b659ba306624d0eaa1c3b9323b6c682c28f4b833c3b91d4b31a82c91c944564068df57e0dc7e89d7bb5bc7e8b42eeca047,0x6d80ab7c86c19a3e8e1c7f0fe76ba547f5761bd0a47a13014a8b4782bf6f43c47e8b42aefb04770cc8add0798b461de30441e8a88b0c7e76feba6d87916fd2a85c788e818f2b8478fd8e1cb84413019ac9c782bf7239bc7e8b42eeca04770cca0220798b465db20446b62cce9c6b8e95dbb4009932881770091e8a83db47e76fecfb287916fd4f42c788e81cefa8478fd9219a84472066330c6b8e95bdbb80993288e08809,0x750664548766b90c28cc7180e41edb47549952c238706a3d9766c7466b32d88c6e932c05ba86a56b8074c45790461a9b4525b5010dac735ca7637ac6f70c6bd7a05091cc399c8489301364942e91d14432872720a3b7386d8b659ba30665108fb704568b73b7f102c5f8329348408b74d9fb0209328817700a58f9ce000842c37681305d9324be7040959b3e396c8891d14432879]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end28 : Prefix d6q0 d7q0 ar3 28 :=
  pushBatch wseg7q0end28 seg7q0end22 (by decide +kernel)
def wseg7q0end34 : List ℕ := [0x830372f709185c2c29a07c5409c0fa8776a1b4661c6828f3319dc5590461a9b4486a1b248b49028826928c7158f9e05e84f5409ee6b0776a1b248b46828f34da745590462ee8c4828ceb48344291d49dd58399324afefc0a6a1b4661c9028829f4cc7158f9ce0004f28ce92acc4291d4b31a8399324be7040a90385e744896a1b4661c7f,0x35bb93e88773441ec388776b4fdc8846869d634d84686b4fdc8847869d634d847882148d90c728507dcf0c7248a8d0e6c2f2257cc0ec4b23d173bec4b3441ec3883c35bb93e883c35bb315fc0c69d634d847d6b4fdc8847d3f25f5db05446863c4b054209a57a2074297445c2074827b5ecb8329038b65a84d6b4fdc88481932c05ba84d,0x932c05ba87691d4b31a8762aca122604c2972bf8604c486c904a48045bdeb0a480932c05ba83118f9287ac3f1a507b1ac3f2aca12260762972bf860762aca122600d2aca12260310a0ea58643f0b65f82643f932c05ba84c91d4b31a84c932c05ba80d147383b086c19d0ce3086c,0x76bd7f358697543d7858692c3c33268692ac28b7686945b76a7d0519160e1c803248aab9dd0510ad4f473443095b4cc3443576e5c2c00f366069b10583acd60c1058542dbb41c58589ab251c5819bb9d480431841f5980430ced106740f9038b65a851827a3924c32932c05ba851,0x20588601c7d8c9853f188f8ca042378702077de6bc7d2ab1821344191c3eaa88388ca0423788f8c9853f18702a9fc22144191cc399c83865a5f9c64809320148a87c720a3b7387b91cc642686a4fb1a8d044e8e8fe7780398fe73a180387221a59787b91d4b31a86a931ad3a140b4fae42b244e8e940ef20398feb619203893207dd340b679c8333c86679fe951c863c0470b148a7fb12d1ac7a,0x932896d286b7e2e7c10c84932c05ba86b7e3559e0c84617c7d0b08118efb75b0595c9ab4ee88518f326430595c9e23d68855b577c6f4252add53320835c9ab4ee87888bdad6c07961790e230875c9e23d687888ba3e84079617c7d0b087932c05ba81488bdad6c08248965b9a45a4899ca8245a617c7d0b05b61790e2305b2add53320151483182f082501f6dfa45d932896d285e79623f6cc865029bab245d932c05ba85e796ffb0cc86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end34 : Prefix d6q0 d7q0 ar3 34 :=
  pushBatch wseg7q0end34 seg7q0end28 (by decide +kernel)
def wseg7q0end40 : List ℕ := [0x932ce8548859aa2c0548867e4644cc899020130cc89583e2148c7e8de30a48c7e33f3fda585c415d37e585c61eee9a70830666b970c8a3c0ba270c8a28d6dea3c606be501e3c6085c2cb7a859932c05ba8595838ca3bc7e8dddb33bc7e62069d15c1428e1ee634606bf011a346009288210c88599fdf90c8885b20308859931b3d4885933f954b285c41628ef285c61f3df0e88361f572fe414,0x48998febc7e8f44b68348b71dd2eed48d64733b2608889cdbfd307948e5c78b07e64733b2607f92b9b1f502672759ec048d6531c6bc48848e5c78b08a89f3dbf94797e4c340b87a54b42f7786051c3242b88c4e6700d58858c7a874f45e50e1a4aac6172759ec0418904f7a0308648998febc5f904f7a0305b8f44b68345b89a7a40fc16548e13b4460517a14e0c6171dd2eed418519d086848c4ed9552f8858f44b6834868d12f73b05e48e5c78b05f,0x486c904a48477809f77c785106d6f988e2aca122605d5f86392548d27f57b7d85c18791b0f88b932c05ba85a0275068a4262ac61344c8977809f77c18647da3458874ee35773c175757133ec842aca122606c4ab9757f4788ca5712308e2aca122606245ca816685c4ab9757f47f2aca12260612aca122605a4ab9757f41855add42f887932c05ba862932c05ba85d7d75f2ecc8d932c05ba861,0x932896d286d07c64666490932c05ba86d07dadfd649092a186f307e92a864c307e932896d287b932c05ba87b5e975b6d8407f2e50b908f5e9e393d8407f3f7b4108f68b59dd705368bfea8f0533f210885083932c05ba814202b27a380d25887223831932c05ba84c932896d283d760aa388873932896d284c932c05ba83d761bce10873,0x932c05ba86e85c2cb7a86e74d0556149182398fa14916566bcd4c7580393154c7585c2cb7a843932c05ba84380abbf35030926d230886e8503e8c886e74d0556143e82398fa143e932c05ba80e022fd16a87f0f990baa87f7542cfba03e82ac09fa03e65d94ab507580abbf350758503e8c8843926d2308843926d230880e80393154c30,0x3bed116a46516b5dc924654180374849107a87b8f092932c05ba893759a2e3ac583a457bbf09220c02662c583c933c48c80620c1c22893620c1c22854932c05ba85420b2eca547c852e50f8c1b71d42b40c1b6494856fc274180374843c341a6bf047254da5d0043c6240285847220c02662c8b759a2e3ac784180374841720c02662c78]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end40 : Prefix d6q0 d7q0 ar3 40 :=
  pushBatch wseg7q0end40 seg7q0end34 (by decide +kernel)
def wseg7q0end47 : List ℕ := [0x5b489c0bc3b07f62966c757f9630ce01b3fc3688a42848998febc735938f68d8567b47352b48f80db0ea40182c7741060564eaa7f6908f6e3edece09266b3900ac942c77410609589c32cd6479932c05ba8733d80a19343b8e2342258755055537609248998febc5a3fc3688a48c48998febc3a6aae82a787048998febc6f932c05ba83a798155c1070540f0caec18932c05ba85a6bee9c18079,0x2a9fdd0ac4f47492d9c04a47492d9c09247492d9c057932c05ba895932c05ba85559d9edaf87d5792a44b896932c05ba84e51a7d38581c5792a44b8648c9d66d5c1a54b0c0a842959d9edaf89047492d9c03e54a85c6ac415792a44b8710a0eda4243f5792a44b874932c05ba8934123219a4424126908247651a7d38588d4ab9498d41851a7d385887,0x412632b64935002a56745033d7075c493350d725f45004dd91b8497350d135a877932c05ba86385ba7c8685185ba7c8684d5003c91a87758d130f84282258912041a932c05ba85185ba7c86863932c05ba84d2fb6164e41a2076af8cc96905a939cc65680a8028c652fb6164e41b0f6ae82f88e,0x455623f4496451490e5c968eb2ba0e8c37cca30928c2662e7d8a0cd66758eef0cd410eeb334969161a6d98c39185b3620c38b480899098465cef9649686a38d8886662284ab08cd8227d6eb0c2651e48e08cd3fa80804c968aa959e706662064d8b4cd64b53a564cd824b8b8d4c23ed6f2a54968b53fb98866,0x54c887b50b62f9334738bf67e9a1ad8cb48aa85210b509babc658be4410c78c0b55feeae0d8cb379192260bf029c94a14908e92579d86d0dcb10758be932c05ba86d03d4e7f64908e92579d89d8e92579d876932c05ba87629b3de80cc8352e47580c9281468364c8,0x5916b6ac09732d25d970ca6236c2b9c93791bc3ce0770628902cca117cb6968c930628902ccca668238504a107fe8e26c726bf119560930628902cc6907fe469bc7732f8eaa2897668238504696151790d0776a3acf83877306289fec93614eb9fa872,0x852acf8309f852acf830a174d80c538a08dd6da6c09a7687819e09c6ad0ae304a0804b84d849f932878ad09a6f4d570589c74ec60ac49e72b79c9a89e8df603624998241658389b74ec07fdc9d7160491bc9d8b659ba3098913c06bfc945f3fe0fd41b89f75ed280a92f768d0c0a9168cfca8067a2602a8c8b8241658381892f74602c098241658388b7a2602a8c18895ecc9d809]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end47 : Prefix d6q0 d7q0 ar3 47 :=
  pushBatch wseg7q0end47 seg7q0end40 (by decide +kernel)
def wseg7q0end53 : List ℕ := [0x61eb839f8a27a4bf85d8ce7a4bcecb0a08244b1000a08dcfb93289a9159c8f109c7a4bbcf38a08244d46b8a08dcfd40109a9159bffa09c7a4bf85d8a082449ac38a08dcfd06689a915a07c889c8244b10001c89ab08f080b92f75e2e40b911c79e88087a4bddd28a08244b57b8a08dcffc9c09a9159f61e09c8244d46b81c89aadd4200b92f73b6040b911c4e3a0088244d46b8ce2887767f016,0x8e95c68589d8fed192589d8e92579d89d8fe9aa3d89d30e6b6ac4a038f2a66c4a030fb501c4a039073fdc4a02f47840eca0375373ceca02f5c1d7eca037680d3eca08fed19258148fe9aa3d814932c05ba81491d4b31a8148fed192580d8e95c68580d932c05ba80d8e95c68589e8fed192589e932896d280d8e92579d89e8fe9aa3d89e,0x932c05ba8a185c2cb7a8a1932badd44a185c273944a153c3bcc44a2612cf7044a22c8437c60178a64cf86017932a58158a185c11dd58a14062d4af01a32f99a6f01a827a532680f6151790d00c932a002f4a185c0c5ef4a140627cc441a32f9428441a8279fb44c0f614eb9fa80c,0x72b77e7509f654e443509f7295296509f652bef2509f72b61edc09f654ce49c09f7293c9cc09f652a8f8c09f72b7130bc9f654dd8cbc9f7294bdfbc9f652b83bbc9f72b5b372c0e654c7932c0e932c05ba80e9309b0aa80e72b5b372c9f654c7932c9f72935e62c9f652a2422c9f72b61edc00e654ce49c00e932a581580e9308030580e,0x927183d2ccf8256da94cb4826147344b482445919cb42c00de5505289e17615052825109cd4b42bd19ed0c5289b23690c5275cbcdfc0ab909e427c0ab823d5a6acb42bf6c2eb85289d75aab85275c152820ab9093c7020ab2bf0a091c5289d13851c5292a3077ac1d8249d11c4b475bdeca78ab909061278ab2be66e64c5289c70624c522c0f4fa085289efe76085292d2478601d929754318cf2b4427c84468924bf88446,0x8e8186618a3929754318c550057c298aa92932ca10c5581c8fc509250167aa90aa582a8972092293f9e4c4b789e57b60c995c1877c14b592975431875929754318ae1d927f2445889d13851c4892d0f50e8205c21e8ec4b592932ca10ae1d9829c6c5889c70624c4892932ca107592e1f3e80209297543188e286f20a206289567d93047]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end53 : Prefix d6q0 d7q0 ar3 53 :=
  pushBatch wseg7q0end53 seg7q0end47 (by decide +kernel)
def wseg7q0end59 : List ℕ := [0x80dd32e4ca45803702bcd08097d8f84c58529f2610c5852a1f094c08f286198074670dd6b4cb98dcfd40106a478023ec4b28adb118982e617229cb4b991d494f50748fba3b4346a47c84b1f4b292fa722342e7658933945389d13851c2192d0f50e8214c1f1c8dcb0577d04ae0b08dcfa4b80a6932878c385789c70624c388daec4a34578fd6862083892e1f3e801f54a2e1cc0d05fd54f2105b,0x2354969c44c28b1e11c44c91d4b31a8b1932c05ba8b15eec543547664499eb547654b0c0a84a4575f65e84a4575f65e8430665f7ca1431578581c44b491d4b31a8ba932c05ba8ba2acbada7024932c05ba85591d4b31a8552aa40f29822932c05ba8b791d4b31a8b727f569e985c2aa40f2985c,0x12c843dbc6e18258e5bc6e7297894a4af769d812a4af505906b843e5864f67843e371cf0b14af3b22e8914af380801d9032711e75880a3767bc0080a36f99a9074a974f6f3874a94e8352ca86e53e09d4a86e9181e3b343248998febc230eae05740cf418bec5c83e4997dc1c83e932c05ba823608fe8ccca965ed334cca948998febc6f47423d4bc6f,0x48a08906050474936660508d443c730b092a186f30b045eac3b587449f0bb95874296ec0a4cae2ac61344cae48a089060714749366607154a86dfecc55757133ecc5932c05ba8318b749ce58aa8e2342258aa917a2f10c322ac61344cb4455375c88824749366604a48a0890604a932c05ba823932c05ba8a891d4b31a8a8932c05ba85a91d4b31a85a,0x7dee44070a97506b5e48a86596dacecc03c9b45faca77dee4407070927b6b38cbd8267718d85489dc8d6c02e5780a6d38ac8267718d8ba8f53f11ccb98dd6da6c06a7d93d59c4b891c0882509a8dd313a009289c70624c5284c758b5caf91d1260d0a69046145dc38729f333a8738c7fddbec4892feebf7c21930938afc2d8267718d88c84d6654ec8684d6654ec8d2878383d861895b4870844,0x8d1780830af8273168a0b07fc4683c8b188780d340a67e5b3d934ae7adcd7a48b088e1fbc6caf91d1260d0a67fc4683c8b28df7052acab79674e5a4b27d2218870ae8730a80d8ab8273168a0ac7d0d27e94ad7f19f57e8ad8b6d293b0a57adcd7a48568e48212902b8273168a0569050669f42b8edc1eec81e8d1780830887fc4683c860917a2f6ac3379674e5a46088e1fbc6c8887ff223f833]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end59 : Prefix d6q0 d7q0 ar3 59 :=
  pushBatch wseg7q0end59 seg7q0end53 (by decide +kernel)
def wseg7q0end65 : List ℕ := [0x5c2d7060cb36590df0ccb37a6649e4ca75d84ba36cbc8dc077568a68e4093c28bb790ed4064a764399536cbc8863474b0a68ce938420bb7a6637864a75d84acadcbc8dc0b5368a68e4053f38bb931b49ad064917a4796434918ee10642b790edbc24a764396d934bc886373c40a68ce8f8730bb91c3ffed8649022d22843490376b9842b790edbc248a7a66378648a,0x2fcd3af14b52ac5f8e6cae092980824ba2aca12260be932c05ba8b0932c05ba8b159d0c261cb6092980824b32aca122604e3eb7bde5cb52ac5f8e6c36578581c44ae270256f8cba2acbada70372aca12260b1932c05ba84e578581c443639bdd1b6837932c05ba8be2aca12260b02ac5f8e6c8909298082426,0x2b702a574b02bf97e974b0063614214b5623043894bd06e1bd714b5625298994bd04487aeacb48ce940f34b98d0b96034b9284d8a63ca73c0463284b228d6dea3ca73cb00c784b28d0b9603483418b07680253431b2decad881c8a3403634765cfecad883edf440365934583b02f3ce658a2c22616c1ebe46d61f572fe46d9309b0aa859932c05ba859,0x589a4fb4cbf8e3f38b4cbf589b576c0bf8e40406c0bf57759cb1caf7fb14b71caf577494f84af7fb043b84af572ae1fd8af7f6690bd8af5933d02acbf8ed8b92acbf4a2e724d4378d3c958d43780ce14450305728d29ecaf7f64815ecaf593587a58bf8eda70a58bf4a079d02c378d15c042c37803253b1c30,0x6e1c929c46f71b063734b271a2cf76cb27669923fcb2711830f28b78816adff82e76aa490686f89dc8d6c02e710dcef58b289e5787a4ab7666604045f766660404b2710dcef58b78827f96682e711830f28b289d7bfc0cab76ad7a0e86f89f15d0002e71a2cf76cb78730a80d8ab8df6036249991c072e002e91c3f70d02e711830f288c8b89834842a7669923fc5f710dcef588c8b7f0163c2a71b0637345f71a2cf76c8c87f342a382a,0x3e9c350d4bd1c3453bd8b9727e35484bf6c8833c44b8932c05ba8be81363ac2cb70c65aa758ae2c82e83bcaf72791ccacba4597c3c14bc932c05ba8ac932c05ba8b21cf24af10bb6cb6a93b4404b89be0f06d78562173c9d393fc9e64368a614da68ad3676ab5c0353954192605624f04e114591ceb068b0884597c3c147e6b20c9c085c4597c3c1426]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end65 : Prefix d6q0 d7q0 ar3 65 :=
  pushBatch wseg7q0end65 seg7q0end59 (by decide +kernel)
def wseg7q0end71 : List ℕ := [0x2994bf7fcac28d805c24ac8545961c46715c52c4709b6bf13fd50ac916ffe7449b28d805c24674428078485f92a1aa1b0ac8545961c4ac446684334ac932c05ba85f6c882a008ac92560ce60ac84f0fa26cac444d82fa05f90b35050c9b2994bf7fc67435e2d40cac4466843346780573028c9b50cadf2c0ac6c882a0085f51ad668c8ac51ad668c85f2972bf8605f92e0688585f50cadf2c05f2901a6db85f856268dcc5f84f0fa26c5f6c232fe6c5f,0x6ac0d1ab0c059d0acdb8c168ff18af0c04d4bdccd85461790e2306848dec6abcbd45d291950705c9ab4ee8bb4ea69e558b2488814a509c4d4bc3aa8b23ebb58bfcbd5c9ab4ee8684433762b89c61790e230bb4ea6853285446e8f93b8708e92579d89e279e40e884a8e2342258ae91c944270ae298291aa04a8005d1ec4868e92579d85e932c05ba85e7d75f2ecc868e92579d861932c05ba8614c70688fc7a,0x17a4cc86ca96cb09e5fcc236d060074c15f0fb3a886f7b47352b4c180db0ea409b609357b4ca9932c05ba86f16545978caf72953ec08bf36d713564695f1273f849f8d5f644c8bf8181be20c5877cafaa70752836bca683e8ca5712307516545978c586cb09e5fc490eb4035449f8181be20caf7d0d3b3883e8181be20c7f932c05ba86216545978c7f,0x501f6dfa4a86c90608c4c354130e0f06851ad4364867519cdc764b71cf23093068932c05ba8a82972b6bc0b0932bfcf08be563b5a7585751ad436489536da34204a15f199fe646e519cdc764be932c05ba84c519cdc764286cae2d59449501f6dfa44c0ea48687c6e88e3d22ac5751ad43648b055add42f88d501f6dfa45d932c05ba85d796ffb0cc8d,0x4a2767138a02ad3ad1bcbc4ea89bfa08f0fe96d66c7b932c05ba8bc395188d10a745d10ad20b130de39b10c48139a9aac5575f54084cbb932c05ba88a4b71b5b707b66c7f4c58531d7a76f94a00ca00bb4ca72ad3ad1bcb2395188d10600ca00bb4c602ad3ad1bc8a48e5c7a3c5330de39b108f932c05ba8b245aaef0ec554933f1910bb6b0e48674452b1fee660ac,0x50091d578c74abfc743cc69328818d8cc8a0fd96ecc87cdd16854c151d6f13107d9328818d8bf8862e5bc06a5fa7f4880bb8688acddca95792c2440938fb35d7346a5c8890024bd91c8ec5e0487cdd168548f904be741439204dba32ca8563b6fba8be88631be009a578073960954d966c364658fd686208398feb1f9082c59b062edc8d5fd8be09087]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end71 : Prefix d6q0 d7q0 ar3 71 :=
  pushBatch wseg7q0end71 seg7q0end65 (by decide +kernel)
def wseg7q0end77 : List ℕ := [0x29ad00b0cc886a274f38c92ac30d764c85f0fb3920738cfef70c4c86cb88bb089e623b3302cc8932c05ba8736ad4a73709e86812e51cc860d147d10736ad4a7370736cb88bb083d8e92579d8735b5657c24c860d147d103d6cb88bb08738e92579d89e8e92579d86c932c05ba86c6ad4a73706c,0x6b6e7e2b4ca8e234aef8c78e234aef8aa4f1f6fdcc6971d9067e068932c05ba8ba563b51ab877204db9d8cba563b51ab8921c2b2e0d8a154b0c0a84aa0ea474f3c433b2abe8e83c563b51ab850932c05ba893563b51ab8742646d3ea85053e0d206843932c05ba8288e234aef88e4c109c2d478,0x54eae5a582782735f0a44b41263b8dc6d6ca742e38a97d356db5cc84c2298a70c53c032ab046d7c5c662044b5051eee88c58074963bcc87189440a8a98e92579d89d3d8289ceca806ef4b4fcaa054fd5054aa4899ca824a8830cf0574848e92579d86b932c05ba86b80e3ff20c848e92579d83b932c05ba83b05ec469dcc05c71967b8c107249ec84c0,0x20317ff68761cf4e9d883f2d21a1fa0cb09373647cbc548aa4b38808d50efe90c85dea49f74cd84cf068f48f3af482678bf65082a01473680ae2aacbd8b4e15b90891e88138b0c6398348e14a0279e268a8b9932c05ba87e48e5c7a3cb5258857af04e28b1e11c44c5fac9d29c9e5dea4a28cbd680ae2aac40,0x572010e49141486a8ac9f2a5fe188cbf4f1cb44307512d5ff7bc6e09adc0ff4bf0a27e579c512836c842ca305ec05648c90720aeab0c255f6a78b86e2c3cb486891474556c5c5141263b8dc4259359cd409f17c1dfc5ca3074a97638a923e44924c75932c05ba84217a83b6eca92c5708134c20402aded4c1,0x66df95024a016c8d6e6cc57da4bc6c07750608f4dc658c8f34d48b9932c05ba87d8af22bb04578c8f34d48717d48826ccb5502ec6f184f8c1d177444d7a4a36914cd932c05ba8bb8f2cd27c47c8dd6ae92cc87db4b2048cc894f7f1109c80d5a1f38c5932c05ba8856437612aca78b65fc8044133eeae740cc894f7f110707d48826cca9932c05ba887245ac9a8079]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end77 : Prefix d6q0 d7q0 ar3 77 :=
  pushBatch wseg7q0end77 seg7q0end71 (by decide +kernel)
def wseg7q0end83 : List ℕ := [0x59d8e05a8a87e2e7c10cc74dc37f4f84d140f8a1fcb859d8e05a87b5864f67844a2c7741060a7394e2b7d0c66aad0cd20c768b17579c714d8a81f58c6400bd9134704fb7255e0cc932c05ba87b8e2342258297e98489b84d298016f644a57d627710d03f1d999d0d04c6c367344158ed83e2871932c05ba8a87d1ada38441459e788eca7932c05ba83a7edea041070,0x9d2c4bd8be087b721d8be087b721d8bc09d2c4bd8bc2788bde904e26316b4904e2788bde90c626316b490c62531c1af8b92be65ecf8b9455375c88834fb479940b8510bcc340b8932c05ba87b91d4b31a87b076a406cc3f0e1edd8cc3f932c05ba8316237c41acc867950e9acc8932c05ba87391d4b31a873,0x27f1495ecaa41486a8ac6e28d7d9d04be45bdeb0a4c72fcd66e34b527f1495ec294d8b31f38901fd85f4f8a3932c05ba8768b749ce58c712d255fd4ca4749582605127f1495eca427f1495ec7583054d48c4f45bdeb0a4c527f1495ec4f932c05ba842501f6dfa4a82ac5ec98cc3932c05ba83b45bdeb0a484,0x357d510147d0742c1bbcb36816e24947d56de4ffb47c92b9b1f50b33498a944c7d06f689a0cb3542d1f350b367323a8cc7d673e488347c3498a944cce92b9b1f50541323967087c542d1f350540742c1bbc547501be8087d12c1eb5087d297c5a7bc5412c1eb508ce06f689a0c54759a2e3ac7d932c05ba8541349b26547c135a5b0ac7d549f72fa85429302260c54,0x4f9a71c14a4932c05ba8c684eda94b8bb0383137eccd1359fc1ecc429c7a03b0cb53e5cb598b3932c05ba8a74791ce340c653e5cb5985520b2ec8c86366d835d24907500a2480ae54d16ff58bc1f3a5c1287b66d835d24af84eda94b88866d835d24a0932c05ba8566bbfac7848f67fcf25586484eda94b8904791ce340b0,0x5a1c93d04c789bb7ed6874932c05ba8687c4e19aa8778e7f758b0965a1c93d04652c2265fe87d8956531f868932c05ba8588b383a0209645a2d9b9cb65bc03194c657c4e19aa8915bc03194cc75e7fde0e8a288b07788074230b6f7707d5f744352cb380eca7bd0778956531f8585a1c93d04805cacebdd08b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end83 : Prefix d6q0 d7q0 ar3 83 :=
  pushBatch wseg7q0end83 seg7q0end77 (by decide +kernel)
def wseg7q0end89 : List ℕ := [0x66829e8e881652b4bee88139c06dae88138691b0e8812feabafd08b2e93685d08b4db1a0e708b4c5a4e4708b5cacebdd08b5b55993d08b5cacebf38812e93685d0ce2feabafd0ce2feabb138818956530908b87ff006908b2feabb1388b2e93687388b4db1a0fd88b4c5a4e5d88b5cacebf388b5b55995388b5cacebdd0812e9368738ce2feabb138ce2feabafd0818956531f88b87ff007f88b,0x850079e08889269b42088816c8d6e6c844c6dbfe6c8484bbf545c8e92252f85c8e6114ad6c4839269b42088d850079e088d178eef340844d33d83408485c2cb7a888932c05ba888614bcca8883850079e08859269b4208856114ad6c4826114ad6c4d053ab732c4d0614bcca88d053e292688d092252f85ccf85c2cb7a885932c05ba885932c05ba88d85c2cb7a88d614bcca888229b30ffa48c6cc1333a48c,0x7338d2e48956add12ac8a66829e8e88780a34c0f8862fea123d0d05cacebf38ce4db097790d0932c05ba887274fbc5b8863c0cc21fc8980a34c0f8870e5a9ab6489867a6a73c89274fbc5b887800ff7f848a66829e8e8865cacebf38873b63629c8d0274fbc5b8ce5929e7d88d08956531f88744840f8a48a932c05ba8868567ffbf8875091caf148a2c14700b8875cacebf38868567ffbf8862c14700b8868956531f886,0x648286a4c70655e40a4c706e097a8cc706ee5348cc792b6430d0b37f0fb20347c92b9b1f50b37f19febb47c92b9b1f50934adcba60c9292b6430d0934af153d0c9292bdb0bfc3280f7d41f04d8108fea704d927178d6432932c05ba8934ab69ecf092803948ba44d932896d28934acb383f092804a734244d,0x6b5c2f234a349e9cc3187192a1aa1b0c61e88138b0c61ed656e5871932c05ba8c6569531afc961e58d05389553c5954f8973be17765c96549f6a308c66b867d1e0a374fa4680c7153e5cb598c61e58d0538c61ead8f26c718dc0303c0a34997e4e687192a1aa1b0955af3dce7894579cf1038961e88138b09574d126f4871,0x26e63a304c4203f617a4c4270653ff4c42b27c34c4c4205548ef4c42c6e0e8c4c427f6daaccc42ac108c0cc42805347e8c4917af2940a52abafdde8c4901976640a520bc588ecc42b7ddcf2cc42665c91a0c48ab1bc310a5291b927a0c486a878910a520b8311b8c42b79b57f8c4265347d50c48a9ab2c88a5291d75e90c486a26dbe8a5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end89 : Prefix d6q0 d7q0 ar3 89 :=
  pushBatch wseg7q0end89 seg7q0end83 (by decide +kernel)
def wseg7q0end90 : List ℕ := [0x5780a6b40cb3683baf70bc66b3900accb09373647cbc39b2de4d0cb0c9be431cbc8fed10450bc66b3900acad3683baf70b12adb9b664b1395188d10bc3eb7bde5cad932c05ba8bc5cab3cff4ad09373647cb10c9be431cb148e5c7a3ccb2705c5e0cbc2adb9b664bc5780a6b40ad]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q0end90 : Prefix d6q0 d7q0 ar3 90 :=
  pushBatch wseg7q0end90 seg7q0end89 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv7q0 : Expands d6q0 d7q0 ar3 := seg7q0end90
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert7q0 : Cert 7 0 d7q0 :=
  advance (by decide) cert6q0 complete3 mv7q0
def wseg7q1end8 : List ℕ := [0x813cf18f0096236d99cc086790b52980862422e198076791bcec00791d144304038269f320c067fd6c52780691d144304026624f40f80591d14430401622948e0c05932c05ba801932badd681691d1434f40d932c04d980d91cd7d64430932badd68308ed97e2382a932badd6804905325bd01892fe5c17418932badd689f91cd7d6449f,0x8fed1925958235473745738fed192580a1cf230931598925905344045588a5f1582aca122604c2aca122603c3eb72713c40932c05ba84c501f6dfa57345588a5f00a932c05ba83c45588a5f03f,0x501f6dfa55c5164670d00a58f0d4bb815435defbac132926a0ad80b6c4f337ac15932c05ba95c086895b655a932c05ba84e2926a0ad849501f6dfa44e813991be414501f6dfa44d932c05ba84d15f26d55814,0x813d46058126210a5d6811804f5d55812856fb51180e92d8ef5180e60ea1813811828a5356421856f5c3602092d8967602085c271be001932babfe001824293f4421854d60cc00192b69b0c00185a076540209309b09402092d8f032810856fb51180d92d8ef5180d85c2cb7a80d932c05ba80d92ff0b2b40c7211718a80f,0x7504dfa90154911d0c141313202ea04148271e97f15b498128fc55015b72b728298eddf20042374ea844c17380f0fe7b8af8ead332f4a91bf0b5038ab40dd101a15e4505fd894a749cb97aa04675047dead5d23e34ed4ca18059ee1fc488ed2f77184192d8ef5180e,0x66829e8e842652b4bee842932c05ba84291d4b31a8424db1a0fd8144c5a4e5d8142feabb138142e9368738145e9621800a45fed74200a480f2671b41138691af815239c06d981523685e0d14116d7a86280a46ed1d8c80a438691af80ab39c06d980ab563000e20ab578753820ab,0x932c05ba8a591d4b31a8a58e92579d9518fe9aa3d9512b211d1a4a82c786fba4a88fe9aa3d811932c05ba82591d4b31a8258fe9aa3d8438e92579d8438e92579d8af8fe9aa3d8af2ab1dc5d812932c05ba81591d4b31a815,0x2046688bcac262d074bcac5998fca3447932c05ba8125c8c4c0344720468d48cac262d2c08cac5998d121c47932bf0758125c8c2081c479038a115828932bf075828]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end8 : Prefix d6q1 d7q1 ar3 8 :=
  pushBatch wseg7q1end8 (beforeZero _ _ _) (by decide +kernel)
def wseg7q1end15 : List ℕ := [0x61054b7e01e716f260f81f71c23b9781f855077e441a92b9b22441a6196853a01e92d66ffc01d855077e441792b9b22441785bf5c90419932896d0419855077e441992b9b22441992ff0b2b40c85bf5c90417932896d04179309af9c81c85bf5c90418932896d0418855077e441892b9b22441892bdd0a500072878bcf81b7295477401b,0x439bb32c82944250799829821c72544287037c9670259309b0940236fd0c999825932c05ba82376fd2c0502476962d020246f3085e54cf930956d7801932babfe001810a4a5a027819a7cb2005913d4b2740171244bac02d916a43dbc2292e3ec8341781939edd8278155d27b8059181f5744017033f7f882d91d1434f422932896d0417414f7656c26,0x61054b7e03a60e2f5fd8396708c07983447ae1a8903260ee4a48c3891cd7c8343756963d8d033932c05ba82c76962d02031932c05ba82b6230d69182f932c05ba820932c05ba80d5561837882d91d1434f42291d14417836856fb5dc0308ead342902a6230d85382e92fe5c17418854d60e289f91d14417835,0x5bc308138405c2a071684046212decc3c46ef2c9043c20896b00c3f930956d783b932babfe03b46f4d7254cf72208c8903e56c063fd006913d4b2740254e9f11e02f92fe5c1741972878bcf83e569e0f038069181f57440254c79c5182f92b9b224419932babfe03d,0x5ba790ccc48208f40fe84756a126d4443932c05ba8416c321a4f4428de1661b0469168a1820ae85c271be03b92b6414f8209168a1820246a8e42d544f54dc357bc057eaf96b60339309b09402c92fe5c174178c6cf6bbc45854d60e28169181f49340d9168a182031932c05ba82b932896d04196c321a4f444,0x539c113e04e254ce6878498fab6e8004d6dadc4b844c7f217fe14439309b0940412923f70f4426f2adb5043c92b69a1480e54fe5519825932c05ba823794ca06cc508fab6e800088fab6e800345c1e9c3284b8fab6e800079181f5744037d53038903292b9b22441a1f32047ac4a,0x478fb093c4a47d45ab3c4a4791bfbec4a47d669dec4a446434cf83d869f1117c26448689df83d86c16627c26932badc000f85060989c4485b1b2d9c44932c05ba80f850818cb44485b3c21b444608da5c903560d24fe9035519d086a81b7e5af74349f7e9fa16349f608ead8b83560d357ab835519cb07001b7e5b4f5449f7e9ff97449f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end15 : Prefix d6q1 d7q1 ar3 15 :=
  pushBatch wseg7q1end15 seg7q1end8 (by decide +kernel)
def wseg7q1end23 : List ℕ := [0x1e13cfb9c501f042329c500c29b4dcc4b0cd55e2cc4b5c331498c219309b0aa83e7778760904f932c05ba83e7846746904f7139d60b4107aec9a9d0457b9843ed04576bd928b82777023cab827620c1c204366250c6404365668105bc1c7fd8bdb7830801d67d7830932c05ba81b,0x5a3982bc4c0b00e2abc4c0d03de9bc21476a533f4374a18f87f4375f0be3e104c64692e6104c666c2a510212985ab3a8062adcfdda8064a50669681d91d4b31a806932c05ba80659373648c1d83053a2683785b3df66837,0x932896d28385160f82503f932c05ba8385164670d03f85c2c2b08114ea1d88804d4881f9f30464eac254004d488fb5930468a379ed98388a3b0dc18380d0fbe5bc1e8a379ed98088a3b0dc1808059c966b81e7b545c54411501f6dfa44d932896d280847048b8fc465029bab244d932c05ba8084712472fc46,0x5b33d6a9c475c8b2949c47930889104129059e3d0409930889104098290954d41f5b33c63a4475c8b18da447930893b2c129059ee72c09930893b2c098290bcf0c1f91d49dd5828932bf075828,0x932896d28390dbbc494840932c05ba8390dccef1c8401943781b42919400933429932896d283a932c05ba83a0dce75b2811932c05ba81e4a52515341f1d2f7b7c412932c05ba84e932896d280784f155ef848932896d284e932c05ba80785028077848,0xf538e7685110218d03851102bd9b4c517fb2f6d90d18019f6360d1801d65204d1826e76a28d071e3cab50b19163660742371d97ded4b1916a43dbc238229cc558d071c175bb8b19185bb2dc23715029264b191d1434f423821c10ac8d071b3ba0e0b1919007ec823714cba408b191d4b239823,0x5bc308138535c2a07168538ddc708b0525818a182963583af67c16357e1b6604d14d74ebc896d2a53415b4b9916367010b02bdafb97cdb4d5296cf16d29c9ed8bcb99185bc278b02bb8a70ecdb7bfe4e3dd2c4f2808a70b2919008e40944f4a5da08b291d4b31a894,0x2abaa8ca8b42adcfdda8b4576db5b08b457900ac08b42abc30004b42ade85104b4930889104b4932ade204b4577064808b45792b9908b49309b0aa8b4932c05ba8b4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end23 : Prefix d6q1 d7q1 ar3 23 :=
  pushBatch wseg7q1end23 seg7q1end15 (by decide +kernel)
def wseg7q1end32 : List ℕ := [0x58eea66cc528e938f6cc5233f3fda58b5415d37e58b558df2a8ec528e84138ec5233dff99f8b5414933df8b533f43e6c0b5415d78ac0b533f987f00b54162c2300b558df21db4528e840adb45233e007288b5414941688b533f954b28b541628ef28b5,0x6636ce1c53620c13588ba81f1c029c53932bfcf08ba066398d3c53620c1c228ba81f1ec1bc53932c05ba8ba0467c46a8b654ca887a8b60467e7928b654caaba28b6517e3459051517e3d23051,0x8927eb06c25026c38c08c32032bdfc8c33ebb64bcc2566829e8e82949fc0e15cd2932c05ba8294dc7870182889536f6f8285cacebf38296f1b3009c518fdc87b642505d999e70c3474d6902cd2274fbc5b85423a01f230c34570016c4258956531f82960378cbdc51,0x461d5d5f45546c90709455893fcb3b0567a36c394d667a5918bb5667a5918bb4d21e75303fd6b22e1d0634e47a36c394cde92e3ec834411e52dbb6d6b22587c93ce47a5918bb4de932896d0441417e6cf112d498a5cb10d749cf06a40d7,0x3ea4145049b2580d86192241263b8dcc44754a714d668fed19258585c9e23d696e238a6c6e8c18e95c68596991d4b31a8cc4c63eebf842932c05ba8b18e95c6858572580ff70896932c05ba83c617c7d0b150932896d2855238a6c6e8c2,0x932c05ba96c2aca122609c0c74cf1f12e932c05ba8c60c74cf1f0bc2aca122616c2aca12260432aca12260c61b5f52138bc932c05ba89c932c05ba8432aca12260592aa420bd8d0,0x24effc64573e56039c9612aca12260db36c1277e8d5932c05ba8980275068a4522ee222799523e008e4a446351e55b883f147383b0859799004a6c575c2b09859612aca12260ef8155b6450d50a0e825e4562aca12260be2aca1226098204ddd5ac46932c05ba8ef932c05ba8db932c05ba8be,0x33dbe48acf4932896d28d8932c05ba840932896d296886cc69929512bbedc498c33c0512ebcbf932c05ba89d48998febc47932c05ba8c668f281d4c5874d45b904de932c05ba853932c05ba848,0x89ab1397974794a627d85a76f9e6da4555f0fb3a88cd45d98b00455443deeee413794a627d974932c05ba8cd08636f4f1728181be20cc716545978cc72934d17a8498181be20c515f0fb3a885b16545978c51]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end32 : Prefix d6q1 d7q1 ar3 32 :=
  pushBatch wseg7q1end32 seg7q1end23 (by decide +kernel)
def wseg7q1end40 : List ℕ := [0x14a39eafceb2389b357d5b05c546c285a7671424e0ec05e73949cc9238a5ada8eb05c546c28e02adcfdda84c23b4b19f4c914ac02ed4e0932c05ba84c5f24adc695b14ac02ed45a1d08f698cec,0x67987d82c575c13fff90f07b4f227c0593e55dbb58ca8d2512e84565d91169105b1cf230930148a39ae3a8f118ec6c070e15f0fb3920f0474958260ca8a39ae3a84d1473a1ec8e16024c31a4575f0fb3a885b932c05ba84d19f86535814932c05ba8f1,0x8fdb8c53c58495460644e51cad9dfa4e5456cc1f5c5866829e8e8f5932c05ba8f524e584aac1537e902ad84e290986db84e6072efd0c152c14700b854465392a6c51,0x6424d330469623839b3c686242866e0687ad80297462932896d045d85a0766a865932babe786791d4b31a86492b9b14345e819a7e7406192ff0b2b45c8193a09f861930957e585c92ff0b2b4197ad8029745f932895ef41791d4b31a86391d1443046091d4b31a86092ff0c0c41863e65632c6663dc097d066,0x5378059b06e54d94d0f06e85c2739686b92b9b22446a7913f8b6c6d92b69a418652b121f4546292ff0b2b45d2a3b33bd46292e33c0745d92ff0b2b41a9309afc98657913fa78c6d92b69b228652b12248b46292ff0c0c45d2a3b390346292e33ce845d92ff0c0c41a9309b0aa86564710ae3c6c6482356e06c,0x932c05ba86685c2cb7a8669309b0aa86685a0766a866932badd446685c27394466930958c446685a01e84466932a581586685c11dd586693080305866859ec8c58661483176241b2f558be241b932a002f46c9307ab1f46c932a002f46685c0c5ef4669307ab1f466859e70df4661482bf8081b2f55340081b932a581586c9308030586c,0x1ae6759206d78c70d5206d1b74984a06d7955300a06d8577409d46792e07add46785988e014679301c84146785bb3af54679324753546792193f6841d855493a946792bdcde94679242ca2c41d92bdcde941c92e07add41c,0xd0c4f73c680bb4fcd3c680d0fbe5bc680bb86bbbc680d6031304690eb783d04690d5cc2484690eb414e84690d0fbe5bc1e0bb86bbbc1e17a85e96c1f1bae5676c1f0d0fbe5bc6e932896d286891d144328680d0c4f73c6e932c05ba86891d4b31a868]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end40 : Prefix d6q1 d7q1 ar3 40 :=
  pushBatch wseg7q1end40 seg7q1end32 (by decide +kernel)
def wseg7q1end48 : List ℕ := [0x5bc6e723c7e63df78ee47d49ce4e0fc779169950b47c7eae308e879932c05ba8728edd44ef87b56963d8d078932c05ba871801b6f4787691d1434f4707eae308e874932c04d9801930958c689e91d1434f42b932c04d98209169950b47a90385e768758d32dcb106f90385e768739169950b42a5d445f614f67eae308e909,0x6211b44708560e7b2c68858c98770e48192b64328080829ba3bb48423e55856c985feb9edc09692d8ef518945f64b232096930957b8894932babe780e245b1ae94988c98770e4835784227587992b643280728c98770e4778c1bd6abc838c1bd6abc77567281ce879932c05ba8728c98770e482,0x82f85ba48208db2f0a4824b3d51164824be8fa66482456ffe6ac9960421b06c9945f952aac9960cb6f46c997fccb7b0c0f8286b078499831004b84995792c064c0f751e260049975a77a404991a336b0c9091a9a6a3c9096aa9c0e09096b10c0109092d92078a109055868221092df906ba10905bf6752109,0x932c05ba87f9309b0aa87f932badd447f930958c447f239b1af309a30defd8547a23bd700309a3123a7a547a268efbfa02180e33b09083818ee459083239c22a149a30dfad4f87a23be77b149a3124576f87a268d448f02180e18392c83818d2ce2c83,0x751e26004848287604048474edbd6c4848256f7ac48458e22c7d07b8e87157d07b591603f907b8ebaecf907b589d2b5a07b8e42145a07b593909b207b8eddf2b207b930957e581092d8ef51810,0x932896d289b932c05ba89b932896d289d932c05ba89d32c82a4107c32cf081107c86d1e86047d86ce797847d932c05ba81140f2d2c4812932c05ba89c932896d2885760aa38887e932896d289c932c05ba885761bce1087e,0x75053c6288874fe5beb088932c05ba88792b6403ac8674af0b3b98558efe81d0c28e910a510b0245b1ae94be74c03a3198558e22d5bcc28e86be77cb02457b1450be7462d14a58523e8cbf94be591606f84c28edd45084b07473ff6198523e55c3dcbe59084a798c28ed2f7718b0,0xa515ae48bc0e5752c48bc281734098c12c1d2be98c148998febcbf47423d4bcbf932c05ba8bf91d4b31a8bf193d5ab68bc1d4352968bc370333db8c13b092bbb8c148998febc8847423d4bc88]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end48 : Prefix d6q1 d7q1 ar3 48 :=
  pushBatch wseg7q1end48 seg7q1end40 (by decide +kernel)
def wseg7q1end58 : List ℕ := [0x9155282888a8e9fa35208a9155282888923e55856d875625ed9796e245b1ae94ef1e8b811f5875784227596e23005ea50ef4c6ec2971314dc6145616f8036914d4ec8edd45084944c5a292296f4db17ae19317823bcb9cec92d8ef51894,0x8952e14a48b8952e14a4b97c5d1f6416a7e0891b29290ba8f9de4897e0891b28a757e1a3d71214fac1f1ed21932c05ba88b799004a6c8c8952e14a5877a7be5d15298155b64516a8952e14a4987a7be5d14a7932c05ba8b9932c05ba987932c05ba898,0x26fa7aa793f911d0ec05698fd06cc258233b363e211f03afa3784e08293d396570932c05ba8966eb9d66e91e4749583a49c577064808b426fa7aa796d558146e448b562cf03448d932c05ba8a4,0x1848115a4cc5faaf57c8c9058cf8204a87d177cb749d932c05ba88d058cf82048e4c7006d3d8265440cc213c81554adbd710272bd19c8a058cf82051e7c6ba7fc521932c05ba8e4932c05ba96b932c05ba8a1,0x203f5ebe96c29223d5d8eb8e92579d89b2cfa85bb4f441263b8dca55cae63e98f4932c05ba8a58e92579d96c203f5ebe89b3b092bbb8eb3c0320ec88c,0x86b996a048f3c0174f78907da8fd3f08b7d8390d108b92b6403ac867a489de4c577b15ec9345786b996a05798652ef3dd6445f669cd8f18652ef3dd7986b996a0564456cbe1a0f186b996a0575449f6ef8d32454dd7efd3292b64328080,0x54b42f7797f2ad3ad1bc9151c3242b98327e84bac5238a59077a489162972ded8324ed6ea6d5f932c05ba85245c202a4cb52ad3ad1bc52280d9562cb5548e13b45236c93f29c489519d086855f88e3fe1cc818694eb1dc87,0x2783fb60892480f803a1898e36bfb28561bc101ce98674d458bbc8a932c05ba92a09bdc76817b4893f9c84ca4058fd0916081f1ec1bc5364bac1628ba1d68085f49345cbe0f6855645f39bc4cd0cb8f4e208f932c05ba813,0x608eada4539620c1c229712ac5f17bcd72ad3ad1bc9147a23f34d5e8010f169925608eada456a395188d10b2480ea6c9090608eada44d5620c1c22925932c05ba96f48800476892790104f308471e04831585,0x7100a39008d5cadaa6248a8ca42525d4091c3eaa8926473b5f6e457932c05ba96730debfff56076f98936ce15ca72e4e4881a8f855a48b80044fa716491c3eaa88939115fbda485562a284a52f5fd57249014]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end58 : Prefix d6q1 d7q1 ar3 58 :=
  pushBatch wseg7q1end58 seg7q1end48 (by decide +kernel)
def wseg7q1end66 : List ℕ := [0x4dc75973c8c60d147d1162932c05ba88860d147d11338e92579d8858e92579d8536c8a81a2c58932c05ba8b67d75f2eccf5932c05ba8158e92579d859760aa3888f0,0x336cdcb6d7006d45968d70578b34ac0c45af72c00cd83318cfac892578b34ac15d0656c27b892932c05ba8c44c23bd954d8932c05ba95d020bbdfe1391fdfed19139,0x1e8a7544415299154b4c55932c05ba8c70fe0189f48d7a1e7f4093d70b00a9d48e865ac9df165931b49bcd4186d5c64e5674418aecc4588e87187e893894f9c288e5932c05ba814,0x6120529389d54a8784509c60e7ac9f89b44b33035096932c05ba8943f2d94af49863e65065c7f7f5c450f07892b64166071569631dc874932c05a4097932c05a40958eda85b90dd932bacc880d932badd689a569ebd098769181f57447085a01da589e91d1443042b8eda85b9099,0x88d84bd1ca85a0d4a60ca7699454374a547d45b7e4a14681a7d74a4932babfe0a388d84bd1cda77023db9827916a4219c2276fd2ce60a285b3c5184a07b97386304591699413c2b91d09343c0d5c10c2c94a6932c05a410e9181f574471932babfe105930957e585c85b3c518444,0x5ba790cccaf5c24373fcaf5695d4df8ac92d8ef518a97ed1e5018ab7fbfccd08ab6f7847094a66e0bf04d0aa92b64166071266dc36cc24913d48844016cf0b44b0aa269ee10ec246f308b2b4a6930958b007191d0943b40120b842a8cae7536310f9059181f49342075a3b46990591d1443042092ff0b2b45c414f7737cad,0x3c31eac14ba7037cc0a0b6498a53ce4b57bfc2de64b96f2adbb34b4932c05ba8b08ae2d5d7cdb3071f1408b2932c05ba8945a803da08b1932c04d98237fbfd1628b34952d1794d96f308b2b4b8930958b00725c10c2c94b87926846190f9181f574472932badd6906932896d045d8ae2d5d7cb7,0x91d4b31a8c291d144304c17037cc0a0bf91d144304bc932c05ba8b0481c1ca24be6625a3ee0c0712449090bb92d8967602c91d144304ce7ed1e28b8bd91d144304d3760b79e60d691699413c7091d0943b40291d144304c0777197c410b7ed1e28b90791d1443042c92b9b14345e91d4b31a8dc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end66 : Prefix d6q1 d7q1 ar3 66 :=
  pushBatch wseg7q1end66 seg7q1end58 (by decide +kernel)
def wseg7q1end73 : List ℕ := [0x5c519a6cccd178c229acc7498a53ce4ca7c5d88280cc91d4b31a8c9797f8b144c692d8ef518a9712449090c492d8ef5184191d4b31a8c39309aed202391d4b31a8c85dcf1293cc5819a7e740e391d0943b4038193a09f8cb59d386f4d108193a09f908414f7737ce2,0x91bdbc9e40568866f05c7441263b8dcb154add267cc38b3219e3c5f9313fdaf02d552ce781c744133f6970b154b266158c354add267c279313fdaf024621b978b8ce562954140d054add267cd1808251dbcd2932c05ba82d553b65a90744899ca824cf8b3219e3c2691c1eebd005689aa68187454b26615827932c05ba824621703ddcce,0x71206ebe89e4ac21e3d4d4932c05ba8c44acc6af54d891c1eebd099932c05ba8bb71206ebe816666a158a8d34b0fa3518b24005dfed8d779d633e74aa184969860d5932c05ba82d91c1eebd06171206ebe8fe71206ebe87b932c05ba831761bce108d6,0x89ab096582e5ba0daef0a059f72a714604e0f2e4109548998febcc559f72a7147359f72a714d324cb100482477cc7e7f07377cc7e7f0d32ad3ad1bcc568da1703c607ab7e85e8958cff53d1024932c05ba8c54e07a09042e6a8476838a066834aa58c52ad3ad1bcd92ad3ad1bcf648998febcf6517a14e0c2466834aa58d96f401f54424,0x1fad7ed8de5b0633bfcc656e5d1214c67b195be08de2b43ec1acdb41677f824db542d1d778c048a4b3d28788516fe3ecda932c05ba805932c05ba82f7690f28349e542d1d778dd542d1d7786180e42f77c9e542d1d7782f4c2476c4cda07b9d521078932c05ba8c0542d1d77805542d1d778dc,0x338bd76fc9667448f7f0e0932c05ba8628e33b480d0033cc5946ca141359386ce40757d18d03267448f7f0e3932c05ba8e220bc0d7fcc754d958d3ce567448f7f0bc762f74fa07c75a9a71bcab75a9a71bc79134a5b9a4df3c0cbf7ccb13fb8d9bc8e18214082a425,0x7593fe484757593fe484f8759830670e84d3fa8190bd77bf931a0e62f5f2b850aa8dc521d54da759830670c87593fe484e783053a3d0367598306706383053a3d0f75631b8518b3808251dbcdf932c05ba8a283053a3d0978dd39ffc8d48d4cfcec03b83053a3d09f932c05ba82493150f3e4ce75983067112]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end73 : Prefix d6q1 d7q1 ar3 73 :=
  pushBatch wseg7q1end73 seg7q1end66 (by decide +kernel)
def wseg7q1end81 : List ℕ := [0x91bcadfc4767593f57e4ea06f6af044ec8181be20ca048998febca67598279d0c97593f57e4eb83016a908377598279d06466b59d910fd459ea402cb47593f57e4e05633c7c4876680cf0310ea5633c7c480683053a268a356450c790338181be20ce9,0x354525948db17bb6b7d8ee36c2f4be8ef3e55dbe287745a5d6ae8be5d9116a78f180db0ea40ab932c05ba8d9793f666e0ff24d39a748d5793f666e06545a598ce89827cf4e0d8e1707cd9c7842932c05ba8f05f0223444383fd308a08a445ca81668ca45ca81668b5251fe3c08ee45ca81668775d8194fa4085f0fb3a88ed,0x41263b8dca55b5711498f47dc22da40f2932c05ba8bf6abd00704398fe9aa3d8f3917f0475c7d265aae2c8c3932c05ba8252027b8bb8432585033b8c66abc9edf007760aa3888c58fe9aa3d8ac932c05ba8b6796ffb0ccf5,0x7ac8321811288498c590e97ac832180dc5f0fb3a88f6882d44de0dc3e42b5858ad882d44de112932c05ba8f616545978d0977cc7e7f09936d713564f25f1273f8466882d2f990998141e9878e2707cd9c784477cd2f0d09f796777638443e42b5858e28e7c472a8b70eb403544668181be20d0989a9f7dd09f8141e9878265f0fb3a88ed3e42b585826,0x38992cad0dd357b2ea68ea103c9965c4536d2ce6f49a48998febcd6357b2ea68e3865742dfcf37d432955c66359d8e59060357b2ea68f833fe6fc1030357b2ea687a38992cad07a623ac3b28ae357b2ea68c0932c05ba8a6932c05ba8b8359d8e590cb359d8e59027932c05ba8cf8f5f71798ee,0xf63616bc7f0f711d0bcf4461076a74670c9bb8d4507932c05ba90c57d6bcb284f3ed7f4334e46431b63987b6705c78b49a8684a6b34e625cd47ddc0684d32a9989506602508ccc0c7719ca83377c0e8dd4783ed9dc6ecb97011b97f0272405887b0ef,0x29ad00b0d1186af6b118eb2c6283c0cde5f0fb39207e86af6b118c160d5185e8af86af6b118e7932c05ba8c55f0fb392068642422bb09b60d5185e84886af6b1187c5f0fb3920073ad7249c0d0932c05ba8f07ad53c20828,0x7ac827050e83e86cbf90ec7ac827050c28a39ae3a87e85bf53c889c76fa7f9d8f57ac827050cb45baf48fcd78a39ae3a8cd464636148a7387e9a4690d194d9020479932c05ba868794a4d389088a39ae3a834932c05ba80845baf48fc4676fa7f9d829932c05ba8f17ac827050d1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end81 : Prefix d6q1 d7q1 ar3 81 :=
  pushBatch wseg7q1end81 seg7q1end73 (by decide +kernel)
def wseg7q1end88 : List ℕ := [0x3b48786ac473afc23828de0760e5754e517c0e7c110a81f1bf300d80760e57546981f1ec1bc9d340634748090d0e37c5cc582fcc5e10f30760e57547d67b1619b8d27524440042906639cbacaf932c05ba8ba8a23a3a443a33a4f88e4a8,0x4146bcf34fc480ff38a0fc45a227f30f94127cd1e0fb468f64614fb4d4af9bf0fa569633cb8fa856fb41a0fe91d1434f471801cb64d8fe932c04d987191d1434f402681f5ad20fd91d1434f42c932c04d982c6625a5b00f86230d8538f88ed97e2382a85c2cb640f75429009b912517dca48112,0x3bcfec38d033d3bd84450349ce4e0fd014d4af9bf102569633cb902801b6f4790091d1434f47285642050d00932c04d987291d1434f4039309afc98ff4d4afc621025696366e902801b6d8590091d1443047285641e8ed00932c05ba87291d144304039309b0aa8ff26cfc16e5041ec7409ad04,0x28ebb07350a932c05ba908857743591087671b4775066637d7cb4ff857743590fd6611baf7c9e1bf0b22190778c8ee4b1077671b28610581557b7889e74f80bcfc16918faf27905298367afc2d6cb74ecf02d79c022401097697d0510f771fddf97473652bb55007374f80cc74041b9402c1909,0x2041ed21115411e2558f8570d345f90e570d345f8fe87a38708d0c570241ae874570d345f83520463dd290f570d345f830932c05ba9007b30d8a690d5411e25582e5630127603192a739009055411e25582f0f6b0f1851076f3529d075932c05ba876776633cad0b5411d9b88055411e255912,0x74abb4f64f976255ca64f9184969a59131cb660b59131b3b9fc591580bbbe56d1329fc2ca59048528b566d1353ba8e5c47756adddbc47716cbe3f58321cb282b583256adddbc5017fd6d303c3285bd71c3c323a64d08c5146b5905211066cd2acd110676bcd2ed11456fb61a0d049038b65a877932c05ba877,0x1bec75e75182b4e2c0490c39438ec10373965ec9b036932c05ba90771dc7566119366dff9c917932c05ba8fa932bfcf0878932bfcf0833932c05ba9021bec75e987b434e58d3c06355c1c8c87a39438ec10301d698c8190e8a0fd9cf91a932bfcf0913]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end88 : Prefix d6q1 d7q1 ar3 88 :=
  pushBatch wseg7q1end88 seg7q1end81 (by decide +kernel)
def wseg7q1end96 : List ℕ := [0x53cdb9887c2d788a5887c19b5e7ab5196a2d452b5195938edad10f8eddd6ad10f80dad6d011c85c2cb7a8fb932c05ba8fb388194f24076e267df240776f9c51c90d91cc399c90d932c05ba91467a017b9c798fdbc679c792f47ea0e11b284acf4a4386b58f28a438,0x2fcb7f184396b5706d8439510f3b1c11a8c9ac2dc11a102519c25087ee6bd7191c2deadda25083d3cbc84c7d87ab2634c7d47135a1bd108fc6e0e3d1d9181c3cbd1023b996974086e280047408310c663091b71164623cfc8edc0a03cfc23b814424347ee6e4809036e267df2434,0x3dab5b67c35405a00a7c357297894a509769d812a5094e0f247d49f4f66771d49f371cf0b15093b22e891509405b7f27d1b3f2dc02e917408512ce9176a53be801126d0263c01125b7d40a64355e2be5e64354f39c3a651b48998febd044f63574d1165cfac2a789f5e52154789f932c05ba9048826670e1128ad50c4e11248998febcf647423d4bcf6,0x3582e6ad9113ae0312d9111c418bab90a1d98de4b90a0d0e37c5c3a0bb6e525c3a0d0e37c5c7e0bb6e525c7e932c05ba83a91d4b31a83a3422877c0093ad7249c0090d0e37c5d156237c41ad1167950e9ad11932c05ba87e91d4b31a87e,0x200ccab4d216c9d93add1f8a9bc28a91e20896da3d218bd9001d91e6625a3ee0ea87a769748e692d8967602b887722cc8d4887722cc8e687a769748d466c809f40ea9309b09402b4d4afc0812087a7697490c887722cc90c92b9b14345c6c9d93adce9,0x3cfe32a4d2a25858f1e9262308b9a39231ec4b543d297a646f4452576af80134e092d8ef518b05f64b232122930956d789492d896760417a646f444d523e55cbbd247a646f444df7a646f444ee4d4afc081287fc3a1f01137a646f4450d92e33ce845d1ec73f49527,0x2027b6a892b855077b50fa18ed9f2b8e64afa684d92e8a39872b8e654308e1d0fa54308e1d0bd549f72fa92d855077b50bd2027b6a8845189383fc52c826789d884549e390271224afa684d82f5b5a60d582f66368a27122204da24645f5c97c28c83d,0x5b489c0bc3c2c2f1d6252f690ae1fa5025e95deded255938f6770b25938f67712326487e8bcfb086899cc91e2c2f1d624a1932c05ba9333d80a1935326637b9d51305938f677131245107a35272c2f1d624be3c0512ebc34932c05ba92459d8e05a8b86ff426f3065932c05ba898]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end96 : Prefix d6q1 d7q1 ar3 96 :=
  pushBatch wseg7q1end96 seg7q1end88 (by decide +kernel)
def wseg7q1end105 : List ℕ := [0x12a1db76d362087b602d3623e34dead243ffb929ed2485c2c98b93588782ae90e6854d08fe8a370f859688bb564f6fac8bb932c05ba8a39309afc983b1c5ea3150e6854d6001895854d600183b85c2cb64134619292a90f854c8a5a90f8766ad6a746044648ea2917,0x51aaf3a90fe49c57981938228e92591396cb88bb08a2932c05ba8d66512c2ea8618560431d8fe808251dbd256cb88bb0831208cbf3552518496986139932c05ba8316cb88bb08d6932c05ba8a27e8897ac137,0x932c05ba93c930889105228f747c9b93a6eb85706d1e930889104966a1b4661d3b45d8fe31100930889104f96a1adef8462237019134bc4749583a443932c05ba8b49059ee72cb38208f87a93d562cf03452f932c05ba8a4,0x4430dbfe8c95a0593c1c3c2bfb7a808c40f99ceea541790e80e812638efc1b75401bdfddd44bf932c05ba91f59229cc913f577d1d2cca50f99ceea4fc4c5dd77693e1e5e34dc13a44313da40c80f99ceea43276ad790bce3932c05ba842,0x4e0c04ad03d41486a8ac666d078877499603ec1390443da10eafc353be574df09948eb82d313a793a70ffd175b6989db1370257eaf1ce959ffc9160353db048e883d7297f81ed3a41263b8dd2759359cd406689a386701175b6d02555120257eaf1c44932c05ba9277ac15448112603ec1390e95b46dde0cdc,0x3b2a5af1138275987a18ea1b93f40443e65082a014d676670ff413b336ffa3bd3436403a088f8355ff4bb0363b32484647a932c05ba920275a4aec8c0298256b08a6932c05ba9287d357f49c7f65d8acb284f7d357f49c6676670ff412b798d61c413e8f6d244f930,0xc7c7ee313f5922123e49a76eebddf135608ce46d13c7a36ec7c52991717a0043e6077f98389a67e599ebc37038a2b699313ad010bc4450c7c7ee30e6444e3d3790e5922123e46748e478a09187ee652c30fa,0x54d1f8c2d2c85c2c2b089b54d1f8c2d4054d1f8c2d36353aba4b13954d1f8c2d21623b3302d0f0d0fbe5bc683587055911a830bd7444fc932c05ba83854d1f8c2c3f03ab21ec448932c05ba9327ac149350e8492cc7890ec7c1f79a50c2,0x17ccf3c41396531c6bc5191d005b24d362779b4ecd21494a04710fb54c1c7f40d76cf8d4548cb6531c6bc4a70d5eaa9a53d653621760406515012d03a48998febd2a932c05ba92d1d1e287d51049e083281416447507a89d678b3250c69932c05ba846]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end105 : Prefix d6q1 d7q1 ar3 105 :=
  pushBatch wseg7q1end105 seg7q1end96 (by decide +kernel)
def wseg7q1end114 : List ℕ := [0x3bda02dc92e0469acbc8f30469acbc8d853e154a3ca8357f77c59110dcb06ca89c932c05ba8390469acbc8400d0fbe5bc6854d1f8c2c470272b51a5337ac149350e77c189bd50eb7c1f79a50c1,0x7a6b4d18d427913f8b6d457dc105a252f7ac9b704ce17d79447e52f92b641660807a6b4d18ce17913fa78d457dc103e052f7ac9b542ce17d7942bc52f92b643280807a6b4b56ce172878be85446e926d2d5146ecb132151492b9b22446a4fb59c97d43,0x47517e46d4848a8d0e6d489308891054747517e46cb548a8d0e6cb533d7075c52337dcff3c5239308891050124ed55c752328f34da75234887a37110147517e46c8148a8d0e6c818ae7061086b48a8d0e6d4691d4b31a8b5932c05ba8b5,0x51e6c5098c7589b62298c791d4b31a94b932c05ba94b1bf41b2614a4887489014c729f41610b676a539410b62c397408c4928337c28c4928337c28d262c397408d264881f99910385c2b635942279ab89c54991d4b31a8ca932c05ba8ca,0x932c05ba92791d4b31a92746fd294e8b745a5d6ae8b788c4143d4e290d003fd4e2932c05ba9043866764c88239bdc8ec8825eec9b7cd276449e5fcd27454b70ca54936fd384693a3b03302693a43f41e2a44a454b70ca44a487926a694339bdc8ec9464a5262e746c665fefdad047bee0bae11b932c05ba8ed91d4b31a8ed,0x20249ed353b28fe8cf353b4e83b13d12858d7470d128338e215c0ee3aee67cc0ee6b58ae1e0e36cd255ce0e348a8d0e6d4764baa33d04b67adf29d04b5d46ede48b8679a83b48b86cd29949944338d60319303aeda6a19301bacca0414a9038b65a883673e66a686c932c05ba883,0x932c05ba8e43e0839bb5138bbfc440531932c05ba8b9590fd0289485792ad158503ed1d9ff5191a8fdd5284c1ab71f1693c590fd02894b590fd0288835792ad1586d47d43e8ac845792ad1594570b27bacd023ed1d9ff529932c05ba8ef,0x272b51a5330927523a5335d6fbf9acba64245cbacba57de416a0e55935940a0e5932c05ba9150467c46a8850dcb06ca885932c05ba84e91d4b31a84e932c05ba86e5f0fb3920f0646cfe120f0,0x932c05ba93291d4b31a9328310ae8888585bf53c88858a49f9fe12a9255e9be12a1bb93a5d14c385491ee93d39abe48e93d592c95499140d0fbe5bc6e1bb93a5d1031bb93a5d11c501f6dfa44d557cb87a44d932c05ba8f191d4b31a8f1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end114 : Prefix d6q1 d7q1 ar3 114 :=
  pushBatch wseg7q1end114 seg7q1end105 (by decide +kernel)
def wseg7q1end124 : List ℕ := [0x932c05ba8f285c2cb7a8f285c2cb7a93a932c05ba93a2efb8b7891b63dc2b028e2714565428e2926d23088f28503e8c88f272aaf9d784a6541bf9784a62279283d4964286c4cce27191a68cce27284de1444a651ba3d444a8503e8c893a926d230893a616907b39492f47ea0e11b,0x926b448c53e85020a4c53e926b9c7293e8502623293e146586fb4cb2f37fb7b4cb7697b2738f3916a26f38f36716da5a8508f52891a85081d63ec554a146636c58cb2f38ab458cb7695faf8cf391686f78cf367162a904508f51d95045081d58f0894a,0x932c05ba8f4932badd44f48edc1f300cc8eddd6ad0cc4519558a53f8c9af9f791a266ca6ea04c80db9a1b14b9185b36204b451ab52e93f8c9a4a3411a266aef7f04c80d9e2a4d4b9183fbe984b,0x679fdd93d408fdb8c53d4080ac4d8751c75ce641514190a0d89514192469b91d1d290986db84d6c17aa1b84d374309e384e6ce7f2e384e932c05ba8f585c2cb7a8f5806769a214c29b3decb0cd6cc2020b0cd,0x65ffdf9c8a8eda67db92a748885e9c8a652bef3b92a932c05ba89041803748545620c1c2289054da5d0054512fd4ad454e206685145884180374854f4123073c54e412676245882972f2c39791795e3a3979072d092f056,0x57200f594f41486a8ad892789fd66c9274f6b69ec8a058cd451d8809bac1ef181474556c5d4b54d1664a92603ab21ec453932c05ba94e89a7a4af9748afef74f85a75a2943a455,0x932c05ba94e91d4b31a94e0a34ca8648f0ce36fc648f1ab71f168931d65c456893932c05ba97a1a43bea71782c48bb751420ce36fc654c932c05ba85b91d4b31a85b,0x469d7a9ed582782a26c93f469c54f8158932c05ba922932ade2053c23920b9a92e469c54f812c76f21d1b54f2783cee793f932ade20522932c05ba93c,0x1bc6df56c9154a85c521482095235a14806f9efbec910742c1bbd83297c5a7bd8359e195b0d770742c1bbd4d7927df10d770742c1bbc5203aca882489932c05ba923549f72fa9235412db7a489,0x932c05ba88d2aca122618148ec082c14f932c05ba88b36c612ded3d2aca122608d2aca122612f2aca122608b45bc077bd3d932c05ba981932c05ba92f147383b0859]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end124 : Prefix d6q1 d7q1 ar3 124 :=
  pushBatch wseg7q1end124 seg7q1end114 (by decide +kernel)
def wseg7q1end134 : List ℕ := [0x2027b6a895920c02662d59292266c0d2d06f689a0d4d3c9b72a0d2d92b9b1f51314137659594f542d1f35131826789d89292027b6a892982fff992d29932c05ba93141839d6654f549f72fa93120c02662d29,0x623b3302c8c0272b51a57b28175c70c92825ff0dec8e0272b51a5334749582614b830bd7445410272b51a48b932c05ba94e501f6dfa55c18ec36f100a932c05ba932623b3302c57,0x6e6be2f1c5a7c6ba7fc40a05a767514583978547508d7c6ba7fc540397854751723978547515a05a76751540932c05ba88d7c6ba7fc458,0x3d0a0fa240b3ca3107240b5934952394c7542c53049375a9c4604933ca310724933d0a0fa24936e111ae114c3311ad4a05b33bd569a05b,0x784674691525ebe41c995186c37606d505ebde97515186c16627d5086c37606d2b784674690aa913c40c1c717845c45d8aa913d48844716cefac9f153789a4ef98da7846746904f916a44d342c91d144034206cf0b4bb9537898eef90da7845c45d84f9169953842c91d0946842086c37606c26,0x11efb646957092383c45572285ed845566250c55f4a36250c6405556cce5fab9537898eef90da0cfbf67f1539309afc98a388d6926ecda4ea977ccca276962fbb8a2727bf16eca07133a8305546250c6404369309b0aa83658e22f7c42e930958b003560d357ab835,0x59eafc85d5913becdc3d5813c18d27558869f1117d2b930957b890e9309afc990e932badc0155932c05ba83e930957b88376625a3d782f932c05ba955932badc003e9309afc98376624f42602f448689df83d,0x395d733ec4b1291573695d3d7f116d55b3c032ab04390f97378f8a505ec32505513978547515a3d8289ced5c3983a0ac9567c602c9015881554adbd576538a0f64a43c032ab0438932c05ba84a5b5657c2432932c05ba8a11ef0118d550,0xbdd6b738a30e8c10b38a329823c5295b2ad98ef295b2adcfdda8a62985ab3a8a63891a9b78a33b404ef78a391d14432833932896d28332adcfdda82129823c528332ad98ef2833932c05ba82191d1443295b932896d295b932c05ba8a691d4b31a8a6,0x3582e6ad9573e87b653159306d083fca88a3b0dc195c487fb01215e4778c1d38a7387dc374157932c05ba83a8185f2de0508a3b0dc18341845216e5528a3b0dc183a366319ae8a8932c05ba95c7d0d80a5450470241aed5e932c05ba8343e87b6530a7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end134 : Prefix d6q1 d7q1 ar3 134 :=
  pushBatch wseg7q1end134 seg7q1end124 (by decide +kernel)
def wseg7q1end142 : List ℕ := [0x5488838650555dfd626505932c05ba95d91d4b31a95d4d20f7c1d53552ce781d532f47840ecaa375373cecaa22f7752995e244ec7c995e9179192c40f932c05ba82d91d4b31a82d134751f90311caa94590314a3ed9ac010932c05ba8a291d4b31a8a2,0x92b64328160930958c6960230bd10195f5ad17e7016159d3857656a78bf839c969599adf11d6a92d8965f8b079165f969699309aed20b092d8ee438a959d387385305d73561b18454eafab90e8913d4b274725ceb621f184549057af8e8599ae100d3091d094684721ec8f72dced,0x1edee705550130d7cac964690ae1fa5288b4b1b0456f8b4b1b0456317af5b56d848b4b1b0455f1bb658f3cfc5c9ab4ee91f3c8682fa95066835fd40fc2a919a0c5628a1d4ce65646199c8739845047624216f4af1f348d282a919a0c4be8e938efc4772a919a0c4b72587dd40877932c05ba8be,0x6ed15dbc16b37e2b3ea8c875a9a71bd504db47a6516675a9a71bce25c57d80e91e86d46f2e5708b4358588f975a9a71bd3b2ae724f6cbf8e4093a796591748f6d07d86d466644fb932c05ba97e4418aecc5513702d32b5608fde133a967652b4bee8ab,0x499165705683f22efcfd6c053cbe4d4e7499165705516f99a03d4ac1421286cce76bcea11e16c54be5843d62142142cac7c2dca2a6e0bc668238504f2763d1b9f5511ee5c33bcbc053cdb9887c,0x47423d3307839b2de4d0fa68e6cca10fa77f3421f0781f235f07d661ba0b9cfd680b5f592287f817f53fe43b712c1a9a8bb88681157563808251dbd66932c05ba8bb5b0ac79a87f8d4d414643b6fa43d9b561516ad3a48c039b2de4d120712c1a9a8ae661bf4188c0,0x6b6ea064d713eb98156d21790cfaac13e8c1a61bbcfc932c05ba96e1d3e5c30cc2932c05ba97e8c31b0e44fb87f8a1560df932c05ba879759bbb8596d88636b12cb30e5b87c9cc18dd6ae92d677172ee0b47e4570016c4af7776415b164932c05ba952,0x76f9efa450c202e84f0d6c932c05ba92093244f879536155c90b8fa932c05ba90b6d1927db56b7513c6d58d41bdf878e43e1be78d114fe281c8b1d497661f0a3dc7693244f878747513c6d58da93244f8796e45a52e1b84493244f8784f7513c6d596d74966898d69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end142 : Prefix d6q1 d7q1 ar3 142 :=
  pushBatch wseg7q1end142 seg7q1end134 (by decide +kernel)
def wseg7q1end151 : List ℕ := [0x1f58ee6a971599adf11d6a44954bc1570230bd10196f6da4f1609537eaf8b4910775a3b345105932c05ba93885a01c978fe266dc6c3ca29309b0aa87b85a01cae17d0d4f1b7a8d467fcadde0fd904fb70449e6fb272b9099,0x76f680bc56c4dbca17f92241263b8dd5d5af3ee1f5728e221d7890d5b5657abd6b30f3951a8e7405a3f4dd008e95c68584b311debdf4c80fef4729cc3932c05ba8b1517d7234d69501f6dfa5735b5657abc4a311debdf57430f3951a8e8,0x7a65258d5607bdecd3d560355475bf97939c16ccf9791b3b9fc597a9185b37898129fc2ca59808e92641898155fa1f271261babaa3c50358ed6e8712618b85adc5758ac576121441babaa3c575831410f5978932c05ba9439038b65a8ca932c05ba8ca,0x397bc35d17239785475172932896d297b932c05ba97b14121c858c7141c693d8c790dc13ee16090e2f1be160932c05ba9491f41e4e4d7825887223980932c05ba9816abc9edf0b6932896d29816ad4a7370b6,0x59d8e05a98759a5002d58254130e0f12993288e0898559d8e05a97b93288e0892859d5d2e8d248a556ca053693288e089027e98489b8833acf004656159d5d2e8cb9517d7234ccc932c05ba9737892cd1b1797ed9bdc3983932c05ba8b83afad8d90cb,0x593b221d880af0fca1d8819193184d861bc7d6c4d8691cc642452a9323b6c452a0d070ae4d8039b3103254a1bc7d6935039323b6c44ba91cc64244ba932c05ba97a794015c59747beebb05974932c05ba8cd91d4b31a8cd,0x29ad00b0d572c5ba5f0d57818b14c557e85910ca557e165394bf0df1d0831df0df25292742d362bddc462d366a53be800e86d0263c00e85e1cca5351b3422877c0b33ad7249c0b3932c05ba98086a51e598e78aab16398e7932c05ba8c591d4b31a8c5,0x5c4d884d5807b1e7621820c79a5801690c79a5801560959ae91d70647a22c74e07789694653b932c05ba9004162b97a5810c79a58010f0b735340cb45046517456c56faee944c60ad35f0bd3a,0x91d4b31a97f932c05ba97f5cd729835775e2e7c2357739a100281474f48ef7e17691d4b31a983932c05ba9832acbada7146932c05ba92391d4b31a9232aa40f29901932c05ba95f91d4b31a95f27f569e98b52aa40f298b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end151 : Prefix d6q1 d7q1 ar3 151 :=
  pushBatch wseg7q1end151 seg7q1end142 (by decide +kernel)
def wseg7q1end159 : List ℕ := [0xbda10e210e0e88b62210e2aca12261732972bf86173163d937312b1cf2309312b250903b903b2a664e3903b1acc34f190e1d7ada3190e2aca12260210743400603b0ca08a8603b932c05ba821932c05ba97391d4b31a9732aca12260cf2972bf860cf,0x415f502952c4813ed4952c8be0b9b510f929556d510f2024137bd6d25815dfbd6d8be0c26890f92955f8890f91d4b31a8b3932c05ba8b320243838d6d258182b8d6d91d49dd58b3932bf0758b391d49dd58d0932bf0758d0,0x962902f96e0760e5754df17c0ddfd4df85020dff96e932c05ba95e0a54a8ac45023b4534c450549f72fa95e4afa5f839740760e5755114afa5f8392e17c0ddfd5115b5a580b97417c0ddfd510549f72fa92d0760e5755100760e5754d26b7f2cbb0d1,0x2f60788997d30b45b62d7c095861cc4bb9037f4cd15390590dca97e6c9d7e350d430b45b62cf790590dca9530a05888c0bb9037f4cd17e90590dca9099037f4cd0aa932c05ba9846cc04a4a8d430fa98690f790590dca8aa930862ff9840582bc2f8d32dbe6aef8739037f4cd109,0xfdbbe878c44042ea465080fd9db1f55d932c05ba97f564c0120d701cf24af117e7e9749a316a592b8dc8584094f678bd852acbada708275a66c6b186932c05ba8b24f48ef7e1062abc5dcad75932c05ba96f1ceb20e9184607daf108d54f22d3a20ff,0x385b8bad10739b2de4d1070bc3085f1070d1a5aff107578b34ac0bb5633e20c0bb0d1a5aff1850bc3085f18539b2de4d185385b8bad185932c05ba8bb91d4b31a8bb578b34ac0d65633e20c0d6932c05ba8d691d4b31a8d6,0x17ccf3c41710e58db5297e266e9a4f17185020dff97e57706d3415e653621760d8681860b510a488dcfc6d8657706d340d75e1222ce908932c05ba95e0d5b8c0758619c6398a8d87697b27390a932c05ba8d78ae76a7d108,0x381a475e92436c2f4be924759a2e3ad8476f180dad844c8ddbb00c84f3c80f00c82b2bca57d842c831cf7d8446fceb6e92445a598ce9246a53be800c86d0263c00c8932c05ba98029993de89562c47e32895666834aa59805e4e44d097666834aa5904932c05ba90466834aa58d9652bf8058d9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end159 : Prefix d6q1 d7q1 ar3 159 :=
  pushBatch wseg7q1end159 seg7q1end151 (by decide +kernel)
def wseg7q1end168 : List ℕ := [0x37f3cad49877e90e76852828d7d9d056f37f3cad496b07526b6b16a7e911b9d50228d6e671d256b84ec7a0c9932c05ba98807526b6b15718ec36da95837f3cad4981899e9101d7707526b6b13054ca53c0d1307526b6b110932c05ba92737f3cad48db,0x342d14c91824fad402f1823a6b7938d878b4c9427d87619656d44a3440e1e7b87f856f5d2d9184d57bea2d0c50a01a9587f54e62c434a39309b0aa91816ee7270d0c443e19059389180edc84ea7697cf9f4ea66c808320dd,0x2a80b2a95914a17bd713e29b3de80d718597ea7556e29b3de80d5729b3de80d1a29b3de80d3902a80b2a8ec02a80b2a91929b3de80d0d03a7515ed6d932c05ba98829b3de80d118aab16398eb29b3de80cde,0x397bc35d15a3978547515a1ac657f29891acd35c29890b75483ad650b78b722d6548f781a4ce148faf08cce1932c05ba94948faf08cd780b78b722d14932c05ba92f2a9508f4562932896d292f2a919a0c562,0x5ec344eb96650250468163857ab272987932c05ba92450250468183549f54eb93e501db67213f79bb500995b5ec344eb91a8b749ce59795ec344eb9305025046813179bb50099130b75480dd8970b27bacd858e938efc4835ec344eb8ee932c05ba8ef,0x932c05ba98891d4b31a9880a34ca2c5640ce36f6c56457de416a1675935940a167932c05ba9805d6fe646d3264248366d32253a51cad402beeeeead404a3f9c4e5140ce363d251c932c05ba8f091d4b31a8f0,0x381a474813336c2f4a81331d8288969861c2b35f698608da8d17d410e37d797d410d0e37c5d1539ab9fea14a1d82889691d38544d4a16439ab9fea164932c05ba97a932c05ba95c91d4b31a95c8a39ae3a8f190ee4b5a8f1,0x3e0839bb55b09bac66a973395db0274f355f6a78b8f405ec065e5687c8677b517b03d4e7c953b65387dce53c7a73642011955f6a78b98917d230731827c6ba7fc53646158cedce3932c05ba8e45eb21a63966,0xa679fdd8f50d5aef3d8f53fe2cf2615c4743159615c67fcf25593d932c05ba91c66834aa593d33fe23068e53b5e69768e56f9926bd56776f96d2d5673bcd68c6574403a5fd6574]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end168 : Prefix d6q1 d7q1 ar3 168 :=
  pushBatch wseg7q1end168 seg7q1end159 (by decide +kernel)
def wseg7q1end178 : List ℕ := [0x932c05ba98985c2cb7a989932badd458985c27394589932a581598985c11dd5989681f04ab945905ab36b945932c05ba98c30bdb0b8144932a002f58985c0c5ef589681d60ca54590590f8a545932a581598c30bbe5c7d44,0x932a002f57875a8e66f5787541e73f578654c5ccf58c918e036f58c91d2ad8f58c3a704ad418b932c05ba97875aaebfa9787543ecca97866c80a0a94235f83a13d8a9309b0aa942932c05ba942,0x381dbedf14936c66c3f1493681c21f1499185b378949902e60d89498fe9b6b89490b69634fd490a1210afd4909cd668fd492985ab3a9432adcfdda9432abaa8ca9436d192cf458b0bb85946d430d0fabe6d430ced56d6d435e32845118b2936b55c54927df62bc549279ab89c549,0x37fb69cf17b3681c21f17b91635e6897b8fe9b6b897b45b76a7d14b397cc2af94a48aab9dd14b1a35c9561791baf710617976bd7f3598c38031aff979397cc2af9792c3c332698c9038b65a94b1baf710614a932c05ba94b,0x2985ab3a94c2adcfdda94c2abaa8ca94c3fe2cf2617a47eebee617a489a683617a91d4b31a94c932c05ba94c9309b0aa94c0448365cd7a0c54261cd7a0cffcf6cd7a,0x280c038a9462abaa8ca9462adcfdda9460a3df03ad460cec957ad460d0eea8ad46280d8ac05462abc30005462ade85105469059e3d054693088910546932ade205460a3e55b0d460cecfaf0d460d0f5000d4645d7d696d4648867bd6d4648a8d0e6d46,0x24ecf81f5832ad396df58333d7075c58339bda61c58324ed55c75832ad3f48758390378ec054848a8d0e6d47932ade2054833d5821a18339bc20da18345b58186d48932ade2054748a8d0e6d48,0x3801eeaf48f397b965f48f04e2b524d4e0ac953e4d4e0c54261cd7a1d2f7becd8e587e23fb58c1bb5d43cd8e76bcd2ed18c397854a458d5046c480d4e56fb61a0d7a562d6340d4e,0x1b9b692b0922aa40f298921b9b692b1862aa40f299866637d7e409039706f14092486eeb9258e487915129861b9b7abf1751b9ba8028902abc3aa2d8e4879151289239706f14186397080a8175,0x3f25f58114e46863bf114e83133a2317833d9f1fb8933b3a386b8937e5b3dc049385bb8430493038b530cd4e0aeb997cd4e0bddf411978]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end178 : Prefix d6q1 d7q1 ar3 178 :=
  pushBatch wseg7q1end178 seg7q1end168 (by decide +kernel)
def wseg7q1end180 : List ℕ := [0xc9be431c913956d25757f0ca00bb4c91395188d117f395188d10910ca00bb4d7f2ad3ad1bc915762d4b797f3956d2574910c9be431d7f9323b6c44911bc6df56d7f,0x2986004e98d2add52ee98d2abafdde98d5e310655d8a0bb86aadd8d0d0fbd4dd8d0ced683dd8d6d17c28098a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem seg7q1end180 : Prefix d6q1 d7q1 ar3 180 :=
  pushBatch wseg7q1end180 seg7q1end178 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem mv7q1 : Expands d6q1 d7q1 ar3 := seg7q1end180
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cert7q1 : Cert 7 1 d7q1 :=
  advance (by decide) cert6q1 complete3 mv7q1
def palettes : List Palette := [
  ⟨[[394,396,392,65,4112,2080,1536],[274,129,18,2052,72,1056,4608],[804,552,4097,1026,260,144,544,2112],[7,520,1040,4128,192,2304],[530,596,33,68,1032,528,2176,4352],[556,532,1025,2050,516,40,320,4224],[522,257,514,36,2064,4160,1152],[800,2049,130,1028,4104,80,768],[577,10,132,48,576,1280,6144],[98,226,513,12,272,5120],[289,660,4098,20,2056,288,1088,640],[25,89,258,4100,160,2560]],[3,5,6,9,17,24,34,66,96,136,264,384]⟩,
  ⟨[[98,129,20,2056,1280,4608],[7,464,40,144,320,2560,5120],[770,33,12,4112,2112,1152,768],[420,400,513,1026,36,72,384,6144],[577,130,1028,4104,272,2080,576],[140,2049,258,132,1040,544,4160],[644,65,2050,1032,48,640,4352],[424,200,1025,514,4100,136,2064,288],[449,257,10,2052,528,4128,192],[25,4098,68,160,2304,1536],[552,4097,18,260,520,1088,2176],[266,596,516,264,80,1056,4224]],[3,5,6,9,17,24,34,66,96]⟩,
  ⟨[[530,564,656,257,36,1032,528,4160],[42,513,2052,272,1088,4224],[7,136,48,2112,4352,1536],[450,480,448,1025,12,4112,2560],[97,4098,20,2056,96,1152,768],[641,66,4100,264,2064,1056,640],[524,596,804,4097,1026,516,80,288,2176],[140,65,258,132,1040,2080,4608],[33,514,260,72,144,6144],[25,89,548,130,544,2304,5120],[129,2050,68,520,4128,1280],[2049,18,1028,4104,160,576]],[3,5,6,9,10,17,24,34,40,192,320,384]⟩,
  ⟨[[42,513,260,80,1152,6144],[4097,130,12,528,96,2304],[146,1025,2052,520,144,288,4160],[33,4098,1028,2064,576,384],[25,672,258,4100,544,1088],[7,72,4112,2080,640,1280],[66,20,264,4128,2176,1536],[780,840,776,176,832,2050,160,768,5120],[304,129,1026,516,4104,272,2112],[65,36,136,1040,4352,2560],[196,257,18,2056,1056,4608],[834,52,2049,514,1032,48,320,4224]],[3,5,6,9,10,17,24,34,40,68,132,192]⟩,
  ⟨[[140,33,18,136,320,2560,5120],[73,258,132,4112,2080,1536],[385,514,12,1040,4128,2112,384],[56,257,66,1028,2176,4608],[785,836,776,17,2050,68,1056,4224,768],[292,720,2049,4098,260,1032,80,640],[58,226,513,34,4100,192,1280],[545,674,130,2052,4104,272,544,1088],[596,4097,10,20,160,576,2304],[146,1025,516,264,144,96,6144],[7,520,2064,288,4160,1152],[592,129,1026,36,2056,528,4352]],[3,5,6,9,24,40,48,65,72]⟩,
  ⟨[[392,2049,18,68,4128,384,1536],[7,720,144,2080,576,4352],[52,1025,514,36,264,4160,2176],[292,513,4098,260,72,2064,1152],[25,130,2052,288,1088,4608],[769,834,788,66,20,2056,1056,4224,768],[960,33,12,1040,320,640,6144],[97,2050,516,136,4112,96,1280],[225,786,65,258,4100,1032,528,160],[196,712,4097,1026,520,48,192,2304],[274,816,129,1028,4104,272,544,2112],[42,212,257,132,80,2560,5120]],[3,5,6,9,10,17,24,34,40]⟩,
  ⟨[[50,4097,132,1032,48,320,2560],[208,296,513,4098,2052,264,144],[66,4100,2056,528,288,1152],[530,1025,514,68,4104,160,2304],[386,2049,12,4112,544,1088],[140,257,18,136,4128,2112,1536],[25,644,34,516,4160,1280],[769,2050,1028,40,80,4224,768],[584,129,1026,36,2064,576,4352],[97,10,260,1040,2176,4608],[276,74,20,72,2080,640,5120],[7,520,272,1056,192,6144]],[3,5,6,9,17,24,33,65,96,130,258,384]⟩,
  ⟨[[772,4097,1026,2056,80,160,768],[65,4098,132,264,2064,544],[289,66,4100,520,1040,288,2176],[164,513,2050,36,4104,272,1088],[97,514,2052,136,4112,96,1280],[84,648,642,1025,20,4128,640,2304],[42,257,1028,144,4160,2560],[274,2049,18,516,72,1056,4224],[146,33,130,12,2112,4352,1536],[25,258,68,2080,1152,4608],[578,268,129,260,48,576,5120],[7,448,560,1032,528,6144]],[3,5,6,9,10,17,24,34,40,192,320,384]⟩,
  ⟨[[304,4097,130,12,272,2112,1536],[196,545,4098,264,2064,544,192],[98,2049,4100,520,1040,384],[292,1025,2050,260,4104,80,640],[896,65,1026,36,2056,4112,768],[266,513,258,20,4128,1088,2176],[530,257,132,1032,528,2080,4160],[524,321,18,516,1056,320,4224],[193,129,10,1028,48,4352,2560],[146,33,2052,72,144,1280,4608],[7,168,592,576,2304,5120],[25,514,68,288,1152,6144]],[3,5,6,9,17,24,34,40,66,96,136,160]⟩,
  ⟨[[770,4097,1028,72,144,2080,768],[25,4098,36,192,2304,1536],[336,328,1026,4100,160,320,2560],[704,1025,34,2052,4104,272,640],[388,546,2056,4112,544,1088,384],[258,132,520,1040,4128,2112],[52,513,2050,20,264,4160,1152],[7,40,2064,576,4224,1280],[97,524,18,516,2176,4352],[129,66,260,1032,48,4608],[416,2049,514,12,80,288,5120],[138,257,68,528,1056,6144]],[3,5,6,9,10,17,24,33,65,96,130,136]⟩,
  ⟨[[578,4097,514,2052,136,48,1280],[800,65,4098,132,2056,1040],[50,392,513,18,4100,264,1088],[224,257,2050,20,4104,1536],[321,1026,12,4112,2080,320,640],[276,1025,130,260,72,4128,2560],[524,386,33,520,2064,4160,384],[25,66,516,1056,4224,2304],[42,129,10,1028,528,2112,4352],[258,36,1032,80,2176,4608],[656,76,324,2049,34,68,144,5120],[7,40,272,576,1152,6144]],[3,5,6,9,17,24,96,160,192,288,544,768]⟩,
  ⟨[[584,4097,2050,36,272,576,1152],[336,129,4098,1028,520,2080,320],[25,66,4100,160,1280,2560],[292,513,130,4104,2064,288,1088],[7,672,608,1032,4112,544,2304],[392,532,385,1026,528,4128,2112,384],[688,2049,258,12,48,4160,640],[770,769,20,72,1056,4224,768],[97,65,18,2052,136,4352,1536],[146,1025,260,2056,144,96,4608],[42,257,516,80,2176,5120],[196,33,514,264,1040,6144]],[3,5,6,9,10,17,24,34,40,68,132,192]⟩,
  ⟨[[552,4097,130,260,2064,544,1088],[289,4098,2052,1032,528,288,192],[10,4100,48,320,1152,2560],[324,129,18,68,4104,2080,1536],[193,65,514,36,2056,4112,1280],[76,513,1026,12,144,4128,2304],[52,1025,258,20,520,4160,2176],[7,592,264,80,1056,4224],[138,33,516,136,1040,2112,4352],[274,164,2049,72,272,160,4608],[148,257,2050,132,40,576,5120],[25,98,896,1028,6144]],[3,5,6,9,17,24,34,66,96,384,640,768]⟩,
  ⟨[[416,536,290,4097,1028,520,288,2112],[65,4098,516,136,2080,1280],[386,392,385,4100,1040,96,384,2560],[548,1025,258,4104,2064,544,192],[704,641,36,1032,4112,640,2304],[257,130,2052,72,528,4128],[776,772,2049,1026,160,4160,768],[321,324,34,24,320,4224,1536],[148,513,2050,40,1088,4352],[82,129,260,2056,1056,4608],[49,514,68,264,2176,5120],[15,608,272,576,1152,6144]],[3,5,6,9,10,12,17,18,20,33,48,66,80,132,144]⟩,
  ⟨[[76,4097,514,12,272,1056,2176],[584,720,33,4098,2052,144,576,1280],[522,2049,4100,520,48,320,1152],[161,18,516,4104,160,1088,2304],[292,129,10,260,4112,2112,1536],[769,212,770,132,1032,80,4128,768],[552,548,257,130,2064,544,4160],[324,513,2050,68,40,1040,4224],[98,660,1025,20,2056,640,4352],[25,258,1028,2080,192,4608],[7,304,72,288,2560,5120],[392,65,1026,36,528,6144]],[3,5,6,9,17,24,34,66,96,136,264,384]⟩,
  ⟨[[146,4097,36,264,144,1088,2560],[168,1025,4098,20,576,2304],[266,656,258,4100,1056,2112,640],[545,448,513,18,1028,4104,320],[800,65,1026,132,2056,4112,768],[25,514,2052,4128,192,1280],[276,2049,10,272,544,4160,1152],[76,289,2050,68,528,288,4224],[98,129,12,2064,4352,1536],[7,72,1040,2080,384,4608],[522,33,260,520,80,2176,5120],[580,257,130,516,1032,48,6144]],[3,5,6,9,17,24,34,40,66,96,136,160]⟩,
  ⟨[[392,4097,2050,36,80,1536],[25,676,672,548,4098,544,1088,2304],[193,274,4100,520,272,1056,192],[7,688,4104,528,160,2112,1280],[44,129,1026,12,4112,320,2560],[522,276,65,514,260,4128,2176],[289,18,1028,2056,288,4160,640],[832,1025,10,2052,48,576,4224],[98,513,132,1032,2064,4352],[84,2049,258,20,40,1152,4608],[146,257,516,72,144,2080,5120],[76,33,130,68,1040,768,6144]],[3,5,6,9,17,24,34,66,96,136,264,384]⟩,
  ⟨[[864,560,4097,1026,12,544,320,2176],[524,352,2049,4098,520,144,288],[25,66,4100,160,1280,2560],[84,257,514,4104,2080,1152],[480,386,1025,516,2056,4112,96,384],[7,200,272,4128,192,1536],[772,129,2050,1032,48,4160,768],[42,513,260,2064,1088,4224],[641,18,2052,72,1056,640,4352],[146,33,130,1028,264,2112,4608],[530,65,36,136,528,2304,5120],[140,577,164,258,132,1040,576,6144]],[3,5,6,9,10,17,20,24,34,40,68,80]⟩,
  ⟨[[176,4097,1026,516,264,144,2112],[4098,260,40,2064,192,1536],[712,74,257,4100,72,1040,2080,640],[97,386,2052,4104,528],[832,772,1025,10,4112,160,768],[84,513,2050,68,136,4128,1280],[7,1032,272,544,4160,2176],[25,34,1028,320,4224,2560],[514,132,2056,80,1056,4352],[44,129,18,36,1088,2304,4608],[648,2049,66,20,520,288,5120],[50,304,12,48,576,1152,6144]],[3,5,6,9,17,24,33,65,96,130,258,384]⟩,
  ⟨[[304,4097,10,132,48,2112,1536],[836,161,4098,516,2056,1040,160,320],[98,392,1025,4100,528],[530,289,514,2052,4104,288,1152],[641,513,2050,260,72,4112,1056],[708,340,642,2049,68,1032,272,4128,640],[176,148,257,1026,144,4160,2560],[552,65,258,1028,2064,544,4224],[588,129,18,12,2080,576,4352],[25,130,36,1088,2304,4608],[7,848,40,80,2176,768,5120],[522,212,33,20,520,192,1280,6144]],[3,5,6,9,17,24,34,66,96,136,264,384]⟩,
  ⟨[[274,4097,1028,40,272,192,2560],[25,196,4098,68,288,1536],[560,1025,130,4100,264,48,2112],[532,33,2050,4104,528,320,1152],[292,2049,514,260,136,4112,1088],[7,896,2056,80,4128],[522,257,20,520,1056,4160,2176],[577,10,36,2064,576,4224,1280],[98,513,2052,1032,144,4352],[76,129,258,12,1040,2080,4608],[524,65,18,516,160,2304,5120],[148,328,545,1026,132,72,544,6144]],[3,5,6,9,17,24,34,66,96,384,640,768]⟩,
  ⟨[[112,4097,130,1028,264,96,2560],[25,4098,516,2080,1088,384],[176,1025,514,4100,72,48,2304],[641,928,66,2052,4104,1040,288,640],[7,864,328,4112,544,320,2176],[276,584,2049,272,4128,576,1152],[904,801,800,1026,20,136,4160,768],[530,257,36,1032,528,2112,4224],[577,513,2050,12,144,1056,4352],[196,33,18,2056,1280,4608],[524,65,258,520,2064,160,5120],[42,129,260,80,1536,6144]],[3,5,6,9,10,17,24,34,40,68,132,192]⟩,
  ⟨[[4097,2052,1032,144,544,320],[392,1025,4098,68,528,2080],[25,130,4100,1056,576,2304],[292,129,514,260,4104,2064,1088],[98,769,132,2056,4112,768],[84,276,513,10,20,4128,1152],[7,520,48,4160,2176,1280],[524,2049,1026,516,80,288,4224],[161,18,12,160,2112,4352,1536],[196,257,2050,40,1040,192,4608],[164,44,65,36,272,2560,5120],[656,33,258,1028,72,640,6144]],[3,5,6,9,17,24,34,66,96,136,264,384]⟩,
  ⟨[[146,4097,130,36,520,2112,1280],[4098,1028,40,144,576,2304],[290,1025,258,4100,72,2064,640],[769,18,2052,4104,96,1152,768],[672,608,1026,260,2056,4112,544],[392,2049,514,20,136,4128,1088],[49,388,386,1032,4160,384,2560],[536,530,257,68,528,2080,4224],[513,66,132,24,1056,4352],[193,292,296,2050,1040,288,4608],[98,532,34,516,264,2176,5120],[15,336,160,1536,6144]],[3,5,6,9,10,12,17,33,48,65,80,129,192,272,320]⟩,
  ⟨[[296,4097,66,20,40,1152,2560],[292,513,4098,24,288,1088,2176],[274,2049,4100,136,96,1536],[642,84,4104,80,2080,640,1280],[769,162,168,1028,4112,160,2112,768],[578,584,2052,1040,4128,576,384],[15,144,544,4160,2304],[98,536,1025,34,260,520,4224],[644,532,2050,516,72,1056,4352],[100,257,130,68,1032,2064,4608],[49,514,132,2056,320,5120],[193,1026,36,264,528,6144]],[3,5,6,9,10,12,17,18,33,48,65,129,192,258,272]⟩,
  ⟨[[84,4097,514,20,40,1152,2304],[552,388,4098,260,520,1040,2112],[98,152,4100,136,96,1280,2560],[193,274,516,4104,1056],[328,162,2052,4112,160,320,1536],[324,513,130,68,1032,2064,4128],[1026,36,2056,528,4160,384],[49,2050,1028,72,4224,768],[548,1025,66,24,544,2176,4352],[148,2049,34,132,264,1088,4608],[644,642,648,257,80,2080,640,5120],[15,144,288,576,6144]],[3,5,6,9,10,12,17,18,33,48,65,129,192,258,272]⟩,
  ⟨[[536,324,4097,1026,260,528,160],[580,392,4098,264,2064,1056,576],[770,152,4100,136,2080,1088],[292,82,4104,80,288,1152,2560],[100,257,2050,68,1032,4112,640],[388,2049,66,132,24,4128,1536],[146,513,2052,40,144,4160,1280],[15,272,544,2112,4224],[104,532,98,1025,20,96,2176,4352],[49,130,1028,2056,320,4608],[193,18,36,520,2304,5120],[34,516,72,1040,384,6144]],[3,5,6,9,10,12,17,33,48,65,129,192,258,514,768]⟩,
  ⟨[[584,664,4097,2050,260,520,144,1056],[788,408,1025,4098,516,136,272,2112],[577,616,130,4100,40,1040,576,2304],[802,2049,514,68,4104,288,1152],[456,385,34,72,4112,384,1536],[648,705,898,65,258,1028,2064,4128,640],[49,392,1026,264,4160,2560],[772,770,769,24,2080,1088,4224,768],[513,20,1032,96,2176,4352],[82,164,257,2056,4608],[328,449,360,129,2052,528,320,5120],[15,544,192,1280,6144]],[3,5,6,9,10,12,17,18,33,36,48,66,80,132,160]⟩,
  ⟨[[424,400,4097,514,2052,40,1088,384],[49,4098,132,1032,576,2304],[418,352,513,130,4100,2056,1040,288],[82,420,1025,260,4104,160,2560],[34,516,72,4112,2176,1280],[193,772,776,770,2064,4128,768],[664,258,1028,136,528,4160],[356,2050,36,24,320,4224,1536],[15,656,1056,2112,640,4352],[408,1026,68,264,144,2080,4608],[674,676,680,612,608,2049,272,544,5120],[616,257,20,520,96,1152,6144]],[3,5,6,9,10,12,17,18,33,48,65,66,80,129,192]⟩,
  ⟨[[608,98,4097,132,24,96,1280],[352,532,4098,1032,528,288,2176],[769,66,4100,2056,144,1056],[193,34,1028,4104,272,2560],[130,516,264,4112,2080,1088],[2050,260,72,1040,4128,640],[388,392,416,1025,514,2064,4160,384],[18,68,40,4224,2304,1536],[164,536,1026,36,520,2112,4352],[49,322,2052,136,320,4608],[168,2049,258,20,160,576,5120],[15,336,80,544,1152,6144]],[3,5,6,9,10,12,17,33,48,65,129,192,257,513,768]⟩,
  ⟨[[560,4097,66,1028,136,528,2304],[432,292,2049,4098,72,144,288,1536],[898,258,4100,2056,80,1056,640],[276,1025,130,260,4104,2080,576],[328,129,1026,2052,4112,544,320],[524,257,18,520,4128,2112,1152],[25,2050,516,160,4160,1280],[33,20,264,1088,4224,2560],[42,196,513,1040,4352],[7,368,1032,272,96,2176,4608],[392,65,514,36,2064,384,5120],[833,834,832,896,769,770,12,48,768,6144]],[3,5,6,9,10,17,24,34,40,68,132,192]⟩,
  ⟨[[388,592,4097,10,260,528,2080],[193,4098,36,2056,272,192,1536],[168,1025,514,4100,80,2304],[336,33,1026,132,4104,320,2560],[7,4112,2112,1152,768],[644,2049,258,72,1040,4128,640],[522,129,2052,520,48,4160,1280],[266,513,68,264,2064,1056,4224],[2050,12,144,544,1088,4352],[25,98,1028,384,4608],[65,18,516,288,2176,5120],[52,257,130,20,1032,576,6144]],[3,5,6,9,17,24,34,40,66,96,136,160]⟩,
  ⟨[[332,4097,12,144,1056,320,2560],[596,257,4098,20,136,2080,576],[562,784,1025,34,4100,2056,528,192],[641,292,513,18,4104,288,1088],[386,2052,1032,4112,544],[7,264,1040,4128,2112,640],[800,776,129,2050,1028,4160,768],[588,564,2049,516,72,48,4224,1280],[97,10,132,2064,4352,1536],[25,1026,68,160,2304,4608],[556,586,308,66,36,520,272,2176,5120],[594,554,300,340,514,260,40,80,1152,6144]],[3,5,6,9,17,24,33,65,96,130,258,384]⟩,
  ⟨[[304,4097,130,2052,1032,48,576],[672,552,65,4098,20,544,2304],[392,2049,514,4100,80,1056],[324,1025,2050,260,4104,528,160],[161,129,10,68,4112,1280,2560],[524,193,258,516,1040,4128,192],[148,257,1026,132,520,2080,4160],[7,40,2064,320,4224,1536],[98,513,1028,2056,144,4352],[274,33,12,272,2112,1152,4608],[769,18,36,72,2176,768,5120],[25,642,292,288,1088,640,6144]],[3,5,6,9,17,24,34,66,96,136,264,384]⟩,
  ⟨[[564,4097,130,20,264,544,1088],[76,332,4098,72,2064,160,1536],[42,554,330,10,4100,1040,320,2176],[180,513,132,4104,48,2112,1280],[97,896,1026,2052,4112],[7,1032,144,4128,576,2304],[52,257,514,36,2056,4160,1152],[338,298,258,1028,40,80,4224,2560],[25,2050,516,1056,192,4352],[204,170,2049,34,68,136,272,4608],[82,129,18,260,520,2080,5120],[594,1025,66,12,528,288,6144]],[3,5,6,9,17,24,33,65,96,384,640,768]⟩,
  ⟨[[612,552,546,4097,68,144,544,1280],[232,257,4098,2052,136,528,96],[82,1025,4100,264,160,2560],[833,65,36,4104,2064,1152,768],[802,352,514,1032,4112,288,2176],[648,776,1026,520,4128,2112],[674,34,1028,24,4160,640,2304],[49,258,516,2056,1088,4224],[584,705,129,2050,20,1056,576,4352],[360,2049,130,40,1040,320,4608],[388,513,72,2080,5120],[15,224,272,192,1536,6144]],[3,5,6,9,10,12,17,18,33,48,66,80,132,260,384]⟩,
  ⟨[[52,4097,66,136,48,1280,2560],[65,4098,36,264,528,2176],[274,129,4100,72,272,2080,1536],[289,257,18,2052,4104,1088,640],[776,896,772,33,1026,4112,2112,768],[584,2049,258,1028,520,144,4128],[268,560,545,2050,260,544,4160,1152],[42,1025,20,576,4224,2304],[97,130,516,1032,2064,96,4352],[7,2056,1040,160,320,4608],[25,196,514,288,5120],[82,513,12,80,1056,384,6144]],[3,5,6,9,10,17,24,34,40,68,132,192]⟩,
  ⟨[[4097,36,136,2064,576,1280],[577,513,4098,20,1032,160,2304],[530,536,257,4100,528,2080,1152],[352,532,2049,1026,516,4104],[672,897,2050,1028,72,4112,640],[65,258,132,520,1040,4128],[546,1025,514,260,24,4160,2176],[15,784,1056,2112,4224,768],[208,34,2056,4352,1536],[385,18,2052,40,1088,384,4608],[49,130,68,264,2560,5120],[552,548,129,66,272,544,6144]],[3,5,6,9,10,12,17,33,48,80,96,144,192,288,320]⟩,
  ⟨[[344,424,672,4097,2050,264,80,160],[616,664,400,2049,4098,1028,520,144,96],[608,546,257,4100,1040,544,2176],[772,65,18,4104,2080,1152],[680,1025,258,40,4112,2112,640],[408,514,2052,136,272,4128,1088],[530,132,528,1056,4160,2304],[15,336,352,320,4224,1536],[194,513,36,1032,2064,4352],[49,1026,68,2056,384,4608],[360,416,290,20,72,288,2560,5120],[600,129,34,24,576,1280,6144]],[3,5,6,9,10,12,17,33,48,66,130,192,260,516,768]⟩,
  ⟨[[168,4097,514,260,136,2064,1088],[97,4098,12,144,2304,1536],[336,513,10,4100,80,1056,2176],[644,2049,1026,516,4104,48,320],[129,36,520,4112,2112,1280],[386,1025,20,72,4128,2560],[257,1028,2056,528,160,4160],[7,1032,272,2080,576,4224],[25,66,2052,544,1152,4352],[328,34,132,264,1040,4608],[296,641,304,2050,68,288,640,5120],[772,769,18,40,192,768,6144]],[3,5,6,9,17,24,33,65,96,130,258,384]⟩,
  ⟨[[324,4097,34,68,136,1040,2560],[129,4098,516,24,96,1280],[400,4100,520,2080,1088],[292,4104,288,576,2176],[15,608,4112,544,1152,2304],[200,2050,1028,4128,192,768],[168,2049,1026,260,40,528,4160],[328,1025,514,36,2064,320,4224],[82,513,132,2056,1056,4352],[164,257,1032,160,2112,4608],[49,258,2052,72,640,5120],[296,65,130,20,264,1536,6144]],[3,5,6,9,10,12,17,18,33,48,66,80,144,272,384]⟩,
  ⟨[[112,4097,258,132,2056,1536],[672,1025,4098,68,24,2304],[33,4100,264,528,192],[400,2050,516,4104,1088],[257,1026,2052,40,4112,576],[514,260,72,2064,4128,1152],[2049,130,36,520,4160,1280],[15,1056,2112,4224,768],[65,34,20,1032,4352,2560],[17,66,1028,288,2176,4608],[833,513,18,136,2080,5120],[836,834,840,129,1040,320,6144]],[3,5,6,9,10,12,48,80,96,144,160,272,384,544,640]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem paletteOK : correct palettes = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered5q0 : Colored d5q0 :=
  checkLevel_ok palettes _ 0x1000044000040000000000002000080000000080000000 paletteOK (by decide +kernel)
theorem done5q0 : Finished 5 0 := finishLevel cert5q0 covered5q0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered5q1 : Colored d5q1 :=
  checkLevel_ok palettes _ 0x1450800410400800820800000030000010000001001400020850000000020c0000000000100000000000044000000000002000 paletteOK (by decide +kernel)
theorem done5q1 : Finished 5 1 := finishLevel cert5q1 covered5q1
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered5q2 : Colored d5q2 :=
  checkLevel_ok palettes _ 0xa9142000000100000005023000000980002000000000000000004080000000080005101100 paletteOK (by decide +kernel)
theorem done5q2 : Finished 5 2 := finishLevel cert5q2 covered5q2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered6q0 : Colored d6q0 :=
  checkLevel_ok palettes _ 0x400411041040410000040010010000400000410031410000000010000030c00000c0002040043000045000080080000000001080000000000003082000002000000000 paletteOK (by decide +kernel)
theorem done6q0 : Finished 6 0 := finishLevel cert6q0 covered6q0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered6q1 : Colored d6q1 :=
  checkLevel_ok palettes _ 0x8108108208208214308000000001a0000400440420010800000020190440031000000000186001400010010800011030c300000200208000100204010201800100000014504208d00004001300000000010d00000000000000400014104100000200000001a0e600001a0c0004000000000000101142000002002618000000000080100000000 paletteOK (by decide +kernel)
theorem done6q1 : Finished 6 1 := finishLevel cert6q1 covered6q1
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered6q2 : Colored d6q2 :=
  checkLevel_ok palettes _ 0x800000820250806c08c00010006c06c000000099b00200002310014000010008008000400000070000401c00270001c01b00008000570000200001b001004000000000000000004000044022000000004800080000102085004140044002 paletteOK (by decide +kernel)
theorem done6q2 : Finished 6 2 := finishLevel cert6q2 covered6q2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered7q0 : Colored d7q0 :=
  checkLevel_ok palettes _ 0x644420920330b1c11c83cf20824120110118804a2070410411072010072000400072d60c40c000810000028604f0461842071011011c41041071861071011090091841801c60061880030000000c40401c60800010400021001441810412000861c10802863c00000800c01c81c60060000000872c000a0070800000001c128120200200000000428a0841861801c0000083006000000000022000000 paletteOK (by decide +kernel)
theorem done7q0 : Finished 7 0 := finishLevel cert7q0 covered7q0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem covered7q1 : Colored d7q1 :=
  checkLevel_ok palettes _ 0x110837650c00110440530000446590004455d744d0002de04438000b40e14b1510408170410004c010e2d061810438448004209100208249708540e3955421032d974e69a00004b00d04e1011010052c004238110e44274b11a6180054cd2cb4182d305510d0576000810825d935014108d64010338300000b00434d10d34e14034414d2cb34d00e00e0402ce34b34200d01034234d10000034d34d00004d00100000008208100038010e10400e10000260000461900001a34060260015104144e0100134c0a000230820800c014d64d1130823443400000004835c01406835cd34434d10000000d00e41e4c400111210000040014e38110400400e3986006000006186004d001834d00000010234400000000054089a60000001900404201a60000014e080002359000000 paletteOK (by decide +kernel)
theorem done7q1 : Finished 7 1 := finishLevel cert7q1 covered7q1

end Ten20

namespace Ten20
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
    (lo : 3027574583175083951243 ≤ (s * 16 + m) * 2^64 + t % (2^64))
    (hi : (s * 16 + m) * 2^64 + t % (2^64) < 3085797171313066334920) :
    s = 10 ∧ m ≤ 7 := by
  have tail := Nat.mod_lt t (show 0 < 2^64 by decide)
  rw [show (2 : ℕ)^64 = 18446744073709551616 by decide] at tail lo hi
  omega

private theorem levels (m q : ℕ) (lo : 5 ≤ m) (hi : m ≤ 7)
    (shape : q = 0 ∨ (q = 1 ∧ m ≤ 7) ∨ (q = 2 ∧ m ≤ 6)) : Finished m q := by
  have options : m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases shape with rfl | ⟨rfl, _⟩ | ⟨rfl, small⟩
  · rcases options with rfl | rfl | rfl
    · exact done5q0
    · exact done6q0
    · exact done7q0
  · rcases options with rfl | rfl | rfl
    · exact done5q1
    · exact done6q1
    · exact done7q1
  · rcases (show m = 5 ∨ m = 6 by omega) with rfl | rfl
    · exact done5q2
    · exact done6q2

end Ten20

open Finset Ten20

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  apply Ten20.cover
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
    (levels _ _ mn bound shape)
