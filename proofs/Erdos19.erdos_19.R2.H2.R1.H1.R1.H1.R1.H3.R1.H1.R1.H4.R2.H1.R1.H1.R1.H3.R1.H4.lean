import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1

/-
The nine-point remainder of the third interval.

The cost bound excludes support eight at the bottom of this interval.
Choose one triple on each of five remaining edges. The triples are linear.
After an initial labeling, adding one triple at a time and checking explicit
permutations gives 19 possible representatives. No use of the low bits
is needed to color these cases.

For each representative we list a superset of all possible completed edges.
The pool splits on the presence of particular rows. Equal colors in a table
never meet in exactly one point. The kernel checks all 456 tables, the
normalization certificates and the coverage of all eligible rows.

Kirchweger, Peitl and Szeider, SAT 2023, Proposition 9 and Theorem 14,
already establish colorability in the 13-vertex range with at least 55
edges by SAT. Here the nine-point coloring lemma works without the cost
bound or deletion tie-break. It uses explicit local colorings checked in
Lean, independently of the SAT computation.
-/

namespace WindowNine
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
end WindowNine

namespace WindowNine
open Finset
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

end WindowNine
namespace WindowNine

open Finset

def Nine : Prop :=
  ∀ (F : Family) (x : Edge), x ∈ F →
    (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
    6 ≤ F.card → (F.biUnion id).card = 12 →
    ((F.erase x).biUnion id).card = 9 → Good F

theorem size9 (G : Family) (x : Edge) (hx : x ∈ G)
    (big : ∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5)
    (cost : ∑ a ∈ G, (a.card.choose 2 - 1) ≤ 23)
    (all : (G.biUnion id).card = 12)
    (t : ℕ)
    (lo : 2561793878071224881821 ≤
      (((G.erase x).biUnion id).card * 16 + (G.erase x).card) * 2^64 + t % (2^64))
    (hi : (((G.erase x).biUnion id).card * 16 + (G.erase x).card) * 2^64 + t % (2^64)
      < 2794684230623154416532) : ((G.erase x).biUnion id).card = 9 := by
  have tail := Nat.mod_lt t (show 0 < 2^64 by decide)
  rw [show (2 : ℕ)^64 = 18446744073709551616 by decide] at lo hi tail
  by_cases small : ((G.erase x).biUnion id).card ≤ 8
  · have full : (x ∪ (G.erase x).biUnion id).card = 12 := by
      have z : ((insert x (G.erase x)).biUnion id).card = 12 := by
        rw [insert_erase hx]
        exact all
      rw [biUnion_insert] at z
      exact z
    have size := card_union_le x ((G.erase x).biUnion id)
    have x4 : 4 ≤ x.card := by omega
    have cx : 5 ≤ x.card.choose 2 - 1 := by
      have b := Nat.choose_le_choose 2 x4
      have c : Nat.choose 4 2 = 6 := by decide
      omega
    have rest : (G.erase x).card * 2 ≤ ∑ a ∈ G.erase x, (a.card.choose 2 - 1) := by
      calc
        _ = ∑ _a ∈ G.erase x, 2 := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro a ha
          have b := Nat.choose_le_choose 2 (big a (mem_of_mem_erase ha)).1
          have c : Nat.choose 3 2 = 3 := by decide
          omega
    have add := add_sum_erase G (fun a : Edge => a.card.choose 2 - 1) hx
    have limit : (G.erase x).card ≤ 9 := by omega
    omega
  · omega

end WindowNine

open WindowNine Finset

theorem nine_implies_H4 (nine : Nine) : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H4 := by
  apply WindowNine.cover
  intro G valid dense witness
  obtain ⟨x,hx,_,lo,hi⟩ := witness
  exact nine G x hx.1 valid.1 valid.2.1 dense.1 dense.2.2
    (size9 G x hx.1 valid.1 valid.2.2 dense.2.2 _ lo hi)


namespace WindowNine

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

end WindowNine

namespace WindowNine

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

end WindowNine

namespace WindowNine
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

end WindowNine

namespace WindowNine
open Finset

def Lin (R : Family) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1

theorem extract_five (R : Family) (many : 5 ≤ R.card)
    (large : ∀ a ∈ R, 3 ≤ a.card) (lin : Lin R) :
    ∃ T : Family, T.card = 5 ∧ Lin T ∧
      ∀ t ∈ T, t.card = 3 ∧ ∃ a ∈ R, t ⊆ a := by
  classical
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq many
  have choice (a : Edge) (h : a ∈ S) : ∃ t : Edge, t ⊆ a ∧ t.card = 3 :=
    exists_subset_card_eq (large a (sub h))
  let f (a : Edge) := if h : a ∈ S then Classical.choose (choice a h) else ∅
  have spec (a : Edge) (ha : a ∈ S) : f a ⊆ a ∧ (f a).card = 3 := by
    simp only [f, dif_pos ha]
    exact Classical.choose_spec (choice a ha)
  have small (a : Edge) (ha : a ∈ S) (b : Edge) (hb : b ∈ S) (hne : a ≠ b) :
      (f a ∩ f b).card ≤ 1 := by
    apply le_trans _ (lin a (sub ha) b (sub hb) hne)
    apply card_le_card
    intro v hv
    obtain ⟨va,vb⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(spec a ha).1 va,(spec b hb).1 vb⟩
  refine ⟨S.image f,?_,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact num
    · intro a ha b hb e
      by_contra bad
      have u := small a ha b hb bad
      rw [e,inter_self,(spec b hb).2] at u
      omega
  · intro a ha b hb ne
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact small s hs u hu (fun e => ne (congrArg f e))
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact ⟨(spec a ha).2,a,sub ha,(spec a ha).1⟩

def Eligible (A Y : Edge) (T : Family) (z : Edge) : Prop :=
  (3 ≤ z.card ∧ z.card ≤ 5 ∧
    ((z ⊆ A ∧ ∀ t ∈ T, t ⊆ z ∨ (t ∩ z).card ≤ 1) ∨
     (z \ A = Y ∧ ∀ t ∈ T, (t ∩ z).card ≤ 1))) ∨
  (z.card = 2 ∧ ¬ z ⊆ Y ∧ ∀ t ∈ T, ¬ z ⊆ t)

def Frames : Prop :=
  ∀ (A Y : Edge) (T : Family), A.card = 9 → Y.card = 3 → Disjoint A Y →
    T.card = 5 → Lin T → (∀ t ∈ T, t ⊆ A ∧ t.card = 3) →
    ∃ (e : Fin 13 ≃ Fin 13) (P : Rows), Solves P ∧
      ∀ z : Edge, Eligible A Y T z → ∃ a ∈ P, a.toFinset = z.map e.toEmbedding

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem frames_imply_nine (cases9 : Frames) : Nine := by
  intro F x hx sizes lin many full sz
  let R := F.erase x
  let A := R.biUnion id
  let Y := x \ A
  have inA : ∀ a ∈ R, a ⊆ A := fun a ha v hv => mem_biUnion.mpr ⟨a,ha,hv⟩
  have inF {a : Edge} (h : a ∈ R) : a ∈ F := mem_of_mem_erase h
  have yr : Y.card = 3 := by
    have together : (A ∪ x).card = 12 := by
      have eq : ((insert x R).biUnion id).card = 12 := by
        unfold R
        rw [insert_erase hx]
        exact full
      rw [biUnion_insert,union_comm] at eq
      exact eq
    have h := card_union_of_disjoint (show Disjoint A (x \ A) from disjoint_sdiff)
    rw [union_sdiff_self_eq_union,together] at h
    change A.card = 9 at sz
    unfold Y
    omega
  have five : 5 ≤ R.card := by
    have n := card_erase_add_one hx
    unfold R
    omega
  obtain ⟨T,ct,lt,spec⟩ := extract_five R five (fun t ht => (sizes t (inF ht)).1)
    (fun a ha b hb => lin a (inF ha) b (inF hb))
  have located (t : Edge) (ht : t ∈ T) : t ⊆ A ∧ t.card = 3 := by
    obtain ⟨c,a,ha,h⟩ := spec t ht
    exact ⟨Subset.trans h (inA a ha),c⟩
  obtain ⟨e,P,sol,coverP⟩ := cases9 A Y T sz yr disjoint_sdiff ct lt located
  have near (t : Edge) (ht : t ∈ T) (z : Edge) (hz : z ∈ F)
      (hne : ∀ a ∈ R, t ⊆ a → a ≠ z) : (t ∩ z).card ≤ 1 := by
    obtain ⟨_,a,ha,u⟩ := spec t ht
    apply le_trans _ (lin a (inF ha) z hz (hne _ ha u))
    apply card_le_card
    intro v hv
    obtain ⟨vt,vz⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨u vt,vz⟩
  have big (z : Edge) (hz : z ∈ F) : Eligible A Y T z := by
    refine Or.inl ⟨(sizes z hz).1,(sizes z hz).2,?_⟩
    by_cases eq : z = x
    · subst z
      exact Or.inr ⟨rfl,fun t ht => near t ht x hx (fun a ha _ => (mem_erase.mp ha).1)⟩
    · refine Or.inl ⟨inA z (mem_erase.mpr ⟨eq,hz⟩),?_⟩
      intro t ht
      by_cases h : t ⊆ z
      · exact Or.inl h
      · exact Or.inr (near t ht z hz (fun a _ u v => h (v ▸ u)))
  have back (b : Edge) (hb : b ∈ completed (relabel e F)) :
      ∃ z : Edge, z.map e.toEmbedding = b ∧ Eligible A Y T z := by
    rcases mem_union.mp hb with hf | hp
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
      exact ⟨z,rfl,big _ hz⟩
    · obtain ⟨pair,not_in⟩ := mem_filter.mp hp
      let z := b.map e.symm.toEmbedding
      have eq : z.map e.toEmbedding = b := by
        unfold z
        rw [map_map]
        have e0 : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl _ := by
          ext v
          simp
        rw [e0,map_refl]
      have uncovered (a : Edge) (ha : a ∈ F) : ¬ z ⊆ a := by
        intro h
        apply not_in _ (mem_image.mpr ⟨a,ha,rfl⟩)
        rw [←eq]
        exact map_subset_map.mpr h
      refine ⟨z,eq,Or.inr ⟨?_,?_,?_⟩⟩
      · rw [show z = b.map e.symm.toEmbedding from rfl,card_map]
        exact (mem_powersetCard.mp pair).2
      · exact fun h => uncovered x hx (Subset.trans h sdiff_subset)
      · intro t ht h
        obtain ⟨_,a,ha,u⟩ := spec t ht
        exact uncovered a (inF ha) (Subset.trans h u)
  apply transfer e
  apply sol _ (linear_completed _ (map_linear e F lin))
  intro b hb
  obtain ⟨z,rfl,hz⟩ := back b hb
  exact coverP z hz

theorem frames_imply_H4 (c : Frames) : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H4 :=
  nine_implies_H4 (frames_imply_nine c)


end WindowNine

namespace WindowNine
open Finset
def first9 : Row := [0,1,2,3,4,5,6,7,8]
def last3 : Row := [9,10,11]
def I9 : Edge := first9.toFinset
def O3 : Edge := last3.toFinset

def decode9 (n : ℕ) (v : Fin 13) : Fin 13 :=
  if v.val < 9 then ⟨n / 9^(8 - v.val) % 9, by
    have := Nat.mod_lt (n / 9^(8 - v.val)) (by decide : 0 < 9)
    omega⟩ else v

def canJoin (F : Family) (a : Edge) := ∀ s ∈ F, (s ∩ a).card ≤ 1

def unpack9 (p : Rows) : Family := (p.map List.toFinset).toFinset

theorem edge_in (z : Edge) (p : Rows) : z ∈ unpack9 p ↔ ∃ s ∈ p, s.toFinset = z := by
  rw [unpack9,List.mem_toFinset,List.mem_map]

def eqR (a b : Row) : Bool := (a.all b.contains) && (b.all a.contains)
def subL (P Q : Rows) : Bool := P.all fun a => Q.any fun b => eqR a b

theorem eqR_ok {a b : Row} (h : eqR a b = true) : a.toFinset = b.toFinset := by
  simp only [eqR,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  ext v
  simp only [List.mem_toFinset]
  exact ⟨h.1 v,h.2 v⟩

theorem subL_ok {P Q : Rows} (h : subL P Q = true) : unpack9 P ⊆ unpack9 Q := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := (edge_in _ _).mp hz
  obtain ⟨b,hb,g⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a ha)
  exact (edge_in _ _).mpr ⟨b,hb,(eqR_ok g).symm⟩

def allowed (F : Rows) (a : Row) : Bool :=
  !(decide a.Nodup) || F.all fun s => decide ((a.filter fun v => s.contains v).length ≤ 1)

theorem allowed_ok (F : Rows) (a : Row) (h : canJoin (unpack9 F) a.toFinset) :
    allowed F a = true := by
  rw [allowed,Bool.or_eq_true]
  by_cases nd : a.Nodup
  · right
    apply List.all_eq_true.mpr
    intro s hs
    have hit := h s.toFinset ((edge_in _ _).mpr ⟨s,hs,rfl⟩)
    have sub : (a.filter fun v => s.contains v).toFinset ⊆ s.toFinset ∩ a.toFinset := by
      intro v hv
      obtain ⟨ha,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
      exact mem_inter.mpr ⟨List.mem_toFinset.mpr (List.contains_iff_mem.mp hb),List.mem_toFinset.mpr ha⟩
    have val := (card_le_card sub).trans hit
    rw [List.toFinset_card_of_nodup (nd.filter _)] at val
    exact decide_eq_true val
  · left
    simp [nd]

def match9 (L : List Rows) (R : Rows) (u : ℕ × ℕ) : Bool :=
  let f := decode9 u.2
  let vs := List.finRange 13
  let S := R.map (List.map f)
  match L[u.1]? with
  | none => false
  | some Q => vs.all (vs.map f).contains && eqR (first9.map f) first9 &&
    eqR (last3.map f) last3 && subL S Q && subL Q S

def Moves (F : Family) (L : List Rows) : Prop :=
  ∃ e : Fin 13 ≃ Fin 13, I9.map e.toEmbedding = I9 ∧ O3.map e.toEmbedding = O3 ∧
    ∃ Q ∈ L, relabel e F = unpack9 Q

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem match9_ok (F : Rows) (L : List Rows) (u : ℕ × ℕ)
    (h : match9 L F u = true) : Moves (unpack9 F) L := by
  let f := decode9 u.2
  unfold match9 at h
  dsimp only at h
  split at h
  · contradiction
  next Q valid =>
    simp only [Bool.and_eq_true] at h
    have onto : Function.Surjective f := by
      intro b
      have hb := List.all_eq_true.mp h.1.1.1.1 b (by simp)
      obtain ⟨a,_,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hb)
      exact ⟨a,eq⟩
    let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto)
    have mapEq (s : Row) : s.toFinset.map e.toEmbedding = (s.map f).toFinset := by
      ext x
      simp only [mem_map,List.mem_toFinset,List.mem_map]
      rfl
    refine ⟨e, ?_, ?_, Q,List.mem_of_getElem? valid,?_⟩
    · exact (mapEq _).trans (eqR_ok h.1.1.1.2)
    · exact (mapEq _).trans (eqR_ok h.1.1.2)
    · have eq : unpack9 (F.map (List.map f)) = unpack9 Q :=
        Subset.antisymm (subL_ok h.1.2) (subL_ok h.2)
      rw [←eq]
      ext z
      rw [relabel,mem_image,edge_in]
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨s,hs,rfl⟩ := (edge_in _ _).mp ha
        exact ⟨s.map f,List.mem_map.mpr ⟨s,hs,rfl⟩,(mapEq s).symm⟩
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
        exact ⟨s.toFinset,(edge_in _ _).mpr ⟨s,hs,rfl⟩,mapEq s⟩

def replay (F : Rows) (L : List Rows) : Rows → List (ℕ × ℕ) → Bool
  | [], _ => true
  | a :: tail, w =>
    if allowed F a then
      match w with
      | [] => false
      | u :: rest => match9 L (a :: F) u && replay F L tail rest
    else replay F L tail w

theorem replay_ok (F : Rows) (L : List Rows) (A : Rows) (W : List (ℕ × ℕ))
    (h : replay F L A W = true) :
    ∀ a ∈ A, canJoin (unpack9 F) a.toFinset → Moves (insert a.toFinset (unpack9 F)) L := by
  induction A generalizing W with
  | nil => simp
  | cons a A ih =>
    by_cases ha : allowed F a = true
    · cases W with
      | nil => simp [replay,ha] at h
      | cons u rest =>
        simp only [replay, if_pos ha, Bool.and_eq_true] at h
        intro b hb ok
        rcases List.mem_cons.mp hb with eq|ht
        · subst b
          have q := match9_ok _ _ _ h.1
          rw [show unpack9 (a :: F) = insert a.toFinset (unpack9 F) by simp [unpack9]] at q
          exact q
        · exact ih rest h.2 b ht ok
    · simp only [replay,if_neg ha] at h
      intro b hb ok
      rcases List.mem_cons.mp hb with eq|ht
      · subst b
        exact (ha (allowed_ok F a ok)).elim
      · exact ih W h b ht ok
end WindowNine

namespace WindowNine
open Finset
def allTri : List (List (Fin 13)) := [[0,1,2],[0,1,3],[0,1,4],[0,1,5],[0,1,6],[0,1,7],[0,1,8],[0,2,3],[0,2,4],[0,2,5],[0,2,6],[0,2,7],[0,2,8],[0,3,4],[0,3,5],[0,3,6],[0,3,7],[0,3,8],[0,4,5],[0,4,6],[0,4,7],[0,4,8],[0,5,6],[0,5,7],[0,5,8],[0,6,7],[0,6,8],[0,7,8],[1,2,3],[1,2,4],[1,2,5],[1,2,6],[1,2,7],[1,2,8],[1,3,4],[1,3,5],[1,3,6],[1,3,7],[1,3,8],[1,4,5],[1,4,6],[1,4,7],[1,4,8],[1,5,6],[1,5,7],[1,5,8],[1,6,7],[1,6,8],[1,7,8],[2,3,4],[2,3,5],[2,3,6],[2,3,7],[2,3,8],[2,4,5],[2,4,6],[2,4,7],[2,4,8],[2,5,6],[2,5,7],[2,5,8],[2,6,7],[2,6,8],[2,7,8],[3,4,5],[3,4,6],[3,4,7],[3,4,8],[3,5,6],[3,5,7],[3,5,8],[3,6,7],[3,6,8],[3,7,8],[4,5,6],[4,5,7],[4,5,8],[4,6,7],[4,6,8],[4,7,8],[5,6,7],[5,6,8],[5,7,8],[6,7,8]]
private def ninePoints : List (Fin 13) := [0,1,2,3,4,5,6,7,8]

-- A list-only enumeration keeps the finite check independent of Finset equality.
private def subsequences9 : List (Fin 13) → List (List (Fin 13))
  | [] => [[]]
  | x :: xs =>
    let tail := subsequences9 xs
    tail ++ tail.map (x :: ·)

private theorem filter_mem9 (p : Fin 13 → Bool) (xs : List (Fin 13)) :
    xs.filter p ∈ subsequences9 xs := by
  induction xs with
  | nil => simp [subsequences9]
  | cons x xs ih =>
    cases h : p x <;> simp [subsequences9, h, ih]


-- A finite list check, avoiding reduction of a powerset as a quotient.
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hit3 : ((subsequences9 ninePoints).all fun a =>
    !(a.length == 3) || allTri.contains a) = true := by decide +kernel

def triples9 : List Edge := allTri.map List.toFinset

theorem all3 (t : Edge) (inside : t ⊆ I9) (ct : t.card = 3) : t ∈ triples9 := by
  let l := ninePoints.filter fun x => decide (x ∈ t)
  have sub : t ⊆ ninePoints.toFinset := by simpa [ninePoints, I9, first9] using inside
  have eq : l.toFinset = t := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (sub h), h⟩⟩
  have size : l.length = t.card := by
    have nd : ninePoints.Nodup := by decide
    exact (List.toFinset_card_of_nodup (nd.filter _)).symm.trans (congrArg card eq)
  have hit := List.all_eq_true.mp hit3 l (filter_mem9 _ _)
  simp only [size,ct,beq_self_eq_true, Bool.not_true,Bool.false_or] at hit
  exact List.mem_map.mpr ⟨l,List.contains_iff_mem.mp hit,eq⟩

def m0_0 : Rows := []
def level0 : List Rows := [m0_0]
def m1_0 : Rows := [[0,1,2]]
def level1 : List Rows := [m1_0]
def m2_0 : Rows := [[0,3,4],[0,1,2]]
def m2_1 : Rows := [[3,4,5],[0,1,2]]
def level2 : List Rows := [m2_0,m2_1]
def m3_0 : Rows := [[0,3,6],[3,4,5],[0,1,2]]
def m3_1 : Rows := [[0,5,6],[0,3,4],[0,1,2]]
def m3_2 : Rows := [[1,3,5],[0,3,4],[0,1,2]]
def m3_3 : Rows := [[3,6,7],[3,4,5],[0,1,2]]
def m3_4 : Rows := [[6,7,8],[3,4,5],[0,1,2]]
def level3 : List Rows := [m3_0,m3_1,m3_2,m3_3,m3_4]
def m4_0 : Rows := [[0,3,6],[6,7,8],[3,4,5],[0,1,2]]
def m4_1 : Rows := [[0,3,8],[3,6,7],[3,4,5],[0,1,2]]
def m4_2 : Rows := [[0,4,6],[3,6,7],[3,4,5],[0,1,2]]
def m4_3 : Rows := [[0,6,8],[3,6,7],[3,4,5],[0,1,2]]
def m4_4 : Rows := [[0,7,8],[0,5,6],[0,3,4],[0,1,2]]
def m4_5 : Rows := [[1,3,7],[0,3,6],[3,4,5],[0,1,2]]
def m4_6 : Rows := [[1,4,6],[0,3,6],[3,4,5],[0,1,2]]
def m4_7 : Rows := [[1,4,7],[0,3,6],[3,4,5],[0,1,2]]
def m4_8 : Rows := [[2,3,6],[1,3,5],[0,3,4],[0,1,2]]
def m4_9 : Rows := [[2,4,5],[1,3,5],[0,3,4],[0,1,2]]
def m4_10 : Rows := [[4,6,8],[3,6,7],[3,4,5],[0,1,2]]
def level4 : List Rows := [m4_0,m4_1,m4_2,m4_3,m4_4,m4_5,m4_6,m4_7,m4_8,m4_9,m4_10]
def m5_0 : Rows := [[0,3,8],[0,4,6],[3,6,7],[3,4,5],[0,1,2]]
def m5_1 : Rows := [[0,5,6],[4,6,8],[3,6,7],[3,4,5],[0,1,2]]
def m5_2 : Rows := [[0,5,7],[0,4,6],[3,6,7],[3,4,5],[0,1,2]]
def m5_3 : Rows := [[0,7,8],[4,6,8],[3,6,7],[3,4,5],[0,1,2]]
def m5_4 : Rows := [[1,3,7],[1,4,6],[0,3,6],[3,4,5],[0,1,2]]
def m5_5 : Rows := [[1,3,8],[0,4,6],[3,6,7],[3,4,5],[0,1,2]]
def m5_6 : Rows := [[1,3,8],[0,6,8],[3,6,7],[3,4,5],[0,1,2]]
def m5_7 : Rows := [[1,3,8],[1,4,7],[0,3,6],[3,4,5],[0,1,2]]
def m5_8 : Rows := [[1,4,6],[0,3,6],[6,7,8],[3,4,5],[0,1,2]]
def m5_9 : Rows := [[1,4,6],[0,6,8],[3,6,7],[3,4,5],[0,1,2]]
def m5_10 : Rows := [[1,4,7],[0,3,6],[6,7,8],[3,4,5],[0,1,2]]
def m5_11 : Rows := [[1,4,8],[0,6,8],[3,6,7],[3,4,5],[0,1,2]]
def m5_12 : Rows := [[1,5,6],[0,4,6],[3,6,7],[3,4,5],[0,1,2]]
def m5_13 : Rows := [[1,5,7],[0,4,6],[3,6,7],[3,4,5],[0,1,2]]
def m5_14 : Rows := [[2,3,6],[2,4,5],[1,3,5],[0,3,4],[0,1,2]]
def m5_15 : Rows := [[2,3,8],[1,3,7],[0,3,6],[3,4,5],[0,1,2]]
def m5_16 : Rows := [[2,4,6],[1,4,7],[0,3,6],[3,4,5],[0,1,2]]
def m5_17 : Rows := [[2,5,6],[1,4,6],[0,3,6],[3,4,5],[0,1,2]]
def m5_18 : Rows := [[5,7,8],[4,6,8],[3,6,7],[3,4,5],[0,1,2]]
def level5 : List Rows := [m5_0,m5_1,m5_2,m5_3,m5_4,m5_5,m5_6,m5_7,m5_8,m5_9,m5_10,m5_11,m5_12,m5_13,m5_14,m5_15,m5_16,m5_17,m5_18]
def w0_0 : List (ℕ × ℕ) := [(0,6053444),(0,6525836),(0,6630812),(0,6648308),(0,6650900),(0,6651260),(0,6651308),(0,15028892),(0,15133868),(0,15151364),(0,15153956),(0,15154316),(0,15154364),(0,16551044),(0,16568540),(0,16571132),(0,16571492),(0,16571540),(0,16778492),(0,16781084),(0,16781444),(0,16781492),(0,16810244),(0,16810604),(0,16810652),(0,16814492),(0,16814540),(0,16815044),(0,129820148),(0,129925124),(0,129942620),(0,129945212),(0,129945572),(0,129945620),(0,131342300),(0,131359796),(0,131362388),(0,131362748),(0,131362796),(0,131569748),(0,131572340),(0,131572700),(0,131572748),(0,131601500),(0,131601860),(0,131601908),(0,131605748),(0,131605796),(0,131606300),(0,148348412),(0,148365908),(0,148368500),(0,148368860),(0,148368908),(0,148575860),(0,148578452),(0,148578812),(0,148578860),(0,148607612),(0,148607972),(0,148608020),(0,148611860),(0,148611908),(0,148612412),(0,150937820),(0,150940412),(0,150940772),(0,150940820),(0,150969572),(0,150969932),(0,150969980),(0,150973820),(0,150973868),(0,150974372),(0,151284500),(0,151284860),(0,151284908),(0,151288748),(0,151288796),(0,151289300),(0,151329572),(0,151329620),(0,151330124),(0,151335308)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step0_0 : ∀ a ∈ allTri, canJoin (unpack9 m0_0) a.toFinset → Moves (insert a.toFinset (unpack9 m0_0)) level1 :=
  replay_ok _ _ _ w0_0 (by decide +kernel)
def w1_0 : List (ℕ × ℕ) := [(0,6053444),(0,6059276),(0,6060572),(0,6060788),(0,6060820),(0,6164252),(0,6165548),(0,6165764),(0,6165796),(0,6183044),(0,6183260),(0,6183292),(0,6185852),(0,6185884),(0,6186244),(0,44317196),(0,44323028),(0,44324324),(0,44324540),(0,44324572),(0,44428004),(0,44429300),(0,44429516),(0,44429548),(0,44446796),(0,44447012),(0,44447044),(0,44449604),(0,44449636),(0,44449996),(0,52820252),(0,52826084),(0,52827380),(0,52827596),(0,52827628),(0,52931060),(0,52932356),(0,52932572),(0,52932604),(0,52949852),(0,52950068),(0,52950100),(0,52952660),(0,52952692),(0,52953052),(1,6053444),(1,6054092),(1,6054236),(1,6054260),(1,6065756),(1,6065900),(1,6065924),(1,6067844),(1,6067868),(1,6068156),(1,6223220),(1,6223364),(1,6223388),(1,6225308),(1,6225332),(1,6225620),(1,6248636),(1,6248660),(1,6248948),(1,6252188)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step1_0 : ∀ a ∈ allTri, canJoin (unpack9 m1_0) a.toFinset → Moves (insert a.toFinset (unpack9 m1_0)) level2 :=
  replay_ok _ _ _ w1_0 (by decide +kernel)
def w2_0 : List (ℕ × ℕ) := [(1,6053444),(1,6053516),(1,6053532),(1,6054812),(1,6054828),(1,6055044),(2,6053444),(2,6054092),(2,6054236),(2,6054260),(2,6105932),(2,6106580),(2,6106724),(2,6106748),(0,17613116),(0,17613260),(0,17613284),(0,17615204),(0,17615228),(0,17615516),(2,10304972),(2,10305620),(2,10305764),(2,10305788),(2,10357460),(2,10358108),(2,10358252),(2,10358276),(0,30367700),(0,30367844),(0,30367868),(0,30369788),(0,30369812),(0,30370100),(0,6065756),(0,6065900),(0,6065924),(0,6067844),(0,6067868),(0,6068156),(0,6223220),(0,6223364),(0,6223388),(0,6225308),(0,6225332),(0,6225620),(3,151329572),(3,151329620),(3,151330124),(3,151335308)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step2_0 : ∀ a ∈ allTri, canJoin (unpack9 m2_0) a.toFinset → Moves (insert a.toFinset (unpack9 m2_0)) level3 :=
  replay_ok _ _ _ w2_0 (by decide +kernel)
def w2_1 : List (ℕ × ℕ) := [(0,6053444),(0,6053516),(0,6053532),(0,6105932),(0,6106004),(0,6106020),(0,6117596),(0,6117668),(0,6117684),(3,150937820),(3,150937828),(3,150937972),(0,44317196),(0,44317268),(0,44317284),(0,44369684),(0,44369756),(0,44369772),(0,44381348),(0,44381420),(0,44381436),(3,189201572),(3,189201580),(3,189201724),(0,52820252),(0,52820324),(0,52820340),(0,52872740),(0,52872812),(0,52872828),(0,52884404),(0,52884476),(0,52884492),(3,197704628),(3,197704636),(3,197704780),(3,6053444),(3,6053452),(3,6053596),(3,6105932),(3,6105940),(3,6106084),(3,6117596),(3,6117604),(3,6117748),(4,6053444)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step2_1 : ∀ a ∈ allTri, canJoin (unpack9 m2_1) a.toFinset → Moves (insert a.toFinset (unpack9 m2_1)) level3 :=
  replay_ok _ _ _ w2_1 (by decide +kernel)
def w3_0 : List (ℕ × ℕ) := [(5,150937820),(5,150937828),(5,150943652),(5,150943660),(1,150937972),(5,6053444),(5,6053452),(6,6053444),(7,6053444),(7,6053452),(6,6059276),(7,6059276),(7,6059284),(2,189201572),(2,189201580),(3,262739468),(5,10304972),(5,10304980),(6,10304972),(7,10304972),(7,10304980),(6,10310804),(7,10310804),(7,10310812),(2,197704628),(2,197704636),(3,296751692),(1,6053596),(2,6105932),(2,6105940),(3,6225620),(2,6117596),(2,6117604),(3,6248948),(0,6053444)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step3_0 : ∀ a ∈ allTri, canJoin (unpack9 m3_0) a.toFinset → Moves (insert a.toFinset (unpack9 m3_0)) level4 :=
  replay_ok _ _ _ w3_0 (by decide +kernel)
def w3_1 : List (ℕ × ℕ) := [(4,6053444),(8,131359796),(8,131362388),(5,132437132),(5,132437180),(8,131569748),(8,131572340),(5,132752060),(5,132752108),(5,132599132),(5,132599180),(5,132603020),(5,132603068),(1,133665644),(8,148365908),(8,148368500),(5,157946300),(5,157946348),(8,148575860),(8,148578452),(5,158261228),(5,158261276),(5,158108300),(5,158108348),(5,158112188),(5,158112236),(1,167677868),(5,150969932),(5,150969980),(5,150973820),(5,150973868),(1,150986684),(5,151284860),(5,151284908),(5,151288748),(5,151288796),(1,151406588),(1,151330124),(1,151335308)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step3_1 : ∀ a ∈ allTri, canJoin (unpack9 m3_1) a.toFinset → Moves (insert a.toFinset (unpack9 m3_1)) level4 :=
  replay_ok _ _ _ w3_1 (by decide +kernel)
def w3_2 : List (ℕ × ℕ) := [(8,131359796),(8,131359868),(8,131359884),(5,132435620),(5,132435644),(5,132435932),(8,16551044),(8,16551116),(8,16551132),(5,17615204),(5,17615228),(5,17615516),(8,6053444),(8,6053516),(8,6053532),(9,6053444),(6,259961876),(6,259962020),(6,259962044),(6,30367700),(6,30367844),(6,30367868),(2,201099860),(2,201099908),(2,201100412),(5,6067844),(5,6067868),(5,6068156),(6,6223220),(6,6223364),(6,6223388),(2,189552500),(2,189552548),(2,189553052),(2,151329572),(2,151329620),(2,151330124),(10,151335308)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step3_2 : ∀ a ∈ allTri, canJoin (unpack9 m3_2) a.toFinset → Moves (insert a.toFinset (unpack9 m3_2)) level4 :=
  replay_ok _ _ _ w3_2 (by decide +kernel)
def w3_3 : List (ℕ × ℕ) := [(1,6053444),(2,6053444),(2,6053516),(3,6067844),(2,6059276),(2,6059348),(3,6073676),(3,6053444),(3,6053516),(1,44317196),(2,44317196),(2,44317268),(3,44331596),(2,44323028),(2,44323100),(3,44337428),(3,44317196),(3,44317268),(1,52820252),(2,52820252),(2,52820324),(3,52834652),(2,52826084),(2,52826156),(3,52840484),(3,52820252),(3,52820324),(10,6053444),(10,6053516),(10,6059276),(10,6059348)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step3_3 : ∀ a ∈ allTri, canJoin (unpack9 m3_3) a.toFinset → Moves (insert a.toFinset (unpack9 m3_3)) level4 :=
  replay_ok _ _ _ w3_3 (by decide +kernel)
def w3_4 : List (ℕ × ℕ) := [(0,6053444),(0,6053516),(0,6053532),(0,6105932),(0,6106004),(0,6106020),(0,6117596),(0,6117668),(0,6117684),(0,44317196),(0,44317268),(0,44317284),(0,44369684),(0,44369756),(0,44369772),(0,44381348),(0,44381420),(0,44381436),(0,52820252),(0,52820324),(0,52820340),(0,52872740),(0,52872812),(0,52872828),(0,52884404),(0,52884476),(0,52884492)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step3_4 : ∀ a ∈ allTri, canJoin (unpack9 m3_4) a.toFinset → Moves (insert a.toFinset (unpack9 m3_4)) level4 :=
  replay_ok _ _ _ w3_4 (by decide +kernel)
def w4_0 : List (ℕ × ℕ) := [(8,296020940),(8,296020948),(8,296026772),(8,296026780),(8,6252188),(8,6252196),(8,6053444),(10,6053444),(10,6053452),(8,6059276),(10,6059276),(10,6059284),(8,10503716),(8,10503724),(8,10304972),(10,10304972),(10,10304980),(8,10310804),(10,10310804),(10,10310812)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_0 : ∀ a ∈ allTri, canJoin (unpack9 m4_0) a.toFinset → Moves (insert a.toFinset (unpack9 m4_0)) level5 :=
  replay_ok _ _ _ w4_0 (by decide +kernel)
def w4_1 : List (ℕ × ℕ) := [(0,6053444),(0,6053516),(0,6059276),(0,6059348),(5,44317196),(5,44317268),(6,44331596),(5,44323028),(5,44323100),(6,44337428),(6,44317196),(6,44317268),(5,52820252),(5,52820324),(6,52834652),(5,52826084),(5,52826156),(6,52840484),(6,52820252),(6,52820324),(1,6225332),(1,6225620),(1,6248660),(1,6248948)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_1 : ∀ a ∈ allTri, canJoin (unpack9 m4_1) a.toFinset → Moves (insert a.toFinset (unpack9 m4_1)) level5 :=
  replay_ok _ _ _ w4_1 (by decide +kernel)
def w4_2 : List (ℕ × ℕ) := [(0,6053444),(2,6053444),(6,150986212),(6,150937972),(5,6053444),(12,6067844),(9,44331596),(12,6053444),(13,6053444),(11,189249964),(9,44317196),(11,189201724),(5,10304972),(12,10319372),(9,52834652),(12,10304972),(13,10304972),(11,197753020),(9,52820252),(11,197704780),(1,6067916),(1,6059276),(3,6248948)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_2 : ∀ a ∈ allTri, canJoin (unpack9 m4_2) a.toFinset → Moves (insert a.toFinset (unpack9 m4_2)) level5 :=
  replay_ok _ _ _ w4_2 (by decide +kernel)
def w4_3 : List (ℕ × ℕ) := [(6,150937828),(6,150943660),(6,6053444),(9,6053444),(11,150937828),(11,6053444),(9,6059276),(11,150943660),(11,6059276),(3,150937908),(6,10304972),(9,10304972),(11,155189356),(11,10304972),(9,10310804),(11,155195188),(11,10310804),(3,155189436),(3,6053516),(3,6059348)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_3 : ∀ a ∈ allTri, canJoin (unpack9 m4_3) a.toFinset → Moves (insert a.toFinset (unpack9 m4_3)) level5 :=
  replay_ok _ _ _ w4_3 (by decide +kernel)
def w4_4 : List (ℕ × ℕ) := [(15,132435932),(15,132439820),(15,132437132),(15,132437180),(15,132750860),(15,132754748),(15,132752060),(15,132752108),(15,132599132),(15,132599180),(15,132603020),(15,132603068),(15,157945100),(15,157948988),(15,157946300),(15,157946348),(15,158260028),(15,158263916),(15,158261228),(15,158261276),(15,158108300),(15,158108348),(15,158112188),(15,158112236),(15,150969932),(15,150969980),(15,150973820),(15,150973868),(15,151284860),(15,151284908),(15,151288748),(15,151288796)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_4 : ∀ a ∈ allTri, canJoin (unpack9 m4_4) a.toFinset → Moves (insert a.toFinset (unpack9 m4_4)) level5 :=
  replay_ok _ _ _ w4_4 (by decide +kernel)
def w4_5 : List (ℕ × ℕ) := [(4,44317268),(7,44317348),(4,44323100),(7,44323180),(0,150937972),(4,6053444),(7,6053452),(4,6059276),(7,6059284),(0,189201580),(15,6053444),(16,91136492),(16,52872812),(5,201074708),(16,91148156),(16,52884476),(5,201115532),(2,197704628),(6,373278764),(6,296751692),(12,6225308),(9,44489084),(9,6225620),(12,6248636),(9,44512412),(9,6248948),(8,6252188)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_5 : ∀ a ∈ allTri, canJoin (unpack9 m4_5) a.toFinset → Moves (insert a.toFinset (unpack9 m4_5)) level5 :=
  replay_ok _ _ _ w4_5 (by decide +kernel)
def w4_6 : List (ℕ × ℕ) := [(4,44369684),(4,44369692),(16,181046636),(16,181046660),(6,161619260),(4,6053444),(4,6053452),(16,65940452),(16,65940476),(6,276358028),(16,86884964),(16,86884972),(16,10304972),(16,10304980),(17,6053444),(13,201226868),(13,201226916),(12,197704628),(12,197704636),(3,339798332),(6,44331908),(6,6225620),(12,6117596),(12,6117604),(3,151395572),(8,6053444)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_6 : ∀ a ∈ allTri, canJoin (unpack9 m4_6) a.toFinset → Moves (insert a.toFinset (unpack9 m4_6)) level5 :=
  replay_ok _ _ _ w4_6 (by decide +kernel)
def w4_7 : List (ℕ × ℕ) := [(7,44369756),(16,180871892),(5,138415660),(5,150990460),(7,6053444),(16,65922956),(5,61677988),(5,189201580),(16,44369756),(5,175565500),(16,6053444),(5,22405300),(13,175682708),(13,22417676),(10,17628164),(13,197704628),(11,373331252),(11,296751692),(5,44317348),(5,6105940),(13,6117596),(11,189704900),(11,151336604),(10,6053444)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_7 : ∀ a ∈ allTri, canJoin (unpack9 m4_7) a.toFinset → Moves (insert a.toFinset (unpack9 m4_7)) level5 :=
  replay_ok _ _ _ w4_7 (by decide +kernel)
def w4_8 : List (ℕ × ℕ) := [(14,86844788),(4,157946084),(4,157946108),(4,132435620),(4,132435644),(0,22554380),(14,10305620),(4,272719844),(4,272719868),(4,17615204),(4,17615228),(0,175591892),(14,6053444),(4,259962020),(4,259962044),(4,30367844),(4,30367868),(0,201100412),(15,6068156),(17,6223220),(12,198051668),(12,198051716),(12,189552500),(12,189552548),(1,232068332),(12,151329572),(12,151329620),(1,155581652),(1,151335308)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_8 : ∀ a ∈ allTri, canJoin (unpack9 m4_8) a.toFinset → Moves (insert a.toFinset (unpack9 m4_8)) level5 :=
  replay_ok _ _ _ w4_8 (by decide +kernel)
def w4_9 : List (ℕ × ℕ) := [(14,86896628),(14,86896700),(14,86896716),(2,22663988),(2,22664036),(2,22664540),(14,10357460),(14,10357532),(14,10357548),(2,175695668),(2,175695716),(2,175696220),(14,6053444),(14,6053516),(14,6053532),(2,201099860),(2,201099908),(2,201100412),(2,197740628),(2,197740676),(2,197741180),(2,189552500),(2,189552548),(2,189553052),(2,151329572),(2,151329620),(2,151330124),(18,151335308)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_9 : ∀ a ∈ allTri, canJoin (unpack9 m4_9) a.toFinset → Moves (insert a.toFinset (unpack9 m4_9)) level5 :=
  replay_ok _ _ _ w4_9 (by decide +kernel)
def w4_10 : List (ℕ × ℕ) := [(1,6225332),(1,6067844),(1,6053444),(3,6225332),(3,6067844),(3,6053444),(1,44489084),(1,44331596),(1,44317196),(3,44489084),(3,44331596),(3,44317196),(1,52992140),(1,52834652),(1,52820252),(3,52992140),(3,52834652),(3,52820252),(18,6053444)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem step4_10 : ∀ a ∈ allTri, canJoin (unpack9 m4_10) a.toFinset → Moves (insert a.toFinset (unpack9 m4_10)) level5 :=
  replay_ok _ _ _ w4_10 (by decide +kernel)
end WindowNine

namespace WindowNine
open Finset

def Expands (K L : List Rows) : Prop :=
  ∀ p ∈ K, ∀ t ∈ allTri, canJoin (unpack9 p) t.toFinset →
    Moves (insert t.toFinset (unpack9 p)) L

def Certifies (n : ℕ) (L : List Rows) : Prop :=
  ∀ T : Family, T.card = n →
    (∀ a ∈ T, a ⊆ I9 ∧ a.card = 3) →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1) → Moves T L

theorem relay (e f : Fin 13 ≃ Fin 13) (R : Family) :
    relabel (e.trans f) R = relabel f (relabel e R) := by
  unfold relabel
  rw [image_image]
  congr 1
  funext s
  rw [Function.comp_apply, map_map]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem advance {n : ℕ} {K L : List Rows} (prev : Certifies n K)
    (step : Expands K L) : Certifies (n+1) L := by
  intro T ct ingr lin
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  have ce : (T.erase a).card = n := by have := card_erase_add_one ha; omega
  obtain ⟨e,hI,hO,p,hp,eq⟩ := prev _ ce
    (fun b hb => ingr b (mem_of_mem_erase hb))
    (fun b hb c hc => lin b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
  have sub : a.map e.toEmbedding ⊆ I9 := by
    have ok : a.map e.toEmbedding ⊆ I9.map e.toEmbedding := map_subset_map.mpr (ingr a ha).1
    rwa [hI] at ok
  have h3 := all3 _ sub ((card_map _).trans (ingr a ha).2)
  obtain ⟨t,ht,et⟩ := List.mem_map.mp h3
  have ok : canJoin (unpack9 p) t.toFinset := by
    rw [←eq,et]
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    exact lin y h a ha ne
  obtain ⟨f,gI,gO,q,hq,res⟩ := step p hp t ht ok
  have ins : insert t.toFinset (unpack9 p) = relabel e T := by
    rw [et,←eq]
    unfold relabel
    rw [← image_insert,insert_erase ha]
  rw [ins] at res
  refine ⟨e.trans f,?_,?_,q,hq,?_⟩
  · change I9.map (e.toEmbedding.trans f.toEmbedding) = I9
    rw [←map_map,hI,gI]
  · change O3.map (e.toEmbedding.trans f.toEmbedding) = O3
    rw [←map_map,hO,gO]
  · rw [relay]
    exact res

theorem seed9 : Certifies 0 level0 := by
  intro T ct _ _
  have h := card_eq_zero.mp ct
  subst T
  exact ⟨Equiv.refl _,Finset.map_refl,Finset.map_refl,m0_0,by simp [level0],
    by simp [relabel,unpack9,m0_0]⟩
end WindowNine

namespace WindowNine
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem layer0 : Expands level0 level1 := by
  intro p hp
  simp only [level0, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact step0_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem layer1 : Expands level1 level2 := by
  intro p hp
  simp only [level1, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact step1_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem layer2 : Expands level2 level3 := by
  intro p hp
  simp only [level2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl
  · exact step2_0
  · exact step2_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem layer3 : Expands level3 level4 := by
  intro p hp
  simp only [level3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact step3_0
  · exact step3_1
  · exact step3_2
  · exact step3_3
  · exact step3_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem layer4 : Expands level4 level5 := by
  intro p hp
  simp only [level4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step4_0
  · exact step4_1
  · exact step4_2
  · exact step4_3
  · exact step4_4
  · exact step4_5
  · exact step4_6
  · exact step4_7
  · exact step4_8
  · exact step4_9
  · exact step4_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem classify9 : Certifies 5 level5 := advance (advance (advance (advance (advance seed9 layer0) layer1) layer2) layer3) layer4
end WindowNine
namespace WindowNine
open Finset

theorem place (A Y : Edge) (sa : A.card = 9) (sy : Y.card = 3) (sep : Disjoint A Y) :
    ∃ e : Fin 13 ≃ Fin 13, A.map e.toEmbedding = I9 ∧ Y.map e.toEmbedding = O3 := by
  classical
  have c9 : I9.card = 9 := by decide
  have c3 : O3.card = 3 := by decide
  let a : A ≃ I9 := Finset.equivOfCardEq (sa.trans c9.symm)
  let b : Y ≃ O3 := Finset.equivOfCardEq (sy.trans c3.symm)
  let f : Fin 13 → Fin 13 := fun v =>
    if h : v ∈ A then (a ⟨v,h⟩).val else
    if k : v ∈ Y then (b ⟨v,k⟩).val else 12
  have ma : A.image f = I9 := by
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
  have mb : Y.image f = O3 := by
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
  have o : Function.Surjective f := by
    intro v
    have hv : v ∈ insert 12 (I9 ∪ O3) := by
      rw [show insert 12 (I9 ∪ O3) = (univ : Edge) by decide]
      exact mem_univ _
    rw [← ma,← mb,← image_union] at hv
    rcases mem_insert.mp hv with hv|hv
    · obtain ⟨na,ny⟩ := notMem_union.mp hr
      exact ⟨r,by simp [f,na,ny,hv]⟩
    · obtain ⟨s,_,h⟩ := mem_image.mp hv
      exact ⟨s,h⟩
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp o)
  refine ⟨e, ?_, ?_⟩
  · rw [map_eq_image]
    exact ma
  · rw [map_eq_image]
    exact mb

end WindowNine
namespace WindowNine
open Finset

theorem move_eligible (e : Fin 13 ≃ Fin 13) (A Y : Edge) (T : Family) (z : Edge)
    (h : Eligible A Y T z) :
    Eligible (A.map e.toEmbedding) (Y.map e.toEmbedding) (relabel e T)
      (z.map e.toEmbedding) := by
  rcases h with ⟨lo,hi,h⟩|⟨ct,ny,nt⟩
  · refine Or.inl ⟨by rwa [card_map],by rwa [card_map],?_⟩
    rcases h with ⟨sub,ok⟩|⟨out,ok⟩
    · refine Or.inl ⟨map_subset_map.mpr sub,?_⟩
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      rw [map_subset_map,←map_inter,card_map]
      exact ok t ht
    · refine Or.inr ⟨?_,?_⟩
      · rw [←Finset.map_sdiff,out]
      · intro x hx
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
        rw [←map_inter,card_map]
        exact ok t ht
  · refine Or.inr ⟨by rwa [card_map],fun s => ny (map_subset_map.mp s),?_⟩
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact fun s => nt t ht (map_subset_map.mp s)

def LocalFits (Q P : Rows) : Prop :=
  ∀ z : Edge, Eligible I9 O3 (unpack9 Q) z → ∃ a ∈ P, a.toFinset = z

def Fixed : Prop := ∀ Q ∈ level5, ∃ P, Solves P ∧ LocalFits Q P

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem fixed_implies_frames (fix : Fixed) : Frames := by
  intro A Y T sa sy sep ct lin located
  obtain ⟨e,hI,hO⟩ := place A Y sa sy sep
  have n : (relabel e T).card = 5 := by
    unfold relabel
    rw [card_image_of_injective _ (map_injective e.toEmbedding),ct]
  have loc (t : Edge) (ht : t ∈ relabel e T) : t ⊆ I9 ∧ t.card = 3 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    exact ⟨hI ▸ map_subset_map.mpr (located b hb).1,(card_map _).trans (located b hb).2⟩
  obtain ⟨f,gI,gO,Q,hQ,norm⟩ := classify9 _ n loc (map_linear _ T lin)
  obtain ⟨P,good,cover⟩ := fix Q hQ
  refine ⟨e.trans f,P,good,?_⟩
  intro z hz
  have h := move_eligible e _ _ _ _ hz
  rw [hI,hO] at h
  have u := move_eligible f _ _ _ _ h
  rw [gI,gO,norm,map_map] at u
  exact cover _ u

theorem fixed_implies_H4 (h : Fixed) : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H4 :=
  frames_imply_H4 (fixed_implies_frames h)

end WindowNine
namespace WindowNine
open Finset

def insideOK (Q : Rows) (r : Row) : Bool := Q.all fun s =>
  (s.all r.contains) || decide ((r.filter s.contains).length ≤ 1)

def pairOK (Q : Rows) (x y : Fin 13) : Bool :=
  (last3 :: Q).any fun s => s.contains x && s.contains y

def fitTest (Q P : Rows) : Bool :=
  ((subsequences9 ninePoints).all fun r =>
    (!(decide (3 ≤ r.length) && decide (r.length ≤ 5) && insideOK Q r) || P.contains r) &&
    (!(decide (r.length ≤ 2) && allowed Q (r ++ last3)) || P.contains (r ++ last3))) &&
  ((List.finRange 13).all fun x => (List.finRange 13).all fun y =>
    decide (y ≤ x) || pairOK Q x y || P.contains [x,y])

private theorem repr9 (z : Edge) (sub : z ⊆ I9) :
    ∃ r ∈ subsequences9 ninePoints, r.toFinset = z ∧ r.Nodup ∧ r.length = z.card := by
  let r := ninePoints.filter fun v => decide (v ∈ z)
  have eq : r.toFinset = z := by
    ext x
    simp only [r,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have nd : ninePoints.Nodup := by decide
  have ok : r.Nodup := nd.filter _
  exact ⟨r,filter_mem9 _ _,eq,ok,(List.toFinset_card_of_nodup ok).symm.trans (congrArg card eq)⟩

private theorem splitBool {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem fits9 (Q P : Rows) (h : fitTest Q P = true) : LocalFits Q P := by
  intro z hz
  obtain ⟨hbig,hpair⟩ := splitBool h
  rcases hz with ⟨lo,hi,hz⟩|⟨ct,ny,nt⟩
  · rcases hz with ⟨sub,fine⟩|⟨cut,fine⟩
    · obtain ⟨r,hr,eq,nd,sz⟩ := repr9 z sub
      have good : insideOK Q r = true := by
        apply List.all_eq_true.mpr
        intro s hs
        rw [Bool.or_eq_true]
        rcases fine s.toFinset ((edge_in _ _).mpr ⟨s,hs,rfl⟩) with sub|small
        · left
          apply List.all_eq_true.mpr
          intro v hv
          apply List.contains_iff_mem.mpr
          apply List.mem_toFinset.mp
          rw [eq]
          exact sub (List.mem_toFinset.mpr hv)
        · right
          have sub : (r.filter s.contains).toFinset ⊆ s.toFinset ∩ z := by
            intro v hv
            obtain ⟨vr,vs⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
            rw [←eq]
            exact mem_inter.mpr ⟨List.mem_toFinset.mpr (List.contains_iff_mem.mp vs),List.mem_toFinset.mpr vr⟩
          have b := (card_le_card sub).trans small
          rw [List.toFinset_card_of_nodup (nd.filter _)] at b
          exact decide_eq_true b
      have hit := (splitBool (List.all_eq_true.mp hbig r hr)).1
      simp only [sz,decide_eq_true lo,decide_eq_true hi,good,Bool.and_self,Bool.not_true,Bool.false_or] at hit
      exact ⟨r,List.contains_iff_mem.mp hit,eq⟩
    · have part : O3 ⊆ z := by rw [←cut]; exact sdiff_subset
      have sub : z \ O3 ⊆ I9 := by
        intro v hv
        obtain ⟨a,b⟩ := mem_sdiff.mp hv
        by_contra no
        apply b
        rw [←cut]
        exact mem_sdiff.mpr ⟨a,no⟩
      obtain ⟨r,hr,eq,_,sz⟩ := repr9 _ sub
      have small : r.length ≤ 2 := by
        rw [sz,card_sdiff_of_subset part,show O3.card = 3 by decide]
        omega
      have whole : (r ++ last3).toFinset = z := by
        rw [List.toFinset_append,eq]
        exact sdiff_union_of_subset part
      have yes : allowed Q (r ++ last3) = true := by
        apply allowed_ok
        rw [whole]
        exact fine
      have hit := (splitBool (List.all_eq_true.mp hbig r hr)).2
      simp only [decide_eq_true small,yes,Bool.and_self,Bool.not_true,Bool.false_or] at hit
      exact ⟨_,List.contains_iff_mem.mp hit,whole⟩
  · have pick (x y : Fin 13) (lt : x < y) (eq : z = {x,y}) : ∃ a ∈ P, a.toFinset = z := by
      have k := List.all_eq_true.mp (List.all_eq_true.mp hpair x (by simp)) y (by simp)
      simp only [Bool.or_eq_true,decide_eq_true_eq] at k
      rcases k with (ge|inside)|hit
      · exact (not_le_of_gt lt ge).elim
      · obtain ⟨s,hs,g⟩ := List.any_eq_true.mp inside
        obtain ⟨hx,hy⟩ := splitBool g
        have sub : z ⊆ s.toFinset := by
          rw [eq]
          exact insert_subset (List.mem_toFinset.mpr (List.contains_iff_mem.mp hx))
            (singleton_subset_iff.mpr (List.mem_toFinset.mpr (List.contains_iff_mem.mp hy)))
        rcases List.mem_cons.mp hs with rfl | hq
        · exact (ny sub).elim
        · exact (nt _ ((edge_in _ _).mpr ⟨s,hq,rfl⟩) sub).elim
      · exact ⟨[x,y],List.contains_iff_mem.mp hit,by simp [eq]⟩
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp ct
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact pick x y lt eq
    · exact pick y x gt (eq.trans (pair_comm _ _))

end WindowNine

namespace WindowNine
private theorem redraw (R S : Rows) (good : Solves S)
    (h : R.all (fun a => S.contains a) = true) : Solves R := by
  intro F lin cov
  apply good F lin
  intro x hx
  obtain ⟨a,ha,eq⟩ := cov x hx
  exact ⟨a,List.contains_iff_mem.mp (List.all_eq_true.mp h a ha),eq⟩

private def qaa : Row := [0,1,2]
private def qab : Row := [0,3]
private def qac : Row := [1,3]
private def qad : Row := [2,3]
private def qae : Row := [0,1,2,3]
private def qaf : Row := [0,4]
private def qag : Row := [1,4]
private def qah : Row := [2,4]
private def qai : Row := [0,1,2,4]
private def qaj : Row := [0,3,4]
private def qak : Row := [0,5]
private def qal : Row := [1,5]
private def qam : Row := [2,5]
private def qan : Row := [0,1,2,5]
private def qao : Row := [1,3,5]
private def qap : Row := [2,4,5]
private def qaq : Row := [3,4,5]
private def qar : Row := [0,3,4,5]
private def qas : Row := [1,3,4,5]
private def qat : Row := [2,3,4,5]
private def qau : Row := [0,6]
private def qav : Row := [1,6]
private def qaw : Row := [2,6]
private def qax : Row := [0,1,2,6]
private def qay : Row := [0,3,6]
private def qaz : Row := [2,3,6]
private def qaA : Row := [0,1,2,3,6]
private def qaB : Row := [4,6]
private def qaC : Row := [0,4,6]
private def qaD : Row := [1,4,6]
private def qaE : Row := [2,4,6]
private def qaF : Row := [0,1,2,4,6]
private def qaG : Row := [5,6]
private def qaH : Row := [0,5,6]
private def qaI : Row := [1,5,6]
private def qaJ : Row := [2,5,6]
private def qaK : Row := [0,1,2,5,6]
private def qaL : Row := [0,3,4,5,6]
private def qaM : Row := [0,7]
private def qaN : Row := [1,7]
private def qaO : Row := [2,7]
private def qaP : Row := [0,1,2,7]
private def qaQ : Row := [3,7]
private def qaR : Row := [1,3,7]
private def qaS : Row := [2,3,7]
private def qaT : Row := [4,7]
private def qaU : Row := [0,4,7]
private def qaV : Row := [1,4,7]
private def qaW : Row := [2,4,7]
private def qaX : Row := [0,1,2,4,7]
private def qaY : Row := [0,3,4,7]
private def qaZ : Row := [5,7]
private def qba : Row := [0,5,7]
private def qbb : Row := [1,5,7]
private def qbc : Row := [2,5,7]
private def qbd : Row := [0,1,2,5,7]
private def qbe : Row := [1,3,5,7]
private def qbf : Row := [2,4,5,7]
private def qbg : Row := [3,4,5,7]
private def qbh : Row := [1,3,4,5,7]
private def qbi : Row := [2,3,4,5,7]
private def qbj : Row := [6,7]
private def qbk : Row := [0,6,7]
private def qbl : Row := [1,6,7]
private def qbm : Row := [2,6,7]
private def qbn : Row := [3,6,7]
private def qbo : Row := [0,3,6,7]
private def qbp : Row := [1,3,6,7]
private def qbq : Row := [2,3,6,7]
private def qbr : Row := [4,6,7]
private def qbs : Row := [1,4,6,7]
private def qbt : Row := [2,4,6,7]
private def qbu : Row := [5,6,7]
private def qbv : Row := [0,5,6,7]
private def qbw : Row := [2,5,6,7]
private def qbx : Row := [3,4,5,6,7]
private def qby : Row := [0,8]
private def qbz : Row := [1,8]
private def qbA : Row := [2,8]
private def qbB : Row := [0,1,2,8]
private def qbC : Row := [3,8]
private def qbD : Row := [0,3,8]
private def qbE : Row := [1,3,8]
private def qbF : Row := [2,3,8]
private def qbG : Row := [0,1,2,3,8]
private def qbH : Row := [4,8]
private def qbI : Row := [0,4,8]
private def qbJ : Row := [1,4,8]
private def qbK : Row := [2,4,8]
private def qbL : Row := [0,3,4,8]
private def qbM : Row := [5,8]
private def qbN : Row := [0,5,8]
private def qbO : Row := [1,5,8]
private def qbP : Row := [2,5,8]
private def qbQ : Row := [0,1,2,5,8]
private def qbR : Row := [1,3,5,8]
private def qbS : Row := [2,4,5,8]
private def qbT : Row := [3,4,5,8]
private def qbU : Row := [1,3,4,5,8]
private def qbV : Row := [2,3,4,5,8]
private def qbW : Row := [6,8]
private def qbX : Row := [0,6,8]
private def qbY : Row := [1,6,8]
private def qbZ : Row := [2,6,8]
private def qca : Row := [0,3,6,8]
private def qcb : Row := [2,3,6,8]
private def qcc : Row := [4,6,8]
private def qcd : Row := [0,4,6,8]
private def qce : Row := [1,4,6,8]
private def qcf : Row := [2,4,6,8]
private def qcg : Row := [5,6,8]
private def qch : Row := [0,5,6,8]
private def qci : Row := [1,5,6,8]
private def qcj : Row := [2,5,6,8]
private def qck : Row := [7,8]
private def qcl : Row := [0,7,8]
private def qcm : Row := [1,7,8]
private def qcn : Row := [2,7,8]
private def qco : Row := [0,1,2,7,8]
private def qcp : Row := [3,7,8]
private def qcq : Row := [1,3,7,8]
private def qcr : Row := [2,3,7,8]
private def qcs : Row := [4,7,8]
private def qct : Row := [0,4,7,8]
private def qcu : Row := [1,4,7,8]
private def qcv : Row := [2,4,7,8]
private def qcw : Row := [0,3,4,7,8]
private def qcx : Row := [5,7,8]
private def qcy : Row := [0,5,7,8]
private def qcz : Row := [1,5,7,8]
private def qcA : Row := [2,5,7,8]
private def qcB : Row := [1,3,5,7,8]
private def qcC : Row := [2,4,5,7,8]
private def qcD : Row := [3,4,5,7,8]
private def qcE : Row := [6,7,8]
private def qcF : Row := [0,6,7,8]
private def qcG : Row := [1,6,7,8]
private def qcH : Row := [2,6,7,8]
private def qcI : Row := [3,6,7,8]
private def qcJ : Row := [0,3,6,7,8]
private def qcK : Row := [1,3,6,7,8]
private def qcL : Row := [2,3,6,7,8]
private def qcM : Row := [4,6,7,8]
private def qcN : Row := [1,4,6,7,8]
private def qcO : Row := [5,6,7,8]
private def qcP : Row := [0,5,6,7,8]
private def qcQ : Row := [2,5,6,7,8]
private def qcR : Row := [0,9]
private def qcS : Row := [1,9]
private def qcT : Row := [2,9]
private def qcU : Row := [3,9]
private def qcV : Row := [4,9]
private def qcW : Row := [5,9]
private def qcX : Row := [6,9]
private def qcY : Row := [7,9]
private def qcZ : Row := [8,9]
private def qda : Row := [0,10]
private def qdb : Row := [1,10]
private def qdc : Row := [2,10]
private def qdd : Row := [3,10]
private def qde : Row := [4,10]
private def qdf : Row := [5,10]
private def qdg : Row := [6,10]
private def qdh : Row := [7,10]
private def qdi : Row := [8,10]
private def qdj : Row := [0,11]
private def qdk : Row := [1,11]
private def qdl : Row := [2,11]
private def qdm : Row := [3,11]
private def qdn : Row := [4,11]
private def qdo : Row := [5,11]
private def qdp : Row := [6,11]
private def qdq : Row := [7,11]
private def qdr : Row := [8,11]
private def qds : Row := [9,10,11]
private def qdt : Row := [0,9,10,11]
private def qdu : Row := [1,9,10,11]
private def qdv : Row := [2,9,10,11]
private def qdw : Row := [3,9,10,11]
private def qdx : Row := [0,3,9,10,11]
private def qdy : Row := [1,3,9,10,11]
private def qdz : Row := [2,3,9,10,11]
private def qdA : Row := [4,9,10,11]
private def qdB : Row := [0,4,9,10,11]
private def qdC : Row := [1,4,9,10,11]
private def qdD : Row := [2,4,9,10,11]
private def qdE : Row := [5,9,10,11]
private def qdF : Row := [0,5,9,10,11]
private def qdG : Row := [1,5,9,10,11]
private def qdH : Row := [2,5,9,10,11]
private def qdI : Row := [6,9,10,11]
private def qdJ : Row := [0,6,9,10,11]
private def qdK : Row := [1,6,9,10,11]
private def qdL : Row := [2,6,9,10,11]
private def qdM : Row := [4,6,9,10,11]
private def qdN : Row := [5,6,9,10,11]
private def qdO : Row := [7,9,10,11]
private def qdP : Row := [0,7,9,10,11]
private def qdQ : Row := [1,7,9,10,11]
private def qdR : Row := [2,7,9,10,11]
private def qdS : Row := [3,7,9,10,11]
private def qdT : Row := [4,7,9,10,11]
private def qdU : Row := [5,7,9,10,11]
private def qdV : Row := [6,7,9,10,11]
private def qdW : Row := [8,9,10,11]
private def qdX : Row := [0,8,9,10,11]
private def qdY : Row := [1,8,9,10,11]
private def qdZ : Row := [2,8,9,10,11]
private def qea : Row := [3,8,9,10,11]
private def qeb : Row := [4,8,9,10,11]
private def qec : Row := [5,8,9,10,11]
private def qed : Row := [6,8,9,10,11]
private def qee : Row := [7,8,9,10,11]
private def qef : Row := [0,12]
private def qeg : Row := [1,12]
private def qeh : Row := [2,12]
private def qei : Row := [3,12]
private def qej : Row := [4,12]
private def qek : Row := [5,12]
private def qel : Row := [6,12]
private def qem : Row := [7,12]
private def qen : Row := [8,12]
private def qeo : Row := [9,12]
private def qep : Row := [10,12]
private def qeq : Row := [11,12]

/- Template 0. Distinguished triples 038 046 367 345 012. -/
private def c25 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qaW,qbq,qcR,qdb,qdr,qek]
  | 1 => [qam,qaJ,qck,qcS,qdd,qdj,qej]
  | 2 => [qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdY,qdZ,qeb,qec,qee]
  | 3 => [qav,qaT,qbD,qcT,qdf,qeq]
  | 4 => [qag,qas,qcZ,qdh,qdl,qel]
  | 5 => [qac,qaC,qcW,qdc,qdq,qen]
  | 6 => [qah,qaZ,qba,qbW,qbY,qcU,qep]
  | 7 => [qak,qbH,qcY,qdg,qdk,qeh]
  | 8 => [qaa,qaq,qdi,qdp,qed,qem]
  | 9 => [qad,qaG,qaM,qbz,qdn,qeo]
  | 10 => [qaw,qaN,qcm,qcV,qda,qdo,qei]
  | 11 => [qbM,qbP,qcx,qcX,qde,qdm,qeg]
  | _ => [qal,qbn,qbA,qbK,qds,qdG,qef]
private def s24 : Rows := [qaa,qac,qad,qag,qah,qak,qal,qam,qaq,qas,qav,qaw,qaC,qaG,qaJ,qaM,qaN,qaO,qaT,qaW,qaZ,qba,qbn,qbq,qbz,qbA,qbD,qbH,qbK,qbM,qbP,qbW,qbY,qck,qcm,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdY,qdZ,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v24 : Solves s24 := (by_colors _ c25 (by decide +kernel))

private def c26 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qaT,qcT,qdg,qdo,qen]
  | 1 => [qad,qaI,qbH,qcY,qda,qeq]
  | 2 => [qaM,qba,qcZ,qdb,qdl,qej]
  | 3 => [qaZ,qbD,qcV,qdc,qdp,qeg]
  | 4 => [qak,qaw,qaN,qde,qdr,qei]
  | 5 => [qag,qbM,qbP,qcX,qdd,qdq,qef]
  | 6 => [qah,qck,qcm,qcx,qcR,qdm,qel]
  | 7 => [qaa,qbW,qcU,qdh,qdn,qek]
  | 8 => [qaq,qds,qdI,qdO,qdQ,qdY,qed,qee,qeh]
  | 9 => [qbn,qbA,qbK,qcW,qdk,qep]
  | 10 => [qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdL,qdP,qdR,qdT,qdU,qdW,qdZ,qeb,qec]
  | 11 => [qam,qaC,qcS,qdi,qem]
  | _ => [qaO,qaW,qbq,qbz,qdf,qdj,qeo]
private def s23 : Rows := qaI :: s24
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v23 : Solves s23 := peel qaI s24 (by decide) (by_colors _ c26 (by decide +kernel)) v24

private def c27 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qcZ,qde,qdp,qek]
  | 1 => [qam,qaJ,qaN,qbP,qcR,qdd,qeq]
  | 2 => [qal,qas,qbA,qda,qdq,qel]
  | 3 => [qaG,qaI,qcs,qcU,qdc,qef]
  | 4 => [qbz,qbY,qcT,qdh,qdo,qej]
  | 5 => [qaO,qbD,qcW,qdg,qdn,qeg]
  | 6 => [qad,qaC,qcS,qdf,qdr,qem]
  | 7 => [qac,qaM,qbW,qcV,qdl,qep]
  | 8 => [qah,qav,qbM,qdt,qdD,qdK,qdO,qdP,qei]
  | 9 => [qaq,qaw,qcY,qdb,qdj,qen]
  | 10 => [qds,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdQ,qdR,qdU,qdW,qdY,qdZ,qec,qed]
  | 11 => [qag,qaZ,qba,qcX,qdm,qeh]
  | _ => [qak,qbn,qbq,qdi,qdk,qeo]
private def s22 : Rows := qcs :: s23
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v22 : Solves s22 := peel qcs s23 (by decide) (by_colors _ c27 (by decide +kernel)) v23

private def c28 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qcZ,qdb,qdo,qej]
  | 1 => [qah,qal,qaI,qbD,qdq,qeo]
  | 2 => [qaP,qcW,qde,qdp,qen]
  | 3 => [qam,qbn,qcS,qdr,qep]
  | 4 => [qbA,qbK,qbP,qcX,qdh,qdk,qei]
  | 5 => [qaC,qbM,qcx,qcT,qdd,qeg]
  | 6 => [qdu,qdv,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdU,qdY,qeb,qec,qed,qee]
  | 7 => [qak,qbW,qbY,qcV,qdc,qdm,qem]
  | 8 => [qad,qaZ,qbz,qdg,qdn,qef]
  | 9 => [qac,qbH,qcs,qcR,qdf,qdl,qel]
  | 10 => [qav,qaT,qds,qdt,qdw,qdK,qdT,qdW,qdZ,qek]
  | 11 => [qag,qaG,qaJ,qck,qcU,qda,qeq]
  | _ => [qaq,qas,qcY,qdi,qdj,qeh]
private def s21 : Rows := qaP :: s22
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v21 : Solves s21 := peel qaP s22 (by decide) (by_colors _ c28 (by decide +kernel)) v22

private def c29 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qaT,qcs,qdc,qdo,qeo]
  | 1 => [qaN,qcg,qcR,qde,qdl,qei]
  | 2 => [qam,qbz,qcU,qdh,qdn,qel]
  | 3 => [qaq,qav,qbA,qcY,qda,qeq]
  | 4 => [qag,qas,qaw,qcZ,qdq,qep]
  | 5 => [qah,qal,qbD,qdp,qem]
  | 6 => [qbn,qbH,qbK,qcS,qdf,qef]
  | 7 => [qdt,qdu,qdv,qdy,qdz,qdC,qdD,qdE,qdF,qdG,qdH,qdK,qdL,qdO,qdP,qdQ,qdR,qdT,qdU,qdY,qdZ,qee]
  | 8 => [qad,qaM,qba,qcX,qdb,qdr,qej]
  | 9 => [qaa,qaP,qds,qdw,qdA,qdI,qdW,qeb,qek]
  | 10 => [qak,qck,qcm,qcV,qdg,qdm,qeh]
  | 11 => [qaC,qaZ,qcT,qdd,qdk,qen]
  | _ => [qaO,qaW,qbq,qcW,qdi,qdj,qeg]
private def s20 : Rows := qcg :: s21
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v20 : Solves s20 := peel qcg s21 (by decide) (by_colors _ c29 (by decide +kernel)) v21

private def c30 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qbq,qbJ,qcR,qdf,qeq]
  | 1 => [qaC,qaN,qcT,qdd,qdo,qen]
  | 2 => [qad,qal,qaI,qcZ,qdh,qdj,qej]
  | 3 => [qam,qbP,qcY,qda,qdm,qeg]
  | 4 => [qak,qbA,qdq,qdO,qdQ,qdT,qel]
  | 5 => [qaw,qaJ,qaT,qdi,qdk,qeo]
  | 6 => [qaa,qaq,qck,qcX,qep]
  | 7 => [qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdP,qdU,qdW,qdZ,qec,qed,qee]
  | 8 => [qaG,qaO,qaP,qaW,qcg,qds,qdN,qdR,qei]
  | 9 => [qac,qbM,qcx,qcV,qdc,qdp,qef]
  | 10 => [qav,qbD,qcW,qde,qdl,qem]
  | 11 => [qah,qaM,qcS,qdg,qdr,qek]
  | _ => [qaZ,qba,qbW,qcU,qdb,qdn,qeh]
private def s19 : Rows := qbJ :: s20
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v19 : Solves s19 := peel qbJ s20 (by decide) (by_colors _ c30 (by decide +kernel)) v20

private def c31 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qbD,qcX,qdh,qdl,qek]
  | 1 => [qac,qaO,qbM,qdg,qdn,qeo]
  | 2 => [qds,qdt,qdv,qdw,qdz,qdA,qdC,qdD,qdG,qdI,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdY,qeb,qec,qee]
  | 3 => [qaG,qaN,qcm,qcT,qde,qdj,qei]
  | 4 => [qah,qaZ,qba,qdb,qdu,qdy,qdK,qen]
  | 5 => [qal,qaI,qcR,qdi,qdq,qeh]
  | 6 => [qbn,qbH,qcW,qdE,qdF,qdH,qeg]
  | 7 => [qam,qaC,qcS,qdd,qdr,qem]
  | 8 => [qaq,qas,qbZ,qcY,qda,qeq]
  | 9 => [qaa,qaP,qcZ,qdf,qdp,qej]
  | 10 => [qav,qck,qcx,qcV,qdc,qdm,qef]
  | 11 => [qad,qaM,qbz,qbJ,qdo,qep]
  | _ => [qak,qaT,qaW,qcs,qcU,qdk,qel]
private def s18 : Rows := qbZ :: s19
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v18 : Solves s18 := peel qbZ s19 (by decide) (by_colors _ c31 (by decide +kernel)) v19

private def c32 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qaJ,qaV,qcZ,qdd,qeq]
  | 1 => [qaw,qbq,qbZ,qcW,qda,qdk,qej]
  | 2 => [qac,qaZ,qba,qcV,qdi,qdp,qeh]
  | 3 => [qaa,qck,qcx,qcX,qdn,qep]
  | 4 => [qdu,qdv,qdw,qdy,qdz,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdR,qdU,qdW,qdY,qdZ,qeb,qec,qed,qee]
  | 5 => [qaC,qaO,qcS,qdf,qdm,qen]
  | 6 => [qal,qbA,qbK,qcR,qdg,qdq,qei]
  | 7 => [qah,qaG,qaI,qbD,qds,qdD,qdN,qem]
  | 8 => [qaM,qbz,qcU,qdc,qdo,qel]
  | 9 => [qak,qbn,qbH,qdb,qdl,qeo]
  | 10 => [qbM,qbP,qcg,qcY,qde,qdj,qeg]
  | 11 => [qad,qbW,qbY,qdt,qdA,qdO,qdP,qek]
  | _ => [qaq,qav,qcT,qdh,qdr,qef]
private def s17 : Rows := qaV :: s18
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v17 : Solves s17 := peel qaV s18 (by decide) (by_colors _ c32 (by decide +kernel)) v18

private def c33 (i : Fin 13) : Rows := match i.val with
  | 0 => [qat,qcS,qdg,qdr,qem]
  | 1 => [qaV,qbJ,qcm,qcs,qdf,qdp,qdN,qef]
  | 2 => [qdt,qdu,qdv,qdw,qdy,qdC,qdE,qdF,qdG,qdI,qdK,qdL,qdO,qdQ,qdR,qdT,qdU,qdW,qdY,qdZ,qeb,qec,qed,qee]
  | 3 => [qav,qaI,qaO,qbH,qdj,qeo]
  | 4 => [qac,qaM,qbW,qbZ,qds,qdA,qdP,qek]
  | 5 => [qak,qbn,qcV,qdc,qdk,qen]
  | 6 => [qaa,qbM,qcg,qcY,qdn,qep]
  | 7 => [qaT,qbz,qbY,qcU,qda,qdo,qeh]
  | 8 => [qaG,qaN,qaP,qcZ,qde,qeq]
  | 9 => [qaC,qbA,qcW,qdd,qdq,qeg]
  | 10 => [qag,qaZ,qba,qcX,qdi,qdl,qei]
  | 11 => [qal,qbD,qcT,qdh,qel]
  | _ => [qaw,qck,qcx,qcR,qdb,qdm,qej]
private def s16 : Rows := qat :: s17
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v16 : Solves s16 := peel qat s17 (by decide) (by_colors _ c33 (by decide +kernel)) v17

private def c34 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbA,qbK,qbZ,qcW,qdb,qdq,qef]
  | 1 => [qaZ,qba,qcx,qcV,qdc,qdp,qeg]
  | 2 => [qds,qdt,qdv,qdz,qdA,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdO,qdR,qdT,qdU,qdW,qdY,qdZ,qeb,qec,qed]
  | 3 => [qaw,qbD,qcS,qdf,qdn,qem]
  | 4 => [qaG,qck,qcs,qdu,qdw,qdN,qee,qeh]
  | 5 => [qal,qaC,qcU,qdh,qdl,qen]
  | 6 => [qak,qbp,qcT,qdi,qej]
  | 7 => [qaT,qbM,qbP,qcg,qdd,qdk,qeo]
  | 8 => [qah,qat,qaW,qbz,qcR,qdg,qeq]
  | 9 => [qad,qaM,qcZ,qde,qdo,qel]
  | 10 => [qag,qaO,qbW,qda,qdm,qek]
  | 11 => [qaa,qaq,qcX,qdr,qep]
  | _ => [qam,qaJ,qbH,qbJ,qcY,qdj,qdP,qei]
private def s15 : Rows := qbp :: s16
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v15 : Solves s15 := peel qbp s16 (by decide) (by_colors _ c34 (by decide +kernel)) v16

private def c35 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaV,qbJ,qcm,qcs,qcR,qdd,qdl,qel]
  | 1 => [qan,qcV,qdi,qdp,qem]
  | 2 => [qac,qck,qcx,qcX,qdc,qdj,qej]
  | 3 => [qah,qav,qaZ,qds,qdt,qdw,qdD,qdK,qdU,qen]
  | 4 => [qaq,qaN,qcT,qdg,qdr,qef]
  | 5 => [qdu,qdv,qdy,qdz,qdA,qdC,qdE,qdI,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdW,qdY,qdZ,qeb,qec,qed,qee]
  | 6 => [qbn,qbp,qbq,qbH,qcW,qeq]
  | 7 => [qaw,qaM,qcZ,qde,qdk,qek]
  | 8 => [qad,qag,qbW,qcg,qdh,qeo]
  | 9 => [qaG,qaO,qbD,qcS,qdn,qep]
  | 10 => [qaC,qbM,qcY,qdb,qdm,qeh]
  | 11 => [qaT,qaW,qbz,qbY,qda,qdo,qei]
  | _ => [qbA,qbK,qbZ,qcU,qdf,qdq,qeg]
private def s14 : Rows := qan :: s15
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v14 : Solves s14 := peel qan s15 (by decide) (by_colors _ c35 (by decide +kernel)) v15

private def c36 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qbM,qcT,qdb,qdn,qef]
  | 1 => [qaG,qaJ,qaT,qcg,qcR,qdd,qeg]
  | 2 => [qaZ,qba,qbz,qbJ,qbY,qdl,qdv,qei]
  | 3 => [qaq,qas,qat,qcX,qdi,qdj,qem]
  | 4 => [qac,qam,qaC,qcY,qdr,qep]
  | 5 => [qak,qav,qbp,qcZ,qdc,qej]
  | 6 => [qah,qbD,qcS,qdp,qdK,qek]
  | 7 => [qaa,qan,qcV,qdg,qdq,qen]
  | 8 => [qag,qbW,qcU,qdh,qdo,qeh]
  | 9 => [qaw,qaN,qaV,qcW,qda,qeq]
  | 10 => [qad,qaM,qbH,qdf,qdk,qel]
  | 11 => [qds,qdt,qdu,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdQ,qdT,qdU,qdW,qdY,qeb,qec,qed]
  | _ => [qal,qaI,qcn,qde,qdm,qeo]
private def s13 : Rows := qcn :: s14
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v13 : Solves s13 := peel qcn s14 (by decide) (by_colors _ c36 (by decide +kernel)) v14

private def c37 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaN,qbp,qbH,qdf,qdl,qeo]
  | 1 => [qak,qck,qcs,qcU,qdb,qdp,qeh]
  | 2 => [qaO,qaW,qcn,qcX,qda,qdk,qek]
  | 3 => [qaq,qaM,qcS,qdc,qdr,qel]
  | 4 => [qag,qaZ,qba,qbA,qbZ,qds,qdC,qdU,qei]
  | 5 => [qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdD,qdE,qdF,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdW,qdZ,qeb,qed,qee]
  | 6 => [qah,qat,qav,qbK,qcR,qdh,qeq]
  | 7 => [qam,qaC,qdd,qdq,qen]
  | 8 => [qac,qaw,qaJ,qcV,qdi,qdj,qem]
  | 9 => [qaa,qaP,qbW,qcW,qdm,qej]
  | 10 => [qbn,qbq,qcZ,qde,qdo,qeg]
  | 11 => [qad,qbO,qcY,qdg,qdn,qef]
  | _ => [qaG,qaT,qaV,qbD,qcT,qep]
private def s12 : Rows := qbO :: s13
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v12 : Solves s12 := peel qbO s13 (by decide) (by_colors _ c37 (by decide +kernel)) v13

private def c40 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdv,qdw,qdz,qdA,qdD,qdE,qdG,qdI,qdK,qdL,qdN,qdO,qdP,qdQ,qdT,qdW,qdZ,qeb,qec,qed,qee]
  | 1 => [qaq,qbz,qbY,qcm,qcR,qdl,qep]
  | 2 => [qad,qal,qbO,qcY,qde,qdp,qef]
  | 3 => [qag,qas,qaw,qaV,qdi,qdj,qeo]
  | 4 => [qaa,qaT,qcU,qdf,qdr,qel]
  | 5 => [qav,qaI,qbA,qdd,qdn,qem]
  | 6 => [qac,qak,qbW,qbZ,qcV,qdh,qeq]
  | 7 => [qaM,qbM,qcg,qdk,qdu,qdy,qdC,qeh]
  | 8 => [qah,qbn,qbp,qcW,qda,qdF,qen]
  | 9 => [qaN,qbD,qcX,qdc,qdo,qej]
  | 10 => [qaG,qck,qcs,qcT,qdm,qeg]
  | 11 => [qbH,qbK,qcS,qdg,qdq,qek]
  | _ => [qaC,qbc,qcZ,qdb,qdY,qei]
private def s39 : Rows := [qaa,qac,qad,qag,qah,qak,qal,qaq,qas,qav,qaw,qaC,qaG,qaI,qaM,qaN,qaT,qaV,qbc,qbn,qbp,qbz,qbA,qbD,qbH,qbK,qbM,qbO,qbW,qbY,qbZ,qcg,qck,qcm,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdG,qdI,qdK,qdL,qdN,qdO,qdP,qdQ,qdT,qdW,qdY,qdZ,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v39 : Solves s39 := (by_colors _ c40 (by decide +kernel))

private def c41 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaw,qbZ,qcY,qda,qdP,qeg]
  | 1 => [qaT,qbM,qcR,qdg,qdl,qei]
  | 2 => [qbc,qbJ,qcX,qdd,qeq]
  | 3 => [qav,qaI,qbp,qde,qdj,qeo]
  | 4 => [qaC,qaN,qcZ,qdc,qdm,qek]
  | 5 => [qbW,qcg,qcT,qdh,qdk,qef]
  | 6 => [qal,qaM,qdv,qdz,qdA,qdD,qdG,qdL,qen]
  | 7 => [qaa,qck,qcU,qdf,qdp,qej]
  | 8 => [qah,qaG,qbD,qcS,qdq,qep]
  | 9 => [qds,qdt,qdu,qdw,qdy,qdE,qdF,qdI,qdK,qdN,qdO,qdQ,qdT,qdW,qec,qed,qeh]
  | 10 => [qbn,qbA,qcV,qdb,qdo]
  | 11 => [qac,qak,qdr,qdZ,qee,qel]
  | _ => [qad,qcW,qdi,qdn,qem]
private def s38 : Rows := qbJ :: s39
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v38 : Solves s38 := peel qbJ s39 (by decide) (by_colors _ c41 (by decide +kernel)) v39

private def s11 : Rows := qbc :: s12
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v11 : Solves s11 := peel qbc s12 (by decide) (redraw _ _ v38 (by decide +kernel)) v12

private def c44 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qaT,qcT,qdb,qdp,qen]
  | 1 => [qac,qbA,qcn,qcR,qdf,qdn,qel]
  | 2 => [qah,qbW,qbY,qcW,qdh,qdm,qef]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdK,qdL,qdN,qdO,qdP,qdR,qdT,qdW,qdY,qdZ,qeb,qec,qed,qee]
  | 4 => [qav,qbD,qcY,qde,qdo,qeh]
  | 5 => [qaO,qaW,qbq,qbM,qdj,qeg]
  | 6 => [qad,qaM,qbz,qdg,qdI,qej]
  | 7 => [qam,qat,qcX,qdi,qdk,qem]
  | 8 => [qaC,qbb,qcZ,qdc,qei]
  | 9 => [qaG,qbH,qbJ,qcs,qdd,qdl,qeo]
  | 10 => [qag,qaJ,qbP,qbZ,qcg,qcU,qdq,qep]
  | 11 => [qaa,qbn,qcV,qdr,qek]
  | _ => [qaq,qaw,qck,qcS,qda,qeq]
private def s43 : Rows := [qaa,qac,qad,qag,qah,qak,qam,qaq,qat,qav,qaw,qaC,qaG,qaJ,qaM,qaO,qaT,qaW,qbb,qbn,qbq,qbz,qbA,qbD,qbH,qbJ,qbM,qbP,qbW,qbY,qbZ,qcg,qck,qcn,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdT,qdW,qdY,qdZ,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v43 : Solves s43 := (by_colors _ c44 (by decide +kernel))

private def c45 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaw,qcY,qdr,qee,qeg]
  | 1 => [qaC,qaO,qcZ,qdW,qdY,qec,qei]
  | 2 => [qbb,qbD,qdg,qeq]
  | 3 => [qad,qag,qbq,qdi,qdo,qeo]
  | 4 => [qav,qbM,qcR,qde,qdq,qeh]
  | 5 => [qam,qaJ,qck,qcS,qdd,qdn,qef]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdE,qdF,qdH,qdI,qdK,qdL,qdO,qdP,qdR,qdT,qed]
  | 7 => [qaa,qcX,qdf,qdN,qen]
  | 8 => [qaT,qbW,qbY,qcg,qcT,qdj,qep]
  | 9 => [qaG,qaM,qbz,qdc,qdm,qej]
  | 10 => [qbn,qcV,qdb,qdl,qek]
  | 11 => [qak,qcU,qdh,qdk,qel]
  | _ => [qac,qbK,qcW,qda,qdp,qem]
private def s42 : Rows := qbK :: s43
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v42 : Solves s42 := peel qbK s43 (by decide) (by_colors _ c45 (by decide +kernel)) v43

private def s10 : Rows := qbb :: s11
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v10 : Solves s10 := peel qbb s11 (by decide) (redraw _ _ v42 (by decide +kernel)) v11

private def c46 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaI,qaM,qcg,qdc,qdn,qdD,qei]
  | 1 => [qds,qdt,qdu,qdw,qdy,qdA,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdU,qdW,qec,qed]
  | 2 => [qah,qak,qcX,qdd,qdr,qem]
  | 3 => [qaC,qbA,qcU,qdb,qdq,qek]
  | 4 => [qac,qaO,qcZ,qdf,qdj,qel]
  | 5 => [qaw,qaJ,qcu,qda,qdm,qeo]
  | 6 => [qav,qaZ,qba,qcT,qdv,qdz,qdZ,qej]
  | 7 => [qbD,qcW,qdg,qdk,qeh]
  | 8 => [qad,qbq,qcR,qdi,qdo,qeg]
  | 9 => [qam,qan,qat,qbc,qbP,qdp,qep]
  | 10 => [qaa,qbM,qcY,qde,qeq]
  | 11 => [qaq,qbW,qbZ,qcS,qdh,qef]
  | _ => [qal,qbn,qcV,qdl,qen]
private def s9 : Rows := qcu :: s10
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v9 : Solves s9 := peel qcu s10 (by decide) (by_colors _ c46 (by decide +kernel)) v10

private def c47 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qck,qcu,qcR,qdd,qdo,qeh]
  | 1 => [qac,qaM,qcj,qcV,qeq]
  | 2 => [qah,qaZ,qba,qcU,qdg,qdk,qen]
  | 3 => [qaO,qbD,qcW,qdb,qdp,qej]
  | 4 => [qaC,qcY,qdf,qdl,qeg]
  | 5 => [qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdG,qdI,qdQ,qdT,qdU,qdW,qdY,qeb,qee,qef]
  | 6 => [qak,qbn,qcS,qdi,qdn]
  | 7 => [qal,qas,qcT,qda,qdr,qem]
  | 8 => [qaN,qaV,qbb,qbp,qcm,qdc,qdj,qeo]
  | 9 => [qaa,qaP,qcZ,qde,qdm,qek]
  | 10 => [qav,qaT,qaW,qcs,qds,qdt,qdF,qdK,qei]
  | 11 => [qaq,qbz,qdh,qdO,qdP,qdR,qel]
  | _ => [qad,qbH,qbJ,qcX,qdq,qep]
private def s8 : Rows := qcj :: s9
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v8 : Solves s8 := peel qcj s9 (by decide) (by_colors _ c47 (by decide +kernel)) v9

private def c48 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qbM,qdk,qdu,qdC,qdQ,qei]
  | 1 => [qad,qaZ,qba,qbb,qbW,qde,qdA]
  | 2 => [qaq,qaM,qcT,qdb,qdr,qel]
  | 3 => [qaG,qaJ,qaN,qcg,qcU,qda,qeq]
  | 4 => [qac,qaC,qcY,qdo,qdU,qen]
  | 5 => [qcv,qcW,qdg,qdm,qeg]
  | 6 => [qam,qbz,qbY,qcR,qdd,qdn,qem]
  | 7 => [qag,qbD,qcX,qdc,qdq,qek]
  | 8 => [qaa,qan,qcV,qdp,qep]
  | 9 => [qal,qas,qaI,qbO,qdh,qdj,qeo]
  | 10 => [qds,qdt,qdv,qdw,qdy,qdz,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdW,qec,qed,qej]
  | 11 => [qak,qbn,qcS,qdi,qdY,qeh]
  | _ => [qav,qbp,qcZ,qdf,qdl,qef]
private def s7 : Rows := qcv :: s8
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v7 : Solves s7 := peel qcv s8 (by decide) (by_colors _ c48 (by decide +kernel)) v8

private def c49 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qaW,qbc,qbq,qcn,qcv,qcS,qdj,qep]
  | 1 => [qaq,qat,qcX,qdi,qdq,qef]
  | 2 => [qaM,qbA,qbK,qcW,qdg,qdm,qeg]
  | 3 => [qac,qck,qcV,qda,qdo,qeh]
  | 4 => [qam,qbD,qcY,qdO,qdQ,qej]
  | 5 => [qaa,qaP,qbH,qdd,qeq]
  | 6 => [qak,qaT,qaV,qcs,qcT,qdv,qdz,qel]
  | 7 => [qag,qbn,qcR,qdc,qdr,qek]
  | 8 => [qah,qaZ,qba,qcZ,qdb,qdp,qei]
  | 9 => [qds,qdt,qdu,qdw,qdy,qdA,qdC,qdE,qdF,qdH,qdI,qdL,qdP,qdR,qdT,qdU,qdW,qdZ,qeb,qee]
  | 10 => [qaw,qaN,qcU,qdf,qdn,qen]
  | 11 => [qci,qde,qdl,qdD,qem]
  | _ => [qad,qaC,qdh,qdk,qeo]
private def s6 : Rows := qci :: s7
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v6 : Solves s6 := peel qci s7 (by decide) (by_colors _ c49 (by decide +kernel)) v7

private def c50 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaI,qaM,qcg,qcT,qdn,qep]
  | 1 => [qak,qbW,qdb,qdq,qej]
  | 2 => [qah,qaZ,qba,qbb,qcx,qcX,qdd,qeq]
  | 3 => [qbG,qdh,qdO,qdT,qek]
  | 4 => [qaw,qaJ,qcY,qde,qdr,qeg]
  | 5 => [qag,qaO,qbM,qcR,qdm,qel]
  | 6 => [qaN,qbH,qcU,qdf,qdp,qeh]
  | 7 => [qck,qcs,qcS,qdg,qdo,qef]
  | 8 => [qam,qaC,qbc,qdi,qdk,qeo]
  | 9 => [qal,qbn,qcV,qda,qdl,qen]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdD,qdG,qdH,qdI,qdK,qdL,qdP,qdQ,qdR,qdU,qdW,qeb,qed,qee]
  | 11 => [qaT,qaV,qaW,qcW,qdE,qdF,qdN,qec,qei]
  | _ => [qaq,qav,qcZ,qdc,qdj,qem]
private def s5 : Rows := qbG :: s6
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v5 : Solves s5 := peel qbG s6 (by decide) (by_colors _ c50 (by decide +kernel)) v6

private def c51 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qba,qbc,qdr,qdW,qdY,qeb,qed,qei]
  | 1 => [qac,qbM,qbP,qcg,qdh,qdO,qdP,qej]
  | 2 => [qam,qbn,qcS,qdi,qeq]
  | 3 => [qaF,qcZ,qdf,qdm,qem]
  | 4 => [qaT,qbD,qcW,qdl,qdH,qeg]
  | 5 => [qaG,qck,qcn,qcs,qda,qdk,qeo]
  | 6 => [qad,qak,qbz,qcY,qde,qel]
  | 7 => [qal,qaO,qcR,qdg,qdn,qen]
  | 8 => [qaM,qbH,qcU,qdb,qdo,qeh]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdE,qdF,qdG,qdI,qdN,qdQ,qdR,qdT,qdU,qdZ,qec,qee]
  | 10 => [qaq,qbA,qcX,qdq,qep]
  | 11 => [qaN,qbW,qcT,qdd,qdj,qek]
  | _ => [qbb,qbO,qcm,qcx,qcV,qdc,qdp,qef]
private def s4 : Rows := qaF :: s5
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v4 : Solves s4 := peel qaF s5 (by decide) (by_colors _ c51 (by decide +kernel)) v5

private def c52 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaC,qcY,qdi,qdo,qeg]
  | 1 => [qav,qbp,qdf,qdn,qen]
  | 2 => [qak,qbH,qcU,qdg,qdk,qem]
  | 3 => [qaa,qaT,qbW,qdm,qeo]
  | 4 => [qds,qdt,qdu,qdw,qdz,qdA,qdC,qdD,qdF,qdG,qdO,qdQ,qdT,qdY,qeb,qel]
  | 5 => [qal,qaI,qcT,qde,qdj]
  | 6 => [qac,qaM,qdv,qdy,qdE,qdI,qdL,qdN,qdP,qdW,qed,qej]
  | 7 => [qcA,qcX,qdb,qdK,qef]
  | 8 => [qah,qbn,qcS,qda,qdr,qek]
  | 9 => [qaq,qas,qcR,qdh,qdp,qeh]
  | 10 => [qbz,qbJ,qbY,qcW,qdc,qdq,qei]
  | 11 => [qag,qaw,qaF,qaV,qcZ,qdd,qeq]
  | _ => [qaG,qaN,qbD,qcV,qdl,qep]
private def s3 : Rows := qcA :: s4
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v3 : Solves s3 := peel qcA s4 (by decide) (by_colors _ c52 (by decide +kernel)) v4

private def c53 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcz,qcX,qdc,qdm,qef]
  | 1 => [qaq,qcZ,qdg,qdj,qeh]
  | 2 => [qac,qds,qdv,qdE,qdI,qdO,qdP,qdZ,qej]
  | 3 => [qam,qaJ,qbD,qcV,qdh,qdT,qeg]
  | 4 => [qaO,qaW,qbW,qcR,qdd,qdk,qek]
  | 5 => [qaG,qbH,qcT,qdq,qdR,qei]
  | 6 => [qdt,qdu,qdw,qdy,qdz,qdA,qdC,qdD,qdF,qdH,qdK,qdL,qdN,qdW,qeb,qed,qem]
  | 7 => [qad,qak,qav,qde,qdr,qeo]
  | 8 => [qag,qaw,qaF,qbq,qbZ,qdf,qeq]
  | 9 => [qaC,qcY,qdb,qdl,qen]
  | 10 => [qaT,qbA,qcU,qda,qdo,qel]
  | 11 => [qaa,qbn,qcW,qdi,qdn]
  | _ => [qah,qat,qaM,qbK,qcS,qdp,qep]
private def s2 : Rows := qcz :: s3
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v2 : Solves s2 := peel qcz s3 (by decide) (by_colors _ c53 (by decide +kernel)) v3

private def c54 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbH,qbJ,qcs,qcR,qdl]
  | 1 => [qaq,qdi,qdW,qdY,qdZ,qee,qel]
  | 2 => [qaT,qbD,qcW,qdg,qdk,qeh]
  | 3 => [qah,qav,qck,qcU,qdo,qep]
  | 4 => [qag,qaw,qcZ,qdh,qdj,qei]
  | 5 => [qbn,qbA,qbK,qcS,qda,qeq]
  | 6 => [qaG,qcg,qcT,qdb,qdq,qej]
  | 7 => [qbW,qbY,qbZ,qcV,qdf,qdm,qem]
  | 8 => [qbM,qdt,qdw,qdz,qdD,qdI,qdL,qdT,qec,qeg]
  | 9 => [qds,qdu,qdv,qdy,qdA,qdC,qdE,qdK,qdN,qdO,qeb,qed,qef]
  | 10 => [qac,qaC,qcY,qdc,qdr,qek]
  | 11 => [qbd,qcX,qdd,qdn,qen]
  | _ => [qad,qbz,qde,qdp,qeo]
private def s1 : Rows := qbd :: s2
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v1 : Solves s1 := peel qbd s2 (by decide) (by_colors _ c54 (by decide +kernel)) v2

theorem done0 : Solves s1 := v1

/- Template 1. Distinguished triples 056 468 367 345 012. -/
private def c75 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qbM,qcx,qcV,qdb,qef]
  | 1 => [qac,qcc,qcf,qcR,qdo,qem]
  | 2 => [qag,qaO,qbc,qbq,qcZ,qda,qeq]
  | 3 => [qab,qav,qbD,qcT,qdh,qdn,qek]
  | 4 => [qaf,qbn,qbp,qdf,qdl,qen]
  | 5 => [qal,qaM,qaU,qbA,qdd,qdp,qeo]
  | 6 => [qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdG,qdI,qdK,qdL,qdO,qdP,qdR,qdT,qdU,qdW,qdX,qdY,qdZ,qec,qee]
  | 7 => [qaq,qaw,qby,qcS,qdq,qep]
  | 8 => [qah,qck,qcl,qcW,qdg,qdk,qei]
  | 9 => [qaH,qaT,qcU,qdc,qdr,qeg]
  | 10 => [qbz,qbE,qbO,qcY,qde,qdj,qeh]
  | 11 => [qaa,qaZ,qcX,qdi,qdm,qej]
  | _ => [qam,qaN,qaV,qbC,qds,qdH,qdQ,qea,qel]
private def s74 : Rows := [qaa,qab,qac,qad,qaf,qag,qah,qal,qam,qaq,qav,qaw,qaH,qaM,qaN,qaO,qaT,qaU,qaV,qaZ,qbc,qbn,qbp,qbq,qby,qbz,qbA,qbC,qbD,qbE,qbM,qbO,qcc,qcf,qck,qcl,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdX,qdY,qdZ,qea,qec,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v74 : Solves s74 := (by_colors _ c75 (by decide +kernel))

private def c76 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaw,qcR,qdb,qdq,qen]
  | 1 => [qaH,qbA,qcY,qdd,qdn,qeg]
  | 2 => [qac,qck,qcl,qcx,qcT,qde,qel]
  | 3 => [qaN,qcc,qcU,qdf,qdl,qef]
  | 4 => [qaM,qbz,qbO,qds,qdv,qdA,qdI,qdL,qdP,qdY,qei]
  | 5 => [qai,qcW,qdh,qeq]
  | 6 => [qdt,qdu,qdw,qdx,qdy,qdz,qdE,qdG,qdH,qdK,qdO,qdQ,qdR,qdT,qdU,qdZ,qec,qee]
  | 7 => [qaO,qby,qcS,qdg,qdm,qek]
  | 8 => [qad,qal,qaT,qdi,qdj,qeo]
  | 9 => [qab,qbM,qcX,qdc,qdk,qem]
  | 10 => [qam,qbc,qbC,qbD,qbE,qcV,qdp,qep]
  | 11 => [qbn,qbp,qbq,qcZ,qda,qdo,qej]
  | _ => [qav,qaZ,qdr,qdW,qdX,qea,qeh]
private def s73 : Rows := qai :: s74
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v73 : Solves s73 := peel qai s74 (by decide) (by_colors _ c76 (by decide +kernel)) v74

private def c77 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaH,qaO,qcV,qdi,qdm,qeg]
  | 1 => [qbn,qbp,qbq,qcR,qde,qen]
  | 2 => [qab,qcc,qcT,qdf,qdk,qem]
  | 3 => [qag,qaw,qcU,qdh,qdr,qef]
  | 4 => [qaN,qaV,qbP,qcX,qdj,qei]
  | 5 => [qac,qah,qbE,qcY,qda,qdo,qel]
  | 6 => [qaa,qai,qbC,qcW,qdq,qep]
  | 7 => [qaq,qaM,qcl,qdb,qdp,qeh]
  | 8 => [qaf,qck,qcS,qdd,qdl,qek]
  | 9 => [qds,qdu,qdw,qdy,qdA,qdB,qdC,qdD,qdG,qdI,qdK,qdQ,qdT,qdW,qdX,qea,qee]
  | 10 => [qad,qal,qaT,qaU,qcZ,qdg,qeq]
  | 11 => [qav,qaZ,qby,qbD,qdc,qdn,qeo]
  | _ => [qbz,qdt,qdv,qdx,qdz,qdE,qdL,qdO,qdP,qdR,qdU,qdY,qej]
private def s72 : Rows := qbP :: s73
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v72 : Solves s72 := peel qbP s73 (by decide) (by_colors _ c77 (by decide +kernel)) v73

private def c78 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qal,qbO,qds,qdv,qdx,qdA,qdD,qdO,qdR,qdT,qel]
  | 1 => [qaf,qaZ,qbc,qcx,qcS,qdd,qeq]
  | 2 => [qaT,qaU,qaV,qbM,qcT,qdg,qei]
  | 3 => [qac,qaH,qcZ,qdh,qdn,qeh]
  | 4 => [qbn,qby,qcW,qde,qdl,qeg]
  | 5 => [qag,qaw,qck,qcl,qdm,qek]
  | 6 => [qah,qaM,qbz,qdf,qdp,qeo]
  | 7 => [qbF,qcY,qda,qdk,qej]
  | 8 => [qaq,qav,qaO,qcR,qdr,qep]
  | 9 => [qaa,qai,qcX,qdi,qdo,qem]
  | 10 => [qam,qcc,qcU,qdb,qdq,qef]
  | 11 => [qaN,qbp,qcV,qdc,qdj,qen]
  | _ => [qdt,qdu,qdw,qdy,qdB,qdC,qdE,qdG,qdH,qdI,qdK,qdL,qdP,qdQ,qdU,qdW,qdX,qdY,qec,qee]
private def s71 : Rows := qbF :: s72
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v71 : Solves s71 := peel qbF s72 (by decide) (by_colors _ c78 (by decide +kernel)) v72

private def c79 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbb,qcc,qcf,qda,qdm,qeo]
  | 1 => [qaH,qaO,qcS,qdi,qdn,qei]
  | 2 => [qah,qav,qcY,qdd,qdr,qef]
  | 3 => [qbA,qbF,qbP,qcR,qdb,qdp,qem]
  | 4 => [qby,qbD,qcl,qcV,qdc,qdD,qeg]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdB,qdC,qdE,qdI,qdK,qdL,qdO,qdP,qdR,qdW,qdX,qdZ,qea,qec,qee]
  | 6 => [qaa,qai,qbM,qcU,qdq,qep]
  | 7 => [qac,qam,qaT,qaU,qbE,qdy,qdH,qdT,qel]
  | 8 => [qag,qbn,qdf,qdl,qen]
  | 9 => [qaq,qaM,qbz,qcT,qdg,qeq]
  | 10 => [qaw,qbC,qcW,qdh,qdj,qej]
  | 11 => [qab,qck,qcX,qde,qdo,qeh]
  | _ => [qad,qaf,qbq,qcZ,qdk,qdY,qek]
private def s70 : Rows := qbb :: s71
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v70 : Solves s70 := peel qbb s71 (by decide) (by_colors _ c79 (by decide +kernel)) v71

private def c80 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qam,qaN,qcX,qdi,qdm]
  | 1 => [qbA,qbP,qcR,qdh,qdk,qei]
  | 2 => [qal,qbb,qbC,qbD,qbF,qcV,qdg,qeq]
  | 3 => [qaa,qaZ,qcZ,qdd,qej]
  | 4 => [qbn,qbM,qbO,qdc,qdn,qeo]
  | 5 => [qds,qdt,qdu,qdx,qdy,qdA,qdB,qdE,qdG,qdH,qdO,qdQ,qdU,qdW,qdX,qdY,qdZ,qea,qec,qee,qel]
  | 6 => [qab,qcc,qcT,qdb,qdo,qem]
  | 7 => [qaH,qbz,qbE,qde,qdq,qeh]
  | 8 => [qac,qbp,qby,qcW,qdl,qep]
  | 9 => [qaq,qaw,qcY,qda,qdr,qeg]
  | 10 => [qad,qck,qcx,qcS,qdp,qdK,qef]
  | 11 => [qag,qaM,qcl,qdv,qdw,qdz,qdC,qdI,qdL,qdP,qek]
  | _ => [qav,qaW,qcU,qdf,qdj,qen]
private def s69 : Rows := qaW :: s70
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v69 : Solves s69 := peel qaW s70 (by decide) (by_colors _ c80 (by decide +kernel)) v70

private def c81 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qbM,qcX,qde,qdm,qem]
  | 1 => [qaN,qbA,qbP,qcV,qdg,qdj,qei]
  | 2 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdG,qdH,qdI,qdO,qdP,qdR,qdT,qdW,qdX,qdZ,qea,qec,qee]
  | 3 => [qac,qaf,qam,qbc,qcZ,qdp,qep]
  | 4 => [qal,qaM,qaU,qcU,qdc,qen]
  | 5 => [qad,qaH,qbF,qcS,qdq,qdQ,qej]
  | 6 => [qaO,qaW,qbC,qcR,qdf,qdk,qel]
  | 7 => [qah,qaZ,qbb,qda,qdr,qeo]
  | 8 => [qck,qcl,qcx,qcT,qdd,qeq]
  | 9 => [qaq,qaw,qcY,qdb,qef]
  | 10 => [qaT,qby,qbD,qdl,qdv,qdL,qek]
  | 11 => [qbn,qbq,qcW,qdi,qdn,qeg]
  | _ => [qab,qce,qdh,qdo,qdU,qeh]
private def s68 : Rows := qce :: s69
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v68 : Solves s68 := peel qce s69 (by decide) (by_colors _ c81 (by decide +kernel)) v69

private def c82 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qaH,qbC,qcT,qdh,qeq]
  | 1 => [qaq,qaO,qcR,qdb,qdp,qen]
  | 2 => [qam,qbc,qby,qdn,qep]
  | 3 => [qds,qdt,qdu,qdv,qdA,qdB,qdC,qdE,qdG,qdH,qdI,qdK,qdL,qdO,qdQ,qdR,qdT,qdU,qdW,qdX,qdY,qec,qee,qei]
  | 4 => [qaw,qaN,qaV,qbb,qda,qdr,qeo]
  | 5 => [qal,qaM,qbA,qcf,qdw,qdP,qdZ]
  | 6 => [qaf,qaZ,qcx,qcS,qdg,qdm,qeh]
  | 7 => [qcc,qce,qcW,qdc,qdj,qem]
  | 8 => [qah,qck,qcl,qcX,qdd,qdo,qeg]
  | 9 => [qbn,qbz,qbO,qcV,qdl,qdD,qef]
  | 10 => [qbM,qbP,qcY,qde,qdk,qel]
  | 11 => [qae,qcZ,qdf,qdq,qej]
  | _ => [qav,qaT,qaU,qaW,qcU,qdi,qea,qek]
private def s67 : Rows := qae :: s68
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v67 : Solves s67 := peel qae s68 (by decide) (by_colors _ c82 (by decide +kernel)) v68

private def c83 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qal,qbO,qcX,qda,qdn,qem]
  | 1 => [qaH,qcn,qcU,qde,qeg]
  | 2 => [qag,qai,qce,qds,qdC,qdE,qdO,qdU,qei]
  | 3 => [qah,qbM,qcS,qdg,qdm,qef]
  | 4 => [qav,qaM,qaU,qcZ,qdd,qdl,qek]
  | 5 => [qaq,qaw,qcR,qdh,qdk,qen]
  | 6 => [qac,qaZ,qby,qcV,qeq]
  | 7 => [qaf,qbz,qbE,qcT,qdf,qdq,qel]
  | 8 => [qab,qcc,qcY,qdb,qdo,qeh]
  | 9 => [qaN,qaV,qbb,qbC,qbD,qdc,qdp,qeo]
  | 10 => [qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdG,qdH,qdI,qdK,qdL,qdP,qdQ,qdT,qdW,qdY,qea,qec]
  | 11 => [qam,qbn,qbp,qdi,qdj,qdX,qej]
  | _ => [qaa,qae,qaT,qcW,qdr,qep]
private def s66 : Rows := qcn :: s67
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v66 : Solves s66 := peel qcn s67 (by decide) (by_colors _ c83 (by decide +kernel)) v67

private def c84 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qcc,qce,qcY,qdf,qeh]
  | 1 => [qdt,qdu,qdw,qdx,qdy,qdA,qdB,qdE,qdG,qdI,qdK,qdL,qdP,qdQ,qdT,qdU,qdX,qdY,qea,qec]
  | 2 => [qaf,qbz,qbE,qbO,qdh,qdl,qeo]
  | 3 => [qac,qaZ,qby,qdc,qdp,qej]
  | 4 => [qav,qaM,qaU,qcT,qdd,qdr,qek]
  | 5 => [qaa,qbM,qcU,qdg,qdn,qem]
  | 6 => [qal,qaw,qaT,qcZ,qdj,qep]
  | 7 => [qaO,qbC,qbD,qcX,qde,qdo,qeg]
  | 8 => [qaN,qaV,qbb,qbp,qbA,qcR,qeq]
  | 9 => [qag,qaH,qds,qdv,qdC,qdO,qdR,qdW,qdZ,qee,qei]
  | 10 => [qat,qcS,qda,qdq,qen]
  | 11 => [qck,qcl,qcn,qcx,qcV,qdb,qdm,qel]
  | _ => [qbn,qcW,qdi,qdk,qef]
private def s65 : Rows := qat :: s66
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v65 : Solves s65 := peel qat s66 (by decide) (by_colors _ c84 (by decide +kernel)) v66

private def c87 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qbq,qby,qds,qdu,qdA,qdC,qdL,qdX,qek]
  | 1 => [qbn,qbA,qbP,qcS,qdn,qef]
  | 2 => [qaT,qaU,qbM,qcT,qdb,qdp,qei]
  | 3 => [qab,qcc,qcW,qdh,qdk,qeh]
  | 4 => [qaa,qae,qai,qcY,qdg,qdo,qen]
  | 5 => [qaO,qbc,qbC,qbD,qcX,qde,qeq]
  | 6 => [qag,qaH,qcU,qdi,qem]
  | 7 => [qdt,qdv,qdw,qdx,qdy,qdz,qdB,qdD,qdE,qdG,qdH,qdI,qdK,qdO,qdP,qdR,qdT,qdU,qdW,qdZ,qea,qec]
  | 8 => [qaq,qav,qaM,qdc,qdr,qeo]
  | 9 => [qad,qal,qbF,qda,qdq,qej]
  | 10 => [qac,qaf,qaZ,qcZ,qdl,qep]
  | 11 => [qah,qaW,qcf,qcR,qdf,qdm,qeg]
  | _ => [qam,qcm,qcV,qdd,qdj,qel]
private def s86 : Rows := [qaa,qab,qac,qad,qae,qaf,qag,qah,qai,qal,qam,qaq,qav,qaw,qaH,qaM,qaO,qaT,qaU,qaW,qaZ,qbc,qbn,qbq,qby,qbA,qbC,qbD,qbF,qbM,qbP,qcc,qcf,qcm,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdO,qdP,qdR,qdT,qdU,qdW,qdX,qdZ,qea,qec,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v86 : Solves s86 := (by_colors _ c87 (by decide +kernel))

private def c88 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbA,qcY,qde,qdj,qeg]
  | 1 => [qac,qaf,qcX,qdi,qdo,qem]
  | 2 => [qaw,qcm,qds,qdt,qdx,qdB,qdL,qek]
  | 3 => [qat,qaM,qcZ,qdk,qep]
  | 4 => [qaa,qbC,qdh,qdp,qeo]
  | 5 => [qaH,qcS,qdc,qdn,qei]
  | 6 => [qdu,qdw,qdy,qdA,qdC,qdG,qdP,qdT,qdW,qdZ,qea,qec,qel]
  | 7 => [qav,qaT,qaU,qcU,qdf,qdr,qeh]
  | 8 => [qag,qaO,qcW,qdg,qdm,qef]
  | 9 => [qal,qbn,qcV,qda,qdl,qen]
  | 10 => [qby,qbD,qdv,qdE,qdI,qdK,qdO,qdR,qdU,qdX,qej]
  | 11 => [qaZ,qcc,qcR,qdd,qeq]
  | _ => [qab,qbM,qcT,qdb,qdq]
private def s85 : Rows := qat :: s86
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v85 : Solves s85 := peel qat s86 (by decide) (by_colors _ c88 (by decide +kernel)) v86

private def s64 : Rows := qcm :: s65
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v64 : Solves s64 := peel qcm s65 (by decide) (redraw _ _ v85 (by decide +kernel)) v65

private def c89 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbA,qbP,qcn,qcU,qda,qej]
  | 1 => [qah,qck,qcl,qcm,qcx,qdd,qdp,qeo]
  | 2 => [qaw,qbC,qcS,qde,qdo,qem]
  | 3 => [qad,qaH,qbF,qcY,qdO,qdT,qeg]
  | 4 => [qam,qaT,qcX,qdr,qef]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdB,qdD,qdE,qdH,qdI,qdK,qdL,qdP,qdQ,qdR,qdU,qdW,qdX,qdY,qdZ,qea,qec,qee]
  | 6 => [qas,qcR,qdh,qdl,qen]
  | 7 => [qab,qaN,qcc,qcf,qdf,qeq]
  | 8 => [qaf,qbn,qcW,qdi,qdk,qeh]
  | 9 => [qaa,qbM,qcV,qdg,qdq,qei]
  | 10 => [qaZ,qby,qbD,qcT,qdb,qdn,qel]
  | 11 => [qaO,qaW,qbc,qbq,qbz,qdj,qep]
  | _ => [qav,qaM,qaU,qcZ,qdc,qdm,qek]
private def s63 : Rows := qas :: s64
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v63 : Solves s63 := peel qas s64 (by decide) (by_colors _ c89 (by decide +kernel)) v64

private def c90 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qaT,qaV,qaW,qdx,qdI,qdT,qdW,qek]
  | 1 => [qaw,qaM,qaU,qbM,qcU,qdb,qeq]
  | 2 => [qah,qal,qbC,qcX,qdq,qep]
  | 3 => [qam,qat,qbc,qcS,qdi,qdp,qef]
  | 4 => [qaq,qas,qcY,qdg,qeh]
  | 5 => [qaN,qbb,qbp,qcT,qda,qdr,qej]
  | 6 => [qaO,qcc,qcR,qdf,qdm,qeg]
  | 7 => [qaf,qbn,qbq,qcW,qdk,qen]
  | 8 => [qad,qag,qcZ,qdh,qdo,qel]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdC,qdE,qdG,qdH,qdK,qdL,qdO,qdP,qdQ,qdR,qdU,qea,qec,qee]
  | 10 => [qac,qaH,qde,qdl,qdD,qem]
  | 11 => [qav,qck,qcx,qcV,qdc,qdj,qei]
  | _ => [qaZ,qbB,qdd,qdn,qeo]
private def s62 : Rows := qbB :: s63
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v62 : Solves s62 := peel qbB s63 (by decide) (by_colors _ c90 (by decide +kernel)) v63

private def c91 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qas,qbO,qdg,qdq,qeh]
  | 1 => [qag,qaw,qcU,qdi,qdo,qef]
  | 2 => [qaP,qbM,qcV,qdd,qeq]
  | 3 => [qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdG,qdH,qdK,qdL,qdO,qdT,qdU,qdW,qdX,qdY,qdZ,qea,qec]
  | 4 => [qad,qaH,qcZ,qdb,qej]
  | 5 => [qam,qat,qav,qcR,qdr,qep]
  | 6 => [qaf,qbA,qbP,qcS,qdm,qem]
  | 7 => [qac,qaZ,qcX,qdc,qdn,qen]
  | 8 => [qbn,qby,qcT,qde,qdk,qek]
  | 9 => [qcc,qce,qcf,qcW,qdh,qdj,qei]
  | 10 => [qab,qah,qck,qcx,qds,qdI,qee,qeg]
  | 11 => [qaq,qbz,qcY,qda,qdl,qel]
  | _ => [qaT,qbC,qbD,qbE,qbF,qdf,qdp,qeo]
private def s61 : Rows := qaP :: s62
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v61 : Solves s61 := peel qaP s62 (by decide) (by_colors _ c91 (by decide +kernel)) v62

private def c92 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaN,qcm,qcU,qdc,qdj,qej]
  | 1 => [qaT,qaV,qaW,qby,qbD,qcX,qdo,qep]
  | 2 => [qac,qaO,qcW,qdi,qdn,qef]
  | 3 => [qaK,qcV,qdd,qdr,qem]
  | 4 => [qaM,qaU,qbA,qbF,qcS,qdf,qeq]
  | 5 => [qaZ,qbC,qbE,qcR,qde,qdp,qeh]
  | 6 => [qad,qcc,qdq,qdO,qdU,qeg]
  | 7 => [qag,qck,qcl,qcn,qcx,qdg,qdm,qeo]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdI,qdP,qdR,qdT,qdW,qdX,qdY,qdZ,qea,qec,qee]
  | 9 => [qab,qcY,qdk,qdQ,qen]
  | 10 => [qah,qbn,qcZ,qda,qek]
  | 11 => [qaf,qbM,qdb,qdl,qei]
  | _ => [qaq,qbz,qcT,qdh,qel]
private def s60 : Rows := qaK :: s61
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v60 : Solves s60 := peel qaK s61 (by decide) (by_colors _ c92 (by decide +kernel)) v61

private def c93 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qas,qby,qcY,qdg,qeh]
  | 1 => [qag,qce,qcT,qdd,qdo,qef]
  | 2 => [qaa,qai,qbn,qcZ,qdf,qeq]
  | 3 => [qac,qae,qaT,qcX,qdr,qep]
  | 4 => [qbz,qbE,qcV,qdh,qdj,qel]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdI,qdK,qdL,qdO,qdP,qdT,qdW,qdX,qdY,qea]
  | 6 => [qav,qcA,qcR,qdn,qdB,qei]
  | 7 => [qaf,qaU,qbC,qcS,qdc,qdp,qek]
  | 8 => [qcc,qcU,qda,qdx,qeg]
  | 9 => [qab,qah,qbD,qcW,qdk,qdG,qem]
  | 10 => [qal,qaw,qaM,qde,qdm,qen]
  | 11 => [qad,qaH,qdb,qdq,qdQ,qej]
  | _ => [qaN,qaV,qbp,qdi,qdl,qeo]
private def s59 : Rows := qcA :: s60
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v59 : Solves s59 := peel qcA s60 (by decide) (by_colors _ c93 (by decide +kernel)) v60

private def c94 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaw,qda,qdr,qdX,qeg]
  | 1 => [qbn,qcV,qdc,qdo,qef]
  | 2 => [qah,qai,qat,qaW,qcX,qdi,qeq]
  | 3 => [qaa,qae,qcZ,qdg,qdq,qej]
  | 4 => [qag,qaO,qbC,qdj,qeo]
  | 5 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdE,qdI,qdK,qdL,qdO,qdP,qdR,qdW,qdZ,qea]
  | 6 => [qcz,qcR,qdd,qdn,qeh]
  | 7 => [qaM,qaU,qbA,qdf,qdp,qei]
  | 8 => [qcc,qcf,qcS,qdh,qdm,qek]
  | 9 => [qab,qav,qbD,qcT,qdv,qdD,qdH,qem]
  | 10 => [qaH,qaT,qcU,qdb,qdl,qen]
  | 11 => [qac,qam,qby,qcY,qde,qdT,qel]
  | _ => [qad,qaf,qbq,qbF,qcW,qdk,qep]
private def s58 : Rows := qcz :: s59
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v58 : Solves s58 := peel qcz s59 (by decide) (by_colors _ c94 (by decide +kernel)) v59

private def c95 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qbn,qcR,qdi,qdn,qeh]
  | 1 => [qaf,qaZ,qbb,qbc,qcx,qcX,qdm,qep]
  | 2 => [qag,qaO,qcW,qda,qeq]
  | 3 => [qaH,qcY,qdc,qdk,qej]
  | 4 => [qah,qav,qaM,qds,qdw,qdD,qdK,qdP,qen]
  | 5 => [qam,qck,qcS,qde,qdj,qei]
  | 6 => [qdu,qdv,qdB,qdC,qdE,qdG,qdQ,qdT,qdU,qee,qel]
  | 7 => [qdt,qdA,qdH,qdI,qdL,qdO,qdR,qdW,qec,qeg]
  | 8 => [qaq,qaw,qdh,qdr,qeo]
  | 9 => [qaT,qaU,qaW,qbM,qcU,qdb,qdp]
  | 10 => [qaN,qaV,qcZ,qdf,qdl,qef]
  | 11 => [qcc,qcT,qdd,qdo,qem]
  | _ => [qbG,qcV,qdg,qdq,qek]
private def s57 : Rows := qbG :: s58
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v57 : Solves s57 := peel qbG s58 (by decide) (by_colors _ c95 (by decide +kernel)) v58

private def c96 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qcW,qdg,qdr,qeg]
  | 1 => [qbn,qbM,qbO,qbP,qda,qeq]
  | 2 => [qaH,qbA,qcS,qde,qdq,qei]
  | 3 => [qab,qck,qcx,qcV,qdb,qdp,qeh]
  | 4 => [qbC,qbD,qbE,qbF,qdh,qdo,qeo]
  | 5 => [qal,qcc,qcY,qdc,qdm,qef]
  | 6 => [qaX,qcX,qdi,qek]
  | 7 => [qam,qbz,qcR,qdd,qdn,qel]
  | 8 => [qac,qcT,qdf,qdj,qej]
  | 9 => [qds,qdt,qdx,qdy,qdz,qdE,qdH,qdI,qdL,qen]
  | 10 => [qav,qaZ,qby,qcU,qdl,qep]
  | 11 => [qdu,qdv,qdw,qdA,qdG,qdK,qdO,qdU,qdW,qdX,qdZ,qea,qec,qee]
  | _ => [qaq,qaw,qcZ,qdk,qdY,qem]
private def s56 : Rows := qaX :: s57
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v56 : Solves s56 := peel qaX s57 (by decide) (by_colors _ c96 (by decide +kernel)) v57

private def c97 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qas,qat,qcX,qdj,qep]
  | 1 => [qah,qav,qcZ,qdW,qec,qei]
  | 2 => [qbC,qcW,qdg,qdq,qef]
  | 3 => [qac,qaf,qaZ,qdc,qdv,qdL]
  | 4 => [qad,qbM,qcV,qdk,qdC,qem]
  | 5 => [qag,qam,qdi,qdm,qea,qel]
  | 6 => [qco,qcU,qde,qdp,qek]
  | 7 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdG,qdH,qdI,qdK,qdO,qdT,qdU,qen]
  | 8 => [qcc,qcY,qdf,qeq]
  | 9 => [qab,qal,qdh,qdl,qeo]
  | 10 => [qaH,qaT,qcT,qdd,qdr,qeg]
  | 11 => [qbn,qcS,qda,qdn,qeh]
  | _ => [qaw,qcR,qdb,qdo,qej]
private def s55 : Rows := qco :: s56
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v55 : Solves s55 := peel qco s56 (by decide) (by_colors _ c97 (by decide +kernel)) v56

theorem done1 : Solves s55 := v55

/- Template 2. Distinguished triples 057 046 367 345 012. -/
private def c126 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaG,qby,qde,qdk,qem]
  | 1 => [qaT,qbM,qcg,qcR,qdb,qdm,qeh]
  | 2 => [qac,qaO,qaW,qcX,qdf,qdj,qen]
  | 3 => [qaw,qaJ,qaN,qbC,qbD,qcV,qep]
  | 4 => [qal,qaC,qcT,qdi,qdq,qei]
  | 5 => [qam,qbn,qbp,qcZ,qdn,qeb,qef]
  | 6 => [qaa,qbH,qcs,qcU,qdp,qek]
  | 7 => [qag,qbA,qbZ,qcn,qda,qdo,qeo]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdY,qdZ,qea,qec,qed,qee]
  | 9 => [qah,qba,qdg,qdr,qeg]
  | 10 => [qaq,qat,qbW,qcS,qdh,qeq]
  | 11 => [qbz,qbJ,qbO,qcY,qdd,qdl,qel]
  | _ => [qab,qav,qck,qcW,qdc,qej]
private def s125 : Rows := [qaa,qab,qac,qad,qag,qah,qal,qam,qaq,qat,qav,qaw,qaC,qaG,qaJ,qaN,qaO,qaT,qaW,qba,qbn,qbp,qby,qbz,qbA,qbC,qbD,qbH,qbJ,qbM,qbO,qbW,qbZ,qcg,qck,qcn,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v125 : Solves s125 := (by_colors _ c126 (by decide +kernel))

private def c127 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdw,qdA,qdC,qdD,qdG,qdI,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 1 => [qae,qaG,qcY,qdn,qen]
  | 2 => [qbM,qbO,qcg,qcV,qdh,qdl,qef]
  | 3 => [qag,qbn,qcZ,qda,qdo,qeh]
  | 4 => [qck,qcs,qdu,qdv,qdE,qdH,qdK,qdL,qei]
  | 5 => [qaC,qbA,qcn,qcS,qdf,qeq]
  | 6 => [qav,qba,qbH,qcT,qdm,qep]
  | 7 => [qaq,qaN,qby,qdc,qdp,qeo]
  | 8 => [qam,qbC,qcX,qdb,qdq,qej]
  | 9 => [qah,qaW,qcW,qdi,qdk,qel]
  | 10 => [qaw,qaJ,qaT,qcR,qdd,qdr,qeg]
  | 11 => [qal,qbW,qbZ,qcU,qde,qdj,qem]
  | _ => [qaO,qbz,qbJ,qdg,qek]
private def s124 : Rows := qae :: s125
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v124 : Solves s124 := peel qae s125 (by decide) (by_colors _ c127 (by decide +kernel)) v125

private def c128 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qbz,qdf,qdj,qeh]
  | 1 => [qaa,qae,qbW,qcY,qdo,qep]
  | 2 => [qbC,qbD,qdv,qdH,qdI,qdK,qdL,qdN,qdO,qdR,qea,qej]
  | 3 => [qam,qat,qcZ,qdg,qed,qeg]
  | 4 => [qab,qaw,qaJ,qcS,qde,qdr,qem]
  | 5 => [qaq,qbA,qbZ,qcn,qcR,qdb,qeq]
  | 6 => [qav,qba,qcT,qdd,qdn,qen]
  | 7 => [qbM,qbO,qcg,qcV,qdh,qdl,qei]
  | 8 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdD,qdE,qdG,qdW,qdX,qdY,qdZ,qeb,qec,qee,qel]
  | 9 => [qaG,qaO,qbH,qcU,qdk,qef]
  | 10 => [qad,qal,qaC,qdi,qdq,qeo]
  | 11 => [qac,qah,qck,qcW,qda,qdp]
  | _ => [qaV,qby,qcX,qdc,qdm,qek]
private def s123 : Rows := qaV :: s124
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v123 : Solves s123 := peel qaV s124 (by decide) (by_colors _ c128 (by decide +kernel)) v124

private def c129 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qbW,qcS,qde,qdm,qek]
  | 1 => [qbn,qcV,qdi,qdo,qeg]
  | 2 => [qaN,qaV,qbM,qcT,qdd,qdj,qel]
  | 3 => [qac,qaC,qcZ,qdq,qee,qeh]
  | 4 => [qah,qat,qaW,qby,qdb,qeq]
  | 5 => [qam,qbH,qbJ,qcU,qdh,qdp,qef]
  | 6 => [qad,qba,qbz,qdz,qdI,qdY,qej]
  | 7 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdA,qdC,qdD,qdE,qdH,qdL,qdO,qdQ,qdR,qdT,qdW,qdX,qdZ,qea,qeb,qec,qed]
  | 8 => [qab,qaI,qaT,qdc,qdr,qeo]
  | 9 => [qaq,qbA,qbZ,qcn,qcR,qep]
  | 10 => [qaw,qck,qcs,qcW,qda,qdk,qei]
  | 11 => [qag,qbC,qbD,qcX,qdf,qdl,qem]
  | _ => [qaa,qae,qcY,qdg,qdn,qen]
private def s122 : Rows := qaI :: s123
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v122 : Solves s122 := peel qaI s123 (by decide) (by_colors _ c129 (by decide +kernel)) v123

private def c130 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qaO,qaW,qby,qdo,qei]
  | 1 => [qaw,qbz,qbJ,qbO,qdq,qeo]
  | 2 => [qab,qal,qaI,qcV,qdh,qdr,qeh]
  | 3 => [qac,qba,qcT,qdi,qdn,qel]
  | 4 => [qaC,qaN,qdc,qdv,qdH,qen]
  | 5 => [qbn,qbp,qcZ,qdf,qdj,qej]
  | 6 => [qds,qdt,qdu,qdw,qdx,qdA,qdC,qdD,qdE,qdG,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdY,qeb,qec,qed,qee]
  | 7 => [qag,qaV,qbW,qcW,qdd,qdl,qef]
  | 8 => [qaT,qbF,qcR,qdg,qdk,qek]
  | 9 => [qaG,qaJ,qbH,qcs,qcS,qda,qeq]
  | 10 => [qam,qck,qcX,qde,qdm,qeg]
  | 11 => [qaa,qaq,qcY,qdp,qep]
  | _ => [qah,qbM,qcg,qcU,qdb,qdy,qem]
private def s121 : Rows := qbF :: s122
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v121 : Solves s121 := peel qbF s122 (by decide) (by_colors _ c130 (by decide +kernel)) v122

private def c131 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qbM,qbO,qda,qdn,qeh]
  | 1 => [qam,qaJ,qck,qdt,qdw,qdx,qee,qeg]
  | 2 => [qab,qah,qal,qaI,qaW,qdi,qeo]
  | 3 => [qaa,qaG,qbC,qcV,qdq,qep]
  | 4 => [qag,qba,qcZ,qdg,qdl,qei]
  | 5 => [qaO,qbz,qcW,qde,qdm,qel]
  | 6 => [qac,qae,qaT,qcX,qdo,qen]
  | 7 => [qcd,qcT,qdd,qdk,qem]
  | 8 => [qaq,qaw,qcS,qdh,qeq]
  | 9 => [qds,qdu,qdv,qdy,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdY,qdZ,qea,qec]
  | 10 => [qad,qat,qbF,qcY,qdb,qdp,qef]
  | 11 => [qav,qbA,qcn,qcU,qdf,qdj,qej]
  | _ => [qaN,qaV,qbp,qcR,qdc,qdr,qek]
private def s120 : Rows := qcd :: s121
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v120 : Solves s120 := peel qcd s121 (by decide) (by_colors _ c131 (by decide +kernel)) v121

private def c132 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qba,qbA,qbZ,qds,qei]
  | 1 => [qaT,qbW,qcW,qdc,qdj,qeg]
  | 2 => [qam,qbn,qcR,qdb,qdr,qej]
  | 3 => [qaG,qaI,qbC,qbD,qbF,qcV,qdh,qeq]
  | 4 => [qaa,qae,qbM,qcg,qde,qdq,qeo]
  | 5 => [qaq,qcT,qdg,qdk,qen]
  | 6 => [qaw,qaJ,qby,qcS,qdm,qep]
  | 7 => [qad,qat,qdi,qdp,qem]
  | 8 => [qah,qav,qaW,qcZ,qdd,qdo,qef]
  | 9 => [qac,qaC,qcd,qcY,qdl,qdR,qek]
  | 10 => [qab,qcm,qcX,qdf,qdn,qeh]
  | 11 => [qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdT,qdW,qdX,qdZ,qea,qeb,qec,qed]
  | _ => [qal,qaO,qbH,qcU,qda,qel]
private def s119 : Rows := qcm :: s120
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v119 : Solves s119 := peel qcm s120 (by decide) (by_colors _ c132 (by decide +kernel)) v120

private def c133 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qaw,qba,qcZ,qdm,qep]
  | 1 => [qad,qal,qbW,qcR,qdn,qem]
  | 2 => [qaC,qcS,qdd,qdr,qeh]
  | 3 => [qav,qaT,qaW,qby,qcU,qdf,qeq]
  | 4 => [qaN,qaV,qbp,qcm,qdc,qdo,qef]
  | 5 => [qbH,qcd,qcs,qcW,qdb,qdl,qei]
  | 6 => [qaG,qaI,qbC,qbD,qcT,qdh,qdR,qej]
  | 7 => [qds,qdt,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdI,qdK,qdL,qdN,qdO,qdQ,qdT,qdW,qdX,qdY,qea,qeb,qed,qee]
  | 8 => [qab,qbz,qbJ,qcY,qdg,qek]
  | 9 => [qac,qbP,qcV,qda,qdq,qel]
  | 10 => [qah,qbn,qdk,qdu,qdG,qen]
  | 11 => [qaq,qaO,qcX,qdi,qdj,qeg]
  | _ => [qaa,qae,qck,qde,qdp,qeo]
private def s118 : Rows := qbP :: s119
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v118 : Solves s118 := peel qbP s119 (by decide) (by_colors _ c133 (by decide +kernel)) v119

private def c134 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qbn,qcW,qde,qen]
  | 1 => [qah,qaG,qaW,qcR,qdi,qdm]
  | 2 => [qck,qcm,qcs,qds,qdt,qdv,qdw,qdx,qdz,qdI,qdL,qee,qek]
  | 3 => [qba,qbH,qcX,qdb,qdl,qei]
  | 4 => [qad,qbW,qcd,qcg,qcS,qdq,qep]
  | 5 => [qas,qaO,qda,qdr,qdX,qel]
  | 6 => [qdu,qdA,qdD,qdE,qdH,qdK,qdN,qdO,qdQ,qdR,qdT,qdW,qdY,qdZ,qea,qeb,qec,qed,qef]
  | 7 => [qaC,qaN,qbM,qcT,qdd,qeq]
  | 8 => [qbA,qbF,qbP,qbZ,qcn,qcV,qdj,qeg]
  | 9 => [qav,qby,qcY,qdc,qdo,qej]
  | 10 => [qaT,qbz,qcU,qdf,qdp,qeh]
  | 11 => [qab,qam,qcZ,qdg,qdn,qem]
  | _ => [qaw,qaJ,qbC,qbD,qdh,qdk,qeo]
private def s117 : Rows := qas :: s118
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v117 : Solves s117 := peel qas s118 (by decide) (by_colors _ c134 (by decide +kernel)) v118

private def c135 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qcV,qdf,qdr,qeh]
  | 1 => [qag,qbA,qbF,qbP,qcn,qcR,qdp,qep]
  | 2 => [qaq,qas,qat,qby,qcY,qdg,qeq]
  | 3 => [qaO,qbC,qbD,qcW,qdk,qdG,qej]
  | 4 => [qaT,qbY,qcU,qda,qdl,qek]
  | 5 => [qad,qba,qdi,qdn,qeg]
  | 6 => [qac,qaC,qcT,qdv,qdH,qem]
  | 7 => [qal,qaw,qck,qcs,qdd,qeo]
  | 8 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdI,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdZ,qea,qeb,qec,qee]
  | 9 => [qam,qaJ,qbH,qcS,qdh,qdj,qei]
  | 10 => [qah,qaG,qaW,qcZ,qdb,qdm,qef]
  | 11 => [qab,qaN,qaV,qcX,qdc,qdo,qen]
  | _ => [qaa,qae,qbM,qde,qdq,qel]
private def s116 : Rows := qbY :: s117
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v116 : Solves s116 := peel qbY s117 (by decide) (by_colors _ c135 (by decide +kernel)) v117

private def c136 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcy,qcT,qdb,qdp,qej]
  | 1 => [qah,qaW,qbC,qcW,qdg,qdk,qef]
  | 2 => [qac,qbp,qbH,qdc,qek]
  | 3 => [qbn,qbz,qbJ,qdf,qdl,qeo]
  | 4 => [qaw,qaJ,qaT,qcS,qdd,qdj,qen]
  | 5 => [qaN,qbA,qbZ,qde,qdo,qei]
  | 6 => [qad,qaG,qbF,qcY,qda,qdn,qeg]
  | 7 => [qaa,qae,qcX,qdr,qem]
  | 8 => [qaq,qas,qat,qbW,qcR,qdq,qep]
  | 9 => [qab,qav,qaI,qaO,qbY,qcV,qeq]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdY,qdZ,qea,qeb,qed]
  | 11 => [qal,qaC,qcZ,qdh,qdm,qeh]
  | _ => [qag,qam,qaV,qcU,qdi,qel]
private def s115 : Rows := qcy :: s116
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v115 : Solves s115 := peel qcy s116 (by decide) (by_colors _ c136 (by decide +kernel)) v116

private def c139 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaN,qby,qbD,qcX,qde,qdo,qeh]
  | 1 => [qal,qas,qaI,qdh,qdr,qef]
  | 2 => [qaa,qaG,qck,qcs,qcU,qeq]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdy,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdN,qdO,qdQ,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 4 => [qbH,qbJ,qcd,qcW,qdc,qdq,qei]
  | 5 => [qac,qam,qcZ,qdg,qdn,qem]
  | 6 => [qbM,qbP,qcy,qcS,qdd,qdp,qej]
  | 7 => [qaC,qbA,qcY,qdb,qek]
  | 8 => [qab,qaT,qbW,qcg,qdx,qdT,qeg]
  | 9 => [qag,qaV,qbC,qcR,qdf,qdl,qel]
  | 10 => [qaq,qbz,qbY,qcm,qcT,qdj,qep]
  | 11 => [qah,qav,qba,qdi,qdm,qeo]
  | _ => [qbq,qcV,qda,qdk,qen]
private def s138 : Rows := [qaa,qab,qac,qag,qah,qal,qam,qaq,qas,qav,qaC,qaG,qaI,qaN,qaT,qaV,qba,qbq,qby,qbz,qbA,qbC,qbD,qbH,qbJ,qbM,qbP,qbW,qbY,qcd,qcg,qck,qcm,qcs,qcy,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdN,qdO,qdQ,qdT,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v138 : Solves s138 := (by_colors _ c139 (by decide +kernel))

private def c140 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdx,qdC,qdE,qdH,qdK,qdN,qdO,qdQ,qdT,qdZ,qeb,qed,qee]
  | 1 => [qac,qby,qdy,qdA,qdD,qdI,qdX,qem]
  | 2 => [qaq,qcX,qda,qdk,qen]
  | 3 => [qbq,qbO,qcR,qde,qeq]
  | 4 => [qaa,qaG,qck,qdd,qdn,qeo]
  | 5 => [qaC,qaN,qcd,qcT,qdm,qek]
  | 6 => [qah,qba,qdi,qdW,qea,qeg]
  | 7 => [qbW,qcS,qdc,qdo,qei]
  | 8 => [qbA,qcV,qdb,qdq,qel]
  | 9 => [qav,qbH,qcs,qcU,qdf,qdj,qeh]
  | 10 => [qag,qam,qcY,qdg,qdr,qef]
  | 11 => [qaT,qaV,qbC,qbD,qcW,qdl,qep]
  | _ => [qab,qcZ,qdh,qdp,qej]
private def s137 : Rows := qbO :: s138
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v137 : Solves s137 := peel qbO s138 (by decide) (by_colors _ c140 (by decide +kernel)) v138

private def s114 : Rows := qbq :: s115
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v114 : Solves s114 := peel qbq s115 (by decide) (redraw _ _ v137 (by decide +kernel)) v115

private def c143 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdt,qdu,qdv,qdx,qdy,qdA,qdC,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdY,qec,qed,qee]
  | 1 => [qal,qas,qcR,qdi,qdl,qem]
  | 2 => [qad,qav,qaI,qbY,qcY,qdn,qep]
  | 3 => [qbM,qbO,qcg,qcy,qdd,qdw,qdz,qej]
  | 4 => [qaC,qaO,qcZ,qdb,qdo,qei]
  | 5 => [qag,qba,qcU,qdc,qdr,qel]
  | 6 => [qaq,qck,qcT,qdg,qdj,qeg]
  | 7 => [qaw,qaJ,qaT,qcS,qda,qdm,qen]
  | 8 => [qac,qbK,qcW,qdh,qdp,qef]
  | 9 => [qbn,qbq,qby,qcV,qdk,qek]
  | 10 => [qaG,qaN,qaV,qbC,qbD,qds,qea,qeh]
  | 11 => [qaa,qae,qbW,qdf,qdq,qeo]
  | _ => [qab,qam,qbz,qcm,qcX,qde,qeq]
private def s142 : Rows := [qaa,qab,qac,qad,qae,qag,qal,qam,qaq,qas,qav,qaw,qaC,qaG,qaI,qaJ,qaN,qaO,qaT,qaV,qba,qbn,qbq,qby,qbz,qbC,qbD,qbK,qbM,qbO,qbW,qbY,qcg,qck,qcm,qcy,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdY,qea,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v142 : Solves s142 := (by_colors _ c143 (by decide +kernel))

private def c144 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qam,qcX,qde,qdk,qen]
  | 1 => [qag,qba,qcy,qcU,qdc,qeq]
  | 2 => [qbp,qcW,qdi,qdl,qej]
  | 3 => [qdt,qdv,qdx,qdz,qdH,qdI,qdL,qdN,qdO,qdR,qdT,qea,qec,qeg]
  | 4 => [qby,qcS,qdg,qdm,qek]
  | 5 => [qad,qbz,qcV,qdf,qdj]
  | 6 => [qaw,qaJ,qaT,qcZ,qdW,qdX,qdY,qei]
  | 7 => [qaO,qbW,qds,qdu,qdw,qdA,qdC,qdE,qdG,qed,qef]
  | 8 => [qaC,qck,qdb,qdo,qeo]
  | 9 => [qal,qbK,qcR,qdd,qdp,qem]
  | 10 => [qbM,qbO,qcg,qcY,qda,qdn,qeh]
  | 11 => [qaG,qbC,qbD,qcT,qdq,qep]
  | _ => [qaa,qaq,qdh,qdr,qee,qel]
private def s141 : Rows := qbp :: s142
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v141 : Solves s141 := peel qbp s142 (by decide) (by_colors _ c144 (by decide +kernel)) v142

private def s113 : Rows := qbK :: s114
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v113 : Solves s113 := peel qbK s114 (by decide) (redraw _ _ v141 (by decide +kernel)) v114

private def c148 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbA,qbP,qbZ,qcn,qcS,qda,qdn,qei]
  | 1 => [qad,qbW,qcd,qcg,qdq,qeg]
  | 2 => [qab,qaG,qaI,qcY,qde,qdr,qeh]
  | 3 => [qag,qbn,qby,qdc,qdo,qeo]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdZ,qeb,qec,qed,qee]
  | 5 => [qaa,qbH,qcs,qcX,qdd,qek]
  | 6 => [qaO,qaW,qbq,qcR,qdf,qdk,qen]
  | 7 => [qav,qbM,qdh,qdl,qej]
  | 8 => [qaq,qat,qaN,qcZ,qdj,qel]
  | 9 => [qam,qaT,qaV,qcU,qdi,qdp,qef]
  | 10 => [qaw,qba,qcy,qcV,qdb,qeq]
  | 11 => [qal,qaC,qck,qcT,qdm,qep]
  | _ => [qah,qbE,qcW,qdg,qem]
private def s147 : Rows := [qaa,qab,qad,qag,qah,qal,qam,qaq,qat,qav,qaw,qaC,qaG,qaI,qaN,qaO,qaT,qaV,qaW,qba,qbn,qbq,qby,qbA,qbE,qbH,qbM,qbP,qbW,qbZ,qcd,qcg,qck,qcn,qcs,qcy,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdZ,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v147 : Solves s147 := (by_colors _ c148 (by decide +kernel))

private def c149 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qaJ,qcZ,qdq,qee,qeg]
  | 1 => [qdt,qdu,qdv,qdx,qdz,qdA,qdD,qdE,qdG,qdI,qdK,qdO,qdQ,qdR,qdT,qdW,qeb,qec,qed]
  | 2 => [qaO,qbE,qcW,qdg,qdn,qef]
  | 3 => [qaq,qaN,qdi,qdl,qeo]
  | 4 => [qal,qck,qcn,qcU,qda,qdp,qej]
  | 5 => [qad,qaC,qcY,qdf,qdk,qen]
  | 6 => [qag,qaV,qdc,qdr,qdZ,qei]
  | 7 => [qah,qbM,qcX,qdb,qdj,qem]
  | 8 => [qby,qcd,qcy,qds,qdw,qdX,qeh]
  | 9 => [qav,qaT,qaW,qcs,qcR,qdd,qeq]
  | 10 => [qba,qbA,qcS,qde,qdC,qel]
  | 11 => [qbn,qbH,qcT,qdo,qep]
  | _ => [qaa,qbW,qcV,qdh,qdm,qek]
private def s146 : Rows := qaJ :: s147
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v146 : Solves s146 := peel qaJ s147 (by decide) (by_colors _ c149 (by decide +kernel)) v147

private def c150 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qbK,qcR,qdb,qeq]
  | 1 => [qab,qaN,qaV,qcZ,qdf,qdl]
  | 2 => [qba,qbE,qcT,qdp,qep]
  | 3 => [qad,qag,qbW,qdh,qdj,qeo]
  | 4 => [qaw,qaJ,qbq,qcS,qda,qdr,qej]
  | 5 => [qaa,qaq,qcY,qdg,qen]
  | 6 => [qaG,qaI,qaT,qcg,qdv,qdw,qdz,qdN,qef]
  | 7 => [qam,qav,qcV,qdi,qdq,qei]
  | 8 => [qaC,qdo,qdE,qdG,qdH,qec,qem]
  | 9 => [qal,qck,qcX,qde,qdm,qeh]
  | 10 => [qds,qdt,qdu,qdx,qdA,qdC,qdI,qdK,qdL,qdO,qdQ,qdR,qdT,qdW,qdX,qed,qee,qek]
  | 11 => [qbM,qcy,qcU,qdc,qdk,qel]
  | _ => [qaO,qby,qcW,qdd,qdn,qeg]
private def s145 : Rows := qbK :: s146
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v145 : Solves s145 := peel qbK s146 (by decide) (by_colors _ c150 (by decide +kernel)) v146

private def s112 : Rows := qbE :: s113
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v112 : Solves s112 := peel qbE s113 (by decide) (redraw _ _ v145 (by decide +kernel)) v113

private def c151 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qae,qaG,qcZ,qdn,qep]
  | 1 => [qaq,qas,qat,qby,qdh,qdp,qeo]
  | 2 => [qaO,qaW,qbM,qdd,qdk,qel]
  | 3 => [qad,qag,qaV,qbJ,qcR,qdg,qek]
  | 4 => [qac,qaC,qcT,qdf,qdr,qem]
  | 5 => [qcI,qcS,qdc,qdo,qef]
  | 6 => [qaw,qbz,qbO,qcY,qde,qdj,qei]
  | 7 => [qav,qbA,qbP,qds,qdw,qdK,qdZ,qej]
  | 8 => [qdt,qdu,qdv,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdY,qeb,qec]
  | 9 => [qam,qaJ,qcV,qdi,qdq,qeg]
  | 10 => [qal,qaI,qaT,qcU,qda,qdl,qen]
  | 11 => [qba,qbH,qcX,qdb,qdm,qeh]
  | _ => [qab,qah,qaN,qbK,qcW,qeq]
private def s111 : Rows := qcI :: s112
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v111 : Solves s111 := peel qcI s112 (by decide) (by_colors _ c151 (by decide +kernel)) v112

private def c152 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qaG,qck,qcS,qdd,qdy,qef]
  | 1 => [qab,qav,qcY,qdi,qdl,qej]
  | 2 => [qal,qaI,qby,qcT,qde,qdm,qem]
  | 3 => [qbT,qcX,qdh,qdk,qeh]
  | 4 => [qbn,qbp,qbA,qcW,qdj,qep]
  | 5 => [qac,qaO,qaW,qcn,qcR,qdg,qdo]
  | 6 => [qam,qbz,qbY,qcm,qcV,qda,qeq]
  | 7 => [qad,qaC,qcZ,qdq,qeg]
  | 8 => [qdu,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdR,qdT,qdW,qdX,qdY,qdZ,qee,qei]
  | 9 => [qaN,qaV,qbW,qds,qdt,qdv,qdw,qdx,qdz,qdQ,qed,qek]
  | 10 => [qag,qba,qcU,qdc,qdp,qen]
  | 11 => [qaw,qaJ,qbq,qbZ,qdb,qdn,qeo]
  | _ => [qaa,qae,qaT,qdf,qdr,qel]
private def s110 : Rows := qbT :: s111
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v110 : Solves s110 := peel qbT s111 (by decide) (by_colors _ c152 (by decide +kernel)) v111

private def c153 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qbM,qbT,qcg,qcS,qda,qeq]
  | 1 => [qaN,qbW,qcT,qdd,qdn,qek]
  | 2 => [qah,qal,qaW,qcU,qdg,qdj,qen]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdE,qdG,qdH,qdI,qdK,qdN,qdO,qdQ,qdT,qea,qeb,qec,qed,qee]
  | 4 => [qbn,qbp,qbq,qcI,qde,qdo,qeo]
  | 5 => [qad,qba,qcX,qdb,qdr,qej]
  | 6 => [qav,qaI,qbC,qcV,qdl,qdD,qem]
  | 7 => [qaT,qbB,qdf,qdp,qei]
  | 8 => [qaq,qat,qcZ,qdh,qdk,qel]
  | 9 => [qam,qaJ,qck,qcs,qcR,qdm,qep]
  | 10 => [qag,qas,qaw,qaV,qdC,qdL,qdW,qef]
  | 11 => [qab,qaG,qbH,qcY,qdc,qdR,qeg]
  | _ => [qac,qaC,qcW,qdi,qdq,qeh]
private def s109 : Rows := qbB :: s110
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v109 : Solves s109 := peel qbB s110 (by decide) (by_colors _ c153 (by decide +kernel)) v110

private def c154 (i : Fin 13) : Rows := match i.val with
  | 0 => [qck,qcI,qcV,qdc,qdj,qeg]
  | 1 => [qbd,qcU,qdi,qdp,qej]
  | 2 => [qac,qah,qdr,qdW,qdX,qee,qel]
  | 3 => [qbW,qbY,qcd,qcg,qdd,qdl,qeo]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdE,qdI,qdL,qdN,qdO,qdT,qdY,qdZ,qea,qeb,qec,qed]
  | 5 => [qbn,qby,qdn,qdA,qdC,qdD,qek]
  | 6 => [qab,qbz,qbJ,qcX,qdh,qdo,qeh]
  | 7 => [qaq,qaw,qcZ,qdk,qep]
  | 8 => [qaG,qbC,qbD,qbE,qbF,qcY,qde,qeq]
  | 9 => [qbH,qbK,qbT,qcs,qcS,qdg,qdK,qef]
  | 10 => [qad,qaC,qcW,qdb,qdq,qen]
  | 11 => [qav,qaT,qbM,qcT,qda,qei]
  | _ => [qag,qbA,qbZ,qcR,qdf,qdm,qem]
private def s108 : Rows := qbd :: s109
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v108 : Solves s108 := peel qbd s109 (by decide) (by_colors _ c154 (by decide +kernel)) v109

private def c155 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qba,qbH,qcS,qdp,qep]
  | 1 => [qaF,qcU,qdf,qdq,qen]
  | 2 => [qaO,qby,qcX,qdb,qdo,qej]
  | 3 => [qck,qcm,qcn,qcs,qcy,qdg,qdm,qeo]
  | 4 => [qam,qbn,qcV,qdi,qdj,qeg]
  | 5 => [qbC,qbD,qbE,qbT,qcI,qdc,qeq]
  | 6 => [qac,qaT,qcZ,qdW,qdX,qdZ,qed,qek]
  | 7 => [qaq,qbW,qcT,qdh,qdk,qef]
  | 8 => [qbM,qbO,qbP,qcg,qdt,qdA,qdO,qdT,qec,qei]
  | 9 => [qaG,qaN,qcR,qdd,qdr,qeh]
  | 10 => [qds,qdu,qdv,qdw,qdx,qdy,qdz,qdE,qdG,qdH,qdI,qdN,qdQ,qdR,qdY,qea,qeb,qee]
  | 11 => [qal,qbA,qbF,qcY,qda,qdn,qel]
  | _ => [qab,qbz,qcW,qde,qdl,qem]
private def s107 : Rows := qaF :: s108
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v107 : Solves s107 := peel qaF s108 (by decide) (by_colors _ c155 (by decide +kernel)) v108

private def c156 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaI,qbA,qbF,qda,qdn,qeo]
  | 1 => [qaa,qcZ,qdg,qdm,qek]
  | 2 => [qah,qal,qbn,qcR,qdi,qeq]
  | 3 => [qam,qby,qcX,qdd,qdk,qem]
  | 4 => [qav,qbC,qbD,qde,qdo,qeh]
  | 5 => [qcu,qcU,qdf,qdl,qef]
  | 6 => [qaq,qbW,qcT,qdh,qdj,qeg]
  | 7 => [qab,qaJ,qbP,qbZ,qcg,qcV,qdq,qep]
  | 8 => [qad,qae,qat,qcY,qdp,qen]
  | 9 => [qaC,qaO,qbM,qcS,qdu,qei]
  | 10 => [qac,qba,qdc,qdv,qdD,qdZ,qel]
  | 11 => [qds,qdt,qdw,qdx,qdy,qdz,qdA,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdR,qdW,qdX,qea,qec,qed]
  | _ => [qaw,qbq,qcW,qdb,qdr,qej]
private def s106 : Rows := qcu :: s107
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v106 : Solves s106 := peel qcu s107 (by decide) (by_colors _ c156 (by decide +kernel)) v107

private def c157 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qas,qby,qcY,qdp,qeh]
  | 1 => [qad,qaC,qdi,qdq,qeg]
  | 2 => [qag,qaV,qcj,qcR,qdm,qep]
  | 3 => [qbz,qbE,qbJ,qcm,qdg,qdl,qeo]
  | 4 => [qah,qbn,qbp,qcZ,qdf,qef]
  | 5 => [qav,qba,qcU,qde,qeq]
  | 6 => [qaO,qbC,qbD,qdb,qdu,qdG,qej]
  | 7 => [qab,qaT,qaW,qcs,qcX,qdk,qek]
  | 8 => [qac,qae,qcW,qdh,qdn,qen]
  | 9 => [qaN,qbH,qcu,qcT,qda,qdo,qei]
  | 10 => [qds,qdt,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdI,qdK,qdO,qdQ,qdR,qdT,qdW,qdX,qdY,qea,qeb,qee]
  | 11 => [qaa,qcV,qdd,qdr,qem]
  | _ => [qaq,qck,qcS,qdc,qdj,qel]
private def s105 : Rows := qcj :: s106
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v105 : Solves s105 := peel qcj s106 (by decide) (by_colors _ c157 (by decide +kernel)) v106

private def c158 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qba,qde,qdk,qen]
  | 1 => [qam,qaN,qbC,qbD,qdp,qeo]
  | 2 => [qbn,qby,qcV,qdo,qeg]
  | 3 => [qad,qbz,qbO,qcY,qdg,qeq]
  | 4 => [qag,qbM,qcg,qcT,qda,qdq,qei]
  | 5 => [qcv,qcS,qdf,qdm,qef]
  | 6 => [qaG,qaI,qaJ,qcU,qdi,qdj,qem]
  | 7 => [qac,qae,qas,qbE,qcX,qep]
  | 8 => [qav,qbp,qbY,qcR,qdc,qdn,qek]
  | 9 => [qab,qbW,qcW,qdb,qdl,qej]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdW,qdX,qdY,qec,qed]
  | 11 => [qal,qaC,qdd,qdr,qea,qeh]
  | _ => [qaa,qaq,qcZ,qdh,qel]
private def s104 : Rows := qcv :: s105
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v104 : Solves s104 := peel qcv s105 (by decide) (by_colors _ c158 (by decide +kernel)) v105

private def c159 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qaC,qcT,qdh,qdo,qen]
  | 1 => [qah,qbn,qdi,qdj,qeg]
  | 2 => [qad,qag,qaV,qbF,qdz,qdC,qdE,qef]
  | 3 => [qaa,qae,qcX,qde,qdr,qem]
  | 4 => [qaw,qaT,qcs,qcS,qdm,qep]
  | 5 => [qam,qaN,qbC,qbD,qcV,qdg,qeq]
  | 6 => [qci,qcY,qdd,qdl,qej]
  | 7 => [qbA,qbK,qcn,qcv,qcR,qdf,qdk,qei]
  | 8 => [qaq,qat,qby,qdb,qdq,qeo]
  | 9 => [qab,qck,qcW,qdc,qdn,qel]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdA,qdD,qdH,qdI,qdL,qdO,qdQ,qdR,qdT,qdW,qdX,qdZ,qea,qeb,qee]
  | 11 => [qaO,qaW,qbq,qcZ,qda,qek]
  | _ => [qba,qbH,qcU,qdp,qeh]
private def s103 : Rows := qci :: s104
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v103 : Solves s103 := peel qci s104 (by decide) (by_colors _ c159 (by decide +kernel)) v104

private def c160 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qav,qbH,qcs,qdj,qeo]
  | 1 => [qaO,qdu,qdw,qdA,qdC,qdE,qdG,qdI,qdN,qdR,qdW,qec,qed,qef]
  | 2 => [qag,qba,qcU,qdg,qeq]
  | 3 => [qbn,qcT,qdi,qdn,qeg]
  | 4 => [qaT,qaV,qaW,qcR,qdf,qdp,qen]
  | 5 => [qaN,qbM,qcg,qcV,qda,qdl,qei]
  | 6 => [qah,qbW,qcS,qdh,qdQ,qek]
  | 7 => [qaq,qcY,qdc,qdk,qel]
  | 8 => [qds,qdt,qdv,qdD,qdH,qdK,qdL,qdO,qdT,qee]
  | 9 => [qaG,qaI,qaJ,qcZ,qdd,qdq,qej]
  | 10 => [qaC,qck,qcW,qdb,qdm,qeh]
  | 11 => [qal,qaw,qde,qdr,qeb,qem]
  | _ => [qbG,qcX,qdo,qep]
private def s102 : Rows := qbG :: s103
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v102 : Solves s102 := peel qbG s103 (by decide) (by_colors _ c160 (by decide +kernel)) v103

private def c161 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qaI,qbH,qcT,qdj,qep]
  | 1 => [qal,qas,qbO,qcR,qdp,qeh]
  | 2 => [qaq,qbz,qcX,qdc,qdq,qef]
  | 3 => [qcL,qds,qdt,qdA,qdC,qdE,qdG]
  | 4 => [qag,qaV,qbJ,qda,qdl,qeo]
  | 5 => [qac,qdf,qdH,qdN,qec,qej]
  | 6 => [qaN,qcZ,qde,qdo,qei]
  | 7 => [qam,qaC,qcU,qdb,qdr,qem]
  | 8 => [qah,qaG,qby,qcS,qdh,qeq]
  | 9 => [qab,qaT,qcW,qdg,qdk,qen]
  | 10 => [qdu,qdv,qdw,qdx,qdy,qdD,qdI,qdK,qdO,qdQ,qdT,qdW,qdX,qdY,qeb,qek]
  | 11 => [qaa,qbM,qcY,qdd,qdn,qel]
  | _ => [qba,qcV,qdi,qdm,qeg]
private def s101 : Rows := qcL :: s102
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v101 : Solves s101 := peel qcL s102 (by decide) (by_colors _ c161 (by decide +kernel)) v102

private def c162 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qbM,qcR,qdl,qep]
  | 1 => [qag,qaw,qba,qcZ,qdd,qeq]
  | 2 => [qaO,qbH,qcS,qdf,qdp,qef]
  | 3 => [qcK,qcW,qdc,qdn]
  | 4 => [qab,qbA,qbK,qds,qdu,qdO,qek]
  | 5 => [qam,qaJ,qbP,qcV,qdb,qdj,qem]
  | 6 => [qal,qdt,qdv,qdw,qdx,qdz,qdI,qdW,qej]
  | 7 => [qad,qcX,qda,qdo,qeg]
  | 8 => [qaC,qcU,qdh,qdr,qeh]
  | 9 => [qah,qat,qaW,qby,qdg,qdk,qeo]
  | 10 => [qdA,qdC,qdD,qdE,qdG,qdH,qdL,qdN,qdR,qdT,qdX,qdZ,qeb,qec,qei]
  | 11 => [qaa,qaG,qcY,qde,qdm,qen]
  | _ => [qaq,qcT,qdi,qdq,qel]
private def s100 : Rows := qcK :: s101
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v100 : Solves s100 := peel qcK s101 (by decide) (by_colors _ c162 (by decide +kernel)) v101

private def c163 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbW,qcY,qdb,qdn,qei]
  | 1 => [qbV,qcR,qdh,qdp,qeg]
  | 2 => [qag,qck,qcX,qdf,qdm,qef]
  | 3 => [qaa,qbn,qdi,qdo,qeo]
  | 4 => [qal,qaO,qcV,qda,qdr,qel]
  | 5 => [qab,qaG,qcS,qde,qdl,qen]
  | 6 => [qba,qcZ,qdd,qdk,qeh]
  | 7 => [qaC,qdu,qdv,qdy,qdO,qdR,qdW,qdY,qee,qek]
  | 8 => [qdw,qdx,qdC,qdG,qdI,qdK,qdL,qdN,qdQ,qdT,qdX,qed]
  | 9 => [qac,qby,qcT,qdg,qdq,qej]
  | 10 => [qaw,qbz,qds,qdt,qdA,qdE,qem]
  | 11 => [qav,qaI,qaT,qbY,qcU,qdc,qeq]
  | _ => [qaN,qaV,qbp,qcm,qcW,qdj,qep]
private def s99 : Rows := qbV :: s100
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v99 : Solves s99 := peel qbV s100 (by decide) (by_colors _ c163 (by decide +kernel)) v100

private def c164 (i : Fin 13) : Rows := match i.val with
  | 0 => [qba,qcU,qdg,qdk,qeh]
  | 1 => [qbA,qbZ,qcR,qdf,qdn,qem]
  | 2 => [qds,qdt,qdw,qdx,qdA,qdD,qdH,qdI,qdK,qdL,qdN,qdQ,qdR,qdT,qdW,qdZ,qed,qee]
  | 3 => [qaa,qcW,qdh,qdr,qel]
  | 4 => [qaO,qaW,qcn,qcX,qda,qeq]
  | 5 => [qaC,qck,qdl,qdv,qdz,qeg]
  | 6 => [qad,qaG,qcS,qdi,qdq,qej]
  | 7 => [qab,qah,qbW,qcY,qdb,qek]
  | 8 => [qbU,qcT,qdp,qep]
  | 9 => [qbn,qbq,qcZ,qde,qdo,qef]
  | 10 => [qaw,qby,qdu,qdE,qdO,qdX,qei]
  | 11 => [qav,qaT,qdc,qdm,qeo]
  | _ => [qam,qaJ,qaN,qcV,qdd,qdj,qen]
private def s98 : Rows := qbU :: s99
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v98 : Solves s98 := peel qbU s99 (by decide) (by_colors _ c164 (by decide +kernel)) v99

theorem done2 : Solves s98 := v98

/- Template 3. Distinguished triples 078 468 367 345 012. -/
private def c178 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qcc,qcT,qdb,qdm,qem]
  | 1 => [qaw,qaZ,qbz,qbE,qcV,qda,qeq]
  | 2 => [qag,qaG,qaH,qbC,qcY,qdl,qep]
  | 3 => [qau,qaO,qaW,qcU,qdi,qdk,qek]
  | 4 => [qab,qal,qaI,qbb,qbO,qdn,qeh]
  | 5 => [qaT,qaV,qbA,qbF,qcW,qdg,qef]
  | 6 => [qah,qav,qcR,qdd,qdq,qen]
  | 7 => [qaf,qbn,qbq,qcZ,qdo,qeg]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdU,qdW,qdY,qdZ,qea,qec]
  | 9 => [qac,qam,qbc,qbP,qde,qdj,qeo]
  | 10 => [qaa,qai,qbM,qcX,qdh,qei]
  | 11 => [qad,qcl,qcS,qdf,qdp,qej]
  | _ => [qaq,qar,qaN,qdc,qdr,qel]
private def s177 : Rows := [qaa,qab,qac,qad,qaf,qag,qah,qai,qak,qal,qam,qaq,qar,qau,qav,qaw,qaG,qaH,qaI,qaN,qaO,qaT,qaV,qaW,qaZ,qbb,qbc,qbn,qbq,qbz,qbA,qbC,qbE,qbF,qbM,qbO,qbP,qcc,qcl,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdU,qdW,qdY,qdZ,qea,qec,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v177 : Solves s177 := (by_colors _ c178 (by decide +kernel))

private def c179 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qbM,qcR,qdc,qdk,qej]
  | 1 => [qah,qal,qcl,qcX,qdd,qeq]
  | 2 => [qab,qaN,qcc,qcW,qdl,qep]
  | 3 => [qag,qaV,qcT,qdf,qdr,qei]
  | 4 => [qad,qaZ,qbb,qds,qdz,qdA,qdI,qdW,qef]
  | 5 => [qac,qaJ,qcV,qda,qdq,qen]
  | 6 => [qaf,qar,qcS,qdh,qdp,qeh]
  | 7 => [qdt,qdu,qdv,qdw,qdx,qdy,qdB,qdC,qdD,qdE,qdF,qdG,qdK,qdQ,qdR,qdT,qdU,qdY,qea,qec]
  | 8 => [qaO,qbz,qbE,qbO,qdg,qdn,qeo]
  | 9 => [qav,qbC,qbF,qcY,qde,qdj,qek]
  | 10 => [qaq,qau,qbA,qdJ,qdO,qdZ,qeg]
  | 11 => [qaa,qai,qcU,qdi,qdo,qem]
  | _ => [qak,qaT,qaW,qcZ,qdb,qdm,qel]
private def s176 : Rows := qaJ :: s177
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v176 : Solves s176 := peel qaJ s177 (by decide) (by_colors _ c179 (by decide +kernel)) v177

private def c180 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qcW,qdi,qdl,qef]
  | 1 => [qac,qaT,qaW,qcZ,qda,qdp,qek]
  | 2 => [qal,qcl,qcX,qdm,qeh]
  | 3 => [qad,qak,qbq,qcV,qdk,qep]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdH,qdI,qdJ,qdL,qdO,qdQ,qdR,qdU,qdW,qdZ,qea,qec]
  | 5 => [qaf,qaw,qaZ,qbb,qdd,qdr,qeo]
  | 6 => [qce,qcR,qdc,qdo,qem]
  | 7 => [qam,qaJ,qbc,qbP,qcS,qde,qdj,qei]
  | 8 => [qaO,qbC,qdf,qdG,qdN,qej]
  | 9 => [qaq,qar,qcT,qdb,qdq,qel]
  | 10 => [qau,qaH,qbA,qbF,qcY,qdn,qdT,qeg]
  | 11 => [qab,qah,qaN,qbM,qdg,qeq]
  | _ => [qaa,qaG,qcU,qdh,qen]
private def s175 : Rows := qce :: s176
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v175 : Solves s175 := peel qce s176 (by decide) (by_colors _ c180 (by decide +kernel)) v176

private def c181 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qcc,qce,qdh,qdm,qeh]
  | 1 => [qae,qaT,qcW,qep]
  | 2 => [qau,qbC,qcY,qdc,qdo,qeg]
  | 3 => [qag,qaw,qcl,qcU,qek]
  | 4 => [qaG,qaH,qaO,qcZ,qdb,qdn,qei]
  | 5 => [qaq,qbz,qcR,qdg,qdl,qem]
  | 6 => [qaf,qbM,qbP,qcS,qdd,qdq,qel]
  | 7 => [qaN,qaV,qbA,qdf,qdp,qdN,qef]
  | 8 => [qah,qav,qaI,qaW,qdi,qdj,qeo]
  | 9 => [qal,qbn,qbO,qcT,qde,qeq]
  | 10 => [qaZ,qbb,qcX,qda,qdr,qej]
  | 11 => [qam,qaJ,qbc,qcV,qdk,qdC,qen]
  | _ => [qds,qdt,qdu,qdv,qdw,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdJ,qdK,qdL,qdO,qdQ,qdR,qdT,qdU,qdW,qdY,qdZ,qea,qec]
private def s174 : Rows := qae :: s175
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v174 : Solves s174 := peel qae s175 (by decide) (by_colors _ c181 (by decide +kernel)) v175

private def c182 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcc,qce,qcU,qdc,qdo,qem]
  | 1 => [qcy,qcS,qdd,qdn,qeh]
  | 2 => [qaq,qaw,qcY,qdk,qep]
  | 3 => [qal,qau,qaO,qde,qdr,qei]
  | 4 => [qab,qaN,qaV,qcZ,qdl,qdZ,qel]
  | 5 => [qbn,qbq,qcW,qdb,qdj,qej]
  | 6 => [qad,qbF,qcV,qdh,qdp,qeg]
  | 7 => [qav,qaI,qaT,qbA,qda,qdm,qeo]
  | 8 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdQ,qdT,qdW,qdY,qea]
  | 9 => [qac,qaf,qam,qaJ,qdi,qeq]
  | 10 => [qaa,qae,qai,qcX,qdf,qdq,qen]
  | 11 => [qah,qaW,qbz,qbE,qcR,qdg,qdJ,qek]
  | _ => [qag,qaG,qbC,qcT,qdv,qdR,qef]
private def s173 : Rows := qcy :: s174
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v173 : Solves s173 := peel qcy s174 (by decide) (by_colors _ c182 (by decide +kernel)) v174

private def c183 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcf,qcU,qdh,qdo,qeg]
  | 1 => [qag,qcl,qcy,qcX,qdd,qeq]
  | 2 => [qac,qaO,qbE,qcW,qdg,qdn,qef]
  | 3 => [qaf,qbn,qbM,qdc,qdk,qeo]
  | 4 => [qaq,qbz,qcT,qda,qdq,qel]
  | 5 => [qad,qal,qaI,qbb,qbO,qcV,qdj,qep]
  | 6 => [qaa,qae,qaZ,qde,qdp,qen]
  | 7 => [qab,qav,qcY,qdf,qdr,qeh]
  | 8 => [qak,qar,qaH,qcZ,qdb,qdl,qem]
  | 9 => [qam,qau,qbc,qcS,qdi,qdm,qej]
  | 10 => [qdA,qdB,qdC,qdE,qdF,qdG,qdH,qdI,qdK,qdO,qdQ,qdR,qdU,qec,qei]
  | 11 => [qaN,qaV,qbC,qcR,qdt,qdJ,qek]
  | _ => [qaG,qaT,qds,qdu,qdv,qdw,qdx,qdy,qdz,qdN,qdT,qdW,qdY,qea]
private def s172 : Rows := qcf :: s173
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v172 : Solves s172 := peel qcf s173 (by decide) (by_colors _ c183 (by decide +kernel)) v173

private def c184 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qbM,qbO,qcX,qda,qdm,qej]
  | 1 => [qab,qag,qcZ,qdp,qek]
  | 2 => [qaq,qar,qbz,qcT,qdh,qeq]
  | 3 => [qcl,qcy,qcV,qdg,qdl,qei]
  | 4 => [qbA,qbF,qcf,qcS,qdf,qdj,qem]
  | 5 => [qak,qbp,qdc,qdn,qeo]
  | 6 => [qam,qaJ,qbc,qbP,qcU,qde,qdk,qef]
  | 7 => [qaa,qai,qcY,qdi,qdo,qel]
  | 8 => [qaf,qaw,qaZ,qdd,qdr,qea,qeg]
  | 9 => [qau,qaT,qbC,qcW,qdb,qeh]
  | 10 => [qad,qal,qcc,qcR,qdq,qep]
  | 11 => [qds,qdt,qdv,qdx,qdz,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdJ,qdL,qdN,qdO,qdR,qdT,qdU,qdW,qdY,qdZ,qec]
  | _ => [qah,qaG,qaH,qaW,qdu,qdw,qen]
private def s171 : Rows := qbp :: s172
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v171 : Solves s171 := peel qbp s172 (by decide) (by_colors _ c184 (by decide +kernel)) v172

private def c185 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qag,qaV,qbF,qcR,qdo,qep]
  | 1 => [qak,qbn,qbA,qdb,qdn]
  | 2 => [qaf,qbz,qbE,qcY,qdf,qdp,qeh]
  | 3 => [qbM,qbO,qcy,qcX,qdd,qdl,qej]
  | 4 => [qah,qal,qcl,qcU,qdg,qeq]
  | 5 => [qdu,qdy,qdC,qdG,qdH,qdI,qdN,qdO,qdQ,qdR,qdT,qdU,qdW,qdY,qdZ,qea,qec,qef]
  | 6 => [qaq,qar,qcZ,qdc,qdq,qeg]
  | 7 => [qaN,qds,qdt,qdv,qdw,qdx,qdz,qdA,qdB,qdD,qdE,qdF,qen]
  | 8 => [qax,qaT,qcW,qdi,qei]
  | 9 => [qac,qaG,qaO,qaW,qda,qdr,qeo]
  | 10 => [qam,qbP,qcS,qde,qdm,qem]
  | 11 => [qaZ,qbb,qbc,qbC,qcV,qdj,qel]
  | _ => [qab,qcc,qcT,qdh,qdk,qek]
private def s170 : Rows := qax :: s171
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v170 : Solves s170 := peel qax s171 (by decide) (by_colors _ c185 (by decide +kernel)) v171

private def c186 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdA,qdB,qdC,qdE,qdF,qdG,qdI,qdJ,qdK,qdL,qdN,qdR,qdW,qdY,qdZ,qea,qec]
  | 1 => [qaG,qaH,qaO,qbC,qcS,qde,qeq]
  | 2 => [qaa,qax,qcY,qdO,qdT,qdU,qen]
  | 3 => [qaT,qbz,qbE,qcR,qdg,qdl,qek]
  | 4 => [qab,qaw,qaN,qaV,qcZ,qdo,qep]
  | 5 => [qat,qcX,qdb,qdr,qem]
  | 6 => [qac,qcl,qcy,qcT,qdn,qel]
  | 7 => [qak,qcc,qdh,qdk,qdQ,qei]
  | 8 => [qau,qbM,qcV,qdc,qdm,qeg]
  | 9 => [qag,qbn,qcW,qdi,qdj,qeh]
  | 10 => [qaf,qal,qaI,qbO,qdd,qdq,qeo]
  | 11 => [qaZ,qbb,qbA,qcU,qda,qdp,qej]
  | _ => [qav,qbp,qce,qdf,qef]
private def s169 : Rows := qat :: s170
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v169 : Solves s169 := peel qat s170 (by decide) (by_colors _ c186 (by decide +kernel)) v170

private def c187 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qav,qbM,qcY,qdj,qep]
  | 1 => [qad,qbq,qbF,qcV,qdf,qdk,qef]
  | 2 => [qaG,qaH,qaN,qcZ,qdc,qdZ,qej]
  | 3 => [qaa,qaT,qbC,qcW,qdg,qeq]
  | 4 => [qab,qcc,qcf,qdb,qdq,qdQ,qek]
  | 5 => [qak,qbn,qcT,qde,qdr,qeg]
  | 6 => [qaO,qaW,qbz,qcU,qda,qdo,qel]
  | 7 => [qas,qcR,qdh,qdp,qeh]
  | 8 => [qaf,qam,qaJ,qbc,qds,qdB,qdH,qen]
  | 9 => [qcl,qcy,qcX,qdl,qdL,qei]
  | 10 => [qau,qbA,qbP,qcS,qdd,qdn,qem]
  | 11 => [qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdD,qdE,qdF,qdI,qdJ,qdK,qdN,qdO,qdR,qdT,qdU,qdW,qdY,qea,qec]
  | _ => [qaw,qax,qaZ,qdi,qdm,qeo]
private def s168 : Rows := qas :: s169
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v168 : Solves s168 := peel qas s169 (by decide) (by_colors _ c187 (by decide +kernel)) v169

private def c188 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaZ,qcS,qdg,qdm,qeh]
  | 1 => [qan,qcc,qcU,qdh,qeq]
  | 2 => [qaq,qaw,qcR,qdi,qdq,qeg]
  | 3 => [qav,qaT,qaW,qcZ,qdW,qea,qec,qef]
  | 4 => [qac,qbM,qcY,qde,qdl,qel]
  | 5 => [qaN,qbA,qcV,qdf,qdp,qei]
  | 6 => [qds,qdu,qdv,qdw,qdx,qdy,qdA,qdB,qdC,qdD,qdI,qdJ,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdU,qdZ]
  | 7 => [qah,qbn,qbp,qda,qdo,qen]
  | 8 => [qbq,qbF,qcf,qdb,qdj,qeo]
  | 9 => [qau,qaO,qbC,qbE,qcW,qdn,qep]
  | 10 => [qad,qbz,qce,qdt,qdz,qdE,qdY,qem]
  | 11 => [qab,qag,qaV,qcX,qdc,qdr,qek]
  | _ => [qaG,qcl,qcT,qdd,qdk,qej]
private def s167 : Rows := qan :: s168
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v167 : Solves s167 := peel qan s168 (by decide) (by_colors _ c188 (by decide +kernel)) v168

private def c189 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qar,qas,qat,qcZ,qdg,qeq]
  | 1 => [qag,qbn,qbM,qda,qeh]
  | 2 => [qds,qdu,qdv,qdw,qdx,qdy,qdB,qdC,qdE,qdH,qdO,qdT,qdU,qdW,qel]
  | 3 => [qcc,qcT,qdb,qdo,qei]
  | 4 => [qac,qak,qaH,qcV,qdh,qdl,qen]
  | 5 => [qad,qcR,qde,qdk,qek]
  | 6 => [qab,qam,qav,qcY,qdi,qdn]
  | 7 => [qco,qcW,qdp,qej]
  | 8 => [qaw,qbC,qcS,qdf,qdq,qef]
  | 9 => [qaG,qaI,qaJ,qaT,qcU,qdj,qep]
  | 10 => [qaf,qaZ,qcX,qdc,qdm,qeg]
  | 11 => [qah,qal,qau,qdd,qdr,qeo]
  | _ => [qdt,qdz,qdA,qdD,qdF,qdG,qdI,qdJ,qdK,qdL,qdN,qea,qec,qem]
private def s166 : Rows := qco :: s167
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v166 : Solves s166 := peel qco s167 (by decide) (by_colors _ c189 (by decide +kernel)) v167

private def c190 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qbM,qcR,qdc,qdq,qei]
  | 1 => [qaN,qcZ,qde,qdm,qek]
  | 2 => [qaO,qaW,qbC,qcX,qdf,qdk]
  | 3 => [qad,qcc,qdh,qdo,qeo]
  | 4 => [qaK,qcY,qdr,qep]
  | 5 => [qbn,qcS,qdi,qdl,qej]
  | 6 => [qaT,qaV,qcT,qdd,qdp,qef]
  | 7 => [qab,qdv,qdx,qdA,qdC,qdD,qdO,qdQ,qdR,qdT,qdU,qen]
  | 8 => [qaf,qdu,qdw,qdy,qdz,qdB,qdE,qdI,qdW,qdZ,qea,qec,qem]
  | 9 => [qaq,qbz,qds,qdt,qdY,qeh]
  | 10 => [qaZ,qbA,qbF,qcV,qdg,qdj,qeg]
  | 11 => [qac,qbE,qcW,qda,qdn,qel]
  | _ => [qah,qcl,qcU,qdb,qeq]
private def s165 : Rows := qaK :: s166
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v165 : Solves s165 := peel qaK s166 (by decide) (by_colors _ c190 (by decide +kernel)) v166

theorem done3 : Solves s165 := v165

/- Template 4. Distinguished triples 137 146 036 345 012. -/
private def c218 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 1 => [qaf,qaZ,qbC,qcS,qdl,qel]
  | 2 => [qaD,qaM,qcZ,qdc,qdo,qei]
  | 3 => [qaw,qck,qcq,qcs,qcW,qda,qeq]
  | 4 => [qah,qbj,qbM,qbN,qbO,qep]
  | 5 => [qaa,qbH,qcY,qdg,qdm,qek]
  | 6 => [qay,qbz,qcT,qdf,qdq,qej]
  | 7 => [qad,qaG,qbu,qby,qbI,qdk,qeo]
  | 8 => [qak,qbA,qbF,qbZ,qcV,qdb,qem]
  | 9 => [qam,qaR,qcX,qde,qdr,qef]
  | 10 => [qaq,qat,qbW,qdh,qdj,qdP,qeg]
  | 11 => [qal,qaT,qaU,qcU,qdi,qdp,qeh]
  | _ => [qaO,qbc,qbm,qcR,qdd,qdn,qen]
private def s217 : Rows := [qaa,qad,qaf,qah,qak,qal,qam,qaq,qat,qaw,qay,qaD,qaG,qaM,qaO,qaR,qaT,qaU,qaZ,qbc,qbj,qbm,qbu,qby,qbz,qbA,qbC,qbF,qbH,qbI,qbM,qbN,qbO,qbW,qbZ,qck,qcq,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v217 : Solves s217 := (by_colors _ c218 (by decide +kernel))

private def c219 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qbC,qcY,qdo,qel]
  | 1 => [qaT,qaU,qcg,qcU,qdc,qeq]
  | 2 => [qah,qat,qcZ,qdh,qdp,qef]
  | 3 => [qaf,qaw,qaR,qbI,qdf,qeo]
  | 4 => [qam,qay,qcV,qdb,qdq,qen]
  | 5 => [qaZ,qbc,qbz,qcR,qdg,qdm,qej]
  | 6 => [qaq,qaM,qcT,qdi,qdZ,qeg]
  | 7 => [qak,qck,qcq,qcs,qcX,qdl,qep]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdO,qdP,qdR,qdT,qdU,qdV,qdY,qea,qeb]
  | 9 => [qbj,qbH,qcS,qdd,qdj,qeh]
  | 10 => [qal,qbA,qbF,qda,qdn,qem]
  | 11 => [qaO,qbm,qby,qcW,qde,qdk,qei]
  | _ => [qad,qaD,qdr,qdW,qdX,qee,qek]
private def s216 : Rows := qcg :: s217
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v216 : Solves s216 := peel qcg s217 (by decide) (by_colors _ c219 (by decide +kernel)) v217

private def c220 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaD,qbM,qdt,qdz,qec,qem]
  | 1 => [qah,qal,qay,qds,qdD,qen]
  | 2 => [qbz,qbO,qcq,qcT,qda,qdn,qel]
  | 3 => [qaq,qat,qbj,qcS,qdi,qeq]
  | 4 => [qaO,qbm,qby,qbI,qcW,qdk,qep]
  | 5 => [qdu,qdv,qdw,qdA,qdB,qdE,qdG,qdH,qdI,qdL,qdN,qdO,qdR,qdT,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qed,qee]
  | 6 => [qaf,qbW,qcg,qcY,qdb,qdl,qei]
  | 7 => [qaR,qbH,qcX,qdf,qdj,qeh]
  | 8 => [qaw,qba,qcU,qde,qdr,qeg]
  | 9 => [qbA,qbF,qbZ,qcV,qdh,qdo,qef]
  | 10 => [qaa,qaT,qcZ,qdd,qdp,qek]
  | 11 => [qaG,qbC,qcR,qdc,qdq,qej]
  | _ => [qam,qck,qcs,qdg,qdm,qeo]
private def s215 : Rows := qba :: s216
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v215 : Solves s215 := peel qba s216 (by decide) (by_colors _ c220 (by decide +kernel)) v216

private def c221 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaO,qcR,qdp,qep]
  | 1 => [qbj,qbm,qbu,qcS,qdi,qdm,qef]
  | 2 => [qaw,qaM,qaU,qcZ,qdd,qdo,qeg]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdW,qdX,qdY,qea,qec,qed,qee]
  | 4 => [qbM,qbN,qbO,qcg,qdl,qem]
  | 5 => [qaa,qbW,qcV,qdf,qdq,qei]
  | 6 => [qad,qaf,qbz,qcX,qdh,qdV,qek]
  | 7 => [qal,qay,qcY,qdc,qdr,qej]
  | 8 => [qam,qaT,qby,qcU,qdb,qel]
  | 9 => [qaG,qck,qcq,qda,qdn,qeh]
  | 10 => [qak,qba,qcT,qde,qdk,qen]
  | 11 => [qaD,qaZ,qbc,qbC,qdj,qeo]
  | _ => [qaR,qbK,qcW,qdg,qeq]
private def s214 : Rows := qbK :: s215
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v214 : Solves s214 := peel qbK s215 (by decide) (by_colors _ c221 (by decide +kernel)) v215

private def c222 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaM,qbM,qcT,qdp,qej]
  | 1 => [qaq,qaO,qbm,qcR,qdi,qdX,qeg]
  | 2 => [qaw,qaT,qaU,qcZ,qdm,qek]
  | 3 => [qaf,qbW,qcg,qcU,qdb,qdq,qeh]
  | 4 => [qad,qbj,qbu,qbz,qda,qdn,qeo]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 6 => [qaG,qck,qcq,qdc,qeq]
  | 7 => [qbA,qbF,qbZ,qcS,qdh,qdo,qef]
  | 8 => [qay,qaZ,qcV,qdr,qep]
  | 9 => [qaD,qby,qcY,qdf,qdl,qei]
  | 10 => [qah,qaR,qcW,qdg,qdj,qen]
  | 11 => [qan,qbC,qcX,qde,qem]
  | _ => [qbH,qbI,qbK,qcs,qdd,qdk,qel]
private def s213 : Rows := qan :: s214
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v213 : Solves s213 := peel qan s214 (by decide) (by_colors _ c222 (by decide +kernel)) v214

private def c223 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qbH,qbK,qcY,qdd,qeq]
  | 1 => [qaZ,qba,qbC,qcV,qdb,qeh]
  | 2 => [qaD,qbA,qbF,qcW,qda,qdF,qem]
  | 3 => [qah,qaM,qcX,qdf,qdr,qei]
  | 4 => [qaf,qaU,qcT,qdi,qdp,qek]
  | 5 => [qam,qat,qbc,qcR,qdg,qdk,qen]
  | 6 => [qak,qaO,qbN,qcS,qde,qdm,qel]
  | 7 => [qad,qaG,qaT,qcZ,qdj,qdX,qeg]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdT,qdU,qdW,qdY,qdZ,qea,qeb,qec]
  | 9 => [qay,qbM,qbO,qdh,qdl,qdR,qej]
  | 10 => [qaa,qan,qcE,qcU,qdn,qep]
  | 11 => [qaq,qbz,qdc,qdq,qef]
  | _ => [qaw,qaR,qby,qbI,qdo,qeo]
private def s212 : Rows := qcE :: s213
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v212 : Solves s212 := peel qcE s213 (by decide) (by_colors _ c223 (by decide +kernel)) v213

private def c224 (i : Fin 13) : Rows := match i.val with
  | 0 => [qck,qcq,qcW,qdg,qdj,qeh]
  | 1 => [qaG,qaM,qbz,qdd,qdl,qeo]
  | 2 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdI,qdN,qdO,qdP,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 3 => [qaW,qbM,qbN,qbO,qcg,qdm,qep]
  | 4 => [qad,qbj,qbu,qcS,qda,qdn,qen]
  | 5 => [qaq,qbW,qbZ,qcE,qcR,qeg]
  | 6 => [qak,qaw,qba,qcU,qdi,qdk,qej]
  | 7 => [qaR,qby,qbI,qcX,qdc,qdL,qek]
  | 8 => [qaf,qal,qcZ,qdh,qdp,qei]
  | 9 => [qaD,qbA,qbF,qdf,qdq,qdU,qef]
  | 10 => [qay,qbH,qcT,qdb,qdo,qem]
  | 11 => [qaa,qaZ,qbC,qcV,qeq]
  | _ => [qam,qan,qcY,qde,qdr,qel]
private def s211 : Rows := qaW :: s212
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v211 : Solves s211 := peel qaW s212 (by decide) (by_colors _ c224 (by decide +kernel)) v212

private def c225 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qaW,qcX,qdb,qdo,qen]
  | 1 => [qaT,qbM,qbO,qcR,qdg,qdl,qei]
  | 2 => [qaa,qbH,qcU,qdh,qdp,qek]
  | 3 => [qah,qay,qbz,qdf,qdq,qeo]
  | 4 => [qaD,qcl,qcW,qdc,qdm]
  | 5 => [qaG,qaR,qcg,qde,qdj,qeh]
  | 6 => [qal,qbA,qbF,qbK,qbZ,qcY,qda,qeq]
  | 7 => [qad,qaf,qaZ,qbu,qcZ,qdk,qep]
  | 8 => [qak,qbW,qcT,qdn,qem]
  | 9 => [qaq,qat,qbj,qcS,qdi,qdY,qef]
  | 10 => [qaw,qbm,qbC,qdu,qdE,qdF,qdG,qdL,qea,qej]
  | 11 => [qam,qan,qbc,qcV,qdd,qdr,qel]
  | _ => [qds,qdt,qdv,qdw,qdz,qdA,qdB,qdD,qdH,qdI,qdN,qdO,qdR,qdT,qdU,qdV,qdW,qdZ,qeb,qec,qed,qeg]
private def s210 : Rows := qcl :: s211
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v210 : Solves s210 := peel qcl s211 (by decide) (by_colors _ c225 (by decide +kernel)) v211

private def c226 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaZ,qbA,qbF,qcS,qdg,qeq]
  | 1 => [qal,qay,qcV,qdc,qdq,qen]
  | 2 => [qad,qby,qbI,qbN,qcY,qdk,qep]
  | 3 => [qaa,qbj,qbC,qdf,qdn,qeo]
  | 4 => [qbH,qbK,qcs,qcX,qdb,qdo,qef]
  | 5 => [qaT,qaU,qaW,qbM,qbO,qdm,qel]
  | 6 => [qak,qbz,qcU,qdh,qdl,qej]
  | 7 => [qaD,qaM,qba,qcT,qdi,qei]
  | 8 => [qaJ,qcR,qdd,qdr,qem]
  | 9 => [qah,qck,qcl,qcq,qcE,qds,qee,qek]
  | 10 => [qaq,qaO,qcZ,qda,qdp,qeg]
  | 11 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed]
  | _ => [qaR,qbW,qcW,qde,qdj,qeh]
private def s209 : Rows := qaJ :: s210
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v209 : Solves s209 := peel qaJ s210 (by decide) (by_colors _ c226 (by decide +kernel)) v210

private def c227 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaZ,qbu,qcU,qdc,qdr,qeg]
  | 1 => [qaw,qaM,qaU,qcl,qdb,qdo,qei]
  | 2 => [qaR,qby,qcW,qdn,qeh]
  | 3 => [qak,qba,qce,qcT,qdd,qeq]
  | 4 => [qay,qaO,qaW,qbc,qcS,qen]
  | 5 => [qam,qan,qat,qaJ,qdi,qem]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdX,qdZ,qea,qec,qee]
  | 7 => [qal,qbA,qbF,qcR,qde,qdq,qel]
  | 8 => [qad,qbM,qbN,qcY,qdg,qdk,qej]
  | 9 => [qaq,qbj,qbm,qcZ,qdj,qep]
  | 10 => [qah,qck,qcX,qda,qdm,qek]
  | 11 => [qaG,qcV,qdh,qdl,qef]
  | _ => [qaa,qaT,qbC,qdf,qdp,qeo]
private def s208 : Rows := qce :: s209
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v208 : Solves s208 := peel qce s209 (by decide) (by_colors _ c227 (by decide +kernel)) v209

private def c228 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qba,qbu,qcZ,qdc,qdk,qej]
  | 1 => [qad,qaD,qaM,qdf,qdr,qeo]
  | 2 => [qaO,qaW,qbm,qbM,qbO,qcU,qda,qeq]
  | 3 => [qca,qcW,qdb,qdl,qem]
  | 4 => [qaG,qaT,qaU,qcs,qcT,qdv,qdz,qeg]
  | 5 => [qah,qak,qbK,qcS,qdg,qdq,qei]
  | 6 => [qds,qdt,qdu,qdw,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdY,qdZ,qec,qee]
  | 7 => [qaq,qat,qcR,qdh,qdp,qen]
  | 8 => [qaR,qbA,qcV,qdo,qel]
  | 9 => [qaf,qaw,qbz,qcY,qdd,qek]
  | 10 => [qal,qck,qcX,qde,qdj,qeh]
  | 11 => [qam,qaJ,qbc,qdi,qdn,qeb,qef]
  | _ => [qaa,qan,qbj,qbH,qdm,qep]
private def s207 : Rows := qca :: s208
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v207 : Solves s207 := peel qca s208 (by decide) (by_colors _ c228 (by decide +kernel)) v208

private def c229 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qbA,qbF,qbZ,qds,qdu,qdE,qdG,qdZ,qef]
  | 1 => [qad,qcx,qdg,qdj,qej]
  | 2 => [qaf,qal,qaU,qcU,qdc,qdr,qel]
  | 3 => [qaD,qaM,qce,qcW,qdl,qdH,qei]
  | 4 => [qaa,qan,qbC,qcX,qde,qem]
  | 5 => [qam,qat,qaJ,qcR,qdb,qdq,qen]
  | 6 => [qak,qaw,qbm,qcZ,qdd,qdn,qeg]
  | 7 => [qaR,qbH,qbI,qbK,qdf,qdp,qeo]
  | 8 => [qaG,qaO,qaW,qby,qcS,qdm,qep]
  | 9 => [qah,qay,qcY,qdi,qdk,qek]
  | 10 => [qdt,qdv,qdw,qdz,qdA,qdB,qdD,qdF,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdV,qdW,qdX,qdY,qea,qeb,qed]
  | 11 => [qaq,qbj,qbz,qcT,qda,qeq]
  | _ => [qbW,qca,qcV,qdh,qdo,qeh]
private def s206 : Rows := qcx :: s207
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v206 : Solves s206 := peel qcx s207 (by decide) (by_colors _ c229 (by decide +kernel)) v207

private def c230 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaR,qby,qbI,qdg,qdl,qdL,qek]
  | 1 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdN,qdO,qdP,qdT,qdU,qdV,qdW,qdX,qdY,qea,qeb,qec,qed]
  | 2 => [qaa,qan,qcY,qdd,qdr,qej]
  | 3 => [qaf,qal,qaU,qcU,qdi,qdp,qeh]
  | 4 => [qad,qaT,qcX,qda,qdo,qen]
  | 5 => [qaq,qat,qbz,qcR,qdh,qel]
  | 6 => [qaw,qaZ,qba,qcZ,qde,qeg]
  | 7 => [qaD,qcn,qcW,qdj,qep]
  | 8 => [qaM,qbW,qce,qcT,qdf,qeq]
  | 9 => [qaG,qaJ,qbu,qbH,qcS,qdm,qef]
  | 10 => [qbM,qbN,qbO,qcg,qcV,qdc,qdq,qei]
  | 11 => [qah,qak,qbj,qbC,qdk,qeo]
  | _ => [qam,qay,qca,qdb,qdn,qem]
private def s205 : Rows := qcn :: s206
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v205 : Solves s205 := peel qcn s206 (by decide) (by_colors _ c230 (by decide +kernel)) v206

private def c231 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qan,qbW,qde,qdm,qem]
  | 1 => [qad,qbj,qbu,qcS,qdi,qdn,qef]
  | 2 => [qaD,qaZ,qba,qcT,qdr,qep]
  | 3 => [qak,qaT,qbA,qbZ,qds,qdZ,qeg]
  | 4 => [qaf,qbz,qcX,qdc,qdq,qek]
  | 5 => [qal,qay,qcV,qdh,qdl,qen]
  | 6 => [qaG,qaJ,qaR,qcZ,qda,qej]
  | 7 => [qaw,qbm,qbT,qdj,qeo]
  | 8 => [qaa,qck,qcE,qcW,qdd,qeq]
  | 9 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qed,qee]
  | 10 => [qaO,qaW,qbc,qcn,qcR,qdb,qdp,qei]
  | 11 => [qah,qby,qcY,qdf,qdk,qel]
  | _ => [qaM,qaU,qcl,qcU,qdg,qdo,qeh]
private def s204 : Rows := qbT :: s205
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v204 : Solves s204 := peel qbT s205 (by decide) (by_colors _ c231 (by decide +kernel)) v205

private def c234 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaJ,qbu,qcS,qdi,qdm,qej]
  | 1 => [qaw,qaZ,qba,qcx,qcV,qdb,qei]
  | 2 => [qbM,qbT,qcT,qdh,qdj,qel]
  | 3 => [qaf,qaR,qbW,qcg,qdl,qep]
  | 4 => [qaM,qbC,qcX,qde,qdo,qeh]
  | 5 => [qad,qaD,qcR,qdf,qdr,qem]
  | 6 => [qaq,qbj,qbB,qeq]
  | 7 => [qam,qat,qcZ,qdg,qdq,qef]
  | 8 => [qak,qck,qcE,qdc,qdn,qeo]
  | 9 => [qah,qal,qay,qcY,qen]
  | 10 => [qaO,qbm,qbH,qcU,qda,qdk,qek]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qea,qeb,qec,qed,qee]
  | _ => [qaT,qaU,qaW,qcs,qcW,qdd,qdp,qeg]
private def s233 : Rows := [qad,qaf,qah,qak,qal,qam,qaq,qat,qaw,qay,qaD,qaG,qaJ,qaM,qaO,qaR,qaT,qaU,qaW,qaZ,qba,qbj,qbm,qbu,qbB,qbC,qbH,qbM,qbT,qbW,qcg,qck,qcs,qcx,qcE,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v233 : Solves s233 := (by_colors _ c234 (by decide +kernel))

private def c235 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qck,qcR,qdf,qeq]
  | 1 => [qaD,qaM,qdi,qdm,qea,qeh]
  | 2 => [qaf,qbW,qcE,qcU,qdc,qdk,qek]
  | 3 => [qay,qcV,qdh,qdo,qen]
  | 4 => [qal,qaT,qaU,qcs,qdp,qeo]
  | 5 => [qak,qaR,qcZ,qdg,qdl,qej]
  | 6 => [qad,qbM,qcg,qcS,qde,qdj,qem]
  | 7 => [qbc,qcX,qdd,qdr,qef]
  | 8 => [qaq,qbT,qcT,qdb,qdq,qel]
  | 9 => [qah,qbj,qbC,qcW,qda,qdF,qeg]
  | 10 => [qaG,qbB,qcY,qdn,qep]
  | 11 => [qbH,qdt,qdu,qdv,qdw,qdz,qdG,qdL,qdN,qdO,qdP,qdV,qeb]
  | _ => [qds,qdA,qdB,qdD,qdE,qdI,qdT,qdW,qec,qed,qee,qei]
private def s232 : Rows := qbc :: s233
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v232 : Solves s232 := peel qbc s233 (by decide) (by_colors _ c235 (by decide +kernel)) v233

private def s203 : Rows := qbB :: s204
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v203 : Solves s203 := peel qbB s204 (by decide) (redraw _ _ v232 (by decide +kernel)) v204

private def c236 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qck,qcl,qcq,qdg,qdo,qeo]
  | 1 => [qad,qal,qby,qbI,qcX,qdq,qep]
  | 2 => [qbW,qca,qcE,qcW,qde,qdk,qeh]
  | 3 => [qaG,qaO,qbC,qdb,qdn,qef]
  | 4 => [qaw,qaM,qaU,qba,qbz,qds,qdP,qdY,qei]
  | 5 => [qbj,qbm,qcZ,qda,qdm,qej]
  | 6 => [qbH,qce,qcT,qdh,qdj,qek]
  | 7 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdL,qdN,qdO,qdR,qdT,qdU,qdV,qdW,qdX,qea,qeb,qed,qee]
  | 8 => [qak,qaR,qcV,qdi,qdl,qel]
  | 9 => [qaD,qbP,qcR,qdd,qem]
  | 10 => [qaf,qaZ,qbu,qcU,qdc,qdr,qeg]
  | 11 => [qaa,qaq,qcY,qdp,qen]
  | _ => [qay,qaT,qaW,qcs,qcS,qdf,qeq]
private def s202 : Rows := qbP :: s203
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v202 : Solves s202 := peel qbP s203 (by decide) (by_colors _ c236 (by decide +kernel)) v203

private def c237 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qay,qcZ,qdh,qdl,qej]
  | 1 => [qad,qaD,qaM,qcW,qdi,qeq]
  | 2 => [qaq,qbA,qdb,qdq,qef]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdG,qdI,qdO,qdP,qdT,qdW,qdX,qdZ,qea,qeb,qec,qed,qee]
  | 4 => [qah,qaR,qcR,qdr,qel]
  | 5 => [qbH,qbI,qbK,qcs,qcS,qdf,qdp,qei]
  | 6 => [qbw,qcV,qda,qdm,qen]
  | 7 => [qaf,qck,qcU,qdc,qdo,qeg]
  | 8 => [qaT,qaU,qbC,qbF,qcX,qdk,qep]
  | 9 => [qaa,qbW,qcY,qdd,qdn,qek]
  | 10 => [qbM,qbO,qbT,qcT,qdg,qdj,qem]
  | 11 => [qby,qbB,qbN,qca,qcl,qde,qeo]
  | _ => [qak,qbz,qce,qcq,qdF,qdY,qeh]
private def s201 : Rows := qbw :: s202
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v201 : Solves s201 := peel qbw s202 (by decide) (by_colors _ c237 (by decide +kernel)) v202

private def c238 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qal,qcR,qdg,qdq,qen]
  | 1 => [qat,qbF,qbP,qcY,qdp,qdV,qeg]
  | 2 => [qct,qcX,qdc,qek]
  | 3 => [qam,qan,qaJ,qbc,qbw,qcV,qdi,qei]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdR,qdW,qdY,qdZ,qea,qec,qed]
  | 5 => [qak,qaR,qbW,qcT,qdn,qep]
  | 6 => [qad,qaG,qbu,qcZ,qdb,qeq]
  | 7 => [qay,qbz,qdh,qdo,qdU,qeh]
  | 8 => [qaD,qbC,qcW,qdl,qem]
  | 9 => [qaO,qbM,qbO,qcg,qdd,qdj,qej]
  | 10 => [qaq,qaw,qbm,qbZ,qda,qdk,qeo]
  | 11 => [qbj,qbA,qcS,qdf,qdm,qef]
  | _ => [qaa,qaZ,qcU,qde,qdr,qel]
private def s200 : Rows := qct :: s201
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v200 : Solves s200 := peel qct s201 (by decide) (by_colors _ c238 (by decide +kernel)) v201

private def c239 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaU,qcW,qdc,qen]
  | 1 => [qaR,qby,qdl,qdv,qdH,qdL,qej]
  | 2 => [qbH,qbI,qbK,qcS,qdd,qdq,qek]
  | 3 => [qcO,qcT,qdb,qdn,qei]
  | 4 => [qam,qay,qcZ,qdh,qeq]
  | 5 => [qah,qat,qaM,qbz,qds,qdD,qdI,qdP,qdY]
  | 6 => [qdt,qdu,qdw,qdz,qdA,qdB,qdE,qdF,qdG,qdO,qdR,qdT,qdW,qdX,qdZ,qea,qeb,qel]
  | 7 => [qaD,qbA,qbF,qcR,qdo,qep]
  | 8 => [qak,qaO,qaW,qbC,qdg,qdk,qeo]
  | 9 => [qaa,qan,qbB,qcX,qde,qdm,qem]
  | 10 => [qad,qcV,qdf,qdp,qef]
  | 11 => [qaq,qaw,qcY,qda,qdr,qeg]
  | _ => [qal,qaT,qcU,qdi,qdj,qeh]
private def s199 : Rows := qcO :: s200
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v199 : Solves s199 := peel qcO s200 (by decide) (by_colors _ c239 (by decide +kernel)) v200

private def c240 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qan,qcU,qdi,qdn,qem]
  | 1 => [qaT,qdu,qdv,qdw,qdz,qdE,qdG,qdI,qdN,qdT,qdW,qdY,qea,qec,qef]
  | 2 => [qaf,qaG,qaR,qbI,qdc,qeq]
  | 3 => [qak,qba,qcZ,qdb,qdp,qej]
  | 4 => [qah,qaZ,qbz,qcR,qdd,qel]
  | 5 => [qaq,qat,qby,qcY,qdk,qep]
  | 6 => [qaD,qbC,qcW,qda,qdq,qeh]
  | 7 => [qaa,qbH,qcX,qdh,qdm,qek]
  | 8 => [qad,qaM,qaU,qcS,qdf,qdr]
  | 9 => [qds,qdt,qdA,qdB,qdD,qdF,qdH,qdO,qdP,qdU,qdX,qeb,qeg]
  | 10 => [qay,qcT,qde,qdo,qen]
  | 11 => [qbM,qbN,qbO,qbT,qdg,qdl,qeo]
  | _ => [qal,qcH,qcV,qdj,qei]
private def s198 : Rows := qcH :: s199
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v198 : Solves s198 := peel qcH s199 (by decide) (by_colors _ c240 (by decide +kernel)) v199

private def c241 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qbA,qbF,qcY,qdn,qdT,qel]
  | 1 => [qaD,qcU,qdf,qdr,qeh]
  | 2 => [qaa,qaG,qbC,qdh,qdO,qej]
  | 3 => [qam,qay,qbz,qde,qdq,qeo]
  | 4 => [qds,qdt,qdv,qdw,qdz,qdA,qdB,qdE,qdG,qdH,qdI,qdL,qdN,qdR,qdV,qdW,qdY,qdZ,qea,qeb,qed]
  | 5 => [qaT,qcT,qdi,qdp,qek]
  | 6 => [qah,qbj,qbK,qcS,qdo,qep]
  | 7 => [qaR,qbW,qcV,qdc,qdD,qef]
  | 8 => [qaq,qat,qcZ,qdg,qdj,qeg]
  | 9 => [qaf,qaw,qaJ,qbm,qbZ,qdk,qdu,qei]
  | 10 => [qad,qcy,qcX,qdb,qeq]
  | 11 => [qbH,qce,qcR,qdd,qdl,qem]
  | _ => [qaO,qaW,qcW,qda,qdm,qen]
private def s197 : Rows := qcy :: s198
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v197 : Solves s197 := peel qcy s198 (by decide) (by_colors _ c241 (by decide +kernel)) v198

private def c242 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaZ,qbu,qbz,qcU,qdc,qeq]
  | 1 => [qbj,qbM,qbO,qcV,qda,qdl,qei]
  | 2 => [qad,qby,qbN,qcX,qdI,qdV,qeg]
  | 3 => [qcv,qcS,qdf,qdm,qel]
  | 4 => [qaw,qaM,qcW,qdb,qdn,qen]
  | 5 => [qaa,qaq,qcZ,qdg,qed,qem]
  | 6 => [qay,qca,qdo,qdE,qdG,qdH,qdU,qej]
  | 7 => [qal,qan,qbW,qde,qdq,qeo]
  | 8 => [qaG,qaR,qcg,qcT,qdj,qep]
  | 9 => [qak,qaD,qba,qdd,qdr,qea,qeh]
  | 10 => [qam,qaJ,qcY,qdi,qdk,qef]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdF,qdL,qdN,qdO,qdP,qdW,qdX,qdY,qec]
  | _ => [qbC,qcR,qdh,qdp,qek]
private def s196 : Rows := qcv :: s197
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v196 : Solves s196 := peel qcv s197 (by decide) (by_colors _ c242 (by decide +kernel)) v197

private def c243 (i : Fin 13) : Rows := match i.val with
  | 0 => [qay,qaT,qaW,qcS,qdr,qep]
  | 1 => [qak,qaD,qcU,qdc,qdq,qen]
  | 2 => [qaZ,qba,qbz,qcX,qde,qdm,qeh]
  | 3 => [qaR,qcq,qcV,qdg,qdl,qef]
  | 4 => [qaO,qbH,qcW,qda,qeq]
  | 5 => [qaa,qbC,qdh,qdn,qeo]
  | 6 => [qad,qck,qcl,qcs,qct,qdf,qdk,qdG,qel]
  | 7 => [qaM,qaU,qcj,qds,qdu,qdP,qei]
  | 8 => [qah,qbj,qcZ,qdd,qdj,qek]
  | 9 => [qal,qcR,qdi,qdp,qej]
  | 10 => [qdt,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdI,qdT,qdU,qdW,qdX,qdY,qea,qeb,qee]
  | 11 => [qaf,qbI,qcT,qdb,qdo,qem]
  | _ => [qaq,qby,qcY,qdO,qdR,qdV,qeg]
private def s195 : Rows := qcj :: s196
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v195 : Solves s195 := peel qcj s196 (by decide) (by_colors _ c243 (by decide +kernel)) v196

private def c244 (i : Fin 13) : Rows := match i.val with
  | 0 => [qck,qcl,qcE,qcW,qde,qdk,qeh]
  | 1 => [qaM,qaU,qba,qcS,qdi,qdl,qel]
  | 2 => [qay,qcY,qdf,qdn,qen]
  | 3 => [qal,qaT,qby,qcU,qdc,qdp]
  | 4 => [qbV,qcX,qdq,qef]
  | 5 => [qak,qaD,qcT,qdd,qdr,qem]
  | 6 => [qdu,qdv,qdA,qdB,qdE,qdI,qdN,qdP,qdT,qed,qee,qei]
  | 7 => [qds,qdt,qdw,qdF,qdG,qdL,qdO,qdR,qdU,qdV,qdW,qdX,qdY,qej]
  | 8 => [qaw,qbz,qcV,qdh,qdj,qek]
  | 9 => [qaG,qaR,qcR,qep]
  | 10 => [qaf,qbj,qbm,qbu,qcZ,qdb,qeq]
  | 11 => [qaa,qaZ,qdg,qdm,qeo]
  | _ => [qaO,qbW,qda,qdo,qeg]
private def s194 : Rows := qbV :: s195
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v194 : Solves s194 := peel qbV s195 (by decide) (by_colors _ c244 (by decide +kernel)) v195

private def c245 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qbj,qcU,qdb,qeq]
  | 1 => [qay,qaO,qaW,qdu,qdE,qdR,qen]
  | 2 => [qaf,qaR,qcX,qdi,qdo,qeh]
  | 3 => [qbm,qbu,qde,qdr,qeo]
  | 4 => [qaq,qaw,qaM,qcZ,qdk,qep]
  | 5 => [qaT,qaU,qcs,qcW,qdc,qdp,qei]
  | 6 => [qaG,qdq,qdO,qdP,qee,qej]
  | 7 => [qbW,qcR,qdd,qdl,qem]
  | 8 => [qaZ,qbH,qcT,qdg,qdj,qeg]
  | 9 => [qad,qck,qcE,qcS,qda,qdn,qek]
  | 10 => [qds,qdt,qdv,qdw,qdz,qdA,qdB,qdD,qdI,qdL,qdN,qdT,qdV,qdW,qea,qeb,qed]
  | 11 => [qaD,qbC,qcY,qdf,qdU,qef]
  | _ => [qbQ,qcV,qdh,qdm,qel]
private def s193 : Rows := qbQ :: s194
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v193 : Solves s193 := peel qbQ s194 (by decide) (by_colors _ c245 (by decide +kernel)) v194

private def c246 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaG,qaU,qbI,qcT,qdm,qdz,qeg]
  | 1 => [qal,qaw,qbC,qdt,qdA,qdB,qdG,qea,qem]
  | 2 => [qah,qcR,qdg,qdr,qek]
  | 3 => [qak,qaR,qcX,qdi,qeq]
  | 4 => [qbj,qbz,qcU,qde,qdo,qef]
  | 5 => [qcA,qcV,qdd,qdk,qel]
  | 6 => [qds,qdv,qdw,qdD,qdE,qdF,qdI,qdL,qdN,qdO,qdP,qdT,qdV,qdW,qdX,qdY,qeb,qed]
  | 7 => [qay,qca,qcY,qdf,qdn,qeh]
  | 8 => [qbW,qcS,qda,qdl,qej]
  | 9 => [qaa,qaT,qcZ,qdp,qep]
  | 10 => [qaD,qby,qcW,qdc,qdq,qei]
  | 11 => [qad,qbH,qce,qdh,qdj,qeo]
  | _ => [qaq,qaM,qdb,qdu,qen]
private def s192 : Rows := qcA :: s193
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v192 : Solves s192 := peel qcA s193 (by decide) (by_colors _ c246 (by decide +kernel)) v193

private def c247 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbH,qbI,qcU,qdc,qdo,qel]
  | 1 => [qaq,qcR,qdr,qdX,qem]
  | 2 => [qaD,qaM,qcW,qdm,qep]
  | 3 => [qah,qay,qcY,qdi,qdk,qek]
  | 4 => [qdt,qdu,qdv,qdw,qdz,qdD,qdE,qdF,qdO,qdW,qdY,qea]
  | 5 => [qaR,qde,qdA,qeb,qef]
  | 6 => [qal,qaU,qbC,qds,qdB,qdG,qdI,qdP,qdT,qeh]
  | 7 => [qaa,qcZ,qdg,qdq,qej]
  | 8 => [qad,qby,qcV,qdf,qeq]
  | 9 => [qak,qbz,qdh,qdp,qeo]
  | 10 => [qaT,qcT,qdd,qdj,qeg]
  | 11 => [qcQ,qcS,qda,qdn,qei]
  | _ => [qaf,qcX,qdb,qdl,qen]
private def s191 : Rows := qcQ :: s192
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v191 : Solves s191 := peel qcQ s192 (by decide) (by_colors _ c247 (by decide +kernel)) v192

theorem done4 : Solves s191 := v191

/- Template 5. Distinguished triples 138 046 367 345 012. -/
private def c267 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdX,qdZ,qeb,qec,qed,qee]
  | 1 => [qaC,qbE,qdc,qdo,qem]
  | 2 => [qav,qck,qcs,qcU,qdf,qdl,qef]
  | 3 => [qab,qam,qaT,qcZ,qdk,qel]
  | 4 => [qaO,qbq,qbM,qbN,qcV,qdb,qeq]
  | 5 => [qaa,qbn,qcW,qdi,qej]
  | 6 => [qaq,qat,qby,qcl,qcS,qdp,qep]
  | 7 => [qah,qaG,qaI,qbK,qcR,qdq,qei]
  | 8 => [qag,qbW,qcg,qcY,qda,qdm,qeh]
  | 9 => [qal,qaM,qcT,qdg,qdn,qen]
  | 10 => [qad,qak,qbH,qcX,qdh,qeg]
  | 11 => [qaw,qaZ,qba,qbb,qde,qdr,qeo]
  | _ => [qaN,qaV,qbA,qbZ,qdd,qdj,qdx,qek]
private def s266 : Rows := [qaa,qab,qad,qag,qah,qak,qal,qam,qaq,qat,qav,qaw,qaC,qaG,qaI,qaM,qaN,qaO,qaT,qaV,qaZ,qba,qbb,qbn,qbq,qby,qbA,qbE,qbH,qbK,qbM,qbN,qbW,qbZ,qcg,qck,qcl,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdX,qdZ,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v266 : Solves s266 := (by_colors _ c267 (by decide +kernel))

private def c268 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbE,qcX,qdh,qdo,qef]
  | 1 => [qag,qby,qcl,qcU,qdf,qdl,qel]
  | 2 => [qak,qav,qaW,qcZ,qdd,qeq]
  | 3 => [qaa,qaG,qcg,qcY,qdn,qep]
  | 4 => [qaC,qck,qcT,qdb,qek]
  | 5 => [qaq,qaw,qcS,qda,qdq,qen]
  | 6 => [qam,qcR,qdi,qdp,qem]
  | 7 => [qad,qaZ,qba,qbW,qdu,qdA,qdC,qdU]
  | 8 => [qaM,qbA,qbZ,qcV,qdk,qei]
  | 9 => [qbn,qbH,qcW,qdc,qdj,qeg]
  | 10 => [qds,qdt,qdv,qdw,qdx,qdz,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdQ,qdW,qdX,qdZ,qec,qed,qee,qej]
  | 11 => [qaN,qbM,qbN,qdg,qdm,qeo]
  | _ => [qab,qal,qaI,qbb,qde,qdr,qeb,qeh]
private def s265 : Rows := qaW :: s266
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v265 : Solves s265 := peel qaW s266 (by decide) (by_colors _ c268 (by decide +kernel)) v266

private def c269 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaJ,qck,qcl,qcs,qcS,qdd,qeq]
  | 1 => [qaC,qaN,qcT,qdo,qep]
  | 2 => [qaM,qbH,qbK,qcX,qdf,qdk,qei]
  | 3 => [qaT,qaV,qaW,qdr,qdW,qec,qed,qef]
  | 4 => [qad,qav,qbM,qcY,qda,qdP,qej]
  | 5 => [qab,qag,qbW,qcW,qdq,qeh]
  | 6 => [qbn,qby,qbN,qde,qdl,qeo]
  | 7 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdF,qdG,qdI,qdK,qdO,qdQ,qdR,qdT,qdU,qdX,qdZ,qeb,qee]
  | 8 => [qaZ,qba,qbE,qdc,qdn,qel]
  | 9 => [qak,qbA,qcV,qdb,qdm,qem]
  | 10 => [qaa,qcZ,qdh,qek]
  | 11 => [qaq,qaO,qcR,qdi,qdp,qeg]
  | _ => [qah,qal,qbb,qcU,qdg,qdj,qen]
private def s264 : Rows := qaJ :: s265
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v264 : Solves s264 := peel qaJ s265 (by decide) (by_colors _ c269 (by decide +kernel)) v265

private def c270 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaC,qbE,qcT,qdf,qem]
  | 1 => [qal,qaM,qbW,qbZ,qde,qdm,qeo]
  | 2 => [qaw,qaJ,qcS,qdh,qdr,qej]
  | 3 => [qaa,qbH,qcW,qdg,qdq,qei]
  | 4 => [qad,qat,qaN,qcX,qdi,qeq]
  | 5 => [qag,qak,qaV,qbA,qcU,qdp,qep]
  | 6 => [qav,qcx,qcV,qdd,qdj,qeh]
  | 7 => [qds,qdt,qdv,qdx,qdz,qdA,qdC,qdD,qdE,qdG,qdI,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdX,qdZ,qeb]
  | 8 => [qab,qaG,qaI,qcY,qdc,qdn,qen]
  | 9 => [qaO,qaW,qbq,qcZ,qda,qdk,qek]
  | 10 => [qaq,qby,qdb,qdl,qel]
  | 11 => [qah,qbn,qbK,qcR,qdo,qdF,qeg]
  | _ => [qam,qaT,qdu,qdw,qdH,qdK,qdW,qed,qef]
private def s263 : Rows := qcx :: s264
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v263 : Solves s263 := peel qcx s264 (by decide) (by_colors _ c270 (by decide +kernel)) v264

private def c271 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qbA,qcY,qdd,qdj,qek]
  | 1 => [qab,qaG,qaI,qaT,qcZ,qdc,qeq]
  | 2 => [qad,qag,qck,qcx,qdt,qdz,qdC,qee,qel]
  | 3 => [qcd,qcW,qdb,qdm,qeh]
  | 4 => [qaZ,qba,qbb,qcT,qdg,qdn,qen]
  | 5 => [qaq,qat,qcR,qdi,qdk,qem]
  | 6 => [qah,qaM,qcS,qdf,qdp,qei]
  | 7 => [qaw,qbM,qcU,qde,qdq,qeg]
  | 8 => [qam,qaJ,qaN,qaV,qdw,qdH,qdQ,qdW,qef]
  | 9 => [qds,qdu,qdv,qdx,qdA,qdD,qdE,qdF,qdG,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdZ,qec]
  | 10 => [qal,qaO,qaW,qbq,qda,qdr,qeo]
  | 11 => [qaa,qbn,qcV,qdo,qep]
  | _ => [qak,qbE,qcX,qdh,qdl,qej]
private def s262 : Rows := qcd :: s263
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v262 : Solves s262 := peel qcd s263 (by decide) (by_colors _ c271 (by decide +kernel)) v263

private def c272 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaC,qcZ,qdh,qdo,qeg]
  | 1 => [qag,qby,qcl,qcX,qdc,qek]
  | 2 => [qaZ,qbE,qcT,qdg,qdj,qej]
  | 3 => [qav,qck,qcs,qcx,qdt,qdw,qdx,qdK,qee,qeh]
  | 4 => [qds,qdu,qdv,qdA,qdC,qdD,qdE,qdI,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdX,qdZ,qeb,qec,qed,qei]
  | 5 => [qaN,qbA,qcR,qdf,qdn,qel]
  | 6 => [qbn,qbq,qcW,qde,qdk,qen]
  | 7 => [qah,qaG,qcU,qda,qdr,qem]
  | 8 => [qan,qbW,qcV,qdq,qep]
  | 9 => [qbH,qbK,qcd,qcY,qdb,qdm]
  | 10 => [qaT,qaV,qbM,qcg,qdd,qdl,qdz,qef]
  | 11 => [qaq,qaw,qaM,qbZ,qcS,qeq]
  | _ => [qab,qaO,qaW,qdi,qdp,qeo]
private def s261 : Rows := qan :: s262
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v261 : Solves s261 := peel qan s262 (by decide) (by_colors _ c272 (by decide +kernel)) v262

private def c273 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaI,qaJ,qcg,qcU,qde,qdq,qef]
  | 1 => [qaG,qbE,qcT,qdh,qdj,qej]
  | 2 => [qaa,qaT,qdg,qdo,qdN,qen]
  | 3 => [qal,qaw,qbb,qbH,qcR,qdm,qep]
  | 4 => [qak,qbn,qbN,qdc,qdn,qeg]
  | 5 => [qad,qaN,qby,qcd,qcW,qeq]
  | 6 => [qaC,qcn,qcS,qdd,qek]
  | 7 => [qam,qan,qat,qcY,qdi,qel]
  | 8 => [qaZ,qba,qbW,qcV,qdk,qdC,qei]
  | 9 => [qaq,qav,qcZ,qda,qdl,qem]
  | 10 => [qah,qaM,qbM,qdb,qdp,qeo]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdO,qdP,qdQ,qdT,qdU,qdW,qdX,qeb,qec,qed]
  | _ => [qab,qag,qaV,qcX,qdf,qdr,qeh]
private def s260 : Rows := qcn :: s261
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v260 : Solves s260 := peel qcn s261 (by decide) (by_colors _ c273 (by decide +kernel)) v261

private def c274 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaP,qcZ,qdd,qdp,qek]
  | 1 => [qak,qaT,qcX,qdc,qdk,qen]
  | 2 => [qad,qbW,qcg,qcR,qdb,qdq,qej]
  | 3 => [qab,qbH,qbK,qcs,qcS,qdf,qel]
  | 4 => [qah,qaG,qaI,qck,qda,qdm,qeo]
  | 5 => [qag,qbA,qbZ,qcU,qdo,qem]
  | 6 => [qal,qaC,qcd,qdh,qdl,qei]
  | 7 => [qam,qat,qaJ,qby,qcY,qep]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdT,qdU,qdZ,qeb,qec,qed]
  | 9 => [qav,qbM,qbN,qcx,qcT,qde,qeq]
  | 10 => [qaZ,qbE,qcV,qdg,qdj,qeh]
  | 11 => [qaq,qaw,qdr,qdW,qdX,qee,qeg]
  | _ => [qbn,qcW,qdi,qdn,qef]
private def s259 : Rows := qaP :: s260
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v259 : Solves s259 := peel qaP s260 (by decide) (by_colors _ c274 (by decide +kernel)) v260

private def c275 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaw,qcZ,qdh,qdj,qeg]
  | 1 => [qaM,qaP,qcl,qcU,qde,qdp,qek]
  | 2 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdF,qdK,qdN,qdO,qdP,qdQ,qdR,qdT,qdW,qdX,qeb,qee]
  | 3 => [qaa,qcY,qdg,qdr,qej]
  | 4 => [qab,qaG,qck,qcs,qdb,qdl,qeo]
  | 5 => [qah,qal,qbn,qby,qep]
  | 6 => [qav,qaI,qaT,qcT,qdi,qdm,qef]
  | 7 => [qaO,qaW,qbq,qcW,qda,qdk,qen]
  | 8 => [qaC,qbE,qdf,qdq,qdU,qeh]
  | 9 => [qad,qbH,qcd,qcS,qdo,qdG,qem]
  | 10 => [qaZ,qba,qbb,qbW,qcV,qdc,qeq]
  | 11 => [qag,qak,qaV,qcX,qdI,qdL,qed,qei]
  | _ => [qaN,qbP,qcR,qdd,qdn,qel]
private def s258 : Rows := qbP :: s259
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v258 : Solves s258 := peel qbP s259 (by decide) (by_colors _ c275 (by decide +kernel)) v259

private def c276 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qbn,qbH,qbK,qdk,qeo]
  | 1 => [qaC,qbc,qcd,qcS,qdd,qeq]
  | 2 => [qck,qcl,qcs,qdg,qdl,qdL,qeg]
  | 3 => [qbW,qbZ,qcg,qcU,qdh,qdj,qej]
  | 4 => [qab,qaN,qcW,qdi,qdn,qeh]
  | 5 => [qds,qdt,qdu,qdw,qdx,qdA,qdC,qdE,qdF,qdG,qdI,qdK,qdN,qdO,qdP,qdQ,qdT,qdW,qdX,qdZ,qeb,qec,qee]
  | 6 => [qaa,qaT,qcZ,qdp,qed,qek]
  | 7 => [qad,qaG,qcR,qde,qdq,qen]
  | 8 => [qaw,qbE,qcV,qdf,qef]
  | 9 => [qah,qav,qbM,qbN,qcY,qdm,qep]
  | 10 => [qag,qaV,qbA,qcX,qda,qdo,qei]
  | 11 => [qaq,qaM,qcT,qdb,qdr,qel]
  | _ => [qal,qaI,qby,qdc,qdv,qdz,qdD,qem]
private def s257 : Rows := qbc :: s258
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v257 : Solves s257 := peel qbc s258 (by decide) (by_colors _ c276 (by decide +kernel)) v258

private def c277 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaI,qaM,qcg,qcT,qdn,qep]
  | 1 => [qak,qbW,qdb,qdq,qej]
  | 2 => [qah,qaZ,qba,qbb,qcx,qcX,qdd,qeq]
  | 3 => [qbG,qdh,qdO,qdT,qek]
  | 4 => [qaw,qaJ,qcY,qde,qdr,qeg]
  | 5 => [qag,qaO,qbM,qcR,qdm,qel]
  | 6 => [qaN,qbH,qcU,qdf,qdp,qeh]
  | 7 => [qck,qcs,qcS,qdg,qdo,qef]
  | 8 => [qam,qaC,qbc,qdi,qdk,qeo]
  | 9 => [qal,qbn,qcV,qda,qdl,qen]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdD,qdG,qdH,qdI,qdK,qdL,qdP,qdQ,qdR,qdU,qdW,qeb,qed,qee]
  | 11 => [qaT,qaV,qaW,qcW,qdE,qdF,qdN,qec,qei]
  | _ => [qaq,qav,qcZ,qdc,qdj,qem]
private def s256 : Rows := qbG :: s257
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v256 : Solves s256 := peel qbG s257 (by decide) (by_colors _ c277 (by decide +kernel)) v257

private def c278 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qba,qbb,qcZ,qdd,qdn,qeh]
  | 1 => [qaO,qbc,qbH,qda,qdk,qel]
  | 2 => [qad,qcR,qdh,qdo,qen]
  | 3 => [qab,qbM,qbP,qcg,qcx,qcS,qep]
  | 4 => [qck,qcl,qcn,qcs,qdf,qdp,qeo]
  | 5 => [qds,qdt,qdu,qdw,qdx,qdz,qdA,qdE,qdF,qdG,qdH,qdI,qdO,qdQ,qdR,qdT,qdU,qdW,qdX,qdZ,qeb,qec,qed,qee]
  | 6 => [qam,qbW,qcV,qdq,qef]
  | 7 => [qaG,qaM,qbE,qdv,qdN,qdP,qej]
  | 8 => [qal,qaT,qcT,qdg,qdr,qei]
  | 9 => [qaq,qaN,qby,qcX,qdc,qeq]
  | 10 => [qak,qbN,qcU,qdb,qdl,qem]
  | 11 => [qaF,qcY,qdi,qdm,qek]
  | _ => [qbn,qbA,qcW,qde,qdj,qeg]
private def s255 : Rows := qaF :: s256
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v255 : Solves s255 := peel qaF s256 (by decide) (by_colors _ c278 (by decide +kernel)) v256

private def c279 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qaO,qdf,qdE,qdF,qdN,qen]
  | 1 => [qad,qaG,qbH,qcY,qdj,qep]
  | 2 => [qbM,qcU,qda,qdn,qeh]
  | 3 => [qak,qba,qbN,qcX,qdb,qdl,qej]
  | 4 => [qcK,qcV,qdc,qdD,qek]
  | 5 => [qal,qaw,qaM,qde,qdr,qeb,qei]
  | 6 => [qaC,qaZ,qbc,qdd,qdk,qeo]
  | 7 => [qaq,qby,qcT,qdp,qdL,qem]
  | 8 => [qaa,qan,qaT,qcZ,qdg,qeq]
  | 9 => [qbA,qbK,qcW,qdh,qdm,qef]
  | 10 => [qab,qah,qaW,qcS,qdi,qdo,qel]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdG,qdH,qdI,qdO,qdR,qdT,qdU,qdW,qdX,qdZ,qec]
  | _ => [qam,qat,qaJ,qbP,qcR,qdq,qdP,qeg]
private def s254 : Rows := qcK :: s255
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v254 : Solves s254 := peel qcK s255 (by decide) (by_colors _ c279 (by decide +kernel)) v255

private def c280 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qba,qbA,qdu,qdU,qel]
  | 1 => [qav,qby,qcV,qdf,qdq,qeh]
  | 2 => [qam,qbW,qcS,qdh,qdj,qei]
  | 3 => [qaC,qaN,qcZ,qdc,qdm,qek]
  | 4 => [qaM,qbU,qcX,qdl,qep]
  | 5 => [qad,qck,qcl,qcW,qdg,qdk,qej]
  | 6 => [qab,qaT,qcT,qdv,qdL,qdZ,qeg]
  | 7 => [qaO,qaW,qbc,qcn,qdd,qdp,qef]
  | 8 => [qak,qbn,qbq,qdi,qdn,qeo]
  | 9 => [qah,qaG,qcR,qdb,qdr,qem]
  | 10 => [qds,qdt,qdw,qdx,qdz,qdA,qdD,qdE,qdF,qdH,qdI,qdK,qdN,qdO,qdP,qdQ,qdR,qdT,qdW,qdX,qed,qee]
  | 11 => [qaw,qaJ,qbZ,qcY,qda,qeq]
  | _ => [qaa,qaP,qcU,qde,qdo,qen]
private def s253 : Rows := qbU :: s254
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v253 : Solves s253 := peel qbU s254 (by decide) (by_colors _ c280 (by decide +kernel)) v254

private def c281 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qbq,qcZ,qdf,qdn,qeg]
  | 1 => [qaT,qbE,qcT,qdH,qel]
  | 2 => [qaq,qbW,qcR,qdh,qdk,qeh]
  | 3 => [qab,qav,qaI,qcY,qde,qdl,qen]
  | 4 => [qcy,qcX,qdc,qdm,qej]
  | 5 => [qaa,qaG,qcV,qdi,qdq]
  | 6 => [qah,qat,qaW,qbK,qcS,qdp,qep]
  | 7 => [qdt,qdu,qdv,qdw,qdx,qdD,qdL,qdR,qdW,qdZ,qeb,qek]
  | 8 => [qal,qaO,qbH,qdg,qdj,qeo]
  | 9 => [qaC,qbA,qcU,qdb,qdo,qem]
  | 10 => [qam,qaJ,qaN,qda,qdr,qei]
  | 11 => [qag,qaw,qaF,qaV,qbZ,qcW,qdd,qeq]
  | _ => [qad,qds,qdz,qdA,qdC,qdE,qdG,qdI,qdK,qdN,qdO,qdQ,qdT,qed,qef]
private def s252 : Rows := qcy :: s253
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v252 : Solves s252 := peel qcy s253 (by decide) (by_colors _ c281 (by decide +kernel)) v253

private def c282 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qbb,qbW,qcT,qda,qdm,qej]
  | 1 => [qab,qbM,qcS,qdh,qdp,qeh]
  | 2 => [qaw,qaM,qcW,qdi,qdn,qeg]
  | 3 => [qaa,qaG,qcg,qcU,qde,qdq]
  | 4 => [qam,qaJ,qaN,qcR,qep]
  | 5 => [qak,qan,qba,qbN,qcV,qdg,qeq]
  | 6 => [qav,qdt,qdw,qdx,qdz,qdE,qdH,qdO,qdP,qen]
  | 7 => [qcv,qcX,qdd,qdk,qek]
  | 8 => [qaC,qbE,qdc,qdo,qeo]
  | 9 => [qag,qbn,qdf,qdr,qec,qef]
  | 10 => [qds,qdu,qdv,qdA,qdC,qdF,qdG,qdI,qdK,qdL,qdN,qdQ,qdU,qdW,qed,qei]
  | 11 => [qad,qal,qaI,qcZ,qdj,qdX,qem]
  | _ => [qaq,qby,qcY,qdb,qdl,qel]
private def s251 : Rows := qcv :: s252
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v251 : Solves s251 := peel qcv s252 (by decide) (by_colors _ c282 (by decide +kernel)) v252

private def c283 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcj,qcR,qdb,qdn,qem]
  | 1 => [qaZ,qbb,qcV,qda,qdl,qen]
  | 2 => [qaq,qaO,qcZ,qdg,qdk,qef]
  | 3 => [qaC,qdq,qdO,qdQ,qdU,qee,qeh]
  | 4 => [qaa,qaT,qcs,qcW,qdm,qep]
  | 5 => [qad,qal,qcY,qdi,qdj,qej]
  | 6 => [qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdE,qdG,qdI,qdK,qdP,qdW,qdX,qeb]
  | 7 => [qah,qby,qcU,qdh,qdp,qeg]
  | 8 => [qaN,qaP,qaV,qcX,qdd,qdr,qek]
  | 9 => [qav,qaM,qba,qcl,qcT,qde,qdD,qei]
  | 10 => [qbn,qbH,qcS,qdf,qeq]
  | 11 => [qak,qaW,qbE,qds,qdF,qdR,qdT,qel]
  | _ => [qab,qag,qck,qdc,qdo,qeo]
private def s250 : Rows := qcj :: s251
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v250 : Solves s250 := peel qcj s251 (by decide) (by_colors _ c283 (by decide +kernel)) v251

private def c284 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaG,qaN,qcZ,qda,qdX,qej]
  | 1 => [qah,qby,qcW,qdg,qdk,qem]
  | 2 => [qab,qal,qdA,qdD,qdT,qdW,qeb,qel]
  | 3 => [qbn,qcS,qdf,qdn,qeh]
  | 4 => [qaa,qbH,qdh,qdm,qek]
  | 5 => [qav,qaF,qaI,qdd,qdr,qeo]
  | 6 => [qcA,qcR,qde,qdp,qei]
  | 7 => [qaM,qbW,qcV,qdb,qeq]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdC,qdE,qdF,qdG,qdI,qdK,qdL,qdN,qdO,qdQ,qed]
  | 9 => [qaq,qaw,qcY,qdj,qdP,qen]
  | 10 => [qag,qaV,qcT,qdi,qdo,qef]
  | 11 => [qaC,qcd,qcU,qdc,qdq,qeg]
  | _ => [qak,qaT,qbE,qcX,qdl,qep]
private def s249 : Rows := qcA :: s250
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v249 : Solves s249 := peel qcA s250 (by decide) (by_colors _ c284 (by decide +kernel)) v250

private def c285 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qcT,qdr,qej]
  | 1 => [qad,qaC,qcW,qdb,qdq,qen]
  | 2 => [qaT,qbW,qbZ,qcU,qdj,qep]
  | 3 => [qbd,qcZ,qdd,qdn,qel]
  | 4 => [qbM,qcg,qde,qdl,qdD,qei]
  | 5 => [qds,qdt,qdu,qdw,qdx,qdz,qdA,qdC,qdE,qdI,qdK,qdL,qdN,qdO,qdT,qdW,qdZ,qeb,qec,qed]
  | 6 => [qbE,qcV,qdh,qdp,qeh]
  | 7 => [qaq,qav,qck,qdv,qee,qef]
  | 8 => [qah,qaG,qbK,qda,qdk,qeo]
  | 9 => [qab,qbA,qcY,qdg,qdo,qeg]
  | 10 => [qby,qcd,qcS,qdc,qdm,qek]
  | 11 => [qbH,qcs,qcX,qdf,qeq]
  | _ => [qag,qaw,qcR,qdi,qdX,qem]
private def s248 : Rows := qbd :: s249
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v248 : Solves s248 := peel qbd s249 (by decide) (by_colors _ c285 (by decide +kernel)) v249

theorem done5 : Solves s248 := v248

/- Template 6. Distinguished triples 138 068 367 345 012. -/
private def c304 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qar,qav,qcT,qdq,qdR,qen]
  | 1 => [qab,qaT,qaV,qcs,qcX,qdc,qek]
  | 2 => [qag,qak,qbn,qbq,qdi,qeq]
  | 3 => [qaw,qbE,qcW,qdh,qdj,qej]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdQ,qdT,qdU,qdW,qdZ,qec,qee]
  | 5 => [qaf,qaO,qbM,qcU,qdk,qel]
  | 6 => [qam,qaJ,qaM,qbP,qdb,qdn,qeo]
  | 7 => [qad,qal,qaI,qbb,qcZ,qde,qeb,qef]
  | 8 => [qah,qbX,qcS,qdf,qdm,qem]
  | 9 => [qaa,qck,qcx,qcV,qdp,qep]
  | 10 => [qaN,qbA,qbK,qcR,qdg,qdo,qei]
  | 11 => [qaG,qbH,qcY,qda,qdl,qeg]
  | _ => [qaB,qaD,qaZ,qba,qdd,qdr,qeh]
private def s303 : Rows := [qaa,qab,qad,qaf,qag,qah,qak,qal,qam,qaq,qar,qav,qaw,qaB,qaD,qaG,qaI,qaJ,qaM,qaN,qaO,qaT,qaV,qaZ,qba,qbb,qbn,qbq,qbA,qbE,qbH,qbK,qbM,qbP,qbX,qck,qcs,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qeb,qec,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v303 : Solves s303 := (by_colors _ c304 (by decide +kernel))

private def c305 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdu,qdv,qdx,qdz,qdC,qdD,qdE,qdF,qdG,qdH,qdK,qdL,qdN,qdO,qdQ,qdR,qdU,qdW,qdZ,qeb,qec,qee]
  | 1 => [qaU,qbM,qcX,qdc,qdm,qeg]
  | 2 => [qaO,qbE,qcW,qde,qdp,qef]
  | 3 => [qad,qaG,qaI,qbH,qdh,qdj,qeo]
  | 4 => [qaN,qbA,qbK,qcR,qdo,qel]
  | 5 => [qaa,qaZ,qcx,qcV,qdg,qei]
  | 6 => [qaq,qav,qcT,qdi,qeq]
  | 7 => [qag,qak,qaD,qcY,qdd,qdl,qen]
  | 8 => [qab,qaw,qaJ,qck,qcS,qdn,qep]
  | 9 => [qam,qbP,qdt,qdw,qdA,qdI,qdM,qem]
  | 10 => [qal,qaB,qbb,qda,qdr,qeh]
  | 11 => [qbn,qbq,qcZ,qdf,qdk,qej]
  | _ => [qah,qbX,qcU,qdb,qdq,qek]
private def s302 : Rows := qaU :: s303
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v302 : Solves s302 := peel qaU s303 (by decide) (by_colors _ c305 (by decide +kernel)) v303

private def c306 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaT,qaU,qaV,qdf,qdE,qdN,qen]
  | 1 => [qdt,qdu,qdx,qdA,qdB,qdC,qdF,qdG,qdH,qdI,qdK,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qeb,qec]
  | 2 => [qab,qaZ,qbb,qcx,qcT,qdg,qeq]
  | 3 => [qaM,qba,qbA,qcV,qdd,qdp,qeg]
  | 4 => [qag,qam,qbP,qcY,qda,qdm,qel]
  | 5 => [qaa,qbH,qdh,qdo,qeo]
  | 6 => [qaG,qbE,qcR,qde,qdl,qem]
  | 7 => [qaf,qaO,qbM,qcX,qdk,qei]
  | 8 => [qal,qaI,qck,qcs,qds,qdv,qdw,qdz,qee,qef]
  | 9 => [qaE,qaN,qcU,qdi,qdj,qek]
  | 10 => [qak,qbn,qcS,qdc,qdr,qej]
  | 11 => [qbX,qcW,qdb,qdn,qeh]
  | _ => [qaq,qar,qav,qcZ,qdq,qep]
private def s301 : Rows := qaE :: s302
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v301 : Solves s301 := peel qaE s302 (by decide) (by_colors _ c306 (by decide +kernel)) v302

private def c307 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaZ,qbX,qcV,qdk,qep]
  | 1 => [qav,qaD,qcn,qcW,qda,qeq]
  | 2 => [qah,qaE,qbM,qcU,qdh,qdj,qeg]
  | 3 => [qab,qal,qaI,qbb,qcT,qde,qen]
  | 4 => [qak,qaB,qba,qcS,qdi,qdm,qeh]
  | 5 => [qaq,qar,qaw,qdb,qdq,qeo]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdM,qdO,qdP,qdQ,qdU,qdW,qeb,qec]
  | 7 => [qaf,qaN,qcX,qdc,qdr,qek]
  | 8 => [qaG,qaJ,qaT,qaU,qaV,qdN,qdT,qei]
  | 9 => [qaa,qbH,qcY,qdd,qdo,qel]
  | 10 => [qag,qbn,qcZ,qdf,qdl,qef]
  | 11 => [qaM,qdp,qdI,qdK,qdL,qej]
  | _ => [qam,qbE,qcR,qdg,qdn,qem]
private def s300 : Rows := qcn :: s301
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v300 : Solves s300 := peel qcn s301 (by decide) (by_colors _ c307 (by decide +kernel)) v301

private def c308 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qck,qcs,qcW,qep]
  | 1 => [qad,qaf,qcZ,qdg,qdk,qem]
  | 2 => [qab,qam,qcS,qde,qdq,qel]
  | 3 => [qag,qaV,qch,qcU,qdc,qeq]
  | 4 => [qbn,qbq,qcV,qdf,qdj,qen]
  | 5 => [qav,qaO,qcn,qda,qdn,qdB,qek]
  | 6 => [qaw,qbE,qdh,qdO,qdP,qdU,qej]
  | 7 => [qaq,qcY,qdi,qdl,qeg]
  | 8 => [qah,qal,qaE,qaM,qbK,qdm,qeo]
  | 9 => [qaN,qbb,qbH,qcR,qdd,qdp,qeh]
  | 10 => [qaT,qaU,qbA,qcX,qdb,qdo,qei]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdM,qdQ,qdR,qdT,qdW,qdZ,qeb,qee]
  | _ => [qaB,qaD,qaZ,qcT,qdr,qef]
private def s299 : Rows := qch :: s300
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v299 : Solves s299 := peel qch s300 (by decide) (by_colors _ c308 (by decide +kernel)) v300

private def c309 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaP,qcZ,qdd,qdo,qel]
  | 1 => [qaq,qar,qav,qck,qdc,qeq]
  | 2 => [qaf,qbA,qcX,qdh,qdk,qek]
  | 3 => [qal,qbX,qcV,qdq,qdT,qeh]
  | 4 => [qad,qak,qaB,qaD,qcY,qdr,qep]
  | 5 => [qaG,qaI,qch,qcU,qde,qdl,qem]
  | 6 => [qag,qbM,qbP,qcx,qda,qdp,qeo]
  | 7 => [qaw,qaJ,qaT,qcs,qcS,qdm,qef]
  | 8 => [qam,qbn,qcR,qdi,qdn,qeg]
  | 9 => [qaZ,qbE,qcT,qdg,qdj,qej]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdB,qdC,qdD,qdH,qdI,qdK,qdL,qdM,qdO,qdW,qdZ,qeb,qec,qee]
  | 11 => [qab,qah,qaE,qcW,qdb,qen]
  | _ => [qbH,qbK,qdf,qdE,qdF,qdG,qdN,qdU,qei]
private def s298 : Rows := qaP :: s299
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v298 : Solves s298 := peel qaP s299 (by decide) (by_colors _ c309 (by decide +kernel)) v299

private def c310 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qaU,qcs,qcT,qdf,qdp,qeg]
  | 1 => [qaf,qbn,qbM,qdb,qeo]
  | 2 => [qab,qav,qcW,qdi,qdq,qej]
  | 3 => [qaN,qaV,qbX,qch,qcU,qdl,qep]
  | 4 => [qaG,qaI,qbA,qcY,qda,qdn,qei]
  | 5 => [qag,qaD,qck,qcn,qcx,qcR,qdd,qeq]
  | 6 => [qat,qaM,qcZ,qdk,qel]
  | 7 => [qal,qaw,qdj,qdt,qdB,qem]
  | 8 => [qaO,qbH,qcS,qdg,qdo,qef]
  | 9 => [qaa,qaP,qcX,qde,qdr,qek]
  | 10 => [qak,qbE,qcV,qdh,qeh]
  | 11 => [qaB,qaZ,qba,qbb,qdc,qdm,qen]
  | _ => [qds,qdu,qdv,qdw,qdx,qdA,qdC,qdE,qdF,qdG,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qeb,qec,qee]
private def s297 : Rows := qat :: s298
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v297 : Solves s297 := peel qat s298 (by decide) (by_colors _ c310 (by decide +kernel)) v298

private def c311 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qbn,qcW,qdb,qdj,qen]
  | 1 => [qal,qcd,qdc,qdq,qeo]
  | 2 => [qak,qaO,qbq,qcn,qcV,qdk,qep]
  | 3 => [qam,qat,qaJ,qcS,qdh,qdr,qef]
  | 4 => [qaZ,qba,qbb,qcx,qds,qdv,qdw,qdz,qdI,qdL,qdU,qej]
  | 5 => [qaM,qbE,qcT,qde,qdo,qel]
  | 6 => [qad,qag,qcY,qda,qdp,qek]
  | 7 => [qab,qav,qcZ,qdf,qdl,qem]
  | 8 => [qaw,qaN,qaV,qbM,qcR,qdd,qdx]
  | 9 => [qaT,qbA,qbP,qdg,qdm,qeg]
  | 10 => [qaa,qaq,qaP,qcX,qdi,qeq]
  | 11 => [qaG,qaI,qck,qcU,qdn,qeh]
  | _ => [qdt,qdu,qdA,qdC,qdD,qdE,qdF,qdG,qdH,qdK,qdN,qdO,qdP,qdQ,qdR,qdT,qdW,qdZ,qec,qee,qei]
private def s296 : Rows := qcd :: s297
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v296 : Solves s296 := peel qcd s297 (by decide) (by_colors _ c311 (by decide +kernel)) v297

private def c312 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qbM,qch,qcT,qdd,qem]
  | 1 => [qab,qam,qaJ,qbP,qcY,qdn,qeg]
  | 2 => [qaa,qcX,qdh,qdo,qen]
  | 3 => [qaq,qar,qaN,qcZ,qdp,qep]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdB,qdC,qdE,qdG,qdH,qdI,qdK,qdM,qdN,qdO,qdP,qdQ,qdU,qdW,qdZ,qeb,qec,qee]
  | 5 => [qbX,qcd,qcS,qdf,qdq,qei]
  | 6 => [qaG,qaI,qaW,qdi,qdj,qeo]
  | 7 => [qal,qbb,qbH,qcR,qdg,qdm,qeh]
  | 8 => [qaB,qaD,qaZ,qcU,qdc,qdr,qef]
  | 9 => [qak,qaw,qba,qbE,qdF,qdL,qej]
  | 10 => [qaf,qbn,qdb,qdl,qek]
  | 11 => [qad,qav,qck,qcx,qcV,qda,qeq]
  | _ => [qaM,qbA,qcW,qde,qdk,qel]
private def s295 : Rows := qaW :: s296
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v295 : Solves s295 := peel qaW s296 (by decide) (by_colors _ c312 (by decide +kernel)) v296

private def c315 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qbX,qcd,qdb,qdl,qei]
  | 1 => [qab,qag,qck,qcx,qcT,qdp,qep]
  | 2 => [qbA,qdt,qdu,qdw,qdx,qdE,qdI,qdK,qdN,qdQ,qdU,qdZ,qej]
  | 3 => [qaG,qaT,qaU,qaV,qcs,qcU,qdc,qeq]
  | 4 => [qaf,qaO,qcn,qcW,qdk,qel]
  | 5 => [qad,qaB,qaD,qaM,qdi,qdo,qeo]
  | 6 => [qah,qaE,qbE,qcR,qdh,qdP,qek]
  | 7 => [qds,qdv,qdz,qdA,qdB,qdC,qdD,qdL,qdM,qdO,qdR,qdT,qdW,qeb,qec,qee]
  | 8 => [qaN,qbH,qbK,qcX,qdf,qdm,qef]
  | 9 => [qav,qbM,qcV,qdd,qdq,qeh]
  | 10 => [qbn,qbq,qcZ,qde,qdj,qeg]
  | 11 => [qaq,qaw,qcS,qda,qdr,qem]
  | _ => [qan,qcY,qdg,qdn,qen]
private def s314 : Rows := [qab,qad,qaf,qag,qah,qan,qaq,qav,qaw,qaB,qaD,qaE,qaG,qaM,qaN,qaO,qaT,qaU,qaV,qaZ,qbn,qbq,qbA,qbE,qbH,qbK,qbM,qbX,qcd,qck,qcn,qcs,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdB,qdC,qdD,qdE,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qeb,qec,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v314 : Solves s314 := (by_colors _ c315 (by decide +kernel))

private def c316 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdu,qdv,qdw,qdC,qdE,qdI,qdK,qdL,qdO,qdP,qdQ,qdU,qdW,qdZ,qeb,qec,qee]
  | 1 => [qaf,qaZ,qbA,qcU,qdg,qeq]
  | 2 => [qbn,qcZ,qde,qdo,qef]
  | 3 => [qaB,qaD,qcd,qdh,qdl,qeo]
  | 4 => [qab,qaN,qbH,qdf,qdp,qdN,qeh]
  | 5 => [qaq,qaM,qcS,qdc,qdr,qel]
  | 6 => [qad,qav,qcW,qdi,qdq,qej]
  | 7 => [qbM,qcx,qcR,qdt,qdx,qdB,qeg]
  | 8 => [qan,qdn,qdA,qdM,qem]
  | 9 => [qaG,qck,qcV,qda,qdk,qei]
  | 10 => [qaw,qbE,qcY,qdj,qep]
  | 11 => [qag,qbX,qcT,qdd,qdz,qek]
  | _ => [qaW,qcX,qdb,qdm,qen]
private def s313 : Rows := qaW :: s314
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v313 : Solves s313 := peel qaW s314 (by decide) (by_colors _ c316 (by decide +kernel)) v314

private def s294 : Rows := qan :: s295
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v294 : Solves s294 := peel qan s295 (by decide) (redraw _ _ v313 (by decide +kernel)) v295

private def c317 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qar,qaN,qdg,qdr,qeo]
  | 1 => [qdt,qdu,qdv,qdx,qdz,qdA,qdB,qdD,qdE,qdF,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdQ,qdW,qeb,qec,qee]
  | 2 => [qaw,qaE,qaM,qbM,qcU,qdb,qeq]
  | 3 => [qaf,qcd,qcT,qdf,qdq,qeg]
  | 4 => [qav,qbH,qcs,qcW,qdd,qdl,qef]
  | 5 => [qag,qaV,qbX,qch,qds,qdw,qdC,qeh]
  | 6 => [qak,qbn,qcZ,qdc,qdk,qej]
  | 7 => [qal,qaI,qaT,qaU,qbA,qdG,qdT,qdZ,qei]
  | 8 => [qbE,qcY,qda,qdn,qel]
  | 9 => [qaa,qaG,qcV,qdi,qdm,qem]
  | 10 => [qah,qbK,qcX,qdh,qdj,qek]
  | 11 => [qab,qbc,qcS,qde,qdp,qen]
  | _ => [qad,qaB,qaD,qck,qcR,qdo,qep]
private def s293 : Rows := qbc :: s294
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v293 : Solves s293 := peel qbc s294 (by decide) (by_colors _ c317 (by decide +kernel)) v294

private def c318 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qec,qee]
  | 1 => [qab,qam,qaJ,qbP,qdb,qdq,qeo]
  | 2 => [qak,qaO,qbq,qcS,qdi,qeq]
  | 3 => [qaG,qch,qcY,qdc,qdn,qeg]
  | 4 => [qav,qaI,qck,qcn,qcs,qcU,qdj,qep]
  | 5 => [qal,qbX,qcT,qdh,qdm,qej]
  | 6 => [qaZ,qba,qbb,qbc,qcZ,qde,qeb,qel]
  | 7 => [qad,qaN,qbH,qcW,qdg,qef]
  | 8 => [qaq,qaw,qda,qdr,qem]
  | 9 => [qai,qbn,qdo,qen]
  | 10 => [qaB,qbM,qcx,qcR,qdl,qei]
  | 11 => [qaT,qbA,qcX,qdd,qdk,qek]
  | _ => [qaM,qbE,qcV,qdf,qdp,qeh]
private def s292 : Rows := qai :: s293
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v292 : Solves s292 := peel qai s293 (by decide) (by_colors _ c318 (by decide +kernel)) v293

private def c319 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaN,qcR,qdi,qdp,qej]
  | 1 => [qab,qah,qds,qdu,qdD,qdE,qdI,qdK,qem]
  | 2 => [qak,qck,qcS,qdg,qdn,qeh]
  | 3 => [qav,qaO,qaW,qbc,qcn,qcU,qdj,qep]
  | 4 => [qaw,qaE,qcY,qda,qdo,qen]
  | 5 => [qbn,qbq,qcW,qde,qef]
  | 6 => [qaf,qam,qaJ,qcZ,qdh,qdk,qei]
  | 7 => [qdt,qdv,qdw,qdx,qdA,qdB,qdF,qdH,qdL,qdM,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qee]
  | 8 => [qbX,qcT,qdq,qek]
  | 9 => [qaM,qbU,qcX,qdc,qeq]
  | 10 => [qaG,qaT,qaU,qbA,qdb,qdm,qeo]
  | 11 => [qaa,qaP,qcV,qdf,qdr,qel]
  | _ => [qaB,qaZ,qba,qdd,qdl,qdz,qeg]
private def s291 : Rows := qbU :: s292
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v291 : Solves s291 := peel qbU s292 (by decide) (by_colors _ c319 (by decide +kernel)) v292

private def c320 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qar,qcS,qdi,qdl,qel]
  | 1 => [qak,qaN,qcX,qdc,qdn,qen]
  | 2 => [qab,qaT,qcT,qdf,qdp,qeg]
  | 3 => [qah,qav,qaI,qds,qdt,qdw,qdx,qem]
  | 4 => [qaf,qai,qaU,qcd,qdd,qdo,qeo]
  | 5 => [qal,qbX,qcY,qde,qeq]
  | 6 => [qbn,qbH,qcW,qdb,qdj,qeh]
  | 7 => [qcA,qcV,qdg,qdk,qef]
  | 8 => [qag,qaD,qaV,qcZ,qda,qdm,qek]
  | 9 => [qdv,qdA,qdB,qdC,qdD,qdF,qdI,qdK,qdL,qdM,qdN,qdO,qdQ,qdT,qeb,qei]
  | 10 => [qad,qaB,qaM,qdu,qdz,qdE,qdG,qdP,qdW]
  | 11 => [qaa,qaG,qcU,qdh,qdr,qej]
  | _ => [qaw,qaE,qbE,qcR,qdq,qep]
private def s290 : Rows := qcA :: s291
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v290 : Solves s290 := peel qcA s291 (by decide) (by_colors _ c320 (by decide +kernel)) v291

private def c321 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qav,qaD,qcW,qdh,qdr,qeh]
  | 1 => [qam,qbX,qcV,qdb,qdm,qem]
  | 2 => [qad,qaB,qaM,qcS,qdf,qdG,qen]
  | 3 => [qcv,qcX,qda,qdk,qei]
  | 4 => [qag,qcT,qdg,qdj,qek]
  | 5 => [qaq,qaN,qcZ,qdl,qep]
  | 6 => [qaG,qaI,qaJ,qch,qcU,qdq,qej]
  | 7 => [qaa,qbn,qbM,qde,qeq]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdx,qdA,qdB,qdC,qdE,qdF,qdH,qdI,qdK,qdM,qdN,qdO,qdP,qdQ,qdW,qec]
  | 9 => [qaw,qbE,qcY,qdo,qdU,qef]
  | 10 => [qal,qbb,qcR,qdd,qdn,qel]
  | 11 => [qaf,qaZ,qdc,qdz,qdL,qeg]
  | _ => [qak,qan,qar,qba,qdi,qdp,qeo]
private def s289 : Rows := qcv :: s290
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v289 : Solves s289 := peel qcv s290 (by decide) (by_colors _ c321 (by decide +kernel)) v290

private def c322 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qai,qaP,qcZ,qdW,qek]
  | 1 => [qds,qdt,qdu,qdw,qdx,qdA,qdB,qdC,qdD,qdE,qdF,qdI,qdK,qdO,qdP,qdQ,qeb,qec,qee]
  | 2 => [qag,qbM,qbP,qcX,qda,qdq,qei]
  | 3 => [qam,qan,qcY,qdi,qdp,qej]
  | 4 => [qab,qaO,qcn,qcW,qdb,qdG,qel]
  | 5 => [qal,qaM,qbH,qcT,qdm,qep]
  | 6 => [qad,qbX,qde,qdk,qeo]
  | 7 => [qbx,qdc,qdr,qdZ,qeg]
  | 8 => [qav,qck,qcR,qdd,qdo,qeh]
  | 9 => [qah,qak,qbK,qcS,qdh,qeq]
  | 10 => [qaw,qbE,qcV,qdf,qdj,qem]
  | 11 => [qaf,qdl,qdv,qdz,qdH,qdL,qdR,qen]
  | _ => [qaN,qbA,qcU,qdg,qdn,qef]
private def s288 : Rows := qbx :: s289
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v288 : Solves s288 := peel qbx s289 (by decide) (by_colors _ c322 (by decide +kernel)) v289

private def c323 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdu,qdv,qdw,qdz,qdC,qdI,qdK,qdL,qdM,qdN,qeb,qem]
  | 1 => [qaq,qaw,qdi,qdj,qeo]
  | 2 => [qbA,qbK,qcW,qdh,qdp,qei]
  | 3 => [qbd,qcX,qde,qdm,qen]
  | 4 => [qag,qbX,qcT,qdd,qdq]
  | 5 => [qaG,qbE,qdn,qdA,qdB,qdT,qeh]
  | 6 => [qck,qcV,qdg,qdo,qef]
  | 7 => [qbn,qcS,qda,qdr,qej]
  | 8 => [qbH,qcs,qcR,qdb,qdl,qel]
  | 9 => [qaB,qaD,qcd,qcU,qdf,qeq]
  | 10 => [qad,qaf,qbM,qcY,qdk,qep]
  | 11 => [qab,qav,qaT,qcZ,qdc,qdZ,qek]
  | _ => [qah,qaE,qds,qdt,qdx,qdD,qdE,qdO,qdW,qec,qee,qeg]
private def s287 : Rows := qbd :: s288
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v287 : Solves s287 := peel qbd s288 (by decide) (by_colors _ c323 (by decide +kernel)) v288

private def c324 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaI,qaJ,qck,qcV,qdm,qep]
  | 1 => [qaB,qaZ,qcT,qda,qdk,qen]
  | 2 => [qab,qbM,qcx,qds,qdv,qdx,qdA,qdL,qdM,qeg]
  | 3 => [qaX,qcX,qdf,qeq]
  | 4 => [qal,qcU,qdi,qdl,qef]
  | 5 => [qbn,qbA,qcW,qdb,qdj,qej]
  | 6 => [qad,qav,qbH,qdz,qdK,qdO,qeb,qek]
  | 7 => [qak,qaw,qcZ,qdd,qdn,qem]
  | 8 => [qam,qbP,qcS,qdh,qdp,qei]
  | 9 => [qaq,qcR,qdc,qdr,qel]
  | 10 => [qdt,qdu,qdw,qdE,qdF,qdG,qdH,qdI,qdN,qdU,qdW,qdZ,qec,qee]
  | 11 => [qbX,qch,qde,qdq,qeo]
  | _ => [qbE,qcY,qdg,qdo,qeh]
private def s286 : Rows := qaX :: s287
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v286 : Solves s286 := peel qaX s287 (by decide) (by_colors _ c324 (by decide +kernel)) v287

theorem done6 : Solves s286 := v286

/- Template 7. Distinguished triples 138 147 036 345 012. -/
private def c350 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qaq,qcX,qdh,qen]
  | 1 => [qaB,qbM,qbN,qcT,qdb,qdm,qem]
  | 2 => [qal,qbH,qcc,qcY,qdc,qdj,qei]
  | 3 => [qak,qaO,qbE,qde,qdp,qeo]
  | 4 => [qay,qbo,qcV,qdi,qdl,qek]
  | 5 => [qaf,qaw,qaZ,qbZ,qcU,qdk,qep]
  | 6 => [qad,qav,qaM,qcZ,qdf,qej]
  | 7 => [qaV,qbA,qcW,qdg,qeq]
  | 8 => [qam,qat,qbj,qcS,qdr,qef]
  | 9 => [qaG,qaI,qby,qbI,qdd,qdq,qeh]
  | 10 => [qah,qaQ,qbW,qcR,qdo,qdF,qeg]
  | 11 => [qck,qcn,qcx,qda,qdn,qdB,qel]
  | _ => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdX,qdZ,qeb,qec,qed,qee]
private def s349 : Rows := [qaa,qad,qaf,qah,qak,qal,qam,qaq,qat,qav,qaw,qay,qaB,qaG,qaI,qaM,qaO,qaQ,qaV,qaZ,qbj,qbo,qby,qbA,qbE,qbH,qbI,qbM,qbN,qbW,qbZ,qcc,qck,qcn,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdX,qdZ,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v349 : Solves s349 := (by_colors _ c350 (by decide +kernel))

private def c351 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qay,qck,qdc,qdn,qeo]
  | 1 => [qbA,qbZ,qcn,qcR,qde,qdk,qek]
  | 2 => [qaf,qaQ,qcW,qdg,qdr,qeh]
  | 3 => [qah,qak,qcY,qdb,qdp,qen]
  | 4 => [qaV,qbM,qcT,qda,qdm,qel]
  | 5 => [qds,qdt,qdv,qdA,qdB,qdD,qdF,qdH,qdI,qdL,qdM,qdO,qdP,qdS,qdZ,qeg]
  | 6 => [qav,qaO,qby,qbN,qdw,qdR,qdX,qej]
  | 7 => [qaa,qaB,qcZ,qdh,qdo,qei]
  | 8 => [qad,qdu,qdz,qdE,qdG,qdK,qdW,qeb,qec,qed,qee,qef]
  | 9 => [qaw,qaM,qbE,qcV,qdf,qeq]
  | 10 => [qbu,qbH,qbI,qcU,qdl,qep]
  | 11 => [qam,qbW,qcc,qcS,qdd,qdq]
  | _ => [qaq,qat,qcX,qdi,qdj,qem]
private def s348 : Rows := qbu :: s349
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v348 : Solves s348 := peel qbu s349 (by decide) (by_colors _ c351 (by decide +kernel)) v349

private def c352 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qbu,qbH,qcR,qdd,qdk,qeh]
  | 1 => [qaw,qaV,qcZ,qdf,qdj]
  | 2 => [qaM,qbE,qcT,qde,qdp,qek]
  | 3 => [qah,qay,qcY,qdo,qdU,qen]
  | 4 => [qbW,qbZ,qcc,qdw,qdE,qdF,qdG,qed,qem]
  | 5 => [qaq,qck,qcS,qda,qdl,qel]
  | 6 => [qav,qaZ,qby,qbI,qdc,qdm,qeo]
  | 7 => [qak,qaS,qbN,qdg,qdI,qdK,qej]
  | 8 => [qaa,qbM,qcx,qcX,qdn,qep]
  | 9 => [qaf,qbj,qbA,qcW,qdb,qeq]
  | 10 => [qds,qdt,qdu,qdv,qdA,qdB,qdD,qdH,qdL,qdM,qdN,qdO,qdP,qdV,qdW,qdX,qdZ,qeb,qec,qee,qei]
  | 11 => [qal,qaI,qcV,qdi,qdq,qef]
  | _ => [qam,qaB,qcU,qdh,qdr,qeg]
private def s347 : Rows := qaS :: s348
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v347 : Solves s347 := peel qaS s348 (by decide) (by_colors _ c352 (by decide +kernel)) v348

private def c353 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qbj,qcT,qdr,qdZ,qef]
  | 1 => [qam,qay,qbo,qcS,qdi,qeq]
  | 2 => [qaM,qbE,qdf,qdl,qel]
  | 3 => [qaE,qbM,qbN,qcY,qdm,qeg]
  | 4 => [qaf,qbW,qdc,qdv,qdz,qdH,qem]
  | 5 => [qak,qck,qcn,qcV,qdb,qdp,qei]
  | 6 => [qds,qdt,qdu,qdw,qdA,qdB,qdE,qdF,qdG,qdI,qdK,qdN,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdX,qeb,qec,qee]
  | 7 => [qal,qaI,qbA,qcR,qdd,qdq,qej]
  | 8 => [qad,qaV,qcZ,qdg,qed,qek]
  | 9 => [qaG,qaO,qbH,qda,qdk,qeo]
  | 10 => [qby,qbI,qcX,qdh,qdo,qeh]
  | 11 => [qaa,qaZ,qbu,qcx,qcU,qdn,qep]
  | _ => [qav,qaQ,qaS,qcW,qde,qdj,qen]
private def s346 : Rows := qaE :: s347
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v346 : Solves s346 := peel qaE s347 (by decide) (by_colors _ c353 (by decide +kernel)) v347

private def c354 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbj,qbo,qbu,qcT,qde,qdr,qeg]
  | 1 => [qad,qaV,qbM,qdg,qdj]
  | 2 => [qaM,qbW,qbZ,qcc,qcS,qdm,qep]
  | 3 => [qav,qaZ,qcZ,qda,qdl,qej]
  | 4 => [qay,qck,qcn,qcx,qdb,qdn,qeo]
  | 5 => [qaB,qbE,qcY,qdc,qdo,qef]
  | 6 => [qaO,qaS,qbH,qbI,qcX,qdf,qeq]
  | 7 => [qan,qaQ,qcV,qdp,qen]
  | 8 => [qah,qdt,qdu,qdE,qdK,qdN,qdO,qdU,qdX,qec,qed,qee,qei]
  | 9 => [qds,qdv,qdw,qdz,qdA,qdB,qdD,qdI,qdL,qdM,qdP,qdR,qdS,qdV,qdW,qdZ,qeb,qek]
  | 10 => [qaw,qaE,qby,qcW,qdd,qdk,qem]
  | 11 => [qaf,qaG,qcU,qdi,qdq,qeh]
  | _ => [qaq,qbA,qcR,qdh,qel]
private def s345 : Rows := qan :: s346
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v345 : Solves s345 := peel qan s346 (by decide) (by_colors _ c354 (by decide +kernel)) v346

private def c355 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qaO,qaS,qcV,qdg,qdr,qeg]
  | 1 => [qaG,qaI,qbu,qdv,qdA,qdB,qdD,qdW,qdZ,qeb,qei]
  | 2 => [qam,qan,qde,qdp,qdM,qen]
  | 3 => [qav,qaZ,qbA,qcU,qdn]
  | 4 => [qaQ,qbW,qcc,qcW,qdb,qdl,qef]
  | 5 => [qaf,qbj,qbE,qcT,qdf,qeq]
  | 6 => [qaa,qaB,qcY,qdi,qdm,qek]
  | 7 => [qal,qaw,qaE,qbZ,qcR,qdd,qem]
  | 8 => [qds,qdt,qdu,qdw,qdz,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdR,qdS,qdU,qdV,qec,qed,qej]
  | 9 => [qad,qaV,qbM,qcX,qdj,qep]
  | 10 => [qaq,qcl,qdc,qdk,qeo]
  | 11 => [qay,qbH,qcS,qdh,qdo,qeh]
  | _ => [qah,qat,qcZ,qda,qdq,qel]
private def s344 : Rows := qcl :: s345
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v344 : Solves s344 := peel qcl s345 (by decide) (by_colors _ c355 (by decide +kernel)) v345

private def c356 (i : Fin 13) : Rows := match i.val with
  | 0 => [qay,qbH,qcY,qdb,qdl,qek]
  | 1 => [qal,qaO,qaS,qcn,qcR,qde,qeq]
  | 2 => [qah,qbM,qcx,qdg,qdm,qef]
  | 3 => [qaf,qaG,qcZ,qdc,qdq,qeg]
  | 4 => [qaQ,qbA,qbZ,qda,qdo,qeo]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdD,qdE,qdF,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qdZ,qeb,qec,qed,qee]
  | 6 => [qam,qan,qck,qcX,qdn,qei]
  | 7 => [qak,qbs,qcT,qdd,qen]
  | 8 => [qaZ,qbE,qcV,qdj,qdB,qeh]
  | 9 => [qad,qaM,qbW,qdf,qdG,qej]
  | 10 => [qaq,qat,qcS,qdi,qdp,qem]
  | 11 => [qaw,qby,qbI,qbN,qcl,qcU,qdk,qep]
  | _ => [qaa,qcW,qdh,qdr,qel]
private def s343 : Rows := qbs :: s344
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v343 : Solves s343 := peel qbs s344 (by decide) (by_colors _ c356 (by decide +kernel)) v344

private def c357 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdM,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdX,qdZ,qeb,qee]
  | 1 => [qav,qaZ,qbH,qbI,qdd,qeh]
  | 2 => [qad,qaS,qcg,qdb,qdj,qeo]
  | 3 => [qbj,qbs,qbA,qcW,qda,qeq]
  | 4 => [qak,qaO,qcn,qcS,qde,qdm,qel]
  | 5 => [qaf,qaw,qbE,qds,qdL,qem]
  | 6 => [qaa,qan,qcV,qdh,qdp,qen]
  | 7 => [qal,qaB,qaQ,qcR,qdl,qep]
  | 8 => [qaq,qat,qcX,qdi,qdq,qef]
  | 9 => [qaM,qbo,qcZ,qdc,qdo,qej]
  | 10 => [qah,qaE,qby,qcY,qdf,qdk,qei]
  | 11 => [qay,qaV,qcT,qdr,qek]
  | _ => [qam,qck,qcl,qcU,qdg,qdn,qeg]
private def s342 : Rows := qcg :: s343
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v342 : Solves s342 := peel qcg s343 (by decide) (by_colors _ c357 (by decide +kernel)) v343

private def c358 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaI,qcg,qdd,qdj,qem]
  | 1 => [qad,qaV,qbs,qda,qdr,qdX,qek]
  | 2 => [qaw,qbE,qcY,qde,qdo,qef]
  | 3 => [qaa,qaq,qcX,qdh,qen]
  | 4 => [qam,qck,qcl,qcV,qdb,qdm,qel]
  | 5 => [qak,qan,qaB,qbN,qcU,qdq,qep]
  | 6 => [qaf,qav,qaQ,qcZ,qdf,qec,qeh]
  | 7 => [qaZ,qbW,qcR,qdc,qeq]
  | 8 => [qay,qbM,qcx,qcT,qdn,qeg]
  | 9 => [qal,qaO,qaS,qby,qdp,qeo]
  | 10 => [qbj,qbo,qbu,qcS,qdi,qdl,qej]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qed,qee]
  | _ => [qaM,qbK,qcW,qdg,qdk,qei]
private def s341 : Rows := qbK :: s342
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v341 : Solves s341 := peel qbK s342 (by decide) (by_colors _ c358 (by decide +kernel)) v342

private def c359 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qcS,qdg,qdl,qen]
  | 1 => [qal,qaQ,qcT,qde,qdr,qel]
  | 2 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdS,qdV,qdW,qdX,qdZ,qeb,qec,qed,qee]
  | 3 => [qaf,qav,qaO,qaS,qcn,qds,qdR,qek]
  | 4 => [qaa,qbM,qcX,qdn,qem]
  | 5 => [qba,qbA,qbK,qbZ,qdb,qdm,qeo]
  | 6 => [qah,qat,qbj,qcR,qdi,qeq]
  | 7 => [qam,qaV,qcZ,qdd,qdp,qef]
  | 8 => [qaw,qbE,qcW,qda,qdq,qej]
  | 9 => [qaB,qaE,qbs,qby,qcU,qdo,qep]
  | 10 => [qay,qck,qcV,qdf,qdk,qeh]
  | 11 => [qaG,qaI,qbH,qbI,qcY,qdc,qei]
  | _ => [qad,qbW,qcc,qcg,qdh,qdj,qeg]
private def s340 : Rows := qba :: s341
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v340 : Solves s340 := peel qba s341 (by decide) (by_colors _ c359 (by decide +kernel)) v341

private def c360 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qaZ,qba,qcT,qdi,qdm,qej]
  | 1 => [qak,qaB,qcc,qcU,qdh,qdl,qeg]
  | 2 => [qam,qaV,qbW,qds,qed,qef]
  | 3 => [qad,qby,qbI,qcl,qdb,qdo,qdG,qel]
  | 4 => [qaf,qbA,qcW,qdq,qep]
  | 5 => [qaG,qaI,qck,qcR,qde,qeh]
  | 6 => [qal,qaM,qbH,qbK,qdd,qdp,qeo]
  | 7 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdH,qdI,qdK,qdM,qdN,qdO,qdP,qdS,qdU,qdW,qdX,qdZ,qeb,qec,qee]
  | 8 => [qaq,qat,qcX,qda,qdr,qem]
  | 9 => [qaa,qan,qaQ,qcZ,qdg,qeq]
  | 10 => [qbm,qbE,qcV,qdj,qek]
  | 11 => [qbM,qbN,qcg,qcx,qcS,qdc,qdn,qei]
  | _ => [qah,qay,qcY,qdf,qdk,qen]
private def s339 : Rows := qbm :: s340
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v339 : Solves s339 := peel qbm s340 (by decide) (by_colors _ c360 (by decide +kernel)) v340

private def c361 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qck,qcl,qcV,qdg,qdk,qek]
  | 1 => [qaw,qaE,qby,qdq,qdO,qdS,qdU,qeg]
  | 2 => [qay,qbo,qcZ,qde,qdo,qeh]
  | 3 => [qal,qaB,qaO,qaS,qcc,qds,qef]
  | 4 => [qbj,qbm,qbs,qbu,qcR,qdd,qen]
  | 5 => [qaa,qaQ,qbH,qcX,qdf,qeq]
  | 6 => [qav,qaZ,qba,qcT,qdi,qdm,qej]
  | 7 => [qaM,qbP,qcU,qdb,qdn,qel]
  | 8 => [qaq,qcS,qda,qdr,qem]
  | 9 => [qah,qak,qbE,qdh,qdp,qeo]
  | 10 => [qaV,qbW,qcW,qdc,qdj,qei]
  | 11 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdK,qdL,qdM,qdN,qdP,qdR,qdV,qdW,qdX,qeb,qed,qee]
  | _ => [qaf,qaG,qaI,qbI,qcY,qdl,qep]
private def s338 : Rows := qbP :: s339
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v338 : Solves s338 := peel qbP s339 (by decide) (by_colors _ c361 (by decide +kernel)) v339

private def c362 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaV,qbA,qcR,qdf,qdF,qel]
  | 1 => [qbW,qbZ,qcc,qcg,qcY,qdd,qdk,qef]
  | 2 => [qak,qaw,qaE,qdi,qdq,qeo]
  | 3 => [qah,qby,qdg,qdo,qdN,qei]
  | 4 => [qbj,qbE,qcT,qda,qdn,qek]
  | 5 => [qaM,qbo,qbH,qbK,qcW,qdb,qeq]
  | 6 => [qav,qaI,qaQ,qcZ,qde,qdj,qeh]
  | 7 => [qaB,qbs,qbM,qbN,qcU,qdl,qep]
  | 8 => [qaf,qal,qbI,qcX,qdc,qdm,qem]
  | 9 => [qaa,qaq,qdh,qdp,qen]
  | 10 => [qay,qbc,qcS,qdr,qej]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdG,qdI,qdK,qdL,qdM,qdO,qdP,qdS,qdV,qdW,qdX,qdZ,qeb,qec,qed,qee]
  | _ => [qad,qaG,qck,qcl,qcV,qeg]
private def s337 : Rows := qbc :: s338
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v337 : Solves s337 := peel qbc s338 (by decide) (by_colors _ c362 (by decide +kernel)) v338

private def c363 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qaE,qaZ,qba,qbK,qcU,qeq]
  | 1 => [qak,qaV,qbN,qcT,qdm,qdz,qel]
  | 2 => [qaO,qaS,qby,qbI,qdb,qdp,qek]
  | 3 => [qaB,qbE,qcY,qdf,qdl,qef]
  | 4 => [qaG,qaI,qaQ,qcZ,qdc,qdZ,qej]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdA,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qeb,qec]
  | 6 => [qav,qbM,qbP,qda,qdn,qdB,qei]
  | 7 => [qaa,qan,qcE,qcV,qep]
  | 8 => [qam,qat,qbc,qcR,qdg,qdk,qen]
  | 9 => [qad,qaf,qal,qdh,qdr,qeo]
  | 10 => [qay,qbA,qcW,qde,qdq,qeg]
  | 11 => [qaM,qbH,qcX,qdd,qdo,qeh]
  | _ => [qaq,qaw,qcS,qdi,qdj,qem]
private def s336 : Rows := qcE :: s337
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v336 : Solves s336 := peel qcE s337 (by decide) (by_colors _ c363 (by decide +kernel)) v337

private def c364 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qaq,qcZ,qdg,qem]
  | 1 => [qaO,qaS,qbW,qcc,qcS,qdo,qef]
  | 2 => [qak,qaQ,qbN,qdc,qdp,qej]
  | 3 => [qds,qdt,qdu,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdK,qdM,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdX,qdZ,qeb,qec,qed,qee]
  | 4 => [qaV,qbs,qcW,qda,qdr,qeh]
  | 5 => [qck,qcl,qcn,qcx,qcE,qdd,qdn,qeo]
  | 6 => [qal,qbH,qbK,qcU,qdh,qdj,qel]
  | 7 => [qaf,qbj,qbM,qcT,qdv,qei]
  | 8 => [qaJ,qcV,qdb,qdq,qen]
  | 9 => [qah,qaM,qba,qcX,qdi,qdm,qeg]
  | 10 => [qay,qbo,qbA,qde,qdk,qek]
  | 11 => [qaB,qaZ,qbE,qcR,qdl,qep]
  | _ => [qad,qav,qby,qbI,qcY,qdf,qeq]
private def s335 : Rows := qaJ :: s336
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v335 : Solves s335 := peel qaJ s336 (by decide) (by_colors _ c364 (by decide +kernel)) v336

private def c365 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qbj,qbE,qdf,qdl,qeo]
  | 1 => [qaq,qaO,qcX,qda,qdk,qen]
  | 2 => [qav,qaI,qaQ,qcT,qdi,qdj,qej]
  | 3 => [qaG,qbA,qcV,qdb,qdm,qem]
  | 4 => [qad,qal,qaS,qcZ,qde,qel]
  | 5 => [qaE,qcy,qdu,qdD,qdL,qdM,qei]
  | 6 => [qds,qdt,qdv,qdw,qdz,qdA,qdB,qdE,qdG,qdH,qdI,qdK,qdN,qdO,qdR,qdS,qdV,qdW,qdZ,qeb,qed]
  | 7 => [qah,qay,qbK,qcW,qdq,qep]
  | 8 => [qaB,qbs,qcc,qdo,qeh]
  | 9 => [qaa,qbH,qcU,qdh,qdp,qek]
  | 10 => [qaw,qaJ,qbm,qbZ,qcS,qdd,qdn,qef]
  | 11 => [qaV,qbW,qcR,qdc,qeq]
  | _ => [qam,qat,qcY,qdg,qdr,qeg]
private def s334 : Rows := qcy :: s335
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v334 : Solves s334 := peel qcy s335 (by decide) (by_colors _ c365 (by decide +kernel)) v335

private def c366 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaZ,qbc,qbu,qcx,qdB,qdU,qei]
  | 1 => [qak,qaV,qcU,qdg,qdr,qeh]
  | 2 => [qav,qby,qcT,qdh,qdm,qek]
  | 3 => [qaG,qaO,qbE,qda,qdt,qej]
  | 4 => [qaa,qcW,qdi,qdp,qem]
  | 5 => [qam,qan,qbj,qcZ,qeq]
  | 6 => [qaQ,qaS,qbM,qbN,qcX,qdk,qep]
  | 7 => [qcf,qcY,qdd,qdo,qef]
  | 8 => [qaM,qba,qcl,qcy,qcV,qdb,qdl,qel]
  | 9 => [qaq,qcR,qdc,qdq,qeg]
  | 10 => [qds,qdu,qdv,qdw,qdz,qdA,qdE,qdF,qdG,qdH,qdI,qdK,qdN,qdO,qdP,qdR,qdS,qdV,qdW,qdX,qec,qee]
  | 11 => [qad,qal,qaI,qck,qde,qdj,qeo]
  | _ => [qay,qbo,qcS,qdf,qdn,qen]
private def s333 : Rows := qcf :: s334
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v333 : Solves s333 := peel qcf s334 (by decide) (by_colors _ c366 (by decide +kernel)) v334

private def c367 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaX,qcW,qdr,qel]
  | 1 => [qaq,qby,qcT,qdb,qdp,qem]
  | 2 => [qam,qaB,qbE,qda,qdq,qeo]
  | 3 => [qad,qbu,qcg,qcx,qcE,qcR,qdn,qep]
  | 4 => [qbj,qbM,qbN,qbP,qcU,qde,qeg]
  | 5 => [qav,qbH,qcY,qdf,qdm,qeh]
  | 6 => [qbW,qbZ,qcc,qcS,qdh,qdj,qek]
  | 7 => [qaZ,qbA,qcX,qdd,qdk,qef]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdF,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdS,qdU,qdV,qdZ,qec,qed]
  | 9 => [qaw,qdo,qdE,qdG,qen]
  | 10 => [qaG,qaI,qaJ,qdi,qdW,qdX,qeb,qee,qei]
  | 11 => [qal,qay,qck,qcV,qdc,qeq]
  | _ => [qak,qaQ,qcZ,qdg,qdl,qej]
private def s332 : Rows := qaX :: s333
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v332 : Solves s332 := peel qaX s333 (by decide) (by_colors _ c367 (by decide +kernel)) v333

private def c368 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbj,qbE,qcT,qda,qeq]
  | 1 => [qaa,qbM,qcx,qcU,qdp,qep]
  | 2 => [qaw,qaV,qcW,qdi,qdj,qei]
  | 3 => [qaL,qcZ,qdh,qdl]
  | 4 => [qaO,qaS,qbm,qcn,qcR,qdf,qdn,qeg]
  | 5 => [qam,qbH,qdg,qdq,qeo]
  | 6 => [qaZ,qbc,qby,qcS,qde,qdm,qel]
  | 7 => [qal,qaQ,qbW,qds,qdA,qdG,qed,qeh]
  | 8 => [qdt,qdu,qdv,qdw,qdz,qdE,qdH,qdI,qdK,qdL,qdO,qdP,qdR,qdS,qdU,qdV,qdZ,qee,qej]
  | 9 => [qck,qcl,qcE,qcV,qdc,qdD,qek]
  | 10 => [qbA,qbK,qbP,qbZ,qcY,qdd,qdk,qef]
  | 11 => [qah,qaM,qcX,qdb,qdo,qen]
  | _ => [qad,qav,qdr,qdW,qdX,qeb,qec,qem]
private def s331 : Rows := qaL :: s332
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v331 : Solves s331 := peel qaL s332 (by decide) (by_colors _ c368 (by decide +kernel)) v332

private def c369 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcO,qcT,qdb,qdm,qej]
  | 1 => [qay,qaV,qdi,qdl,qeo]
  | 2 => [qaa,qan,qcZ,qdd,qdn,qel]
  | 3 => [qaw,qbH,qbI,qcU,qdf,qdk,qem]
  | 4 => [qam,qat,qby,qcX,qdh,qeq]
  | 5 => [qad,qak,qaB,qcS,qdq,qep]
  | 6 => [qaM,qdu,qdA,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdM,qdP,qdW,qeb,qei]
  | 7 => [qav,qbA,qcY,qde,qdj,qek]
  | 8 => [qaf,qaO,qaS,qaX,qcW,qdg,qen]
  | 9 => [qaq,qcR,qdr,qdX,qeh]
  | 10 => [qah,qaE,qaQ,qbK,qda,qdo,qdF,qeg]
  | 11 => [qal,qds,qdt,qdv,qdw,qdz,qdB,qdO,qdR,qdS,qdZ]
  | _ => [qbE,qcV,qdc,qdp,qef]
private def s330 : Rows := qcO :: s331
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v330 : Solves s330 := peel qcO s331 (by decide) (by_colors _ c369 (by decide +kernel)) v331

private def c370 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qcH,qcW,qdm,qep]
  | 1 => [qaq,qat,qcR,qdi,qdq,qeg]
  | 2 => [qah,qav,qaI,qdh,qdj,qdP,qen]
  | 3 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdN,qdO,qdS,qdX]
  | 4 => [qay,qaV,qcZ,qdf,qec,qeh]
  | 5 => [qaG,qaM,qbE,qcV,qdc,qeq]
  | 6 => [qad,qal,qcY,qdg,qdr,qef]
  | 7 => [qaQ,qbM,qcX,qda,qdk,qej]
  | 8 => [qak,qaB,qaL,qba,qbN,qdb,qdl,qeo]
  | 9 => [qbH,qbI,qcS,qdd,qdo,qel]
  | 10 => [qby,qcT,qde,qdp,qek]
  | 11 => [qaa,qaZ,qds,qdM,qdU,qdW,qeb,qei]
  | _ => [qam,qan,qcU,qdn,qem]
private def s329 : Rows := qcH :: s330
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v329 : Solves s329 := peel qcH s330 (by decide) (by_colors _ c370 (by decide +kernel)) v330

private def c371 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdt,qdu,qdv,qdw,qdz,qdG,qdK,qdN,qdO,qdP,qdS,qdV,qdW,qdX,qej]
  | 1 => [qak,qaB,qaL,qbs,qcc,qdl,qeo]
  | 2 => [qal,qbW,qcV,qdh,qdm,qef]
  | 3 => [qaf,qcA,qdb,qdp,qei]
  | 4 => [qbj,qbH,qbI,qcW,qdd,qeh]
  | 5 => [qaq,qcS,qdc,qdj,qel]
  | 6 => [qaa,qcZ,qdg,qdq,qek]
  | 7 => [qay,qbo,qcT,qde,qdk,qen]
  | 8 => [qaw,qaE,qbE,qcY,qda,qeq]
  | 9 => [qaQ,qds,qdA,qdB,qdD,qdE,qdF,qdI,qdL,qdM,qeb,qed,qeg]
  | 10 => [qaG,qaI,qaM,qcU,qdi,qdn]
  | 11 => [qad,qaV,qby,qcX,qdo,qep]
  | _ => [qah,qav,qcR,qdf,qdr,qem]
private def s328 : Rows := qcA :: s329
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v328 : Solves s328 := peel qcA s329 (by decide) (by_colors _ c371 (by decide +kernel)) v329

private def c372 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcj,qcU,qdh,qdj]
  | 1 => [qay,qbH,qcW,qdc,qdk,qem]
  | 2 => [qbj,qbo,qcT,qdi,qdo,qej]
  | 3 => [qak,qbE,qcX,qde,qdq,qeh]
  | 4 => [qaa,qck,qcV,qdd,qdp,qek]
  | 5 => [qav,qaQ,qaS,qcR,qdn,qep]
  | 6 => [qad,qaf,qdu,qdB,qdE,qdG,qdK,qdO,qdU,qdV,qen]
  | 7 => [qaV,qaX,qbs,qcZ,qdf,qeq]
  | 8 => [qah,qaM,qba,qcl,qdb,qdm,qeo]
  | 9 => [qal,qaB,qcY,qdR,qdS,qee,qef]
  | 10 => [qaq,qaO,qda,qdr,qdX,qel]
  | 11 => [qaZ,qby,qbI,qcS,qdg,qdl,qei]
  | _ => [qds,qdt,qdv,qdw,qdz,qdA,qdD,qdF,qdI,qdM,qdP,qdW,qeb,qeg]
private def s327 : Rows := qcj :: s328
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v327 : Solves s327 := peel qcj s328 (by decide) (by_colors _ c372 (by decide +kernel)) v328

private def c373 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qbH,qcX,qdh,qdj,qeh]
  | 1 => [qbI,qbK,qcc,qcS,qdu,qdG,qem]
  | 2 => [qaf,qaQ,qcW,qdc,qdr,qel]
  | 3 => [qak,qaB,qbE,qcY,qdl,qep]
  | 4 => [qad,qck,qda,qdo,qej]
  | 5 => [qah,qay,qcZ,qdb,qdq,qek]
  | 6 => [qdt,qdv,qdE,qdF,qdM,qdS,qdW,qdX,qdZ,qeb,qed,qee,qeg]
  | 7 => [qav,qby,qbN,qcl,qcV,qdd,qeq]
  | 8 => [qaa,qcU,qde,qdp,qen]
  | 9 => [qbM,qds,qdw,qdz,qdA,qdB,qdD,qdI,qdK,qdO,qdP,qec]
  | 10 => [qbw,qcR,qdi,qdn,qei]
  | 11 => [qaV,qbW,qcT,qdf,qdm,qef]
  | _ => [qaq,qaM,qbA,qdg,qdk,qeo]
private def s326 : Rows := qbw :: s327
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v326 : Solves s326 := peel qbw s327 (by decide) (by_colors _ c373 (by decide +kernel)) v327

private def c374 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdt,qdu,qdw,qdB,qdG,qdM,qdO,qdS,qeb]
  | 1 => [qds,qdv,qdz,qdA,qdE,qdF,qdI,qdK,qdW,qdX,qem]
  | 2 => [qad,qbH,qcY,qda,qdP,qek]
  | 3 => [qaf,qal,qbI,qcU,qdc,qeq]
  | 4 => [qaa,qcV,qdi,qdm,qel]
  | 5 => [qaB,qbE,qcW,qdh,qdj,qeh]
  | 6 => [qah,qak,qcX,qdd,qdq,qen]
  | 7 => [qav,qaQ,qde,qdl,qdD,qef]
  | 8 => [qcS,qdf,qdr,qei]
  | 9 => [qcQ,qcR,qdn,qeg]
  | 10 => [qay,qaV,qcT,qdo,qep]
  | 11 => [qaM,qcZ,qdg,qdk,qej]
  | _ => [qaq,qby,qdb,qdp,qeo]
private def s325 : Rows := qcQ :: s326
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v325 : Solves s325 := peel qcQ s326 (by decide) (by_colors _ c374 (by decide +kernel)) v326

theorem done7 : Solves s325 := v325

/- Template 8. Distinguished triples 146 036 678 345 012. -/
private def c393 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qay,qcS,qdf,qdq,qen]
  | 1 => [qam,qaJ,qbH,qbI,qcU,qdb,qem]
  | 2 => [qaq,qby,qcX,qdh,qdk,qeh]
  | 3 => [qad,qal,qcE,qdn,qef]
  | 4 => [qaf,qbM,qbO,qcY,qdg,qdl,qei]
  | 5 => [qac,qak,qaw,qba,qbN,qds,qdy,qdL,qej]
  | 6 => [qaN,qaR,qbb,qbA,qbK,qda,qdp,qeo]
  | 7 => [qaG,qaT,qaU,qcT,qdd,qdr,qeg]
  | 8 => [qaD,qaQ,qcZ,qdc,qdj,qek]
  | 9 => [qaa,qaZ,qcV,qdi,qdm,qel]
  | 10 => [qaO,qaS,qaW,qbz,qcR,qdo,qep]
  | 11 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec]
  | _ => [qaM,qbC,qbE,qbF,qcW,qde,qeq]
private def s392 : Rows := [qaa,qac,qad,qaf,qah,qak,qal,qam,qaq,qaw,qay,qaD,qaG,qaJ,qaM,qaN,qaO,qaQ,qaR,qaS,qaT,qaU,qaW,qaZ,qba,qbb,qby,qbz,qbA,qbC,qbE,qbF,qbH,qbI,qbK,qbM,qbN,qbO,qcE,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v392 : Solves s392 := (by_colors _ c393 (by decide +kernel))

private def c394 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qdu,qdy,qdA,qdO,qdS,qdT,qdW,qdY,qea,qeh]
  | 1 => [qaq,qaN,qcZ,qdg,qdl,qef]
  | 2 => [qah,qaM,qbK,qcW,qdb,qdm,qel]
  | 3 => [qac,qaw,qaR,qda,qdr,qej]
  | 4 => [qay,qbA,qcV,qdk,qem]
  | 5 => [qam,qaD,qcY,qdi,qdj,qei]
  | 6 => [qaT,qaU,qbC,qbE,qbF,qcX,qdf,qeq]
  | 7 => [qaa,qcU,qde,qdq,qen]
  | 8 => [qad,qal,qbH,qbI,qdh,qdp,qeo]
  | 9 => [qaQ,qby,qcS,qdc,qdn,qek]
  | 10 => [qds,qdt,qdv,qdw,qdz,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdP,qdQ,qdR,qdX,qdZ,qeb]
  | 11 => [qaf,qcO,qcT,qdd,qeg]
  | _ => [qaO,qaS,qaW,qbz,qcR,qdo,qep]
private def s391 : Rows := qcO :: s392
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v391 : Solves s391 := peel qcO s392 (by decide) (by_colors _ c394 (by decide +kernel)) v392

private def c395 (i : Fin 13) : Rows := match i.val with
  | 0 => [qay,qaO,qbH,qcS,qdf,qeq]
  | 1 => [qaZ,qba,qbb,qbA,qdd,qdn,qeo]
  | 2 => [qaG,qbz,qbE,qcV,qdh,qdT,qef]
  | 3 => [qaf,qaQ,qcW,qdc,qdk,qel]
  | 4 => [qaw,qaN,qaR,qda,qdr,qdX,qej]
  | 5 => [qac,qby,qbI,qbN,qcY,qdp,qep]
  | 6 => [qak,qcE,qcT,qde,qdm,qeg]
  | 7 => [qds,qdt,qdu,qdv,qdw,qdy,qdA,qdB,qdE,qdF,qdG,qdI,qdL,qdN,qdO,qdP,qdQ,qdR,qdS,qdU,qdW,qdY,qdZ,qeb,qec]
  | 8 => [qbM,qbO,qcO,qdj,qeh]
  | 9 => [qat,qcR,qdb,qdq,qen]
  | 10 => [qaD,qaM,qcU,qdi,qea,qek]
  | 11 => [qaa,qbC,qcX,qdo,qem]
  | _ => [qal,qaT,qaU,qcZ,qdg,qdl,qei]
private def s390 : Rows := qat :: s391
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v390 : Solves s390 := peel qat s391 (by decide) (by_colors _ c395 (by decide +kernel)) v391

private def c396 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qal,qbI,qcU,qdc,qem]
  | 1 => [qaq,qcH,qda,qdk,qeo]
  | 2 => [qaQ,qbM,qbO,qcX,qde,qeq]
  | 3 => [qam,qat,qby,qcS,qdq,qel]
  | 4 => [qak,qaD,qba,qbN,qdm,qep]
  | 5 => [qac,qbH,qcW,qdE,qdH,qdN,qdU,qef]
  | 6 => [qaN,qaR,qbb,qcR,qdi,qdn,qeh]
  | 7 => [qad,qaM,qaU,qcZ,qdg,qdo,qeg]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdF,qdG,qdI,qdO,qdP,qdQ,qdS,qdT,qdW,qdX,qdY,qea,qeb,qec]
  | 9 => [qay,qaT,qcT,qdb,qdr,qek]
  | 10 => [qaG,qbC,qbE,qdh,qdl,qej]
  | 11 => [qaa,qaZ,qcV,qdd,qdp,qen]
  | _ => [qah,qbz,qcY,qdf,qdj,qei]
private def s389 : Rows := qcH :: s390
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v389 : Solves s389 := peel qcH s390 (by decide) (by_colors _ c396 (by decide +kernel)) v390

private def c397 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcE,qcH,qcO,qcV,qdb,qeq]
  | 1 => [qad,qaN,qbH,qbI,qdg,qeo]
  | 2 => [qah,qay,qcS,qdh,qdr,qek]
  | 3 => [qaD,qaZ,qcR,qdi,qdm,qeh]
  | 4 => [qaQ,qaR,qby,qcX,qdc,qdo,qej]
  | 5 => [qaT,qaU,qbC,qbE,qbF,qcW,qdp,qep]
  | 6 => [qaw,qdt,qdA,qdB,qdE,qdL,qdP,qdT,qdU,qdW,qdX,qeb,qei]
  | 7 => [qac,qaM,qbM,qcT,qdn,qdD,qel]
  | 8 => [qaf,qds,qdu,qdv,qdw,qdy,qdz,qdI,qdN,qdO,qdQ,qdR,qdS,qdY,qdZ,qea,qec]
  | 9 => [qaq,qbz,qda,qdl,qem]
  | 10 => [qaO,qaS,qaW,qcZ,qdf,qdk,qef]
  | 11 => [qan,qcU,qde,qdq,qen]
  | _ => [qaG,qbA,qbK,qcY,qdd,qdj,qeg]
private def s388 : Rows := qan :: s389
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v388 : Solves s388 := peel qan s389 (by decide) (by_colors _ c397 (by decide +kernel)) v389

private def c398 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qcE,qcH,qcU,qdb,qeq]
  | 1 => [qbT,qcX,qda,qdl,qem]
  | 2 => [qah,qaZ,qba,qdu,qdw,qdy,qdU,qdY,qel]
  | 3 => [qad,qaM,qcS,qdf,qdp,qej]
  | 4 => [qaf,qaU,qbz,qcT,qdg,qdo,qei]
  | 5 => [qaD,qaQ,qcW,qdi,qdj,qeh]
  | 6 => [qaN,qaR,qbb,qcZ,qdc,qdn,qef]
  | 7 => [qaa,qan,qcV,qdd,qdq,qen]
  | 8 => [qac,qam,qaJ,qdh,qdr,qeo]
  | 9 => [qay,qbA,qcY,qde,qdk,qek]
  | 10 => [qal,qaw,qaT,qcR,qdm,qep]
  | 11 => [qaG,qaO,qaS,qaW,qby,qds,qdN,qdR,qdX,qeg]
  | _ => [qdt,qdv,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdO,qdP,qdQ,qdS,qdT,qdW,qdZ]
private def s387 : Rows := qbT :: s388
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v387 : Solves s387 := peel qbT s388 (by decide) (by_colors _ c398 (by decide +kernel)) v388

private def c399 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qat,qcE,qcS,qda,qeq]
  | 1 => [qbB,qcX,qde,qdq,qek]
  | 2 => [qaO,qaS,qbH,qdb,qdo,qel]
  | 3 => [qaf,qam,qaJ,qcU,qdh,qen]
  | 4 => [qac,qak,qaw,qba,qcZ,qdW,qej]
  | 5 => [qaq,qaN,qbT,qcT,qdp,qep]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qea,qeb,qec]
  | 7 => [qaT,qaU,qaW,qbM,qdd,qdk,qeo]
  | 8 => [qah,qaQ,qaR,qcW,qdg,qdr,qef]
  | 9 => [qal,qay,qcV,qdi,qdl,qem]
  | 10 => [qaG,qaM,qbC,qdc,qdn,qdD,qeg]
  | 11 => [qaD,qcY,qdf,qdj,qei]
  | _ => [qaZ,qbb,qcO,qcR,qdm,qeh]
private def s386 : Rows := qbB :: s387
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v386 : Solves s386 := peel qbB s387 (by decide) (by_colors _ c399 (by decide +kernel)) v387

private def c400 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbg,qcZ,qdg,qdj,qeg]
  | 1 => [qaf,qcE,qcS,qdd,qdo,qeh]
  | 2 => [qaa,qcU,qdi,qdn,qek]
  | 3 => [qay,qbM,qdc,qdk,qej]
  | 4 => [qad,qaD,qcW,qdr,qec,qef]
  | 5 => [qal,qaO,qcH,qcV,qda,qeq]
  | 6 => [qac,qaw,qbH,qcR,qdf,qem]
  | 7 => [qah,qak,qbC,qdb,qdq,qdQ,qel]
  | 8 => [qam,qan,qaJ,qcY,qde,qdm,qen]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdN,qdO,qdP,qdR,qdW,qdX,qdY,qdZ,qea,qeb]
  | 10 => [qaG,qbA,qbB,qbF,qbK,qdh,qeo]
  | 11 => [qaM,qbz,qbE,qbO,qcT,qdp,qep]
  | _ => [qaN,qby,qbI,qbN,qcX,qdl,qdL,qei]
private def s385 : Rows := qbg :: s386
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v385 : Solves s385 := peel qbg s386 (by decide) (by_colors _ c400 (by decide +kernel)) v386

private def c401 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qat,qbg,qbT,qdb,qdp,qeo]
  | 1 => [qbC,qbE,qbF,qcR,qdh,qdn,qek]
  | 2 => [qaf,qaG,qcT,qdi,qdm,qem]
  | 3 => [qay,qbA,qbK,qcW,qdk,qep]
  | 4 => [qac,qaZ,qbH,qbI,qdI,qdU,qeb,qeh]
  | 5 => [qak,qbz,qcX,qdd,qdl,qej]
  | 6 => [qam,qaJ,qaT,qcU,qda,qdr,qeg]
  | 7 => [qah,qal,qaQ,qby,qds,qdD,qdX,qel]
  | 8 => [qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdL,qdN,qdO,qdS,qdT,qdW,qdY,qdZ,qea,qec]
  | 9 => [qad,qaD,qcZ,qdf,qdq,qef]
  | 10 => [qcE,qcO,qcS,qdc,qdj,qei]
  | 11 => [qaw,qbM,qbN,qbO,qcY,qde,qeq]
  | _ => [qaP,qcV,qdg,qdo,qen]
private def s384 : Rows := qaP :: s385
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v384 : Solves s384 := peel qaP s385 (by decide) (by_colors _ c401 (by decide +kernel)) v385

private def c402 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qbH,qdh,qdk,qef]
  | 1 => [qak,qcE,qcV,qdb,qdm,qeh]
  | 2 => [qds,qdt,qdu,qdv,qdw,qdy,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdL,qdN,qdO,qdQ,qdR,qdS,qdT,qdU,qdW,qdX,qdY,qea,qeb]
  | 3 => [qac,qah,qaM,qbE,qcW,qdp,qep]
  | 4 => [qaf,qal,qbI,qcU,qdc,qdz,qem]
  | 5 => [qaU,qba,qbg,qbz,qcT,qeq]
  | 6 => [qaO,qaW,qby,qcX,qdd,qdo,qeg]
  | 7 => [qaG,qaN,qaP,qaR,qde,qdr,qeo]
  | 8 => [qay,qaZ,qbb,qcZ,qdl,qej]
  | 9 => [qaT,qbP,qcS,qdg,qdj,qei]
  | 10 => [qaD,qaQ,qaS,qcR,qdi,qek]
  | 11 => [qaa,qbC,qcY,qdf,qdn,qel]
  | _ => [qaq,qaw,qda,qdq,qdP,qen]
private def s383 : Rows := qbP :: s384
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v383 : Solves s383 := peel qbP s384 (by decide) (by_colors _ c402 (by decide +kernel)) v384

private def c403 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qbM,qbN,qdh,qdn,qeg]
  | 1 => [qaD,qbc,qcZ,qdj,qei]
  | 2 => [qac,qah,qaR,qcR,qdi,qek]
  | 3 => [qad,qcE,qcV,qdb,qdo,qef]
  | 4 => [qbH,qbK,qbT,qdt,qdu,qdO,qdP,qdQ,qel]
  | 5 => [qal,qaM,qaU,qcX,qdd,qdl,qen]
  | 6 => [qaT,qbC,qbE,qbF,qcW,qda,qeq]
  | 7 => [qds,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdL,qdN,qdS,qdT,qdW,qdX,qdY,qdZ,qea,qeb,qec]
  | 8 => [qay,qaN,qcT,qdf,qdr,qej]
  | 9 => [qaa,qaq,qbB,qcY,qdp,qep]
  | 10 => [qaf,qbz,qbO,qcU,qdg,qdq,qeh]
  | 11 => [qaG,qaQ,qby,qbI,qdc,qdk,qeo]
  | _ => [qak,qbA,qcS,qde,qdm,qem]
private def s382 : Rows := qbc :: s383
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v382 : Solves s382 := peel qbc s383 (by decide) (by_colors _ c403 (by decide +kernel)) v383

private def c404 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qan,qcX,qdh,qdn,qen]
  | 1 => [qcN,qcU,qdo,qeh]
  | 2 => [qah,qaG,qcS,qdd,qdq,qef]
  | 3 => [qaq,qat,qaM,qcZ,qdb,qeq]
  | 4 => [qaw,qbC,qdf,qdE,qdF,qem]
  | 5 => [qak,qba,qbN,qdc,qdm,qeg]
  | 6 => [qaZ,qbA,qbF,qda,qdp,qeo]
  | 7 => [qam,qaJ,qbc,qbP,qcV,qdj,qei]
  | 8 => [qac,qby,qcY,qde,qdl,qek]
  | 9 => [qad,qaS,qbM,qcR,qdg,qdk,qej]
  | 10 => [qay,qaO,qcW,qdr,qep]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qea,qec]
  | _ => [qaf,qal,qaQ,qcT,qdi,qdZ,qel]
private def s381 : Rows := qcN :: s382
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v381 : Solves s381 := peel qcN s382 (by decide) (by_colors _ c404 (by decide +kernel)) v382

private def c405 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qaG,qcR,qdh,qdl,qen]
  | 1 => [qaO,qbM,qcX,qdb,qdj,qej]
  | 2 => [qad,qal,qbb,qbO,qcV,qdg,qeq]
  | 3 => [qah,qaW,qcW,qdd,qdr,qel]
  | 4 => [qcJ,qcS,qdf,qdn,qeh]
  | 5 => [qam,qaJ,qbc,qbP,qde,qdm,qeo]
  | 6 => [qaa,qan,qbH,qdq,qep]
  | 7 => [qdt,qdu,qdv,qdy,qdz,qdA,qdD,qdE,qdF,qdG,qdH,qdI,qdN,qdO,qdQ,qdR,qdT,qdU,qdY,qdZ,qeb,qec]
  | 8 => [qaq,qat,qcY,qdi,qdk,qef]
  | 9 => [qak,qaT,qbz,qcT,qdL,qei]
  | 10 => [qaf,qaw,qaZ,qds,qdw,qdB,qdW,qeg]
  | 11 => [qaD,qcZ,qdc,qdo,qem]
  | _ => [qaN,qbA,qbK,qcU,qda,qdp,qek]
private def s380 : Rows := qcJ :: s381
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v380 : Solves s380 := peel qcJ s381 (by decide) (by_colors _ c405 (by decide +kernel)) v381

private def c406 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcY,qdO,qdP,qdQ,qdS,qdU,qel]
  | 1 => [qaQ,qcT,qdb,qdo,qef]
  | 2 => [qaw,qaN,qaR,qbb,qda,qdn,qeo]
  | 3 => [qbV,qcS,qdg,qdj,qem]
  | 4 => [qak,qbz,qcV,qdh,qdl,qei]
  | 5 => [qaD,qaM,qba,qcU,qdr,qep]
  | 6 => [qac,qaZ,qby,qde,qdp,qeh]
  | 7 => [qaa,qaP,qcZ,qdf,qeq]
  | 8 => [qaG,qaO,qds,qdA,qdB,qdN,qdR,qdW,qeg]
  | 9 => [qaf,qal,qaU,qcX,qdc,qdm,qen]
  | 10 => [qay,qcW,qdi,qdq,qej]
  | 11 => [qcE,qcR,qdd,qdk,qek]
  | _ => [qaT,qdt,qdu,qdv,qdw,qdy,qdE,qdF,qdG,qdI,qdL,qdT,qdX,qdY]
private def s379 : Rows := qbV :: s380
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v379 : Solves s379 := peel qbV s380 (by decide) (by_colors _ c406 (by decide +kernel)) v380

private def c407 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaO,qaS,qcW,qdk,qep]
  | 1 => [qaQ,qaR,qbg,qcT,qda,qdp,qen]
  | 2 => [qaD,qaZ,qbC,qcR,qdc,qeq]
  | 3 => [qbQ,qcX,qde,qdm,qem]
  | 4 => [qad,qcS,qdh,qdn,qel]
  | 5 => [qcE,qcV,qdd,qdo]
  | 6 => [qaG,qdt,qdv,qdA,qdB,qdD,qdN,qdP,qea,qeb,qeg]
  | 7 => [qah,qay,qaN,qdf,qdr,qeo]
  | 8 => [qaT,qaW,qdT,qdW,qei]
  | 9 => [qaq,qcY,qdi,qdj,qeh]
  | 10 => [qbH,qds,qdu,qdw,qdy,qdz,qdE,qdI,qdL,qdO,qdQ,qdR,qdS,qdU,qef]
  | 11 => [qaw,qcU,qdb,qdq,qej]
  | _ => [qac,qaM,qaU,qcZ,qdg,qdl,qek]
private def s378 : Rows := qbQ :: s379
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v378 : Solves s378 := peel qbQ s379 (by decide) (by_colors _ c407 (by decide +kernel)) v379

private def c408 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qds,qdt,qdw,qdy,qdF,qdG,qdO,qdP,qdQ,qen]
  | 1 => [qdu,qdv,qdA,qdB,qdE,qdI,qdL,qdN,qdX,qdY,qea,qeb,qem]
  | 2 => [qac,qbA,qcW,qdh,qdn,qef]
  | 3 => [qak,qcE,qcU,qde,qdl,qeg]
  | 4 => [qaD,qaM,qdr,qdW,qdZ,qec,qei]
  | 5 => [qbB,qbN,qbO,qcV,qdd,qdq,qel]
  | 6 => [qaf,qal,qbC,qcT,qdp,qep]
  | 7 => [qaN,qcX,qdi,qdj,qek]
  | 8 => [qbi,qcZ,qda,qdk]
  | 9 => [qay,qbH,qcS,qdf,qeq]
  | 10 => [qbz,qbE,qcR,qdc,qdo,qej]
  | 11 => [qaG,qby,qbI,qcY,qdb,qdm,qeh]
  | _ => [qaa,qbM,qdg,qeo]
private def s377 : Rows := qbi :: s378
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v377 : Solves s377 := peel qbi s378 (by decide) (by_colors _ c408 (by decide +kernel)) v378

private def c409 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbA,qbF,qbK,qcR,qdk,qep]
  | 1 => [qad,qaG,qaT,qbz,qdz,qdN,qdT,qdY,qef]
  | 2 => [qay,qbM,qde,qdq,qeo]
  | 3 => [qac,qcE,qcV,qda,qdl,qek]
  | 4 => [qaQ,qby,qcT,qdn,qdD,qeg]
  | 5 => [qbC,qbE,qbT,qcX,qdh,qeq]
  | 6 => [qbH,qcS,qdf,qdm,qeh]
  | 7 => [qah,qdi,qdW,qdX,qea,qec,qel]
  | 8 => [qbd,qcZ,qdd,qdp,qej]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdy,qdA,qdB,qdE,qdI,qdL,qdO,qdS,qdZ,qeb]
  | 10 => [qaD,qcW,qdc,qdr,qei]
  | 11 => [qaf,qaw,qbI,qcU,qdb,qdo,qem]
  | _ => [qaq,qcY,qdg,qdj,qen]
private def s376 : Rows := qbd :: s377
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v376 : Solves s376 := peel qbd s377 (by decide) (by_colors _ c409 (by decide +kernel)) v377

private def c410 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qay,qdi,qdq,qeo]
  | 1 => [qac,qaR,qcT,qdf,qdn,qef]
  | 2 => [qak,qbz,qbE,qcV,qdh,qdp,qeh]
  | 3 => [qaD,qaM,qcW,qdd,qeq]
  | 4 => [qaf,qcQ,qcS,qdm,qep]
  | 5 => [qaN,qbH,qcR,qdc,qdo,qei]
  | 6 => [qaT,qaU,qcU,qdg,qdr,qek]
  | 7 => [qaq,qcY,qdb,qdj,qen]
  | 8 => [qal,qbC,qcX,qda,qdl,qej]
  | 9 => [qad,qby,qbI,qdk,qdu,qem]
  | 10 => [qdt,qdz,qdD,qdF,qdP,qdW,qeg]
  | 11 => [qaa,qaQ,qcZ,qde,qeb,qel]
  | _ => [qds,qdv,qdw,qdy,qdA,qdB,qdE,qdG,qdI,qdO,qdQ,qdS,qdT,qdX,qdY,qea]
private def s375 : Rows := qcQ :: s376
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v375 : Solves s375 := peel qcQ s376 (by decide) (by_colors _ c410 (by decide +kernel)) v376

theorem done8 : Solves s375 := v375

/- Template 9. Distinguished triples 146 068 367 345 012. -/
private def c428 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qaJ,qaN,qbC,qcR,qej]
  | 1 => [qaq,qar,qcZ,qdh,qdk,qeh]
  | 2 => [qaf,qbn,qbq,qdf,qdr,qeg]
  | 3 => [qaa,qae,qaT,qcs,qcW,qdp,qep]
  | 4 => [qaD,qaZ,qba,qcU,qdl,qen]
  | 5 => [qac,qbH,qcT,qda,qdq,qek]
  | 6 => [qaG,qaO,qaW,qcS,qdi,qdm,qef]
  | 7 => [qab,qbA,qbK,qbP,qcY,qdb,qdQ,qel]
  | 8 => [qaw,qaM,qbz,qbE,qde,qdo,qeo]
  | 9 => [qal,qbb,qbX,qdc,qdn,qei]
  | 10 => [qad,qak,qck,qcm,qcV,qdg,qeq]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdW,qdY,qdZ,qea,qeb,qec,qee]
  | _ => [qah,qbM,qbO,qcX,qdd,qdj,qem]
private def s427 : Rows := [qaa,qab,qac,qad,qae,qaf,qah,qak,qal,qam,qaq,qar,qaw,qaD,qaG,qaJ,qaM,qaN,qaO,qaT,qaW,qaZ,qba,qbb,qbn,qbq,qbz,qbA,qbC,qbE,qbH,qbK,qbM,qbO,qbP,qbX,qck,qcm,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdY,qdZ,qea,qeb,qec,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v427 : Solves s427 := (by_colors _ c428 (by decide +kernel))

private def c429 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qbM,qbO,qcR,qdd,qeq]
  | 1 => [qal,qbb,qcZ,qdc,qdm,qel]
  | 2 => [qbA,qbK,qbP,qcU,qda,qdq,qeg]
  | 3 => [qaD,qaO,qdf,qdE,qdF,qei]
  | 4 => [qac,qam,qaJ,qcY,qde,qdj,qen]
  | 5 => [qab,qaG,qaN,qdr,qdW,qeb,qeh]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdD,qdG,qdH,qdI,qdN,qdO,qdQ,qdR,qdU,qdY,qdZ,qea,qec,qee]
  | 7 => [qbn,qbq,qcW,qdi,qdk,qej]
  | 8 => [qaq,qck,qcm,qcT,qdp,qdL,qef]
  | 9 => [qaw,qaU,qbC,qdb,qdo,qeo]
  | 10 => [qaa,qae,qaZ,qbH,qcX,qep]
  | 11 => [qad,qbX,qcS,qdh,qdn,qek]
  | _ => [qak,qbz,qbE,qcV,qdg,qdl,qem]
private def s426 : Rows := qaU :: s427
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v426 : Solves s426 := peel qaU s427 (by decide) (by_colors _ c429 (by decide +kernel)) v427

private def c430 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qba,qbb,qcZ,qdd,qdl,qej]
  | 1 => [qaf,qdw,qdy,qdB,qdE,qdH,qdI,qdL,qdN,qdO,qdQ,qdR,qen]
  | 2 => [qaq,qar,qaN,qcm,qcX,qdc,qeq]
  | 3 => [qac,qaO,qbX,qde,qdo,qeo]
  | 4 => [qbn,qbz,qcT,qda,qdn,qek]
  | 5 => [qaG,qaT,qaW,qcU,qdi,qdk,qef]
  | 6 => [qam,qaJ,qaM,qaU,qcS,qdr,qep]
  | 7 => [qaa,qck,qcs,qcW,qdp]
  | 8 => [qds,qdt,qdu,qdv,qdx,qdA,qdD,qdF,qdG,qdP,qdT,qdU,qdW,qdY,qeb,qec,qee,qel]
  | 9 => [qaD,qbF,qcR,qdf,qem]
  | 10 => [qab,qbM,qcV,qdb,qdq,qeh]
  | 11 => [qah,qal,qbO,qcY,qdg,qdj,qei]
  | _ => [qak,qaw,qbH,qdh,qdm,qeg]
private def s425 : Rows := qbF :: s426
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v425 : Solves s425 := peel qbF s426 (by decide) (by_colors _ c430 (by decide +kernel)) v426

private def c431 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaN,qcm,qcX,qdf,qdl,qei]
  | 1 => [qam,qck,qcs,qdb,qdm,qeo]
  | 2 => [qaw,qaT,qaU,qcZ,qdd,qdk,qek]
  | 3 => [qaa,qae,qcY,qdg,qdr,qej]
  | 4 => [qad,qch,qcV,qdq,qeg]
  | 5 => [qaD,qaO,qcU,qdj,qdx,qen]
  | 6 => [qac,qah,qaW,qbK,qcW,qdp,qep]
  | 7 => [qbC,qbE,qcT,qda,qdo,qem]
  | 8 => [qds,qdt,qdu,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdG,qdH,qdI,qdL,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdY,qdZ,qea,qee]
  | 9 => [qab,qaZ,qbb,qbH,qdc,qdv,qel]
  | 10 => [qal,qbn,qbq,qdi,qdn,qeb,qef]
  | 11 => [qaM,qbA,qbF,qcS,qde,qeq]
  | _ => [qaq,qbz,qcR,qdh,qeh]
private def s424 : Rows := qch :: s425
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v424 : Solves s424 := peel qch s425 (by decide) (by_colors _ c431 (by decide +kernel)) v425

private def c432 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qaw,qbE,qcW,qda,qdq,qej]
  | 1 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdL,qdN,qdO,qdP,qdQ,qdT,qdZ,qeb,qec]
  | 2 => [qaf,qbc,qdb,qdr,qdY,qei]
  | 3 => [qak,qaD,qcZ,qdW,qea,qee,qeh]
  | 4 => [qbn,qbA,qbK,qcS,qdj,qek]
  | 5 => [qbz,qcY,qde,qdm,qef]
  | 6 => [qad,qaG,qck,qcm,qcR,qdn,qep]
  | 7 => [qab,qbM,qbO,qcV,qdc,qdp,qem]
  | 8 => [qaa,qae,qbH,qcs,qcX,qdf,qeq]
  | 9 => [qaN,qbX,qch,qdd,qdl,qeo]
  | 10 => [qaq,qar,qcT,qdh,qdk,qen]
  | 11 => [qaT,qaU,qbC,qbF,qdg,qdo,qeg]
  | _ => [qah,qal,qaM,qcU,qdi,qel]
private def s423 : Rows := qbc :: s424
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v423 : Solves s423 := peel qbc s424 (by decide) (by_colors _ c432 (by decide +kernel)) v424

private def c433 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qar,qaw,qcY,qdk,qen]
  | 1 => [qac,qbX,qde,qdq,qeh]
  | 2 => [qdt,qdu,qdv,qdz,qdA,qdB,qdD,qdH,qdI,qdL,qdN,qdP,qdR,qdT,qdW,qdY,qdZ,qea,qeb]
  | 3 => [qbn,qbq,qbz,qcW,qda,qej]
  | 4 => [qaa,qae,qcx,qdg,qdn,qeo]
  | 5 => [qah,qaM,qcX,qdd,qdo,qeg]
  | 6 => [qak,qaD,qcU,qdi,qdl,qem]
  | 7 => [qam,qaJ,qbH,qcS,qdh,qdm,qef]
  | 8 => [qaf,qal,qaU,qcZ,qdc,qdp,qei]
  | 9 => [qbA,qbK,qds,qdw,qdx,qdy,qdE,qdF,qdG,qdO,qdQ,qel]
  | 10 => [qaO,qaW,qbC,qbE,qcR,qdf,qeq]
  | 11 => [qad,qaG,qaN,qbF,qcV,qdj,qep]
  | _ => [qab,qaT,qcT,qdb,qdr,qek]
private def s422 : Rows := qcx :: s423
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v422 : Solves s422 := peel qcx s423 (by decide) (by_colors _ c433 (by decide +kernel)) v423

private def c434 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbM,qbO,qch,qcx,qdc,qdv,qdD,qei]
  | 1 => [qaq,qaP,qdg,qdr,qeo]
  | 2 => [qaf,qam,qbn,qcZ,qdk,qep]
  | 3 => [qac,qah,qcW,qdh,qdp,qen]
  | 4 => [qaT,qbX,qcT,qdd,qdo,qeg]
  | 5 => [qaG,qaJ,qbz,qcR,qde,qdm,qem]
  | 6 => [qad,qaZ,qbF,qcS,qdn,qef]
  | 7 => [qak,qar,qcX,qdi,qdq,qeh]
  | 8 => [qab,qaD,qbA,qbP,qcY,qeq]
  | 9 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdB,qdG,qdH,qdI,qdL,qdN,qdO,qdT,qdW,qdY,qdZ,qea,qeb,qec,qee]
  | 10 => [qal,qck,qcV,qda,qdl,qel]
  | 11 => [qaw,qbC,qbE,qdf,qdE,qdF,qdU,qej]
  | _ => [qbH,qbK,qcs,qcU,qdb,qdj,qek]
private def s421 : Rows := qaP :: s422
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v421 : Solves s421 := peel qaP s422 (by decide) (by_colors _ c434 (by decide +kernel)) v422

private def c435 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbT,qda,qdl,qem]
  | 1 => [qak,qaw,qbq,qbz,qdF,qdL,qdY,qej]
  | 2 => [qac,qam,qaJ,qcV,qdi,qdq,qef]
  | 3 => [qaf,qal,qbn,qcT,qdr,qep]
  | 4 => [qah,qaG,qck,qcR,qdk,qei]
  | 5 => [qaa,qae,qcY,qdf,qdp,qen]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdG,qdH,qdI,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qee]
  | 7 => [qab,qaO,qaW,qbc,qcX,qdb,qeq]
  | 8 => [qaT,qaU,qbA,qcW,qdg,qdN,qeg]
  | 9 => [qaN,qbb,qcm,qcU,qde,qdj,qeh]
  | 10 => [qaM,qaP,qcZ,qdd,qdo,qel]
  | 11 => [qad,qbX,qcS,qdh,qdn,qek]
  | _ => [qaD,qaZ,qba,qdc,qdm,qeo]
private def s420 : Rows := qbT :: s421
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v420 : Solves s420 := peel qbT s421 (by decide) (by_colors _ c435 (by decide +kernel)) v421

private def c436 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qaT,qbC,qdg,qdj,qeh]
  | 1 => [qah,qaN,qbX,qch,qdd,qeo]
  | 2 => [qak,qbn,qbH,qdv,qdF,qeb,qeg]
  | 3 => [qaG,qcn,qcS,qda,qdm,qej]
  | 4 => [qaa,qae,qcV,qdf,qeq]
  | 5 => [qad,qaf,qaU,qcX,qdi,qdk,qek]
  | 6 => [qac,qaw,qbE,qcW,qde,qdq,qef]
  | 7 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdQ,qdT,qdU,qdW,qdY,qea,qec]
  | 8 => [qaZ,qba,qbb,qcT,qdr,qei]
  | 9 => [qbM,qbO,qbT,qcR,qdh,qdl,qel]
  | 10 => [qaq,qar,qbz,qcY,qdp,qep]
  | 11 => [qab,qam,qaJ,qcZ,qdb,qdn,qem]
  | _ => [qaD,qaM,qcU,qdc,qdo,qen]
private def s419 : Rows := qcn :: s420
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v419 : Solves s419 := peel qcn s420 (by decide) (by_colors _ c436 (by decide +kernel)) v420

private def c437 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qaP,qcZ,qdg,qdo,qej]
  | 1 => [qak,qbn,qdc,qdr,qeg]
  | 2 => [qaw,qaM,qaU,qba,qcS,qdm,qdy,qen]
  | 3 => [qaG,qbz,qbE,qcV,qda,qdl,qem]
  | 4 => [qaT,qbM,qbO,qch,qcT,qdd,qeq]
  | 5 => [qck,qcm,qcn,qcs,qcR,qdp,qek]
  | 6 => [qat,qcY,qdi,qdk,qef]
  | 7 => [qal,qbH,qdh,qdO,qdR,qei]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdx,qdA,qdB,qdE,qdF,qdI,qdL,qdN,qdP,qdQ,qdT,qdU,qdW,qdY,qdZ,qea,qeb,qec,qee]
  | 9 => [qab,qaD,qbA,qdf,qdq,qeo]
  | 10 => [qaN,qbb,qbX,qcU,qdn,qep]
  | 11 => [qac,qaZ,qcx,qcX,qde,qdj,qeh]
  | _ => [qaf,qaO,qbC,qcW,qdb,qdG,qel]
private def s418 : Rows := qat :: s419
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v418 : Solves s418 := peel qat s419 (by decide) (by_colors _ c437 (by decide +kernel)) v419

private def c438 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaD,qaO,qcn,qdd,qdj,qdx,qek]
  | 1 => [qac,qaT,qaU,qaW,qcX,qdf,qen]
  | 2 => [qaq,qbX,qcY,qdk,qeh]
  | 3 => [qaw,qbH,qbT,qcs,qcS,qda,qeq]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdI,qdL,qdN,qdR,qdT,qdW,qdY,qdZ,qea,qeb,qec,qee]
  | 5 => [qbn,qbq,qcR,qdi,qdo,qeg]
  | 6 => [qaf,qaZ,qcT,qdb,qdr,qei]
  | 7 => [qaG,qaM,qbC,qbE,qdc,qdn,qeo]
  | 8 => [qab,qbz,qcW,qdh,qdl,qej]
  | 9 => [qan,qcZ,qde,qdm,qem]
  | 10 => [qah,qaN,qbM,qcU,qdg,qef]
  | 11 => [qbA,qbF,qbK,qdq,qdO,qdP,qdQ,qdU,qel]
  | _ => [qad,qck,qcm,qcx,qcV,qdp,qep]
private def s417 : Rows := qan :: s418
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v417 : Solves s417 := peel qan s418 (by decide) (by_colors _ c438 (by decide +kernel)) v418

private def c439 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qaG,qcR,qdh,qdl,qen]
  | 1 => [qaO,qbM,qcX,qdb,qdj,qej]
  | 2 => [qad,qal,qbb,qbO,qcV,qdg,qeq]
  | 3 => [qah,qaW,qcW,qdd,qdr,qel]
  | 4 => [qcJ,qcS,qdf,qdn,qeh]
  | 5 => [qam,qaJ,qbc,qbP,qde,qdm,qeo]
  | 6 => [qaa,qan,qbH,qdq,qep]
  | 7 => [qdt,qdu,qdv,qdy,qdz,qdA,qdD,qdE,qdF,qdG,qdH,qdI,qdN,qdO,qdQ,qdR,qdT,qdU,qdY,qdZ,qeb,qec]
  | 8 => [qaq,qat,qcY,qdi,qdk,qef]
  | 9 => [qak,qaT,qbz,qcT,qdL,qei]
  | 10 => [qaf,qaw,qaZ,qds,qdw,qdB,qdW,qeg]
  | 11 => [qaD,qcZ,qdc,qdo,qem]
  | _ => [qaN,qbA,qbK,qcU,qda,qdp,qek]
private def s416 : Rows := qcJ :: s417
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v416 : Solves s416 := peel qcJ s417 (by decide) (by_colors _ c439 (by decide +kernel)) v417

private def c440 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qbX,qcW,qdl,qdH,qem]
  | 1 => [qad,qae,qbF,qcV,qdh,qdp,qek]
  | 2 => [qaq,qar,qcT,qdi,qeq]
  | 3 => [qab,qaT,qcX,qdf,qdk,qeh]
  | 4 => [qaw,qcz,qda,qdn,qdB,qei]
  | 5 => [qak,qdv,qdz,qdA,qdD,qdL,qdR,qdT,qdW,qdZ,qea,qeb,qeg]
  | 6 => [qah,qat,qaW,qbK,qcS,qdg,qdj]
  | 7 => [qbA,qds,qdt,qdu,qdw,qdx,qdy,qdE,qdF,qdI,qdN,qdO,qdP,qej]
  | 8 => [qaG,qbH,qcU,qdc,qdq,qef]
  | 9 => [qam,qaJ,qaM,qaU,qcZ,qdm,qep]
  | 10 => [qaf,qbn,qbq,qdb,qdr,qeo]
  | 11 => [qaa,qbC,qcY,qde,qdo,qel]
  | _ => [qaD,qaO,qcR,qdd,qen]
private def s415 : Rows := qcz :: s416
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v415 : Solves s415 := peel qcz s416 (by decide) (by_colors _ c440 (by decide +kernel)) v416

private def c441 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbb,qbX,qds,qdv,qdA,qdG,qdQ,qdU,qei]
  | 1 => [qdt,qdw,qdx,qdz,qdB,qdE,qdF,qdH,qdI,qdL,qdN,qdO,qdP,qdW,qea,qec,qeg]
  | 2 => [qbC,qbE,qcW,qdg,qdq,qef]
  | 3 => [qal,qan,qbn,qcZ,qdn,qep]
  | 4 => [qaM,qbz,qcT,qdd,qdp,qek]
  | 5 => [qaa,qae,qcX,qde,qdo,qem]
  | 6 => [qab,qcv,qcS,qdf,qeq]
  | 7 => [qaq,qar,qaw,qdb,qdu,qdY]
  | 8 => [qaD,qaZ,qcR,qdc,qdm,qen]
  | 9 => [qaf,qaG,qaN,qdi,qdl,qeo]
  | 10 => [qak,qba,qch,qcU,qdk,qdy,qeh]
  | 11 => [qac,qam,qaJ,qcY,qda,qdr,qej]
  | _ => [qad,qbM,qbO,qcV,qdh,qdj,qel]
private def s414 : Rows := qcv :: s415
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v414 : Solves s414 := peel qcv s415 (by decide) (by_colors _ c441 (by decide +kernel)) v415

private def c442 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qaT,qdb,qdm,qeo]
  | 1 => [qal,qbn,qcV,qdi,qdj,qeh]
  | 2 => [qad,qaM,qaU,qcW,qdp,qep]
  | 3 => [qac,qah,qcY,qdg,qdo,qen]
  | 4 => [qaa,qae,qcZ,qde,qdq,qek]
  | 5 => [qab,qds,qdx,qdA,qdD,qdE,qdI,qdO,qdT,qeb]
  | 6 => [qaD,qcA,qda,qdt,qei]
  | 7 => [qaf,qaN,qbC,qcX,qdc,qeq]
  | 8 => [qaG,qbH,qcT,qdd,qdk,qef]
  | 9 => [qaw,qbz,qbE,qcR,qdn,qdB,qem]
  | 10 => [qdu,qdv,qdw,qdy,qdz,qdF,qdG,qdL,qdN,qdP,qdQ,qdW,qdY,qea,qej]
  | 11 => [qbX,qcU,qdf,qdl,qeg]
  | _ => [qaq,qar,qcS,qdh,qdr,qel]
private def s413 : Rows := qcA :: s414
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v413 : Solves s413 := peel qcA s414 (by decide) (by_colors _ c442 (by decide +kernel)) v414

private def c443 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdt,qdv,qdx,qdy,qdB,qdF,qdG,qdL,qdN,qdO,qdP,qdQ,qdT,qee]
  | 1 => [qac,qaT,qbX,qcT,qdf,qeq]
  | 2 => [qab,qaO,qds,qdu,qdE,qdR,qdW,qdY,qej]
  | 3 => [qbV,qcX,qdh,qdk,qef]
  | 4 => [qaa,qaP,qcV,qdi,qdm,qek]
  | 5 => [qaM,qaU,qcS,qdd,qdo,qel]
  | 6 => [qaG,qaN,qcm,qcR,qdn,qep]
  | 7 => [qaf,qbz,qcW,qdg,qdq,qei]
  | 8 => [qal,qbn,qdc,qdj,qeo]
  | 9 => [qaZ,qba,qbb,qdw,qdA,qdI,qdU,qen]
  | 10 => [qaD,qcZ,qda,qdl,qem]
  | 11 => [qck,qcU,qdb,qdp,qeh]
  | _ => [qak,qaw,qcY,qde,qdr,qeg]
private def s412 : Rows := qbV :: s413
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v412 : Solves s412 := peel qbV s413 (by decide) (by_colors _ c443 (by decide +kernel)) v413

private def c444 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qbX,qcW,qde,qdq]
  | 1 => [qaq,qbT,qcR,qdg,qdk,qem]
  | 2 => [qbn,qbM,qcV,qdc,qdD,qef]
  | 3 => [qab,qcZ,qdb,qeq]
  | 4 => [qbH,qbK,qcs,qcX,qdd,qdo,qeg]
  | 5 => [qbd,qcU,qdi,qdn,qel]
  | 6 => [qds,qdt,qdv,qdw,qdx,qdy,qdz,qdI,qdL,qdN,qdO,qdZ,qee,qej]
  | 7 => [qaw,qdr,qdW,qdY,qeb,qec,qei]
  | 8 => [qaG,qaT,qbz,qbE,qda,qdl,qeo]
  | 9 => [qaD,qck,qcT,qdm,qep]
  | 10 => [qbC,qdu,qdA,qdB,qdE,qdT,qea,qeh]
  | 11 => [qac,qah,qcY,qdf,qdj,qen]
  | _ => [qaf,qbA,qbF,qcS,qdh,qdp,qek]
private def s411 : Rows := qbd :: s412
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v411 : Solves s411 := peel qbd s412 (by decide) (by_colors _ c444 (by decide +kernel)) v412

theorem done9 : Solves s411 := v411

/- Template 10. Distinguished triples 147 036 678 345 012. -/
private def c461 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qaJ,qaM,qbz,qbE,qcV,qeq]
  | 1 => [qah,qaE,qbM,qbO,qcR,qdm,qem]
  | 2 => [qac,qak,qba,qbN,qde,qdp,qdM,qeh]
  | 3 => [qaf,qaG,qaI,qaQ,qdi,qdl,qeo]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdS,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec]
  | 5 => [qal,qbA,qbF,qbK,qda,qdq,qel]
  | 6 => [qaO,qbH,qbI,qcS,qdg,qdo,qei]
  | 7 => [qay,qaZ,qbc,qcZ,qdb,qej]
  | 8 => [qaw,qaV,qbC,qcW,qdj,qep]
  | 9 => [qad,qaS,qby,qcX,qdf,qdn,qeg]
  | 10 => [qaa,qaB,qcY,qdd,qdr,qek]
  | 11 => [qcE,qcO,qcU,qdc,qdk,qef]
  | _ => [qaq,qav,qcT,qdh,qdR,qen]
private def s460 : Rows := [qaa,qac,qad,qaf,qah,qak,qal,qam,qaq,qav,qaw,qay,qaB,qaE,qaG,qaI,qaJ,qaM,qaO,qaQ,qaS,qaV,qaZ,qba,qbc,qby,qbz,qbA,qbC,qbE,qbF,qbH,qbI,qbK,qbM,qbN,qbO,qcE,qcO,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v460 : Solves s460 := (by_colors _ c461 (by decide +kernel))

private def c462 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdw,qdy,qdA,qdB,qdI,qdK,qdM,qdO,qdP,qdU,qdW,qea,qeb,qeh]
  | 1 => [qdl,qdv,qdz,qdD,qdH,qdL,qdR,qeg]
  | 2 => [qam,qav,qbH,qcY,qdd,qdS,qef]
  | 3 => [qaZ,qba,qbc,qcU,qdb,qdp,qen]
  | 4 => [qah,qcE,qcS,qda,qdo,qei]
  | 5 => [qaV,qbC,qcW,qdc,qdj,qel]
  | 6 => [qaf,qaG,qaI,qaJ,qcO,qdm,qeo]
  | 7 => [qaq,qbB,qcX,qdh,qeq]
  | 8 => [qac,qaB,qaE,qbM,qcR,qdq,qep]
  | 9 => [qak,qaw,qaQ,qcV,qdi,qdk]
  | 10 => [qaO,qaS,qdf,qdE,qdF,qdG,qdN,qec,qej]
  | 11 => [qad,qaM,qcZ,qdg,qdn,qek]
  | _ => [qal,qay,qcT,qde,qdr,qem]
private def s459 : Rows := qbB :: s460
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v459 : Solves s459 := peel qbB s460 (by decide) (by_colors _ c462 (by decide +kernel)) v460

private def c463 (i : Fin 13) : Rows := match i.val with
  | 0 => [qat,qaM,qdi,qdp,qeg]
  | 1 => [qds,qdt,qdu,qdv,qdw,qdy,qdA,qdE,qdF,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdS,qdU,qdY,qea,qeb,qec]
  | 2 => [qay,qaZ,qcS,qde,qdl,qen]
  | 3 => [qbM,qbO,qcV,qda,qdq,qeh]
  | 4 => [qaa,qaG,qbH,qdh,qdm,qeo]
  | 5 => [qak,qba,qbN,qcU,qdc,qdk,qej]
  | 6 => [qaf,qal,qaO,qbC,qdB,qdG,qdR,qel]
  | 7 => [qav,qaI,qbA,qcR,qdd,qdn,qem]
  | 8 => [qaw,qby,qbI,qcY,qdb,qdo,qei]
  | 9 => [qaB,qaQ,qcZ,qdW,qdX,qdZ,qek]
  | 10 => [qaV,qcX,qdf,qdr,qef]
  | 11 => [qac,qcE,qcO,qcT,qdj,qep]
  | _ => [qbz,qbB,qbE,qcW,qdg,qeq]
private def s458 : Rows := qat :: s459
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v458 : Solves s458 := peel qat s459 (by decide) (by_colors _ c463 (by decide +kernel)) v459

private def c464 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qba,qbN,qcX,qdc,qdm,qeg]
  | 1 => [qaq,qat,qaM,qdb,qdr,qeo]
  | 2 => [qaf,qam,qav,qcZ,qdh,qei]
  | 3 => [qah,qal,qaI,qcR,qdd,qem]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdF,qdH,qdI,qdK,qdM,qdO,qdP,qdS,qdU,qdW,qdX,qdY,qea,qeb,qec]
  | 5 => [qay,qaZ,qde,qdk,qen]
  | 6 => [qac,qaB,qby,qcT,qdf,qeq]
  | 7 => [qad,qaV,qcW,qdi,qdj,qel]
  | 8 => [qaQ,qbH,qbI,qdo,qdE,qdG,qdN,qeh]
  | 9 => [qcH,qcS,qda,qdn,qek]
  | 10 => [qbM,qbO,qcU,qdg,qdq,qej]
  | 11 => [qaa,qbC,qcY,qdp,qep]
  | _ => [qaG,qbz,qbE,qcV,qdl,qdD,qef]
private def s457 : Rows := qcH :: s458
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v457 : Solves s457 := peel qcH s458 (by decide) (by_colors _ c464 (by decide +kernel)) v458

private def c465 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qaZ,qba,qbA,qds,qdA,qdK,qdZ,qei]
  | 1 => [qaa,qbB,qcX,qde,qdm,qem]
  | 2 => [qbT,qcT,qdh,qdk,qef]
  | 3 => [qal,qaB,qcZ,qda,qdq,qeh]
  | 4 => [qah,qdu,qdw,qdy,qdE,qdG,qdP,qdS,qdU,qdW,qdX,qel]
  | 5 => [qac,qcE,qcW,qdc,qdj,qej]
  | 6 => [qad,qaV,qby,qdf,qdp,qeo]
  | 7 => [qam,qay,qbc,qcS,qdr,qep]
  | 8 => [qaf,qaG,qaI,qaJ,qcY,qdd,qeq]
  | 9 => [qak,qaQ,qcV,qdg,qdl,qen]
  | 10 => [qbz,qdt,qdv,qdz,qdB,qdD,qdF,qdH,qdI,qdL,qdM,qdN,qdO,qdR,qdY]
  | 11 => [qaw,qaE,qaM,qcU,qdi,qdo,qeg]
  | _ => [qaO,qaS,qcH,qcR,qdb,qdn,qek]
private def s456 : Rows := qbT :: s457
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v456 : Solves s456 := peel qbT s457 (by decide) (by_colors _ c465 (by decide +kernel)) v457

private def c466 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaB,qaS,qcR,qdi,qdo,qeg]
  | 1 => [qaf,qcE,qcH,qcO,qdd,qdk,qeo]
  | 2 => [qac,qaZ,qby,qcT,qdn,qel]
  | 3 => [qan,qcV,qdg,qdr,qei]
  | 4 => [qaq,qbz,qcX,qdh,qdj,qeh]
  | 5 => [qaG,qaM,qcU,qde,qdl,qen]
  | 6 => [qaQ,qds,qdu,qdv,qdD,qdE,qdK,qdL,qdS,qdW,qdY,qeb,qec,qef]
  | 7 => [qah,qaE,qbC,qbE,qcW,qdq,qep]
  | 8 => [qav,qaO,qbM,qda,qdm,qej]
  | 9 => [qay,qaV,qcZ,qdc,qek]
  | 10 => [qaw,qbH,qbI,qbT,qcY,qdb,qeq]
  | 11 => [qbA,qbF,qbK,qcS,qdf,qdp,qem]
  | _ => [qdt,qdw,qdy,qdz,qdA,qdB,qdI,qdM,qdN,qdO,qdP,qdR,qdU,qdX,qdZ,qea]
private def s455 : Rows := qan :: s456
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v455 : Solves s455 := peel qan s456 (by decide) (by_colors _ c466 (by decide +kernel)) v456

private def c467 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qaS,qby,qcX,qdb,qdo,qej]
  | 1 => [qaw,qaE,qaZ,qdr,qdW,qdX,qdY,qei]
  | 2 => [qak,qba,qbz,qcU,qde,qdp,qeh]
  | 3 => [qaq,qcE,qcS,qda,qeq]
  | 4 => [qac,qaG,qbE,qcV,qdc,qdj,qem]
  | 5 => [qal,qaM,qcT,qdg,qdm,qen]
  | 6 => [qay,qbH,qcW,qdh,qdl,qeg]
  | 7 => [qah,qav,qaI,qdi,qdq,qeo]
  | 8 => [qbC,qds,qdt,qdu,qdv,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdU,qea]
  | 9 => [qad,qaB,qcY,qdf,qdk,qef]
  | 10 => [qaV,qbP,qcR,qep]
  | 11 => [qaa,qaQ,qcZ,qdn,qeb,qel]
  | _ => [qaf,qbI,qdd,qdw,qdy,qdz,qdS,qek]
private def s454 : Rows := qbP :: s455
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v454 : Solves s454 := peel qbP s455 (by decide) (by_colors _ c467 (by decide +kernel)) v455

private def c468 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qan,qcX,qdh,qdn,qen]
  | 1 => [qcN,qcU,qdo,qeh]
  | 2 => [qah,qaG,qcS,qdd,qdq,qef]
  | 3 => [qaq,qat,qaM,qcZ,qdb,qeq]
  | 4 => [qaw,qbC,qdf,qdE,qdF,qem]
  | 5 => [qak,qba,qbN,qdc,qdm,qeg]
  | 6 => [qaZ,qbA,qbF,qda,qdp,qeo]
  | 7 => [qam,qaJ,qbc,qbP,qcV,qdj,qei]
  | 8 => [qac,qby,qcY,qde,qdl,qek]
  | 9 => [qad,qaS,qbM,qcR,qdg,qdk,qej]
  | 10 => [qay,qaO,qcW,qdr,qep]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdG,qdH,qdI,qdL,qdN,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qea,qec]
  | _ => [qaf,qal,qaQ,qcT,qdi,qdZ,qel]
private def s453 : Rows := qcN :: s454
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v453 : Solves s453 := peel qcN s454 (by decide) (by_colors _ c468 (by decide +kernel)) v454

private def c469 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdI,qdM,qdN,qdO,qdU,qdW,qdY,qdZ,qeb,qec]
  | 1 => [qal,qaB,qaE,qcZ,qda,qdm,qem]
  | 2 => [qbz,qdl,qdv,qdD,qdL,qdR,qek]
  | 3 => [qcJ,qcW,qdc,qdn,qeg]
  | 4 => [qaV,qbA,qcU,qdf,qdp,qef]
  | 5 => [qaf,qav,qaZ,qcT,qdr,qei]
  | 6 => [qac,qaw,qcV,qdh,qdo,qen]
  | 7 => [qaG,qaI,qaO,qcR,qdi,qej]
  | 8 => [qah,qak,qbK,qcY,qdd,qdk,qel]
  | 9 => [qam,qat,qaJ,qbc,qbP,qdb,qeq]
  | 10 => [qaa,qan,qbH,qcX,qdq,qep]
  | 11 => [qaq,qcS,qdg,qdK,qeh]
  | _ => [qad,qbM,qbO,qde,qdj,qeo]
private def s452 : Rows := qcJ :: s453
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v452 : Solves s452 := peel qcJ s453 (by decide) (by_colors _ c469 (by decide +kernel)) v453

private def c470 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qaG,qaM,qcS,qdi,qeq]
  | 1 => [qbA,qbF,qbK,qbP,qcH,qdj,qeo]
  | 2 => [qad,qaB,qcZ,qdb,qdo,qef]
  | 3 => [qaa,qbC,qcV,qdf,qdp,qem]
  | 4 => [qbh,qcR,qdg,qdr,qeh]
  | 5 => [qaw,qaE,qaJ,qcU,qda,qen]
  | 6 => [qak,qcE,qcT,qdn,qep]
  | 7 => [qby,qbB,qbN,qcX,qde,qdm]
  | 8 => [qaf,qav,qbM,qdc,qdq,qei]
  | 9 => [qay,qbz,qcW,qdh,qdl,qej]
  | 10 => [qam,qbH,qbI,qcY,qdd,qdk,qel]
  | 11 => [qdv,qdz,qdA,qdB,qdD,qdE,qdF,qdH,qdL,qdN,qdO,qdP,qdZ,qeb,qec,qeg]
  | _ => [qaO,qds,qdt,qdu,qdw,qdI,qdK,qdM,qdR,qdW,qdX,qdY,qea,qek]
private def s451 : Rows := qbh :: s452
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v451 : Solves s451 := peel qbh s452 (by decide) (by_colors _ c470 (by decide +kernel)) v452

private def c471 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaQ,qby,qcW,qdc,qdp]
  | 1 => [qak,qbC,qbF,qcY,qdg,qeg]
  | 2 => [qbM,qbN,qbO,qbP,qcO,qde,qdm,qeo]
  | 3 => [qaZ,qbz,qbE,qds,qdv,qdA,qdI,qdL,qdM,qdY,qef]
  | 4 => [qac,qcE,qcV,qda,qdl,qek]
  | 5 => [qaB,qbA,qcS,qdf,qdq,qei]
  | 6 => [qam,qay,qcZ,qdk,qep]
  | 7 => [qdt,qdu,qdw,qdy,qdz,qdE,qdF,qdG,qdH,qdK,qdN,qdO,qdS,qdU,qdZ,qea,qec,qej]
  | 8 => [qaw,qaJ,qcR,qdb,qdn,qen]
  | 9 => [qaX,qcU,qdi,qdo,qel]
  | 10 => [qaq,qav,qbT,qcT,qdh,qeq]
  | 11 => [qad,qaG,qaI,qdr,qdW,qdX,qeb,qem]
  | _ => [qal,qbH,qcX,qdd,qdj,qeh]
private def s450 : Rows := qaX :: s451
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v450 : Solves s450 := peel qaX s451 (by decide) (by_colors _ c471 (by decide +kernel)) v451

private def c472 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qav,qaS,qby,qde,qdo,qeo]
  | 1 => [qaO,qbc,qbC,qcV,qdb,qdj,qel]
  | 2 => [qah,qal,qbO,qcY,qda,qdp,qei]
  | 3 => [qac,qam,qbH,qcR,qdg,qdq]
  | 4 => [qaL,qcS,qdh,qdr,qeh]
  | 5 => [qaQ,qcX,qdi,qdl,qek]
  | 6 => [qaM,qbA,qbF,qbK,qbP,qdI,qdP,qdZ,qeg]
  | 7 => [qaw,qcZ,qdW,qdX,qdY,qea,qeb,qec,qem]
  | 8 => [qcE,qcH,qcU,qdf,qdk,qej]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdE,qdG,qdH,qdK,qdL,qdO,qdR,qdS,qdU,qen]
  | 10 => [qaa,qbB,qcW,qdd,qeq]
  | 11 => [qaZ,qbz,qbE,qdc,qdn,qdD,qef]
  | _ => [qaV,qbM,qcT,qdm,qep]
private def s449 : Rows := qaL :: s450
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v449 : Solves s449 := peel qaL s450 (by decide) (by_colors _ c472 (by decide +kernel)) v450

private def c473 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdt,qdv,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdM,qdN,qdO,qdR,qdS,qdU,qdW,qdX,qdY,qea,qeb]
  | 1 => [qaA,qcZ,qdf,qdn,qem]
  | 2 => [qbM,qbN,qbO,qbP,qcO,qdw,qec,qej]
  | 3 => [qaG,qaV,qcT,qdi,qdm,qef]
  | 4 => [qaB,qaZ,qbz,qdd,qdl,qeo]
  | 5 => [qaq,qaO,qbT,qcR,qdp,qep]
  | 6 => [qaf,qcE,qcU,qdb,qdo,qeh]
  | 7 => [qby,qcW,qde,qdq,qei]
  | 8 => [qaM,qba,qbA,qds,qdu,qdA,qdP,qdZ,qel]
  | 9 => [qam,qbc,qbC,qcS,qda,qeq]
  | 10 => [qal,qaQ,qcV,qdc,qdj,qen]
  | 11 => [qah,qak,qcY,qdg,qdr,qeg]
  | _ => [qbH,qbI,qbK,qcX,qdh,qdk,qek]
private def s448 : Rows := qaA :: s449
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v448 : Solves s448 := peel qaA s449 (by decide) (by_colors _ c473 (by decide +kernel)) v449

private def c474 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaV,qcZ,qdf,qeq]
  | 1 => [qds,qdu,qdv,qdA,qdB,qdD,qdE,qdI,qdM,qdO,qdS,qdW,qdX,qdY,qea,qeb]
  | 2 => [qah,qbz,qbE,qda,qdt,qdF,qdP,qel]
  | 3 => [qbC,qcW,qde,qdl,qeg]
  | 4 => [qay,qbH,qcS,qdo,qdG,qem]
  | 5 => [qac,qak,qcT,qdg,qdq,qen]
  | 6 => [qcQ,qdb,qdj,qeo]
  | 7 => [qav,qaQ,qcR,qdc,qdn,qek]
  | 8 => [qaq,qby,qcX,qdk,qdK,qeh]
  | 9 => [qaM,qdd,qdw,qdy,qdz,qej]
  | 10 => [qaa,qcV,qdh,qdr,qei]
  | 11 => [qaf,qbI,qcU,qdp,qep]
  | _ => [qal,qaB,qcY,qdi,qdm,qef]
private def s447 : Rows := qcQ :: s448
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v447 : Solves s447 := peel qcQ s448 (by decide) (by_colors _ c474 (by decide +kernel)) v448

private def c475 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcE,qcW,qdc,qdj,qeg]
  | 1 => [qaZ,qba,qbz,qdg,qdn,qeo]
  | 2 => [qaM,qcS,qde,qdl,qek]
  | 3 => [qak,qaQ,qcZ,qdb,qdp,qeh]
  | 4 => [qay,qdf,qdE,qdG,qdU,qej]
  | 5 => [qdt,qdv,qdy,qdA,qdB,qdI,qdK,qdL,qdN,qdW,qdY,qem]
  | 6 => [qav,qaI,qaO,qcU,qda,qeq]
  | 7 => [qaa,qaG,qcV,qdi,qdm]
  | 8 => [qaB,qds,qdu,qdw,qdF,qdM,qdO,qdP,qdR,qdS,qen]
  | 9 => [qaf,qal,qcT,qdd,qdq,qel]
  | 10 => [qac,qby,qcY,qdo,qep]
  | 11 => [qbV,qcX,qdh,qdk,qef]
  | _ => [qaw,qaV,qcR,qdr,qdX,qei]
private def s446 : Rows := qbV :: s447
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v446 : Solves s446 := peel qbV s447 (by decide) (by_colors _ c475 (by decide +kernel)) v447

private def c476 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qcT,qdi,qdq,qej]
  | 1 => [qaB,qdu,qdM,qdP,qdR,qdW,qek]
  | 2 => [qaq,qaO,qcR,qdk,qep]
  | 3 => [qcV,qdh,qdr,qel]
  | 4 => [qad,qaS,qcX,qdf,qdj,qeg]
  | 5 => [qbH,qdw,qdy,qdz,qdE,qdI,qdL,qdN,qdO,qdS,qeb,qef]
  | 6 => [qay,qaV,qcZ,qdc,qeq]
  | 7 => [qaf,qcE,qdd,qdl,qeo]
  | 8 => [qav,qaZ,qbC,qds,qdt,qdv,qdA,qdB,qdD,qdK,qdU,qea]
  | 9 => [qaQ,qcW,qde,qdp,qeh]
  | 10 => [qah,qaG,qcS,qda,qdm,qem]
  | 11 => [qbQ,qcY,qdg,qdn,qei]
  | _ => [qaw,qaE,qaM,qcU,qdb,qdo,qen]
private def s445 : Rows := qbQ :: s446
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v445 : Solves s445 := peel qbQ s446 (by decide) (by_colors _ c476 (by decide +kernel)) v446

theorem done10 : Solves s445 := v445

/- Template 11. Distinguished triples 148 068 367 345 012. -/
private def c491 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qal,qaI,qaW,qcZ,qdd,qea,qef]
  | 1 => [qak,qbA,qbF,qcS,qdn,qem]
  | 2 => [qav,qaM,qaU,qcW,qdc,qdr,qei]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qec,qee]
  | 4 => [qaw,qaE,qaJ,qaN,qbC,qda,qeq]
  | 5 => [qad,qaG,qbJ,qcR,qdq,qep]
  | 6 => [qbn,qbp,qbM,qcT,qdj,qej]
  | 7 => [qaf,qam,qbP,qcY,qdg,qdm,qeg]
  | 8 => [qab,qaZ,qbb,qcx,qcX,qde,qeh]
  | 9 => [qaa,qae,qaT,qdi,qdo,qel]
  | 10 => [qaB,qaO,qcU,qdf,qdk,qen]
  | 11 => [qac,qbX,qcV,qdh,qdl,qek]
  | _ => [qaq,qar,qck,qcn,qdb,qdp,qeo]
private def s490 : Rows := [qaa,qab,qac,qad,qae,qaf,qah,qak,qal,qam,qaq,qar,qav,qaw,qaB,qaE,qaG,qaI,qaJ,qaM,qaN,qaO,qaT,qaU,qaW,qaZ,qbb,qbn,qbp,qbA,qbC,qbF,qbJ,qbM,qbP,qbX,qck,qcn,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qea,qec,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v490 : Solves s490 := (by_colors _ c491 (by decide +kernel))

private def c492 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qaN,qcZ,qdd,qdp,qek]
  | 1 => [qal,qaI,qbC,qcT,qda,qdn,qem]
  | 2 => [qaB,qaE,qbM,qcS,qdh,qdj,qei]
  | 3 => [qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdD,qdH,qdI,qdK,qdL,qdM,qdN,qdR,qdZ,qea]
  | 4 => [qav,qbA,qbF,qbP,qcY,qde,qdT,qef]
  | 5 => [qaa,qae,qck,qcX,qdf,qeq]
  | 6 => [qab,qaw,qds,qdE,qdG,qdO,qdQ,qdW,qec,qee,qej]
  | 7 => [qaf,qbn,qbp,qcW,qdl,qen]
  | 8 => [qam,qaJ,qbJ,qcR,qdm,qep]
  | 9 => [qaO,qaW,qcn,qcU,qdg,qdo,qeg]
  | 10 => [qad,qba,qcV,qdi,qdk,qel]
  | 11 => [qaq,qbX,qdb,qdq,qeh]
  | _ => [qac,qaG,qaT,qdc,qdr,qeo]
private def s489 : Rows := qba :: s490
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v489 : Solves s489 := peel qba s490 (by decide) (by_colors _ c492 (by decide +kernel)) v490

private def c493 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qar,qav,qdi,qdl,qeo]
  | 1 => [qal,qaI,qds,qdt,qdv,qdw,qdx,qdz,qdA,qdB,qdD,qdG,qdO,qdP,qdR,qdW,qdZ,qea]
  | 2 => [qah,qaE,qaZ,qcZ,qdb,qdm,qef]
  | 3 => [qaM,qdu,qdy,qdH,qdI,qdK,qdL,qdM,qdN,qen]
  | 4 => [qad,qaf,qbF,qcW,qdh,qdU,qel]
  | 5 => [qaG,qbA,qcS,qde,qdj,qei]
  | 6 => [qac,qbX,qcT,qdf,qdn,qem]
  | 7 => [qab,qam,qbP,qcY,qdg,qdk,qej]
  | 8 => [qak,qba,qbC,qcV,qdc,qdp,qeg]
  | 9 => [qaB,qaO,qcR,qdd,qdr,qek]
  | 10 => [qbn,qdo,qdE,qdF,qec,qeh]
  | 11 => [qaw,qaJ,qcu,qcU,qda,qeq]
  | _ => [qaa,qae,qbM,qcX,qdq,qep]
private def s488 : Rows := qcu :: s489
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v488 : Solves s488 := peel qcu s489 (by decide) (by_colors _ c493 (by decide +kernel)) v489

private def c494 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qav,qbF,qdh,qdn,qeo]
  | 1 => [qdt,qdu,qdv,qdx,qdA,qdB,qdD,qdE,qdH,qdO,qdQ,qdR,qdU,qdZ,qee,qel]
  | 2 => [qaq,qaw,qck,qcS,qdj,qep]
  | 3 => [qch,qcT,qdb,qdq,qei]
  | 4 => [qaf,qaN,qbb,qcX,qdc,qdm,qen]
  | 5 => [qaa,qae,qaZ,qcV,qdg,qdr]
  | 6 => [qab,qah,qaE,qcW,qdi,qdk,qem]
  | 7 => [qaO,qaW,qcn,qcR,qdd,qdp,qeg]
  | 8 => [qaT,qaU,qdw,qdy,qdz,qdI,qdK,qdL,qdT,qdW,qek]
  | 9 => [qac,qbA,qcY,qde,qdo,qef]
  | 10 => [qal,qaB,qaM,qbC,qds,qdG,qdM,qdP,qea,qeh]
  | 11 => [qam,qbJ,qcu,qcU,qda,qeq]
  | _ => [qbn,qbp,qcZ,qdf,qdl,qej]
private def s487 : Rows := qch :: s488
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v487 : Solves s487 := peel qch s488 (by decide) (by_colors _ c494 (by decide +kernel)) v488

private def c495 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaT,qaU,qcX,qdb,qeq]
  | 1 => [qak,qaw,qbJ,qcu,qdd,qeo]
  | 2 => [qac,qbc,qcZ,qda,qdn,qel]
  | 3 => [qaB,qaE,qaN,qcU,qdi,qdj,qek]
  | 4 => [qav,qbA,qcR,qdf,qdq,qei]
  | 5 => [qaM,qbC,qbF,qdg,qdo,qdN,qej]
  | 6 => [qaf,qbn,qbp,qcW,qdE,qec,qeh]
  | 7 => [qaq,qar,qcT,qdh,qdr,qeg]
  | 8 => [qaa,qae,qbM,qcY,qdp,qep]
  | 9 => [qab,qaG,qcS,qde,qdl,qen]
  | 10 => [qal,qaI,qck,qcV,qdc,qdm,qef]
  | 11 => [qah,qbX,qch,qdk,qdu,qdy,qem]
  | _ => [qds,qdt,qdv,qdw,qdx,qdz,qdA,qdB,qdD,qdF,qdG,qdI,qdK,qdL,qdM,qdO,qdP,qdQ,qdT,qdW,qdZ,qea,qee]
private def s486 : Rows := qbc :: s487
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v486 : Solves s486 := peel qbc s487 (by decide) (by_colors _ c495 (by decide +kernel)) v487

private def c496 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbX,qch,qcS,qdd,qdn,qem]
  | 1 => [qbq,qcV,qdf,qdk,qef]
  | 2 => [qaq,qar,qav,qcY,qdc,qeq]
  | 3 => [qac,qah,qak,qck,qdy,qdD,qdF,qel]
  | 4 => [qab,qaN,qdi,qdo,qeo]
  | 5 => [qaf,qal,qcZ,qdh,qdl,qei]
  | 6 => [qbM,qbP,qcx,qcR,qde,qdp,qeg]
  | 7 => [qaa,qaT,qcW,qdg,qdm,qen]
  | 8 => [qaG,qaI,qbA,qcU,qda,qdq,qej]
  | 9 => [qam,qbJ,qcu,qcX,qdj,qep]
  | 10 => [qaB,qaZ,qba,qbb,qbC,qds,qdU,qea,qeh]
  | 11 => [qaM,qaU,qcT,qdb,qdr,qek]
  | _ => [qdt,qdu,qdv,qdw,qdx,qdA,qdB,qdE,qdG,qdH,qdI,qdK,qdM,qdN,qdO,qdP,qdQ,qdT,qdW,qdZ,qec,qee]
private def s485 : Rows := qbq :: s486
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v485 : Solves s485 := peel qbq s486 (by decide) (by_colors _ c496 (by decide +kernel)) v486

private def c497 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qaZ,qcx,qdg,qdm,qeo]
  | 1 => [qat,qav,qcZ,qdq,qep]
  | 2 => [qaT,qaU,qbA,qcW,qdb,qdp,qei]
  | 3 => [qab,qal,qaI,qcT,qde,qdr,qem]
  | 4 => [qds,qdu,qdy,qdA,qdF,qdG,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdQ,qdT,qdU,qdW,qdZ,qea,qec,qee]
  | 5 => [qaw,qaN,qbb,qcR,qdt,qdx,qdB,qen]
  | 6 => [qac,qbX,qcY,qdf,qdn,qeh]
  | 7 => [qaM,qbJ,qdv,qdw,qdE,qel]
  | 8 => [qbn,qbp,qcV,qdi,qdo,qef]
  | 9 => [qck,qcn,qcu,qcX,qdd,qdj,qek]
  | 10 => [qaf,qaG,qbC,qdh,qdl,qdR,qeg]
  | 11 => [qak,qba,qch,qcU,qdc,qdk,qej]
  | _ => [qaB,qaO,qbM,qcS,qda,qeq]
private def s484 : Rows := qat :: s485
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v484 : Solves s484 := peel qat s485 (by decide) (by_colors _ c497 (by decide +kernel)) v485

private def c498 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdt,qdv,qdx,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdT,qdU,qdW,qdZ,qea,qec,qee]
  | 1 => [qaq,qar,qcS,qdg,qdl,qen]
  | 2 => [qbn,qbM,qbP,qde,qdk,qeo]
  | 3 => [qah,qbX,qch,qds,qdu,qdw,qdy,qem]
  | 4 => [qam,qat,qaJ,qcZ,qdb,qdq,qef]
  | 5 => [qal,qbC,qbF,qcY,qda,qdp,qej]
  | 6 => [qaf,qaG,qaI,qcU,qdh,qdr,qeh]
  | 7 => [qaP,qcV,qdd,qdo,qel]
  | 8 => [qab,qav,qaT,qbA,qdf,qeq]
  | 9 => [qad,qak,qcX,qdi,qdn,qeg]
  | 10 => [qbJ,qcW,qdc,qdj,qei]
  | 11 => [qaB,qaZ,qcx,qcT,qdm,qep]
  | _ => [qac,qaw,qaE,qck,qcR,qek]
private def s483 : Rows := qaP :: s484
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v483 : Solves s483 := peel qaP s484 (by decide) (by_colors _ c498 (by decide +kernel)) v484

private def c499 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qck,qcu,qcR,qdd,qeh]
  | 1 => [qav,qaT,qcU,qdi,qdl,qef]
  | 2 => [qbM,qdn,qdA,qdB,qdD,qdM,qdT,qeg]
  | 3 => [qaq,qaN,qbX,qcT,qeq]
  | 4 => [qbn,qbp,qbq,qcZ,qde,qdo]
  | 5 => [qaM,qaU,qbA,qbF,qcS,qdg,qek]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdE,qdI,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdU,qdW,qdZ,qea,qec,qee,qej]
  | 7 => [qaO,qaW,qcn,qcW,qda,qdp,qei]
  | 8 => [qaf,qbC,qcX,qdc,qdk,qem]
  | 9 => [qac,qah,qaE,qcY,qdr,qep]
  | 10 => [qan,qaB,qdh,qdm,qen]
  | 11 => [qad,qaZ,qcx,qcV,qdb,qdj,qel]
  | _ => [qab,qaw,qbJ,qdf,qdq,qeo]
private def s482 : Rows := qan :: s483
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v482 : Solves s482 := peel qan s483 (by decide) (by_colors _ c499 (by decide +kernel)) v483

private def c500 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaZ,qds,qdt,qdz,qdA,qdB,qdI,qdM,qdU,qdW,qeg]
  | 1 => [qaO,qbJ,qcX,qda,qdo,qei]
  | 2 => [qaw,qaJ,qcS,qdi,qdq,qej]
  | 3 => [qam,qan,qat,qbc,qbP,qdp,qeo]
  | 4 => [qcJ,qcV,qdc,qdk,qek]
  | 5 => [qdu,qdv,qdw,qdy,qdD,qdH,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdZ,qef]
  | 6 => [qaG,qaN,qcU,qde,qdj,qeh]
  | 7 => [qac,qak,qaT,qaW,qcZ,qdg,qeq]
  | 8 => [qah,qaE,qdf,qdE,qdF,qdG,qec,qem]
  | 9 => [qaa,qbM,qcY,qdd,qdn,qel]
  | 10 => [qaq,qav,qcR,qdh,qdl,qen]
  | 11 => [qaf,qal,qaI,qbb,qcT,qdr,qep]
  | _ => [qaB,qbA,qcW,qdb,qdm]
private def s481 : Rows := qcJ :: s482
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v481 : Solves s481 := peel qcJ s482 (by decide) (by_colors _ c500 (by decide +kernel)) v482

private def c501 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaN,qcR,qdi,qdp,qej]
  | 1 => [qab,qah,qds,qdu,qdD,qdE,qdI,qdK,qem]
  | 2 => [qak,qck,qcS,qdg,qdn,qeh]
  | 3 => [qav,qaO,qaW,qbc,qcn,qcU,qdj,qep]
  | 4 => [qaw,qaE,qcY,qda,qdo,qen]
  | 5 => [qbn,qbq,qcW,qde,qef]
  | 6 => [qaf,qam,qaJ,qcZ,qdh,qdk,qei]
  | 7 => [qdt,qdv,qdw,qdx,qdA,qdB,qdF,qdH,qdL,qdM,qdN,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdZ,qee]
  | 8 => [qbX,qcT,qdq,qek]
  | 9 => [qaM,qbU,qcX,qdc,qeq]
  | 10 => [qaG,qaT,qaU,qbA,qdb,qdm,qeo]
  | 11 => [qaa,qaP,qcV,qdf,qdr,qel]
  | _ => [qaB,qaZ,qba,qdd,qdl,qdz,qeg]
private def s480 : Rows := qbU :: s481
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v480 : Solves s480 := peel qbU s481 (by decide) (by_colors _ c501 (by decide +kernel)) v481

private def c502 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaM,qcX,qde,qdr,qeg]
  | 1 => [qbC,qcR,qdc,qdk,qem]
  | 2 => [qak,qds,qdu,qdy,qdF,qdK,qdQ,qdW,qea,qee,qeh]
  | 3 => [qam,qan,qbP,qcU,qdh,qdn,qel]
  | 4 => [qaO,qbM,qcS,qdd,qdp]
  | 5 => [qdt,qdw,qdx,qdz,qdA,qdB,qdD,qdE,qdG,qdI,qdL,qdO,qdP,qdR,qen]
  | 6 => [qah,qaN,qbX,qcW,qdm,qep]
  | 7 => [qbx,qcZ,qdb,qdl,qef]
  | 8 => [qaf,qav,qcT,qdv,qdH,qdZ,qei]
  | 9 => [qac,qck,qcn,qcV,qdg,qdj,qek]
  | 10 => [qab,qaw,qbJ,qcY,qdf,qeq]
  | 11 => [qaa,qae,qaP,qdi,qdo,qec,qej]
  | _ => [qal,qbA,qbF,qda,qdq,qeo]
private def s479 : Rows := qbx :: s480
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v479 : Solves s479 := peel qbx s480 (by decide) (by_colors _ c502 (by decide +kernel)) v480

private def c503 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qav,qaU,qbC,qcW,qdl,qep]
  | 1 => [qbn,qcV,qdc,qdj,qeg]
  | 2 => [qac,qbp,qcT,qdn,qdD,qef]
  | 3 => [qaw,qaT,qcU,qda,qdk,qek]
  | 4 => [qal,qbX,qcY,qde,qdm]
  | 5 => [qab,qcA,qcX,qdb,qeq]
  | 6 => [qdu,qdw,qdy,qdE,qdF,qdI,qdO,qdQ,qea,qej]
  | 7 => [qds,qdt,qdv,qdx,qdz,qdA,qdB,qdG,qdK,qdL,qdM,qdN,qdP,qdT,qen]
  | 8 => [qaq,qar,qcS,qdh,qdp,qeh]
  | 9 => [qah,qaG,qaI,qaM,qdd,qdr,qeo]
  | 10 => [qaa,qae,qcZ,qdg,qdo,qem]
  | 11 => [qak,qaB,qaE,qaN,qdi,qdW,qei]
  | _ => [qad,qbJ,qcR,qdf,qdq,qel]
private def s478 : Rows := qcA :: s479
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v478 : Solves s478 := peel qcA s479 (by decide) (by_colors _ c503 (by decide +kernel)) v479

private def c504 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qaT,qbA,qcX,qdf,qeq]
  | 1 => [qaG,qcS,qdc,qdj,qej]
  | 2 => [qbC,qbF,qcY,qdg,qdn,qef]
  | 3 => [qah,qbn,qcZ,qdo,qep]
  | 4 => [qbJ,qcU,qda,qdp,qek]
  | 5 => [qad,qds,qdt,qdB,qdE,qdI,qdM,qdN,qdO,qdT,qdW,qec,qee,qeg]
  | 6 => [qbd,qcV,qdd,qdr,qel]
  | 7 => [qaB,qck,qdm,qdw,qdx,qdy,qeh]
  | 8 => [qaf,qav,qcT,qdi,qdq]
  | 9 => [qbX,qcW,qde,qdk,qei]
  | 10 => [qaq,qcR,qdb,qdl,qen]
  | 11 => [qab,qaw,qaE,qbM,qdh,qeo]
  | _ => [qdu,qdv,qdz,qdA,qdD,qdK,qdL,qdZ,qea,qem]
private def s477 : Rows := qbd :: s478
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v477 : Solves s477 := peel qbd s478 (by decide) (by_colors _ c504 (by decide +kernel)) v478

theorem done11 : Solves s477 := v477

/- Template 12. Distinguished triples 156 046 367 345 012. -/
private def c527 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qaT,qbz,qbE,qdf,qdj,qeo]
  | 1 => [qaI,qaO,qaW,qcU,qdr,qef]
  | 2 => [qac,qbM,qbN,qdh,qdn,qeh]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdL,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 4 => [qaa,qae,qcZ,qde,qdo,qem]
  | 5 => [qaq,qaN,qby,qcX,qdl,qep]
  | 6 => [qab,qbA,qbK,qbP,qbZ,qcY,qeg]
  | 7 => [qaZ,qbc,qbH,qbJ,qcR,qdg,qei]
  | 8 => [qaM,qba,qbC,qcV,qdc,qdk,qel]
  | 9 => [qam,qck,qcl,qcm,qdd,qdp,qej]
  | 10 => [qah,qak,qbn,qcS,qdi,qeq]
  | 11 => [qag,qaV,qbW,qcT,qda,qdm,qek]
  | _ => [qad,qaC,qcW,qdb,qdq,qen]
private def s526 : Rows := [qaa,qab,qac,qad,qae,qag,qah,qak,qam,qaq,qaw,qaC,qaI,qaM,qaN,qaO,qaT,qaV,qaW,qaZ,qba,qbc,qbn,qby,qbz,qbA,qbC,qbE,qbH,qbJ,qbK,qbM,qbN,qbP,qbW,qbZ,qck,qcl,qcm,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdL,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v526 : Solves s526 := (by_colors _ c527 (by decide +kernel))

private def c528 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaC,qaO,qbc,qcZ,qdk,qep]
  | 1 => [qaT,qaV,qaW,qbM,qdd,qdp,qeo]
  | 2 => [qaq,qaN,qbW,qcT,qda,qeq]
  | 3 => [qag,qak,qdi,qdq,qeh]
  | 4 => [qaI,qaM,qcU,qdc,qdr,qej]
  | 5 => [qdt,qdu,qdv,qdy,qdz,qdA,qdC,qdD,qdE,qdH,qdI,qdL,qdO,qdP,qdQ,qdR,qdT,qdW,qdY,qeb,qec,qed,qee]
  | 6 => [qaZ,qbH,qcR,qdb,qdl,qei]
  | 7 => [qba,qbA,qbK,qbZ,qds,qdw,qdF,qdU,qdZ,qeg]
  | 8 => [qah,qck,qcm,qcX,qdf,qdm,qef]
  | 9 => [qad,qbz,qbJ,qcY,qdo,qel]
  | 10 => [qaw,qbD,qcS,qdh,qdn,qek]
  | 11 => [qac,qam,qbP,qcV,qdg,qdj,qem]
  | _ => [qaa,qbn,qcW,qde,qen]
private def s525 : Rows := qbD :: s526
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v525 : Solves s525 := peel qbD s526 (by decide) (by_colors _ c528 (by decide +kernel)) v526

private def c529 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qbq,qcZ,qdk,qep]
  | 1 => [qac,qbM,qbN,qbP,qde,qeq]
  | 2 => [qam,qaC,qcU,qdi,qdq,qeg]
  | 3 => [qaa,qbW,qcY,qdf,qdm,qej]
  | 4 => [qaM,qbH,qbJ,qbK,qds,qdw,qdP,qeb,qel]
  | 5 => [qag,qby,qbD,qcl,qdc,qdp,qeo]
  | 6 => [qaN,qaV,qbC,qcW,qdj,qeh]
  | 7 => [qbz,qbE,qcV,qda,qdo,qem]
  | 8 => [qab,qck,qcm,qcT,qdg,qdn,qek]
  | 9 => [qaq,qbA,qcS,qdh,qef]
  | 10 => [qah,qaZ,qba,qcX,qdb,qdr,qei]
  | 11 => [qaI,qaT,qcR,qdd,qdl,qen]
  | _ => [qdt,qdu,qdv,qdx,qdy,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdO,qdQ,qdT,qdU,qdW,qdX,qdY,qdZ,qea,qec,qed,qee]
private def s524 : Rows := qbq :: s525
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v524 : Solves s524 := peel qbq s525 (by decide) (by_colors _ c529 (by decide +kernel)) v525

private def c530 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qah,qaZ,qbD,qcX,qdk,qep]
  | 1 => [qaq,qbA,qbZ,qcS,qda,qem]
  | 2 => [qaO,qbc,qbq,qcV,qdi,qdj,qeg]
  | 3 => [qbM,qbP,qdq,qdO,qdP,qdQ,qei]
  | 4 => [qam,qaN,qcR,qdd,qdp,qen]
  | 5 => [qaC,qbC,qbE,qcW,qdh,qdU,qeh]
  | 6 => [qbn,qbz,qdf,qdl,qdH,qef]
  | 7 => [qaI,qcs,qcU,qdc,qeq]
  | 8 => [qac,qak,qba,qcT,qde,qdr,qel]
  | 9 => [qad,qag,qaM,qbW,qdo,qeo]
  | 10 => [qaw,qby,qbN,qcY,qdb,qdm,qej]
  | 11 => [qaa,qae,qcZ,qdg,qdn,qek]
  | _ => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdI,qdL,qdR,qdW,qdX,qdY,qdZ,qea,qec,qed]
private def s523 : Rows := qcs :: s524
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v523 : Solves s523 := peel qcs s524 (by decide) (by_colors _ c530 (by decide +kernel)) v524

private def c531 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qaW,qci,qcR,qdm,qep]
  | 1 => [qak,qbn,qcV,qdi,qdl,qeg]
  | 2 => [qab,qaN,qcW,qdc,qdr,qej]
  | 3 => [qaq,qbA,qdh,qdp,qef]
  | 4 => [qaZ,qba,qbH,qbK,qcX,qdd,qeq]
  | 5 => [qaa,qae,qck,qdf,qdn,qeo]
  | 6 => [qam,qaM,qcl,qcU,qde,qdk,qel]
  | 7 => [qaT,qaV,qcs,qcT,qda,qdo,qei]
  | 8 => [qaw,qbC,qbD,qcY,qdb,qek]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdL,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdX,qdZ,qea,qeb]
  | 10 => [qac,qaC,qcZ,qdq,qee,qeh]
  | 11 => [qad,qag,qby,qdg,qem]
  | _ => [qaO,qbc,qbq,qcS,qdj,qen]
private def s522 : Rows := qci :: s523
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v522 : Solves s522 := peel qci s523 (by decide) (by_colors _ c531 (by decide +kernel)) v523

private def c532 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qaM,qba,qcU,qde,qdk,qen]
  | 1 => [qak,qaN,qbA,qbZ,qdd,qdn,qeo]
  | 2 => [qaT,qaV,qby,qbD,qbN,qcX,qdc,qeq]
  | 3 => [qaZ,qbC,qbE,qcV,qdg,qdl,qef]
  | 4 => [qat,qcZ,qdb,qdj,qem]
  | 5 => [qaa,qbW,qcY,qdf,qdU,qei]
  | 6 => [qaI,qcR,qdh,qdr,qej]
  | 7 => [qab,qag,qbM,qcT,qdq,qel]
  | 8 => [qbn,qbH,qcW,qdE,qdF,qeg]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdy,qdA,qdC,qdI,qdL,qdO,qdP,qdQ,qdR,qdT,qdW,qdX,qdY,qdZ,qea,qeb,qed,qee,qek]
  | 10 => [qck,qcl,qcs,qcS,qdp,qep]
  | 11 => [qac,qaC,qaO,qdi,qdo,qec]
  | _ => [qbz,qbJ,qci,qcm,qda,qdm,qdx,qeh]
private def s521 : Rows := qat :: s522
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v521 : Solves s521 := peel qat s522 (by decide) (by_colors _ c532 (by decide +kernel)) v522

private def c533 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qaw,qcx,qcV,qdk,qep]
  | 1 => [qaO,qaW,qbz,qbE,qdg,qdj,qeo]
  | 2 => [qad,qae,qbH,qcY,qdf,qeq]
  | 3 => [qag,qak,qaV,qbJ,qcU,qdp,qeh]
  | 4 => [qam,qaC,qcZ,qdh,qei]
  | 5 => [qaI,qaT,qcR,qdd,qdl,qen]
  | 6 => [qaq,qby,qcT,qdv,qdL,qdR,qeg]
  | 7 => [qac,qbA,qbK,qbZ,qda,qdq,qek]
  | 8 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdO,qdP,qdQ,qdT,qdW,qdX,qdZ,qea,qeb,qed]
  | 9 => [qah,qat,qaM,qdb,qdr,qdY,qel]
  | 10 => [qaa,qbW,qcW,qde,qdm,qem]
  | 11 => [qaN,qbC,qbD,qcX,qdc,qdo,qej]
  | _ => [qbn,qbq,qcS,qdi,qdn,qef]
private def s520 : Rows := qcx :: s521
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v520 : Solves s520 := peel qcx s521 (by decide) (by_colors _ c533 (by decide +kernel)) v521

private def c536 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaO,qby,qcX,qdk,qep]
  | 1 => [qaw,qaM,qba,qcU,qdi,qdn,qeg]
  | 2 => [qaI,qbF,qcY,qdj,qdP,qej]
  | 3 => [qbW,qci,qcR,qde,qdq,qeh]
  | 4 => [qaa,qcV,qdf,qdr,qem]
  | 5 => [qak,qbn,qcT,qdb,qen]
  | 6 => [qaT,qaW,qbz,qcW,qdd,qef]
  | 7 => [qah,qck,qcl,qcm,qdg,qdo,qei]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdL,qdO,qdQ,qdT,qdU,qdW,qdX,qdY,qeb,qec,qed,qee]
  | 9 => [qaN,qaV,qbM,qbN,qdc,qdp,qeo]
  | 10 => [qac,qaC,qaZ,qbc,qcZ,qeq]
  | 11 => [qam,qbH,qcs,qcS,qda,qdm,qel]
  | _ => [qab,qag,qbJ,qdh,qdl,qdR,qek]
private def s535 : Rows := [qaa,qab,qac,qag,qah,qak,qam,qaq,qaw,qaC,qaI,qaM,qaN,qaO,qaT,qaV,qaW,qaZ,qba,qbc,qbn,qby,qbz,qbF,qbH,qbJ,qbM,qbN,qbW,qci,qck,qcl,qcm,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdL,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdX,qdY,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v535 : Solves s535 := (by_colors _ c536 (by decide +kernel))

private def c537 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdv,qdw,qdy,qdA,qdD,qdE,qdF,qdH,qdI,qdO,qdP,qdR,qdT,qdX,qdY,qeb,qed]
  | 1 => [qah,qcx,qda,qdm,qdx,qeg]
  | 2 => [qam,qaC,qbz,qcY,qeq]
  | 3 => [qaa,qbH,qcU,qdf,qdp,qem]
  | 4 => [qag,qaV,qbJ,qcR,qdd,qdo,qel]
  | 5 => [qbn,qby,qcT,qde,qek]
  | 6 => [qaw,qdt,qdu,qdC,qdL,qdQ,qdW,qei]
  | 7 => [qaq,qaM,qcX,qdi,qdk,qeh]
  | 8 => [qac,qak,qaO,qaW,qdg,qdr,qeo]
  | 9 => [qaN,qcW,qdc,qdn,qen]
  | 10 => [qab,qaI,qcZ,qdh,qdl,qej]
  | 11 => [qaT,qbF,qcS,qdj,qep]
  | _ => [qbW,qcV,qdb,qdq,qef]
private def s534 : Rows := qcx :: s535
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v534 : Solves s534 := peel qcx s535 (by decide) (by_colors _ c537 (by decide +kernel)) v535

private def s519 : Rows := qbF :: s520
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v519 : Solves s519 := peel qbF s520 (by decide) (redraw _ _ v534 (by decide +kernel)) v520

private def c538 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qaW,qbc,qbq,qcZ,qdb,qeq]
  | 1 => [qaI,qaT,qcR,qdd,qdl,qen]
  | 2 => [qag,qbn,qcT,qdi,qdo,qef]
  | 3 => [qad,qae,qcW,qde,qdr,qem]
  | 4 => [qam,qcd,qcS,qdh,qdQ,qei]
  | 5 => [qat,qaM,qbF,qbP,qdg,qdk,qeo]
  | 6 => [qac,qaZ,qba,qbA,qds,qdy,qdI,qdZ,qej]
  | 7 => [qah,qak,qbC,qbE,qcX,qdq,qep]
  | 8 => [qaw,qbM,qcx,qcV,qda,qdm,qeg]
  | 9 => [qab,qaN,qaV,qcm,qdc,qdp,qek]
  | 10 => [qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdL,qdO,qdP,qdR,qdT,qdU,qdW,qdY,qea,qec,qee]
  | 11 => [qaa,qck,qcU,qdf,qdn,qel]
  | _ => [qaq,qbz,qcY,qdj,qeh]
private def s518 : Rows := qcd :: s519
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v518 : Solves s518 := peel qcd s519 (by decide) (by_colors _ c538 (by decide +kernel)) v519

private def c539 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdE,qdF,qdH,qdI,qdL,qdO,qdT,qdU,qdW,qdX,qdY,qea,qeb,qec,qed,qee]
  | 1 => [qaC,qbz,qbE,qcY,qdl,qep]
  | 2 => [qaq,qat,qcS,qdh,qdp,qen]
  | 3 => [qad,qaI,qaT,qcR,qdi,qeq]
  | 4 => [qaP,qbW,qdf,qdm,qeo]
  | 5 => [qbH,qbJ,qcd,qcs,qcU,qdc,qek]
  | 6 => [qab,qbA,qbK,qbP,qbZ,qds,qdZ,qem]
  | 7 => [qac,qak,qcX,qde,qdr,qeh]
  | 8 => [qam,qbn,qcZ,qda,qdk,qej]
  | 9 => [qah,qby,qbD,qcW,qdg,qdq,qeg]
  | 10 => [qaZ,qbC,qbF,qcV,qdb,qdj,qel]
  | 11 => [qbM,qbN,qci,qcx,qcT,qdn,qdD,qei]
  | _ => [qag,qaw,qck,qdd,qdo,qef]
private def s517 : Rows := qaP :: s518
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v517 : Solves s517 := peel qaP s518 (by decide) (by_colors _ c539 (by decide +kernel)) v518

private def c540 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaI,qbA,qdh,qdn,qeo]
  | 1 => [qaO,qbc,qbz,qcV,qda,qeq]
  | 2 => [qab,qaN,qaV,qcZ,qdc,qdo,qel]
  | 3 => [qaa,qae,qaP,qbM,qcX,qej]
  | 4 => [qaT,qby,qbN,qcT,qdd,qdp,qeg]
  | 5 => [qad,qaC,qcY,qdi,qdk,qek]
  | 6 => [qak,qcI,qcS,qde,qdC,qeh]
  | 7 => [qag,qam,qbP,qcR,qdg,qdm,qem]
  | 8 => [qaw,qbH,qbJ,qcU,qdf,qdq,qef]
  | 9 => [qaq,qat,qaM,qdr,qep]
  | 10 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdA,qdE,qdF,qdH,qdI,qdO,qdP,qdQ,qdR,qdT,qdU,qdW,qdX,qdY,qdZ,qeb,qec]
  | 11 => [qah,qaW,qbK,qcW,qdb,qdj,qei]
  | _ => [qac,qaZ,qba,qdl,qdv,qdD,qdL,qen]
private def s516 : Rows := qcI :: s517
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v516 : Solves s516 := peel qcI s517 (by decide) (by_colors _ c540 (by decide +kernel)) v517

private def c541 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaI,qcn,qcR,qde,qei]
  | 1 => [qad,qaN,qda,qdn,qen]
  | 2 => [qbn,qcS,qdc,qdr,qek]
  | 3 => [qam,qbz,qbJ,qcX,qdh,qdm,qef]
  | 4 => [qaw,qaZ,qba,qcU,qdi,qdk,qej]
  | 5 => [qaa,qae,qbH,qcW,qdq,qep]
  | 6 => [qab,qbM,qci,qcV,qdl,qem]
  | 7 => [qah,qaM,qbC,qbE,qdf,qdp,qeo]
  | 8 => [qaC,qcd,qcY,qdd,qdo,qeg]
  | 9 => [qaq,qat,qcZ,qdb,qdj,qel]
  | 10 => [qag,qaV,qby,qbD,qbN,qcT,qdg,qeq]
  | 11 => [qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdH,qdI,qdL,qdO,qdP,qdQ,qdT,qdU,qdW,qdX,qdY,qea,qeb,qec,qed]
  | _ => [qac,qak,qaT,qbW,qds,qdy,qdF,qeh]
private def s515 : Rows := qcn :: s516
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v515 : Solves s515 := peel qcn s516 (by decide) (by_colors _ c541 (by decide +kernel)) v516

private def c542 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qaW,qbc,qcn,qcS,qda,qdm,qel]
  | 1 => [qac,qah,qby,qcW,qdg,qdq]
  | 2 => [qdu,qdv,qdy,qdz,qdA,qdC,qdD,qdE,qdH,qdL,qdO,qdQ,qdR,qdU,qdY,qdZ,qee,qef]
  | 3 => [qab,qaI,qcZ,qdc,qem]
  | 4 => [qbn,qbq,qbz,qcR,qdn,qep]
  | 5 => [qak,qbA,qbZ,qcY,qdd,qdk,qej]
  | 6 => [qad,qag,qaZ,qba,qdr,qeo]
  | 7 => [qaC,qaN,qcU,qdi,qdl,qek]
  | 8 => [qck,qcl,qcm,qcT,qdf,qdp,qei]
  | 9 => [qam,qaM,qbW,qcV,qdb,qeq]
  | 10 => [qaa,qae,qaP,qcX,qde,qdo,qen]
  | 11 => [qaT,qaV,qds,qdt,qdw,qdx,qdF,qdI,qdT,qdW,qdX,qed,qeh]
  | _ => [qaw,qbT,qdh,qdj,qdP,qeg]
private def s514 : Rows := qbT :: s515
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v514 : Solves s514 := peel qbT s515 (by decide) (by_colors _ c542 (by decide +kernel)) v515

private def c543 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qbM,qcx,qcR,qde,qdm,qeg]
  | 1 => [qck,qcs,qcI,qcW,qdc,qdk,qef]
  | 2 => [qdu,qdv,qdy,qdz,qdA,qdC,qdD,qdH,qdO,qdP,qdQ,qdR,qdU,qeb,qee,qel]
  | 3 => [qaq,qat,qaM,qbT,qdb,qeo]
  | 4 => [qaO,qaW,qbc,qbW,qdd,qdj]
  | 5 => [qam,qaC,qcS,qdh,qdr,qei]
  | 6 => [qaT,qaV,qds,qdt,qdw,qdx,qdE,qdF,qdI,qdT,qdW,qea,qec,qed,qeh]
  | 7 => [qad,qaI,qbH,qcY,qda,qeq]
  | 8 => [qab,qah,qcX,qdi,qdq,qek]
  | 9 => [qac,qaZ,qba,qcV,qdg,qdl,qen]
  | 10 => [qak,qaN,qbC,qcT,qdp,qdL,qej]
  | 11 => [qag,qbn,qbq,qcZ,qdo,qep]
  | _ => [qbB,qcU,qdf,qdn,qem]
private def s513 : Rows := qbB :: s514
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v513 : Solves s513 := peel qbB s514 (by decide) (by_colors _ c543 (by decide +kernel)) v514

private def c544 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qbz,qbJ,qcT,qdf,qdp,qem]
  | 1 => [qaa,qae,qbW,qcY,qdn,qep]
  | 2 => [qaC,qaN,qcW,qdi,qdm,qeh]
  | 3 => [qaI,qaO,qcU,qde,qdj,qen]
  | 4 => [qad,qbq,qbF,qda,qdk,qej]
  | 5 => [qah,qat,qaW,qbK,qcS,qdg,qef]
  | 6 => [qds,qdt,qdu,qdw,qdx,qdy,qdz,qdC,qdI,qdL,qdQ,qdR,qdW,qdY,qdZ,qea,qeb,qed,qek]
  | 7 => [qaT,qaV,qbA,qbZ,qdd,qdo,qeo]
  | 8 => [qag,qam,qcX,qdh,qdr,qei]
  | 9 => [qac,qaw,qcy,qcV,qeq]
  | 10 => [qbn,qbH,qcR,qdb,qdl]
  | 11 => [qbC,qbE,qdv,qdA,qdD,qdE,qdH,qdO,qdT,qel]
  | _ => [qaq,qcZ,qdc,qdq,qeg]
private def s512 : Rows := qcy :: s513
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v512 : Solves s512 := peel qcy s513 (by decide) (by_colors _ c544 (by decide +kernel)) v513

private def c545 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbn,qbM,qbP,qcS,qdn,qef]
  | 1 => [qaa,qaq,qdi,qdp,qeo]
  | 2 => [qak,qaw,qbq,qdu,qdA,qdF,qen]
  | 3 => [qab,qaO,qbD,qcW,qde,qdk,qel]
  | 4 => [qaC,qbC,qdf,qdq,qdU,qeh]
  | 5 => [qcu,qcR,qdd,qdl,qek]
  | 6 => [qaZ,qba,qcT,qdg,qdr,qeg]
  | 7 => [qac,qby,qbN,qcV,qdc,qem]
  | 8 => [qad,qae,qat,qbF,qcX,qdh,qeq]
  | 9 => [qbA,qbZ,qcY,qda,qdo,qei]
  | 10 => [qds,qdt,qdv,qdw,qdx,qdy,qdz,qdD,qdE,qdH,qdI,qdL,qdO,qdP,qdR,qdW,qdX,qdZ,qea,qec,qed]
  | 11 => [qah,qaI,qaM,qcZ,qdm,qep]
  | _ => [qam,qbc,qbW,qcU,qdb,qdj,qej]
private def s511 : Rows := qcu :: s512
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v511 : Solves s511 := peel qcu s512 (by decide) (by_colors _ c545 (by decide +kernel)) v512

private def c546 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qae,qbW,qcV,qdo,qep]
  | 1 => [qak,qbn,qcZ,qdc,qdn,qeg]
  | 2 => [qdt,qdv,qdw,qdy,qdz,qdD,qdE,qdF,qdL,qdO,qdP,qdW,qdX,qdY,qea,qeb,qed]
  | 3 => [qad,qaI,qaT,qdi,qdj,qeo]
  | 4 => [qaC,qcS,qdf,qdm,qen]
  | 5 => [qbH,qbJ,qcd,qcW,qdd,qdq,qeh]
  | 6 => [qaN,qaV,qbC,qcX,qda,qeq]
  | 7 => [qab,qaw,qbD,qdu,qdx,qdA,qdQ,qdT,qek]
  | 8 => [qac,qcY,qde,qdl,qef]
  | 9 => [qah,qaM,qcU,qdb,qdr,qel]
  | 10 => [qbz,qbE,qcR,qdh,qdp,qej]
  | 11 => [qag,qcA,qds,qdC,qdI,qei]
  | _ => [qaq,qby,qcT,qdg,qdk,qem]
private def s510 : Rows := qcA :: s511
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v510 : Solves s510 := peel qcA s511 (by decide) (by_colors _ c546 (by decide +kernel)) v511

private def c547 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qaN,qbD,qcV,qdo,qep]
  | 1 => [qbM,qbN,qci,qcU,qde,qeq]
  | 2 => [qaM,qbC,qcS,qdc,qdp,qek]
  | 3 => [qaa,qae,qcX,qdh,qdr]
  | 4 => [qaI,qcv,qda,qdm,qeo]
  | 5 => [qac,qaw,qaZ,qdi,qdj,qdX,qej]
  | 6 => [qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdE,qdO,qdP,qdQ,qdW,qdY,qea,qec,qel]
  | 7 => [qak,qba,qds,qdA,qdC,qdF,qdI,qdL,qed,qei]
  | 8 => [qaq,qcT,qdg,qdk,qen]
  | 9 => [qam,qbn,qcZ,qdb,qdn,qef]
  | 10 => [qag,qbW,qcR,qdd,qdq,qeh]
  | 11 => [qad,qby,qcY,qdf,qdU,qeg]
  | _ => [qaC,qbz,qbE,qcW,qdl,qdH,qem]
private def s509 : Rows := qcv :: s510
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v509 : Solves s509 := peel qcv s510 (by decide) (by_colors _ c547 (by decide +kernel)) v510

private def c548 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qaV,qaW,qcs,qcR,qdg,qeq]
  | 1 => [qaq,qaO,qbW,qdb,qdj,qeo]
  | 2 => [qaZ,qba,qcx,qcS,qdc,qdm,qel]
  | 3 => [qah,qak,qck,qcU,qdk,qep]
  | 4 => [qag,qbn,qcZ,qda,qdo,qeh]
  | 5 => [qaI,qcT,qdq,qdR,qen]
  | 6 => [qds,qdt,qdu,qdA,qdC,qdD,qdF,qdL,qdO,qdP,qdQ,qdU,qdW,qec,qed,qee]
  | 7 => [qaC,qaN,qcW,qdi,qdl,qei]
  | 8 => [qaM,qbH,qdv,qdw,qdE,qdH,qdI,qeb,qeg]
  | 9 => [qam,qbc,qcX,qdd,qdr,qej]
  | 10 => [qaw,qbM,qcY,qde,qef]
  | 11 => [qdh,qdn,qdT,qek]
  | _ => [qbG,qcV,qdf,qdp,qem]
private def s508 : Rows := qbG :: s509
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v508 : Solves s508 := peel qbG s509 (by decide) (by_colors _ c548 (by decide +kernel)) v509

private def c549 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qaT,qcX,qdi,qed,qek]
  | 1 => [qaN,qaP,qaV,qcm,qdo,qep]
  | 2 => [qds,qdt,qdv,qdw,qdy,qdA,qdC,qdE,qdI,qdL,qdP,qdR,qdT,qdU,qen]
  | 3 => [qac,qck,qdg,qdj,qeo]
  | 4 => [qag,qaM,qba,qcl,qcU,qdc,qeq]
  | 5 => [qaZ,qby,qcT,qde,qdm,qeg]
  | 6 => [qaw,qdu,qdx,qdF,qdO,qdQ,qdW,qdX,qdY,qej]
  | 7 => [qbV,qcR,qdb,qdp,qem]
  | 8 => [qbW,qcS,qda,qdq,qeh]
  | 9 => [qaC,qbz,qcW,qdh,qdl,qei]
  | 10 => [qab,qaI,qcY,qdr,qee]
  | 11 => [qbn,qcZ,qdf,qdn,qef]
  | _ => [qak,qaO,qcV,qdd,qdk,qel]
private def s507 : Rows := qbV :: s508
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v507 : Solves s507 := peel qbV s508 (by decide) (by_colors _ c549 (by decide +kernel)) v508

private def c550 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaC,qbM,qdd,qdk,qdy,qem]
  | 1 => [qab,qaT,qbz,qcT,qdg,qdo]
  | 2 => [qdx,qdA,qdD,qdE,qdI,qdO,qdU,qdX,qeg]
  | 3 => [qah,qaI,qaM,qdi,qdm,qeo]
  | 4 => [qcL,qcS,qdf,qdn,qef]
  | 5 => [qac,qby,qbN,qcV,qdc,qeq]
  | 6 => [qaq,qcR,qdh,qdl,qen]
  | 7 => [qaa,qcZ,qde,qdq,qei]
  | 8 => [qak,qba,qcX,qdb,qdr,qej]
  | 9 => [qag,qaZ,qcU,qda,qdp,qeh]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdC,qdP,qdQ,qdT,qdW,qdY,qeb,qek]
  | 11 => [qaN,qaV,qcW,qdF,qdH,qec,qel]
  | _ => [qam,qbH,qbJ,qcY,qdj,qep]
private def s506 : Rows := qcL :: s507
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v506 : Solves s506 := peel qcL s507 (by decide) (by_colors _ c550 (by decide +kernel)) v507

private def c551 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaC,qaZ,qcZ,qdm,qep]
  | 1 => [qah,qat,qds,qdu,qdW,qed,qem]
  | 2 => [qaw,qbH,qcS,qdf,qdj,qei]
  | 3 => [qab,qag,qbW,qcW,qdh,qeq]
  | 4 => [qbC,qcV,qdb,qdl,qek]
  | 5 => [qaq,qbT,qcT,qdg,qdq,qeg]
  | 6 => [qco,qcX,qdd,qdo,qej]
  | 7 => [qaI,qdw,qdz,qdA,qdD,qdO,qea,qeb,qef]
  | 8 => [qak,qaT,qcU,qdc,qdr,qel]
  | 9 => [qdt,qdv,qdx,qdy,qdC,qdE,qdF,qdH,qdI,qdL,qdT,qdU,qec]
  | 10 => [qac,qcY,qdi,qdp,qeh]
  | 11 => [qam,qbn,qcR,qde,qdk,qen]
  | _ => [qad,qbM,qda,qdn,qeo]
private def s505 : Rows := qco :: s506
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v505 : Solves s505 := peel qco s506 (by decide) (by_colors _ c551 (by decide +kernel)) v506

theorem done12 : Solves s505 := v505

/- Template 13. Distinguished triples 157 046 367 345 012. -/
private def c569 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qaW,qbW,qbY,qcg,qdd,qdj,qeo]
  | 1 => [qbn,qbz,qbJ,qda,qdo,qeh]
  | 2 => [qag,qam,qaJ,qcR,qdh,qdr,qei]
  | 3 => [qaq,qat,qck,qcl,qcX,qdk,qep]
  | 4 => [qad,qaM,qbM,qcV,qdg,qeg]
  | 5 => [qaa,qae,qaG,qcZ,qde,qem]
  | 6 => [qac,qah,qak,qdi,qdq,qel]
  | 7 => [qaT,qbC,qbD,qbE,qcT,qdp,qek]
  | 8 => [qaC,qbb,qcU,qdl,qen]
  | 9 => [qbA,qbZ,qcn,qcW,qdb,qdn,qef]
  | 10 => [qab,qaw,qbH,qcs,qcS,qdf,qeq]
  | 11 => [qav,qby,qbN,qcY,qdc,qdm,qej]
  | _ => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdT,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
private def s568 : Rows := [qaa,qab,qac,qad,qae,qag,qah,qak,qam,qaq,qat,qav,qaw,qaC,qaG,qaJ,qaM,qaO,qaT,qaW,qbb,qbn,qby,qbz,qbA,qbC,qbD,qbE,qbH,qbJ,qbM,qbN,qbW,qbY,qbZ,qcg,qck,qcl,qcn,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdE,qdF,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdT,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v568 : Solves s568 := (by_colors _ c569 (by decide +kernel))

private def c570 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaw,qcZ,qdb,qdj,qem]
  | 1 => [qby,qbD,qcY,qde,qdp,qeg]
  | 2 => [qab,qbb,qbW,qcT,qdn,qep]
  | 3 => [qaM,qbP,qcV,qdg,qdk,qei]
  | 4 => [qaT,qbz,qbY,qcW,qda,qdm,qeh]
  | 5 => [qah,qck,qcl,qcS,qdd,qeq]
  | 6 => [qaC,qbC,qbE,qdc,qdq,qeo]
  | 7 => [qaa,qae,qcX,qdh,qdr,qek]
  | 8 => [qdu,qdv,qdw,qdx,qdA,qdC,qdD,qdE,qdI,qdK,qdL,qdN,qdT,qdW,qdY,qea,qed]
  | 9 => [qac,qaG,qdt,qdy,qdO,qdP,qdR,qdX,qee,qej]
  | 10 => [qag,qbn,qcR,qdf,qdl,qen]
  | 11 => [qad,qak,qbH,qbJ,qcs,qds,qdz,qdF,qeb,qel]
  | _ => [qav,qaO,qaW,qcU,qdi,qdo,qef]
private def s567 : Rows := qbP :: s568
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v567 : Solves s567 := peel qbP s568 (by decide) (by_colors _ c570 (by decide +kernel)) v568

private def c571 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qaG,qcV,qdd,qdq,qen]
  | 1 => [qbb,qbC,qbD,qcX,qde,qeq]
  | 2 => [qbz,qbE,qbJ,qbY,qcY,qda,qdl,qek]
  | 3 => [qaT,qbM,qbN,qbP,qcg,qcU,qdk,qep]
  | 4 => [qam,qaC,qcZ,qdb,qdm,qem]
  | 5 => [qab,qah,qdr,qdW,qec,qed,qee,qeg]
  | 6 => [qak,qbq,qcS,qdi,qej]
  | 7 => [qaM,qbA,qcW,qdg,qdn,qei]
  | 8 => [qby,qcl,qdu,qdw,qdy,qdA,qdC,qdI,qdK,qdN,qdX,qeh]
  | 9 => [qaq,qav,qck,qdc,qdj,qeo]
  | 10 => [qag,qbW,qcT,qdh,qdo,qef]
  | 11 => [qds,qdt,qdv,qdx,qdD,qdE,qdF,qdH,qdO,qdP,qdT,qdY,qdZ,qea,qeb,qel]
  | _ => [qac,qbH,qcs,qcR,qdf,qdp]
private def s566 : Rows := qbq :: s567
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v566 : Solves s566 := peel qbq s567 (by decide) (by_colors _ c571 (by decide +kernel)) v567

private def c572 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qck,qcV,qdb,qdo,qef]
  | 1 => [qav,qby,qbD,qcl,qcT,qdn,qep]
  | 2 => [qaM,qbC,qbE,qcX,qde,qdl,qek]
  | 3 => [qac,qaG,qaJ,qcg,qcR,qdt,qej]
  | 4 => [qaa,qae,qaT,qdE,qdI,qdN,qdT,qen]
  | 5 => [qaC,qbb,qdi,qdm,qeh]
  | 6 => [qab,qam,qcZ,qdh,qdp,qeg]
  | 7 => [qbn,qbq,qbz,qdf,qdj,qeo]
  | 8 => [qag,qaw,qbM,qbN,qcY,qdd,qeq]
  | 9 => [qaq,qaO,qcS,qda,qdr,qel]
  | 10 => [qbW,qbY,qcW,qdc,qdq,qei]
  | 11 => [qds,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdF,qdH,qdK,qdL,qdO,qdP,qdR,qdW,qdX,qdY,qea,qec,qed,qee]
  | _ => [qak,qbK,qcU,qdg,qdk,qem]
private def s565 : Rows := qbK :: s566
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v565 : Solves s565 := peel qbK s566 (by decide) (by_colors _ c572 (by decide +kernel)) v566

private def c573 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaJ,qaT,qcS,qdd,qdj,qen]
  | 1 => [qaq,qaO,qcZ,qda,qdp,qeg]
  | 2 => [qab,qbW,qbY,qcY,qde,qdo,qeh]
  | 3 => [qac,qbM,qbN,qcg,qcV,qdl,qem]
  | 4 => [qdu,qdw,qdy,qdA,qdC,qdD,qdE,qdH,qdI,qdK,qdO,qdR,qdT,qdY,qeb,qee,qef]
  | 5 => [qaM,qbH,qbJ,qcT,qdg,qdm,qek]
  | 6 => [qak,qbF,qcX,qdb,qdq,qej]
  | 7 => [qaa,qbn,qdf,qdr,qeo]
  | 8 => [qah,qav,qaW,qby,qcU,qep]
  | 9 => [qaw,qbb,qcR,qdi,qdn,qei]
  | 10 => [qag,qds,qdt,qdv,qdx,qdF,qdL,qdN,qdP,qdW,qdX,qec,qed]
  | 11 => [qck,qcl,qcs,qcW,qdc,qdk,qel]
  | _ => [qam,qaC,qbz,qdh,qeq]
private def s564 : Rows := qbF :: s565
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v564 : Solves s564 := peel qbF s565 (by decide) (by_colors _ c573 (by decide +kernel)) v565

private def c574 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qat,qaW,qcS,qdg,qdj,qen]
  | 1 => [qaC,qcz,qdc,qdv,qei]
  | 2 => [qam,qaJ,qcZ,qdd,qdq,qeg]
  | 3 => [qab,qae,qbD,qcX,qdf,qdn,qem]
  | 4 => [qaM,qbC,qcT,qde,qdo,qel]
  | 5 => [qag,qaO,qbW,qcR,qdm,qdx,qek]
  | 6 => [qaq,qav,qby,qdh,qdl,qeo]
  | 7 => [qad,qak,qbF,qcY,qdb,qdp,qej]
  | 8 => [qaw,qbq,qbH,qcW,qda,qeq]
  | 9 => [qaa,qbn,qcV,qdr,qep]
  | 10 => [qdt,qdu,qdw,qdz,qdA,qdC,qdD,qdF,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdT,qdW,qdX,qea,qeb,qed]
  | 11 => [qac,qbA,qbK,qbZ,qds,qdy,qdE,qdZ,qef]
  | _ => [qaG,qaT,qcU,qdi,qdk,qeh]
private def s563 : Rows := qcz :: s564
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v563 : Solves s563 := peel qcz s564 (by decide) (by_colors _ c574 (by decide +kernel)) v564

private def c575 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qaO,qaW,qbM,qcR,qdm,qep]
  | 1 => [qac,qcd,qcY,qdl,qek]
  | 2 => [qaw,qaT,qcS,qdi,qdo,qei]
  | 3 => [qaa,qae,qcW,qdh,qdr,qej]
  | 4 => [qaG,qck,qdt,qdu,qdw,qdx,qdy,qdA,qdC,qdN,qee,qeh]
  | 5 => [qds,qdv,qdz,qdD,qdE,qdF,qdH,qdI,qdK,qdL,qdO,qdP,qdR,qdT,qdW,qdY,qdZ,qea,qec]
  | 6 => [qbn,qbq,qcZ,qdf,qdn,qeg]
  | 7 => [qad,qat,qbF,qda,qdk,qel]
  | 8 => [qaq,qaM,qbz,qcX,qdc,qeq]
  | 9 => [qah,qbb,qcz,qcU,qdg,qef]
  | 10 => [qab,qam,qaJ,qcV,qdb,qdq,qen]
  | 11 => [qag,qbA,qbP,qcn,qdd,qdj,qeo]
  | _ => [qak,qbC,qbE,qcT,qde,qdp,qem]
private def s562 : Rows := qcd :: s563
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v562 : Solves s562 := peel qcd s563 (by decide) (by_colors _ c575 (by decide +kernel)) v563

private def c576 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qbW,qbZ,qcg,qcY,qde,qdT,qef]
  | 1 => [qaT,qbC,qbF,qdg,qdk,qeo]
  | 2 => [qaq,qav,qcZ,qdj,qeh]
  | 3 => [qbd,qcX,qdd,qdn,qen]
  | 4 => [qab,qbA,qbK,qcS,qdh,qdo,qel]
  | 5 => [qag,qaw,qby,qbD,qds,qdC,qdE,qem]
  | 6 => [qbH,qbJ,qcd,qdf,qdl,qei]
  | 7 => [qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdD,qdI,qdK,qdL,qdN,qdO,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 8 => [qah,qbn,qcW,qdr,qep]
  | 9 => [qad,qcR,qdi,qdp,qej]
  | 10 => [qbz,qbE,qbY,qcV,qdc,qdq,qek]
  | 11 => [qaG,qck,qcs,qcT,qda,qdm,qeg]
  | _ => [qaC,qbM,qcU,qdb,qeq]
private def s561 : Rows := qbd :: s562
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v561 : Solves s561 := peel qbd s562 (by decide) (by_colors _ c576 (by decide +kernel)) v562

private def c577 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qaW,qcW,qdb,qdp,qei]
  | 1 => [qcI,qcS,qdf,qdl,qef]
  | 2 => [qab,qav,qbM,qcT,qdh,qdn]
  | 3 => [qaa,qae,qaT,qcZ,qdo,qel]
  | 4 => [qby,qdc,qdv,qdz,qdD,qdH,qdL,qdR,qeg]
  | 5 => [qad,qbb,qcX,qdi,qdj,qej]
  | 6 => [qaw,qbz,qcV,qda,qdq,qek]
  | 7 => [qaG,qbH,qbJ,qbK,qcY,qdd,qeq]
  | 8 => [qak,qaO,qbd,qbN,qde,qdm,qeo]
  | 9 => [qag,qam,qaJ,qaM,qcU,qdr,qep]
  | 10 => [qac,qaC,qbA,qbP,qds,qdy,qdZ,qem]
  | 11 => [qdt,qdu,qdw,qdx,qdA,qdC,qdE,qdF,qdI,qdK,qdN,qdO,qdP,qdT,qdW,qdX,qdY,qeb,qec,qeh]
  | _ => [qaq,qat,qcR,qdg,qdk,qen]
private def s560 : Rows := qcI :: s561
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v560 : Solves s560 := peel qcI s561 (by decide) (by_colors _ c577 (by decide +kernel)) v561

private def c578 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qaM,qbW,qcU,qdk,qep]
  | 1 => [qab,qbH,qcX,qdf,qdq,qeh]
  | 2 => [qaF,qcZ,qdh,qdm,qek]
  | 3 => [qac,qaG,qby,qcl,qcT,qde,qeq]
  | 4 => [qbb,qcR,qdd,qdl,qen]
  | 5 => [qad,qak,qaT,qcS,qdr,qdY,qel]
  | 6 => [qbn,qbz,qcW,qda,qdn]
  | 7 => [qds,qdv,qdz,qdA,qdH,qdO,qdP,qdR,qdT,qdW,qdX,qea,qeb,qec,qed,qee,qeg]
  | 8 => [qbA,qcn,qdt,qdu,qdw,qdx,qdy,qdE,qdF,qdI,qdN,qdZ,qej]
  | 9 => [qbM,qbN,qbP,qcg,qcY,qdb,qei]
  | 10 => [qaq,qaO,qdi,qdp,qef]
  | 11 => [qbC,qbD,qbE,qbF,qcV,qdg,qdo,qem]
  | _ => [qck,qcs,qcz,qcI,qdc,qdj,qeo]
private def s559 : Rows := qaF :: s560
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v559 : Solves s559 := peel qaF s560 (by decide) (by_colors _ c578 (by decide +kernel)) v560

private def c579 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qaO,qaW,qbd,qbq,qcZ,qeq]
  | 1 => [qbT,qcY,qdb,qdl,qef]
  | 2 => [qbb,qcT,qdi,qdj,qel]
  | 3 => [qaa,qae,qcW,qdg,qdr,qej]
  | 4 => [qam,qav,qaT,qby,qds,qdH,qdT,qdX,qei]
  | 5 => [qad,qaM,qcl,qcX,qdf,qdn,qeg]
  | 6 => [qbn,qbz,qcV,qda,qdo,qeh]
  | 7 => [qbW,qbY,qcR,qdc,qdm,qem]
  | 8 => [qag,qaw,qaF,qaJ,qbZ,qcU,qdq,qep]
  | 9 => [qaC,qbA,qcn,qdd,qdk,qdy,qek]
  | 10 => [qdt,qdu,qdv,qdw,qdx,qdz,qdA,qdC,qdD,qdE,qdF,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdW,qdY,qdZ,qed,qee]
  | 11 => [qac,qaG,qck,qde,qeo]
  | _ => [qab,qah,qcS,qdh,qdp,qen]
private def s558 : Rows := qbT :: s559
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v558 : Solves s558 := peel qbT s559 (by decide) (by_colors _ c579 (by decide +kernel)) v559

private def c580 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdu,qdv,qdx,qdy,qdz,qdA,qdD,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdT,qdW,qea,qeb,qec,qee]
  | 1 => [qac,qaT,qcs,qcT,qdg,qdj,qek]
  | 2 => [qbB,qcX,qdf,qdq,qei]
  | 3 => [qam,qbC,qcI,qdb,qdn,qeo]
  | 4 => [qaw,qaM,qbM,qcV,qdd,qeq]
  | 5 => [qad,qbq,qcR,qdi,qdo,qej]
  | 6 => [qah,qak,qav,qck,qdm,qep]
  | 7 => [qbH,qbT,qcY,qda,qdp,qeh]
  | 8 => [qag,qbn,qcW,qdc,qdr,qef]
  | 9 => [qaO,qaW,qbW,qds,qdt,qdw,qdE,qdF,qdR,qed,qeg]
  | 10 => [qaq,qat,qcZ,qdh,qdk,qel]
  | 11 => [qab,qaG,qaJ,qcg,qcS,qde,qdC,qem]
  | _ => [qaC,qbb,qcU,qdl,qen]
private def s557 : Rows := qbB :: s558
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v557 : Solves s557 := peel qbB s558 (by decide) (by_colors _ c580 (by decide +kernel)) v558

private def c581 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qav,qcU,qdl,qep]
  | 1 => [qaG,qaJ,qaM,qcg,qcS,qdn,qdC,qei]
  | 2 => [qaa,qaq,qcZ,qdg,qeq]
  | 3 => [qag,qby,qbN,qcY,qdd,qdp,qeh]
  | 4 => [qab,qbb,qcV,qdc,qdr,qel]
  | 5 => [qcv,qcX,qdb,qdj,qek]
  | 6 => [qaC,qbM,qdw,qdO,qec,qeg]
  | 7 => [qds,qdt,qdu,qdv,qdx,qdy,qdz,qdA,qdE,qdF,qdH,qdI,qdK,qdL,qdN,qdW,qdX,qdY,qea,qed,qem]
  | 8 => [qaw,qbC,qbD,qbE,qdh,qdo,qeo]
  | 9 => [qac,qam,qbW,qda,qdP,qej]
  | 10 => [qad,qae,qcW,qdi,qdq]
  | 11 => [qbn,qcR,qdf,qdk,qen]
  | _ => [qbz,qbY,qcT,qde,qdm,qef]
private def s556 : Rows := qcv :: s557
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v556 : Solves s556 := peel qcv s557 (by decide) (by_colors _ c581 (by decide +kernel)) v557

private def c582 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qbD,qcV,qdb,qdl,qem]
  | 1 => [qaq,qcT,qdi,qdq,qef]
  | 2 => [qaT,qaW,qby,qcX,qdf,qdm,qeg]
  | 3 => [qac,qcj,qcY,qde,qeq]
  | 4 => [qaC,qbC,qbE,qdh,qeh]
  | 5 => [qav,qbH,qcs,qdd,qdj,qeo]
  | 6 => [qak,qaO,qcU,qdg,qdk,qen]
  | 7 => [qdt,qdu,qdv,qdy,qdA,qdC,qdD,qdI,qdK,qdO,qdR,qdT,qdW,qdX,qea,qeb,qee,qek]
  | 8 => [qah,qbb,qcZ,qda,qdp,qei]
  | 9 => [qbz,qbJ,qds,qdw,qdx,qdz,qdE,qdF,qdP,qdY,qel]
  | 10 => [qaa,qae,qck,qcW,qdn,qep]
  | 11 => [qag,qbn,qcR,qdc,qdr]
  | _ => [qad,qaM,qcl,qcS,qdo,qej]
private def s555 : Rows := qcj :: s556
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v555 : Solves s555 := peel qcj s556 (by decide) (by_colors _ c582 (by decide +kernel)) v556

private def c583 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qbn,qcV,qdi,qdk,qef]
  | 1 => [qaG,qaJ,qcg,qdh,qdm,qeo]
  | 2 => [qaM,qbH,qcS,qdp,qep]
  | 3 => [qck,qcR,qdc,qdn,qek]
  | 4 => [qbG,qde,qdo,qel]
  | 5 => [qbM,qcY,qdg,qdl,qeg]
  | 6 => [qds,qdA,qdC,qdD,qdE,qdF,qdL,qdO,qdP,qdR,qdW,qeb,qec,qed,qei]
  | 7 => [qaq,qav,qcZ,qdq,qee,qeh]
  | 8 => [qaC,qbb,qcT,qdd,qeq]
  | 9 => [qag,qaw,qcW,qda,qdr,qem]
  | 10 => [qaO,qbW,qcU,qdf,qdj,qej]
  | 11 => [qaT,qcs,qdt,qdu,qdv,qdw,qdH,qdI,qdN,qdT]
  | _ => [qah,qak,qaW,qcX,qdb,qdK,qen]
private def s554 : Rows := qbG :: s555
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v554 : Solves s554 := peel qbG s555 (by decide) (by_colors _ c583 (by decide +kernel)) v555

private def c584 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qav,qbN,qcT,qdn,qep]
  | 1 => [qab,qaG,qcV,qdb,qdr,qem]
  | 2 => [qam,qaC,qcZ,qdh,qdk,qei]
  | 3 => [qbH,qcW,qdc,qdm,qeg]
  | 4 => [qds,qdt,qdu,qdv,qdx,qdA,qdC,qdF,qdH,qdO,qdT,qdW,qdX,qdY,qec,qel]
  | 5 => [qbz,qcU,qda,qdq,qej]
  | 6 => [qcL,qcS,qde,qdj,qek]
  | 7 => [qaa,qaq,qcY,qdi,qeq]
  | 8 => [qah,qbM,qdy,qdD,qdK,qdP]
  | 9 => [qbJ,qdw,qdE,qdI,qdN,qeb,qef]
  | 10 => [qac,qaT,qcR,qdf,qdp,qeh]
  | 11 => [qbb,qby,qdg,qdl,qeo]
  | _ => [qag,qaM,qcX,qdd,qdo,qen]
private def s553 : Rows := qcL :: s554
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v553 : Solves s553 := peel qcL s554 (by decide) (by_colors _ c584 (by decide +kernel)) v554

private def c585 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qcZ,qdg,qed,qek]
  | 1 => [qab,qbW,qcS,qdh,qdo,qej]
  | 2 => [qaO,qcR,qde,qdr,qeg]
  | 3 => [qck,qcV,qdf,qdp,qef]
  | 4 => [qaC,qbb,qcU,qdc,qeq]
  | 5 => [qaw,qby,qdd,qdk,qeo]
  | 6 => [qbV,qda,qdq,qdP,qel]
  | 7 => [qav,qbY,qcY,qdm,qep]
  | 8 => [qag,qaM,qcl,qcX,qdl,qdL,qei]
  | 9 => [qak,qbn,qbz,qdF,qdY,qeh]
  | 10 => [qac,qaG,qcT,qdi,qdn,qem]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdA,qdC,qdE,qdI,qdK,qdN,qdO,qdR,qdT,qdW,qdX,qee]
  | _ => [qaT,qcW,qdb,qdj,qen]
private def s552 : Rows := qbV :: s553
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v552 : Solves s552 := peel qbV s553 (by decide) (by_colors _ c585 (by decide +kernel)) v553

theorem done13 : Solves s552 := v552

/- Template 14. Distinguished triples 236 245 135 034 012. -/
private def c624 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qbr,qby,qbN,qcT,qdk,qei]
  | 1 => [qaB,qaN,qcW,qdc,qdr,qef]
  | 2 => [qap,qbW,qbX,qbY,qcU,qdq,qep]
  | 3 => [qaM,qaP,qbC,qdg,qdo,qej]
  | 4 => [qaj,qbj,qbu,qbA,qdb,qeo]
  | 5 => [qao,qbH,qcX,qdh,qdj,qeh]
  | 6 => [qav,qaD,qaZ,qba,qdd,qdl,qen]
  | 7 => [qau,qaQ,qcS,qdi,qdn,qek]
  | 8 => [qag,qaG,qaO,qcZ,qda,qeq]
  | 9 => [qaa,qbM,qcY,qde,qdm,qel]
  | 10 => [qaz,qbz,qbJ,qcR,qdf,qem]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | _ => [qak,qck,qcn,qcp,qcV,qdp,qdM,qeg]
private def s623 : Rows := [qaa,qag,qaj,qak,qao,qap,qau,qav,qaz,qaB,qaD,qaG,qaM,qaN,qaO,qaP,qaQ,qaT,qaZ,qba,qbj,qbr,qbu,qby,qbz,qbA,qbC,qbH,qbJ,qbM,qbN,qbW,qbX,qbY,qck,qcn,qcp,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v623 : Solves s623 := (by_colors _ c624 (by decide +kernel))

private def c625 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qba,qdb,qdu,qdC,qdY,qel]
  | 1 => [qaj,qbA,qdp,qdI,qdK,qdN,qem]
  | 2 => [qaN,qbC,qcW,qdg,qdn,qef]
  | 3 => [qaB,qaD,qaQ,qcZ,qdf,qdj,qeh]
  | 4 => [qak,qav,qcs,qcT,qdd,qeq]
  | 5 => [qag,qaG,qaO,qda,qdr,qeo]
  | 6 => [qaz,qbM,qbN,qcS,qdq,qdQ,qej]
  | 7 => [qaa,qaP,qcX,qdi,qdo,qei]
  | 8 => [qao,qau,qcV,qdh,qdl,qen]
  | 9 => [qby,qbX,qcY,qde,qdk,qek]
  | 10 => [qap,qaM,qbW,qbY,qcU,qep]
  | 11 => [qds,qdt,qdv,qdw,qdA,qdE,qdF,qdJ,qdM,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdX,qdZ,qea,qec,qed,qeg]
  | _ => [qbj,qbu,qbz,qcR,qdc,qdm]
private def s622 : Rows := qcs :: s623
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v622 : Solves s622 := peel qcs s623 (by decide) (by_colors _ c625 (by decide +kernel)) v623

private def c626 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaz,qbH,qbJ,qcY,qdf,qdU,qef]
  | 1 => [qaa,qaZ,qbC,qcV,qdg,qeq]
  | 2 => [qaB,qaM,qcU,qdi,qdl,qeg]
  | 3 => [qck,qcn,qcp,qcs,qcW,qdb,qdj,qel]
  | 4 => [qbj,qbr,qby,qcS,qdc,qdo,qei]
  | 5 => [qaH,qaN,qcT,qdd,qdr,qej]
  | 6 => [qav,qcZ,qde,qdm,qem]
  | 7 => [qao,qaT,qbA,qcR,qdp,qep]
  | 8 => [qap,qbz,qbY,qda,qdq,qeo]
  | 9 => [qaj,qbM,qcX,qdh,qdk,qeh]
  | 10 => [qdt,qdu,qdw,qdA,qdC,qdI,qdK,qdM,qdO,qdP,qdQ,qdR,qdT,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 11 => [qaO,qaP,qbW,qdn,qek]
  | _ => [qag,qaD,qaQ,qds,qdv,qdE,qdS,qen]
private def s621 : Rows := qaH :: s622
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v621 : Solves s621 := peel qaH s622 (by decide) (by_colors _ c626 (by decide +kernel)) v622

private def c627 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaB,qaD,qaZ,qba,qdc,qdr,qeo]
  | 1 => [qaM,qbW,qcT,qde,qdk,qek]
  | 2 => [qav,qaO,qby,qcV,qdf,qeq]
  | 3 => [qaT,qbr,qbR,qda,qdt,qeh]
  | 4 => [qaa,qbj,qbu,qcU,qdn,qep]
  | 5 => [qds,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdJ,qdK,qdM,qdP,qdS,qdT,qdU,qdV,qdW,qdX,qdZ,qeb,qed,qee]
  | 6 => [qck,qcn,qcs,qcW,qdd,qdj,qel]
  | 7 => [qak,qbA,qcS,qdg,qdm,qem]
  | 8 => [qaN,qaP,qbH,qcX,qdI,qdN,qei]
  | 9 => [qaj,qaG,qdq,qdO,qdQ,qdR,qen]
  | 10 => [qag,qaz,qcZ,qdh,qdo,qef]
  | 11 => [qap,qaQ,qcR,qdi,qdp,qeg]
  | _ => [qau,qaH,qbX,qcY,qdb,qdl,qej]
private def s620 : Rows := qbR :: s621
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v620 : Solves s620 := peel qbR s621 (by decide) (by_colors _ c627 (by decide +kernel)) v621

private def c628 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdA,qdE,qdF,qdJ,qdK,qdN,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdX,qdY,qea,qeb,qec,qed,qee]
  | 1 => [qaj,qbj,qcS,qdi,qdo,qeh]
  | 2 => [qaz,qbH,qcR,qdb,qdq,qek]
  | 3 => [qaZ,qbu,qbC,qcT,qde,qdk,qef]
  | 4 => [qaa,qaQ,qcZ,qdf,qdp,qej]
  | 5 => [qao,qaO,qcX,qdI,qdM,qen]
  | 6 => [qbM,qbR,qcY,qdc,qdj,qel]
  | 7 => [qaB,qaM,qbz,qcW,qep]
  | 8 => [qap,qbW,qbX,qbY,qcU,qdh,qeq]
  | 9 => [qav,qby,qbN,qdd,qdl,qem]
  | 10 => [qaG,qck,qcn,qcp,qda,qdn,qeo]
  | 11 => [qau,qaH,qaV,qdr,qdZ,qei]
  | _ => [qak,qba,qbA,qcV,qdg,qdm,qeg]
private def s619 : Rows := qaV :: s620
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v619 : Solves s619 := peel qaV s620 (by decide) (by_colors _ c628 (by decide +kernel)) v620

private def c629 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaj,qbM,qcX,qdb,qem]
  | 1 => [qau,qaT,qaV,qbC,qdc,qdo,qeo]
  | 2 => [qbq,qcS,qdf,qdn,qen]
  | 3 => [qak,qba,qcT,qdi,qdp,qeg]
  | 4 => [qaN,qby,qbN,qbX,qdv,qdw,qej]
  | 5 => [qaM,qbz,qbR,qbY,qcV,qdl,qep]
  | 6 => [qao,qbW,qcR,qde,qdq,qeh]
  | 7 => [qag,qaG,qaH,qcZ,qdh,qeq]
  | 8 => [qds,qdt,qdu,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdQ,qdT,qdU,qdX,qdY,qdZ,qeb,qec,qed,qee,qei]
  | 9 => [qav,qaD,qbA,qcY,qdd,qdj,qek]
  | 10 => [qbH,qbJ,qcs,qcW,qdg,qdm,qef]
  | 11 => [qap,qck,qcU,qda,qdk,qel]
  | _ => [qaa,qaB,qaZ,qdr,qdW,qea]
private def s618 : Rows := qbq :: s619
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v618 : Solves s618 := peel qbq s619 (by decide) (by_colors _ c629 (by decide +kernel)) v619

private def c630 (i : Fin 13) : Rows := match i.val with
  | 0 => [qao,qbH,qcY,qdg,qdj,qeh]
  | 1 => [qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdO,qdP,qdQ,qdR,qdS,qdU,qdW,qdX,qdZ,qea,qeb,qee]
  | 2 => [qbj,qbq,qbz,qbJ,qds,qdV,qdY,qek]
  | 3 => [qaM,qba,qbA,qcU,qdb,qdn,qel]
  | 4 => [qaj,qav,qaZ,qdc,qdr,qeo]
  | 5 => [qag,qaD,qcR,qdh,qdm,qen]
  | 6 => [qck,qcp,qcs,qcS,qdf,qdp,qef]
  | 7 => [qaz,qby,qde,qdq,qdT,qeg]
  | 8 => [qak,qaT,qaV,qbr,qbC,qcT,qep]
  | 9 => [qaN,qcg,qcV,qda,qdl,qei]
  | 10 => [qaB,qaO,qaP,qcn,qcW,qdd,qeq]
  | 11 => [qaa,qaQ,qcX,qdi,qdo,qej]
  | _ => [qap,qau,qcZ,qdk,qem]
private def s617 : Rows := qcg :: s618
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v617 : Solves s617 := peel qcg s618 (by decide) (by_colors _ c630 (by decide +kernel)) v618

private def c631 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaB,qaD,qaZ,qba,qbA,qcU,qep]
  | 1 => [qak,qbz,qbY,qcT,qdh,qdn,qei]
  | 2 => [qau,qaH,qck,qcn,qds,qdw,qdA,qdJ,qee,qeg]
  | 3 => [qag,qaO,qbW,qdf,qdm,qeo]
  | 4 => [qaN,qaP,qaV,qcX,qdd,qdo,qen]
  | 5 => [qdt,qdu,qdv,qdC,qdE,qdF,qdI,qdK,qdM,qdN,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdY,qdZ,qec,qed]
  | 6 => [qbj,qbq,qbr,qbu,qcR,qdb,qeq]
  | 7 => [qap,qaQ,qcS,qda,qdr,qel]
  | 8 => [qav,qbM,qcV,qdc,qdj,qem]
  | 9 => [qbL,qcY,qdg,qdl,qek]
  | 10 => [qao,qaM,qcZ,qde,qdp,qeh]
  | 11 => [qaz,qaT,qcW,qdi,qdk,qef]
  | _ => [qaa,qaG,qcg,qdq,qdO,qej]
private def s616 : Rows := qbL :: s617
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v616 : Solves s616 := peel qbL s617 (by decide) (by_colors _ c631 (by decide +kernel)) v617

private def c632 (i : Fin 13) : Rows := match i.val with
  | 0 => [qao,qaO,qcZ,qdg,qdj,qej]
  | 1 => [qak,qaH,qck,qcn,qcp,qcV,qep]
  | 2 => [qbz,qbJ,qbR,qcY,qda,qdp,qeh]
  | 3 => [qaa,qaG,qbH,qcs,qds,qdN,qei]
  | 4 => [qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdM,qdO,qdP,qdR,qdS,qdT,qdU,qdW,qdX,qdY,qdZ,qeb,qec,qed,qee]
  | 5 => [qag,qaZ,qba,qbC,qcX,qdc,qeq]
  | 6 => [qby,qbL,qbX,qcT,qdf,qdq,qeg]
  | 7 => [qaB,qaM,qcW,qdd,qdl,qen]
  | 8 => [qaQ,qbM,qbN,qdb,qdn,qel]
  | 9 => [qaz,qaT,qcS,qdi,qdo,qef]
  | 10 => [qap,qau,qcU,qdr,qea,qem]
  | 11 => [qaj,qbW,qcg,qdh,qdk,qeo]
  | _ => [qbl,qbA,qcR,qde,qdm,qek]
private def s615 : Rows := qbl :: s616
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v615 : Solves s615 := peel qbl s616 (by decide) (by_colors _ c632 (by decide +kernel)) v616

private def c633 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaj,qaO,qbL,qcS,qdp,qep]
  | 1 => [qap,qbW,qbX,qbY,qdd,qem]
  | 2 => [qaG,qaQ,qbz,qbJ,qcR,qdc,qeq]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qed]
  | 4 => [qak,qav,qaD,qcT,qdh,qdr,qei]
  | 5 => [qaa,qaB,qcY,qdf,qdm,qen]
  | 6 => [qaN,qaP,qdi,qdn,qel]
  | 7 => [qaz,qcx,qcV,qda,qeg]
  | 8 => [qaM,qbH,qcX,qdk,qek]
  | 9 => [qag,qaV,qbC,qcW,qdg,qdj,qeh]
  | 10 => [qbj,qbl,qbq,qcZ,qde,qdo,qef]
  | 11 => [qau,qaH,qbA,qcU,qdb,qdq,qej]
  | _ => [qao,qaT,qbr,qby,qdl,qeo]
private def s614 : Rows := qcx :: s615
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v614 : Solves s614 := peel qcx s615 (by decide) (by_colors _ c633 (by decide +kernel)) v615

private def c634 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaQ,qbA,qdb,qdj,qeo]
  | 1 => [qao,qau,qbR,qcV,qdc,qem]
  | 2 => [qaz,qaT,qbM,qbN,qdk,qep]
  | 3 => [qag,qaZ,qba,qcT,qdi,qdm,qel]
  | 4 => [qap,qbz,qcX,qdq,qef]
  | 5 => [qbj,qbl,qbq,qbu,qcR,qdn,qen]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qec,qee]
  | 7 => [qaj,qav,qcZ,qdh,qdl,qek]
  | 8 => [qaM,qaP,qcc,qcW,qdd,qeq]
  | 9 => [qaa,qbC,qcY,qdg,qdo,qej]
  | 10 => [qak,qaH,qaO,qcS,qde,qdr,qei]
  | 11 => [qaN,qaV,qby,qcU,qdf,qdp,qeh]
  | _ => [qck,qcn,qcp,qcx,qda,qeg]
private def s613 : Rows := qcc :: s614
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v613 : Solves s613 := peel qcc s614 (by decide) (by_colors _ c634 (by decide +kernel)) v614

private def c635 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbH,qbL,qcc,qcs,qcW,qdl,qeg]
  | 1 => [qao,qby,qcV,qdc,qdq,qel]
  | 2 => [qaT,qbM,qbN,qbR,qdp,qeo]
  | 3 => [qap,qbk,qbC,qdb,qeq]
  | 4 => [qaj,qav,qaZ,qcT,qdr,qep]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdK,qdM,qdN,qdO,qdQ,qdR,qdS,qdT,qdU,qdW,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 6 => [qaG,qaN,qaV,qcR,qdi,qdX,qei]
  | 7 => [qaB,qaD,qaO,qcZ,qdd,qdj,qek]
  | 8 => [qaQ,qbz,qbJ,qbY,qda,qdo,qeh]
  | 9 => [qag,qbA,qcX,qdf,qdm,qem]
  | 10 => [qck,qcn,qcp,qcx,qcS,qdg,qdn,qef]
  | 11 => [qaa,qbW,qcg,qcU,qdh,qej]
  | _ => [qak,qaz,qcY,qde,qdk,qen]
private def s612 : Rows := qbk :: s613
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v612 : Solves s612 := peel qbk s613 (by decide) (by_colors _ c635 (by decide +kernel)) v613

private def c636 (i : Fin 13) : Rows := match i.val with
  | 0 => [qao,qau,qaO,qbH,qeo]
  | 1 => [qck,qcp,qcs,qcx,qcS,qda,qdl,qel]
  | 2 => [qaG,qaH,qcg,qcV,qdd,qdk,qem]
  | 3 => [qak,qaB,qaD,qcc,qcU,qdq,qeh]
  | 4 => [qaT,qaV,qcR,qdi,qdp,qek]
  | 5 => [qag,qaZ,qbu,qcZ,qdc,qdj,qei]
  | 6 => [qaz,qaN,qbM,qde,qeq]
  | 7 => [qbj,qbk,qbl,qbq,qbr,qcW,qdr,qep]
  | 8 => [qaQ,qbB,qcX,qdf,qej]
  | 9 => [qap,qbW,qcY,qdb,qdm,qef]
  | 10 => [qaM,qba,qbC,qdg,qdn,qdM,qeg]
  | 11 => [qaj,qav,qcT,qdh,qdo,qen]
  | _ => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qea,qeb,qec,qed,qee]
private def s611 : Rows := qbB :: s612
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v611 : Solves s611 := peel qbB s612 (by decide) (by_colors _ c636 (by decide +kernel)) v612

private def c639 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbz,qbB,qbJ,qbR,qcY,qdg,qeq]
  | 1 => [qaN,qby,qbL,qbN,qcX,qdl,qep]
  | 2 => [qao,qbA,qcV,qda,qel]
  | 3 => [qaz,qaM,qcZ,qdb,qdn,qek]
  | 4 => [qav,qbl,qbH,qcW,qdj,qei]
  | 5 => [qag,qbj,qbk,qbC,qdc,qdo,qeo]
  | 6 => [qbW,qbY,qcc,qcg,qcU,qdh,qef]
  | 7 => [qaa,qck,qcp,qdf,qdp,qej]
  | 8 => [qaj,qaG,qcS,qdi,qdq,qeh]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdQ,qdS,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 10 => [qaB,qaD,qbM,qcR,qdm,qem]
  | 11 => [qau,qbf,qdd,qdk,qen]
  | _ => [qak,qaH,qaQ,qcT,qde,qdr,qeg]
private def s638 : Rows := [qaa,qag,qaj,qak,qao,qau,qav,qaz,qaB,qaD,qaG,qaH,qaM,qaN,qaQ,qbf,qbj,qbk,qbl,qby,qbz,qbA,qbB,qbC,qbH,qbJ,qbL,qbM,qbN,qbR,qbW,qbY,qcc,qcg,qck,qcp,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdQ,qdS,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v638 : Solves s638 := (by_colors _ c639 (by decide +kernel))

private def c640 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaj,qbl,qbM,qds,qdK,qdQ,qdV,qec,qeh]
  | 1 => [qaN,qbH,qcU,qda,qdo,qel]
  | 2 => [qaa,qcV,qdg,qdr,qei]
  | 3 => [qaG,qbz,qbJ,qcY,qdd,qdl,qef]
  | 4 => [qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdM,qdN,qdW,qdZ,qea,qeb,qem]
  | 5 => [qav,qbf,qdi,qdj,qeo]
  | 6 => [qbC,qbR,qcp,qcX,qdn,qep]
  | 7 => [qaQ,qbA,qcR,qdf,qdp,qeg]
  | 8 => [qaz,qaM,qcZ,qdk,qdY,qej]
  | 9 => [qao,qbX,qcT,qde,qdq]
  | 10 => [qak,qaB,qck,qcS,qdc,qeq]
  | 11 => [qag,qaD,qdh,qdO,qdP,qdS,qee,qek]
  | _ => [qbj,qcW,qdb,qdm,qen]
private def s637 : Rows := qbX :: s638
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v637 : Solves s637 := peel qbX s638 (by decide) (by_colors _ c640 (by decide +kernel)) v638

private def s610 : Rows := qbf :: s611
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v610 : Solves s610 := peel qbf s611 (by decide) (redraw _ _ v637 (by decide +kernel)) v611

private def c644 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qbM,qbN,qcT,qdb,qdm,qel]
  | 1 => [qaZ,qbu,qcx,qcR,qdc,qdn,qeg]
  | 2 => [qag,qau,qaH,qbJ,qdh,qeo]
  | 3 => [qao,qck,qcs,qcX,qda,qeq]
  | 4 => [qbj,qbk,qbr,qbz,qcW,qdl,qei]
  | 5 => [qaj,qav,qcY,qdi,qdo,qeh]
  | 6 => [qaG,qaQ,qby,qdk,qej]
  | 7 => [qap,qaN,qbl,qcZ,qdj,qep]
  | 8 => [qaM,qaP,qba,qcV,qdd,qdp,qen]
  | 9 => [qaa,qbH,qdg,qdq,qek]
  | 10 => [qaB,qaD,qaO,qcU,qdf,qdr,qef]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qeb,qec,qee]
  | _ => [qak,qcb,qcS,qde,qem]
private def s643 : Rows := [qaa,qag,qaj,qak,qao,qap,qau,qav,qaB,qaD,qaG,qaH,qaM,qaN,qaO,qaP,qaQ,qaT,qaZ,qba,qbj,qbk,qbl,qbr,qbu,qby,qbz,qbH,qbJ,qbM,qbN,qcb,qck,qcs,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qeb,qec,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v643 : Solves s643 := (by_colors _ c644 (by decide +kernel))

private def c645 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaM,qbk,qcS,qde,qdo,qei]
  | 1 => [qak,qaH,qaQ,qbN,qdc,qdv,qej]
  | 2 => [qbH,qcW,qdg,qdj,qem]
  | 3 => [qap,qcZ,qda,qdq,qel]
  | 4 => [qau,qbz,qcY,qdl,qek]
  | 5 => [qdt,qdu,qdw,qdA,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdS,qdU,qdV,qdW,qdX,qdY,qeb,qec,qee,qeh]
  | 6 => [qbM,qcX,qdh,qdm,qeg]
  | 7 => [qao,qbj,qcR,qdr,qep]
  | 8 => [qaj,qav,qaO,qds,qdE,qdR,qen]
  | 9 => [qaB,qck,qcx,qcT,qdd,qdk,qef]
  | 10 => [qaZ,qba,qcb,qcV,qdb,qeq]
  | 11 => [qaa,qaG,qbu,qdi,qdn,qeo]
  | _ => [qaV,qby,qcU,qdf,qdp]
private def s642 : Rows := qaV :: s643
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v642 : Solves s642 := peel qaV s643 (by decide) (by_colors _ c645 (by decide +kernel)) v643

private def c646 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbf,qcS,qdg,qdj,qei]
  | 1 => [qao,qaB,qcY,qda,qdl,qen]
  | 2 => [qaQ,qds,qdt,qdA,qdC,qdW,qeb,qec,qel]
  | 3 => [qaN,qbl,qbM,qcR,qde,qdm,qeh]
  | 4 => [qak,qcb,qcV,qdb,qdq]
  | 5 => [qaM,qbH,qbJ,qdf,qdp,qeo]
  | 6 => [qaj,qck,qcX,qdc,qdk,qek]
  | 7 => [qby,qbN,qdM,qdO,qdS,qdV,qdX,qeg]
  | 8 => [qaa,qbj,qcW,qdi,qeq]
  | 9 => [qdu,qdv,qdw,qdE,qdF,qdI,qdJ,qdK,qdN,qdP,qdQ,qdY,qee,qej]
  | 10 => [qav,qaD,qcZ,qdd,qdo,qem]
  | 11 => [qag,qaG,qcU,qdh,qdr,qef]
  | _ => [qau,qaH,qbk,qbz,qcT,qdn,qep]
private def s641 : Rows := qbf :: s642
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v641 : Solves s641 := peel qbf s642 (by decide) (by_colors _ c646 (by decide +kernel)) v642

private def s609 : Rows := qcb :: s610
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v609 : Solves s609 := peel qcb s610 (by decide) (redraw _ _ v641 (by decide +kernel)) v610

private def c649 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbz,qbB,qbJ,qbR,qdg,qdq,qeo]
  | 1 => [qao,qck,qcn,qcX,qde,qef]
  | 2 => [qau,qaH,qaN,qcT,qdi,qdm,qej]
  | 3 => [qaB,qaZ,qbA,qdb,qdj,qei]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdQ,qdR,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 5 => [qak,qbj,qbl,qcZ,qdn,qeh]
  | 6 => [qag,qaz,qcY,qda,qdr,qek]
  | 7 => [qaa,qaG,qbu,qbH,qcU,qep]
  | 8 => [qaY,qcW,qdc,qdp,qen]
  | 9 => [qbM,qbN,qcg,qcx,qcV,qdd,qdl,qeg]
  | 10 => [qbW,qbX,qcb,qcc,qcS,qdo,qem]
  | 11 => [qap,qby,qdh,qdk,qel]
  | _ => [qav,qaD,qaO,qbC,qcR,qdf,qeq]
private def s648 : Rows := [qaa,qag,qak,qao,qap,qau,qav,qaz,qaB,qaD,qaG,qaH,qaN,qaO,qaY,qaZ,qbj,qbl,qbu,qby,qbz,qbA,qbB,qbC,qbH,qbJ,qbM,qbN,qbR,qbW,qbX,qcb,qcc,qcg,qck,qcn,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdQ,qdR,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v648 : Solves s648 := (by_colors _ c649 (by decide +kernel))

private def c650 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaY,qcS,qdc,qdo,qel]
  | 1 => [qaz,qaN,qbH,qcR,qdf,qeq]
  | 2 => [qbY,qcT,qdh,qdj,qek]
  | 3 => [qaZ,qby,qcX,qdk,qej]
  | 4 => [qbA,qcn,qda,qdt,qdF,qdJ,qei]
  | 5 => [qao,qcV,qdr,qeb,qem]
  | 6 => [qak,qbj,qcZ,qdd,qdn,qeg]
  | 7 => [qds,qdu,qdv,qdw,qdA,qdC,qdE,qdI,qdM,qdN,qdO,qdR,qdU,qdV,qdW,qdX,qdZ,qea,qec,qee]
  | 8 => [qaG,qaH,qbu,qbC,qde,qdl,qeo]
  | 9 => [qag,qaO,qcW,qdi,qdp,qef]
  | 10 => [qap,qau,qdb,qdq,qdQ,qen]
  | 11 => [qaa,qaB,qck,qcx,qcU,qep]
  | _ => [qbM,qbN,qcY,qdg,qdm,qeh]
private def s647 : Rows := qbY :: s648
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v647 : Solves s647 := peel qbY s648 (by decide) (by_colors _ c650 (by decide +kernel)) v648

private def s608 : Rows := qaY :: s609
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v608 : Solves s608 := peel qaY s609 (by decide) (redraw _ _ v647 (by decide +kernel)) v609

private def c656 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaz,qby,qbN,qcV,qdb,qem]
  | 1 => [qaj,qav,qbL,qcY,qdf,qeq]
  | 2 => [qaQ,qaY,qcX,qdc,qdo,qen]
  | 3 => [qaB,qaD,qaM,qbM,qcT,qdm,qep]
  | 4 => [qbj,qbq,qbH,qda,qdk,qek]
  | 5 => [qao,qaT,qbA,qdg,qdj,qeo]
  | 6 => [qap,qbf,qcU,qdi,qdp,qef]
  | 7 => [qak,qaO,qcS,qde,qdr,qel]
  | 8 => [qbW,qcb,qcc,qcg,qcR,qdq,qeg]
  | 9 => [qaG,qaH,qcm,qdd,qdl,qej]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdZ,qea,qec,qed]
  | 11 => [qaa,qaZ,qbu,qcZ,qdn,qeb,qei]
  | _ => [qag,qau,qbC,qcW,qdh,qeh]
private def s655 : Rows := [qaa,qag,qaj,qak,qao,qap,qau,qav,qaz,qaB,qaD,qaG,qaH,qaM,qaO,qaQ,qaT,qaY,qaZ,qbf,qbj,qbq,qbu,qby,qbA,qbC,qbH,qbL,qbM,qbN,qbW,qcb,qcc,qcg,qcm,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdZ,qea,qeb,qec,qed,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v655 : Solves s655 := (by_colors _ c656 (by decide +kernel))

private def c657 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qbC,qcY,qde,qdT,qel]
  | 1 => [qaz,qbq,qcV,qdb,qdo,qen]
  | 2 => [qbj,qby,qbL,qcW,qdk,qeh]
  | 3 => [qap,qcX,qdh,qdr,qei]
  | 4 => [qbW,qcb,qcg,qcS,qda,qdq,qej]
  | 5 => [qaB,qaD,qba,qbA,qdd,qeq]
  | 6 => [qdu,qdA,qdC,qdE,qdI,qdJ,qdK,qdM,qdO,qdR,qdS,qdV,qdW,qea,qeb,qec,qed]
  | 7 => [qau,qcm,qcU,qdc,qdn,qek]
  | 8 => [qav,qaT,qcZ,qdf,qdm,qef]
  | 9 => [qag,qaG,qds,qdt,qdv,qdw,qdN,qdX,qdZ,qem]
  | 10 => [qaQ,qbM,qcT,qdg,qdj,qeg]
  | 11 => [qaj,qaO,qdi,qdp,qeo]
  | _ => [qao,qbH,qcc,qcR,qdl,qep]
private def s654 : Rows := qba :: s655
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v654 : Solves s654 := peel qba s655 (by decide) (by_colors _ c657 (by decide +kernel)) v655

private def c658 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qcm,qcU,qde,qdp,qeh]
  | 1 => [qav,qaD,qaQ,qcR,qdf,qdl,qen]
  | 2 => [qaj,qbM,qcT,qdh,qdR,qeg]
  | 3 => [qaM,qaY,qbA,qdg,qdo,qeo]
  | 4 => [qaa,qaG,qbH,qdq,qdO,qei]
  | 5 => [qaT,qbf,qcS,qdr,qel]
  | 6 => [qbj,qbu,qcV,qdb,qdC,qef]
  | 7 => [qag,qaO,qbX,qcW,qdm,qep]
  | 8 => [qaZ,qba,qbC,qcX,qdc,qdk,qej]
  | 9 => [qao,qaB,qcY,qda,qeq]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdA,qdE,qdF,qdI,qdK,qdM,qdN,qdP,qdS,qdT,qdU,qdV,qdW,qdZ,qea,qeb,qec]
  | 11 => [qaz,qbq,qdi,qdn,qek]
  | _ => [qap,qcZ,qdd,qdj,qem]
private def s653 : Rows := qbX :: s654
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v653 : Solves s653 := peel qbX s654 (by decide) (by_colors _ c658 (by decide +kernel)) v654

private def c659 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaQ,qbM,qcg,qcT,qdb,qdn,qef]
  | 1 => [qak,qba,qbH,qcS,qdp,qep]
  | 2 => [qag,qaG,qaH,qbA,qdd,qdq,qeo]
  | 3 => [qap,qbC,qcX,qda,qdk,qem]
  | 4 => [qaa,qbr,qcU,qdo,qen]
  | 5 => [qaO,qby,qbL,qbN,qdR,qdX,qeg]
  | 6 => [qao,qcR,qdc,qdr,qel]
  | 7 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdN,qdO,qdP,qdS,qdU,qdW,qdZ,qea,qeb,qed]
  | 8 => [qbW,qcb,qcV,qdh,qdj,qek]
  | 9 => [qaj,qcm,qcW,qdg,qeq]
  | 10 => [qav,qaZ,qdi,qdm,qeh]
  | 11 => [qau,qbX,qcY,qde,qdl,qei]
  | _ => [qaz,qaM,qcZ,qdf,qec,qej]
private def s652 : Rows := qbr :: s653
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v652 : Solves s652 := peel qbr s653 (by decide) (by_colors _ c659 (by decide +kernel)) v653

private def c660 (i : Fin 13) : Rows := match i.val with
  | 0 => [qap,qbf,qcR,qdi,qdp,qeg]
  | 1 => [qcm,qcU,qdg,qdn,qek]
  | 2 => [qao,qaO,qcX,qdr,qep]
  | 3 => [qaZ,qbH,qcc,qcS,qdd,qdl,qef]
  | 4 => [qaa,qaB,qcW,qdh,qdm,qen]
  | 5 => [qak,qav,qbC,qds,qdv,qdK,qdO,qdR,qej]
  | 6 => [qdt,qdu,qdw,qdA,qdE,qdF,qdI,qdM,qdN,qdS,qdT,qdU,qdW,qdX,qdZ,qea,qeb,qed]
  | 7 => [qaG,qaQ,qcZ,qde,qdj,qeh]
  | 8 => [qag,qaz,qbM,qbN,qdC,qec,qem]
  | 9 => [qaj,qbL,qcT,qdb,qdq,qel]
  | 10 => [qaD,qby,qcY,qdc,qdo,qei]
  | 11 => [qbk,qbA,qcV,qdf,qeq]
  | _ => [qaT,qbW,qcb,qcg,qda,qdk,qeo]
private def s651 : Rows := qbk :: s652
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v651 : Solves s651 := peel qbk s652 (by decide) (by_colors _ c660 (by decide +kernel)) v652

private def s607 : Rows := qcm :: s608
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v607 : Solves s607 := peel qcm s608 (by decide) (redraw _ _ v651 (by decide +kernel)) v608

private def c664 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaB,qck,qcm,qcp,qda,qdo,qeh]
  | 1 => [qaG,qaM,qaY,qcS,qdr,qep]
  | 2 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdP,qdQ,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qea,qed,qee]
  | 3 => [qaa,qbC,qcV,qdh,qdp,qek]
  | 4 => [qao,qby,qcT,qdg,qdq,qej]
  | 5 => [qav,qaD,qaZ,qba,qbY,qcU,qdc,qeq]
  | 6 => [qaj,qbz,qcY,qdO,qdR,qel]
  | 7 => [qaQ,qbS,qcX,qdk,qef]
  | 8 => [qau,qaH,qaT,qaV,qbX,qdd,qdl,qeo]
  | 9 => [qag,qaz,qcZ,qdf,qdj,qem]
  | 10 => [qaN,qaP,qcW,qde,qdm,qen]
  | 11 => [qbj,qbq,qbr,qbu,qcR,qdi,qeg]
  | _ => [qak,qaO,qbW,qdb,qdn,qei]
private def s663 : Rows := [qaa,qag,qaj,qak,qao,qau,qav,qaz,qaB,qaD,qaG,qaH,qaM,qaN,qaO,qaP,qaQ,qaT,qaV,qaY,qaZ,qba,qbj,qbq,qbr,qbu,qby,qbz,qbC,qbS,qbW,qbX,qbY,qck,qcm,qcp,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qea,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v663 : Solves s663 := (by_colors _ c664 (by decide +kernel))

private def c665 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaM,qba,qbz,qcU,qdl,qep]
  | 1 => [qbW,qds,qdw,qdC,qdO,qdS,qdT,qdU,qef]
  | 2 => [qag,qaz,qck,qda,qdt,qek]
  | 3 => [qbl,qcW,qde,qdr,qei]
  | 4 => [qbS,qcR,qdd,qdp,qem]
  | 5 => [qak,qcS,qdh,qdn,qel]
  | 6 => [qaj,qaG,qcZ,qdq,qee,qeh]
  | 7 => [qao,qaB,qaO,qdi,qdj,qeo]
  | 8 => [qaZ,qby,qbX,qcV,qdb,qeq]
  | 9 => [qau,qaH,qbC,qcY,qdc,qdk,qej]
  | 10 => [qaa,qaT,qcX,qdf,qdm,qen]
  | 11 => [qdu,qdv,qdA,qdE,qdF,qdI,qdJ,qdM,qdN,qdP,qdR,qdW,qdX,qdY,qea,qed]
  | _ => [qaQ,qaY,qcp,qcT,qdg,qdo,qeg]
private def s662 : Rows := qbl :: s663
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v662 : Solves s662 := peel qbl s663 (by decide) (by_colors _ c665 (by decide +kernel)) v663

private def c666 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbS,qcS,qdh,qdj,qel]
  | 1 => [qaz,qbz,qcY,qdo,qep]
  | 2 => [qak,qav,qaQ,qcp,qdK,qdS,qej]
  | 3 => [qag,qaD,qby,qcT,qdf,qdm,qem]
  | 4 => [qaN,qaV,qcm,qcR,qdg,qdl,qei]
  | 5 => [qdu,qdv,qdA,qdC,qdI,qdM,qdN,qdQ,qdR,qdW,qdX,qdY,qea,qee]
  | 6 => [qaO,qbC,qcV,qda,qdp,qek]
  | 7 => [qaa,qaG,qaT,qdd,qdr,qeo]
  | 8 => [qbW,qbY,qds,qdt,qdw,qdE,qdF,qdO,qdT,qdU,qed,qeh]
  | 9 => [qaj,qaZ,qcX,qdc,qdk,qen]
  | 10 => [qbk,qcW,qdi,qdn,qeg]
  | 11 => [qaB,qck,qcU,qdb,qeq]
  | _ => [qao,qcZ,qde,qdq,qef]
private def s661 : Rows := qbk :: s662
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v661 : Solves s661 := peel qbk s662 (by decide) (by_colors _ c666 (by decide +kernel)) v662

private def s606 : Rows := qbS :: s607
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v606 : Solves s606 := peel qbS s607 (by decide) (redraw _ _ v661 (by decide +kernel)) v607

private def c671 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbj,qbk,qbr,qcZ,qdd,qdo,qeh]
  | 1 => [qaG,qbH,qbJ,qcs,qcR,qdc,qei]
  | 2 => [qdt,qdu,qdv,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdR,qdT,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 3 => [qaj,qck,qcn,qdg,qdk,qek]
  | 4 => [qbe,qcV,qda,qdr,qel]
  | 5 => [qaB,qaD,qbM,qcU,qdh,qdl,qef]
  | 6 => [qau,qaH,qaT,qbA,qds,qdw,qeg]
  | 7 => [qaa,qbC,qcY,qdf,qdp,qej]
  | 8 => [qag,qaz,qcW,qdi,qdj,qem]
  | 9 => [qav,qby,qbL,qbN,qcT,qdq,qep]
  | 10 => [qak,qaO,qcX,qdb,qdn,qen]
  | 11 => [qap,qaM,qbz,qbY,qdm,qeo]
  | _ => [qbW,qbX,qcb,qcg,qcS,qde,qeq]
private def s670 : Rows := [qaa,qag,qaj,qak,qap,qau,qav,qaz,qaB,qaD,qaG,qaH,qaM,qaO,qaT,qbe,qbj,qbk,qbr,qby,qbz,qbA,qbC,qbH,qbJ,qbL,qbM,qbN,qbW,qbX,qbY,qcb,qcg,qck,qcn,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdR,qdT,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v670 : Solves s670 := (by_colors _ c671 (by decide +kernel))

private def c672 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qbr,qby,qds,qdu,qdw,qdX,qeh]
  | 1 => [qbj,qbS,qcS,qdm,qep]
  | 2 => [qbe,qcV,qdc,qdj,qel]
  | 3 => [qaz,qbz,qdA,qdE,qdT,qdY,qef]
  | 4 => [qag,qaG,qaO,qcR,qdi,qeq]
  | 5 => [qaj,qcY,qdg,qdk,qen]
  | 6 => [qaM,qbC,qcT,qdf,qdp,qeg]
  | 7 => [qak,qav,qcZ,qdd,qdn,qem]
  | 8 => [qdt,qdv,qdC,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdR,qdV,qdW,qea,qed,qee]
  | 9 => [qaa,qcX,qde,qdq,qek]
  | 10 => [qaB,qaD,qck,qda,qdo,qeo]
  | 11 => [qbW,qbX,qbY,qcW,qdh,qdl,qei]
  | _ => [qau,qaH,qbk,qcU,qdb,qdr,qej]
private def s669 : Rows := qbS :: s670
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v669 : Solves s669 := peel qbS s670 (by decide) (by_colors _ c672 (by decide +kernel)) v670

private def c673 (i : Fin 13) : Rows := match i.val with
  | 0 => [qdt,qdu,qdw,qdC,qdE,qdI,qdK,qdM,qdN,qdP,qdR,qdV,qea,qeb,qec,qed]
  | 1 => [qau,qbe,qdi,qdn,qeh]
  | 2 => [qaz,qbH,qcS,qda,qdo,qem]
  | 3 => [qbj,qbk,qbr,qbM,qdd,qdl,qeo]
  | 4 => [qap,qck,qcX,qdb,qdj,qei]
  | 5 => [qaH,qds,qdv,qdA,qdF,qdJ,qdO,qdT,qdW,qee,qeg]
  | 6 => [qaG,qbB,qcY,qdm,qej]
  | 7 => [qag,qbC,qcR,qdh,qel]
  | 8 => [qak,qav,qaT,qcs,qcU,qdc,qeq]
  | 9 => [qaM,qbW,qcg,qcV,qdk,qep]
  | 10 => [qaj,qcZ,qdg,qdq,qek]
  | 11 => [qaO,qcW,qde,qdp,qen]
  | _ => [qaB,qaD,qcT,qdf,qdr,qef]
private def s668 : Rows := qbB :: s669
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v668 : Solves s668 := peel qbB s669 (by decide) (by_colors _ c673 (by decide +kernel)) v669

private def c674 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qaG,qcV,qdi,qdm,qem]
  | 1 => [qbe,qcR,qdg,qdl,qen]
  | 2 => [qau,qbk,qdE,qdW,qdY,qdZ,qec,qej]
  | 3 => [qap,qbC,qcS,qdp,qdK,qef]
  | 4 => [qak,qaH,qbz,qcT,qde,qdq,qei]
  | 5 => [qaM,qcc,qcW,qdd,qdk,qeh]
  | 6 => [qaO,qby,qbN,qcX,qdb,qeq]
  | 7 => [qag,qck,qcn,qcU,qdj,qep]
  | 8 => [qbj,qbA,qbB,qdf,qdn,qeo]
  | 9 => [qaj,qav,qcY,qdc,qdr,qek]
  | 10 => [qaz,qaT,qcZ,qda,qdo,qeg]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdF,qdI,qdJ,qdN,qdR,qdV,qdX,qea,qee]
  | _ => [qbM,qdh,qdO,qdP,qdT,qel]
private def s667 : Rows := qcc :: s668
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v667 : Solves s667 := peel qcc s668 (by decide) (by_colors _ c674 (by decide +kernel)) v668

private def s605 : Rows := qbe :: s606
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v605 : Solves s605 := peel qbe s606 (by decide) (redraw _ _ v667 (by decide +kernel)) v606

private def c681 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaj,qbA,qcX,qdb,qdo,qem]
  | 1 => [qbj,qbM,qcS,qdd,qdn,qeh]
  | 2 => [qbW,qcb,qcg,qcY,qde,qdk,qef]
  | 3 => [qau,qaZ,qbe,qcV,qdl,qen]
  | 4 => [qap,qcl,qdg,qdm,qeg]
  | 5 => [qaz,qbq,qbz,qcW,qda,qej]
  | 6 => [qag,qaG,qaH,qaQ,qdc,qdr,qeo]
  | 7 => [qbH,qbJ,qbS,qcR,qdh,qdp,qei]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdY,qdZ,qea,qeb,qec,qed]
  | 9 => [qao,qaB,qaO,qcZ,qdj,qep]
  | 10 => [qav,qaD,qbY,qcU,qdq,qek]
  | 11 => [qak,qaN,qaV,qcT,qdi,qel]
  | _ => [qaa,qaT,qbr,qbC,qdf,qeq]
private def s680 : Rows := [qaa,qag,qaj,qak,qao,qap,qau,qav,qaz,qaB,qaD,qaG,qaH,qaN,qaO,qaQ,qaT,qaV,qaZ,qbe,qbj,qbq,qbr,qbz,qbA,qbC,qbH,qbJ,qbM,qbS,qbW,qbY,qcb,qcg,qcl,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdY,qdZ,qea,qeb,qec,qed,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v680 : Solves s680 := (by_colors _ c681 (by decide +kernel))

private def c682 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qcX,qdh,qdn,qen]
  | 1 => [qaz,qaT,qcW,qdb,qdr,qef]
  | 2 => [qaj,qbu,qcZ,qdc,qdk]
  | 3 => [qbH,qbS,qcS,qdg,qdm,qem]
  | 4 => [qau,qbA,qcV,qdd,qdq,qeg]
  | 5 => [qaD,qaQ,qbM,qdt,qdC,qdK,qdM,qec,qeh]
  | 6 => [qap,qaN,qbC,qda,qdp,qeo]
  | 7 => [qbW,qbY,qcb,qcY,qdf,qdj,qej]
  | 8 => [qdu,qdv,qdI,qdJ,qdQ,qdR,qdW,qdY,qdZ,qea,qeb,qed,qek]
  | 9 => [qav,qcl,qcT,qde,qdo,qei]
  | 10 => [qbz,qds,qdw,qdA,qdE,qdF,qdO,qdS,qdT,qel]
  | 11 => [qag,qak,qaV,qbJ,qcU,qdl,qep]
  | _ => [qao,qaB,qaO,qcR,qdi,qeq]
private def s679 : Rows := qbu :: s680
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v679 : Solves s679 := peel qbu s680 (by decide) (by_colors _ c682 (by decide +kernel)) v680

private def c683 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qbu,qcS,qdc,qdn,qen]
  | 1 => [qaa,qaB,qaQ,qdi,qdW,qek]
  | 2 => [qaT,qaV,qbA,qdg,qdj,qeo]
  | 3 => [qak,qaO,qbW,qcV,qdk,qep]
  | 4 => [qaz,qaN,qcW,qde,qdr,qef]
  | 5 => [qbj,qbq,qbr,qcR,qdf,qeq]
  | 6 => [qbH,qdt,qdu,qdv,qdw,qdE,qdF,qdO,qdS,qdU,qeb,qel]
  | 7 => [qds,qdA,qdC,qdI,qdJ,qdK,qdM,qdN,qdQ,qdR,qdT,qdV,qdZ,qed,qei]
  | 8 => [qag,qaG,qaH,qcU,qdl,qem]
  | 9 => [qap,qau,qcZ,qdh,qdm,qeg]
  | 10 => [qav,qaD,qcl,qcT,qdd,qdo]
  | 11 => [qaj,qcX,qdb,qdq,qeh]
  | _ => [qbR,qcY,qda,qdp,qej]
private def s678 : Rows := qbR :: s679
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v678 : Solves s678 := peel qbR s679 (by decide) (by_colors _ c683 (by decide +kernel)) v679

private def c684 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qaQ,qcZ,qdf,qdn,qel]
  | 1 => [qag,qaz,qbJ,qcW,qdh,qef]
  | 2 => [qak,qaN,qbH,qcU,qdp,qep]
  | 3 => [qbf,qcX,qdb,qdr,qei]
  | 4 => [qau,qbz,qbR,qcY,qde,qeq]
  | 5 => [qaG,qaH,qcS,qdc,qdm,qen]
  | 6 => [qbC,qds,qdt,qdu,qdA,qdC,qdE,qdK,qdM,qdN,qdQ,qdV,qea,qeh]
  | 7 => [qcl,qcV,qdg,qdk,qek]
  | 8 => [qaj,qbj,qcT,qdi,qdo,qeg]
  | 9 => [qbW,qbY,qcb,qcg,qda,qdq,qej]
  | 10 => [qdv,qdw,qdF,qdI,qdJ,qdO,qdS,qdW,qdY,qdZ,qeb,qec,qed]
  | 11 => [qav,qaD,qbM,qcR,qdd,qdl,qem]
  | _ => [qao,qaB,qbA,qdj,qeo]
private def s677 : Rows := qbf :: s678
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v677 : Solves s677 := peel qbf s678 (by decide) (by_colors _ c684 (by decide +kernel)) v678

private def c685 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaQ,qbe,qcc,qcR,qdl,qep]
  | 1 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdN,qdO,qdQ,qdR,qdS,qdT,qdU,qdY,qdZ,qea,qec]
  | 2 => [qbM,qcS,qdg,qdq,qef]
  | 3 => [qcl,qcW,qde,qdp,qeg]
  | 4 => [qaz,qbq,qcV,qdb,qdo,qen]
  | 5 => [qag,qbA,qcY,qdf,qdj,qel]
  | 6 => [qaj,qaG,qcZ,qdW,qem]
  | 7 => [qak,qaH,qaT,qbC,qdc,qdk,qeo]
  | 8 => [qaa,qaZ,qbu,qdd,qdr,qej]
  | 9 => [qau,qaN,qaV,qcT,qdm,qek]
  | 10 => [qap,qbz,qcX,qdh,qdV,qei]
  | 11 => [qav,qaO,qbf,qcU,qdi,qeq]
  | _ => [qao,qbj,qbR,qda,qdn,qeh]
private def s676 : Rows := qcc :: s677
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v676 : Solves s676 := peel qcc s677 (by decide) (by_colors _ c685 (by decide +kernel)) v677

private def c686 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaQ,qbM,qbS,qcg,qdk,qep]
  | 1 => [qaj,qbz,qcX,qdf,qdN,qem]
  | 2 => [qbl,qcW,qde,qdj,qen]
  | 3 => [qaG,qaH,qbH,qbJ,qcT,qdh,qdR,qei]
  | 4 => [qap,qbf,qdg,qdr,qeo]
  | 5 => [qaa,qaZ,qcV,qdi,qeq]
  | 6 => [qaO,qbC,qbR,qcR,qdn,qel]
  | 7 => [qao,qbA,qcY,qda,qdp,qej]
  | 8 => [qaB,qcl,qcU,qdb,qdl,qek]
  | 9 => [qag,qaz,qcb,qdo,qdE,qdU,qef]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdF,qdI,qdJ,qdM,qdO,qdS,qdT,qdW,qdY,qdZ,qea,qeb,qec,qed]
  | 11 => [qau,qaT,qcZ,qdc,qdm,qeg]
  | _ => [qak,qbW,qcc,qcS,qdd,qdq,qeh]
private def s675 : Rows := qbl :: s676
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v675 : Solves s675 := peel qbl s676 (by decide) (by_colors _ c686 (by decide +kernel)) v676

private def s604 : Rows := qcl :: s605
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v604 : Solves s604 := peel qcl s605 (by decide) (redraw _ _ v675 (by decide +kernel)) v605

private def c691 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qbz,qbB,qbJ,qcY,qdm,qep]
  | 1 => [qaz,qby,qbN,qcS,qdq,qdQ,qej]
  | 2 => [qaa,qcE,qdf,qdn,qei]
  | 3 => [qak,qaH,qaN,qaV,qbC,qdc,qeo]
  | 4 => [qag,qau,qaZ,qcU,qdi,qeq]
  | 5 => [qbM,qbR,qcV,qdh,qdp,qef]
  | 6 => [qao,qbA,qcR,qde,qem]
  | 7 => [qaj,qaO,qcZ,qdb,qdo,qel]
  | 8 => [qaM,qba,qbH,qdg,qdk,qeh]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdR,qdS,qdT,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec]
  | 10 => [qap,qbf,qbS,qcX,qdd,qdj,qeg]
  | 11 => [qav,qaT,qaY,qcT,qdr,qek]
  | _ => [qaB,qaD,qaQ,qcW,qda,qdl,qen]
private def s690 : Rows := [qaa,qag,qaj,qak,qao,qap,qau,qav,qaz,qaB,qaD,qaG,qaH,qaM,qaN,qaO,qaQ,qaT,qaV,qaY,qaZ,qba,qbf,qby,qbz,qbA,qbB,qbC,qbH,qbJ,qbM,qbN,qbR,qbS,qcE,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v690 : Solves s690 := (by_colors _ c691 (by decide +kernel))

private def c692 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaz,qbz,qcV,qdj,qep]
  | 1 => [qaB,qaO,qcW,qdd,qdr,qeg]
  | 2 => [qau,qaH,qbC,qdu,qdv,qdA,qdC,qdJ,qea,qem]
  | 3 => [qaj,qav,qcY,qdi,qdo,qeh]
  | 4 => [qap,qaM,qcX,qdb,qdm,qen]
  | 5 => [qaG,qaT,qby,qbB,qdw,qdN,qdX]
  | 6 => [qbM,qbN,qcU,qdc,qdk,qej]
  | 7 => [qbA,qbS,qcS,qda,qdq,qel]
  | 8 => [qds,qdt,qdE,qdF,qdI,qdK,qdM,qdO,qdP,qdR,qdT,qdW,qdY,qdZ,qeb,qec,qei]
  | 9 => [qbe,qcZ,qdg,qdn,qef]
  | 10 => [qcE,qcR,qde,qdl,qek]
  | 11 => [qaa,qbH,qdf,qdp,qeo]
  | _ => [qag,qak,qaD,qbJ,qcT,qdh,qeq]
private def s689 : Rows := qbe :: s690
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v689 : Solves s689 := peel qbe s690 (by decide) (by_colors _ c692 (by decide +kernel)) v690

private def c693 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qcE,qdf,qdn,qei]
  | 1 => [qap,qav,qcR,qdh,qeq]
  | 2 => [qaB,qaD,qaM,qcZ,qdc,qdm,qek]
  | 3 => [qag,qaQ,qcW,qdg,qdl,qef]
  | 4 => [qaG,qaT,qbz,qcT,qdj,qep]
  | 5 => [qbL,qcX,qdb,qdo,qem]
  | 6 => [qdt,qdu,qdv,qdw,qdE,qdF,qdJ,qdN,qdO,qdR,qdT,qdU,qdW,qdZ]
  | 7 => [qbM,qds,qdA,qdC,qdI,qdK,qdM,qdP,qdQ,qdS,qec,qeh]
  | 8 => [qaN,qaV,qbe,qbA,qda,qdp,qeo]
  | 9 => [qau,qaO,qbf,qcU,qdk,qen]
  | 10 => [qaz,qaZ,qba,qcS,qdi,qdY,qej]
  | 11 => [qak,qaH,qcV,qdd,qdq,qeg]
  | _ => [qao,qcY,qde,qdr,qel]
private def s688 : Rows := qbL :: s689
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v688 : Solves s688 := peel qbL s689 (by decide) (by_colors _ c693 (by decide +kernel)) v689

private def c694 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaz,qcZ,qde,qdj,qek]
  | 1 => [qag,qaD,qaZ,qbJ,qcR,qdl,qep]
  | 2 => [qak,qaB,qcS,qdi,qdq,qei]
  | 3 => [qao,qaT,qcX,qda,qdJ,qen]
  | 4 => [qbM,qbN,qbR,qcV,qdA,qdM,qdT,qeh]
  | 5 => [qau,qaH,qbz,qcU,qdc,qdn,qem]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdC,qdE,qdF,qdI,qdN,qdO,qdS,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec]
  | 7 => [qaQ,qbA,qbS,qdg,qdk,qdK,qef]
  | 8 => [qbC,qbL,qcW,qdh,qdp,qeg]
  | 9 => [qaG,qaP,qbH,qdm,qeo]
  | 10 => [qcE,qdb,qdo,qej]
  | 11 => [qaj,qcT,qdf,qdr,qel]
  | _ => [qap,qav,qby,qcY,qdd,qeq]
private def s687 : Rows := qaP :: s688
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v687 : Solves s687 := peel qaP s688 (by decide) (by_colors _ c694 (by decide +kernel)) v688

private def s603 : Rows := qcE :: s604
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v603 : Solves s603 := peel qcE s604 (by decide) (redraw _ _ v687 (by decide +kernel)) v604

private def c697 (i : Fin 13) : Rows := match i.val with
  | 0 => [qce,qcU,qda,qdq,qek]
  | 1 => [qak,qaz,qbN,qcV,qdh,qeq]
  | 2 => [qds,qdu,qdv,qdw,qdA,qdE,qdF,qdI,qdJ,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdZ,qea,qec,qee]
  | 3 => [qaO,qbf,qbq,qcZ,qdb,qef]
  | 4 => [qaM,qaP,qaY,qbk,qdf,qdr,qeo]
  | 5 => [qao,qbj,qdi,qdj,qeh]
  | 6 => [qck,qcl,qcn,qcx,qcS,qde,qdm,qel]
  | 7 => [qaj,qbM,qcT,qdg,qdk,qem]
  | 8 => [qaG,qaH,qcY,qdd,qdl,qen]
  | 9 => [qau,qaQ,qcp,qcW,qdc,qdn,qeg]
  | 10 => [qap,qaN,qby,qdp,qei]
  | 11 => [qaa,qaT,qbC,qcX,qdo,qep]
  | _ => [qaZ,qbe,qbu,qbA,qcR,qdt,qej]
private def s696 : Rows := [qaa,qaj,qak,qao,qap,qau,qaz,qaG,qaH,qaM,qaN,qaO,qaP,qaQ,qaT,qaY,qaZ,qbe,qbf,qbj,qbk,qbq,qbu,qby,qbA,qbC,qbM,qbN,qce,qck,qcl,qcn,qcp,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdE,qdF,qdI,qdJ,qdN,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdZ,qea,qec,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v696 : Solves s696 := (by_colors _ c697 (by decide +kernel))

private def c698 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaj,qds,qdu,qdI,qdN,qdV,qdW,qee,qeh]
  | 1 => [qau,qbM,qdq,qdO,qdR,qdS,qdT,qeg]
  | 2 => [qba,qbA,qcX,qde,qdk,qei]
  | 3 => [qck,qcp,qcS,qdc,qdn,qef]
  | 4 => [qao,qcV,qdg,qdr,qem]
  | 5 => [qbj,qby,qcT,qdm,qep]
  | 6 => [qaG,qbC,qcR,qdh,qdl,qej]
  | 7 => [qdt,qdv,qdw,qdA,qdE,qdJ,qdQ,qdZ,qea,qec]
  | 8 => [qaQ,qce,qdf,qdj,qeo]
  | 9 => [qaO,qbq,qcn,qcW,qdb,qeq]
  | 10 => [qaa,qaT,qcU,qdi,qdo,qel]
  | 11 => [qap,qcY,qdd,qdp,qen]
  | _ => [qaz,qaN,qcZ,qda,qdX,qek]
private def s695 : Rows := qba :: s696
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v695 : Solves s695 := peel qba s696 (by decide) (by_colors _ c698 (by decide +kernel)) v696

private def s602 : Rows := qce :: s603
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v602 : Solves s602 := peel qce s603 (by decide) (redraw _ _ v695 (by decide +kernel)) v603

private def c703 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdC,qdE,qdI,qdM,qdO,qdQ,qdR,qdS,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 1 => [qaN,qaV,qbW,qcT,qdd,qdo,qef]
  | 2 => [qao,qaT,qdg,qdr,qeo]
  | 3 => [qag,qaD,qbC,qcW,qda,qdl,qem]
  | 4 => [qav,qaO,qbM,qde,qdj,qei]
  | 5 => [qap,qaQ,qcR,qdi,qdk,qel]
  | 6 => [qaa,qaB,qcU,qdh,qen]
  | 7 => [qbv,qcZ,qdc,qdm,qej]
  | 8 => [qck,qcm,qcp,qcs,qcX,qdf,qeh]
  | 9 => [qbH,qbL,qbS,qcc,qcY,qdb,qeq]
  | 10 => [qaj,qbA,qcn,qcS,qdp,qdK,qek]
  | 11 => [qaz,qby,qdn,qdA,qdT,qeg]
  | _ => [qbz,qbB,qbR,qbY,qcV,qdq,qep]
private def s702 : Rows := [qaa,qag,qaj,qao,qap,qav,qaz,qaB,qaD,qaN,qaO,qaQ,qaT,qaV,qbv,qby,qbz,qbA,qbB,qbC,qbH,qbL,qbM,qbR,qbS,qbW,qbY,qcc,qck,qcm,qcn,qcp,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdI,qdK,qdM,qdO,qdQ,qdR,qdS,qdT,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v702 : Solves s702 := (by_colors _ c703 (by decide +kernel))

private def c704 (i : Fin 13) : Rows := match i.val with
  | 0 => [qap,qck,qcS,qdg,qdm,qef]
  | 1 => [qaN,qcm,qcT,qda,qdn,qel]
  | 2 => [qaj,qaO,qdf,qdr,qec,qeg]
  | 3 => [qag,qaD,qaQ,qcZ,qdl,qep]
  | 4 => [qaT,qaV,qcX,qdi,qdo,qei]
  | 5 => [qao,qcR,qdh,qdp,qej]
  | 6 => [qav,qby,qcY,qdO,qdS,qdT,qeh]
  | 7 => [qbv,qcU,qde,qdk,qen]
  | 8 => [qbz,qds,qdt,qdv,qdw,qdA,qdE,qdY,qem]
  | 9 => [qaa,qaB,qbM,qdd,qdq,qeo]
  | 10 => [qdu,qdC,qdI,qdK,qdM,qdQ,qdR,qdW,qdX,qeb,qee,qek]
  | 11 => [qbH,qcs,qcW,qdc,qeq]
  | _ => [qcb,qcV,qdb,qdj]
private def s701 : Rows := qcb :: s702
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v701 : Solves s701 := peel qcb s702 (by decide) (by_colors _ c704 (by decide +kernel)) v702

private def c705 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaB,qbC,qcY,qdc,qeq]
  | 1 => [qdu,qdA,qdR,qdT,qdW,qdZ,qec,qed,qee,qei]
  | 2 => [qck,qcn,qcR,qdb,qdp,qej]
  | 3 => [qao,qbA,qcV,qda,qdq,qel]
  | 4 => [qby,qds,qdw,qdK,qdO,qdQ,qdX,qeh]
  | 5 => [qap,qaN,qdd,qdr,qeo]
  | 6 => [qcp,qdt,qdv,qdE,qdI,qdM,qdS,qea,qeg]
  | 7 => [qbv,qbJ,qcT,qdm,qep]
  | 8 => [qaa,qaQ,qcX,qde,qdo,qen]
  | 9 => [qaj,qbM,qcS,qdg,qdl,qem]
  | 10 => [qav,qaO,qcU,qdi,qdn,qek]
  | 11 => [qaz,qaT,qcZ,qdf,qdk,qef]
  | _ => [qbW,qcb,qcW,qdh,qdj]
private def s700 : Rows := qbJ :: s701
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v700 : Solves s700 := peel qbJ s701 (by decide) (by_colors _ c705 (by decide +kernel)) v701

private def c706 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaQ,qbM,qcR,qdl,qep]
  | 1 => [qck,qcn,qcp,qdg,qdk,qeo]
  | 2 => [qaO,qce,qcW,qda,qei]
  | 3 => [qap,qaN,qcU,qdj,qel]
  | 4 => [qaj,qcT,qdb,qdq,qen]
  | 5 => [qbC,qdh,qdn,qdT,qeg]
  | 6 => [qaz,qby,qcV,qdf,qeq]
  | 7 => [qds,qdu,qdv,qdw,qdE,qdI,qdQ,qdR,qea,qec,qej]
  | 8 => [qcY,qdi,qdo,qeh]
  | 9 => [qdt,qdA,qdO,qdS,qdW,qdX,qdZ,qee,qek]
  | 10 => [qbv,qbA,qcS,qde,qdm]
  | 11 => [qao,qaT,qcX,qdc,qdr,qef]
  | _ => [qaa,qcZ,qdd,qdp,qem]
private def s699 : Rows := qce :: s700
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v699 : Solves s699 := peel qce s700 (by decide) (by_colors _ c706 (by decide +kernel)) v700

private def s601 : Rows := qbv :: s602
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v601 : Solves s601 := peel qbv s602 (by decide) (redraw _ _ v699 (by decide +kernel)) v602

private def c710 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaN,qaP,qbe,qbl,qcm,qdn,qep]
  | 1 => [qaO,qbH,qbJ,qcX,qdd,qek]
  | 2 => [qck,qcn,qcp,qcs,qcS,qdf,qdj,qel]
  | 3 => [qao,qcV,qdg,qdq,qeh]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdI,qdK,qdM,qdO,qdP,qdQ,qdR,qdS,qdU,qdV,qdW,qdY,qdZ,qeb,qee]
  | 5 => [qaj,qav,qcZ,qdc,qdo,qem]
  | 6 => [qaa,qaB,qcW,qdh,qdr,qei]
  | 7 => [qag,qaD,qaM,qcT,qdm,qen]
  | 8 => [qap,qbj,qbz,qcU,qda,qeq]
  | 9 => [qaQ,qaY,qbA,qdb,qdp,qeo]
  | 10 => [qaT,qbf,qbr,qbC,qdT,qea,qef]
  | 11 => [qch,qcY,qde,qdl,qeg]
  | _ => [qaz,qaZ,qcR,qdi,qdk,qej]
private def s709 : Rows := [qaa,qag,qaj,qao,qap,qav,qaz,qaB,qaD,qaM,qaN,qaO,qaP,qaQ,qaT,qaY,qaZ,qbe,qbf,qbj,qbl,qbr,qbz,qbA,qbC,qbH,qbJ,qch,qck,qcm,qcn,qcp,qcs,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdI,qdK,qdM,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdY,qdZ,qea,qeb,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v709 : Solves s709 := (by_colors _ c710 (by decide +kernel))

private def c711 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbH,qbJ,qcU,qdf,qdl,qef]
  | 1 => [qag,qch,qds,qdw,qdC,qem]
  | 2 => [qaj,qav,qaZ,qcT,qdi,qeq]
  | 3 => [qaB,qaD,qcY,qdd,qdj,qen]
  | 4 => [qaN,qcm,qcX,qdc,qdn,qek]
  | 5 => [qao,qcZ,qde,qdq,qeh]
  | 6 => [qaa,qbC,qdA,qdI,qdO,qdT,qdU,qea]
  | 7 => [qaM,qbA,qcS,qdg,qdo,qej]
  | 8 => [qdt,qdu,qdv,qdE,qdK,qdM,qdP,qdQ,qdW,qdY,qdZ,qeb,qee,qei]
  | 9 => [qaT,qbz,qda,qdp,qeo]
  | 10 => [qap,qcR,qdh,qdr,qeg]
  | 11 => [qck,qcs,qcW,qdb,qdm,qel]
  | _ => [qbq,qcV,qdk,qep]
private def s708 : Rows := qbq :: s709
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v708 : Solves s708 := peel qbq s709 (by decide) (by_colors _ c711 (by decide +kernel)) v709

private def c712 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaj,qcS,qdg,qdq,qen]
  | 1 => [qaz,qbz,qcR,qdh,qdP]
  | 2 => [qap,qbC,qdb,qdp,qdK,qem]
  | 3 => [qbH,qcY,qdc,qdk,qei]
  | 4 => [qaQ,qbq,qcW,qda,qdr,qeg]
  | 5 => [qaV,qch,qcT,qdm,qep]
  | 6 => [qaa,qck,qcp,qcX,qdf,qeq]
  | 7 => [qaB,qaM,qcU,qdi,qdl,qek]
  | 8 => [qaZ,qbA,qcV,qdd,qdj,qel]
  | 9 => [qds,qdv,qdw,qdA,qdE,qdM,qdS,qdY,qdZ,qee,qef]
  | 10 => [qav,qaO,qcn,qde,qdo,qeo]
  | 11 => [qdt,qdu,qdI,qdO,qdR,qdU,qdV,qdW,qea,qej]
  | _ => [qao,qbj,qcZ,qdn,qeb,qeh]
private def s707 : Rows := qaV :: s708
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v707 : Solves s707 := peel qaV s708 (by decide) (by_colors _ c712 (by decide +kernel)) v708

private def s600 : Rows := qch :: s601
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v600 : Solves s600 := peel qch s601 (by decide) (redraw _ _ v707 (by decide +kernel)) v601

private def c716 (i : Fin 13) : Rows := match i.val with
  | 0 => [qby,qbB,qbL,qbX,qcY,qdf,qeq]
  | 1 => [qao,qbH,qcR,qdh,qdl,qel]
  | 2 => [qaO,qbz,qbR,qcX,qdj,qep]
  | 3 => [qap,qck,qcl,qcp,qdb,qdp,qeo]
  | 4 => [qaj,qaG,qdc,qdr,qem]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdE,qdF,qdI,qdJ,qdN,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 6 => [qaz,qcW,qdi,qdq,qef]
  | 7 => [qbM,qbS,qcg,qcx,qda,qdk,qei]
  | 8 => [qaa,qaQ,qcZ,qdg,qdn,qek]
  | 9 => [qaM,qbW,qcU,qde,qdo,qeh]
  | 10 => [qak,qbs,qcT,qdd,qen]
  | 11 => [qau,qaH,qbA,qcn,qcS,qdm,qej]
  | _ => [qaZ,qba,qbC,qcb,qcV,qdA,qeg]
private def s715 : Rows := [qaa,qaj,qak,qao,qap,qau,qaz,qaG,qaH,qaM,qaO,qaQ,qaZ,qba,qbs,qby,qbz,qbA,qbB,qbC,qbH,qbL,qbM,qbR,qbS,qbW,qbX,qcb,qcg,qck,qcl,qcn,qcp,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdE,qdF,qdI,qdJ,qdN,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v715 : Solves s715 := (by_colors _ c716 (by decide +kernel))

private def c717 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qcZ,qdh,qdn,qei]
  | 1 => [qaj,qaO,qds,qdu,qdR,qen]
  | 2 => [qap,qcS,qdi,qdq,qel]
  | 3 => [qbs,qbN,qcT,qdm,qep]
  | 4 => [qao,qbA,qcX,qda,qeq]
  | 5 => [qaM,qbH,qcU,qdg,qdl,qeg]
  | 6 => [qaQ,qdv,qdA,qdS,qdW,qdZ,qed,qek]
  | 7 => [qbC,qcp,qcW,qdc,qdp,qef]
  | 8 => [qaz,qcY,qdf,qdr,qej]
  | 9 => [qaZ,qbW,qcb,qcR,qde,qdk]
  | 10 => [qaG,qbz,qcV,qdd,qdj,qem]
  | 11 => [qdt,qdw,qdE,qdI,qdJ,qdN,qdO,qdP,qdU,qdY,qea,qeb,qee,qeh]
  | _ => [qau,qck,qcn,qdb,qdo,qeo]
private def s714 : Rows := qbN :: s715
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v714 : Solves s714 := peel qbN s715 (by decide) (by_colors _ c717 (by decide +kernel)) v715

private def c718 (i : Fin 13) : Rows := match i.val with
  | 0 => [qck,qcn,qcp,qcV,qdg,qdo]
  | 1 => [qbs,qbC,qdf,qdl,qeo]
  | 2 => [qao,qaM,qds,qdA,qdW,qeb,qeh]
  | 3 => [qaO,qcX,qdd,qdk,qen]
  | 4 => [qaz,qbH,qcW,qda,qdq,qeg]
  | 5 => [qcU,qdh,qdj,qej]
  | 6 => [qap,qcZ,qdb,qdp,qef]
  | 7 => [qdt,qdv,qdw,qdO,qdP,qdR,qdS,qdU,qdY,qea,qee,qel]
  | 8 => [qaa,qcY,qdi,qdm,qek]
  | 9 => [qaZ,qbz,qcT,qde,qeq]
  | 10 => [qch,qcS,qdc,qdn,qei]
  | 11 => [qaj,qbA,qdu,qdE,qdI,qdZ,qem]
  | _ => [qaQ,qcR,qdr,qep]
private def s713 : Rows := qch :: s714
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v713 : Solves s713 := peel qch s714 (by decide) (by_colors _ c718 (by decide +kernel)) v714

private def s599 : Rows := qbs :: s600
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v599 : Solves s599 := peel qbs s600 (by decide) (redraw _ _ v713 (by decide +kernel)) v600

private def c719 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qbl,qbH,qcT,qdf,qei]
  | 1 => [qag,qaz,qcY,qda,qdo,qen]
  | 2 => [qbz,qbJ,qdh,qdO,qdR,qdS,qel]
  | 3 => [qaa,qaG,qcV,qdi,qdm,qem]
  | 4 => [qcy,qcU,qdc,qdk,qej]
  | 5 => [qbW,qbY,qcb,qde,qdq,qeo]
  | 6 => [qau,qaN,qaV,qbC,qcW,qdl,qep]
  | 7 => [qap,qaQ,qcZ,qdb,qdp,qef]
  | 8 => [qaB,qaD,qbr,qbs,qcc,qce,qdd,qdj,qeh]
  | 9 => [qbj,qbq,qcS,qdn,qdC,qek]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdA,qdE,qdI,qdJ,qdK,qdM,qdN,qdQ,qdT,qdV,qdW,qdY,qdZ,qea,qeb]
  | 11 => [qao,qaT,qbA,qcR,qdg,qeq]
  | _ => [qaj,qaO,qcX,qdr,qed,qeg]
private def s598 : Rows := qcy :: s599
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v598 : Solves s598 := peel qcy s599 (by decide) (by_colors _ c719 (by decide +kernel)) v599

private def c720 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qcZ,qdf,qdp,qem]
  | 1 => [qao,qau,qbX,qcT,qdq,qep]
  | 2 => [qaG,qby,qch,qds,qdv,qdw,qdR,qdS,qdX,qej]
  | 3 => [qaM,qbA,qcX,qde,qdm,qek]
  | 4 => [qcu,qcW,qdg,qef]
  | 5 => [qaQ,qbW,qcg,qcV,qdc,qdj]
  | 6 => [qaH,qba,qbk,qbu,qcU,qdr,qea,qeh]
  | 7 => [qap,qbC,qcY,qda,qdk,qel]
  | 8 => [qak,qbj,qbq,qbv,qdb,qdn,qen]
  | 9 => [qaz,qcb,qcR,qdh,qdo,qeg]
  | 10 => [qaB,qaO,qbM,qbN,qcS,qdd,qeq]
  | 11 => [qaj,qav,qaZ,qdi,qdl,qeo]
  | _ => [qdt,qdu,qdA,qdE,qdF,qdI,qdJ,qdK,qdM,qdN,qdO,qdP,qdU,qdV,qdW,qdZ,qec,qed,qei]
private def s597 : Rows := qcu :: s598
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v597 : Solves s597 := peel qcu s598 (by decide) (by_colors _ c720 (by decide +kernel)) v598

private def c721 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qaT,qbC,qcT,qdg,qdk]
  | 1 => [qao,qaB,qaM,qdc,qen]
  | 2 => [qap,qbz,qcX,qda,qdq,qei]
  | 3 => [qag,qaD,qaQ,qcR,qdi,qdo,qeh]
  | 4 => [qau,qaO,qcU,qdr,qej]
  | 5 => [qds,qdu,qdw,qdA,qdC,qdI,qdK,qdM,qdO,qdP,qdQ,qdR,qdS,qdT,qdW,qdX,qdY,qdZ,qea,qek]
  | 6 => [qaz,qby,qdb,qdn,qeo]
  | 7 => [qcO,qcV,qdd,qdj,qeg]
  | 8 => [qaj,qav,qaY,qbL,qcW,qdl,qep]
  | 9 => [qaa,qbB,qcY,qde,qeq]
  | 10 => [qaN,qaP,qaV,qcZ,qdf,qdm,qel]
  | 11 => [qbA,qcS,qdh,qdp,qef]
  | _ => [qbH,qbJ,qdt,qdv,qdE,qdF,qdJ,qeb,qem]
private def s596 : Rows := qcO :: s597
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v596 : Solves s596 := peel qcO s597 (by decide) (by_colors _ c721 (by decide +kernel)) v597

private def c722 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcM,qcU,qdb,qdj,qek]
  | 1 => [qaa,qaP,qcV,qdg,qdo,qen]
  | 2 => [qao,qaO,qcZ,qdp,qef]
  | 3 => [qak,qaH,qba,qbN,qdd,qdk,qej]
  | 4 => [qaM,qbM,qcS,qde,qdl,qei]
  | 5 => [qaj,qaG,qcY,qdc,qdr,qeg]
  | 6 => [qds,qdu,qdv,qdw,qdA,qdF,qdI,qdJ,qdK,qdN,qdO,qdP,qdQ,qdR,qdS,qdU,qdY,qdZ,qea,qec]
  | 7 => [qag,qaz,qdt,qdC,qdE,qdW,qdX,qem]
  | 8 => [qav,qbC,qcW,qda,qdq,qeh]
  | 9 => [qbz,qbR,qcR,qdh,qel]
  | 10 => [qap,qaN,qby,qcX,qdm,qep]
  | 11 => [qau,qaZ,qbe,qcT,qdi,qeq]
  | _ => [qaQ,qbA,qbB,qdf,qdn,qeo]
private def s595 : Rows := qcM :: s596
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v595 : Solves s595 := peel qcM s596 (by decide) (by_colors _ c722 (by decide +kernel)) v596

private def c723 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcG,qcV,qdc,qdo,qef]
  | 1 => [qaj,qaY,qbL,qcT,qdb,qeq]
  | 2 => [qaG,qaH,qcZ,qdd,qdl,qem]
  | 3 => [qao,qaM,qdn,qdA,qdM,qen]
  | 4 => [qau,qbA,qbS,qdh,qdO,qeg]
  | 5 => [qaz,qby,qcY,qde,qdT,qek]
  | 6 => [qaB,qaZ,qba,qcS,qdr,qep]
  | 7 => [qaa,qbC,qcX,qdf,qdq,qej]
  | 8 => [qag,qak,qaO,qbN,qdg,qdm,qeo]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdC,qdE,qdF,qdI,qdN,qdP,qdR,qdS,qdU,qdW,qdX,qdZ,qea,qeb,qec]
  | 10 => [qaT,qbM,qcR,qdp,qdJ,qei]
  | 11 => [qaQ,qbH,qcW,qda,qdk,qeh]
  | _ => [qap,qbf,qcU,qdi,qdj,qel]
private def s594 : Rows := qcG :: s595
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v594 : Solves s594 := peel qcG s595 (by decide) (by_colors _ c723 (by decide +kernel)) v595

private def c724 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qcW,qde,qdm,qen]
  | 1 => [qaT,qaV,qcZ,qdW,qdZ,qea,qec,qel]
  | 2 => [qds,qdt,qdu,qdv,qdA,qdC,qdE,qdI,qdN,qdO,qdQ,qdR,qdT,qdU,qdY,qei]
  | 3 => [qaj,qaG,qcS,qdc,qdr,qem]
  | 4 => [qag,qaD,qbC,qcT,qdh,qdj,qek]
  | 5 => [qao,qaO,qbR,qdg,qdn,qdM,qef]
  | 6 => [qaQ,qbM,qcR,qdb,qdl,qej]
  | 7 => [qak,qav,qbH,qdw,qdF,qdK,qdS,qeb,qeh]
  | 8 => [qcF,qcV,qdd,qdk]
  | 9 => [qaz,qbz,qbJ,qcY,qdo,qep]
  | 10 => [qaB,qbA,qcU,qdf,qdq,qeg]
  | 11 => [qap,qaN,qbS,qda,qdp,qeo]
  | _ => [qaZ,qbe,qbf,qcX,qdi,qeq]
private def s593 : Rows := qcF :: s594
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v593 : Solves s593 := peel qcF s594 (by decide) (by_colors _ c724 (by decide +kernel)) v594

private def c725 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qaZ,qdi,qdj,qdX,qej]
  | 1 => [qbH,qbJ,qcT,qda,qdp,qem]
  | 2 => [qaj,qaG,qdh,qdk,qeo]
  | 3 => [qdt,qdu,qdv,qdw,qdA,qdF,qdU,qdY,qec,qel]
  | 4 => [qap,qau,qaN,qcZ,qdd,qeq]
  | 5 => [qds,qdC,qdE,qdI,qdJ,qdK,qdM,qdN,qdO,qdQ,qdT,qdW,qeb,qeh]
  | 6 => [qag,qaD,qaV,qby,qcW,qdm,qep]
  | 7 => [qaM,qbM,qcU,qdg,qdl,qeg]
  | 8 => [qao,qaB,qcR,qdq,qdP,qen]
  | 9 => [qaT,qbz,qcX,qdf,qef]
  | 10 => [qaa,qcY,qde,qdr,qek]
  | 11 => [qcL,qcV,qdb,qdo]
  | _ => [qak,qaH,qba,qbN,qcS,qdc,qdn,qei]
private def s592 : Rows := qcL :: s593
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v592 : Solves s592 := peel qcL s593 (by decide) (by_colors _ c725 (by decide +kernel)) v593

private def c726 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qbC,qcS,qdh,qdl,qef]
  | 1 => [qbj,qbk,qcZ,qdW,qdY,qea,qek]
  | 2 => [qak,qaz,qcY,qdi,qdk,qej]
  | 3 => [qav,qbl,qbY,qcU,qdo,qep]
  | 4 => [qaB,qbz,qcR,qdd,qdq,qeh]
  | 5 => [qau,qaH,qbX,qdb,qdn,qeo]
  | 6 => [qcC,qda,qdp,qdJ,qeg]
  | 7 => [qao,qaM,qbW,qcT,qde,qeq]
  | 8 => [qaj,qaN,qcW,qdc,qdr,qel]
  | 9 => [qag,qaD,qaQ,qdf,qdj,qdF,qen]
  | 10 => [qby,qcX,qdI,qdK,qdM,qdN,qdV,qei]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdO,qdP,qdQ,qdS,qdX,qed]
  | _ => [qaa,qcV,qdg,qdm,qem]
private def s591 : Rows := qcC :: s592
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v591 : Solves s591 := peel qcC s592 (by decide) (by_colors _ c726 (by decide +kernel)) v592

private def c727 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaB,qaD,qcY,qda,qdo,qen]
  | 1 => [qaj,qbW,qcS,qdc,qdq,qek]
  | 2 => [qaz,qds,qdt,qdu,qdE,qdF,qdP,qdW,qdX,qej]
  | 3 => [qaa,qaT,qbr,qcU,qdi,qeq]
  | 4 => [qav,qby,qcW,qdh,qdn,qeh]
  | 5 => [qaG,qdv,qdw,qdA,qdC,qdN,qdO,qdR,qdT,qeb,qef]
  | 6 => [qak,qbH,qcX,qdb,qdm,qem]
  | 7 => [qag,qau,qaH,qbk,qcT,qdr,qdZ,qei]
  | 8 => [qcB,qcR,qde,qdl,qel]
  | 9 => [qbj,qbA,qcV,qdj,qep]
  | 10 => [qdg,qdI,qdJ,qdK,qdM,qdV,qed]
  | 11 => [qaO,qbX,qcc,qdf,qdk,qeo]
  | _ => [qap,qaM,qcZ,qdd,qdp,qeg]
private def s590 : Rows := qcB :: s591
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v590 : Solves s590 := peel qcB s591 (by decide) (by_colors _ c727 (by decide +kernel)) v591

private def c728 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qaD,qbM,qcU,qdc,qdq,qef]
  | 1 => [qav,qbl,qcZ,qda,qdn,qek]
  | 2 => [qaz,qds,qdt,qdu,qdA,qdC,qdE,qdF,qdQ,qdU,qdW,qdY,qec]
  | 3 => [qaG,qaH,qcY,qdi,qdk,qeh]
  | 4 => [qaB,qaZ,qcS,qdl,qep]
  | 5 => [qak,qdv,qdw,qdK,qdO,qdR,qdZ,qed,qej]
  | 6 => [qao,qdp,qdI,qdJ,qdM,qdV,qen]
  | 7 => [qbW,qbY,qcg,qcR,qde,qdm,qem]
  | 8 => [qcw,qcT,qdb,qdo,qel]
  | 9 => [qaa,qbj,qbu,qdd,qdr,qeo]
  | 10 => [qaO,qcW,qdg,qdN,qeg]
  | 11 => [qau,qaN,qbA,qcV,qdf,qeq]
  | _ => [qap,qbz,qcX,qdh,qdj,qei]
private def s589 : Rows := qcw :: s590
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v589 : Solves s589 := peel qcw s590 (by decide) (by_colors _ c728 (by decide +kernel)) v590

private def c729 (i : Fin 13) : Rows := match i.val with
  | 0 => [qao,qaB,qbr,qcT,qdj,qep]
  | 1 => [qag,qau,qcY,qdi,qdm,qeh]
  | 2 => [qak,qcV,qdg,qdq,qei]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdA,qdC,qdE,qdF,qdN,qdO,qdS,qdT,qdU,qdW,qea,qeb,qed]
  | 4 => [qaD,qaZ,qcc,qda,qdl,qeo]
  | 5 => [qaG,qaH,qbu,qcZ,qdd,qdk,qej]
  | 6 => [qbC,qcX,qdI,qdJ,qdM,qdV,qek]
  | 7 => [qbW,qcg,qcU,qdb,qdn,qem]
  | 8 => [qco,qcW,qde,qel]
  | 9 => [qaj,qbj,qdf,qdr,qec,qeg]
  | 10 => [qap,qaQ,qcS,qdp,qdK,qen]
  | 11 => [qav,qaT,qbM,qcR,qdc,qeq]
  | _ => [qaz,qbH,qdh,qdo,qef]
private def s588 : Rows := qco :: s589
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v588 : Solves s588 := peel qco s589 (by decide) (by_colors _ c729 (by decide +kernel)) v589

private def c730 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaj,qav,qcZ,qdh,qdo]
  | 1 => [qaa,qdd,qdr,qea,qej]
  | 2 => [qaO,qbH,qcW,qdb,qdp,qef]
  | 3 => [qdt,qdu,qdv,qdA,qdC,qdE,qdI,qdK,qdT,qdZ,qeb,qei]
  | 4 => [qds,qdw,qdO,qdQ,qdR,qdS,qdW,qdY,qel]
  | 5 => [qaz,qaN,qaV,qcR,qdi,qek]
  | 6 => [qaQ,qbz,qcX,qdn,qdM,qeh]
  | 7 => [qap,qbC,qcS,qdj,qep]
  | 8 => [qaT,qcT,qdg,qdm,qen]
  | 9 => [qcP,qcU,qde,qdl,qeg]
  | 10 => [qao,qaB,qbA,qcY,qda,qeq]
  | 11 => [qag,qaD,qbJ,qdf,qdq,qeo]
  | _ => [qcV,qdc,qdk,qem]
private def s587 : Rows := qcP :: s588
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v587 : Solves s587 := peel qcP s588 (by decide) (by_colors _ c730 (by decide +kernel)) v588

private def c731 (i : Fin 13) : Rows := match i.val with
  | 0 => [qau,qbC,qdu,qdv,qdE,qdU,qea,qej]
  | 1 => [qaG,qcR,qdd,qdn,qen]
  | 2 => [qcN,qcU,qdj,qep]
  | 3 => [qaO,qcW,qdb,qdr,qef]
  | 4 => [qbM,qbN,qcX,qdc,qdq,qei]
  | 5 => [qaZ,qba,qcS,qdg,qdm,qeh]
  | 6 => [qap,qcZ,qda,qdX,qem]
  | 7 => [qaz,qaM,qdi,qdo,qec,qeg]
  | 8 => [qak,qaH,qaQ,qbA,qde,qdk,qeo]
  | 9 => [qaj,qcT,qdh,qdp,qek]
  | 10 => [qaa,qcV,qdf,qeq]
  | 11 => [qao,qby,qcY,qdl,qdR,qel]
  | _ => [qds,qdt,qdw,qdA,qdF,qdI,qdJ,qdN,qdO,qdP,qdS,qdW,qdZ]
private def s586 : Rows := qcN :: s587
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v586 : Solves s586 := peel qcN s587 (by decide) (by_colors _ c731 (by decide +kernel)) v587

theorem done14 : Solves s586 := v586

/- Template 15. Distinguished triples 238 137 036 345 012. -/
private def c758 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaJ,qbH,qbI,qcU,qdh,qeg]
  | 1 => [qah,qak,qaW,qbz,qdg,qdm,qeo]
  | 2 => [qaa,qan,qcV,qdi,qdp,qem]
  | 3 => [qaB,qaR,qcW,qdr,qef]
  | 4 => [qaf,qaw,qaZ,qcx,qdb,qeq]
  | 5 => [qag,qck,qcE,qcR,qdf,qeh]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdM,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qeb,qec,qed,qee]
  | 7 => [qam,qby,qcY,qde,qdk,qel]
  | 8 => [qav,qaD,qbF,qda,qdq,qek]
  | 9 => [qal,qay,qaO,qcZ,qdn,qep]
  | 10 => [qaq,qbj,qcS,qdc,qdj,qen]
  | 11 => [qaM,qbW,qbY,qcT,qdd,qdo,qej]
  | _ => [qaT,qaU,qbM,qbO,qcX,qdl,qdL,qei]
private def s757 : Rows := [qaa,qaf,qag,qah,qak,qal,qam,qan,qaq,qav,qaw,qay,qaB,qaD,qaG,qaJ,qaM,qaO,qaR,qaT,qaU,qaW,qaZ,qbj,qby,qbz,qbF,qbH,qbI,qbM,qbO,qbW,qbY,qck,qcx,qcE,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v757 : Solves s757 := (by_colors _ c758 (by decide +kernel))

private def c759 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaB,qaD,qck,qcR,qdd,qdo,qeh]
  | 1 => [qam,qav,qbH,qbI,qdh,qeo]
  | 2 => [qak,qan,qcY,qdi,qdn,qel]
  | 3 => [qaM,qbF,qcW,qdb,qdp,qej]
  | 4 => [qag,qay,qcT,qdf,qdq,qen]
  | 5 => [qdt,qdB,qdF,qdH,qdI,qdL,qdM,qdO,qdP,qdX,qeb,qeg]
  | 6 => [qaO,qbz,qbO,qbY,qcV,qdj,qei]
  | 7 => [qaq,qaw,qcS,qda,qdr,qem]
  | 8 => [qaf,qaR,qbM,qcX,qdl,qep]
  | 9 => [qds,qdu,qdv,qdw,qdA,qdC,qdD,qdE,qdG,qdK,qdR,qdT,qdW,qdY,qec,qed,qee,qef]
  | 10 => [qaT,qaU,qbW,qcU,qdc,qdk,qek]
  | 11 => [qaa,qbu,qcZ,qde,qeq]
  | _ => [qah,qal,qaW,qby,qdg,qdm]
private def s756 : Rows := qbu :: s757
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v756 : Solves s756 := peel qbu s757 (by decide) (by_colors _ c759 (by decide +kernel)) v757

private def c760 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qbH,qcX,qdh,qdm,qek]
  | 1 => [qag,qay,qcT,qdo,qem]
  | 2 => [qck,qcx,qcE,qcR,qdd,qdk,qeh]
  | 3 => [qam,qbz,qbY,qcY,qda,qdP,qej]
  | 4 => [qaf,qal,qaO,qcZ,qdg,qeq]
  | 5 => [qaR,qby,qbI,qdf,qdH,qel]
  | 6 => [qbj,qbM,qbO,qde,qdl,qei]
  | 7 => [qak,qan,qbW,qcV,qdq,qep]
  | 8 => [qaG,qbu,qcS,qdi,qdn,qef]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdE,qdF,qdG,qdI,qdK,qdO,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qeb,qec,qed,qee]
  | 10 => [qaE,qaZ,qcU,qdb,qdj,qen]
  | 11 => [qaT,qaU,qbF,qcW,qdp,qdN,qeg]
  | _ => [qaq,qav,qaM,qdc,qdr,qeo]
private def s755 : Rows := qaE :: s756
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v755 : Solves s755 := peel qaE s756 (by decide) (by_colors _ c760 (by decide +kernel)) v756

private def c761 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaJ,qbu,qcZ,qda,qdn,qeg]
  | 1 => [qaw,qaT,qcS,qdi,qdo,qei]
  | 2 => [qag,qcl,qcU,qdf,qdp,qeh]
  | 3 => [qah,qal,qaE,qaW,qbO,qdd,qdj,qeo]
  | 4 => [qaf,qaR,qcX,qdI,qdL,qdN,qen]
  | 5 => [qay,qaO,qbz,qcW,qde,qeq]
  | 6 => [qaa,qbH,qdg,qdq,qdV,qek]
  | 7 => [qak,qaB,qcT,qdb,qdr,qem]
  | 8 => [qam,qan,qcV,qdh,qdm,qel]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdM,qdO,qdR,qdT,qdU,qdW,qdY,qeb,qec,qed]
  | 10 => [qaq,qbW,qbY,qcY,qdl,qep]
  | 11 => [qbj,qbM,qcR,qdc,qdk,qej]
  | _ => [qav,qaD,qaZ,qbF,qdK,qef]
private def s754 : Rows := qcl :: s755
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v754 : Solves s754 := peel qcl s755 (by decide) (by_colors _ c761 (by decide +kernel)) v755

private def c762 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qcV,qdc,qdq,qel]
  | 1 => [qbj,qbu,qbJ,qcT,qda,qeq]
  | 2 => [qal,qbF,qcX,qde,qdj,qem]
  | 3 => [qds,qdt,qdu,qdv,qdA,qdB,qdD,qdE,qdF,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qed,qee,qei]
  | 4 => [qav,qaO,qaW,qby,qdw,qdX,qek]
  | 5 => [qah,qay,qcW,qdh,qdk,qen]
  | 6 => [qaq,qbW,qcE,qcR,qdl,qeg]
  | 7 => [qaG,qaM,qaU,qcS,qdi,qdm,qeh]
  | 8 => [qaw,qck,qcl,qdb,qdo,qdG,qej]
  | 9 => [qaf,qaZ,qcx,qcU,qdp,qep]
  | 10 => [qaa,qbM,qcY,qdg,qdn]
  | 11 => [qam,qan,qaJ,qaT,qdd,qdr,qeo]
  | _ => [qaB,qaE,qaR,qcZ,qdf,qec,qef]
private def s753 : Rows := qbJ :: s754
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v753 : Solves s753 := peel qbJ s754 (by decide) (by_colors _ c762 (by decide +kernel)) v754

private def c763 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qaT,qaU,qcU,qdi,qdk,qel]
  | 1 => [qay,qbH,qbJ,qdh,qdl,qek]
  | 2 => [qaf,qck,qcT,qdg,qdo,qeg]
  | 3 => [qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdH,qdI,qdK,qdL,qdN,qdO,qdR,qdT,qdU,qdV,qdW,qdY,qed,qee]
  | 4 => [qal,qaB,qaE,qaM,qds,qdG,qdM,qdP,qen]
  | 5 => [qaG,qaJ,qaR,qcZ,qdn,qeb,qef]
  | 6 => [qaa,qcW,qdd,qdp,qej]
  | 7 => [qbj,qbu,qcE,qcS,qde,qdm,qeh]
  | 8 => [qah,qav,qbN,qcY,qep]
  | 9 => [qaq,qaw,qcR,qdb,qdr,qem]
  | 10 => [qaZ,qbW,qbY,qcV,qdc,qeq]
  | 11 => [qaO,qaW,qbz,qcX,qdf,qdj,qei]
  | _ => [qag,qaD,qbF,qda,qdq,qeo]
private def s752 : Rows := qbN :: s753
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v752 : Solves s752 := peel qbN s753 (by decide) (by_colors _ c763 (by decide +kernel)) v753

private def c764 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qbm,qdb,qdr,qdY,qef]
  | 1 => [qaa,qaG,qaT,qdN,qdT,qen]
  | 2 => [qak,qbz,qbY,qcU,qdh,qdl,qej]
  | 3 => [qah,qay,qcY,qdi,qdo,qeg]
  | 4 => [qaf,qaR,qcZ,qdc,qdp,qek]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdH,qdI,qdK,qdM,qdO,qdP,qdU,qdW,qdX,qeb,qec,qed,qee]
  | 6 => [qbM,qbO,qcx,qcV,qdg,qdj,qei]
  | 7 => [qaM,qaU,qbF,qcS,qdf,qdG,qel]
  | 8 => [qag,qaD,qbJ,qcW,qda,qdq,qeh]
  | 9 => [qaB,qby,qbN,qcl,qdd,qdk,qeo]
  | 10 => [qav,qaZ,qbH,qbI,qcT,qeq]
  | 11 => [qal,qan,qck,qcX,qdn,qep]
  | _ => [qam,qbW,qcR,qde,qdm,qem]
private def s751 : Rows := qbm :: s752
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v751 : Solves s751 := peel qbm s752 (by decide) (by_colors _ c764 (by decide +kernel)) v752

private def c767 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qcc,qcT,qdh,qeq]
  | 1 => [qaR,qcZ,qdc,qdo,qel]
  | 2 => [qdt,qdu,qdv,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdL,qdN,qdO,qdR,qdT,qdU,qdV,qdW,qdY,qec,qee,qei]
  | 3 => [qaw,qbM,qbO,qda,qdn,qeo]
  | 4 => [qaf,qbF,qcX,qdb,qdq,qek]
  | 5 => [qaT,qaU,qaW,qbz,qcW,qdd,qdp]
  | 6 => [qag,qam,qaJ,qby,qdw,qdC,qdH,qdX,qem]
  | 7 => [qaG,qaO,qcU,qdi,qdk,qef]
  | 8 => [qaq,qav,qaM,qcl,qds,qdK,qdP,qeh]
  | 9 => [qaa,qan,qcY,qdg,qdr,qej]
  | 10 => [qah,qaZ,qbu,qcx,qcS,qdj,qep]
  | 11 => [qay,qck,qcV,qdf,qdl,qeg]
  | _ => [qal,qbj,qbm,qcR,qde,qdm,qen]
private def s766 : Rows := [qaa,qaf,qag,qah,qak,qal,qam,qan,qaq,qav,qaw,qay,qaG,qaJ,qaM,qaO,qaR,qaT,qaU,qaW,qaZ,qbj,qbm,qbu,qby,qbz,qbF,qbM,qbO,qcc,qck,qcl,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qec,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v766 : Solves s766 := (by_colors _ c767 (by decide +kernel))

private def c768 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qav,qaM,qdc,qeq]
  | 1 => [qaO,qaW,qbm,qcW,qdb,qdr,qei]
  | 2 => [qaw,qaJ,qaT,qaU,qdi,qdk,qeo]
  | 3 => [qaf,qbj,qcT,qdf,qdm,qen]
  | 4 => [qaZ,qbu,qbF,qcV,qdA,qeg]
  | 5 => [qaa,qaG,qcZ,qde,qdq]
  | 6 => [qal,qcc,qcU,qdh,qdj,qeh]
  | 7 => [qdt,qdv,qdw,qdB,qdE,qdG,qdH,qdO,qdP,qdR,qdU,qdY,qee,qel]
  | 8 => [qag,qck,qcX,qda,qdl,qek]
  | 9 => [qah,qbN,qcS,qdd,qdp,qem]
  | 10 => [qam,qay,qbz,qcY,qdn,qep]
  | 11 => [qds,qdu,qdC,qdD,qdI,qdK,qdL,qdN,qdT,qdV,qdW,qef]
  | _ => [qaR,qcR,qdg,qdo,qej]
private def s765 : Rows := qbN :: s766
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v765 : Solves s765 := peel qbN s766 (by decide) (by_colors _ c768 (by decide +kernel)) v766

private def s750 : Rows := qcc :: s751
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v750 : Solves s750 := peel qcc s751 (by decide) (redraw _ _ v765 (by decide +kernel)) v751

private def c769 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qaG,qcY,qdc,qdr,qef]
  | 1 => [qah,qck,qcW,qda,qdk,qel]
  | 2 => [qaD,qbc,qbJ,qbY,qcc,qcU,qdj,qep]
  | 3 => [qaT,qaU,qcZ,qdb,qdp,qek]
  | 4 => [qal,qbj,qbF,qcR,qde,qeq]
  | 5 => [qay,qbM,qbO,qcT,qdq,qej]
  | 6 => [qaa,qaq,qcX,qdh,qen]
  | 7 => [qaB,qaE,qaM,qbz,qdd,qdw]
  | 8 => [qds,qdt,qdu,qdv,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdT,qdV,qdW,qdX,qdY,qeb,qec,qed,qee,qei]
  | 9 => [qby,qbN,qcl,qcV,qdg,qdl,qeg]
  | 10 => [qaf,qbW,qcE,qcS,qdf,qdm,qeh]
  | 11 => [qav,qbH,qbI,qdo,qem]
  | _ => [qak,qaw,qaR,qdi,qdn,qeo]
private def s749 : Rows := qbc :: s750
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v749 : Solves s749 := peel qbc s750 (by decide) (by_colors _ c769 (by decide +kernel)) v750

private def c770 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qbc,qbH,qbI,qbJ,qcc,qds,qeb,qei]
  | 1 => [qaw,qaE,qbm,qcW,qda,qdr,qeg]
  | 2 => [qbj,qbF,qcV,qdj,qek]
  | 3 => [qaq,qbW,qcR,qdb,qdl,qem]
  | 4 => [qaM,qcl,qcT,qde,qdo,qel]
  | 5 => [qah,qck,qcx,qcE,qdd,qdk,qef]
  | 6 => [qak,qbz,qcX,qdh,qdn,qeh]
  | 7 => [qaf,qam,qaR,qcZ,qdp,qep]
  | 8 => [qaO,qby,qbN,qcS,qdg,qdm,qej]
  | 9 => [qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdH,qdI,qdL,qdM,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qec,qed,qee]
  | 10 => [qag,qay,qbM,qcY,qdc,qeq]
  | 11 => [qaa,qaB,qcU,qdf,qdq,qen]
  | _ => [qaI,qaT,qaU,qaW,qdi,qeo]
private def s748 : Rows := qaI :: s749
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v748 : Solves s748 := peel qaI s749 (by decide) (by_colors _ c770 (by decide +kernel)) v749

private def c771 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qaW,qbM,qcS,qda,qel]
  | 1 => [qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdR,qdT,qdV,qdW,qdX,qdY,qec,qed,qee]
  | 2 => [qaD,qbJ,qbY,qcc,qcY,qdc,qdj,qek]
  | 3 => [qaf,qav,qaO,qcU,qdo,qen]
  | 4 => [qaB,qaE,qba,qcZ,qdk,qep]
  | 5 => [qay,qbz,qbO,qcT,qdh,qej]
  | 6 => [qaa,qaq,qck,qdg,qeq]
  | 7 => [qaw,qaJ,qbm,qbH,qbI,qdb,qdm,qeo]
  | 8 => [qam,qbj,qdi,qdn,qeb,qeg]
  | 9 => [qal,qbF,qcX,qde,qdq,qef]
  | 10 => [qah,qaG,qaI,qcR,qdd,qdr,qem]
  | 11 => [qag,qbW,qcE,qcW,qdl,qei]
  | _ => [qaR,qby,qcV,qdf,qdp,qeh]
private def s747 : Rows := qba :: s748
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v747 : Solves s747 := peel qba s748 (by decide) (by_colors _ c771 (by decide +kernel)) v748

private def c772 (i : Fin 13) : Rows := match i.val with
  | 0 => [qai,qbj,qbu,qds,qdw,qdV,qen]
  | 1 => [qaG,qaI,qaJ,qby,qcU,qdh,qeq]
  | 2 => [qam,qay,qaT,qcS,qdr,qep]
  | 3 => [qaB,qbF,qcW,qdb,qdq,qef]
  | 4 => [qaO,qbm,qbz,qda,qdn,qek]
  | 5 => [qaq,qck,qcl,qcT,qdk,qel]
  | 6 => [qal,qaM,qcZ,qdc,qdp]
  | 7 => [qbM,qbN,qbO,qcY,qdg,qdm,qej]
  | 8 => [qaw,qaR,qbH,qdf,qdj,qeo]
  | 9 => [qbW,qbY,qcc,qcE,qcR,qdd,qdo,qeh]
  | 10 => [qdt,qdu,qdv,qdA,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdT,qdU,qdW,qdX,qdY,qeb,qec,qed,qee,qei]
  | 11 => [qaZ,qba,qbc,qcx,qcX,qde,qeg]
  | _ => [qak,qav,qcV,qdi,qdl,qem]
private def s746 : Rows := qai :: s747
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v746 : Solves s746 := peel qai s747 (by decide) (by_colors _ c772 (by decide +kernel)) v747

private def c773 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaI,qbu,qby,qdc,qej]
  | 1 => [qaB,qaD,qaE,qbM,qbN,qcU,qdq,qep]
  | 2 => [qag,qay,qcY,qdf,qdl,qen]
  | 3 => [qah,qaR,qcZ,qda,qdp,qek]
  | 4 => [qaa,qai,qan,qbj,qdr,qeo]
  | 5 => [qal,qaO,qbO,qcR,qdn,qel]
  | 6 => [qaf,qbF,qcX,qdb,qdo,qem]
  | 7 => [qam,qaJ,qaM,qcV,qdi,qdk,qei]
  | 8 => [qaq,qbW,qcS,qdh,qdj,qeh]
  | 9 => [qak,qcs,qcT,qdg,qdm,qeg]
  | 10 => [qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdM,qdN,qdO,qdP,qdR,qdU,qdV,qdW,qdX,qdY,qec,qed]
  | 11 => [qav,qaZ,qba,qbc,qbY,qdd,qeq]
  | _ => [qaw,qbm,qbz,qcW,qde,qef]
private def s745 : Rows := qcs :: s746
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v745 : Solves s745 := peel qcs s746 (by decide) (by_colors _ c773 (by decide +kernel)) v746

private def c774 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qby,qcY,qde,qdl,qek]
  | 1 => [qah,qaE,qcR,qdf,qdq,qen]
  | 2 => [qal,qck,qcl,qdc,qdn,qel]
  | 3 => [qag,qbj,qbJ,qcT,qda,qdo,qei]
  | 4 => [qaa,qai,qan,qdg,qdr,qem]
  | 5 => [qaT,qaU,qaW,qcg,qdd,qdk,qeo]
  | 6 => [qam,qay,qbH,qcs,qcS,qep]
  | 7 => [qaB,qaD,qaZ,qbc,qcU,qdi,qef]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdO,qdP,qdR,qdT,qdU,qdV,qdW,qdX,qdY,qeb,qee]
  | 9 => [qak,qaO,qbm,qcZ,qdb,qdm,qej]
  | 10 => [qaq,qbz,qcX,qdh,qdj,qeh]
  | 11 => [qaf,qaw,qaR,qbI,qcW,qeq]
  | _ => [qaM,qba,qbF,qcV,qdp,qdM,qeg]
private def s744 : Rows := qcg :: s745
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v744 : Solves s744 := peel qcg s745 (by decide) (by_colors _ c774 (by decide +kernel)) v745

private def c777 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaM,qbW,qdv,qed,qeg]
  | 1 => [qbM,qbN,qbO,qcg,qcx,qcV,qdc,qeq]
  | 2 => [qah,qck,qcl,qcX,qdf,qdk,qei]
  | 3 => [qag,qaZ,qbJ,qcT,qdd,qdj,qel]
  | 4 => [qaG,qaI,qaJ,qcZ,qda,qdq,qej]
  | 5 => [qaw,qaR,qby,qbI,qdo,qep]
  | 6 => [qaa,qai,qcW,qdi,qdp,qem]
  | 7 => [qak,qav,qba,qbH,qdl,qeo]
  | 8 => [qbr,qbF,qcR,qdb,qek]
  | 9 => [qam,qbz,qbY,qcU,qdh,qdn,qef]
  | 10 => [qds,qdt,qdu,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdU,qdW,qdX,qdY,qeb,qec,qee]
  | 11 => [qaf,qaO,qbc,qcS,qdg,qdm,qen]
  | _ => [qal,qay,qcY,qde,qdr,qeh]
private def s776 : Rows := [qaa,qaf,qag,qah,qai,qak,qal,qam,qaq,qav,qaw,qay,qaG,qaI,qaJ,qaM,qaO,qaR,qaZ,qba,qbc,qbr,qby,qbz,qbF,qbH,qbI,qbJ,qbM,qbN,qbO,qbW,qbY,qcg,qck,qcl,qcx,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdO,qdP,qdR,qdU,qdW,qdX,qdY,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v776 : Solves s776 := (by_colors _ c777 (by decide +kernel))

private def c778 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaO,qcZ,qdg,qed,qeg]
  | 1 => [qaf,qbW,qbY,qcg,qcU,qdh,qdl]
  | 2 => [qaM,qbM,qdn,qdA,qdC,qdD,qel]
  | 3 => [qby,qbI,qcl,qcS,qdd,qdp,qek]
  | 4 => [qaR,qbH,qcX,qdf,qdj,qeh]
  | 5 => [qag,qay,qbJ,qcY,qdo,qep]
  | 6 => [qah,qaG,qbz,qds,qdw,qdN,qdO,qdY,qef]
  | 7 => [qav,qck,qcx,qcT,qda,qdm,qej]
  | 8 => [qaw,qcR,qde,qdr,qem]
  | 9 => [qbr,qcW,qdc,qdk,qen]
  | 10 => [qdt,qdu,qdv,qdB,qdE,qdI,qdK,qdL,qdP,qdR,qdU,qdW,qdX,qeb,qec,qee,qei]
  | 11 => [qan,qdi,qdq,qeo]
  | _ => [qaZ,qbF,qcV,qdb,qeq]
private def s775 : Rows := qan :: s776
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v775 : Solves s775 := peel qan s776 (by decide) (by_colors _ c778 (by decide +kernel)) v776

private def s743 : Rows := qbr :: s744
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v743 : Solves s743 := peel qbr s744 (by decide) (redraw _ _ v775 (by decide +kernel)) v744

private def c779 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaa,qaq,qcX,qdi,qed,qem]
  | 1 => [qav,qaI,qbH,qcR,qdh,qdl,qei]
  | 2 => [qds,qdu,qdv,qdw,qdA,qdB,qdC,qdD,qdE,qdH,qdI,qdK,qdL,qdN,qdO,qdR,qdT,qdV,qdW,qdY,qeb]
  | 3 => [qaO,qcV,qdg,qdo,qeg]
  | 4 => [qag,qcy,qdd,qdp,qeh]
  | 5 => [qah,qai,qbj,qcW,qdm,qep]
  | 6 => [qay,qaT,qaW,qcZ,qdb,qeq]
  | 7 => [qaD,qbJ,qbY,qcc,qcY,qdc,qdj,qek]
  | 8 => [qal,qaB,qaE,qbr,qdt,qdG,qdM,qen]
  | 9 => [qaG,qbF,qcS,qda,qdq,qej]
  | 10 => [qam,qbW,qcU,qde,qdk,qef]
  | 11 => [qaf,qaR,qcT,qdf,qdr,qel]
  | _ => [qaw,qaJ,qbm,qbz,qdn,qeo]
private def s742 : Rows := qcy :: s743
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v742 : Solves s742 := peel qcy s743 (by decide) (by_colors _ c779 (by decide +kernel)) v743

private def c780 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdA,qdB,qdD,qdE,qdF,qdG,qdH,qdN,qdO,qdP,qdR,qdT,qdV,qdW,qec,qee,qei]
  | 1 => [qam,qaJ,qaR,qda,qdr,qdX,qej]
  | 2 => [qaa,qaG,qbu,qcV,qdi,qdm]
  | 3 => [qak,qan,qbN,qcU,qde,qdq,qel]
  | 4 => [qaq,qck,qcl,qdg,qdl,qeo]
  | 5 => [qaf,qbF,qcX,qdh,qdk,qek]
  | 6 => [qaZ,qba,qcx,qcy,qdv,qdw,qdI,qdL,qdU,qeg]
  | 7 => [qce,qcY,qdf,qdj,qeh]
  | 8 => [qah,qbM,qcR,qdb,qdp,qem]
  | 9 => [qbj,qcW,qdc,qdn,qef]
  | 10 => [qay,qaT,qcT,qdo,qen]
  | 11 => [qaO,qaW,qbc,qbm,qby,qcS,qep]
  | _ => [qal,qaw,qaM,qaU,qcZ,qdd,qeq]
private def s741 : Rows := qce :: s742
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v741 : Solves s741 := peel qce s742 (by decide) (by_colors _ c780 (by decide +kernel)) v742

private def c781 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdu,qdv,qdw,qdA,qdC,qdD,qdG,qdK,qdW,qdX,qdY,qeb,qec,qed,qem]
  | 1 => [qaf,qai,qaU,qcW,qdd,qdp,qen]
  | 2 => [qbH,qbI,qbJ,qcc,qce,qcs,qdf,qeo]
  | 3 => [qaM,qbz,qbO,qcV,qdg,qdm,qeh]
  | 4 => [qaR,qbM,qcX,qdc,qdn,qef]
  | 5 => [qah,qay,qck,qcS,qdo,qep]
  | 6 => [qaa,qaq,qdi,qdq,qee,qel]
  | 7 => [qbw,qcR,qdb,qdr,qej]
  | 8 => [qaB,qby,qbN,qcl,qcT,qdk,qei]
  | 9 => [qbF,qdt,qdB,qdE,qdF,qdI,qdM,qdO,qdP,qdT,qeg]
  | 10 => [qav,qaT,qbY,qcU,qda,qdl,qek]
  | 11 => [qag,qak,qaD,qcZ,qdh,qeq]
  | _ => [qal,qbW,qcY,qde,qdj]
private def s740 : Rows := qbw :: s741
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v740 : Solves s740 := peel qbw s741 (by decide) (by_colors _ c781 (by decide +kernel)) v741

private def c782 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qbW,qcY,qdc,qdk,qej]
  | 1 => [qag,qaw,qaJ,qbm,qbw,qcR,qdr,qep]
  | 2 => [qaa,qbM,qdp,qdI,qdM,qdV,qei]
  | 3 => [qay,qbz,qcV,qdf,qdl,qem]
  | 4 => [qdu,qdv,qdA,qdC,qdD,qdE,qdG,qdH,qdL,qdN,qdO,qdR,qdU,qdW,qdY,qec,qed,qef]
  | 5 => [qam,qbc,qcZ,qdg,qdm,qeg]
  | 6 => [qal,qan,qbO,qcU,qdh,qdn,qel]
  | 7 => [qaB,qaE,qaR,qcW,qda,qdF,qen]
  | 8 => [qaq,qbj,qcT,qdi,qeq]
  | 9 => [qaZ,qbu,qbF,qcS,qde,qdj]
  | 10 => [qct,qcX,qdb,qdo,qeh]
  | 11 => [qah,qaG,qaI,qcg,qdd,qdq,qeo]
  | _ => [qav,qaD,qaO,qbY,qds,qdt,qdw,qdK,qek]
private def s739 : Rows := qct :: s740
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v739 : Solves s739 := peel qct s740 (by decide) (by_colors _ c782 (by decide +kernel)) v740

private def c783 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qaE,qaW,qby,qcU,qdo,qep]
  | 1 => [qaT,qaU,qbr,qcs,qct,qcW,qdb,qdm,qeh]
  | 2 => [qay,qaZ,qbc,qdi,qdn,qeo]
  | 3 => [qaw,qaM,qba,qcS,qde,qeq]
  | 4 => [qbH,qcX,qdc,qdq,qef]
  | 5 => [qam,qaB,qaR,qcR,qdr,qdX]
  | 6 => [qak,qbF,qcY,qdg,qdk,qej]
  | 7 => [qaa,qai,qdh,qdp,qdV,qen]
  | 8 => [qaq,qbj,qcZ,qda,qdl,qeg]
  | 9 => [qaf,qaO,qbm,qbI,qdu,qdw,qdB,qdR,qek]
  | 10 => [qag,qck,qcl,qcT,qdf,qdH,qel]
  | 11 => [qci,qcV,qdd,qdj,qem]
  | _ => [qds,qdt,qdv,qdA,qdC,qdD,qdE,qdF,qdI,qdL,qdM,qdO,qdP,qdT,qdU,qdW,qeb,qee,qei]
private def s738 : Rows := qci :: s739
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v738 : Solves s738 := peel qci s739 (by decide) (by_colors _ c783 (by decide +kernel)) v739

private def c784 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaR,qby,qbI,qdc,qdo,qel]
  | 1 => [qag,qbF,qcW,qdg,qdj,qem]
  | 2 => [qay,qcS,qdh,qdr,qek]
  | 3 => [qam,qaM,qbz,qbJ,qbY,qdm,qeo]
  | 4 => [qaq,qav,qcY,qda,qdl,qen]
  | 5 => [qbM,qbO,qcg,qci,qcR,qdd,qdq,qej]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdA,qdB,qdE,qdF,qdG,qdH,qdI,qdK,qdN,qdO,qdP,qdU,qdW,qdX,qdY,qeb,qec,qed,qee]
  | 7 => [qaZ,qbW,qcV,qdb,qdC,qef]
  | 8 => [qaf,qck,qcX,qdf,qdk,qeh]
  | 9 => [qba,qbN,qcl,qcx,qcy,qcT,qde,qdp,qeg]
  | 10 => [qal,qan,qaI,qbH,qcU,qeq]
  | 11 => [qaa,qaG,qcZ,qdn,qep]
  | _ => [qak,qbt,qdi,qei]
private def s737 : Rows := qbt :: s738
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v737 : Solves s737 := peel qbt s738 (by decide) (by_colors _ c784 (by decide +kernel)) v738

private def c785 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaG,qaO,qbz,qds,qdN,qdR,qdY,qei]
  | 1 => [qaB,qaD,qby,qcU,qdh,qdo,qeh]
  | 2 => [qal,qay,qcT,qdi,qdq,qej]
  | 3 => [qbV,qcY,qdg,qdk,qef]
  | 4 => [qaZ,qba,qcZ,qdb,qdn,qel]
  | 5 => [qaM,qcl,qdp,qdI,qdK,qdL,qdM,qek]
  | 6 => [qbj,qcE,qcV,qdc,qdj,qeg]
  | 7 => [qag,qaw,qck,qcR,qdf,qeq]
  | 8 => [qak,qaR,qcX,qdr,qep]
  | 9 => [qaa,qbW,qcW,qde,qem]
  | 10 => [qdt,qdu,qdv,qdw,qdA,qdB,qdC,qdE,qdF,qdG,qdO,qdP,qdT,qdU,qdV,qdW,qdX,qed,qee]
  | 11 => [qav,qaI,qaT,qaU,qbY,qdd,qdl,qeo]
  | _ => [qbm,qbr,qbu,qcS,qda,qdm,qen]
private def s736 : Rows := qbV :: s737
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v736 : Solves s736 := peel qbV s737 (by decide) (by_colors _ c785 (by decide +kernel)) v737

private def c786 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qaJ,qbm,qcS,qda,qdr,qej]
  | 1 => [qbW,qbY,qcg,qcE,qcR,qdd,qdn,qeh]
  | 2 => [qay,qaO,qcW,qdi,qdk]
  | 3 => [qam,qbH,qbI,qcX,qdq,qep]
  | 4 => [qah,qaG,qbz,qdw,qdD,qdN,qdY,qem]
  | 5 => [qaa,qbj,qcU,qde,qdo,qen]
  | 6 => [qak,qck,qdu,qdv,qdF,qdI,qdK,qdL,qdM,qee,qei]
  | 7 => [qbh,qcZ,qdg,qdl,qef]
  | 8 => [qby,qbN,qcl,qdc,qdp,qeo]
  | 9 => [qds,qdt,qdA,qdB,qdE,qdH,qdO,qdP,qdR,qdV,qdW,qdX,qeb,qec,qed,qeg]
  | 10 => [qaf,qbM,qcT,qdh,qdm,qel]
  | 11 => [qaB,qaE,qcc,qcY,qdb,qdj,qek]
  | _ => [qav,qaM,qbF,qcV,qdf,qeq]
private def s735 : Rows := qbh :: s736
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v735 : Solves s735 := peel qbh s736 (by decide) (by_colors _ c786 (by decide +kernel)) v736

private def c787 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaZ,qbH,qbJ,qda,qdp,qeh]
  | 1 => [qag,qaM,qbF,qcX,qdo,qep]
  | 2 => [qal,qbW,qcU,qde,qdj,qem]
  | 3 => [qaL,qcT,qdi,qdq,qeg]
  | 4 => [qbz,qbY,qcV,qdh,qdl,qek]
  | 5 => [qds,qdt,qdu,qdC,qdE,qdG,qdI,qdK,qdL,qdR,qdV,qdW,qdX,qdY,qeb,qec,qed,qee,qei]
  | 6 => [qaa,qbj,qcE,qdf,qdn,qeo]
  | 7 => [qam,qby,qcY,qdb,qej]
  | 8 => [qck,qcl,qcs,qcx,qcS,qdc,qdm,qel]
  | 9 => [qaw,qaT,qbM,qbO,qcR,qeq]
  | 10 => [qaO,qaW,qbc,qbm,qcZ,qdd,qdk,qef]
  | 11 => [qah,qaR,qcW,qdg,qdr]
  | _ => [qav,qdv,qdw,qdA,qdD,qdH,qdO,qdP,qdT,qdU,qen]
private def s734 : Rows := qaL :: s735
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v734 : Solves s734 := peel qaL s735 (by decide) (by_colors _ c787 (by decide +kernel)) v735

private def c788 (i : Fin 13) : Rows := match i.val with
  | 0 => [qam,qaR,qcZ,qda,qdn]
  | 1 => [qak,qbz,qbJ,qcU,qdg,qdl,qem]
  | 2 => [qay,qbH,qcY,qdc,qdo,qeg]
  | 3 => [qcV,qdA,qdB,qdC,qdD,qdM,qdT,qeb,qei]
  | 4 => [qaq,qaw,qby,qcS,qdh,qeq]
  | 5 => [qaa,qai,qan,qcX,qdd,qdq,qen]
  | 6 => [qaf,qav,qbI,qds,qdv,qdw,qdK,qdO,qdR,qek]
  | 7 => [qag,qcO,qcT,qdj,qep]
  | 8 => [qah,qaE,qaW,qdf,qdk,qef]
  | 9 => [qaT,qaU,qbF,qdb,qdp,qeo]
  | 10 => [qaB,qaD,qaM,qcW,qdi,qdm,qeh]
  | 11 => [qdt,qdu,qdE,qdF,qdG,qdH,qdI,qdL,qdP,qdW,qdX,qdY,qej]
  | _ => [qal,qaO,qcR,qde,qdr,qel]
private def s733 : Rows := qcO :: s734
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v733 : Solves s733 := peel qcO s734 (by decide) (by_colors _ c788 (by decide +kernel)) v734

private def c789 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qay,qbz,qcY,qdo,qep]
  | 1 => [qaO,qcS,qdf,qdn,qef]
  | 2 => [qds,qdu,qdB,qdC,qdD,qdE,qdG,qdI,qdL,qdN,qdW,qdY,qec,qem]
  | 3 => [qaZ,qbF,qda,qdk,qel]
  | 4 => [qav,qdt,qdv,qdw,qdA,qdF,qdH,qdK,qdO,qdP,qdU,qen]
  | 5 => [qam,qan,qbc,qcZ,qde,qdp]
  | 6 => [qaq,qby,qcX,qdh,qdl,qeg]
  | 7 => [qaf,qal,qaI,qbO,qcT,qdq,qdR,qei]
  | 8 => [qag,qak,qba,qbN,qdc,qdm,qeo]
  | 9 => [qaG,qaJ,qaR,qcR,qdi,qdX,qej]
  | 10 => [qcM,qcW,qdd,qdj,qeh]
  | 11 => [qaw,qaM,qbM,qcV,qdb,qeq]
  | _ => [qaa,qai,qcU,qdg,qdr,qek]
private def s732 : Rows := qcM :: s733
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v732 : Solves s732 := peel qcM s733 (by decide) (by_colors _ c789 (by decide +kernel)) v733

theorem done15 : Solves s732 := v732

/- Template 16. Distinguished triples 246 147 036 345 012. -/
private def c812 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qbM,qbN,qcX,qde,qdl,qem]
  | 1 => [qam,qaV,qcU,qda,qdr,qel]
  | 2 => [qak,qbW,qbY,qcV,qdd,qdq,qeh]
  | 3 => [qaM,qbA,qbF,qcf,qcW,qdb,qeq]
  | 4 => [qay,qbo,qbz,qcT,qdf,qdH,qej]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdG,qdI,qdN,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 6 => [qaa,qaq,qdh,qdp,qdV,qen]
  | 7 => [qaZ,qbc,qby,qbI,qcS,qdg,qdK,qei]
  | 8 => [qaf,qaG,qaO,qaS,qcZ,qdk,qep]
  | 9 => [qav,qaQ,qbH,qdj,qek]
  | 10 => [qad,qbj,qbu,qcR,qdi,qdn,qeg]
  | 11 => [qal,qaI,qck,qcl,qdc,qdm,qeo]
  | _ => [qaE,qbC,qbE,qcY,qdo,qef]
private def s811 : Rows := [qaa,qac,qad,qaf,qak,qal,qam,qaq,qav,qay,qaE,qaG,qaI,qaM,qaO,qaQ,qaS,qaV,qaZ,qbc,qbj,qbo,qbu,qby,qbz,qbA,qbC,qbE,qbF,qbH,qbI,qbM,qbN,qbW,qbY,qcf,qck,qcl,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdI,qdK,qdN,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v811 : Solves s811 := (by_colors _ c812 (by decide +kernel))

private def c813 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qaZ,qbW,qbY,qda,qdn,qeo]
  | 1 => [qbH,qcf,qcU,qdh,qdk,qek]
  | 2 => [qac,qaE,qdi,qdq,qee,qef]
  | 3 => [qay,qbo,qcV,qdl,qen]
  | 4 => [qaG,qaV,qbA,qbF,qcR,qep]
  | 5 => [qck,qcl,qcS,qdd,qdo,qel]
  | 6 => [qaq,qaM,qbz,qcT,qdg,qeq]
  | 7 => [qaQ,qaS,qbM,qcX,qdb,qdj,qej]
  | 8 => [qaO,qcZ,qdf,qdp,qeg]
  | 9 => [qan,qcY,qde,qdr,qei]
  | 10 => [qav,qby,qbI,qcW,qdc,qdm,qem]
  | 11 => [qaf,qbj,qbu,qbC,qbE,qdB,qdV,qeh]
  | _ => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdE,qdI,qdK,qdN,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed]
private def s810 : Rows := qan :: s811
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v810 : Solves s810 := peel qan s811 (by decide) (by_colors _ c813 (by decide +kernel)) v811

private def c814 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaM,qbW,qcU,qdc,qdk,qek]
  | 1 => [qaV,qbM,qbN,qcT,qdp,qep]
  | 2 => [qay,qaO,qcS,qdf,qdn,qen]
  | 3 => [qaq,qav,qby,qdh,qdl,qeo]
  | 4 => [qac,qaE,qcf,qcY,qdo,qef]
  | 5 => [qak,qan,qcZ,qdg,qdq,qei]
  | 6 => [qad,qaG,qbu,qcR,qde,qdr,qeg]
  | 7 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdH,qdI,qdO,qdP,qdR,qdU,qdV,qdW,qdX,qdY,qeb,qec,qed]
  | 8 => [qaa,qbj,qcW,qdi,qdm,qej]
  | 9 => [qal,qcp,qcX,qda,qeq]
  | 10 => [qaf,qaI,qbA,qdG,qdK,qdN,qdZ,qem]
  | 11 => [qam,qbc,qbH,qbI,qdb,qel]
  | _ => [qaZ,qbz,qbY,qcV,qdd,qdj,qeh]
private def s809 : Rows := qcp :: s810
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v809 : Solves s809 := peel qcp s810 (by decide) (by_colors _ c814 (by decide +kernel)) v810

private def c815 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qaS,qcg,qde,qdj,qdB,qeg]
  | 1 => [qaE,qck,qcW,qdd,qdk,qef]
  | 2 => [qaQ,qbo,qbA,qdb,qdo,qeo]
  | 3 => [qac,qbH,qcY,qdc,qdp,qek]
  | 4 => [qad,qby,qbI,qds,qdu,qdI,qdK,qdX,qem]
  | 5 => [qdt,qdv,qdw,qdy,qdz,qdA,qdE,qdF,qdG,qdH,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdZ,qea,qeb,qee]
  | 6 => [qaa,qan,qcZ,qdh,qdn,qei]
  | 7 => [qam,qaV,qcR,qdg,qdm,qen]
  | 8 => [qaq,qaM,qcl,qcX,qdl,qep]
  | 9 => [qay,qaZ,qbc,qcS,qdi,qdY,qej]
  | 10 => [qal,qbj,qcU,qda,qdr,qeh]
  | 11 => [qak,qav,qbC,qbF,qcp,qcV,qeq]
  | _ => [qaf,qbz,qbE,qcT,qdf,qdq,qel]
private def s808 : Rows := qcg :: s809
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v808 : Solves s808 := peel qcg s809 (by decide) (by_colors _ c815 (by decide +kernel)) v809

private def c816 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaM,qbW,qbY,qcW,qdc,qdn,qei]
  | 1 => [qaq,qbj,qby,qdb,qdl,qeo]
  | 2 => [qam,qav,qaQ,qbH,qbI,qeq]
  | 3 => [qay,qbo,qcZ,qdf,qdk,qej]
  | 4 => [qaa,qan,qcV,qdh,qdp,qen]
  | 5 => [qal,qaI,qcR,qdd,qdr,qem]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdy,qdB,qdE,qdG,qdH,qdI,qdK,qdN,qdO,qdP,qdS,qdU,qdV,qdW,qdX,qea,qeb,qec,qed]
  | 7 => [qbC,qbE,qcY,qdg,qdo,qef]
  | 8 => [qaE,qbM,qbN,qcS,qdq,qep]
  | 9 => [qac,qcn,qcX,qde,qdj,qek]
  | 10 => [qaf,qaZ,qbu,qcT,qdi,qdm,qeg]
  | 11 => [qaG,qaV,qcg,qcU,qda,qeh]
  | _ => [qad,qak,qbz,qdz,qdA,qdF,qdY,qel]
private def s807 : Rows := qcn :: s808
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v807 : Solves s807 := peel qcn s808 (by decide) (by_colors _ c816 (by decide +kernel)) v808

private def c817 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaO,qbc,qcZ,qdd,qdk,qej]
  | 1 => [qaZ,qby,qbI,qcS,qdc,qdm,qel]
  | 2 => [qaa,qaq,qcX,qdh,qdV,qen]
  | 3 => [qad,qaV,qcW,qdi,qdp,qef]
  | 4 => [qaE,qbC,qcY,qdo,qep]
  | 5 => [qbA,qbF,qcf,qda,qdq,qdP,qek]
  | 6 => [qaf,qbO,qcU,qdg,qdl,qem]
  | 7 => [qam,qav,qaM,qcl,qdn,qdA,qei]
  | 8 => [qaG,qck,qcn,qcp,qdj,qeo]
  | 9 => [qay,qbo,qbH,qcT,qdf,qeg]
  | 10 => [qak,qaQ,qaS,qbW,qcV,qdb,qeq]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdB,qdE,qdF,qdH,qdI,qdK,qdN,qdO,qdR,qdS,qdU,qdW,qdX,qdZ,qea,qeb,qed,qee]
  | _ => [qac,qbj,qbu,qcR,qde,qdr,qeh]
private def s806 : Rows := qbO :: s807
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v806 : Solves s806 := peel qbO s807 (by decide) (by_colors _ c817 (by decide +kernel)) v807

private def c818 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qav,qcT,qdi,qdq,qef]
  | 1 => [qaO,qaS,qbz,qbO,qbY,qcV,qda,qeq]
  | 2 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdG,qdH,qdI,qdK,qdN,qdO,qdR,qdS,qdV,qdY,qdZ,qeb,qec,qed,qee]
  | 3 => [qbW,qcf,qcg,qcS,qdh,qdj,qei]
  | 4 => [qac,qbA,qcn,qcR,qdg,qek]
  | 5 => [qam,qbj,qbH,qbI,qdb,qdm,qeo]
  | 6 => [qaE,qba,qcU,qdr,qep]
  | 7 => [qad,qbM,qcX,qde,qdk,qem]
  | 8 => [qaf,qbC,qbE,qbF,qcp,qdo,qel]
  | 9 => [qay,qck,qcW,qdc,qdn,qeg]
  | 10 => [qaG,qaV,qcZ,qdW,qdX,qea,qeh]
  | 11 => [qaa,qaQ,qdf,qdp,qen]
  | _ => [qal,qaI,qby,qcY,qdd,qdl,qej]
private def s805 : Rows := qba :: s806
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v805 : Solves s805 := peel qba s806 (by decide) (by_colors _ c818 (by decide +kernel)) v806

private def c819 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaV,qbA,qbF,qdf,qdj,qeo]
  | 1 => [qac,qbM,qbN,qcY,qde,qdp,qeh]
  | 2 => [qaE,qaQ,qcZ,qda,qdo,qeg]
  | 3 => [qaf,qaZ,qbC,qbE,qcX,qeq]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdE,qdF,qdG,qdI,qdN,qdO,qdP,qdR,qdS,qdU,qdY,qdZ,qea,qec,qej]
  | 5 => [qay,qbH,qcT,qdb,qdq,qek]
  | 6 => [qaq,qcE,qcS,qdc,qef]
  | 7 => [qak,qan,qba,qdd,qdr,qel]
  | 8 => [qad,qal,qaI,qcR,qdi,qdn,qem]
  | 9 => [qaO,qaS,qby,qbI,qcW,qdg,qdk]
  | 10 => [qaM,qbz,qbO,qcU,qdl,qep]
  | 11 => [qam,qav,qbc,qdA,qdB,qdH,qdK,qdW,qdX,qeb,qei]
  | _ => [qaa,qaG,qcV,qdh,qdm,qen]
private def s804 : Rows := qcE :: s805
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v804 : Solves s804 := peel qcE s805 (by decide) (by_colors _ c819 (by decide +kernel)) v805

private def c820 (i : Fin 13) : Rows := match i.val with
  | 0 => [qck,qcl,qcp,qcE,qdf,qdk,qeo]
  | 1 => [qaq,qbW,qbY,qcR,qdq,qdP,qeh]
  | 2 => [qaZ,qba,qbz,qcT,qdg,qdm,qej]
  | 3 => [qbj,qbu,qbC,qbE,qds,qdv,qdA,qea,qef]
  | 4 => [qaa,qbH,qcU,qdh,qdo,qel]
  | 5 => [qad,qav,qaI,qaM,qdr,qep]
  | 6 => [qdt,qdu,qdw,qdy,qdz,qdB,qdE,qdF,qdG,qdI,qdN,qdO,qdR,qdS,qdU,qdV,qdW,qdX,qdY,qeb,qed,qee]
  | 7 => [qaG,qaV,qcZ,qda,qdl,qei]
  | 8 => [qal,qaE,qcY,qdd,qdj,qen]
  | 9 => [qac,qak,qcV,qdi,qdp,qem]
  | 10 => [qay,qbo,qbP,qcS,qde,qeq]
  | 11 => [qaf,qaO,qaS,qbI,qcX,qdb,qdK,qek]
  | _ => [qaQ,qby,qcW,qdc,qdn,qeg]
private def s803 : Rows := qbP :: s804
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v803 : Solves s803 := peel qbP s804 (by decide) (by_colors _ c820 (by decide +kernel)) v804

private def c821 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qaO,qaS,qbW,qcV,qdj,qep]
  | 1 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdH,qdI,qdK,qdN,qdO,qdP,qdR,qdS,qdU,qdV,qdW,qdX,qdZ,qea,qec,qed]
  | 2 => [qay,qbo,qbA,qdf,qdk,qdG,qej]
  | 3 => [qbM,qbN,qbP,qcg,qcS,qdh,qdn,qei]
  | 4 => [qaa,qaq,qcY,qeq]
  | 5 => [qak,qcu,qcU,qdg,qeh]
  | 6 => [qaG,qaI,qbu,qby,qdd,qdl,qeo]
  | 7 => [qac,qaZ,qbc,qcX,qda,qen]
  | 8 => [qam,qan,qcZ,qdp,qem]
  | 9 => [qaE,qaM,qba,qdi,qdm,qeg]
  | 10 => [qbj,qbC,qcT,qdb,qdo,qef]
  | 11 => [qad,qav,qbF,qcR,qde,qdq,qek]
  | _ => [qaf,qaQ,qcW,qdc,qdr,qel]
private def s802 : Rows := qcu :: s803
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v802 : Solves s802 := peel qcu s803 (by decide) (by_colors _ c821 (by decide +kernel)) v803

private def c822 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaM,qba,qbo,qbA,qds,qdP,qdZ,qeg]
  | 1 => [qad,qaV,qcX,qda,qdr,qek]
  | 2 => [qay,qbz,qcW,qdc,qdq,qej]
  | 3 => [qav,qaI,qbY,qcT,qdd,qdj,qem]
  | 4 => [qaa,qbT,qdh,qdp,qeo]
  | 5 => [qaO,qaS,qbW,qcS,qdf,qdn,qef]
  | 6 => [qaG,qck,qcl,qcn,qcV,qdb,qeq]
  | 7 => [qam,qan,qbj,qcE,qdA,qdV,qei]
  | 8 => [qak,qaQ,qcZ,qdg,qdk,qeh]
  | 9 => [qdt,qdu,qdv,qdw,qdy,qdz,qdB,qdE,qdF,qdG,qdH,qdI,qdK,qdN,qdO,qdR,qdS,qdU,qdW,qdX,qdY,qed,qee]
  | 10 => [qac,qaE,qby,qcY,qdo,qep]
  | 11 => [qaf,qal,qcU,qdi,qdl,qel]
  | _ => [qaZ,qbc,qbu,qcR,qde,qdm,qen]
private def s801 : Rows := qbT :: s802
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v801 : Solves s801 := peel qbT s802 (by decide) (by_colors _ c822 (by decide +kernel)) v802

private def c823 (i : Fin 13) : Rows := match i.val with
  | 0 => [qca,qcW,qdc,qdk,qem]
  | 1 => [qac,qak,qbA,qcY,qdg,qeq]
  | 2 => [qal,qaI,qaQ,qbO,qda,qdn,qeh]
  | 3 => [qaf,qav,qbM,qbP,qdh,qdm,qeo]
  | 4 => [qaq,qbj,qcS,qdi,qdl,qef]
  | 5 => [qaE,qaM,qbz,qcU,qek]
  | 6 => [qam,qck,qcu,qcX,qdj,qep]
  | 7 => [qaO,qaS,qcn,qcV,qdf,qdp,qeg]
  | 8 => [qds,qdt,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdN,qdO,qdP,qdR,qdS,qdV,qdW,qdY,qdZ,qeb,qec,qee]
  | 9 => [qaV,qcT,qdd,qdo,qen]
  | 10 => [qaZ,qba,qbc,qbH,qdu,qdI,qdK,qdU,qei]
  | 11 => [qad,qaG,qbu,qcR,qdb,qdr,qej]
  | _ => [qaa,qan,qcZ,qde,qdq,qel]
private def s800 : Rows := qca :: s801
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v800 : Solves s800 := peel qca s801 (by decide) (by_colors _ c823 (by decide +kernel)) v801

private def c824 (i : Fin 13) : Rows := match i.val with
  | 0 => [qak,qaQ,qaS,qcZ,qde,qdp,qeg]
  | 1 => [qds,qdt,qdu,qdv,qdy,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdI,qdK,qdN,qdW,qdX,qdY,qea,qeb,qed,qem]
  | 2 => [qaq,qaO,qbW,qcS,qda,qeq]
  | 3 => [qad,qal,qbH,qbI,qcY,qdg,qdV]
  | 4 => [qav,qaI,qbA,qdw,qdO,qdP,qdS,qdZ,qej]
  | 5 => [qcx,qcR,qdc,qdm,qel]
  | 6 => [qay,qbo,qcW,qdi,qdk,qeh]
  | 7 => [qaE,qcf,qcU,qdb,qdj,qek]
  | 8 => [qaV,qby,qca,qcT,qdo,qep]
  | 9 => [qaa,qan,qbj,qcV,qdr,qei]
  | 10 => [qam,qaM,qbz,qbY,qdd,qdn,qeo]
  | 11 => [qac,qaf,qaG,qdh,qdl,qdR,qen]
  | _ => [qbC,qbE,qbF,qcX,qdf,qdq,qef]
private def s799 : Rows := qcx :: s800
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v799 : Solves s799 := peel qcx s800 (by decide) (by_colors _ c824 (by decide +kernel)) v800

private def c825 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdG,qdH,qdI,qdK,qdN,qdO,qdP,qdR,qdU,qdV,qdW,qea,qeb,qec,qed,qee]
  | 1 => [qaG,qaI,qcg,qdh,qdm,qdS,qej]
  | 2 => [qbj,qbM,qbT,qdl,qeo]
  | 3 => [qaZ,qba,qbc,qbu,qcU,qdb,qdn,qen]
  | 4 => [qac,qaM,qcZ,qdg,qdo,qeh]
  | 5 => [qbB,qcX,qdf,qdq,qei]
  | 6 => [qaf,qck,qcx,qcE,qcT,qdd,qeg]
  | 7 => [qam,qay,qbo,qbH,qcS,qep]
  | 8 => [qal,qaO,qaS,qcV,qda,qdr,qel]
  | 9 => [qaE,qaQ,qcp,qcW,qdk,qef]
  | 10 => [qad,qak,qbW,qcY,qde,qeq]
  | 11 => [qaV,qbC,qcR,qdc,qdp,qek]
  | _ => [qaq,qav,qdi,qdj,qem]
private def s798 : Rows := qbB :: s799
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v798 : Solves s798 := peel qbB s799 (by decide) (by_colors _ c825 (by decide +kernel)) v799

private def c826 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbj,qbC,qcT,qdf,qdj,qej]
  | 1 => [qbh,qcR,qdc,qdp,qen]
  | 2 => [qaE,qaM,qdi,qdo,qeg]
  | 3 => [qam,qck,qcl,qcE,qcV,qdk,qep]
  | 4 => [qbA,qbF,qcf,qcn,qcS,qda,qek]
  | 5 => [qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdE,qdF,qdH,qdI,qdK,qdO,qdP,qdR,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 6 => [qad,qaf,qaG,qbz,qds,qdN,qem]
  | 7 => [qby,qbB,qbI,qbN,qcX,qdq,qdV,qei]
  | 8 => [qbW,qbY,qca,qcg,qdh,qdl,qeo]
  | 9 => [qaa,qcU,qde,qdr,qel]
  | 10 => [qay,qbM,qbP,qcY,qdb,qeq]
  | 11 => [qaO,qbH,qcW,qdg,qdm,qef]
  | _ => [qak,qav,qcZ,qdd,qdn,qeh]
private def s797 : Rows := qbh :: s798
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v797 : Solves s797 := peel qbh s798 (by decide) (by_colors _ c826 (by decide +kernel)) v798

private def c827 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qbY,qcY,qdf,qdj,qej]
  | 1 => [qay,qbH,qdo,qdE,qdU,qeg]
  | 2 => [qaa,qan,qbj,qcV,qdr,qep]
  | 3 => [qac,qaZ,qba,qcX,qdi,qdn,qeh]
  | 4 => [qam,qbz,qcR,qdg,qdq,qei]
  | 5 => [qds,qdt,qdw,qdA,qdB,qdF,qdG,qdH,qdI,qdK,qdO,qdP,qdV,qdW,qdX,qdY,qeb,qec,qed]
  | 6 => [qcr,qcW,qdb,qdp,qef]
  | 7 => [qak,qaE,qbN,qcS,qdh,qeq]
  | 8 => [qaV,qbW,qcU,qda,qdl,qek]
  | 9 => [qaM,qbM,qbO,qcg,qde,qdm,qeo]
  | 10 => [qaf,qaG,qbu,qdu,qdv,qdy,qdN,qen]
  | 11 => [qaq,qcZ,qdc,qdk,qel]
  | _ => [qal,qaI,qby,qbI,qcT,qdd,qem]
private def s796 : Rows := qcr :: s797
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v796 : Solves s796 := peel qcr s797 (by decide) (by_colors _ c827 (by decide +kernel)) v797

private def c828 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbj,qbo,qdi,qdl,qdZ,qek]
  | 1 => [qaZ,qba,qbc,qcZ,qdd,qdk,qej]
  | 2 => [qds,qdt,qdu,qdw,qdy,qdA,qdB,qdE,qdF,qdI,qdP,qdS,qdW,qdX,qea,qeb,qee,qeh]
  | 3 => [qaE,qaM,qcl,qdb,qdm,qeo]
  | 4 => [qaa,qaq,qcX,qdh,qdr]
  | 5 => [qaQ,qby,qbI,qcT,qdv,qdH,qel]
  | 6 => [qaV,qbA,qcR,qdg,qdo,qei]
  | 7 => [qaO,qbC,qcr,qcV,qdf,qdj,qeg]
  | 8 => [qam,qay,qck,qcS,qdn,qep]
  | 9 => [qak,qbH,qcU,qdc,qdz,qem]
  | 10 => [qaS,qbF,qcn,qcp,qcW,qde,qdp,qef]
  | 11 => [qac,qaf,qdq,qdO,qdR,qdU,qdV,qen]
  | _ => [qad,qci,qcY,qda,qeq]
private def s795 : Rows := qci :: s796
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v795 : Solves s795 := peel qci s796 (by decide) (by_colors _ c828 (by decide +kernel)) v796

private def c829 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaM,qbz,qbE,qcX,qde,qdo,qeh]
  | 1 => [qaO,qbH,qbI,qcU,qdf,qdp,qeg]
  | 2 => [qaV,qby,qcT,qdm,qep]
  | 3 => [qak,qav,qcY,qdi,qdn,qei]
  | 4 => [qdt,qdv,qdw,qdy,qdz,qdB,qdE,qdF,qdI,qdK,qdO,qdP,qdR,qdS,qdX,qdY,qdZ,qeb]
  | 5 => [qbA,qbB,qcV,qdd,qdq,qel]
  | 6 => [qaq,qcS,qda,qdl,qen]
  | 7 => [qal,qbC,qdA,qdG,qea,qef]
  | 8 => [qac,qaE,qcZ,qdh,qdj,qek]
  | 9 => [qcO,qcR,qdc,qdk,qej]
  | 10 => [qaa,qan,qaQ,qdg,qdr,qeo]
  | 11 => [qam,qay,qds,qdu,qdH,qdW,qem]
  | _ => [qad,qaf,qaS,qbF,qcW,qdb,qeq]
private def s794 : Rows := qcO :: s795
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v794 : Solves s794 := peel qcO s795 (by decide) (by_colors _ c829 (by decide +kernel)) v795

private def c830 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcA,qcV,qdd,qdj,qeg]
  | 1 => [qaf,qbC,qbE,qcX,qdc,qdq,qek]
  | 2 => [qac,qbj,qcR,qdi,qdX,qej]
  | 3 => [qaE,qaQ,qcW,qdb,qdr,qef]
  | 4 => [qaa,qbW,qcU,qde,qdo,qem]
  | 5 => [qal,qay,qbo,qca,qdn,qep]
  | 6 => [qby,qcS,qdf,qdm,qel]
  | 7 => [qav,qaI,qbI,qds,qdw,qdB,qdO,qeb,qeh]
  | 8 => [qak,qaV,qcZ,qdg,qeq]
  | 9 => [qaq,qaM,qcT,qdp,qen]
  | 10 => [qad,qaG,qbH,qdh,qdk,qeo]
  | 11 => [qdt,qdu,qdv,qdy,qdz,qdA,qdE,qdF,qdG,qdI,qdK,qdN,qdP,qdS,qdV,qdW,qdY,qea,qed]
  | _ => [qbz,qbY,qcY,qda,qdl,qei]
private def s793 : Rows := qcA :: s794
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v793 : Solves s793 := peel qcA s794 (by decide) (by_colors _ c830 (by decide +kernel)) v794

private def c831 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qcy,qcS,qdp,qep]
  | 1 => [qav,qaI,qbH,qcT,qdh,qdm,qef]
  | 2 => [qaV,qcU,qdf,qdl,qen]
  | 3 => [qaQ,qaS,qcR,qdi,qdk,qel]
  | 4 => [qam,qbz,qbE,qcX,qda,qeq]
  | 5 => [qaq,qbW,qcY,qdb,qeh]
  | 6 => [qds,qdt,qdu,qdw,qdy,qdz,qdG,qdI,qdN,qdO,qdS,qdV,qdW,qdZ,qea,qeb]
  | 7 => [qaf,qbY,qdv,qdE,qdH,qdK,qdR,qdY,qed,qei]
  | 8 => [qal,qaE,qcf,qdd,qdj,qeo]
  | 9 => [qay,qaO,qcZ,qde,qdo,qeg]
  | 10 => [qaG,qbA,qbF,qdn,qdA,qdB,qem]
  | 11 => [qac,qbj,qcV,qdc,qdr,qek]
  | _ => [qaa,qbC,qcW,qdg,qdq,qej]
private def s792 : Rows := qcy :: s793
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v792 : Solves s792 := peel qcy s793 (by decide) (by_colors _ c831 (by decide +kernel)) v793

private def c832 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaE,qbz,qcR,qdd,qdq,qek]
  | 1 => [qaV,qcU,qda,qdo,qeh]
  | 2 => [qac,qbM,qcY,qdc,qdj]
  | 3 => [qcJ,qdf,qdk,qeo]
  | 4 => [qak,qbA,qds,qdu,qdy,qdI,qdK,qdO,qej]
  | 5 => [qad,qaG,qaI,qdi,qdn,qeb,qem]
  | 6 => [qdt,qdv,qdw,qdz,qdA,qdB,qdG,qdR,qdW,qdY,qdZ,qec,qel]
  | 7 => [qbH,qcW,qdE,qdF,qdH,qdN,qdU,qeg]
  | 8 => [qaa,qan,qcX,qdh,qdm,qen]
  | 9 => [qaq,qaO,qcS,qdr,qep]
  | 10 => [qaf,qal,qbO,qcT,qdg,qeq]
  | 11 => [qav,qaZ,qcZ,qde,qdl,qef]
  | _ => [qam,qbc,qbP,qcV,qdb,qdp,qei]
private def s791 : Rows := qcJ :: s792
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v791 : Solves s791 := peel qcJ s792 (by decide) (by_colors _ c832 (by decide +kernel)) v792

private def c833 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaV,qcU,qdg,qdl,qek]
  | 1 => [qck,qcp,qcE,qcR,qdc,qdo,qej]
  | 2 => [qds,qdv,qdw,qdz,qdA,qdI,qdK,qdN,qdO,qdP,qdR,qdU,qdV,qed,qee]
  | 3 => [qay,qbo,qbH,qdf,qdk,qeo]
  | 4 => [qbj,qbu,qbC,qcT,qda,qdn,qeg]
  | 5 => [qaq,qaO,qcZ,qdb,qdp,qef]
  | 6 => [qaf,qaG,qdy,qdB,qdW,qea,qem]
  | 7 => [qad,qaM,qbW,qcS,qde,qeq]
  | 8 => [qac,qaE,qcW,qdh,qdj,qen]
  | 9 => [qbQ,qcY,qdm,qep]
  | 10 => [qaQ,qaS,qdt,qdu,qdE,qdS,qeb,qel]
  | 11 => [qav,qaZ,qcV,qdd,qdr,qeh]
  | _ => [qcX,qdi,qdq,qei]
private def s790 : Rows := qbQ :: s791
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v790 : Solves s790 := peel qbQ s791 (by decide) (by_colors _ c833 (by decide +kernel)) v791

theorem done16 : Solves s790 := v790

/- Template 17. Distinguished triples 256 146 036 345 012. -/
private def c862 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 1 => [qal,qaM,qbA,qbK,qcX,qei]
  | 2 => [qaf,qaN,qaR,qbb,qcT,qen]
  | 3 => [qaT,qaU,qaW,qbM,qbO,qdd,qdp,qeo]
  | 4 => [qac,qah,qck,qcE,qcW,qdj,qep]
  | 5 => [qaZ,qba,qbC,qbE,qbF,qcV,qdg,qeq]
  | 6 => [qad,qak,qcS,qdi,qdq,qej]
  | 7 => [qaJ,qbz,qcU,qda,qdn,qem]
  | 8 => [qaQ,qby,qbI,qbN,qdb,qdl,qel]
  | 9 => [qaD,qaO,qaS,qdf,qdr,qef]
  | 10 => [qaq,qbW,qcR,qdh,qdk,qeh]
  | 11 => [qay,qbH,qcY,qdc,qdo,qeg]
  | _ => [qaa,qbj,qcZ,qde,qdm,qek]
private def s861 : Rows := [qaa,qac,qad,qaf,qah,qak,qal,qaq,qay,qaD,qaJ,qaM,qaN,qaO,qaQ,qaR,qaS,qaT,qaU,qaW,qaZ,qba,qbb,qbj,qby,qbz,qbA,qbC,qbE,qbF,qbH,qbI,qbK,qbM,qbN,qbO,qbW,qck,qcE,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v861 : Solves s861 := (by_colors _ c862 (by decide +kernel))

private def c863 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qbz,qcR,qdc,qdp,qem]
  | 1 => [qak,qaQ,qcT,qdb,qdr,qej]
  | 2 => [qaa,qaT,qbW,qcU,qdo,qep]
  | 3 => [qay,qbA,qcV,qdh,qdk,qek]
  | 4 => [qaf,qbj,qbE,qds,qdy,qdB,qdY,qea,qeh]
  | 5 => [qad,qal,qaS,qcZ,qde,qel]
  | 6 => [qaD,qcx,qda,qdl,qei]
  | 7 => [qdt,qdu,qdv,qdw,qdz,qdA,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdQ,qdR,qdS,qdT,qdV,qdW,qdX,qdZ,qeb,qed]
  | 8 => [qaM,qaU,qbC,qbF,qcW,qdg,qeq]
  | 9 => [qaO,qaW,qcS,qdi,qdm,qef]
  | 10 => [qaJ,qaN,qaR,qby,qdn,qeo]
  | 11 => [qac,qah,qcY,qdf,qdj,qen]
  | _ => [qbH,qbI,qbK,qcX,qdd,qdq,qeg]
private def s860 : Rows := qcx :: s861
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v860 : Solves s860 := peel qcx s861 (by decide) (by_colors _ c863 (by decide +kernel)) v861

private def c864 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qah,qby,qbN,qcY,qdg,qeq]
  | 1 => [qce,qcT,qdh,qdo,qei]
  | 2 => [qay,qaN,qbM,qdc,qej]
  | 3 => [qak,qaO,qaS,qaW,qdb,qdr,qeo]
  | 4 => [qbj,qdu,qdv,qdz,qdA,qdB,qdD,qdV,qdX,qea,qek]
  | 5 => [qaf,qbC,qbF,qcS,qdf,qdp,qem]
  | 6 => [qaq,qbA,qcX,qda,qdq,qeg]
  | 7 => [qad,qaM,qaU,qba,qcZ,qdk,qep]
  | 8 => [qaa,qck,qcW,qdd,qdn,qel]
  | 9 => [qaJ,qaQ,qaR,qcV,qdj,qen]
  | 10 => [qaZ,qbb,qcx,qcR,qde,qdm,qeh]
  | 11 => [qds,qdt,qdw,qdy,qdE,qdF,qdG,qdI,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdW,qdZ,qec,qee]
  | _ => [qal,qaT,qcU,qdi,qdl,qef]
private def s859 : Rows := qce :: s860
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v859 : Solves s859 := peel qce s860 (by decide) (by_colors _ c864 (by decide +kernel)) v860

private def c865 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaJ,qbC,qcS,qda,qdn,qem]
  | 1 => [qac,qak,qaT,qcT,qdi,qeq]
  | 2 => [qck,qcx,qcR,qde,qdm,qeg]
  | 3 => [qaa,qaZ,qcZ,qdd,qdp,qej]
  | 4 => [qah,qaW,qbz,qbE,qcW,qdE,qdF,qel]
  | 5 => [qbo,qbM,qbO,qcV,qdl,qep]
  | 6 => [qaf,qal,qbb,qdr,qdW,qea,qed,qeh]
  | 7 => [qbH,qbK,qce,qcU,qdf,qdq,qef]
  | 8 => [qaq,qaN,qcX,qdc,qdj,qen]
  | 9 => [qaD,qbA,qbF,qdh,qdo,qeo]
  | 10 => [qaO,qby,qbI,qbN,qdg,qdk,qei]
  | 11 => [qad,qbW,qcY,qdb,qdQ,qek]
  | _ => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdG,qdI,qdO,qdR,qdT,qdU,qdX,qdY,qdZ,qeb,qec,qee]
private def s858 : Rows := qbo :: s859
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v858 : Solves s858 := peel qbo s859 (by decide) (by_colors _ c865 (by decide +kernel)) v859

private def c866 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbM,qbN,qbO,qcT,qdh,qdn,qei]
  | 1 => [qaa,qaZ,qcU,qdi,qeq]
  | 2 => [qaD,qbA,qcY,qdd,qdj,qek]
  | 3 => [qaJ,qbz,qbE,qde,qdq,qef]
  | 4 => [qaN,qbb,qby,qcX,qdc,qdm,qej]
  | 5 => [qdt,qdu,qdv,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdI,qdO,qdP,qdQ,qdS,qdU,qdV,qdX,qdY,qdZ,qec,qed]
  | 6 => [qaf,qal,qaO,qds,qdw,qdG,qdR,qdW,qea,qel]
  | 7 => [qaq,qbj,qcS,qda,qdl,qen]
  | 8 => [qak,qaQ,qaR,qaS,qbW,qcV,qep]
  | 9 => [qac,qah,qaM,qba,qdg,qdr,qeo]
  | 10 => [qad,qcs,qcR,qdf,qdp,qeg]
  | 11 => [qbC,qbF,qcW,qdk,qem]
  | _ => [qay,qbo,qcZ,qdb,qdo,qeh]
private def s857 : Rows := qcs :: s858
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v857 : Solves s857 := peel qcs s858 (by decide) (by_colors _ c866 (by decide +kernel)) v858

private def c867 (i : Fin 13) : Rows := match i.val with
  | 0 => [qad,qal,qbW,qcY,qde,qeq]
  | 1 => [qak,qaT,qcs,qcU,qdg,qdl,qeg]
  | 2 => [qaD,qbM,qds,qdt,qdv,qdw,qdz,qec,qem]
  | 3 => [qdu,qdy,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qea,qeb,qed,qee]
  | 4 => [qay,qaO,qaW,qcS,qdf,qen]
  | 5 => [qaq,qck,qcE,qda,qdk,qeo]
  | 6 => [qaZ,qbb,qcx,qcT,qdd,qdj,qej]
  | 7 => [qaf,qbC,qcW,qdc,qdq,qel]
  | 8 => [qaJ,qaN,qcV,qdi,qdm,qef]
  | 9 => [qbB,qcX,qdh,qdn,qei]
  | 10 => [qaQ,qaR,qaS,qbo,qbH,qdo,qep]
  | 11 => [qac,qah,qbj,qcR,qdr,qek]
  | _ => [qaM,qaU,qba,qcZ,qdb,qdp,qeh]
private def s856 : Rows := qbB :: s857
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v856 : Solves s856 := peel qbB s857 (by decide) (by_colors _ c867 (by decide +kernel)) v857

private def c868 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qay,qbM,qcS,qdh,qeq]
  | 1 => [qby,qbB,qbN,qcX,qdd,qdn,qem]
  | 2 => [qaD,qaQ,qcT,qdf,qdj,qen]
  | 3 => [qac,qak,qaR,qdc,qdr,qej]
  | 4 => [qal,qaT,qbC,qda,qeo]
  | 5 => [qbH,qbI,qbK,qcs,qcW,qdb,qdm,qel]
  | 6 => [qbz,qbE,qbO,qce,qcY,qdl,qef]
  | 7 => [qaN,qbA,qbF,qcR,qde,qdp,qek]
  | 8 => [qaa,qaq,qcZ,qdq,qep]
  | 9 => [qaf,qck,qcU,qdg,qdo,qeh]
  | 10 => [qad,qaM,qaU,qbW,qds,qdz,qdE,qdP,qed,qeg]
  | 11 => [qdt,qdu,qdv,qdw,qdy,qdA,qdB,qdD,qdF,qdG,qdI,qdO,qdQ,qdS,qdT,qdW,qdX,qdY,qdZ,qea,qeb,qec,qee]
  | _ => [qbw,qcV,qdi,qdk,qei]
private def s855 : Rows := qbw :: s856
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v855 : Solves s855 := peel qbw s856 (by decide) (by_colors _ c868 (by decide +kernel)) v856

private def c869 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qcp,qde,qdj,qeh]
  | 1 => [qaM,qbH,qbK,qcU,qdf,qdp,qeg]
  | 2 => [qad,qaf,qbj,qcW,qdk,qdG,qen]
  | 3 => [qaD,qaZ,qcZ,qda,qdl,qei]
  | 4 => [qak,qba,qbA,qcV,qdb,qdm,qel]
  | 5 => [qaT,qaU,qaW,qcS,qdd,qdr,qek]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdI,qdO,qdP,qdQ,qdR,qdU,qdV,qdW,qdX,qdY,qeb,qec,qed]
  | 7 => [qbW,qce,qcR,qdc,qdo,qem]
  | 8 => [qaJ,qbz,qdh,qdn,qdT,qef]
  | 9 => [qaa,qaq,qbB,qcX,qdq,qep]
  | 10 => [qay,qaN,qbb,qcT,qdi,qdZ,qej]
  | 11 => [qah,qbM,qbN,qbO,qcY,qdg,qeq]
  | _ => [qac,qaO,qbw,qby,qbI,qeo]
private def s854 : Rows := qcp :: s855
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v854 : Solves s854 := peel qcp s855 (by decide) (by_colors _ c869 (by decide +kernel)) v855

private def c870 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdF,qdG,qdI,qdO,qdP,qdQ,qdR,qdS,qdU,qdV,qdW,qdY,qea,qeb,qee]
  | 1 => [qak,qaD,qck,qcU,qdl,qep]
  | 2 => [qcj,qcS,qde,qdm,qem]
  | 3 => [qaq,qaO,qcR,qdi,qdX,qeg]
  | 4 => [qah,qal,qbj,qdd,qdj,qen]
  | 5 => [qay,qbz,qcT,qdh,qdo,qej]
  | 6 => [qaa,qbH,qcW,qdg,qdq,qei]
  | 7 => [qaZ,qbC,qbE,qcV,qdp,qef]
  | 8 => [qac,qaT,qaU,qaW,qcs,qdy,qdE,qdT,qel]
  | 9 => [qaf,qaQ,qaS,qcp,qdf,qdk,qeo]
  | 10 => [qaN,qaR,qbb,qby,qbI,qcX,qdc,qeq]
  | 11 => [qaM,qba,qbo,qcZ,qdb,qdn,qeh]
  | _ => [qad,qcY,qda,qdr,qek]
private def s853 : Rows := qcj :: s854
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v853 : Solves s853 := peel qcj s854 (by decide) (by_colors _ c870 (by decide +kernel)) v854

private def c871 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbz,qbB,qcU,qdh,qdo,qej]
  | 1 => [qaJ,qaM,qcV,qdd,qen]
  | 2 => [qck,qcp,qcx,qcR,qdg,qdk,qeh]
  | 3 => [qad,qaS,qbH,qcW,qdb,qdj,qel]
  | 4 => [qal,qay,qaO,qcZ,qdn,qep]
  | 5 => [qaQ,qbM,qbN,qbO,qde,qdl,qeo]
  | 6 => [qbA,qbK,qcj,qcY,qda,qdm,qeg]
  | 7 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdR,qdS,qdU,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee]
  | 8 => [qac,qah,qak,qba,qbW,qeq]
  | 9 => [qaf,qbC,qbE,qbF,qdq,qek]
  | 10 => [qaZ,qby,qbI,qcS,qdc,qdp,qei]
  | 11 => [qaa,qaq,qcX,qdi,qem]
  | _ => [qbs,qcT,qdf,qdr,qef]
private def s852 : Rows := qbs :: s853
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v852 : Solves s852 := peel qbs s853 (by decide) (by_colors _ c871 (by decide +kernel)) v853

private def c872 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qck,qcs,qcx,qcX,qdl,qef]
  | 1 => [qal,qca,qdc,qdn,qem]
  | 2 => [qah,qaN,qaR,qbb,qbK,qdg,qdj,qeo]
  | 3 => [qaZ,qba,qbw,qcV,qdd,qdr,qeg]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdP,qdQ,qdR,qdS,qdT,qdU,qdW,qdY,qdZ,qeb,qec,qee]
  | 5 => [qaq,qaM,qbA,qdb,qeq]
  | 6 => [qaT,qaU,qaW,qcS,qdi,qdm,qek]
  | 7 => [qaO,qaS,qbz,qcW,qda,qdp,qej]
  | 8 => [qad,qak,qbj,qbs,qcZ,qep]
  | 9 => [qaa,qbH,qcU,qdh,qdo,qel]
  | 10 => [qaD,qcT,qdf,qdq,qei]
  | 11 => [qaJ,qaQ,qcR,qde,qdk,qen]
  | _ => [qaf,qbM,qbO,qcY,qdO,qdV,qeh]
private def s851 : Rows := qca :: s852
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v851 : Solves s851 := peel qca s852 (by decide) (by_colors _ c872 (by decide +kernel)) v852

private def c875 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qbW,qcj,qcS,qdd,qdq]
  | 1 => [qal,qck,qcp,qcs,qcE,qcT,qda,qeq]
  | 2 => [qac,qah,qaZ,qcZ,qdX,qel]
  | 3 => [qaD,qby,qcY,qdc,qdo,qei]
  | 4 => [qbH,qbI,qbK,qce,qdh,qdm,qek]
  | 5 => [qaq,qaP,qdg,qdr,qeo]
  | 6 => [qad,qdt,qdu,qdz,qdA,qdB,qdF,qdU,qen]
  | 7 => [qds,qdv,qdw,qdy,qdD,qdE,qdG,qdI,qdO,qdS,qdT,qdV,qdW,qdY,qdZ,qea,qeb,qec,qed,qee,qef]
  | 8 => [qaJ,qaQ,qcV,qdi,qdj,qeg]
  | 9 => [qak,qaT,qbz,qbE,qcX,qdl,qep]
  | 10 => [qbM,qbN,qbO,qcx,qcU,qde,qdp,qeh]
  | 11 => [qay,qbA,qcW,qdb,qdn,qem]
  | _ => [qbj,qbC,qbF,qcR,qdf,qdk,qej]
private def s874 : Rows := [qac,qad,qaf,qah,qak,qal,qaq,qay,qaD,qaJ,qaP,qaQ,qaT,qaZ,qbj,qby,qbz,qbA,qbC,qbE,qbF,qbH,qbI,qbK,qbM,qbN,qbO,qbW,qce,qcj,qck,qcp,qcs,qcx,qcE,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qed,qee,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v874 : Solves s874 := (by_colors _ c875 (by decide +kernel))

private def c876 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaQ,qcT,qdg,qdr,qeg]
  | 1 => [qaf,qbz,qcX,qdh,qeq]
  | 2 => [qbM,qbO,qcY,qda,qdn,qeh]
  | 3 => [qal,qbH,qbK,qdG,qdO,qdV,qeb,qei]
  | 4 => [qaq,qck,qcS,qdc,qdj,qel]
  | 5 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdE,qdF,qdI,qdS,qdT,qdU,qec,qee]
  | 6 => [qaP,qcV,qdf,qdm,qen]
  | 7 => [qad,qaT,qcs,qdb,qdo,qeo]
  | 8 => [qac,qah,qaZ,qcx,qcR,qdp,qep]
  | 9 => [qaJ,qcU,qdi,qdk,qem]
  | 10 => [qak,qbj,qcZ,qdW,qdY,qdZ,qej]
  | 11 => [qaD,qbA,qcW,qdd,qdq,qef]
  | _ => [qca,qde,qdl,qdD,qek]
private def s873 : Rows := qca :: s874
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v873 : Solves s873 := peel qca s874 (by decide) (by_colors _ c876 (by decide +kernel)) v874

private def s850 : Rows := qaP :: s851
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v850 : Solves s850 := peel qaP s851 (by decide) (redraw _ _ v873 (by decide +kernel)) v851

private def c877 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbj,qbz,qbE,qcW,qda,qdl,qej]
  | 1 => [qah,qak,qaQ,qaR,qcX,qen]
  | 2 => [qaD,qbs,qce,qcR,qdc,qdo,qei]
  | 3 => [qaM,qaU,qba,qbo,qcZ,qdb,qeq]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdQ,qdU,qdV,qdW,qdX,qdY,qec,qed]
  | 5 => [qad,qbM,qbN,qbO,qde,qdq,qdT,qel]
  | 6 => [qal,qbH,qcU,qdg,qdj,qem]
  | 7 => [qaJ,qby,qbI,qcY,qdm,qdS,qeg]
  | 8 => [qaq,qbW,qcT,qdh,qdk,qef]
  | 9 => [qay,qaN,qbb,qcV,qdi,qeb,qeh]
  | 10 => [qac,qaf,qcn,qdf,qdp,qeo]
  | 11 => [qaZ,qbC,qca,qcS,qdn,qep]
  | _ => [qaa,qaT,qdd,qdr,qea,qek]
private def s849 : Rows := qcn :: s850
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v849 : Solves s849 := peel qcn s850 (by decide) (by_colors _ c877 (by decide +kernel)) v850

private def c878 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qaJ,qcR,qdi,qdn,qem]
  | 1 => [qaT,qbs,qbA,qcW,qda,qei]
  | 2 => [qah,qbj,qcE,qcU,qdb,qdo,qef]
  | 3 => [qaa,qbT,qcX,qdh,qeq]
  | 4 => [qad,qaf,qal,qdg,qdq,qen]
  | 5 => [qak,qaD,qck,qdc,qdm,qeo]
  | 6 => [qaM,qaU,qbo,qcZ,qdf,qdl,qeg]
  | 7 => [qaN,qaP,qaR,qbb,qde,qdr,qel]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdP,qdQ,qdR,qdS,qdV,qdW,qdX,qdY,qdZ,qed,qee]
  | 9 => [qaZ,qba,qbW,qcT,qdd,qdk,qej]
  | 10 => [qaO,qaS,qaW,qbw,qcn,qcS,qdj,qep]
  | 11 => [qaQ,qby,qbB,qcV,qdp,qek]
  | _ => [qay,qbz,qcY,qdO,qdT,qdU,qeh]
private def s848 : Rows := qbT :: s849
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v848 : Solves s848 := peel qbT s849 (by decide) (by_colors _ c878 (by decide +kernel)) v849

private def c881 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdZ,qea,qeb,qec,qed]
  | 1 => [qaJ,qcj,qcV,qdd,qdj,qem]
  | 2 => [qaD,qaQ,qcT,qdf,qdr,qef]
  | 3 => [qaq,qbW,qcY,qda,qdk,qeh]
  | 4 => [qak,qcm,qcX,qde,qdl,qei]
  | 5 => [qac,qaf,qbA,qdh,qdo,qel]
  | 6 => [qaM,qaU,qbC,qbF,qcW,qeg]
  | 7 => [qaa,qaT,qbM,qcU,qdg,qeq]
  | 8 => [qay,qbo,qcZ,qdc,qdn,qek]
  | 9 => [qaO,qaS,qaW,qbw,qcR,qdb,qen]
  | 10 => [qah,qby,qbN,qca,qcS,qdq,qep]
  | 11 => [qad,qaZ,qba,qdi,qdp,qej]
  | _ => [qal,qbj,qbH,qbI,qbK,qdm,qeo]
private def s880 : Rows := [qaa,qac,qad,qaf,qah,qak,qal,qaq,qay,qaD,qaJ,qaM,qaO,qaQ,qaS,qaT,qaU,qaW,qaZ,qba,qbj,qbo,qbw,qby,qbA,qbC,qbF,qbH,qbI,qbK,qbM,qbN,qbW,qca,qcj,qcm,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdZ,qea,qeb,qec,qed,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v880 : Solves s880 := (by_colors _ c881 (by decide +kernel))

private def c882 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qal,qay,qbo,qdi,qeq]
  | 1 => [qad,qak,qaS,qcX,qdn,qep]
  | 2 => [qaD,qbA,qdh,qdj,qeo]
  | 3 => [qaO,qaW,qcS,qda,qdo,qel]
  | 4 => [qaf,qcm,qcT,qdf,qdp,qei]
  | 5 => [qbj,qcR,qdd,qdl,qek]
  | 6 => [qaJ,qaT,qaU,qcZ,qdb,qdm]
  | 7 => [qaM,qbT,qdu,qdI,qdP,qeh]
  | 8 => [qaa,qaQ,qcW,qdg,qdr,qej]
  | 9 => [qaZ,qba,qbw,qcU,qde,qdk,qen]
  | 10 => [qac,qbW,qcV,qdc,qdq,qef]
  | 11 => [qds,qdt,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdW,qdX,qdZ,qed,qem]
  | _ => [qby,qcY,qdO,qdR,qdS,qdT,qdU,qdV,qeg]
private def s879 : Rows := qbT :: s880
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v879 : Solves s879 := peel qbT s880 (by decide) (by_colors _ c882 (by decide +kernel)) v880

private def s847 : Rows := qcm :: s848
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v847 : Solves s847 := peel qcm s848 (by decide) (redraw _ _ v879 (by decide +kernel)) v848

private def c883 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdt,qdu,qdv,qdw,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdP,qdQ,qdR,qdV,qdW,qdX,qdY,qdZ,qea,qeb,qec,qee]
  | 1 => [qak,qaD,qcT,qdh,qdr,qei]
  | 2 => [qaa,qaP,qbC,qde,qdo,qel]
  | 3 => [qbj,qby,qbI,qbN,qdd,qdk,qdy,qeh]
  | 4 => [qbA,qbB,qbF,qbK,qcj,qcY,qep]
  | 5 => [qbg,qcS,qdi,qdp,qef]
  | 6 => [qaJ,qaM,qcU,qdb,qdn,qen]
  | 7 => [qac,qck,qcn,qcE,qcW,qdj,qej]
  | 8 => [qaN,qbW,qca,qdf,qdl,qeo]
  | 9 => [qad,qaf,qal,qcZ,qdg,qed,qem]
  | 10 => [qaO,qbH,qce,qcR,qdm,qek]
  | 11 => [qay,qbM,qcV,qdc,qdq,qeg]
  | _ => [qah,qbz,qbE,qbO,qcm,qcX,qda,qeq]
private def s846 : Rows := qbg :: s847
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v846 : Solves s846 := peel qbg s847 (by decide) (by_colors _ c883 (by decide +kernel)) v847

private def c887 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qaT,qbC,qbF,qdj,qep]
  | 1 => [qak,qaO,qaS,qaW,qcX,qdi,qeg]
  | 2 => [qaa,qbW,qcW,qdh,qdm,qej]
  | 3 => [qaq,qcl,qcS,qdl,qel]
  | 4 => [qaJ,qaN,qcV,qdd,qdr,qef]
  | 5 => [qbz,qbE,qbO,qcT,qdg,qdn,qem]
  | 6 => [qac,qbM,qcY,qde,qdp,qeh]
  | 7 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdY,qdZ,qea,qeb,qec,qed]
  | 8 => [qaf,qaZ,qbb,qbw,qcU,qen]
  | 9 => [qaD,qbs,qce,qcR,qdc,qdo,qei]
  | 10 => [qah,qay,qcZ,qdb,qdq,qek]
  | 11 => [qad,qbj,qbH,qdf,qdk,qeo]
  | _ => [qaQ,qaR,qbA,qbK,qcj,qda,qeq]
private def s886 : Rows := [qaa,qac,qad,qaf,qah,qak,qal,qaq,qay,qaD,qaJ,qaN,qaO,qaQ,qaR,qaS,qaT,qaW,qaZ,qbb,qbj,qbs,qbw,qbz,qbA,qbC,qbE,qbF,qbH,qbK,qbM,qbO,qbW,qce,qcj,qcl,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdB,qdD,qdE,qdF,qdG,qdI,qdO,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdY,qdZ,qea,qeb,qec,qed,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v886 : Solves s886 := (by_colors _ c887 (by decide +kernel))

private def c888 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaN,qbT,qcT,qdp,qep]
  | 1 => [qaO,qaW,qcZ,qdg,qdk,qei]
  | 2 => [qaf,qaZ,qbb,qcU,qdi,qdl,qel]
  | 3 => [qac,qbj,qbw,qcV,qda,qeq]
  | 4 => [qaD,qbA,qdd,qdq,qeo]
  | 5 => [qad,qak,qbz,qcX,qdh,qdn]
  | 6 => [qdt,qdv,qdw,qdz,qdB,qdD,qdE,qdI,qdO,qdR,qdS,qdT,qdU,qdV,qdW,qdZ,qed,qeg]
  | 7 => [qal,qcl,qds,qdA,qdG,qeh]
  | 8 => [qaQ,qaR,qaS,qbW,qdf,qdj,qdF,qej]
  | 9 => [qah,qay,qcW,qdb,qdr,qem]
  | 10 => [qaa,qcY,qde,qdm,qek]
  | 11 => [qaJ,qcS,qdu,qdy,qdQ,qdY,qef]
  | _ => [qaT,qbs,qcR,qdc,qdo,qen]
private def s885 : Rows := qbT :: s886
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v885 : Solves s885 := peel qbT s886 (by decide) (by_colors _ c888 (by decide +kernel)) v886

private def c889 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qaJ,qcY,qdd,qdk,qen]
  | 1 => [qbH,qbK,qcS,qdu,qdy,qdG,qdQ,qel]
  | 2 => [qah,qcl,qcX,qdb,qdm,qek]
  | 3 => [qaa,qbg,qcZ,qdp,qep]
  | 4 => [qaN,qbA,qcj,qcV,qda,qeq]
  | 5 => [qaD,qaO,qcU,qdi,qdo,qef]
  | 6 => [qac,qcW,qde,qdr,qeh]
  | 7 => [qay,qcT,qdf,qdn,qem]
  | 8 => [qbz,qbE,qbO,qdc,qdj,qeo]
  | 9 => [qds,qdt,qdv,qdw,qdD,qdE,qdF,qdI,qdO,qdW,qdY,qdZ,qea,qeb,qed]
  | 10 => [qad,qbj,qbM,qdz,qdA,qdB,qdV,qec,qeg]
  | 11 => [qak,qbW,qce,qdh,qdl,qdR,qei]
  | _ => [qal,qbC,qbF,qcR,qdg,qdq,qej]
private def s884 : Rows := qbg :: s885
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v884 : Solves s884 := peel qbg s885 (by decide) (by_colors _ c889 (by decide +kernel)) v885

private def s845 : Rows := qcl :: s846
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v845 : Solves s845 := peel qcl s846 (by decide) (redraw _ _ v884 (by decide +kernel)) v846

private def c890 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaM,qbH,qbK,qdf,qdk,qeo]
  | 1 => [qaT,qaU,qbA,qcU,qdo,qep]
  | 2 => [qad,qaD,qaS,qbF,qcR,qek]
  | 3 => [qay,qbo,qca,qcV,qdc,qeq]
  | 4 => [qac,qaf,qcT,qdi,qdq,qel]
  | 5 => [qaq,qcZ,qdh,qdj,qeh]
  | 6 => [qdt,qdw,qdy,qdz,qdA,qdB,qdD,qdF,qdI,qdO,qdP,qdR,qdS,qdT,qdW,qdZ,qea,qeb,qed]
  | 7 => [qaJ,qbC,qcY,qdb,qdn,qef]
  | 8 => [qak,qaO,qaW,qcX,qdd,qdr,qeg]
  | 9 => [qaa,qaQ,qcW,qde,qdp,qen]
  | 10 => [qbj,qby,qbI,qds,qdu,qdv,qdE,qdV,qdX,qei]
  | 11 => [qcz,qdg,qdl,qej]
  | _ => [qah,qbW,qcS,qda,qdm,qem]
private def s844 : Rows := qcz :: s845
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v844 : Solves s844 := peel qcz s845 (by decide) (by_colors _ c890 (by decide +kernel)) v845

private def c891 (i : Fin 13) : Rows := match i.val with
  | 0 => [qay,qaO,qaW,qdi,qdk,qeo]
  | 1 => [qal,qbA,qbF,qcV,qdg,qdj,qem]
  | 2 => [qbH,qbK,qcS,qdh,qdo,qei]
  | 3 => [qaT,qcU,qdb,qdr,qeh]
  | 4 => [qac,qcy,qcT,qde,qdD]
  | 5 => [qad,qaD,qbs,qce,qcR,qeq]
  | 6 => [qdt,qdu,qdv,qdw,qdy,qdz,qdE,qdG,qdI,qdO,qdQ,qdR,qdS,qdV,qdY,qdZ,qed,qej]
  | 7 => [qah,qaN,qcZ,qda,qdm,qel]
  | 8 => [qaq,qbz,qcY,qdc,qdp,qef]
  | 9 => [qaJ,qds,qdA,qdB,qdT,qdW,qea,qeb,qeg]
  | 10 => [qaQ,qaR,qaS,qcX,qdf,qdn,qen]
  | 11 => [qaa,qbW,qdd,qdq,qek]
  | _ => [qaf,qbj,qbC,qbE,qcW,qdl,qep]
private def s843 : Rows := qcy :: s844
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v843 : Solves s843 := peel qcy s844 (by decide) (by_colors _ c891 (by decide +kernel)) v844

private def c892 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaM,qbo,qcZ,qdb,qdo]
  | 1 => [qdt,qdv,qdw,qdz,qdB,qdI,qdO,qdP,qdS,qdV,qea,qek]
  | 2 => [qbz,qbE,qbO,qcR,qde,qdl,qem]
  | 3 => [qak,qcv,qcS,qdd,qdy,qel]
  | 4 => [qaf,qaJ,qcU,qdi,qdq,qeg]
  | 5 => [qds,qdu,qdA,qdE,qdF,qdQ,qdU,qdW,qdX,qdY,qec,qed,qei]
  | 6 => [qaQ,qaR,qby,qbN,qcV,qdp,qep]
  | 7 => [qac,qaZ,qba,qbW,qcT,qeq]
  | 8 => [qbj,qbC,qdf,qdk,qdG,qef]
  | 9 => [qaq,qaN,qcX,qda,qdr,qeh]
  | 10 => [qal,qay,qbb,qca,qdc,qdn,qeo]
  | 11 => [qad,qaD,qcW,qdh,qdj,qen]
  | _ => [qaa,qbM,qcY,qdg,qdm,qej]
private def s842 : Rows := qcv :: s843
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v842 : Solves s842 := peel qcv s843 (by decide) (by_colors _ c892 (by decide +kernel)) v843

private def c893 (i : Fin 13) : Rows := match i.val with
  | 0 => [qct,qcU,qdc,qdk,qek]
  | 1 => [qah,qal,qaQ,qbW,qcR,qep]
  | 2 => [qaD,qbA,qcW,qdm,qem]
  | 3 => [qad,qbF,qdo,qdE,qdF,qdU,qeg]
  | 4 => [qaa,qaq,qbj,qdi,qeq]
  | 5 => [qaZ,qbw,qbC,qbE,qde,qdj,qeo]
  | 6 => [qaN,qaR,qbb,qcX,qda,qdr,qej]
  | 7 => [qbz,qbO,qcT,qdh,qdp,qei]
  | 8 => [qac,qbM,qcY,qdg,qdn,qeh]
  | 9 => [qak,qaO,qaS,qcZ,qdb,qdY,qel]
  | 10 => [qaJ,qcj,qcS,qdd,qdq,qef]
  | 11 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdD,qdG,qdI,qdO,qdQ,qdR,qdS,qdV,qdW,qdZ,qea,qec,qed]
  | _ => [qay,qcV,qdf,qdl,qen]
private def s841 : Rows := qct :: s842
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v841 : Solves s841 := peel qct s842 (by decide) (by_colors _ c893 (by decide +kernel)) v842

private def c894 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qbM,qcT,qdb,qdm,qef]
  | 1 => [qac,qbj,qcR,qde,qdo,qen]
  | 2 => [qaJ,qbz,qcV,qdd,qdj,qem]
  | 3 => [qay,qaN,qdc,qdr,qej]
  | 4 => [qaf,qcZ,qdh,qdp,qek]
  | 5 => [qaa,qaq,qcY,qdi,qeq]
  | 6 => [qal,qaM,qaU,qbO,qdG,qdP,qeh]
  | 7 => [qbH,qbI,qcX,qdf,qdl,qeg]
  | 8 => [qds,qdt,qdu,qdv,qdw,qdy,qdA,qdB,qdD,qdE,qdF,qdI,qdO,qdQ,qdT,qdU,qdV,qdW,qdX,qdY,qeb,qec,qed]
  | 9 => [qaZ,qba,qbb,qbW,qcU,qdn,qep]
  | 10 => [qcr,qcW,qda,qdk,qel]
  | 11 => [qak,qaD,qbs,qce,qeo]
  | _ => [qah,qby,qbN,qcS,qdg,qdq,qei]
private def s840 : Rows := qcr :: s841
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v840 : Solves s840 := peel qcr s841 (by decide) (by_colors _ c894 (by decide +kernel)) v841

private def c895 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaJ,qbw,qby,qbI,qcU,qep]
  | 1 => [qal,qbj,qcV,qda,qdl,qen]
  | 2 => [qaf,qcj,qdh,qdm,qeo]
  | 3 => [qaa,qbM,qde,qdq,qdT,qel]
  | 4 => [qds,qdt,qdu,qdw,qdA,qdB,qdD,qdE,qdF,qdI,qdO,qdP,qdU,qdV,qdW,qdX,qdZ,qeb,qec,qed]
  | 5 => [qaq,qbA,qcY,qdg,qdk,qef]
  | 6 => [qaT,qaU,qbW,qdb,qdo,qdG,qeh]
  | 7 => [qcq,qcX,qdc,qdn,qek]
  | 8 => [qah,qaZ,qcR,qdd,qdr,qeg]
  | 9 => [qad,qaD,qcW,qdi,qdj,qem]
  | 10 => [qak,qbN,qcT,qdv,qdz,qdR,qej]
  | 11 => [qay,qaO,qaW,qcZ,qdf,qeq]
  | _ => [qaM,qba,qbH,qbK,qcS,qdp,qei]
private def s839 : Rows := qcq :: s840
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v839 : Solves s839 := peel qcq s840 (by decide) (by_colors _ c895 (by decide +kernel)) v840

private def c896 (i : Fin 13) : Rows := match i.val with
  | 0 => [qah,qay,qdi,qdq,qeo]
  | 1 => [qac,qaR,qcT,qdf,qdn,qef]
  | 2 => [qak,qbz,qbE,qcV,qdh,qdp,qeh]
  | 3 => [qaD,qaM,qcW,qdd,qeq]
  | 4 => [qaf,qcQ,qcS,qdm,qep]
  | 5 => [qaN,qbH,qcR,qdc,qdo,qei]
  | 6 => [qaT,qaU,qcU,qdg,qdr,qek]
  | 7 => [qaq,qcY,qdb,qdj,qen]
  | 8 => [qal,qbC,qcX,qda,qdl,qej]
  | 9 => [qad,qby,qbI,qdk,qdu,qem]
  | 10 => [qdt,qdz,qdD,qdF,qdP,qdW,qeg]
  | 11 => [qaa,qaQ,qcZ,qde,qeb,qel]
  | _ => [qds,qdv,qdw,qdy,qdA,qdB,qdE,qdG,qdI,qdO,qdQ,qdS,qdT,qdX,qdY,qea]
private def s838 : Rows := qcQ :: s839
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v838 : Solves s838 := peel qcQ s839 (by decide) (by_colors _ c896 (by decide +kernel)) v839

private def c897 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaJ,qaQ,qcZ,qda,qdX,qeg]
  | 1 => [qac,qah,qcW,qdq,qdU,qef]
  | 2 => [qaf,qaS,qds,qdu,qdz,qdB,qdG,qdS,qen]
  | 3 => [qad,qak,qba,qbF,qcV,qdp,qep]
  | 4 => [qcN,qcU,qdc,qeq]
  | 5 => [qaO,qbM,qbN,qdb,qdm,qeo]
  | 6 => [qal,qby,qcX,qde,qdl,qei]
  | 7 => [qdt,qdv,qdw,qdy,qdA,qdD,qdE,qdF,qdI,qdO,qdP,qdR,qdW,qdZ,qea]
  | 8 => [qaq,qbA,qcR,qdh,qdk,qel]
  | 9 => [qbC,qcY,qdg,qdj,qek]
  | 10 => [qay,qaZ,qcS,qdi,qdn,qeh]
  | 11 => [qaa,qdf,qdr,qec,qem]
  | _ => [qaM,qcT,qdd,qdo,qej]
private def s837 : Rows := qcN :: s838
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v837 : Solves s837 := peel qcN s838 (by decide) (by_colors _ c897 (by decide +kernel)) v838

private def c898 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbA,qcR,qde,qdp,qeg]
  | 1 => [qaN,qbb,qds,qdt,qdv,qdB,qdQ,qdW,qdZ,qei]
  | 2 => [qaq,qcS,qdc,qdr,qem]
  | 3 => [qah,qaW,qcW,qdi,qdk,qel]
  | 4 => [qcJ,qcT,qdb,qdo]
  | 5 => [qad,qbM,qbO,qcY,qdn,qep]
  | 6 => [qac,qaZ,qcZ,qda,qdl,qej]
  | 7 => [qak,qbH,qbK,qcU,qdh,qeq]
  | 8 => [qaa,qaT,qcX,qdI,qek]
  | 9 => [qal,qcV,qdg,qdm,qeh]
  | 10 => [qaD,qaO,qdf,qdj,qdF,qen]
  | 11 => [qdu,qdw,qdy,qdz,qdA,qdD,qdE,qdG,qdO,qdR,qdT,qdU,qdY,qeb,qec,qef]
  | _ => [qaf,qaJ,qbz,qdd,qdq,qeo]
private def s836 : Rows := qcJ :: s837
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v836 : Solves s836 := peel qcJ s837 (by decide) (by_colors _ c898 (by decide +kernel)) v837

private def c899 (i : Fin 13) : Rows := match i.val with
  | 0 => [qac,qak,qcX,qdh,qdr,qeh]
  | 1 => [qah,qay,qcZ,qdf,qdk,qem]
  | 2 => [qaJ,qaM,qcS,qdd,qdn,qen]
  | 3 => [qaf,qbA,qcU,qdb,qdq,qel]
  | 4 => [qbW,qds,qdu,qdv,qdw,qdy,qdE,qdF,qdG,qdO,qdP,qdQ,qej]
  | 5 => [qaD,qcY,qda,qdl]
  | 6 => [qcD,qdc,qdj,qeo]
  | 7 => [qad,qal,qcR,qde,qeq]
  | 8 => [qbz,qdz,qdA,qdD,qdR,qdV,qdY,qef]
  | 9 => [qaN,qdt,qdB,qdI,qdW,qdX,qdZ,qed,qek]
  | 10 => [qaO,qaP,qcW,qdi,qdp,qei]
  | 11 => [qaa,qbj,qbB,qcV,qdo,qep]
  | _ => [qby,qcT,qdg,qdm,qeg]
private def s835 : Rows := qcD :: s836
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v835 : Solves s835 := peel qcD s836 (by decide) (by_colors _ c899 (by decide +kernel)) v836

private def c900 (i : Fin 13) : Rows := match i.val with
  | 0 => [qbH,qcW,qdg,qdj,qei]
  | 1 => [qaJ,qbC,qcV,qdb,qeq]
  | 2 => [qac,qah,qbM,qcX,qdq,qep]
  | 3 => [qds,qdt,qdu,qdw,qdy,qdz,qdA,qdB,qdD,qdI,qeb,qed,qem]
  | 4 => [qaf,qaQ,qcS,qdo,qdG,qel]
  | 5 => [qaT,qbW,qcR,qdd,qdl,qek]
  | 6 => [qco,qdf,qdm,qeo]
  | 7 => [qad,qdh,qdO,qdT,qdV,qen]
  | 8 => [qaZ,qcU,qdi,qdn,qef]
  | 9 => [qaD,qdv,qdE,qdF,qdS,qdU,qdW,qea,qec]
  | 10 => [qaq,qbg,qbT,qcT,qda,qdp,qeg]
  | 11 => [qak,qbj,qcZ,qdc,qdk,qej]
  | _ => [qal,qay,qcY,qde,qdr,qeh]
private def s834 : Rows := qco :: s835
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v834 : Solves s834 := peel qco s835 (by decide) (by_colors _ c900 (by decide +kernel)) v835

theorem done17 : Solves s834 := v834

/- Template 18. Distinguished triples 578 468 367 345 012. -/
private def c919 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcx,qcA,qcS,qdg,qdj,qei]
  | 1 => [qad,qau,qbF,qcV,qdh,qdo,qeg]
  | 2 => [qal,qaI,qaT,qbC,qcT,qda,qeq]
  | 3 => [qaw,qaJ,qaN,qaV,qby,qbD,qeo]
  | 4 => [qaa,qaq,qcY,qdi,qel]
  | 5 => [qam,qbn,qbo,qde,qdk,qen]
  | 6 => [qag,qak,qaH,qcZ,qdc,qdm,qem]
  | 7 => [qab,qav,qbA,qdf,qdq,qej]
  | 8 => [qaf,qaU,qbz,qcW,qdd,qdp,qeh]
  | 9 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdW,qdX,qdY,qdZ,qea]
  | 10 => [qac,qaG,qaO,qbE,qcR,qdn,qep]
  | 11 => [qaM,qcc,qce,qcU,qdl,qek]
  | _ => [qah,qat,qaW,qcX,qdb,qdr,qef]
private def s918 : Rows := [qaa,qab,qac,qad,qaf,qag,qah,qak,qal,qam,qaq,qat,qau,qav,qaw,qaG,qaH,qaI,qaJ,qaM,qaN,qaO,qaT,qaU,qaV,qaW,qbn,qbo,qby,qbz,qbA,qbC,qbD,qbE,qbF,qcc,qce,qcx,qcA,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdW,qdX,qdY,qdZ,qea,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v918 : Solves s918 := (by_colors _ c919 (by decide +kernel))

private def c920 (i : Fin 13) : Rows := match i.val with
  | 0 => [qds,qdw,qdy,qdz,qdA,qdC,qdD,qdF,qdO,qdP,qdR,qdT,qdW,qdX,qdZ,qea,qel]
  | 1 => [qag,qam,qaJ,qby,qcU,qdh,qeq]
  | 2 => [qbn,qbo,qcV,qdi,qdl,qek]
  | 3 => [qad,qat,qbF,qcY,qdg,qdk,qef]
  | 4 => [qac,qah,qaG,qaW,qda,qdr,qeo]
  | 5 => [qak,qcc,qcT,qdb,qdm,qem]
  | 6 => [qau,qaH,qaO,qcZ,qdn,qep]
  | 7 => [qaf,qaU,qdu,qdv,qdE,qdH,qdI,qdK,qdL,qdN,qei]
  | 8 => [qaa,qaT,qbC,qcX,qdf]
  | 9 => [qaq,qaM,qcS,qdc,qdp,qen]
  | 10 => [qav,qbA,qcR,qdd,qdo,qej]
  | 11 => [qab,qaw,qbD,qcW,qde,qdq,qeg]
  | _ => [qcz,qdj,qdt,qdx,qdB,qdJ,qeh]
private def s917 : Rows := qcz :: s918
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v917 : Solves s917 := peel qcz s918 (by decide) (by_colors _ c920 (by decide +kernel)) v918

private def c921 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaw,qaN,qcz,qcV,qdm,qep]
  | 1 => [qac,qah,qaM,qbE,qdg,qdo,qeo]
  | 2 => [qal,qaI,qaO,qaW,qcU,qdw,qdx,qen]
  | 3 => [qcd,qcW,qdb,qdl,qem]
  | 4 => [qav,qcx,qcT,qda,qdn,qei]
  | 5 => [qab,qbA,qcA,qde,qdk,qdC,qel]
  | 6 => [qad,qaG,qcY,qdO,qdP,qdQ,qej]
  | 7 => [qaq,qbz,qcX,qdh,qdj,qeh]
  | 8 => [qam,qat,qaJ,qcS,qdi,qdq,qef]
  | 9 => [qaa,qaT,qcZ,qdd,qdp,qek]
  | 10 => [qak,qbn,qdc,qdr,qdZ,qeg]
  | 11 => [qds,qdt,qdu,qdv,qdy,qdz,qdA,qdD,qdE,qdF,qdG,qdH,qdI,qdK,qdL,qdN,qdR,qdT,qdW,qdY,qea]
  | _ => [qag,qaV,qbC,qbF,qcR,qdf,qeq]
private def s916 : Rows := qcd :: s917
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v916 : Solves s916 := peel qcd s917 (by decide) (by_colors _ c921 (by decide +kernel)) v917

private def c922 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaM,qbC,qcV,qdl,qeg]
  | 1 => [qcx,qcz,qcU,qdc,qdj,qej]
  | 2 => [qab,qaN,qaV,qbA,qcX,qdf,qeq]
  | 3 => [qcc,qcd,qcW,qdk,qei]
  | 4 => [qac,qam,qbE,qcY,qdg,qdn,qef]
  | 5 => [qav,qce,qda,qdt,qdx,qdF,qdP,qeh]
  | 6 => [qaa,qaT,qcZ,qdd,qdp,qek]
  | 7 => [qaf,qal,qaI,qaU,qdi,qdm,qeo]
  | 8 => [qah,qby,qbD,qcS,qdh,qdo,qel]
  | 9 => [qaq,qau,qcT,qdb,qdq,qen]
  | 10 => [qag,qbq,qcR,qdr,qep]
  | 11 => [qds,qdu,qdv,qdw,qdy,qdB,qdC,qdE,qdG,qdH,qdI,qdJ,qdK,qdN,qdO,qdQ,qdT,qdW,qdX,qdY,qdZ,qea]
  | _ => [qak,qaH,qbz,qde,qdA,qdD,qem]
private def s915 : Rows := qbq :: s916
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v915 : Solves s915 := peel qbq s916 (by decide) (by_colors _ c922 (by decide +kernel)) v916

private def c923 (i : Fin 13) : Rows := match i.val with
  | 0 => [qas,qcT,qda,qdq,qen]
  | 1 => [qaG,qaM,qbC,qdc,qdk,qej]
  | 2 => [qcx,qcA,qcR,qdb,qdp,qei]
  | 3 => [qab,qam,qaT,qcX,qdr,qep]
  | 4 => [qad,qaN,qbF,qcV,qdg,qdj,qek]
  | 5 => [qdt,qdu,qdv,qdx,qdz,qdA,qdB,qdD,qdF,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdW,qdX,qdY]
  | 6 => [qbn,qbo,qbz,qcW,qde,qeh]
  | 7 => [qah,qav,qby,qbD,qdh,qdo,qeo]
  | 8 => [qau,qcd,qcU,qdf,qdl,qem]
  | 9 => [qak,qaH,qaO,qaW,qcZ,qdm,qea,qeg]
  | 10 => [qaa,qcc,qcY,qdd,qeq]
  | 11 => [qaf,qaU,qbA,qds,qdw,qdE,qdZ,qel]
  | _ => [qaw,qaJ,qbq,qcS,qdi,qdn,qef]
private def s914 : Rows := qas :: s915
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v914 : Solves s914 := peel qas s915 (by decide) (by_colors _ c923 (by decide +kernel)) v915

private def c924 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qat,qbz,qcX,qdq,qep]
  | 1 => [qcy,qcU,qdc,qdk,qej]
  | 2 => [qad,qaT,qaV,qbF,qcW,qdp,qef]
  | 3 => [qal,qcc,qda,qdm,qeh]
  | 4 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdC,qdE,qdG,qdH,qdI,qdJ,qdK,qdN,qdO,qdQ,qdR,qdT,qdW,qdY,qdZ,qea]
  | 5 => [qaG,qaN,qbA,qde,qdA,qdB,qei]
  | 6 => [qaa,qbC,qcY,qdf,qdn,qel]
  | 7 => [qab,qav,qaI,qcV,qdl,qdD,qen]
  | 8 => [qau,qaO,qaW,qcS,qdd,qdr,qek]
  | 9 => [qah,qbn,qcR,qdi,qdo,qeg]
  | 10 => [qag,qam,qce,qdh,qdj,qeo]
  | 11 => [qaf,qaw,qaJ,qbq,qcZ,qdb,qeq]
  | _ => [qac,qas,qbE,qcT,qdg,qdL,qem]
private def s913 : Rows := qcy :: s914
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v913 : Solves s913 := peel qcy s914 (by decide) (by_colors _ c924 (by decide +kernel)) v914

private def c925 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qau,qaO,qcZ,qdm,qea,qek]
  | 1 => [qaM,qaU,qbz,qbE,qcW,qep]
  | 2 => [qal,qas,qcX,qdh,qdr,qef]
  | 3 => [qac,qcf,qcY,qdf,qdj]
  | 4 => [qam,qbn,qdt,qdH,qdW,qdX,qdY,qej]
  | 5 => [qaf,qaG,qcU,qdi,qdq,qeg]
  | 6 => [qad,qak,qaH,qcy,qde,qdk,qeo]
  | 7 => [qaq,qby,qcS,qdc,qdp,qem]
  | 8 => [qaa,qcx,qdg,qdn,qei]
  | 9 => [qaN,qaV,qcz,qcR,qdd,qdl,qel]
  | 10 => [qav,qaI,qaT,qbC,qcT,qda,qeq]
  | 11 => [qds,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdB,qdC,qdE,qdF,qdG,qdI,qdJ,qdK,qdN,qdO,qdP,qdQ,qdR,qdT,qen]
  | _ => [qab,qbo,qbD,qcV,qdb,qdo,qeh]
private def s912 : Rows := qcf :: s913
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v912 : Solves s912 := peel qcf s913 (by decide) (by_colors _ c925 (by decide +kernel)) v913

private def c926 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qaO,qcA,qds,qdu,qdA,qdC,qdR,qel]
  | 1 => [qcc,qcf,qcR,qdb,qdo,qei]
  | 2 => [qal,qby,qbD,qcd,qdh,qdl,qeo]
  | 3 => [qag,qam,qaJ,qcZ,qdd,qdj,qem]
  | 4 => [qaw,qcx,qcy,qcV,qdk,qep]
  | 5 => [qad,qaM,qbF,qcW,qde,qdp,qeg]
  | 6 => [qaa,qaG,qcY,qdi,qdm,qej]
  | 7 => [qak,qaH,qaT,qcU,qdr,qea,qeh]
  | 8 => [qaq,qau,qcS,qdc,qdq,qen]
  | 9 => [qah,qat,qaW,qbz,qcX,qda,qeq]
  | 10 => [qaf,qaU,qbC,qcT,qdg,qek]
  | 11 => [qdt,qdv,qdw,qdx,qdz,qdB,qdD,qdE,qdF,qdG,qdH,qdI,qdJ,qdL,qdN,qdO,qdP,qdT,qdW,qdX,qdY,qdZ]
  | _ => [qbp,qbA,qdf,qdn,qef]
private def s911 : Rows := qbp :: s912
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v911 : Solves s911 := peel qbp s912 (by decide) (by_colors _ c926 (by decide +kernel)) v912

private def c929 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaG,qaO,qaW,qcS,qdd,qdr,qef]
  | 1 => [qad,qaN,qaV,qbF,qcR,qdf,qeq]
  | 2 => [qar,qaw,qdb,qdq,qen]
  | 3 => [qal,qbn,qbA,qcV,qdj,qep]
  | 4 => [qam,qau,qbC,qcY,qdn,qdT,qeg]
  | 5 => [qcc,qce,qcT,qdh,qek]
  | 6 => [qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdE,qdG,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdW,qdX,qdY,qdZ,qea]
  | 7 => [qbz,qbE,qcz,qde,qdl,qdD,qel]
  | 8 => [qaa,qaT,qcX,qdi,qdo,qei]
  | 9 => [qag,qcx,qcU,qdp,qeh]
  | 10 => [qaJ,qbq,qcf,qcA,qda,qdk,qeo]
  | 11 => [qac,qah,qby,qcW,qdg,qem]
  | _ => [qav,qaI,qaM,qcZ,qdc,qdm,qej]
private def s928 : Rows := [qaa,qac,qad,qag,qah,qal,qam,qar,qau,qav,qaw,qaG,qaI,qaJ,qaM,qaN,qaO,qaT,qaV,qaW,qbn,qbq,qby,qbz,qbA,qbC,qbE,qbF,qcc,qce,qcf,qcx,qcz,qcA,qcR,qcS,qcT,qcU,qcV,qcW,qcX,qcY,qcZ,qda,qdb,qdc,qdd,qde,qdf,qdg,qdh,qdi,qdj,qdk,qdl,qdm,qdn,qdo,qdp,qdq,qdr,qds,qdt,qdu,qdv,qdw,qdy,qdz,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdW,qdX,qdY,qdZ,qea,qef,qeg,qeh,qei,qej,qek,qel,qem,qen,qeo,qep,qeq]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v928 : Solves s928 := (by_colors _ c929 (by decide +kernel))

private def c930 (i : Fin 13) : Rows := match i.val with
  | 0 => [qal,qaT,qdl,qdv,qdz,qdL,qdZ,qef]
  | 1 => [qaG,qaM,qcT,qdi,qdk,qei]
  | 2 => [qau,qcx,qcV,qdc,qdm,qeg]
  | 3 => [qcW,qdh,qdj,qeh]
  | 4 => [qam,qbp,qde,qdr,qeo]
  | 5 => [qcc,qcf,qcU,qdb,qdo,qem]
  | 6 => [qaw,qaJ,qby,qcS,qdd,qdq,qej]
  | 7 => [qag,qbA,qbF,qcA,qcX,qda,qeq]
  | 8 => [qah,qaW,qcZ,qdW,qdX,qdY,qea,qel]
  | 9 => [qad,qcR,qdf,qdp,qen]
  | 10 => [qds,qdt,qdu,qdw,qdA,qdC,qdD,qdE,qdG,qdH,qdI,qdJ,qdN,qdO,qdP,qdR,qdT]
  | 11 => [qar,qaO,qbz,qep]
  | _ => [qaa,qbC,qcY,qdg,qdn,qek]
private def s927 : Rows := qbp :: s928
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v927 : Solves s927 := peel qbp s928 (by decide) (by_colors _ c930 (by decide +kernel)) v928

private def s910 : Rows := qar :: s911
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v910 : Solves s910 := peel qar s911 (by decide) (redraw _ _ v927 (by decide +kernel)) v911

private def c931 (i : Fin 13) : Rows := match i.val with
  | 0 => [qab,qcx,qcV,qdb,qdl,qel]
  | 1 => [qad,qaG,qcS,qdh,qdn,qef]
  | 2 => [qac,qaf,qbp,qcZ,qdf,qeh]
  | 3 => [qaq,qar,qas,qat,qcY,qdg,qeq]
  | 4 => [qah,qal,qaI,qcU,qda,qdr,qem]
  | 5 => [qau,qaH,qaO,qaW,qds,qdu,qdw,qdy,qdW,qea]
  | 6 => [qbn,qbo,qbq,qcW,qdk,qej]
  | 7 => [qam,qcc,qcR,qdd,qdq,qeg]
  | 8 => [qdt,qdv,qdx,qdz,qdA,qdB,qdC,qdD,qdE,qdF,qdG,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qen]
  | 9 => [qaw,qaJ,qaN,qbC,qde,qdj,qeo]
  | 10 => [qag,qak,qaV,qdc,qdp,qei]
  | 11 => [qaT,qbB,qcX,qdo,qep]
  | _ => [qav,qaM,qaU,qcT,qdi,qdm,qek]
private def s909 : Rows := qbB :: s910
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v909 : Solves s909 := peel qbB s910 (by decide) (by_colors _ c931 (by decide +kernel)) v910

private def c932 (i : Fin 13) : Rows := match i.val with
  | 0 => [qcc,qcd,qce,qcY,qdf,qdm,qeh]
  | 1 => [qau,qaH,qbC,qcS,qdc,qej]
  | 2 => [qab,qaG,qbD,qcV,qdl,qdD,qeg]
  | 3 => [qds,qdt,qdu,qdv,qdw,qdx,qdy,qdA,qdB,qdC,qdE,qdF,qdG,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdW,qdX,qdY,qdZ,qea]
  | 4 => [qaP,qcX,qde,qdo,qen]
  | 5 => [qaw,qaJ,qbz,qbE,qda,qdq,qeo]
  | 6 => [qaf,qam,qbn,qcZ,qdb,qeq]
  | 7 => [qag,qcx,qcT,qdg,qdj,qei]
  | 8 => [qak,qbA,qcf,qcU,qdk,qep]
  | 9 => [qad,qal,qaI,qaT,qbF,qdz,qdT,qef]
  | 10 => [qaq,qar,qas,qat,qdi,qdp,qem]
  | 11 => [qac,qby,qcW,qdh,qdn,qel]
  | _ => [qah,qav,qcR,qdd,qdr,qek]
private def s908 : Rows := qaP :: s909
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v908 : Solves s908 := peel qaP s909 (by decide) (by_colors _ c932 (by decide +kernel)) v909

private def c933 (i : Fin 13) : Rows := match i.val with
  | 0 => [qag,qbn,qcW,qda,qdl,qen]
  | 1 => [qaN,qaV,qbC,qcX,qdc,qdo,qef]
  | 2 => [qac,qam,qcc,qcY,qdj,qep]
  | 3 => [qaf,qaU,qbz,qbE,qds,qdB,qdE,qdN,qdY,qeh]
  | 4 => [qax,qcU,qde,qdq,qek]
  | 5 => [qad,qak,qbF,qcS,qdg,qdn,qem]
  | 6 => [qal,qaM,qcT,qdi,qdZ,qei]
  | 7 => [qbA,qcA,qcR,qdb,qdm,qej]
  | 8 => [qaO,qby,qbD,qcV,qdf,qdk,qel]
  | 9 => [qab,qaG,qaT,qaW,qdr,qeg]
  | 10 => [qaq,qar,qas,qat,qcZ,qdh,qeq]
  | 11 => [qdt,qdu,qdv,qdw,qdx,qdy,qdz,qdA,qdC,qdD,qdF,qdG,qdH,qdI,qdO,qdP,qdQ,qdR,qdT,qdW,qdX,qea]
  | _ => [qah,qcx,qcy,qcz,qdd,qdp,qeo]
private def s907 : Rows := qax :: s908
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v907 : Solves s907 := peel qax s908 (by decide) (by_colors _ c933 (by decide +kernel)) v908

private def c934 (i : Fin 13) : Rows := match i.val with
  | 0 => [qan,qcZ,qdg,qdm,qej]
  | 1 => [qab,qcx,qcV,qdb,qdp,qeh]
  | 2 => [qac,qah,qbE,qda,qdq,qel]
  | 3 => [qaN,qby,qbD,qcX,qde,qdl,qek]
  | 4 => [qds,qdt,qdu,qdv,qdx,qdy,qdz,qdA,qdB,qdC,qdE,qdI,qdJ,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdX,qdZ,qea]
  | 5 => [qad,qag,qaV,qce,qcW,qdj,qep]
  | 6 => [qaw,qaM,qaU,qdi,qdW,qdY,qei]
  | 7 => [qav,qaT,qbA,qcU,qdw,qef]
  | 8 => [qaO,qaW,qbq,qcR,qdf,qdr,qeg]
  | 9 => [qcc,qcd,qcf,qcS,qdd,qdo,qem]
  | 10 => [qaq,qau,qbz,qcY,qdc,qeq]
  | 11 => [qbn,qbo,qbp,qcT,qdn,qdD,qen]
  | _ => [qaf,qaG,qbC,qbF,qdh,qdk,qeo]
private def s906 : Rows := qan :: s907
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v906 : Solves s906 := peel qan s907 (by decide) (by_colors _ c934 (by decide +kernel)) v907

private def c935 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qaO,qcS,qdi,qdp,qef]
  | 1 => [qab,qcc,qcW,qdh,qdl,qeg]
  | 2 => [qai,qaG,qcZ,qdd,qea,qem]
  | 3 => [qad,qak,qcV,qdb,qdr,qel]
  | 4 => [qcx,qcz,qcA,qdg,qdj,qdJ,qei]
  | 5 => [qal,qaw,qby,qcU,qdq,qep]
  | 6 => [qaH,qbo,qcy,qdc,qdk,qeo]
  | 7 => [qdt,qdu,qdv,qdw,qdx,qdA,qdE,qdF,qdG,qdI,qdK,qdL,qdN,qdO,qdQ,qdR,qdT,qdW,qdX,qdY,qdZ]
  | 8 => [qav,qaI,qbA,qbF,qcY,qda,qeq]
  | 9 => [qbn,qbp,qbq,qcR,qde,qdo,qen]
  | 10 => [qaN,qbC,qbD,qcX,qdf,qdn,qeh]
  | 11 => [qau,qaT,qbz,qcT,qdm,qdz,qek]
  | _ => [qac,qam,qaJ,qaM,qbE,qds,qdy,qdH,qdP,qej]
private def s905 : Rows := qai :: s906
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v905 : Solves s905 := peel qai s906 (by decide) (by_colors _ c935 (by decide +kernel)) v906

private def c936 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaq,qbz,qcR,qdh,qdl,qel]
  | 1 => [qau,qaO,qbC,qde,qdk,qek]
  | 2 => [qak,qaH,qaN,qaV,qcT,qdd,qen]
  | 3 => [qaM,qaU,qbA,qcS,qdg,qdo,qei]
  | 4 => [qag,qcx,qcy,qcA,qcX,qeq]
  | 5 => [qcc,qcd,qce,qcf,qdf,qdq,qeo]
  | 6 => [qae,qcY,qdi,qdp,qej]
  | 7 => [qbn,qby,qcW,qdc,qdn,qeg]
  | 8 => [qah,qaG,qaW,qds,qdu,qdw,qdD,qdW,qdY,qef]
  | 9 => [qaf,qam,qaJ,qcU,qdb,qdr,qem]
  | 10 => [qdt,qdv,qdA,qdB,qdC,qdE,qdF,qdG,qdH,qdI,qdJ,qdK,qdL,qdN,qdO,qdP,qdQ,qdR,qdT,qdX,qdZ,qea]
  | 11 => [qav,qaI,qaT,qcZ,qda,qdm,qeh]
  | _ => [qal,qaw,qcz,qcV,qdj,qep]
private def s904 : Rows := qae :: s905
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v904 : Solves s904 := peel qae s905 (by decide) (by_colors _ c936 (by decide +kernel)) v905

private def c937 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaT,qcZ,qdb,qdo,qeh]
  | 1 => [qam,qaN,qaV,qcX,qda,qdm,qen]
  | 2 => [qav,qaI,qaM,qcV,qdr,qep]
  | 3 => [qag,qaw,qcx,qdd,qdj,qeo]
  | 4 => [qaf,qaG,qaJ,qaU,qcU,qdi,qeq]
  | 5 => [qbn,qcR,qdf,qdn,qeg]
  | 6 => [qaO,qdu,qdA,qdC,qdJ,qdK,qdR,qek]
  | 7 => [qah,qal,qaW,qds,qdw,qdG,qel]
  | 8 => [qdt,qdv,qdB,qdD,qdE,qdF,qdH,qdI,qdL,qdN,qdO,qdP,qdQ,qdT,qdW]
  | 9 => [qak,qcc,qcY,qdc,qdk,qei]
  | 10 => [qau,qaH,qcS,qde,qdl,qem]
  | 11 => [qaq,qcT,qdg,qdq,qef]
  | _ => [qbG,qcW,qdh,qdp,qej]
private def s903 : Rows := qbG :: s904
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v903 : Solves s903 := peel qbG s904 (by decide) (by_colors _ c937 (by decide +kernel)) v904

private def c938 (i : Fin 13) : Rows := match i.val with
  | 0 => [qav,qby,qcU,qdh,qdo,qeh]
  | 1 => [qcx,qcX,qdd,qdl,qef]
  | 2 => [qaq,qaw,qcZ,qdb,qeq]
  | 3 => [qbn,qbA,qcV,qda,qdk,qek]
  | 4 => [qal,qdG,qdI,qdJ,qdL,qdO,qdW,qdX,qdZ,qei]
  | 5 => [qab,qaG,qaI,qaJ,qbD,qde,qdq,qeo]
  | 6 => [qaX,qcW,qdg,qdm,qen]
  | 7 => [qad,qau,qaH,qcS,qdr,qep]
  | 8 => [qbC,qbE,qbF,qcY,qdf,qdj,qej]
  | 9 => [qac,qak,qcT,qdi,qdp]
  | 10 => [qbz,qcR,qdc,qdn,qel]
  | 11 => [qds,qdu,qdv,qdw,qdy,qdz,qdA,qdE,qdF,qdK,qdN,qdY,qea,qem]
  | _ => [qam,qcc,qdt,qdx,qdH,qeg]
private def s902 : Rows := qaX :: s903
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v902 : Solves s902 := peel qaX s903 (by decide) (by_colors _ c938 (by decide +kernel)) v903

private def c939 (i : Fin 13) : Rows := match i.val with
  | 0 => [qaf,qds,qdu,qdv,qdw,qdy,qdB,qdE,qdI,qdQ,qdR,qdW]
  | 1 => [qbC,qbD,qbE,qbF,qdg,qdq,qeo]
  | 2 => [qaq,qcT,qdb,qdj,qem]
  | 3 => [qaO,qbz,qcW,qdd,qdn,qef]
  | 4 => [qac,qcx,qcV,qda,qdp,qeh]
  | 5 => [qaN,qby,qcU,qdl,qdz,qej]
  | 6 => [qaT,qaU,qaV,qaW,qcX,qdf,qdm,qen]
  | 7 => [qdt,qdx,qdA,qdC,qdD,qdO,qdP,qdT,qdY,qea,qel]
  | 8 => [qah,qbn,qcR,qdi,qdX,qeg]
  | 9 => [qag,qaM,qdc,qdr,qdZ,qei]
  | 10 => [qad,qcc,qcS,qdo,qep]
  | 11 => [qab,qbA,qcY,qde,qdk,qek]
  | _ => [qaK,qcZ,qdh,qeq]
private def s901 : Rows := qaK :: s902
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem v901 : Solves s901 := peel qaK s902 (by decide) (by_colors _ c939 (by decide +kernel)) v902

theorem done18 : Solves s901 := v901
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible0 : LocalFits m5_0 s1 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible1 : LocalFits m5_1 s55 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible2 : LocalFits m5_2 s98 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible3 : LocalFits m5_3 s165 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible4 : LocalFits m5_4 s191 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible5 : LocalFits m5_5 s248 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible6 : LocalFits m5_6 s286 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible7 : LocalFits m5_7 s325 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible8 : LocalFits m5_8 s375 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible9 : LocalFits m5_9 s411 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible10 : LocalFits m5_10 s445 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible11 : LocalFits m5_11 s477 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible12 : LocalFits m5_12 s505 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible13 : LocalFits m5_13 s552 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible14 : LocalFits m5_14 s586 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible15 : LocalFits m5_15 s732 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible16 : LocalFits m5_16 s790 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible17 : LocalFits m5_17 s834 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem compatible18 : LocalFits m5_18 s901 := fits9 _ _ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem pack9
    (h0 : ∃ P, Solves P ∧ LocalFits m5_0 P)
    (h1 : ∃ P, Solves P ∧ LocalFits m5_1 P)
    (h2 : ∃ P, Solves P ∧ LocalFits m5_2 P)
    (h3 : ∃ P, Solves P ∧ LocalFits m5_3 P)
    (h4 : ∃ P, Solves P ∧ LocalFits m5_4 P)
    (h5 : ∃ P, Solves P ∧ LocalFits m5_5 P)
    (h6 : ∃ P, Solves P ∧ LocalFits m5_6 P)
    (h7 : ∃ P, Solves P ∧ LocalFits m5_7 P)
    (h8 : ∃ P, Solves P ∧ LocalFits m5_8 P)
    (h9 : ∃ P, Solves P ∧ LocalFits m5_9 P)
    (h10 : ∃ P, Solves P ∧ LocalFits m5_10 P)
    (h11 : ∃ P, Solves P ∧ LocalFits m5_11 P)
    (h12 : ∃ P, Solves P ∧ LocalFits m5_12 P)
    (h13 : ∃ P, Solves P ∧ LocalFits m5_13 P)
    (h14 : ∃ P, Solves P ∧ LocalFits m5_14 P)
    (h15 : ∃ P, Solves P ∧ LocalFits m5_15 P)
    (h16 : ∃ P, Solves P ∧ LocalFits m5_16 P)
    (h17 : ∃ P, Solves P ∧ LocalFits m5_17 P)
    (h18 : ∃ P, Solves P ∧ LocalFits m5_18 P)
    : Fixed := by
  intro p hp
  simp only [level5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18

end WindowNine
open WindowNine

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H4 :=
  fixed_implies_H4 (pack9
    ⟨_,done0,compatible0⟩
    ⟨_,done1,compatible1⟩
    ⟨_,done2,compatible2⟩
    ⟨_,done3,compatible3⟩
    ⟨_,done4,compatible4⟩
    ⟨_,done5,compatible5⟩
    ⟨_,done6,compatible6⟩
    ⟨_,done7,compatible7⟩
    ⟨_,done8,compatible8⟩
    ⟨_,done9,compatible9⟩
    ⟨_,done10,compatible10⟩
    ⟨_,done11,compatible11⟩
    ⟨_,done12,compatible12⟩
    ⟨_,done13,compatible13⟩
    ⟨_,done14,compatible14⟩
    ⟨_,done15,compatible15⟩
    ⟨_,done16,compatible16⟩
    ⟨_,done17,compatible17⟩
    ⟨_,done18,compatible18⟩)
