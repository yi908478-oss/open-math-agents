import OMAReductions.R_independent_transversals_count_at_twice_maximum_degree_R1

/-!
For maximum degree one, any prescribed vertex can be extended.
Delete its part. If its unique neighbour survives, prescribe the other
vertex in that neighbour's part and invoke induction on the remaining
parts. Otherwise there is no constraint on the smaller transversal.
-/
open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree

namespace ExtendMatching

variable {n : ℕ} (G : SimpleGraph (Fin n × Fin 2))

private def Good (s : Finset (Fin n)) (f : Fin n → Fin 2) : Prop :=
  ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ¬ G.Adj (j, f j) (k, f k)

private theorem extend (hd : ∀ v, degree G v ≤ 1) (s : Finset (Fin n)) :
    ∀ i ∈ s, ∀ x : Fin 2, ∃ f : Fin n → Fin 2, f i = x ∧ Good G s f := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro i hi x
    have smaller := ih (s.erase i) (erase_ssubset hi)
    have step : ∃ f : Fin n → Fin 2, Good G (s.erase i) f ∧
        ∀ j ∈ s.erase i, ¬ G.Adj (i, x) (j, f j) := by
      by_cases h : ∃ j ∈ s.erase i, ∃ y, G.Adj (i, x) (j, y)
      · obtain ⟨j, hj, y, hy⟩ := h
        obtain ⟨z, hz⟩ : ∃ z : Fin 2, z ≠ y := by
          by_cases e : y = 0
          · exact ⟨1, by rw [e]; decide⟩
          · exact ⟨0, Ne.symm e⟩
        obtain ⟨f, hf, hg⟩ := smaller j hj z
        refine ⟨f, hg, ?_⟩
        intro k _ hk
        have hs := hd (i, x)
        unfold degree at hs
        have he := card_le_one.mp hs (k, f k) (mem_filter.mpr ⟨mem_univ _, hk⟩)
          (j, y) (mem_filter.mpr ⟨mem_univ _, hy⟩)
        obtain ⟨rfl, eq⟩ := Prod.mk.inj he
        exact hz (hf.symm.trans eq)
      · have ex : ∃ f, Good G (s.erase i) f := by
          by_cases hne : (s.erase i).Nonempty
          · obtain ⟨j, hj⟩ := hne
            obtain ⟨f, _, hf⟩ := smaller j hj 0
            exact ⟨f, hf⟩
          · exact ⟨fun _ => 0, fun j hj => (hne ⟨j, hj⟩).elim⟩
        obtain ⟨f, hf⟩ := ex
        exact ⟨f, hf, fun k hk h' => h ⟨k, hk, f k, h'⟩⟩
    obtain ⟨f, hf, safe⟩ := step
    refine ⟨Function.update f i x, Function.update_self .., ?_⟩
    intro j hj k hk hjk
    by_cases hji : j = i
    · subst j
      rw [Function.update_self, Function.update_of_ne hjk.symm]
      exact safe k (mem_erase.mpr ⟨hjk.symm, hk⟩)
    rw [Function.update_of_ne hji]
    by_cases hki : k = i
    · subst k
      rw [Function.update_self]
      exact fun e => safe j (mem_erase.mpr ⟨hji, hj⟩) e.symm
    rw [Function.update_of_ne hki]
    exact hf j (mem_erase.mpr ⟨hji, hj⟩) k (mem_erase.mpr ⟨hki, hk⟩) hjk

theorem count (hn : 2 ≤ n) (hd : ∀ v, degree G v ≤ 1) : 2 ≤ transversalCount n 1 G := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨f, hf, pf⟩ := extend G hd univ i (mem_univ i) 0
  obtain ⟨g, hg, pg⟩ := extend G hd univ i (mem_univ i) 1
  unfold transversalCount
  apply Finset.one_lt_card.mpr
  refine ⟨f, mem_filter.mpr ⟨mem_univ _, fun j k => pf j (mem_univ _) k (mem_univ _)⟩,
    g, mem_filter.mpr ⟨mem_univ _, fun j k => pg j (mem_univ _) k (mem_univ _)⟩, ?_⟩
  intro e
  have he : (0 : Fin 2) = 1 := hf.symm.trans ((congrFun e i).trans hg)
  exact (by decide : (0 : Fin 2) ≠ 1) he

end ExtendMatching

theorem OMA.solution : OMA.R_independent_transversals_count_at_twice_maximum_degree_R1.H1 := by
  intro n hn G hd _
  exact ExtendMatching.count G hn hd
