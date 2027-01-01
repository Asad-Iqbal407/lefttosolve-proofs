import FormalConjectures.ErdosProblems.«762»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos762.erdos_762.variants.bounded_clique_number.lean

/-!
Shorter proof of the theorem of Erdős, Gimbel and Straight [EGS90], with `f n = (n + n).choose n`.

By the bound of Erdős and Szekeres in the library, every set of `f n` vertices contains an independent set of size `n`.
Removing such sets colours any set of at most `n * k + f n` vertices with `k + f n` colours. In a cochromatic colouring
with `z` colours, the `k` classes that are not independent are cliques with fewer than `n` vertices each. Colour their
union again with `k + f n` new colours: together at most `z + f n` colours.
-/

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : type_of% @Erdos762.erdos_762.variants.bounded_clique_number := by
  refine fun n hn => ⟨(n + n).choose n, fun V _ G hG => tsub_le_iff_right.1 (le_iInf₂ fun z ⟨c, hc⟩ => tsub_le_iff_right.2 ?_)⟩
  have A (s : Finset V) (h : (n + n).choose n ≤ #s) : ∃ t ⊆ s, #t = n ∧ G.IsIndepSet t := by
    have e := Fintype.equivFin V
    have p S (h : S ⊆ s.map e.toEmbedding) : S.map e.symm.toEmbedding ⊆ s := fun x hx => by
      rw [← e.symm_apply_apply x]
      exact mem_map_equiv.1 (h (mem_map_equiv.1 hx))
    obtain ⟨S, hS, c, h⟩ | ⟨S, hS, c, h⟩ := Combinatorics.Diagonal.hasRamseyProperty_choose n n (fun S => G.IsClique (e.symm '' S)) (s.map e.toEmbedding) (by simpa)
    · refine ⟨_, p S hS, by simpa, fun x hx y hy n => ?_⟩
      simp at hx hy
      simpa [n, Set.image_pair] using h {e x, e y} (by simp [insert_subset_iff, hx, hy]) (card_pair (by simpa))
    · cases hG (S.map e.symm.toEmbedding) ⟨fun x hx y hy n => by
        simp at hx hy
        simpa [n, Set.image_pair] using h {e x, e y} (by simp [insert_subset_iff, hx, hy]) (card_pair (by simpa)), by simpa⟩
  have L k : ∀ s : Finset V, #s ≤ n * k + (n + n).choose n → ∃ c : V → ℕ, ∀ u ∈ s, c u < k + (n + n).choose n ∧ ∀ v ∈ s, G.Adj u v → c u ≠ c v := by
    induction k with
    | zero => exact fun s h => ⟨(s.toList.idxOf ·), fun u hu => ⟨(List.idxOf_lt_length_iff.2 (mem_toList.2 hu)).trans_le (by simpa using h), fun v hv a h => a.ne ((List.idxOf_inj (mem_toList.2 hu)).1 h)⟩⟩
    | succ k ih =>
      intro s h
      by_cases q : (n + n).choose n ≤ #s
      · have ⟨t, ht, e, i⟩ := A s q
        have ⟨c, h⟩ := ih (s \ t) (by rw [card_sdiff_of_subset ht]; grind)
        have i u (hu : u ∈ t) v (hv : v ∈ t) (a : G.Adj u v) := i hu hv a.ne a
        exact ⟨fun v => if v ∈ t then k + (n + n).choose n else c v, by grind⟩
      · have ⟨c, h⟩ := ih s (by omega)
        exact ⟨c, by grind⟩
  let K : Finset (Fin z) := {i | ¬G.IsIndepSet {v | c v = i}}
  have ⟨d, hd⟩ := L #K {v | c v ∈ K} (Nat.le_add_right_of_le (card_le_mul_card_image_of_maps_to (f := c) (by simp) n fun i hi => by
    by_contra! h
    have ⟨t, ht, e⟩ := exists_subset_card_eq h.le
    refine hG t ⟨(induce_eq_top.1 ((hc i).resolve_left fun h => ?_)).subset fun v hv => (mem_filter.1 (ht hv)).2, e⟩
    exact (mem_filter.1 hi).2 fun x hx y hy _ a => (h ▸ a : (⊥ : SimpleGraph {v | c v = i}).Adj ⟨x, hx⟩ ⟨y, hy⟩)))
  have h := (Coloring.mk (G := G) (α := {i // i ∉ K} ⊕ Fin (#K + (n + n).choose n)) (fun v => if h : c v ∈ K then .inr ⟨d v, (hd v (by simpa)).1⟩ else .inl ⟨c v, h⟩) fun {u v} a => by
    have := hd u
    have j : c u ∉ K → c u ≠ c v := fun h e => by
      simp [K] at h
      exact h rfl e.symm a.ne a
    split_ifs <;> grind).colorable.chromaticNumber_le
  have := card_le_univ K
  simp at h this
  rwa [← add_assoc, tsub_add_cancel_of_le (mod_cast this)] at h
