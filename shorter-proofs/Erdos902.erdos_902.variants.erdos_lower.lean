import FormalConjectures.ErdosProblems.«902»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Deldor14)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos902.erdos_902.variants.erdos_lower.lean

/-!
Shorter proof of the bound `2 ^ (n + 1) - 1 ≤ f n` of Erdős [Er63c].

Every set of at most `k` vertices is dominated by more than `r` vertices of `U`: this gives
`2 ^ k * (r + 2) ≤ #U + 1`, by induction on `k`. Some vertex of `U` has in-degree at most out-degree inside `U`, and
its in-neighbourhood has the same property for `k - 1`. As in the accepted proof, this is an induction over in-neighbourhoods; take `r = 0`.

That such tournaments exist is shown by an explicit one. The vertices are pairs `(i, h)` with `i : Fin (n ^ 2 + 1)`
and `h : Fin n → Fin (n ^ 2 + 1)`, and `(i, h)` beats `(j, h')` if `h` takes the value `j` and `h'` does not take the
value `i`. For `n` given vertices, some `i` is missed by all their functions.
This replaces the count of random tournaments in the accepted proof.
-/

open Finset

open Classical in
theorem low {m} {G : Digraph (Fin m)} (T : G.IsTournament) (k r : ℕ) (U : Finset (Fin m)) (h : ∀ E, #E ≤ k → r < #{x ∈ U | ∀ e ∈ E, G.Adj x e}) : 2 ^ k * (r + 2) ≤ #U + 1 := by
  have p := h ∅ (by simp)
  simp at p
  induction k generalizing U with
  | zero => omega
  | succ k ih =>
    have ⟨v, hv, _⟩ := exists_le_of_sum_le (card_pos.1 (by omega)) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := U) G.Adj).ge
    have H E (_ : #E ≤ k) : r < #{x ∈ U.bipartiteBelow G.Adj v | ∀ e ∈ E, G.Adj x e} := by
      simpa [bipartiteBelow, filter_filter] using h (insert v E) ((card_insert_le ..).trans (by omega))
    have := ih _ H (by simpa using H ∅)
    have := card_filter_add_card_filter_not (s := U) (G.Adj · v)
    have : #(U.bipartiteAbove G.Adj v) < #{x ∈ U | ¬G.Adj x v} := card_lt_card ⟨fun x => by
      have := T.1 v
      have := T.2 x v
      grind [bipartiteAbove], fun h => T.1 v (mem_filter.1 (h (by simp [hv, T.1]))).2⟩
    rw [pow_succ', mul_assoc]
    unfold bipartiteBelow at *
    omega

theorem ne (n : ℕ) : {m | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ Erdos902.HasPropertyS G n}.Nonempty := by
  let e := (Fintype.equivFin (Fin (n * n + 1) × (Fin n → Fin (n * n + 1)))).symm
  let R x y := (∃ k, (e x).2 k = (e y).1) ∧ ∀ k, (e y).2 k ≠ (e x).1
  have a x : ¬(R x x ∨ ¬R x x ∧ x < x) := by grind
  refine ⟨_, ?_, ⟨fun x y => R x y ∨ ¬R y x ∧ x < y⟩, ⟨a, fun x y h => ?_⟩, fun A hA => ?_⟩
  · simp
    exact (by nlinarith : n ≤ n * n + 1).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · grind
  · have ⟨i, hi⟩ : ∃ i, ∀ v : A, ∀ k, (e v).2 k ≠ i := by
      by_contra! H
      have := Fintype.card_le_of_surjective (fun q : A × Fin n => (e q.1).2 q.2) fun i => by simpa using H i
      simp [hA] at this
    let c := A.equivFinOfCardEq hA
    have H y (hy : y ∈ A) : R (e.symm (i, fun k => (e (c.symm k)).1)) y := ⟨⟨c ⟨y, hy⟩, by simp⟩, by simpa using hi ⟨y, hy⟩⟩
    exact ⟨_, fun h => a _ (.inl (H _ h)), fun y h => .inl (H y h)⟩

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.erdos_lower := by
  intro n
  refine le_csInf (ne n) fun m ⟨h, G, T, S⟩ => ?_
  have := low T n 0 univ fun E hE => by
    have ⟨F, hF, c⟩ := exists_superset_card_eq hE (by simpa)
    have ⟨x, _, hx⟩ := S F c
    exact card_pos.2 ⟨x, by simpa using fun e he => hx e (hF he)⟩
  simp at this
  omega
