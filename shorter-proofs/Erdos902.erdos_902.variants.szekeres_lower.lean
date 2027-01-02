import FormalConjectures.ErdosProblems.«902»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos902.erdos_902.variants.szekeres_lower.lean

/-!
Shorter proof of the bound `n * 2 ^ n ≪ f n` of E. and G. Szekeres [SzSz65].

Every set of at most `k` vertices is dominated by more than `r` vertices of `U`: this gives
`2 ^ k * (r + 2) ≤ #U + 1`, by induction on `k`. Some vertex of `U` has in-degree at most out-degree inside `U`, and
its in-neighbourhood has the same property for `k - 1`. The induction over in-neighbourhoods is the one
of the accepted proof, which names Moon for it. Take `k = n - 1` and `r = n`: if at most `n` vertices dominated a set
`E` of size `n - 1`, one vertex `x` would dominate them all, and a vertex dominating `x` and `E` would be one of them.

That such tournaments exist is shown by an explicit one. The vertices are pairs `(i, h)` with `i : Fin (n ^ 2 + 1)`
and `h : Fin n → Fin (n ^ 2 + 1)`, and `(i, h)` beats `(j, h')` if `h` takes the value `j` and `h'` does not take the
value `i`. For `n` given vertices, some `i` is missed by all their functions.
The accepted proof also uses an explicit tournament.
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

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.szekeres_lower := by
  refine ⟨1 / 2, one_half_pos, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : 2 ^ k * (k + 1) ≤ Erdos902.f (k + 1) := by
    refine le_csInf (ne _) fun m ⟨h, G, T, S⟩ => ?_
    have D E (hE : #E ≤ k + 1) : ∃ x, ∀ e ∈ E, G.Adj x e := by
      have ⟨F, hF, c⟩ := exists_superset_card_eq hE (by simpa)
      have ⟨x, _, hx⟩ := S F c
      exact ⟨x, fun e he => hx e (hF he)⟩
    have := low T k (k + 1) univ fun E hE => by
      by_contra! H
      have ⟨x, hx⟩ := D _ H
      have ⟨y, hy⟩ := D (insert x E) ((card_insert_le ..).trans (by omega))
      have := T.1 x
      have := T.2 x y
      have := hx y
      grind
    simp at this
    nlinarith [Nat.one_le_two_pow (n := k)]
  rify at this
  push_cast
  rw [pow_succ]
  linarith
