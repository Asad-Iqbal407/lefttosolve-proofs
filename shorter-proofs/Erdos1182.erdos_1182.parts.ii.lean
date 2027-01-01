import FormalConjectures.ErdosProblems.«1182»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.parts.ii.lean

/-!
Shorter proof that `F n` has order `n`.

The lower bound uses `le_F` of the problem file: a connected graph with at most `n - 2` edges has fewer than `n` vertices.
For the upper bound `F n ≤ 49 * n`, this file does not use the rectangles of the accepted proof.
This is an adaptation of the accepted proof of `erdos_1182.variants.brandt`, shortened there from a proof of
@steveDOTdigital: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.brandt.lean
The whole argument is taken from there: compare a graph made of a star and a list of pairs with the blow-up of the
five-cycle, get a colouring of the vertices with five colours that no pair of the list respects, count the lists, and
bound the good pairs of one colouring with the vector `(1, 1, -1, -1, 0)`.
-/

open SimpleGraph Finset

abbrev C := cycleGraph 5

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.parts.ii := by
  refine ⟨.of_bound 49 ?_, .of_bound 2 ?_⟩ <;> filter_upwards [Filter.eventually_ge_atTop 99] with n hn <;>
    simp only [Erdos1182.erdos_1182.parts.ii.answer, Real.norm_natCast] <;> norm_cast
  swap
  · have := Erdos1182.le_F (q := n - 2) ((Nat.sub_le ..).trans (n.choose_one_right ▸ Nat.choose_le_succ_of_lt_half_left (by omega))) fun G h e => by
      have := h.card_vert_le_card_edgeSet_add_one
      simp at this
      omega
    omega
  apply csSup_le'
  rintro q ⟨_, hq⟩
  by_contra! h
  have (L : Fin (48 * n) → Fin n × Fin n) : ∃ c : Fin n → Fin 5,
      (∀ x, #{y | c x = c y} ≤ 9 * n / 22) ∧ ∀ t, ¬C.Adj (c (L t).1) (c (L t).2) := by
    let E := Sum.elim (fun t => s((L t).1, (L t).2)) fun v : Fin n => s(⟨0, by omega⟩, v)
    have g : sInf _ = _ := hq (fromEdgeSet (Set.range E))
      (.of_isUniversal fun w h => (fromEdgeSet_adj _).2 ⟨⟨.inr w, rfl⟩, h⟩) (by
        rw [edgeSet_fromEdgeSet]
        refine ((Set.ncard_le_ncard Set.sdiff_subset).trans (Finite.card_range_le E)).trans ?_
        simp
        omega)
    have m := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (lt_of_lt_of_eq (by omega) g.symm))
    rw [g] at m
    obtain ⟨⟨T⟩⟩ | ⟨⟨f⟩⟩ := m (C.comap fun a => Fin.ofNat 5 a)
    · cases (by decide : ∀ i j l, C.Adj i j → C.Adj j l → ¬C.Adj i l) _ _ _
        (T.1.2 (a := 0) (b := 1) (by decide)) (T.1.2 (b := 2) (by decide)) (T.1.2 (by decide))
    · refine ⟨fun x => Fin.ofNat 5 (f x), fun x => (card_le_card_of_injOn (fun y => (f y).1 / 5) (fun y _ => ?_) fun y hy z hz h => f.injective ?_).trans_eq (card_range _), fun t h => (f.1.2 ((fromEdgeSet_adj _).2 ⟨⟨.inl t, rfl⟩, fun e => by simp [e] at h⟩)).2 h⟩
      · simp
        omega
      · simp [Fin.ext_iff] at hy hz h ⊢
        omega
  choose c k d using this
  have ⟨z, hz⟩ := Fintype.exists_lt_card_fiber_of_nsmul_lt_card c (b := (85 / 88 * n ^ 2 : ℝ) ^ (48 * n)) (by
    have := mul_lt_of_lt_one_left (show 0 < ((n : ℝ) ^ 2) ^ (48 * n) by positivity)
      (pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 5 * (85 / 88) ^ 48) (by norm_num) (by omega : n ≠ 0))
    rw [mul_pow, ← pow_mul, mul_assoc, ← mul_pow] at this
    simpa [← sq] using this)
  have ⟨L, l⟩ := card_pos.1 (Nat.cast_pos.1 (hz.trans_le' (by positivity)))
  simp at l
  subst l
  have a := hz.trans_le (Nat.cast_le.2 (card_le_card (t := Fintype.piFinset fun _ =>
    {p : _ × _ | ¬C.Adj (c L p.1) (c L p.2)}) fun M e => by
      simp at e ⊢
      exact e ▸ d M))
  rw [Fintype.card_piFinset_const, Nat.cast_pow] at a
  have a := lt_of_pow_lt_pow_left₀ _ (by positivity) a
  have ⟨v, hv⟩ : ∃ v : Fin 5 → ℤ, ∀ i j, ∑ l, v (i - l) * v (j - l) = 7 * (if i = j then 1 else 0) + 1 - 4 * if ¬C.Adj i j then 1 else 0 :=
    ⟨![1, 1, -1, -1, 0], by decide⟩
  have s : 0 ≤ ∑ p : Fin n × Fin n, ∑ l, v (c L p.1 - l) * v (c L p.2 - l) := by
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_five, sum_add_distrib, ← sum_mul_sum, ← sq]
    positivity
  simp_rw [hv, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole] at s
  have b := sum_le_card_nsmul univ _ _ fun x _ => k L x
  simp_rw [card_filter, ← Fintype.sum_prod_type'] at b
  simp at s b
  have := Nat.mul_le_mul_left n (Nat.div_mul_le_self (9 * n) 22)
  rify at *
  linarith
