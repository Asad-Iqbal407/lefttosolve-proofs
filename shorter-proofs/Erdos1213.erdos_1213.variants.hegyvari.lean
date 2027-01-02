import FormalConjectures.ErdosProblems.«1213»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @NoahPuckett-IO)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1213.erdos_1213.variants.hegyvari.lean
-- Credit for the accepted shorter proof: @robertpop99, written by Claude Opus 5.5

/-!
Shorter proof of the theorem of Hegyvári [He86], with the constant `21`.

As in the accepted proof, there are more intervals with small sum than possible sums. Here they are counted in powers of
two: for `V = a * 2 ^ t`, `t = 8 * K + 2`, take the intervals that start at `u < V * 2 ^ t` and have at most `V / (u / V)`
terms. Their sums are at most `4 * K * V ^ 2`, and each doubling of the range of `u` adds at least `V ^ 2 / 2` of them.
-/

open Finset

theorem OMA.solution : type_of% @Erdos1213.erdos_1213.variants.hegyvari := by
  refine ⟨21, by simp, fun a K ha hK s A hs h0 _ hg hb => ?_⟩
  have B i : i < s → A i ≤ a + K * i := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      intro h
      have := ih (by omega)
      have := hg i h
      rw [mul_add_one]
      omega
  obtain ⟨t, ht⟩ : ∃ t, t = 8 * K + 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = a * 2 ^ t := ⟨_, rfl⟩
  have p := Nat.two_pow_pos t
  have aV : a ≤ V := hV ▸ Nat.le_mul_of_pos_right a p
  have S : 2 * (V * 2 ^ t) ≤ s := by
    by_contra! h
    have e : (2 : ℝ) ^ t ≤ Real.exp t := by
      rw [← Real.exp_one_pow]
      gcongr
      linarith [Real.add_one_le_exp 1]
    have k : K * (2 ^ t) ^ 2 ≤ Real.exp K * Real.exp t ^ 2 := by
      gcongr
      linarith [Real.add_one_le_exp K]
    rw [← Real.exp_nat_mul, ← Real.exp_add] at k
    have q : (A (s - 1) : ℝ) ≤ a + K * (2 * (a * 2 ^ t * 2 ^ t)) := by
      exact_mod_cast (B _ (by omega)).trans (by rw [← hV]; gcongr; omega)
    have l : Real.exp (K + (2 : ℕ) * t) ≤ Real.exp (21 * K) := by
      have : (1 : ℝ) ≤ K := mod_cast hK
      gcongr
      rw [ht]
      push_cast
      linarith
    linarith [mul_le_mul_of_nonneg_left (k.trans l) (a.cast_nonneg (α := ℝ)),
      mul_le_mul_of_nonneg_left (Real.one_le_exp (x := 21 * K) (by positivity)) (a.cast_nonneg (α := ℝ))]
  have H j : j ≤ t → j * (V * V) ≤ 2 * ∑ u ∈ range (V * 2 ^ j), V / (u / V) := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      obtain ⟨c, hc⟩ : 2 ^ (j + 1) ∣ V := hV ▸ (pow_dvd_pow 2 h).mul_left a
      have e : V * 2 ^ (j + 1) = V * 2 ^ j + V * 2 ^ j := by ring
      have q := card_nsmul_le_sum (range (V * 2 ^ j)) (fun u => V / ((V * 2 ^ j + u) / V)) (V / 2 ^ (j + 1)) fun u q =>
        Nat.div_le_div_left (Nat.div_lt_of_lt_mul (by rw [mem_range] at q; omega)).le
          (Nat.div_pos ((Nat.le_mul_of_pos_right V (Nat.two_pow_pos j)).trans (Nat.le_add_right ..)) (by omega))
      have r := congrArg (V * ·) (Nat.mul_div_cancel' ⟨c, hc⟩)
      rw [e, sum_range_add]
      simp only [card_range, smul_eq_mul, ← mul_assoc, e] at q r
      linarith [ih (by omega)]
  have W u y (h : u < V * 2 ^ t) (h' : y < V / (u / V)) :
      u + y + 1 ≤ s ∧ ∑ i ∈ Ico u (u + y + 1), A i < 4 * K * (V * V) + 1 := by
    obtain k | k := (u / V).eq_zero_or_pos
    · simp [k] at h'
    have b := (Nat.mul_le_mul_right (u / V) h').trans (Nat.div_mul_le_self ..)
    have := (Nat.le_mul_of_pos_right _ k).trans b
    have := Nat.lt_mul_div_succ u (show 0 < V by omega)
    have := Nat.le_mul_of_pos_right V k
    have := Nat.le_mul_of_pos_left (V * (u / V)) hK
    have := Nat.le_mul_of_pos_right V p
    rw [mul_add_one] at *
    refine ⟨by omega, Nat.lt_succ_of_le ((sum_le_card_nsmul _ _ (K * (4 * (V * (u / V)))) fun i hi => ?_).trans ?_)⟩
    · rw [mem_Ico] at hi
      have := B i (by omega)
      have := Nat.mul_le_mul_left K (show i ≤ 3 * (V * (u / V)) by omega)
      linarith
    · rw [Nat.card_Ico, show u + y + 1 - u = y + 1 by omega, smul_eq_mul]
      linarith [Nat.mul_le_mul_left (4 * K * V) b]
  obtain ⟨⟨u, y⟩, h, ⟨v, z⟩, h', n, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (range (V * 2 ^ t)).sigma fun u => range (V / (u / V))) (t := range (4 * K * (V * V) + 1))
    (f := fun q => ∑ i ∈ Ico q.1 (q.1 + q.2 + 1), A i) (by
      have q := H t le_rfl
      have : 2 ≤ V := by
        rw [hV, ht, pow_succ, ← mul_assoc]
        exact Nat.le_mul_of_pos_left 2 (by positivity)
      have := Nat.mul_le_mul this this
      simp only [card_sigma, card_range]
      nth_rw 1 [ht] at q
      linarith) fun q h => mem_range.2 (W _ _ (mem_range.1 (mem_sigma.1 h).1) (mem_range.1 (mem_sigma.1 h).2)).2
  simp only [mem_sigma, mem_range] at h h'
  refine ⟨u, u + y + 1, v, v + z + 1, by omega, (W _ _ h.1 h.2).1, by omega, (W _ _ h'.1 h'.2).1, fun q => n ?_, e⟩
  obtain ⟨rfl, q⟩ := Prod.mk.inj q
  congr
  omega
