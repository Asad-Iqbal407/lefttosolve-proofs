import FormalConjectures.ErdosProblems.«252»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @philipsaint)
-- Shortens the accepted proof (by @VisualStudi22): https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos252.erdos_252.variants.k_eq_zero.lean

/-!
Shorter proof of the irrationality of `∑ σ 0 n / n!`, a theorem of Erdős and Straus [ErSt71].

If the sum is rational and `N` is large, then `N!` times the terms after `n = N` is an integer. It is positive, and at most
`3 / 4`: the number of divisors of `m + 1` is at most `(m + 1) / 2 + 2`, which gives a telescoping bound. No prime is needed.
-/

open Nat Finset

theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.k_eq_zero := by
  rintro ⟨r, h⟩
  simp only [Erdos252.erdos_252_sum, ArithmeticFunction.sigma_zero_apply] at h
  obtain ⟨N, hN⟩ : ∃ N, N = r.den + 10 := ⟨_, rfl⟩
  let f (n : ℕ) : ℝ := #n.divisors / (n !)
  have b n : ∑ i ∈ range n, f (i + (N + 1)) ≤ 3 / 4 / N ! := by
    suffices ∑ i ∈ range n, f (i + (N + 1)) + 3 / 4 / (N + n)! ≤ 3 / 4 / N ! from le_of_add_le_of_nonneg_left this (by positivity)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have : f (n + (N + 1)) + 3 / 4 / (N + (n + 1))! ≤ 3 / 4 / (N + n)! := by
        have l : 10 ≤ N + n := by omega
        rw [show n + (N + 1) = N + n + 1 by omega, ← add_assoc]
        generalize N + n = m at *
        have s := (card_le_card (fun d h => by
          obtain ⟨⟨_ | _ | e, h⟩, -⟩ := mem_divisors.1 h
          · omega
          · simp [h]
          · simp only [mem_insert, mem_range]
            right
            rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by simp), h]
            gcongr
            omega : (m + 1).divisors ⊆ insert (m + 1) (range ((m + 1) / 2 + 1)))).trans (card_insert_le ..)
        have s : #(m + 1).divisors * 4 ≤ 3 * m := by simp at s; omega
        simp only [f, factorial_succ]
        rify at s
        push_cast
        field_simp
        linarith
      linarith
  have g n : 0 ≤ f (n + (N + 1)) := by positivity
  have t := summable_of_sum_range_le g b
  have v := ((summable_nat_add_iff (N + 1)).1 t).sum_add_tsum_nat_add (N + 1)
  have u := Real.tsum_le_of_sum_range_le g b
  have t := t.tsum_pos g 0 (by simp [f]; positivity)
  have ⟨x, hx⟩ : N ! * ∑ i ∈ range (N + 1), f i ∈ (Int.castAddHom ℝ).range := by
    rw [mul_sum]
    refine sum_mem fun i hi => ?_
    have ⟨c, hc⟩ := factorial_dvd_factorial (mem_range_succ_iff.1 hi)
    exact ⟨#i.divisors * c, by simp [f, hc]; field_simp⟩
  have ⟨c, hc⟩ := dvd_factorial r.pos (by omega : r.den ≤ N)
  have y : (N ! * r : ℝ) = (c * r.num : ℤ) := by
    have := r.mul_den_eq_num
    rify at this
    rw [hc]
    push_cast
    linear_combination c * this
  have u := (le_div_iff₀ (by positivity)).1 u
  rw [h, ← v, mul_add, ← hx] at y
  have t := mul_pos (by positivity : (0 : ℝ) < N !) t
  simp only [Int.coe_castAddHom] at y
  have : x < c * r.num := by rify; push_cast at y; linarith
  have : c * r.num < x + 1 := by rify; push_cast at y; linarith
  omega
