import FormalConjectures.ErdosProblems.«252»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @philipsaint)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos252.erdos_252.variants.k_eq_one.lean

/-!
Shorter proof of the irrationality of `∑ σ 1 n / n!`, a theorem of Erdős and Straus [ErSt74].

Take a large prime `p = N + 1`. If the sum is rational, `N!` times the terms from `n = p` on is an integer. The term of `p`
gives `1 + 1 / p`, and the later terms together at most `3 / 4`, by the bound `σ 1 n ≤ n * (n + 1) / 2` and a telescoping
sum. So this integer lies strictly between `1` and `2`.
-/

open Nat Finset

theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.k_eq_one := by
  rintro ⟨r, h⟩
  simp only [Erdos252.erdos_252_sum, ArithmeticFunction.sigma_one_apply] at h
  obtain ⟨_ | N, l, hp⟩ := exists_infinite_primes (r.den + 8)
  · omega
  let f (n : ℕ) : ℝ := (∑ d ∈ n.divisors, d : ℕ) / (n !)
  have b n : ∑ i ∈ range n, f (i + (N + 2)) ≤ 3 / 4 / N ! := by
    suffices ∑ i ∈ range n, f (i + (N + 2)) + 3 / 4 / (N + n)! ≤ 3 / 4 / N ! from le_of_add_le_of_nonneg_left this (by positivity)
    induction n with
    | zero => simp
    | succ n ih =>
      have s : (∑ d ∈ (N + n + 2).divisors, d) * 2 ≤ (N + n + 3) * (N + n + 2) := (Nat.mul_le_mul_right 2 (sum_le_sum_of_subset fun d h => mem_range_succ_iff.2 (divisor_le h))).trans_eq (sum_range_id_mul_two _)
      rw [sum_range_succ]
      have : f (n + (N + 2)) + 3 / 4 / (N + (n + 1))! ≤ 3 / 4 / (N + n)! := by
        have l : (6 : ℝ) ≤ (N + n : ℕ) := mod_cast (by omega)
        rw [show n + (N + 2) = N + n + 2 by omega, ← add_assoc]
        generalize N + n = m at *
        simp only [f, factorial_succ]
        generalize ∑ d ∈ (m + 2).divisors, d = s at *
        rify at s
        push_cast
        field_simp
        nlinarith
      linarith
  have g n : 0 ≤ f (n + (N + 2)) := by positivity
  have v := ((summable_nat_add_iff (N + 2)).1 (summable_of_sum_range_le g b)).sum_add_tsum_nat_add (N + 2)
  have u := Real.tsum_le_of_sum_range_le g b
  have t : 0 ≤ ∑' n, f (n + (N + 2)) := tsum_nonneg g
  have ⟨x, hx⟩ : N ! * ∑ i ∈ range (N + 1), f i ∈ (Int.castAddHom ℝ).range := by
    rw [mul_sum]
    refine sum_mem fun i hi => ?_
    have ⟨c, hc⟩ := factorial_dvd_factorial (mem_range_succ_iff.1 hi)
    exact ⟨(∑ d ∈ i.divisors, d : ℕ) * c, by simp [f, hc]; field_simp⟩
  have ⟨c, hc⟩ := dvd_factorial r.pos (by omega : r.den ≤ N)
  have y : (N ! * r : ℝ) = (c * r.num : ℤ) := by
    have := r.mul_den_eq_num
    rify at this
    rw [hc]
    push_cast
    linear_combination c * this
  have w : N ! * f (N + 1) = 1 + 1 / (N + 1) := by
    simp only [f, hp.sum_divisors, factorial_succ]
    push_cast
    field_simp
  have l : (8 : ℝ) ≤ N + 1 := mod_cast (by omega)
  have a : (1 / (N + 1) : ℝ) ≤ 1 / 8 := by gcongr
  have a' : (0 : ℝ) < 1 / (N + 1) := by positivity
  have u := (le_div_iff₀ (by positivity)).1 u
  rw [h, ← v, sum_range_succ, mul_add, mul_add, w, ← hx] at y
  have t := mul_nonneg t (N !).cast_nonneg
  simp only [Int.coe_castAddHom] at y
  have : x + 1 < c * r.num := by rify; push_cast at y; linarith
  have : c * r.num < x + 2 := by rify; push_cast at y; linarith
  omega
