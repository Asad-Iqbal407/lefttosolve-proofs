import FormalConjectures.ErdosProblems.«423»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos423.erdos_423.variants.lower_bound.lean

/-!
Shorter proof of the lower bound `a n = n + Ω(log log n)` of Tang [Ta26], with the argument of the accepted proof.

If `a n - n` were a constant `c` from `N = 2 ^ e` to `N ^ 8`, then `512 * N ^ 4` would be a sum `a i + ⋯ + a j`.
If `N ≤ i`, twice this sum is a power of two and also a product of two factors of different parity, both larger than `1`.
If `i < N`, completing the square gives two squares that are too close to each other. So `a n - n` grows between
`2 ^ 8 ^ k` and `2 ^ 8 ^ (k + 1)`. Here one formula over the integers covers all partial sums, and `Nat.log` picks `k`.
-/

open Erdos423 Filter Finset

theorem L {a : ℕ → ℕ} (h : IsHofstadterSeq a) {e c : ℕ} (he : 3 ≤ e) (hc : c ≤ 2 ^ e) (f : ∀ n, 2 ^ e ≤ n → n ≤ (2 ^ e) ^ 8 → a n = n + c) : False := by
  have hP : 2 ^ (4 * e + 10) = 1024 * (2 ^ e) ^ 4 := by ring
  have o : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right two_pos he
  generalize 2 ^ e = N at *
  have q := Nat.pow_le_pow_left o 4
  have q : 512 * N ^ 4 ≤ N ^ 8 := by nlinarith
  have s : N ≤ N ^ 4 := Nat.le_self_pow (by simp) _
  let S i : ℤ := ∑ l ∈ Ico 1 i, (a l : ℤ)
  have F j (hj : N ≤ j) : j ≤ N ^ 8 → 2 * S j = (j + c) * (j + c - 1) + (2 * S N - (N + c) * (N + c - 1)) := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro
      ring
    | succ j hj ih =>
      intro l
      have := ih (by omega)
      simp only [S] at *
      rw [sum_Ico_succ_top (by omega), f j hj (by omega)]
      push_cast
      linarith
  have b i (hi : i ≤ N) : 0 ≤ S i ∧ S i ≤ 2 * N ^ 2 := by
    refine ⟨sum_nonneg fun _ _ => by simp, (sum_le_card_nsmul _ _ (2 * N : ℤ) fun l hl => ?_).trans ?_⟩
    · have := mem_Ico.1 hl
      have := (h.lt_iff_lt this.1 (by omega)).2 (this.2.trans_le hi)
      have := f N le_rfl (by omega)
      omega
    · simp
      nlinarith [(by omega : ((i - 1 : ℕ) : ℤ) ≤ N)]
  obtain ⟨i, j, hi, hij, hj, r⟩ := (h.2.2 (512 * N ^ 4 - c) (by omega)).1
  rw [f _ (by omega) (by omega), Nat.sub_add_cancel (by omega)] at r
  have r : (512 * N ^ 4 : ℤ) = S (j + 1) - S i := by
    have := sum_Ico_consecutive (fun l => (a l : ℤ)) hi (by omega : i ≤ j + 1)
    simp only [S, ← this, add_sub_cancel_left, Ico_add_one_right_eq_Icc]
    exact mod_cast r
  by_cases u : N ≤ i
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    have x := F i u (by omega)
    have y := F (i + 1 + d + 1) (by omega) (by omega)
    have z : 2 ^ (4 * e + 10) = (d + 2) * (2 * i + 1 + d + 2 * c) := by
      rw [hP]
      zify
      push_cast at y
      linarith
    obtain ⟨_ | p, _, hp⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ⟨_, z⟩
    · omega
    obtain ⟨_ | q, _, hq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ⟨_, z.trans (mul_comm ..)⟩
    · omega
    omega
  have ⟨g, g'⟩ := b i (by omega)
  have ⟨w, w'⟩ := b N le_rfl
  by_cases v : N ≤ j + 1
  · have y := F (j + 1) v (by omega)
    push_cast at y
    have m : (64 * N ^ 2 : ℤ) ^ 2 - (2 * (j + c) + 1) ^ 2 = 8 * S N - 4 * ((N + c) * (N + c - 1)) - 8 * S i - 1 := by linear_combination 8 * r + 4 * y
    have k : ((N : ℤ) + c) * (N + c - 1) ≤ 4 * N ^ 2 := by nlinarith
    have k' : 0 ≤ ((N : ℤ) + c) * (N + c - 1) := mul_nonneg (by omega) (by omega)
    obtain t | t := (by omega : (64 * N ^ 2 + 1 : ℤ) ≤ 2 * (j + c) + 1 ∨ 2 * (j + c) + 1 ≤ (64 * N ^ 2 - 1 : ℤ))
    all_goals nlinarith [pow_le_pow_left₀ (by positivity) t 2]
  · have := (b (j + 1) (by omega)).2
    nlinarith [(by omega : (8 : ℤ) ≤ N), sq_nonneg ((N : ℤ) ^ 2 - 1)]

theorem OMA.solution : type_of% @Erdos423.erdos_423.variants.lower_bound := by
  intro a h
  have A k (hk : 1 ≤ k) : k ≤ a (2 ^ 8 ^ k) - 2 ^ 8 ^ k + 1 := by
    induction k, hk using Nat.le_induction with
    | base => exact Nat.le_add_left ..
    | succ k hk ih =>
      by_contra! l
      have p : 2 ^ 8 ^ (k + 1) = (2 ^ 8 ^ k) ^ 8 := by rw [pow_succ, pow_mul]
      have o : k < 8 ^ k := Nat.lt_pow_self (by simp)
      have o' : 8 ^ k < 2 ^ 8 ^ k := Nat.lt_two_pow_self
      have := Nat.pow_le_pow_right (by simp : 8 > 0) hk
      rw [p] at l
      refine L h (c := k - 1) (by omega : 3 ≤ 8 ^ k) (by omega) fun n hn hm => ?_
      have := erdos_423.variants.nondecreasing a h _ n (by omega) hn
      have := erdos_423.variants.nondecreasing a h n _ (by omega) hm
      have := h.le_apply n (by omega)
      omega
  refine .of_bound 21 ?_
  filter_upwards [eventually_ge_atTop (2 ^ 8 ^ 2)] with n hn
  have d := Nat.le_log_of_pow_le (by simp) hn
  have l := Nat.le_log_of_pow_le (by simp) d
  have i := Nat.pow_log_le_self 8 (by omega : Nat.log 2 n ≠ 0)
  have j := Nat.lt_pow_succ_log_self (by simp : 1 < 8) (Nat.log 2 n)
  generalize Nat.log 8 (Nat.log 2 n) = k at *
  have e := (Nat.pow_le_pow_right two_pos i).trans (Nat.pow_log_le_self 2 (by omega))
  have g := (Nat.lt_pow_succ_log_self (by simp : 1 < 2) n).le.trans (Nat.pow_le_pow_right two_pos j)
  have m := A k (by omega)
  have := erdos_423.variants.nondecreasing a h _ n Nat.one_le_two_pow e
  have := h.le_apply n (by omega)
  have : (k + n : ℝ) ≤ a n + 1 := mod_cast (by omega)
  have l : (2 : ℝ) ≤ k := mod_cast l
  have hn : (3 : ℝ) ≤ n := mod_cast (by omega)
  have q := Real.log_le_log (by linarith) (Nat.cast_le.2 g : (n : ℝ) ≤ _)
  rw [Nat.cast_pow, Real.log_pow] at q
  have t := Real.log_le_sub_one_of_pos (by simp : (0 : ℝ) < 2)
  have q : Real.log n ≤ 8 ^ (k + 1) := q.trans ((mul_le_of_le_one_right (by positivity) (by norm_num at *; linarith)).trans_eq (by simp))
  have p : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans hn)
  rw [Real.norm_of_nonneg (Real.log_nonneg p), Real.norm_of_nonneg (by linarith)]
  have q := Real.log_le_log (by linarith) q
  rw [Real.log_pow] at q
  have t := Real.log_le_sub_one_of_pos (by simp : (0 : ℝ) < 8)
  push_cast at q
  nlinarith
