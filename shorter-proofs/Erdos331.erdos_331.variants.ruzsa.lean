import FormalConjectures.ErdosProblems.«331»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @ysanatomic)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos331.erdos_331.variants.ruzsa.lean

/-!
Shorter proof of the variant suggested by Ruzsa, with the disjoint blocks of the accepted proof.

If there are finitely many solutions, then for large `h` the pairs `(x, y)` with `h * (i + 1) + x ∈ A`,
`h * (i + 1) + y ∈ B` and `x, y < h` are determined, together with `i`, by `x - y`, so there are at most `2 * h` of them.
Dividing by `h` and letting `h` tend to infinity bounds a multiple of the harmonic series by a constant.
-/

open Filter Finset Topology
open scoped Asymptotics Classical

theorem L {A : Set ℕ} {c : ℝ} (hA : (fun n : ℕ => (Nat.count (· ∈ A) n : ℝ)) ~[atTop] fun n : ℕ => c * (n : ℝ) ^ (1 / 2 : ℝ)) (m : ℕ) : Tendsto (fun h : ℕ => (Nat.count (· ∈ A) (h * (m + 1)) : ℝ) / √h) atTop (𝓝 (c * √(m + 1))) := by
  refine ((hA.comp_tendsto (tendsto_id.atTop_mul_const' m.succ_pos)).div (.refl (u := fun h : ℕ => √h))).symm.tendsto_nhds (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with h hh
  show _ = c * ((h * (m + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) / √h
  have : 0 < √(h : ℝ) := by positivity
  rw [← Real.sqrt_eq_rpow, Nat.cast_mul, Real.sqrt_mul h.cast_nonneg]
  push_cast
  field_simp

theorem OMA.solution : type_of% @Erdos331.erdos_331.variants.ruzsa := by
  rintro A B ⟨c, hc, hA⟩ ⟨d, hd, hB⟩ f
  obtain ⟨M, hM⟩ := (f.image Prod.fst).bddAbove
  have r K : ∑ i ∈ range K, (c * √((i + 1 : ℕ) + 1) - c * √(i + 1)) * (d * √((i + 1 : ℕ) + 1) - d * √(i + 1)) ≤ 2 := by
    refine le_of_tendsto (tendsto_finset_sum _ fun i _ => ((L hA (i + 1)).sub (L hA i)).mul ((L hB (i + 1)).sub (L hB i))) ?_
    filter_upwards [eventually_gt_atTop M] with h hh
    have z (A : Set ℕ) i : (Nat.count (· ∈ A) (h * (i + 1 + 1)) : ℝ) / √h - Nat.count (· ∈ A) (h * (i + 1)) / √h = #{x ∈ range h | h * (i + 1) + x ∈ A} / √h := by
      rw [mul_add_one h (i + 1), Nat.count_add, ← Nat.count_eq_card_filter_range]
      push_cast
      ring
    have q : ∑ i ∈ range K, #{x ∈ range h | h * (i + 1) + x ∈ A} * #{x ∈ range h | h * (i + 1) + x ∈ B} ≤ 2 * h := by
      simp only [← card_product]
      rw [← card_sigma]
      refine (card_le_card_of_injOn (t := range (2 * h)) (fun p => p.2.1 + (h - p.2.2)) (fun p hp => ?_) fun ⟨i, x, y⟩ hp ⟨j, z, w⟩ hq e => ?_).trans_eq (card_range _)
      · simp at *
        omega
      simp at hp hq e
      have k : h * (i + 1) + x = h * (j + 1) + z := by_contra fun n => by
        have := hM ⟨(h * (i + 1) + x, h * (j + 1) + z, h * (i + 1) + y, h * (j + 1) + w), ⟨hp.2.1.2, hq.2.1.2, hp.2.2.2, hq.2.2.2, n, by omega⟩, rfl⟩
        simp at this
        nlinarith
      have g := congr($k / h)
      simp [Nat.mul_add_div (by omega : h > 0), Nat.div_eq_of_lt, hp.2.1.1, hq.2.1.1] at g
      subst g
      simp
      omega
    simp only [z, div_mul_div_comm, Real.mul_self_sqrt h.cast_nonneg, ← sum_div]
    rw [div_le_iff₀ (by simp; omega)]
    exact mod_cast q
  obtain ⟨K, hK⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (16 / (c * d))).exists
  refine hK.not_ge ((le_div_iff₀ (by positivity)).2 ((sum_mul ..).trans_le ?_))
  refine le_trans (sum_le_sum fun i _ => ?_) ((mul_sum ..).symm.trans_le ((mul_le_mul_of_nonneg_left (r K) (by simp)).trans_eq (by norm_num : (8 : ℝ) * 2 = 16)))
  have a := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1)
  have b := Real.sq_sqrt (by positivity : 0 ≤ ((i + 1 : ℕ) : ℝ) + 1)
  push_cast at *
  set u := √((i : ℝ) + 1 + 1)
  set v := √((i : ℝ) + 1)
  have hv : 0 < v := by positivity
  have hu : 0 < u := by positivity
  have : (u + v) ^ 2 ≤ 8 * v ^ 2 := by nlinarith [sq_nonneg (u - v), i.cast_nonneg (α := ℝ)]
  have := mul_le_mul_of_nonneg_left this (sq_nonneg (u - v))
  have : (u - v) ^ 2 * (u + v) ^ 2 = 1 := by
    rw [← mul_pow, (by linarith : (u - v) * (u + v) = 1), one_pow]
  rw [← a, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hc hd]
