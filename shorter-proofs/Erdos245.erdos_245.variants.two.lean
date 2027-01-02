import FormalConjectures.ErdosProblems.«245»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos245.erdos_245.variants.two.lean

/-!
Shorter proof. Like the accepted proof it compares the growth of `A + A` in the gaps of `A` with a slope `α` that `A` itself keeps from its
first element on.

Notation: `c B n` is the number of elements of `B` in `[1, n]`, taken as `Nat.count`, and `m + 1` is the first positive element of `A`.
Since `A` has density zero, `d / (c A (m + d) - 1)` is unbounded, so `Filter.frequently_high_scores` gives arbitrarily large `N`
where it is larger than at all earlier places. With `α = (c A (m + N) - 1) / N` this means `1 + α * (d - K) ≤ c A (m + d)` for all
`d ≤ N` (`H`). Strong induction from one element `p + 1` of `A` to the next, with the sums of `p + 1` and the elements of `A`
in between, gives `c A n + α * (n - m - K * c A n) ≤ c (A + A) (n + m + 1)` (`I`), and `n = m + N` gives the ratio two.
-/

open Filter Nat
open scoped Pointwise Topology

theorem OMA.solution : type_of% @Erdos245.erdos_245.variants.two := by
  classical
  intro A h f
  let c (B : Set ℕ) := count fun k => k + 1 ∈ B
  have e B n : (B ∩ Set.Icc 1 n).ncard = c B n := by
    rw [show c B n = _ from count_eq_card_filter_range _ _, 
      ← Finset.card_image_of_injective _ (add_left_injective 1), ← Set.ncard_coe_finset]
    congr 1
    ext x
    cases x <;> simp [and_comm, Nat.succ_le_iff]
  simp only [e] at f ⊢
  have i : {k | k + 1 ∈ A}.Infinite := fun i =>
    h (((i.image (· + 1)).insert 0).subset fun x _ => by cases x <;> simp_all)
  have w := nth_mem_of_infinite i
  have S {a b} (h : a + 1 ∈ A) (l : a < b) : c A a < c A b := count_strict_mono h l
  have v n : c A (nth _ n) = n := count_nth_of_infinite i n
  have W : Tendsto (c A) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨_, fun n l => (v b).ge.trans (count_monotone _ l)⟩
  let m := nth (fun k => k + 1 ∈ A) 0
  have s a b : c A (a + b) ≤ c A a + b := by
    simp only [c, count_add]
    exact Nat.add_le_add_left (count_le _) _
  have W := W.comp (tendsto_atTop_mono (Nat.le_add_left · m) tendsto_id)
  obtain ⟨K, k⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (W.eventually_gt_atTop 1))
  let u (d : ℕ) : ℝ := d / (c A (m + d) - 1)
  have U : Tendsto u atTop atTop := by
    have a : Tendsto (fun d : ℕ => (c A (m + d) - 1 : ℝ) / d) atTop (𝓝[>] 0) := by
      have g : ∀ᶠ d : ℕ in atTop, 0 < (c A (m + d) - 1 : ℝ) / d :=
        eventually_atTop.2 ⟨K, fun d o => by
          have := k d o
          exact div_pos (sub_pos.2 (by exact_mod_cast this.2)) (by exact_mod_cast this.1)⟩
      have f := (f.comp tendsto_natCast_atTop_atTop).add (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
      rw [add_zero] at f
      refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero' (g.mono fun _ => le_of_lt) (.of_forall fun d => ?_) f, g⟩
      have : (c A (m + d) : ℝ) ≤ c A d + m := by exact_mod_cast add_comm m d ▸ s d m
      simp only [Function.comp, floor_natCast, ← add_div]
      gcongr
      linarith
    simpa [u, Pi.inv_def] using a.inv_tendsto_nhdsGT_zero
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z y => le_limsup_of_frequently_le' ?_
  have y : 0 < 2 - z := sub_pos.2 ((@EReal.coe_lt_coe_iff z 2).1 y)
  refine (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (2 * m + 1))).frequently
    (((frequently_high_scores U).and_eventually ((eventually_ge_atTop K).and
      ((U.eventually_ge_atTop (2 * K / (2 - z))).and
        ((tendsto_natCast_atTop_atTop.comp W).eventually_ge_atTop ((4 * m + 6) / (2 - z)))))).mono ?_)
  rintro N ⟨x, a, b, d⟩
  obtain ⟨n, g⟩ := k N a
  have n : (0 : ℝ) < N := by exact_mod_cast n
  have g : 0 < (c A (m + N) - 1 : ℝ) := sub_pos.2 (by exact_mod_cast g)
  let α := (c A (m + N) - 1 : ℝ) / N
  have p : 0 < α := div_pos g n
  have q : α * N = c A (m + N) - 1 := div_mul_cancel₀ _ n.ne'
  have H d (l : 0 < d) (r : d ≤ N) : 1 + α * (d - K) ≤ c A (m + d) := by
    have := S (w 0) (by omega : m < m + d)
    have : (1 : ℝ) ≤ c A (m + d) := by exact_mod_cast (by omega : 1 ≤ c A (m + d))
    rcases le_total d K with o | o
    · have : (d : ℝ) ≤ K := by exact_mod_cast o
      nlinarith
    · have t : u d ≤ u N := r.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (x d h).le
      rw [div_le_div_iff₀ (sub_pos.2 (by exact_mod_cast (k d o).2)) g, ← q] at t
      have : α * d ≤ c A (m + d) - 1 := le_of_mul_le_mul_right (by linarith) n
      nlinarith [cast_nonneg (α := ℝ) K]
  have I n (l : n ≤ m + N) : c A n + α * (n - m - K * c A n) ≤ c (A + A) (n + m + 1) := by
    induction n using Nat.strong_induction_on with | _ n j
    rcases t : c A n with _ | r
    · have : n ≤ m := not_lt.1 fun o => by have := S (w 0) o; omega
      have : (n : ℝ) ≤ m := by exact_mod_cast this
      have := cast_nonneg (α := ℝ) (c (A + A) (n + m + 1))
      push_cast
      nlinarith
    · have o := nth_lt_of_lt_count (by omega : r < c A n)
      have p' := nth_monotone i (Nat.zero_le r)
      have q := j _ o (by omega)
      rw [v] at q
      have w := w r
      generalize nth _ r = p at *
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt o
      have a : c (A + A) (p + m + 1) + c A (m + (d + 1)) ≤ c (A + A) (p + d + 1 + m + 1) := by
        have : count (fun k => k + 1 ∈ A) m = 0 := v 0
        simp only [c]
        rw [show p + d + 1 + m + 1 = p + m + 1 + (d + 1) by omega, count_add _ (p + m + 1),
          count_add _ m, this, zero_add]
        exact Nat.add_le_add_left (count_mono_left fun k _ h =>
          ⟨p + 1, w, m + k + 1, h, by dsimp; omega⟩) _
      have a : (c (A + A) (p + m + 1) + c A (m + (d + 1)) : ℝ) ≤ c (A + A) (p + d + 1 + m + 1) := by
        exact_mod_cast a
      have := H (d + 1) (by omega) (by omega)
      push_cast at *
      linarith
  have I := I _ le_rfl
  have M : c A (m + N) ≤ c A (N + (2 * m + 1)) := count_monotone _ (by omega)
  have s := s (m + N) (m + 1)
  rw [show m + N + m + 1 = N + (2 * m + 1) by omega] at I
  rw [show m + N + (m + 1) = N + (2 * m + 1) by omega] at s
  simp only [Function.comp, floor_natCast] at d ⊢
  have M : (c A (m + N) : ℝ) ≤ c A (N + (2 * m + 1)) := by exact_mod_cast M
  have s : (c A (N + (2 * m + 1)) : ℝ) ≤ c A (m + N) + (m + 1) := by exact_mod_cast s
  rw [div_le_iff₀ y] at d
  have b : 2 * (K * α) ≤ 2 - z := by
    rw [div_le_div_iff₀ y g, ← q] at b
    exact le_of_mul_le_mul_right (by linarith) n
  have : z ≤ (c (A + A) (N + (2 * m + 1)) : ℝ) / c A (N + (2 * m + 1)) := by
    rw [le_div_iff₀ (by linarith)]
    push_cast at I
    nlinarith
  exact (EReal.coe_le_coe_iff.2 this).trans_eq (by simp [EReal.coe_div, EReal.coe_coe_eq_natCast])
