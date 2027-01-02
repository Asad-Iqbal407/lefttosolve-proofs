import FormalConjectures.ErdosProblems.«211»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @ldy985)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos211.erdos_211.variants.sharpness.lean

/-!
Shorter proof with points of the same kind as in the accepted proof: one point for each tangent `t a = tan (a * π / (2 * i + 1))`, and
three different points lie on a line if and only if `a + b + c = 0`.

What is different: the points are indexed by `ZMod (2 * i + 1)` instead of the integers from `-i` to `i`, so no representatives have
to be chosen and the third point of a line is simply `-(a + b)`. The lines without exactly three points are among the lines through the
points of `a` and `-(a + a)`, so there are at most `2 * i + 1` of them. The count of the pairs is the lemma
`Erdos211.ordered_pair_count` of the problem file.
-/

open Finset Real Erdos211 EuclideanGeometry Filter

theorem OMA.solution : type_of% @Erdos211.erdos_211.variants.sharpness := by
  classical
  have L {a b : ℝ²} (h : a 1 ≠ b 1) x :
      x ∈ line[ℝ, a, b] ↔ (x 0 - a 0) * (b 1 - a 1) = (b 0 - a 0) * (x 1 - a 1) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨r, rfl⟩
      simp [AffineMap.lineMap_apply]
      ring
    · intro e
      have := sub_ne_zero.2 h.symm
      refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply] <;> field_simp <;> linarith
  have K (i : ℕ) : ∃ S : Finset ℝ², #S = 2 * i + 1 ∧ (∀ l, IsLine l → #{x ∈ S | x ∈ l} ≤ 3) ∧
      #{l ∈ determinedLines S | ¬#{x ∈ S | x ∈ l} = 3} ≤ 2 * i + 1 := by
    have C (a : ℤ) : cos (a * π / (2 * i + 1)) ≠ 0 := fun h => by
      obtain ⟨k, h⟩ := cos_eq_zero_iff.1 h
      field_simp at h
      have : a * 2 = 2 * (2 * (k * i) + k + i) + 1 := by
        exact_mod_cast (by linarith : (a : ℝ) * 2 = 2 * (2 * (k * i) + k + i) + 1)
      omega
    have G {x y z} (a : cos x ≠ 0) (b : cos y ≠ 0) (c : cos z ≠ 0) :
        cos x * cos y * cos z * (tan x + tan y + tan z - tan x * tan y * tan z) = sin (x + y + z) := by
      simp only [tan_eq_sin_div_cos, sin_add, cos_add]
      field_simp
      ring
    let t (a : ZMod (2 * i + 1)) := tan ((a.cast : ℤ) * π / (2 * i + 1))
    have E a b c : a + b + c = 0 ↔ t a + t b + t c - t a * t b * t c = 0 := by
      have e : ((a.cast + b.cast + c.cast : ℤ) : ZMod (2 * i + 1)) = a + b + c := by
        push_cast
        simp only [ZMod.intCast_zmod_cast]
      have p := C a.cast
      have q := C b.cast
      have r := C c.cast
      rw [← e, ZMod.intCast_zmod_eq_zero_iff_dvd, ← mul_right_inj' (mul_ne_zero (mul_ne_zero p q) r),
        mul_zero, show _ * (_ - _) = sin ((a.cast + b.cast + c.cast : ℤ) * π / (2 * i + 1)) from
          (G p q r).trans (congrArg sin (by push_cast; ring)), sin_eq_zero_iff]
      refine exists_congr fun k => ?_
      rw [eq_div_iff (by positivity), mul_right_comm, mul_left_inj' pi_ne_zero, ← @Int.cast_inj ℝ]
      push_cast
      constructor <;> intro h <;> linarith
    have z : t 0 = 0 := by simp [t]
    have I : t.Injective := fun a b h => by
      have u := (E (-b) b 0).1 (by ring)
      have := (E a (-b) 0).2 (by rw [z] at *; linarith)
      linear_combination this
    let P a : ℝ² := !₂[t a / (1 + t a ^ 2), t a]
    have J : P.Injective := fun a b h => I (congrArg (· 1) h)
    have M {a b} (h : a ≠ b) c : P c ∈ line[ℝ, P a, P b] ↔ c = a ∨ c = b ∨ c = -(a + b) := by
      rw [L (I.ne h)]
      change (t c / (1 + t c ^ 2) - t a / (1 + t a ^ 2)) * (t b - t a) =
        (t b / (1 + t b ^ 2) - t a / (1 + t a ^ 2)) * (t c - t a) ↔ _
      rw [← sub_eq_zero, show _ - _ = (t a - t b) * (t c - t a) * (t c - t b) *
        (t a + t b + t c - t a * t b * t c) / ((1 + t a ^ 2) * (1 + t b ^ 2) * (1 + t c ^ 2)) by
          field_simp; ring, div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero, mul_eq_zero,
        mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, ← E, I.eq_iff, I.eq_iff, I.eq_iff,
        eq_neg_iff_add_eq_zero, add_comm c]
      tauto
    have R {a b} (h : a ≠ b) : #{x ∈ univ.image P | x ∈ line[ℝ, P a, P b]} = #{a, b, -(a + b)} := by
      rw [filter_image, card_image_of_injective _ J]
      congr 1
      ext c
      simp [M h]
    refine ⟨univ.image P, by simp [card_image_of_injective _ J, ZMod.card], fun l h => ?_, ?_⟩
    · by_contra! u
      obtain ⟨x, p, y, q, n⟩ := one_lt_card.1 (by omega : 1 < #{x ∈ univ.image P | x ∈ l})
      simp only [mem_filter, mem_image, mem_univ, true_and] at p q
      obtain ⟨⟨a, rfl⟩, p⟩ := p
      obtain ⟨⟨b, rfl⟩, q⟩ := q
      rw [← line_pair_eq h p q n, R (ne_of_apply_ne _ n)] at u
      exact u.not_ge card_le_three
    · refine (card_le_card (t := univ.image fun a => line[ℝ, P a, P (-(a + a))]) fun l h => ?_).trans
        (card_image_le.trans (by simp [ZMod.card]))
      obtain ⟨h, g⟩ := mem_filter.1 h
      obtain ⟨x, p, y, q, n, rfl⟩ := mem_determinedLines.1 h
      obtain ⟨a, _, rfl⟩ := mem_image.1 p
      obtain ⟨b, _, rfl⟩ := mem_image.1 q
      have n := ne_of_apply_ne _ n
      rw [R n] at g
      by_cases u : a = -(a + b)
      · exact mem_image.2 ⟨a, mem_univ _, by rw [show -(a + a) = b by linear_combination -u]⟩
      by_cases v : b = -(a + b)
      · exact mem_image.2 ⟨b, mem_univ _, by rw [show -(b + b) = a by linear_combination -v, Set.pair_comm]⟩
      · exact (g (card_eq_three.2 ⟨a, b, _, n, u, v, rfl⟩)).elim
  choose S s t r using K
  have q i := ordered_pair_count (S i)
  refine ⟨S, ?_, t, ?_⟩
  · simp only [s]
    exact tendsto_atTop_mono (fun i => by dsimp; omega) tendsto_id
  · have T := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2 |>.const_sub (1 / 6)
    rw [mul_zero, sub_zero] at T
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le T tendsto_const_nhds (fun i => ?_) fun i => ?_
    all_goals
      have q := q i
      rw [s, ← sum_filter_add_sum_filter_not _ fun l => #{x ∈ S i | x ∈ l} = 3,
        sum_const_nat fun l h => by rw [(mem_filter.1 h).2]] at q
      have a := sum_le_card_nsmul {l ∈ determinedLines (S i) | ¬#{x ∈ S i | x ∈ l} = 3}
        (fun l => #{x ∈ S i | x ∈ l} * (#{x ∈ S i | x ∈ l} - 1)) 6 fun l h => by
          have := t i l (isLine_of_mem_determinedLines (mem_filter.1 h).1)
          exact Nat.mul_le_mul this (Nat.sub_le_sub_right this 1)
      have r := r i
      dsimp only
      rw [s]
      generalize #{l ∈ determinedLines (S i) | #{x ∈ S i | x ∈ l} = 3} = W at *
      generalize #{l ∈ determinedLines (S i) | ¬#{x ∈ S i | x ∈ l} = 3} = V at *
      rw [Nat.add_sub_cancel] at q
      have p : ((2 * i + 1) * (2 * i) : ℝ) ≤ W * 6 + (2 * i + 1) * 6 := by
        exact_mod_cast (by simp at a q; omega : (2 * i + 1) * (2 * i) ≤ W * 6 + (2 * i + 1) * 6)
      have o : (W * 6 : ℝ) ≤ (2 * i + 1) * (2 * i) := by
        exact_mod_cast (by simp at q; omega : W * 6 ≤ (2 * i + 1) * (2 * i))
      push_cast
    · have v : 1 ≤ 1 / ((i : ℝ) + 1) * (2 * i + 1) := by
        rw [one_div_mul_eq_div, one_le_div (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) i]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right v (by positivity : (0 : ℝ) ≤ 2 * i + 1)]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
