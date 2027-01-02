import FormalConjectures.ErdosProblems.«210»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @marcusbuffett)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos210.erdos_210.variants.even_upper_bound.lean

/-!
Shorter write-up of the accepted proof, with the same kind of points: `m` points on the parabola `x = y ^ 2` and `m` points on the line
`x = -1`, with tangents of equidistant angles as second coordinates.

What is different: the points `P i` and `Q i` are indexed by all integers `i` and depend only on `i` modulo `m`, and one lemma (`r`)
treats both families. The line through `P i` and `Q j` also contains `P (j - i)`, so an ordinary line is one of the `m` lines through
`P i` and `Q (i + i)` (`N`, `V`).
-/

open Finset Real EuclideanGeometry Filter

theorem OMA.solution : type_of% @Erdos210.erdos_210.variants.even_upper_bound := by
  filter_upwards [eventually_ge_atTop 6] with n h
  rintro ⟨m, rfl⟩
  classical
  have M : (m : ℝ) ≠ 0 := by norm_cast; omega
  let A (j : ℤ) : ℝ := j * π / (4 * m)
  have c {j} (h : cos (A j) = 0) : ∃ k : ℤ, j = 4 * (m * k) + 2 * m := by
    obtain ⟨k, h⟩ := cos_eq_zero_iff.1 h
    simp only [A] at h
    field_simp at h
    exact ⟨k, by exact_mod_cast (by linarith : (j : ℝ) = 4 * (m * k) + 2 * m)⟩
  let J := Ico (0 : ℤ) m
  have z {α : Type} [DecidableEq α] {f : ℤ → α} (h : ∀ i j, i ≡ j [ZMOD m] → f i = f j) x :
      x ∈ J.image f ↔ ∃ i, f i = x :=
    ⟨fun h => by simp at h; grind, fun ⟨i, e⟩ => mem_image.2 ⟨i % m, mem_Ico.2
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, e ▸ h _ _ (Int.mod_modEq _ _)⟩⟩
  let R (x : ℝ → ℝ) (d k : ℤ) : ℝ² := !₂[x (tan (A (4 * k + d))), tan (A (4 * k + d))]
  have r x {d} (g : ∀ k, cos (A (4 * k + d)) ≠ 0) :
      (∀ i j, R x d i 1 = R x d j 1 → i ≡ j [ZMOD m]) ∧
      (∀ i j, i ≡ j [ZMOD m] → R x d i = R x d j) ∧ #(J.image (R x d)) = m := by
    have a i j (h : R x d i 1 = R x d j 1) : i ≡ j [ZMOD m] := by
      have h : tan (A (4 * i + d)) = tan (A (4 * j + d)) := h
      rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_eq_div_iff (g _) (g _)] at h
      obtain ⟨k, h⟩ := c (j := 4 * i - 4 * j + 2 * m) (by
        rw [show A (4 * i - 4 * j + 2 * m) = A (4 * i + d) - A (4 * j + d) + π / 2 by
          simp only [A]; push_cast; field_simp; ring, cos_add_pi_div_two, sin_sub]
        linarith)
      exact (Int.modEq_iff_dvd.2 ⟨k, by omega⟩).symm
    refine ⟨a, fun i j h => ?_, ?_⟩
    · obtain ⟨k, h⟩ := Int.modEq_iff_dvd.1 h
      have : A (4 * j + d) = A (4 * i + d) + k * π := by
        rw [show j = i + m * k by omega]
        simp only [A]
        push_cast
        field_simp
        ring
      simp only [R, this, tan_add_int_mul_pi]
    · rw [card_image_of_injOn, Int.card_Ico]
      · simp
      · intro i p j q h
        have := a i j (by simp only [h])
        have p := mem_Ico.1 p
        have q := mem_Ico.1 q
        rwa [Int.ModEq, Int.emod_eq_of_lt p.1 p.2, Int.emod_eq_of_lt q.1 q.2] at this
  have p k : cos (A (4 * k + 1)) ≠ 0 := fun h => by obtain ⟨l, h⟩ := c h; omega
  have q k : cos (A (4 * k + (2 + 2 * m))) ≠ 0 := fun h => by obtain ⟨l, h⟩ := c h; omega
  let P := R (· ^ 2) 1
  let Q := R (fun _ => -1) (2 + 2 * m)
  obtain ⟨p₁, p₂, p₃⟩ : (∀ i j, P i 1 = P j 1 → i ≡ j [ZMOD m]) ∧
    (∀ i j, i ≡ j [ZMOD m] → P i = P j) ∧ #(J.image P) = m := r (· ^ 2) p
  obtain ⟨q₁, q₂, q₃⟩ : (∀ i j, Q i 1 = Q j 1 → i ≡ j [ZMOD m]) ∧
    (∀ i j, i ≡ j [ZMOD m] → Q i = Q j) ∧ #(J.image Q) = m := r (fun _ => -1) q
  have P0 i : P i 0 = P i 1 ^ 2 := rfl
  have Q0 i : Q i 0 = -1 := rfl
  have D i j : P i ≠ Q j := fun h => by
    have := P0 i
    rw [h, Q0] at this
    nlinarith
  have t {x y} (a : cos x ≠ 0) (b : cos y ≠ 0) (c : cos (x + y + π / 2) ≠ 0) :
      (tan x + tan y) * tan (x + y + π / 2) = tan x * tan y - 1 := by
    rw [cos_add_pi_div_two, sin_add, neg_ne_zero] at c
    rw [tan_eq_sin_div_cos (x + y + π / 2), sin_add_pi_div_two, cos_add_pi_div_two, cos_add, sin_add,
      tan_eq_sin_div_cos x, tan_eq_sin_div_cos y, div_neg]
    field_simp
    ring
  have E i j : (P i 1 + P j 1) * Q (i + j) 1 = P i 1 * P j 1 - 1 := by
    have c := q (i + j)
    change (tan _ + tan _) * tan _ = tan _ * tan _ - 1
    rw [show A (4 * (i + j) + (2 + 2 * m)) = A (4 * i + 1) + A (4 * j + 1) + π / 2 by
      simp only [A]; push_cast; field_simp; ring] at *
    exact t (p i) (p j) c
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
  let S := J.image P ∪ J.image Q
  have s x : x ∈ S ↔ (∃ i, P i = x) ∨ ∃ i, Q i = x := by rw [mem_union, z p₂, z q₂]
  have s₁ i : P i ∈ S := (s _).2 (.inl ⟨i, rfl⟩)
  have s₂ i : Q i ∈ S := (s _).2 (.inr ⟨i, rfl⟩)
  have U : #S = m + m := by
    rw [card_union_of_disjoint, p₃, q₃]
    refine disjoint_left.2 fun x a b => ?_
    obtain ⟨i, rfl⟩ := (z p₂ _).1 a
    obtain ⟨j, h⟩ := (z q₂ _).1 b
    exact D _ _ h.symm
  let G i := line[ℝ, P i, Q (i + i)]
  have X {l : AffineSubspace ℝ ℝ²} (h : #{x ∈ S | x ∈ l} = 2) {a b c} (a₁ : a ∈ S) (b₁ : b ∈ S)
      (c₁ : c ∈ S) (a₂ : a ∈ l) (b₂ : b ∈ l) (c₂ : c ∈ l) : a = b ∨ a = c ∨ b = c := by
    by_contra! u
    exact (two_lt_card.2 ⟨a, mem_filter.2 ⟨a₁, a₂⟩, b, mem_filter.2 ⟨b₁, b₂⟩, c, mem_filter.2 ⟨c₁, c₂⟩, u⟩).ne' h
  have N i j (h : #{x ∈ S | x ∈ line[ℝ, P i, Q j]} = 2) : line[ℝ, P i, Q j] ∈ J.image G := by
    rw [z fun i j h => by simp only [G, p₂ i j h, q₂ _ _ (h.add h)]]
    have e : i + (j - i) = j := by ring
    by_cases u : P i 1 = P (j - i) 1
    · exact ⟨i, by simp only [G, q₂ _ _ ((p₁ _ _ u).add_left i), e]⟩
    · have v : Q j ∈ line[ℝ, P i, P (j - i)] := by
        have := E i (j - i)
        rw [e] at this
        rw [L u, P0, P0, Q0]
        linear_combination (P i 1 - P (j - i) 1) * this
      have w := affineSpan_pair_eq_of_right_mem_of_ne v (D i j).symm
      rcases X h (s₁ i) (s₂ j) (s₁ (j - i)) (left_mem_affineSpan_pair _ _ _)
        (right_mem_affineSpan_pair _ _ _) (w ▸ right_mem_affineSpan_pair _ _ _) with h | h | h
      · exact (D _ _ h).elim
      · exact (u (by rw [h])).elim
      · exact (D _ _ h.symm).elim
  have V : #(ordinaryLines S) ≤ #(J.image G) := card_le_card fun l h => by
    obtain ⟨⟨a, a₁, b, b₁, n, rfl⟩, h⟩ := mem_ordinaryLines.1 h
    have l := left_mem_affineSpan_pair ℝ a b
    have r := right_mem_affineSpan_pair ℝ a b
    rcases (s a).1 a₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases (s b).1 b₁ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have u : P i 1 ≠ P j 1 := fun h => n (p₂ _ _ (p₁ _ _ h))
      have := X h a₁ b₁ (s₂ (i + j)) l r (by
        rw [L u, P0, P0, Q0]
        linear_combination (P i 1 - P j 1) * E i j)
      simp [n, D] at this
    · exact N i j h
    · rw [Set.pair_comm] at *
      exact N j i h
    · have := card_le_card (show J.image Q ⊆ {x ∈ S | x ∈ line[ℝ, Q i, Q j]} from fun x h => by
        obtain ⟨k, rfl⟩ := (z q₂ _).1 h
        exact mem_filter.2 ⟨s₂ k, by rw [L fun h => n (q₂ _ _ (q₁ _ _ h))]; simp [Q0]⟩)
      omega
  have K : #(J.image G) ≤ m := card_image_le.trans (by simp [J])
  have := Erdos210.f_le U fun h => by
    have u : Q 0 1 ≠ Q 1 1 := fun h => by
      have := Int.le_of_dvd one_pos (Int.modEq_iff_dvd.1 (q₁ _ _ h))
      omega
    have := (L u _).1 (h.mem_affineSpan_of_mem_of_ne (s₂ 0) (s₂ 1) (s₁ 0) fun h => u (by rw [h]))
    rw [P0, Q0, Q0] at this
    have := sub_ne_zero.2 u.symm
    have : P 0 1 ^ 2 - -1 = 0 := by simp_all
    nlinarith
  omega
