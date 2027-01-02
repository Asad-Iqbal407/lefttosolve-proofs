import FormalConjectures.ErdosProblems.«1130»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @koolkao)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1130.erdos_1130.variants.erdos_sqrt.lean

/-!
Shorter proof of a theorem of Erdős [Er47, Theorem 2].

The idea is the one of the accepted proof. If the maximum is at least `√n` on every gap, then by Cauchy and Schwarz
`P = ∑ k, l k ^ 2 - 1` is nonnegative at a point of each gap. The top coefficient of `P` is positive. But it is also the
divided difference of `P` at the nodes and these points, where `P` vanishes at the nodes and the points have negative
weights. Here Mathlib's `Lagrange.coeff_eq_sum` gives the divided difference, and the sign of a weight is found by pairing
each node with the point next to it.
-/

open Erdos1129 Finset Polynomial

theorem OMA.solution : type_of% @Erdos1130.erdos_1130.variants.erdos_sqrt := by
  rintro (_ | _ | m) hn x ⟨hx, -⟩
  · omega
  · omega
  let l k := Lagrange.basis univ x k
  have e k j : (l k).eval (x j) = if k = j then 1 else 0 := by
    split_ifs with h
    · exact h ▸ Lagrange.eval_basis_self hx.injective.injOn (mem_univ _)
    · exact Lagrange.eval_basis_of_ne h (mem_univ _)
  have d k : (l k).natDegree = m + 1 := by simp [l, Lagrange.natDegree_basis hx.injective.injOn]
  by_contra! h
  have (i : Fin (m + 1)) : ∃ t ∈ Set.Icc (x i.castSucc) (x i.succ), √(m + 1 + 1 : ℕ) ≤ lebesgueFunction x t := by
    obtain ⟨t, ht, q⟩ := isCompact_Icc.exists_sSup_image_eq (Set.nonempty_Icc.2 (hx i.castSucc_lt_succ).le)
      (continuous_finsetSum _ fun k _ => (l k).continuous.abs).continuousOn
    have e1 : extendedNodes x (i + 1) = x i.castSucc := dif_pos ⟨by omega, by omega⟩
    have e2 : extendedNodes x (i + 1 + 1) = x i.succ := dif_pos ⟨by omega, by omega⟩
    refine ⟨t, ht, (h.trans (ciInf_le (Set.finite_range _).bddBelow ⟨i + 1, by omega⟩)).trans_eq (.trans ?_ q)⟩
    rw [gapMax, e1, e2]
    rfl
  choose Y hY h using this
  have N i j : x j ≠ Y i := fun q => by
    have := h i
    rw [← q] at this
    simp [lebesgueFunction, show ∀ k, (Lagrange.basis univ x k).eval (x j) = _ from (e · j), apply_ite, Real.sqrt_le_iff] at this
    linarith [m.cast_nonneg (α := ℝ)]
  have a i : x i.castSucc < Y i := (hY i).1.lt_of_ne (N i _)
  have b i : Y i < x i.succ := (hY i).2.lt_of_ne (N i _).symm
  have M : StrictMono Y := fun i j q => (b i).trans ((hx.monotone (Fin.succ_le_castSucc_iff.2 q)).trans_lt (a j))
  let P := ∑ k, l k ^ 2 - 1
  have q : P.natDegree ≤ 2 * (m + 1) := (natDegree_sub_le_of_le (natDegree_sum_le_of_forall_le _ _ fun k _ =>
    natDegree_pow_le_of_le 2 (d k).le) natDegree_one.le).trans (by simp)
  have c := Lagrange.coeff_eq_sum (s := univ) (hx.injective.sumElim M.injective fun j i => N i j).injOn (P := P)
    ((degree_le_of_natDegree_le q).trans_lt (by simp; norm_cast; omega))
  rw [Fintype.sum_sum_type, sum_eq_zero fun j _ => by simp [P, eval_finsetSum, e], zero_add] at c
  refine (c.trans_le (sum_nonpos fun i _ => div_nonpos_of_nonneg_of_nonpos ?_ ?_)).not_gt ?_
  · have q := (Real.sqrt_le_iff.1 (h i)).2.trans sq_sum_le_card_mul_sum_sq
    simp only [sq_abs, card_univ, Fintype.card_fin] at q
    simpa [P, eval_finsetSum] using le_of_mul_le_mul_left ((mul_one _).trans_le q) (by positivity)
  · have : 0 < ∏ j, Function.update (fun j => Y i - Sum.elim x Y j) (.inr i) (-1) j := by
      rw [Fintype.prod_sum_type, Fin.prod_univ_succAbove _ i.castSucc, mul_assoc, ← prod_mul_distrib]
      refine mul_pos (by simpa using a i) (prod_pos fun j _ => ?_)
      obtain q | rfl | q := lt_trichotomy j i
      · simpa [q.ne, Fin.succAbove_castSucc_of_lt _ _ q] using mul_pos (sub_pos.2 ((a j).trans (M q))) (sub_pos.2 (M q))
      · simpa using b j
      · simpa [q.ne', Fin.succAbove_castSucc_of_le _ _ q.le] using mul_pos_of_neg_of_neg (sub_neg.2 ((M q).trans (b j))) (sub_neg.2 (M q))
    rw [prod_update_of_mem (mem_univ _), ← erase_eq] at this
    simpa using this.le
  · rw [show #(univ : Finset (Fin (m + 1 + 1) ⊕ Fin (m + 1))) - 1 = 2 * (m + 1) by simp; omega]
    simp only [P, coeff_sub, finsetSum_coeff, coeff_pow_of_natDegree_le (d _).le, coeff_one]
    simp only [show ¬2 * (m + 1) = 0 by omega, if_false, sub_zero]
    exact sum_pos (fun k _ => pow_two_pos_of_ne_zero (d k ▸ leadingCoeff_ne_zero.2 (Lagrange.basis_ne_zero hx.injective.injOn (mem_univ k)))) univ_nonempty
