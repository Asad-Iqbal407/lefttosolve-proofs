import FormalConjectures.ErdosProblems.«668»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @TheWaler)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos668.erdos_668.parts.ii.lean

/-!
Shorter proof of the same fact as in the accepted proof: two sets of four points with at least five unit distances are
congruent.

What is different: a point set of four points is the image of `Fin 4`, and its unit distances are six terms (`N`), so five of
them give two unit triangles with a common side (`H`). A translation and a reflection move this side to the one of the other
set. Each of the two other points goes to one of the two points at distance one from both ends, by
`EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two`, so no coordinates are needed here.
-/

open Finset EuclideanGeometry

theorem D (a b : ℝ²) : dist s(a, b).out.1 s(a, b).out.2 = dist a b := by
  obtain ⟨p, q⟩ | ⟨p, q⟩ := Sym2.eq_iff.1 (Quot.out_eq s(a, b))
  exacts [congrArg₂ dist p q, (congrArg₂ dist p q).trans (dist_comm ..)]

theorem N (f : Fin 4 ↪ ℝ²) : unitDistNum (univ.map f) = ∑ p ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4)), if dist (f p.1) (f p.2) = 1 then 1 else 0 := by
  rw [unitDistNum, sym2_map, card_filter, sum_map, (by decide : (univ : Finset (Fin 4)).sym2 = {s(0, 0), s(1, 1), s(2, 2), s(3, 3), s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)})]
  simp [D, -sum_boole]

theorem H {S : Finset ℝ²} (h : #S = 4) (g : 5 ≤ unitDistNum S) : ∃ u v s t, dist u v = 1 ∧ dist s u = 1 ∧ dist t u = 1 ∧ dist s v = 1 ∧ dist t v = 1 ∧ s ≠ t ∧ (S : Set ℝ²) = {u, v, s, t} := by
  obtain ⟨f, rfl⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin 4) (by simp [h] : Fintype.card (Fin 4) = #S)
  have q : ∃ u v s t, ({u, v, s, t} : Finset (Fin 4)) = univ ∧ s ≠ t ∧ dist (f u) (f v) = 1 ∧ dist (f s) (f u) = 1 ∧ dist (f t) (f u) = 1 ∧ dist (f s) (f v) = 1 ∧ dist (f t) (f v) = 1 := by
    rw [N] at g
    simp [-sum_boole] at g
    by_contra! q
    have := q 0 1 2 3 (by decide) (by decide)
    have := q 0 2 1 3 (by decide) (by decide)
    have := q 0 3 1 2 (by decide) (by decide)
    have := q 1 2 0 3 (by decide) (by decide)
    have := q 1 3 0 2 (by decide) (by decide)
    have := q 2 3 0 1 (by decide) (by decide)
    clear q
    simp only [dist_comm] at *
    split_ifs at g <;> first | omega | simp_all
  obtain ⟨u, v, s, t, e, n, a, b, c, d, k⟩ := q
  exact ⟨_, _, _, _, a, b, c, d, k, f.injective.ne n, by simp [← e, Set.image_insert_eq]⟩

theorem OMA.solution : type_of% @Erdos668.erdos_668.parts.ii := by
  intro h
  obtain ⟨A, B, a, b, c, d, e⟩ := h 4 (by simp)
  have L : 5 ≤ Erdos90.maxUnitDistances 4 := by
    let f : Fin 4 ↪ ℝ² := ⟨![!₂[0, 0], !₂[1, 0], !₂[1 / 2, √3 / 2], !₂[3 / 2, √3 / 2]], fun i j h => by
      have := congr($h 0)
      fin_cases i <;> fin_cases j <;> simp at this ⊢ <;> norm_num at this⟩
    have a : f 0 = !₂[0, 0] := rfl
    have b : f 1 = !₂[1, 0] := rfl
    have c : f 2 = !₂[1 / 2, √3 / 2] := rfl
    have d : f 3 = !₂[3 / 2, √3 / 2] := rfl
    refine le_csSup_of_le (Erdos90.unitDistanceCounts_BddAbove 4) ⟨univ.map f, by simp, rfl⟩ ?_
    rw [N]
    simp [-sum_boole, a, b, c, d, EuclideanSpace.dist_eq, Real.dist_eq]
    norm_num [div_pow]
  obtain ⟨u, v, s, t, h, i, j, k, l, m, p⟩ := H a (c ▸ L)
  obtain ⟨u', v', s', t', h', i', j', k', l', m', p'⟩ := H b (d ▸ L)
  let F := ((IsometryEquiv.addRight (-u)).trans (ℝ ∙ (v + -u - (v' - u')))ᗮ.reflection.toIsometryEquiv).trans (.addRight u')
  have x : F u = u' := by simp [F]
  have y : F v = v' := by
    have := Submodule.reflection_sub (v := v + -u) (w := v' - u') (by rw [← sub_eq_add_neg, ← dist_eq_norm, ← dist_eq_norm, dist_comm, h, dist_comm, h'])
    simp [F, this]
  have z w (a : dist w u = 1) (b : dist w v = 1) := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) (dist_pos.1 (h' ▸ one_pos)) m' i' j' (by rw [← x, F.dist_eq, a]) k' l' (by rw [← y, F.dist_eq, b] : dist (F w) v' = 1)
  refine e ⟨F, ?_⟩
  have := F.injective.ne m
  rw [p, p']
  simp only [Set.image_insert_eq, Set.image_singleton, x, y]
  obtain o | o := z s i k <;> obtain r | r := z t j l <;> simp_all [Set.pair_comm]
