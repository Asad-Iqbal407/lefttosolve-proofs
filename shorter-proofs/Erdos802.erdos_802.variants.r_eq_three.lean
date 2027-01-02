import FormalConjectures.ErdosProblems.«802»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @senamakel)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos802.erdos_802.variants.r_eq_three.lean

/-!
Shorter proof of the theorem of Ajtai, Komlós and Szemerédi [AKS80], with the constant `1 / 16`.

The accepted proof is an induction with a potential function. This one averages over all independent subsets `I` of the
set `W` of vertices with degree at most `2 * t`. For a vertex `v`, fix the part of `I` outside `v` and its neighbours.
Then `I` contains either `v` or any subset of a set `X` of neighbours, which is independent as `G` has no triangle. So
`2 * t * [v ∈ I] + #(neighbours of v in I)` is at least `log (2 * t) / 2` on average. Sum over `v ∈ W`.

This argument is not new. To my knowledge it goes back to Shearer [Sh95] and Alon [Al96b], both listed in the problem
file, and is also in the book of Alon and Spencer; I did not have these texts at hand to check the exact source.
-/

open Finset Real
open scoped Classical

theorem OMA.solution : type_of% @Erdos802.erdos_802.variants.r_eq_three := by
  refine ⟨1 / 16, by norm_num, fun n G hG => ?_⟩
  have e : ((G.averageDegree : ℚ) : ℝ) = (∑ v, (G.degree v : ℝ)) / n := by simp [SimpleGraph.averageDegree]
  rw [e]
  set t := (∑ v, (G.degree v : ℝ)) / n
  have p : 0 ≤ t := by positivity
  obtain h | h := le_total t 1
  · have := div_nonpos_of_nonpos_of_nonneg (log_nonpos p h) p
    have : 1 / 16 * (log t / t) * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact this.trans (by positivity)
  let W : Finset (Fin n) := {v | (G.degree v : ℝ) ≤ 2 * t}
  have w : (n : ℝ) ≤ 2 * #W := by
    have := sum_le_sum fun v (_ : v ∈ univ) => (by split_ifs <;> linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ G.degree v)] : 2 * t - (if (G.degree v : ℝ) ≤ 2 * t then 2 * t else 0) ≤ G.degree v)
    have : ∑ v, (G.degree v : ℝ) = t * n := (div_mul_cancel₀ _ fun h => by simp [t, h] at *; linarith).symm
    simp [← sum_filter] at *
    nlinarith
  let P : Finset (Finset (Fin n)) := {I ∈ W.powerset | ∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b}
  let f v (I : Finset (Fin n)) : ℝ := (if v ∈ I then 2 * t else 0) + #{u ∈ I | G.Adj v u}
  have K v (hv : v ∈ W) : 0 ≤ ∑ I ∈ P, (2 * f v I - log (2 * t)) := by
    let h (I : Finset (Fin n)) : Finset (Fin n) := {u ∈ I | u ≠ v ∧ ¬G.Adj v u}
    rw [← sum_fiberwise_of_maps_to fun I => mem_image_of_mem h]
    refine sum_nonneg fun H hH => ?_
    have ⟨J, hJ, e⟩ := mem_image.1 hH
    let X : Finset (Fin n) := {u ∈ W | G.Adj v u ∧ ∀ w ∈ H, ¬G.Adj u w}
    have T a b (h : G.Adj v a) (i : G.Adj v b) (j : G.Adj a b) := hG {v, a, b} (SimpleGraph.is3Clique_triple_iff.2 ⟨h, i, j⟩)
    have s := G.adj_comm
    have E : {I ∈ P | h I = H} = insert (insert v H) (X.powerset.image (H ∪ ·)) := by
      ext I
      simp only [P, mem_filter, mem_powerset, mem_insert, mem_image] at hJ ⊢
      refine ⟨fun ⟨hI, e⟩ => ?_, ?_⟩
      · by_cases v ∈ I
        · left
          ext
          grind
        · exact .inr ⟨{u ∈ I | G.Adj v u}, by grind, by grind⟩
      · rintro (rfl | ⟨S, hS, rfl⟩) <;> grind
    rw [E, sum_insert (by grind), sum_image fun S hS S' hS' e => by ext x; have := congr(x ∈ $e); grind]
    have q : 2 * ∑ S ∈ X.powerset, #S = #X * 2 ^ #X := by
      rw [sum_powerset_apply_card fun k => k]
      simp only [smul_eq_mul, mul_comm (Nat.choose _ _), Nat.sum_range_mul_choose]
      cases #X <;> simp [pow_succ]
      ring
    have a : 2 * t ≤ f v (insert v H) := by simp [f]
    have b := sum_le_sum fun S (hS : S ∈ X.powerset) => (by simp [f]; exact (Nat.cast_le.2 (card_le_card (by grind))).trans (le_add_of_nonneg_left (by positivity)) : (#S : ℝ) ≤ f v (H ∪ S))
    have l := log_le_sub_one_of_pos (by positivity : 0 < 2 * t / 2 ^ #X)
    rw [log_div (by positivity) (by positivity), log_pow, div_sub_one (by positivity), le_div_iff₀ (by positivity)] at l
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_powerset]
    rify at q
    simp
    have : (#X * 2 ^ #X : ℝ) * log 2 ≤ #X * 2 ^ #X := mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 2 * t), pow_pos (two_pos : (0 : ℝ) < 2) #X]
  have ⟨I, hI, k⟩ := exists_le_of_sum_le (s := P) ⟨∅, by simp [P]⟩ (sum_const_zero.trans_le ((sum_nonneg K).trans_eq sum_comm) : ∑ I ∈ P, (0 : ℝ) ≤ ∑ I ∈ P, ∑ v ∈ W, (2 * f v I - log (2 * t)))
  simp only [P, mem_filter, mem_powerset] at hI
  have α : (#I : ℝ) ≤ G.indepNum := mod_cast SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb _ => hI.2 a ha b hb
  have u := sum_le_card_nsmul I (fun u => (#{v ∈ W | G.Adj v u} : ℝ)) (2 * t) fun u hu => by
    refine (Nat.cast_le.2 ?_).trans (mem_filter.1 (hI.1 hu)).2
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card fun v h => by simpa [G.adj_comm] using (mem_filter.1 h).2
  have c := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := I) G.Adj
  rify [bipartiteAbove, bipartiteBelow] at c
  simp [← mul_sum, f, sum_add_distrib, c, inter_eq_right.2 hI.1] at k u
  have := log_le_log (by linarith) (by linarith : t ≤ 2 * t)
  have := log_nonneg h
  rw [(by ring : 1 / 16 * (log t / t) * n = n * log t / (16 * t)), div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right w this, mul_nonneg (#W).cast_nonneg (sub_nonneg.2 ‹log t ≤ _›), mul_le_mul_of_nonneg_left α p]
