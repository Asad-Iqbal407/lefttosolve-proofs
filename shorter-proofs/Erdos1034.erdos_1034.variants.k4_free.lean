import FormalConjectures.ErdosProblems.«1034»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Construction: Jie Ma and Quanyu Tang, comments on Erdős problem #1034.

/-!
Shorter proof that the conjecture of Erdős and Faudree fails for graphs without a `K₄`, with the construction of
the accepted proof: an independent set joined to both sides of a regular bipartite graph.

The graph is defined directly on `Fin (m + m + a)` from a 3-colouring `k`, with `(i + j) % m < d` between the two
sides, which is symmetric. The colouring gives at once that there is no `K₄` and that a triangle has at most two
vertices outside the independent set. The sizes come from limits of floor functions instead of explicit estimates.
-/

open Filter Finset SimpleGraph Topology

theorem OMA.solution : type_of% @Erdos1034.erdos_1034.variants.k4_free := by
  classical
  intro ε hε
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have p := Real.sqrt_nonneg 3
  generalize √(3 : ℝ) = s at *
  have l : 12 / 7 < s := by nlinarith
  have l' : s < 7 / 4 := by nlinarith
  obtain ⟨δ, h0, h1⟩ := exists_between (show 0 < min (ε / 2) (1 / 4) by positivity)
  rw [lt_min_iff] at h1
  have F {r : ℝ} (h : 0 ≤ r) : Tendsto (fun n : ℕ => (⌊r * n⌋₊ : ℝ) / n) atTop (𝓝 r) := (tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop
  have M := F (show 0 ≤ s / 6 by linarith)
  have D := F (show 0 ≤ 7 * s / 6 - 2 + δ by linarith)
  filter_upwards [eventually_gt_atTop 0, (M.mul (((M.const_mul 4).const_sub 2).add D)).eventually_const_lt (show 1 / 4 < s / 6 * (2 - 4 * (s / 6) + (7 * s / 6 - 2 + δ)) by nlinarith), (((M.const_mul 2).const_sub 1).add (D.const_mul 2)).eventually_lt_const (show 1 - 2 * (s / 6) + 2 * (7 * s / 6 - 2 + δ) < 2 * s - 3 + ε by linarith)] with n n0 h3 h4
  have n0 : (0 : ℝ) < n := by exact_mod_cast n0
  have dm : ⌊(7 * s / 6 - 2 + δ) * n⌋₊ ≤ ⌊s / 6 * n⌋₊ := Nat.floor_mono (by gcongr; linarith)
  have mn : ⌊s / 6 * n⌋₊ + ⌊s / 6 * n⌋₊ ≤ n := by
    have := Nat.floor_le (show 0 ≤ s / 6 * n by positivity)
    exact_mod_cast (by nlinarith : (⌊s / 6 * n⌋₊ + ⌊s / 6 * n⌋₊ : ℝ) ≤ n)
  generalize ⌊s / 6 * n⌋₊ = m at *
  generalize ⌊(7 * s / 6 - 2 + δ) * n⌋₊ = d at *
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le mn
  have h3 : ((m + m + a : ℕ) : ℝ) ^ 2 / 4 < m * (2 * a + d) := by
    field_simp at h3
    push_cast at h3 ⊢
    nlinarith
  have h4 : (a + 2 * d : ℝ) ≤ (2 * s - 3 + ε) * (m + m + a : ℕ) := by
    field_simp at h4
    push_cast at h4 ⊢
    linarith
  have : NeZero m := ⟨fun h => by subst h; simp at h3; nlinarith [sq_nonneg (a : ℝ)]⟩
  let k (i : Fin (m + m + a)) : Fin 3 := if i < m then 0 else if i < m + m then 1 else 2
  let G : SimpleGraph (Fin (m + m + a)) := {
    Adj i j := k i ≠ k j ∧ (k i = 2 ∨ k j = 2 ∨ (i + j : ℕ) % m < d)
    symm := ⟨fun i j h => ⟨h.1.symm, by rw [add_comm j.1]; tauto⟩⟩
    loopless := ⟨fun i h => h.1 rfl⟩ }
  have K (x : Fin m) : ∑ y : Fin m, (if (y + x : ℕ) % m < d then 1 else 0) = d := by
    simp only [← Fin.val_add]
    refine (Equiv.sum_comp (Equiv.addRight x) fun y : Fin m => if y.1 < d then 1 else 0).trans ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le dm
    simp [Fin.sum_univ_add, -sum_boole]
  have e (i : ℕ) : ¬m + m + i < m := by omega
  have e' (i : Fin m) : ¬m ≤ i := by omega
  have C : #{y | k y = 2} = a := by
    rw [card_filter]
    simp [Fin.sum_univ_add, k, e, -sum_boole]
  have N (u : Fin (m + m + a)) (h : k u ≠ 2) : #{y | k y ≠ 2 ∧ G.Adj y u} = d := by
    rw [card_filter]
    induction u using Fin.addCases with
    | left u => induction u using Fin.addCases with
      | left u => simpa [Fin.sum_univ_add, k, G, e, e', Nat.add_right_comm _ m, -sum_boole] using K u
      | right u => simpa [Fin.sum_univ_add, k, G, e, e', ← add_assoc, -sum_boole] using K u
    | right u => simp [k, e] at h
  refine ⟨G, (Coloring.mk (G := G) k fun h => h.1).colorable.cliqueFree (by simp), h3.trans_eq ?_, fun T hT Y hY => h4.trans' ?_⟩
  · have := G.sum_degrees_eq_twice_card_edges
    have c := card_filter_add_card_filter_not (s := univ) fun y => k y = 2
    rw [C, card_univ, Fintype.card_fin] at c
    have c : #{y | ¬k y = 2} = m + m := by omega
    have e u : G.degree u = if k u = 2 then m + m else a + d := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      split_ifs with h
      · refine Eq.trans ?_ c
        congr 1
        ext
        simp [G, h, eq_comm]
      · refine Eq.trans ?_ ((card_union_of_disjoint (disjoint_filter.2 (by tauto))).trans (congrArg₂ (· + ·) C (N u h)))
        congr 1
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_union, G.adj_comm u]
        by_cases j : k y = 2 <;> simp [j, G, Ne.symm h]
    simp only [e, sum_ite, sum_const, smul_eq_mul, C, c] at this
    rw [Set.ncard_eq_toFinset_card']
    exact_mod_cast (by linarith : m * (2 * a + d) = #G.edgeFinset)
  · have P : #{u ∈ T | k u ≠ 2} ≤ 2 := card_le_card_of_injOn (t := univ.erase 2) k (fun u h => by simpa using (mem_filter.1 h).2) fun u hu v hv e => by_contra fun n => (hT.1 (mem_filter.1 hu).1 (mem_filter.1 hv).1 n).1 e
    have Q : Y ⊆ univ.filter (k · = 2) ∪ (T.filter (k · ≠ 2)).biUnion fun u => {y | k y ≠ 2 ∧ G.Adj y u} := fun y hy => by
      obtain ⟨u, hu, v, hv, n, b, c⟩ := hY y hy
      have := (hT.1 hu hv n).1
      simp only [mem_union, mem_filter, mem_biUnion, mem_univ, true_and]
      by_cases h : k u = 2
      · exact or_iff_not_imp_left.2 fun i => ⟨v, ⟨hv, fun j => this (h.trans j.symm)⟩, i, c⟩
      · exact or_iff_not_imp_left.2 fun i => ⟨u, ⟨hu, h⟩, i, b⟩
    have := (card_le_card Q).trans ((card_union_le ..).trans (add_le_add C.le (card_biUnion_le_card_mul _ _ d fun u h => (N u (mem_filter.1 h).2).le)))
    exact_mod_cast this.trans (by gcongr)
