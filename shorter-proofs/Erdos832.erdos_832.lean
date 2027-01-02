import FormalConjectures.ErdosProblems.«832»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @PanPapag)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos832.erdos_832.lean

/-!
Shorter disproof of the conjecture, with `r = 17`. The conjecture was disproved by Alon [Al85].

Split the vertices, the integers modulo `3400 * (K + 1)`, into four classes by their residue modulo 4. The edges are the
17-sets that miss a class or whose sum is 0 modulo 4. Among 18 vertices there is always an edge: if no class is missed,
leave out a vertex with the same residue as the sum. So a colour class has at most 17 vertices. About a quarter of all
17-sets have sum 0 modulo 4, since adding 1 to all elements changes the sum by 1, and few miss a class. This is less than
the conjectured number.

The accepted proof uses another construction, with `r = 4`. Constructions of the present kind are known from Turán's
problem for `r`-sets in `r + 1` points. Upper bounds there are due to Kim and Roush (On a problem of Turán, 1983), Frankl
and Rödl (Lower bounds for Turán's problem, 1985) and Sidorenko (Upper bounds for Turán numbers, 1997). I did not have
these papers at hand, so I cannot say which of them first used exactly this one; it is not claimed as new.
-/

open Finset

theorem Q {α} (P : Finset α) (t : α → ZMod 4) (s : α → α) (hs : s.Injective) (h : ∀ a ∈ P, s a ∈ P ∧ t (s a) = t a + 1) (j) : #P = 4 * #{a ∈ P | t a = j} := by
  let f i := #{a ∈ P | t a = i}
  have H i : f i ≤ f (i + 1) := card_le_card_of_injOn s (fun a => by simp; grind) hs.injOn
  have a : f 0 ≤ f 1 := H 0
  have b : f 1 ≤ f 2 := H 1
  have c : f 2 ≤ f 3 := H 2
  have d : f 3 ≤ f 0 := H 3
  have e : #P = f 0 + f 1 + f 2 + f 3 := (card_eq_sum_card_fiberwise (t := univ) (f := t) (by simp)).trans (Fin.sum_univ_four f)
  change #P = 4 * f j
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j <;> omega

theorem OMA.solution : type_of% @Erdos832.erdos_832 := by
  classical
  intro h
  obtain ⟨K, h⟩ := Filter.eventually_atTop.1 (h 17 (by simp))
  let t := ZMod.castHom (by omega : 4 ∣ 3400 * K + 3399 + 1) (ZMod 4)
  let P : Finset (Finset (ZMod (3400 * K + 3399 + 1))) := powersetCard 17 univ
  let H := {S ∈ P | ∑ x ∈ S, t x = 0 ∨ ∃ j, ∀ x ∈ S, t x ≠ j}
  have u : H.IsUniform 17 := fun S h => (mem_powersetCard.1 (mem_filter.1 h).1).2
  have C : ∃ k, H.HypergraphColorable k := ⟨_, id, fun e he => one_lt_card.1 (by rw [u e he]; simp)⟩
  have L : 200 * (K + 1) ≤ Nat.find C := by
    by_contra! l
    have ⟨c, hc⟩ := Nat.find_spec C
    have ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := 17) (by simp; omega)
    have ⟨T, hT, e⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hy)
    have ⟨x, hx, g⟩ : ∃ x ∈ T, t x = ∑ x ∈ T, t x ∨ ∀ y ∈ T, t y ≠ ∑ x ∈ T, t x := by
      have ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #T)
      by_contra! g
      have ⟨y, hy, e⟩ := (g x hx).2
      exact (g y hy).1 e
    have ⟨a, ha, b, hb, n⟩ := hc (T.erase x) (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by simp [hx, e]⟩, g.imp (fun g => by rw [sum_erase_eq_sub hx, g, sub_self]) fun g => ⟨_, fun z hz => g z (mem_of_mem_erase hz)⟩⟩)
    exact n ((mem_filter.1 (hT (mem_of_mem_erase ha))).2.trans (mem_filter.1 (hT (mem_of_mem_erase hb))).2.symm)
  have A := (h _ (by omega) _ H u ⟨Nat.find_spec C, fun j => Nat.find_min C⟩).1
  have B := Q P (fun S => ∑ x ∈ S, t x) (map (addRightEmbedding 1)) (map_injective _) (fun S h => by
    have h := (mem_powersetCard.1 h).2
    simp [P, h, sum_add_distrib]
    rfl) 0
  have D j := Q univ t (· + 1) (add_left_injective 1) (by simp) j
  have E : #H ≤ _ + 4 * (2550 * (K + 1)).choose 17 := (card_le_card (t := {S ∈ P | ∑ x ∈ S, t x = 0} ∪ univ.biUnion fun j => powersetCard 17 {x | t x ≠ j}) fun S h => by
    simp [H, P, subset_iff] at h ⊢
    exact h.2.imp (⟨h.1, ·⟩) (⟨·, h.1⟩)).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le_card_mul univ _ _ fun j _ => by
      have := D j
      have := card_filter_add_card_filter_not (s := univ) (t · = j)
      simp at *
      exact Nat.choose_le_choose 17 (by omega)) _))
  have a := (Nat.descFactorial_le_pow (3400 * K + 3399 + 1) 17).trans_eq (by rw [(by ring : 3400 * K + 3399 + 1 = 3400 * (K + 1)), mul_pow])
  have b := Nat.descFactorial_le_pow (2550 * (K + 1)) 17
  have c : (3169 * (K + 1)) ^ 17 ≤ ((17 - 1) * (Nat.find C - 1) + 1).descFactorial 17 := (Nat.pow_le_pow_left (by omega) 17).trans (Nat.pow_sub_le_descFactorial ..)
  have : 0 < (K + 1) ^ 17 := pow_pos K.succ_pos 17
  have A := A.trans E
  simp only [P, card_powersetCard, card_univ, ZMod.card] at A B
  rw [Nat.descFactorial_eq_factorial_mul_choose] at a b c
  rw [mul_pow] at b c
  norm_num [Nat.factorial] at a b c A B
  omega
