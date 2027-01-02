import FormalConjectures.ErdosProblems.«1022»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @malikfassi)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1022.erdos_1022.variants.lt_two.lean

/-!
Shorter proof with the same kind of family as in the accepted one: sets on a few base points are extended by new points so that in
every 2-colouring one of them has only one colour, and each point is the last one of at most two sets.
-/

open Finset

theorem OMA.solution : type_of% @Erdos1022.erdos_1022.variants.lt_two := by
  intro t c h
  by_contra! hc
  let g (p : Finset ℕ × ℕ) := 2 * t + Encodable.encode p
  have gi : g.Injective := fun p q h => Encodable.encode_injective (Nat.add_left_cancel h)
  let E := (range (2 * t)).powersetCard t
  let X e := (range (t + 2)).image fun i => g (e, i)
  have ⟨f, hf⟩ := h (E.image X ∪ (E ×ˢ range (t + 2)).image fun p => insert (g p) p.1) (fun A hA => by
    obtain hA | hA := mem_union.1 hA <;> obtain ⟨e, he, rfl⟩ := mem_image.1 hA
    · rw [card_image_of_injective _ fun i j h => by simpa using gi h]
      simp
    · exact (mem_powersetCard.1 (mem_product.1 he).1).2.ge.trans (card_le_card (subset_insert ..))) fun Y hY => by
    let P := {p ∈ E ×ˢ range (t + 2) | g p ∈ Y}
    let S := {e ∈ E | X e ⊆ Y}
    have a : #P ≤ #Y := card_le_card_of_injOn g (fun p hp => (mem_filter.1 hp).2) gi.injOn
    have b : #(S ×ˢ range 2) ≤ #P := card_le_card fun p hp => by
      simp only [S, P, mem_product, mem_filter, mem_range] at *
      exact ⟨⟨hp.1.1, by omega⟩, hp.1.2 (mem_image_of_mem (fun i => g (p.1, i)) (mem_range.2 (by omega)))⟩
    have d := (card_le_card (fun A hA => by
      obtain ⟨hA, k⟩ := mem_filter.1 hA
      obtain hA | hA := mem_union.1 hA <;> obtain ⟨e, he, rfl⟩ := mem_image.1 hA
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨he, k⟩))
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨he, k (mem_insert_self ..)⟩)) : hypergraphInduce _ Y ⊆ S.image X ∪ P.image fun p => insert (g p) p.1)).trans ((card_union_le ..).trans (add_le_add card_image_le card_image_le))
    have := hY.card_pos
    rw [card_product, card_range] at b
    exact ((Nat.cast_lt (α := ℝ)).2 (d.trans_lt (by omega : _ < 2 * #Y))).trans_le (by push_cast; gcongr)
  have ⟨b, _, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := range (2 * t)) (f := f) (n := t) (fun _ _ => mem_univ _) univ_nonempty (by simp)
  have ⟨e, he, k⟩ := exists_subset_card_eq hb
  have l : e ∈ E := mem_powersetCard.2 ⟨he.trans (filter_subset ..), k⟩
  have q i (hi : i ∈ range (t + 2)) : f (g (e, i)) ≠ b := fun j => by
    have ⟨x, hx, y, hy, n⟩ := hf _ (mem_union_right _ (mem_image_of_mem _ (mk_mem_product l hi)))
    have o : ∀ z ∈ insert (g (e, i)) e, f z = b := by
      simp only [forall_mem_insert, j, true_and]
      exact fun z hz => (mem_filter.1 (he hz)).2
    exact n ((o x hx).trans (o y hy).symm)
  have ⟨x, hx, y, hy, n⟩ := hf _ (mem_union_left _ (mem_image_of_mem _ l))
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
  have := q i hi
  have := q j hj
  omega
