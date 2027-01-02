import FormalConjectures.ErdosProblems.«750»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos750.erdos_750.variants.epsilon.lean

/-!
Shorter proof with the shift graphs of the accepted proof, here on the sets of `2 * k + 1` natural numbers: two sets are
joined if they are `insert a M` and `insert b M` with `a < M < b`.

The chromatic number is infinite by induction on `k`, as in the accepted proof (`H`). The large independent set is found
in a different way. For a number `z`, take the sets that contain `z` and have an odd number of elements below `z`. They are
independent: along an edge this number changes by one if `z ∈ M`, and it is `0` for `z = a` and `2 * k` for `z = b`. In a
set of size `2 * k + 1`, exactly `k` elements `z` have an odd number of elements below (`N`), so some `z` gives `k / (2 * k + 1)` of all sets that contain `z`. Remove these sets and repeat; sets without `z` are not
joined to the chosen ones. No permutations are needed.
-/

open Finset

theorem H (k : ℕ) : ∀ {α : Type} [Finite α] (c : Finset ℕ → α), ∃ a M b, (∀ x ∈ M, a < x ∧ x < b) ∧ a < b ∧ #M = k ∧ c (insert a M) = c (insert b M) := by
  induction k with
  | zero =>
    intro α _ c
    have ⟨a, b, n, h⟩ := Finite.exists_ne_map_eq_of_infinite fun a : ℕ => c {a}
    obtain n | n := n.lt_or_gt
    · exact ⟨a, ∅, b, by simp, n, rfl, h⟩
    · exact ⟨b, ∅, a, by simp, n, rfl, h.symm⟩
  | succ k ih =>
    intro α _ c
    have ⟨a, M, b, h, n, e, q⟩ := ih fun A => {x | ∃ y, (∀ z ∈ A, z < y) ∧ c (insert y A) = x}
    have ⟨y, i, j⟩ := (Set.ext_iff.1 q (c (insert b (insert a M)))).1 ⟨b, by simpa [n] using fun z i => (h z i).2, rfl⟩
    exact ⟨a, insert b M, y, by grind, n.trans (i b (by simp)), by rw [card_insert_of_notMem fun i => (h b i).2.false, e], by rw [j, insert_comm]⟩

theorem N (A : Finset ℕ) : #{z ∈ A | Odd #{x ∈ A | x < z}} = #A / 2 := by
  induction A using Finset.induction_on_max with
  | empty => rfl
  | insert b A h ih =>
    have t : {x ∈ insert b A | x < b} = A := by grind
    have e : {z ∈ A | Odd #{x ∈ insert b A | x < z}} = ({z ∈ A | Odd #{x ∈ A | x < z}} : Finset ℕ) := filter_congr fun z i => by
      rw [show {x ∈ insert b A | x < z} = ({x ∈ A | x < z} : Finset ℕ) by grind]
    rw [filter_insert, t, e]
    grind

theorem OMA.solution : type_of% @Erdos750.erdos_750.variants.epsilon := by
  intro ε hε
  have ⟨k, hk⟩ := exists_nat_ge ε⁻¹
  let G : SimpleGraph (ULift {A : Finset ℕ // #A = 2 * k + 1}) := .fromRel fun A B => ∃ a M b, (∀ x ∈ M, a < x ∧ x < b) ∧ a < b ∧ A.1.1 = insert a M ∧ B.1.1 = insert b M
  refine ⟨_, G, ?_, fun m S hm e => ?_⟩
  · by_contra n
    have ⟨n, ⟨c⟩⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.1 n
    have ⟨a, M, b, h, n, e, q⟩ := H (2 * k) fun A => if h : #A = 2 * k + 1 then some (c ⟨A, h⟩) else none
    have i : #(insert a M) = 2 * k + 1 := by rw [card_insert_of_notMem fun i => (h a i).1.false, e]
    have j : #(insert b M) = 2 * k + 1 := by rw [card_insert_of_notMem fun i => (h b i).2.false, e]
    simp only [i, j, dite_true, Option.some_inj] at q
    exact c.valid (v := ⟨_, i⟩) (w := ⟨_, j⟩) ⟨fun t => by have := congr(a ∈ ($t).1.1); grind, .inl ⟨a, M, b, h, n, rfl, rfl⟩⟩ q
  obtain ⟨S, rfl⟩ := (Set.finite_of_ncard_pos (e ▸ hm)).exists_finset_coe
  have ⟨I, h, i, q⟩ : ∃ I ⊆ S, G.IsIndepSet I ∧ k * #S ≤ (2 * k + 1) * #I := by
    clear e
    induction S using Finset.strongInduction with
    | H S ih =>
    obtain rfl | ⟨A, hA⟩ := S.eq_empty_or_nonempty
    · exact ⟨∅, by simp⟩
    have D (p : Finset ℕ → ℕ → Prop) [∀ A, DecidablePred (p A)] : ∑ z ∈ S.biUnion (·.1.1), #{A ∈ S | z ∈ A.1.1 ∧ p A.1.1 z} = ∑ A ∈ S, #{z ∈ A.1.1 | p A.1.1 z} :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).trans (sum_congr rfl fun A h => congrArg card (by
        ext
        simp only [bipartiteBelow, mem_filter, mem_biUnion]
        grind))
    have ⟨a, ha⟩ := card_pos.1 (by rw [A.1.2]; omega : 0 < #A.1.1)
    have ⟨z, hz, q⟩ : ∃ z ∈ S.biUnion (·.1.1), k * #{A ∈ S | z ∈ A.1.1 ∧ True} ≤ (2 * k + 1) * #{A ∈ S | z ∈ A.1.1 ∧ Odd #{x ∈ A.1.1 | x < z}} := by
      refine exists_le_of_sum_le ⟨a, mem_biUnion.2 ⟨A, hA, ha⟩⟩ ?_
      rw [← mul_sum, ← mul_sum, D fun _ _ => True, D fun A z => Odd #{x ∈ A | x < z}]
      simp [N, (by omega : (2 * k + 1) / 2 = k), fun A : ULift {A : Finset ℕ // #A = 2 * k + 1} => A.1.2]
      linarith
    have ⟨B, hB, hz⟩ := mem_biUnion.1 hz
    have ⟨I, h, i, r⟩ := ih {A ∈ S | z ∉ A.1.1} (filter_ssubset.2 ⟨B, hB, by simpa⟩)
    refine ⟨{A ∈ S | z ∈ A.1.1 ∧ Odd #{x ∈ A.1.1 | x < z}} ∪ I, by grind, ?_, ?_⟩
    · have J A (hA : A ∈ {A ∈ S | z ∈ A.1.1 ∧ Odd #{x ∈ A.1.1 | x < z}} ∪ I) B (hB : B ∈ {A ∈ S | z ∈ A.1.1 ∧ Odd #{x ∈ A.1.1 | x < z}} ∪ I) (n : A ≠ B) : ¬∃ a M b, (∀ x ∈ M, a < x ∧ x < b) ∧ a < b ∧ A.1.1 = insert a M ∧ B.1.1 = insert b M := by
        rintro ⟨a, M, b, l, o, e, f⟩
        have c : #M = 2 * k := by
          have := A.1.2
          rw [e, card_insert_of_notMem fun i => (l a i).1.false] at this
          omega
        have u : z = a → #{x ∈ A.1.1 | x < z} = 0 := by
          rintro rfl
          rw [card_eq_zero]
          grind
        have v : z = b → #{x ∈ B.1.1 | x < z} = 2 * k := by
          rintro rfl
          refine .trans ?_ c
          congr 1
          grind
        have w (h : z ∈ M) : #{x ∈ A.1.1 | x < z} = #{x ∈ B.1.1 | x < z} + 1 := by
          rw [e, f, filter_insert, filter_insert, if_pos (l z h).1, if_neg (l z h).2.not_gt, card_insert_of_notMem]
          grind
        have t : A ∈ I → B ∈ I → False := fun p q => i p q n ⟨n, .inl ⟨a, M, b, l, o, e, f⟩⟩
        have p := @h A
        have q := @h B
        simp only [mem_union, mem_filter] at hA hB p q
        by_cases z ∈ M <;> grind (splits := 20)
      exact fun A hA B hB n h => h.2.elim (J A hA B hB n) (J B hB A hA n.symm)
    · rw [card_union_of_disjoint (disjoint_left.2 fun A a b => (mem_filter.1 (h b)).2 (mem_filter.1 a).2.1)]
      have := card_filter_add_card_filter_not (s := S) (z ∈ ·.1.1)
      simp only [and_true] at q
      nlinarith
  refine ⟨I, mod_cast h, i, ?_⟩
  rw [Set.ncard_coe_finset] at e ⊢
  subst e
  rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
  have := (inv_le_iff_one_le_mul₀ hε).1 hk
  rify at q this
  push_cast
  refine le_of_mul_le_mul_left (a := (2 * k + 1 : ℝ)) ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right this (#S).cast_nonneg, mul_nonneg ε.coe_nonneg (#S).cast_nonneg]
