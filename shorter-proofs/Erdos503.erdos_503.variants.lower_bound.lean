import FormalConjectures.ErdosProblems.«503»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @luciusacarr)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos503.erdos_503.variants.lower_bound.lean

/-!
Shorter proof of the lower bound observed by Alweiss: the sums of two different vertices of a regular simplex.

As in the accepted proof, these `(n + 1).choose 2` points have only two distances, so every triangle is isosceles. Here they
are the vectors `e i + e j` of `ℝ ^ (n + 1)`, moved into the hyperplane of vectors with sum zero, which Mathlib
identifies with `ℝ ^ n`. The squared distance of two points is the size of the symmetric difference of their pairs.
-/

open Finset
open scoped Classical

theorem OMA.solution : type_of% @Erdos503.erdos_503.variants.lower_bound := by
  rintro (_ | n)
  · exact ⟨_, ⟨{0}, ⟨⟨0, rfl⟩, fun _ h _ i _ _ n => (n (h.trans i.symm)).elim⟩, rfl⟩, by simp⟩
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = n + 1 + 1) := ⟨by simp⟩
    let φ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (n + 1) (v := WithLp.toLp 2 (1 : Fin (n + 2) → ℝ)) (by simp)).repr
    let f (s : powersetCard 2 (univ : Finset (Fin (n + 2)))) := φ ⟨WithLp.toLp 2 fun i => (if i ∈ s.1 then 1 else 0) - 2 / (n + 2), Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      have := (mem_powersetCard.1 s.2).2
      simp [PiLp.inner_apply, this]
      field_simp
      simp)⟩
    have D s t : dist (f s) (f t) = √(#(s.1 \ t.1) + #(t.1 \ s.1)) := by
      rw [φ.dist_map, Subtype.dist_eq, EuclideanSpace.dist_eq, sum_congr rfl fun i _ => (by simp [Real.dist_eq]; grind : _ = (if i ∈ s.1 \ t.1 then (1 : ℝ) else 0) + if i ∈ t.1 \ s.1 then 1 else 0)]
      simp [sum_add_distrib, -mem_sdiff]
    have C s t (h : f s ≠ f t) : dist (f s) (f t) = √2 ∨ dist (f s) (f t) = √4 := by
      have := (mem_powersetCard.1 s.2).2
      have := (mem_powersetCard.1 t.2).2
      have := card_sdiff_add_card_inter s.1 t.1
      have := inter_comm s.1 t.1 ▸ card_sdiff_add_card_inter t.1 s.1
      have : #(s.1 \ t.1) ≠ 0 := fun h' => h (congrArg f (Subtype.ext (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h')) (by omega))))
      rw [D]
      obtain h | h : #(s.1 \ t.1) + #(t.1 \ s.1) = 2 ∨ #(s.1 \ t.1) + #(t.1 \ s.1) = 4 := by grind
      all_goals
        rify at h
        simp [h]
    refine ⟨_, ⟨Set.range f, ⟨⟨_, ⟨{0, 1}, by simp⟩, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _ ⟨u, rfl⟩ a b c
      have := C s t a
      have := C t u b
      have := C u s c.symm
      unfold IsIsosceles
      grind
    · rw [← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ]
      · simp
      · intro s t h
        have := D s t
        rw [h, dist_self, eq_comm, Real.sqrt_eq_zero (by positivity)] at this
        norm_cast at this
        simp [sdiff_eq_empty_iff_subset] at this
        exact this.1.antisymm this.2
