import FormalConjectures.Wikipedia.BorsukConjecture

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)

/-!
Shorter proof that a bounded set in `ℝ⁴` splits into nine parts of smaller diameter.

Maximise `ρ - ‖c‖ ^ 2` over the closed convex hull of the points `(x, ‖x‖ ^ 2)`. By Carathéodory's theorem
(at most six points) the maximum is at most `5 / 12` of the squared diameter, and moving towards a point `a`
farthest from `c` shows that `‖a - c‖ ^ 2` is at most `50 / 49` of it. This replaces the smallest enclosing
ball of the accepted proof. The nine parts are the ones of the accepted proof: a cap around `a`, and the eight
orthants of the other three coordinates. Every part has diameter at most `99 / 100` of the whole, so no
compactness of the parts is needed.
-/

open Metric Bornology InnerProductSpace

theorem OMA.solution : type_of% @Borsuk.borsuk_conjecture.four.nine_parts := by
  intro s hs hn
  classical
  have h0 := diam_pos hn hs
  have d {x y} (hx : x ∈ closure s) (hy : y ∈ closure s) : ‖x - y‖ ^ 2 ≤ diam s ^ 2 := by
    rw [← dist_eq_norm, ← diam_closure]
    gcongr
    exact dist_le_diam_of_mem hs.closure hx hy
  let q (x : EuclideanSpace ℝ (Fin 4)) := (x, ‖x‖ ^ 2)
  obtain ⟨⟨c, ρ⟩, hc, hm⟩ := (isBounded_convexHull.2 (hs.isCompact_closure.image (by fun_prop : Continuous q)).isBounded).isCompact_closure.exists_isMaxOn
    ((hn.nonempty.closure.image q).convexHull.closure) (f := fun p => p.2 - ‖p.1‖ ^ 2) (by fun_prop)
  obtain ⟨a, ha, hr⟩ := hs.isCompact_closure.exists_isMaxOn hn.nonempty.closure (f := (‖· - c‖)) (by fun_prop)
  have J : 12 * (ρ - ‖c‖ ^ 2) ≤ 5 * diam s ^ 2 := by
    refine closure_minimal (t := {p | 12 * (p.2 - ‖p.1‖ ^ 2) ≤ 5 * diam s ^ 2}) (fun p hp => ?_) (isClosed_le (by fun_prop) continuous_const) hc
    obtain ⟨ι, _, z, w, hz, hi, hw, h1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hp
    choose x hx hxz using fun i => hz ⟨i, rfl⟩
    obtain rfl := funext hxz
    have N := hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    have S := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w)
    have E : ∑ i, ∑ j, w i * w j * ‖x i - x j‖ ^ 2 ≤ ∑ i, ∑ j, (w i * w j * diam s ^ 2 - if i = j then w i ^ 2 * diam s ^ 2 else 0) := by
      gcongr with i _ j _
      split_ifs with h
      · simp [h, sq]
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (d (hx i) (hx j)) (mul_pos (hw i) (hw j)).le
    simp at N
    simp [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at E
    have I : ∑ i, ∑ j, w i * w j * (2 * ⟪x i, x j⟫_ℝ) = 2 * ‖∑ i, w i • x i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm, Finset.mul_sum]
    rw [I] at E
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul] at E
    rw [h1] at S
    have := mul_le_mul_of_nonneg_right (S.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 N) (by positivity))) (sq_nonneg (diam s))
    simp [q, Prod.fst_sum, Prod.snd_sum]
    norm_num at this
    linarith
  have R : 49 * ‖a - c‖ ^ 2 ≤ 50 * (ρ - ‖c‖ ^ 2) := by
    have h := hm ((convex_convexHull ℝ _).closure hc (subset_closure (subset_convexHull ℝ _ ⟨a, ha, rfl⟩)) (a := 49 / 50) (b := 1 / 50) (by norm_num) (by norm_num) (by norm_num))
    simp [q, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right] at h
    rw [norm_sub_sq_real, real_inner_comm]
    linarith
  have r0 : 0 < ‖a - c‖ := by
    have := (diam_le_of_subset_closedBall (norm_nonneg _) fun x hx => mem_closedBall_iff_norm.2 (hr (subset_closure hx))).trans_lt' h0
    linarith
  have O : Orthonormal ℝ (({3} : Set (Fin 4)).domRestrict fun _ => ‖a - c‖⁻¹ • (a - c)) := ⟨fun _ => by simp [norm_smul, r0.ne'], fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := O.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let t i x := ⟪x - c, b i⟫_ℝ
  have T x : ‖x - a‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ‖a - c‖ * t 3 x + ‖a - c‖ ^ 2 := by
    rw [← sub_sub_sub_cancel_right x a c, norm_sub_sq_real]
    simp only [t, hb 3 rfl, real_inner_smul_right]
    field_simp
  let C x : Option (Fin 3 → Prop) := if 3 * ‖a - c‖ / 4 ≤ t 3 x then none else some fun i => 0 ≤ t i.castSucc x
  let e : Option (Fin 3 → Prop) ≃ Fin 9 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => {x | x ∈ s ∧ e (C x) = i}, fun x hx => by simpa, fun i => ?_⟩
  refine lt_of_le_of_lt (b := ENNReal.ofReal (99 / 100 * diam s)) (ediam_le_of_forall_dist_le fun x ⟨hx, h⟩ y ⟨hy, g⟩ => ?_) (((ENNReal.ofReal_lt_ofReal_iff h0).2 (by linarith)).trans_eq (ENNReal.ofReal_toReal hs.ediam_ne_top))
  replace h := e.injective (h.trans g.symm)
  have X : ‖x - c‖ ^ 2 ≤ ‖a - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hr (subset_closure hx)) 2
  have Y : ‖y - c‖ ^ 2 ≤ ‖a - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hr (subset_closure hy)) 2
  have X' := d (subset_closure hx) ha
  have Y' := d (subset_closure hy) ha
  rw [T] at X' Y'
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_eq_norm]
  simp only [C] at h
  split_ifs at h with u v v
  · have := parallelogram_law_with_norm ℝ (x - a) (y - a)
    rw [sub_sub_sub_cancel_right, T, T] at this
    nlinarith [sq_nonneg ‖x - a + (y - a)‖]
  · have I : ⟪x - c, y - c⟫_ℝ = ∑ i : Fin 3, t i.castSucc x * t i.castSucc y + t 3 x * t 3 y := by
      rw [← b.sum_inner_mul_inner, Fin.sum_univ_castSucc]
      simp only [real_inner_comm (y - c)]
      rfl
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => show 0 ≤ t (Fin.castSucc i) x * t (Fin.castSucc i) y by
      have := congrFun (Option.some.inj h) i
      by_cases f : 0 ≤ t i.castSucc x
      · exact mul_nonneg f (this ▸ f)
      · exact mul_nonneg_of_nonpos_of_nonpos (not_le.1 f).le (not_le.1 (this ▸ f)).le
    rw [← sub_sub_sub_cancel_right x y c, norm_sub_sq_real, I]
    rw [not_le] at u v
    obtain f | f := le_total (t 3 x) 0
    · nlinarith
    obtain g | g := le_total (t 3 y) 0
    · nlinarith
    · nlinarith [mul_nonneg f g]
