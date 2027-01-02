import FormalConjectures.ErdosProblems.«198»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @ysanatomic)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos198.baumgartner_strong.lean

/-!
Shorter proof with the plan of the accepted proof (Baumgartner's method): choose one point, far out, for each of the countably many
shapes of a progression, where the shape is given by the coordinates with respect to an ordered basis.

What is different: a shape is a finitely supported function on `ℕ`, and `X` consists of all vectors whose coordinates are, in the same
order, those of one of the chosen points `p n (B n)`. No sums of squares and no cases for the order of the three points are needed.
At every coordinate `u` the points `a + i • d` have values of the form `α + i * β`, and one lemma (`R`) says that `β = 0` if each of at
least three of these values is either small or equal to one large number `L`. Used at the first large coordinate it shows that all
points of `X` on the progression have the same shape, and used at the first coordinate where `d` is not zero it gives a contradiction.
-/

open Finset

theorem OMA.solution : type_of% @Erdos198.baumgartner_strong := by
  classical
  intro V _ _ k
  let ι := Module.Basis.ofVectorSpaceIndex ℚ V
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have W : WellFounded fun x y : ι => x < y := IsWellFounded.wf (r := WellOrderingRel)
  let e : V ≃ₗ[ℚ] ι →₀ ℚ := (Module.Basis.ofVectorSpace ℚ V).repr
  have b (p : ℕ →₀ ℚ) : ∃ C, ∀ i, |p i| ≤ C := by
    obtain ⟨C, h⟩ := (p.finite_range.image abs).bddAbove
    exact ⟨C, fun i => h ⟨_, ⟨i, rfl⟩, rfl⟩⟩
  have : Nonempty {q : (ℕ →₀ ℚ) × (ℕ →₀ ℚ) // q.2 ≠ 0} := ⟨⟨(0, .single 0 1), by simp⟩⟩
  obtain ⟨E, hE⟩ := exists_surjective_nat {q : (ℕ →₀ ℚ) × (ℕ →₀ ℚ) // q.2 ≠ 0}
  have A n (B : ℚ) : ∃ p : ℕ →₀ ℚ, (∃ m : ℕ, p = (E n).1.1 + m • (E n).1.2) ∧
      ∃ r T, B ≤ T ∧ (∀ i < r, |p i| ≤ T) ∧ (2 * k + 1) * T < |p r| := by
    obtain ⟨⟨a, d⟩, h⟩ := E n
    have h := Finsupp.ne_iff.1 h
    obtain ⟨C, c⟩ := b a
    obtain ⟨m, l⟩ := exists_nat_gt (((2 * k + 1) * max B C + C) / |d (Nat.find h)|)
    rw [div_lt_iff₀ (abs_pos.2 (Nat.find_spec h))] at l
    refine ⟨_, ⟨m, rfl⟩, Nat.find h, max B C, le_max_left .., fun i j => ?_, ?_⟩
    · have : d i = 0 := not_not.1 (Nat.find_min h j)
      simp [this, c i]
    · have i := abs_sub_abs_le_abs_sub (m * d (Nat.find h)) (-a (Nat.find h))
      rw [abs_neg, sub_neg_eq_add, add_comm (_ * _), abs_mul, Nat.abs_cast] at i
      have := c (Nat.find h)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
      linarith
  choose b hb using b
  choose p hp using A
  let B : ℕ → ℚ := Nat.rec 0 fun n x => max x (b (p n x))
  have M : Monotone B := monotone_nat_of_le_succ fun n => le_max_left _ _
  have Q {m n} (h : m < n) i : |p m (B m) i| ≤ B n :=
    (hb _ i).trans ((le_max_right (B m) _).trans (M h))
  refine ⟨{x | ∃ n, ∃ g : ι → ℕ, StrictMonoOn g (e x).support ∧ (e x).mapDomain g = p n (B n)},
    fun Y ⟨a, d, h⟩ => ?_, fun Y ⟨a, d, h⟩ => ?_⟩
  · have D : d ≠ 0 := by
      rintro rfl
      have := Set.encard_le_one_iff.2 fun x y (i : x ∈ Y) (j : y ∈ Y) => by
        obtain ⟨_, _, rfl⟩ := h.eq ▸ i
        obtain ⟨_, _, rfl⟩ := h.eq ▸ j
        simp
      exact absurd (h.card.symm.trans_le this) (by simp)
    let U := (e a).support ∪ (e d).support
    let g u := #{w ∈ U | w < u}
    have G : StrictMonoOn g U := fun u i v _ l => card_lt_card
      ((ssubset_iff_of_subset (monotone_filter_right _ fun _ _ i => i.trans l)).2
        ⟨u, mem_filter.2 ⟨i, l⟩, by simp⟩)
    have I : (e d).mapDomain g ≠ 0 := fun i => D (e.map_eq_zero_iff.1 (Finsupp.ext fun u => by
      by_contra j
      refine j ?_
      rw [← Finsupp.mapDomain_apply' U (e d) (coe_subset.2 subset_union_right) G.injOn
        (mem_union_right _ (Finsupp.mem_support_iff.2 j)), i]
      rfl))
    obtain ⟨n, i⟩ := hE ⟨((e a).mapDomain g, (e d).mapDomain g), I⟩
    obtain ⟨⟨m, j⟩, -⟩ := hp n (B n)
    rw [i] at j
    refine ⟨a + m • d, ⟨n, g, G.mono (coe_subset.2 fun u i => by_contra fun j => ?_), ?_⟩,
      h.eq ▸ ⟨m, by simp, rfl⟩⟩
    · simp_all [U]
    · rw [j, map_add, map_nsmul, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
  · let f (i : ℕ) u := e (a + i • d) u
    have F i u : f i u = e a u + i * e d u := by simp [f]
    let I := {i ∈ range k | ∃ n, ∃ g : ι → ℕ, StrictMonoOn g (e (a + i • d)).support ∧
      (e (a + i • d)).mapDomain g = p n (B n)}
    by_contra! c
    have c : 2 < #(I.image (a + · • d)) := c.trans_le ((Set.ncard_le_ncard (t := ↑(I.image (a + · • d))) (by
      rintro x ⟨i, j⟩
      obtain ⟨n, l, rfl⟩ := h.eq ▸ j
      exact mem_coe.2 (mem_image.2 ⟨n, mem_filter.2 ⟨mem_range.2 (by exact_mod_cast l), i⟩, rfl⟩))).trans_eq
        (Set.ncard_coe_finset _))
    have D : e d ≠ 0 := fun i => by
      have : #(I.image (a + · • d)) ≤ 1 := card_le_one.2 (by simp [e.map_eq_zero_iff.1 i])
      omega
    have c := c.trans_le card_image_le
    have H : ∀ i ∈ I, _ := fun i h => (mem_filter.1 h).2
    choose! N g G P using H
    have O {i} (h : i ∈ I) {u} (j : f i u ≠ 0) : p (N i) (B (N i)) (g i u) = f i u := by
      rw [← P i h]
      exact Finsupp.mapDomain_apply' _ _ subset_rfl (G i h).injOn (Finsupp.mem_support_iff.2 j)
    have O' {i} (h : i ∈ I) {r} (j : p (N i) (B (N i)) r ≠ 0) : ∃ u, f i u ≠ 0 ∧ g i u = r := by
      rw [← P i h] at j
      obtain ⟨u, l, m⟩ := mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 j))
      exact ⟨u, Finsupp.mem_support_iff.1 l, m⟩
    have G {i} (h : i ∈ I) {u v} (j : f i u ≠ 0) (l : f i v ≠ 0) : g i u < g i v ↔ u < v :=
      (G i h).lt_iff_lt (Finsupp.mem_support_iff.2 j) (Finsupp.mem_support_iff.2 l)
    have R {u} {L T : ℚ} {i} (t : (2 * k + 1) * T < |L|) (h : ∀ i ∈ I, f i u = L ∨ |f i u| ≤ T) (o : i ∈ I)
        (s : f i u = L) : e d u = 0 := by
      by_contra b
      obtain ⟨j, hj, l, hl, n⟩ := one_lt_card.1
        (show 1 < #(I.erase i) by rw [card_erase_of_mem o]; omega)
      have K {j} (q : j ∈ I.erase i) : |f j u| ≤ T ∧ |(i : ℚ) - j| ≤ k := by
        have q := mem_erase.1 q
        refine ⟨(h j q.2).resolve_left fun l => q.1 ?_, ?_⟩
        · rw [← s, F, F] at l
          simpa [b] using l
        · have a : (i : ℚ) < k := by exact_mod_cast mem_range.1 (mem_filter.1 o).1
          have b : (j : ℚ) < k := by exact_mod_cast mem_range.1 (mem_filter.1 q.2).1
          exact abs_le.2 ⟨by linarith [i.cast_nonneg (α := ℚ)], by linarith [j.cast_nonneg (α := ℚ)]⟩
      have ⟨x, y⟩ := K hj
      have ⟨z, _⟩ := K hl
      have w : |e d u| ≤ 2 * T := calc
        |e d u| ≤ |(j : ℚ) - l| * |e d u| := le_mul_of_one_le_left (abs_nonneg _)
          (by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne n)))
        _ = |f j u - f l u| := by rw [← abs_mul, F, F]; congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
      have : |L| ≤ T + k * (2 * T) := calc
        |L| = |f j u + (i - j) * e d u| := by rw [← s, F, F]; congr 1; ring
        _ ≤ |f j u| + |(i : ℚ) - j| * |e d u| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ _ := by gcongr
      linarith
    have Z : ∃ n, ∀ i ∈ I, N i = n := by
      obtain ⟨j, hj, m⟩ := I.exists_max_image N (card_pos.1 (by omega))
      obtain ⟨-, r, T, t, x, y⟩ := hp (N j) (B (N j))
      have t0 : 0 ≤ T := (M (Nat.zero_le (N j))).trans t
      have y0 : p (N j) (B (N j)) r ≠ 0 := fun h => by
        rw [h, abs_zero] at y
        exact y.not_ge (by positivity)
      obtain ⟨u, ⟨i, hi, n, v, w⟩, q⟩ := W.has_min {u | ∃ i ∈ I, N i = N j ∧ f i u ≠ 0 ∧ g i u = r}
        (let ⟨u, h⟩ := O' hj y0; ⟨u, j, hj, rfl, h⟩)
      have S l (h : l ∈ I) : f l u = p (N j) (B (N j)) r ∧ N l = N j ∨ |f l u| ≤ T := by
        by_cases z : f l u = 0
        · exact .inr (by rwa [z, abs_zero])
        rw [← O h z]
        obtain o | o := (m l h).lt_or_eq
        · exact .inr ((Q o _).trans t)
        obtain s | s | s := lt_trichotomy (g l u) r
        · exact .inr (o ▸ x _ s)
        · exact .inl ⟨by rw [o, s], o⟩
        · obtain ⟨v, a, b⟩ := O' h (r := r) (by rwa [o])
          exact (q v ⟨l, h, o, a, b⟩ ((G h a z).1 (b ▸ s))).elim
      have V : f i u = p (N j) (B (N j)) r := by rw [← O hi v, n, w]
      have E := R y (fun l h => (S l h).imp_left And.left) hi V
      refine ⟨_, fun l h => ((S l h).resolve_right fun c => ?_).2⟩
      rw [show f l u = f i u by simp [F, E], V] at c
      have := mul_nonneg (k.cast_nonneg (α := ℚ)) t0
      linarith
    obtain ⟨n, Z⟩ := Z
    obtain ⟨u, v, q⟩ := W.has_min {u | e d u ≠ 0} (Finsupp.ne_iff.1 D)
    have C v (s : ∀ w < v, e d w = 0) : ∀ i ∈ I, ∀ j ∈ I, f i v ≠ 0 → f j v ≠ 0 → g j v ≤ g i v := by
      induction v using W.induction with | _ v h
      intro i hi j hj a b
      by_contra! o
      obtain ⟨w, x, y⟩ := O' hj (r := g i v) (by rwa [Z j hj, ← Z i hi, O hi a])
      have l : w < v := (G hj x b).1 (y ▸ o)
      have z : f i w ≠ 0 := by simpa [F, s w l] using x
      exact (((G hi z a).2 l).trans_eq y.symm).not_ge (h w l (fun _ m => s _ (m.trans l)) i hi j hj z x)
    have C := C u fun w l => not_not.1 fun h => q w h l
    obtain ⟨i, hi, h⟩ : ∃ i ∈ I, f i u ≠ 0 := by
      by_contra! h
      obtain ⟨i, hi, j, hj, n⟩ := one_lt_card.1 (by omega : 1 < #I)
      have x := (h i hi).trans (h j hj).symm
      rw [F, F] at x
      exact n (by simpa [show e d u ≠ 0 from v] using x)
    refine v (R (T := 0) (by simpa using h) (fun j hj => or_iff_not_imp_right.2 fun l => ?_) hi rfl)
    have l : f j u ≠ 0 := by simpa using l
    rw [← O hj l, ← O hi h, Z j hj, Z i hi, le_antisymm (C i hi j hj h l) (C j hj i hi l h)]
