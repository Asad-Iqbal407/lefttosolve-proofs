import FormalConjectures.ErdosProblems.«329»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Dugongue)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos329.exists_sidon_pos_density.lean

/-!
Shorter proof that there is a Sidon set with positive upper density (relative to `√N`).

As in the accepted proof, blocks built from the squares modulo a prime, a construction of Erdős and Turán, are put
together over fast growing primes `p`. Here the block is `2 * p * x + x ^ 2 % p` for `p ≤ x < 2 * p`, so nothing has to be
shifted, and all primes are chosen at once. Every element of a smaller block is less than `p`. So it is written as
`2 * p * 0 + s`, and one computation modulo `2 * p` and `p` covers all cases.
-/

open Finset Filter

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @Erdos329.exists_sidon_pos_density := by
  have ⟨f, hf, hr⟩ := exists_seq_of_forall_finset_exists (fun p : ℕ => p.Prime ∧ 2 < p) (fun x y => (2 * x) ^ 2 ≤ y) fun s _ => by
    have ⟨y, h, hp⟩ := Nat.exists_infinite_primes (s.sup (fun x => (2 * x) ^ 2) + 3)
    exact ⟨y, ⟨hp, by omega⟩, fun x hx => (le_sup (f := fun x => (2 * x) ^ 2) hx).trans (by omega)⟩
  let g n x := 2 * f n * x + x ^ 2 % f n
  have G {q u s v t : ℕ} (h : 2 * q * u + s = 2 * q * v + t) (_ : s < 2 * q) (_ : t < 2 * q) : u = v := by
    obtain _ | _ | _ := lt_trichotomy u v <;> nlinarith
  have P n x : x ^ 2 % f n < f n := Nat.mod_lt _ (hf n).1.pos
  have L n x (h : x < 2 * f n) : g n x < (2 * f n) ^ 2 := by
    simp only [g]
    nlinarith [P n x, Nat.mul_le_mul_left (2 * f n) h]
  have S : IsSidon {z | ∃ n x, f n ≤ x ∧ x < 2 * f n ∧ z = g n x} := by
    rintro _ ⟨n, x, a, b, rfl⟩ _ ⟨m, y, c, d, rfl⟩ _ ⟨k, z, a', b', rfl⟩ _ ⟨l, w, c', d', rfl⟩ h
    have ⟨e, hn, hm, hk, hl, he⟩ : ∃ e, n ≤ e ∧ m ≤ e ∧ k ≤ e ∧ l ≤ e ∧ (n = e ∨ m = e ∨ k = e ∨ l = e) := ⟨max (max n m) (max k l), by omega⟩
    have K {i x} (h : f i ≤ x) (h' : x < 2 * f i) (hi : i ≤ e) : ∃ u s, g i x = 2 * f e * u + s ∧ s < f e ∧ (i < e ∧ u = 0 ∨ f e ≤ u ∧ u < 2 * f e ∧ s = u ^ 2 % f e) := by
      obtain rfl | hi := hi.eq_or_lt
      · exact ⟨x, _, rfl, P .., .inr ⟨h, h', rfl⟩⟩
      · exact ⟨0, _, (Nat.zero_add _).symm, (L i x h').trans_le (hr i e hi), .inl ⟨hi, rfl⟩⟩
    have ⟨u, s, e1, h1, p⟩ := K a b hn
    have ⟨v, t, e2, h2, q⟩ := K c d hm
    have ⟨u', s', e3, h3, p'⟩ := K a' b' hk
    have ⟨v', t', e4, h4, q'⟩ := K c' d' hl
    rw [e1, e2, e3, e4] at h ⊢
    have E : u + u' = v + v' := G (by linarith : 2 * f e * _ + (s + s') = 2 * f e * _ + (t + t')) (by omega) (by omega)
    have T : s + s' = t + t' := by nlinarith [congrArg (2 * f e * ·) E]
    have : u = v ∨ u = v' := by
      obtain p | p := p <;> obtain p' | p' := p' <;> obtain q | q := q <;> obtain q' | q' := q' <;> try omega
      have : Fact (f e).Prime := ⟨(hf e).1⟩
      have c := Ring.two_ne_zero (R := ZMod (f e)) (by
        rw [ZMod.ringChar_zmod_n]
        exact (hf e).2.ne')
      have E := congrArg (Nat.cast : ℕ → ZMod (f e)) E
      have T := congrArg (Nat.cast : ℕ → ZMod (f e)) T
      simp [p, p', q, q'] at E T
      have : ((u : ZMod (f e)) - v) * (u - v') = 0 := mul_left_cancel₀ c (by linear_combination T - (v + v' - u + u') * E)
      obtain h | h := mul_eq_zero.1 this <;>
        have := ((ZMod.natCast_eq_natCast_iff _ _ _).1 (sub_eq_zero.1 h)).eq_of_abs_lt (by rw [abs_lt]; omega) <;> omega
    obtain rfl | rfl := this
    · obtain rfl : u' = v' := by omega
      omega
    · obtain rfl : u' = v := by omega
      omega
  refine ⟨_, S, one_half_pos.trans_le (le_limsup_of_frequently_le (frequently_atTop.2 fun n => ⟨(2 * f n) ^ 2, ?_, ?_⟩) (isBoundedUnder_of ⟨2, fun N => ?_⟩))⟩
  · have := StrictMono.le_apply (f := f) (x := n) fun a b h => by nlinarith [hr a b h, hf a]
    nlinarith
  · have := Set.ncard_le_ncard (s := (Ico (f n) (2 * f n)).image (g n)) (t := {z | ∃ n x, f n ≤ x ∧ x < 2 * f n ∧ z = g n x} ∩ Set.Icc 1 ((2 * f n) ^ 2)) (by
      intro z h
      simp at h
      obtain ⟨x, h, rfl⟩ := h
      exact ⟨⟨n, x, h.1, h.2, rfl⟩, Nat.le_add_right_of_le (by linarith [Nat.mul_pos (hf n).1.pos ((hf n).1.pos.trans_le h.1)]), (L n x h.2).le⟩)
    rw [Set.ncard_coe_finset, card_image_of_injective _ fun x y h => G h (by linarith [P n x]) (by linarith [P n y]), Nat.card_Ico] at this
    have h := (hf n).2
    rw [Erdos329.sqrtPartialDensity, Nat.cast_pow, Real.sqrt_sq (by positivity), le_div_iff₀ (by positivity)]
    push_cast
    have : (f n : ℝ) ≤ _ := Nat.cast_le.2 (this.trans' (by omega))
    linarith
  · have ⟨s, h⟩ := (Set.toFinite ({z | ∃ n x, f n ≤ x ∧ x < 2 * f n ∧ z = g n x} ∩ Set.Icc 1 N)).exists_finset_coe
    have M x (hx : x ∈ s) := h ▸ mem_coe.2 hx
    have c := card_le_card_of_injOn (s := s ×ˢ s) (t := Icc 1 (4 * N)) (fun q => if q.1 ≤ q.2 then q.1 + q.2 else 2 * N + q.1 + q.2) (fun q h => by
      simp at h
      have := (M _ h.1).2
      have := (M _ h.2).2
      simp at *
      split_ifs <;> omega) fun q h r h' e => by
      simp at h h'
      have := (M _ h.1).2
      have := (M _ h.2).2
      have := (M _ h'.1).2
      have := (M _ h'.2).2
      have := S _ (M _ h.1).1 _ (M _ h'.1).1 _ (M _ h.2).1 _ (M _ h'.2).1
      ext <;> grind
    rw [Erdos329.sqrtPartialDensity, ← h, Set.ncard_coe_finset]
    refine div_le_of_le_mul₀ (by positivity) (by simp) ?_
    simp at c
    rify at c
    nlinarith [Real.sq_sqrt N.cast_nonneg, Real.sqrt_nonneg N]
