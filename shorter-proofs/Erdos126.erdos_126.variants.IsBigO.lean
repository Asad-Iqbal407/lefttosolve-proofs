import FormalConjectures.ErdosProblems.«126»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Rahul-007afk)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos126.erdos_126.variants.IsBigO.lean

/-!
Shorter proof with the same two bounds as in the accepted proof: a colouring of the numbers by the primes that divide the sums
gives `n ≤ 2 ^ f n + 1`, and the numbers `1, …, n` give `f n ≤ π (2 * n)`.

What is different is the proof that two numbers `a = x * g` and `b = y * g` with greatest common divisor `g` get different colours at
some prime (`K`). The accepted proof compares the exponents of all primes in `a + b` and in `2 * g`. Here one prime is enough: since
`x + y > 2`, either `4` or an odd prime `p` divides `x + y`. This prime divides neither `x` nor `y`, so the parts of `a` and `b`
without it have a sum divisible by `4` or by `p`, and exactly one of their two remainders is below the half.
-/

open Finset Nat Filter

theorem OMA.solution : type_of% @Erdos126.erdos_126.variants.IsBigO := by
  intro f hf
  let o (p a : ℕ) := a / p ^ a.factorization p
  let q (p : ℕ) := if p = 2 then 4 else p
  have K (A : Finset ℕ) : #(A.erase 0) ≤ 2 ^ #(∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors := by
    rw [← card_powerset]
    refine card_le_card_of_injOn
      (fun a => {p ∈ (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors | 2 * (o p a % q p) < q p})
      (fun _ _ => mem_coe.2 (mem_powerset.2 (filter_subset _ _))) fun a ha b hb e => by_contra fun n => ?_
    obtain ⟨a0, ha⟩ := mem_erase.1 ha
    obtain ⟨b0, hb⟩ := mem_erase.1 hb
    have e p (hp : p.Prime) (h : p ∣ a + b) : 2 * (o p a % q p) < q p ↔ 2 * (o p b % q p) < q p := by
      have := Finset.ext_iff.1 e p
      simp only [Finset.mem_filter] at this
      exact and_congr_right_iff.1 this (mem_primeFactors.2 ⟨hp, h.trans
        (dvd_prod_of_mem (a := (a, b)) (fun x : ℕ × ℕ => x.1 + x.2) (mem_offDiag.2 ⟨ha, hb, n⟩)),
        Finset.prod_ne_zero_iff.2 fun x h => by have := (mem_offDiag.1 h).2.2; omega⟩)
    obtain ⟨x, y, c, u, v⟩ := exists_coprime a b
    generalize a.gcd b = g at u v
    subst u v
    have L {p m} (hp : p.Prime) (h : p ∣ x + y) (i : m ∣ x + y) :
        m ∣ o p (x * g) + o p (y * g) ∧ ¬p ∣ o p (x * g) := by
      have r {z w : ℕ} (c : z.Coprime w) (h : p ∣ z + w) : ¬p ∣ z := fun i =>
        not_coprime_of_dvd_of_dvd hp.one_lt i ((Nat.dvd_add_right i).1 h) c
      refine ⟨?_, not_dvd_ordCompl hp a0⟩
      simp only [o, ordCompl_mul, (ordCompl_eq_self_iff_zero_or_not_dvd _ hp).2 (.inr (r c h)),
        (ordCompl_eq_self_iff_zero_or_not_dvd _ hp).2 (.inr (r c.symm (add_comm x y ▸ h))), ← add_mul]
      exact i.mul_right _
    have : 2 < x + y := by
      have := left_ne_zero_of_mul a0
      have := left_ne_zero_of_mul b0
      have : x ≠ y := fun h => n (by rw [h])
      omega
    rcases four_dvd_or_exists_odd_prime_and_dvd_of_two_lt this with h | ⟨p, hp, h, k, i⟩
    · have i : 2 ∣ x + y := by omega
      have e : 2 * (o 2 (x * g) % 4) < 4 ↔ 2 * (o 2 (y * g) % 4) < 4 :=
        e 2 prime_two (add_mul x y g ▸ i.mul_right g)
      have := L prime_two i h
      omega
    · have e := e p hp (add_mul x y g ▸ h.mul_right g)
      rw [show q p = p from if_neg (by omega)] at e
      obtain ⟨l, m⟩ := L hp h h
      have := Nat.mod_lt (o p (x * g)) hp.pos
      have := Nat.mod_lt (o p (y * g)) hp.pos
      have t : o p (x * g) % p ≠ 0 := fun h => m (dvd_of_mod_eq_zero h)
      have := eq_of_dvd_of_lt_two_mul (by omega)
        (dvd_of_mod_eq_zero ((Nat.add_mod ..).symm.trans (mod_eq_zero_of_dvd l))) (by omega)
      omega
  have N n : n ≤ 2 ^ f n + 1 := by
    by_contra! h
    have : f n + 1 ≤ f n := (hf n).2 fun A c => not_lt.1 fun i => by
      have j := pred_card_le_card_erase (s := A) (a := 0)
      rw [c] at j
      have := j.trans ((K A).trans (Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ i)))
      omega
    omega
  refine ⟨.of_bound 3 (eventually_atTop.2 ⟨3, fun n h => ?_⟩), .of_bound (2 * (Real.log 4 + 1)) ?_⟩
  · have := N n
    have i : 2 ≤ 2 ^ f n := Nat.le_self_pow (fun i => by rw [i] at this; omega) 2
    have j : n ≤ 4 ^ f n := by
      rw [show 4 = 2 * 2 from rfl, mul_pow]
      nlinarith
    have j := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 j)
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_natCast]
    push_cast at j
    rw [Real.log_pow] at j
    have := Real.log_le_sub_one_of_pos (x := 4) (by norm_num)
    nlinarith [(f n).cast_nonneg (α := ℝ)]
  · filter_upwards [(tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun n => Nat.le_mul_of_pos_left n two_pos) tendsto_id)).eventually
      (Chebyshev.eventually_primeCounting_le one_pos), eventually_ge_atTop 2] with n h i
    simp only [Function.comp_apply, floor_natCast] at h
    have j : f n ≤ primeCounting (2 * n) := by
      refine ((hf n).1 (Icc 1 n) (by simp)).trans ?_
      rw [← primesLE_card_eq_primeCounting]
      refine card_le_card fun p hp => ?_
      obtain ⟨hp, h, _⟩ := mem_primeFactors.1 hp
      obtain ⟨x, k, h⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
      simp only [mem_offDiag, Finset.mem_Icc] at k
      have := le_of_dvd (by omega) (show p ∣ x.1 + x.2 from h)
      exact mem_primesLE.2 ⟨by omega, hp⟩
    have i : (2 : ℝ) ≤ n := by exact_mod_cast i
    have l := Real.log_pos (by linarith : (1 : ℝ) < n)
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    push_cast at h
    calc (f n : ℝ) ≤ _ := Nat.cast_le.2 j
      _ ≤ _ := h
      _ ≤ (Real.log 4 + 1) * (2 * n) / Real.log n := div_le_div_of_nonneg_left (by positivity) l
        (Real.log_le_log (by linarith) (by linarith))
      _ = _ := by ring
