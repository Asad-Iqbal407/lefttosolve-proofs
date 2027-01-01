import FormalConjectures.Wikipedia.LeinsterGroup

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @TheWaler, PR #220)

/-!
Shorter proof that a finite abelian group is a Leinster group iff it is cyclic of perfect order
(Leinster 2001, Theorem 2.1).

If the group is not cyclic, every element lies in the cyclic subgroup it generates and in the whole group, and
the identity lies in a third subgroup. Counting pairs (element, subgroup) then gives more than twice the order.
-/

open Finset Subgroup

theorem OMA.solution : type_of% @LeinsterGroup.abelian_is_leinster_iff_cyclic_perfect := by
  classical
  intro G _ _
  have C (_ : IsCyclic G) : ∑ H : {H : Subgroup G // H.Normal}, Nat.card H = ∑ d ∈ (Nat.card G).divisors, d := by
    refine sum_nbij' (fun H => Nat.card H) (fun d => ⟨(powMonoidHom d).ker, inferInstance⟩) (fun H _ => Nat.mem_divisors.2 ⟨card_subgroup_dvd_card _, Nat.card_pos.ne'⟩) (by simp) (fun H _ => Subtype.ext (eq_of_le_of_card_ge (fun x hx => ?_) ?_).symm) (fun d hd => ?_) (by simp)
    · exact orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_natCard _ hx)
    · rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (card_subgroup_dvd_card _)]
    · rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hd)]
  rw [LeinsterGroup.IsLeinster, ← Nat.card_eq_fintype_card]
  constructor
  · intro h
    by_cases c : IsCyclic G
    · exact ⟨c, (Nat.perfect_iff_sum_divisors_eq_two_mul Nat.card_pos).2 (C c ▸ h)⟩
    have T (x : G) : (⟨zpowers x, inferInstance⟩ : {H : Subgroup G // H.Normal}) ≠ ⟨⊤, inferInstance⟩ := fun e => c (isCyclic_iff_exists_zpowers_eq_top.2 ⟨x, congrArg Subtype.val e⟩)
    have : Nontrivial G := not_subsingleton_iff_nontrivial.1 fun _ => c inferInstance
    obtain ⟨y, hy⟩ := exists_ne (1 : G)
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter] at h
    rw [sum_comm] at h
    simp only [← card_filter] at h
    have := sum_lt_sum (s := univ) (f := fun _ => 2) (g := fun x : G => #{H : {H : Subgroup G // H.Normal} | x ∈ H.1}) (fun x _ => one_lt_card.2 ⟨_, by simp, _, by simp, T x⟩)
      ⟨1, mem_univ _, two_lt_card.2 ⟨⟨zpowers y, inferInstance⟩, by simp, ⟨zpowers 1, inferInstance⟩, by simp, ⟨⊤, inferInstance⟩, by simp, by simpa using hy, T y, T 1⟩⟩
    rw [h] at this
    simp [mul_comm] at this
  · rintro ⟨c, p⟩
    rw [C c, ← Nat.perfect_iff_sum_divisors_eq_two_mul Nat.card_pos]
    exact p
