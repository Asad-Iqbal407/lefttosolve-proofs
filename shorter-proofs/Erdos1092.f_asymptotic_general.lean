import FormalConjectures.ErdosProblems.«1092»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1092.f_asymptotic_general.lean

/-!
Shorter proof with a different graph: the vertices are `ZMod N × ZMod K` with `N` and `K` odd, and `(x, y)` is joined to
`(3 * x, y + 1)`, `(x + 1, y)` and `(x + 3, y)`.

It has no 3-colouring. Write `F i v = ±1` for the step of the colour along the edge of type `i` at `v`. The closed walks
of length four, `v → v + 1 → 3 * v + 3` and `v → 3 * v → 3 * v + 3`, give `∑ F 1 = ∑ F 2`, and the walks of three unit steps give
`3 * ∑ F 1 = ∑ F 2`. So `∑ F 1 = 0`, but it is a sum of `N * K` odd numbers.

Every subgraph with `m` vertices becomes bipartite after removing few edges: for a base point `z`, the parity of
`y + 3 ^ (K - 1 - y) * x` changes along all edges except at some bad vertices. Every vertex is bad for at most `2 * N` of the
`N * K` base points, so some `z` has at most `2 * m / K` bad vertices. The accepted proof also uses a winding argument and averages over cuts, for a layered odd cycle
with an apex. I do not know whether this graph is in the literature.
-/

open Finset Filter
open scoped Classical

def d (a b : Fin 3) : ℤ := 2 * (if b = a + 1 then 1 else 0) - 1

theorem OMA.solution : type_of% @Erdos1092.f_asymptotic_general := by
  intro h
  obtain ⟨g, hg, o⟩ := h 2 le_rfl
  obtain ⟨C, o⟩ := o.bound
  obtain ⟨m, o⟩ := eventually_atTop.1 o
  obtain ⟨D, hD⟩ := exists_nat_ge C
  obtain ⟨K, hK⟩ : ∃ K, K = 6 * (m + D) + 3 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 6 * (K * 3 ^ K) + 5 := ⟨_, rfl⟩
  have := Nat.le_mul_of_pos_left (3 ^ K) (by omega : 0 < K)
  have : Fact (1 < K) := ⟨by omega⟩
  have : Fact (1 < N) := ⟨by omega⟩
  let σ : Fin 3 → ZMod N × ZMod K → ZMod N × ZMod K := ![fun v => (3 * v.1, v.2 + 1), (· + (1, 0)), (· + (3, 0))]
  let e := Fintype.equivFin (ZMod N × ZMod K)
  refine absurd (hg _ ((SimpleGraph.fromRel fun a b => ∃ i, b = σ i a).comap e.symm) fun H => ?_) fun h => ?_
  · let f (u : H.verts) := e.symm u
    have hf : f.Injective := e.symm.injective.comp Subtype.val_injective
    let j (z v : ZMod N × ZMod K) := (v.2 - z.2).val
    let q (z v : ZMod N × ZMod K) := (3 ^ (K - 1 - j z v) * v.1 + z.1 : ZMod N).val
    let B z v := j z v = K - 1 ∨ N ≤ q z v + 3 ^ K
    have P z v i (h : ¬B z v) : (j z (σ i v) + q z (σ i v)) % 2 ≠ (j z v + q z v) % 2 := by
      have l : j z v < K := ZMod.val_lt _
      simp only [B, not_or, not_le] at h
      have V l (hl : l ≤ K) : q z v + 3 ^ l = (3 ^ (K - 1 - j z v) * v.1 + z.1 + 3 ^ l : ZMod N).val := by
        have := Nat.pow_le_pow_right (by simp : 0 < 3) hl
        have t : ((3 ^ l : ℕ) : ZMod N).val = 3 ^ l := ZMod.val_cast_of_lt (by omega)
        push_cast at t
        rw [ZMod.val_add_of_lt (by show q z v + _ < N; rw [t]; omega), t]
      have O l : 3 ^ l % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
      fin_cases i
      · have a : j z (σ 0 v) = j z v + 1 := by
          simp only [j, σ, Matrix.cons_val_zero, add_sub_right_comm]
          rw [ZMod.val_add_of_lt (by show j z v + _ < K; rw [ZMod.val_one]; omega), ZMod.val_one]
        have b : q z (σ 0 v) = q z v := by
          simp only [q, a]
          rw [show K - 1 - j z v = K - 1 - (j z v + 1) + 1 by omega, pow_succ, mul_assoc]
          rfl
        change (j z (σ 0 v) + q z (σ 0 v)) % 2 ≠ _
        omega
      · have a := V (K - 1 - j z v) (by omega)
        have := O (K - 1 - j z v)
        have b : j z (σ 1 v) = j z v := by simp [j, σ]
        have : q z (σ 1 v) = q z v + 3 ^ (K - 1 - j z v) := by
          rw [a]
          simp only [q, b]
          congr 1
          simp [σ]
          ring
        change (j z (σ 1 v) + q z (σ 1 v)) % 2 ≠ _
        omega
      · have a := V (K - 1 - j z v + 1) (by omega)
        have := O (K - 1 - j z v + 1)
        have b : j z (σ 2 v) = j z v := by simp [j, σ]
        have : q z (σ 2 v) = q z v + 3 ^ (K - 1 - j z v + 1) := by
          rw [a]
          simp only [q, b]
          congr 1
          simp [σ]
          ring
        change (j z (σ 2 v) + q z (σ 2 v)) % 2 ≠ _
        omega
    have Q v : #{z | B z v} ≤ 2 * N := by
      have a := card_le_card_of_injOn (s := {z | j z v = K - 1}) (t := univ) Prod.fst (by simp) fun y hy z hz h =>
        Prod.ext h (sub_right_injective (ZMod.val_injective K ((mem_filter.1 hy).2.trans (mem_filter.1 hz).2.symm)))
      have b := card_le_card_of_injOn (s := {z | N ≤ q z v + 3 ^ K}) (t := Ico (N - 3 ^ K) N ×ˢ univ) (fun z => (q z v, z.2)) (fun z hz => by
        have : q z v < N := ZMod.val_lt _
        simp at hz ⊢
        omega) fun y hy z hz h => by
          have ⟨h, i⟩ := Prod.mk.inj h
          simp only [q, j, i] at h
          exact Prod.ext (add_left_cancel (ZMod.val_injective N h)) i
      have c := card_union_le ({z | j z v = K - 1} : Finset (ZMod N × ZMod K)) ({z | N ≤ q z v + 3 ^ K} : Finset _)
      rw [← filter_or] at c
      simp [ZMod.card] at a b
      have : 3 ^ K * K = K * 3 ^ K := mul_comm ..
      rw [Nat.sub_sub_self (by omega)] at b
      refine le_trans (le_of_eq ?_) (c.trans (by omega : _ ≤ 2 * N))
      congr
    have ⟨z, _, hz⟩ : ∃ z ∈ univ, K * #{u | B z (f u)} ≤ 2 * Fintype.card H.verts := by
      refine exists_le_of_sum_le univ_nonempty ?_
      rw [← mul_sum]
      refine (congrArg (K * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun z u => B z (f u))).trans_le ?_
      refine (Nat.mul_le_mul_left K (sum_le_card_nsmul _ _ _ fun u _ => Q (f u))).trans_eq ?_
      simp [ZMod.card]
      ring
    let T := (({u | B z (f u)} : Finset _) ×ˢ (univ : Finset (Fin 3))).image fun q => s(f q.1, σ q.2 (f q.1))
    have t : #{x ∈ H.coe.edgeFinset | x.map f ∈ T} ≤ #{u | B z (f u)} * 3 :=
      (card_le_card_of_injOn (Sym2.map f) (fun x h => (mem_filter.1 h).2) (Sym2.map.injective hf).injOn).trans (card_image_le.trans (by simp))
    refine ⟨{x ∈ H.coe.edgeFinset | x.map f ∈ T}, filter_subset .., ?_, SimpleGraph.chromaticNumber_le_iff_colorable.2 ⟨.mk (fun u => Fin.ofNat 2 (j z (f u) + q z (f u))) fun {u w} h n => ?_⟩⟩
    · by_cases h : m ≤ Fintype.card H.verts
      · have h := o _ h
        simp only [Real.norm_natCast] at h
        have h := h.trans (mul_le_mul_of_nonneg_right hD (by positivity))
        norm_cast at h
        refine Nat.le_of_mul_le_mul_left (c := K) ?_ (by omega)
        have := Nat.mul_le_mul_right (g (Fintype.card H.verts)) (by omega : 6 * D ≤ K)
        nlinarith
      · have : #{u | B z (f u)} = 0 := by
          by_contra n
          have := Nat.le_mul_of_pos_right K (Nat.pos_of_ne_zero n)
          omega
        omega
    · have ⟨h, k⟩ := SimpleGraph.deleteEdges_adj.1 h
      have n := congrArg Fin.val n
      have R u w i (h : f w = σ i (f u)) (k : s(f u, f w) ∉ T) : (j z (f w) + q z (f w)) % 2 ≠ (j z (f u) + q z (f u)) % 2 := by
        rw [h]
        exact P z _ i fun b => k (mem_image.2 ⟨(u, i), by simpa, by simp [h]⟩)
      have k : s(f u, f w) ∉ T := fun i => k (by simp [i]; exact h)
      obtain ⟨-, ⟨i, h⟩ | ⟨i, h⟩⟩ := H.coe_adj_sub _ _ h
      · exact R u w i h k n.symm
      · exact R w u i h (by rwa [Sym2.eq_swap]) n
  · obtain ⟨c⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable (n := 3)).1 (mod_cast h)
    have k i v : c (e v) ≠ c (e (σ i v)) := c.valid (by
      simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply, SimpleGraph.fromRel_adj]
      refine ⟨fun h => ?_, .inl ⟨i, rfl⟩⟩
      fin_cases i
      · simpa [σ] using congrArg Prod.snd h
      · simpa [σ] using congrArg Prod.fst h
      · have := congrArg Prod.fst h
        simp [σ] at this
        have := Nat.le_of_dvd (by simp) ((ZMod.natCast_eq_zero_iff 3 N).1 (mod_cast this))
        omega)
    have b i (f : ZMod N × ZMod K → ℤ) : ∑ v, f (σ i v) = ∑ v, f v := by
      refine Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 ?_) f
      fin_cases i
      · intro u v h
        have t : ((3 * (2 * (K * 3 ^ K) + 2) : ℕ) : ZMod N) = 1 := by
          rw [show 3 * (2 * (K * 3 ^ K) + 2) = N + 1 by omega]
          simp
        push_cast at t
        simp [σ] at h
        exact Prod.ext (by linear_combination (2 * (K * 3 ^ K) + 2) * h.1 - (u.1 - v.1) * t) h.2
      · exact add_left_injective _
      · exact add_left_injective _
    let F i v := d (c (e v)) (c (e (σ i v)))
    have D : ∀ a b x y : Fin 3, a ≠ b → b ≠ y → a ≠ x → x ≠ y → d a b + d b y = d a x + d x y := by decide
    have E : ∀ a b x y : Fin 3, a ≠ b → b ≠ x → x ≠ y → a ≠ y → d a b + d b x + d x y = d a y := by decide
    have r v : σ 2 (σ 0 v) = σ 0 (σ 1 v) := by simp [σ, mul_add]
    have r' v : σ 2 v = σ 1 (σ 1 (σ 1 v)) := by simp [σ, add_assoc]; norm_num
    have a : ∑ v, (F 1 v + F 0 (σ 1 v)) = ∑ v, (F 0 v + F 2 (σ 0 v)) := sum_congr rfl fun v _ => by
      have h := k 2 (σ 0 v)
      simp only [F, r] at h ⊢
      exact D _ _ _ _ (k 1 v) (k 0 _) (k 0 v) h
    have a' : ∑ v, (F 1 v + F 1 (σ 1 v) + F 1 (σ 1 (σ 1 v))) = ∑ v, F 2 v := sum_congr rfl fun v _ => by
      have h := k 2 v
      simp only [F, r'] at h ⊢
      exact E _ _ _ _ (k 1 v) (k 1 _) (k 1 _) h
    have t : ∑ v, F 1 v = 2 * ∑ v, (if c (e (σ 1 v)) = c (e v) + 1 then 1 else 0) - (N * K : ℕ) := by
      simp only [F, d, sum_sub_distrib, mul_sum]
      simp [ZMod.card]
    have o := Nat.odd_iff.1 (Nat.odd_mul.2 ⟨Nat.odd_iff.2 (by omega : N % 2 = 1), Nat.odd_iff.2 (by omega : K % 2 = 1)⟩)
    simp only [sum_add_distrib, b 1 (F 0), b 0 (F 2), b 1 (F 1), b 1 fun v => F 1 (σ 1 v)] at a a'
    omega
