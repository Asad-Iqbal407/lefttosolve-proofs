import FormalConjectures.ErdosProblems.«629»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos629.erdos_629.variants.n_two.lean

/-!
Shorter proof of `n(2) = 6`, a theorem of Erdős, Rubin and Taylor [ERT80].

Upper bound: the complete bipartite graph with parts `{0, 1}` and `{2, 3, 4, 5}` and the lists `01, 23, 02, 03, 12, 13`.
Lower bound: with at most five vertices, one side has at most two vertices `a, b`. As in the accepted proof, colour this
side first. If `a` and `b` have no common colour, each of the four choices of colours must be blocked by its own vertex
on the other side, and there are only three. One lemma `M` extends a colouring of one side in all cases.
-/

open SimpleGraph Finset

theorem M {V} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) {L : V → Finset ℕ} (i) (f : V → ℕ) (hf : ∀ v, c v = i → f v ∈ L v) (h : ∀ v, c v ≠ i → ∃ x ∈ L v, ∀ w, c w = i → f w ≠ x) : ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v := by
  choose r h using h
  exact ⟨.mk (fun v => if h : c v = i then f v else r v h) fun {v w} e => by
    have := c.valid e
    grind, fun v => by
    change dite .. ∈ _
    grind⟩

theorem P {m} (hm : m < 6) {G : SimpleGraph (Fin m)} (hG : G.Colorable 2) : G.IsKChoosable 2 := by
  intro L hL
  have ⟨c⟩ := hG
  have ⟨i, hi⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul c (n := 3) (by simpa)
  by_cases H : ∃ x, ∀ v, c v = i → x ∈ L v
  · have ⟨x, H⟩ := H
    exact M c i (fun _ => x) H fun v _ => by
      have := exists_mem_ne (by simp [hL] : 1 < #(L v)) x
      grind
  push Not at H
  have ⟨a, ha, _⟩ := H 0
  have ⟨x, hx⟩ := card_pos.1 (by simp [hL] : 0 < #(L a))
  have ⟨b, hb, hx'⟩ := H x
  have n : a ≠ b := by grind
  have A v (h : c v = i) : v = a ∨ v = b := by
    have := (eq_of_subset_of_card_le (by grind : {a, b} ⊆ ({v | c v = i} : Finset _)) (by rw [card_pair n]; omega))
    have := congr(v ∈ $this)
    simpa [h] using this
  have D z (h : z ∈ L a) : z ∉ L b := by
    have ⟨v, hv, _⟩ := H z
    grind
  by_contra! N
  have T p (hp : p ∈ L a ×ˢ L b) : ∃ v ∈ ({a, b} : Finset _)ᶜ, L v = {p.1, p.2} := by
    by_contra! g
    have ⟨C, hC⟩ := M c i (L := L) (fun v => if v = a then p.1 else p.2) (by grind) fun v hv => by
      by_contra! q
      refine g v (by simp; grind) (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hL]; exact card_le_two))
      have := q x hx
      grind
    have := N C
    grind
  have : Nonempty (Fin m) := ⟨a⟩
  choose! g h using T
  have := card_le_card_of_injOn g (fun p hp => (h p hp).1) fun p hp q hq e => by
    have t : ({p.1, p.2} : Finset ℕ) = {q.1, q.2} := by rw [← (h p hp).2, e, (h q hq).2]
    have := congr(p.1 ∈ $t)
    have := congr(p.2 ∈ $t)
    simp at hp hq this
    ext <;> grind
  rw [card_product, hL, hL, card_compl, card_pair n, Fintype.card_fin] at this
  omega

theorem OMA.solution : type_of% @Erdos629.erdos_629.variants.n_two := by
  let c (v : Fin 6) : Fin 2 := if v < 2 then 0 else 1
  let C : ((⊤ : SimpleGraph (Fin 2)).comap c).Coloring (Fin 2) := .mk c fun h => h
  have h : 3 ≤ ((⊤ : SimpleGraph (Fin 2)).comap c).listChromaticNumber := le_csInf ⟨3, fun L hL => by
    choose f hf using fun v => card_pos.1 (by simp [hL] : 0 < #(L v))
    refine M C 0 f (fun v _ => hf v) fun v _ => ?_
    have ⟨x, h, _⟩ := exists_mem_notMem_of_card_lt_card (card_le_two.trans_lt (by simp [hL]) : #{f 0, f 1} < #(L v))
    have : ∀ w, c w = 0 → w = 0 ∨ w = 1 := by decide
    exact ⟨x, h, fun w h => by grind [this w h]⟩⟩ fun k h => by
    by_contra! l
    obtain rfl | l := (Nat.le_of_lt_succ l).eq_or_lt
    · have ⟨D, h⟩ := h ![{0, 1}, {2, 3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}] (by decide)
      have g a b (h : c a ≠ c b) : D a ≠ D b := D.valid h
      simp [Fin.forall_fin_succ, c] at h g
      grind
    · have ⟨D⟩ := h.colorable
      exact D.valid (v := 0) (w := 2) (by decide) (Fin.ext (by omega))
  refine (Erdos629.n_le _ ⟨C⟩ h).antisymm (le_csInf ⟨6, _, ⟨C⟩, h⟩ fun m ⟨G, c, h⟩ => ?_)
  by_contra! l
  exact h.not_ge (Nat.sInf_le (P l c))
