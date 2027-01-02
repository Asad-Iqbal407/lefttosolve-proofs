import FormalConjectures.ErdosProblems.«762»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @Genbox)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos762.erdos_762.variants.steiner.lean

/-!
Shorter proof with a smaller graph: the 13 residues modulo 13, where `a` and `b` are joined if `a - b` is not in
`{0, 1, 5, 8, 12}`. This is the complement of the cyclic graph on the cubic residues, which is well known from the Ramsey number
`R(3, 5) = 14`. The accepted proof uses a graph with 19 vertices and a search for colourings.

Three vertices always contain an edge (`A`) and five vertices never form a clique (`B`); both are decided by Lean. So a colour class
has at most two vertices and seven colours are needed, and in a colouring by cliques and independent sets a class has at
most four vertices, so four are needed.
-/

open Finset SimpleGraph

def G : SimpleGraph (Fin 13) := ⟨fun a b => a - b ∉ ({0, 1, 5, 8, 12} : Finset (Fin 13)), ⟨by decide⟩, ⟨by decide⟩⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (a - b ∉ _))

theorem A {s : Finset (Fin 13)} (h : 2 < #s) : ∃ a ∈ s, ∃ b ∈ s, G.Adj a b := by
  have ⟨a, b, c, i, j, k, l⟩ := two_lt_card_iff.1 h
  have := (by decide +kernel : ∀ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) a b c l
  grind

theorem B {s : Finset (Fin 13)} (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b) : #s ≤ 4 := by
  by_contra! n
  have ⟨f, t⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 5) ((Fintype.card_fin 5).trans_le n)
  have k i j (l : i ≠ j) := h _ (t ⟨i, rfl⟩) _ (t ⟨j, rfl⟩) (f.injective.ne l)
  exact (by decide +kernel : ∀ a b, G.Adj a b → ∀ c, G.Adj a c → G.Adj b c → ∀ d, G.Adj a d → G.Adj b d → G.Adj c d → ∀ e, G.Adj a e → G.Adj b e → G.Adj c e → ¬G.Adj d e) _ _ (k 0 1 (by simp)) _ (k 0 2 (by simp)) (k 1 2 (by simp)) _ (k 0 3 (by simp)) (k 1 3 (by simp)) (k 2 3 (by simp)) _ (k 0 4 (by simp)) (k 1 4 (by simp)) (k 2 4 (by simp)) (k 3 4 (by simp))

theorem OMA.solution : type_of% @Erdos762.erdos_762.variants.steiner := by
  have p : ∀ a b : Fin 13, a ≠ b → Fin.ofNat 4 (a % 7) = .ofNat 4 (b % 7) → G.Adj a b := by decide +kernel
  have q : ∀ a b, G.Adj a b → Fin.ofNat 7 (a / 2) ≠ .ofNat 7 (b / 2) := by decide +kernel
  refine ⟨13, G, le_antisymm ?_ (IsClique.card_le_cliqueNum (G := G) (t := {0, 2, 4, 6}) (tc := by simp only [IsClique, Set.Pairwise, mem_coe]; decide +kernel)), le_antisymm (iInf₂_le 4 ⟨fun a => .ofNat 4 (a % 7), fun i => .inr (eq_top_iff.2 fun a b h => p _ _ (Subtype.coe_ne_coe.2 h) (a.2.trans b.2.symm))⟩) (le_iInf₂ fun n ⟨c, hc⟩ => by
    by_contra n
    have ⟨y, h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := 4) (by simp at *; omega)
    obtain t | t := hc y
    · have ⟨a, ha, b, hb, l⟩ := A (s := {x | c x = y}) (by omega)
      have := congr(($t).Adj ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩)
      simp [l] at this
    · refine h.not_ge (B fun a ha b hb l => ?_)
      have := congr(($t).Adj ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩)
      simpa [l] using this), le_antisymm (chromaticNumber_le_iff_colorable.2 ⟨.mk (fun a => .ofNat 7 (a / 2)) fun {a b} => q a b⟩) ?_⟩
  · have ⟨s, h⟩ := G.exists_isNClique_cliqueNum
    exact h.card_eq ▸ B h.isClique
  · by_contra n
    have ⟨c⟩ : G.Colorable 6 := chromaticNumber_le_iff_colorable.1 (Order.le_of_lt_add_one (not_le.1 n))
    have ⟨y, h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := 2) (by simp)
    have ⟨a, ha, b, hb, l⟩ := A h
    exact c.valid l (by simp_all)
