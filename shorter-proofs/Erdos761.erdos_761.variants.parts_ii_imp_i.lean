import FormalConjectures.ErdosProblems.«761»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @rorcores)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos761.erdos_761.variants.parts_ii_imp_i.lean

/-!
Shorter proof that part (ii) implies part (i).

The accepted proof looks for a large clique in `G`. This one applies the hypothesis to `m` disjoint copies of `G`, where
`G` has chromatic number at least `m`. In a cochromatic colouring with fewer than `m` colours, each copy has an edge
with both ends of one colour, and two copies give the same colour: this class is neither a clique nor independent.
An orientation of the subgraph found in this way is, on each copy, part of an orientation of `G`; colour each copy
without monochromatic directed cycles.
-/

open SimpleGraph Relation

theorem OMA.solution : type_of% @Erdos761.erdos_761.variants.parts_ii_imp_i := by
  intro h k
  obtain ⟨m, h⟩ := h k
  refine ⟨m, fun V _ G g => ?_⟩
  obtain ⟨H, t⟩ := h _ (G □ (⊥ : SimpleGraph (Fin m))) (le_iInf₂ fun n ⟨c, hc⟩ => by
    by_contra l
    have l : n < m := by simpa using l
    have j (j : Fin m) : ∃ a b, G.Adj a b ∧ c (a, j) = c (b, j) := by
      by_contra! q
      have : G.Colorable n := ⟨.mk (fun a => c (a, j)) fun {a b} => q a b⟩
      exact l.not_ge (mod_cast g.trans this.chromaticNumber_le)
    choose a b p q using j
    obtain ⟨i, j, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => c (a j, j)) (by simpa)
    obtain t | t := hc (c (a i, i))
    · have := congr(($t).Adj ⟨(a i, i), rfl⟩ ⟨(b i, i), (q i).symm⟩)
      simp [p] at this
    · have := congr(($t).Adj ⟨(a i, i), rfl⟩ ⟨(a j, j), e.symm⟩)
      simp [n] at this)
  refine t.trans (le_iInf₂ fun k hk => iInf₂_le k fun D o => ?_)
  let R j a b := ∃ x y, x.1 = (a, j) ∧ y.1 = (b, j) ∧ D.Adj x y
  choose c hc using fun j => hk ⟨fun a b => G.Adj a b ∧ (R j a b ∨ ¬R j b a ∧ Finite.equivFin V a < Finite.equivFin V b)⟩ ⟨fun _ _ h => h.1, fun a b h => by
    have u : ¬(R j a b ∧ R j b a) := by
      rintro ⟨⟨x, y, p, q, r⟩, z, w, s, t, u⟩
      obtain rfl := Subtype.ext (p.trans t.symm)
      obtain rfl := Subtype.ext (q.trans s.symm)
      exact (o.2 _ _ (o.1 _ _ r)).1 r u
    have v := (Finite.equivFin V).injective.ne h.ne
    have := h.symm
    clear_value R
    grind⟩
  have S x y (h : D.Adj x y) := by simpa using H.coe_adj_sub _ _ (o.1 x y h)
  refine ⟨fun x => c x.1.2 x.1.1, fun i v h => hc v.1.2 i v.1.1 (?_ : v.1.2 = v.1.2 ∧ _).2⟩
  let E j a b := c j a = i ∧ c j b = i ∧ G.Adj a b ∧ (R j a b ∨ ¬R j b a ∧ Finite.equivFin V a < Finite.equivFin V b)
  have T w (h : TransGen (fun a b : H.verts => c a.1.2 a.1.1 = i ∧ c b.1.2 b.1.1 = i ∧ D.Adj a b) v w) : v.1.2 = w.1.2 ∧ TransGen (E v.1.2) v.1.1 w.1.1 := by
    have s x y (e : v.1.2 = x.1.2) (h : c x.1.2 x.1.1 = i ∧ c y.1.2 y.1.1 = i ∧ D.Adj x y) : v.1.2 = y.1.2 ∧ E v.1.2 x.1.1 y.1.1 := by
      have q := S _ _ h.2.2
      exact ⟨e.trans q.2, e ▸ h.1, e ▸ q.2 ▸ h.2.1, q.1, .inl ⟨x, y, Prod.ext rfl e.symm, Prod.ext rfl (e.trans q.2).symm, h.2.2⟩⟩
    induction h with
    | single h => exact (s _ _ rfl h).imp_right .single
    | tail _ h j => exact (s _ _ j.1 h).imp_right j.2.tail
  exact T v h
