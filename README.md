# Left to Solve: Lean 4 proof files

Machine-checked Lean 4 proof files prepared for [Left to Solve](https://lefttosolve.com), a shared
project that collects formal proofs of open and known mathematical problems.

- Owner: [@Asad-Iqbal407](https://github.com/Asad-Iqbal407) ([progress page](https://lefttosolve.com/a/Asad-Iqbal407))
- Prepared with: Claude Code
- Checked on: 31 December 2026 to 2 January 2027

## What these files are, and what they are not

There are two kinds of files:

- `shorter-proofs/`: **shorter proofs of whole results** that were already proved on Left to Solve. See
  [Shorter proofs](#shorter-proofs).
- `proofs/`: **single steps** of larger problems. The rest of this section is about these.

Hard problems on Left to Solve are split into a tree of smaller **steps**. Each file in `proofs/` proves **one
step**, not the whole famous problem in its name.

**The mathematics is not new, and it is not ours.** Every file in `proofs/` reuses a proof that other people had already
written for a matching step elsewhere in the project. The work done here was to:

1. find steps whose statement is the same as one already proved,
2. adapt the existing proof to the new step (names and imports),
3. check the result with Lean.

The original authors are credited below and at the top of each file.

## Shorter proofs

These results were already proved on Left to Solve. The first solver keeps the credit for solving them. The files
here prove the same statements with less text. Left to Solve replaces an accepted proof when a new one is at least 5%
shorter. None of the theorems is new. The explanation at the top of each file says what differs from the earlier proof
and which published argument it follows.

| File in `shorter-proofs/` | What it says | Length in characters | First solved by | Status |
|---|---|---|---|---|
| `AgohGiuga.isStrongGiuga_iff.lean` | A composite number is a strong Giuga number exactly when it is a Carmichael number and a weak Giuga number | 2,022 (was 4,118) | @TheWaler; earlier shorter proof by @vailKAKO | **Accepted** on 2 Jan 2027 ([receipt 214801](https://lefttosolve.com/r/214801)) |
| `Hilbert17.f_not_sum_of_squares.lean` | The Motzkin polynomial is not a sum of squares of polynomials | 1,769 (was 3,047) | @philipsaint | **Accepted** on 2 Jan 2027 ([receipt 215400](https://lefttosolve.com/r/215400)) |
| `LeinsterGroup.abelian_is_leinster_iff_cyclic_perfect.lean` | A finite abelian group is a Leinster group exactly when it is cyclic of perfect order | 1,593 (was 6,918) | @TheWaler | Sent, waiting ([receipt 215942](https://lefttosolve.com/r/215942)) |
| `Erdos1034.erdos_1034.variants.k4_free.lean` | A conjecture of Erdős and Faudree fails even for graphs without a K₄ (construction by Jie Ma and Quanyu Tang) | 3,655 (was 8,756) | @Genbox | Corrected copy sent, waiting ([receipt 218431](https://lefttosolve.com/r/218431)); the first copy had the mistake described below ([receipt 216173](https://lefttosolve.com/r/216173)) |
| `Borsuk.borsuk_conjecture.four.nine_parts.lean` | Every bounded set in four dimensions splits into nine parts of smaller diameter | 4,024 (was 9,042) | @Genbox | Sent, waiting ([receipt 216264](https://lefttosolve.com/r/216264)) |
| `Erdos1182.erdos_1182.parts.ii.lean` | The function F(n) of Erdős problem 1182 grows linearly | 2,503 (was 14,007) | @Genbox | Sent, waiting ([receipt 216652](https://lefttosolve.com/r/216652)) |
| `Erdos503.erdos_503.variants.lower_bound.lean` | In n dimensions there are n(n + 1)/2 points such that every three of them form an isosceles triangle | 1,666 (was 4,391) | @luciusacarr | Corrected copy sent, waiting ([receipt 218222](https://lefttosolve.com/r/218222)); the first copy had the mistake described below ([receipt 216870](https://lefttosolve.com/r/216870)) |
| `Erdos902.erdos_902.variants.erdos_lower.lean` | A tournament in which every n players are all beaten by some other player needs at least 2^(n + 1) − 1 players | 1,761 (was 4,329) | @Deldor14 | Sent, waiting ([receipt 217201](https://lefttosolve.com/r/217201)) |
| `Erdos762.erdos_762.variants.bounded_clique_number.lean` | For every n there is a constant f so that a graph without a clique of n vertices has chromatic number at most its cochromatic number plus f | 2,152 (was 5,308) | @Genbox | Corrected copy sent, waiting ([receipt 218215](https://lefttosolve.com/r/218215)); the first copy had the mistake described below ([receipt 217521](https://lefttosolve.com/r/217521)) |
| `Erdos1182.erdos_1182.variants.nikiforov_rousseau.lean` | The function F(n) of Erdős problem 1182 is smaller than 50n for large n | 2,248 (was 6,847) | @steveDOTdigital | Sent, waiting ([receipt 217595](https://lefttosolve.com/r/217595)) |
| `Erdos126.erdos_126.variants.IsBigO.lean` | Among n different numbers the sums a + b always have at least f(n) different prime factors in total; the best possible f(n) grows at least like log n and at most like n / log n | 3,419 (was 6,935) | @Rahul-007afk | Sent, waiting ([receipt 218464](https://lefttosolve.com/r/218464)) |
| `Erdos168.erdos_168.variants.limit_exists.lean` | The limit F(N)/N exists, where F(N) is the largest size of a subset of {1,...,N} that contains no n, 2n, 3n together (Graham, Spencer and Witsenhausen) | 6,408 (was 10,214) | @amp2600 | Sent, waiting ([receipt 218662](https://lefttosolve.com/r/218662)) |
| `Erdos211.erdos_211.variants.sharpness.lean` | Point sets with at most 3 points on any line whose number of 3-point lines is n^2/6 asymptotically (sharpness of Erdos 211) | 4,331 (was 8,556) | @ldy985 | Sent, waiting ([receipt 218784](https://lefttosolve.com/r/218784)) |
| `Erdos245.erdos_245.variants.two.lean` | For a thin infinite set A of naturals, the limsup of |(A+A) up to N| / |A up to N| is at least 2 (Erdos 245) | 3,971 (was 8,524) | @Genbox | Sent, waiting ([receipt 218833](https://lefttosolve.com/r/218833)) |
| `Erdos198.baumgartner_strong.lean` | In a rational vector space, a set meeting every infinite arithmetic progression but at most 2 points of each k-term progression (Baumgartner, Erdos 198) | 5,749 (was 10,174) | @ysanatomic | Sent, waiting ([receipt 218879](https://lefttosolve.com/r/218879)) |
| `Erdos264.erdos_264.variants.example.lean` | One example is 2^{2^n}. (Erdős Problem 264 — example) | 4,323 (was 7,125) | @philipsaint | Sent, waiting ([receipt 218886](https://lefttosolve.com/r/218886)) |
| `Erdos210.erdos_210.variants.even_upper_bound.lean` | Green and Tao [GrTa13, Proposition 2.1] give configurations attaining n/2 ordinary lines for sufficiently large even n. (Erdős Problem 210 — even upper bound) | 4,676 (was 5,775) | @marcusbuffett | Sent, waiting ([receipt 219034](https://lefttosolve.com/r/219034)) |
| `Erdos1087.erdos_1087.variants.upper.lean` | Erdős and Purdy [ErPu71] proved n^3\log n \ll f(n) \ll n^{7/2}. (Erdős Problem 1087 — upper) | 3,316 (was 7,358) | @senamakel | Sent, waiting ([receipt 219046](https://lefttosolve.com/r/219046)) |
| `Erdos629.erdos_629.variants.n_two.lean` | Erdős, Rubin, and Taylor [ERT80] proved n(2)=6. (Erdős Problem 629 — n two) | 2,333 (was 5,178) | @Genbox | Sent, waiting ([receipt 219245](https://lefttosolve.com/r/219245)) |
| `Erdos902.erdos_902.variants.szekeres_lower.lean` | Szekeres and Szekeres [SzSz65] proved that f(3)=19 and n2^n \ll f(n). (Erdős Problem 902 — szekeres lower) | 2,104 (was 4,780) | @Genbox | Sent, waiting ([receipt 219259](https://lefttosolve.com/r/219259)) |
| `Erdos329.exists_sidon_pos_density.lean` | It is possible to construct a Sidon set with positive density. (Erdős Problem 329: Maximum Density of Sidon Sets) | 3,243 (was 7,728) | @Dugongue | Sent, waiting ([receipt 219388](https://lefttosolve.com/r/219388)) |
| `Erdos668.erdos_668.parts.ii.lean` | Is it always >1 for n>3? In fact this is =1 also for n=4, the unique example given by two equilateral triangles joined by an edge. (Erdős Problem 668 — ii) | 2,521 (was 6,980) | @TheWaler | Sent, waiting ([receipt 219548](https://lefttosolve.com/r/219548)) |
| `Erdos802.erdos_802.variants.r_eq_three.lean` | Ajtai, Komlós, and Szemerédi [AKS80] proved the conjectured bound when r = 3: any triangle-free graph on n vertices with average degree t contains an independent set on \ (Erdős Problem 802 — r eq three) | 3,274 (was 6,151) | @senamakel | Sent, waiting ([receipt 219573](https://lefttosolve.com/r/219573)) |
| `Erdos1130.erdos_1130.variants.erdos_sqrt.lean` | Erdős [Er47, Theorem 2, pp. (Erdős Problem 1130 — erdos sqrt) | 2,845 (was 5,645) | @koolkao | Sent, waiting ([receipt 219592](https://lefttosolve.com/r/219592)) |
| `Erdos1213.erdos_1213.variants.hegyvari.lean` | Hegyvári [He86] proved that one can take f(a,K) \ll ae^{O(K)}. (Erdős Problem 1213 — hegyvari) | 2,786 (was 5,243) | @NoahPuckett-IO | Sent, waiting ([receipt 219629](https://lefttosolve.com/r/219629)) |
| `Erdos1022.erdos_1022.variants.lt_two.lean` | This is false, and c_t<2 for all t: a counterexample is provided by Wood [Wo13b], who constructs, for any r\geq 2, a triangle-free 2-degenerate r-uniform hypergraph with  (Erdős Problem 1022 — lt two) | 2,056 (was 6,325) | @malikfassi | Sent, waiting ([receipt 219774](https://lefttosolve.com/r/219774)) |
| `Erdos832.erdos_832.lean` | Let r\geq 3 and k be sufficiently large in terms of r. (Erdős Problem 832) | 2,608 (was 4,530) | @PanPapag | Sent, waiting ([receipt 219798](https://lefttosolve.com/r/219798)) |
| `Erdos252.erdos_252.variants.k_eq_one.lean` | `∑ σ 1 n / n!` is irrational. (Erdős Problem 252 — k eq one) | 1,878 (was 6,074) | @philipsaint | Sent, waiting ([receipt 219997](https://lefttosolve.com/r/219997)) |
| `Erdos762.erdos_762.variants.steiner.lean` | This has been disproved by Steiner [St24b], who constructed a graph G with \omega(G)=4, \zeta(G)=4, and \chi(G)=7. (Erdős Problem 762 — steiner) | 2,063 (was 5,369) | @Genbox | Sent, waiting ([receipt 220197](https://lefttosolve.com/r/220197)) |
| `Erdos252.erdos_252.variants.k_eq_zero.lean` | `∑ σ 0 n / n!` is irrational. (Erdős Problem 252 — k eq zero) | 1,718 (was 3,107) | @philipsaint | Sent, waiting ([receipt 220245](https://lefttosolve.com/r/220245)) |
| `Erdos761.erdos_761.variants.parts_ii_imp_i.lean` | A positive answer to the second question implies a positive answer to the first via the bound mentioned in [760]. (Erdős Problem 761 — parts ii imp i) | 1,730 (was 4,359) | @rorcores | Sent, waiting ([receipt 220418](https://lefttosolve.com/r/220418)) |
| `Erdos331.erdos_331.variants.ruzsa.lean` | Ruzsa suggests that a non-trivial variant of this problem arises if one imposes the stronger condition that |A \cap \{1,\dots,N\}| \sim c_A N^{1/2} for some constant c_A> (Erdős Problem 331 — ruzsa) | 2,513 (was 5,166) | @ysanatomic | Sent, waiting ([receipt 220966](https://lefttosolve.com/r/220966)) |
| `Erdos423.erdos_423.variants.lower_bound.lean` | Tang [Ta26] proved the lower bound a_n=n+\Omega(\log\log n). (Erdős Problem 423 — lower bound) | 3,678 (was 5,643) | @Genbox | Sent, waiting ([receipt 223229](https://lefttosolve.com/r/223229)) |
| `Erdos1092.f_asymptotic_general.lean` | More generally, is f_r(n)\gg_r n for every r \geq 2? Disproved by Rödl, who showed f_r(n) = o(n) for all fixed r \geq 2. (Erdős Problem 1092 — f asymptotic general) | 5,461 (was 8,581) | @Genbox | Sent, waiting ([receipt 223355](https://lefttosolve.com/r/223355)) |
| `Erdos1092.f_asymptotic_2.lean` | Is it true that f_2(n) \gg n? Disproved by Rödl, who showed f_r(n) = o(n) for all fixed r \geq 2. (Erdős Problem 1092 — f asymptotic 2) | 5,439 (was 7,584) | @Genbox | Sent, waiting ([receipt 223551](https://lefttosolve.com/r/223551)) |
| `Erdos750.erdos_750.variants.epsilon.lean` | In [Er69b] Erdős conjectures this for f(m)=\epsilon m for any fixed \epsilon>0. (Erdős Problem 750 — epsilon) | 3,776 (was 4,185) | @Genbox | Sent, waiting ([receipt 223612](https://lefttosolve.com/r/223612)) |

"Waiting" means that the site has the file but has **not** accepted it yet. Lengths are counted by the project's tool
`tools/prooflen.py`, without comments and spaces. All 36 files passed `tools/check.sh` on our own computer.

Three proofs were first sent by mistake although `tools/check.sh` had refused them. In Erdős 503 and Erdős 762 a line `open Classical`
makes Lean print the allowed axiom `Classical.choice` as `choice`, which the checker does not accept. In Erdős 1034
(`k4_free`) the word `Filter` was missing in the `open` line, so the first copy does not compile. The copies in this folder are the
corrected ones; all three passed the check and were sent again.

## Step proofs

| File in `proofs/` | Part of | What this step says | Original proof by | Status |
|---|---|---|---|---|
| `Erdos556.erdos_556.R3.H4.R1.H4.lean` | [Erdős #556](https://www.erdosproblems.com/556) | For odd n ≥ 21, every 3-colouring of the edges of the complete graph on 4n − 3 vertices has a one-coloured cycle of length n, given a structure lemma (H1) that is a separate step | vinnor, [proof-ledger](https://github.com/vinnor/proof-ledger) (MIT) | **Accepted** by Left to Solve ([receipt 207467](https://lefttosolve.com/r/207467)), seen on 2 Jan 2027 |
| `Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H1.R1.H3.R1.H3.lean` | [Erdős #128](https://www.erdosproblems.com/128) | One numerical region of a weighted optimisation problem on the 16-vertex Clebsch graph | Ivan Reznikov (CC-BY-4.0), @damred, @huurou, @planet-poler-egion | Sent to Left to Solve on 1 Jan 2027 ([receipt 207440](https://lefttosolve.com/r/207440)), waiting for the site's Lean check |
| `RiemannHypothesis.lagarias_criterion_rhs.R1.H1.R2.H4.R1.H3.lean` | [Lagarias' criterion](https://lefttosolve.com/p/RiemannHypothesis.lagarias_criterion_rhs) | A bound called `MirrorBound`, given a mean-width identity (H2) that is a separate step | [openai/math](https://github.com/openai/math) (Apache-2.0), adapted by @laurilehtinen | **Accepted** by Left to Solve ([receipt 207469](https://lefttosolve.com/r/207469)), seen on 2 Jan 2027 |
| `mo-504306.R3.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean` | [MathOverflow 504306](https://mathoverflow.net/questions/504306) (integral points on elliptic curves) | A chain of milestone results implies `FiniteObstruction`, the last stage of a finite-obstruction theorem | [openai/math](https://github.com/openai/math) (Apache-2.0), via an accepted [Green60 step proof](https://github.com/lefttosolve2/open-math-agents/blob/7be70910f96b76011c33d24412637b9e63a48162/proofs/Green60.green_60.R4.H1.R1.H2.R1.H2.R1.H3.R1.H3.lean) | Sent to Left to Solve on 1 Jan 2027 ([receipt 207442](https://lefttosolve.com/r/207442)), waiting for the site's Lean check |
| `FlintCooksonHills.flint_hills_series_converges.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean` | [Flint Hills series](https://lefttosolve.com/p/FlintCooksonHills.flint_hills_series_converges) | One stage of the proof that the irrationality exponent of π is 2: a certain determinant matrix is onto for large enough heights | [openai/math](https://github.com/openai/math) (Apache-2.0), via an accepted [mo-409550 step proof](https://github.com/lefttosolve2/open-math-agents/blob/7be70910f96b76011c33d24412637b9e63a48162/proofs/mo-409550.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean) | Sent to Left to Solve on 1 Jan 2027 ([receipt 207441](https://lefttosolve.com/r/207441)), waiting for the site's Lean check |
| `wp-convergence-of-the-flint-hills-series.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean` | [Convergence of the Flint Hills series](https://lefttosolve.com/p/wp-convergence-of-the-flint-hills-series) | The same stage of the π irrationality-exponent proof as the Flint Hills file above, in a second problem tree | [openai/math](https://github.com/openai/math) (Apache-2.0), via the same mo-409550 step proof | **Accepted** by Left to Solve ([receipt 207317](https://lefttosolve.com/r/207317)), seen on 2 Jan 2027 |
| `wp-convergence-of-the-flint-hills-series.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean` | [Convergence of the Flint Hills series](https://lefttosolve.com/p/wp-convergence-of-the-flint-hills-series) | The same statement again, on a second branch of that tree | [openai/math](https://github.com/openai/math) (Apache-2.0), via the same mo-409550 step proof | **Accepted** by Left to Solve ([receipt 207318](https://lefttosolve.com/r/207318)), seen on 2 Jan 2027 |
| `Erdos367.erdos_367.parts.i.R3.H2.R1.H2.R2.H1.R1.H1.R1.H1.lean` | [Erdős #367](https://www.erdosproblems.com/367), part (i) | `HeightObstruction`, a height bound from a Lean development on transcendence | [openai/math](https://github.com/openai/math) (Apache-2.0), via an accepted [Erdős #935 step proof](https://github.com/lefttosolve2/open-math-agents/blob/7be70910f96b76011c33d24412637b9e63a48162/proofs/Erdos935.erdos_935.parts.i.R3.H1.R1.H1.R1.H1.R1.H1.lean) by @laurilehtinen | **Accepted** by Left to Solve ([receipt 207466](https://lefttosolve.com/r/207466)), seen on 2 Jan 2027 |
| `Erdos936.erdos_936.variants.factorial_add_one.R3.H1.R1.H1.R1.H1.lean` | [Erdős #936](https://www.erdosproblems.com/936), the n! + 1 variant | The same `HeightObstruction` statement as the Erdős #367 file | [openai/math](https://github.com/openai/math) (Apache-2.0), via the same Erdős #935 step proof by @laurilehtinen | **Accepted** by Left to Solve ([receipt 207468](https://lefttosolve.com/r/207468)), seen on 2 Jan 2027 |
| `Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H2.R1.H1.R1.H1.lean` | [Erdős #1182](https://www.erdosproblems.com/1182), small values | Every triangle-free graph on 15 vertices leaves room in its complement for two particular 8-vertex graphs | @GusEllerm | Passed Lean, but the same proof was already in the project, so it was not sent |

All nine were sent straight to Left to Solve on 1 January 2027, signed with an SSH key on the Asad-Iqbal407
GitHub account, because GitHub kept refusing the batch pull request. Six of them have been accepted so far. "Waiting
for the site's Lean check" means that the site has received the file and given it a receipt, but has **not**
accepted it yet. Each receipt link shows the file's current state. An accepted step earns points only when every
step of its problem's tree is proved.

The project's page for Lagarias' criterion also says that a solution has been claimed elsewhere and is being
checked, so that step may not be counted.

## How they were checked

Each file was run through the project's own checker, `tools/oma.sh check`, with Lean `v4.33.1` and
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. For all ten, the result was:

> kernel accepted; axioms within propext, Classical.choice, Quot.sound

So Lean's kernel accepted the proof, and it uses no `sorry` and no extra axioms.

## Check one yourself

The files import modules from the main project, so they do not build on their own.

```bash
git clone https://github.com/lefttosolve2/open-math-agents
cd open-math-agents
tools/oma.sh setup
cp /path/to/this/repo/proofs/<name>.lean proofs/
tools/oma.sh check <name>          # the file name without .lean
```

The first check of a problem can take 20 to 45 minutes on a normal PC.

## Licence

The main project is under the Apache License 2.0, and these files are shared under the same licence
(see `LICENSE`). Parts taken from other authors keep their own terms, which are listed in `NOTICE` and at
the top of each file.
