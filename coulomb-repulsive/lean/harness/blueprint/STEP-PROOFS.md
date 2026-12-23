# Proofs of `cube_shape_test` (C5) and `exterior_step_test` (C4), split into lemmas

Written 2026-12-24. The statements are frozen (`Step/Geometry.lean`). `D = spacingD N`, `N D^3 = 1`, `p = likelihoodScale δ N`, `L = logScale N`, `d = c₀ D`. All constants are chosen before `f`, `N`, `t`.

## C5 `cube_shape_test`

No conditioning is needed: after a sum over the cells of the anchors every set of cubes is deterministic, and the expectation factorises.

* **S1 adjacency.** For `d > 0`, two closed cubes meet iff `|c k - c' k| ≤ 1` for the three `k`. So a cell has at most 27 neighbours (itself included).
* **S2 shapes.** For a cell `c` and `n ≥ 1`, the connected `S : Finset GridCell` with `c ∈ S`, `S.card = n` number at most `A^n`, `A = 27^2`. Proof: `S` is the set of points of a walk of `2n` steps (each step one of 27) starting at `c`. Existence of the walk by growth: let `T ⊆ S`, `c ∈ T`, be covered by a closed walk from `c` of length `2(|T|-1)`; if `T ≠ S`, connectivity gives `x ∈ T`, `y ∈ S \ T` adjacent; insert the detour `x → y → x`. The map walk ↦ set of points is then onto.
* **S3 grid null.** For `productLaw f t N`-almost every `Z`, no coordinate of a position is in `d ℤ`; then each position is in exactly one closed cube. (Marginals are absolutely continuous; countable union of planes.)
* **S4 one mark.** For `φ : Pos → ℝ` equal to the constant `l` or to `v ↦ (c/2)|v|` (`c` the decay constant of the data) there is `K = K(φ, data) ≥ 1` with `∫ e^{φ(v)} f_t ≤ K`, and for each finite set `U` of `n` cells `∫ (e^{φ(v)} - 1) 1_{x ∈ U} f_t ≤ K d^3 n = K c₀^3 n/N`. From `f_t ≤ C exp(-c(|x|+|v|))`. For `φ = l` one has `K = K₀ e^l` with `K₀` depending on the data only.
* **S5 a fixed family.** Let `m ≥ 1`, `i : Fin m → Fin N` injective, `cells : Fin m → Finset GridCell`, `c_l ∈ cells l`, `U = ⋃ cells l`, `n = ∑ |cells l|`. Then
  `E[ ∏_l 1{x_{i_l} ∈ cube c_l} e^{φ(v_{i_l})} · ∏_{j ∉ range i} e^{φ(v_j) 1{x_j ∈ U}} ] ≤ ∏_l E₁[1{x ∈ cube c_l} e^{φ(v)}] · exp(K c₀^3 n)`,
  by independence (`lintegral_fintype_prod_eq_prod` or its form for `Measure.pi`) and `(1 + K c₀^3 n/N)^N ≤ exp(K c₀^3 n)`.
* **S6 union.** Off the null set of S3 the anchors (one label in each `cells l`) are distinct, because the families are disjoint. If the sum of `φ` over the labels in `U` exceeds `Θ(n,m)`, some term of S5 has product `≥ e^{Θ(n,m)}`. Markov, then the sum over `i` (at most `N^m` choices), over `c_l` (`∑_c E₁[1{x ∈ cube c} e^φ] ≤ K`, S3), over the shapes with `|cells l| = n_l` (at most `A^{n_l}`, S2):
  `P(∃ bad family with m sets) ≤ (N K)^m ∑_{n_1..n_m ≥ 1} (A e^{K c₀^3})^{n} e^{-Θ(n,m)}`.
  The sum over `(n_l)` of a product is the product of the sums (induction on `m`).
* **S7 constants.** Write `Θ(n,m) = n (log A + 1 + 2) + m (L + log K + 2) + 2 a p` when `K c₀^3 ≤ 1`: the sum in `n_l` is `≤ 1`, each `m` costs `e^{-2m}`, total `≤ e^{-2 a p}`, for both choices of `φ` together `≤ e^{-a p}`.
  - Count: `φ = l`. Choose `l` with `l η ≥ log A + 3`, then `c₀ ≤ 1` with `K c₀^3 ≤ 1` (`K = K₀ e^l`), then `C` with `l C ≥` the other coefficients (use `L ≥ log 4 ≥ 1`). Here `c₀`, `C` depend on `η` and the data only, not on `a`: the term `2 a p` goes into `C a p`.
  - Speeds: `φ = (c/2)|v|`, with `c₀` also so small that `K c₀^3 ≤ 1` for this `K`.
* **S8 good set.** `G` is the set of `Z` of the conclusion itself. It is measurable: a countable intersection over `m`, `cells` (countable types) of measurable sets (finitely many labels, closed cubes). `m = 0` is trivial.

Sizes: S1 40, S2 150, S3 60, S4 120, S5 120, S6 200 (two lemmas), S7 100, S8 80.

## C4 `exterior_step_test`

`h(x) = N^{-1}(K_ε(x) - χ(|x|/(d/4)) K_ε(x))` vanishes for `|x| ≤ d/8·c_χ` (the plateau of the cutoff), `|h(x)| ≤ C min(D, N^{-1}|x|^{-2})`; constants may depend on `c₀`.

* **E1 one row, mean and variance.** For every `y`: `|∫ h(y-x) ρ_t(x) dx - N^{-1} E_t(y)| ≤ C N^{-1} D` (the removed part `∫_{|x| ≤ d} |x|^{-2}`; the soft core only reduces the force); `N ∫ |h(y-x)|^2 ρ_t ≤ C D^2`; `N ∫ |h(y-x)| ρ_t ≤ C`. Also `|1/(N-1) - 1/N| |E| ≤ C N^{-2}`.
* **E2 Bernstein.** For independent centred real `X_j`, `|X_j| ≤ M`, `∑ Var ≤ V`: `P(∑ X_j ≥ s) ≤ exp(-s^2/(2(V + M s)))`. Look in Part A (`CoulombCutoff`), in `Infra/Product` and in Part C (`VPFPChaos/Infra`) for the exponential-moment lemma before proving it.
* **E3 conjunct 1.** Fix `i`; condition on `z_i` (Fubini for `Measure.pi`, one coordinate split off); three coordinates, two signs; `V = C D^2`, `M = C D`, `s = C' p D`: probability `≤ 6 e^{-c C' p}`; union over `i ≤ N`; choose `C'` large with `a`.
* **E4 conjunct 3.** With probability `1 - e^{-2ap}`, for all `i` and all dyadic `r = 2^k d`, `1 ≤ r/d`, `r ≤ 1`: `#{j ≠ i : |x_i - x_j| ≤ r} ≤ C (N r^3 + p)` (binomial tail, conditional on `x_i`, density bounded). Then the sum is at most `∑_k N^{-1} r_k^{-2} C (N r_k^3 + p) + 1 ≤ C + C p/(N d^2) ≤ C`, as `p N^{-1/3} ≤ 1`.
* **E5 separated centres.** Let `q = ⌈p⌉` and `i_1..i_q` distinct labels with mutual distances `> p D`. Condition on their marks. For unit coordinate vectors with signs `s_k` put `Y(z) = ∑_k s_k · (h(x_{i_k} - x) - N^{-1}E(x_{i_k}))`-centred. Then `|Y| ≤ C D` (at most one centre at distance `≤ pD/2`; each other one gives `≤ C N^{-1} (pD)^{-2} = C D/p^2`), and `N ∫ Y^2 ρ ≤ C q D^2`: diagonal terms by E1, others by `∫ |x-a|^{-2} |x-b|^{-2} dx ≤ C/|a-b|` (on the half space closer to `a`, `|x-b| ≥ max(|x-a|, |a-b|/2)`), so `≤ q^2 N^{-1} C/(pD) = C q D^2 (q/p)`. Interactions among the centres: `≤ q · C D/p^2 ≤ C D` per centre. Bernstein with `s = C q L^2 D`: `≤ exp(-c q L^2)`, which beats `(6N)^q` and `e^{2ap}` for `N ≥ N₀`.
* **E6 covering.** Outside the event of E5 for some tuple: a maximal family of bad labels (`|row_i| > C L^2 D`) with mutual distances `> pD` has fewer than `q` members, so the bad labels lie in fewer than `q` balls of radius `pD` around labels. By the count (as in E4, `r = pD`, `N r^3 = p^3 ≥ p`) each has at most `C p^3` labels.
* **E7 conjunct 2.** `∑_i |row_i|^2 ≤ N (C L^2 D)^2 + q C p^3 (C p D)^2 ≤ C L^4 N D^2`, because `p^6 ≤ N`.
* **E8** assembly: `G` the intersection of the three events, measurable (all rows are measurable functions; countable or finite quantifiers).

The source list `J` is fixed: replace `X_j` by `0` for `j ∉ J`; the bias is then `≤ |J| C N^{-1} D ≤ C D`.
Sizes: E1 150, E2 100 (0 if found), E3 150, E4 200, E5 300 (three lemmas), E6 120, E7 60, E8 100.
