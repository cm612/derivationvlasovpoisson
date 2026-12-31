# Plan: `VPFP-tracking.tex` in Lean

Written by the chief. TeX line numbers refer to `vpfp-no-cutoff/VPFP-tracking.tex` (frozen, the author's file).
Goal: a theorem `VPFPChaos.Tracking.all_claims : AllClaims` (`VPFPChaos/Tracking/Statements.lean`, frozen).
All new files go to `VPFPChaos/Tracking/<Block>/`. The rest of Part C is read-only.

## What Part C already gives

* **Bath of `n` particles with factor `1/N`** = the `Interaction` with `geom = .whole`, `ε = 1`, `σ = ν`, `c = n/N`, and `n` particles:
  `(1/n)(n/N)K = K/N`. Hence existence, uniqueness, measurability and no collision (`RepulsionNoExplosionPart`) apply without change.
  Constants of Part C depend on the interaction: use Part C for **qualitative** facts only, never for a bound uniform in `ν, n, N`.
* `Infra/Dynkin` (killed Dynkin formula, no Itô integral), `Infra/Girsanov` (mesh densities, freezing), `Infra/ODE`, `Infra/Wiener`,
  `Hierarchy/Energy.lean` (`energy_static`, `energy_moll`, `energy_inequality`, exponent 256), `Hierarchy/Comparison.lean`, `Hierarchy/WeakHier.lean`,
  `Limit/` (flow and semigroup estimates), `Endgame/Close.lean`, `Endgame/OccPair.lean` (pairs reaching a small distance).
* Part A: `CoulombCutoff.Infra`, `CoulombCutoff.Setting`. Part B: do not import.

## Blocks and their targets

"Uniform" means: constants depend only on `T, C₀, m, κ` (and `p, r`). `L = log(e+N)`, `ℓ = N^{-1/3}`, `q = ⌈L⌉`, `a = (L²/N)^{1/3}`, `B = a exp(b L^{1/3})`.

| Id | Target | TeX | Needs | Size |
|---|---|---|---|---|
| **L** | T4: lower bound and infinite moment | 807–824 | S2 | M |
| **S1** | T0; `kC`, `forceC`, `IsSol` against `Interaction`; also `ν = 0` (energy is conserved, `Infra/ODE/Continuation`) | 72–80, 206–216 | – | M |
| **S2** | reference flow for fixed noise: C¹, volume preserving in phase space, `|D_v X_{s,t}| ≤ C(t-s)`, spatial images of `⟨v⟩² w` and `f_in` have bounded density | 161–171, 243–247 | – | M |
| **S3** | smooth field: `eq:defect`, uniform 1/4-Hölder modulus in time, return to the original field (lower semicontinuity of TV) | 154–172 | S2 | M |
| **A1** | Newton's theorem for `φ_a * φ_a`: `g ≥ 0`, `A = -∇g`, `|A| ≤ |x|^{-2} 1_{|x| ≤ a}`; ball averages of `K` are multiples in `[0,1]` | 187–192, 635–639 | – | S |
| **A2** | second Riesz transforms: `‖φ_a * DK * Q‖_r ≤ C r ‖Q‖_r`, `r ≥ 2`, `C` independent of `r, a` | 417–419 | – | L |
| **A3** | `‖K*(η-η')‖_p ≤ C_p M^{1-1/p} (coupling cost)^{1/p}`, densities `≤ M` | 641–646 | A2 | M |
| **A4** | `eq:back` | 237–269 | S2 | M |
| **H1** | energy inequality for a real or integer exponent `q ≥ 3` with an additional source, constants explicit in `q, ν` | 297–345 | – | L |
| **H2** | forward inequality for the exponentially weighted marginals `h_k` | 271–295 | A4 | L |
| **H3** | initial bound of `Y_k`; projection of one or two variables | 305–319 | A1, A4 | M |
| **H4** | inequality for `Y_k` and comparison with `e^{kl+j}`; hence `eq:joint`, `eq:exp` | 320–359 | H1–H3 | L |
| **F1** | stops: energy, initial restriction, the last three stops cost `O(1/N)` | 194–216 | S1 | M |
| **F2** | response formula `eq:response`; `eq:point` | 361–393 | H4, A4 | M |
| **F3** | density bound for `M_{s,t}`, `eq:volterra`, iteration, mesh argument, `eq:stop` | 395–438 | F1, F2, A2 | L |
| **V1** | `eq:shell`, `eq:cost` | 440–494 | F3 | M |
| **V2** | change of measure: `eq:linear`, `eq:tag` | 452–511 | V1 | L |
| **V3** | exchange of two particles: `eq:swap` | 513–557 | V2, F2 | L |
| **V4** | first marginal, `‖b_t‖_2`, projection onto the tags; T1 | 559–601 | V3 | L |
| **R1** | averaging of the force: `eq:sample` | 608–655 | A1, A3 | M |
| **R2** | excess at a fixed time: `eq:excess`, `eq:stars` | 657–710 | H4, R1 | L |
| **R3** | division by time, on the good event | 712–728 | R2 | M |
| **X1** | energy on the exceptional event; T2 | 730–740 | F3, R3 | M |
| **X2** | components, `Z_*`, `D_*` (pure probability and graphs) | 754–782 | – | L |
| **X3** | bound of `S_{N,p}` on the exceptional event; T3, T5 | 742–752, 784–805 | X1, X2, R3 | L |

**Order.** Start in parallel with **L, S1, S2, A1, A2, X2, H1**: they do not depend on the rest. Then A3, A4, F1, H3. The critical path is
H1–H2–H4–F2–F3–V.

## Guidance (binding unless you report a problem)

1. **No stochastic integral.** Ω is the canonical sample space, the noise is additive. Replace Itô's formula by the killed Dynkin formula, and
   martingales by discrete sums along a mesh, as in `Infra/Girsanov` and `Infra/Wiener/MaxBound.lean`.
2. **V2.** Freeze the changes of drift `δ_i` on a mesh. Then `M` and `U` are finite sums, `E Z = 1`, `E M² = E U` and the inequality
   `(Z-1-M)_- ≤ U/2` are finite Gaussian facts, and conditioning on the tagged inputs is Fubini. Prove `eq:linear` and `eq:tag` for the mesh, and
   pass to the limit only in the final inequality for the laws (total variation is lower semicontinuous).
3. **H1.** Copy `Hierarchy/Energy*.lean` with a general exponent; do not edit the originals. Take the exponent as a natural number `q ≥ 3`
   (`q = ⌈L⌉`). The hypothesis is a weak inequality against `ψ ≥ 0` in `C_c^∞` with an extra source density `S ≥ 0`; the conclusion has the extra
   term `q ∫ g^{q-1} S w`. Track `q` and `ν`: the constant of the flux is `C q/ν` per unit of `Y'` (after division by `q Y^{q-1}`).
4. **H2.** Treat `Σ_{j>k} (u(s,Z_j) - m_t)` as part of a bounded C² function of all phases and time (`∂_s u = -𝓛u`), and
   `-α ∫ Σ c_j·G` as an additive functional with bounded signed rate (shift by a constant to use the killed formula). The absolute value of the
   three source terms is all that H4 needs, so prove an inequality, not an equation.
5. **H4.** Never differentiate `Y_k`: use the inequality integrated between any two times. `Hierarchy/Comparison.lean` is the model.
6. **A2.** Only the linear growth in `r` matters. Route: L² bound by integration by parts (no Fourier transform); dyadic Calderón–Zygmund decomposition;
   weak type (1,1) from the Hörmander condition of the smooth kernel, uniform in `a`; interpolation by the layer-cake formula, which gives `C/(p-1)`
   as `p → 1`; duality. A bound `C r²` or `C log(1/a)` is **not** enough for F3: the exponent `L^{1/3}` in the range of `ν` would be lost.
7. **A3.** Do not formalise optimal transport or the cited paper. For any coupling `(x,y)` and `ζ(x) = ∫ K(y-x)·g(y) dy`:
   `|ζ(x)-ζ(y)| ≤ C|x-y| (𝓜|∇ζ|(x) + 𝓜|∇ζ|(y))` with the Hardy–Littlewood maximal function; then Hölder's inequality, the bound of the densities, the
   maximal theorem in `L^{p'}` (Vitali covering) and A2 at the fixed exponent `p' > 3`. This also avoids the bounded densities along a geodesic.
8. **H-norms.** `N^{1/q}` is bounded: keep one lemma `N ^ (c / q) ≤ exp c` and use it everywhere; do not redo it.
9. **Small `N`.** Choose `L₀` so large that `InRange L₀ ν N` forces `N ≥ N₀`. Prove this once (`inRange_large`).
10. **Cited results.** Everything used must be proved: Rosenzweig's Propositions 6.8 and 6.14 and Lemmas 7.16–7.19 are to be proved in the form in
    which the text uses them. No cited theorem as a hypothesis or an axiom of a final theorem.
11. **Fast exits.** For X2, bound the sums over trees by induction on leaves; no general theory of graphs is needed beyond a spanning tree.
12. `lintegral` formulations avoid integrability side conditions; the statements T2–T5 are in `[0,∞]`.

## Not part of this job
The comparison with the literature (L123–152), the examples of data (L87–88) and the last sentence of the remark at L749–751.
