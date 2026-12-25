# Plan for `lem:micro` (TeX 827-2016): `lemma_mid`, `lemma_sign`, `lemma_micro_*`

Five frozen statements: `Estimates/Mid.lean` (`lemma_mid`), `Estimates/Sign.lean` (`lemma_sign`), `Estimates/Micro.lean`
(`lemma_micro_subcritical`, `lemma_micro_coulomb`, `lemma_micro_symbol`). One job = one theorem with an exact statement, one to three
files, own prefix. `(→ X)` = needed by X. A job may take the results of earlier jobs as explicit hypotheses with the exact statement.

## 0. Exponents (recomputed independently from (eq:scales), (eq:midtable) at both ends of every range)

All conditions hold. Worst exponents after division by H (or H²):

| condition | d = .073 | d = 0 |
|---|---|---|
| (eq:mid0) | -.0195 | -.0129 |
| (eq:mid1) | -.00075 | -.00090 |
| (eq:mid2) | -.00076 | -.00090 |
| (eq:mid3) | -.0111 | -.0785 |
| N a^{1+d} | -.0086 | -.0085 |
| (eq:discard) | -.0501 | -.0412 |
| (eq:transcost), term with b' | -.000876 | -.0009 |
| (eq:swcost) | -.000834 | -.0027 |
| (eq:twovis) | -.0077 | -.0009 |
| (eq:triple), worst line (three labels, equal predictions) | -.000735 | -.0009 |

a₀, a₁ = .065671, .0593913 (d = .073) and .0538, .0518 (d = 0); (eq:close) holds in both rows. Consequence: **no fixed power of N may be
lost anywhere, in particular not in a union bound or in a maximum over labels**; logarithms and N^η with arbitrary η are free. All
exponents are affine in z, so in Lean check the two endpoints with exact rationals (`norm_num`) and use convexity.
For α smaller than the maximal exponent use d = .073 (or the d of the short proof): only the upper bounds `|K| ≤ C|x|^{-2+d}` enter.

## 1. Independent characteristics (TeX 827-943) — no open input, can start at once

- **M1** `eq:shell`: ‖p_r‖_∞ ≤ C r^{-1+d}; ‖p_r‖_(2) + h‖b̄_r‖_(2) ≤ C √h r^d. From `ProofsB/ShellVisits`, `ShellTime`. (→ all)
- **M2** `eq:weighted`: E_j |K(x_j-ζ)| 1{|Y_u| ≤ 2r} ≤ C r³ (r+u)^{-2+d}, uniformly in ζ and in the mark i. Dyadic sum over radii about ζ. (→ M3, N, S)
- **M3** `eq:grad`: the three bounds for g = ∇_{v_i} p_r, with a logarithm at d = 0. Variation equations as in Part A
  `CoulombCutoff/Infra/Flow/Variation.lean`. (→ M6, N)
- **M4** `eq:lag`: for a C¹ separately centred kernel transported by independent characteristics, `particleTransportDerivative` of the pair
  sum along the Newton flow at a collision-free configuration. State it for a general kernel p: it is used for P_r, for Z and for S. (→ M6, N1, S9)
- **M5** `eq:graph`: ‖B_N(p)‖_{2l} ≤ C_l(‖p‖_(2) + ‖p‖_∞/N). Compare first with Part A (`Infra/Probability/GLZ.lean`): a moment
  inequality for degenerate U-statistics is proved there and may give it with constants depending on l only. (→ M7)
- **M6** `eq:independent`, from M1-M4, splitting K at b and centring in k.
- **M7** truncation: a general lemma. If D_N P = -S + E on collision-free configurations, ‖E‖₁ ≤ e, ‖S‖₂ ≤ s and P(|P| > λ) ≤ δ, then
  Λ_λ(P) is bounded by 2λ and its residual is ≤ C(e + s √δ). Also: C¹, symmetric, measurable, transport differentiable. (→ N9, S13)
- **M8** `lemma_micro_subcritical` for α < 9-√51 from M1-M7 (geometric sum over the shells, `BaseProfile` only). This is a complete
  special case and the first milestone. The frozen statement is then `if α < shortProofThreshold then M8 else (strong profile)`.

## 2. `lemma_mid` (TeX 987-1268)

- **N1** algebra: A, U, t = A/N, Z, and the identity for D_N Z + T (TeX 1055-1066). Pure calculus, exact statement first.
- **N2** row bounds of A and LU of orders 1, 2 (C₁, C₂), of ∂_v A (L²B^d), and the two force-weighted bounds (B^{2d}, B^d + ν^{-1}B^{2d}).
- **N3** the common translation of v_i, v_k by λt: |A| ≤ C c^{-1+d}/ν, |(∂_i+∂_k)A| ≤ C(L + L³c^{-2+d}/ν), Lipschitz perturbation of the
  identity, bounded density ratio, majorants with shells enlarged by two. (→ N4-N7; the only change of variables of this section)
- **N4** ‖N^{-2}Σ' g⁺·U‖₂ ≤ C 𝒰, and with A/L in place of U: ‖Z‖₂ ≤ C L 𝒰.
- **N5** the terms with F and ∇_x p, same bounds with prefactor L/h; i-projection G B^{1+d}.
- **N6** fourth index, inner force: N e^{1+d} M₁ (C₂/√N + X).
- **N7** fourth index, outer force: the table of seven projections (one lemma per column), (eq:mid2).
- **N8** remaining terms and (eq:mid3).
- **N9** truncation in the two cases of (eq:mid0) with M7; uniformity in the compact set K of shell parameters; assembly.

## 3. Prediction (TeX 1271-1705)

- **S1** Q_l: formula (eq:curl), zero up to B_l, equal to K beyond 2B_l, zero velocity divergence, derivative bounds.
- **S2** (eq:caps) and the three conditional means before it. **S3** the event 𝒢, (eq:good): Bernstein for rows, polynomial mesh.
- **S4** the derivative bound (eq:links); **S5** the iterates: (i) closeness, (ii) derivatives and determinant 1 + O(N^{-1000}).
- **S6** forest integration: product of edge kernels ≤ C · product of integrals. **S7** (eq:twopred).
- **S8** the switch C_ik: (eq:switch), (eq:switchweight). Independent of S1-S7: can start at once.
- **S9** J and (eq:J); **S10** (eq:trpred) and (eq:row); **S11** (eq:transcost).

## 4. `lemma_sign` (TeX 1717-1822)

After S4-S7. **G1** graph bounds for derivatives with respect to external marks; **G2** the vector field 𝒟_e, adjoint and cofactor expansion;
**G3** accounting: an isolated block pays b'/h; **G4** the sum over coincidences. Existing support (r = 0, integrability, one pair at u = 0) stays valid.

## 5. Cut-off and end of the proof (TeX 1824-2016)

- **E1** repeated pair (h R_*^{2d}); **E2** (eq:triangle), three cases; **E3** (eq:swcost); **E4** (eq:twovis);
  **E5** (eq:triple): one lemma per line of the table; **E6** (eq:pairsize); **E7** the 64th moment; **E8** truncation with M7 and
  `lemma_micro_coulomb`, then the rest of `lemma_micro_subcritical`; **E9** general symbols, polynomial weights, short horizon.
- For E9: state M1-M6, N and S from the beginning for a symbol a_s with polynomial bounds in place of the score wherever this costs nothing;
  the correction must be a function of the values of (f, a) on [0, s + N^{-2ω}] only (last clause of `lemma_micro_symbol`).

Order: M1-M5 and S1, S2, S8 in parallel (no open inputs); then M6-M8 and N1-N3; then N4-N9 and S3-S7; then S9-S11 and G; then E.
