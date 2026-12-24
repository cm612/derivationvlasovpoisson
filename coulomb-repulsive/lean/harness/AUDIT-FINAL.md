# Final comparison of Part D with the paper

Source: `Coulomb-repulsive.tex` (L = line). Statement: `Challenge.lean`, theorem `RepulsiveChaos.repulsive_claims`; the same theorem is
proved in `RepulsiveChaos/Final/Claims.lean`. 2026-12-24.

| Paper | Lean | Remarks |
|---|---|---|
| `eq:core` (L66) | `coreRadius`, `coreForce` | same formula, value `0` at `0`; `0 < δ ≤ 1/100` and `0 < σ ≤ δ/1000` are hypotheses of the claim |
| `eq:newton` (L77) | `field`, `IsEntireTrajectory`, `goodInitial`, `particleFlow` | the flow is defined on the initial data with a solution for all times and without collision, and is the identity elsewhere. That this set has full measure is proved, and it is contained in `DensityVersion`: the law of `Z(t)` is a probability with a density which vanishes outside the set |
| `eq:vp` (L82) | `RepulsiveData.equation`, `E` | classical sense, on `(-pad, T+pad)`; `E = K * ρ` as an integral |
| "smooth probability density" (L81), `eq:data` (L89) | `RepulsiveData` | "smooth" is `C⁴` jointly in `(t,z)` (weaker than `C^∞`, so the theorem is more general); "a neighbourhood of `[0,T]`" is `(-pad, T+pad)`; `D_z^j` are Fréchet derivatives |
| `F_N(t)` and `log(F_N/G_t)(Z(t))` (L104, section 2) | `particleDensity`, `likelihood`, `DensityVersion` | the version `F_N(t,Z(t)) = f_0^{⊗N}(Z(0))` of the paper; the claim includes that it is the density of the law of `Z(t)` |
| Theorem `I:result`, first bound | `MainConclusion`, second clause | the event `sup_t |…| > C p` is written `∃ t ∈ [0,T], C p < |…|`; its probability is the outer measure, so no measurability is hidden |
| second bound (entropy) | third clause | `klDiv` in `[0,∞]`, no integrability is hidden |
| third bound (marginals) | fourth clause | all `1 ≤ m ≤ N`; total variation is half of the `L¹` distance, as in the paper |
| "constants computable in terms of …" | order of the quantifiers | `∃ C c` after `δ, σ, T, pad, Cdata, cdata` and before `f` and `N`; computability is not formalised |
| `N` | all `N ≥ 1` | |
| Remark after the theorem, `0 < σ < δ/2` | second claim | the full conclusion, with constants depending on `σ` |
| Remark, linear core `x'' = 2x` | fourth claim | for each `T` a solution with `v(0) = 0`, `0 < x < 1` on `[0,T]` |
| Example (L122–127) | third claim | `T = 1`, `pad = 1/2` in the proof; the solution is the global classical solution of Part A; regularity of order four a posteriori; not stationary |

Not formalised: computability of the constants; the open question on `σ = 0`; comparisons with the literature.

Imprecisions of the paper found during the formalisation (none affects a result; the TeX file is unchanged): a sign after Theorem `I:result`
(the definition of `A_t = -∇_v log f_t`); "any prescribed set" in the section on groups; a reference which precedes its target (`I:end`); a reference
back to `max_i |V_i| ≲_B p`. The example, one sentence in the paper, needs about 60 lemmas in Lean.
