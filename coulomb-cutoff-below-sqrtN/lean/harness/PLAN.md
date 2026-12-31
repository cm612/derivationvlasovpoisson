# Plan

Written by the orchestrator (architecture, decisions, routes); node tables drafted from the inventories under this architecture.

## 1. Stages

- **Stage A**: shared setting, infrastructure, and the short paper rev4. The Challenge statement is rev4 Theorem 1 (`theo:main`: eq:log and eq:tv).
- **Stage B**: the long paper rev3 (general β, general cutoff, data with vacuum, trajectories, encounters, fluctuations), reusing the Stage A setting. Its skeleton goes through the Phase 2 review before any rev3 proof.
- Shared definitions are written at rev3 generality from the start (cutoff class eq:core, ε = N^{-β}, data with a reference density W), so that Stage B adds statements, not new versions of the setting.

## 2. Formal setting (statement-level decisions)

S1. `Pos := EuclideanSpace ℝ (Fin 3)`, `Phase := Pos × Pos` (z = (x, v)), `Config N := Fin N → Phase`; Lebesgue measure is `volume` (product of the Euclidean volumes). The paper's distance d(z,z') = |x−x'| + |v−v'| (rev3) is defined explicitly as `phaseDist`, not the product (max) norm.

S2. `K ω x := ω • (‖x‖ ^ 3)⁻¹ • x` with ω ∈ {1, −1} (junk value K 0 = 0 is harmless: the field integrates K against densities). Cutoff class `IsCutoffKernel ω ε C₀ Kε` (rev3 eq:core): odd, equal to K on {‖x‖ ≥ ε}, `LipschitzWith (C₀ ε⁻³)`. rev4's `Kε x = ω x / max(‖x‖, ε)³` is proved to belong to the class.

S3. Particle system: field `particleField Kε : Config N → Config N`. Statements quantify over every flow `Φ : ℝ → Config N → Config N` with `Φ 0 = id` and `HasDerivAt (Φ · Z₀) (particleField (Φ t Z₀)) t` for all t, Z₀ (unique by Lipschitz; existence = infrastructure I1, proved for non-vacuity). No `Classical.choose` in statements.

S4. Vlasov–Poisson: `ρ f t x := ∫ v, f t (x, v)`, `E f t x := ∫ y, K ω (x − y) * ρ f t y`. `IsClassicalVPSolution ω f` (revised at review, F7): f : ℝ → Phase → ℝ, C¹ jointly in (t, z), f ≥ 0, each f t integrable, E jointly continuous, C¹ in x with ∇ₓE jointly continuous, E bounded on bounded time intervals, and ∂ₜf + v·∇ₓf + E·∇ᵥf = 0 pointwise for all t ∈ ℝ. **Deviation (narrower, logged A-level)**: the paper solves for t ≥ 0 and extends to [−1, 0] by time reversal; we assume the solution on all of ℝ. Non-vacuity (existence on ℝ for every datum of the class) is infrastructure I5.

S5. Data classes: rev4 `IsShortDatum c M B f_in` (positive, C², ∫ f_in = 1, ∫ e^{c|v|} f_in ≤ M, ‖∇ log f_in‖, ‖∇² log f_in‖ ≤ B); rev3 `IsLongDatum` with reference density W (D1). Lemma: rev4 class ⊂ rev3 class (W = f_in), for Stage B.

S6. Densities: `F_N t Z := ∏ i, f_in ((Φ (−t) Z) i)` (the paper's "F_N constant along the flow"); a statement-layer clause proves it is the density of the law of Z(t): `(Measure.pi μ_in).map (Φ t) = volume.withDensity (F_N t)` (Liouville, I2). `λ t Z₀ := ∑ i, (log f_in (Z₀ i) − log (f t ((Φ t Z₀) i)))`, equal to log(F_N/f_t^{⊗N}) at Z(t).

S7. Probability: initial law `Measure.pi (fun _ => μ_in)`, μ_in = f_in·volume. "With probability ≥ 1 − C_D N^{−D}" is stated as: the (outer) measure of the bad set {Z₀ | ∃ t ∈ [0,T], |λ t Z₀| > C N^{7/50}} is ≤ C_D N^{−D}.

S8. Total variation: Mathlib `tvDist` between the k-marginal law (pushforward of the law of Z(t) to the first k particles) and `Measure.pi (fun _ => f_t·volume)` on Fin k. Mathlib's `tvDist` is the full L¹ mass |μ − ν|(univ), the paper's total variation (review F4/F30): no factor.

S9. Constants: the printed dependence is kept: `∀ ω T c M B, ∃ C, ∀ D > 0, ∃ C_D, ∀ f_in ∈ IsShortDatum c M B, ∀ f solution with f 0 = f_in, ∀ N ≥ 2, ∀ Φ flow, …`. ε = N^{−51/100}.

S10. Challenge.lean restates S1–S9 with the fewest own definitions (K, Kε, ρ, E, the VP equation, the flow property, F_N, λ), each documented.

## 3. Infrastructure the paper cites or uses that Mathlib lacks (H4), with routes

| Id | Content | Route | Risk |
|---|---|---|---|
| I1 | Global flow of a globally Lipschitz (possibly time-dependent, continuous in t) ODE on a finite-dimensional space; group property; Lipschitz/continuous dependence; Osgood uniqueness for log-Lipschitz fields (characteristics of a classical solution whose field is a priori only log-Lipschitz) | Mathlib Picard–Lindelöf on intervals of fixed length, patched; uniqueness `ODE_solution_unique`; Gronwall; Osgood by a comparison argument | M |
| I2 | Volume preservation (Liouville) for fields (x, v) ↦ (v, G(t, x)), G Lipschitz in x | Lie–Trotter splitting into the shears (x,v) ↦ (x + hv, v) and (x,v) ↦ (x, v + hG(x)), each exactly volume preserving by Fubini and translation invariance; uniform convergence on compacts; limit of volume-preserving homeomorphisms. Avoids differentiability of the flow (Kε is only Lipschitz) | H |
| I3 | Potential estimates for K: local integrability; ‖K∗ρ‖∞ ≲ ‖ρ‖₁ + ‖ρ‖∞; log-Lipschitz modulus; derivatives of K∗ρ moved onto ρ; Hölder estimate for ∇(K∗ρ) (Gilbarg–Trudinger Lemma 4.4 type); bounded ∇²E; ‖K∗ρ − Kε∗ρ‖∞ ≲ ε²‖∇ρ‖∞ | elementary real analysis with Mathlib radial integration and differentiation under the integral | M |
| I4 | Classical VP theory: characteristics φ_{t,s}, transport f_t = f_s ∘ φ_{s,t}, pushforward of μ_s to μ_t, uniqueness, and eq:bounds (R4.2.1) from the data class | the paper's sketch (L279–295) made precise, using I1–I3 | M |
| I5 | Existence of a global classical solution on ℝ for every datum of the class (non-vacuity of theo:main) | chosen later by `lean-expert` (Pfaffelmoser–Schaeffer–Horst velocity bound for non-compact data, or another route); scheduled last: low mathematical risk, highest cost; the data are not compactly supported (exponential velocity moment only), so the route must be one for such data (Horst, Lions–Perthame, or Graß) | H (cost very high) |
| I6 | Probability: Bernstein inequality; Giné–Latała–Zinn moment bound for decoupled degenerate U-statistics of order 2 (eq:glz) and undecoupling by random 2-colouring; eq:disjoint (rev3 Lemma 10); Pinsker; relative entropy of exchangeable laws against product laws on blocks (superadditivity); Markov | Bernstein from the MGF machinery of SubGaussian; GLZ route chosen by `lean-expert` (the paper's exponent margins may allow a weaker but simpler moment inequality); Pinsker by data processing to two points and the binary inequality; superadditivity from `klDiv_compProd_eq_add` | H (GLZ), M (rest) |
| I7 | (Stage B, rev4 Remark 7) Sobolev H^{−r}(ℝ⁶), Hilbert-space CLT, tightness (Kolmogorov), Gaussian processes | Mathlib Bessel potential spaces if usable; CLT to be proved | H |

## 4. Library layout

```
CoulombCutoff/
  Conventions.lean
  Setting/      PhaseSpace, Kernel, CutoffKernel, ParticleSystem, Data, VlasovPoisson, Densities
  Main.lean, MainTheorem.lean      statement layer (headline Props and …_holds)
  Infra/Flow/        I1, I2
  Infra/Potential/   I3
  Infra/VP/          I4, I5
  Infra/Probability/ I6
  Infra/Fluct/       I7 (Stage B)
  Short/             rev4 by section: S1Intro, S2Log, S3Product, S4Average, S5Consequences
  Long/              rev3 by section (Stage B)
  ChallengeStatement/Statement.lean, Main.lean
  AxiomAudit.lean
```

One main result with its auxiliary lemmas per file (§7.3).

## 5. Scope (Phase 1 rule 4)

In scope: every numbered statement of both papers, every remark with a mathematical claim (rev4 Remarks 5, 6, 7; rev3 Remarks 2(i), 2(ii), 7, 8, 9), the motivating dichotomy of rev4 §1.1 (R4.1.1), and every unnumbered claim a proof relies on (as auxiliary nodes). Part D (not formalised): rev4 Remark 2 and rev3 Remark 2(iii) and §1.5–1.7 (literature, conventions, heuristics, the open problem of §1.7), provided nothing depends on them.

## 6. Risk order (Stage A)

H first: rev4 §4 (averaging, Prop 3 assembly), §3 (Lemma 4, eq:force, eq:disjoint), the Theorem 1 deduction (§2), GLZ (I6), Liouville (I2). Then M: I3, I4, Bernstein, Pinsker, entropy. Then I5. Stage B after Stage A's statements are frozen and its H nodes are through.

## 7. Node table

(see below; columns: Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route)

### 7.1 Stage A and Stage B nodes

#### Stage A: setting definitions (A.Set)

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.Set.1 | PLAN S1 | `Pos`, `Phase`, `Config N` | CoulombCutoff/Setting/PhaseSpace.lean | — | `EuclideanSpace`, `volume`, `MeasureTheory.Measure.prod` | L | paper |
| A.Set.2 | S1; rev3 d(z,z') | `phaseDist` | CoulombCutoff/Setting/PhaseSpace.lean | A.Set.1 | `dist` | L | paper (sum, not max) |
| A.Set.3 | S2, K | `coulombKernel ω` | CoulombCutoff/Setting/Kernel.lean | A.Set.1 | `EuclideanSpace.norm_eq` | L | paper; K 0 = 0 |
| A.Set.4 | rev3 eq:core | `IsCutoffKernel ω ε C₀ Kε` | CoulombCutoff/Setting/CutoffKernel.lean | A.Set.3 | `LipschitzWith` | L | paper |
| A.Set.5 | rev4 §2 K_ε | `maxCutoffKernel ω ε` | CoulombCutoff/Setting/CutoffKernel.lean | A.Set.3 | `max` | L | paper |
| A.Set.6 | rev4 §2 (K_ε ∈ class) | `maxCutoffKernel_isCutoffKernel` | CoulombCutoff/Setting/CutoffKernel.lean | A.Set.4, A.Set.5 | `LipschitzWith`, `Convex.lipschitzOnWith_of_nnNorm_fderiv_le` | M | paper (Lipschitz const O(ε⁻³) by piecewise computation) |
| A.Set.7 | eq:particles (R4.1.3) | `particleField`, `IsParticleFlow` | CoulombCutoff/Setting/ParticleSystem.lean | A.Set.1, A.Set.4 | `HasDerivAt` | L | paper; PLAN S3 |
| A.Set.8 | rev4 §2 ε=N^{-51/100}; rev3 ε=N^{-β} | `cutoffScale β N`, `shortCutoff N` | CoulombCutoff/Conventions.lean | — | `Real.rpow` | L | paper |
| A.Set.9 | S4 (ρ,E) | `spatialDensity`, `selfField ω` | CoulombCutoff/Setting/VlasovPoisson.lean | A.Set.1, A.Set.3 | `MeasureTheory.integral` | L | paper |
| A.Set.10 | eq:vp (R4.1.4) | `IsClassicalVPSolution ω f` | CoulombCutoff/Setting/VlasovPoisson.lean | A.Set.9 | `ContDiff`, `fderiv` | M | paper; deviation D1 (t∈ℝ); Q14 |
| A.Set.11 | eq:data (R4.1.5), D1 | `IsShortDatum c M B f` | CoulombCutoff/Setting/Data.lean | A.Set.1 | `ContDiff`, `fderiv` | L | paper; dependence of C: Q(iv) |
| A.Set.12 | rev3 eq:data, D1 | `IsLongDatum W n f` | CoulombCutoff/Setting/Data.lean | A.Set.1 | `HolderWith` | L | paper; rev3 Q4,Q5 |
| A.Set.13 | PLAN S5 (short ⊂ long) | `IsShortDatum.isLongDatum` | CoulombCutoff/Setting/Data.lean | A.Set.11, A.Set.12 | none | M | Harnack from bounded ∇log f_in gives pointwise f_in ≲ e^{-c\|v\|}; W = f_in |
| A.Set.14 | PLAN S7 (initial law) | `initialMeasure`, `initialLaw N` | CoulombCutoff/Setting/Densities.lean | A.Set.1 | `Measure.pi`, `withDensity`, `Measure.pi.instIsProbabilityMeasure` | L | paper |
| A.Set.15 | PLAN S6 F_N | `jointDensity Φ f_in` | CoulombCutoff/Setting/Densities.lean | A.Set.7, A.Set.11 | `Measure.pi` | L | paper (Q(ii): F_N not defined explicitly) |
| A.Set.16 | PLAN S6 λ; rev4 λ(t) | `logRatio Φ f f_in t Z₀` | CoulombCutoff/Setting/Densities.lean | A.Set.15, A.Set.10 | `Real.log` | L | paper; log ratio positivity is a clause (rev3 Q3) |
| A.Set.17 | PLAN S8 (k-marginal, TV) | `marginalLaw`, `tvDist` use | CoulombCutoff/Setting/Densities.lean | A.Set.14 | `tvDist`, `Measure.map` | L | paper; factor 2 in D2 |
| A.Set.18 | PLAN S7 / 'parameter A' | `ExceptionalWithParam`, `badSet` | CoulombCutoff/Setting/Densities.lean | A.Set.14 | `Measure`, `outer measure` | L | paper; outer measure (D3) |
| A.Set.19 | R4.1.x φ_{t,s} | `IsVlasovCharacteristic` | CoulombCutoff/Setting/VlasovPoisson.lean | A.Set.9 | `HasDerivAt` | L | paper; predicate not `choose` |
| A.Set.20 | rev4 §2 scales p,τ,m,M,D₀,r₀,b; rev3 L-scales | `pExp`, `tauExp`, `mExp`, `MExp`, `D0Exp`, `r0Exp` | CoulombCutoff/Conventions.lean | A.Set.8 | `Real.rpow` | L | paper; Q15 |

#### Stage A: infrastructure I1 (flows)

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.I1.1 | I1 (E4); R4.4.3 setting | `exists_flow_of_lipschitz` | CoulombCutoff/Infra/Flow/Existence.lean | — | `IsPicardLindelof`, `exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith` | M | Picard–Lindelöf on [−h,h], patched; for particleField, Thm 1, A.Set.7 |
| A.I1.2 | I1 (group property) | `flow_add`, `flow_zero`, `flow_bijective` | CoulombCutoff/Infra/Flow/Group.lean | A.I1.1 | `ODE_solution_unique_univ` | M | uniqueness; serves A.Set.15, A.I2.4, A.S2.2 |
| A.I1.3 | I1 (time-dependent) | `exists_flow_of_lipschitz_timedep` (φ_{t,s}) | CoulombCutoff/Infra/Flow/TimeDependent.lean | A.I1.1 | `IsPicardLindelof`, `ODE_solution_unique` | M | same, field continuous in t; serves A.I4.2, R4.4.1 |
| A.I1.4 | I1 (continuous dependence) | `flow_lipschitz_in_initial` | CoulombCutoff/Infra/Flow/Dependence.lean | A.I1.1 | `dist_le_of_approx_trajectories_ODE`, `gronwallBound` | M | Gronwall; serves R4.4.3, A.S4.3 |
| A.I1.5 | I1 (E4 variation eq.); R4.4.3, R4.4.17a | `flow_hasFDerivAt`, `dvFlow_approx` (∂_v x_s = s(Id+O(s²))) | CoulombCutoff/Infra/Flow/Variation.lean | A.I1.3, A.I1.4 | `hasFDerivAt_integral_of_dominated_of_fderiv_le` | H | variation equation by Gronwall; needs E ∈ C²_b; Q10; serves A.S4.17, A.S4.3 |
| A.I1.6 | I1 (log-Lipschitz field: Osgood) | `ode_unique_of_logLipschitz` | CoulombCutoff/Infra/Flow/Osgood.lean | A.I1.4 | `ODE_solution_unique`, `gronwallBound` | M | NOT in Mathlib; needed because A.Set.10 only gives ρ bounded so E log-Lipschitz (see PLAN issue); serves A.I4.1 |

#### Stage A: infrastructure I2 (Liouville)

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.I2.1 | I2 (shears) | `measurePreserving_xShear`, `measurePreserving_vShear` | CoulombCutoff/Infra/Flow/Shears.lean | A.Set.1 | `measurePreserving_prod_add`, `lintegral_prod`, translation invariance of `volume` | M | Fubini + translation |
| A.I2.2 | I2 (Lie–Trotter) | `trotter_tendstoUniformlyOn` | CoulombCutoff/Infra/Flow/Trotter.lean | A.I1.1, A.I1.4, A.I2.1 | `gronwallBound` | H | splitting error O(h²) per step, Gronwall; Lip field |
| A.I2.3 | I2 (limit of measure-preserving homeos) | `measurePreserving_of_tendstoUniformlyOn` | CoulombCutoff/Infra/Flow/Liouville.lean | A.I2.2 | `MeasurePreserving`, `Measure.map` weak limit via `integral` of `C_c` | H | push-forward of Haar by uniform limit; proper maps; Liouville core |
| A.I2.4 | I2 (Liouville, particle system) | `particleFlow_measurePreserving` | CoulombCutoff/Infra/Flow/Liouville.lean | A.I2.3, A.I1.2, A.Set.7 | `MeasurePreserving`, `measurePreserving_piFinSuccAbove` | H | paper (div-free); R4.2.2 step; route: splitting by pairs |
| A.I2.5 | PLAN S6 clause | `law_eq_withDensity_jointDensity` | CoulombCutoff/Infra/Flow/Density.lean | A.I2.4, A.Set.15 | `withDensity_apply`, `Measure.map_apply` | M | push forward of product law by measure-preserving bijection Φ t; serves A.S2.7, A.S2.14 |
| A.I2.6 | R4.2.2 (F_N constant along flow) | `jointDensity_comp_flow` | CoulombCutoff/Infra/Flow/Density.lean | A.I2.5 | `rnDeriv` | L | definition of F_N |

#### Stage A: infrastructure I3 (potential estimates)

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.I3.1 | I3 local integrability | `integrableOn_coulombKernel_ball`, `lintegral_norm_ball_le` | CoulombCutoff/Infra/Potential/LocalIntegrability.lean | A.Set.3 | `integral_fun_norm_addHaar`, `integrableOn_ball_of_norm_le_rpow`, `EuclideanSpace.volume_ball` | M | radial integration; serves A.I3.2, A.S4.6 (Schur) |
| A.I3.2 | I3 sup bound | `norm_kernelConv_le`: ‖K∗ρ‖∞ ≲ ‖ρ‖₁+‖ρ‖∞ | CoulombCutoff/Infra/Potential/SupBound.lean | A.I3.1 | `norm_integral_le_integral_norm`, `integral_fun_norm_addHaar` | M | split at distance 1; serves R4.2.1, E4 |
| A.I3.3 | I3 log-Lipschitz | `kernelConv_logLipschitz`: \|K∗ρ(x)−K∗ρ(y)\| ≲ r(1+\|log r\|) | CoulombCutoff/Infra/Potential/LogLipschitz.lean | A.I3.1, A.I3.2 | `integral_fun_norm_addHaar` | M | split at 2r and 1; serves A.I1.6, A.I4.1 |
| A.I3.4 | I3 derivatives onto ρ | `hasFDerivAt_kernelConv`: ∇(K∗ρ)=K∗∇ρ for ρ ∈ C¹_b ∩ L¹ | CoulombCutoff/Infra/Potential/Derivative.lean | A.I3.1 | `HasCompactSupport.hasFDerivAt_convolution_right`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` | M | truncate K at small radius, dominated convergence; ρ not compactly supported |
| A.I3.5 | I3 Hölder estimate for ∇E | `holder_fderiv_kernelConv`: ρ ∈ C^α ⇒ ∇E ∈ C^α | CoulombCutoff/Infra/Potential/Holder.lean | A.I3.4 | `HolderWith`, `HolderOnWith` | M | Gilbarg–Trudinger L4.4 type; kernel ∇K has zero spherical mean (singular integral) - requires explicit cancellation |
| A.I3.6 | I3 ∇²E bounded | `norm_iteratedFDeriv_two_kernelConv_le` | CoulombCutoff/Infra/Potential/Hessian.lean | A.I3.4, A.I3.5 | `ContDiff` | M | ρ ∈ C^{1,α}; serves R4.2.1 (E ∈ C²_b), Remark 7 (b ∈ C²_b) |
| A.I3.7 | R4.2.5 (E − K_ε∗ρ) | `norm_selfField_sub_cutoffConv_le`: ‖E−K_ε∗ρ‖∞ ≲ ε²‖∇ρ‖∞ | CoulombCutoff/Infra/Potential/CutoffError.lean | A.I3.1, A.Set.5 | `integral_fun_norm_addHaar` | M | oddness over B_ε; Lipschitz ρ; serves A.S2.5 |
| A.I3.8 | E8 (Schur test) | `opNorm_le_of_schur`: ‖T_H‖_{L²(μ)→L²(μ)} ≤ √(‖H‖_{row,1}‖H‖_{row,1}) | CoulombCutoff/Infra/Potential/Schur.lean | A.Set.1 | `MeasureTheory.eLpNorm`, `integral_prod`, Cauchy–Schwarz | M | paper (Schur); serves A.S4.6 |

#### Stage A: infrastructure I4 and I5 (classical Vlasov–Poisson theory)

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.I4.1 | I4 characteristics | `exists_vlasovCharacteristic` | CoulombCutoff/Infra/VP/Characteristics.lean | A.I1.3, A.I1.6, A.I3.3 | `IsPicardLindelof` | M | needs E log-Lipschitz (class of A.Set.10) → Osgood |
| A.I4.2 | I4/E5 transport | `vpSolution_eq_comp_characteristic`: f_t = f_s∘φ_{s,t} | CoulombCutoff/Infra/VP/Transport.lean | A.I4.1, A.Set.10 | `HasDerivAt.comp`, chain rule | M | f constant along characteristics; PLAN I4 uniqueness; serves A.S2.1, A.S2.2 |
| A.I4.3 | I4/E5 pushforward | `map_characteristic_eq`: φ_{t,s} pushes μ_s to μ_t | CoulombCutoff/Infra/VP/Transport.lean | A.I4.2, A.I2.3 | `Measure.map`, `withDensity` | H | Liouville for time-dependent (x,v)↦(v,E_t(x)); Lip field; serves R4.4.1, R4.4.3, R4.4.17a |
| A.I4.4 | R4.2.1 (velocity moments) | `velocity_decay`: f_t ≲ e^{−c'\|v\|} | CoulombCutoff/Infra/VP/Bounds.lean | A.I4.2, A.I3.2, A.Set.11 | `integral_exp_mul_norm_le` | M | bounded acceleration; propagate e^{c\|v\|} moment along characteristics; (E2) |
| A.I4.5 | R4.2.1 (flow regularity) | `characteristic_hasFDerivAt`, `characteristic_inverse_holder` | CoulombCutoff/Infra/VP/Bounds.lean | A.I4.1, A.I3.3, A.I3.5 | `HolderWith` | M | Hölder flow, variation equation; (E2) |
| A.I4.6 | R4.2.1 (‖∇log f_t‖_{C_b¹}) | `norm_logGrad_le` | CoulombCutoff/Infra/VP/Bounds.lean | A.I4.5, A.I4.2, A.Set.11 | chain rule `fderiv_comp` | M | chain rule along flow; E2 |
| A.I4.7 | R4.2.1 (‖E_t‖_{C_b²}) | `norm_selfField_C2_le` | CoulombCutoff/Infra/VP/Bounds.lean | A.I3.6, A.I4.5 | `ContDiff` | M | Poisson ∇²E estimate with ρ_t Hölder; E3 |
| A.I5.1 | I5 a-priori velocity bound | `vp_velocity_support_bound` | CoulombCutoff/Infra/VP/AprioriBound.lean | A.I4.2, A.I3.2 | `integral_prod` | M | Pfaffelmoser–Schaeffer–Horst for exponentially decaying data: route chosen later by `lean-expert` |
| A.I5.2 | I5 local existence/iteration | `vp_local_existence` | CoulombCutoff/Infra/VP/LocalExistence.lean | A.I5.1, A.I4.1, A.I3.5 | `IsPicardLindelof`, fixed-point (`ContractingWith`) | M | iterative scheme; high cost |
| A.I5.3 | I5 continuation | `vp_global_existence_forward` | CoulombCutoff/Infra/VP/GlobalExistence.lean | A.I5.2 | none | M | continuation with a-priori bound; E1 (Grass Thm 4.2.1) |
| A.I5.4 | I5 time reversal (S4) | `vp_timeReversal` | CoulombCutoff/Infra/VP/TimeReversal.lean | A.Set.10 | none | L | v↦−v, t↦−t; so solution on ℝ |
| A.I5.5 | I5 non-vacuity of Thm 1 | `exists_vpSolution_of_isShortDatum` | CoulombCutoff/Infra/VP/NonVacuity.lean | A.I5.3, A.I5.4, A.Set.11 | none | M | assembly; last in schedule |

#### Stage A: infrastructure I6 (probability)

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.I6.1 | R4.3.1 Bernstein | `bernstein_sum_le` | CoulombCutoff/Infra/Probability/Bernstein.lean | A.Set.1 | `hasSubgaussianMGF_of_mem_Icc`, `measure_sum_ge_le_of_iIndepFun`, `Real.add_pow_le_pow_mul_pow_of_add_eq_one` | M | MGF route via `exp x ≤ 1+x+x²` on bounded variables; serves A.S3.3-6, A.S5.4, A.S4.14 |
| A.I6.2 | R4.3.1 (conditional on a row) | `bernstein_row_conditional` | CoulombCutoff/Infra/Probability/BernsteinRow.lean | A.I6.1 | `iIndepFun_pi`, `condexp`/Fubini | M | Fubini over centre variable; serves R4.3.5, R4.4.15 |
| A.I6.3 | E8 Markov–moments | `measure_ge_le_eLpNorm_div` (q=2Ap) | CoulombCutoff/Infra/Probability/MomentTail.lean | — | `mul_meas_ge_le_pow_eLpNorm`, `meas_ge_le_lintegral_div` | L | Markov on q-th moment; serves A.S4.6 |
| A.I6.4 | R4.3.2 eq:glz (decoupled GLZ, Thm 3.3) | `glz_decoupled_moment`: ‖Σ_{i,j}H(z_i,z'_j)‖_q ≲ √q‖H‖₂+q‖H‖_op+q^{3/2}‖H‖_row+q²‖H‖_∞ | CoulombCutoff/Infra/Probability/GLZ.lean | A.I6.3, A.I6.7 | `iIndepFun_pi`, `lintegral_prod`, Hoeffding family | H | chosen by `lean-expert`: reproof by moment method (Khintchine/ symmetrisation) or weaker moment inequality allowed by exponent margins; Q9 (normalisations) |
| A.I6.5 | R4.3.2 undecoupling | `glz_undecoupled_moment` (random 2-colouring + Jensen) | CoulombCutoff/Infra/Probability/Undecouple.lean | A.I6.4 | `integral_finset_sum`, Jensen `ConvexOn.map_integral_le` | M | paper (L403–407) |
| A.I6.6 | R4.3.2 norms | `rowNorm`, `opNormL2`, `HNorm2` defs | CoulombCutoff/Infra/Probability/Norms.lean | A.Set.1 | `eLpNorm` | L | paper; L2(μ) operator norm |
| A.I6.7 | E8 symmetrisation/Khintchine for GLZ | `khintchine_rademacher` | CoulombCutoff/Infra/Probability/Khintchine.lean | — | none (NOT FOUND) | H | only if route needs it |
| A.I6.8 | E9 Pinsker | `tvDist_le_sqrt_klDiv` | CoulombCutoff/Infra/Probability/Pinsker.lean | — | `klDiv_map_le`, `InformationTheory.klDiv`, `tvDist` | M | data processing to two points + binary Pinsker; constant D2 |
| A.I6.9 | E9 superadditivity on blocks | `klDiv_marginal_blocks_le` | CoulombCutoff/Infra/Probability/Superadditivity.lean | A.I6.10 | `klDiv_compProd_eq_add`, `klDiv_compProd_left` | M | chain rule; ent(F_N\|f^{⊗N}) ≥ Σ blocks |
| A.I6.10 | E9/E10 entropy = E λ; symmetry | `klDiv_withDensity_eq_integral_log`, `jointDensity_exchangeable` | CoulombCutoff/Infra/Probability/Entropy.lean | A.I2.5, A.Set.16 | `klDiv`, `integral_prod`, `measurePreserving_piCongrLeft` | M | definition of F_N; permutation invariance of Φ |
| A.I6.11 | R4.4.17b (Laplace trick e^x ≤ 1+x+2x²) | `exp_le_one_add_add_two_mul_sq` | CoulombCutoff/Infra/Probability/Laplace.lean | — | `Real.add_one_le_exp`, `Real.exp_bound` | L | calculus, \|x\|≤1 |
| A.I6.12 | R4.4.17c; E8 Fubini–Markov | `measure_exceptional_times_le` | CoulombCutoff/Infra/Probability/FubiniMarkov.lean | — | `lintegral_prod`, `meas_ge_le_lintegral_div` | L | paper |

#### Stage A: rev4 Section 1

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.S1.1 | Theorem 1 (theo:main) | `ShortMainStatement`, `short_main_holds` | CoulombCutoff/MainTheorem.lean | A.S1.2, A.S1.3, A.Set.10, A.Set.11 | none | H | paper (§2 deduction); Q1, Q2 (class of f read as IsClassicalVPSolution) |
| A.S1.2 | eq:log (1.4) | `LogBoundStatement`, `log_bound_holds` | CoulombCutoff/Short/S1Intro/LogBound.lean | A.S2.16, A.Set.16, A.Set.18 | none | H | paper; Q5,Q6,Q7; ∀N≥2 (D6) |
| A.S1.3 | eq:tv (1.5) | `TVBoundStatement`, `tv_bound_holds` | CoulombCutoff/Short/S1Intro/TVBound.lean | A.S2.15, A.Set.17 | `tvDist` | M | paper; deterministic (reading R); Q7; tvDist factor |
| A.S1.4 | R4.1.1 dichotomy (§1.1) | `closeEncounterDichotomy` | CoulombCutoff/Short/S1Intro/Dichotomy.lean | A.S1.5, A.I4.2 | `Measure.pi` | M | paper sketch + positivity; Q13 |
| A.S1.5 | R4.1.2 P(A_r\|z)=1−(1−q_r)^{N−1} | `closeEncounter_prob_formula`, `q_r_asymp` | CoulombCutoff/Short/S1Intro/Dichotomy.lean | A.I4.3, A.I1.5 | `Measure.pi`, `iIndepFun_pi` | M | upper: annulus crossing; lower: visits with partner velocity near v+2e₁; Q13 |

#### Stage A: rev4 Section 2

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.S2.1 | eq:bounds (2.1) R4.2.1 | `VPBoundsStatement`, `vp_bounds_holds` | CoulombCutoff/Short/S2Log/Bounds.lean | A.I4.4, A.I4.6, A.I4.7, A.Set.10, A.Set.11 | none | M | assembles A.I4; Q1 (derived, not assumed) |
| A.S2.2 | eq:score (2.2) R4.2.2 | `logRatio_deriv`: λ(0)=0, λ̇=−Σψ_t(z_i)·ΔF_i | CoulombCutoff/Short/S2Log/Score.lean | A.I2.6, A.I4.2, A.Set.16 | `HasDerivAt`, chain rule | M | Liouville + eq:vp; needs F_N(0)=f_in^{⊗N} |
| A.S2.3 | notation §2 (ψ,ΔF,h^Q,U^Q,Π_j,𝓡,D_N) | `score`, `forceDefect`, `hQ`, `UQ`, `Rcal`, `DN` | CoulombCutoff/Short/S2Log/Defs.lean | A.Set.9, A.Set.7 | `integral` | L | paper |
| A.S2.4 | R4.2.3 (Π₂h=ψ·(Q∗ρ), Π₁Π₂h=0) | `Pi2_hQ`, `Pi1_Pi2_hQ` | CoulombCutoff/Short/S2Log/Centring.lean | A.S2.3, A.S2.1 | `integral_prod`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` | L | ∫ f∇_v log f dv=0 by integration |
| A.S2.5 | R4.2.5 | `selfField_sub_cutoff_le` | CoulombCutoff/Short/S2Log/FieldError.lean | A.I3.7, A.S2.1 | none | L | from A.I3.7, Nε²≤1 |
| A.S2.6 | eq:centred (2.3) R4.2.4 | `logRatio_deriv_eq_R_add`: λ̇=𝓡+O(1) | CoulombCutoff/Short/S2Log/Centred.lean | A.S2.2, A.S2.4, A.S2.5, A.S2.3 | `Finset.sum_comm` | M | counting N−1 projections; Q3 sign |
| A.S2.7 | eq:transfer (2.5) R4.2.7, R4.1.8 | `transfer_bound`: P(Z(t)∈S, λ≤Bp) ≤ e^{Bp}μ_t^{⊗N}(S), ∀B>0 | CoulombCutoff/Short/S2Log/Transfer.lean | A.I2.5, A.Set.16 | `Measure.map_apply`, `withDensity_apply` | L | paper (one line); Q5 read for all B |
| A.S2.8 | Proposition 3 (prop:fixed, eq:fixed R4.2.6) | `FixedTimeStatement`, `fixed_time_holds` | CoulombCutoff/Short/S2Log/FixedTime.lean | A.S4.23, A.S2.3 | none | H | paper; Q3, Q4 (ψ general; o(p) quantifiers D7) |
| A.S2.9 | Thm 1 step 2 (stopped chain, 2Bp level) | `stopped_failure_prob_le` | CoulombCutoff/Short/S2Log/Stopping.lean | A.S2.7, A.S2.8, A.S2.2 | `IsStoppingTime`, optional sampling | H | paper; Q5, Q6 (chaining not written) |
| A.S2.10 | Thm 1 step 3 (exceptional times) | `exceptional_times_small` | CoulombCutoff/Short/S2Log/ExceptionalTimes.lean | A.I6.12, A.S2.9 | `lintegral_prod`, `meas_ge_le_lintegral_div` | M | Fubini+Markov; no detail in paper |
| A.S2.11 | Thm 1 step 4 (velocities ≤ N, ≤ N²) | `initial_velocities_le`, `velocities_le_of_initial` | CoulombCutoff/Short/S2Log/Velocities.lean | A.Set.11, A.Set.14, A.I1.2 | `Measure.pi`, union bound, Markov with e^{c\|v\|} moment | M | exp moment of f_in; accel ≤ Cε⁻²; asserted in paper |
| A.S2.12 | Thm 1 step 5 (mesh, interpolation) | `sup_P_small_on_mesh` | CoulombCutoff/Short/S2Log/Mesh.lean | A.S2.8, A.S2.10, A.S2.11 | `LipschitzWith` | H | paper; needs polynomial derivative bound of P (A.S4.23) |
| A.S2.13 | R4.2.8 / step 6 (integrate eq:centred; B doubling) | `logRatio_increment_bound`, `bootstrap_log_bound` | CoulombCutoff/Short/S2Log/Bootstrap.lean | A.S2.9, A.S2.12, A.S2.6 | `intervalIntegral` | H | paper; Q4, Q6 (bookkeeping of A=3B, finite iteration) |
| A.S2.14 | R4.2.9 / step 7 (\|λ̇\|≲Nε⁻², Ent≲p) | `entropy_le_of_log_bound` | CoulombCutoff/Short/S2Log/EntropyBound.lean | A.S2.13, A.I6.10, A.S2.3 | `klDiv`, `integral_add_compl` | M | Q7 |
| A.S2.15 | Thm 1 step 8 (blocks, Pinsker ⇒ eq:tv) | `tv_marginal_le` | CoulombCutoff/Short/S2Log/TVDeduction.lean | A.S2.14, A.I6.8, A.I6.9, A.I6.10 | `tvDist`, `klDiv` | M | paper; arithmetic √(kp/N)=√k N^{−43/100}; Q7 factor 2 |
| A.S2.16 | Thm 1 proof assembly (eq:log) | `log_bound_of_fixed_time` | CoulombCutoff/Short/S2Log/Assembly.lean | A.S2.13, A.S2.11, A.S2.1 | none | H | paper; combines steps 1–6 |
| A.S2.17 | numerology §2 (7/50 vs 51/100 etc.) | `short_exponent_inequalities` | CoulombCutoff/Short/S2Log/Exponents.lean | A.Set.20 | `Real.rpow` lemmas, `norm_num` | L | Q15; margins 0.0067,0.011,0.0133 |

#### Stage A: rev4 Section 3

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.S3.1 | eq:disjoint (3.2) R4.3.3 | `disjoint_tuples_bound`: P(U≥u,2rnJ≤u)≤(2E ΣK_I/u)^n | CoulombCutoff/Short/S3Product/Disjoint.lean | A.Set.14 | `Measure.pi`, `iIndepFun_pi`, `lintegral_prod` | H | paper 3-line sketch; extraction of n disjoint tuples (rev3 Q36) |
| A.S3.2 | R4.3.4 (M, C_ik) | `Mscale`, `Cik` | CoulombCutoff/Short/S3Product/Defs.lean | A.Set.8, A.Set.9 | none | L | paper |
| A.S3.3 | eq:force (3.3a) R4.3.5 | `force_row_bound`: max_iΣ_k(\|C_ik\|+\|C_ki\|) ≲_A pM | CoulombCutoff/Short/S3Product/ForceRows.lean | A.I6.2, A.S3.2 | `iIndepFun_pi` | M | Bernstein on rows; for fixed prescribed data; Q16 |
| A.S3.4 | eq:force (3.3b) outer part (\|x_i−x_k\|>b) | `force_outer_part_le` | CoulombCutoff/Short/S3Product/ForceOuter.lean | A.I6.1, A.S3.2 | `measure_sum_ge_le_of_iIndepFun` | M | b=N^{-1/4}; paper |
| A.S3.5 | eq:force (3.3b) inner part, expectations | `force_inner_expectation_le`: O(Nb²), O(1/ε) | CoulombCutoff/Short/S3Product/ForceInner.lean | A.S3.2 | `integral_fun_norm_addHaar` | M | distinct partners vs same partner |
| A.S3.6 | eq:force (3.3b) assembly R4.3.6 | `force_sq_sum_le`: Σ_i\|Σ_{k∈I}C_ik\|² ≲_A ε⁻¹ | CoulombCutoff/Short/S3Product/ForceAssembly.lean | A.S3.1, A.S3.4, A.S3.5, A.S3.7 | none | H | paper sketch; Q16 (fixed I); exponent p³M²<ε⁻¹ |
| A.S3.7 | numerology §3 | `force_exponent_inequalities` | CoulombCutoff/Short/S3Product/Exponents.lean | A.Set.20 | `norm_num` | L | Q15 |
| A.S3.8 | Lemma 4 (lem:omit) | `OmitStatement`, `omit_labels_holds` | CoulombCutoff/Short/S3Product/Omit.lean | A.S3.9, A.S3.10, A.S3.11, A.S3.12, A.S3.13 | none | H | paper; Q8 (H≤1 vs H≤2; applied twice) |
| A.S3.9 | Lemma 4 step (1): dyadic greedy removal | `omitGreedy`, `omitGreedy_spec` | CoulombCutoff/Short/S3Product/OmitGreedy.lean | A.Set.14 | `Finset` | M | explicit measurable greedy rule (D8) |
| A.S3.10 | Lemma 4 step (2): union bound N^{O(l)}∏(eNπ/k)^k | `omit_union_bound` | CoulombCutoff/Short/S3Product/OmitUnion.lean | A.S3.9, A.I6.1 | `Nat.choose_le_pow`, `iIndepFun_pi` | H | paper sketch; conditioning on centres |
| A.S3.11 | Lemma 4 step (3): bases ≤ D₀^{−1/3} | `omit_base_le` | CoulombCutoff/Short/S3Product/OmitBase.lean | A.S3.10 | `Real.rpow` | M | asserted; Q8 |
| A.S3.12 | Lemma 4 step (4): summation over lengths/levels | `omit_failure_prob_le` | CoulombCutoff/Short/S3Product/OmitSum.lean | A.S3.11 | `tsum`/`Finset.sum` | H | asserted; Q8 |
| A.S3.13 | Lemma 4 step (5): remaining rows, symmetry | `omit_remaining_rows_le` | CoulombCutoff/Short/S3Product/OmitRows.lean | A.S3.9, A.S3.12 | none | M | paper |

#### Stage A: rev4 Section 4

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.S4.1 | eq:primitive (4.1) R4.4.1 | `primitiveP`, `primitiveB`, `centred_primitive` | CoulombCutoff/Short/S4Average/Primitives.lean | A.I4.3, A.I1.3, A.S2.3 | `intervalIntegral` | M | centring from pushforward |
| A.S4.2 | eq:translation (4.2) R4.4.2 | `DN_primitive_eq` | CoulombCutoff/Short/S4Average/Translation.lean | A.S4.1, A.I1.5, A.S2.3 | `HasDerivAt` | H | 'translation of integrals'; Q10 |
| A.S4.3 | R4.4.3 visits ⇒ \|R₀\|≲r+l\|u\| | `visit_projection` | CoulombCutoff/Short/S4Average/Visits.lean | A.I1.4, A.I1.5 | `gronwallBound` | M | Lipschitz field integrated twice |
| A.S4.4 | eq:caps (4.3) R4.4.4 | `caps_bound`: \|P^l\|+l\|B^l\| ≲ 1/(Nr⟨u⟩), \|g^l\|≲ l/(Nr²) | CoulombCutoff/Short/S4Average/Caps.lean | A.S4.1, A.S4.3, A.S2.1 | `intervalIntegral` | H | paper sketch L541–546 |
| A.S4.5 | eq:rows (4.4) R4.4.5 | `rows_bound` | CoulombCutoff/Short/S4Average/Rows.lean | A.S4.4, A.I3.1 | `integral_fun_norm_addHaar` | M | shell integration |
| A.S4.6 | eq:pairs (4.5) R4.4.6 | `pairs_bound`: Σ P^τ, ΣB^τ = o(p), (1/N)ΣU^{K_ε−K^τ} ≲ Ap | CoulombCutoff/Short/S4Average/Pairs.lean | A.S4.5, A.I6.5, A.I6.3, A.I3.8, A.I3.1 | none | H | GLZ with Schur operator norms; Q9; p τ→∞ |
| A.S4.7 | R4.4.7 (I,H defs; N‖H‖_row,1 ≲ 1) | `Hvisit`, `Hvisit_row_le` | CoulombCutoff/Short/S4Average/Hdef.lean | A.S4.5 | none | M | asserted |
| A.S4.8 | eq:visit (4.6) R4.4.8 | `visit_implies_H` | CoulombCutoff/Short/S4Average/VisitH.lean | A.S4.3, A.S4.7 | none | M | paper sketch |
| A.S4.9 | eq:weights (4.7) R4.4.9 def | `weight`, `Pfixed` | CoulombCutoff/Short/S4Average/Weights.lean | A.S4.7 | `ContDiff` cutoff χ | L | paper |
| A.S4.10 | eq:active (4.8) R4.4.10 | `active_bound` | CoulombCutoff/Short/S4Average/Active.lean | A.S3.3, A.S4.9, A.S4.5 | none | M | paper sketch |
| A.S4.11 | R4.4.11 (Γ bounds) | `Gamma_bound`: ‖Γ‖∞≲τ³M, N‖Γ‖_row,1≲τ⁴ | CoulombCutoff/Short/S4Average/Gamma.lean | A.S4.4, A.S4.5 | `integral_prod` | M | asserted |
| A.S4.12 | eq:good (4.9) R4.4.12 | `goodSet_exists` | CoulombCutoff/Short/S4Average/Good.lean | A.S3.8, A.S4.7, A.S4.11, A.S4.9 | none | H | apply Lemma 4 to H and Γ; measurable choice |
| A.S4.13 | R4.4.13 (row sums, time change cost) | `time_change_rows` | CoulombCutoff/Short/S4Average/TimeChange.lean | A.S4.4, A.S4.5, A.I6.2 | none | M | paper sketch |
| A.S4.14 | R4.4.14 (\|D_N w_i\|≲N^{0.474}) | `DN_weight_le` | CoulombCutoff/Short/S4Average/WeightDeriv.lean | A.S4.9, A.S2.11 | `fderiv` | M | exponents; max\|v_i\|≲_A p |
| A.S4.15 | R4.4.15 (long sum w_jP_ij, b=N^{−0.36}) | `long_sum_le` | CoulombCutoff/Short/S4Average/LongSum.lean | A.S4.14, A.I6.2, A.S4.4 | none | H | paper sketch; N^{−0.485} |
| A.S4.16 | R4.4.16 (restriction to 𝒢 cost) | `restrict_good_cost` | CoulombCutoff/Short/S4Average/Restrict.lean | A.S4.10, A.S4.12 | none | L | asserted |
| A.S4.17 | R4.4.17a (j=k): two-time integral & cost | `common_label_bound` | CoulombCutoff/Short/S4Average/CommonLabel.lean | A.S4.18, A.S4.10, A.S3.1, A.I1.5 | none | H | paper sketch (k_a(s)=(ε+\|R_s\|)^{−a}) |
| A.S4.18 | R4.4.17a (two-time integral ∫k₂(0)k_a(s)dμ) | `two_time_integral_le`: ≲(ε+s)^{1−a} | CoulombCutoff/Short/S4Average/TwoTime.lean | A.I1.5, A.I3.1, A.I4.3 | `integral_fun_norm_addHaar` | H | visit probability ≤ C min(r³,r'³,r³r'³/s³); Q10 |
| A.S4.19 | R4.4.17b (two partners): second-moment bounds | `two_partner_second_moment` | CoulombCutoff/Short/S4Average/TwoPartners.lean | A.S4.11, A.S3.6, A.S4.12 | `integral_prod` | H | colouring; N^{0.135}, N^{−1/12} checked; Q11 |
| A.S4.20 | R4.4.17b (Laplace trick, union over 𝒢) | `two_partner_tail` | CoulombCutoff/Short/S4Average/LaplaceTail.lean | A.S4.19, A.I6.11 | `Real.exp_bound` | H | exp(O(p log N)) choices of 𝒢 absorbed; Q11, Q16 |
| A.S4.21 | R4.4.17c (colouring by Fubini–Markov) | `colouring_good` | CoulombCutoff/Short/S4Average/Colouring.lean | A.S4.20, A.I6.12, A.S3.6 | `lintegral_prod` | H | paper sketch; each triple kept w.p. 1/8 |
| A.S4.22 | eq:last (4.10) R4.4.17 | `last_sum_le`: \|Σ_{i,j∈𝒢}Σ_{k≠i}g_ij·C_ik\|=o(p) | CoulombCutoff/Short/S4Average/Last.lean | A.S4.17, A.S4.20, A.S4.21 | none | H | cases j=k, j≠k |
| A.S4.23 | R4.4.18 / proof of Prop 3 (assembly) | `fixed_time_of_averaging` | CoulombCutoff/Short/S4Average/Assembly.lean | A.S4.2, A.S4.6, A.S4.9, A.S4.12, A.S4.13, A.S4.15, A.S4.16, A.S4.22, A.I2.4 | `LipschitzWith`, Rademacher (a.e. derivatives: none, route avoids) | H | paper; local Lipschitz P; a.e. identities along trajectories via Liouville; Q4,Q10 |
| A.S4.24 | numerology §4 | `averaging_exponent_inequalities` | CoulombCutoff/Short/S4Average/Exponents.lean | A.Set.20 | `norm_num` | M | Q15 (0.4733, 0.485, 0.135, 0.139, 0.141 tight) |

#### Stage A: rev4 Section 5

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| A.S5.1 | R4.5.4 (transfer at positive times) | `transfer_fixed_time_estimates` | CoulombCutoff/Short/S5Consequences/Transfer.lean | A.S2.7, A.S2.16, A.S2.8 | none | M | paper; A large; Q5 |
| A.S5.2 | Remark 5 (trajectories) statement | `TrajectoryStatement`, `trajectory_error_holds` | CoulombCutoff/Short/S5Consequences/Trajectories.lean | A.S5.3, A.S5.4 | none | M | paper; path-space chaos assertion read as the displayed E-bounds only |
| A.S5.3 | Remark 5 step (1,2): E Σ\|ΔF_i\|² ≲ 1/ε | `E_forceDefect_sq_le` | CoulombCutoff/Short/S5Consequences/ForceDefect.lean | A.S3.6, A.S5.1, A.I6.10 | none | M | exchangeability; bad-set bound |
| A.S5.4 | Remark 5 step (3): Gronwall | `sup_Z1_sub_barZ1_sq_le` | CoulombCutoff/Short/S5Consequences/Gronwall.lean | A.S5.3, A.I1.4 | `gronwallBound` | M | paper |
| A.S5.5 | Remark 6(a),(b),(c) statement | `EncounterStatement`, `encounter_prob_le` | CoulombCutoff/Short/S5Consequences/Encounters.lean | A.S5.6, A.S5.7 | none | M | paper; (b),(c) arithmetic |
| A.S5.6 | Remark 6(a) interacting system: neighbours count, Σ H_ij ≲ N²r³ | `neighbour_sum_le` | CoulombCutoff/Short/S5Consequences/Neighbours.lean | A.S3.1, A.I6.1, A.S5.1 | none | H | p³=o(N²ε³); Q12 |
| A.S5.7 | Remark 6(a): annulus traversal (visit ⇒ H_ij(0)+r⁻¹∫H≥1) | `visit_contributes_to_H` | CoulombCutoff/Short/S5Consequences/Traversal.lean | A.S4.3, A.S5.6 | none | H | near-rectilinear motion; only asserted; Q12 |
| A.S5.8 | Remark 6(d) (collision count limit) | `encounterCount_tendsto` | CoulombCutoff/Short/S5Consequences/CountLimit.lean | B.1.4 | none | H | cited from rev3 §6: delivered via B.6.x (deferred to Stage B) |
| A.S5.9 | Remark 7: b_s ∈ C²_b on [−1,T+1] | `adjoint_solution_C2b` | CoulombCutoff/Short/S5Consequences/Adjoint.lean | A.I4.3, A.I3.6, A.I1.5 | `ContDiff` | H | iteration along characteristics, Poisson estimate; sketch |
| A.S5.10 | Remark 7 steps (2,3): identity and quadratic term =−𝓡+O(1) | `fluct_derivative_identity` | CoulombCutoff/Short/S5Consequences/FluctIdentity.lean | A.S5.9, A.S2.3, A.S2.5 | none | H | asserted; Q3 (sign) |
| A.S5.11 | Remark 7 statement (finite-dim. CLT) | `FluctuationStatement`, `fluctuation_clt_holds` | CoulombCutoff/Short/S5Consequences/Fluctuations.lean | A.S5.10, A.S2.8, A.S5.1, B.I7.2 | `gaussianReal`, `ProbabilityTheory` | H | steps (4,5): Prop 3 + ordinary CLT (needs multi-dim CLT, B.I7.2); H^{−r} part is B.1.5 |

#### Stage B: rev3 Section 1

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| B.1.1 | Theorem 1 (theo:main) | `LongMainStatement`, `long_main_holds` | CoulombCutoff/MainTheoremLong.lean | B.1.12, B.2.1, B.2.2, B.2.12, B.1.8 | none | H | paper §2.3; Q2 (eq:tv deterministic), Q3 (log ratio clause), Q9, Q33, Q34 |
| B.1.2 | Remarks 2(i) (numerics) | `remark2i_values`, `remark2i_dispersion` | CoulombCutoff/Long/S1Intro/Remark2i.lean | B.1.12, A.I1.5 | `norm_num` | M | arithmetic checkable (Q25); eq:disp for small T: one-line sketch from ∂_vX=(t−s)(Id+O((t−s)²)) |
| B.1.3 | Remark 2(ii) (entropy ≲ N^{α+ν}) | `remark2ii_entropy` | CoulombCutoff/Long/S1Intro/Remark2ii.lean | B.2.12 | `klDiv` | M | sketch only |
| B.1.4 | Theorem 3 (theo:visits) | `VisitsStatement`, `visits_holds` | CoulombCutoff/Long/S1Intro/Visits.lean | B.6.1, B.6.2, B.6.3, B.6.4, B.6.5, B.6.6 | none | H | paper §6.1; Q14, Q15, Q39; outer-measure reading (D3) |
| B.1.5 | Theorem 4 (theo:fluct) | `FluctStatement`, `fluct_holds` | CoulombCutoff/Long/S1Intro/Fluct.lean | B.7.1, B.7.3, B.7.5, B.7.6, B.7.7, B.1.10, B.I7.1, B.I7.2, B.I7.3, B.I7.4 | none | H | paper §7; Q26; limit covariance identification only sketched |
| B.1.6 | eq:data examples (R3.1.1) | `gaussian_isLongDatum`, `positive_isLongDatum` | CoulombCutoff/Long/S1Intro/DataExamples.lean | A.Set.12, A.Set.13 | none | L | only W=f_in (positive) and Gaussians; bump added on 31 December: `BumpDatum.lean` |
| B.1.7 | sufficient condition D2 (R3.1.2) | `isLongDatum_of_decay_holder` | CoulombCutoff/Long/S1Intro/DataCriterion.lean | A.Set.12 | `HolderWith`, `Real.rpow` chain rule | H | paper sketch; Q5, Q6 |
| B.1.8 | Theorem 1 vacuum return (step 6) | `return_from_g_to_f` | CoulombCutoff/Long/S1Intro/Vacuum.lean | B.2.2, B.2.12 | `Measure.pi` | H | paper §2.3 step 6; Q9 |
| B.1.9 | eq:manytests (R3.1.3) | `manytests_bound` | CoulombCutoff/Long/S1Intro/ManyTests.lean | B.2.7, B.1.1 | `Finset.sum` | L | one line |
| B.1.10 | eq:bias (R3.1.6) | `bias_bound` | CoulombCutoff/Long/S1Intro/Bias.lean | B.7.3 | none | M | symmetry + centring, Sec 7 step 4 |
| B.1.11 | remark r>3 necessary (R3.1.5) | `dirac_notMem_hneg_of_le_three` | CoulombCutoff/Long/S1Intro/DiracSobolev.lean | B.I7.1 | `Sobolev` / Bessel potential | M | Fourier computation; no proof in paper |
| B.1.12 | dispersion eq:disp (D3), α_β, b_β, η, parameter L-scales | `DispersionHyp`, `alphaBeta`, `bBeta`, `eta` | CoulombCutoff/Long/S1Intro/Defs.lean | A.Set.8, A.Set.10 | `Real.rpow` | L | paper; Q12,Q13,Q33 |
| B.1.13 | C_I (D12) encounter count; D11 fluctuation objects | `encounterCount`, `ZN`, `adjointSolution`, `YN` | CoulombCutoff/Long/S1Intro/FluctDefs.lean | A.Set.10, A.Set.7 | `Measure.dirac` | L | paper |
| B.1.14 | Remark 8 symmetric non-iid initial law | `remark8_holds` | CoulombCutoff/Long/S1Intro/Remark8.lean | B.1.1, B.1.4 | `eLpNorm`, Hölder | M | sketch; Thm 4 not claimed |
| B.1.15 | Remark 9 (W₁ rate N^{−1/6}) | `remark9_upper`, `remark9_lower` | CoulombCutoff/Long/S1Intro/Remark9.lean | B.1.1, B.I7.7 | none | H | needs Fournier–Guillin (external, absent): B.I7.7 |
| B.1.16 | R3.1.4 consequences of Thm 3 (β>½) | `fewEntries_of_visits` | CoulombCutoff/Long/S1Intro/VisitCorollary.lean | B.1.4 | none | L | Q35 |

#### Stage B: rev3 Section 2

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| B.2.1 | Proposition 5 (prop:log) | `LogCorrectionStatement`, `log_correction_holds` | CoulombCutoff/Long/S2Law/PropLog.lean | B.4.1, B.4.4, B.4.8, B.4.10, B.4.11, B.4.12, B.4.13, B.4.14, B.4.15, B.3.10 | none | H | paper Secs 3–4; Q10, Q11 |
| B.2.2 | Proposition 6 (prop:paths) | `PathsStatement`, `paths_holds` | CoulombCutoff/Long/S2Law/PropPaths.lean | B.5.10, B.5.11 | none | H | paper Sec 5; heavy exponent bookkeeping |
| B.2.3 | Remark 7 (any-moment data) | `remark7_holds` | CoulombCutoff/Long/S2Law/Remark7.lean | B.2.12 | none | M | sketch |
| B.2.4 | Lemma 10 (lem:disjoint) | `disjoint_lemma`, `disjoint_corollary` (R3.2.4a) | CoulombCutoff/Long/S2Law/Disjoint.lean | A.S3.1 | `iIndepFun_pi` | M | = rev4 eq:disjoint (A.S3.1); corollary via trees; Q36 |
| B.2.5 | Lemma 11 (lem:forest) | `forest_lemma` | CoulombCutoff/Long/S2Law/Forest.lean | B.2.6 | `Nat.choose` | H | spanning-forest counting; Q37 (distinct partners reading) |
| B.2.6 | spanning forest / Cayley counts (R3.5.2, Lemma 11) | `card_labelled_trees`, `card_forests_le` | CoulombCutoff/Long/S2Law/Cayley.lean | — | `SimpleGraph.IsTree`, `Fintype.card` | M | Cayley formula not in Mathlib (check); paper cites uncited |
| B.2.7 | Lemma 12 (lem:delete) | `delete_lemma` | CoulombCutoff/Long/S2Law/Delete.lean | A.S3.8 | none | H | generalisation of A.S3.8 to threshold N^θ and P_*; Q38 (explicit measurable choice) |
| B.2.8 | D4 reference density g (eq:g), R3.2.2 eq:score | `referenceDensity`, `referenceDensity_bounds` | CoulombCutoff/Long/S2Law/ReferenceDensity.lean | A.Set.12, A.I4.3 | `convolution`, `HasCompactSupport.contDiff_convolution_right` | H | Q7, Q8 (N^{o(1)} read ∀σ) |
| B.2.9 | R3.2.1 solution bounds on [−1,T+1] (eq:weight) | `vp_bounds_long`, `weight_bound` | CoulombCutoff/Long/S2Law/VPBoundsLong.lean (`vp_bounds_long`), CoulombCutoff/Long/S2Law/Bounds.lean (`weight_bound`) | A.I4.4, A.I4.5, A.I4.6, A.I4.7, A.I5.5 | none | H | derived not cited (R3.2.1 / E1,E2); Hölder weighted bounds |
| B.2.10 | R3.2.3–3.2.4 eq:log, eq:canonical | `logRatio_deriv_long`, `canonical_decomposition` | CoulombCutoff/Long/S2Law/LogDerivative.lean | A.S2.2, A.S2.6, B.2.8 | none | M | generalises A.S2.2/A.S2.6 to g_t |
| B.2.11 | R3.2.5 eq:largecost parameter inequalities; occupation D8, R3.2.6 | `largecost_inequalities`, `occupation_prob_le` | CoulombCutoff/Long/S2Law/Parameters.lean | B.1.12, A.I6.1 | `norm_num`, Bernstein | H | exponents on each side of y=7/3; Q12 |
| B.2.12 | R3.2.7–2.3 Thm 1 deduction (stopping, Gronwall, entropy, TV) | `long_deduction` | CoulombCutoff/Long/S2Law/Deduction.lean | A.S2.7, A.S2.9, A.S2.10, A.S2.12, A.S2.15, B.2.1, B.2.2 | `gronwallBound` | H | Q9 (B=4e^{(1+C)T}); Q3 |
| B.2.13 | Remark 8 transfer (R3.2.7 with g) | `transfer_g` | CoulombCutoff/Long/S2Law/Transfer.lean | A.S2.7, B.2.8 | none | L | paper |
| B.2.14 | Bernstein/GLZ conventions (R3.2.9, R3.2.10) | `bernstein_convention`, `glz_convention` | CoulombCutoff/Long/S2Law/Conventions.lean | A.I6.1, A.I6.5 | none | L | reuse A.I6; Q9 |

#### Stage B: rev3 Section 3

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| B.3.1 | R3.3.1 eq:two | `two_time_integral_long` | CoulombCutoff/Long/S3Shift/Two.lean | A.S4.18 | none | H | generalises A.S4.18 |
| B.3.2 | R3.3.2 eq:projection | `visit_projection_long` | CoulombCutoff/Long/S3Shift/Projection.lean | A.S4.3 | none | M | = A.S4.3 |
| B.3.3 | R3.3.3 eq:d definitions (d,A,B,J) | `velocityShift`, `shift_domination` | CoulombCutoff/Long/S3Shift/Defs.lean (`velocityShift`), CoulombCutoff/Long/S3Shift/Domination.lean (`shift_domination`) | B.1.12 | none | M | Q16 (implicit fixed point) |
| B.3.4 | R3.3.4 eq:rowsB | `rowsB_bound` | CoulombCutoff/Long/S3Shift/RowsB.lean | B.3.3, B.2.11, A.I6.2 | none | H | dyadic speeds; arithmetic |
| B.3.5 | R3.3.5 eq:bj | `bj_row_bounds` | CoulombCutoff/Long/S3Shift/Bj.lean | B.3.1, B.3.3 | none | M | paper |
| B.3.6 | R3.3.6 eq:quadrows | `quadrows_bound` | CoulombCutoff/Long/S3Shift/Quadrows.lean | B.3.5, B.2.4 | none | M | Lemma 10 |
| B.3.7 | R3.3.7 eq:inverse (change of variables well-posed) | `velocityChange_exists` | CoulombCutoff/Long/S3Shift/Inverse.lean | B.3.3, B.3.4 | `ContractingWith`, `LipschitzWith` | H | B⁺ not explicit; Q16 |
| B.3.8 | R3.3.8 eq:det (Jacobian) | `det_expansion` | CoulombCutoff/Long/S3Shift/Det.lean | B.3.7, B.3.6 | `integral_image_eq_integral_abs_det_fderiv_smul`, `Matrix.det` | H | Q17 |
| B.3.9 | R3.3.9 exponential estimate for linear term | `exp_linear_term_le` | CoulombCutoff/Long/S3Shift/ExpLinear.lean | B.3.8, A.I6.11 | none | H | Jensen, 2-colouring, e^x≤1+x+2x² |
| B.3.10 | R3.3.10 transfer through S (area formula + C–S) | `transfer_through_change` | CoulombCutoff/Long/S3Shift/Transfer.lean | B.3.8, B.3.9 | `lintegral_abs_det_fderiv_eq_addHaar_image` | H | Q17 |

#### Stage B: rev3 Section 4

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| B.4.1 | R3.4.1 eq:res | `ei_decomposition` | CoulombCutoff/Long/S4Pair/Res.lean | B.3.3 | none | M | paper |
| B.4.2 | R3.4.2 eq:each | `ei_row_bounds` | CoulombCutoff/Long/S4Pair/Each.lean | B.4.1, A.I6.2 | none | M | paper |
| B.4.3 | R3.4.3 eq:cap | `cap_bound_long` | CoulombCutoff/Long/S4Pair/Cap.lean | A.S4.4 | none | H | = A.S4.4 with g_t |
| B.4.4 | R3.4.4 eq:rowg | `rowg_bound` | CoulombCutoff/Long/S4Pair/Rowg.lean | B.4.3 | none | M | paper |
| B.4.5 | R3.4.5 eq:pairtotal | `pairtotal_bound` | CoulombCutoff/Long/S4Pair/PairTotal.lean | B.4.4, A.S4.6 | none | H | = A.S4.6 |
| B.4.6 | R3.4.6 eq:visit | `visit_long` | CoulombCutoff/Long/S4Pair/Visit.lean | A.S4.8 | none | M | = A.S4.8 |
| B.4.7 | R3.4.7 count of Z^*≥1 pairs | `bad_pairs_count` | CoulombCutoff/Long/S4Pair/BadPairs.lean | B.2.5, B.4.6 | none | H | Lemma forest |
| B.4.8 | R3.4.8 eq:active; set 𝒢 | `active_and_omission_long` | CoulombCutoff/Long/S4Pair/Active.lean | B.2.7, B.4.6 | none | H | = A.S4.10, A.S4.12 |
| B.4.9 | R3.4.9 derivative of weights | `dot_weight_long` | CoulombCutoff/Long/S4Pair/WeightDeriv.lean | B.4.8 | none | H | b=L^{−16}; notation clash Q32 |
| B.4.10 | R3.4.10 R definition (eq:R), 𝒢 maximal | `Rfun`, `goodSet_maximal` | CoulombCutoff/Long/S4Pair/R.lean | B.4.8 | none | H | Q10, Q19 |
| B.4.11 | R3.4.11 Taylor remainder (eq:taylor) | `taylor_remainder_bound` | CoulombCutoff/Long/S4Pair/Taylor.lean | B.4.2, B.2.10 | `taylor_mean_remainder` | H | Q18 |
| B.4.12 | R3.4.12 common-label terms | `common_label_long` | CoulombCutoff/Long/S4Pair/CommonLabel.lean | A.S4.17, B.4.8 | none | H | paper |
| B.4.13 | R3.4.13 conditional second moment (eq:colours,eq:a) | `conditional_second_moment` | CoulombCutoff/Long/S4Pair/SecondMoment.lean | A.S4.19, A.S4.20, A.S4.21 | none | H | = A.S4.19–21 plus position terms; Q19 |
| B.4.14 | R3.4.14 short-time average, ∫R small | `int_R_small` | CoulombCutoff/Long/S4Pair/ShortAverage.lean | B.4.10, B.2.7, B.2.13 | none | H | h=L^{−13} interval partition |
| B.4.15 | R3.4.15 a.e. differentiability, P locally Lipschitz | `P_locally_lipschitz` | CoulombCutoff/Long/S4Pair/ADiff.lean | B.4.10, A.I2.4 | `LipschitzWith` | M | Q18 |

#### Stage B: rev3 Section 5

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| B.5.1 | Lemma 13 (lem:group) | `group_motion` | CoulombCutoff/Long/S5Paths/Group.lean | — | `gronwallBound` | H | induction on r; Gaps: 'impulse between components' |
| B.5.2 | R3.5.1 far field | `far_field_bound` | CoulombCutoff/Long/S5Paths/FarField.lean | A.I6.2 | none | M | Bernstein |
| B.5.3 | R3.5.2 time-zero connectivity | `initial_components_small` | CoulombCutoff/Long/S5Paths/Connectivity.lean | B.2.6 | `Measure.pi` | M | Cayley |
| B.5.4 | R3.5.3 group-level impulse argument | `group_impulse_le` | CoulombCutoff/Long/S5Paths/Impulse.lean | B.5.1, B.5.3 | none | H | paper |
| B.5.5 | R3.5.4 eq:pathtube | `pathtube_bound` | CoulombCutoff/Long/S5Paths/Pathtube.lean | B.5.4 | none | H | mesh of step l/W |
| B.5.6 | R3.5.5 low and mid speeds | `low_mid_speed_impulse` | CoulombCutoff/Long/S5Paths/LowMid.lean | B.5.5 | none | H | paper |
| B.5.7 | R3.5.6 eq:pathcount | `pathcount_bound` | CoulombCutoff/Long/S5Paths/Pathcount.lean | B.5.8 | none | H | from eq:partner |
| B.5.8 | R3.5.7 eq:partner | `partner_bound` | CoulombCutoff/Long/S5Paths/Partner.lean | B.5.9, B.5.5, B.5.10 | none | H | net of cardinality exp(O(L^θ log N)) |
| B.5.9 | R3.5.8 very slow partners | `slow_partners_excluded` | CoulombCutoff/Long/S5Paths/SlowPartners.lean | B.2.5, B.2.7 | none | H | paper |
| B.5.10 | R3.5.9 same third particle (two estimates) | `same_third_particle_bound` | CoulombCutoff/Long/S5Paths/ProofPaths.lean | B.5.9, A.I6.1 | none | H | many exponent identities |
| B.5.11 | R3.5.10 proof of Prop 6; R3.5.11 §5.7 extended range | `paths_of_pathcount`, `paths_extended_range` | CoulombCutoff/Long/S5Paths/ProofPaths.lean | B.5.7, B.5.8, B.5.1, B.1.12 | none | H | two-time visit estimate under eq:disp; Q23 |
| B.5.12 | numerology §5 (Q, P, R, b, δ, θ, z_*) | `paths_exponent_inequalities` | CoulombCutoff/Long/S5Paths/Exponents.lean | B.1.12 | `norm_num` | H | Q20,Q21 |

#### Stage B: rev3 Section 6

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| B.6.1 | R3.6.1 eq:flux | `flux_finite` | CoulombCutoff/Long/S6Visits/Flux.lean | B.2.9 | `integral_prod` | M | paper |
| B.6.2 | R3.6.2 parameters d_*, H | `visit_parameters` | CoulombCutoff/Long/S6Visits/Parameters.lean | B.1.12 | `norm_num` | M | asserted |
| B.6.3 | R3.6.3 cylinder tests, no repetition | `cylinder_tests` | CoulombCutoff/Long/S6Visits/Cylinders.lean | B.6.2, A.I1.4 | none | H | h_0 from ‖∇E‖∞ |
| B.6.4 | R3.6.4 sum of probabilities | `sum_m_j` | CoulombCutoff/Long/S6Visits/SumProb.lean | B.6.3, B.6.1 | `integral_image_eq_integral_abs_det_fderiv_smul` | H | change of variables x'=x+su+z |
| B.6.5 | R3.6.5 pair-count concentration | `pair_count_concentration` | CoulombCutoff/Long/S6Visits/Concentration.lean | B.6.4, A.I6.4, A.I6.1 | none | H | GLZ + Bernstein |
| B.6.6 | R3.6.6 grid argument | `visit_grid` | CoulombCutoff/Long/S6Visits/Grid.lean | B.6.5 | none | M | monotonicity |
| B.6.7 | R3.6.7 eq:lower (sharpness) | `trajectory_lower_bound` | CoulombCutoff/Long/S6Visits/Sharpness.lean | B.6.2, B.2.9 | `Measure.pi` | H | sketch; Q24 (arithmetic ok); sign of acceleration for ω=−1 |

#### Stage B: rev3 Section 7

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| B.7.1 | R3.7.1 adjoint solution bounds | `adjoint_bounds` | CoulombCutoff/Long/S7Fluct/Adjoint.lean | A.S5.9, B.2.9 | none | H | extends A.S5.9 |
| B.7.2 | R3.7.2 derivative identity | `fluct_derivative_identity_long` | CoulombCutoff/Long/S7Fluct/Identity.lean | A.S5.10 | none | M | paper |
| B.7.3 | R3.7.3 repeat Prop log with ℓ=b_s | `Zn_sub_Yn_bound` | CoulombCutoff/Long/S7Fluct/Repeat.lean | B.7.2, B.2.1 | none | H | each step of Secs 3–4 rechecked; Q (R3.7.3) |
| B.7.4 | R3.7.4 Fourier pairings, shears | `pairing_bounds` | CoulombCutoff/Long/S7Fluct/Pairings.lean | B.I7.1, A.I6.1 | `VectorFourier.fourierIntegral`, Hoeffding | H | exponential series for iterated kernels |
| B.7.5 | R3.7.5 ball counting at R_* | `ball_count_bound` | CoulombCutoff/Long/S7Fluct/BallCount.lean | B.2.2 | none | H | paper |
| B.7.6 | R3.7.6 high frequencies, Gaussian majorant | `high_frequency_bound` | CoulombCutoff/Long/S7Fluct/HighFreq.lean | B.7.5, B.I7.1 | Plancherel (`Fourier.fourierTransformₗᵢ`) | H | paper |
| B.7.7 | R3.7.7 CLT and tightness | `fluct_convergence_in_law` | CoulombCutoff/Long/S7Fluct/Convergence.lean | B.I7.2, B.I7.3, B.I7.4, B.7.4 | none | H | covariance identification not written |

#### Stage B: infrastructure I7

| Node | Label | Lean name | Module | Depends on | Mathlib | Risk | Route |
|---|---|---|---|---|---|---|---|
| B.I7.1 | I7 H^{−r}(ℝ⁶) and shears | `HNeg r`, `shear_continuous_on_HNeg` | CoulombCutoff/Infra/Fluct/Sobolev.lean | A.Set.1 | `BesselPotentialSpace`, `Fourier.fourierTransformₗᵢ` | H | Mathlib Bessel potential space if usable |
| B.I7.2 | I7 Hilbert-space CLT | `hilbert_clt` | CoulombCutoff/Infra/Fluct/HilbertCLT.lean | B.I7.1 | `gaussianReal`, `iIndepFun` | H | finite-dim. then Hilbert; to be proved |
| B.I7.3 | I7 Kolmogorov tightness criterion | `kolmogorov_tightness` | CoulombCutoff/Infra/Fluct/Tightness.lean | B.I7.1 | `MeasureTheory.IsTightMeasureSet` (check) | H | to be proved |
| B.I7.4 | I7 Gaussian process / convergence in C([0,T],H^{−r}) | `GaussianProcessLaw`, `convergence_in_law_C` | CoulombCutoff/Infra/Fluct/GaussianProcess.lean | B.I7.2, B.I7.3 | `ProbabilityTheory.gaussianReal` | H | to be proved |
| B.I7.5 | I7 multi-dim CLT (finite-dimensional, for A.S5.11) | `clt_finite_dim` | CoulombCutoff/Infra/Fluct/FiniteCLT.lean | — | `gaussianReal` | M | only characteristic functions; used in rev4 Remark 7 |
| B.I7.6 | I7 Hoeffding on H^{−r}-valued / scalar sums (R3.7.4) | `hoeffding_sum` | CoulombCutoff/Infra/Fluct/Hoeffding.lean | — | `hasSubgaussianMGF_of_mem_Icc`, `measure_sum_ge_le_of_iIndepFun` | L | Mathlib |
| B.I7.7 | Remark 9: Fournier–Guillin Thm 1 (W₁ of empirical measures, d=6) | `fournierGuillin_W1` | CoulombCutoff/Infra/Fluct/FournierGuillin.lean | B.I7.1 | none | H | external; not in Mathlib; if too costly, Part D |

Node counts: Stage A 134 (L 32, M 65, H 37), Stage B 88 (L 8, M 25, H 55). Module paths are relative to `CoulombCutoff/`; headline statements sit in the statement layer `Main.lean` / `MainTheorem.lean` as in §4. Statement-layer Props are `XxxStatement` with theorem `xxx_holds`; all other nodes are plain lemmas.

### 7.2 Planned deviations

| Id | Paper label | Paper | Lean | Effect |
|---|---|---|---|---|
| D1 | S4; Q14 (rev4), R4.2.1 | f solves VP for t ≥ 0, extended to [−1,0] by time reversal | `IsClassicalVPSolution` on all t ∈ ℝ | hypothesis narrower; non-vacuity by A.I5.4, A.I5.5 |
| D2 | S8; rev4 eq:tv, rev3 eq:tv; Q7 | ‖·‖_TV = total variation mass | Mathlib `tvDist` = |μ−ν|(univ), the same normalisation | none (the paper does not define ‖·‖_TV; L¹ reading) |
| D3 | S7; Thm 1 | "with probability ≥ 1 − C_D N^{−D}" | outer measure of the bad set ≤ C_D N^{−D} | no measurability claimed; where downstream needs it, the set is shown measurable (A.S3.9, B.2.7) |
| D4 | Thm 1 theo:main; Q1, Q2 (rev4) | f "solves (eq:vp) with the same datum", class unstated | f is any `IsClassicalVPSolution` with f 0 = f_in; (eq:bounds) is derived (A.S2.1), never assumed; uniqueness not needed | statement is for all such f |
| D5 | Thm 1 (rev4), Thm 1 (rev3); Q2 (rev3) | eq:log and eq:tv listed together "with probability" | eq:log probabilistic, eq:tv deterministic with the same C, independent of D | reading forced by the statement |
| D6 | S9; rev4 Thm 1; rev3 L568 | "N large" | ∀ N ≥ 2, C and C_D enlarged | bounded N trivial: TV ≤ 2, probability bound vacuous for N ≤ N₀(D) |
| D7 | Prop 3 (prop:fixed); Q3, Q4 | "o(p)", "C independent of A, N large depending on A", ψ arbitrary | ∀A ≥ 1, ∀δ > 0, ∃N₀(A,δ), ∀N ≥ N₀: |P| ≤ δp off a set of mass e^{−Ap}, with C independent of A; C depends on ‖ψ‖_{C¹_b}; ψ arbitrary as printed, with 𝓡 built from U^Q with both centrings | quantifier reading forced by Q4; if the proof needs ψ = ∇_v log f, report STATEMENT_ISSUE |
| D8 | Lemma 4 (lem:omit), Lemma 12; Q8, Q38 | 0 ≤ H ≤ 1, "used once", set 𝒢 chosen implicitly | H ≤ 2 allowed (constant), one statement for a finite family applied to (H, Γ); 𝒢 is an explicit function (first in a fixed ordering, maximal) | measurable choice; harmless |
| D9 | rev3 eq:data remark (R3.1.1), Q4 | bump exp(−1/(1−|z|²)) listed as example | only positive data with W = f_in and Gaussians formalised | example removed; proved on 31 December (`bump_isLongDatum`) |
| D10 | (eq:transfer) R4.2.7, R3.2.7; Q5 | stated for λ ≤ Bp | for every B > 0 | the paper applies it with 2B |
| D11 | eq:force (3.3b) R4.3.6; Q16 | "for any prescribed set I" | for each fixed I, probability e^{−Ap}; the union over I handled by colouring (A.S4.21) | as in the proof |
| D12 | R4.1.1, R4.1.2 (rev4 §1.1), Q13 | sketch with positivity | statement as a theorem for N independent Vlasov characteristics | in scope (PLAN §5), not used later |
| D13 | rev4 Remark 6(d), Remark 7 H^{−r} part, rev3 Remark 9 | cited from rev3 / Fournier–Guillin | delivered in Stage B (B.1.4, B.1.5, B.I7.7); A.S5.8 depends on B.1.4 | Stage A closes without them if needed |
| D14 | rev3 Lemma 11; Q37 | "distinct partner" | partners are pairwise distinct and different from the marks | the reading the proof uses |
| D15 | rev3 Thm 1 (b); Q3 | log ratio, +∞ when denominator is 0 | `Real.log` junk values; clause `0 < F_N ∧ 0 < f_t^{⊗N}` inside the event | no ±∞ |
| D16 | rev3 eq:score, eq:occ, "N^{o(1)}"; Q8 | N^{o(1)} | ∀σ > 0, ≤ C_σ N^σ, σ chosen after D, ν | as printed |
| D17 | rev3 Thm 1 extended range; Q33, Q34 | "if eq:disp holds" | `DispersionHyp T c f` as hypothesis for β ∈ (67/120, 14/25] | abstract's "short times" not proved except in Remark 2(i) |
| D18 | rev3 Thm 3; R3.1.4; Q35 | count o(N) | for β > 1/2 only | as stated after the theorem |
| D19 | S3 | flow assumed to exist | quantification over all flows Φ with the displayed properties; existence A.I1.1 | none |

### 7.3 Part D candidates (not formalised unless later promoted)

Orchestrator note: cost is not a reason for Part D. Only non-claims (literature, conventions, heuristics, the open problem) go to Part D; a claim leaves scope only through stop condition S1. The cost-based items below stay in scope.

- rev4 Remark 2 (literature and claims about rev3 without proof); rev4 R4.1.9 (informal diagram); rev4 §1.5 (previous results); header comments.
- rev3 Remark 2(iii) (conventions); the sentence "no intrinsic significance of either exponent" in Remark 2(i); §1.5 (previous results); §1.6 (ideas, R3.1.7 heuristic identities); §1.7 and R3.1.8 (open problem: removing the cutoff, only a formal identity); Remark 2(i) numerical values stay in scope as B.1.2.
- rev3 Remark 9 (B.1.15) if Fournier–Guillin (B.I7.7) is too costly; the converse lower bound can still be kept.
- rev3 R3.6.7 sharpness (B.6.7) if its sketch proves unrepairable (only affects the claim that C must grow like √D).
- rev3 Thm 4 convergence in law (B.7.7, B.I7.2–B.I7.4) if the Hilbert-space CLT and tightness cost too much; the error estimate E sup ‖Z_N−Y_N‖² (B.7.3–B.7.6) is separable from it.
- External ODE/PDE facts Mathlib lacks and the paper only cites: E1 (Grass existence) is covered by A.I5 and not promoted to Part D; I5 itself may be demoted to Part D if the non-vacuity cost is prohibitive (then the headline is stated for all solutions in the class).
