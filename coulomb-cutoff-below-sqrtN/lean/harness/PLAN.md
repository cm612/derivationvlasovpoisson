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

S4. Vlasov–Poisson: `ρ f t x := ∫ v, f t (x, v)`, `E f t x := ∫ y, K ω (x − y) * ρ f t y`. `IsClassicalVPSolution ω f`: f : ℝ → Phase → ℝ, C¹ jointly in (t, z), f ≥ 0, each f t integrable, ρ bounded on compact time intervals, and ∂ₜf + v·∇ₓf + E·∇ᵥf = 0 pointwise for all t ∈ ℝ. **Deviation (narrower, logged A-level)**: the paper solves for t ≥ 0 and extends to [−1, 0] by time reversal; we assume the solution on all of ℝ. Non-vacuity (existence on ℝ for every datum of the class) is infrastructure I5.

S5. Data classes: rev4 `IsShortDatum c M B f_in` (positive, C², ∫ f_in = 1, ∫ e^{c|v|} f_in ≤ M, ‖∇ log f_in‖, ‖∇² log f_in‖ ≤ B); rev3 `IsLongDatum` with reference density W (D1). Lemma: rev4 class ⊂ rev3 class (W = f_in), for Stage B.

S6. Densities: `F_N t Z := ∏ i, f_in ((Φ (−t) Z) i)` (the paper's "F_N constant along the flow"); a statement-layer clause proves it is the density of the law of Z(t): `(Measure.pi μ_in).map (Φ t) = volume.withDensity (F_N t)` (Liouville, I2). `λ t Z₀ := ∑ i, (log f_in (Z₀ i) − log (f t ((Φ t Z₀) i)))`, equal to log(F_N/f_t^{⊗N}) at Z(t).

S7. Probability: initial law `Measure.pi (fun _ => μ_in)`, μ_in = f_in·volume. "With probability ≥ 1 − C_D N^{−D}" is stated as: the (outer) measure of the bad set {Z₀ | ∃ t ∈ [0,T], |λ t Z₀| > C N^{7/50}} is ≤ C_D N^{−D}.

S8. Total variation: Mathlib `tvDist` between the k-marginal law (pushforward of the law of Z(t) to the first k particles) and `Measure.pi (fun _ => f_t·volume)` on Fin k. Mathlib's normalisation may differ from the paper's by a factor 2; absorbed in C (Part A entry, *different form*).

S9. Constants: the printed dependence is kept: `∀ ω T c M B, ∃ C, ∀ D > 0, ∃ C_D, ∀ f_in ∈ IsShortDatum c M B, ∀ f solution with f 0 = f_in, ∀ N ≥ 2, ∀ Φ flow, …`. ε = N^{−51/100}.

S10. Challenge.lean restates S1–S9 with the fewest own definitions (K, Kε, ρ, E, the VP equation, the flow property, F_N, λ), each documented.

## 3. Infrastructure the paper cites or uses that Mathlib lacks (H4), with routes

| Id | Content | Route | Risk |
|---|---|---|---|
| I1 | Global flow of a globally Lipschitz (possibly time-dependent, continuous in t) ODE on a finite-dimensional space; group property; Lipschitz/continuous dependence | Mathlib Picard–Lindelöf on intervals of fixed length, patched; uniqueness `ODE_solution_unique`; Gronwall | M |
| I2 | Volume preservation (Liouville) for fields (x, v) ↦ (v, G(t, x)), G Lipschitz in x | Lie–Trotter splitting into the shears (x,v) ↦ (x + hv, v) and (x,v) ↦ (x, v + hG(x)), each exactly volume preserving by Fubini and translation invariance; uniform convergence on compacts; limit of volume-preserving homeomorphisms. Avoids differentiability of the flow (Kε is only Lipschitz) | H |
| I3 | Potential estimates for K: local integrability; ‖K∗ρ‖∞ ≲ ‖ρ‖₁ + ‖ρ‖∞; log-Lipschitz modulus; derivatives of K∗ρ moved onto ρ; Hölder estimate for ∇(K∗ρ) (Gilbarg–Trudinger Lemma 4.4 type); bounded ∇²E; ‖K∗ρ − Kε∗ρ‖∞ ≲ ε²‖∇ρ‖∞ | elementary real analysis with Mathlib radial integration and differentiation under the integral | M |
| I4 | Classical VP theory: characteristics φ_{t,s}, transport f_t = f_s ∘ φ_{s,t}, pushforward of μ_s to μ_t, uniqueness, and eq:bounds (R4.2.1) from the data class | the paper's sketch (L279–295) made precise, using I1–I3 | M |
| I5 | Existence of a global classical solution on ℝ for every datum of the class (non-vacuity of theo:main) | chosen later by `lean-expert` (Pfaffelmoser–Schaeffer–Horst velocity bound for non-compact data, or another route); scheduled last: low mathematical risk, highest cost | M (cost very high) |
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
