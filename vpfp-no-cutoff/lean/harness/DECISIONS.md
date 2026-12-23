# Decisions for Part C (binding; changed only by the orchestrator)

They complete and, where they differ, replace `PLAN.md`.

## Statement

- **C1 (geometry).** `Geometry := whole | torus`. Positions are always in `Pos = ℝ³` (Part A's type). On the torus we use
  lifted paths: `cell = [0,1)³`, initial positions in the cell, `wrap : Pos → Pos` the representative in the cell. For `whole`:
  `cell = univ`, `wrap = id`. Measures on the torus are measures on `Phase` carried by `cell × ℝ³`; test functions are
  `ℤ³`-periodic in `x`; narrow continuity is tested with bounded continuous functions which are periodic in `x`.
  A path starting in the cell has a unique lift, so the laws and total variation distances are those of the paper.
- **C2 (kernel).** `K = -∇g`. For `whole`, `g = εc/|x|` and `K` is explicit. For `torus`, a structure for `g`: periodic, smooth off
  `ℤ³`, `g - εc/|x|` extends smoothly to a neighbourhood of 0, `Δg = 4πεc` off `ℤ³`, mean zero on the cell. These conditions
  determine `g`. Existence of `g` is a separate late lemma.
- **C3 (noise).** `W : Measure C(ℝ≥0, Pos)` with `IsWienerMeasure W`: a probability measure under which the three coordinate
  processes `t ↦ w t i` are independent and `IsBrownianReal`. The noise of `N` particles is `Measure.pi (fun _ : Fin N => W)`, and
  the one-particle law uses the same `W`. Existence of `W` WILL be proved (`Infra/Wiener/`), so the final theorem has no
  hypothesis on the noise.
- **C4 (particles).** Pathwise integral equations (PLAN D2): no stochastic integral in the statement. `lifetime : ℝ≥0∞`.
  The case `lifetime ≤ T` gives the value `†` for ALL paths. Path space `C(Set.Icc 0 T, Phase) ⊕ Unit`.
- **C5 (total variation, entropy).** `MeasureTheory.tvDist` is the `L¹` distance `= sup_{|ψ| ≤ 1}`, the normalisation of the paper.
  Entropy is `klDiv` with values in `ℝ≥0∞`. The entropy hypothesis is `⨆ N, klDiv (μ N) (f_in^{⊗N}) ≠ ⊤`
  (NOT `(⨆ …).toReal < ∞`, which is always true). Every total variation in a conclusion is between probability measures,
  because `tvDist` is 0 by convention when a measure is not finite: prove this for each law in the statement.
- **C6 (limiting equation).** `f : ℝ → Measure Phase`, conditions on `[0,T]` only. Uniqueness is `∀ t ∈ [0,T], f t = f' t`, never
  `∃!` for functions on ℝ. `K ∗ ρ_t` is a Bochner integral, hence 0 by convention where it diverges. So a solution must include:
  a Borel field `E`, bounded on `[0,T] × Pos`, such that for a.e. `t` and `ρ_t`-a.e. `x` the integral converges absolutely and
  equals `E_t(x)`. The weak equation is written with `E`.
- **C7 (one-particle law).** `P` is defined with the canonical field `E_t(x) = ∫ K(x-y) ρ_t(dy)` of the solution `f`; the theorem
  also states that this integral converges absolutely for all `x` and `t ∈ [0,T]`, that it is bounded, and that the pathwise
  equation has a unique solution for every start point and every noise path. Then `P` is not a junk value.
- **C8 (constants).** `∃ T C` after `G c σ sign α M_α Λ`, before `f_in`, `N`, `k`.
- **C9 (forward equation).** `ν N : ℝ → Measure (Config N)`, probabilities on `[0,T]`, narrowly continuous, `ν_0 = μ_N`, weak equation
  tested on `C_c^∞(𝒪)` only (periodic in the torus case). Conclusion: for every `k` with `k(N) = o(N^{8/25})`, `1 ≤ k ≤ N`,
  `∀ ε > 0, ∀ᶠ N, ∀ t ∈ [0,T], tvDist (marg_k ν_t) (f_t^{⊗k}) ≤ ε`. (No supremum of reals: it is 0 by convention if unbounded.)
- **C10.** No conclusion may hold for a trivial reason: for each definition with a default value (`sSup`, `toReal`, Bochner integral,
  `tvDist`, `klDiv`), a sanity lemma shows that the default case does not occur or is the harmful one.

- **C11 (freeze of G0, 2026-12-23).** Corrections made before the freeze: (1) the noise term stood inside the time integral in the two
  velocity equations; (2) `1 ≤ k N` for all `N` contradicted `k N ≤ N` at `N = 0`; (3) part (a) asked for a one-particle path for
  every noise path, which is false if `w 0 ≠ 0`: now `w 0 = 0 →`; (4) in the note, `ζ` is the earliest stop of section 3,
  not `ξ_N`: `OccupationPart` now asserts the existence of a time `ζ ≤ ξ_N` with the two bounds, and the pair distance is
  taken modulo the periods. The definitions and statements of `Setting/` are frozen: changes only by the orchestrator, recorded here.
- **C12 (order of `T` and `C` in the blueprint of ENDGAME, 2026-12-23).** Blueprint change, not a change of a frozen statement. The parts
  `iid_bound_part`, `path_bound_part`, `occupation_part` read now `∃ T_0 > 0, ∀ T ≤ T_0, ∃ C > 0, ∀ f_in, …` (before: one `C` for all
  `T ≤ T_0`). Reason (found by the auditor): the constants of `labels_bound`, `calA_bound`, `comp_block_tv` depend on `T`, since `T` is a
  parameter of `CompSetting`. The frozen `VPFPMainStatement`, `RepulsiveIIDBoundClaim`, `OccupationClaim` ask for `∃ T C` only, so the weaker
  form is enough: `T` is the minimum of the thresholds, then `C` is chosen. The unused `C` of the qualitative parts is dropped. The statements
  are in `Endgame/Statements.lean`.

## Proof

- **P1.** No stochastic integral, no general Itô formula: mesh Dynkin lemmas (PLAN 4.2). The clock factor `exp(-∫W_N)` and the term
  `-W_k g_k` must be KEPT in the inequality for the marginals: only `ν_k ≥ 0` is dropped (the term is used in `eq:test`).
- **P2 (discrete change of measure; replaces Gir2).** For a drift `δ` frozen on the mesh, `δ_m` measurable for the past at `t_m`, put
  `Λ = Σ (δ_m·Δw_m + h|δ_m|²/2)` and `dQ = e^{-Λ} dP`. Prove by induction on `m`, with the Gaussian shift, that `Q` is a
  probability and that under `Q` the pair (initial data, `w + ∫δ`) has the product law. Then `KL(P|Q) = E_P Λ = (h/2) Σ E|δ_m|²`, and data
  processing gives the entropy of the comparison paths. No triangular chain rule, no Brownian bridge factorisation of `klDiv`.
- **P3.** Mesh limit by lower semicontinuity of `klDiv` for weak convergence (Donsker-Varadhan with bounded continuous functions).
- **P4.** After the limit, `E V ≤ KL + log E e^V` holds for every bounded MEASURABLE `V`. So the sharp cut-offs `1_{|x| ≥ D}` and `1_𝒢` of the
  paper are kept. The smooth variants of PLAN 4.4 are withdrawn.
- **P5.** Part A is used by path dependency (as in Part B), not copied: `import CoulombCutoff.…` for the generic modules.
  Nothing in Part A is changed for Part C.

## Order

M0 Wiener measure exists; G0 statements; M1 i.i.d. theorem; M2 entropy case; M3 forward equation; M4 occupation note; M5 torus potential exists.

## 2026-12-23: Remark 3 of `VPFP-rev1.tex`

`harness/blueprint/{REMARK3.md, lean/Remark3.lean}` are approved: the class `IsSmoothProbSolution` (smooth for `0 < t < T`, unit mass, the equation for a.e. `z`, local `L¹` trace, no decay in `v` and no bound assumed) and the conclusions `remark3`, `remark3_forward` say what the Remark and L172-176 say. The library files are `VPFPChaos/Remark3/*.lean`. The four claims of `Challenge.lean` do not change; Remark 3 and `forward_range_part` are further theorems.
