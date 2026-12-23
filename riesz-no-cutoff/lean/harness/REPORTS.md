# Team B reports

## 2026-12-23 — Phases 0–1

- Base: `team-b/main`; package/plan commit `da0d50e2d6cfc0b3ae11d77e6c07521b9d6b7303`.
- Proved: none; Phase 1 only. Empty `RieszChaos` library builds with `lake build` and `lake build --wfail` (4213 jobs).
- Pins: Lean/Mathlib `v4.37.0`; Mathlib revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`; no later `lake update`.
- Planned: all 19 numbered environments, required definitions/displays, strict loss, `eq:maxwell`, concentration implication, and exact-Coulomb extension in `PLAN.md`.
- Open: every mathematical theorem/lemma is unproved; Phase 2 statements and independent audit are next after approval.
- Blocked: none for Gate 1. Four Part A `Infra.Fluct` modules are excluded because their import closure reaches `Short`.
- Statement issues: `eq:three` appears to contain an extra `−E_s(x_i)` (TeX 539); `lem:backward` has a shadowed supremum variable (520).
- Other audits: two Section 3 table cells are valid weaker bounds but not the direct maxima; tensor identity and `I_s` continuity remain proof obligations.
- Checks: all 104 TeX labels occur in the plan; no forbidden token or `sorry` in Lean sources; representative names elaborated on the pinned checkout.
- Deviations adopted: none. `DEVLOG.md` initialised.
- Questions for chief: please confirm the intended repeated-pair term in `eq:three` and the intended time quantifier at TeX 520 during statement review.
- Commit: `da0d50e2d6cfc0b3ae11d77e6c07521b9d6b7303`.

GATE 1 READY da0d50e2d6cfc0b3ae11d77e6c07521b9d6b7303

## 2026-12-23 — Phase 2 foundations, batch 1

- Proved: paper-TV equals the measurable-set supremum, with Hahn-set attainment; all TV lemmas and 35 prelude lemmas use standard axioms only.
- Added: Riesz kernel, regularisation, smooth cutoff, phase/configuration definitions and collision set.
- Checks: independent single-file elaboration, module/root builds with `--wfail`, and `#print axioms` on every declaration.
- Open: all headline statements B01–B19; Profile, particle flow, linearisation and Gaussian layers; Schatten/asymptotics reviews.
- Blocked: none.
- Statement issues: Gate 1 answers applied; `eq:three` and TeX 520 retained exactly, and the four permitted Part A fluctuation modules recorded.
- Questions for chief: none.
- Commit: `682b8abbee4a0bdf1663e6ded14a0add3188a288`.

## 2026-12-23 — Phase 2 foundations, batch 2

- Proved/merged: Vlasov profiles, collision-free particle-flow structure, measures/likelihood, empirical fields/pair statistics, and spectral trace-log.
- Proved supporting results: collisionSet is Lebesgue-null; pushforward joint density; pair-sum integrability; scalar spectral integral and absolute spectral-series summability.
- Open: `exists_rieszParticleFlow`, pair second moment, spectral existence/independence, three Schatten bridges; Gaussian and linearised interfaces remain under review.
- Headline status: B04 statement is being written first; B03/B01 have not yet been drafted.
- Checks: independent elaboration, joint-import collision check, module/root builds, and complete axiom audits on every accepted declaration.
- Statement issues: none new. `m(A)` is a genuine spectral series, not a placeholder; no hidden trace-class or Gaussian existence hypothesis was added.
- Questions for chief: none.
- Commit: `c6a12888fd6ab14d33591b352efb45fc101fbced`.

## 2026-12-23 — Phase 2 B04 statement and audits

- Added: `Main/TheoremOverlap.lean` with exact B04 statement, `overlapError`, and fully proved endpoint/positivity helpers.
- Audits accepted: statement, edge cases, quantifier order, red-team acceptance, module style, TeX fidelity, external provenance, and real-rpow support (8 reports).
- Proved: all support declarations use standard axioms only. `theorem_overlap` remains an intentional Phase-2 `sorry`.
- Open: B03 and B01 statements; Linearised and Gaussian interfaces; B05–B09 thereafter; Gate 2a independent audit.
- Blocked: none.
- Statement issues: none found in B04. The all-`N` form is justified by positivity for `N≥1` and a proved `N=0` case.
- Questions for chief: none.
- Commit: `d713481efd66997fb08ae2fc38af163856771c1f`.

## 2026-12-23 — URGENT smoothness and non-vacuity correction

- Corrected: `ContDiff ℝ ⊤` (analytic) to `ContDiff ℝ (⊤ : ℕ∞)` (smooth) at Prelude.lean:224 and Profile.lean:162,252,262. No bare `ContDiff ℝ ⊤` or `ContMDiff` instances remain.
- Proved: `standardCutoff x = smoothTransition (2 - x)` satisfies `SmoothCutoff`; free transport witnesses `IsVlasovCharacteristicFamily` and `IsVlasovFrame`.
- Non-vacuity: added witnesses for Vlasov solutions, Schwartz/Lipschitz/log-derivative predicates, propagators, centring, Schatten classes, covariance and second-chaos integrability. Axiom audit passed for all of them.
- Open: `exists_baseProfile` and `exists_strongProfile` (the local-time example of TeX 122–126), explicitly permitted as Phase-2 `sorry` nodes.
- Blocked: none. `theorem_overlap` and `IsRieszParticleFlow` were accepted by the chief.
- Statement issues: D1 in `DEVLOG.md` records the correction. The eight earlier audits missed it; the new check constructs an element of every hypothesis structure and tests N = 0/1 where relevant.
- Questions for chief: none.
- Commit: `3cc863cde500b763b6479515d5a8d818a89afcfa`.

## 2026-12-23 — Phase 2 B03/B01 statements and Gaussian covariance layer

- Added since the last report: centred `L²₀`, Gaussian coordinate laws, isonormal processes, second Gaussian chaos, the B03 joint-process statement, and the B01 covariance/headline layer.
- Added B03 in `Main/TheoremProcess`: finite lists of admissible time-dependent tests, packaged linearised data, genuine continuous path-valued empirical/likelihood variables, a continuous limiting Gaussian modification, joint convergence in distribution, and the uniform-in-probability residual.
- Added B01 in `Main/Covariance` and `Main/TheoremMain`: restriction of `Sigma_t = U_tU_t^*` to `L²₀`, the scaled covariance, Gaussian coordinate TV distance, the literal supremum over `t ∈ [0,T]` and `1 ≤ k ≤ N`, the fixed-time `k = o(N)` dichotomy, and mutual contiguity for arbitrary time sequences and measurable events.
- Proved support: average preservation of `Sigma_t`, Gaussian-law specification, and the empty `N = 0` uniform supremum. The latter inherits `sorryAx` through the covariance definition; it is not counted as an independent standard-axiom result.
- Open: four B03 nodes (`exists_linearisedData`, path continuity, continuous limiting modification, `theorem_process`); four covariance nodes (basis existence, covariance positivity, Hilbert–Schmidt defect, strict loss); and the three substantive B01 convergence/contiguity nodes. All remain explicit Phase-2 `sorry` declarations.
- Checks: independent elaboration of the new modules, full `lake build RieszChaos` (6839 jobs), and `#print axioms` on the new support and headline declarations. The root builds successfully; all open nodes are visible as `sorryAx` in the audit.
- Statement corrections made before export: countable `ℕ`-indexed basis existence is stated under `BaseProfile`, not for an arbitrary finite measure (which could give zero- or finite-dimensional/nonseparable `L²₀`); strict loss uses `(0,T]`, including `T`; the Hilbert–Schmidt and strict-loss assertions carry the profile hypotheses of `theo:main`.
- Non-vacuity/encoding: `ProcessTest` has its zero witness; the Gaussian basis is chosen only in the paper's positive-density setting; `N = 0` is the empty real supremum; `k = o(N)` is `Asymptotics.IsLittleO`; contiguity events are measurable and probabilities use `Measure.real`.
- Blocked: none. Next: B05–B09, followed by the remaining B02/B10–B19 statements and the Gate-2a independent audit.
- Statement issues: none unresolved. No additional paper-proved assertion was made a headline hypothesis.
- Questions for chief: none.
- Commits: B03 `650ccb6b36fff1b6e3ed2d6a442e1def6a4a2ce9`; covariance `adba151df4342fbcdb75bb223f280ec15c606727`; B01 `d0384e0c13ed1c2bc0ae559590987e384b468a35`; root export `f84aae82d7e2b04dcf7b59506758f887293362f8`.

## 2026-12-23 — Phase 2 B05–B09 statements

- Added B05 in `Estimates/Micro`: particle transport, configuration norms and regularity, all three correction claims, polynomial-growth symbols, and the extensional `[0,s+N^{-2ω}]` locality property.
- Added B06 in `Estimates/Schatten`: uniform `S₄` generator bounds, both `O(t²)` HS remainders, and explicit `J_t` interval-integrability. Added propagator-only linearised data without the spectral HS field, which would be invalid at `α = 2`.
- Added B07 in `Estimates/Backward`: regularised backward data, operator equation, proved terminal condition, kernel integrability, trace-log identity, exact residual transport identity, and the uniform terminal-supremum estimate.
- Added B08 in `Estimates/Mid`: actual shell kernels, all power-scale and `eq:mid0`–`eq:mid3` relations as separate fields, explicit `H`, and uniform-in-time correction bounds.
- Added B09 in `Estimates/Sign`: predicted paths, the exact force and switch ellipsoid, disjoint pair/triple blocks, uniform multiplier bounds, and the offset-uniform `eq:sign` estimate.
- Proved support: zero correction witnesses, polynomial-bound conversions, backward terminal and residual identities, exact power-scale and empty-block witnesses. These support declarations audit with standard axioms only.
- Open: 13 explicit Phase-2 nodes across B05–B09, including the scale-table and predicted-path construction witnesses. No proof holes are hidden in definitions or headline hypotheses.
- Trust/encoding: uniform suprema and the micro `limsup` use `ℝ≥0∞`; first norms of terminal suprema use lintegrals; multiplier constants are uniform in `N`; correction regularity and integrability are conclusions. This avoids real-`sSup`, junk-integral and per-`N`-constant weakenings found during self-review.
- Checks: each new module elaborated independently through the existing root cache, full `lake build RieszChaos` now succeeds (6849 jobs), and focused axiom audits distinguish standard-axiom support results from `sorryAx` theorem nodes. A fresh worktree build attempted a full Mathlib rebuild and was stopped at the 300 s limit; it was not repeated.
- Statement issues: none unresolved. In particular, B06 does not reuse the spectral `LinearisedData` at Coulomb, and B09 does not allow multiplier constants to vary with `N`.
- Blocked: none. Next: B10–B19 and the remaining required unnumbered claims, then the independent Gate-2a audit.
- Questions for chief: none.
- Commits: B05 `3fdb3c9`; B06 `8e07ff8` plus `2bef33c`; B07 `a253428`; B08 `d35788b`; B09 `bcc83e6`; root export `252dedc`.

## 2026-12-23 — Phase 2 B10/B11

- Proved B10 fully in `Estimates/LimitsRemark`: the intermediate subcritical and Coulomb inequalities, `d > 2/31`, `α < 60/31`, and `ω > 3/64`. Both declarations use standard axioms only and have no `sorry`.
- Added B11 in `Variants/ZeroDensity`: `FlatProfile` with `eq:flat`, zero-set score convention, subcritical `eq:TV`, mutual contiguity, empirical-only process convergence and residual, and Coulomb `eq:overlap` as a separate case.
- The likelihood process and strict positivity of the limiting distance are not asserted. Empirical paths and continuous Gaussian modifications are separate from likelihood paths, so no hidden regularity at zeros was introduced.
- Changed `velocityScore` globally to return zero when `f_s(z)=0`; proved its zero and nonzero formulas. Positive-profile behaviour is unchanged and the full library rebuild passed.
- Proved support: flat initial and product probability laws, zero/nonzero score formulas, and the B10 arithmetic. These audit with standard axioms only.
- Open: nine B11 Phase-2 nodes (flat examples, flat linearised data and centred basis, TV, contiguity, empirical continuity/modification/convergence, and overlap). The packaged corollaries have no direct proof holes beyond these nodes.
- Checks: independent elaboration, full `lake build RieszChaos` (6853 jobs), and focused axiom audits. No unresolved statement issue was found in the self-review; independent Gate-2 audit remains pending.
- Blocked: none. Next: B12 path loss, separating both reference laws and the finite/infinite-`λ` cases.
- Questions for chief: none.
- Commits: B10 `e867407`; B11 `4ea4195`; root exports `2a0e5c1` and `7453262`.
