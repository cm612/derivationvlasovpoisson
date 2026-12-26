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

## 2026-12-23 — Main merged; order-by-order compliance and open-node audit

`main` is merged into `team-b/main` by `a57d4538378ded33d9ed221f5ec8da75dd2871de` (including `0f95fa6`). `ORDERS.md` has been read from beginning to end after that merge. Status below means `done` only for the specifically identified implementation, not for an unproved Phase-2 theorem. No B12–B19 statement work has been started.

### Initial orders

- done — Phase 0 and Phase 1 (`da0d50e2d6cfc0b3ae11d77e6c07521b9d6b7303`).
- done — Part A imports are limited to the permitted setting/infrastructure; no direct `CoulombCutoff.Short` or `CoulombCutoff.Long` import occurs (`a49eef21649881f6e93539e6f6680df62c8b0cca`, checked again after `a57d453`).

### Gate 1 answers and further orders

- open — Finish all B01–B19 statements, the unnumbered claims and independent `AUDIT.md`; statement files exist for B01 and B03–B11, several are not accepted, and B02/B12–B19 remain unwritten.
- done — SI-1: the TeX `eq:three` is retained and the old “likely typo” wording is removed (`a49eef21649881f6e93539e6f6680df62c8b0cca`).
- done — SI-2: the outer `s` and inner terminal `t` suprema are distinct in `backwardErrorSupremum` (`a2534285fbf123c85f5496c9c88c6565fc0eb811`); the separate B07 representative issue remains open below.
- done — SI-3: three separate micro theorems, explicit time/configuration corrections, regularity conclusions, and `limsup_N` before `R↓0` (`3fdb3c91cd1a1787566f589865528cf607fcbfdd`); later B05 corrections remain open below.
- done — SI-4: `MidScaleData` has separate relation fields and explicit `H` (`d35788b266425d943347e8969da67be2d50ef3c5`); shell-uniformity and explicit-table orders remain open below.
- open — SI-5: finite- and infinite-`λ` path-loss theorems, without `EReal` arithmetic, have not been written.
- open — SI-6: the three `theo:fixed` statements with constants and time set chosen before the datum have not been written.
- open — SI-7: regularised Section 8 and exact-Coulomb `σ<1/6` statements have not been written.
- open — SI-8: external Gaussian, multiple-Wiener and local-approximation obligations remain explicit unproved nodes; they must not become headline hypotheses.
- open — SI-9: the table imprecision is logged in `PLAN.md`, but the required exact values have not been proved.
- open — SI-10: the field and characteristic derivative bounds must still be derived from uniform Schwartz regularity, without new hypotheses.
- done — Further 1: no direct `Short` or `Long` result is imported (`a49eef21649881f6e93539e6f6680df62c8b0cca`).
- done — Further 2: `tvDistPaper_eq_iSup_measurableSet` and attainment are proved (`fc35f06443651afd37ff196ab39007cf2e295396`).
- done — Further 3: `IsRieszParticleFlow` and separate `exists_rieszParticleFlow` are present (`8564fa7cdb1bafaf234f1f183b84ce639475a856`); the existence proof remains an intentional open node.
- open — Further 4: the no-paper-proved-hypothesis rule is violated by `LinearisedData.spectral` and by underspecified chosen prediction data; these must be repaired before Gate 2.
- done — Further 5: statement order was followed through B11, and no B12 statement work was started (`a57d4538378ded33d9ed221f5ec8da75dd2871de`).
- open — Further 6: the independent TeX-vs-Lean-statement audit in `AUDIT.md` has not been completed.

### Early smoothness review

- done — Correct smooth exponent and removal of bare analytic `ContDiff ℝ ⊤` (`3cc863cde500b763b6479515d5a8d818a89afcfa`).
- open — Every hypothesis structure still needs a valid non-vacuity witness: the profile ranges are too broad, `PredictionData` is trivially inhabited by non-paper paths, and several newer witnesses remain unproved.
- open — The systematic `N=0`/`N=1` audit is incomplete for the newer scale, correction, sign and zero-density statements.
- done — The correction was reported and B03/B01 were subsequently written (`e06da69ad97e790a5153df1ed60cbbbae5549ede`, `c13c371240ed3b34650a4a0fcc916540db9e3b08`).

### Smoothness-correction review (six orders)

- done — 1a: `exists_baseProfile`, `exists_strongProfile` and `exists_flatProfile` are restricted to `1 < α ≤ 2`; the base example is derived from the strong one, and D2 is recorded in `DEVLOG.md` (`d6343cbee7b0eb804b120704dd3c10b9c4c2f49a`).
- open — 1b: the strong profile existence example itself remains an unproved node.
- open — 2: state `exists_isLinearisedPropagator` on an interval with `ContinuousOn`, and add norm-continuity of `T_t` on `[0,T+1]`.
- open — 3: replace the adjoint hypothesis by the two Schur bounds; keep the HS version separately, and re-audit `T_t`, `b_s`, `J_t` for invalid HS assumptions.
- done — 4, B01: the covariance is on `centredL2`, and `CountableCentredBasis` includes orthonormality and density, accepted by the reviewer (`adba151df4342fbcdb75bb223f280ec15c606727`, `d0384e0c13ed1c2bc0ae559590987e384b468a35`).
- done — 4, B03 docstring: it explicitly says that full `L²` is used because `A_t` kills constants and `U_t^*φ_t` is centred (`c155b74`); the other B03 corrections remain open.
- open — 4, B05: the required centred-Hilbert-space propagator interface has not been supplied.
- open — 5: B01, B03, B06 and B11 must quantify over all data satisfying their interfaces; uniqueness of `U` by Gronwall is not proved.
- open — 6: the generic spectral and second-chaos nodes have not been delegated to proof agents or proved.

### B03/B01 review

- done — Merge the earlier review before further work (`a57d4538378ded33d9ed221f5ec8da75dd2871de`).
- open — B03.1: `continuous_processJointPath` needs `BaseProfile`, `IsRieszParticleFlow`, and `IsCollisionFree Z`; the path needs a default only on the null collision set.
- open — B03.2: the residual needs a jointly continuous bounded representative `ψ t =ᵐ U_t^*φ_t` for each `t`, plus the separate existence node.
- open — B03.3: `exists_continuousLimitModel` needs the theorem's full profile and exponent hypotheses.
- open — B03.4 and global order 5: remove `spectral` from `LinearisedData`, pass resolutions separately, add the HS/positivity existence node, and quantify over every `D`, `W`, basis and limit model.
- done — B03.5: added `contDiff_time_deriv : ContDiff ℝ 1 (timeDerivOn T toFun t)` for every admissible process test (`4550ca8511ab5131ce4ed81c09284674f5613ec2`).
- done — Every current file containing `sorry` has been re-read for missing hypotheses and underspecified chosen objects; the result is the per-file audit below. Corrections themselves remain open as listed.
- open — Delegate or prove `exists_hasSpectralResolution`, `spectralLogMass_eq_of_resolution`, `exists_secondChaosLimit`, `isSecondChaosLimit_eq_ae_of_resolution`, and `exists_countableCentredBasis`.

### B05–B09 review

- done — The residuals, `ℝ≥0∞` suprema and integrability conditions were checked in the review; the scale formulas and backward operator equation require no algebraic correction.
- open — B09.1: replace `PredictionData`/`Classical.choice` by the explicit `Q_l` curl, independent characteristics, explicit integral update, recursive background updates and tested-particle updates; prove initial value, measurability and omission. Independent audit also proved that the current `PredictionData` is contradictory at `N=1` (`left_omission` forces two distinct initial configurations to coincide), and that no family with `r>0` can be defined at `N=0`; both Lean probes elaborated successfully.
- open — B09.2a: state `lemma_sign` with an `n₀` threshold and all `n ≥ n₀`.
- done — B09.2b: documented that applications of the switch estimate must first cut off velocities (`4550ca8511ab5131ce4ed81c09284674f5613ec2`).
- done — B08.1: added `sc.d ≤ 2 - α` to `lemma_mid` (`9afecbdef662bc2e02968caa926d571170e28b02`).
- open — B08.2: make the scale parameter range over a compact shell-exponent interval, with one uniform margin and constants, and `σ`, `C_η`, `N₀` independent of that parameter.
- open — B08.3: prove the relations for the explicit `eq:scales`/`eq:midtable` rows and affine interpolants, not merely `Nonempty MidScaleData`.
- open — B07: require a jointly continuous phase-`C¹` `Pkernel` with bounded derivatives, differentiability in `s`, symmetry and separate centring; quantify over all such data.
- open — B05.1: locality must give equality only for `r ∈ [0,s]`, plus equality of transport residuals on collision-free configurations.
- open — B05.2: require the symbol and its phase derivatives to be jointly continuous on `[0,T+1] × Phase`.
- done — B05.3: weakened the subcritical correction regularity from joint `C^∞` to `ContDiffOn ℝ 1` (`4550ca8511ab5131ce4ed81c09284674f5613ec2`).
- done — B05.4: documented the time cutoff after `T` for lags leaving the profile interval (`4550ca8511ab5131ce4ed81c09284674f5613ec2`).
- open — B06/global order 5: `lemma_schatten` must quantify over every `D : LinearisedPropagatorData α T f`, rather than use `chosenLinearisedPropagatorData`.
- open — Delegate or prove the explicit B08 scale table and the explicit B09 prediction lemmas.

### B10/B11 review

- done — B10 is accepted with its exact hypotheses and conclusions (`e86740748939b7e78165ff100a1b4e3fdc3f5217`).
- open — B11.1: repair `continuous_zeroEmpiricalPath` with flow and collision-free hypotheses and a null-set default, using ONE common field-component lemma shared with B03; pass `hS` through the path and conclusion.
- done — B11.2: restricted `exists_flatProfile` to `α ≤ 2` (`d6343cbee7b0eb804b120704dd3c10b9c4c2f49a`).
- open — B11.3: quantify `corollary_zero_*` over all linearised data, centred bases and continuous modifications.
- open — B11.4: prove each `zeroTVError ≤ 1` and `BddAbove`, or replace `zeroTVSupremum` by an `ℝ≥0∞` supremum.
- done — Stopped before B12: no B12–B19 statement file or commit was produced after this order (`a57d4538378ded33d9ed221f5ec8da75dd2871de`).

### Per-file open-node audit

Each row covers every current file containing `sorry` (52 nodes in total). “Open” is the required action, not a new statement acceptance judgment.

- open — `Setting/Profile` (1): the strong profile existence proof remains; the base example is now derived from it, and both ranges are `α≤2` (`d6343cb`).
- open — `Setting/ParticleFlow` (1): global flow existence; interface and collision-nullity support are accepted.
- open — `Setting/Empirical` (1): pair second-moment identity; boundedness, measurability, symmetry and separate centring are present.
- open — `Infra/Schatten` (3): basis independence and the two integral-operator bridges; the adjoint bridge needs the Schur formulation before use.
- open — `Infra/TraceLog` (2): spectral-resolution existence and resolution independence, both available for generic proof agents.
- open — `Infra/SecondChaos` (2): second-chaos limit existence and almost-every uniqueness, both available for generic proof agents.
- open — `Setting/Linearised` (9): interval propagator existence/continuity, Schur adjoint, centring and frame/operator existence; chosen propagator data must not replace universal quantification.
- open — `Main/TheoremOverlap` (1): accepted statement; proof remains for Phase 3.
- open — `Main/TheoremProcess` (4): B03 corrections 1–5 above; no currently open B03 declaration is accepted.
- open — `Main/Covariance` (4): basis existence, covariance positivity, HS defect and strict loss; B01's statement is accepted subject to universal data quantification.
- open — `Main/TheoremMain` (3): TV formula, dichotomy and contiguity are accepted statements subject to universal data quantification; proofs remain.
- open — `Estimates/Micro` (3): all three theorem statements need the B05 corrections above before proof.
- open — `Estimates/Schatten` (1): accepted statement except universal `D`; the underlying propagator existence node is in `Setting/Linearised`.
- open — `Estimates/Backward` (4): backward data existence and all three analytic nodes require the concrete `Pkernel` regularity and universal data quantification.
- open — `Estimates/Mid` (2): explicit scale-table arithmetic and `lemma_mid` require the exponent bound and compact-shell-uniform formulation.
- open — `Estimates/Sign` (2): explicit prediction construction and the `n≥n₀` sign estimate; the current chosen-data statement is not accepted. Independently verified additional defects: `PredictionData` is contradictory at `N=1`, and a block family with `r>0` is uninhabited at `N=0`.
- open — `Variants/ZeroDensity` (9): all B11 corrections above; the accepted pieces are only `FlatProfile`, likelihood separation and `velocityScore`.
- done — `Estimates/LimitsRemark` (0): both B10 proofs are accepted and use standard axioms only.

No new statement batch will be submitted before the open review corrections are addressed and this checklist is pushed.
- done — `ORDERS.md` was read from the beginning after merging `main`, and every numbered order has been answered above with `done` plus a commit or `open`; the completed checklist is recorded in `a55b5d5221ad18373399943f21995239667922e1`.

### Independent DeepSeek audit addendum

- The two-member audit `smy0ehgst` was instructed to perform read-only compliance and constructive checks, with no production edits and no B12 work.
- `m2` exhausted its step budget without a solution; it was not stopped by the coordinator. Its `probe_sign.lean` was checked locally with `lake env lean ../../.ultramath/smy0ehgst/m2/probe_sign.lean` and elaborated: there is no `SignBlock 0` or `SignBlock 1`, and no `(N : ℕ) → Fin r → SignBlock N` family for `r>0`.
- `m1`'s `check_sign.lean` was checked locally with `lake env lean ../../.ultramath/smy0ehgst/m1/check_sign.lean` and elaborated: `PredictionData.initial` and `left_omission` imply `False` at `N=1`. This independently confirms that the B09 data structure and all-`N` block quantification require correction, beyond the review's explicit-recursion order.
- done — The additional B09 findings are incorporated above; they remain `open` for correction. Both audit directions subsequently exhausted their step budgets without formal submissions (`smy0ehgst` is `exhausted`); neither member was stopped by the coordinator, and no solution was accepted.

### Review corrections integrated

- done — Merged `d6343cb` (profile ranges and D2), `9afecbd` (B08.1), and `4550ca8` (B03.5, B05.3–4 and B09.2b) into `team-b/main`; the corresponding entries above are marked done individually.
- done — After those merges, `lake build RieszChaos` succeeded again (6853 jobs). The only warnings are the remaining intentional Phase-2 `sorry` declarations, now 52 direct nodes.
- open — All other corrections retain their previous status; no B12–B19 work was started.

## 2026-12-23 — R1 common interfaces

- done — Profile existence is restricted to `1 < α ≤ 2`, base derives from strong, and D2 is recorded (`d6343cb`).
- done — Propagator existence is interval-based with `ContinuousOn`; `continuousOn_pulledBackOperator` records norm continuity on `[0,T+1]`. Adjoints use `IsSchurKernel`; the HS form is separate (`be1303a`).
- done — `IsLinearisedPropagator.unique` is proved, not assumed: differentiating both Picard integrals and Gronwall gives equality on ordered intervals, and inverses give both time orders. Its axiom audit is exactly `[propext, Classical.choice, Quot.sound]` (`be1303a`).
- done — `LinearisedData` has no spectral field. `A_t_hilbertSchmidt_selfAdjoint_positive` is the single HS/self-adjoint/positivity node; resolutions are separate inputs derived by `exists_A_t_spectralResolution`.
- done — B01/B03/B06/B07/B09/B11 now quantify over all data, bases, isonormal processes, resolutions and continuous models. Only `Infra/TraceLog` and the isonormal package retain `Classical.choice`.
- Checks: full `lake build RieszChaos` succeeds (6861 jobs). The R1 dependency overlay also passes. There are 55 remaining direct `sorry` nodes; no R2 work was started.
- open — R2 process/zero-density repairs and the independent lemmas assigned to free provers.
- R1 commit: `be1303a`. STOP 1 for review.

## 2026-12-23 — R1-fix 1: finite Schur bounds

- done — `IsSchurKernel.row` and `.column` now use `C : ℝ≥0`, so `C = ⊤` no longer trivialises the structure (`c077a7c`).
- done — Added a compiled non-example: the constant-one kernel under `Measure.count` does not satisfy `IsSchurKernel`, since its row lintegral is `⊤`.
- Search report: only the two Schur fields used the `∃ C : ℝ≥0∞` pattern. No other real-integral bound lacking an integrability hypothesis was found; remaining real constants occur in pointwise or asymptotic bounds.
- Check: `lake build RieszChaos.Setting.Linearised` succeeds (6280 jobs). R1-fix 2–4 follow next; R2 has not been started.

## 2026-12-23 — R2 process and zero densities

- done — Merged `main` through `d363ef4`; no B12–B19 work was started.
- done — R1-fix 2: `isCovarianceOperator_scaledSigma`, `mainTVError_le_one`, `mainTVSupremum_zero`, `mainTVSupremum_bddAbove`, `zeroTVError_le_one` and `zeroTVSupremum_bddAbove` are PROVED, including `N=0`; covariance positivity is the convex combination of `I` and `UU*`.
- done — R1-fix 3: propagator data now carry fixed-frame centring and finite Schur bounds; `LinearisedData.ofPropagatorData`, `fixesConstants_and_adjoint`, `fixesConstants_of_killsConstants` and `preservesAverage_of_killsAverage` are PROVED. `exists_linearisedData` has no separate `sorry`, only the existing propagator-existence dependency.
- done — R1-fix 4: `PredictionData` and `exists_predictionData` are marked “to be replaced in R4”; neither is used.
- done — B03.1/B11.1: `measurableSet_collisionSet`, `initialProductLaw_collisionSet_eq_zero`, `continuousOn_processFieldAt`, `continuous_processFieldComponent`, `processFieldPath_eq_of_collisionFree` and `processFieldPath_of_mem_collisionSet` are PROVED; both empirical paths share the null-collision default.
- done — B03.2: `AdjointRepresentative` supplies joint continuity, boundedness and a.e. equality; `processResidualValue` and both residual statements use it. `exists_adjointRepresentative` remains OPEN with the full profile hypotheses.
- done — B03.3/.5: forward and backward joint `C¹` characteristic fields compile with free-transport witnesses; `continuousOn_processLambdaAt`, `continuous_processJointPath`, `processJointPath_eq_of_collisionFree` and `processJointPath_of_mem_collisionSet` are PROVED. `exists_continuousLimitModel` and `theorem_process` remain OPEN.
- done — B11.3: all zero-density wrappers quantify over arbitrary `D`, `B`, `W`, `L` and `ψ`; their component corollaries remain OPEN, not claimed as proved.
- PROVED declarations above have axiom output exactly `[propext, Classical.choice, Quot.sound]`; packaged corollaries retain `sorryAx` only through their listed OPEN components.
- Checks: full R2 `lake build RieszChaos` succeeded (6865 jobs); focused audits covered 30 declarations. Remaining work is R3, R4, then the independent R5/N=0/N=1 audit and Gate 2a.
- R2 code commit: `5dc515d3783683816599ca71139b9758977bdcfe`.

## 2026-12-23 — R3 estimates and generic proof closures

- done — Merged `main` through `3630135`, including the R2 acceptance and its two additions; no B12–B19 work was started.
- done — B05.1–.4: symbols and every phase derivative are jointly continuous on `[0,T+1] × Phase`; locality is now equality for `r ∈ [0,s]` plus collision-free residual equality. The `C¹` and post-`T` cutoff formulations are retained; `exists_uniformPolynomialSymbolBounds` is PROVED.
- done — B07: `RegularisedBackwardData.Pkernel` is jointly continuous, phase-`C¹`, bounded with bounded phase derivatives, differentiable in `s`, symmetric and separately centred; `backward_particle_identity` and `backward_terminal` are PROVED. B06 remains universally quantified over propagator data.
- done — B08.1–.2: `lemma_mid` now takes compact shell families with `d ≤ 2-α`, common `σ`, and constants/thresholds ordered as `eventually N, ∀ z ∈ K`; `UniformShellTimeStarBound` makes the independence explicit.
- done — B08.3: exact affine `eq:scales`/`eq:midtable` rows, `midScaleDataSubcritical`, `midScaleDataCoulomb`, `exists_midScaleData`, both `shellMidScaleData` witnesses and all 16 uniform-threshold bounds are PROVED by endpoint rational arithmetic.
- done — Generic closures: `exists_hasSpectralResolution`, `spectralLogMass_eq_of_resolution`, `exists_secondChaosLimit`, `isSecondChaosLimit_eq_ae_of_resolution`, `secondMoment_pairKernelAverage`, `hsNormSqAlong_eq_of_basis` and `exists_countableCentredBasis` are PROVED.
- done — Added `exists_adjointRepresentative_flat` with the exact flat-profile corollary hypotheses; it is OPEN, as are the analytic micro, backward and `lemma_mid` estimates. The R5 audit will include the required headline object/existence-node table.
- Axiom audit: every declaration marked PROVED above prints exactly `[propext, Classical.choice, Quot.sound]`; `lemma_mid` and `exists_adjointRepresentative_flat` retain explicit `sorryAx` and are not claimed as proved.
- Checks: full `lake build RieszChaos` succeeded (6871 jobs); focused audit covered 46 declarations. There are 45 direct open nodes after the eight closures and the one new flat-profile existence node.
- R3 code commit: `bf0812433739e6de3bbe5e08f142a0ba26f8f964`.

## 2026-12-23 — R4 explicit prediction

- done — Merged `main` through `9985319`; no B12–B19 work was started and no production `PredictionData` remains.
- done — Defined `smoothExtend`, `crossPos`, `curlSecond`, `predictionQField` and `predictionQ` with the exact `eq:curl` radius `B_l(W)`; continuity and measurability are PROVED.
- done — Defined `IndependentVlasovFlow`, `independentPath`, explicit double-integral updates, `backgroundPath` (`b` except last `b'`), `testedPath` and `predictedPath`, matching TeX 1305–1326 without choice.
- done — `backgroundPath_zero`, `testedPath_zero`, `predictedPath_initial`, all path-measurability lemmas, `backgroundPath_eq_of_agree`, `testedPath_eq_of_agree` and both omission lemmas are PROVED.
- done — `exists_signBlocksFamily`, `exists_signBlocksTriplesFamily`, `eventually_exists_signBlocksFamily`, `eventually_signBlocksAt_nonempty` and `exists_signBlocksAt` prove fixed-count inhabitance for large `N`.
- done — `lemma_sign` is stated with `n₀ ≥ 3`, update count `n ≥ n₀`, block families indexed by `N ≥ n₀`, explicit integrability and the `eq:sign` bound; its analytic proof remains OPEN.
- done — Added `exists_independentVlasovFlow` under the headline's strong-profile hypotheses; it remains OPEN, while `exists_independentVlasovFlow_zero` proves non-vacuity at the zero profile.
- done — `harness/blueprint/SignCounterexamples.lean` compiles: the obsolete `N=1` contradiction, empty `SignBlock 0/1`, impossible all-`N` family, and positive regression checks are all retained outside the library.
- Audit: 60 structural declarations print exactly `[propext, Classical.choice, Quot.sound]`; only `lemma_sign` and `exists_independentVlasovFlow` print `sorryAx` and are OPEN. No raised heartbeats or forbidden declarations.
- Checks: full `lake build RieszChaos` succeeded (6875 jobs), and the counterexample file elaborated independently. There are 45 direct open nodes after removing the obsolete existence node and adding flow existence.
- R4 code commit: `882766d2b25d156d579a81582536bc5ec6939017`.

## 2026-12-23 — R5 review fixes and Gate 2a audit

- done — Merged `main` through `ffcf66f`; the last two orders were read and R3-fix 1–2/R4-fix 1–2 were applied before the audit. No B12–B19 work was started.
- done — R3-fix 1: `lemma_mid` correction smallness is now `∃ η > 0, UniformLittlePowerWith K η B 1`, independent of `z` and not forced to equal `scData.delta`.
- done — R3-fix 2: `ShellMidScaleData.uniform_power_lower` gives one `C` and `eventually N, ∀ z∈K` for all seven lengths; both explicit tables prove it with `C=1`.
- done — R4-fix 1–2: `lemma_sign` is at fixed `N`, with separate `n₀≥3` and `N₁`, integrability only after `N₁`, and `C,N₁` chosen after `KΘ,NΘ` but before blocks/time/offsets. The early-`N` exponential multiplier counterexample compiles.
- done — Added B02 `remark_timeShift` and shifted laws/covariance. `remark_gaussianWellDefined`, shifted covariance positivity, TV bounds and `timeShiftGapTVSupremum_bddAbove` are PROVED; uniform necessity uses the full gap-domain supremum. Four analytic B02 nodes remain OPEN.
- done — `harness/AUDIT.md` contains all B01–B11 TeX/Lean maps, differences, object/existence-node/hypotheses tables, per-file `N=0/N=1` checks, both ordered pattern searches and remaining obligations.
- Integral scan: 1714 declarations, 3 hits (`integral_sq_sub_one`, `integralUpdate`, `integralUpdate.eq_1`), all checked safe; no direct `Short`/`Long` imports and no statement edit required.
- Checks: full `lake build RieszChaos` succeeded (6875 jobs); focused B02/R3/R4-fix support audits are exactly `[propext, Classical.choice, Quot.sound]`. There are 49 intentional direct open nodes.
- OPEN — The fresh final independent audit is incomplete: its probes are preserved, but the final report was stopped when Ultramath was disabled. `AUDIT.md` states this explicitly and must be reviewed by a fresh auditor before Gate 2a approval.
- R5 code/audit commit: `46a976cfbfa66675cbe9c7c88deb6ccd46ab8d3f`. STOP at Gate 2a.

## 2026-12-24 — R5-fix 1

- done — `remark_timeShift_necessity_uniform` and the last clause of `remark_timeShift` now quantify over every sequence `s,t : ℕ → ℝ` in `[0,T]` with `δ ≤ t_N-s_N`; convergence of the shifted marginal TV distance implies `k=o(N)`. Constant sequences recover a fixed pair and `δ>T` is contradictory.
- done — Deleted `processTimeGap`, `timeShiftGapTVSupremum` and its boundedness lemma; updated `AUDIT.md`. The one-time supremum/hypothesis search found no other statement requiring a change.
- Checks: full `lake build RieszChaos` succeeded (6875 jobs), with only the declared open-node warnings. The four B02 analytic nodes remain intentionally open; no B12 work is included in this fix-only commit.
- READY FOR MERGE

## 2026-12-24 — B13 `lem:tubes`

- done — Added `Loss/Tubes.lean`: finite-`C²` profile, `m₀≥2`, nonempty time window, measured `L²(f₀)` centred orthonormal tests, all three `D_t`, and uniform constants (`6cfacd451a21e666f5f60b2e1089679b7a98cd7c`).
- done — Added shared `Setting/PathLossProfile.lean`, explicit bump/grid and Gram/orthonormalisation/Schatten support; B13s `tubeCbNorm` is `ℝ≥0∞`, avoiding real-`sSup` junk and the older support name collision.
- Checks — Full `lake build RieszChaos`: 8109 jobs. Combined-import audit of 102 declarations: only `lemma_tubes` (direct OPEN) and `tube_three_choices_lower` (conditional on open B06) use `sorryAx`; every other declaration has exactly the standard axioms.
- Integral scan — 2069 declarations, the same 3 previously cleared hits and no new hit; no forbidden declarations or direct `Short`/`Long` import.
- OPEN — The encounter lower bound in `lemma_tubes`; the separate `tube_three_choices_lower_of_hs` absorption proof is complete with standard axioms.

## 2026-12-24 — B14 `theo:fixed`

- done — Added `Information/Fixed.lean`: finite-`C^M` and smooth data, both `Q_t` choices, explicit normalised heavy-tail `W`, exact `L_N`, and `N₀≥2`, `T,c,C` and prescribed-time/dyadic quantifier order (`55f2fe4514685face878b3326809037e667bfcf1`).
- done — `FixedDataLaw.event_measurable` certifies the datum-event maps; `fixedAveragedEventProbability_eq_integral` proves the average is the genuine Bochner expectation.
- PROVED — `theorem_fixed_dyadic` by Markov and dyadic Borel–Cantelli with `c'=c/2`; its axioms are exactly the standard three. `fixedW_integral_one` is proved by a 6D layer-cake computation; no finite-second-moment assumption is made.
- Checks — Full `lake build RieszChaos`: 18517 jobs. Combined audit of 151 B14/concentration declarations: only four intended OPEN nodes use `sorryAx`; all completed proofs have standard axioms.
- Integral scan — 2333 declarations, the same 3 previously cleared hits and no new hit; no forbidden declarations or direct `Short`/`Long` import.
- OPEN — `theorem_fixed_finite`, `theorem_fixed_distribution`, `fixedEventProbability_le_exp_mul_affinity`, and `theorem_fixed_affinity_modulus`.

## 2026-12-24 — B12 `theo:pathloss`

- done — Added `Loss/PathLoss.lean` and `Loss/PathLossExtended.lean`: both reference laws, `N≥2`, `t>0`, finite/infinite `λ` with literal value 1 at `⊤`, explicit RN ratios, path law and paper TV (`3fcd553709f434f34b0a7ff85f3a19b239ee2eed`).
- done — Proved `V_N`/path-maximum measurability and measurable event sets from the finite-`C²` profile and particle flow, plus `pathVN_le_pathLogMaximum`; collision-set defaults are confined to the proved null set.
- done — Added exact open `eq:field` and separated `p=3/2` interfaces with `m⁴N^{-1/6}(log N)^{2/3}` and mixture-density hypotheses; mass conservation is the separate open `pathLoss_integral_one` node.
- Checks — Full `lake build RieszChaos`: 18521 jobs. Combined audit of 149 B12/extended declarations: exactly six open analytic nodes and six documented consequences use `sorryAx`; every other declaration has standard axioms.
- Integral scan — 2545 declarations, the same 3 previously cleared hits and no new hit; no forbidden declarations or direct `Short`/`Long` import.
- OPEN — Two pathloss headlines, Gaussian quadratic MGF, mass conservation, and the two field estimates; support measurability and Jensen claims are proved.

## 2026-12-24 — B15 `lem:posterior` and Gate 2b, part 1

- done — Added `Information/Posterior.lean`: original-box averaging, doubled-box spectral/derivative bounds and infimum, spectral positive part, `c'` depending only on `c,C`, fixed `C_*` before uniform `ρ→0`, and the full-HS `k=N` branch (`58b2d399eee89402e8c349738c5000efd7369478`).
- done — Derived marginal densities and affinity-map measurability from restricted joint density measurability plus the flow; `posteriorAveragedAffinity_toReal_eq_integral` certifies the genuine Bochner expectation. No global regularity outside the doubled box is assumed.
- Checks — Full `lake build RieszChaos`: 18523 jobs. B15 audit: 159 declarations, exactly six intended OPEN analytic nodes with `sorryAx`; all 98 completed lemmas/theorems and all other completed declarations use standard axioms.
- Final Gate 2b audit — 721 declarations checked: 24 `sorryAx` results (17 direct OPEN plus 7 documented consequences), all others standard or axiom-free. Direct open total: 66 = 49 inherited + 17 new; no forbidden declarations or direct `Short`/`Long` import.
- Final integral scan — 2751 declarations, the same 3 previously cleared hits and no new hit.
- OPEN — B15 Gaussian/mixture comparison, two Hoeffding estimates, local quadratic/cube approximation and `lemma_posterior`; B12–B14 retain only their reported analytic holes. `theorem_fixed_dyadic` is proved.
- STOP — Gate 2b, part 1 statement review; Phase 3(a) has not been started in this batch.

GATE 2b PART 1 READY 58b2d399eee89402e8c349738c5000efd7369478

## 2026-12-24 — B18 `prop:variant`

- Branch/commit: `team-b/main` `ba0d0bee21e73f11856dd2003c8450eb497feee8`.
- done — Added `Information/VariantPower.lean` with all three assertions: one fixed smooth datum and common subsequence for TV→1, the quantitative finite-regularity bound, and the fixed-supercritical double-exponential estimate.
- done — `variantKernel` handles `ρ_N=0` explicitly; `variantMinExponent` omits infinite terms; the initial density is independent of `N`, with `N`-indexed `K_N` profiles/flows and both `Q_t` choices.
- Checks — Full `lake build RieszChaos`: 18525 jobs. Combined-import audit of 61 declarations: only the three intended OPEN headlines use `sorryAx`; all completed support has standard axioms. Counterexamples cover the zero-cutoff, junk-minimum and quantifier-order traps.
- Integral scan — 2888 declarations, the same 3 previously cleared hits and no new hit; no forbidden declarations or direct `Short`/`Long` import.
- OPEN — `theorem_variant_tv`, `theorem_variant_finite`, and `theorem_variant_supercritical`; B12–B15 statements were not changed.

## 2026-12-24 — Gate 2b1 fixes 1–5

- Branch/commit: `team-b/main` `a4068e195094178cabffa67240db08bd512a9ef5`.
- done — Both field estimates now require the actual adjoint backward equation; added `IsBackwardTest`, its zero witness, and open `exists_backwardTest_terminal`. The compiled `N=1`, `a t=λt` counterexample is in `harness/blueprint/SignCounterexamples.lean`.
- done — Truncated-field constants now follow `M` before `ref/W`; bump constants precede `m`; affinity has both probability instances; cube third derivatives carry `N`, `B′` is tied to `B`, and the maximizer position is included. Affinity modulus uses `IsFiniteFixedDatum 1`; Posterior heartbeat increases are local to two proofs.
- Checks — Full `lake build RieszChaos`: 18525 jobs. New zero witness, uniform bump bounds and all completed support declarations have exactly `[propext, Classical.choice, Quot.sound]`; only the reported analytic nodes use `sorryAx`.
- Integral scan — 2899 declarations, the same 3 known-safe hits and no new hit; forbidden-construct scan clean. Targeted one-time-derivative, parameter-order and infinite-`toReal` review found no further required correction.
- OPEN — `exists_backwardTest_terminal`, both field estimates, event–affinity, affinity modulus and local cube approximation remain explicitly open. Direct open total: 70 = 49 inherited + 17 Gate 2b + 3 B18 + 1 new backward-test node.
- DEVLOG — D3 records all five review corrections; frozen B12–B15 headline statements were not changed.

READY FOR MERGE


## 2026-12-24 — Phase 3(a): Riesz and independent Vlasov flows

- Branch/commit: `team-b/main` `864664938e3a0db715db21a8e450725531474ffb`; proof modules are in `RieszChaos/ProofsB`, with frozen files unchanged.
- done — `ProofsB.exists_rieszData` constructs the global collision-free Riesz flow by energy truncation; `ProofsB.exists_vlasovCharacteristicFamily_of_strongProfile` constructs jointly continuous measurable characteristics.
- Exact term for `exists_rieszParticleFlow`: `by obtain ⟨S, h0, h1, h2, h3, h4, h5⟩ := ProofsB.exists_rieszData α hα N; exact ⟨S, ⟨h0, h1, h2, h3, h4, h5⟩⟩`.
- Exact term for `exists_independentVlasovFlow`: `by obtain ⟨Φ, hchar, hcont⟩ := ProofsB.exists_vlasovCharacteristicFamily_of_strongProfile hα hf; exact ⟨⟨Φ, hchar, hcont.measurable⟩⟩`.
- Checks — both exact terms compile against the frozen statements and, like both constructions, have exactly `[propext, Classical.choice, Quot.sound]`; forbidden-construct and direct `Short`/`Long` scans are clean.

## 2026-12-24 — Gate 2b2 fix 1: B18 positive-cutoff flow

- Branch/commit: `team-b/main` `280f6829259c2342a0104666e5e016b088559590`; D5 records the ordered definition correction.
- done — `IsVariantRieszParticleFlow` is the singular flow at `ρ=0` and `IsRegularVariantFlow` otherwise; positive cutoffs now use all configurations, global derivatives/group law and global Liouville preservation, with no collision clause.
- Satisfiability — at `ρ=0`, `ProofsB.exists_rieszData` supplies the flow; at `ρ>0`, a compact-annulus derivative bound gives a global Lipschitz kernel and `exists_regularVariantFlow` supplies the flow. Combined nonnegative existence is `exists_variantRieszParticleFlow`.
- Checks — full `lake build RieszChaos` after merging `main`: 18599 jobs; both B18 existence theorems and both exact Phase-3(a) closing terms have exactly `[propext, Classical.choice, Quot.sound]`; only the three B18 analytic headlines remain open in `VariantPower.lean`.
- OPEN — B16, B17 and B19 statement integration follows; no B18 headline statement was changed.

READY FOR MERGE


## 2026-12-24 — B16 `cor:short` and B17 `cor:dense`

- Branch/commit: `team-b/main` `d0bd1f266818b21b5389b3f4002ed4b74d5ef194`; added `Information/ShortDense.lean` with both exact headline statements and proved supporting definitions/lemmas.
- done — B16 keeps fixed `M≥6`, all finite-regularity data and both references in clause 1, unboundedness (not `→∞`) in clause 2, and one smooth datum/subsequence for both references.
- done — B17 has the Fréchet smooth (not analytic) topology, normalized exponential density, explicit `k_N≤N`, `T_A` before the sequences/data, one simultaneous subsequence for dense and a.e. times, and the existential random-perturbation clause.
- Non-vacuity — null-sequence and unbounded-scale examples, positive mass-one `normalizedExpDensity`, `0∈O_A` for `A>0`, countable dense time sets and admissible `k,r` sequences are proved. The subtype seminorm is named `cbSmoothSeminorm`, avoiding the frozen `Loss/TubesBumps.cbSeminorm`.
- Checks — full `lake build RieszChaos`: 18601 jobs at default heartbeats. Audit of 157 declarations: exactly the two intended headlines use `sorryAx`; all others are standard or axiom-free. Integral scan: 3268 declarations, the same 3 previously cleared hits and no new hit.
- OPEN — `corollary_short`, `corollary_dense`; B19 and its required exact-Coulomb extension remain before Gate 2b part 2 is ready.


## 2026-12-24 — B19 `theo:soft` and the exact-Coulomb extension

- Branch/commit: `team-b/main` `939ac8b1df1612090d33ab9256bf14a5fdd6dd74`; TeX 2986–3039 (`theorem_soft`) and 3354–3396 (`Soft/ExactCoulomb.lean`).
- done — Joint Brownian/initial-layer limits, independent Brownian models, uniform fraction-TV formula, regularised flows on all configurations, and `I_s,β,κ` are stated with total definitions and proved support lemmas.
- done — The extension keeps exact flow/profile/`G_s` separate from superscript-`d` operators, assumes `0<σ<1/6`, states first-passage smallness, the first-integral and projection bounds, and the displayed error scale with an explicit `(1+log N)^k` factor for "up to logarithms" (no stronger constant-only estimate).
- Non-vacuity — scale/probability/trajectory/zero-time lemmas are proved. Regularised flow, Gaussian model, exact frame and operator existence are separate open nodes; a full `SoftSetup` profile-family witness remains an open analytic non-vacuity obligation.
- STATEMENT_ISSUE — `SoftProfileCoulomb` requires positivity at every time, whereas TeX explicitly assumes a positive initial datum; transport should give this, but it is not yet derived. Review whether the hypothesis must be weakened.
- STATEMENT_ISSUE — `T` is chosen after the whole `SoftSetup`, so formally it may depend on the profiles rather than only their numerical bounds; review whether an explicit bounds record is required.
- Checks — full `lake build RieszChaos`: 18619 jobs. Soft audit: 128 declarations, exactly 12 intended `sorryAx` nodes and all others standard. Integral scan: 3561 declarations, the same 3 known-safe hits and no new hit. Direct open total: 74 = 62 inherited + 12 B19/extension.
- NEXT — `exists_backwardTest_terminal` using `Proofs/Dyson.lean`, then `VariantPower` nodes as ordered.

GATE 2b PART 2 READY 939ac8b1df1612090d33ab9256bf14a5fdd6dd74


## 2026-12-24 — Phase 3(a): covariance-defect reduction

- Branch/commit: `team-b/main` `a802d096994daf7fc4988dea772351f1d5bedc37`; added `ProofsB/SigmaReduction.lean`, with both frozen covariance statements unchanged.
- done — Proved `IsHilbertSchmidt (centredSigmaOperator D t ht - 1) ↔ IsHilbertSchmidt (A_t D.Ufam t)` and unconditional self-adjointness/strict positivity of the `A_t` package. The centred/full-space restriction uses a Hilbert basis extended by the constant function.
- Checks — full `lake build RieszChaos`: 18621 jobs; all 43 declarations have exactly `[propext, Classical.choice, Quot.sound]`, no `sorryAx` or forbidden constructs.
- OPEN — both covariance nodes still require `IsHilbertSchmidt (D.Ufam t 0 - 1)` (`eq:U`, TeX 465–468). Conditional wrappers `ProofsB.A_t_full_of_sub_one` and `ProofsB.sigma_sub_one_hilbertSchmidt_of_sub_one` make this the sole remaining input; no headline was closed by this reduction.


## 2026-12-24 — B19 support: regularised particle flow

- Branch/commit: `team-b/main` `3f00a3cbe1e7aa7bff41b4ea772db8f6a8ce9695`; added cycle-free `ProofsB/RegularisedFlowAux.lean`. `Soft/Setup.lean` and its statement are unchanged for the chief.
- done — `ProofsB.exists_regularisedKernel_lipschitz` covers `d=0` (zero kernel) and `d>0` (local zero, compact annulus, exact Riesz tail); `ProofsB.exists_regularisedKernel_flow` gives the measurable global group flow and Liouville preservation.
- Exact term for `exists_regularisedParticleFlow`: `by obtain ⟨S, hflow, hmeas, hadd, hmp⟩ := ProofsB.exists_regularisedKernel_flow (χ := χ) hχ hd N; exact ⟨S, hflow.zero, hmeas, (fun t Z => by change HasDerivAt (fun s => S s Z) (ProofsB.regField (regularisedKernel 2 χ d) (S t Z)) t; exact hflow.deriv Z t), hadd, hmp⟩`.
- Checks — the exact term and both auxiliary theorems have exactly `[propext, Classical.choice, Quot.sound]`; full `lake build RieszChaos`: 18623 jobs. No forbidden construct or direct `Short`/`Long` import.


## 2026-12-24 — STATEMENT_ISSUE: event–affinity measurability

- Branch/commit: `team-b/main` `6fca95c1863a6fb34ead529bf2506d8e380fcd58`; frozen `fixedEventProbability_le_exp_mul_affinity` is unchanged and still open.
- STATEMENT_ISSUE — the statement lacks measurability of `productDensity (fixedQ choice f N t)`. Positive pointwise density alone does not make a nonmeasurable `withDensity` law equivalent to volume, so the RN event–affinity argument can fail; the reported singular mechanism is not yet a compiled counterexample. Review is required before closing the frozen node.
- done — `ProofsB.fixedEventProbability_le_exp_mul_affinity_of_measurable` proves the estimate with explicit `hq_meas`; `..._of_profile_measurable` derives it from `Measurable (f t)`, and two helpers discharge this for finite/smooth fixed data from `contDiff_time`.
- Conditional closing term if `hq_meas` is approved: `exact ProofsB.fixedEventProbability_le_exp_mul_affinity_of_measurable N choice S f t x hF hQ hq_pos hq_meas`. Alternatively, with `hf_meas`, use `..._of_profile_measurable N choice S f t x hF hQ hq_pos hf_meas`.
- Checks — all four repaired/support declarations have exactly `[propext, Classical.choice, Quot.sound]`; full `lake build RieszChaos`: 18627 jobs. No frozen statement was edited and no closure is claimed without the extra hypothesis.


## 2026-12-24 — B11 support: flat centred basis

- Branch/commit: `team-b/main` `c329f25800db338da12adda8c7808d6511e0816a`; added `ProofsB/ZeroBasis.lean`; frozen `Variants/ZeroDensity.lean` is unchanged for the chief.
- done — From positivity and continuity of `f 0`, constructed disjoint positive-mass ball pairs, hence an infinite orthonormal sequence in `centredL2`, and extended it to a countable Hilbert basis using separability.
- Exact term for `exists_countableCentredBasis_zero`: `exact ProofsB.exists_countableCentredBasis_zero_closed hf`.
- Checks — the exact closing term and all nine audited construction declarations have exactly `[propext, Classical.choice, Quot.sound]`; full `lake build RieszChaos`: 18631 jobs. No `sorryAx` or forbidden constructs in the new module.


## 2026-12-24 — B19 correction 3: explicit `SoftBounds`

- Branch/commit: `team-b/main` `d446e53175015edfb25b92dbfd17c3b1b83906b7`; implemented the chief's 13:50 review, item 3. `theorem_soft` now chooses `T` from `σ,T0,χ,B` before `f,fd`, with the process/TV conclusion unchanged.
- done — `SoftBounds` carries decay, field and score bounds/Lipschitz constants. Bounded profile structures extend the legacy ones, and `exists_softBounds_of_profiles` constructs shared constants from every legacy profile pair, so no generality was added or lost. `SoftBounds.zero` and legacy-forgetting lemmas are proved.
- Checks — full `lake build RieszChaos`: 18633 jobs. Audit: 150 declarations, exactly the 11 pre-existing intended `sorryAx` nodes and no new one; the chief's regularised-flow proof remains standard. Direct open total: 69.
- OPEN — B19 corrections 1 (truncated/discarded error), 2 (initial positivity and transport), and 4 (`exactCoulomb_leading_limits`) are still being integrated before the freeze review.


## 2026-12-24 — Phase 3(a): pathloss mass and backward interface

- Branch/commit: `team-b/main` `e8b2618ca1787c3b7efea6c37f161b34a6902c64`; added five `ProofsB` modules for finite-order mass conservation, kernel bridges, Dyson packaging and zero-order row bounds. `Loss/PathLoss.lean` is unchanged for the chief.
- Exact term for `pathLoss_integral_one`: `exact ProofsB.pathLoss_integral_one_proof hbase ht`. The proof uses only `rapid_decay_two` at orders 0,1, the classical equation and the bounded-Lipschitz field.
- done — Packaged `pr_terminalSolution` and its norm/terminal lemmas, the physical-coordinate transposed-kernel identity, the `A=0` backward case, and a uniform zero-order bound for the transposed-kernel action.
- Checks — exact closing term and all 39 audited interface declarations have exactly `[propext, Classical.choice, Quot.sound]`; full `lake build RieszChaos`: 18653 jobs. No `sorryAx` in these new declarations.
- OPEN — `exists_backwardTest_terminal` still needs the C¹ Banach space, derivative operator bound, norm continuity, terminal lift and joint C¹ regularity; the zero-order bound alone is not a closure.


## 2026-12-24 — B19 corrections 1 and 4: truncation and leading limits

- Branch/commit: `team-b/main` `d2095f4b7c794a60a6ff8655e3b928a1e7dbf2cc`; implemented the chief's 13:50 review items 1 and 4 while preserving the `SoftBounds` adaptation.
- done — `exactCoulombBackwardErrorTruncated` uses explicit free transport plus `K^a` velocity derivatives and `T^a-T^d`; `E^disc=E-E^trunc` isolates the transport difference, pairing difference and discarded quadratic kernel containing only `T-T^a`.
- done — Replaced the false untruncated bound by `exactCoulomb_softerror_bound_truncated` (L², displayed scale with logarithms) and `exactCoulomb_softerror_bound_discarded` (L¹, `a d^-3 + sqrt N * a d^-1` with logarithms). Added `exactCoulomb_leading_limits` with the same Gaussian model and exact initial law.
- Checks — full `lake build RieszChaos`: 18655 jobs. Truncation audit: 42 declarations, exactly 7 intended open nodes. Leading-limit audit: 27 declarations, only its headline uses `sorryAx`; every other declaration is standard. Direct open total: 67.
- OPEN — B19 correction 2 (initial positivity and derived transport positivity) is the last correction before resubmission for freezing.


## 2026-12-24 — B19 corrections complete: resubmit for freezing

- Branch/commit: `team-b/main` `d5299765f302680c0fc224b542f75f50db600ef1` (with `d446e531` for bounds and `d2095f4b` for truncation/leading limits); all four chief-ordered corrections are implemented.
- done — `SoftProfileCoulomb.positive` and `SoftRegularisedFamily.positive` are now initial-time only. `ProofsB/SoftPositivity.lean` proves `positive_of_vlasov_field` by constancy along backward Lipschitz characteristics and derives exact/regularised `positive_at`; downstream statements are unchanged.
- Checks — full `lake build RieszChaos`: 18657 jobs. Combined bounds/truncation audit: 151 declarations with exactly 12 intended open nodes; leading-limit audit: 27 with 1; positivity and downstream checks are all standard with no new sorry. Direct open total: 67.
- Integral scan — 4018 declarations, 5 hits: the 3 previously cleared hits plus `pr_linearised_mean_second` and `pr_mean_second_bounded`. The latter subtract the intended mean-field constant inside a probability-measure centring integrand; all 5 are safe, no new B19 hit.
- Non-vacuity — initial product probability, regularised flow and positivity transport are proved. A full `SoftSetup` profile-family witness remains an open analytic existence obligation, not a hidden vacuity claim.
- NEXT — `eq:U` in the chief's three-file order (`ProofsB/ShellHS.lean`, `ProofsB/HSVolterra.lean`, then the two covariance closing terms).

GATE 2b PART 2 READY d5299765f302680c0fc224b542f75f50db600ef1


## 2026-12-24 — Formal counterexample to the old affinity statement

- Branch/commit: `team-b/main` `d19201c8ee45966835bc1dfbd8092d1b2f5978e9`; added `harness/blueprint/FixedAffinityCounterexample.lean` (outside the library).
- done — `ProofsB.not_frozenStatement` formally refutes the exact original statement without `hq_meas`. The explicit package has `N=1`, pure reference, both probability instances, both density representations and positive pointwise product density, but affinity `0` and positive event probability: a positive nonmeasurable reference density ignores the particle-law region.
- Resolution — the chief's approved `hq_meas` correction is proved by `RieszChaos.fixedEventProbability_le_exp_mul_affinity`; application helpers use finite/smooth datum measurability. The counterexample is retained as evidence, not as a production axiom or open node.
- Checks — the 1101-line counterexample compiles independently; `not_frozenStatement` and the explicit package each have exactly `[propext, Classical.choice, Quot.sound]`, with no sorry or forbidden construct.


## 2026-12-24 — `eq:U`, stage 2: abstract `HSVolterra`

- Branch/commit: `team-b/main` `460295c02b7e3514c126e48461d114567fbe858b`; added `ProofsB/HSVolterra.lean`, importing only definitions/infrastructure.
- done — `hsvolterra_hsNorm_sub_one_le` proves `IsHilbertSchmidt (V v - 1)` with `hsNorm ≤ √2 B exp(M²(v-u)²)` from the forward integral equation, bounded generator and uniformly HS-bounded primitive. Finite-basis tests, time Cauchy–Schwarz and scalar Grönwall give basis-independent summability; no HS-space Grönwall is used.
- done — Wrappers cover `IsLinearisedPropagator` and `LinearisedPropagatorData`, including the `C√s` primitive interface needed for `eq:U`. The explicit interval-integrability hypotheses are discharged by `D.propagator.integrable`.
- Checks — all 10 main/wrapper/support declarations have exactly `[propext, Classical.choice, Quot.sound]`; full `lake build RieszChaos`: 18659 jobs. The production `autoImplicit=false` binders were checked and made explicit.
- OPEN — the analytic `ShellHS` estimate remains the sole `eq:U` input. No covariance or Schatten headline is claimed closed by this abstract stage alone.


## 2026-12-24 — `eq:U`: recovered assembly infrastructure

- Branch/commit: `team-b/main` `b77e5c15c61fd3c96a1ad044786b4f3bca2f6fac`; recovered and verified nine modules from the ended assembly direction: `LimitHS`, `ClosingTerms`, `KernelNorm`, `TimeIntegralKernel`, `UniformSchurIntegrable`, `UniformPulledBack`, `JointMeasurable`, `PulledBackJointIntegrable`, `EqUAssembly`.
- done — Quantitative kernel-to-operator HS bound, interval-integral representation, uniform Schur/joint integrability, op-norm-limit HS closure, and shell-to-covariance assembly are proved. `shellJointIntegrability_of_frame` discharges the joint condition automatically.
- Conditional closing terms — after `hK : ProofsB.ShellKernelBound D t`, use `ProofsB.A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_autoJoint hα1 hαmax hbase hstrong D ht hK` and `ProofsB.sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint hα1 hαmax hbase hstrong D t ht hK`; short wrappers from an already proved `hU` are also provided.
- Checks — full `lake build RieszChaos`: 18701 jobs. All 46 declarations have exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or forbidden constructs.
- OPEN — only the analytic `ShellKernelBound D t` estimate (TeX 383–455) remains for `eq:U`; the shell direction ended without that proof, so no unconditional covariance or Schatten closure is claimed.


## 2026-12-24 — Section 8: independent Brownian existence

- Branch/commit: `team-b/main` `7a3170b3ff5ca1e9eaa5e13e2470b38580eedd4f`; added `ProofsB/BrownianExistence.lean` (Mathlib-only), adapted from the proven sibling Wiener construction with exact source references.
- done — `Wiener.exists_brownian` constructs standard Brownian motion with continuous paths on `C(ℝ≥0,ℝ)`; `exists_independent_brownian_pair` gives two independent Brownian motions on one probability space; `exists_independent_brownian_pair_pathSpace` gives the explicit product model and exact `softIndependentBrownian` predicate.
- Checks — all seven main/interface declarations have exactly `[propext, Classical.choice, Quot.sound]`; full `lake build RieszChaos`: 18823 jobs. No `sorryAx` or forbidden constructs.
- OPEN — time-change continuity/measurability and `SoftGaussianLimit` record assembly remain; `exists_softGaussianLimit` is not claimed closed by this input alone.


## 2026-12-24 — Shell arithmetic and Brownian finite-dimensional laws

- Branch/code commit: `team-b/main` `549feba145c822e7f73840cbd080c537f7ca9e49`, after fast-forwarding through upstream `383c275fe3a213baba8193fdb118264b84cb174b`.
- done — Added `ProofsB/ShellVisitsAux.lean`: 32 declarations for the piecewise two-time visit bound, its two-radius form, short-interval covers and partition arithmetic. The `u=0` branch is `a^3`, avoiding Lean's `x/0=0` collapse; `crude_bound_insufficient` records why the naive distant-time estimate cannot be used.
- done — Added `ProofsB/BrownianIndependence.lean`: finite-set independence, explicit time-changed Brownian finite-dimensional laws, and model-independent fdd equalities for `SoftGaussianLimit`. The 16 main theorems and 12 supporting definitions/measurability lemmas were audited.
- Import exception — `BrownianIndependence` imports `Soft.GaussianApprox` only because `softIndependentBrownian`, `SoftGaussianLimit`, `softGaussianPair` and `softGaussianLaw` are not separated into a definitions module; none of that file's open root theorems is used.
- Checks — both submissions compiled unchanged before integration; production `lake build RieszChaos` succeeded with 18827 jobs. Coordinator `#print axioms` audit covered all 60 declarations: no `sorryAx`, exactly the standard axioms or none, and no forbidden constructs.
- OPEN — this is support only: neither `ShellKernelBound`/`eq:visits` nor `softGaussianLimit_measure_unique`/`exists_softGaussianLimit` is closed. No frozen statement was changed.


## 2026-12-24 — `eq:U`: bounded far field and direct-Schur obstruction

- Branch/code commit: `team-b/main` `cd297d893a091ab06015032b3ec6f141d6b7c85a`.
- done — Added `ProofsB/ShellNormFar.lean` (27 declarations): raw/centring and ball/far decompositions, measurability, and time-integrated HS bounds `C*s` for the centring term, the `|x|>1` field, and their sum. The direct `farCentring_timeIntegratedKernel_bound` supplies the bounded `hFar` interface for ShellSum.
- Integration fix — added explicit `{r : ℝ}` binders to the two pointwise bound lemmas; scratch `lake env lean` had not applied the package's `autoImplicit=false`. The production module compiles after this binder-only change.
- done — Preserved `harness/blueprint/ShellSchurRouteAudit.lean` (34 public/private declarations): uniform Schur `L¹` control need not imply HS, the instantaneous local `L²` threshold is exactly `α<3/2`, while the two-time shell exponent `4-2α` is positive throughout `α<2`. This is a negative-route audit, not an alternative closure.
- Checks — `lake build RieszChaos` succeeded with 18829 jobs; the blueprint compiles with `autoImplicit=false`. Coordinator `#print axioms` audits cover all 61 declarations in these two files: no `sorryAx`, only standard axioms or none, and no forbidden constructs.
- OPEN — the two-time visits, ShellTime, dyadic ShellNorm and ShellSum remain; neither `ShellKernelBound` nor a covariance headline is closed here. No frozen statement was changed.


## 2026-12-24 — Section 8: beta continuity, exact frame and Gaussian model

- Branch/code commit: `team-b/main` `7c0830681b4fe879f6a62d45608c039aa1a3bb63`.
- CLOSED `continuousOn_softBeta` by `ProofsB.continuousOn_softBeta_closed hf`. The proof uses the score Lipschitz bound on the cone, an integrable rapid-decay majorant, dominated convergence and Fubini; degenerate `T0` is handled. All 26 helpers and the root have standard axioms.
- CLOSED `exists_softVlasovFrame` from `ProofsB.softVlasovFrame_fields hb.limiting hb.hT0`, packaging the seven fields directly into `IsSoftVlasovFrameOn`. The clamped global flow gives both `C¹` directions, the characteristic ODE and forward/backward measure preservation for every `T0>0`; all 35 helpers and the root have standard axioms.
- CLOSED `softGaussianLimit_measure_unique` by `ProofsB.softGaussianLimit_measure_unique L₁ L₂`, using tagged-time finite-dimensional laws and projective uniqueness on continuous path space, for arbitrary `β,κ,T,M`.
- CLOSED `exists_softGaussianLimit` by applying `ProofsB.nonempty_softGaussianLimit_of_continuousOn` and restricting the proved beta continuity from `T0` to `T`; the product Wiener space supplies the independent Brownian pair and no positivity of `β,κ` is assumed.
- Definitions split — moved `softIndependentBrownian`, `SoftGaussianLimit`, `softGaussianPair`, `softGaussianLaw` verbatim to `Soft/GaussianApproxDefs.lean` (checked against the prior source). `BrownianIndependence` now imports these definitions, eliminating the previous statement-file import exception. No frozen statement changed.
- Checks — full `lake build RieszChaos` succeeded with 18839 jobs. Coordinator axiom audits of all four actual roots and every helper named above found no `sorryAx`, only `propext`, `Classical.choice`, `Quot.sound` or none; forbidden-construct scans are clean and no heartbeat option was added.
- OPEN — `landauCoefficient_pos`, the other exact-Coulomb analytic nodes and `theorem_soft` are not claimed closed by these four nodes.


## 2026-12-24 — Merge resolution: canonical Gaussian definitions

- Merge commit: `9bacb88d900f400c99ec3a4cacc38bc8d0ba9fc7`, incorporating upstream `2ef15a5e9ba3dbe582b99a779bdce822ed02d12e` and the chief's 17:57 order.
- Kept the chief's `Soft/GaussianDefs.lean` as the single definitions module; removed the duplicate local `GaussianApproxDefs.lean` and redirected `BrownianIndependence` and both Gaussian proof modules. Preserved all four Section 8 closures from `7c0830681b4fe879f6a62d45608c039aa1a3bb63`.
- Checks after resolution — full `lake build RieszChaos`: 18839 jobs. Both Gaussian roots and the Brownian fdd lemmas again have exactly `[propext, Classical.choice, Quot.sound]`.


## 2026-12-24 — Section 8: positivity of the Landau coefficient

- Branch/code commit: `team-b/main` `0244602e4eea385816c14064a9a2d805c53bbf81`.
- CLOSED `landauCoefficient_pos` by the documented `simpa [landauCoefficient, ProofsB.landauCoefficientAux, landauIntegrand, ProofsB.landauIntegrandAux, softPerpProjection, ProofsB.softPerpProjectionAux] using ProofsB.landauCoefficientAux_pos_proof hf hs`.
- Proof — parallel projected score differences would make the score affine; boundedness forces a constant score, while rapid decay of `log f` excludes it. A strictly positive product box, an integrable rapid-decay majorant and Fubini give positive integral support. The module reuses `SoftBetaContinuity`'s mirrored definitions and imports no statement file.
- Checks — `lake build RieszChaos.Soft.Coefficient` now has no `sorry`; full `lake build RieszChaos` succeeded with 18841 jobs. Coordinator audit of all 20 public helpers plus both coefficient roots: no `sorryAx`, exactly the standard axioms, no forbidden constructs or heartbeat increase.
- Scope — this completes all five Section 8 assignments (`landauCoefficient_pos`, `continuousOn_softBeta`, `exists_softVlasovFrame`, Gaussian existence and uniqueness). The separate exact-Coulomb error bounds and `theorem_soft` remain open. No frozen statement changed.


## 2026-12-24 — `eq:U` and the covariance defect CLOSED

- Branch/code commit: `team-b/main` `812b4a1d3e043481f952c814d1ba1bdb8ad883a2`.
- CLOSED `ShellKernelBound D t` by `ProofsB.shellKernelBound_closed hbase hα hα2 D ht`; `eq:U` by `ProofsB.eqU_closed hbase hα hα2 D ht`.
- Exact frozen closing term for `A_t_hilbertSchmidt_selfAdjoint_positive`: `exact ProofsB.A_t_closed hα1 hαmax hbase hstrong D ht`.
- Exact frozen closing term for `sigma_sub_one_hilbertSchmidt`: `exact ProofsB.sigma_closed hα1 hαmax hbase hstrong D t ht`. The combined package is `ProofsB.covariance_nodes_closed`.
- Chain — `ShellVisits` gives the short-time secant/fibre estimate and pair visits; `VisitTimeBridge` gives scalar `ShellVisitTimeBound` by the short-interval estimate and equal-cell `L²` partition (no invalid distant-time integration); `ShellNorm` gives `C√s·2^{-j(2-α)}`; `IndicatorShellBridge` telescopes disjoint indicator shells and geometric summation gives `ShellKernelBound`, then `EqUAssembly`. `ShellSum` also retains the independent smooth-cutoff conditional reduction.
- Integration — canonical `GaussianDefs` is preserved; duplicated bounded-kernel helpers were removed from `ShellSum`, and `ShellTime` uses its generic triangle inequality. Import-only deduplication follows the staged route; no frozen statement or `Main` file was edited.
- Checks — full `lake build RieszChaos` succeeded with 18879 jobs. Coordinator axiom audits covered 96 declarations in the closing chain and 23 d19 support declarations, plus the previously audited visits/norm/sum modules: no `sorryAx`, only standard axioms or none, no forbidden constructs. Local `maxHeartbeats 800000 in` occurs only at `ShellNorm:354` and `VisitTimeBridge:364`.
- OPEN — `lemma_schatten` remains separate and untouched; no Schatten headline is claimed by this covariance closure.


## 2026-12-24 — Flat profiles: `exists_linearisedData_zero` CLOSED

- Branch/code commit: `team-b/main` `eada0db3a44d82407e93293b5ae8dc2ddbf4948b`.
- Exact frozen closing term: `exact ProofsB.m3_target1_closed hα1 hαmax hf`. `Variants/ZeroDensity.lean` was not edited.
- Construction — the staged chain builds the rich flat Vlasov frame, weighted Schur representative and its norm continuity, then applies `flat_linearisedData_nonempty_of_operator_noSchur`. This avoids the false unweighted-Schur route for flat profiles with zeros; average-killing follows from separate centring, decay and Fubini.
- Checks — full `lake build RieszChaos` succeeded with 18911 jobs. The independent audit of all 16 production modules/232 declarations found no `sorryAx`, only standard axioms, no forbidden constructs and no heartbeat increase. The root prints exactly `[propext, Classical.choice, Quot.sound]`.
- Alternative support — the m1 frame (33 declarations), m9 Liouville transport (75), and m15 backward sup-norm uniqueness (25) were also compiled and axiom-audited. They are not part of the production closure. m1's alternative frame wrapper was removed after it shadowed `FlatVlasovFrameData`; m15 remains sup-norm only, not full `C_b¹` stability or terminal-test existence, with the `Loss.PathLoss` import caveat documented.
- OPEN — `exists_backwardTest_terminal` and the path-loss field estimates remain. No frozen statement was changed.


## 2026-12-24 — Post-merge covariance-definition import check

- Merged upstream through `8a44d12333cd81733b4593c3d6ed0cf433a4897f`, including `Main/CentredSigma.lean` and `Main/CovarianceDefect.lean`.
- Updated `ProofsB/ZeroBasis.lean` to import `Main/CentredSigma` rather than the covariance statement file; no `ProofsB` module directly imports `Main/Covariance.lean` now.
- Checks after merge and this edit — full `lake build RieszChaos`: 18915 jobs. `m3_target1_closed` and `exists_countableCentredBasis_zero_closed` each have exactly `[propext, Classical.choice, Quot.sound]`.


## 2026-12-24 — Soft transport/Bochner support; review status

- Branch/code commit: `team-b/main` `967052d574e8f4d6be7113d29e5ae5e8ff76c5b8`, after merging upstream `74afa56b322ba15e47dcb3166a668d1f558598ff`.
- Added `ProofsB/SoftFlowTransport.lean`: exact and regularised two-time transport, measure preservation and probability laws. Added `ProofsB/SoftMeasureBochner.lean`: product/pairing integration, Markov convergence and kernel-composition helpers. Neither closes a frozen exact-Coulomb target.
- Removed the production `#print axioms` from `Target1Closed.lean` as requested; its proof is unchanged.
- Checks: full `lake build RieszChaos` succeeded with 18919 jobs. Coordinator production-option axiom audits covered all 34 transport and 35 Bochner declarations: no `sorryAx`, only `[propext, Classical.choice, Quot.sound]`; no forbidden constructs or heartbeat increases.
- Exact-Coulomb OPEN: the scaled `Pkernel` bounds `C/d` and `C/d³`, plus the `SoftProfileCoulomb` port, remain necessary; `BaseProfile` modules do not instantiate directly.
- Schatten review: m10's `lemma_schatten_reduction` is accepted only as a conditional reduction with standard axioms. `hT4`, `hU4`, `hU4adj` remain open; `lemma_schatten` is NOT closed. Its statement-file import also needs a definitions split before integration.
- Backward review: terminal-test candidates were returned for clean strict-options recompilation (`autoImplicit=false`, `relaxedAutoImplicit=false`); existing permissive `.olean` audits are not accepted as production evidence. No backward headline is claimed here.


## 2026-12-24 — Backward terminal-test construction CLOSED

- Branch/code commit: `team-b/main` `65dae2c95653f0f82872e2fc5a49f1b917a41c65`.
- Exact frozen closing term for `exists_backwardTest_terminal`: `exact ProofsB.exists_backwardTest_terminal_closed hbase hframe`. The frozen root in `Loss/PathLoss.lean` is left unchanged for the chief to close.
- Construction — the concrete `bp_G` realizes the transposed pulled-back kernel and has a uniform `CbOne` operator bound. Joint continuity of its value component feeds the weak parametric Dyson/Picard series; no false operator-norm or strong `CbOne` time continuity is assumed.
- Definitions split — `IsCbOneBound`, `IsBackwardTest`, their zero lemmas and `PathLossProfile.measurable_of_mem` moved verbatim to `Loss/PathLossBackwardDefs.lean`; `InterfaceAudit` now imports that definitions module. No frozen statement changed. An environment assertion verifies that `ProofsB.BackwardTerminal` does not import, even indirectly, `RieszChaos.exists_backwardTest_terminal`.
- Checks — clean coordinator recompilation of every dependency with both strict options; production `lake build RieszChaos.ProofsB.BackwardTerminal`; full `lake build RieszChaos` succeeded with 18945 jobs. All 217 declarations in the 12 new proof modules were compiled and axiom-audited: no `sorryAx`, only `[propext, Classical.choice, Quot.sound]`, no forbidden constructs. The exact closing application typechecks and the root prints exactly the standard axioms.
- Local options only: `maxHeartbeats 2000000` at `ParametricDysonWeak.lean:762`; `maxHeartbeats 1200000` at `BackwardTerminal.lean:74,117`; local `synthInstance.maxHeartbeats` in `BackwardTestDyson` and `BackwardTerminal`.
- Next in Direction 3: `pathLoss_eq_field`, then `pathLoss_eq_field_truncated_p32`. `lemma_backward_error` remains reserved.


## 2026-12-24 — Exact Coulomb first-integral bound CLOSED; frame STATEMENT_ISSUE

- Branch/code commit: `team-b/main` `ab82c9409ae3097a0c2d907fab261a79a618b77f`.
- Exact frozen closing term for `exactCoulomb_first_integral_bound`: `exact ProofsB.exactCoulomb_first_integral_bound_proof D hTpos hT`. The frozen root is left for the chief to close. m15 and m2 supplied independently checked alternatives; production uses m9's `ProofsB/ExactCoulombCutoffL1.lean` for its reusable cutoff/Schur estimates.
- Proof — the cutoff kernel difference has `L¹` norm `O(d)`; the frozen `Pkernel_bounded` field gives `C/d`; their pairing is uniformly bounded and interval integration gives `C t`, for every `D : ExactCoulombSetup` and `0 < T ≤ T0`.
- Checks — full `lake build RieszChaos` succeeded with 18949 jobs. All 62 production declarations compiled and have only `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, forbidden constructs or heartbeat increases. An explicit frozen-type application typechecks.
- Import exception/request — the proof imports `Soft/ExactCoulomb.lean` only for frozen definitions because no definitions-only module exists. No open theorem is used. Please split `Soft/ExactCoulomb.lean` as for Schatten/PathLoss.
- OPEN target (4) — both projection submissions are conditional on the missing `Pkernel` Hilbert–Schmidt/row-L² logarithmic bound (`hP_HS`/`hP_norm`). The `C/d` pointwise bound alone does not supply it.
- **STATEMENT_ISSUE (frame mismatch, target 2)** — m12's strictly compiled `AuditFrame.lean` proves that frozen `exactCoulombSecondIntegral` (`Soft/ExactCoulomb.lean:252–261`) evaluates physical kernels at the forward image `Φ_{s,0}(S_sZ)`, whereas the backward identity requires them at `S_sZ` (equivalently pulled-back kernels at `Φ_{0,s}(S_sZ)`). This is a verified definition mismatch, not yet a formal counterexample to the entire identity.
- Suggested fixes, either sufficient on the soft interval: (A) keep pulled-back kernels and evaluate at `fun i => D.Φ 0 s (D.S N s Z i)`; or (B) use `linearisedKernel`/`regularisedLinearisedKernel` and keep `D.S N s Z`. No frozen definition or statement was changed; chief review is required.
- Verification — `AuditFrame.lean` and `AuditNonvac.lean` recompiled with both strict options; all 25 curated axiom reports are standard. Target 2 remains open and the frame issue is shared with the exact-Coulomb swarm.


## 2026-12-24 — Post-merge checks

- Merged upstream `94b29c4478c1e05ce374b8d01ea2f6ff95e0d796`; the chief has closed `exists_backwardTest_terminal` on main.
- Rechecked the three reduced local limits `maxHeartbeats 790000` and full `lake build RieszChaos`: 18949 jobs, green. Both the closed backward root and the new exact-Coulomb first-integral closing root print exactly `[propext, Classical.choice, Quot.sound]`.


## 2026-12-24 — Definitions-only Schatten reduction integrated

- Branch/code commit: `team-b/main` `de3b777f8440b665fa9ab1b7cc0ae1e1ce1800ac`.
- Added `ProofsB/SchattenReduction.lean`, the accepted m10 reduction ported by m9 with the sole change `Estimates.Schatten` → `Estimates.SchattenDefs`. A run-time environment check confirms that the frozen statement module is absent from its import closure.
- Conditional closing term, given `SI : ProofsB.SchattenInputs D`: `exact ProofsB.lemma_schatten_reduction hα1 hα2 hbase D SI`. **`lemma_schatten` remains OPEN**: `hT4`, `hU4`, and `hU4adj` are still unproved; no headline closure is claimed.
- Checks — full `lake build RieszChaos` succeeded with 18951 jobs. All 44 declarations (43 parsed declarations plus `SchattenInputs`, with `norm_adjoint_eq'` checked separately) have exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, forbidden constructs or heartbeat increases. The exact statement-fidelity check from m9 also compiles with standard axioms.


## 2026-12-24 — `lemma_schatten` CLOSED

- Branch/code commit: `team-b/main` `e09bcee2aaf1c02aff637d3b1f06e00cb6d35d7b`.
- Exact frozen closing term: `exact RieszChaos.lemma_schatten_audit hα1 hα2 hbase D`. The frozen root in `Estimates/Schatten.lean` is left unchanged for the chief to close.
- Analytic chain — `exists_physCompMajorant` proves the uniform physical composition-kernel bound using Coulomb domination and profile density/decay estimates; `hT4_of_physCompOnly` gives the generator's uniform `S₄` bound. This uses `T_s^*T_s` HS, never the false single-time HS claim at `α = 2`.
- Operator chain — `sd_duhamel_isSchatten4` derives `hU4` quantitatively by Duhamel/Riemann sums and strong-limit closedness; `schattenInputs_of_hT4_hU4` supplies `hU4adj` via adjoint invariance. The previously integrated `lemma_schatten_reduction` closes the exact frozen conclusion.
- Checks — independent clean rebuild of the complete ten-module assembly and literal frozen theorem, then production `lake build RieszChaos.ProofsB.SchattenClosure`; full `lake build RieszChaos` succeeded with 18969 jobs. All 203 declarations in the eight new modules were audited: no `sorryAx`, only `[propext, Classical.choice, Quot.sound]`, no forbidden constructs and no heartbeat increases (three apostrophe names checked separately).
- Import/statement audit — `SchattenClosure` imports `Estimates.SchattenDefs`, not the frozen statement; an environment assertion confirms the frozen root is absent from its closure. The literal shadow theorem's statement matches the frozen theorem, and its axioms are standard.


## 2026-12-24 — Path-loss kernel geometry support

- Branch/code commit: `team-b/main` `2a2a9a4a410125db916ae33d09bd6cbabcc555d6`.
- Added `ProofsB/KernelGeometry.lean` (namespace `RieszChaos.Geometry`): exact radial ball/annulus and critical logarithmic integrals, angular cancellation, sharp first-derivative/divergence formulas, and weighted Coulomb bounds. Only packaging changed (`module` and `public import`); declarations are unchanged.
- Useful inputs now on main include `profile_phase_kernel_pow_bound` and `profile_pair_kernel_pow_bound` for `0 < p < 3/2`, plus `profile_phase_truncated_kernel_p32_bound` with the `N^(-3)` cutoff and `O(log N)` bound. These support, but do not close, `pathLoss_eq_field` or its truncated version.
- Checks — full `lake build RieszChaos` succeeded with 18971 jobs. All 39 declarations have exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, forbidden constructs, header warnings or heartbeat increases. No frozen statement changed.


## 2026-12-24 — `pathLoss_eq_field` CLOSED

- Branch/code commit: `team-b/main` `0c71fa649012c7d67a91a882c4f9d90b1f68afae`.
- CLOSED the frozen root directly by `pathLoss_eq_field_m6 hbase hframe`; the declaration is `RieszChaos.pathLoss_eq_field_m6`. Only the proof body changed; the frozen statement and all binders are unchanged. `pathLoss_eq_field_truncated_p32` remains open.
- Definitions split — added `Loss/PathLossFieldDefs.lean`, moving the eleven field/reference definitions and required reference-law support verbatim from `Loss/PathLoss.lean`. Added the seven-module m6 proof chain `VBE2` → `PairSum` → `BlockTransfer` → `ColourSum`, `KernelLp`, `DerivExpansion`, and `Target1Proof`.
- Checks — production `lake build RieszChaos.Loss.PathLoss`; full `lake build RieszChaos` succeeded with 19085 jobs. Both `pathLoss_eq_field` and `pathLoss_eq_field_m6` print exactly `[propext, Classical.choice, Quot.sound]`; the truncated root still reports `sorryAx` as expected.
- Audits — all 135 declarations across the eight new modules compiled with 135 standard axiom reports, no forbidden constructs, header warnings or heartbeat increases. An environment check confirms `Target1Proof` imports neither frozen field statement, so no statement-file import cycle exists. m1's shadow fidelity audit also found all 98 `PathLoss` declaration types byte-identical.
- Next: finish `pathLoss_eq_field_truncated_p32`, then the logarithmic propagator-kernel HS bound and `exactCoulomb_projection_bound`. `lemma_tubes` remains reserved for Team A.


## 2026-12-24 — `pathLoss_eq_field_truncated_p32` CLOSED

- Branch/code commit: `team-b/main` `af7791e51efa3b3a0ec6022ea169d4c9f9bed5f7`.
- CLOSED the frozen root directly by `ProofsB.pathLoss_eq_field_truncated_p32_closed hbase hframe`. The exact closing chain is `pathLoss_eq_field_truncated_p32_of_formula_bound hbase hframe (m16T2_formula_bound hbase hframe)`. Only the proof body changed; both path-loss frozen statements remain byte-identical.
- Assembly — the 16 new modules cover backward-flow expansion, centring, pair decomposition, U-statistics, radial/scalar arithmetic, truncated-kernel estimates, reference-density transfer, and the final integrability/conjunction glue. The reference-density marginal is `Cρ + M`; the critical exponent is `-(1/6)`; `Target2Closing` imports `PathLossFieldDefs`, never `Loss.PathLoss`.
- Checks — production `lake build RieszChaos.Loss.PathLoss` has only the two unrelated pathloss headline `sorry` warnings; full `lake build RieszChaos` succeeded with 19117 jobs. Both frozen field roots and both closing theorems print exactly `[propext, Classical.choice, Quot.sound]`.
- Audits — all 287 declarations in the 16 modules compiled; 286 automated axiom reports plus `integral_pi_eval_real'` checked separately are standard. No forbidden constructs, header warnings or heartbeat increases. An environment check confirms `Target2Closing` imports neither frozen field statement.
- Next: the logarithmic propagator-kernel Hilbert–Schmidt bound and `exactCoulomb_projection_bound`, then `exists_exactCoulombOperators`. `lemma_tubes` remains reserved for Team A.


## 2026-12-24 — PARTIAL: exact-Coulomb projection shell package

- Branch/code commit: `team-b/main` `a8fcd487f013b55179e41f9d1abac1a419110b3f`.
- Conditional closing term: given `hShell : ExactCoulombTruncatedShellHSBound (σ := σ) (f := f) D.ops.Td T`, use `exact ProofsB.exactCoulomb_projection_bound_of_shell_setup D hTpos hT hShell`. **`exactCoulomb_projection_bound` remains OPEN**: the short-interval HS/operator conversion and arbitrary-interval partition are still being proved.
- Added the conditional Schatten/projection reduction, soft two-time/two-radius visit bounds, dyadic shell estimates, cross-time `C/(d+|r-r'|)` pairing bound, and Fubini/scalar logarithmic identities. `FinalProjection` discharges every record field except the shell input. Five older HS helper declarations were prefixed `m14_` to avoid collision with canonical `SchattenReduction` helpers; proofs are otherwise unchanged.
- Checks — full `lake build RieszChaos` succeeded with 19129 jobs. All 186 declarations compiled; 185 automated axiom reports plus `kernelHSSq_nonneg'` checked separately have exactly `[propext, Classical.choice, Quot.sound]`. No forbidden constructs. Local limits are 700000 (`SoftCrossBound`) and 600000 (`SoftShellClose`), below the chief's rule.
- The submission was returned as incomplete so work continues on the remaining `ExactCoulombTruncatedShellHSBound`; this commit is supporting infrastructure, not a headline closure.


## 2026-12-25 — `exists_adjointRepresentative` CLOSED

- Branch/code commit: `team-b/main` `0115900f498433a741f13573692e4136619a70da`.
- CLOSED the frozen root directly by `ProofsB.exists_adjointRepresentative_proof hα1 hαmax hbase hstrong D φ`. The `AdjointRepresentative` structure moved verbatim to `ProofsB/AdjointRepDefs.lean`; the frozen statement is unchanged.
- Construction — `GenAct` gives the general-α transposed-kernel action with uniform bounds and joint parameter continuity; `DysonRep` builds the variable-terminal backward Dyson solution. The solution is identified with the propagator adjoint through the scalar/L² backward Volterra equation, derivative formula and Grönwall uniqueness, yielding a jointly continuous bounded representative a.e.
- Checks — production `lake build RieszChaos.Main.TheoremProcess`; full `lake build RieszChaos` succeeded with 19183 jobs. Both the frozen root and proof term print exactly `[propext, Classical.choice, Quot.sound]`. All 67 declarations in the five new modules have standard axioms, no forbidden constructs or header warnings. Only two local `maxHeartbeats 790000` options occur.
- Import audit — `AdjointRep` imports `AdjointRepDefs`, not `Main.TheoremProcess`; an environment assertion confirms the frozen statement is absent from its closure. Only the structure move and frozen proof body changed.
- Next active nodes: the logarithmic propagator-kernel HS bound / exact-Coulomb projection, and the two path-loss headline theorems. `lemma_tubes` is closed on main.


## 2026-12-25 — `exactCoulomb_projection_bound` CLOSED

- Branch/code commit: `team-b/main` `4c52a7af41eee212375602099b3d261775758eb3`.
- CLOSED the frozen root directly by `ProofsB.exactCoulomb_projection_bound_of_setup_closed D hTpos hT`. The previously conditional `exactCoulomb_projection_bound_of_shell_setup` is now discharged by `exactCoulomb_truncatedShellHSBound_of_setup`; the frozen statement is unchanged.
- Proof — short-time attraction and centring kernel HS bounds use the cross-time `C/(d+|r-r'|)` estimate and Fubini. Schur conversion gives the operator HS bound, logarithmic conversion gives `O(√ℓ_N)`, and induction over short pieces proves arbitrary intervals. `FinalShellClose` packages the frozen projection estimate.
- Integration — the cross-time coefficient is exposed independently of `N`; five duplicate HS helpers were removed in favour of canonical `SchattenReduction`. The new proof is split into 815-line `SoftShortInterval` and 239-line `SoftIntervalAssembly`. Every heartbeat option is at most 790000 (others 700000/600000).
- Checks — production `lake build RieszChaos.Soft.ExactCoulomb`; full `lake build RieszChaos` succeeded with 19189 jobs. The frozen projection root, closed setup theorem and shell theorem print exactly `[propext, Classical.choice, Quot.sound]`. All 197 declarations across the nine integrated modules compiled; 196 automated axiom reports plus `kernelHSSq_nonneg'` checked separately are standard. No forbidden constructs or header warnings. `FinalShellClose` does not import the frozen statement module.
- Next: `exists_exactCoulombOperators`, then the remaining free nodes listed in ORDERS. `lemma_tubes` is closed on main.


## 2026-12-25 — PARTIAL: path-loss analytic support and exact blockers

- Branch/code commit: `team-b/main` `862c6b9c7ab0788b0d335a031e01236a7a89545d`.
- Integrated `lemma_tubes_smallTime_proof` (threshold `smallTubeStart m = m^{-1/4}`), energy-to-frozen-separation at `E ≤ N²/2`, diagonal/Hermitian Gaussian quadratic tails for covariance `I` and explicit covariance `1+B`, product second/fourth moments, and one-coordinate Taylor replacement. `ReplacementStep` is split from `ReplacementEngine` (633 and 812 lines). No path-loss headline is closed by these support files.
- Checks — full `lake build RieszChaos` succeeded with 19203 jobs. All 79 declarations across the seven new modules compiled with standard axioms, no forbidden constructs, header warnings or heartbeat overrides.
- **OPEN blockers for `theorem_pathloss_gaussian` / `theorem_pathloss_mixture`:** empirical-to-Gaussian replacement/Taylor majorants (`GaussianQuadraticLossBound`), triangular CLT (`GaussianQuadraticCLTBound`), pathwise comparison (`GaussianPathwiseComparisonBound`), backward-test identification `a₀ = U_τ^*φ` in L² (`GaussianBackwardTestAdjoint`), and a sharp `N^{-3}` separation event or generalized `κN^{-3}` field estimate.
- **STATEMENT/PROOF GAP (cutoff constants):** with the project's ordered-pair `rieszEnergy 2`, `E ≤ N²` gives only `(2N³)⁻¹` separation, not `N^{-3}`; the checked sufficient threshold is `E ≤ N²/2`. Initial-energy-tail probability is only a sufficient reformulation and is not proved from current profile constants. The report does not silently alter the frozen cutoff.
- The exhausted two-member run supplied these inputs; it found no literal headline proof. The large `PathLossGaussianSupport` split and typed missing-inequality predicates remain in the member directory, not production. Next work must address the five blockers above rather than repeat the field estimates.


## 2026-12-25 — Gaussian CLT and profile-conditional path-loss support

- Branch/code commit: `team-b/main` `f34ce7720f49e442fe5073c9e647560606218e18`.
- Added the nine-module triangular Gaussian CLT, Gaussian stability, and characteristic-function/CDF replacement-transfer layer. The V3 replacement chain repairs the cubic/quartic mismatch; it is not composed with the incompatible old interface. This is support, not a literal `GaussianQuadraticCLTBound` closure.
- Proved `gaussianBackwardTestAdjoint_of_profile` / `_eq`, `gaussianInitialEnergyTail_of_profile`, and `gaussianSeparationEvent_of_profile`. The energy tail uses the checked threshold `E ≤ N²/2` and preserves the frozen `N^{-3}` separation; all three results require `PathLossProfile`, not arbitrary `f`.
- Split Gaussian path-loss definitions and proved support verbatim out of `Loss/PathLoss.lean`; all nine retained statements/proof bodies were byte-checked unchanged. Added the typed Gaussian input predicates without strengthening them.
- Checks — independent strict rebuilds of both submitted packages, then full `lake build RieszChaos` succeeded with 19247 jobs. All 214 parsed declarations in the 22 new modules have exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, forbidden constructs or heartbeat overrides. m2's report was accepted as partial and its member stopped.
- **STATEMENT_ISSUE (literal CLT predicate):** `GaussianQuadraticCLTBound` still lacks `Φ = D.Φ` (constant `Φ` gives a deterministic counterexample), probability of `vlasovMeasure f 0`, and the test-family size bound `l ≤ C₆m⁶`. These defects were not patched silently.
- **OPEN:** empirical law/moment identification and replacement-error arithmetic; `quadRepError → 0`; pathwise transport/Hölder and bad-separation bounds; both path-loss headline theorems. m1 ended with artifacts not yet coordinator-verified.
- m4 continues the full-range exact-Coulomb `C/d` and `C/d³` estimates. Its short-time bounds are proved, but H1/residence time and Grönwall remain open; `exists_exactCoulombOperators` is not closed.


## 2026-12-25 — Empirical Gaussian law and replacement support

- Branch/code commit: `team-b/main` `ac2c0a1d46b1a1139a972035338349688971ee87`.
- Ported m1's ten ended-run modules from private `*Cubic` dependencies to canonical V3 (`sumNorm_v3`, `product_replacement_v3`). Added empirical X/Y law identification, zero means and coordinate covariances, covariance-`1+B` Gaussian moments, explicit majorants, abstract upper/lower quadratic replacement inequalities, and tube-operator eigenvalue bounds.
- Checks — clean strict rebuild of all ten modules against current production, then full `lake build RieszChaos` succeeded with 19267 jobs. All 122 production declarations have exactly `[propext, Classical.choice, Quot.sound]`; no declaration clashes, `sorryAx`, forbidden constructs or heartbeat overrides. The relevant `Loss/PathLoss` statement module is absent from the import closure.
- **OPEN:** this package does not contain a closing term for `GaussianQuadraticLossBound` or either path-loss headline. Still required are the backward-representative sixth-moment input, test-family size bound, replacement-error arithmetic and pathwise comparison. The literal CLT statement issues in the previous report remain unchanged.


## 2026-12-25 — Corrected Gaussian quadratic loss bound and sharp energy threshold

- Branch/code commit: `team-b/main` `9fb000b0d94b2abd594dab44fc075b1e7b1a76f3`.
- Proved `gaussianQuadraticLossBoundCorrected_of_profile` and `_eq`. The corrected auxiliary predicate adds exactly probability of `f₀`, `Φ = D.Φ`, and `l ≤ C₆m⁶`; the 03:23 orders explicitly authorize these corrections. The backward representative supplies the Y sixth moment, `M6 ≤ C N^(1/8)` gives replacement error `O(N^(-5/16))`, and small `N` are absorbed by the uniform constant.
- Updated `GaussianInitialEnergyTail` and its proof to the sharp `E > N²` event, and `gaussianSeparationEvent_of_initialEnergyTail` to upstream `minSeparationAtLeast_flow_of_energy_le`. The previous `N²/2` interface and factor-two loss are removed from the Gaussian path-loss modules.
- Checks — independent clean rebuild of the submission, then full `lake build RieszChaos` succeeded with 19273 jobs after the sharp update. All 10 corrected-loss declarations and 4 separation declarations have exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, forbidden constructs or heartbeat overrides. m1's corrected solution was accepted and its member stopped.
- **OPEN:** pathwise comparison, the CLT instantiation, `theorem_pathloss_gaussian`, and `theorem_pathloss_mixture`. The corrected support theorem is not represented as a proof of either headline.


## 2026-12-25 — Corrected Gaussian quadratic CLT

- Branch/code commit: `team-b/main` `e00f3d681867a14d676fd27efbc504eced27d211`.
- Proved `gaussianQuadraticCLTConclusion_proof`, `gaussianQuadraticCLTCorrected_proof`, and `gaussianQuadraticCLTCorrected_of_profile`, with both X and Y empirical CDF limits. The corrected predicate adds `0 < T`, probability, frame equality, `l ≤ C₆m⁶`, and the profile-discharged backward adjoint input.
- Derived `U_{τ,0}-1 = O(τ)` and tube covariance/operator-norm control from Duhamel. Proved `quadRepError → 0` with exact `N=n+1` bookkeeping and rate `O(N^(-49/125))`; finite initial segments are patched without changing the target sequence eventually.
- Checks — independent strict rebuild of all seven modules, then full `lake build RieszChaos` succeeded with 19287 jobs. All 61 declarations have exactly `[propext, Classical.choice, Quot.sound]`; no clashes, `sorryAx`, forbidden constructs or heartbeat overrides. The 225-module import closure excludes `Loss/PathLoss`. m2's corrected solution was accepted and its member stopped.
- **OPEN:** pathwise comparison and assembly of `theorem_pathloss_gaussian` / `theorem_pathloss_mixture`. This is the corrected auxiliary CLT, not a headline closure.


## 2026-12-25 — PARTIAL: exact-Coulomb H1 time-integral bound

- Branch/code commit: `team-b/main` `68d77ad78fbaf07c95fdf2e91b3172b3ccd28fa6`.
- Added `m4_H1`: the full symmetrised pulled-back kernel time integral is bounded by `B / softCutoffScale σ N`, uniformly for all times and phase points. Added the arc-length ball estimate, dyadic kinematic bound, Sturm separation/energy comparison, and the required weak-operator support. This closes the geometric H1 input, not `exists_exactCoulombOperators`.
- Split the 2940-line weak chain into five modules (967/408/633/752/270 lines), preserving all 145 declarations in order. Reduced operator heartbeat options from 800000 to 790000; H1 itself also compiles at 790000.
- Checks — complete 15-module clean strict rebuild, then full `lake build RieszChaos` succeeded with 19317 jobs. All 273 declarations have standard axioms (one is axiom-free); no clashes, `sorryAx`, forbidden constructs or statement-file import (`Soft/ExactCoulomb` absent from the 81-module closure).
- Build issue — Lake initially failed with system error 122 and an empty setup file; direct Lean compilation succeeded. The explicit cause was disk quota exhaustion. Removed only regenerable scratch artifacts and reran the full build successfully; no proof change was used to bypass it.
- **OPEN:** the `Pbound` Grönwall draft still has representation/integral-orientation errors and timeouts. Full-range `C/d`, full-range phase-derivative `C/d³`, and the frozen operator record remain unproved; the broken draft was not integrated.
- Writer assignments — `smy2f32fl/m3`: pathwise comparison. Exact-Coulomb continuation: Grönwall/Pkernel assembly from the now-integrated `m4_H1`; other idle nodes are not currently assigned.


## 2026-12-25 — Gaussian pathwise comparison package

- Branch/code commit: `team-b/main` `3006182716b7854c790c42ceabce3dbb04a41d83`.
- Proved `gaussianPathwiseComparisonTransportIntegralBound_of_profile` and `gaussianPathwiseComparisonGoodSetBound_of_profile`: change of measure, probability Hölder `(3/2,3)`, time Hölder `(3,3/2)`, joint measurability/Tonelli, and the exact `N^{-1/6+2γ/3} t (log N)^{2/3}` good-set bound.
- Proved the separate bad-separation estimate `gaussianPathwiseComparisonBadSetCrudeBound_of_profile`, order `(mN)^12 N^{-1/2}` with no fictitious factor `t`. The combined corrected bound `gaussianPathwiseComparisonBound_of_profile_of_smallTime` uses exactly `m² N^{-1/2} ≤ t N^{-1/6+2γ/3} (log N)^{2/3}` to absorb it.
- Checks — independent strict rebuild of all nine modules, then full `lake build RieszChaos` succeeded with 19335 jobs. All 69 declarations have exactly `[propext, Classical.choice, Quot.sound]`; no clashes, `sorryAx`, forbidden constructs or heartbeat overrides. The 230-module closure excludes `Loss/PathLoss`. m3's submission was accepted and `smy2f32fl` ended solved.
- **OPEN:** the old all-set predicate and its `t`-proportional bad-set form are not claimed. `theorem_pathloss_gaussian` and `theorem_pathloss_mixture` now require headline assembly and instantiation of the small-time/tube-family arithmetic.
- Writers — exact-Coulomb run `smy2hhxd7` continues the full-range `C/d` and `C/d³` bounds. Path-loss headline assembly is the next separate assignment.


## 2026-12-25 — Full-range exact-Coulomb `C/d` bound and conditional assembly

- Branch/code commit: `team-b/main` `0fab82b2b6a6c3f6a45005ebff466f46130efd9f`.
- Proved `m4_canonP_bounded_all`: `|m6CanonP hb hΦ N s t z z'| ≤ C / softCutoffScale σ N` on the whole soft time interval. Uses production H1, row/column `L¹` bounds, the `mul_def` representation repair, both time orientations and weighted-sup Grönwall with final factor `exp(4 CR T0)`.
- Added `m6_exists_exactCoulombOperators_of_phase_deriv_bound`: the frozen operator record is assembled from the new `C/d` theorem plus only the full-range phase-derivative `C/d³` hypothesis. **`exists_exactCoulombOperators` remains OPEN** pending exactly that field; the weaker `C/d⁴` result was not used.
- Checks — independent strict and warning-as-error rebuild, default heartbeats, then full `lake build RieszChaos` succeeded with 19341 jobs. All 17 declarations have exactly `[propext, Classical.choice, Quot.sound]`; no clashes, `sorryAx` or forbidden constructs. The 89-module closure excludes `Soft/ExactCoulomb`. m1's direction was accepted and its member stopped.
- Writers — `smy2hhxd7/m2` continues the full-range phase-derivative estimate. `smy2hnbaz` has one writer on `theorem_pathloss_gaussian` and one on `theorem_pathloss_mixture`; no other idle node is assigned.


## 2026-12-25 — `exists_exactCoulombOperators` CLOSED

- Branch/code commit: `team-b/main` `92d029a2ca74396444902e069af888debf197181`.
- CLOSED the frozen root directly by `RieszChaos.exists_exactCoulombOperators_proof hb hΦ`; only its proof body and import changed. Added the full-range derivative theorem `m2_canonP_fderiv_all` with `‖fderiv m6CanonP‖ ≤ C / d_N^3`, plus `m2_canonP_bound_all`, the short-time derivative support and the record assembly.
- Proof chain — the second-slot derivative has `L¹` bound `C_L/d_N` from the explicit `C/d_N |y|^{-2}` kernel estimate and `pushes_measure`. Differentiating the Volterra identity gives `Ap + 2CR H(u)`; scalar Grönwall in both time orientations closes the full-range derivative estimate. No weaker `C/d⁴` bound or short-time-only claim is used.
- Checks — independent strict and warning-as-error rebuild of all seven modules, then full `lake build RieszChaos` succeeded with 19353 jobs. All 56 support declarations and the frozen root `exists_exactCoulombOperators` print exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, clashes or forbidden constructs. Heartbeat options are at most 790000. m2 was accepted with `finish: true`; `smy2hhxd7` ended solved.
- **OPEN next:** `exactCoulomb_identity` and the two `exactCoulomb_softerror_bound_*` nodes. `smy2hnbaz` continues the two path-loss headlines; no other idle node is assigned.


## 2026-12-25 — PARTIAL: discarded exact-Coulomb error reduction

- Branch/code commit: `team-b/main` `f16bf496c0486a2e2b74d6e79c2256bfdbfb1832`.
- Proved the exact transport+pairing+quadratic decomposition, unconditional `C a/d` pairing bound, separate centring, terminal-supremum measurability and coarse `L¹` finiteness. Added `exactCoulomb_softerror_bound_discarded_of_nonpairing` and `nonPairingBound_of_separate_closed`, which give the frozen conclusion from the two residual non-pairing estimates.
- Checks — independent strict rebuild of all six modules, then full `lake build RieszChaos` succeeded with 19365 jobs. All 49 declarations have exactly `[propext, Classical.choice, Quot.sound]`; no clashes, `sorryAx`, forbidden constructs or statement-file import. m3 was accepted as a conditional reduction and stopped.
- **OPEN:** `ExactCoulombDiscTransportBound` and `ExactCoulombDiscQuadraticBound`. Required are the TeX `eq:softgrad` row-`L²`/time-increment estimates, dyadic terminal-time summation and the repeated-pair/centred-triple bounds. The record's pointwise `C/d³` derivative and fixed-phase initial-time differentiability do not by themselves supply these. The frozen discarded theorem is not closed, and the untruncated nonintegrable `|x|^{-4}` route was not used.
- Writers — `smy2joed8/m1` works on `exactCoulomb_identity` and `m2` on the truncated bound; `smy2kh1n6` continues the two path-loss headlines. No other idle node is assigned.


## 2026-12-25 — PARTIAL: exact-Coulomb identity and truncated-support integration

- Branch/code commit: `team-b/main` `72807a3e87c72911d632c50fd271f97eb38ca656`.
- Integrated ten coordinator-verified modules: four `ExactCoulombIdentity*` modules and six `M2*` modules. Only the m2 local import paths and one terminal blank line changed; all ten are reachable through `RieszChaos.lean`.
- Proved `hasDerivAt_exactCoulombLambda`, `exactCoulombLambda_eq_integral`, `ec_pairing_integral_eq_m`, `exactCoulomb_residual_formula_of_telescopes`, `ec_Pkernel_diagonal_zero`, and `soft_isOpenPosMeasure_vlasovMeasure_zero`. This is deterministic identity support, not closure of `exactCoulomb_identity`.
- Proved `exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback`, `kernelHSSq_truncatedQuadratic_eq`, and `kernelHSSq_truncatedQuadratic_le`. The unconditional `exactCoulomb_truncatedQuadraticAvgBound_proof` typechecks against m1's `ExactCoulombTruncatedQuadraticAvgBound`.
- Added dyadic terminal-supremum assembly and the conditional `exactCoulomb_softerror_bound_truncated_of_inputs`. An exact-type audit checks the closing term `D hTpos hT hzero hcont hmeas hinc` against the frozen conclusion; the four inputs remain open.
- Checks — every new module rebuilt from source with both strict options; full `lake build RieszChaos` succeeded with 19385 jobs. All 130 public declarations were audited through the root import and have exactly `[propext, Classical.choice, Quot.sound]`; 132 parsed declarations have no external name clashes. The six m2 modules are warning-free; the four m1 modules retain only their 26 style/deprecation warnings.
- The combined 117-module production import closure excludes `Soft/ExactCoulomb`. No forbidden constructs, production `#print axioms`, heartbeat overrides, blanket `import Mathlib`, or frozen-statement changes were introduced.
- OPEN: `exactCoulomb_identity` still requires telescoping, stopped change of measure, the one-particle and remaining supremum/quadratic bounds. The frozen truncated theorem still requires self-zero, continuity, measurability and the substantive increment estimate. The discarded transport/quadratic bounds also remain open.
- Writers — `smy2kh1n6` continues the Gaussian and mixture path-loss headlines. No new exact-Coulomb run was started for this integration.


## 2026-12-25 — `theorem_pathloss_gaussian` CLOSED

- Branch/code commit: `team-b/main` `f12d5d6ca23dc9862405318e90f1ef1b59554851`.
- CLOSED the frozen root directly by `theorem_pathloss_gaussian_closed hbase`; only its proof body and import changed, and the statement bytes were mechanically compared unchanged. Added 17 modules with the finite-horizon bound, finite-scale CLT/transfer bounds, and both finite/infinite-`λ` liminf cases.
- Proved `pathLossFiniteBound_gaussian_exists`, `gaussian_liminf_common`, `gaussian_liminfTV_finite`, `gaussian_liminfPathMax_finite`, and the closing theorem. `pathLoss_infiniteLambda_gaussian` is consequently unconditional as well.
- Checks — independently rebuilt the submitted chain and then every production module from source with both strict options; full `lake build RieszChaos` succeeded with 19419 jobs. The actual frozen `RieszChaos.theorem_pathloss_gaussian`, its closing helper, all four principal support results, and `pathLoss_infiniteLambda_gaussian` print exactly `[propext, Classical.choice, Quot.sound]`.
- The proof closure contains all 17 local modules and 263 `RieszChaos` modules but excludes `Loss/PathLoss`. All 88 declarations are clash-free; no `sorryAx`, forbidden constructs, blanket `import Mathlib`, or production `#print axioms` occurs. The five large declarations have local `set_option maxHeartbeats 700000 in`; there are no file-wide heartbeat overrides.
- Diagnostics — the 17 modules have 65 style/deprecation warnings but no errors or `sorry` warnings. The previous `PathLoss.lean:80` Gaussian `sorry` warning is gone; line 104 is the remaining mixture node.
- Verdict — `smy2kh1n6/m1` was accepted after the independent checks and stopped; `smy2kh1n6/m2` continues `theorem_pathloss_mixture`.
- OPEN: `theorem_pathloss_mixture`, hence the combined `theorem_pathloss`, remains open. Exact-Coulomb identity and soft-error nodes are unchanged by this commit.


## 2026-12-25 — Verified mixture support; M1–M5 continue

- Branch/code commit: `team-b/main` `011e4c9c7ee3ef6ab58ea64cd092df00264324cc`.
- Compiled the four requested drafts independently from source and printed axioms. `MixBounds.lean` does not exist; the current file is `MixtureBounds.lean`, whose seven declarations were audited instead.
- Kept from `MixtureFiniteBound`: `tendsto_nat_rpow_neg`, `mixture_referenceOneParticle_measurable`, `mixture_referenceOneParticle_nonneg`, `mixture_referenceOneParticle_pos`, `measureReal_mono_ae'`, and `mixture_finiteBound_uniform`.
- Kept from `MixtureCLT`: `empiricalScale_sq_mul_sqrt`, `rpow_mul_empiricalScale_le_one`, `mixtureQuadraticCLTX_core_eventually`, and `mixtureQuadraticCLTX_general`.
- Kept from `MixtureBounds`: `isCbOneBound_mono'`, `mixtureBackwardFamily`, `mixtureBackwardFamily_spec`, `mixtureBackwardFamily_empiricalField_ae_eq`, `integrable_mixture_pathwise_sum`, `mixture_goodPath_bad_prob_le`, and `mixture_quadraticForm_close_on_goodPath`.
- Audited the successful `MixtureLiminfCommon` prefix: `standardNormalCDF_neg`, `eventually_log23_le_rpow`, `tendsto_rpow_neg_mul_log23`, `gaussLimA`, `gaussLimThr`, `gaussLimB`, `gaussLimS`, `gaussLimDX`, `gaussLimEY`, and `mixtureLimH`. The first nine already exist in `GaussianLiminfDefs`; only `mixtureLimH` was added, in `MixtureLiminfDefs.lean`.
- EXCLUDED `mixture_liminf_common`: the full file does not elaborate (`T` cannot be inferred for `mixtureLimH`, and `eventually_gaussianHeadlineM_facts` is missing from imports). It was not pushed as a result. Deleted the two renamed Gaussian copies `MixtureHeadline.lean` and `MixtureLiminfFinite.lean`.
- Integrated the mixture-specific support closure without parallel Gaussian support copies. Removed the duplicate `m3p_Bcrude_le`, split `M2MixLoss` into `M2MixLossCore`/`M2MixLoss`, and used declaration-local heartbeat limits (790000 for the loss core, 700000 for the finite bound).
- Checks — all 20 new production modules rebuilt with both strict options; full `lake build RieszChaos` succeeded with 19459 jobs. All 79 new declarations print exactly `[propext, Classical.choice, Quot.sound]` through the root import, with no external name clashes. Their 297-module closure excludes `Loss/PathLoss`. Only style/deprecation warnings remain.
- This is support, not closure of `theorem_pathloss_mixture`. M3/M4 interfaces are now posted by `smy2pmnh6/m1`; M5 is building the four generic assembly modules against them. The other members continue `exactCoulomb_identity`, `eq:softgrad`, and `lemma_sign`.


## 2026-12-25 — M1–M4 Gaussian/mixture coupling CLOSED

- Branch/code commit: `team-b/main` `af7a358246583d846345b6f936e5d0d0938deca1`.
- Accepted `smy2pmnh6/m1` after independently rebuilding the four core modules and auditing all 37 declarations. Added `MixtureCoupling`, `MixtureTransfer`, `MixtureUpperTransfer` (renamed to avoid overwriting the existing `MixtureCLT`), and `MixtureGaussLimDX`.
- M1: `mixture_coupling_exists` gives both reference-law marginals and expected differing-label count at most 1. M2 supplies the vector-difference/Markov bounds, Gaussian second moment and quadratic-form transfer bound.
- M3: `mixture_quadraticLoss_transfer` has `Cerr` before `W` and proves `Q_mix{P>5S/12} ≤ Q_gauss{P>S/3} + Cerr N^(-1/250)`. M4 gives general CDF/upper-tail transfer and `mixture_gaussLimDX_tendsto`, with the fixed positive eventual matrix-energy lower bound required for normalization.
- Checks — strict source rebuild of the submitted and production modules, full `lake build RieszChaos` succeeded with 19467 jobs; all 37 declarations have exactly `[propext, Classical.choice, Quot.sound]`, no name clashes or warnings. The production closure excludes `Loss/PathLoss`.
- M5's optional `MixtureInputs` closing adapter is NOT yet integrated; it must be audited against M5's reviewed generic modules. `theorem_pathloss_mixture` remains open until then. The other four members continue M5, exact-Coulomb identity, `eq:softgrad`, and `lemma_sign`.


## 2026-12-25 — `theorem_pathloss_mixture` and combined `theorem_pathloss` CLOSED

- Branch/code commit: `team-b/main` `87ab6cfc03b520905cf848181561d21f5d245351`.
- Accepted `smy2pmnh6/m5` after independently rebuilding its full generic package and M1 bridge. Replaced the four production assembly modules (`GaussianFiniteMain`, `GaussianLiminfCommon`, `GaussianLiminfFinite`, `GaussianHeadline`) with the generic `ref`/`W` implementations; the old Gaussian-only versions were not retained as a parallel proof layer.
- CLOSED `theorem_pathloss_mixture` directly by `theorem_pathloss_mixture_closed hbase`. Its constants are chosen before `W` and depend only on the profile and `M`, using M3 `MixtureQuadLossUniform` and M4 `RefLiminfCLTInput` from the accepted coupling/transfer package.
- Updated the Gaussian proof body to the generic instantiation `theorem_pathloss_gaussian_closed_gen hbase`; the combined `theorem_pathloss` now closes by its existing pair constructor. Both `pathLoss_infiniteLambda_gaussian` and `pathLoss_infiniteLambda_mixture` are unconditional.
- Checks — rebuilt all 15 changed/new modules from source with both strict options, then full `lake build RieszChaos` succeeded with 19489 jobs. `PathLoss.lean` has no remaining `sorry` warnings. All three frozen statement texts were mechanically compared unchanged.
- Root audit — all 55 generic declarations plus the three frozen theorems and the two infinite-lambda corollaries (60 declarations total) have exactly `[propext, Classical.choice, Quot.sound]`. No external name clashes; the 295-module closing closure excludes `Loss/PathLoss`. Only style/deprecation warnings remain.
- `theorem_pathloss_gaussian`, `theorem_pathloss_mixture`, and `theorem_pathloss` are therefore all closed. M1/M5 members were accepted and stopped; `smy2pmnh6` continues with three members on `exactCoulomb_identity`, `eq:softgrad`, and `lemma_sign`.


## 2026-12-25 — PARTIAL: exact-Coulomb identity support and explicit open inputs

- Branch/code commit: `team-b/main` `5bf08d65c6c87b3803995a2f04604db1a7a7160e`.
- Integrated 11 `EC*` support modules. Proved unconditionally `exactCoulomb_stoppedChangeOfMeasure_proof` (plus ENNReal level-event forms), `exactCoulomb_oneParticleL1Bound_proof`, `exactCoulomb_discardedQuadraticAvgBound_proof`, `ecHorizonCompatible_proof`, `exactCoulombRHS_zero`, and `ecQuadDiscSup_measurable`.
- Added the telescoping reduction, rate arithmetic, global envelope, fixed-time and global stopped-remainder assembly, and three conditional closing terms ending in `exactCoulomb_identity_of_explicit_inputs` with `γ = ecGammaStar σ`.
- REJECTED the submission as a proof of the frozen `exactCoulomb_identity` because 13 hypotheses remain undischarged: `ExactCoulombPkernelPathFTC`, `ExactCoulombPairingSplit`, `ExactCoulombQuadraticPathIntegrable`; the four truncated-L² inputs; `ExactCoulombDiscNonPairingBound`; both quadratic terminal-supremum bounds; `EcGlobalPathIntegrable`; `hJointMeas`; and `EcGlobalTermMeasurable`. The member continues once on these actual gaps.
- First open analytic input: joint path FTC/regularity for `Pkernel`, with pairing split and quadratic path integrability. The truncated increment estimate is assigned to the parallel `eq:softgrad` member. Last compiling file: `ProofsB/ECClosing.lean` (all 11 modules compile; there is no failing Lean file to hide behind).
- Checks — independent rebuild of the submission and all production modules with both strict options, then full `lake build RieszChaos` succeeded with 19511 jobs. All 62 public declarations have exactly `[propext, Classical.choice, Quot.sound]`, no external name clashes or forbidden constructs; the closure excludes `Soft/ExactCoulomb`. Only style/deprecation warnings remain.
- The frozen root is unchanged and still open. The other members continue `eq:softgrad` and `lemma_sign`.


## 2026-12-25 — PARTIAL: final exact-Coulomb support from `smy2pmnh6`

- Branch/code commit: `team-b/main` `5a473553f6f239316690a1d5d2529fc51a64b467`.
- Integrated nine further verified modules. Proved `exactCoulombPairingSplit_proof` and `exactCoulombTruncatedSelfZero_proof`, reducing the conditional identity from 13 to 11 inputs. Also proved `exactCoulomb_Pkernel_eq_canon`, the explicit continuous initial-time derivative/FTC, `physicalKernel_hasDerivWithinAt`, and `exactCoulombTruncatedMeasurable_soft`.
- **STATEMENT_ISSUE:** `ExactCoulombTruncatedMeasurable D T` quantifies over every `t : ℝ`, but every `ExactCoulombOperators` constraint on `Pkernel N s t` is restricted to the soft time box. Modifying `Pkernel` arbitrarily/non-measurably outside that box preserves the setup and frozen conclusion while violating the predicate. The auxiliary predicate was NOT changed; the soft-terminal version is supplied instead, and the M2 dyadic assembly must be restricted or the operator record strengthened.
- The conditional `exactCoulomb_identity_of_explicit_inputs'` still requires: `hFTC`, `hQint`, `hCont`, `hTMeas`, `hInc`, `hRes`, `hQuadTruncSup`, `hQuadDiscSup`, `hInts`, `hJointMeas`, and `hTermMeas`. The main structural gap for FTC/continuity is joint time continuity of the canonical kernel's phase derivative; the increment and terminal-supremum estimates remain substantive.
- Checks — rebuilt all 20 submitted modules from source, then all nine new production modules with both strict options; full `lake build RieszChaos` succeeded with 19529 jobs. All 38 new public declarations have exactly `[propext, Classical.choice, Quot.sound]` through the root import, with no external name clashes; their 172-module closure excludes `Soft/ExactCoulomb`.
- `eq:softgrad` remains unproved: the member left row/shell/Volterra estimates and `DiffRow.lean`, but no target increment theorem and no coordinator-verified final package. `lemma_sign` remains open after the verified integrability, `r=0`, reduction, and single-pair `r=1,u=0` support; the forest/Jacobian and switch/visit estimates are missing.
- `smy2pmnh6` ended with M1–M4 and M5 accepted. The exact-Coulomb identity was not accepted, and no replacement swarm was started after the run ended.


## 2026-12-25 — `exists_zeroEmpiricalLimitModel` CLOSED; I1 replacement running

- Branch/code commit: `team-b/main` `1981c3edfbdf3d3c98093f56fceb8ffb76deda44`.
- Accepted `smy2x23d0/m5` for this node after independently rebuilding its five modules and checking the exact production adapter. Added a scalar fourth-moment Kolmogorov–Chentsov theorem, isonormal/adjoint L² estimates and the measurable continuous empirical model. Replaced only the frozen `sorry` in `Variants/ZeroDensity.lean`; the statement bytes are unchanged and the actual root prints `[propext, Classical.choice, Quot.sound]`.
- Supporting reductions (not headline closure): `exists_continuousLimitModel_of_scalar` leaves the scalar second-chaos/trace-log continuity input, and `strongProfile_to_flatProfile` / `exists_flatProfile_of_exists_strongProfile` reduce the two profile nodes to one local existence problem.
- Checks — full `lake build RieszChaos` succeeded with 19539 jobs. All 33 new public declarations have standard axioms and no external name clashes; the 164-module proof closure excludes `Variants/ZeroDensity`. Only style/deprecation warnings remain.
- Replacement `smy2yl7t9` is running for the remaining I1 chain: nonzero local strong/flat profile existence, flat weighted Dyson machinery, the general-alpha strict-loss layer, and scalar HS time regularity for `exists_continuousLimitModel`; then `lemma_mid` and `lemma_micro_*`.
- Last compiling submitted file: `StatementCheck.lean`. First open analytic input: a nonzero classical `IsClassicalVlasovOnInterval` solution with smooth Schwartz/log-derivative bounds. The small-time HS-only route to `strict_loss_of_independence` was not repeated.


## 2026-12-25 — `exists_adjointRepresentative_flat` CLOSED; next I1 replacement running

- Branch/code commit: `team-b/main` `8046fc00212be860a9c2a713e5c6ecb4f5f8819b`.
- Accepted `smy2yl7t9/m1` after independently rebuilding its flat `genAct`, backward Dyson and adjoint-identification modules and checking the exact production adapter. Closed the frozen root by `RieszChaos.I1.exists_adjointRepresentative_flat_I1 hα1 hαmax hf D φ`; statement bytes unchanged and the actual root prints standard axioms.
- The proof uses flat `velGrad`/`fc_linearisedKernel_lintegral_bound` and `fc_linKernel_prod_integrable`, the backward Dyson series, `flat_inner_genAct_eq`, and Grönwall uniqueness against the adjoint propagator. No `BaseProfile`, positivity or unbounded-score assumption is introduced.
- Split the 1131-line submission into `FlatAdjointCore.lean` (908 lines) and `FlatAdjoint.lean` (251 lines), preserving every declaration. The two Dyson heartbeat overrides remain declaration-local at 790000.
- Checks — full `lake build RieszChaos` succeeded with 19547 jobs. All 50 support declarations and the frozen root have exactly `[propext, Classical.choice, Quot.sound]`; the proof closure excludes `Variants/ZeroDensity`. A separate production-only audit confirmed no stale pre-closure `.olean` was used. Only style/deprecation warnings remain.
- Replacement `smy2zjslh` is running. Remaining I1 inputs: local strong-profile existence (also closes flat by the proved implication), the general-alpha strict-loss layer, and scalar HS time regularity for `exists_continuousLimitModel`; then `lemma_mid` and `lemma_micro_*`. The newest orders point to the proved local classical thermal example in Part F for the existence argument.
- Last compiling submitted file: `StatementCheck.lean`. The small-time HS-only strict-loss route was not repeated.


## 2026-12-25 — Clamped truncated measurability; identity reduced to 10 inputs

- Branch/code commit: `team-b/main` `23dc2b185ae0e930d17b5aa090b27e6b86dc1242`.
- Applied the 11:34 ruling to the auxiliary `ExactCoulombTruncatedMeasurable`: it now quantifies `t ∈ Set.Icc s T`, not every real `t`. Added `dyadic_terminalSup_l2_le_clamped`, which applies chaining to the clamped process and preserves the restricted error on `[s,T]`. No frozen theorem or operator record changed.
- Proved `exactCoulombTruncatedMeasurable_restricted_soft` and `exactCoulombTruncatedMeasurable_of_soft`, and used the existing full `exactCoulombTruncatedMeasurable_soft` to discharge `hTMeas`. The new `exactCoulomb_identity_of_explicit_inputs_clamped` has exactly ten inputs: `hFTC`, `hQint`, `hCont`, `hInc`, `hRes`, both quadratic suprema, `hInts`, `hJointMeas`, and `hTermMeas`.
- Checks — independently rebuilt the candidate and both new modules with both strict options, then full `lake build RieszChaos` succeeded with 19551 jobs. All five audited declarations have exactly `[propext, Classical.choice, Quot.sound]`.
- Replacement swarm `smy311qmr` is running E1–E4/I2 from the previous endpoints. The clamp was completed by the prior E1 member and integrated by the coordinator; it is not represented as a proof of `exactCoulomb_identity`.


## 2026-12-25 — E3 row, dyadic, Schur and shell estimates CLOSED

- Branch/code commit: `team-b/main` `a58dccd55dc0eebc140942b0fec64f2f5ed59b70`.
- Proved `RieszChaos.ProofsB.E3.eq_softgrad_row` and `eq_softgrad_row_Pkernel` (TeX 3146(i)), `eq_softgrad_dyadic` (step 2), `eq_softgrad_schur` (step 3), and conditional `eq_softgrad_shell_short` (step 1 with the position Taylor/measurability/continuity hypotheses).
- Integrated the complete dependency closure in 30 `ProofsB/E3/` modules. Split `SoftGrad` into six declaration-boundary modules and `SchurProof` into prelude/main modules; the previous `RowBound` module-path collision is avoided by the `E3/` directory.
- Checks — independently rebuilt all 30 modules with both strict options, then full `lake build RieszChaos` succeeded with 19611 jobs. All 144 declarations have exactly `[propext, Classical.choice, Quot.sound]` through the root import. Only style/deprecation warnings remain; heartbeat overrides are declaration-local at 790000.
- Remaining E3 work: instantiate the actual pointwise shell bound and its measurability inputs, prove the source-gradient estimate, and assemble `eq_softgrad_grad` / `eq_softgrad_grad_Pkernel`. The conditional shell theorem is not represented as the final gradient estimate.
- Replacement swarm `smy318qih` is running E3/E4 and PLAN-MICRO S1/S2/S8. The chief has taken the other E1/E2 inputs, so those are not duplicated here.


## 2026-12-25 — Zero-offset sign estimates CLOSED; general `lemma_sign` still open

- Branch/code: `team-b/main` `e256006e40b7a8f0a9aa218daee0ff010bb13ecd`; main-merge/root-import sync `40e433dd048d74c4dc53bb542a5b70fa61c91395`.
- Proved `lemma_sign_at_zero_offsets` and its absolute-value core for arbitrary `r ≤ 64` and arbitrary disjoint valid pair/triple families, plus `lemma_sign_single_pair_zero`, `initial_triple_integral_le`, both switch/product-law visit bounds, and `relative_visit_curve_bound`. The volume form correctly retains `1 + ‖velocity zi‖`; the product-law bound is uniform after profile integration.
- Split the structural prefix of `Estimates/Sign` into `SignDefsPart1`, `SignDefsPart2` and an umbrella. All 1040 nonblank moved lines are preserved exactly; the complete Lemma 9/later-node suffix is byte-identical to its pre-split text. No frozen statement changed.
- The arbitrary-offset frozen `lemma_sign` remains open: the probabilistic good set and the general-offset forest/Jacobian/visit estimates are not claimed. The zero-offset corollary is support, not a proof of that theorem.
- Checks — rebuilt all three definition modules and all 15 proof modules from source with both strict options. After merging `omm/main` and correcting the root-import merge result, full `lake build RieszChaos` succeeded with 19583 jobs. All 145 new public declarations use only standard axioms; the 12 principal declarations print exactly `[propext, Classical.choice, Quot.sound]`.
- Replaced the superseded M1–M3/S8 allocation per the 13:52 orders. Current `smy32832y` has eight members on E3, E4, S1, S2, N1, N2, scalar KC `p=4,q=2`, and strong-profile local existence.


## 2026-12-25 — Second-chaos comparison and scalar KC support CLOSED

- Branch/code: `team-b/main` comparison `de587bf18e64a0fb0d061983c04fb479481759df`; scalar KC `61525735c5c6239d2329c3bfc4f908da6c68ea05`.
- Proved `RieszChaos.I1.secondChaos_l2_sub_le` and `secondChaos_l4_sub_le` uniformly over arbitrary spectral resolutions of HS operators `A,B`, with bounds by `hsNorm (A-B)^2` and its square. The proof uses a common finite orthonormal envelope, symmetric-matrix diagonalization, threshold truncations, and L²/Fatou limits.
- Split the two accepted comparison sources into seven `ProofsB/I1Compare/` modules, all below 450 lines. Every declaration/comment line is preserved exactly once, apart from removing one trailing space. All 78 declarations use only standard axioms; the five principal comparison declarations print exactly `[propext, Classical.choice, Quot.sound]`.
- Proved `exists_continuous_modification_scalar_sq` and its `AEMeasurable` form for `E|X_s-X_t|^4 ≤ C|s-t|²` on `[0,T]`. The 328-line production source is byte-identical to the independently reviewed copy; all five KC declarations print exactly the three standard axioms.
- Checks — independent strict rebuilds of all submissions, strict production compilation, and full `lake build RieszChaos` after the latest `omm/main` merge: 19599 jobs. No frozen statement changed.
- These are support results, not closure of `exists_continuousLimitModel`. Its remaining analytic inputs are a uniform two-endpoint HS modulus for `A_t` and time regularity of `m(A_t)`; the comparison and KC layers then supply the required scalar continuous modification.
- `smy32832y/m7` accepted for KC; the other seven members continue E3/E4/S1/S2/N1/N2/strong-profile work.


## 2026-12-25 — N1 midpoint transport algebra CLOSED

- Branch/code: `team-b/main` `be38187260fa75077112c5c0c89e434049101d10`.
- Proved the moving weighted-interval FTC and `D0P_impulseA_eq(_on) : D_0 A = U - R_{ik}`, the Newton/Vlasov pair-kernel chain rules, the shifted-velocity decomposition with the `-t·∇_{x_i}p^+` term, `mid_algebra_identity`, and `mid_algebra_identity_sum` over ordered distinct triples (TeX 1051–1066). The seven modules are under `ProofsB/N1/`, all below 450 lines.
- Checks — independent clean rebuild with both strict options, production compilation after qualifying only the import paths, and full `lake build RieszChaos` after the latest `omm/main` merge: 19613 jobs. All 49 public declarations use only standard axioms; the root algebra/FTC declarations print exactly `[propext, Classical.choice, Quot.sound]`. No forbidden declarations and no frozen statement change.
- N1 is closed; N2 and the later midpoint estimates remain separate, and `lemma_mid` is not claimed. The remaining regularity inputs are explicit differentiability/continuity hypotheses, not new analytic bounds.
- `smy32832y/m1` accepted. Its replacement `smy33y0yy` takes the 14:22 priority of a uniform two-endpoint HS modulus for `A_t`; the trace-log job `smy32tjjn` continues separately.


## 2026-12-25 — Trace-log regularity reduced to the single HS modulus

- Branch/code: `team-b/main` `6af69f2f3f94e79e29f70494cd42a6bae7453fe7`.
- Proved `traceLog_modulus_of_HS_modulus` from the one explicit input `CovarianceDefectHSModulus D`. Unconditional support includes uniform forward/backward/general propagator bounds, `spectral_gap_uniform`, `hsNorm_A_uniform_bound`, `A_t_opNorm_lipschitz`, and the abstract perturbation estimate `abs_m_sub_le_hsNorm` via Klein convexity and diagonal Cauchy–Schwarz.
- Combined this with the integrated second-chaos comparison and scalar KC theorem to prove `exists_continuous_modification_scalar_limit_of_HS_modulus` and the local-copy `exists_continuousLimitModel_of_HS_modulus`. This reduces the continuous-model problem to the single HS modulus already assigned to `smy33y0yy`; it does **not** close the frozen `exists_continuousLimitModel`.
- Checks — independently rebuilt all three modules with both strict options, then compiled the production copies under `ProofsB/I1TraceLog/`; all are below 450 lines. Full `lake build RieszChaos` after the latest `omm/main` merge succeeded with 19619 jobs. All 24 public declarations use only standard axioms; the six principal declarations print exactly `[propext, Classical.choice, Quot.sound]`.
- `smy32tjjn/m1` accepted and its run ended. Replacement `smy34oeyh` takes S3 (`eq:good`), using exact S1/S2 inputs as hypotheses where necessary.


## 2026-12-25 — Local Lagrangian Riesz solution; strong/flat profiles still open

- Branch/code: `team-b/main` `5db4b6a35f77f1297df806e80a7b40d9f62357e3`.
- Proved `sp_exists_field_transport` (given-field C¹ characteristics, measure preservation, transported positive C¹ probability density and transport identity), the short-time contraction and `sp_exists_fixedField`, and `sp_exists_lagrangianSolution` for every `1 < α < 2`: a nonzero positive local probability density with the Lagrangian identity and self-consistent Riesz field on `[0,spTau]`.
- Integrated all 13 modules under `ProofsB/StrongProfile/`, each below 450 lines. Independent strict rebuild and production build passed; full `lake build RieszChaos` succeeded with 19645 jobs. All 87 public declarations use only standard axioms; the six principal declarations print exactly `[propext, Classical.choice, Quot.sound]`.
- This is partial support, not `exists_strongProfile` or `exists_flatProfile`. Open: classical C¹ regularity of the fixed field, extension from `spTau ≤ 1/4` to the required time strip, all-order Schwartz/log-derivative bounds, and the Coulomb endpoint `α = 2`.
- `smy32832y/m8` accepted as verified support. Replacement `smy34upmq` takes the first regularity gap: joint C¹/derivative bounds for the fixed field via the Gaussian-decaying convolution bootstrap.


## 2026-12-25 — `exists_continuousLimitModel` CLOSED

- Branch/code: `team-b/main` `451e72a46d683349c95a51b720d633dfb758a3db`.
- Proved the uniform two-endpoint covariance-defect modulus `covarianceDefect_modulus(_rpow/_ordered)` from `BaseProfile` and `LinearisedData`: arbitrary-endpoint shell estimates, dyadic/far-centring kernel primitive, `HSVolterra`, and the propagator cocycle. Integrated the three modules under `ProofsB/CovarianceModulus/`.
- Applied this input to the previously integrated trace-log, second-chaos comparison and scalar KC chain, then transported the resulting local `I1ContinuousLimitModel` to the actual `ContinuousLimitModel`. Replaced only the frozen `sorry` in `Main/TheoremProcess.lean`; the theorem statement is byte-identical to its prior text and `hstrong` remains an unused frozen hypothesis.
- Checks — independent strict rebuild of all three new modules and the actual closing adapter. Full `lake build RieszChaos` after the latest `omm/main` merge succeeded with 19651 jobs. All 17 new public declarations use only standard axioms; the frozen root and the three covariance-modulus variants print exactly `[propext, Classical.choice, Quot.sound]`.
- `smy33y0yy/m1` accepted and its run ended. This closes the continuous-limit existence node, not `theorem_process` or either strong/flat profile existence node. Replacement `smy35d4mg` takes S4 (`eq:links`). E4 was also replaced after exhaustion by `smy3569u3`, starting from `QuadTruncSup5.lean` and the first missing increment link.


## 2026-12-25 — N2 row L¹/L² bounds CLOSED; remaining N2 components assigned

- Branch/code: `team-b/main` `2e9eb67fa463f0eecab948d90dc1c900f8919426`.
- Proved `RieszChaos.N2.n2_row_L1` and `n2_row_L2` for both the triangular `n2A` and unnormalised `n2LU`, with both row/column directions and integrability, uniform over compact-shell scale data, `z ∈ K`, and `s ∈ [0,T]`. Bounds use exactly `midC1 = L B^(1+d)` and `midC2 = √L B^d`, with only arbitrary `N^η` losses.
- Integrated 16 modules under `ProofsB/N2/`; split `N2Visit` at a declaration boundary. `N2RowL2` (612 lines) and `N2RowL2Raw` (517 lines) remain larger single-proof modules rather than risking a proof rewrite.
- Mechanically separated the existing scale prefix of `Estimates/Mid.lean` into six definition modules. All moved chunks and the frozen `lemma_mid` statement are byte-identical. `N2Scales` now imports only the definition layer, not `Estimates/Mid` or `Estimates/Micro`.
- Checks — independently rebuilt all 16 modules with both strict options, production strict builds, and full `lake build RieszChaos` after the latest `omm/main` merge: 19699 jobs. All 105 public declarations use only standard axioms; the four principal row theorems print exactly `[propext, Classical.choice, Quot.sound]`.
- This is partial N2, not `lemma_mid`. The row bound of `∂_v A` and both force-weighted bounds remain open. `smy35i4lj` takes the derivative row bound; S2 was replaced after exhaustion by `smy35hont`, starting from `S2SpeedInt.lean` and `s2_conditional_Q_close`.


## 2026-12-25 — S1 prediction-force estimates CLOSED

- Branch/code: `team-b/main` `d7ee11a1d28f9a9b610bf0d7ae4b6fea252e8828`.
- Proved the complete `eq:curl` package: formula and support below `B_l`, equality with `K` beyond `2B_l`, zero velocity divergence, scale/radius estimates, pointwise bounds, and first derivative bounds. `predictionQ_norm_le` uses the sharp global `C |Y|^(-α)` form; the transition and plan-weight forms, and `predictionQ_sub_rieszKernel_norm_le` with its necessary `B ≤ |Y|` hypothesis, are proved separately.
- Integrated 16 production modules under `ProofsB/S1/` and split `RadiusGrad` at a declaration boundary. `TransitionBound` remains a 667-line single-proof module. The new declarations `predictionP_pos_s1` and `predictionTheta_le_one_s1` are renamed only to avoid collisions with different existing sign lemmas; no statement was weakened.
- Checks — independently rebuilt all 16 modules with both strict options and the exact-statement audit; production full `lake build RieszChaos` after the latest `omm/main` merge succeeded with 19731 jobs. All 104 public declarations use only standard axioms; the principal curl/divergence/pointwise/derivative declarations print exactly `[propext, Classical.choice, Quot.sound]`. Heartbeat overrides are declaration-local at 400000/600000.
- S1 is closed; S2 and `lemma_sign` are not claimed. `smy32832y` ended with five accepted packages (KC, N1, strong-profile support, N2, S1). E3 was replaced after exhaustion by `smy35z8vi`; `smy368hoe` takes S6 forest/Jacobian integration.


## 2026-12-25 — Classical local Riesz solution and C¹ regularity layer

- Branch/code: `team-b/main` `bd7d5061d25a1c7d70b4a89d7ad79aec44cb5dd4`.
- Proved `spConv_contDiff`: the Riesz convolution of a continuous Gaussian-decaying density is spatially C¹, with the derivative given by the kernel derivative and an explicit uniform bound. Added time/joint continuity, regularised-kernel limits, and `sp_exists_fixedField_transportContDiff` with fixed-point/self-consistency preserved.
- Added `sp_exists_classicalSolution`: an actual `IsClassicalVlasovOnInterval α (spTau α hα hα2 - 1) f` for every `1 < α < 2`, hence a classical solution on `[0,spTau]`. The proof uses the positive Gaussian transport construction, field integrability, and the Vlasov equation with the self-consistent Riesz field.
- Checks — independently rebuilt all three convolution modules and the classical adapter with both strict options; full `lake build RieszChaos` after the latest `omm/main` merge succeeded with 19739 jobs. All 47 new public declarations use only standard axioms; the three principal declarations print exactly `[propext, Classical.choice, Quot.sound]`. The adapter has a declaration-local 400000 heartbeat override.
- `smy34upmq/m1` accepted and ended. This closes the classical-regularity gap, not `exists_strongProfile` or `exists_flatProfile`: interval length, all-order Schwartz/log-derivative bounds, and `α = 2` remain open. Replacement `smy36mv1e` takes the time-strip extension. E3/E4 remain the highest-priority open exact-Coulomb inputs and are assigned to `smy35z8vi` and `smy3569u3`.


## 2026-12-25 — E4 increment decomposition support

- Branch/code: `team-b/main` `0afbeecedb13476ce85897f03c28573cfb7a3a19`.
- Proved `inde_l2_decomp`: normalized distinct-triple second moment bounded by the `6/N` residual term and `2∫q²`, with the pair projection and its centred residual identified. Instantiated it for the three-particle dot kernel in `tripleDot_l2_decomp`, using the correct row/column Cauchy–Schwarz roles.
- Proved `empiricalMean_sq_le` and `orderedPair_decomp_residual`: the centred empirical mean has the `N⁻¹∫f²` bound, and the ordered off-diagonal pair residual has the explicit `N⁻²` factor. `pairCenteredKernel` expands to `h-row-col+overall`, with the `(N-1)/N` projection term as required.
- Integrated all three modules under `ProofsB/E4Inc/`. Independently rebuilt the `IndAPi/IndA2/IndA3/IndEAbsA/IndEAbs` dependency chain and then all submissions with both strict options. Full `lake build RieszChaos` succeeded with 19757 jobs. All 11 public declarations use only standard axioms; the four principal declarations print exactly `[propext, Classical.choice, Quot.sound]`.
- These are support components, not `ExactCoulombTruncatedIncrementBound`, `hRes`, or either quadratic-supremum bound. `smy3569u3/m1` accepted and ended. Replacement `smy36v18j` takes only hInc and its physical-kernel bridge; E3 remains assigned to `smy35z8vi`.


## 2026-12-25 — S4 prediction links and S6 forest/Jacobian support CLOSED

- Branch/code: `team-b/main` `156537b950534177d7043c29252821347d363723` (17 source modules plus root imports; generated build artifacts are excluded). Latest `omm/main` merged before reporting.
- S4/`eq:links`: proved `prediction_eq_links_velocity`, `prediction_eq_links_step`, their first-derivative forms using integrated S1 `predictionQ_fderiv_le`, and `prediction_eq_links_step_of_scaled_close` with `K_M = 9`. The bound has the exact scaled `(b'/l)^(j-1) H^l` weight; also integrated row controls, scale arithmetic, omission, Faà di Bruno and parameter-integral support in `ProofsB/S4/`.
- S4 is not an unconditional `lemma_sign`: higher-order `PredictionScaledForceDerivInput`, `ScaledPathDerivInput`, and documented smoothness/measurability inputs remain explicit. `S4GoodDefs.lean` is byte-identical to the running S3 `GoodDefs.lean`; a future S3 integration must deduplicate this predicate source.
- S6: accepted `smy368hoe/m1` and integrated `ProofsB/S6/{Core,Piola,Integration}.lean`. Proved the cycle/forest cofactor support identities, inverse-Jacobian derivative, Piola/log-Jacobian identity, compact-support integration by parts, and change of variables. This is the general package, not its predicted-path instantiation or the frozen arbitrary-offset `lemma_sign`.
- Checks: independent clean rebuild of every submitted module, strict production rebuild with `-DautoImplicit=false -DrelaxedAutoImplicit=false`, no external declaration collisions or forbidden constructs, and full `lake build RieszChaos` after the latest merge: 19791 jobs. All 101 S4 and 22 S6 declarations (123 total) print exactly `[propext, Classical.choice, Quot.sound]` through the root import. Only style/deprecation warnings remain in S4.
- `smy368hoe` ended accepted. Replacement S3 run `smy37flv4` continues the previous Bernstein/mesh artifacts after exhaustion; new S5 run `smy37sdi3` starts with exact one-step iterate closeness, then derivatives/determinant bounds.


## 2026-12-25 — S2 closed; long classical dilation and E4 force bridge integrated

- Branch/code: `team-b/main` `a0113ce63387312b5f7ebd4ec782d91dd8e1fb51`.
- **S2 CLOSED:** all five exact targets `s2_conditional_Q_close`, `s2_conditional_M`, `s2_conditional_Q_time_sq`, `s2_caps_force`, `s2_caps_M`, with the three conditional means and both deterministic cap bounds. Statement texts were mechanically compared byte-identical to the original `S2Statements.lean`. Integrated 26 modules under `ProofsB/S2/`, splitting four oversized sources at declaration boundaries; the remaining 530-line `S2QTimeFixed` contains one 505-line proof.
- Coordinator deduplication: `S2Defs` re-exports `predictionM`/`IsS2Radius` from `S4GoodDefs` instead of redeclaring them; S1 imports now use production `ProofsB/S1`, and `predictionP_pos_s1` replaces the stale member-only name. No proof statement was changed.
- **Interval-length gap CLOSED:** the mass-preserving dilation has `ν=μ^(-(α-1)/2)`, `λ=μ^((α+1)/2)`, `A=μ^((9-3α)/2)`. `sp_exists_classicalSolution_long` gives a strictly positive mass-one Gaussian classical solution on every `[0,T+1]` for `1<α<2`, with bounded-Lipschitz field. `exists_strongProfile` remains open: short-interval `UniformSchwartz`, `UniformBoundedLipschitzScore`, `UniformLogDerivativeBounds`, and `α=2` are not discharged.
- **E4 bridge only:** `phasePairForceTerm_eq_repeated_add_triple` and its physical/increment specialisations identify the truncated force term as repeated-pair plus distinct-triple kernels of `beG Q`, with the checked normalisations. hInc, the free-transport contribution, E3 gradient instantiation and the final L² estimate remain open; no hRes or quadratic-supremum claim.
- Checks: clean independent and production rebuilds with both strict options; no declaration collisions or forbidden constructs; full `lake build RieszChaos`: 19855 jobs. All 106 S2, 57 dilation and 18 E4 declarations (181 total) print exactly `[propext, Classical.choice, Quot.sound]` through the root. Static closures exclude `Soft/ExactCoulomb` and `Estimates/Sign`.
- Accepted runs `smy35hont`, `smy36mv1e`, `smy36v18j` ended. Continuations: hInc `smy385yme`, short Schwartz control `smy385yor`, and S7 `smy385yr0`.

## 2026-12-25 — S3 good event `eq:good` CLOSED unconditionally

- Branch/code: `team-b/main` `cd10cde503cd472e616717c068922431a405751e`.
- Proved `prediction_good_probability` and `_exists` with no `PredictionInputs` hypothesis: for `hα`, `hα2 : α ≤ maxSubcriticalAlpha`, `BaseProfile`, `IsVlasovFrame`, `SmoothCutoff`, and `s ∈ [0,T]`, every real `D` has eventual bad-event probability `≤ N^(-D)` for the production `PredictionGood 1` predicate.
- `GoodS1Uniform` extracts the S1 bracket constant uniformly in `N,lval`; `predictionInputs_of_S1_S2` discharges all five S2 inputs by max over the two sign-row constants and `N ≥ 1` filtering. The core uses scalar/vector Bernstein, the bias estimate, an `N²` mesh, up-to-two omissions, and the union factor `52 N³` absorbed by `exp(-N^(κ/4))`; `δ=κ/4`, `η=κ/16`, no fixed power lost.
- Integrated 20 modules under `ProofsB/S3/`, mechanically splitting `GoodMain`, `GoodForceBounds`, `GoodBias`, and `GoodRowBounds`; every file is below 450 lines. `GoodDefs` re-exports `S4GoodDefs`; three exact sign-library duplicates were removed and two row-specialised variants renamed, with no remaining declaration collisions.
- Checks: independent clean and production rebuilds with both strict options; full `lake build RieszChaos`: 19895 jobs. All 192 resulting public declarations print exactly `[propext, Classical.choice, Quot.sound]` through the root. The 149-module adapter closure excludes `Estimates/Sign` and `Soft/ExactCoulomb`. Only style/deprecation warnings remain.
- `smy37flv4` ended accepted after the coordinator first rejected the conditional version. S5/S7 continue; new S9 run `smy38wjkr` takes `J^l`/`eq:J` with exact S5 inputs explicit.

## 2026-12-25 — S7 conditional two-prediction volume bounds integrated

- Branch/code: `team-b/main` `8647703bee3ae55513f10a1c32ac182f8c5bc464`.
- Proved the weighted preimage/change-of-variables lemma, position/velocity segment injectivity, the `c³`, `r³`, and mixed `r³c³/u³` bounds, and `twopred_fiber_bound_uniform` / `twopred_fiber_prob_le_predictedPath` with one profile/row constant uniform in `N,Z,u,r,c,ζ`. This is the full conditional `eq:twopred` assembly under the explicit `S5FiberInput` structure, not an unconditional S5 closure.
- The remaining inputs are exactly the S5 good-zone, two-preimage, derivative/determinant, continuity and good-fibre measurability fields. `StrongProfile` matches the frozen `lemma_sign`; no S3 probability estimate and no zero-offset substitution is used.
- Checks: independent clean and production rebuilds with both strict options; full `lake build RieszChaos`: 19901 jobs. All 29 public declarations print exactly `[propext, Classical.choice, Quot.sound]` through the root; no name collisions or forbidden constructs; the 86-module closure excludes `Estimates/Sign`. Only style warnings remain.
- `smy385yr0` ended accepted as a conditional component. New S10 run `smy39gqqx` takes `eq:trpred` and `eq:row` with S5/S9 inputs explicit.

## 2026-12-25 — S5 conditional scaled-closeness package integrated

- Branch/code: `team-b/main` `a48ec00613436a71150176f83092794d8a8397f5`.
- Proved refined majorant persistence, force/update differences, the one-step contraction+forcing estimate `prediction_update_step_close`, and the coarse-background, final-background and tested-path inductions with the exact scaled exponents. The good event, first-order force inputs, field continuity and closure inequalities remain explicit hypotheses.
- This is not complete S5: the `h/u` position refinement is not yet stated, and part (ii) (fixed-order derivatives and determinant `1+O(N^-1000)`) remains open. Higher-order `PredictionScaledForceDerivInput` and `ScaledPathDerivInput` must not be treated as supplied by S1.
- Integrated eight modules under `ProofsB/S5/`, splitting the three large sources at declaration boundaries; every file is below 450 lines. The exact duplicate `continuous_predictionM` was removed in favour of the S3 theorem with named arguments. No other declaration was changed.
- Checks: corrected clean rebuild and strict production build with both options; full `lake build RieszChaos`: 19917 jobs. All 48 declarations print exactly `[propext, Classical.choice, Quot.sound]` through the root; no collisions or forbidden constructs; the 103-module closure excludes `Estimates/Sign`.
- `smy37sdi3` ended accepted as conditional support. Continuation `smy39tf1n` has two members: m1 on the `h/u` refinement and m2 on derivative/determinant estimates.


## 2026-12-25 — N2 derivative row bound CLOSED

- Branch/code: `team-b/main` `1bb94bd947002dee815bd3547f84de22bb598e0c`.
- Proved `RieszChaos.N2.n2_deriv_row_L1`: `RowL1BoundCLM` for `partialVA`, with both row/column directions, genuine integrability, scale `L²B^d`, and arbitrary `N^η` losses. The argument uses flow-Lipschitz differences, not second derivatives.
- Integrated 16 modules under `ProofsB/N2Deriv/`, with two declaration-boundary splits, and root-imported `N2DerivRowMain`.
- Checks: clean strict rebuild, production strict build, and full `lake build RieszChaos`: 20009 jobs. All 126 audited declarations have no `sorryAx`; theorem proofs print exactly `[propext, Classical.choice, Quot.sound]`. No collisions or forbidden constructs.
- This completes the derivative-row component of N2 only. Force-weighted N2 remains assigned to `smy3a83q9`; `lemma_mid` is not claimed. Accepted `smy38qapb/m1`.

## 2026-12-25 — E4 physical increment decomposition support

- Branch/code: `team-b/main` `1bb94bd947002dee815bd3547f84de22bb598e0c`.
- Proved the free-transport increment decomposition, physical increment C¹/centring/measurability, repeated-pair/triple force split, conditioned-pair and centred residual estimates, including `exactCoulombBackwardErrorTruncated_sub_decomp`, `_sub_eq_pairs_triples`, and the two physical residual bounds.
- Integrated nine new modules under `ProofsB/E4Inc/` and root-imported `E4IncPhysicalTriple`; the duplicate force bridge was not re-added and two helper variants were renamed only to avoid collisions.
- Checks: clean strict rebuild, production strict build, full `lake build RieszChaos`: 20009 jobs. All 49 new audited declarations (plus the previously integrated 18 bridge declarations) have no `sorryAx`; theorem proofs use exactly the three standard axioms.
- This is support, not hInc. Open: E3 physical `Pkernel` gradient input, regularised-force row/column L² bounds and projection/cancellation, and the uniform `beG Q` input. hRes and both quadratic suprema remain open. Accepted `smy385yme/m1`; continuation `smy3ac72m`.

## 2026-12-25 — Short-profile first-order/Schwartz support and Gaussian obstruction

- Branch/code: `team-b/main` `1bb94bd947002dee815bd3547f84de22bb598e0c`.
- Proved `sp_exists_fixedField_firstOrder`, conditional all-order `spTransDens_uniformSchwartz_of_jet`, `sp_uniformSchwartz_of_fixedField_jet`, and the existential conditional form. `SpFieldJetAll` is the exact remaining convolution-gain input.
- Proved the route obstruction: `spTransDens E 0 = spDatum`, whose velocity score `-2v` and logarithmic derivative are unbounded; hence `UniformBoundedLipschitzScore` and `UniformLogDerivativeBounds` fail for this Gaussian witness. This is not reported as a frozen statement error.
- Ported Part D `JetDefs/Jet/FlowJet` by copying with provenance references, without a `RepulsiveChaos` dependency; mechanically split `Jet` and `SPJetSchwartz`, qualified imports, and integrated ten modules under `ProofsB/StrongProfile/{Jet,Short}/`.
- Checks: the ten files match the mechanical source transformation modulo two trailing-space removals; strict production build and full `lake build RieszChaos`: 20009 jobs. All 88 explicit declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Strong/flat profile existence remains open and needs a non-Gaussian datum/local-existence route. Proving `SpFieldJetAll` alone cannot repair the Gaussian score obstruction. Accepted `smy385yor/m1`; continuation `smy3ageoj`.


## 2026-12-25 — S5 part (i) `h/u` position refinement CLOSED conditionally

- Branch/code: `team-b/main` `942fa327625018106e2192613ee91761053034fe`.
- Proved `prediction_update_step_close_hu`, `backgroundPath_coarse_close_hu`, `backgroundPath_final_close_hu`, and `testedPath_close_hu`. The position component carries exactly `h/u` for `0 < u ≤ h`; the accepted constants, exponents, good event, first-order force, continuity and closure hypotheses are unchanged.
- The generic position identity needs only coinciding starting positions. Exact path equalities handle `u = 0` separately; no `h/0` expression is used.
- Integrated three modules under `ProofsB/S5/`. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20023 jobs. All 22 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Accepted `smy39tf1n/m1`. S5 part (ii) remains with `smy39tf1n/m2`; S5 and S7 are not claimed unconditional.

## 2026-12-25 — S9 deterministic comparison and first expectation bound; weighted estimate conditional

- Branch/code: `team-b/main` `942fa327625018106e2192613ee91761053034fe`.
- Proved the actual zero-diagonal symmetric `predictionJ`, `predictionJ_le_predictionH` (`J ≤ 65 C H`), and the unconditional first estimate `predictionJExpectation_le` (`E_k J ≲_* h²/N`). Proved `predictionJWeightedExpectation_le` (`E_k J|K| ≲_* 1/N`) conditional exactly on `MicJSpatialShellBound` and `MicJVelocityShellBound`.
- Integrated four modules under `ProofsB/S9/`. Two helper lemmas were renamed `continuousOn_independentPath_s9` and `predictionH_nonneg_s9` solely to avoid collisions with different S5 statements; no theorem was weakened.
- Checks: independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20023 jobs. All 35 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Full `eq:J` is not closed: replacement `smy3b7wuk` has two members on the spatial-shell and velocity-coordinate-change inputs. The first S10 submission was returned before integration because its `predictionJ` omitted the zero-diagonal exception while `B_l^*` includes `p=k`; it is being corrected and is not claimed.


## 2026-12-25 — E3 canonical and physical soft-gradient estimates CLOSED

- Branch/code: `team-b/main` `b3af43dcbec9d6a4aee09115a8a1fb5bda0b4e2f`.
- Proved `gradL2_canonP_diff_le` and its initial-time form with the exact `C d⁻¹ min(√Δ, Δ/√d)` bound, then closed `eq_softgrad_grad` and `eq_softgrad_grad_Pkernel` unconditionally through the physical `Pkernel` bridge. A log-relaxed corollary is also exported.
- Integrated 47 modules under `ProofsB/E3Grad/`, including the SG1–SG27 chain, the four GradDiff modules, physical differentiability/measurability, and the final closing module. Five oversized sources were mechanically split at checked declaration/annotation boundaries; `M5SchurLog` (one proof) and `SG25`'s final single proof remain larger.
- Renamed only the physical copies `m6CanonP_contDiff_phase_bridge` and `gradL2_le_of_gradNorm_bound_const_bridge` to avoid same-name independent duplicates. Root-imported `E3GradClosing` and `PhysicalGradMeas`.
- Checks: independent clean rebuild of all 40 original sources, strict production build, and full `lake build RieszChaos`: 20151 jobs. All 191 exported declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms. The closing static closure has 231 modules and excludes `Soft/ExactCoulomb`.
- Accepted `smy39bepq/m1,m2`; run ended solved. E3 is complete. E4 hInc/hRes/suprema and the exact-Coulomb identity remain open; continuation `smy3ac72m`.


## 2026-12-25 — S5 derivative/determinant support integrated; part (ii) still conditional

- Branch/code: `team-b/main` `46f8554893d5106ba9dcbf6430d11dbc3792bcac`.
- Proved the scaled free-transport/update decomposition, one-variable `prediction_eq_links_step_fst`, one-step `scaledPathDerivInput_sumUpdate`, independent constant-path inputs, tested-cost absorption, zero-trace/divergence determinant identities, and the explicit determinant perturbation/`N⁻¹⁰⁰⁰` assembly from a determinant-one limit and entrywise convergence.
- Integrated four modules under `ProofsB/S5/`; the new one-particle `freeFlow` was renamed `predictionFreeFlow` only to avoid the existing configuration-level definition. No statement was weakened.
- Checks: independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20167 jobs. All 53 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- This is not complete S5 part (ii): higher-order force inputs, uniform scaled-phase persistence, independent-flow derivative base and limiting variational convergence remain open. Accepted `smy39tf1n/m2`; continuation `smy3c5f10` has three members on those inputs.

## 2026-12-25 — Corrected conditional S10 recurrence and row assembly

- Branch/code: `team-b/main` `46f8554893d5106ba9dcbf6430d11dbc3792bcac`.
- Proved exact background/tested recurrence unrolling, the `N⁻¹⁰⁰` geometric tail, deterministic r≥2 operator estimate, conditional `eq_trpred_good`, and `eq_row_of_rowInputs` with the bare force of j removed. The actual matrix now has zero diagonal, with `predictionBStar_predictionJMatrix_eq_erase`; S9 expectation inputs use the off-diagonal phase kernel.
- Integrated four modules under `ProofsB/S10/`. An earlier submission without the diagonal exception was rejected before integration; the corrected statement was independently checked against TeX 1576 and S9.
- Checks: clean strict rebuild of all four corrected modules, production strict build, full `lake build RieszChaos`: 20167 jobs. All 60 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Not unconditional `eq:trpred`/`eq:row`: S5 variation, S9 eq:J, Wbp/r=0/r=1/r≥2/tail expectation fields remain explicit. Accepted `smy39gqqx/m1`; continuation `smy3c5f4t` has four members on those row components.


## 2026-12-25 — E4 physical force/triple/repeated-pair and cancellation components

- Branch/code: `team-b/main` `de290e32f5d83dd24f62f9571f456fa7a6f89161`.
- Proved physical `regularisedForceKernel` row/column squared `R⁻¹` bounds, `physIncrement_triple_centred_sq_le_of_soft`, projection and repeated-pair residual estimates, `soft_be_ibp`, the exact overall-mean/pairing cancellation, and `physIncrement_kernelPairing_sq_le`.
- Integrated eleven declaration-sized modules under `ProofsB/E4Inc/`; merged `All*` artifacts were replaced by imports of the already integrated physical chain. No hInc statement or auxiliary predicate was changed.
- Checks: independent clean strict rebuild of the 15-module submitted/reused chain, production strict build, full `lake build RieszChaos`: 20207 jobs. All 16 new declarations audit without `sorryAx`; the 83 declarations across the submitted/reused review chain are also clean, with standard theorem axioms.
- This is not `ExactCoulombTruncatedIncrementBound`: free-transport/quadratic/field assembly and final beG/E3 instantiation remain open. Accepted `smy3ac72m/m1`; continuation `smy3ccb77`.

## 2026-12-25 — Non-Gaussian exponential-datum route to strong profiles

- Branch/code: `team-b/main` `de290e32f5d83dd24f62f9571f456fa7a6f89161`.
- Proved for `spExpDatum = Z⁻¹ exp(-⟨z⟩)`: positivity, unit mass, all-order derivative decay, static Schwartz/log-derivative bounds and bounded Lipschitz velocity score; given-field transport and decay; first-order score control; conditional jet Schwartz and classical Riesz–Vlasov solution; and the proved dilation reduction to `StrongProfile`.
- Part F was checked directly: its thermal datum has an unbounded Gaussian velocity logarithm and its local/global existence is for Coulomb `α=2`, so it does not directly close this Riesz `1<α<2` node or the score requirements.
- Integrated nine modules under `ProofsB/StrongProfile/Exp/`, using the production Jet port. Ten weight declarations already present in `Short/SPJetSchwartz*` were reused rather than duplicated. The `spExp_exists_local_strongSolution` sorry was not copied.
- Checks: independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20207 jobs. All 75 new declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Strong/flat profile existence remains open: self-consistent all-order field bootstrap and higher log bounds are the exact gap; `α=2` is separate. Accepted `smy3ageoj/m1`; continuation `smy3ccba7`.


## 2026-12-25 — N2 force-weighted bounds CLOSED; assigned N2 components complete

- Branch/code: `team-b/main` `42dd608369e6b4337c2e6618073191d9ebe9d1ed`.
- Proved `RieszChaos.N2.n2_force_L1`: `ForceWeightedL1Bound` for `n2A` and `n2LU` at `C N^η B^(2d)`, and for `partialVA` at `C N^η (B^d + ν⁻¹ B^(2d))`, uniformly over compact `ShellMidScaleData K sc`, `z∈K`, and `s∈[0,T]`.
- The predicate includes genuine integrability and both weighted row/column L¹ bounds, hence all E_k/E_i analogues. The proof uses the uniform two-time visit bound, convolution/centring, accepted flow-Lipschitz derivative machinery and logarithmic/N^η absorption, not second derivatives.
- Integrated 15 modules under `ProofsB/N2Force/`; split the two multi-proof oversized sources at checked declaration boundaries and kept the final single-proof assembly intact.
- Checks: independent clean strict rebuild of all 13 new sources, production strict build, and full `lake build RieszChaos`: 20243 jobs. All 54 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms. The 116-module final closure excludes `Estimates/Mid`.
- Accepted `smy3a83q9/m1`; run ended solved. N2's assigned row/derivative/force-weighted components are now complete. This does not prove `lemma_mid`; N3–N9 remain reserved and were not started.


## 2026-12-25 — S9 spatial-shell input CLOSED

- Branch/code: `team-b/main` `e2311686368bd3a567420c0804015d297c4880f6`.
- Proved `micJSpatialShellBound_proved`, constructing exactly `MicJSpatialShellBound` uniformly over both sign rows/radii, `s∈[0,T]`, `z`, `ζ`, with arbitrary `N^η` loss. Also proved `micJSpatialShellBound_proved_of_maxSubcriticalAlpha` for the paper range.
- The argument uses `shl_M2_weighted`, the inner-ball/dyadic-shell/far-tail cover, explicit offset integral bounds for `d>0` and `d=0`, and shellJ/log absorption without a fixed power loss.
- Integrated five modules under `ProofsB/S9/`. Independent clean strict rebuild, production strict build, and full `lake build RieszChaos`: 20259 jobs. All 19 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms. The only heartbeat override is declaration-local 600000.
- Accepted `smy3b7wuk/m1`. Full `eq:J` remains conditional only on `MicJVelocityShellBound`; `smy3b7wuk/m2` continues that coordinate-change estimate.

## 2026-12-25 — Non-Gaussian higher-log/score control and profile assembly CLOSED conditionally

- Branch/code: `team-b/main` `e2311686368bd3a567420c0804015d297c4880f6`.
- Proved positive-order jet composition, `spExpTransDens_uniformLogDerivativeBounds_of_jet`, `spExpTransDens_uniformBoundedLipschitzScore_of_jet`, the four-local-bound assembly, and the dilation theorems `spExp_strongProfile_of_fieldJet`, `spExp_strongProfile_of_fieldHyp`, and `spExp_exists_strongProfile_of_existsFieldHyp`.
- `SPExpFieldHyp` is the exact remaining interface: short-time bounded Lipschitz C¹ self-consistency plus `SpExpFieldJetAll`. Helper lemmas derive the transport continuity/differentiability inputs from that jet. No Gaussian witness or `spExp_exists_local_strongSolution` sorry is used.
- Integrated three modules under `ProofsB/StrongProfile/Exp/`. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20259 jobs. All 15 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Accepted `smy3ccba7/m2`. Strong-profile existence now waits only on `smy3ccba7/m1`'s self-consistent all-order field bootstrap (and separately `α=2`).


## 2026-12-25 — S10 Wbp row component CLOSED

- Branch/code: `team-b/main` `1dabb44dcbc2a617b4caaca97601972e55e039a1`.
- Proved `S10RowInputs_wbp_mean`: for every `η≥0`, eventually in `N`, uniformly over profile times and labels, the expected mean row of `W^{b',-j}` is at most `C N^η ((b')^(1+d)+N⁻¹)`. Also proved the exact unconditional integrability field `S10RowInputs_int_wbp`.
- The proof uses pair-evaluation Fubini under product laws, S2 conditional Q-closeness, and a uniform bare Riesz-kernel moment. It requires no flow, S5 or S9 hypothesis.
- Integrated three modules under `ProofsB/S10/`. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20265 jobs. All 22 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Accepted `smy3c5f4t/m1`. Still open and assigned: B1W/B0W (`m2`), B1B0W (`m3`), all_r/tail (`m4`), plus S5 variation and S9 velocity-shell input.


## 2026-12-25 — S5 order-one independent base and neighbourhood persistence

- Branch/code: `team-b/main` `9a4afc83d8ab84e63910a82d0a998c6dc037e526`.
- Proved `scaledPathDerivInput_independent_one` from `StrongProfile` and the frozen characteristic family, plus shifted-characteristic C¹/fderivative bounds. Proved `scaledPathDerivInput_independent_of_regularity`, reducing the order-j base exactly to `CharacteristicHigherRegularity`; no C¹-only frame hypothesis is used as a substitute for higher regularity.
- Discharged substantial `scaledPathDerivInput_sumUpdate` smoothness/measurability/continuity inputs, derived majorant comparison uniformly from background closeness, and proved good-row/ball persistence and an explicit global row bound. Closed the formal order-one base step and its first tested-family instantiation.
- Integrated eight modules under `ProofsB/S5/Base/`. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20281 jobs. All 37 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Not complete S5 part (ii): `CharacteristicHigherRegularity` for j≥2 and the local small-constant neighbourhood estimate remain open; the crude global row constant is not presented as the paper's small constant. Accepted `smy3c5f10/m2`; replacement `smy3dm8w0` takes those two inputs.


## 2026-12-25 — S10 higher-r and tail components CLOSED conditionally

- Branch/code: `team-b/main` `ed34264b73db44c17a8a2e202886c1d32f0a2fb8`.
- Proved `all_r_mean_S10RowInputs_field` for every `r≥2` up to `n-2`, with exact `(C0+1)N^η(h²b^(1+d)+N⁻¹)` bound, plus `int_pow_S10RowInputs_ge_two`. Proved `tail_mean_S10RowInputs_field` and `int_tail_S10RowInputs`, preserving the actual `N⁻¹⁰⁰` geometric factor and supplying the profile-based adapter without a separate tail-integrability hypothesis.
- The good/bad split uses the deterministic operator estimate, S9 zero-diagonal comparison, and Hölder cancellation on the bad event. Eventual scalar smallness is proved; `hB0`, Wb mean/discrepancy L¹/Lᵖ moments and good-event data remain explicit inputs, not claimed from other jobs.
- Integrated six modules under `ProofsB/S10/AllR/`, splitting two multi-proof files at checked declaration boundaries. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20293 jobs. All 61 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Accepted `smy3c5f4t/m4`. Remaining: r=0 (`m2`) and r=1 (`m3`) mean rows, their moment inputs, S5 variation and S9 velocity-shell expectation.


## 2026-12-25 — S10 r=0 mean rows CLOSED conditionally

- Branch/code: `team-b/main` `44b647fe99a7986bb231b6a9548a0163753a6398`.
- Proved `predictionBStar_W_mean_le` uniformly for both S2 radii, with the exact `C N^η(h²b^(1+d)+N⁻¹)` bound in lintegral and Bochner-integral forms. Specialised to `B1W_mean_proved` and `B0W_mean_proved`, and packaged the four exact fields in `S10RowInputsR0`.
- Proved `predictionBStar_W_mean_integrable` unconditionally for every `N≥1` and admissible radius. The asymptotic estimate uses `S9JInput` explicitly; no S5 hypothesis is needed at r=0.
- Integrated twelve modules under `ProofsB/S10/R0/`. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20317 jobs. All 77 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms. Five heartbeat overrides are declaration-local 700000.
- Accepted `smy3c5f4t/m2`. Remaining S10 gap: `B1B0W_mean` (`m3`) and its integrability, moment inputs, S5 variation and S9 velocity-shell expectation.


## 2026-12-25 — E4 triple projection, sharp residual and scale ledger recovered

- Branch/code: `team-b/main` `da1745394bdc6b5d0bacc36a2f7bae29d03f9c1a`.
- Independently rebuilt the exhausted member's artifacts and proved `physIncrement_triplePairProj_eq_neg_kernelComposition`, `physIncrement_indeT_triplePairProj_eq_neg_pairKernelAverage`, and the identities `pairKernelAverage_symmetrized_eq_indeT` and `tripleDotSum_eq_indeA_residual_add_indeT`.
- Proved generic `indeA_sub_proj_sq_le`, `tripleDot_integral_sq_le`, and physical `physIncrement_tripleResidual_sq_le`: after subtracting the pair projection, squared residual L² is bounded by `6*C0*N⁻¹*a⁻¹*Rg`. Integrated the completed exact-Coulomb scale/exponent ledger as support.
- Integrated three modules under `ProofsB/E4Inc/`. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20323 jobs. All 32 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms. Heartbeat overrides are declaration-local 400000/790000.
- These are recovered support results, not hInc. Replacement `smy3egyp6` continues from the projection/cancellation identity to the remaining free-transport/quadratic assembly; `smy3ccb77/m2` retains the independent hInc adapter. S9 velocity-shell replacement `smy3egymg` starts from the compiling coordinate-change bound.


## 2026-12-25 — S5 limiting flow, variational equation and determinant assembly recovered

- Branch/code: `team-b/main` `90f090eeae18036c6986222cd74c4540c3e8c48d`.
- Independently rebuilt all eight recovered modules. Proved the hdet-free determinant layer, exact scaled-summand derivatives and zero divergence, finite-geometric limit construction, limit integral/variational equations, and `final_one_particle_limit` with entrywise tail bound and determinant one.
- Proved `final_one_particle_det_bound`: the exact `N⁻¹⁰⁰⁰` estimate from finite-step regularity/geometric inputs, without assuming Jlim, its determinant or closeness to a limit. The only remaining inputs are the finite-step order-one derivative bounds, time regularity, initial normalization, geometric contraction and rate/small-base conditions.
- Integrated eight modules under `ProofsB/S5/Limit/`. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20339 jobs. All 71 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms, with declaration-local heartbeats below 800000.
- The exhausted member left no formal submission, so this is recovered conditional support, not complete S5 part (ii). Replacement `smy3fhvku` takes the finite-step geometric estimates only. Higher force and higher characteristic regularity remain with their separate runs.


## 2026-12-25 — S5 higher characteristic regularity and local good-row bounds CLOSED

- Branch/code: `team-b/main` `96fa9d0d64346c988f195e909f027f0c8b3af771`.
- Proved `characteristicHigherRegularity` for every finite `j≥1` from `IsRieszExponent`, `StrongProfile`, and the frozen characteristic family, with explicit C² bounds and `scaledPathDerivInput_independent_of_strongProfile`. The proof derives spatial-density/field Taylor regularity and joint derivative bounds, then applies the flow jet and ODE uniqueness; it does not infer higher regularity from C¹ frame fields.
- Proved `scaledPathDerivInput_sumUpdate_ball` with the identical Dnew formula, preserving the global `ScaledPathDerivInput` predicate while requiring hRow only on the scaled ball. Proved the local good-row/ball bounds and the order-one local base with `D 1 = 2 + 9*rowBoundLocalGood`, replacing the crude global row constant by the good-event one.
- Integrated seven modules under `ProofsB/S5/Regularity/`. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20353 jobs. All 32 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Accepted `smy3dm8w0/m1`; run ended solved. Remaining S5 inputs are the higher-order force (`smy3frxz8`) and finite-step geometric estimates (`smy3fhvku`), not characteristic regularity or the local row bound.


## 2026-12-25 — E4 physical hInc adapter CLOSED conditionally

- Branch/code: `team-b/main` `40ff8f360abb1acd038d6755b112269ed143ea51`.
- Proved `exactCoulombTruncatedIncrementBound_of_physFreeQuad`: the actual `ExactCoulombTruncatedIncrementBound D T` follows from exactly `ExactCoulombPhysFreeQuadBound D T`, the free-transport/quadratic/pair-block remainder.
- The five-term assembly uses E3 gradient/row estimates, accepted projection/triple/pairing bounds, and log absorption into the frozen `C(1+log N)^k * exactCoulombErrorFactor * min(√Δ,Δ/√d)` form. hfree is not the full target restated and no beG sup bound is used.
- Integrated ten adapter modules under `ProofsB/E4Inc/`, splitting four multi-proof files at checked declaration boundaries and making only the new cross-module helpers public. All 63 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms. Full `lake build RieszChaos`: 20383 jobs.
- Accepted `smy3ccb77/m2`; run ended solved. hInc remains conditional on the free/quadratic input, assigned to `smy3g2vac`.

## 2026-12-25 — E4 sharp repeated-pair and quadratic support recovered

- Branch/code: `team-b/main` `40ff8f360abb1acd038d6755b112269ed143ea51`.
- Proved `physIncrement_forceRepeatedPair_regularised_residual_sq_le` with the sharp `N⁻²a⁻¹` scale, `triple_add_quad_eq_residual_add_compSym`, the composition/transpose HS bounds, `pairKernelAverage_compSym_sq_le`, and `physIncrement_pairBlock_quad_sq_le`.
- These results give the exact residual `−Q T^d + (2/N) Q T^a` decomposition. The report identifies the remaining analytic gap as a sharper projection-structure estimate for `Q ∘ T^d`, not a beG bound; the weaker generic pair-block estimate alone is insufficient.
- Integrated four modules under `ProofsB/E4Inc/`. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20383 jobs. The 32 reviewed quadratic/ledger declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms.
- Recovered from the exhausted `smy3egyp6` run and accepted as support, not as `ExactCoulombPhysFreeQuadBound` or hInc. Replacement `smy3g2vac` takes that projection/free-transport estimate only.


## 2026-12-25 — S9 velocity shell and full `eq:J` CLOSED

- Branch/code: `team-b/main` `aa4f806d7bdaf728624ec0b290005e0643cab24a`.
- Proved both force bounds, `micJVel_shell_term_bound`, dyadic summability/interchange including `d=0`, `micJVel_row_bound`, and full `MicJVelocityShellBound` with its maxSubcriticalAlpha form. `micJVel_coord_change_bound` is unchanged from the recovered artifact.
- Proved `predictionJWeightedExpectation_proved_of_maxSubcriticalAlpha`, instantiating the spatial and velocity structures to close the weighted `eq:J` estimate unconditionally for `1 < α ≤ maxSubcriticalAlpha`.
- Integrated thirteen modules under `ProofsB/S9/Velocity/`, all below 450 lines. Independent clean strict rebuild, production strict build, full `lake build RieszChaos`: 20409 jobs. All 78 declarations audit without `sorryAx`; theorem proofs use exactly the three standard axioms. Heartbeat overrides are declaration-local 790000.
- Accepted `smy3egymg/m1`; run ended solved. S9 is complete: deterministic comparison, first expectation, spatial shell, velocity shell and weighted expectation. Downstream conditional packages can now discharge their S9 input from these theorems.

## 2026-12-25 — Non-Gaussian fixed field and marginal jets CLOSED; all-order step open

- Branch/code: `team-b/main` `d8a1b7c6cb5aa4b6a99068f23c454108cb6b03d7`.
- Proved the non-Gaussian Banach fixed field, its bounded-Lipschitz C¹ self-consistency, exponential-weight kernel/convolution gain, transported phase jets, and `spExp_exists_fixedField_C1`. These modules reuse the production datum/transport layer and the copied `StrongProfile/Jet` port; there is no external `RepulsiveChaos` import.
- Proved `RieszChaos.I1.marginal_jets` with the exact original all-j statement by scalar dominated differentiation and finite-dimensional multilinear bounds. Added convolution-jet continuity support for the remaining all-order step.
- Integrated seventeen modules under `ProofsB/StrongProfile/Exp/`, with three re-export umbrellas preserving module interfaces after checked declaration splits. Independent source rebuilds and full `lake build RieszChaos`: 20443 jobs. All 117 new declarations print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`; heartbeat overrides are declaration-local 600000/700000.
- Accepted `smy3gowtk/m1`. `spExp_jet_step` remains with `smy3gowtk/m2`; `exists_strongProfile` is still open. No frozen statement changed.
- S11 also remains open: its conditional draft was source-verified but not integrated because `S11Input.det_bound` still assumes the central derivative estimate. Replacement `smy3h3qst` takes the analytic expectation fields while `smy3cynu2/m2` repairs that deterministic gap.

## 2026-12-25 — S10 r=1 A2/integrability and explicit S9 adapter CLOSED

- Branch/code: `team-b/main` `3e1805ccefbc00a31a3b3dc6b526964a3b36edd7`.
- Proved the exact `tA2_lintegral_le`, dependent A3/A4 and four non-diagonal lintegral/Bochner bounds, with product-law marginals and zero diagonal preserved. Proved `B1B0W_integrable` for every `N≥1`, matching the handover statement up to line wrapping.
- Proved uniform-in-phase S9 expectation forms and `s9JInput_proved_of_maxSubcriticalAlpha`, explicitly converting the raw off-diagonal kernel and using the proved spatial/velocity shell bounds for `α ≤ maxSubcriticalAlpha`.
- Integrated 24 modules under `ProofsB/S10/R1/`, with checked declaration splits and six disambiguated `_of_signRow`/`_of_maxSubcriticalAlpha` helpers whose hypotheses differ from production lemmas. Full `lake build RieszChaos`: 20491 jobs. All 186 declarations print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or heartbeat overrides.
- Accepted `smy3gowyn/m1`. `B1B0W_mean_proved` and the final diagonal/mean assembly remain with `smy3gowyn/m2`; S10 is not called complete.

## 2026-12-25 — Higher-order scaled force derivative input CLOSED

- Branch/code: `team-b/main` `d4c6802d154dec362144bd693d0c1052f85a62d5`.
- Proved `predictionScaledForceDerivInput_of_le` at the exact old target statement: for every finite `j≥1`, `Nonempty (PredictionScaledForceDerivInput α χ row N lval j)`, plus the order-two specialization. The constants are independent of `N`; the `(b'/l)^{k-1} h M^l` scale is preserved without a fixed-power loss.
- The proof uses the recovered WB layer, uniform `WBu` closure/composition bounds, `predictionQ_eq_decomp`, and separate inner/transition/outer iterated-derivative estimates for the scaled force.
- Integrated 24 modules under `ProofsB/S5/ForceDeriv/`, retaining the original four interfaces as re-export umbrellas after checked declaration/documentation/context splits. Full `lake build RieszChaos`: 20539 jobs. All 153 declarations print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or heartbeat overrides.
- Accepted `smy3frxz8/m1`; run ended solved. S5 part (ii) is not complete: the separate finite-step geometric/contraction estimates remain with `smy3gowwb`.

## 2026-12-25 — S11 truncated-kernel expectation bounds CLOSED; weighted zero input open

- Branch/code: `team-b/main` `caa24b67dc2d90b8cc1a2082ccb6d103b38695c2`.
- Proved `fiber_expect_bound`, `fiber_weighted_expect_bound_subcritical` at the exact old statement, and the separate `fiber_weighted_expect_bound_coulomb`, including integrability, `S5FiberInput`, one-particle measures, and the exact `C N^η R_*^d(a+u)^(-1+d)` scale. Coulomb logarithms are absorbed into arbitrary `N^η` without a fixed-power loss.
- Integrated 26 modules under `ProofsB/S11/Weighted/`, preserving all 120 declarations and the original interfaces after checked declaration/documentation splits. Full `lake build RieszChaos`: 20591 jobs. All 120 declarations print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or heartbeat overrides.
- Accepted `smy3h3qst/m1` and the separately rebuilt adapter support from `smy3h3qst/m2`. The unweighted product-law field and its S5-free zero-offset case are proved in the reviewed adapter artifacts; those adapters are not yet production-integrated.
- **STATEMENT_ISSUE (auxiliary only):** the live `S11Input.m1_weighted` quantifies over arbitrary `j`-independent `ζ` without `Measurable ζ`, so its outer integrability claim is not derivable for nonmeasurable centres. Correct that auxiliary field during final assembly; applications with `ζ = position (Z p)`, `p ≠ j`, are measurable. No frozen statement changes.
- `FiberWeightedBoundZero` remains an explicit open input, assigned to `smy3ik1bm`. S11 and `eq:transcost` are not called complete.

## 2026-12-25 — S5 finite-step geometry and revised S11 deterministic estimate

- Branch/code: `team-b/main` `9956d8a6eacc74d2405a7288ff88ab1d17918106`.
- Proved all-time order-one step inputs, path contraction, uniform derivative bounds and order-two derivative contraction. The wrappers `final_one_particle_det_bound_of_Q2` and `_hy1` apply the actual limiting determinant theorem and preserve the exact `N^{-1000}` formula. The previously open hQ2 input is now discharged by the production higher-force theorem.
- Integrated 12 modules under `ProofsB/S5/FiniteStep/`, splitting the geometry file at checked declaration/annotation boundaries. Full `lake build RieszChaos`: 20615 jobs. All 49 declarations print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`; heartbeat overrides are declaration-local 400000/790000.
- Accepted `smy3gowwb/m1`. S5(ii) remains open only for the strict common-rate margin, rate decay/iteration arithmetic and small-base condition, assigned to `smy3ivg8a`; `lemma_sign` is not claimed.
- Also source-reviewed the revised S11 assembly: `S11Input.det_bound` is removed and proved as `eventually_det_bound` for `u∈(0,h]`. All 16 modules compile and all 158 declarations have standard axioms. That conditional assembly is not production-integrated yet; weighted zero and the measurable-ζ correction above remain open.

## 2026-12-25 — S10 r=1 mean row CLOSED

- Branch/code: `team-b/main` `4f314f05257543d31358232651ef7420f57c3dbc`.
- Proved `B1B0W_mean_proved`, `B1B0W_mean_proved_of_S9`, the exact `S10RowInputs` field shapes, and unconditional `B1B0W_integrable` for every `N≥1`, all with the exact `C N^η(h²b^(1+d)+N⁻¹)` exponent and zero diagonal/product-law marginals preserved.
- The diagonal uses good-event row sums at most one; its crude `260N` complement is killed by `prediction_good_probability` and a proved `L^{4/3}` moment bound, avoiding the naive loss of one power of `N`. `R1MomentInput_proved` and `S9JInput_le_H_proved` are discharged; the only remaining structure in the r=1 theorems is the already proved S9 adapter.
- Integrated eleven new modules and the updated `R1Int` under `ProofsB/S10/R1/`, de-duplicating four nonnegativity lemmas from `R1Bochner`. Full `lake build RieszChaos`: 20637 jobs. All 55 declarations in the final audit print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or heartbeat overrides.
- Accepted `smy3gowyn/m2`; run ended solved. Full `S10RowInputs` assembly still waits on the separate S5 variation input. `R1Moment02.lean` is a documented 489-line single-proof exception; all other new modules are below 450 lines.

## 2026-12-25 — Non-Gaussian all-order jets and strong profile for 1 < α < 2

- Branch/code: `team-b/main` `76cbad4413b6aa3e6ee6819be69f9a02a1922304`.
- Proved all-order convolution gain, uniform marginal jets, `spExp_jet_step`, and unconditional `spExp_fixedField_spFieldJetAll`. Added `spExp_exists_strongProfile`: for every `1 < α < 2`, an explicit self-consistent non-Gaussian field supplies `SPExpFieldHyp` and hence a strong profile on a positive interval.
- **STATEMENT_ISSUE (old auxiliary draft):** the previous `spExp_jet_step` omitted the fixed-point identity and is false: small bounded C¹ non-C² fields satisfy its bounds and `JetH unitW 0 1` but not `JetH unitW 0 2`. The corrected auxiliary theorem adds exactly `hfix : E t x = spExpFieldMap α (spExpTau α hα hα2) E t x`; the conclusion is unchanged. No frozen statement was edited.
- Integrated 14 modules under `ProofsB/StrongProfile/Exp/`, reusing 14 existing convolution declarations and the production jet predicate, with no external `RepulsiveChaos` import. Full `lake build RieszChaos`: 20665 jobs. All 66 new declarations print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.
- Accepted `smy3gowtk/m2`; run ended solved. The frozen `exists_strongProfile` still requires the separate `α = 2` endpoint, assigned to `smy3jnq5c`; it is not called closed.

## 2026-12-25 — S11 conditional assembly and weighted zero CLOSED; S5 global rate refuted

- Branch/code: `team-b/main` `4d1043bb7d8cb07673a67e855e9610e632336b41`.
- Proved `fiberWeightedBoundZero_of_row`, `FiberWeightedBoundZero.of_subcritical/.of_coulomb` and the corrected full `m1` fields, without `S5FiberInput` at zero offset. Integrated the revised deterministic estimate `eventually_det_bound` and `eq_transcost_StarBound`/`eq_transcost_littlePower` under `S11Input`.
- Applied the auxiliary `m1_weighted` correction: `Measurable ζ` follows the `j`-independence hypothesis, including the two deterministic bare-centre applications. Uncorrected nonmeasurable centres are excluded; no frozen statement changed.
- Integrated 32 modules across `ProofsB/S11*.lean` and `ProofsB/S11/Adapters/`, reusing the already integrated analytic layer. Full `lake build RieszChaos`: 20731 jobs. All 214 declarations print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or heartbeat overrides. Accepted `smy3ik1bm/m1`; run ended solved. `eq:transcost` remains conditional on the other S10/S5 inputs.
- **S5 obstruction verified:** every order-one force input has `C 1 ≥ α/2` eventually, so the accepted global rate is at least `(α/2) N^{b(3-d)-2h}`, with exponents `1380129/1000000` and `6859/5000`; hence `Lp > 1` eventually and the strict margin/small-base conjunction fails. Accepted `smy3ivg8a/m1` as a counterexample, not as S5(ii). Replacement `smy3jsu77` takes the good-event local row bound through all iterates; the global `predMbar` route is not retried.
- Module-size exceptions are recorded in `DEVLOG.md`: `S11Inputs.lean` (500 lines, one structure) and `S11PairCore01.lean` (710 lines, one theorem).

## 2026-12-25 — `exists_strongProfile` CLOSED at every 1 < α ≤ 2

- Branch/code: `team-b/main` `6b31862bf60a68ddc99bd6f215a01c95264637ff`.
- Proved `exists_strongProfile_two` and `exists_strongProfile_two_with_datum` at the exact frozen `StrongProfile` definition, using the explicit non-Gaussian `spExpDatum`. Part A's `IsShortDatum` existence theorem supplies a classical Coulomb solution and characteristic flow; the endpoint-specific ladder uses Part A Coulomb convolution regularity, not the subcritical α < 2 power gain.
- Proved positivity, unit mass, the classical equation, `UniformSchwartz`, bounded Lipschitz field/score and all-order log-derivative bounds. Added `exists_strongProfile_closed`, which combines this endpoint with the integrated α < 2 theorem and has exactly the full frozen statement `1 < α → α ≤ 2 → ∃ T f, 0 < T ∧ StrongProfile α T f`.
- Integrated 12 modules under `ProofsB/StrongProfile/AlphaTwo/`, with no Part F or `RepulsiveChaos` import. Rebuilt all 19 additional Part A modules from source. Full `lake build RieszChaos`: 20793 jobs. All 92 declarations print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or heartbeat overrides.
- Accepted `smy3jnq5c/m1`; run ended solved. The Gaussian score obstruction is untouched. The frozen statement file `Setting/Profile.lean` was not edited; the exact closing theorem is available for the chief's final wiring.

## 2026-12-25 — S5 local good-event propagation (partial)

- Branch/code: `team-b/main` `d297725d783c95b2dba47bcffaf342de82c88f67`.
- Proved the uniform independent derivative bound, local `eq:links` summand estimate, one-step local propagation, finite-step tested bounds and scale-dependent majorant persistence. The new base removes the previous `1/h = N^{row.h}` loss; the final `b'` update uses the correct scale-dependent neighbourhood rather than the invalid fixed majorant.
- Proved rate arithmetic compatible with the exact `N^{-1000}` determinant threshold. Integrated eight modules under `ProofsB/S5/Local/`. Full `lake build RieszChaos`: 20809 jobs. All 25 declarations print exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`; heartbeat overrides are declaration-local 400000/600000.
- Accepted `smy3jsu77/m1` as partial support, not S5(ii) or `lemma_sign`. Remaining: a uniform canonical C1 upper bound, order-two derivative-difference contraction, determinant lower bound/two-preimage estimates, background derivatives and the actual S5FiberInput/geometric assembly. These are assigned to `smy3lajo8`.

## 2026-12-25 — S5 inverse toolkit and explicit local smallness support

- Branch/code: `team-b/main` `3b07f9120f09c30e9cad78dfa5ca2e1b9f3d82a3`.
- Integrated the accepted `smy3lajo8/m3` Neumann-series toolkit: explicit inverse/Lipschitz bounds, CLM inverse identities, injectivity and determinant-nonzero results, plus scaled `u • id` wrappers. This is standalone quantitative support, not an S5(ii) completion.
- Independently reviewed and integrated `smy3lajo8/m6`'s `LocalSmallnessCore` arithmetic: for fixed constants both local contraction/smallness bundles hold eventually, with exact margins `761/1000000` and `99/100000`; in particular `Kloc < 1` follows once both order-one force constants have a uniform majorant. No bound on a `Classical.choose` constant is inferred from its spec.
- Added a concrete non-vacuity/geometric model using the proved strong-profile theorem; no frozen statement changed.
- Checks: both modules rebuilt with `-DautoImplicit=false -DrelaxedAutoImplicit=false`; full `lake build RieszChaos`: 20813 jobs. All 58 explicit new declarations print exactly `[propext, Classical.choice, Quot.sound]`; no forbidden tokens or heartbeat overrides.
- Open/assigned: uniform explicit C1 remains open. Replacement `smy3m5o5y`: m1 explicit C1, m2 local order-two difference support, m3 only S5 variation initial values, m4 good-event measurability. E4 remains with `smy3j3xoy/m1`; hInc is not closed.
- Blocked: none new; the previous whole-S5VariationInput route was split after the initial `deriv`/u=0 issue. Questions for chief: none.

## 2026-12-25 — S5 local order-two derivative-difference support CLOSED

- Branch/code: `team-b/main` `86a56eb3a242f32daad5409519a15e94a00b6b27`.
- Accepted and integrated `smy3m5o5y/m2`: four modules under `ProofsB/S5/Local/`, proving pointwise first/second force bounds, segment Lipschitz estimates, variable-majorant summand differences, `local_majorant_data`, and `norm_fderivScaledSummandUpdate_diff_le_local_of_close`.
- The final local estimate is `9 * (hQ2.C 2 * (b'/l) * δp * D1 + hQ1.C 1 * δJ) * predictionHAt`; the `9*predictionMAt` majorant and its exact integral are derived from independent-path closeness, not from `predMbar` or an abstract new assumption.
- Checks: independent source rebuild with both strict options and production module build; full `lake build RieszChaos`: 20821 jobs. All 10 new declarations print exactly `[propext, Classical.choice, Quot.sound]`; heartbeat overrides are declaration-local 400000/790000. No frozen statement changed.
- Status: accepted as support only. S5(ii), determinant/two-preimage assembly and `lemma_sign` remain open. `smy3mcd6x` takes the arbitrary-offset determinant adapter (m1) and two-preimage estimates (m2); `smy3m5o5y` continues explicit C1, variation initial values and good-event measurability.
- Blocked: none new. Questions for chief: none.

## 2026-12-25 — explicit independent-path and finite-iteration support

- Branch/code: `team-b/main` `a66239b2d22d76f5e939ddee9f029640f42ccb8d`.
- Independently reviewed `smy3lajo8/m4` artifacts. Repaired the declaration order in the abandoned independent-path draft (its spec referenced a later theorem), then proved the explicit scaled derivative bound `independentScaledDerivBoundExplicit = K * exp K + 1`, with `K = vlasovFieldLipConst hbase` depending only on the profile. This avoids inferring a uniform bound from `independentScaledDerivBound`'s `Classical.choose` spec.
- Integrated eight generic affine/geometric iteration, normed-group telescoping and finite-product perturbation lemmas in `FiniteStep/S5FiniteStepTelescoping.lean`.
- Checks: both strict options, production module builds, and full `lake build RieszChaos`: 20825 jobs. All 16 new declarations print exactly `[propext, Classical.choice, Quot.sound]`; heartbeat overrides are declaration-local 400000. No frozen statement changed.
- Status: supporting results only. The canonical force C1 bound remains with `smy3m5o5y/m1`; S5(ii) and `lemma_sign` are not closed. No new blocker or question for the chief.

## 2026-12-25 — good-event measurability and determinant interfaces CLOSED

- Branch/code: `team-b/main` `5be9f44ff28635b62758068f6aca020ae09543b3`.
- Accepted and integrated `smy3m5o5y/m4`: rational-density reduction and offset continuity prove `measurableSet_predictionRowGoodAt`, `measurableSet_predictionGood` for every N (including N=0), and the exact `S11Input.good_meas` / `S5FiberInput.measurable_good` shapes. `IndependentVlasovFlow.measurable` supplies the required joint measurability; no extra hypothesis remains.
- Recovered and independently reviewed the completed artifacts of exhausted `smy3mcd6x/m1`: `final_one_particle_det_bound_at` and generic `det_ge_half_of_norm_sub_id_le_twenty` / `det_ge_cube_half_of_norm_sub_smul_id_le_twenty`, preserving the exact 1/2 and u³/2 S5 fibre constants. The arbitrary-offset theorem retains its explicit geometric/rate hypotheses and is not an unconditional S5(ii) assembly.
- Checks: independent source rebuilds with both strict options; exact target examples elaborated; full `lake build RieszChaos`: 20831 jobs. All 16 new declarations print exactly `[propext, Classical.choice, Quot.sound]`; the arbitrary-offset heartbeat override is declaration-local 790000. No frozen statement changed.
- Status: good-event measurability and the determinant lower-bound adapter are closed; full `S5FiberInput`, S5VariationInput, S5(ii) and `lemma_sign` remain open. `smy3mcd6x/m2` continues two-preimage estimates; E4 was split into `smy3mp6fb` support salvage and final third-term/four-term assembly after `smy3j3xoy` exhausted with a sorry in `E4FreeQuadMain`.
- Blocked: none new. Questions for chief: none.

## 2026-12-25 — explicit uniform S5 C1 and local smallness CLOSED

- Branch/code: `team-b/main` `ad7cb88ba61c615cc05cff262307da34a28afa22`.
- Accepted and integrated `smy3m5o5y/m1`: explicit cutoff-only derivative constants, `lineTransitionMajorant`, and `forceOrderOneMajorant = max ((2*Ctr)*3^(3-d)) ((2+α)*max 1 ((3/2)^(3-d)))`, matching the k=1 transition/outer Cmax without any N- or lval-dependent choice.
- Proved `scaledPredictionQ_fderiv_bound_uniform_explicit` and constructed actual order-one inputs at both `signB` and `signBPrime`, with the same explicit `C 1`; no `Nonempty` or N-dependent `Classical.choose` witness is used.
- Applied the integrated smallness bundle: all eight `LocalSmallnessCore` conditions hold eventually for the actual structures, including `eventually_Kloc_lt_one_explicit`. This closes the explicit-C1/local-smallness input, not S5(ii) or `lemma_sign`.
- Checks: independent source rebuild with both strict options and production build; full `lake build RieszChaos`: 20837 jobs. All 20 new declarations print exactly `[propext, Classical.choice, Quot.sound]`; heartbeat override is declaration-local 790000. No frozen statement changed and no fixed power of N is lost.
- The 721-line single-proof transition module is recorded as a size exception in `DEVLOG.md`; the other two modules are below 450 lines.
- Open/assigned: `smy3m5o5y/m3` continues only the S5 variation initial values, `smy3mcd6x/m2` the two-preimage estimates, and `smy3mp6fb` the E4 support/final assembly. Full geometric S5FiberInput assembly remains open. Questions for chief: none.

## 2026-12-25 — S5 initial variation: additive bound and formal obstruction

- Branch/code: `team-b/main` `8e8b4b743cdad4f53ac2ae37d357666caf0bc30d`.
- Accepted and integrated `smy3m5o5y/m3`: exact t=0 background/tested reductions, separate ambient-derivative cases at u=0, the defect/delta decomposition, and an unconditional initial estimate `variationSize ≤ C1 |Δ| + C2 (1+|v|)` with explicit profile-only constants for actual background and tested paths.
- Proved the formal obstruction: at `Δ=0`, `0<u<1`, the pure `C0|Δ|` initial bound forces both independentVariation and independentTimeTranslationDefect to vanish. Also integrated a concrete twisted-free characteristic family showing that ambient `deriv` at s=0 can be the junk value 0 despite a nonzero one-sided Vlasov field.
- **Open statement issue, not a claimed refutation:** the pure delta_zero/tau_zero input is not closed. `S5InitialVariationInput.of_defect_zero` is conditional support only. The member's time-dependent toy calculation is not a compiled Riesz-flow counterexample and was not accepted as proof that the actual predicate is false. Replacement `smy3ncls7` adjudicates the simplest actual case N=1, s=0, i=j=0.
- Checks: independent source rebuild with both strict options and production build; full `lake build RieszChaos`: 20845 jobs. All 32 new declarations print exactly `[propext, Classical.choice, Quot.sound]`; no heartbeat overrides or frozen-statement changes.
- `smy3m5o5y` ended with four accepted support directions: explicit C1, local order-two differences, good-event measurability, and initial-variation support. Full S5VariationInput, S5FiberInput, S5(ii), lemma_sign and E4/hInc remain open. Questions for chief: none beyond the recorded open issue.

## 2026-12-25 — E4 free-quadratic support package integrated

- Branch/code: `team-b/main` `4ea7e021322acc0bf13c67ec104dce9635eb1789`.
- Accepted and integrated `smy3mp6fb/m1`: fourteen modules under `ProofsB/E4Free/`, with checked splits of the composition identity, transport cancellation, free-transport decomposition and repeated-pair/scale bounds. The entry import is `E4Free.E4FreeQuadBound`.
- Proved and audited 52 retained declarations, including the uniform beG and regularised-kernel HS bounds, one-variable repeated-pair estimate, exact error-factor inequalities, `exactCoulombFreeTransportTermIncrement_eq`, and `physIncFreeQuadRemainder_eq_decomp`. Four unused old gradient declarations were pruned after separate standard-axiom audits.
- Scale audit: K1/K3/K4 use `exactCoulombErrorFactor_sq_ge_first`, K2 uses `_sq_ge_second`; the K4 estimate has `X4 = 352 CEreg^2 RgC`, with no fixed power of N lost. The old main draft compiles against this package with only its known final sorry.
- Checks: independent rebuild of all fourteen modules with both strict options, production build, and full `lake build RieszChaos`: 20873 jobs. All 52 declarations (48 public and four private helpers) print exactly `[propext, Classical.choice, Quot.sound]`. No frozen statement changed.
- The 703-line `qKernel_gradNorm_time_le` single-proof module is recorded in `DEVLOG.md`; all other salvaged modules are below 450 lines.
- Status: support only. `ExactCoulombPhysFreeQuadBound` and hInc remain open with `smy3mp6fb/m2`, which is proving the missing third term and final four-term assembly. `smy3ncls7` adjudicates the S5 pure initial variation issue and `smy3mcd6x/m2` the two-preimage estimates. Questions for chief: none.

## 2026-12-25 — E4 free-quadratic bound and hInc CLOSED

- Branch/code: `team-b/main` `324062e1d57bd01c1832516a125cb699a738da0f`.
- Accepted and integrated `smy3mp6fb/m2`: `exactCoulombPhysFreeQuadBound_proved` at exactly `ExactCoulombPhysFreeQuadBound D T`, with seven substantive modules split below 450 lines and a wrapper. The previously missing third term is proved by the one-variable repeated-pair estimate with `CEreg`; K2 uses the second error-factor inequality, K1/K3/K4 the first.
- The four L2 bounds are assembled by weighted Cauchy–Schwarz, with `Cfinal = 1+K1c+K2c+K3c+K4c` and log exponent 4, followed by the exact AEMeasurable/ENNReal conversion. No fixed power of N is lost.
- **hInc is closed:** new `E4FreeQuadIncrement.exactCoulombTruncatedIncrementBound_proved` applies the already integrated `exactCoulombTruncatedIncrementBound_of_physFreeQuad` to the proved free-quadratic bound, yielding exactly `ExactCoulombTruncatedIncrementBound D T`.
- Checks: independent rebuild of all final modules with both strict options and production build; full `lake build RieszChaos`: 20891 jobs. All 42 new declarations plus the hInc wrapper and adapter print exactly `[propext, Classical.choice, Quot.sound]`; heartbeat overrides are declaration-local 790000. No frozen statement changed.
- `smy3mp6fb` ended with both support and final directions accepted. hRes and both terminal-supremum bounds remain open and are now assigned to `smy3nt5ab`: m1 `ExactCoulombDiscNonPairingBound`, m2 `ExactCoulombTruncatedQuadraticSupBound`, m3 `ExactCoulombDiscardedQuadraticSupBound`. The full exact-Coulomb identity and truncated soft-error theorem are not claimed.
- Other open work: `smy3ncls7` adjudicates the S5 pure initial variation issue and `smy3mcd6x/m2` the two-preimage estimates. Questions for chief: none.

## 2026-12-25 — S5 two-preimage and section-injectivity support CLOSED

- Branch/code: `team-b/main` `2f16bf547c5ef7185e6be811c2893b9d2c031d12`.
- Accepted and integrated `smy3mcd6x/m2`: eight modules and an umbrella under `ProofsB/S5/TwoPreimage/`, covering convex coercivity/injectivity, scaled-ball geometry, free-flow quadratic error, local-good h/u closeness, exact preimage radii and scaling adapters.
- Proved `fiberX_preimage_close_x_of_local_good` and `_v_...` with exact radii `(1/2)*signBPrime` and `(1/2)*(signBPrime/signH)`, using LocalSmallnessCore, Lipschitz absorption and the scale gap `16 signB*predictionTarget 0 ≤ signBPrime`; all three scale conditions have eventual proofs.
- Proved good-zone section equality from the local derivative fields and the exact S5FiberInput preimage-field shapes. The scaling adapter converts a scaled perturbation δ to x-section δ and v-section hδ.
- Checks: independent rebuild with both strict options and production build; full `lake build RieszChaos`: 20909 jobs. All 39 declarations print exactly `[propext, Classical.choice, Quot.sound]`; no heartbeat overrides or frozen-statement changes.
- Status: support, not full S5FiberInput. Missing quantitative facts are explicitly `ρ≥1` and `‖fderiv scaledPath - freeScaledCLM‖≤δ`; only ∃ρ>0 and a full-derivative norm bound Dstar were available. Replacement `smy3o185o` assigns these separately (m1 derivative perturbation, m2 radius-one neighbourhood).
- `smy3mcd6x` ended solved with determinant support previously integrated and this preimage result. `smy3nt5ab` continues hRes and both terminal suprema; `smy3ncls7` continues the pure initial variation issue. Questions for chief: none.

## 2026-12-25 — radius-one S5 good neighbourhood CLOSED eventually

- Branch/code: `team-b/main` `5ffe1d2958a3cce44505f91ea48bce1c681f7e58`.
- Accepted and integrated `smy3o185o/m2`: factor-two majorant persistence, closed-unit-ball row-sum persistence, unit-ball tested-family propagation, and the `fiberGoodZone` package under `ProofsB/S5/RadiusOne/`.
- Proved `eventually_testedFamily_local_deriv_bounds_of_good_radius_one`: on every PredictionGood-1 centre's closed unit scaled ball, the row sum is at most `2*predictionTarget 0` and the tested derivative is bounded by explicit `m2Dstar`, uniformly in s, Z, n and indices. The explicit independent bound and canonical force C1 remove all N-dependent choices; `m2Dstar ≤ max Dind 4` eventually.
- Proved exact `S5FiberInput.good_zone` compatibility for `fiberGoodZone`, its eventual derivative/row-sum bounds, and differentiability of fiberX and both sections. No good_zone rescaling is needed; the result is eventual in N, with explicit fixed-N thresholds retained in the wrapper.
- Checks: independent rebuild with both strict options and production build; full `lake build RieszChaos`: 20921 jobs. All 25 explicit declarations print exactly `[propext, Classical.choice, Quot.sound]`; no heartbeat overrides or frozen-statement changes.
- Status: radius one and the uniform full-derivative norm bound are closed. The separate scaled perturbation `‖fderiv scaledPath - freeScaledCLM‖≤δ` remains with `smy3o185o/m1`; full S5FiberInput is not claimed. `smy3nt5ab` continues hRes/terminal suprema and `smy3ncls7` the pure initial variation issue. Questions for chief: none.

## 2026-12-25 — S5 free-transport derivative perturbation CLOSED

- Branch/code: `team-b/main` `4b409fab5fa238ae0eba29a7c5af7b6258e730b0`.
- Accepted and integrated `smy3o185o/m1`: direct one-step perturbation `9*C1*Dstar*R`, explicit free-reference comparison, eventual smallness and exact scaling-adapter section bounds under `ProofsB/S5/Perturb/`. The direct order-one route needs no order-two force constant.
- Proved `‖fderiv scaledPath_ind - freeScaledCLM‖ ≤ 2*K*exp(1+K)*h`, `scaledLocalDelta → 0`, `h*scaledLocalDelta → 0`, and the exact x/v section `1/20` and `u/20` bounds on `fiberGoodZone` for each fixed `u>0` and `n≥1`. Radius-one composition uses the uniform explicit `radiusOneDelta`, with no choose-derived bounds.
- Checks: independent rebuild with both strict options and production build; full `lake build RieszChaos`: 20941 jobs. All 36 declarations print exactly `[propext, Classical.choice, Quot.sound]`; heartbeat overrides are declaration-local and below 800000. No frozen statement changed.
- `FreeReference.lean` was split at the checked declaration boundary into 314/171-line modules; `RadiusOneCompose.lean` is 450 lines, all others below 450.
- `smy3o185o` ended solved with radius one and derivative perturbation accepted. **Fixed-offset S5FiberInput assembly is now assigned to `smy3pijtu`**; the current results are not uniform over all u∈(0,h], so no all-offset or S5(ii) claim is made. `smy3nt5ab` and `smy3ncls7` continue their E4 and initial-variation targets. Questions for chief: none.

## 2026-12-25 — STATEMENT_ISSUE: pure S5 initial C|Δ| bound is false

- Branch/code: `team-b/main` `699eba739f9ea38f5d7996edee56b13e0ce95bf3`.
- Accepted and integrated `smy3ncls7/m1`: a fully formal translated-Gaussian counterexample for every `1<α<2`, with kernel Taylor/integral estimates, C¹ field derivative, uniform derivative bounds and an actual characteristic family from CoulombCutoff's time-dependent Lipschitz flow theorem.
- `exists_counterexample_generic` gives an actual IsVlasovCharacteristicFamily with `predictionDelta=0` at N=1,s=0, but nonzero `independentTimeTranslationDefect` at some `0<u<1`, and proves failure of the actual `backgroundVariation` bound `variationSize ≤ C0*|Δ|` for every C0. `not_S5InitialVariationInput_three_halves` proves the exact split predicate is false for every C0,C0'.
- **Consequence:** the pure `delta_zero`/`tau_zero` fields of the auxiliary `S5VariationInput` cannot be used as formulated. The integrated additive estimate `C1|Δ|+C2(1+|v|)` remains valid. A corrected recurrence needs a defect/additive term or a good-event lower bound on Δ; no frozen statement was edited. Full S10 assembly must not assert the refuted pure input.
- Checks: independent rebuild of all nine modules with both strict options and production build; full `lake build RieszChaos`: 20959 jobs. All 58 declarations print exactly `[propext, Classical.choice, Quot.sound]`; no heartbeat overrides or custom axioms.
- `smy3ncls7` ended solved with the counterexample accepted. `smy3pijtu` continues fixed-offset S5FiberInput assembly and `smy3nt5ab` the remaining E4 inputs. Questions for chief: the exact corrected initial predicate should replace the refuted one in the S10 interface; the additive form is already available.

## 2026-12-25 — fixed-offset S5FiberInput CLOSED

- Branch/code: `team-b/main` `9b5871312507f760c5f484c93242cfb15a92bf77`.
- Accepted and integrated `smy3pijtu/m1`: `eventually_nonempty_S5FiberInput` in `ProofsB/S5/Assembly/S5FiberAssembly.lean`. For fixed `u>0`, eventually in N, all s∈Icc 0 T, distinct i,j, configurations Z, n≥1 and u≤signH admit a full `S5FiberInput` with `S := fiberGoodZone`.
- Every field is filled at its exact type: measurable_good, continuous_X from differentiability, good_zone, both section differentiabilities, exact 1/20 and u/20 derivative bounds, both determinant lower bounds and both preimage fields (using explicit smallness, Lipschitz absorption and the scale gap). No field was weakened or omitted.
- Checks: independent strict rebuild and production build; full `lake build RieszChaos`: 20961 jobs. The theorem prints exactly `[propext, Classical.choice, Quot.sound]`; no heartbeat override or frozen-statement change.
- Scope: `u` is fixed before the eventual filter. This is not a uniform all-offset theorem, S5VariationInput, S5(ii), or lemma_sign. `smy3ptnk1` now targets the uniform `u∈Ioc 0 (signH)` assembly and must sharpen the q/u dependence rather than invoke the fixed-u theorem once per offset.
- `smy3nt5ab` continues the remaining E4 inputs. The pure initial variation predicate remains refuted by the integrated counterexample; no corrected recurrence is claimed. Questions for chief: none.

## 2026-12-25 — discarded quadratic terminal supremum CLOSED

- Branch/code: `team-b/main` `4f1aa115b14533c11383fb3ae92ea1874148ef43`.
- Accepted and integrated `smy3nt5ab/m3`: `exactCoulombDiscardedQuadraticSupBound_proved` at exactly `ExactCoulombDiscardedQuadraticSupBound D T` for every setup and `0<T≤T0`.
- Proved fixed-frame pullback and HS invariance, discarded row/column L1 bounds, Schur/HS increment estimates, product-law pair-average increments, dyadic terminal-sup chaining, ENNReal sSup and L2-to-L1 conversion. Final absorption uses `sqrt(1+log(1/d)) ≤ 1+log N` and `(1+log N)^2 ≤ N^σ`, yielding exactly `C*a/d`; no untruncated |x|^-4 route is used.
- Checks: independent rebuild of all source modules and final production build; full `lake build RieszChaos`: 20979 jobs. All 41 declarations print exactly `[propext, Classical.choice, Quot.sound]`. No frozen statement changed.
- Integration cleanup: eight modules under `ProofsB/E4DiscSup/`, all below 450 lines, with qualified imports and declaration-local heartbeat overrides only (790000).
- Status: hInc and the discarded quadratic supremum are closed. `ExactCoulombDiscNonPairingBound` (hRes) and `ExactCoulombTruncatedQuadraticSupBound` remain with `smy3nt5ab/m1,m2`; the full identity/soft-error theorem is not claimed. `smy3ptnk1` continues the uniform all-offset S5 fibre assembly. Questions for chief: none.

## 2026-12-25 — all-offset S5 fibre input: exact reduction and obstruction

- Branch/code: `team-b/main` `25f3ceae340a3b7e43d34afdd6ad74eb85f5a58b`.
- Accepted and integrated `smy3ptnk1/m1`: factorized one-step and closed-ball perturbation with the exact `q/h` factor, the growing global-majorant coefficient, and the `UniformScaledPerturbation` / `UniformEarlyRowMajorant` predicates under `ProofsB/S5/Uniform/`.
- Proved three conditional full-field assembly theorems: if the scaled derivative error is bounded by `(u/signH)*Δ` uniformly for all offsets with Δ→0 (or the 1/20 threshold), then all S5FiberInput fields follow uniformly. Also proved `not_uniform_of_fixed_offset_eventual`, refuting any naive conversion from fixed-u eventual bounds to a uniform threshold.
- **Resolved by position-row sharpening (2026-12-26, code `cf527e19`):** the velocity-output boundary-layer spike does not obstruct the position-output fields of `S5FiberInput`. The nested position integral supplies an additional `u/h`; see the following entry. No dynamical counterexample is asserted.
- Checks: independent strict rebuild and production build; full `lake build RieszChaos`: 20987 jobs. All 11 declarations print exactly `[propext, Classical.choice, Quot.sound]`; heartbeat overrides remain declaration-local below 800000. No frozen statement changed.
- Integration: four modules below 450 lines with preserved declarations/namespace contexts and qualified imports. Fixed-u S5FiberInput remains closed; the all-offset resolution is reported below. `smy3nt5ab` continued hRes and the truncated quadratic supremum. Questions for chief: none.

## 2026-12-26 — unconditional all-offset S5FiberInput CLOSED

- Branch/code: `team-b/main` `cf527e1905ccb894d66355707648a5217d81f1f8`.
- Accepted and integrated `smy3qvjvh/m1`: `RieszChaos.ProofsB.S5Uniform.eventually_nonempty_S5FiberInput_uniform`. Eventually in N, uniformly for every admissible s, distinct i,j, Z, n≥1 and every u∈Ioc 0 (signH row N), the exact `S5FiberInput` structure is inhabited with `S := fiberGoodZone`; every original field is supplied.
- Resolution: only the position-output row enters `fiberX`. Its nested integral gives `‖fst ∘ fderivScaledSummandUpdate‖ ≤ (u/h)·9*C1*D*H`; the good unit-ball row sum yields `(u/h)*C_N` with `C_N→0`. The scaling adapters then give x-error ≤ C_N ≤ 1/20 and v-error ≤ u*C_N ≤ u/20 with one N-threshold for all offsets. The earlier blocker is resolved by this sharpening, not by a dynamical counterexample.
- Checks: independently rebuilt the amalgamated source, then rebuilt all six split production modules with both strict options. Full `lake build RieszChaos`: 20999 jobs. All nine declarations print exactly `[propext, Classical.choice, Quot.sound]`; declaration-local heartbeats are 400000/600000. The five PositionRow declarations were partitioned byte-for-byte; all modules are below 450 lines. No frozen statement changed.
- Open: S5VariationInput still uses the formally refuted pure initial C|Δ| predicate; the additive/defect recurrence and then S10/S5(ii)/lemma_sign remain open. This commit does not close them.
- E4 handoff: `smy3nt5ab/m1,m2` ended without solutions. The last hRes compiling file is `TransportAux.lean` (`physKernel_beG_increment_l2_bound`); the missing piece is transport assembly. The truncated-supremum artifacts stop after `L4Chain` and generic pair-moment support; the concrete pair fourth moment is missing. Replacement `smy3ryzkn` splits these into transport, pair fourth moment, and conditional L4 assembly. hRes, the truncated supremum, exactCoulomb_identity and the full soft-error theorems are not claimed closed.
- Blocked/questions for chief: no all-offset blocker remains. The exact corrected initial variation interface still needs to replace the refuted pure predicate, as previously reported.

## 2026-12-26 — separate discarded quadratic non-pairing bound CLOSED

- Branch/code: `team-b/main` `fdfc0abdabc3d7f4ab35c511546b909d152f627d`.
- Proved `exactCoulombDiscQuadraticBound_proved : ExactCoulombDiscQuadraticBound D T` for every setup and `0<T≤T0`, with logarithmic exponent `k=0`. This is the separate predicate consumed by `nonPairingBound_of_separate_closed`, distinct from the previously closed `ExactCoulombDiscardedQuadraticSupBound`.
- Proof: rewrite `exactCoulombDiscQuadraticInnerSup` as `ecQuadDiscSup`, apply `exactCoulombDiscardedQuadraticSupBound_proved`, then use `pairingConst_le_discardFactorLog` to absorb `a/d` into `exactCoulombDiscardFactorLog σ N 0`. No new analytic hypothesis or untruncated kernel is used.
- Checks: strict source build; full `lake build RieszChaos`: 21001 jobs. The new theorem prints exactly `[propext, Classical.choice, Quot.sound]`; one 41-line module, no heartbeat override, no frozen statement changed.
- Open: hRes is now reduced to `ExactCoulombDiscTransportBound`, assigned to `smy3ryzkn/m3`; once proved, the existing separate-bounds assembly closes `ExactCoulombDiscNonPairingBound`. The truncated quadratic supremum remains split between pair fourth moment and conditional L4 assembly. Full exactCoulomb_identity and soft-error theorems are not claimed.
- Other work: `smy3sbr9s` investigates the corrected additive S5 variation recurrence and sharp initial interface. Questions for chief: none new.

## 2026-12-26 — conditional L4 truncated-supremum assembly integrated

- Branch/code: `team-b/main` `0345741211559a7b3cf226f9a161f8a87cae7ec8`.
- Accepted and integrated `smy3ryzkn/m1`: `exactCoulombTruncatedQuadraticSupBound_of_fourthMoment` and real/ENNReal variants. The explicit remaining input is `TruncatedQuadraticFourthMomentIncrement D T`: eventually, every increment has real fourth moment at most `(C*d*sqrt ℓ)^4*(t'-t)^2`, with `d=softCutoffScale` and `ℓ=softLogScale`.
- The L4 dyadic chain gives terminal-sup L1 at most `16*A*sqrt(T-s)`, hence the exact target with constant `16*sqrt(T)*C`, avoiding the logarithmic loss of the naive L2 chain. Zero diagonal, terminal-time continuity, configuration measurability, fourth-power integrability and real-to-ENNReal conversion are all proved.
- Checks: independent clean rebuild of all three submitted modules with both strict options; production split into five modules and full `lake build RieszChaos`: 21031 jobs. All 22 declarations print exactly `[propext, Classical.choice, Quot.sound]`. Declaration blocks were preserved byte-for-byte; no heartbeat overrides or frozen-statement changes.
- Integration note: `L4Sup.lean` is a documented 486-line single-proof exception in DEVLOG; the other four modules are below 450 lines. A corrupt truncated generated `Defs.setup.json` from the first failed parallel build was moved to scratch and regenerated successfully; the final root build is green.
- Status: conditional support only. `smy3ryzkn/m2` must prove the physical fourth-moment input, and `smy3ryzkn/m3` the discarded transport bound. The unconditional truncated quadratic supremum, hRes, exactCoulomb_identity and full soft-error theorems are not claimed closed.
- `smy3sbr9s` continues the additive S5 variation recurrence and sharp initial interface. Questions for chief: none.

## 2026-12-26 — discarded transport and combined non-pairing bound CLOSED

- Branch/code: `team-b/main` `2f9f4897c50de204b86073efbb53e923a2490310`.
- Accepted and integrated `smy3ryzkn/m3`: `exactCoulombDiscTransportBound_proved : ExactCoulombDiscTransportBound D T` for every setup and `0<T≤T0`. The same file proves `exactCoulombDiscNonPairingBound_proved` by applying `nonPairingBound_of_separate_closed` to transport and the production `exactCoulombDiscQuadraticBound_proved`; hRes is therefore closed with no new hypotheses.
- Transport proof: on collision-free configurations split into repeated-pair and distinct-triple sums. Repeated pairs use `discardedForceKernel_total_l1` and two-coordinate product marginals. The centred triple sum uses `weighted_terminalSup_le'`; the `N⁻²` normalisation over `N²` pairs leaves exactly one `√N` factor. Both terms absorb into `(1+log N)(a d⁻³ + √N a d⁻¹)`, hence `exactCoulombDiscardFactorLog σ N 1`. The `s=T` case is proved separately.
- Checks: clean topological rebuild of all 18 previously missing source modules, including `EcTAB`, `EcUCalc`, `EcTPair`, `EcUFlow`, every older E4Disc dependency and the four final transport modules. Production integration has 19 modules; full `lake build RieszChaos`: 21085 jobs. All 86 declarations print exactly `[propext, Classical.choice, Quot.sound]`. `TransportBound` alone has declaration-local heartbeat 750000; no frozen statement changed.
- Integration: the three large older files were split at checked declaration/namespace boundaries; all 11 split blocks were verified byte-for-byte. `ChainingOscSq.lean` is a documented 583-line single-proof exception; the other modules are below 450 lines. No olean-only dependencies remain.
- Open: `ExactCoulombTruncatedQuadraticSupBound` still requires the physical `TruncatedQuadraticFourthMomentIncrement`, assigned to `smy3ryzkn/m2`; its conditional L4 assembly is already integrated. The full exact-Coulomb identity and truncated soft-error theorem remain unclaimed. The discarded conditional closing term can now be instantiated, but its frozen proof wiring is a separate step.
- `smy3sbr9s` continues the corrected S5 variation recurrence. Questions for chief: none.

## 2026-12-26 — additive S5 variation recurrence and good-event scale support

- Branch/code: `team-b/main` `3d01a58463779173d3511e9d7c5b25be243a2800`.
- Accepted and integrated `smy3sbr9s/m1`: `S5VariationInputAdd` keeps the original recurrence fields and adds explicit nonnegative `Rdelta`/`Rtau`; `initialVariationAdd_le` realizes the valid defect envelope `C2(1+|v_k|)`. Zero-remainder conversions recover the old `S5VariationInput`, `predictionVerr`, `trpred_of_S5` and `eq_trpred_good` conclusions.
- Generalized S10 recurrence: `predictionVerrAdd = predictionVerr + B1^*(B0^*)^(n-1) Rdelta`, with tested remainder `rowJ^n Rtau` and tail form `(N^{-100}/C0') Rtau`. Proved good-row propagation, product-law L1 velocity moments, measurability/integrability and the exact exponent `E(n)+1<-99`; expected propagated row-mean is `≤ M C2 N^{-99}`, hence `≤ M C2 N^{-1}`.
- Checks: independent rebuild of all six modules with both strict options; full `lake build RieszChaos`: 21097 jobs. Expanded the audit to all 41 new declarations, including structures/definitions and linearity lemmas: every one prints exactly `[propext, Classical.choice, Quot.sound]`. No heartbeat overrides or frozen-statement changes.
- Scope: this is algebraic and good-event scale support, not construction of the actual `S5VariationInputAdd`; `delta_bounds`, `delta_coarse`, `delta_final`, `tau_bounds` and `tau_step` remain the analytic S5(ii) content. The bad-event argument and full S11/m1_unweighted interface occur only in the member's prose ledger and are NOT accepted as compiled results. S5(ii), lemma_sign and eq:transcost remain open.
- `smy3sbr9s/m2` continues the sharp initial interface; `smy3ryzkn/m2` continues the physical fourth moment. Questions for chief: the additive interface is now available for the previously reported pure-initial STATEMENT_ISSUE.

## 2026-12-26 — frozen discarded exact-Coulomb soft-error bound CLOSED

- Branch/code: `team-b/main` `8b01830a78c0dbee2883dedccc2ce2b5b05b7ef7`.
- Replaced only the `sorry` in `RieszChaos.exactCoulomb_softerror_bound_discarded` by `ProofsB.exactCoulomb_softerror_bound_discarded_of_nonpairing D hTpos hT (ProofsB.E4Disc.exactCoulombDiscNonPairingBound_proved D hTpos hT)`, adding the corresponding transport import. The frozen statement was mechanically verified byte-identical to HEAD.
- The conditional closing term and every dependency checked along its path (non-pairing assembly, pairing bound, inner-supremum decomposition, discarded L1 definition and quadratic measurability) print exactly `[propext, Classical.choice, Quot.sound]`.
- Checks: rebuilt `RieszChaos.Soft.ExactCoulomb` before auditing (avoiding the stale pre-edit olean), then full `lake build RieszChaos`: 21097 jobs. The discarded theorem itself prints exactly `[propext, Classical.choice, Quot.sound]`.
- Open: `exactCoulomb_identity` and `exactCoulomb_softerror_bound_truncated` remain the two sorries in `Soft/ExactCoulomb.lean`; the truncated quadratic supremum still awaits its physical fourth-moment input. No claim is made for those nodes.
- `smy3ryzkn/m2` and `smy3sbr9s/m2` continue the fourth moment and sharp initial interface respectively. Questions for chief: none.

## 2026-12-26 — sharp S5 initial interface and PredictionGood non-implication

- Branch/code: `team-b/main` `5ab32627d2c294cbe2a052c2c1dce647750b4f1d`.
- Accepted and integrated `smy3sbr9s/m2`: general-s bounds `variationSize ≤ C1|Δ_k| + C2(1+u|v_k|)` and `≤ C1|Δ_k| + C2(1+signH*|v_k|)` via the sharpened free-flow position estimate. For `s>0`, a new Vlasov-drift `<z>^-16` bound, dominated-convergence spatial-density derivative and uniform time-Lipschitz Riesz field give defect `≤ C u(1+|v_k|)` and initial bounds `≤ C1|Δ_k| + C2*signH*(1+|v_k|)`. Constants are profile-only; the `u=0` junk-derivative branch correctly keeps the general additive constant.
- Proved `no_predictionGood_lower_bound_on_velocity_or_delta`: a genuine `StrongProfile 2 1 f` from the non-Gaussian `spExpDatum`, an `IndependentVlasovFlow`, and a threshold such that for every good constant and prescribed velocity, an N=1 configuration satisfies `PredictionGood`, `predictionDelta=0`, and that velocity. Empty row sums and the bounded centred-force process give the good event; parity gives `E_0(0)=0`. PredictionGood alone therefore supplies no velocity/Δ lower bound.
- Checks: independent rebuild of all seven modules with both strict options; full `lake build RieszChaos`: 21111 jobs. Expanded the audit to all 36 declarations: exactly `[propext, Classical.choice, Quot.sound]`. `SharpFreeReference.lean` is a documented 475-line single-proof exception with declaration-local heartbeat 600000; no frozen statement changed.
- Scope/limitations: no full StrongProfile counterexample to the pure C|Δ| bound is claimed. The sharp remainders can be used in the additive S5 interface, but actual recurrence construction, S5(ii), S10RowInputs, lemma_sign and unconditional S11 assembly remain open. `smy3sbr9s` ended solved.
- `smy3ryzkn/m2` continues the physical fourth-moment estimate. Questions for chief: none.

## 2026-12-26 — truncated quadratic terminal supremum CLOSED unconditionally

- Branch/code: `team-b/main` `cab5dfc74c86bc406dc1171325d7e3283dc3735f`.
- Accepted and integrated `smy3ryzkn/m2`: abstract `pairKernelAverage_fourth_le` with constants 100 and physical `truncatedQuadraticFourthMomentIncrement_proved`/`_predicate_proved`. The abstract bound handles N=1, separately centred bounded measurable kernels, iid slice moments, Hölder/Young cross terms, and requires no symmetry hypothesis.
- Physical proof: uniform pointwise `L=4 CP Cq`, fixed-frame HS and row-L2 increment bounds `O(d sqrt(1+ell) min(sqrt Δ,Δ/sqrt d))`, pullback invariance of HS and row-square integrals, and absorption of the `N^(-1/2)L²K` term using `σ<1/6`. No fixed power of N is lost.
- **Closure checked:** `M2FourthPair.Closing.exactCoulombTruncatedQuadraticSupBound_proved` instantiates the already integrated L4 assembly with the physical predicate and proves exactly `ExactCoulombTruncatedQuadraticSupBound D T`, with standard axioms. This is no longer a conditional reduction.
- Checks: clean rebuild of all nine submitted modules with both strict options; production split into 12 modules and full `lake build RieszChaos`: 21137 jobs. All 38 declarations print exactly `[propext, Classical.choice, Quot.sound]`. Six split declaration blocks were verified byte-for-byte. `PhysIncrement.lean` is a documented 561-line single-proof exception; the other modules are below 450 lines.
- Open: `exactCoulomb_identity` and `exactCoulomb_softerror_bound_truncated` remain. All four E4 inputs `hInc`, `hRes`, `hQuadTruncSup`, and `hQuadDiscSup` are now closed, so the next step is to assemble those with the main team's existing regularity/measurability results rather than prove new E4 estimates. `smy3ryzkn` ended solved.
- `smy3sbr9s` also ended solved with the sharp initial interface. Questions for chief: none.

## 2026-12-26 — frozen truncated exact-Coulomb soft-error bound CLOSED

- Branch/code: `team-b/main` `64034e8d9a9ec75928cbbd9f3560ce157b152860`.
- Replaced only the `sorry` in `RieszChaos.exactCoulomb_softerror_bound_truncated` by the existing four-input theorem with `exactCoulombTruncatedSelfZero_proof`, `EcS.ecs_hCont`, `ecr_truncatedMeasurable_proof`, and `E4Inc.exactCoulombTruncatedIncrementBound_proved`. Added direct imports for those results. The frozen statement was mechanically verified byte-identical to HEAD.
- Checks: rebuilt `RieszChaos.Soft.ExactCoulomb`, then full `lake build RieszChaos`: 21139 jobs. Both `exactCoulomb_softerror_bound_truncated` and the previously closed discarded theorem print exactly `[propext, Classical.choice, Quot.sound]`.
- Open: `exactCoulomb_identity` is now the only sorry in `Soft/ExactCoulomb.lean`. Its E4 inputs and the truncated/discarded soft-error bounds are closed, but the full identity still needs the main team's global path integrability and joint measurability inputs (`hQint`, `hInts`, `hJointMeas`), which remain reserved and are not claimed here.
- `smy3ryzkn` and `smy3sbr9s` are both ended solved. Questions for chief: none new.

## 2026-12-26 — STATEMENT_ISSUE: normalized background variation recurrence is false at N=3

- Branch/code: `team-b/main` `e79c07d06b691c033c8f8ae00a62a0f597d6558b`.
- Accepted and integrated `smy3uylek/m1`: `RieszChaos.not_nonempty_S5VariationInputAdd_Zthree`. For every `α,T,f,χ,row,flow,n≥1,s,C0,C0'`, no `S5VariationInputAdd` exists at `N=3`, `i=0`, `j=1`, and the explicit configuration `Zthree`.
- Exact obstruction: `predictionIndexSet 0 1={2}` has empty erase-2, so the first background update is free. For every `u>0`, `variationSize(backgroundVariation ... 1 2 u Zthree) = 2*predictionW`, with `predictionW=(2/3)*‖rieszKernel α e‖>0`. Since `predictionJ 2 2=0`, both `predictionBStar` terms vanish. `delta_bounds` forces `delta 1 2≥2W`, while `delta_final` at n=1 or `delta_coarse` at n≥2 gives `delta 1 2≤W`.
- Consequence: the auxiliary normalized recurrence needs a constant at least 2 on `predictionW`, or an equivalent renormalization of `predictionJ`/the recurrence constant. This is consistent with the implicit TeX constant and the separate factor 2 in `trpred_of_S5`. No frozen statement was edited; the auxiliary `S5VariationInputAdd` correction remains to be made before any actual recurrence construction.
- Checks: independent strict rebuild and full `lake build RieszChaos`: 21141 jobs. All 24 declarations print exactly `[propext, Classical.choice, Quot.sound]`.
- Scope: this does not refute eventual large-N existence with an unconstrained `Rdelta`, does not address `tau_step`, and is not an S5(ii) or lemma_sign counterexample. `smy3uylek/m2,m3` continue tested recurrence and sharp-remainder scale work.

## 2026-12-26 — conditional tested recurrence and unconditional sharp-remainder scale support

- Branch/code: `team-b/main` `d7e7de529ea91e17544ae775d684815a99481265`.
- Accepted and integrated `smy3uylek/m2,m3`; the run ended solved. Six `ProofsB/S5/Tested` modules prove the split `predictionQ` derivative estimate, integrated actual/independent coefficient comparison, and conditional `testedVariation_succ_le_of_step_identity` with an explicit finite constant. Its `hTv`/`hTx` hypotheses remain the exact unproved `mathcalT`/integral-update commutation identities; local comparison, integrability and prior-step bounds are also explicit hypotheses.
- Eleven `ProofsB/S5/SharpScale` modules prove product-law second moments, good/bad propagated-remainder bounds, unconditional general/time-sharp row-mean estimates `O(C2 N^-99)` (the latter with an extra `signH`), and soft-term `O(C2 N^-1)` bounds. The bad-event Young parameter and probability exponent are `N^(Kbad+101)` and `2*Kbad+200`; the final crude `N^3` factor is absorbed without loss of a fixed power.
- The live `S11Input.m1_unweighted` field applies verbatim to the soft term after measurability, omitted-coordinate invariance, nonnegativity and integrability checks. These applications require a supplied `S11Input`: baseline `row_background`, the other S11 fields and `eq:transcost` are not assembled.
- Checks: independent strict rebuilds of both submitted chains, byte comparison of all 81 declaration blocks after declaration-boundary splitting, then full `lake build RieszChaos`: 21175 jobs. All 85 production audit checks print exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, heartbeat overrides, frozen-statement edits or new modules above 450 lines. Existing sorries elsewhere are unchanged.
- Open: actual `tau_bounds`/`tau_step`, background recurrence and its N=3 normalization correction, actual `S5VariationInputAdd`, S5(ii), full S11 and `lemma_sign`. The separate normalization investigation `smy3vrg8y` is active; no actual recurrence or headline closure is claimed. Questions for chief: none.

## 2026-12-26 — minimal S5 source normalization: factor 2 on W

- Branch/code: `team-b/main` `9404923b8f84a709bbf4dcfbc49c3b66aa1f49f5`.
- Accepted and integrated `smy3vrg8y/m1`; the run ended solved. Eight `ProofsB/S5/Normalization` modules define `S5VariationInputAddC c`, `predictionVerrC c`/`AddC c` and their recurrence/trpred algebra. At `c=1` these recover the old structures and zero-remainder conclusions; at `c=2` the two W source terms are doubled, while `B*` and the initial `CΔ` term are unchanged. This matches TeX 1622: velocity and position/u are bounded componentwise, whereas Lean's `variationSize` sums them.
- Minimality/consistency at `Zthree`: every `c<2` is refuted; at `c=2`, every full input has `delta t 2 = 2*predictionW` for `1≤t≤n`. `exists_S5VariationDeltaCore_two_Zthree` explicitly inhabits the delta half for every `n≥1`, using `initialVariationBounds_le` at `t=0` and `2W` thereafter, with zero diagonal `B*`. **No full Nonempty witness is claimed:** `tau_bounds` and `tau_step` remain open.
- Migration: old additive inputs map monotonically into the `c≥1` family. Zero-remainder `c=1` recovers the old S10 statements verbatim; zero-remainder `c=2` gives the old trpred conclusion with `2→4`. The corrected NoJ row estimate doubles only `(n+C0)*C`; soft/bare comparisons acquire factor 2. No exponent condition or fixed power of N changes. Existing `c=1` definitions and downstream S10/S11 declarations were retained as the stronger interface; the new `c=2` layer is the corrected target, and no broad downstream migration was made in this commit.
- Checks: independent strict rebuild of all nine modules, byte comparison of all 52 source/production declaration blocks, then full `lake build RieszChaos`: 21191 jobs. All 52 declarations print exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, heartbeat overrides, frozen-statement edits or modules above 450 lines. Existing sorries elsewhere are unchanged.
- Open: actual background/tested recurrence, full `S5VariationInputAddC 2`, S5(ii), full S11 assembly and `lemma_sign`. The previously integrated tested and sharp-scale support remains conditional/supporting as reported above. Questions for chief: none.
