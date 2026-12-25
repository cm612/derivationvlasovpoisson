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

### 2026-12-25 14:34 UTC — W2: Fisher–Gram transport

`RieszChaos.infoGram_fisher_pullback` identifies the exact Fisher matrix on the doubled-box score convention with the Gram matrix of scores pulled back by the measure-preserving characteristics. It applies equally at time zero (identity) and at time t; the score evolution itself remains a separate input. Pinned Lean build and transitive standard-axiom check passed. Next: common frame bounds and the posterior specialization for `eq:average`.

### 2026-12-25 14:42 UTC — W2: Fisher spectral comparison

`infoGram_quad_integral` and `infoGram_spectral_of_frame` give the integral of the squared score combination and its exact Loewner sandwich. Build and standard-axiom check passed. Next: actual centered frame and information estimate.

### 2026-12-25 14:43 UTC — W2: `eq:average` reduction

`infoGram_average_of_gap` applies the proved full-posterior lemma to a uniform information gap, retaining the factor tending to one and all scale assumptions. No new probability hypothesis is used beyond the exact posterior inputs and the gap. Lean build and standard-axiom check passed. Next: identify the information gap from the evolved score frame.
### Dot P — 2026-12-25 14:49 UTC — claim N3, common-velocity fibre change of variables

Part F translated mat-specific proof delivered at a1c2210. I now take N3–N9 in the new directory `RieszChaos/ProofsB/Mid/` as ordered. N1/N2 statements are not yet on team-b/main (checked 3b8edbc8); will reuse when present.

First root `RieszChaos.ProofsB.mid_common_translation_fibre` in MidShiftDensity.lean, helpers `mid_near_identity_volume`, `mid_near_identity_weighted`, `mid_velocity_density_ratio`: a 1/2-Lipschitz perturbation of the identity on each common velocity fibre has inverse-volume cost 8 via normalized 3-dimensional Hausdorff measure; the bounded strong log derivative gives the pair density ratio exp(2M) for shifts ≤1. Exact weighted fibre inequality, fixed x_i,x_k and relative velocity, no independence of impulse, no N-loss. Four declarations compiled with pinned Lean 4.37.0, standard three axioms only. Next: product-fibre upgrade and common shift variations/annular impulse bounds.
### W1 — 2026-12-25 14:38 UTC — eq:aff-mod, fixed-density Hellinger estimate

`w1_affinity_integral_modulus` in `ProofsB/InfoData/AffinityScalar.lean`, with `w1_affinity_sqrt_sub_sq` and `w1_affinity_pointwise`, is verified with the pinned Lean 4.37.0 and pinned Mathlib imports; all three #print axioms are exactly propext, Classical.choice, Quot.sound. No sorry or frozen statement changes. The estimate is |A(p,q)-A(p,r)| ≤ sqrt(∫|q-r|), with p a probability density, including zero distance; the proof uses a scalar AM–GM bound. The exact Newton pullback and uniform L¹ bound of the transported product derivative remain. Phase 1 translated near assembly is drafted with the now-integrated Team C class and W2 visits/tubes; its cold dependency build is still running, so this independent Part B support lemma was checked while waiting, not a claim that any translated field is closed.

### W1 — 2026-12-25 14:51 UTC — eq:aff-mod, transport integral reduction

`TransportIntegral.lean`: `w1_transport_L1_of_occupation` and `w1_transport_pointwise_ftc` passed the pinned Lean/Mathlib build and #print axioms (three standard axioms only). The transport derivative is integrated pointwise off one null set, then Tonelli gives C|b-a| from the uniform Eulerian L¹ rate C; endpoint atoms or extra configuration-wise bounds are unnecessary. The full fixed-affinity node still needs the Eulerian product derivative estimate O(N) and the exact pullback, which are being formalized. No frozen statement or other team's file changed.



### W2 — 2026-12-25 14:58 UTC — identify Fisher difference with the adjoint tube compression

`infoGram_tube_gap_identity` gives the exact compressed matrix identity; `infoGram_fixed_profile_gap` applies the proved tube theorem under the two score-frame identities. Its constants are profile-dependent; the uniform oscillatory encounter bound is still needed. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 14:58 UTC — prove the lower bound for the centered bump frame

`infoGram_centered_frame` retains the factor 1-r in the lower bound when the bumps miss mass at least 1-r. Next: use the centered parameter scores. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 14:58 UTC — transfer frame bounds through the evolved scores

`infoGram_common_frame` gives common initial/evolved frame constants c/4 and 9C/4 from the half-norm perturbation. The transport bound is explicit. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:02 UTC — prove the pointwise optional-mixture weight bound

`infoGram_mixture_weight` bounds the nonnegative lost score mass by δ(f+W), without a separate lower bound on f. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:02 UTC — bound the Hilbert–Schmidt cost of a mixture

`infoGram_mixture_HS_bound` proves squared cost O((m^24/N)^2) from m^6 coordinates and the entry bound of order m^18/N. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:02 UTC — derive the fixed-data event bound from affinity

`infoGram_fixed_event` gives the likelihood-event comparison on the actual fixed-data laws, with density formulas and a collision-free representative. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:02 UTC — reduce the frozen fixed-finite theorem to time-uniform affinity

`infoGram_fixed_finite_of_uniform_affinity` has the exact frozen conclusion, under the explicit uniform affinity input O(N^(-3P/2)). Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:02 UTC — reduce the frozen fixed-distribution theorem to averaged affinity

`infoGram_fixed_distribution_of_average` has the exact frozen conclusion under the explicit averaged affinity input with exponent -3cL_N/2. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:02 UTC — interpolate the affinities from the time grid

`infoGram_affinity_of_grid` propagates grid bounds with the exact additive price C sqrt(N δ) of the W1 modulus. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:02 UTC — select eventual grid bounds by Markov and Borel–Cantelli

`infoGram_grid_selection` handles a finite grid at each N and summable local failure budgets, without assuming independence. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:02 UTC — assemble the frozen fixed-finite conclusion from grid averages

`infoGram_fixed_finite_of_grid_averages` selects one smooth datum and uses the time modulus, summable grid failure probabilities, and the mesh inequality. Construction of the law and analytic average remain explicit. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:02 UTC — reduce both frozen short-time conclusions to averaged estimates

`infoGram_short_of_average` proves both exact short-time statements with explicit averaged subsequence and summability inputs; uses dominated convergence and same-datum subsequence selection. Pinned Lean checked; transitive axioms standard only.




### W2 — 2026-12-25 15:06 UTC — derive the exact centered initial parameter scores

`infoGram_initial_score` computes the Fisher score in each direction from the within-box derivative of the log normalizer. Pinned Lean build and transitive standard-axiom audit passed.




### W2 — 2026-12-25 15:06 UTC — integrate the bound on each optional-mixture entry

`infoGram_mixture_entry` bounds the Gram entry cost by twice the mixture fraction times a bound on the score product. Pinned Lean build and transitive standard-axiom audit passed.




### W2 — 2026-12-25 15:06 UTC — normalize the crossing clock and make model constants uniform

`infoGram_model_uniform` uses the relative-speed change of clock to make all encounter tolerances uniform for speeds in [1,Wmax]. Pinned Lean build and transitive standard-axiom audit passed.




### W2 — 2026-12-25 15:06 UTC — prove the normalized transverse score contrast

`infoGram_oscillatory_score` gives a positive order-one transverse component on the opposite cosine slices, with perturbation 2E+2Ld. Pinned Lean build and transitive standard-axiom audit passed.




### W2 — 2026-12-25 15:06 UTC — restore the frequency in the local encounter gain

`infoGram_encounter_gain` gives L/(16 Wmax r) for the kernel with the bounded additive field error explicit. Pinned Lean build and transitive standard-axiom audit passed.




### W2 — 2026-12-25 15:06 UTC — find a fixed width in each cosine period

`infoGram_cosine_period` identifies one subinterval for each sign, with the prescribed threshold. Pinned Lean build and transitive standard-axiom audit passed.




### W2 — 2026-12-25 15:06 UTC — prove the cosine slices have uniformly positive volume

`infoGram_cosine_mass` retains at least 1/48 of any interval spanning four periods, uniformly over translates and frequency. Pinned Lean build and transitive standard-axiom audit passed.




### W2 — 2026-12-25 15:06 UTC — identify the full posterior affinity with the fixed-datum affinity

`infoGram_posterior_pointwise_fixed` checks both definitions using the exact Radon–Nikodym densities and the identity marginal at k=N. Pinned Lean build and transitive standard-axiom audit passed.




### W2 — 2026-12-25 15:06 UTC — integrate the active block posterior over the other blocks

`infoGram_average_independent_block` applies the product-law Fubini step with a.e. agreement, so the averaged posterior bound passes to the full data law. Pinned Lean build and transitive standard-axiom audit passed.




### W2 — 2026-12-25 15:06 UTC — sum all disjoint scales in the information matrix

`infoGram_scale_sum` gives the c L² t log m gap from the uniform per-scale entry mass and sufficient disjoint scales. The crossing-to-cube assembly remains next. Pinned Lean build and transitive standard-axiom audit passed.

### W1 — 2026-12-25 14:55 UTC — eq:param-der, scalar logarithmic mixture jets

`InfoData/MixtureJets.lean`: `w1_mix_log_deriv`, `w1_mix_weight_deriv`, `w1_mix_coeff_bounds` and their two domain lemmas compile with pinned Lean 4.37.0/Mathlib, all standard axioms only. For log(a exp(x)+b), the multiplying weight θ lies in [0,1], θ'=θ(1−θ), and the three coefficients θ, θ(1−θ), θ(1−θ)(1−2θ) are all bounded by one, even when the fixed density dominates the moving one. This isolates the mixture step in eq:param-der without a small-density denominator. The exact perturbation-family interface is drafted using the existing `PosteriorDerivativeBounds`; source module build is pending. The translated near and repeated assemblies and short boundary probability comparison are still awaiting the cold project rebuild; no headline claim.

### W1 — 2026-12-25 15:03 UTC — eq:aff-mod, exact two-coordinate force moment

`w1_lintegral_pair_pi`, `w1_pair_pi_sum_le` in `InfoData/PairMoment.lean` compile with the pinned toolchain and only the three standard axioms. The pair identity holds for any nonnegative measurable kernel, without a bounded-kernel assumption; the ordered-pair sum has the exact N(N−1) prefactor. This supports the true Coulomb force in the O(N) transport-rate bound after its 1/N normalization. No frozen statement changes. `Fixed.lean` is now actually compiled from main (the three known open nodes remain); the exact pullback, one-particle derivative identities, and parameter-family interface are next in the checker.

### W1 — 2026-12-25 15:12 UTC — eq:aff-mod, Vlasov cancellation at the frozen regularity

`AffinityRate.lean` compiled against the actual `RieszChaos.Information.Fixed` module: `w1_fixed_score_inner`, `w1_fixed_space_deriv` and `w1_fixed_vlasov_rate` have exactly the three standard axioms. The closed-strip transport derivative for f along a Newton velocity (v,A) is f times the velocity score paired with A−E, so the full spatial streaming term cancels by the frozen Vlasov equation, at the prescribed C¹ regularity including endpoints. This removes a separate derivative-tail estimate for the moving density and leaves the uniform force moment and the explicit fixed-weight derivative. The statement and assumptions are unchanged.

### W1 — 2026-12-25 15:14 UTC — exact eq:perturb / eq:param-der statements for W2

`InfoData/PerturbInterface.lean` was successfully elaborated with the actual Fixed and PosteriorDefs imports on pinned Lean. #print axioms for `w1PerturbDatum`, `W1PerturbInput`, `W1PerturbExistence`, `w1PerturbLaw`, `W1PerturbParameterRegularity` is standard three only. These are typed proof obligations/explicit hypothesis interfaces, NOT claims of existence yet. `W1PerturbParameterRegularity M C` gives the exact normalized perturbation family and the existing `PosteriorDerivativeBounds` for the actual fixedQ with both choices, uniform over m, ell, N and other frozen block values, on [0, τ/L]. `W1PerturbExistence M C` isolates the first iteration result and score bound. W2 can use these as explicit hypotheses now. This interface was compiled before the 15:08 reprioritization; no further Part B proofs until the translated near and repeated clauses are delivered.

### W2 — 2026-12-25 15:43 UTC — information matrices: EncounterVolume

`infoGram_encounter_box_volume` computes the crossing volume with a transverse normal that varies with both velocities; the spatial fibre volume is exactly unchanged. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:43 UTC — information matrices: EncounterNormal

`infoGram_transverse_properties` and `infoGram_transverse_measurable` construct the measurable unit normal with the needed lower projection onto the oscillatory axis. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:43 UTC — information matrices: VelocitySlices

`infoGram_velocity_slice_mass` gives frequency-uniform volume for each of the two opposite cosine-sign slices. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:43 UTC — information matrices: VelocityGeometry

`infoGram_velocity_geometry` supplies relative speed in [1,4], a unit transverse normal, and the two exact opposite cosine constraints on these slices. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:43 UTC — information matrices: EncounterFlowCompare

`infoGram_encounter_flow_compare` and `infoGram_encounter_separation` control deviation from free crossing and give the full trajectory separation with explicit small-time conditions. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:43 UTC — information matrices: EncounterKernelPath

`infoGram_encounter_kernel_path` proves the quantitative full-kernel lower bound L/(64r) for stable crossings under explicit field and score bounds; it includes the mean-field centering terms. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:43 UTC — information matrices: EntryLower

`infoGram_entry_lower` transfers positive lower bounds for the exact kernel to full bump-pair entries without fixing the crossing velocities. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:43 UTC — information matrices: GapStable

`infoGram_gap_stable` and `infoGram_gap_error_split` pass a Frobenius lower bound through operator and optional-mixture errors. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:43 UTC — information matrices: AverageRates

`infoGram_posterior_rate` and `infoGram_grid_mesh_price` provide parameter and time-grid arithmetic for turning the information estimate into the fixed-data event. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:43 UTC — information matrices: EncounterUnion

`infoGram_encounter_union` turns the frequency-uniform single-clock volume bound into a t r² union bound using only geometric separation. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. Part F remains first for insertion of the remaining team clauses; these Part B proofs are independent of them.

### W2 — 2026-12-25 15:49 UTC — information matrices: EncounterPullback

`infoGram_encounter_pullback` transfers measurable crossing-region mass through the Vlasov frame under common compact density bounds. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. The remaining Part F team inputs are not yet available to insert.

### W2 — 2026-12-25 15:49 UTC — information matrices: OscillatoryBox

`infoGram_oscillatory_box_volume` gives an explicit positive r³ coefficient independent of frequency. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. The remaining Part F team inputs are not yet available to insert.

### W2 — 2026-12-25 15:49 UTC — information matrices: EncounterTwoTolerances

`infoGram_encounter_flow_two_tolerances` keeps the relative spatial tolerance distinct from the absolute velocity tolerance, so increasing the frequency does not shrink the crossing-volume coefficient. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. The remaining Part F team inputs are not yet available to insert.

### W2 — 2026-12-25 15:49 UTC — information matrices: EncounterKernelUniform

`infoGram_encounter_kernel_uniform` proves the exact L/(64r) bound with the independent tolerances. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. The remaining Part F team inputs are not yet available to insert.

### W2 — 2026-12-25 15:49 UTC — information matrices: OscillatoryStable

`infoGram_oscillatory_stable` extends the oscillatory crossing gain to nearby points in initial coordinates; its velocity error is O(r), while its relative spatial tolerance remains fixed. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. The remaining Part F team inputs are not yet available to insert.

### W2 — 2026-12-25 15:49 UTC — information matrices: EncounterSupport

`infoGram_oscillatory_initial_support` and its two support lemmas put the box and its flow pullback in compact sets independent of frequency. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. The remaining Part F team inputs are not yet available to insert.

### W2 — 2026-12-25 15:49 UTC — information matrices: EncounterCount

`infoGram_encounter_count` turns crossing-region mass and whole-cell positivity into the c L²t lower bound at a single scale, with explicit common constants. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. The remaining Part F team inputs are not yet available to insert.

### W2 — 2026-12-25 15:49 UTC — information matrices: OscillatoryScale

`infoGram_oscillatory_scale` combines the actual oscillatory crossing, mass, robustness and cube counting into the exact one-scale estimate with frequency-independent coefficient. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. The remaining Part F team inputs are not yet available to insert.

### W2 — 2026-12-25 15:49 UTC — information matrices: EncounterDisjoint

`infoGram_encounter_disjoint` proves the lattice pair sets are disjoint across scale ratios above eight, using geometry at each centre. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only. The remaining Part F team inputs are not yet available to insert.

### W2 — 2026-12-25 15:53 UTC — information matrices: EncounterRadii

`infoGram_encounter_radii` counts at least log(m)/(4 log 16) admissible geometric scales and `infoGram_log_time_cutoff` handles the required inverse-logarithmic time cutoff. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:53 UTC — information matrices: EncounterAggregate

`infoGram_encounter_aggregate` sums disjoint lattice-entry contributions at all admissible scales. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:53 UTC — information matrices: OscillatoryFrobenius

`infoGram_oscillatory_frobenius` proves the actual grid-kernel c L² t log m estimate under explicit common density, field and score bounds. The coefficient is independent of L; only the grid threshold may depend on the profile/frequency. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:53 UTC — information matrices: CenteredEntry

`infoGram_centered_entry` identifies the exact same entries with the centred parameter scores via the kernel-marginal cancellation in `tb_link`. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:53 UTC — information matrices: CenteredSchatten

`infoGram_centered_schatten` compresses Hilbert–Schmidt errors into the original unnormalised centred-bump family without a dimension factor. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:53 UTC — information matrices: CenteredGap

`infoGram_centered_gap` absorbs the propagator remainder by increasing the mesh threshold at fixed frequency, preserving a frequency-independent coefficient. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:53 UTC — information matrices: GridSpectral

`infoGram_grid_spectral` proves common quantitative initial and evolved spectral bounds on the exact score frame under uniform density and propagator closeness. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:53 UTC — information matrices: OscillatoryInformation

`infoGram_oscillatory_information` proves the unmixed L² t log m information bound on the exact transported-score frame under explicit analytic profile bounds. Matching W1's parameterised construction and controlling the optional mixture uniformly remain separate. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:58 UTC — fixed-data estimates: GapMixture

`infoGram_mixture_gap_budget` and `infoGram_information_after_mixture` absorb the m²⁴/N perturbation at the actual posterior mesh and inverse-logarithmic time cutoff. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:58 UTC — fixed-data estimates: SpectralMixture

`infoGram_quad_hs` and `infoGram_spectral_hs_stable` transfer spectral bounds from the exact score matrix to the optional mixture without a dimension factor. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:58 UTC — fixed-data estimates: AveragedInformation

`infoGram_average_with_mixture` proves the conditional eq:average bound (1+ρ_N)m^(-b L²t) from the actual full posterior, common spectral bounds, explicit regularity, and unmixed information estimates. It removes the mixed-gap and mixed-spectral premises. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.

### W2 — 2026-12-25 15:58 UTC — fixed-data estimates: MidGrid

`infoGram_mid_grid` constructs a grid of mesh δ, cardinal at most T/(2δ)+3, with every test time still in [T/2,T]. Pinned `lake build` and transitive `#print axioms` passed with standard axioms only.
### W1 — 2026-12-25 16:23 UTC — eq:perturb, uniform initial mass and envelopes

`ProofsB/InfoData/PerturbInitial.lean` passes pinned Lean 4.37.0 on actual Part B imports. The five exact lemmas `w1_perturb_amplitude`, `w1_perturb_potential_bound`, `w1_perturb_exp_integrable`, `w1_perturb_weight_bounds`, `w1_perturb_initial_mass` all use only propext, Classical.choice, Quot.sound. In particular a_m m^(3+r) ≤ 1 for every r≤M+10, the full active-block potential is bounded independently of ell,m,L by 1+3 C(0), and the exact normalised f₀ is positive, integrable and mass one. No extra frozen hypotheses. Part F drafts handed to W2 at 4ea2fdc2 per chief 16:05. Next the uniform bounded log-gradient initial estimates, classical local existence and higher-order/parameter regularity. Part A's already proved uniform local-existence machinery is available as the existing path dependency of this Lean project; the exact Riesz/Coulomb field bridge will avoid re-proving the C¹ fixed point, but the quantitative higher-order bounds remain separate.

### W1 — 2026-12-25 16:29 UTC — quantitative local fixed point for eq:perturb

`PerturbFixedPoint.lean` checks on pinned actual Part A path dependency (part of Part B lakefile) and #print axioms for `CoulombCutoff.w1_exists_leFixedPoint_quantitative` gives exactly propext, Classical.choice, Quot.sound. Reuses the original fully proved `exists_leFixedPoint` iteration, exposing the specified gradient bound B₁ and the datum-independent Cφ so that the limit lies in IsLEClass with H₀ = B₁ Cφ, not an unspecified constant. The local time δ and Hölder exponent are uniform over all initial data with the same amplitude/tail. This is an important quantitative ingredient, not yet the full W1PerturbExistence: need bound B₁ = O(L) for eq:perturb, linear (not exponential-in-H₀) density Hölder/field derivative estimates, score and higher regularity. Exact source imported no additional axioms or placeholders, no frozen changes.

### W1 — 2026-12-25 16:31 UTC — linear-in-L field bound mechanism

`PerturbLinearHolder.lean`: `CoulombCutoff.w1_abs_sub_le_log_mul_sum`, `w1_velocityIntegral_holder_linear`, `w1_class_linear_field_bound` all compile against actual Part A/B dependencies with pinned Lean and exactly the three standard axioms. Crucially, |a−b| ≤ (a+b)|log a−log b| for positive endpoints avoids the exp(H₀) factor in the existing crude log-Hölder estimate. Integrating velocity gives density Hölder bound 2(1+H₀)R. The existing kernelConv_C1_holder therefore gives ρ and E bounded uniformly and ∇E ≤ C(1+H₀). Combined with the quantitative fixed point H₀=B₁ Cφ and B₁=O(L), this supplies the manuscript's CL estimate without a nonlinear norm bootstrap. Proof of initial log-derivative is nearly checked; next combine at T=τ/L and derive score transport.

### W1 — 2026-12-25 16:33 UTC — initial log-gradient with oscillatory leading term

`PerturbLog.lean` compiles on pinned actual Part B imports. Five lemmas `w1_jb_smooth`, `w1_jb_component_le`, `w1_jb_fderiv_bound`, `w1_perturb_log_bounds`, `w1_perturb_log_deriv` have only propext, Classical.choice, Quot.sound. The actual log derivative is bounded by 2+|L|+3 C(1), and subtracting the exact L cos(L v₁) directional covector leaves a uniformly bounded remainder 2+3 C(1), independent of the block dimension and all parameters. This now combines with the quantitative fixed point and linear field estimate, with no N-loss. Next the local-existence bridge and score propagation, then high derivative/param-der iteration.

### W2 — 2026-12-25 16:43 UTC — BlockScale

checked dyadic rounding and posterior width for polynomial and log/log-log scales. Pinned ordinary build and transitive axiom check passed (propext, Classical.choice, Quot.sound only). Analytic regularity and parameter measurability not proved here are exposed as explicit hypotheses. No frozen statement changed.

### W2 — 2026-12-25 16:43 UTC — FiniteDataGrid

select one finite datum and both reference laws from a summable time-grid bound. Pinned ordinary build and transitive axiom check passed (propext, Classical.choice, Quot.sound only). Analytic regularity and parameter measurability not proved here are exposed as explicit hypotheses. No frozen statement changed.

### W2 — 2026-12-25 16:43 UTC — FinitePolynomial

derive the exact fixed finite conclusion from the polynomial affinity estimate and its explicit regularity input. Pinned ordinary build and transitive axiom check passed (propext, Classical.choice, Quot.sound only). Analytic regularity and parameter measurability not proved here are exposed as explicit hypotheses. No frozen statement changed.

### W2 — 2026-12-25 16:43 UTC — ProductBlocks

split the active block of a dependent infinite product without changing the measure. Pinned ordinary build and transitive axiom check passed (propext, Classical.choice, Quot.sound only). Analytic regularity and parameter measurability not proved here are exposed as explicit hypotheses. No frozen statement changed.

### W2 — 2026-12-25 16:43 UTC — BlockAveraging

lift the conditional posterior affinity to the common infinite product law, with all identifications explicit. Pinned ordinary build and transitive axiom check passed (propext, Classical.choice, Quot.sound only). Analytic regularity and parameter measurability not proved here are exposed as explicit hypotheses. No frozen statement changed.

### W2 — 2026-12-25 16:43 UTC — AffinityBounds

probability bound for the fixed affinity on the actual datum. Pinned ordinary build and transitive axiom check passed (propext, Classical.choice, Quot.sound only). Analytic regularity and parameter measurability not proved here are exposed as explicit hypotheses. No frozen statement changed.

### W2 — 2026-12-25 16:43 UTC — DistributionMean

derive the exact fixed distribution conclusion from the posterior nonnegative integral and measurable law. Pinned ordinary build and transitive axiom check passed (propext, Classical.choice, Quot.sound only). Analytic regularity and parameter measurability not proved here are exposed as explicit hypotheses. No frozen statement changed.

### W2 — 2026-12-25 16:54 UTC — score evolution and next ownership

`infoGram_score_evolution` verifies that a sufficiently regular actual transported parameter score satisfying the linearised differential equation equals the proved propagator, by the Volterra uniqueness argument. Pinned build and axiom audit passed with only propext, Classical.choice and Quot.sound. The fixed finite, distribution and short conclusions now build from exact analytic block certificates, not assumptions of their affinity conclusions. Remaining analytic inputs include the global measurable choice of one datum family, the uniform mesh threshold over inactive blocks, and the adapter from W1's [0,T] sharp estimates to the local argument currently exposed using PathLossProfile on [0,T+1]. W2 takes `corollary_dense` next, positive-part matrix estimate before the Baire step; does not take the supercritical variant.

### W2 — 2026-12-25 16:56 UTC — AverageUniform

choose the posterior exponent before L; the error and threshold may depend on L. Pinned ordinary Lake build and transitive checks passed (propext, Classical.choice, Quot.sound only). No frozen statement changed. 

### W2 — 2026-12-25 16:56 UTC — PosteriorProduct

derive the exact posterior mean under one infinite parameter law from analytic block data. Pinned ordinary Lake build and transitive checks passed (propext, Classical.choice, Quot.sound only). No frozen statement changed. 

### W2 — 2026-12-25 16:56 UTC — ProductDatum

construct the finite and smooth data laws on the common product parameter space. Pinned ordinary Lake build and transitive checks passed (propext, Classical.choice, Quot.sound only). No frozen statement changed. 

### W2 — 2026-12-25 16:56 UTC — PosteriorRate

turn the common Gram certificate into a uniform middle-interval posterior rate. Pinned ordinary Lake build and transitive checks passed (propext, Classical.choice, Quot.sound only). No frozen statement changed. 

### W2 — 2026-12-25 16:56 UTC — FixedFromBlocks

verify the exact fixed finite and fixed distribution conclusions with the analytic block certificates explicit. Pinned ordinary Lake build and transitive checks passed (propext, Classical.choice, Quot.sound only). No frozen statement changed. No averaged-affinity hypothesis remains. The explicit analytic inputs are the single global measurable datum family with time modulus, score and mixed-Gram identifications, and a common inactive-block mesh threshold. A local [0,T] adapter is still needed for field/score control because the current PathLossProfile uses [0,T+1].

### W2 — 2026-12-25 16:56 UTC — FiniteScale

choose an admissible polynomial active block without losing its logarithmic exponent. Pinned ordinary Lake build and transitive checks passed (propext, Classical.choice, Quot.sound only). No frozen statement changed. 

### W2 — 2026-12-25 16:56 UTC — SmoothScale

choose the smooth active scale exp(ε log N/log log N) with the correct amplitude width. Pinned ordinary Lake build and transitive checks passed (propext, Classical.choice, Quot.sound only). No frozen statement changed. 

### W2 — 2026-12-25 16:56 UTC — GridCertificate

identify the two actual score Grams, their common spectral bounds and the unmixed information gain. Pinned ordinary Lake build and transitive checks passed (propext, Classical.choice, Quot.sound only). No frozen statement changed. 
### W1 — 2026-12-25 16:36 UTC — classical local eq:perturb and uniform field estimates CLOSED

`PerturbLocal.lean` passes pinned actual project single-file check: `w1_perturb_contDiff`, `w1_perturb_initial_local`, `w1_riesz_coulomb_field`, `w1_fixedClassical_of_localClass`, `w1_perturb_classical_uniform` each has only propext, Classical.choice, Quot.sound. For every parameter in the doubled box, the exact eq:perturb initial datum is C^(M+10), positive, mass one, uniformly exponentially velocity-tailed, and yields an actual classical Coulomb Vlasov solution on [0,τ/L] with characteristic transport, positive profile, mass one, ||ρ||∞+||E||∞≤C and ||∇E||∞≤CL, constants uniform in L,m,ell,η and frozen blocks. This proves the C1 existence and field part of eq:perturb (not full frozen W1PerturbExistence: higher phase derivative tails, score Lipschitz and sharp oscillatory score transport remain). Quantitative log-Hölder iteration avoids the exponential-in-L loss via the linear density estimate. Next inverse jet and score comparison, followed by higher/parameter derivatives.

### W1 — 2026-12-25 16:39 UTC — inverse flow variation and velocity displacement

`PerturbFlowJet.lean` checked on pinned actual project dependencies. `CoulombCutoff.w1_inverse_flow_jet_close` and `w1_inverse_velocity_displacement` have precisely three standard axioms. With ||DF||≤K, the actual inverse flow derivative minus identity is bounded by K t exp(K t); the inverse velocity displacement is ≤ R t under the bounded force. For t≤τ/L and K=O(L), this costs O(τ) in the derivative and O(τ/L) in velocity, enough for the sharp oscillatory score estimate. No altered statements. Next expose global clamped field derivative hypotheses of the constructed C1 solution and combine with initial log derivative.

### W1 — 2026-12-25 16:40 UTC — global clamped-field hypotheses for score transport

`PerturbGlobalField.lean` checks on pinned actual project imports; `w1_perturb_classical_global` depends only on propext, Classical.choice, Quot.sound. Exposes the same exact uniform local C1 solution with globally clamped field, joint continuity of field and derivative, differentiability in space, and all three quantitative field bounds globally in t. Enables the inverse variation lemma with K=1+CL directly, without spurious global assumptions. Neither the frozen statement nor external files changed. Next combine with initial oscillatory remainder for velocity score.

### W1 — 2026-12-25 16:44 UTC — exact covector comparison and velocity score identification

`PerturbScoreAlgebra.lean` checked against pinned actual project imports, all three declarations standard axioms only: `w1_score_covector_transport`, `w1_velocity_score_dual`, `w1_velocity_coord_dual`. The exact three-term transported covector error is ≤ R U + |a|Δ + |a−b| (initial remainder times flow jet, inverse jet deviation, phase change), and the actual Riesz velocity score is the Riesz vector of the velocity restriction of the phase log derivative. This is independent of the high-order bootstrap. Combining these estimates on the actual short-time flow now under check in PerturbScore.lean.

### W1 — 2026-12-25 16:46 UTC — all displayed quantitative eq:perturb estimates CLOSED

`PerturbScore.lean` passes pinned actual project single-file checks: `w1_perturb_score_on_flow`, `w1_perturb_classical_score_uniform` have exactly propext, Classical.choice, Quot.sound. For every exact perturbation and doubled-box parameter, classical solution/transport on [0,τ/L], positive unit mass, bounded density and E, ∇E≤CL and the actual velocity score ψ_t = L cos(Lv₁)e₁ + O(1+τL), all uniform in m,ell,L,η and frozen values. Quantitative variation uses the entire inverse phase jet O(τ) (sufficient instead of the finer O(LT²) velocity jet), velocity shift O(τ/L), and exact initial oscillatory remainder. This certifies every displayed field/score estimate after eq:perturb. Remaining for W1PerturbExistence: C^M propagated phase derivatives with rapid decay, bounded-Lipschitz score, and particle flows (already existing IsRieszParticleFlow); parameter derivative iteration still open. Next those high-order and param-der inputs; no change to frozen interface.

### W1 — 2026-12-25 16:50 UTC — exact multivariate exponential Taylor jets

`PerturbAffineJets.lean` checked on pinned Mathlib: `w1LinPower_norm`, `w1_expAffine_taylor`, `w1_expAffine_jet_norm` only the three standard axioms. For arbitrary parameter dimension, exact formal derivative series of exp(b+Qη) is exp(b+Qη) times the j-fold tensor of Q, with operator norm ≤ exp(b+Qη)||Q||^j, no dimension loss. This is the initial eq:param-der mechanism, suitable for dominated integration of the normalising partition and uniform log-derivative bounds. Actual nonlinear parameter evolution remains to be treated. Eq:perturb displayed score/field estimates already fully closed 42f7fae0.

### W1 — 2026-12-25 16:55 UTC — uniform high phase jets of the initial potential

`PerturbPhaseGrowth.lean`: actual pinned Lean check, all four declarations standard axioms only (`w1_jb_temperate`, `w1_perturb_base_temperate`, `w1_perturb_potential_smooth`, `w1_perturb_potential_jet_growth`). The exact perturbation log-potential has C^(M+10) regularity and polynomial bounds on all phase derivatives through M+10 with constants uniform in m,ell,η and the frozen blocks (allowed to depend on L and order). Uses the amplitude m^(-D) and summed pointwise bump-jet bounds with *no dimension factor*. Next exponentiation and polynomial-to-rapid decay, then propagation. Separately the exact multivariate partition Taylor proof is under check; initial parameter jets will follow without nonlinear PDE differentiation.

### W1 — 2026-12-25 16:56 UTC — initial high-order rapid decay CLOSED

`PerturbPhaseDecay.lean` checked against actual project imports. `w1_perturb_initial_rapid_decay` has exactly the three standard transitive axioms. For every j≤M+10 and weight k, the actual normalised perturbation satisfies sup_z ⟨z⟩^k ||D^j f₀(z)||≤C_(L,j,k), uniformly in m,ell,η and frozen block values. This uses exact polynomial potential bounds, Faà di Bruno and x^n e^(−x)≤n!, plus the uniform lower normalisation constant. The required initial X_r estimates are now certified through more than the full M orders. Propagation of these finite phase norms and score Lipschitz remains; the actual initial-data partition Taylor series is also now checked and will be pushed separately.

### W1 — 2026-12-25 16:57 UTC — exact parameter partition Taylor series CLOSED

`PerturbPartition.lean` passes pinned actual Part B imports; `w1_partition_taylor` and `w1ParamLinear_norm` have standard axioms only. On an actual open neighbourhood of the doubled box the normalising integral Z(η) is C³ with exact integrated affine-exponential Taylor tensors. Relative norm bound ||D^j Z|| ≤ (C(0)m³)^j Z for j≤3, with no dimension loss; integrable domination is uniform via exp(1+4 C(0)) exp(−⟨z⟩). This gives the hard differentiation-under-integral step for initial param-der. Next positive partition log composition and doubled-box coordinate derivatives, then mixture transport and nonlinear differentiated iteration.

### W2 — 2026-12-25 17:03 UTC — AffinityTV

check one-minus-affinity against total variation for the exact density laws. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:03 UTC — ShortAffinity

reduce both short-time alternatives to affinity estimates for their fixed data laws. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:03 UTC — ShortClosure

check simultaneous selection for both references at the short-time thresholds. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:03 UTC — ShortRates

prove constant-gap stability and summable Markov weights from the quadratic information gain. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:03 UTC — ShortFromRates

convert the two posterior rates to the exact frozen short-time conclusions. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:03 UTC — ObservationRate

use analytic block certificates at varying short times on the same data law. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:03 UTC — ShortFromBlocks

verify both exact corollary_short conclusions from the analytic block certificates, without assuming an averaged-affinity inequality. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. This is the exact conditional closure; existence of the analytic certificates from fully regular fixed perturbation families is not yet claimed.

### W2 — 2026-12-25 17:03 UTC — ShortBlocks

choose the next sparse smooth dyadic block with the required width, cutoff, and quadratic information gain. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:03 UTC — ShortSubsequence

select strictly increasing observation counts and strictly increasing active blocks simultaneously. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:03 UTC — SmallTimeParameters

normalize W1 sharp oscillatory score and choose a uniform perturbative time-frequency region. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:03 UTC — PerturbBackground

split the active block out of the infinite series and identify its exact normalized datum. Normal pinned build and transitive compilation audit pass with only propext, Classical.choice, Quot.sound. No frozen statement changed. 

### W2 — 2026-12-25 17:07 UTC — cor:dense PositiveDistance

Positive-part HS norm is the distance to the negative semidefinite cone, yielding the dimension-free lower perturbation bound. Pinned compilation and #print axioms passed with propext, Classical.choice and Quot.sound only. No frozen nodes edited. The kinetic same-ball diagonal estimate and actual uniform affinity lower-bound certificates remain separate.

### W2 — 2026-12-25 17:07 UTC — cor:dense SignedSymmetry

Signed conjugation gives exactly equal positive and negative HS masses. Pinned compilation and #print axioms passed with propext, Classical.choice and Quot.sound only. No frozen nodes edited. The kinetic same-ball diagonal estimate and actual uniform affinity lower-bound certificates remain separate.

### W2 — 2026-12-25 17:07 UTC — cor:dense OffDiagonal

The off-diagonal block supplies a positive-part lower bound that survives its HS remainder. Pinned compilation and #print axioms passed with propext, Classical.choice and Quot.sound only. No frozen nodes edited. The kinetic same-ball diagonal estimate and actual uniform affinity lower-bound certificates remain separate.

### W2 — 2026-12-25 17:07 UTC — cor:dense BaireSelection

Select both increasing accuracy labels and increasing observation counts in the relative dense Gδ argument. Pinned compilation and #print axioms passed with propext, Classical.choice and Quot.sound only. No frozen nodes edited. The kinetic same-ball diagonal estimate and actual uniform affinity lower-bound certificates remain separate.

### W2 — 2026-12-25 17:07 UTC — cor:dense SummableTimes

Use the summable time-integral budget to obtain convergence for almost every time, without assuming pointwise time continuity. Pinned compilation and #print axioms passed with propext, Classical.choice and Quot.sound only. No frozen nodes edited. The kinetic same-ball diagonal estimate and actual uniform affinity lower-bound certificates remain separate.
### W1 — 2026-12-25 17:04 UTC — dimension-free relative log jets

`w1_relative_partition_log`: for a positive C³ partition, normalize by its value at the differentiated point, then apply the composition derivative bound to log at 1. The explicit constant `w1RelativeLogConstant` is a scalar independent of the parameter dimension. Strict Lean check and axiom check: only propext, Classical.choice, Quot.sound. Next: actual initial parameter-log bound.

### W1 — 2026-12-25 17:07 UTC — eq:param-der for the actual initial datum

`w1_perturb_initial_param` proves the exact `paramLogDerivativeBound` for `w1PerturbDatum` on the doubled closed box, including unique differentiability, parameter C³ regularity and every coordinate third-order bound, uniformly in m, ell, L and frozen parameters. The operator-norm estimate is stronger than the coordinate estimates; no dimension factor is introduced. Strict Lean and axioms: propext, Classical.choice, Quot.sound. Nonlinear evolution and qt bounds remain open.

### 2026-12-25 17:43 UTC — W2 Dense: CategoryClosure
Exact likelihood-event monotonicity and residual-set closure from finite-time and integrated good sets. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: ProfileJets
Embed the actual bounded-smooth profile topology into the countable product of bounded derivative jets. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: ProfileClosed
Closed derivative-jet range and completeness/Baire for the actual profile space, with no conditional Baire assumption. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: RandomSelection
Fubini selects a full-measure set of profiles from fixed-time summability, for countably prescribed times and almost every time. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: DenseClosure
Exact frozen conclusion from `DenseAnalyticInput`. Open analytic ingredients: relative openness/continuity of marginal affinities and local perturbation laws with summed expected likelihood-event probabilities. No edit to frozen node. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: DiagonalTime
Exact time integral of (d+h*r)^(-1), and its logarithmic upper bound at d=m^(-4). Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: DiagonalVelocity
Radial integration gives 224*pi*xi^2*log m for the time/velocity integral. The exact missing spatial input is an O((d+h*|w|)^(-1)) two-position-kernel convolution bound for the kinetic relative-position map, uniformly in the local profile family. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: TransverseScalar
MVT on parallel segments gives a uniform transverse score gap from bounded log-profile perturbations. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: TransverseVelocity
Embed the scalar transverse construction into Euclidean phase velocities with explicit bounded separation. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: UniformScorePair
Uniform initial normalized score pair on the entire bounded CbSmoothProfile family; sign and compressed encounter estimates at positive times are not assumed proved. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: Scale
Actual R_N bounds and grid projection cost at log m <= R_N/6. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: TwoBallGain
Dimension-free positive-part gain from the exact missing kinetic premises: off-diagonal HS-square >= c*t*xi^6*log m and diagonal/error HS-square <= C*t*xi^7*log m+K; no t-dependent choice of xi. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: AffinityGoodSets
Finite-list and integrated affinity good sets are relatively open under the stated continuity and relatively dense from one profile pick per neighborhood. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:43 UTC — W2 Dense: GoodSetsFromDecay
Pointwise and a.e. scaled decay along the same increasing observation subsequence gives every fixed good-set test by dominated convergence. Pinned Lake build passed; all public declarations audited with only standard axioms.

### 2026-12-25 17:25 UTC — W2: Dense/MarginalEventAffinity
General dominated-law likelihood-event bound using the genuine RN affinity (not the frozen helper lacking measurable density). Pinned build and standard axioms passed. (The preceding Dense batch timestamp 17:43 was a clock-label error; built and published before this entry.)

### 2026-12-25 17:25 UTC — W2: Dense/ActualMarginalAffinity
Actual first-k marginals now satisfy the event/affinity bound under the smooth/finite datum interface, with no analytic density hypotheses. Pinned build and standard axioms passed. (The preceding Dense batch timestamp 17:43 was a clock-label error; built and published before this entry.)

### 2026-12-25 17:25 UTC — W2: VariantSub/LawDensity
W2 moves to the subcritical TV variant while Dense kinetic inputs stay explicit; Team C supercritical remains untouched. Exact density in both positive-cutoff and zero-cutoff regimes. Pinned build and standard axioms passed. (The preceding Dense batch timestamp 17:43 was a clock-label error; built and published before this entry.)

### 2026-12-25 17:25 UTC — W2: VariantSub/ScaleDiverges
The manuscript’s effective minimum tends to infinity for every diverging log m and rho→0, alpha→2; exact zero cutoff and exactly Coulomb exponents are handled. Pinned build and standard axioms passed. (The preceding Dense batch timestamp 17:43 was a clock-label error; built and published before this entry.)

### 2026-12-25 17:25 UTC — W2: VariantSub/AffinityTV
For both variant reference choices, 1−affinity ≤ TV on the actual finite-regularity laws. Vanishing affinity yields TV→1. Pinned build and standard axioms passed. (The preceding Dense batch timestamp 17:43 was a clock-label error; built and published before this entry.)

### 2026-12-25 17:25 UTC — W2: VariantSub/TVFromAverages
The exact variant-TV conclusion follows from one smooth variant-data construction with jointly usable measurable terminal affinities and both means tending to zero. One common strictly increasing subsequence and one fixed datum are selected; cutoff/variable-power information and common measurable parameter-law construction remain analytic inputs. Pinned build and standard axioms passed. (The preceding Dense batch timestamp 17:43 was a clock-label error; built and published before this entry.)
### W1 — 2026-12-25 17:09 UTC — exact third-order log mixture bound

`w1_mix_log_jets` and `w1_mix_param_opnorm`: the first three scalar derivatives of log(A exp u+B) have norm ≤1, uniformly over positive mixtures; after subtracting the scalar log at the base point, the composition estimate gives operator norm ≤6 D^j for log-jet input D^j. Strict Lean and axioms: propext, Classical.choice, Quot.sound. This eliminates the mixture-specific part of eq:param-der; nonlinear parameter jets remain.

### W1 — 2026-12-25 17:11 UTC — exact fixedQ/posterior reduction

`w1_fixedQ_parameter_from_jets`, `w1_perturb_posterior_from_jets` compile with only the three standard axioms. The actual `fixedQ` choices (including N=1) satisfy the exact `PosteriorDerivativeBounds` from initial `paramLogDerivativeBound` and nonlinear `W1ParameterLogJets` on the doubled box, with the uniform constant K₀+6K³ when D=K m⁹. Thus the remaining parameter estimate is precisely the nonlinear propagated log-jet input, not mixture regularity, initial normalization, dimensions or coordinate conversion.

### W1 — 2026-12-25 17:12 UTC — exact conditional finite-datum assembly

`w1_perturb_existence_of_phase_bootstrap` closes `W1PerturbExistence M C` from the precisely stated `W1PhaseBootstrap M C`: spatial C^M propagation, uniform rapid derivative decay, and Lipschitz score for the actual short-time solution. This is an explicit hypothesis, not an axiom or proof of the missing bootstrap. All remaining assembly (choice of solutions over box, exact particle flow, field Lipschitz, positivity/mass and score bounds) compiles with standard axioms only. The existing Part A chain reaches C² for a globally classical solution, while Part D's example ladder reaches C⁴ for its specific initial datum; neither gives the required arbitrary M for the clamped local solution, so the remaining step must be an order-uniform ladder.

### W1 — 2026-12-25 17:14 UTC — weighted transport at arbitrary finite order

`w1_weighted_transport` proves propagation of every polynomial weight and all derivatives through M from bounded positive-order inverse-flow jets. `w1_flow_weight_comparison` obtains the needed bracket ratio from the actual ODE using Gronwall and the compact zero trajectory. Strict Lean and axioms: propext, Classical.choice, Quot.sound. This reduces phase rapid decay to flow jets, without an extra decay assumption on the evolved density.

### W1 — 2026-12-25 17:16 UTC — arbitrary-order Coulomb convolution

Ported the checked generic Part D kernel-jet lemmas to Part B without importing Part D. `kernelConv_holder_top` and `kernelConv_next` give arbitrary finite-order bounded Coulomb field jets and the one-derivative gain from Hölder density jets. Strict build and axiom check use only propext, Classical.choice, Quot.sound. This supplies the field step of an order-uniform phase regularity ladder; next combine with the manuscript's polynomial weight velocity integration.

### W1 — 2026-12-25 17:18 UTC — velocity integration in the actual X_r weight

`w1_weighted_density_jets` proves C^r regularity of the velocity integral and uniform linear L∞ and L¹ control of every derivative through r, from <z>^10 times each full-phase derivative bounded by A. Uses the separable integrable product majorant (1+|x|)^−4(1+|v|)^−4 and rigorous dominated differentiation; every order r. Strict Lean and axioms: propext, Classical.choice, Quot.sound. Together with the previous Coulomb convolution lemma this supplies the manuscript's X_r-to-field bound.

### W1 — 2026-12-25 17:19 UTC — exact X_r-to-field estimate

`w1_weighted_field_jets` proves the actual `rieszField 2 f` is C^r, with every derivative through r bounded linearly by the manuscript X_r derivative bound, and a 1/2-Hölder top derivative. The constants are independent of L, parameters, m and dimension. Strict Lean and axioms: propext, Classical.choice, Quot.sound. Next: generic arbitrary-order flow jet and gain-one ladder.

### W1 — 2026-12-25 17:21 UTC — generic higher jet interface

Ported the existing Part D `JetH`, `SlowW` and augmented field definitions into InfoData (Mathlib only), preserving their generic arbitrary finite-order form. Strict Lean check; JetH uses only propext, Classical.choice, Quot.sound. This is the support module for the higher-order characteristic proof, already checked locally.

### W1 — 2026-12-25 17:22 UTC — arbitrary-order weighted jet calculus

Ported the checked generic Part D jet algebra into the InfoData namespace. The composition, bilinear product, and extraction of C^r and weighted derivative/Hölder bounds (`jet_comp`, `jet_prod`, `jet_to_contDiff`) compile with only the three standard axioms. This preserves weighted Hölder regularity through transport for arbitrary r, rather than the example-specific r≤4 ladder.

### W1 — 2026-12-25 17:23 UTC — arbitrary finite-order characteristic jets

`flow_jet` ported from the generic Part D augmented-flow proof, checked with only Mathlib and Part A dependencies: bounded Hölder spatial derivatives through arbitrary m for the field imply bounded Hölder jets of its flow on a bounded time square, using cutoff in the derivative variable and induction. The earlier `PerturbFlowJet` file is unchanged. Strict Lean and #print axioms: only the three standard axioms. The prior C²-only flow bottleneck is removed.

### W1 — 2026-12-25 17:24 UTC — time-joint jet lifting

`jet_of_holder_uniform` ported from the generic Part D proof: uniform spatial C^r, bounds and positive Hölder exponent on a compact time window, together with joint continuity of the order-zero map, give joint continuity at all jet orders. Strict Lean and axioms: propext, Classical.choice, Quot.sound. This is the bridge from Coulomb gain-one estimates to the characteristic jet theorem.

### 2026-12-25 17:29 UTC — W2: Dense/RadialEnvelope
Exact integrable spatial majorant, with radial integral 4π/R. Pinned Lake build and all theorem axiom checks passed.

### 2026-12-25 17:29 UTC — W2: Dense/TwoTimeConvolution
Bounded compression and pointwise separation give the double Coulomb estimate 36π(1+C)/R. Pinned Lake build and all theorem axiom checks passed.

### 2026-12-25 17:29 UTC — W2: Dense/KineticMapConvolution
Small Lipschitz perturbations of translations satisfy the required separation and compression bound (no differentiated inverse or prescribed Jacobian). Pinned Lake build and all theorem axiom checks passed.

### 2026-12-25 17:29 UTC — W2: Dense/RelativePosition
Actual Vlasov two-characteristic position comparison, with explicit common horizon min(T,1/(16*max(1,2L))) in terms of a uniform field Lipschitz constant L. Pinned Lake build and all theorem axiom checks passed.

### 2026-12-25 17:29 UTC — W2: Dense/FrameConvolution
Closes the spatial two-time convolution in the actual kinetic frame, with no new analytic hypotheses beyond the Lipschitz field. The bound is 648π/(d+|t−s|‖v−w‖), uniform on the explicit horizon. Remaining Dense diagonal tasks are clipping/compression and the outer time, velocity and score integrations; this is not a full corollary_dense proof. Pinned Lake build and all theorem axiom checks passed.

### 2026-12-25 17:29 UTC — W2: VariantSub/RetainedScales
Exact shell retention, cutoff avoidance and positive weight exp(−2), with omitted-floor cases treated correctly. Pinned Lake build and all theorem axiom checks passed.

### 2026-12-25 17:35 UTC — W2: Dense/ClipAffinity
Clipped rescaled true marginal affinities dominate all fixed likelihood thresholds eventually. No measurable threshold-event family is assumed. Pinned Lake build and standard-only axiom checks passed.

### 2026-12-25 17:35 UTC — W2: Dense/LocalAffinitySelection
Single local perturbation law: fixed-time summability of expected rescaled actual affinities yields joint almost-sure scaled decay at listed and Lebesgue-a.e. times. Pinned Lake build and standard-only axiom checks passed.

### 2026-12-25 17:35 UTC — W2: Dense/CategoryFromAffinity
The residual conclusion follows directly from affinity continuity and local scaled decay by open tests and Baire, no time-continuity/atom condition on event probabilities. Pinned Lake build and standard-only axiom checks passed.

### 2026-12-25 17:35 UTC — W2: Dense/FromAffinityInputs
Exact corollary_dense conclusion from `DenseAffinityAnalyticInput`, replacing separate probability-event certificates by the common actual marginal affinity package. Analytic continuity and posterior-family construction remain hypotheses. Pinned Lake build and standard-only axiom checks passed.

### 2026-12-25 17:35 UTC — W2: Dense/MarginalPosterior
Exact equality between the posterior marginal affinity and the observed fixed-datum RN affinity. Keeps the original N in the mixed reference. Pinned Lake build and standard-only axiom checks passed.

### 2026-12-25 17:35 UTC — W2: Dense/MarginalAverage
Averaging inactive coordinates transfers the genuine marginal posterior bound to the actual law. Pinned Lake build and standard-only axiom checks passed.

### 2026-12-25 17:35 UTC — W2: Dense/MarginalProduct
The bound after averaging is under a single infinite product of parameter blocks. Pinned Lake build and standard-only axiom checks passed.

### 2026-12-25 17:35 UTC — W2: Dense/PosteriorPositiveRate
Invoke the checked marginal posterior theorem with the exact positive-part Fisher-gap lower bound, retaining constants uniform across inactive coordinates. Pinned Lake build and standard-only axiom checks passed.

### 2026-12-25 17:35 UTC — W2: VariantSub/TVFromEffectiveWindow
The exact variant-TV conclusion now follows from the effective-window exponential average (rather than assuming affinity convergence), with a single smooth datum and simultaneous reference choices. Pinned Lake build and standard-only axiom checks passed.

### 2026-12-25 17:43 UTC — W2 Dense: UniformEncounterCore
Uniform two-ball signed kernel lower bound for the actual Vlasov encounter; constants depend only on explicit common field/score bounds, local score modulus, and bounded transverse pair. No profile-dependent compactness choice. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: TwoBallVolume
Exact crossing-box volume with independent small velocity balls and fixed position aperture; gives the ξ⁶ factor. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: TwoBallCrossings
Pull back the disjoint crossing slices in the actual Vlasov frame. The weighted mass of their union is bounded below by the exact t ξ⁶ r² scale. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: RadiusThenTime
Correct order of choices for the dense proof: choose the small radius by the uniform coefficients and only then shorten the time horizon to preserve the velocity balls. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: InitialDensityContinuity
Quantitative L¹ continuity of actual normalized exponential initial profiles from order-zero uniform control. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: PositiveCompression
Principal compression contracts squared positive-part Frobenius norm by the negative-cone distance argument. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: FisherCompression
Actual Fisher matrices are self-adjoint, and the two retained groups’ off-diagonal gain transfers to the full posterior positive-part exponent. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: DiagonalVolumeIntegral
Tonelli form of the inverse separation integral retaining exactly ξ² log m. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: DiagonalFrameIntegral
Actual time/time/velocity/relative-position diagonal integral at each anchor phase point costs t ξ² log m. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: DiagonalSevenPower
Actual dominating same-ball frame integral gains t ξ⁷ log m after anchor-velocity volume and squared score factor. Transferring the clipped kernel to this integral and controlling the compressed near/far remainders remain to be wired. Pinned Lake and standard-only axiom audit passed.

### 2026-12-25 17:43 UTC — W2 Dense: EncounterAcrossScales
Across-scale sums stay in the cross-group entries, with no diagonal terms counted toward the lower bound. Pinned Lake and standard-only axiom audit passed.
### W1 — 2026-12-25 17:26 UTC — actual characteristic on physical time window

`w1_window_flow_jet` applies arbitrary-order flow regularity to the time-clamped field and proves equality with the original flow on [0,T] via zero field-difference Gronwall. Thus no high regularity or classical PDE outside the physical interval is assumed. Strict Lean and axioms: propext, Classical.choice, Quot.sound. This resolves the technical obstacle in reusing the globally stated Part A flow theory.

### W1 — 2026-12-25 17:27 UTC — weighted top Hölder derivative of density

`w1_weighted_density_holder` integrates the top derivative's weighted 1/2-Hölder estimate through velocity integration, with explicit constant 256(H+2A)∫(1+|v|)^−4dv. Local and far separation handled, uniform in x,y and parameters; only the three standard axioms. This supplies the gain-one Coulomb step at any order.

### W1 — 2026-12-25 17:29 UTC — weighted initial Hölder jet and transport ratio

`w1_phase_weight_slow`, `w1_phase_weight_flow`, `w1_initial_weighted_holder` prove slow variation of the exact reciprocal X_r weight, its inverse-flow comparison, and all weighted half-Hölder jets of the actual initial datum up to M+9 from the existing rapid bounds. Standard axioms only. The complete arbitrary-order phase ladder now compiles locally; pushing its dependencies one file at a time.

### W1 — 2026-12-25 17:30 UTC — gain-one Coulomb field step

`w1_field_gain` converts a C^r profile with the manuscript's weighted derivatives and top half-Hölder bound to joint-in-time C^{r+1} Hölder jets of the actual Coulomb field on the physical window. This uses `kernelConv_next`, the explicit velocity integral bounds and `jet_of_holder_uniform`. Checked with three standard axioms. It is the final dependency of the complete phase ladder already verified locally.

### W1 — 2026-12-25 17:31 UTC — complete arbitrary-order phase regularity ladder

`w1_perturb_phase_ladder` now proves actual transported density weighted C^r and half-Hölder jets for every r≤M, and C^M bounded positive-order jets of the physical inverse characteristic. The induction alternates composition and one-derivative field gain, starting at r=0 via the Lipschitz flow. This is an unconditional proof for the actual short-window solution given its previously established field continuity/Lipschitz and transport. Strict Lean and axioms: propext, Classical.choice, Quot.sound. Remaining W1PhaseBootstrap assembly: arbitrary higher polynomial weights via `w1_weighted_transport`, uniform score Lipschitz from a bounded initial log Hessian; no more missing high-order flow theory.

### W1 — 2026-12-25 17:34 UTC — bounded second phase jet of the Japanese bracket

`w1_jb_fderiv_formula` and `w1_jb_fderiv_lipschitz`: the bracket gradient is the normalized linear phase covector, with global Lipschitz constant 6. This removes the only unbounded-potential contribution when deriving the score Lipschitz property. Strict Lean and axioms: standard three only.

### W1 — 2026-12-25 17:35 UTC — actual initial logarithmic gradient Lipschitz bound

`w1_perturb_log_gradient_lipschitz`: the actual normalized datum has phase log-gradient Lipschitz constant 6+L²+3C(2), uniform in m, parameter dimension and frozen blocks; uses exact sine covector Hessian, bracket bound and dyadic summed amplitude. Strict Lean and axioms: only the three standard axioms. This supplies the last initial analytic input of the finite-datum interface.

### W1 — 2026-12-25 17:36 UTC — transported score Lipschitz

`w1_transported_score_lipschitz` proves the exact paper phase-metric estimate for the velocity score from bounded initial log gradient B, initial gradient Lipschitz A, and first/second inverse-flow jets D, with constant A D²+B D. Uses the exact Riesz-vector identification of velocity score. Strict Lean and axioms: propext, Classical.choice, Quot.sound. All inputs of the finite-datum bootstrap now available.

### W1 — 2026-12-25 17:37 UTC — COMPLETE finite-datum existence interface

`w1_phase_bootstrap` discharges the explicit missing phase hypothesis, and `w1_perturb_existence : ∀ M C, W1PerturbExistence M C` is now fully proved, with no additional assumptions. Actual eq:perturb data, classical [0,τ/L] solution, positivity/mass, C^M, every polynomial derivative weight through M, Lipschitz score/field, particle flows, and uniform quantitative displayed field and score estimates. Strict pinned Lean check and #print axioms of both: propext, Classical.choice, Quot.sound, no sorryAx. Next exact nonlinear parameter variation regularity (`W1PerturbParameterRegularity` still open); initial and fixedQ algebra already solved. The finite-datum interface itself is closed; the stronger quantitative uniform-in-parameter family X_r estimates and parameter differentiation need the forthcoming iteration argument.

### W1 — 2026-12-25 17:41 UTC — normalizing partition jets at every parameter order

`w1_partition_taylor_all` strengthens the already verified initial partition construction to C^∞ in the active parameters on the open 3a box and integrates every affine exponential Taylor jet with relative operator norm bound (C(0)m³)^j Z, without dimension loss. This includes the fourth parameter derivative needed for compactness in the manuscript iteration. Strict Lean and axioms: standard three only.

### W1 — 2026-12-25 17:43 UTC — dimension-free mixed phase/parameter bump covector

`w1_param_covector_phase_jets`: the ℓ-dimensional parameter covector z↦∑ h_i(z)e_i^* is C^{M+10}, with every phase derivative order r bounded by C(r)m^{3+r} in operator norm, hence C(r)m^9 through r=6. Strict Lean and axioms: only standard three. This is the sharper dimension-independent version of the initial mixed derivative ingredient used in eq:param-der.

### W1 — 2026-12-25 17:44 UTC — all finite-order relative log jets

`w1_relative_partition_log_N` generalizes the dimension-free normalized partition logarithm estimate to arbitrary finite n, with explicit scalar constant n! times 1+the sum of scalar log derivative norms at 1. In particular, the fourth derivatives needed in the compactness passage cause no loss in parameter dimension. Strict Lean, standard axioms only.

### W1 — 2026-12-25 17:45 UTC — all finite orders of the actual initial log parameter jets

`w1_perturb_initial_param_opnorm` proves C^n and operator norm bounds K_n m^{3j} for every 1≤j≤n in the doubled parameter box, with constants independent of L, active scale, dimension and frozen blocks. In particular it gives the fourth derivative and is stronger than coordinate m^{9j}. Strict Lean and axioms: standard three only.

### W1 — 2026-12-25 17:46 UTC — initial density relative parameter jets

`w1_perturb_initial_density_param` proves all finite-order parameter derivative bounds for the actual normalized f₀, relative to f₀ itself: C_n m^{3j} f₀. The normalized exponential composition proof avoids any lower bound on the density in the tails. Includes j=4, uniform in dimension and frozen blocks. Strict Lean and #print axioms: standard three only.

### W1 — 2026-12-25 17:48 UTC — exact uniform Picard-stage Gronwall

`w1_picard_uniform_gronwall`: nonnegative continuous iterate bounds u_{n+1}≤A+K∫(u_n+u_{n+1}) and u₀≤A imply u_n≤A exp(2Kt) uniformly in n. The finite running maximum argument is kernel-checked (standard axioms only); no shrinking time interval with differentiation order. This isolates the manuscript's high-order and parameter linear-at-the-top recurrence; the differentiated nonlinear characteristic recurrence itself remains to be proved.

### W1 — 2026-12-25 17:49 UTC — nonlinear parameter stability input

`w1_field_log_stability` gives exact linear Coulomb force stability from a uniform log-density difference P: force difference ≤(8πR+2)P for mass-one profiles and spatial density bound R. `w1_initial_log_parameter_lipschitz` proves uniform initial log parameter Lipschitz constant D m³ by the exact operator jets and convex box mean value theorem. Strict Lean, three standard axioms. These inputs permit actual nonlinear parameter stability without a dimension or exponential-in-parameter factor.

### W1 — 2026-12-25 17:52 UTC — nonlinear parameter stability on a short window

`w1_nonlinear_log_stability` proves the actual coupled nonlinear force and inverse-flow differences are linear in the initial uniform log-density difference P. If (8πR+2) B exp(KT) T≤1/2, log-profile difference ≤2P, field difference ≤2(8πR+2)P and inverse-flow difference ≤2 exp(KT)T(8πR+2)P. Uses the full time-window bounded supremum, not a continuity assertion about suprema over unbounded spatial points. Strict Lean standard axioms only. Current next: specialize to uniform τ/L and actual parameters.

### W1 — 2026-12-25 17:54 UTC — actual nonlinear parameter family is Lipschitz

`w1_perturb_parameter_family_lip`: selects one common actual classical family over the doubled box, on τ/L with τ>0 independent of L and active parameters. The evolved log densities, inverse characteristics and fields have uniform parameter Lipschitz constant D m³ (stronger than m⁹ first-order scale). The time restriction and contraction smallness are proved exactly; standard axioms only. This is the nonlinear zeroth/first difference quotient estimate, not C³ parameter differentiability. Next: first variation and higher derivative induction/compactness.

### W1 — 2026-12-25 17:57 UTC — Faà di Bruno linearity at the highest jet

`w1_comp_linear_top` proves the precise analytic feature needed for a high-order differentiation stage: if positive-order derivatives below n of inner and outer maps are bounded by D≥1, then the n-th composition derivative is bounded by card(OrderedFinpartition n) D^{n+1}(1+||D^n inner||+||D^n outer||). No product or higher power of the top derivative is introduced. Proof uses nonempty partition blocks and exact Taylor composition; standard axioms only. This complements the checked uniform Picard Gronwall recurrence.

### W1 — 2026-12-25 18:01 UTC — exact conditional closure of parameter regularity

`w1_perturb_parameter_regularity_of_upgrade : W1ParameterJetUpgrade M C → W1PerturbParameterRegularity M C` now compiles with the three standard axioms. It assembles the same actual nonlinear Lipschitz family, all finite-datum and displayed-score estimates, exact initial jets, and exact both-choice fixedQ posterior bounds. The named missing input `W1ParameterJetUpgrade` quantifies a single K_L independent of active scale, dimension, frozen blocks and N, for C³ parameter log jets of this actual transported family. No frozen statement changed; the nonlinear upgrade is an explicit hypothesis, not an axiom, and the frozen parameter headline remains open. We have pursued actual parameter stability (closed Lipschitz m³) and the differentiated-iteration route (closed initial jets, exact X_r field bound, highest-order linear composition and uniform Picard Gronwall); missing is uniform mixed differentiated iterates and their C³ limit. W2 owns corollary_dense; after finishing the parameter composition reduction, W1 takes `theorem_variant_finite` as the next independent assigned node, then returns to the nonlinear upgrade.
### 2026-12-25 17:54 UTC — W2 Dense: SparseWindows
Exact next dyadic scale in the marginal window, satisfying the parameter width, frequency and projection constraints and log m≥(j+1)^2 r_N. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: SparseSubsequence
Independent strict increase of observation counts and active dyadic scales along the same subsequence. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: DiagonalBessel
Dimension-free squared HS control for an orthonormal tensor bump compression. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: CrossEntryLower
Actual cross-group grid entries have the t ξ⁶ log m lower bound from stable counted crossings; the box measure/count constants are explicit. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: MarginalAffinityBound
The actual observed probability-law affinity is at most 1. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: ScaledSummability
Quadratic sparse-window information yields fixed-time rescaled summability, with no uniform lower bound on observation time. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: PositiveProductRate
Uniform positive-part posterior transfer under the actual infinite product parameter law, without assuming an averaged-affinity bound. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: LocalFromPositiveBlocks
Exact local summability certificate from the one-law positive-part blocks. Still open: supply all analytic block fields (in particular the Fisher score comparison), pointwise transport continuity and joint measurability. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: ProfileSeries
Absolute summability at every derivative order yields an actual convergent smooth perturbation series via the closed jet embedding. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: ContinuousBlockSeries
Uniform summable bounds on every derivative norm give a continuous common profile perturbation map. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: CanonicalFlow
Riesz paths agree off collisions, so actual particle and marginal laws are invariant under the allowed totalisations. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: CanonicalDatum
Use one canonical Newton flow for every parameter without changing subsequential likelihood events for the original datum. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: ClippedContinuity
Pointwise affinity continuity implies clipped time-test continuity by dominated convergence in the actual profile topology. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 17:54 UTC — W2 Dense: CanonicalConclusion
Both actual dense conclusions follow using only the canonical Newton family, pointwise affinity continuity, and local posterior blocks through their checked summability adapter. Frozen corollary remains open; no unconditional close claimed. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: ShortFrame
Short-time Vlasov frame on the observed interval, including the clamped-flow adapter. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: LogCharacteristic
Exact logarithmic density derivative along the other Vlasov flow. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: LogStabilityBootstrap
Supremum estimate for log transport from the field’s log-density stability. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: InverseBallistic
Uniform backward characteristic error relative to free transport, including unbounded velocities. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: FiniteLogDistance
Conservation of log-density on its own flow and global finiteness of the log-distance. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: VlasovLogStability
Exact Coulomb short-time stability of the evolved log-density with constant two. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: AffinityDomination
Monotonicity under common positive measure domination for the actual Hellinger affinity. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: MarginalMeasureDomination
Log-density ratio bounds pass to the observed particle, product, and original-N mixture laws. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: AffinityLogModulus
Exact observed-law affinity modulus exp(Nδ)−1 from bounds on initial and evolved log differences. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: InitialLogModulus
Normalized exponential data satisfy a uniform global log continuity estimate in the zeroth seminorm. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: InitialLogLipschitz
Uniform global Lipschitz bound for the initial log-density. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: AffinityContinuityFromLogs
Pointwise profile continuity for the actual marginal affinity from transported log-density bounds. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: UniformProfileContinuity
True canonical affinity continuity at each time from uniform short-time frame and density bounds. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: CategoryFromAffinity
The category argument needs continuity only at times in the enumerated observation set. The previous support theorem and all frozen statements retain their types. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: SeriesNeighbourhood
All tails of the sparse parameter series stay in any specified perturbation neighbourhood after a uniform starting index. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: ProjectionLoss
The partial-observation projection costs at most O((1−p)m³), exponentially small on the chosen windows. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: TwoBallBuffer
The actual close-encounter crossing tube is stable at the grid resolution, with opposite velocity labels. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:12 UTC — W2 Dense: StableCrossingRegion
Stable encounter region with mass cξ⁶tr² under the actual initial tensor law. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:18 UTC — W2 Dense: CanonicalUniformConclusion
Both dense conclusions now follow from short-time frame bounds and local posterior blocks, with actual profile continuity proved on the observation interval. W2 continues corollary_dense and the TV subsequence variant; W1 owns theorem_variant_finite, so no duplicate finite-variant submission. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:18 UTC — W2 Dense: OffDiagonalFrame
Actual grid cross-group Frobenius lower bound c t ξ⁶ log m from the stable encounter regions, with explicit uniform frame inputs. This is the uncentred compressed-J bound, not yet the Fisher positive-part bound. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:21 UTC — W2 Dense: DiagonalKernelEnvelope
The genuine symmetrised cutoff Coulomb kernel has a score difference multiplying the radial force. On a retained velocity group the near force costs one power of ξ, while the centring and far terms have a bounded envelope. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:21 UTC — W2 Dense: TimeOrderedSquare
Exact time-ordering and the positive-lag bound for a squared integral under the Lebesgue time measure, excluding the null equal-time diagonal. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:21 UTC — W2 Dense: DiagonalTimeIntegral
The actual time-integrated kernel envelope reduces its squared value to the ordered product of radial envelopes, with bounded far and centring error. Pinned Lake build and standard-only axiom check passed.

### W1 — 2026-12-25 18:09 UTC — finite variant, exact event-affinity closure

Taking `theorem_variant_finite` (W2 is working on dense and the subsequence variant). `w1_variant_event_affinity` proves the exact likelihood event comparison for both cutoff regimes and both reference choices, using collision-free modification only in the singular regime and genuine global inverse-flow density in the regular regime. `w1_variant_finite_of_uniform_affinity` proves the full frozen conclusion from a uniform affinity bound C N^{-3P/2}. Both strictly checked with standard axioms. W2 work exchanged by actual nonforce merge daac7a7c; no main merge. Next adapt the exact averaged-affinity/grid selection to the variant, then the analytic exponent/regularity input.

### W1 — 2026-12-25 18:15 UTC — finite variant selection on all sufficiently large time grids

`W1VariantFiniteLaw` is an actual probability ensemble of fixed initial densities with N-dependent K_N profiles. `w1_variant_finite_from_grid_means` derives the exact frozen finite variant likelihood bound from the measurable mean affinity, summable grid budget and actual time modulus. Reuses W2's generic grid-selection lemma through the checked exchange, with no fixed-kernel assumptions. Strict Lean and standard axioms only.

### W1 — 2026-12-25 18:17 UTC — finite variant polynomial selection

`w1_variant_finite_of_polynomial_mean` combines the checked parameter-grid selector with the exact frozen finite-variant conclusion. Inputs are a common admissible ensemble, its averaged polynomial affinity estimate and the uniform time modulus; no new axioms or sorry (only propext, Classical.choice, Quot.sound). The nonlinear ensemble estimate remains open.

### W1 — 2026-12-25 — anchored affine parameter composition

Anchored affine parameter composition: uniform positive-order chain-rule estimate without paying a second m^9 scale. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — positive bracket derivative bounds

Uniform bounds on all positive-order Japanese-bracket derivatives. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — uniform affine potential derivatives

Uniform positive-order phase jets of the actual perturbed log-weight. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — evolved log jets from inverse characteristic jets

`w1_param_log_from_inverse_jets`: exact evolved log-jet estimate from the three inverse-characteristic parameter jets, with uniform K_L and no extra m exponent. The inverse-flow parameter jet estimate remains an explicit analytic input. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### 2026-12-25 18:25 UTC — W2 Dense: DiagonalTransport
Product Vlasov transport of retained states, with the square of the physical one-particle density bound. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:25 UTC — W2 Dense: DiagonalRelative
Exact measure-preserving shear and Fubini for the physical pair, with a retained anchor and relative velocity. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:25 UTC — W2 Dense: PositiveFromDiagonalBudget
Positive-part gain from the ξ⁶ cross block, a ξ⁷ diagonal budget, and a bounded Fisher comparison error. The exact missing Fisher identification remains explicit, including for the original-N mixture. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:25 UTC — W2 Dense: CutoffRows
Uniform one-sided force-core bounds for the genuine Coulomb minus smooth-cutoff force, including its reflected column. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:28 UTC — W2 Dense: ProfilePicardInput
Put every normalized exponential profile in the exact constructive Vlasov input, by cancelling the artificial sine and using zero active parameters. The 16 fixed seminorms suffice. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:28 UTC — W2 Dense: ProfilePicardFamily
Uniform classical existence, short-time actual characteristics and field, spatial density and score bounds for every dense-ball datum. Transfer to the arbitrary compatible family of the frozen statement still requires uniqueness. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:31 UTC — W2 Dense: LogTransportUniqueness
The logarithmic transport metric propagates zero difference over any common finite window by slabs, without a continuity assumption on a supremum over velocity. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:31 UTC — W2 Dense: SmoothDatumFrame
Every smooth fixed datum gives the genuine short-time Coulomb frame through the existing soft-frame construction, on the identical physical interval. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:31 UTC — W2 Dense: CutoffCompression
Bessel bounds the squared HS compression by dimension times squared operator norm; a six-dimensional grid and cutoff m⁻⁴ therefore cost O(m⁻²) in the squared norm. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:31 UTC — W2 Dense: ProfileTransfer
The constructed and any compatible supplied smooth Coulomb profile agree throughout their common observation window. Backward ballistic cancellation gives finite log-distance before applying uniqueness. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:31 UTC — W2 Dense: CommonFrameFromExistence
Choose the common T_A and the uniform field, density and score bounds in the exact quantifier order of corollary_dense. Actual marginal-affinity continuity on that window is no longer a missing analytic input. The local Fisher and posterior comparison still needs closing. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:35 UTC — W2 Dense: JointNewton
Exact collision-free modification of the Newton flow is jointly measurable in time and configuration, from time continuity and fixed-time Borel measurability. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:35 UTC — W2 Dense: JointObservedAffinity
Jointly measurable input/reference densities yield joint measurability of the actual observed marginal affinity, with the true Newton inverse density and exact integrated unobserved coordinates. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:35 UTC — W2 Dense: ObservedTimeMeasurable
Actual observed affinity is measurable on the fixed classical time interval for both reference choices, without claims outside the interval. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:35 UTC — W2 Dense: SummableTimes
Summable dyadic time tests need only almost-everywhere measurability under the chosen time measure. Earlier support theorem unchanged. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:35 UTC — W2 Dense: GoodSetsFromDecay
Dense good-set tests use only measurability under the restricted time measure. Existing API unchanged. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:35 UTC — W2 Dense: ClippedContinuity
Clipped time-test continuity from exact pointwise profile continuity on the observation interval and restricted-time measurability. Existing API unchanged. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:35 UTC — W2 Dense: CategoryFromAffinity
The category proof uses actual observation-time measurability only. Earlier category support statements preserved as wrappers. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:35 UTC — W2 Dense: CanonicalUniformConclusion
Both category and random conclusions now require no extra time-measurability premise. The measured local positive-information block remains to be constructed. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:35 UTC — W2 Dense: DiagonalRadialDefs
Isolate the measurable radial envelope and two-particle frame map to separate the cutoff L² estimate from the Fubini assembly. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:39 UTC — W2 Dense: DiagonalCutoffL2
Bound the square of the genuine regularised J kernel on a retained block by the ordered radial integral and a bounded far/centring term. The geometric two-time integral transfer is explicit. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:39 UTC — W2 Dense: ClosureFromLocalBlocks
Exact frozen dense conclusion over the user’s k, r and D is reduced to one measured local affinity certificate. Uniform profile frame bounds and time measurability are proved, not assumed. No frozen node edited. Pinned Lake build and standard-only axiom check passed.

### W1 — 2026-12-25 — exact inverse parameter reduction

`w1_parameter_upgrade_of_inverse_upgrade` and `w1_perturb_parameter_regularity_of_inverse_upgrade` reduce exact posterior parameter regularity to inverse-characteristic C³ and the three uniform jets on the doubled box, for the actual common-time Lipschitz classical family. No other nonlinear parameter upgrade needed. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — effective variant polynomial exponent

`w1_variant_effective_to_polynomial` converts the effective minimum (including zero cutoff and exact exponent 2) to the precise N^(-10P-10) averaged target by selecting one fixed L. The actual ensemble mean still remains. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — reference weight path rate

Exact derivative of polynomial reference weight W along Newtonian paths, with |rate|≤8(1+|acceleration|). Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — reference law force row

`w1_fixedQ_force_row` gives a uniform one-coordinate force moment for both actual reference choices using rapid decay and mass. No product-wide enlargement factor. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — exact affinity pullback

`w1_affinity_pullback` proves the exact Hellinger integral in initial coordinates using collision-free modification and measure preservation. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — reference factor and product derivatives

Exact product relative derivative and actual pure/mixture reference path rate. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — affinity modulus from L1 transport

`w1_fixed_affinity_modulus_of_transport` gives the exact frozen conclusion from the named transport L¹ input. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — derivative occupation majorant

Integrated continuous majorant without assuming continuous derivative. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — linear N reference force budget

`w1_forceBudget_reference` proves the actual ordered force-budget expectation at most C N, by the iid pair marginal and uniform force row. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 18:34 UTC — exact Newton reference path derivative

`w1_fixedQ_product_path_budget` controls the actual product-density derivative by C times the actual density and the linear-N force budget, for pure and mixture. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound. Final occupation assembly underway.

### W1 — 2026-12-25 18:39 UTC — CLOSED eq:aff-mod

`w1_fixed_affinity_transport` and `w1_theorem_fixed_affinity_modulus` prove the full original frozen statement, without additional hypotheses. The one-line integration is `exact RieszChaos.ProofsB.w1_theorem_fixed_affinity_modulus x hx choice` after importing `RieszChaos.ProofsB.InfoData.AffinityModulus`; the root is owned by Team A. Pinned Lean and #print axioms confirm exactly propext, Classical.choice, Quot.sound (no sorryAx). Proof: common Newton pullback and null-collision modification, relative product derivative, reference force expectation O(N), occupation integral L¹ transport, scalar square-root comparison. Both Q choices and full closed time interval.

### W1 — 2026-12-25 — uniform variant force moment

`w1_variant_force_row` proves a single first-force moment bound for the actual Q_t of any finite variant datum, uniform in N, α∈(1,2], ρ≥0, both reference choices and time. Includes Borel norm and the Coulomb+1 pointwise majorant, no assumption of uniform score or field constants. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### 2026-12-25 18:43 UTC — W2 Dense: JointProfileDensity
Uniform evolved log-density continuity and joint continuity on the actual profile/time/phase product, with no second-countability assumption on the Fréchet profile space. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:43 UTC — W2 Dense: JointProfileAffinity
Joint Borel affinity for the actual canonical observed Newton laws on the supported profile ball and time strip; both reference choices use the original population. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:43 UTC — W2 Dense: SupportedAffinityFubini
Fubini and summability require only the true profile support and the true observation interval; the proof extends a measurable representative without constraining any out-of-domain values. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:43 UTC — W2 Dense: OrderedPairTonelli
Move the ordered time pair through the retained product-phase integral, including a sectional domination inequality. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:43 UTC — W2 Dense: RelativeLagTonelli
Reorder the actual time lag and relative velocity integrals for the two-time convolution. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:43 UTC — W2 Dense: RadialSection
Transport the exact radial product to the earlier physical time and put the subsequent actual characteristic into the relative coordinates. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:45 UTC — W2 Dense: outer-ball frame bounds
The same verified window and caps apply on the whole supplied outer ball, including all doubled local parameter boxes that stay there. The earlier inner-ball statement is preserved. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:50 UTC — W2 Dense: EncounterMatrix
The actual signed encounter matrix is self-adjoint, and the filtered grid sum is exactly the squared Frobenius norm of its off-diagonal block. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:50 UTC — W2 Dense: EncounterFisher
The real geometric grid, with exact restricted indices, yields the positive Fisher exponent from the diagonal budget and bounded Fisher-to-kernel error, without a cardinality loss. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:50 UTC — W2 Dense: CutoffSchur
The physical omitted-core kernel has a linear cutoff Schur bound on both rows and columns, including the exact change in the centring field. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:50 UTC — W2 Dense: SupportedPositiveBlocks
Summability from one supported continuous block series using the exact posterior theorem; the measured parameter family follows from the actual Φ, joint log-profile continuity, and marginalization rather than an extra measurability premise. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:51 UTC — W2 Dense: CanonicalUniformConclusion
Allow the checked category and random assembly to take scaled decay directly. Prior measured-local-affinity adapter retained unchanged. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:51 UTC — W2 Dense: SupportedBlockSelection
Derive local scaled decay of the actual marginal affinities from one supported product law. Joint Fubini and fixed enumerated times use no out-of-domain profile assumptions. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:51 UTC — W2 Dense: ClosureFromSupportedBlocks
The exact frozen output now follows from the explicit DenseSupportedPositiveBlocks construction only. Missing: uniform actual local perturbation/Fisher certificates, especially actual nonlinear score evolution and the bounded Fisher-to-J comparison. No theorem or frozen statement altered. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:54 UTC — W2 Dense: CutoffPulledSchur
Pulling back the omitted Coulomb core along the actual measure-preserving Vlasov characteristics keeps both Schur budgets. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:54 UTC — W2 Dense: IntegratedSchur
A jointly measurable instantaneous Schur kernel acquires only a factor t in the two row bounds after the genuine time integral. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:54 UTC — W2 Dense: SchurCompressionBound
The time-integrated kernel is represented by a bounded L² operator with its exact Schur scale, ready for the checked grid compression. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:54 UTC — W2 Dense: GridBumpJets
All actual bump derivatives are supported in the open phase balls. Pointwise disjointness gives a uniform m^(3+r) sum of rth jet norms, with no factor from the number of centres. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:54 UTC — W2 Dense: ActivePicardInput
The actual finite lattice perturbation on every admissible frozen background meets the exact existence input and has exactly the normalized exponential initial density. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 18:54 UTC — W2 Dense: ProfileDensityCaps
Uniform upper and strictly positive lower bounds for the exact initial normalized exponential on any fixed nonempty compact phase box. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 19:01 UTC — W2 Part B: Dense/DiagonalRadialFrame
The retained initial pair integral in the actual Vlasov frame is bounded by the ξ⁷ two-time convolution estimate. The full physical transport, density loss, relative shear and Fubini steps are now verified, not hypotheses. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 19:01 UTC — W2 Part B: Dense/ClippedGridBlock
The actual lattice parameter block is globally continuous after coordinate clipping and agrees with the true affine perturbation on the whole doubled cube. Its pointwise jet bound pays no grid cardinality. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 19:01 UTC — W2 Part B: Dense/GridAmplitudeSeries
The exact sparse powers m^(-D−j) give geometric summability of each lattice derivative order. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 19:01 UTC — W2 Part B: InfoGram/ShortFramePullback
Exact time Fisher Gram pullback on the actual physical observation interval, with no artificial extension of the profile through T+1. Pinned Lake build and standard-only axiom check passed.

### 2026-12-25 19:01 UTC — W2 Part B: InfoGram/ScoreIntegralEvolution
An actual pulled-back parameter score satisfying the integral equation is the linearised propagator applied to its initial score. No extra L² derivative premise is needed once the integral equation is verified. Pinned Lake build and standard-only axiom check passed.


### 2026-12-25 19:05 UTC — W2 Part B: Dense/SparseWindowSequence
Strict sparse observation populations enforce the exact separation and budget exponents. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:05 UTC — W2 Part B: Dense/DiagonalActualBound
Physical Vlasov regularized same-group kernel has an aperture-seven L² bound, plus bounded remainder. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:05 UTC — W2 Part B: Dense/ActualCutoffOperator
The actual regularized-minus-singular pulled-back operator obeys the linear cutoff-loss norm bound. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:05 UTC — W2 Part B: Dense/ContinuousGridSeries
The geometric lattice perturbation series converges continuously and equals the exact affine family in its active block. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:08 UTC — W2 Part B: Dense/CellDiagonalL2
A local Cauchy–Schwarz estimate summed on disjoint measurable cells loses no cardinality. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:08 UTC — W2 Part B: Dense/GridDiagonalCompression
The actual product bump cells have exact squared test norm given by the two bump denominators, yielding the dimension-free retained diagonal estimate. Pinned Lake build and standard-only axiom check passed.

### W1 — 2026-12-25 — heterogeneous reference product law

Exact heterogeneous product density, pair marginals, one-coordinate W replacement; standard axioms. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — uniform variant field and gradient

`w1_variant_field_uniform` and `w1_variant_gradient_dom` prove the actual Vlasov field and one-factor derivative bounds uniform over N, without relying on a uniform score. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — variant reference factor derivative

`w1_variantQ_path_rate` proves uniform absolute derivative of actual q_t factor along Newton paths bounded by C W(z)(1+|A|), with no uniform score hypothesis. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — variant replacement force moment

`w1_variant_replacement_moment` proves O(1) for each replacement-weighted actual Newton row budget. This avoids the incorrect population-dependent product comparison factor. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — variant full product path budget

Actual full-product variant derivative and its O(N) replacement-budget expectation, with no uniform score assumption. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — variant Newton flow modification

Both regimes of actual K_N flow: globally invertible modification, joint measurability, volume preservation, unchanged law, norm continuity on actual good trajectories. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — variant affinity pullback

Exact variant affinity pullback for zero and positive cutoffs using globally invertible flow; no likelihood surrogate. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — CLOSED full uniform variant affinity modulus

`w1_variant_affinity_transport` and `w1_variant_affinity_modulus` prove the actual finite variant reference modulus on [0,T], for N≥2, 1<α_N≤2, all nonnegative cutoff radii, and both Q choices. No uniform score assumption or additional hypothesis beyond finite datum with at least one phase derivative and the stated kernel range. Proof uses the one-factor W replacement, heterogeneous pair marginals and the true K_N flow volume preservation (regular/singular regimes). Pinned Lean, #print axioms only propext, Classical.choice, Quot.sound. Thus the finite-variant grid selection needs only the actual measurable ensemble and averaged affinity gain, with no extra time-modulus proof obligation.

### W1 — 2026-12-25 — grid selection with local constants

Grid selection allows each realization its own time-modulus constant, avoiding an unwarranted uniform-in-ensemble requirement. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — finite variant selection without modulus hypothesis

`w1_variant_finite_of_polynomial_mean_no_modulus` proves the exact frozen conclusion from a measurable common admissible ensemble and its polynomial averaged gain; no time modulus input remains. Actual averaged gain and construction remain open. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — finite variant effective ensemble reduction

`W1VariantEffectiveEnsemble` states the exact missing analytic common-law effective posterior gain with constants c,c₀ independent of L. `w1_variant_finite_of_effective_ensemble` proves the exact frozen conclusion from it. The entire remainder (regularity, measurability, posterior gain) is explicit, no extra time modulus input. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — derivative interpolation for parameter limits

Dimension-free first derivative interpolation from uniform value and Lipschitz derivative, to pass bounded fourth jets to third derivatives of the nonlinear Picard limit. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — buffered derivative convergence

Dimension-independent derivative Cauchy and derivative-limit estimates on buffered domains from uniform convergence and Lipschitz derivatives. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — iterated jet compactness step

One-step iterated derivative convergence from bounded next-next jets on a convex open domain. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — third parameter jets from fourth-jet approximants

`w1_third_jet_limit` proves C³ and preserved first-to-third jet bounds from uniform convergence and bounded fourth jets, on nested buffered boxes. This removes the limiting argument as an analytic obligation; actual parameter-dependent Picard regularity/bounds remain. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — buffered parameter reserve boxes

Fixed bump rescaling preserves the actual datum and gives reserve boxes with dimension-free Euclidean buffer for the third-jet limit. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — actual Picard approximants and uniform majorant

`CoulombCutoff.w1_exists_leFixedPoint_picard_data` exposes actual Picard density and characteristic iterates, their summable inverse-flow increments and true uniform limit. Crucially the common summable majorant is chosen before the initial datum, given the common envelope and gradient constant. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 19:06 UTC — actual common parameter Picard convergence

`w1_perturb_parameter_picard_data` constructs the actual Picard iterates, with uniform convergence jointly in the full enlarged active parameter box, time and unbounded phase points, to the true classical characteristic. The initial datum is exactly eq:perturb on the reserve box after rescaling bumps, not a surrogate. Pinned Lean and #print axioms only propext, Classical.choice, Quot.sound. Together with `w1_third_jet_limit`, the remaining nonlinear upgrade is now the uniform fourth parameter jet regularity/bounds of these actual approximants.


### 2026-12-25 19:11 UTC — W2 Part B: Dense/GridRawOrthonormal
The true uncentered grid becomes orthonormal after normalization by its positive bump denominators. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:11 UTC — W2 Part B: Dense/RawKernelEntry
The exact raw L² operator entry equals the product bump integral via Fubini and almost-everywhere representatives. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:11 UTC — W2 Part B: Dense/RawCutoffCompression
The cutoff operator norm produces the stated O(m⁻²) squared Hilbert–Schmidt grid error without a second cardinality factor. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:11 UTC — W2 Part B: Dense/RelativePosition
The uniform free-transport error now holds for characteristics on the exact physical closed interval, with the existing long-interval statement preserved. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:11 UTC — W2 Part B: Dense/LocalGridConstruction
A single exact local perturbation series has appropriate support and all sparse frequency, population and amplitude bounds. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/FrameConvolution
Expose the verified two-time convolution on an exact interval from the free-transport error. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/DiagonalFrameIntegral
Derive the exact logarithmic anchor budget on any interval with the checked convolution. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/DiagonalSevenPower
Integrate the same-group velocity volume without requiring a long-horizon profile. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/DiagonalTransport
Move the pair to the earlier time using only measure preservation on the observation interval. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/DiagonalRadialFrame
Use only short-interval composition and pushforward in the weighted radial estimate. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/DiagonalActualBound
The actual regularized symmetrized kernel bound now only needs the score Lipschitz estimate on the observed interval. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/ShortDiagonalFrame
The physical Coulomb same-group aperture-seven estimate now checks on the genuine short-time soft Vlasov frame. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/GridDiagonalCompression
Compress only the retained subgrid, retaining the exact bump denominators and no cardinality loss. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/CrossEntryLower
The cross-group logarithmic sum survives restriction to a finite subgrid containing all buffered centres. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:14 UTC — W2 Part B: Dense/GridCertificateReduction
The supported positive-block input reduces to exact Fisher and posterior certificates on the single constructed sparse grid, with no extra support or mesh input. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: Dense/LocalActiveBlock
Freezing all other scales yields an admissible background and the exact normalized active family throughout the doubled parameter cube. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: Dense/RetainedGridIndex
The retained lattice is the exact principal submatrix of the original grid, via an injective index map. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: Dense/RetainedVelocityCells
A buffered encounter centre is retained at radius 3ξ/2; its full transported support stays inside radius 2ξ. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: Dense/ShortFrameVelocity
The actual short frame has velocity drift at most the field bound times elapsed time. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: Dense/ShortEncounterMotion
The transverse encounter kinematic and trajectory estimates use the true observation interval alone. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: Dense/UniformEncounterCore
The uniform positive Coulomb encounter theorem now applies directly on the physical short strip; the old interface is preserved. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: InfoGram/InitialGridCount
The geometric cube count uses only the initial measure and not a positive long-time profile horizon. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: InfoGram/InitialGridMass
The bump mass lower bound uses only the actual initial density cap and no long-time hypothesis. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: InfoGram/ShortEntryLower
A stable separated crossing contributes a signed raw grid entry using only the short-time field and score bounds. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: InfoGram/ShortEncounterCount
An exact short-strip crossing region yields its one-scale raw grid Frobenius bound. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: InfoGram/ShortFieldParameter
A dominated parameter derivative passes through the actual singular Coulomb field without any force regularization. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: InfoGram/LogParameterIntegral
Differentiating the exact characteristic log identity leaves only the derivative of the field at the reference parameter. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:19 UTC — W2 Part B: InfoGram/ParameterMassZero
A dominated derivative of a normalized density family has zero mass, as required for centring the linearized kernel. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:26 UTC — W2 Part B: Dense/RetainedMatrixParts
The actual retained matrix has exactly the off-diagonal and same-group phase-centre square sums. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:26 UTC — W2 Part B: Dense/ShortRetainedFisher
Transfer the two exact short-strip grid budgets and a bounded Fisher comparison to the positive posterior part in the original coordinates. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:26 UTC — W2 Part B: Dense/ActualGridCutoffBudget
The genuine omitted-core correction has squared raw-grid norm O(m⁻²), with exact phase-pair entries. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:26 UTC — W2 Part B: Dense/LogCharacteristicIntegral
The two-profile Vlasov log identity integrates on the actual observation strip. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:26 UTC — W2 Part B: InfoGram/ShortCenteredParameterRow
The zero-mass parameter field derivative and the actual centred pulled-back kernel row agree exactly. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:26 UTC — W2 Part B: InfoGram/LogParameterSlope
Dominated convergence for the reference difference quotient avoids mixed score differentiability in the linearized-score identification. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:26 UTC — W2 Part B: InfoGram/ShortPointwiseScoreEq
The true parameterized Vlasov log score satisfies the pointwise unregularized linearized equation under the displayed local parameter regularity and domination inputs. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: Dense/RawHSCompression
The exact uncentered grid compresses a Hilbert–Schmidt operator without cardinality loss. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: Dense/ShortCenteredCompression
Two-sided centering transfers the dimension-free Hilbert–Schmidt bound to the actual centered Fisher scores. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortOperatorCutoff
The genuine uncut generator differs from the regularized generator by the omitted-core Schur cost. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortOperatorContinuity
The uncut short-strip generator is operator-norm continuous by uniform regularized approximation. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortPropagatorData
The full uncut generator, propagator, frame, kernel centering and Schur conditions hold on the genuine short strip. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ScoreBochnerBridge
Dual testing and Fubini identify the pointwise row integral with the L² Bochner integral. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ScoreBridgeIntegrable
Joint row measurability and time-integrable L² action give the exact Fubini integrability via Hölder. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortScoreEvolutionFromRows
An almost-everywhere pointwise parameter score equation identifies the score with the exact short-time linearized propagator. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortPropagatorNorm
The short-interval propagator has the uniform exponential bound from a uniform generator norm. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortSchattenRiemann
The Schatten-4 Duhamel Riemann sums require only the true short-interval bounds. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortSchattenDuhamel
The propagator defect inherits the generator's Schatten-4 bound on the exact physical interval. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortSchattenIntegral
The double Duhamel integral is Hilbert–Schmidt at order t² on the short strip from the exact Schatten-4 inputs. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortSchattenRemainder
The adjoint covariance error has order t² in Hilbert–Schmidt norm on the short strip from the checked Schatten inputs. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:34 UTC — W2 Part B: InfoGram/ShortSchattenFromComposition
The physical composition kernel majorant gives the uniform Schatten-4 generator bound with only the initial probability measure. Pinned Lake build and standard-only axiom check passed.

### W1 — 2026-12-25 — first variation with fixed parameter

`w1_fixed_parameter_first_comp` isolates the large parameter derivative of the previous field on the fixed identity/projection, while the unknown first flow derivative is multiplied only by the spatial derivative. `w1_fixed_parameter_partial_deriv` identifies that coefficient as the actual phase derivative. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound. This is the first-order case of the nonlinear ODE-first jet ladder.

### W1 — 2026-12-25 — differentiated backward flow integral

`w1_parametric_integral_jets` is the exact dominated-derivative formula for any measure, and `w1_backward_jet_integral_le` differentiates the backward integral equation and bounds the actual kth jet before taking a phase/terminal supremum. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — joint scaled initial potential jets

`w1_perturb_joint_potential_jets` proves uniform joint phase and parameter positive jets through order four on the enlarged reserve box, in p=m^9 η coordinates, independent of m and parameter dimension. Anchoring the phase potential at the base parameter makes the mixed affine term cost only the small scaled covector norm. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — joint weighted marginal derivative estimates

`w1_joint_density_jets` integrates actual joint parameter/phase derivatives with the X_r weight and bounds each marginal jet linearly in its same-order weighted bound, uniformly in parameter dimension. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — joint Coulomb field derivative estimates

`w1_joint_kernel_jets` differentiates the actual Coulomb convolution in joint parameter/position variables; weighted marginal bounds imply each field derivative linearly at the same order, without a derivative loss. Includes uniform weighted kernel integral and local domination. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — joint normalized initial log jets

`w1_perturb_joint_log_jets` proves all positive joint phase/rescaled-parameter log derivatives through order four, including the true normalizing partition, with a constant independent of m and ell on the enlarged reserve box. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — exact weighted joint initial datum jets

`w1_perturb_joint_initial_jets` proves weighted X_r derivatives of the exact normalized initial perturbation in rescaled p=m^9η joint phase/parameter variables, r≤4, all reserve parameters, uniform in m, ell and frozen blocks. All initial inputs of the ODE-first Picard joint-jet estimate are now discharged. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — backward Gronwall and primitive majorants

Backward variational integral Gronwall on each fixed-terminal path; continuous scalar majorants constructed recursively and bounded uniformly in Picard rank. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — quantitative backward derivative bounds

Quantitative top-order and first-order backward path jet estimates from the differentiated equation, with previous iterate jet as inhomogeneous source. First-order spatial-derivative coefficient uses constant parameter coordinate. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — weighted top-order pullback bound

Weighted Faà di Bruno top-order linear bound preserves exact phase decay via a constant normalization at the image point, plus weighted first derivative composition. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — continuous timed jets for ODE library

`w1_timed_jetH_zero` converts actual joint time-continuous bounded jets into the ODE library JetH at index zero, requiring no spare derivative. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.

### W1 — 2026-12-25 — open-domain timed jet composition

`w1_open_jet_precomp_zero` handles time-dependent joint jets on open domains by composition with a smooth map landing inside, suitable for local fixed-parameter flow regularity. Pinned Lean checked; #print axioms only propext, Classical.choice, Quot.sound.


### 2026-12-25 19:42 UTC — W2 Part B: Dense/TwoTimeConvolution
The singular zero-cutoff Coulomb-product convolution is bounded by inverse endpoint separation. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/BoundedSpatialPotential
The inverse-square potential of a bounded spatial probability is controlled by its cap and mass. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/BoundedSpatialPair
The bounded spatial probability yields the inverse-distance composition majorant for two singular Coulomb factors. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortSpatialMarginal
The exact short-time phase measure gives the true spatial marginal for every measurable nonnegative test. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortS4PhysicalComp
The actual short Coulomb kernel composition has the uniform physical inverse-distance majorant. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortS4Endpoint
The physical endpoint majorant is uniformly Hilbert–Schmidt on the short profile. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortUniformGenerator
The actual short-time uncut generator has uniform two-sided Schur bounds and a uniform operator norm. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortSchattenDuhamelExplicit
The short-time propagator defect has the explicit Schatten-4 constant C4 times the uniform propagator norm. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortS4Assembly
The actual short-time uncut Coulomb adjoint remainder has the complete uniform Hilbert–Schmidt O(t²) bound. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/InitialGridSquare
The exact initial bump denominators are bounded above and below from local density caps alone. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortGridSpectral
Both Gram matrices have common spectral bounds without an extended profile horizon. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortPropagatorSmall
The exact short propagator differs from identity by a uniform linear-time operator bound. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortObservationFactor
The observed-population correction has the exact finite-grid squared Hilbert–Schmidt cost. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortPulledJointMeasurable
The actual singular short-time pulled-back kernel is jointly measurable on the physical time strip. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortJTimeIntegrable
Measurability and the short-strip Schur bounds give joint integrability against bounded lattice tests. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 19:42 UTC — W2 Part B: InfoGram/ShortJTestPairing
The genuine integrated short generator has the exact time-integrated kernel pairing against bounded tests. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: InfoGram/ShortRemainderCentring
The exact short uncut propagator and generator preserve constants in both adjoint orientations, so the Schatten remainder is centered. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: InfoGram/ShortJActualGrid
Identifies the actual short uncut operator pairing with its centered lattice kernel entry. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: InfoGram/ShortFisherComparison
Bounds the true pure finite-dimensional Fisher gap against the negative first-order kernel, with dimension-free Schatten remainder and explicit population factor. The canonical parameter score identities remain separate inputs. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: InfoGram/ShortEncounterPullback
Transfers crossing-set volume to an initial-law probability lower bound under the actual measure-preserving flow. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: Dense/ShortTwoBallCrossings
The physical short interval suffices for the two-velocity-ball crossing probability. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: Dense/ShortStableCrossingRegion
The physical short interval gives a measurable robust crossing event of the required mass. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: Dense/ShortRetainedCrossLower
Converts a crossing cutoff lower bound into the actual uncut retained cross-entry squared bound. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: Dense/ShortRetainedOffDiagonal
Sums the true two-velocity-group cross entries and proves the short retained-grid logarithmic lower bound. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: Dense/RetainedSameGroups
The retained same-side filter is exactly the union of the two same-group products. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: Dense/ShortPositiveMixture
Quantifies robustness of a positive spectral gain against a full-grid Frobenius perturbation. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: Dense/RetainedCellEnvelope
The two groups' exact pair-cell supports are contained in the required physical velocity and position regions. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: Dense/SingleGroupCompression
Transfers one same-group integrated L2 envelope budget to a Frobenius sum without a dimension factor. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: Dense/RetainedDiagonalTransfer
Transfers both regularized group budgets to the uncut retained diagonal with a full-grid core-error cost. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: InfoGram/ShortRegPulledJointMeasurable
The exact positive-cutoff kernel restricted to the physical short strip is jointly measurable. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: InfoGram/LogQuotientRemainder
A uniformly Lipschitz logarithm gives a first density-quotient error linear in the parameter increment. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: InfoGram/LogQuotientContraction
A bounded difference between two approximate linear score trajectories is controlled by its residual on a short interval. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:49 UTC — W2 Part B: InfoGram/LogQuotientCauchy
Vanishing Volterra residual forces scalar directional log-quotient convergence; deriving the uniform residual for the supported actual Vlasov family remains separate. Pinned Lake build and standard-only axiom check passed.

### W1 — 2026-12-25 19:42 UTC

Smooth parameter saturation into any convex open parameter domain, exactly identity near the centre and bounded positive jets. The saturation is used only for existence of local regularity, not quantitative estimates. Lean checked; only propext, Classical.choice, Quot.sound. Nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:42 UTC

The recursive JetH package implies ordinary C^m regularity and joint continuity of all derivatives. Lean checked; only propext, Classical.choice, Quot.sound. Nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:42 UTC

Smooth saturation/linear phase embedding has bounded positive jets; the position coordinate itself need not be bounded. Lean checked; only propext, Classical.choice, Quot.sound. Nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:45 UTC

Timed differentiated-integral formula and joint time continuity on open domains, with locally uniform integrable envelopes, Lean checked; standard axioms only. This supplies the time-continuous marginal/field jet induction; headline remains open.

### W1 — 2026-12-25 19:47 UTC

Actual parameter/phase joint characteristic C^k regularity and joint continuity of all jets in both times, on bounded time windows and an open convex parameter domain. Uses a local saturation exactly equal to the identity near each point and the checked ODE jet theorem, not any assumed nonlinear differentiability. Lean checked; standard axioms only. Uniform-in-rank quantitative fourth jet estimates remain the next assembly.

### W1 — 2026-12-25 19:49 UTC

Joint time continuity of composed maps' jets on open domains: finite Faà di Bruno sum. Lean checked, only standard axioms. No extra derivative to obtain time continuity.

### W1 — 2026-12-25 19:50 UTC

Actual velocity integrated marginal has jointly time-continuous parameter-position jets, same order, no additional regularity. Lean checked: three standard axioms, no sorryAx; nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:50 UTC

Actual singular Coulomb convolution has jointly time-continuous parameter-position jets at same order, locally dominated using translated spatial weight. Lean checked: three standard axioms, no sorryAx; nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:50 UTC

Local compact time/phase-neighbourhood dominance supplies exact backward variational inequality without entering the numerical estimates. Lean checked: three standard axioms, no sorryAx; nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:52 UTC

Actual path ODE gives the integrated variational equation and its derivative inequality, via joint time-continuity, local compactness and FTC. Applies to projected phase and full parameter-phase paths. Lean checked with only the three standard axioms; nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:52 UTC

The existential norm constant now precedes the quantified parameter space itself. This is essential for the uniform m,ell statement, rather than choosing constants after ell. Lean checked with only the three standard axioms; nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:52 UTC

The quantitative same-jet Coulomb bound now chooses its constant before the parameter space. Lean checked with only the three standard axioms; nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:54 UTC

Linear norm-one pre/postcomposition on open domains preserves same-order bounds; adding a norm-one kinetic velocity term costs at most one in positive jets. Both lemmas checked. Lean checked with only three standard axioms. Nonlinear parameter headline remains open.

### W1 — 2026-12-25 19:54 UTC

Actual selfField (the unsmoothed Coulomb field) has all joint parameter-position derivatives and their joint time continuity with global same-order estimate whose constant precedes P. The density hypothesis is weighted same-order jets. Lean checked with only three standard axioms. Nonlinear parameter headline remains open.



### 2026-12-25 19:56 UTC — W2 Part B: InfoGram/FieldQuotientRemainder
Controls the genuine singular field difference quotient by the reference-density weighted log quotient, with an explicit vanishing row error. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:56 UTC — W2 Part B: InfoGram/LogQuotientForceError
Only continuity of the velocity score is needed for the first force quotient; the field quotient contributes the derivative. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:56 UTC — W2 Part B: Dense/ShortIntegratedEntryDifference
Splits the actual time-integrated entry a.e. using joint L1 bounds, without assuming unconditional pairwise time integrability at collisions. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:56 UTC — W2 Part B: Dense/ShortRegularisedGroupBudget
Proves the ξ⁷ logarithmic diagonal coefficient for each exact regularized retained group. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:56 UTC — W2 Part B: Dense/ShortSymKernelL1
A physical-strip Schur row bound gives joint L1 for the symmetrized kernel, with the transpose handled by swapping the initial-law factors. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:56 UTC — W2 Part B: Dense/ShortEncounterKernelMeas
The actual uncut time-integrated crossing kernel is measurable, without changing it on exceptional pairs. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:59 UTC — W2 Part B: Dense/ShortPureRetainedGain
Compresses the full-grid pure Fisher error to precisely the retained encounter coordinates and transfers the positive gain back to the full matrix. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:59 UTC — W2 Part B: Dense/ShortFrameCompact
The physical positions of all lattice support cells stay in one compact ball, using the actual bounded field and short time. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:59 UTC — W2 Part B: Dense/SparseLogAtTop
Along the exact supported sparse sequence, t log m diverges for every fixed positive observation time. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:59 UTC — W2 Part B: Dense/SparseFisherErrorBudget
The chosen original-N mesh keeps both the m⁶ population error and the m²⁴/N mixture error bounded. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 19:59 UTC — W2 Part B: Dense/SparseAperture
One fixed aperture separates the ξ⁶ and ξ⁷ coefficients; every bounded remainder is eventually negligible on the same grid. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:02 UTC — W2 Part B: Dense/ShortActualEntrySplit
Proves the exact split of the physical uncut grid entry and bounds the genuine omitted-core squared Frobenius cost by O(m⁻²). Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:02 UTC — W2 Part B: Dense/ShortRetainedDiagonal
The two genuine uncut retained same-group sums have a ξ⁷ times t log m bound plus a mesh-independent constant, with the ξ⁷ coefficient uniform in the aperture. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:02 UTC — W2 Part B: Dense/SparsePhysicalGrid
The same supported sparse grid eventually resolves any fixed positive time and aperture. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:02 UTC — W2 Part B: InfoGram/LogQuotientMass
The reference-density mean of the finite log quotient is O(|h|), using the exact equal mass rather than incorrectly setting this mean to zero. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:02 UTC — W2 Part B: InfoGram/LogQuotientVelocityContinuity
Phase derivative interpolation gives uniform velocity-score continuity from a small log difference and a common Hessian bound, without differentiating the nonlinear score in the parameter. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:06 UTC — W2 Part B: Dense/CanonicalBlockDensity
Defines the canonical active-block law at the original particle count and checks positive probability densities for both reference choices. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:06 UTC — W2 Part B: Dense/SparseMixtureVanishes
The genuine N-scale mixture cost tends to zero on the same sparse sequence, as needed for strict spectral stability. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:06 UTC — W2 Part B: InfoGram/ActiveInitialScore
Differentiates the actual normalizing partition and gives the centered bump score, valid throughout the closed doubled box. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:06 UTC — W2 Part B: InfoGram/LogQuotientFrechet
A uniform vanishing Volterra defect proves a genuine Fréchet derivative, not just convergence for fixed directions. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:06 UTC — W2 Part B: InfoGram/LogQuotientVolterraResidual
The exact two-profile characteristic identity has an explicit short Volterra residual from the true uncut force quotient. Pinned Lake build and standard-only axiom check passed.

### W1 — 2026-12-25 19:58 UTC

Joint Vlasov phase field has smoothness, timed jet continuity and same-order norm bound 1+force jet, independent of parameter dimension. Lean checked with only three standard axioms; final eq:param-der requires rank/time assembly, not a new derivative assumption.

### W1 — 2026-12-25 19:58 UTC

First variational estimate for an actual frozen-parameter characteristic is inhomogeneous in the previous field's joint derivative and has only physical phase derivative as Gronwall coefficient. Lean checked with only three standard axioms; final eq:param-der requires rank/time assembly, not a new derivative assumption.

### W1 — 2026-12-25 19:58 UTC

Top-order actual characteristic variational estimate is linear in previous force top derivative, with lower jets priced by their common bound. Exact terminal-map higher derivatives vanish. Lean checked with only three standard axioms; final eq:param-der requires rank/time assembly, not a new derivative assumption.

### W1 — 2026-12-25 19:58 UTC

Weighted density pullback bound at first and higher orders is linear in actual flow top jet, keeping full phase weight. Lean checked with only three standard axioms; final eq:param-der requires rank/time assembly, not a new derivative assumption.

### W1 — 2026-12-25 20:01 UTC

Uniform inverse physical bracket comparison on [-T,T] follows purely from field amplitude, without choosing a parameter/rank-dependent compactness constant. Lean checked with only the three standard axioms. Exact eq:param-der not yet closed.

### W1 — 2026-12-25 20:01 UTC

Clock reflection preserves every joint derivative norm of the signed force, and its joint time continuity. Lean checked with only the three standard axioms. Exact eq:param-der not yet closed.

### W1 — 2026-12-25 20:01 UTC

Embedding the actual phase field into the augmented parameter-phase space costs no derivative norm factor. Lean checked with only the three standard axioms. Exact eq:param-der not yet closed.

### W1 — 2026-12-25 20:01 UTC

Actual singular field estimate can be applied at each time with its own continuous majorant, avoiding contraction in highest jet norm. Lean checked with only the three standard axioms. Exact eq:param-der not yet closed.

### W1 — 2026-12-25 20:01 UTC

Smooth joint flow and time-continuous jets on symmetric time window; fixed terminal and clamped inverse maps both covered. Lean checked with only the three standard axioms. Exact eq:param-der not yet closed.

### W1 — 2026-12-25 20:01 UTC

The checked uniform convergence of actual Picard iterates plus fourth derivative estimates on reserve box now implies exact inverse parameter jet conclusion on the closed doubled box. Lean checked with only the three standard axioms. Exact eq:param-der not yet closed.

### W1 — 2026-12-25 20:04 UTC

Restrict rescaled joint fourth derivatives to original parameter and fixed phase; exactly m^(9j) at order j, no dimension-dependent factor. Lean checked with only three standard axioms. Nonlinear eq:param-der remains open at rank assembly.

### W1 — 2026-12-25 20:04 UTC

Reverse clock on actual path differentiates to precisely signed force and reindexes timed jets. Lean checked with only three standard axioms. Nonlinear eq:param-der remains open at rank assembly.



### 2026-12-25 20:11 UTC — W2 Part B: InfoGram/ActiveInitialGram
Identifies the normalized lattice initial Fisher matrix with the same centered L2 bump Gram used by the uncut comparison. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: InfoGram/FixedMixtureScore
Differentiates the actual original-N mixed density, giving exact scalar weighting of the pure parameter score. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: InfoGram/ActiveTimeGram
The a.e. transported score representatives give the exact time Fisher Gram identity. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: Dense/CanonicalMixtureBudget
One vanishing optional mixture error retains both common spectrum and positive Fisher gain, without amplifying by the observed fraction. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: Dense/ShortScoreModulus
The encounter score modulus is controlled by inverse characteristic movement and the first inverse-flow jet. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: Dense/CanonicalBlockCertificate
Assembles the true posterior block, its pure and mixed spectra, positive gain, and exact original-N Newton flow from the stated derivative and Fisher inputs. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: Dense/CanonicalBlockMeasurable
The actual clipped supported parameter grid gives jointly measurable canonical densities for both reference choices. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: InfoGram/ActiveFisherIntegrable
Measurability and exact parameter derivative bounds imply Fisher-entry integrability throughout the doubled box. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: Dense/CanonicalGridAssembly
Assembles DenseGridAnalyticInput on the actual supported sparse sequence from exact pure Fisher, mixture error and canonical parameter derivative estimates. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: Dense/ShortFrameBackwardCompact
Every compact physical crossing state pulls back into a uniform compact initial phase region. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: Dense/CommonFrameAnySmaller
Common field and score caps need the compatible family only on the final short observation interval. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: InfoGram/ActiveDerivativeTransfer
Equality throughout the doubled box transfers all three within-box log derivative bounds and the exact score to the canonical profiles. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/CanonicalActiveTransfer
Actual nonlinear short Vlasov solutions agree with every compatible supplied profile; exact posterior derivative bounds therefore transfer on the active box. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/ClosureFromCanonicalGrid
Closes the frozen category and random conclusions at a chosen common horizon from one exact canonical sparse-grid analytic certificate. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/ShortRetainedCrossExplicit
Both the positive cross coefficient and the mesh cutoff are explicit and independent of the particular profile. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/ShortRetainedOffDiagonalExplicit
The buffered retained off-diagonal estimates use a common coefficient and deterministic mesh threshold across the parameter box. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/ShortEncounterMassCaps
Compact physical crossing cells have uniformly bounded initial labels and inherit the initial lower density bound by exact transport. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/ShortCrossFromCompactCaps
Connects true compact crossing mass, physical velocity drift and uncut kernel measurability to the uniform retained cross estimate. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/ShortUniformRegularisedField
Bounds the exact regularized field uniformly from the physical density cap and probability mass. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/UniformPureFisherComparison
The actual uncut pure Fisher error is uniformly bounded across the family by the common Schur, Schatten and original-N mesh budgets. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/UniformPureSpectrum
A common strictly positive spectral interval follows from compact density caps and the short propagator estimate, given the exact Gram identities. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: Dense/UniformTransportDensityCap
Normalized densities throughout the admissible profile ball have one global upper bound, preserved under exact transport. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: InfoGram/ActiveBumpNorm
The centered lattice vector has norm at most the square root of its uncentered second moment. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: InfoGram/FixedMixtureMatrixError
The original-N mixture Fisher matrix differs from the pure matrix entrywise by the explicit O(m¹⁸/N) score-weighting cost. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:21 UTC — W2 Part B: InfoGram/ShortScoreL2Continuity
Bounded pointwise time-continuous score representatives are continuous in the fixed initial L² space by dominated convergence. Pinned Lake build and standard-only axiom check passed.

### W1 — 2026-12-25 20:04 UTC

Phase projection preserves timed jets, and full first derivative is bounded by max(1,phase derivative) using fixed parameter. Lean checked with only three standard axioms. Nonlinear eq:param-der remains open at rank assembly.

### W1 — 2026-12-25 20:04 UTC

Same projection estimates on an arbitrary time subset, no extension of path outside window. Lean checked with only three standard axioms. Nonlinear eq:param-der remains open at rank assembly.

### W1 — 2026-12-25 20:04 UTC

Defines exact rescaled joint Picard data and regularity/majorant predicates for the Volterra rank induction. No additional axiom or new hypothesis on frozen headline. Lean checked with only three standard axioms. Nonlinear eq:param-der remains open at rank assembly.

### W1 — 2026-12-25 20:04 UTC

Actual rank regularity propagates with bounded same-order density jets, and order-zero weighted bound is independent of rank. Initial regularity and initial bound also closed. Lean checked with only three standard axioms. Nonlinear eq:param-der remains open at rank assembly.

### W1 — 2026-12-25 20:12 UTC

Both signs in symmetric Picard horizon have identical top jet majorant. Lean checked with only three standard axioms; no sorryAx. Exact eq:param-der in progress.

### W1 — 2026-12-25 20:12 UTC

Both time signs preserve phase-only Gronwall coefficient and inhomogeneous first parameter source. Lean checked with only three standard axioms; no sorryAx. Exact eq:param-der in progress.

### W1 — 2026-12-25 20:12 UTC

Actual rank field step, smoothness/time continuity and pointwise-time linear same-order weighted estimate with parameter-independent constant. Lean checked with only three standard axioms; no sorryAx. Exact eq:param-der in progress.

### W1 — 2026-12-25 20:12 UTC

Transport step closes actual signed-clock-to-clamped inverse relation and weighted density estimate, with geometric constant chosen before parameter data. Lean checked with only three standard axioms; no sorryAx. Exact eq:param-der in progress.

### W1 — 2026-12-25 20:12 UTC

Zeroth rank bound constant now precedes ell, datum and all ranks. Lean checked with only three standard axioms; no sorryAx. Exact eq:param-der in progress.

### W1 — 2026-12-25 20:12 UTC

Bounded primitive and first/top variational majorant algebra, uniform in rank. Lean checked with only three standard axioms; no sorryAx. Exact eq:param-der in progress.

### W1 — 2026-12-25 20:12 UTC

Actual signed-clock first and top path estimates assembled from phase/full fields on symmetric time window. Lean checked with only three standard axioms; no sorryAx. Exact eq:param-der in progress.

### W1 — 2026-12-25 20:12 UTC

Actual rescaled first derivative bound uniform over all ranks and active parameter dimensions, using continuous scalar Volterra primitives. Full density/path regularity through order one also proved. This is not merely a conditional scalar theorem. Lean checked with only three standard axioms; no sorryAx. Exact eq:param-der in progress.

### W1 — 2026-12-25 20:12 UTC

Same actual Picard construction exposes IsLocalDatum and exact B1=2+L+9*C1, for classical solution/field constants. Lean checked with only three standard axioms; no sorryAx. Exact eq:param-der in progress.

### W1 — 2026-12-25 20:17 UTC

Actual W1JointPicard.uniform_higher_rank and uniform_fourth_rank now fully kernel-checked. Same-order weighted norm and path jets uniform over rank, parameter dimension, and positive/negative times, with continuous scalar Volterra recursion and no additional contraction shortening. Only three standard axioms.

### W1 — 2026-12-25 20:17 UTC

Exact actual classical parametric Picard family now has three parameter log jets on closed doubled box, via verified uniform fourth rank, rescaling and derivative limit. Field constants K before L; jet constants K_L before m,ell and frozen blocks. Standard axioms only.

### W1 — 2026-12-25 20:17 UTC

CLOSED exact eq:param-der: `RieszChaos.ProofsB.w1_perturb_parameter_regularity (M : ℕ) (C : ℕ → ℝ) : W1PerturbParameterRegularity M C`. Kernel-checked unconditional theorem, #print axioms exactly propext, Classical.choice, Quot.sound: NO sorryAx. This supplies the full actual selected finite-regularity classical perturbed family, common τ/L, score/field bounds, and PosteriorDerivativeBounds for both Q choices all N and all times. No statement changes, no extra hypotheses. W2/chief may import `RieszChaos.ProofsB.InfoData.PerturbCompleteParameters` and use `w1_perturb_parameter_regularity M C` directly. eq:perturb and fixed affinity modulus were already closed; moving on to the finite variant.



### 2026-12-25 20:29 UTC — W2 Part B: Dense/UniformShortFrame
Constructs a common-Lipschitz measurable exact frame, with its globally clamped auxiliary flow exposed separately. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:29 UTC — W2 Part B: Dense/ShortFrameClampedConvolution
Proves the needed lag convolution bound on the clamped auxiliary flow without extending the physical density. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:29 UTC — W2 Part B: Dense/DiagonalPhysicalMeasure
The two-time radial upper bound transports the actual density only at the earlier physical time. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:29 UTC — W2 Part B: Dense/DiagonalPhysicalScore
Carries the physical-measure radial upper bound into the true regularized diagonal kernel estimate. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:29 UTC — W2 Part B: Dense/ShortRegularisedGroupPhysical
The one-group bound now works through the whole physical window, not just its first half. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:29 UTC — W2 Part B: Dense/ShortRetainedDiagonalExplicit
The genuine uncut ξ⁷ diagonal budget uses explicit common constants and only the physical density on the observation interval. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:29 UTC — W2 Part B: InfoGram/ShortTimeFisherFromRows
The true bounded score row identity and a.e. representatives suffice to prove the exact time Fisher Gram. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:29 UTC — W2 Part B: InfoGram/ScoreTimeContinuityFromBounds
Uniform parameter curvature turns actual one-sided difference quotients into jointly continuous scores in observation variables. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:29 UTC — W2 Part B: Dense/PhaseJetFromJointRank
Uniform rescaled joint Picard jets yield actual phase-only limit jets without a power of the lattice frequency. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: Dense/PerturbFamilyWithPhaseJets
The nonlinear perturbation family retains uniform phase-only inverse jets without a lattice-frequency loss. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: Dense/PhysicalScoreCaps
Uniform backward jets give bounded Lipschitz physical velocity scores and a time-position modulus. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: Dense/UniformBackwardFirstJet
The genuine backward flow has an explicit first-jet bound and short-time modulus. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: Dense/UniformPhysicalEncounter
Uniform oriented Coulomb encounters need the actual profile only up to the physical observation horizon. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: Dense/CanonicalActiveParameters
W1's verified nonlinear parameter jets give the full pure and mixture derivative bounds on the actual supported grid. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/ClosedBoxScoreContinuity
Uniform Hessian bounds give continuous actual closed-box score coordinates even on the parameter faces. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/WithinIntegralDerivative
A dominated within-interval derivative passes through the actual Bochner integral. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/WithinMassZero
Normalized mass forces the actual tangent density to have zero integral, including at a coordinate face. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/WithinFieldParameter
The uncut Coulomb field differentiates under the integral on a closed coordinate interval. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/CoordinateDensityEnvelope
Uniform coordinate scores and Hessians yield density and derivative envelopes. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/RelativeFieldChange
Relative log-density changes give a dominated pointwise change of the actual uncut field. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/VelocityScoreParameterContinuity
Uniform spatial score Lipschitz bounds turn relative log-density continuity into physical-score continuity. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/LogParameterSlopeWithin
Within-coordinate finite quotients of the true characteristic log identity converge to the parameter tangent. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/ShortPointwiseScoreEqWithin
The true short-time characteristic log identity differentiates even at closed parameter faces. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/CoordinateForceDerivative
The exact coordinate tangent has zero mass and produces the actual differentiated Coulomb field. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:42 UTC — W2 Part B: InfoGram/CoordinatePointwiseScore
Actual canonical parameter scores satisfy the pointwise pulled-back linearized Coulomb row identity. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:44 UTC — W2 Part B: Dense/CanonicalPhysicalCaps
The genuine canonical profiles have uniform physical and phase-Lipschitz velocity score caps. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:44 UTC — W2 Part B: InfoGram/ShortTimeFisherRealization
Bounded pointwise scores and true joint rows realize the exact L² time Fisher Gram. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:44 UTC — W2 Part B: InfoGram/ActualCoordinateTimeGram
The genuine nonlinear coordinate derivatives coincide with the uncut propagator and yield the exact time Fisher Gram. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:44 UTC — W2 Part B: Dense/CanonicalInitialScore
The normalized canonical active lattice has precisely the centered bump score, including on the doubled-box faces. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:44 UTC — W2 Part B: Dense/CanonicalActiveGrams
Both actual canonical pure Fisher matrices are the exact initial and evolved centered-bump Grams. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:47 UTC — W2 Part B: Dense/PhysicalScorePair
A single physical phase-time neighborhood works for all oriented initial score pairs across the compatible profile ball. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:47 UTC — W2 Part B: Dense/PhysicalRetainedGrid
Both crossed and same-group lattice bounds hold on the same genuine uncut propagator with explicit uniform constants. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:48 UTC — W2 Part B: Dense/CanonicalSparseMixture
The optional mixture changes the exact Fisher matrix by a vanishing Hilbert–Schmidt error on the same original-population sparse sequence. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:49 UTC — W2 Part B: exact corollary_dense closing term
`RieszChaos.ProofsB.dense_corollary_proof` has definitionally the frozen type. Its short horizon and positive Fisher margin are common before choosing the supplied profile family; the same sparse original-N product construction proves both conclusions for both reference laws. Pinned Lake build and axiom audit passed: only propext, Classical.choice, Quot.sound. Frozen file untouched; import this module and use the closing term when integrating. Continuing with the announced subcritical `theorem_variant_tv`, leaving the finite variant to W1.



### 2026-12-25 20:52 UTC — W2 Part B: VariantSub/KernelTailConvergence
Outside the unit ball, the actual uncut or cutoff subcritical kernel differs from Coulomb by at most 2−α once ρ≤1/2. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:52 UTC — W2 Part B: VariantSub/KernelLocalConvergence
The actual singular kernels converge to Coulomb in local L¹ on the unit ball as α→2 and ρ→0. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:52 UTC — W2 Part B: VariantSub/KernelWeightedConvolution
The local L¹ and exterior L∞ errors control the convolution difference against bounded integrable coefficients. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:52 UTC — W2 Part B: VariantSub/TVFromSparseAverages
Summable affinity averages at original sparse counts select a single smooth datum for both total-variation conclusions. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:59 UTC — W2 Part B: VariantSub/JointKernelJets
A measurable force with weighted convolution bounds gives joint phase-position jets without derivative loss. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:59 UTC — W2 Part B: VariantSub/TimedKernelJets
The general weighted convolution preserves joint time-continuity of all parameter-position jets. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:59 UTC — W2 Part B: VariantSub/WeightedVariantKernel
The whole allowed subcritical exponent and cutoff family satisfies one weighted convolution bound. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:59 UTC — W2 Part B: VariantSub/TimedSelfField
The exact variant self-field inherits the weighted time-continuous nonlinear parameter and phase jets. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:59 UTC — W2 Part B: VariantSub/WeightedTransportDifference
Uniform inverse-map differences control transported density errors in the manuscript's phase weight. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:59 UTC — W2 Part B: VariantSub/VariantFieldStability
The variant self-field is uniformly Lipschitz in weighted phase-density differences. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 20:59 UTC — W2 Part B: VariantSub/FixedProfileKernelStability
For fixed weighted phase profiles, the variant self-field converges uniformly to the Coulomb field with a common error tending to zero. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/PosteriorFlow
Both singular and regular variant Newton flows satisfy the same measurable and volume-preserving posterior transport interface. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/PosteriorMeasure
The general flow interface gives the exact posterior density and affinity identities. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/PosteriorGood
The configuration good-point bound uses only the almost-everywhere inverse identity and hence also holds with positive cutoff. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/PosteriorGlobal
The cutoff-valid posterior densities are jointly measurable and produce the exact global affinity. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/PosteriorCube
The posterior cube bound holds for the regular-cutoff flow as well as the singular flow. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/PosteriorLarge
The large-population Gaussian posterior estimate uses only the exact, kernel-independent transport interface. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/Posterior
The full posterior affinity lemma holds for the actual subcritical variants, including positive cutoff. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/PosteriorProduct
The cutoff-valid posterior bound integrates over an active block of one common positive product prior. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/FisherEntryStability
Fisher entries are stable under uniform score and L¹ density perturbations. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/ShortFlowWeights
A short inverse characteristic preserves a common phase-decay weight with an absolute constant. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:02 UTC — W2 Part B: VariantSub/PicardInverseStep
The weighted variant force estimates give one uniform inverse-characteristic Picard difference bound. Pinned Lake build and standard-only axiom check passed.



### 2026-12-25 21:16 UTC — W2 Part B: VariantSub/TVFromPosteriorInformation
An exact finite-block information interface suffices for the full sparse TV conclusion, with both Q choices and the same selected datum. Pinned Lake build and standard-only axiom check passed. Remaining variant work: actual smooth regularity and the stable canonical Fisher ensemble on one common horizon.



### 2026-12-25 21:16 UTC — W2 Part B: VariantSub/PhysicalFieldJets
The genuine variant field has weighted phase jets and joint time continuity at each supplied rank. Pinned Lake build and standard-only axiom check passed. Remaining variant work: actual smooth regularity and the stable canonical Fisher ensemble on one common horizon.



### 2026-12-25 21:16 UTC — W2 Part B: VariantSub/ClampedForceFlow
Short forced characteristics inherit the supplied phase jets, including quantitative backward first derivatives. Pinned Lake build and standard-only axiom check passed. Remaining variant work: actual smooth regularity and the stable canonical Fisher ensemble on one common horizon.



### 2026-12-25 21:16 UTC — W2 Part B: VariantSub/PicardPhysicalStep
The true variant Picard update preserves a common weighted first-order phase class. Pinned Lake build and standard-only axiom check passed. Remaining variant work: actual smooth regularity and the stable canonical Fisher ensemble on one common horizon.



### 2026-12-25 21:16 UTC — W2 Part B: VariantSub/PhysicalPicardSequence
The genuine variant Picard iterates exist on one common short interval and their inverse maps converge uniformly by summable geometric differences. Pinned Lake build and standard-only axiom check passed. Remaining variant work: actual smooth regularity and the stable canonical Fisher ensemble on one common horizon.



### 2026-12-25 21:16 UTC — W2 Part B: VariantSub/PhysicalPicardLimit
The inverse-map limit is the actual characteristic of the limiting self-consistent variant field. Pinned Lake build and standard-only axiom check passed. Remaining variant work: actual smooth regularity and the stable canonical Fisher ensemble on one common horizon.



### 2026-12-25 21:16 UTC — W2 Part B: VariantSub/ParamDerivativeLimit
Uniform first-derivative convergence survives a free auxiliary observation parameter and a buffered spatial domain. Pinned Lake build and standard-only axiom check passed. Remaining variant work: actual smooth regularity and the stable canonical Fisher ensemble on one common horizon.



### 2026-12-25 21:16 UTC — W2 Part B: VariantSub/SelfFieldEachTime
The weighted variant derivative estimate allows a time-dependent majorant at each iteration step. Pinned Lake build and standard-only axiom check passed. Remaining variant work: actual smooth regularity and the stable canonical Fisher ensemble on one common horizon.



### 2026-12-25 21:22 UTC — W2 Part B: VariantSub/JointPicardDefinitions
The corrected joint Picard declarations expose the actual variant flow and weights. Fresh isolated pinned Lake test exited 0; source scan finds no sorry, admit, axiom or unsafe. Separate Lean axiom checks for the structure, force and path bound show only propext, Classical.choice, Quot.sound. The previous failed draft was never published.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/JointPicardReg
Initial and iterative rank regularity of joint transport. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/JointPicardField
Field jet estimates from the weighted densities. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/JointPicardPathBounds
Controls joint path slopes and the top derivative. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/PicardTransportStep
Estimates transport of the first and top derivatives. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/PicardMajorants
Solves scalar majorants for iterative derivative bounds. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/UniformZeroBound
Uniformly controls the zeroth density rank. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/PicardFirstRank
Uniformly controls the first path and density ranks. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/PicardHigherRank
Inducts over arbitrary finite ranks on the same horizon. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/JointPicardFamily
Constructs the joint Picard family with physical inverse. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/PhaseSliceJets
Restricts joint jets to phase jets at fixed parameter. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/UniformPhaseRankLimit
Passes uniform phase rank bounds to the Picard limit. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/JointFamilyPhaseLimit
Obtains uniform phase regularity of the self-consistent inverse. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/ClassicalTransport
Proves classical transport, positivity and mass preservation. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/TransportedScoreCaps
Propagates the initial score caps under the inverse. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/InverseKernelStability
Controls the difference of inverse flows by the kernel field defect. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/WeightedTransportUniform
Propagates all rapid-decay weights through transport. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:25 UTC — W2 Part B: VariantSub/CoulombReferenceBlocks
Extracts pure Coulomb Fisher blocks on an arbitrary short horizon. Pinned Lean build and fresh axiom audit passed (propext, Classical.choice, Quot.sound only). No frozen statement changed.



### 2026-12-25 21:33 UTC — W2 Part B: VariantSub/JointFamilyParameterLimit
The exact source blob e53f251bf7505597d2c8485608a8edaa14e50377 passed a fresh isolated pinned Lake build (exit 0, 7168 jobs); scan finds no sorry, admit, axiom or unsafe. Separate Lean audit of variant_joint_family_parameter_limit reports only propext, Classical.choice, Quot.sound. Earlier shared build logs concerned different files, not this declaration. Adds only the verified proof and report on dot/w2.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/JointSmoothProfiles
Exact source blob a9e83ea4 passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/ClosedBoxScoreStability
Exact source blob 934febe7 passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/SmoothInitialProfiles
Exact source blob 048c8dbb passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/ConstantParameterJets
Exact source blob c504b2b7 passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/PicardFiberUniqueness
Exact source blob be198c77 passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/ShortJointFamily
Exact source blob 04ee7b1f passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/PhysicalProfileChart
Exact source blob b58c5b28 passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/SmoothDatumFromCharts
Exact source blob 4961fac1 passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/RestrictSmoothDatum
Exact source blob 3758c8d2 passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/CommonFrame
Exact source blob 91c5df68 passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/ActiveInitialCaps
Exact source blob 6d3ac154 passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:34 UTC — W2 Part B: VariantSub/AffinityMeasurable
Exact source blob ea13076e passed a fresh direct pinned 8570-job build of the twelve modules and the separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements untouched.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/ChartStability
Exact source blob 0c40e8b2 passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/RelativeLogBounds
Exact source blob d364e6e5 passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/FrameKernelConvergence
Exact source blob 6e1a4d53 passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/FrameProfileContinuity
Exact source blob 4a3dd957 passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/GridProfileData
Exact source blob 84cdc438 passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/ActiveChartJets
Exact source blob 1db6aa30 passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/FixedBlockFisherContinuity
Exact source blob a399549b passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/FixedBlockMatrixTransfer
Exact source blob 88c52313 passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/FixedBlockReferenceError
Exact source blob 7e58d18b passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:38 UTC — W2 Part B: VariantSub/FixedBlockRegularity
Exact source blob 3fdf1486 passed the fresh direct pinned 19274-job build of the ten input modules and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Frozen statements unchanged.



### 2026-12-25 21:43 UTC — W2 Part B: VariantSub/FixedBlockPosteriorTransfer
Exact source 8f81a17c passed the fresh isolated pinned 19366-job build and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. This turns any fixed Coulomb grid block into large-N posterior inputs for the actual subcritical flows. Frozen statements unchanged.



### 2026-12-25 21:43 UTC — W2 Part B: VariantSub/GridBlockPosterior
Exact source b557b1f9 passed the fresh isolated pinned 19366-job build and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. This turns any fixed Coulomb grid block into large-N posterior inputs for the actual subcritical flows. Frozen statements unchanged.



### 2026-12-25 21:45 UTC — W2 Part B: exact theorem_variant_tv ready to wire
Closing term: `exact RieszChaos.ProofsB.variant_tv_proof χ hχ α ρ hα_range hρ_nonneg hα_lim hρ_lim`. Lean definitionally compares the full frozen theorem type to this declaration. The exact source blob 5644e954d22a6031ef31e3716bd1ee497390dbbe passed a fresh isolated pinned Lake build (19,882 jobs, exit 0) and an independent Lean axiom audit: propext, Classical.choice, Quot.sound only. No sorry, admit, axiom or unsafe in the proof source. One common smooth initial datum, true variant Vlasov profiles and Newton flows for every N≥2, and both references on one subsequence. Uses qualitative kernel convergence by selecting a fixed Fisher block before each large N; no extra convergence-rate hypothesis. Frozen VariantPower.lean untouched; no import added to the root.



### 2026-12-25 21:46 UTC — W2 Part B: fixed-distribution uniform Coulomb blocks
Returning to the explicit inputs of `theorem_fixed_distribution`. For the same canonical grid, eventually in the mesh the spectrum and full-particle pure Fisher separation hold uniformly for all t in [T/2,T]. Choose the physical-grid and error thresholds at T/2. Exact source 9f138bbf passed pinned Lake (19688 jobs) and its separate standard-only axiom audit. Frozen statements untouched.



### 2026-12-25 21:53 UTC — W2 Part B: InfoGram/SmoothGeometricMesh
Exact source 2a3e2e32 passed a fresh direct pinned replay (19434 jobs) and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Fixed-distribution inputs; frozen statements unchanged.



### 2026-12-25 21:53 UTC — W2 Part B: InfoGram/SmoothGeometricTail
Exact source d797a0fc passed a fresh direct pinned replay (19434 jobs) and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Fixed-distribution inputs; frozen statements unchanged.



### 2026-12-25 21:53 UTC — W2 Part B: InfoGram/SmoothGeometricGrid
Exact source cd1d8813 passed a fresh direct pinned replay (19434 jobs) and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Fixed-distribution inputs; frozen statements unchanged.



### 2026-12-25 21:56 UTC — W2 Part B: InfoGram/JointFixedEvent
Exact source 6138cb72 passed a fresh direct pinned replay (19434 jobs) and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Fixed-distribution inputs; frozen statements unchanged.
The exact JointFixedEvent source 6138cb72641f3200e6991f98bfe6cad81c51a254 also passed its isolated pinned build (exit 0, 6794 jobs) and isolated axiom check. This commit does not include ShortSupportedGrid or any short-time draft.



### 2026-12-25 21:56 UTC — W2 Part B: InfoGram/MixtureAllSizes
Exact source 8d114ae0 passed a fresh direct pinned replay (19434 jobs) and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Fixed-distribution inputs; frozen statements unchanged.



### 2026-12-25 21:56 UTC — W2 Part B: InfoGram/FixedFullBlockCertificate
Exact source 3ea49ea2 passed a fresh direct pinned replay (19434 jobs) and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Fixed-distribution inputs; frozen statements unchanged.



### 2026-12-25 21:56 UTC — W2 Part B: InfoGram/FullPosteriorOnCanonicalGrid
Exact source a7ebafc3 passed a fresh direct pinned replay (19434 jobs) and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Fixed-distribution inputs; frozen statements unchanged.



### 2026-12-25 21:56 UTC — W2 Part B: InfoGram/SmoothFixedProductLaw
Exact source f7b50fa0 passed a fresh direct pinned replay (19434 jobs) and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Fixed-distribution inputs; frozen statements unchanged.



### 2026-12-25 21:56 UTC — W2 Part B: exact theorem_fixed_distribution ready to wire
Closing term: `exact RieszChaos.ProofsB.fixed_distribution_proof`. Exact source ad85d3fc0342c02cc4e12c8b81076296d433e8f0, isolated pinned build completed (19,918 jobs, exit 0), separate Lean standard-only axiom check and definitionally equal to the frozen statement. One smooth product ensemble at all sufficiently large N, both references, and the complete midpoint time interval at the log N/log log N scale. Frozen Fixed.lean untouched.



### 2026-12-25 22:03 UTC — W2 Part B: InfoGram/ShortSupportedGrid
Build the supported grid on a subsequence where t log N grows. Source 03423447 passed direct pinned 19954-job verification and isolated Lean axiom audit: propext, Classical.choice, Quot.sound only. No sorry, admit, axiom or unsafe in the source. Frozen statements unchanged.



### 2026-12-25 22:03 UTC — W2 Part B: InfoGram/ShortSparseCoulombBlocks
Retain the actual Fisher bound at the variable observing time. Source 6e768ccc passed direct pinned 19954-job verification and isolated Lean axiom audit: propext, Classical.choice, Quot.sound only. No sorry, admit, axiom or unsafe in the source. Frozen statements unchanged.



### 2026-12-25 22:03 UTC — W2 Part B: InfoGram/ShortUpperSelection
Select one datum by summability for both reference choices. Source 63bdf828 passed direct pinned 19954-job verification and isolated Lean axiom audit: propext, Classical.choice, Quot.sound only. No sorry, admit, axiom or unsafe in the source. Frozen statements unchanged.



### 2026-12-25 22:03 UTC — W2 Part B: InfoGram/ShortFullFisherRemainder
Keep the actual t^4 squared-HS remainder at full population. Source d172c9a9 passed direct pinned 19954-job verification and isolated Lean axiom audit: propext, Classical.choice, Quot.sound only. No sorry, admit, axiom or unsafe in the source. Frozen statements unchanged.



### 2026-12-25 22:03 UTC — W2 Part B: InfoGram/ShortFullCrossBudget
Use only cross entries for a full-norm lower bound; no diagonal budget. Source cdb06028 passed direct pinned 19954-job verification and isolated Lean axiom audit: propext, Classical.choice, Quot.sound only. No sorry, admit, axiom or unsafe in the source. Frozen statements unchanged.



### 2026-12-25 22:03 UTC — W2 Part B: InfoGram/ShortUpperClosure
Exact unconditional second half of corollary_short for t log N unbounded. Source a8c5cb37 passed direct pinned 19954-job verification and isolated Lean axiom audit: propext, Classical.choice, Quot.sound only. No sorry, admit, axiom or unsafe in the source. Frozen statements unchanged.



### 2026-12-25 22:03 UTC — W2 Part B: InfoGram/ShortCorollaryReduction
The first half is reduced to ShortBoundedScaleFiniteInput: when t log N is bounded and does not tend to zero, construct one finite-regularity product law and an increasing subsequence with a uniform positive averaged affinity deficit. Unbounded case follows from the smooth separation. A smooth grid alone cannot give this bounded-scale deficit: its width exponent grows, so t times the active log mesh tends to zero when t log N stays bounded. At finite rank, full population comparison is O(t^4) and cross entries avoid the diagonal error. Finite order common-law construction is in progress. Source 791db41c passed direct pinned 19954-job verification and isolated Lean axiom audit: propext, Classical.choice, Quot.sound only. No sorry, admit, axiom or unsafe in the source. Frozen statements unchanged.



### 2026-12-25 22:10 UTC — W2 Part B: InfoGram/FiniteBackgroundSeries
Exact content 3546fa5f passed the direct isolated pinned 19976-job build and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Finite-data inputs for the bounded short-time case; no frozen edit.



### 2026-12-25 22:10 UTC — W2 Part B: InfoGram/FiniteBackgroundInput
Exact content 1a5e3c0e passed the direct isolated pinned 19976-job build and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Finite-data inputs for the bounded short-time case; no frozen edit.



### 2026-12-25 22:10 UTC — W2 Part B: InfoGram/FiniteDyadicAmplitudes
Exact content 55e24ed8 passed the direct isolated pinned 19976-job build and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Finite-data inputs for the bounded short-time case; no frozen edit.



### 2026-12-25 22:10 UTC — W2 Part B: InfoGram/ShortFiniteMesh
Exact content 9fbe459a passed the direct isolated pinned 19976-job build and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Finite-data inputs for the bounded short-time case; no frozen edit.



### 2026-12-25 22:10 UTC — W2 Part B: InfoGram/FiniteProfileCompatibility
Exact content a03bb4c4 passed the direct isolated pinned 19976-job build and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Finite-data inputs for the bounded short-time case; no frozen edit.



### 2026-12-25 22:10 UTC — W2 Part B: InfoGram/JointFiniteProfiles
Exact content f4e58140 passed the direct isolated pinned 19976-job build and separate Lean axiom audit (propext, Classical.choice, Quot.sound only). Source scan found no sorry, admit, axiom, or unsafe. Finite-data inputs for the bounded short-time case; no frozen edit.



### 2026-12-25 22:16 UTC — W2 Part B: InfoGram/FiniteInitialBounds
Retried verification of exact source SHA256 06111e5fe2da15e147c1fabfaded7a240f5f1780e24bca33ee72f1a2ca164bc9: isolated pinned build completed successfully (7410 jobs), separate #print axioms of fixed_finite_initial_bounds gives [propext, Classical.choice, Quot.sound], and direct source scan gave no sorry, admit, unsafe or axiom. Finite-data inputs for the bounded short-time case; no frozen edit.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FiniteBackgroundLogModulus
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FinitePhysicalChart
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/ShortLowerFromAffinityOnly
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/ShortRetainedFullGain
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/ShortFullReference
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/ShortFullMeshThresholds
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FiniteAmplitudeEnvelope
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FiniteChartLogStability
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FiniteActiveChartTransfer
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FullFisherLimitTransfer
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FinitePosteriorLimit
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FiniteUniformBackgroundInput
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FiniteAnchorFamily
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FiniteBackgroundTruncations
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:21 UTC — W2 Part B: InfoGram/FiniteTruncationInput
Exact file source replayed on pinned Lean, scanned for placeholders, and audited separately for standard axioms. Supports the finite-order short-time obstruction without modifying any frozen statement.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/FiniteGridTransfer
Exact candidate replay on pinned Lean, clean source scan, standard axioms only. Finite-order short-time obstruction, with no frozen edit.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/FinitePureDensity
Exact candidate replay on pinned Lean, clean source scan, standard axioms only. Finite-order short-time obstruction, with no frozen edit.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/FiniteGridTransferExists
Exact candidate replay on pinned Lean, clean source scan, standard axioms only. Finite-order short-time obstruction, with no frozen edit.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/ShortLowerClosure
Exact candidate replay on pinned Lean, clean source scan, standard axioms only. Finite-order short-time obstruction, with no frozen edit.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/ShortCorollaryClosure
Exact closing term for both halves of corollary_short. Pinned replay: 20008 jobs. Separate Lean Meta.isDefEq test confirms the exact frozen type, and #print axioms reports only propext, Classical.choice, Quot.sound. The finite lower half uses smooth truncations of one fixed-order sparse family and a positive full-Fisher gap; the upper half applies to both choices. Frozen source untouched.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/FiniteOscillatoryClock
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/FiniteOscillatoryProfiles
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/EncounterTwoTolerancesOn
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/EncounterKernelOn
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/OscillatoryStableOn
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/EncounterSupportOn
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/EncounterCubeCount
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/EncounterBumpMass
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/EntryLowerOn
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/EncounterCountOn
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:32 UTC — W2 Part B: InfoGram/EncounterPullbackOn
Finite fixed-data theorem: confined to the true short interval, with frequency-uniform geometry and a fixed short horizon for each frequency. Exact candidate source, build and standard-axiom checks.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/OscillatoryScaleOn
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/OscillatoryFrobeniusOn
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/OscillatorySoftFrame
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteOscillatoryFisherGain
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteOscillatoryInitialDensity
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteOscillatoryReference
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteOscillatorySmoothUpgrade
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteOscillatoryChart
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteOscillatoryDensityOn
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteOscillatoryChartDatum
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteOscillatoryChartStability
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FinitePosteriorUniformRate
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FixedFullBlockFromFull
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteDataGridPointwise
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FinitePolynomialPointwise
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:46 UTC — W2 Part B: InfoGram/FiniteOscillatoryPhaseSlice
Exact source rechecked with the pinned build and standard-axiom audit. This prepares the all-size polynomial estimate on a fixed, inverse-frequency physical horizon. Frozen statements untouched.




### 2026-12-25 22:52 UTC — W2 Part B: InfoGram/FiniteOscillatoryParameterPhase
Pinned replay and separate axiom audit of the exact candidate; no placeholders. The quantitative finite-data inputs are on the actual short horizon. No frozen edit.




### 2026-12-25 22:52 UTC — W2 Part B: InfoGram/FiniteOscillatorySmoothInput
Pinned replay and separate axiom audit of the exact candidate; no placeholders. The quantitative finite-data inputs are on the actual short horizon. No frozen edit.




### 2026-12-25 22:52 UTC — W2 Part B: InfoGram/FiniteOscillatoryLogLip
Pinned replay and separate axiom audit of the exact candidate; no placeholders. The quantitative finite-data inputs are on the actual short horizon. No frozen edit.




### 2026-12-25 22:52 UTC — W2 Part B: InfoGram/FiniteOscillatoryRegularTransfer
Pinned replay and separate axiom audit of the exact candidate; no placeholders. The quantitative finite-data inputs are on the actual short horizon. No frozen edit.




### 2026-12-25 22:52 UTC — W2 Part B: InfoGram/FiniteReferenceDensity
Pinned replay and separate axiom audit of the exact candidate; no placeholders. The quantitative finite-data inputs are on the actual short horizon. No frozen edit.




### 2026-12-25 22:52 UTC — W2 Part B: InfoGram/FiniteOscillatoryClockBudgets
Pinned replay and separate axiom audit of the exact candidate; no placeholders. The quantitative finite-data inputs are on the actual short horizon. No frozen edit.




### 2026-12-25 22:52 UTC — W2 Part B: InfoGram/FiniteOscillatoryEnsemble
Pinned replay and separate axiom audit of the exact candidate; no placeholders. The quantitative finite-data inputs are on the actual short horizon. No frozen edit.




### 2026-12-25 22:52 UTC — W2 Part B: InfoGram/FiniteOscillatoryJoint
Pinned replay and separate axiom audit of the exact candidate; no placeholders. The quantitative finite-data inputs are on the actual short horizon. No frozen edit.




### 2026-12-25 22:52 UTC — W2 Part B: InfoGram/FiniteOscillatoryEnsembleExists
Pinned replay and separate axiom audit of the exact candidate; no placeholders. The quantitative finite-data inputs are on the actual short horizon. No frozen edit.




### 2026-12-25 22:57 UTC — W2 Part B: InfoGram/FiniteOscillatoryEnsembleCertificate
Passes the physical smooth-block Fisher gain to the genuinely finite ensemble and corrects the reference mixture. Pinned replay and independent standard-axiom check; no placeholders or frozen edit.




### 2026-12-25 22:57 UTC — W2 Part B: InfoGram/FixedFiniteOscillatoryClosure
Exact frozen closing term `RieszChaos.ProofsB.fixed_finite_proof`. Pinned replay completed (20040 jobs); a separate Lean Meta.isDefEq audit matched theorem_fixed_finite exactly and axiom print gave only propext, Classical.choice, Quot.sound. For each M≥6 and P≥1 select one finite-order datum; the likelihood bound is simultaneous for both references and all t in [T/2,T], for every sufficiently large N. The frequency is fixed before population selection; the oscillatory gain is uniform in the smooth truncations, transferred to the finite ensemble, and the affinity modulus is used after selecting a datum. No frozen edit.


