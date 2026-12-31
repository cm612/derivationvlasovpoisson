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


### 2026-12-25 20:11 UTC — W2 Part B: InfoGram/ActiveInitialGram
Identifies the normalized lattice initial Fisher matrix with the same centered L2 bump Gram used by the uncut comparison. Pinned Lake build and standard-only axiom check passed.




### 2026-12-25 20:11 UTC — W2 Part B: InfoGram/FixedMixtureScore
Differentiates the actual original-N mixed density, giving exact scalar weighting of the pure parameter score. Pinned Lake build and standard-only axiom check passed.


### Dot P — 2026-12-25 14:53 UTC — N3 product-law change of variables

`RieszChaos.ProofsB.mid_common_translation_product` in MidShiftProduct.lean: exact joint two-phase reference measure `(vlasovMeasure f s).prod (vlasovMeasure f s)` under a common bounded velocity shift, depending on both phase marks, with Lipschitz smallness only on the common-velocity fibre at fixed positions and relative velocity. The result bounds all nonnegative measurable tests at constant cost, uniform in the reference time. Helpers `mid_velocity_shear_integral`, `mid_common_translation_pair`, `mid_phase_pair_integral`. Four axioms audits standard only, strict module checks pass; source data unchanged. Next the actual impulse bounds/variation and majorant.

### Dot P — 2026-12-25 15:00 UTC — N3 co-moving variations

`mid_common_velocity_variation` in MidVariation.lean, with `mid_flow_lip` and `mid_single_velocity_variation`: for every launch time, common increment a changes the relative positions by at most C u³‖a‖ and relative velocities by C u²‖a‖. Absolute velocities unrestricted; free part cancels exactly. Strict Lean compile and all three transitive axiom checks pass, standard axioms only.

### Dot P — 2026-12-25 15:02 UTC — N3 active residence

`mid_active_residence` (MidResidence.lean): on sufficiently short L, the time measure of relative separation ≤r and speed ≥ν along any two reference characteristics is at most 10r/ν. Uses the Lipschitz force and restart at the first of any two active visits; no L/ν restriction, no absolute velocity bound. Strict module build and transitive axiom audit pass (standard three only).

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

### Dot P — 2026-12-25 15:03 UTC — N3 shell-time integral

`mid_active_shell_integral` (MidShellDuration.lean) upgrades the active residence estimate to a nonnegative Lebesgue integral bound M·10r/ν for every contribution bounded by M on the active shell and zero off it, without needing measurability of the active set. Strict module build and standard transitive axioms. N1 from Team B merged at 02c2053c; will use N1's exact impulseA/impulseU signatures.

### Dot P — 2026-12-25 15:04 UTC — N3 dyadic residence summation

`mid_dyadic_active_integral` in MidDyadicDuration.lean gives the full dyadic time integral at order p>1 with bound (10M c^(1-p)/ν)/(1−2^(1-p)). At p=2−d and 3−d these give the exact c^(-1+d)/ν and c^(-2+d)/ν powers, uniform geometric constant for d<1/2; no N loss. Strict Lean build, standard axiom audit. Next apply to actual annular and common-velocity derivative kernels.

### Dot P — 2026-12-25 15:05 UTC — N3 singular active integral

`mid_singular_active_integral` in MidSingularDuration.lean eliminates the dyadic decomposition hypothesis: for any contribution supported where c≤|Y| and ν≤|W| and dominated by M|Y|^{-p}, the full integral is at most (10M·2^p c^(1-p)/ν)/(1−2^(1-p)). The geometric covers are proved measurable via actual reference paths. Strict module checks pass, standard three transitive axioms only.

### Dot P — 2026-12-25 15:08 UTC — N3 actual annular impulse

`mid_annulus_raw_impulse` (MidAnnulusImpulse.lean) proves the actual pre-centering Riesz annular impulse with exact smooth cutoffs and any time weight |w|≤1, including the triangular and unit weights. Bound is (10·2^α c^(1−α)/ν)/(1−2^(1−α)); for α≤2−d, c≤1, this costs C c^(-1+d)/ν. `midAnnulusRaw`, `mid_annulus_raw_bound` and the root compile strictly and audit to standard three axioms. To center, use the N2 first row of raw R, of size B^(1+d); next close common-velocity Lipschitz bound.

### Dot P — 2026-12-25 15:11 UTC — N3 translate scale packaging

`mid_translation_scale_small` (MidTranslateSmall.lean) proves algebraically from the first actual midpoint smallness and C L/N≤1/4, assuming the stated analytic impulse size and common-fibre Lipschitz bounds, that δ=λA/N is measurable, 1/2-Lipschitz on every common velocity fibre, bounded by one, and K L³|δ|≤c/2. Exact powers, no loss. The last two hypotheses are the actual N3 analytic targets, not axioms; raw size already proved, centering and raw Lipschitz remain. Strict build and axiom audit standard only.

### Dot P — 2026-12-25 15:12 UTC — N3 exact shell enlargement

`mid_enlarge_shell` (MidEnlargeShell.lean) applies the co-moving variation to every visit, with arbitrary absolute velocities. A common shift satisfying K L³|a|≤c/2 sends r≤|Y|≤2r (r≥c) into r/2≤|Y'|≤4r and |Y|^{-p}≤2^p |Y'|^{-p} for p≥0. This is the needed spatial majorant after dropping the velocity restriction. Strict module build and standard transitive axioms.

### Dot P — 2026-12-25 15:13 UTC — N3 normalized cutoff derivative

`mid_regKernel_deriv_scaled` in MidKernelDeriv.lean proves ||DK^r||≤D r^(-(1+α)), same D for all radii, with checked actual Riesz homogeneity and exact regularised scaling identities. Strict build and all three transitive axiom checks standard only. Next combine with local equality to K outside 2r and zero inside r, then use active singular duration for spatial common variation.

### Dot P — 2026-12-25 15:14 UTC — N3 localized cutoff gradient

`mid_regKernel_deriv_local` in MidKernelLocal.lean: for every cutoff radius r, the true smooth regularised Riesz kernel gradient vanishes when |x|<r and is bounded by D |x|^{-(1+α)} otherwise, with uniform D. Handles both the transition and outer regions. Strict build and standard transitive axioms.

### Dot P — 2026-12-25 15:15 UTC — N3 local finite difference

`mid_regKernel_local_difference` in MidKernelDifference.lean controls the true regularised kernel finite difference at any radius r≥c by D |x|^{-1−α}|y−x| when |y−x|≤c/2, supported on |x|≥c/2. The cutoff transition is included, and constants are uniform. Strict build and standard transitive axioms.

### Dot P — 2026-12-25 15:17 UTC — N3 velocity cutoff variation

`mid_velocity_cutoff_difference` in MidVelocityCutoff.lean proves |χ(|W'|/ν)−χ(|W|/ν)|≤M|W'−W|/ν uniformly in ν, using the derivative on the compact transition interval and nonexpansive clipping. Strict Lean build and standard transitive axioms. The spatial and velocity finite-difference ingredients are now available separately.

### Dot P — 2026-12-25 15:19 UTC — N3 full annulus finite difference

`mid_annulus_raw_difference` (MidAnnulusDifference.lean) proves the exact raw kernel finite-difference estimate at spatial increments ≤c/2: spatial term C|Y|^{-1−α}|δY| supported on |Y|≥c/2 and original |W|≥ν; velocity term C c^{-α}|δW|/ν without any support restriction. Helpers midAnnulusSpace, mid_annulus_space_eq, mid_annulus_space_norm, mid_annulus_raw_factor. All five audited declarations have standard axioms only, strict build passes. Combined with checked co-moving u³/u² and singular duration, this gives the precise common-velocity impulse Lipschitz scale.

### Dot P — 2026-12-25 15:20 UTC — N3 local-to-global fibre bound

`mid_local_global_lip` in MidLocalGlobal.lean upgrades finite differences bounded within any fixed positive local radius to a global Lipschitz estimate on the common-velocity fibre with exactly the same constant. Arbitrarily subdivide the affine segment; no N-power loss. Strict build and standard transitive axioms.

### Dot P — 2026-12-25 15:26 UTC — N3 true raw common impulse Lipschitz bound

`mid_raw_impulse_common_lip` in MidImpulseLip.lean: the actual raw Riesz annular impulse with continuous clock |w|≤1 has global common-fibre Lipschitz constant C L³ c^{-α}/ν. Spatial term uses active residence and c/2 inner enlargement; velocity term uses length L and u² variation. Local-to-global segment subdivision has exactly unit cost. This is stronger than the required raw C(L+L³c^{-2+d}/ν) for α≤2−d and c≤1. Both helpers mid_annulus_raw_continuous and midRawImpulse and the root have standard three transitive axioms only; strict module build passes. Remaining N3: centered contribution, then instantiate product change of variables.

### Dot P — 2026-12-25 15:28 UTC — N3 relative density variation for centering

`mid_density_difference` in MidDensityDifference.lean proves |f_s(z')−f_s(z)|≤C f_s(z)|z'−z| on unit phase shifts, using the strong log derivative bound, independently of the density's magnitude or absolute velocity. Strict compile and standard transitive axioms. This supplies the density term in the common-shift estimate for the centered impulse.

### Dot P — 2026-12-25 15:30 UTC — N3 centering convolution estimate

`mid_center_convolution_lip` in MidCenterLip.lean: any measurable relative-phase kernel with integrable first absolute rows ≤M has centered term F(z)=∫ f_s(q)R(z−q)dq satisfying |F(z)|≤M and |F(z')−F(z)|≤C M|z'−z| on shifts ≤1, by exact Lebesgue translation and the strong density-bound lemma. N2's row bound is the explicit input (no derivative of R needed). Strict compile and standard transitive axioms. This closes the centering-specific analytic argument modulo the first actual row and correct time integration.

### Dot P — 2026-12-25 15:34 UTC — N3 integrated centering bound

`mid_annulus_mean_impulse` in MidCenterImpulse.lean proves the centered mean term along the reference trajectory has size ML and global velocity Lipschitz constant CML whenever the instantaneous raw annular first absolute row is integrable and ≤M and the mean path integrals are interval-integrable (precise N2 interfaces). The actual mean is midAnnulusMean, also mid_annulus_mean_bounds. All three declarations compile strictly and audit standard three axioms only. With M=O(1) (N2 stronger B^(1+d)), this provides the missing CL in the centered displacement Lipschitz estimate. Preparing final N3 adapter.

### Dot P — 2026-12-25 15:36 UTC — N3 centered size and Lipschitz assembly

`mid_centered_impulse_bounds` in MidCenteredBounds.lean proves exactly |A|≤C c^(-1+d)/ν and common-fibre Lipschitz ≤C(L+L³c^(-2+d)/ν) for actual centered raw-minus-mean impulse, provided the N2 instantaneous absolute row bound and interval integrability of the mean hold. Constants uniform in c,B,L,ν, s, all marks; no N power lost. Both the definition midCenteredImpulse and the root pass strict build and standard axiom checks. Existing mid_translation_scale_small and mid_common_translation_product now give the required change of variables after supplying measurability of A. N2 pending on Team B. Moving to N4 projection and returning for remaining identification/measurability adapter.

### Dot P — 2026-12-25 15:38 UTC — N4 projection decomposition

`mid_projection_centered` in MidProjection.lean proves the actual Hoeffding decomposition for any bounded measurable kernel V(i,j,k) centered in j. Define I=∫i V, K=∫k V, J=∫ik V, W=V−I−K+J. W centered in all three marks; I,K,J keep exact j-centering; ∫k I=J. Measurability, bounds, and Fubini checked. All five declarations audit standard three axioms, strict module compile passes. Next use BeTriple / BeMomentsPair to sum the four degenerate terms with the exact label powers.

### Dot P — 2026-12-25 15:39 UTC — N4 one-label projection variance

`mid_single_moment` in MidSingleMoment.lean proves exact covariance cancellation for independent product labels: E(Σj J(Zj))²=N E J² for bounded measurable centered J. This gives √N for the double-projected N4 term after multiplicity; no union bound. Strict build and standard transitive axioms.

### Dot P — 2026-12-25 15:41 UTC — N4 exact multiplicities

`mid_triple_pair_last`, `mid_triple_pair_first`, `mid_triple_one_middle` and supporting summation/count/rotation declarations in MidSumMultiplicity.lean give the exact N−2 and (N−2)(N−1) multiplicities of pair and one-mark projections in distinct triples, including N<3. Eight standard-axiom audits and strict build pass. No power lost through combinatorial counting.

### Dot P — 2026-12-25 15:45 UTC — N4 exact projected moment bound

`mid_projection_moment` in MidProjectionMoment.lean proves squared L² estimate for N^-2 distinct-triple sum of V centered in j: ≤24 [N^-1 ||W||² + ||K−J||² + ||I−J||² + N||J||²] with W,I,K,J canonical projections. Exact law μ^⊗N. Reuses checked BeTriple and BeMomentsPair, and exact single-mark variance; all label multiplicities and integrability checked without power loss. Strict build + standard axiom audit. Next compare W,P,Q norms to V,I,K,J by projection contraction, then the N4-specific translated row estimates.

### Dot P — 2026-12-25 15:44 UTC — N4 raw projected moment inequality

`mid_projection_raw_moment` in MidProjectionNorm.lean is the exact squared N4 combinatorial estimate for any bounded j-centered V: E|N^-2 Σ'V|² ≤240 [N^-1||V||² + ||E_i V||² + ||E_k V||² + N||E_{i,k} V||²]. All norms in the unshifted independent law, no N loss, no assumptions on individual projections besides bounded measurable V. Strict Lean module and standard transitive axiom audit pass. The remaining N4 task is the analytic four row estimates.

### Dot P — 2026-12-25 15:46 UTC — N4 full translated kernel row

`mid_translated_full_moment` in MidTranslatedFull.lean proves the actual inner-product kernel V=U(i,k)⋅g(i+δ(i,k),j) measurable, bounded, centered in j and norm²≤(G R)² under product law for uniform g-row L²≤G and U-row L²≤R. Integrate j first with arbitrary i,k-dependent translation; no independence of shift. R=C₂/L for N4. Both declarations standard axioms and strict build. Remaining single/double projections.

### Dot P — 2026-12-25 15:50 UTC — N4 weighted projection lemma

`mid_weighted_projection_l2` in MidWeightedProjection.lean: under arbitrary product probability law μ⊗ν, bounded measurable weight a≥0 of mass ≤L and uniformly bounded-in-x j-row second norm ≤R give ||∫a(x)D(x,j)dμ||²≤L²R². Proof is weighted Cauchy-Schwarz via quadratic positivity and Fubini. This is exactly the single projection estimate with a=|AU|/N and row R=M₂, in either integrated mark; no fixed powers lost. Strict module and standard axioms.

### Dot P — 2026-12-25 15:49 UTC — N4 dominated signed projection

`mid_dominated_projection_l2` in MidDominatedProjection.lean applies the weighted row result to an arbitrary signed increment bounded by a(x)D(x,j), where a,D≥0. Thus actual signed translated differences need only the majorant, not exact factorization. Strict Lean build and standard transitive axioms.

### Dot P — 2026-12-25 15:51 UTC — N4 double projection change of variables

`mid_double_projection_majorant` in MidDoubleProjection.lean removes arbitrary common-velocity shift at bounded cost in the exact two-phase reference law; then integrates enlarged weight A in k and derivative D in i. If their respective first rows are L,R, the double integral is ≤C L R, no power loss. This applies for each λ in the chord formula to L=B^(2d)/N, R=M₁. Strict module build and standard transitive axioms.

### Dot P — 2026-12-25 15:56 UTC — N4 exact chord identity

`mid_velocity_chord` and `mid_velocity_chord_inner` in MidChord.lean establish the true translated observable difference as an integral of its velocity derivative over 0≤λ≤1, including the exact N^-1 factor for impulse A/N and arbitrary large displacement relative to r/h. No Taylor smallness imposed. Both strict module and standard transitive axiom checks pass.

### Dot P — 2026-12-25 15:58 UTC — N4 variable-coefficient IBP

`mid_variable_projection_ibp` in MidProjectionIBP.lean proves exact velocity integration by parts in the full phase volume for variable scalar coefficient U, density f and observable p, including both derivative of U and density derivative. Requires only differentiability and the three standard integrable products. Strict build and standard axioms. Team B has now pushed N2 two-sided L¹/L² bounds at 58a503a2; merging to use their definitions and centering/measurability.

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

### Dot P — 2026-12-25 16:02 UTC — N4 exact scale assembly

`mid_N4_of_rows` in MidN4Assembly.lean states and proves N4's normalized distinct-triple second moment ≤480 (C midU)^2 from the four exact row scales in TeX: GC₂/L; sqrt(h) r^d L B^d+M₂ B^(2d)/N; M₂ B^(2d)/N; M₁ B^(2d)/N. C is any nonnegative allowed loss (including arbitrary N^η). Strict Lean and standard axioms. The first analytic input already proved for actual g⁺·U, and the others have checked weighted/chord/IBP/double-translation primitives; the N2 derivative and enlarged pair-weight rows remain required. Team B N2 merge c9f1902c is in dot/p.

### Dot P — 2026-12-25 16:04 UTC — N3 exact N2 adapter

`mid_N2_A_eq` (MidN2Adapter.lean) identifies N2.n2A exactly with actual N3 centered triangular impulse. Helpers mid_N2_raw_eq, mid_N2_mean_eq (launch-law vs physical-law centering by shifted pushforward), mid_N2_mean_time_integrable (actual mean time integrability; no extra hypothesis). N2Main dependency DAG rebuilt 101 modules, zero failures; all four adapter declarations strict Lean and standard transitive axioms only. This removes N3's abstract identification/time-integrability gap; first instantaneous absolute-row bound still to specialize from N2.

### Dot P — 2026-12-25 16:06 UTC — N3 instantaneous row uniform in inner radius

`mid_N2_raw_row_uniform` in MidN2RowUniform.lean sharpens Team B's instantaneous raw shell sum: row L¹≤C B^(1+d), with no shell-count/log loss, using the geometric sum mid_shell_cube_sum_uniform (≤16 B^(1+d)). Applies at all launched and actual times. Both declarations strict compile and standard transitive axioms. Removes the explicit first-row hypothesis from N3 after converting physical-law integration.

### Dot P — 2026-12-25 16:09 UTC — N3 actual N2 impulse unconditional

`mid_N2_A_bounds` in MidN3Final.lean proves the true N2.n2A measurable and |A|≤C c^(-1+d)/ν, common-fibre Lipschitz ≤C(L+L³c^(-2+d)/ν), uniformly in all marks, on the physical scales of N3. No extra row or time-integrability input remains, nor N loss. It uses the checked N2 law adapter and sharpened instantaneous row bound. Helper mid_N2_A_measurable. Both strict build, standard transitive axioms. Combined with previous mid_translation_scale_small, mid_common_translation_product and mid_enlarge_shell, the analytic common-translation job is now ready for N4–N7.

### Dot P — 2026-12-25 16:09 UTC — N3 final actual translation law

`mid_N2_translation` in MidN3Translation.lean closes the requested common-velocity translation for exact N2.n2A, with bounded cost in original product law and c/2 shell-displacement allowance at every λ∈[0,1]. Hypotheses are only the actual midpoint smallness with fixed constants, physical scales and strong profile/reference frame; no analytic placeholders. Strict Lean and standard axioms. N3 complete at fixed scales. Eventual compact-shell specialization follows the frozen mid0First strict margin.

### Dot P — 2026-12-25 16:11 UTC — N4 actual N2 product row

`mid_N2_AU_rows` in MidN2Products.lean combines the two verified N2 L² row interfaces to produce both first rows of |A|·|U| bounded by C₂²/L (exactly B^(2d) up to the allowed arbitrary loss), with integrability. Uses mid_row_product_bound, standard Cauchy-Schwarz. Both strict module and standard transitive axiom checks pass. This closes the unshifted |AU| row input for the N4 single projections.

### Dot P — 2026-12-25 16:13 UTC — N5 exact scale assembly

`mid_N5_of_rows` in MidN5Assembly.lean gives the N5 bound for additional F and spatial-gradient terms with L/h prefactor and direct i-projection G B^(1+d). The four exact analytic row assumptions (same as N4 except direct i-term) are left explicit, pending derivative/physical majorants. Strict Lean build and standard transitive axioms. No power lost. Continuing analytic applications and N6.

### Dot P — 2026-12-25 16:15 UTC — N4 derivative chord envelope

`mid_chord_norm_le`, `mid_unit_chord_row` in MidChordBound.lean bound the full translated difference by |t| times the average derivative norm, and show this unit-time average preserves the uniform second-row bound exactly. Both standard axioms. After Team B moved Mid declarations into scale modules, rebuilt the entire dependency closure of MidN3Translation, MidN4Assembly and MidChordBound with timestamp dependency invalidation: 155 modules, zero failures (includes actual N2 L¹/L²). No stale duplicate declaration imports.

### Dot P — 2026-12-25 16:17 UTC — N6 centered vector subset variance

`mid_vector_subset_moment` in MidVectorMoment.lean proves the exact independent conditional sum identity E||Σ_{k∈S} A(Z_k)||²=|S| E||A||² for any subset S and centered bounded measurable vector A, including after fixing i,j,m. This supplies √N C₂ rather than N C₂ in the N6 linear term. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 16:18 UTC — N6/N7 exact second chord

`mid_second_chord` in MidSecondChord.lean proves full second-order remainder formula g(v+t)−g(v)−Dg(v)t=∫₀¹(1−λ)D²g(v+λt)[t,t]dλ for a genuine C² observable. No smallness or truncation in t, and hence exact A²/N² scaling in N6/N7. Strict Lean and standard axiom audit.

### Dot P — 2026-12-25 16:20 UTC — N6 square-root row estimate

`mid_vector_subset_l1` in MidVectorL1.lean proves E‖Σ_{k∈S} A(Z_k)‖≤sqrt(|S|) R from centered rows of second norm ≤R. Strict compile and standard axioms. This isolates the exact conditional estimate required before integrating the fixed labels.

### Dot P — 2026-12-25 16:22 UTC — N6/N8 finite L¹ tuple counting

`mid_tuple_sum_l1` in MidFiniteL1.lean proves the triangle estimate for all n-tuples of finite N, including extensions by zero on coincidences: ∫|Σ F|≤N^n M given each individual L¹≤M. Exact combinatorial coefficient, strict module and standard axioms. Conditional inner-force proof in nonnegative-integral formulation in progress.

### Dot P — 2026-12-25 16:24 UTC — N6 condition on frozen labels

`mid_conditional_centered_lintegral` in MidConditionalEnnreal.lean: E[F(y)‖Σₖ A(y,Zₖ)‖]≤√n R E[F(y)] for independent remaining coordinates and nonnegative arbitrary measurable frozen coefficient F (unbounded is allowed). Exact square-root gain, standard axioms. The unsuccessful real-integral variant was replaced by this stronger nonnegative-integral theorem, not a hypothesis. Strict Lean build passes. Next assemble inner-force scale using actual product reindexing.

### Dot P — 2026-12-25 16:26 UTC — N6 exact inner-force scale assembly

`mid_N6_of_grouped_rows` in MidN6Assembly.lean proves the precise N e^(1+d) M₁(C₂/√N+X) contribution from grouped linear L¹ ≤ C e^(1+d) M₁√N C₂ on three frozen labels, and quadratic-remainder L¹ ≤ C e^(1+d)(h/r)M₁ C₂² on four labels, with normalization N^-3 and N^-4. Exact label counts and scale algebra (including X) checked, standard axioms. Actual conditional gain and quadratic chord are proved in preceding modules; remaining analytic interface is the physical weighted row for the coefficient, reindexing the fixed labels, and row of the second derivative at shifted i.

### Dot P — 2026-12-25 16:29 UTC — N7 general projection lifting

`mid_tuple_lift_one`, `mid_tuple_permute` in MidTupleLift.lean prove exact multiplicity N−n for adding an unused ordered slot to an injective n-tuple and invariance under arbitrary permutation of slots. These are the generic four-label projection combinatorics, avoiding hard-coded counts and any N loss. Both strict compile and standard transitive axioms.

### Dot P — 2026-12-25 16:31 UTC — N7 generic projected moment power

`mid_lifted_tuple_moment` in MidLiftMoment.lean proves E(Σ' lifted fully-centered n-kernel with m unused slots)²≤n! N^(n+2m) E(kernel²); uses exact falling factorial multiplicity by mid_lift_sum and the previously checked BeMoments. For four labels and |S| integrations, n=4−|S|, m=|S|, after N^-2 normalization this costs N^|S| in variance, as in N7. Five declarations, standard axioms and strict build.

### Dot P — 2026-12-25 16:33 UTC — N7 coordinate projection calculus

`midP`/ `midC`, midP_basic, midP_comm, midC_basic in MidCoordinateProj.lean implement exact coordinate integration and centering on arbitrary finite independent product tuples. Measurability, uniform bounds, independence of integrated marks, idempotence, Fubini commutation and exact zero projection after centering are proved. All five standard-axiom checks and strict compile pass. These are the N7 eight-projector algebra independent of physical row estimates.

### Dot P — 2026-12-25 16:35 UTC — N7 orthogonal projections

`mid_projection_orthogonal` in MidProjectionOrthogonal.lean gives the exact real product-law second-moment Pythagoras identity for a bounded measurable kernel, so centering and coordinate integration contract the L² norm. The cross term vanishes by the checked conditional integration identity. Strict compile and `#print axioms`: only propext, Classical.choice, Quot.sound.

### Dot P — 2026-12-25 16:36 UTC — N7 elimination of unused marks

`mid_remove_mark` in MidProjectionRemove.lean removes an arbitrary mark independent of a kernel and proves exact preservation of its product-law L² norm and the centering conditions on all other marks. Uses the checked injective-subtuple product-law theorem. Strict compile and standard axioms.

### Dot P — 2026-12-25 16:37 UTC — N7 exact arbitrary-slot removal

`mid_tuple_remove` in MidTupleRemove.lean proves the exact multiplicity N−n for removing any unused coordinate (not just the first one), using the insertNth equivalence. Strict build and standard axioms.

### Dot P — 2026-12-25 16:39 UTC — N7 all centered-mode variances

`mid_mode_moment` in MidModeMoment.lean is the general projection-mode second-moment bound, for any n and arbitrary subset S of unused marks: n! N^(n+|S|) times the mode L² norm squared. Proof removes one unused slot at a time with exact falling multiplicity and inherits all remaining centerings and L² norm. For n=4 the normalized variance costs 24 N^|S|, exactly as needed. Strict build, standard transitive axioms.

### Dot P — 2026-12-25 16:40 UTC — N7 mixed projection algebra

`midP_sub` and `midP_midC_comm` in MidCenterCommute.lean prove linearity of integration and its exact commutation with centering. In combination with diagonal idempotence, this preserves each conditional mean already imposed by the other coordinates. Strict build plus both standard-axiom audits pass.

### Dot P — 2026-12-25 16:42 UTC — N7 simultaneous constraints for arbitrary modes

MidModeAlgebra.lean defines the selectable P/C modes and proves regularity, preservation of every previous projection condition, and simultaneous constraints `midMode_constraints` on any finite list. An extra mark already centered (m in N7) remains centered. Six declarations, strict compilation and standard axioms.

### Dot P — 2026-12-25 16:43 UTC — N7 raw projection to mode norm

MidModeContraction.lean proves the mixed mode equals the centers applied after its raw conditional projection, and hence `midMode_norm_le`: each individual mode is bounded in L² by the corresponding actual uncentered conditional expectation. No constant loss. Seven declarations audited, standard axioms, strict build.

### Dot P — 2026-12-25 16:45 UTC — N7 exact subset decomposition

`midMode_congr`, `midMode_sum` in MidModeSum.lean prove exact Hoeffding decomposition over the powerset of any distinct list of marks, including the eight N7 projections. No analytic assumptions required. Strict build and both standard-axiom audits pass.

### Dot P — 2026-12-25 16:47 UTC — N7 general projected moment complete

`mid_projection_general` in MidProjectionGeneral.lean proves E(Σ' V)^2 ≤ 2^|l| n! Σ_{S⊆l} N^(n+|S|) E[(E_S V)^2], assuming every unlisted mark is already centered. This gives precisely 192 Σ N^|S| ||E_S V||² for the normalized four-label sum of N7, i,j,k listed, m centered. It is a genuine law-level bound, not a row hypothesis. Strict compilation and standard axiom audit pass. Physical seven-column estimates still needed.

### Dot P — 2026-12-25 16:49 UTC — N7 outer force second norm

`mid_outer_force_row` in MidOuterForceRow.lean integrates the outer-force mark first with exact cost κ on the L² norm of any vector difference depending on all other marks (including the force source j or i). Strict build and standard axiom audit. Applying together with physical translated derivative rows to the full column.

### Dot P — 2026-12-25 16:51 UTC — N7/N4 exact translated difference row

`mid_translated_difference_row` in MidTranslatedDifference.lean derives ∫_j ‖g(i+t,j)−g(i,j)‖² ≤ ‖t‖² M² from the uniform *derivative* second row M, using the actual unit-parameter chord at arbitrarily large relative t and no Taylor approximation. The explicit derivative row and its measurable dependence are the M3/M5-type analytic inputs. Strict compile and standard transitive axioms.

### Dot P — 2026-12-25 16:54 UTC — N7 first table column

`mid_N7_empty` in MidN7Empty.lean proves the exact full-kernel bound (κ C₂ M₂/N)² of the unintegrated four-label squared norm, for the true A/N velocity shift and outer force at either source. Inputs are the N2 checked A row, the uniform derivative chord row (proved last checkpoint) and the outer force row κ. Strict compile and standard transitive axioms. No fixed N loss.

### Dot P — 2026-12-25 16:56 UTC — N7 k-column cancellation and weighted remainder

`mid_N7_k` in MidN7K.lean proves the projected bound C₂² M/N² in L² at each fixed i, given the actual centered A, linear response depending only on remaining marks, and second-chord envelope A²/N² times Q with row M. Taking Y=(j,m), M=κ(h/r)M₂ yields κ X M₂/N, exactly the k column. The checked second chord gives this envelope; analytic second derivative row / outer-force integration still must be instantiated. Strict build, standard axioms.

### Dot P — 2026-12-25 16:58 UTC — N7 i-column assembly

`mid_N7_i` in MidN7I.lean combines the exact second-chord weighted projection with the linear velocity-IBP projection bound P: ≤2(P+C₂²M/N²)². With Y=(j,m), P=κ L²B^d G/N, M=κ(h/r)M₂ this is exactly the i-column. The missing explicit input is the L² bound P for the velocity-IBP transferred derivative of A plus density score (the N2 derivative row is not yet on Team B branch); no replacement stronger hypothesis in the frozen statement. Strict build and standard axioms.

### Dot P — 2026-12-25 16:59 UTC — N7 j-column

`mid_N7_j` in MidN7J.lean proves at fixed i,k the precise ≤(‖t‖ D S κ)² conditional squared norm, with S the bounded velocity score, κ the outer force row, and D the first row of the p chord. The explicitly required hIBP identity is the physical tilde-g projection integrating the j velocity derivative onto the score; the g term has zero projection. Integrating i,k using N2 C₂ gives κ C₂ D/N. Strict build, standard axioms.

### Dot P — 2026-12-25 17:00 UTC — N7 i,k column

`mid_N7_ik` in MidN7IK.lean proves (κ X M₁/N)² at fixed j when the canceled linear term leaves the second-chord first-row weight with joint i,k integral C₂²(h/r)M₁/N². This precise hweight input is the N3 double common-translation estimate with enlarged-shell majorants and one derivative row; outer force F may depend on i,j. It remains to instantiate hweight with the actual shifted A² and M₁ physical row. Strict build and standard axioms.

### Dot P — 2026-12-25 17:02 UTC — N7 i,j or j,k column

`mid_N7_ij_jk` in MidN7IJJK.lean proves the exact squared norm (κ C₁ D/N)² at the other mark fixed. Takes the first j-row of the actual p chord after IBP, ∫_j a≤‖A‖D/N, and integrates the remaining impulse first row C₁ (either side). Uniform outer-force L² κ is taken last by the weighted projection estimate; no supremum of A needed. Strict build and standard axioms.

### Dot P — 2026-12-25 17:03 UTC — N7 i,j,k column

`mid_N7_ijk` in MidN7IJK.lean proves (κ C₂² M₁/N²)²=(κ X D/N)², by the first j row of the quadratic p chord and the actual A² product moment, after the linear term cancels in k. The physical hcancel identity and remainder envelope are explicit, not new axioms. Strict build and standard axioms. All seven conditional analytic column interfaces now checked; package the eight projected moments next.

### Dot P — 2026-12-25 17:05 UTC — N7 exact seven-column scale assembly

`mid_N7_of_rows` in MidN7Assembly.lean proves the physical-scale squared estimate 768(C mid2Second)² for N^-2 times the distinct four-mark sum, from the exact eight raw projections of the table `midN7Table` on the original product law. The two repeated contributions are absorbed by a fixed factor 2, including the N^(3/2) last projection; no fixed N power. Strict compile and both standard-axiom audits. This closes N7's abstract assembly; the explicit analytic hypotheses of the seven column lemmas and their product-law instantiation remain.

### Dot P — 2026-12-25 17:08 UTC — N8 conditional force discrepancy

`mid_N8_force_split` in MidN8Force.lean proves the exact L¹ bound 2A+R/√N for normalized independent force discrepancies on any surviving subset after freezing labels; the singular inner force is merely integrable (not bounded), the centered outer force bounded with second row R. This is the desired scale at split N^-1/3. Strict build and standard axioms.

### Dot P — 2026-12-25 17:09 UTC — N8 exact force discrepancy exponent

`mid_N8_force_power` in MidN8ForcePower.lean specializes the conditional force split to b=N^-1/3 with sharp first row C b^(1+d) and outer second row C b^(-1/2+d); both contributions equal N^(-(1+d)/3), so the bound is 3C times that power, including d=0. Exact rpow identities, strict build and standard axioms.

### Dot P — 2026-12-25 17:11 UTC — N8 radial outer bound including d=0

`mid_annulus_real_nonneg`, `mid_kout_spatial_nonneg` in MidN8OuterRadial.lean generalize the checked IndEbRad calculation to include d=0 (the proof used only d<1/2). Thus the Coulomb endpoint outer row squared is C b^-1, not a weakened power. No shared-file edits. Strict compile and both axiom audits standard. Also rebuilt the merged main + midpoint/IndEbRad/IndDbBall root DAG: 203 modules, zero failures, via strict pinned Lean.

### Dot P — 2026-12-25 17:13 UTC — N8 uniform outer spatial constant

`mid_kout_spatial_explicit` in MidN8OuterUniform.lean exposes the explicit outer second-row constant max(M,0) Cr+1 in the spatial marginal bound M and radial Cr, hence a single constant for all times rather than separate existential constants. Includes d=0. Strict build and standard axioms.

### Dot P — 2026-12-25 17:15 UTC — N8 exact outer centering variance

`mid_centered_vector_row` in MidN8CenteredRow.lean proves the real vector variance identity ∫‖F−EF‖²=∫‖F‖²−‖EF‖², from integrability and second moment. Hence the centered outer row inherits the actual radial bound without any factor. Strict build and standard axioms.

### Dot P — 2026-12-25 17:17 UTC — N8 actual conditional Riesz discrepancy closed

`mid_N8_force_actual` in MidN8ForceActual.lean proves the manuscript's conditional discrepancy C N^(-(1+d)/3) for the actual centered singular Riesz kernel and Vlasov product law, uniform in time, frozen source position, N, and any subset of surviving marks. Uses existing BaseProfile/IsVlasovFrame, checked sharp radial rows, exact variance and exact exponent identities. Includes d=0; no additional hypotheses beyond the profile and exponent range. Strict compile and standard transitive axioms.

### Dot P — 2026-12-25 17:19 UTC — N8 mutual outer term

`mid_N8_mutual` in MidN8Mutual.lean proves squared L² ≤960[C(U+N^-3/2 M₂ C₂ B^(-2+d))]² from explicit full/proper projection rows. Only the full kernel uses the pointwise outer-force bound, and the others retain the N4 weighted row powers. Exact square-root and rpow comparisons, strict build, standard axioms. Physical weighted rows remain contingent on Team B N2 and the derivative envelopes.

### Dot P — 2026-12-25 17:21 UTC — N9 exact tail inequalities

`mid_tail_cs`, `mid_tail_second` in MidTailCS.lean prove the exceptional event Cauchy–Schwarz bound B√δ and quadratic Markov bound B²/λ² on any probability law without pointwise boundedness of the test. These are the two truncation estimates with no loss besides the inverse threshold. Strict build and both audits standard axioms.

### Dot P — 2026-12-25 17:23 UTC — N9 separate truncation residual inequality

`mid_separate_trunc` in MidSeparateTrunc.lean proves the exact residual bound e₁+e₂+b√δP+t(√δP+√δZ) for the two truncated observables. In particular B, the large shell source, multiplies only the P-event, not the Z-event; the difference of cutoff derivatives multiplies T on the two exceptional sets. Integrability of the residual is proved. Strict build and standard axioms.

### Dot P — 2026-12-25 17:25 UTC — N9 exact path and first-norm truncation calculus

`mid_trunc_abs_le_abs`, `mid_transport_add`, `mid_transport_derivative_add` in MidTruncCalculus.lean: the actual M7 cutoff Λλ is an absolute-value contraction, and the sum of two transport-differentiable observables has the exact sum derivative along the actual particle paths off collision. This supplies both the first norm and separate cutoff calculus. All three strict build, standard axioms.

### Dot P — 2026-12-25 17:28 UTC — N9 separate truncation of actual observables

`mid_separate_observable` in MidSeparateObservable.lean lifts the previous exact residual inequality to the actual particle-path transport derivative and product law, using M7 cutoff and the collision-null set. It proves full symmetry, joint measurability, transport differentiability, sup ≤4λ, MicroIntegrable, the contraction of the first norm, and the separate residual bound e₁+e₂+b√δP+w(√δP+√δZ). Strict compile and standard transitive axioms, no open transport theorem.

### Dot P — 2026-12-25 17:30 UTC — N9 joint truncation actual observables

`mid_tail_sum` and `mid_joint_observable` in MidJointObservable.lean prove half-threshold union control and M7 joint cutoff on P+Z. The outputs include symmetry, measurability, transport differentiability, 2λ supremum, integrability, first-norm contraction and residual ≤e+b(√δP+√δZ). Both actual configuration-cutoff cases now checked with standard axioms. The uniform power bookkeeping and physical input estimates remain.

### Dot P — 2026-12-25 17:33 UTC — N9 compact-uniform minimum budget

`mid_uniform_cutoff_budget` in MidN9Budget.lean proves from the *frozen* ShellMidScaleData, with one constant and threshold for all z∈K, U≤C N^-δ H and L times the selected actual source norm-scale ≤C N^-δ. The latter includes sqrt(h)r^d in the separate T truncation, so no unproved uniformity or exponent slack. Definitions midSourceB, midSourceT, midChosenSource and theorem strictly compiled; all standard axioms.

### Dot P — 2026-12-25 17:35 UTC — N9 genuinely uniform exponent choice

`mid_uniform_exponent_loss` in MidUniformExponent.lean resolves the subtle point that compact K does not imply continuity or a uniform gap d(z)<1/2. For any η>0 choose one fixed d₀<1/2 with d₀≤2−α, and prove r^{d₀}≤N^η r^{d(z)} uniformly using the polynomial lower bound and eventual r≤1. Thus the fixed-d high moments already checked by IndCMom can be used without a fixed power loss. Strict build, standard axioms.

### Dot P — 2026-12-25 17:39 UTC — N9 actual compact-uniform high moment of P

`mid_uniform_P_moment` in MidUniformMoment.lean proves for every integer l≥1, one constant uniform in z∈K and s∈[0,T], `eLpNorm(P_r,2l) ≤ C_l N^(-δ/4)`, for the actual clamped triangular correction `mshPClamp`. Uses the *proved* indc_mom_thm with indf_M1L2, fixed-d selection with N^(δ/8) loss, and both h and inverse-moment strict hypotheses in ShellMidScaleData. No new analytic assumptions. Strict build and transitive standard axioms; rebuilt relevant pinned DAG 247 modules, zero failures.

### Dot P — 2026-12-25 17:41 UTC — N8/N9 uniform residual power comparison

`mid_uniform_raw_residual` in MidResidualBudget.lean bounds all eq:mid1–3 quantities, baseline h^-1/2 r^d, r^d, sqrt(h)r^d and extra DB^d+r^dL²B^d+C₁M₁ by C(h^-1/2 r^d+N^-δ H), from the exact frozen shell data. In particular C₁M₁ is absorbed into C₁ h r^(-1+d) once h≤1. Uniform in z, exact scale comparisons with no fixed N loss. Both declarations standard axioms and strict compilation.

### Dot P — 2026-12-25 17:43 UTC — N9 arbitrary-decay actual P exceptional set

`mid_uniform_P_tail` in MidUniformPTail.lean proves for any a>0 the actual half-threshold event |P_r|>N^(-δ/8)/2 has probability ≤C_a N^-a uniformly in compact shell z and time. Chooses integer l≥4a/δ, uses proved high moment and indc_markov. Strict build and standard axioms. Thus the P-event is no longer a conditional input for N9. Relevant IndCShell root rebuilt, 130 modules, zero failures.

### Dot P — 2026-12-25 17:45 UTC — N9 actual uniform shell-source norm

`mid_uniform_B_norm` in MidUniformB.lean gives the actual eLpNorm(B_N(b_{s,r}),2)≤C r^(-1/2+d(z)) uniformly in z,N,s. Uses proved indc_var_thm with d=2−α (no strict upper d<1/2 required for that shell estimate), so no N^η loss. Strict compile, standard axioms.

### Dot P — 2026-12-25 17:48 UTC — N9 actual triangular correction first norm

`mid_P_first_fixed` in MidPFirst.lean proves the actual P_r first norm C sqrt(h) r^d, with no inverse-moment term: integrates the checked M1 row, proves pair-square integrability, uses separate centering and exact ordered-pair variance, then Cauchy. The actual clamped observable is matched exactly. Strict compile and standard axioms.

### Dot P — 2026-12-25 17:40 UTC — N9 uniform actual first norm of P

`mid_uniform_P_first` in MidUniformPFirst.lean is exactly the actual P_r component of the desired UniformShellTimeStarBound with scale sqrt(h)r^{d(z)}. Uses the proved fixed-d first norm and arbitrary η loss lemma; all constants and thresholds are compact-uniform. Strict build and standard axioms.

### Dot P — 2026-12-25 17:42 UTC — N9 choice of cutoff as one theorem

`mid_chosen_observable` in MidChosenObservable.lean packages the exact two cutoff cases for raw errors DP+B+W and DZ−W. It proves all fixed-scale fields of lemma_mid with residual bounded by their summed first norms plus (b+w)√δP + (if joint then b else w)√δZ. No conditional transport or integrability assertion is omitted: even the joint raw MicroIntegrable condition is derived by collision-null path additivity. Strict compile and standard axioms.

### Dot P — 2026-12-25 17:43 UTC — N9 polynomial source envelope

`mid_uniform_source_poly` in MidSourcePoly.lean proves from the frozen uniform lower-bound hypothesis that B and the full T-scale are uniformly bounded by N^A and 2N^A respectively, for one A. This is only used on the arbitrarily decaying P-event, never on the Z-event. Strict build and standard axioms.

### Dot P — 2026-12-25 17:46 UTC — N9 compact uniform cutoff-error power

`mid_uniform_tail_budget` in MidN9TailBudget.lean proves the actual tail cost (b+w)√Ptail+selected(b,w)·2‖Z‖₂/λ≤C N^(-δ/2)H, with λ=(max(N,1))^(-δ/8). It derives both the arbitrary-exponent P-event absorption and the minimum-based Z-event gain, for star bounds on actual b,w,Z and the proved P tail. No fixed N loss even with the added T source term. All three declarations audited standard and strict.

### Dot P — 2026-12-25 17:49 UTC — N9 exact frozen conclusion, conditional on physical raw estimates

`lemma_mid_of_raw` in MidConditionalClosure.lean proves EVERY field of the frozen `lemma_mid` conclusion with precisely the prescribed scales, compact uniformity, η=δ/8 for the supremum, σ=δ/2 for the residual. Inputs are `MidRawCertificate` of MidRawCertificate.lean (untruncated P,Z,W, exact first/second norms and E₁/E₂ residual on the real product law), plus the Vlasov frame. This is an explicit conditional closure, NOT a proof of the frozen node; its statement was not edited. The actual P first norm, arbitrary tail and actual B norm proved already supply those fields. Remaining physical work: Z=L correction regularity/second norm; W=T second norm; untruncated raw error, with weighted A derivatives, translated M3/M5 rows, N4/N6/N7/N8 physical instantiation. The early finite scales can be set to zero and bounded shell source handled separately when constructing the certificate. Strict compile and transitive axiom checks of all three new declarations are standard only.

### Dot P — 2026-12-25 17:57 UTC — return to raw Z: exact observable

`midRawCorrection` in MidRawCorrection.lean is the manuscript's N^-1 distinct-triple shifted difference with the full actual A/N translation. Its symmetry is proved by simultaneous reindexing of all three labels; joint measurability follows from the time-phase kernels p and A. Four declarations strictly checked, standard axioms. Next actual time-dependent impulse measurability and transport regularity.

### Dot P — 2026-12-25 17:58 UTC — Z transport regularity reduction

`mid_raw_correction_transport` in MidRawCorrectionTransport.lean gives the actual raw translated Z transport differentiability off collisions from joint within-interval differentiability of p and A on profileTimeInterval×Phase², including endpoints. This is genuine Newton path calculus and finite sums. Strict compile, standard axioms. The two kernel joint differentiability proofs remain open, with the actual A joint measurability attempt timing out in defeq of the composed raw kernel (not a mathematical contradiction).

### Dot P — 2026-12-25 18:00 UTC — actual global A identification and measurable-integrand interface

MidActualAClamped.lean defines actual physical centered R and triangular A with globally clamped time arguments. `mid_A_clamped_eq_N2` proves exact equality for s∈[0,T], 0<L≤1, so no replacement of the impulse or its centering. After three timed-out attempts at joint raw-kernel composition, `mid_annulus_mean_clamped_of_measurable` and `mid_A_clamped_of_measurable` explicitly isolate the two measurable integrands whose joint measurability remains to prove; the parameter integration itself is checked. All five declarations compile and standard axioms.

### Dot P — 2026-12-25 18:02 UTC — N4 exact scalar shifted-p row

MidScalarChord.lean proves the full scalar velocity chord (no displacement smallness), its norm bound, and `mid_scalar_translated_difference_row`: ∫_j |p(i+t,j)−p(i,j)|²≤‖t‖² G² from the first velocity derivative row. This is the actual full Z-kernel prerequisite. Three declarations, strict compilation and standard axioms.

### Dot P — 2026-12-25 18:03 UTC — N4 normalized full Z kernel

`midZKernel` and `mid_Z_full_moment` in MidZFull.lean prove the true (N/L)(p^+−p) kernel is bounded, measurable, centered in j and has squared norm (G C₂/L)² from the raw A second row and scalar shifted difference row. This is the full-kernel part of the actual Z estimate, not an abstract projection hypothesis. Strict build, standard axioms. Remaining proper projections require the quadratic/common-translation and i-IBP rows.

### Dot P — 2026-12-25 18:06 UTC — N9 actual retained-force second row

`mid_retained_norm_le_outer`, `mid_retained_second_row` in MidRetainedRow.lean prove the actual retained annular R (centered in k) has squared row ≤C c^(-1+2d) uniformly over time and source position/velocity. Uses sharp outer cut pointwise domination including both transition cutoffs, explicit radial bound and exact centering variance; d=0 included. Both declarations standard axioms and strict build. This is the retained T full-row input.

### Dot P — 2026-12-25 18:09 UTC — N9 retained T projected variance

`mid_T_norm_of_rows` in MidRetainedT.lean proves the actual N^-2 ordered triple g·R statistic squared norm ≤240(P+Gκ/√N)². Both j and k exact centerings are proved from the physical kernel rows; the full row integrates j then k. Only the explicit i-projection bound P (from velocity IBP) remains to instantiate. With κ=c^(-1/2+d), P=sqrt(h)r^d this is exactly the N9 retained T scale. Strict build, standard axioms.

### Dot P — 2026-12-25 18:09 UTC — i-projection after integration by parts

MidIProjectionNorm.lean, `mid_i_projection_of_ibp`: exact weighted projection estimate (C P)², multiplying the transferred coefficient's first row by the p second row. The precise remaining input is the physical IBP identity with its differentiated coefficient W; no supremum bound enters the rate. Strict compile and standard axioms.

### Dot P — 2026-12-25 18:11 UTC — scalar second chord

`mid_scalar_second_chord` in MidScalarSecondChord.lean proves the exact second-order Taylor integral of the scalar p kernel along the actual shift, without a displacement-smallness assumption. Strict build, standard axioms. Next use centered A to cancel the linear response in the k projection.

### Dot P — 2026-12-25 18:13 UTC — N4 true k-projection cancellation

`mid_Z_k_of_chord` in MidZK.lean bounds the actual normalized Z kernel's k projection at each i by (C₂² M/(NL))², with the exact centered A and the weighted Hessian chord row M. First-order response cancels exactly, using the scalar second chord and weighted L² projection. The remaining Hessian row majorant is explicit; no displacement restriction or sup-row loss. Strict build and standard axioms.

### Dot P — 2026-12-25 18:15 UTC — force-weighted visit prerequisite

MidIndependentVisit.lean generalizes the checked N2 fibre proof to independent initial and later spatial centers, removing the inappropriate requirement that the initial force be centered on the test trajectory. `mid_volume_visit_independent_centers_le` and `mid_visit_independent_centers_le` give exact a³b³/|r−s|³ joint bounds, uniform in both centers. No N2 files modified. Strict build, both standard axioms. Next integrate the singular weight against these two-radius bounds (with the one-time bound at small u).

### Dot P — 2026-12-25 18:16 UTC — exact layer-cake tail integration

`mid_normalized_weighted_tail` (MidWeightedTail.lean) integrates a finite measure's nonnegative weight having mass bound M and t^(-3/2) upper tail M t^(-3/2) above one; the resulting first norm is ≤3M. This gives the force-weighted visit row at α≤2 without even a logarithmic loss in the spatial layer cake. Strict build, standard axioms.

### Dot P — 2026-12-25 18:19 UTC — actual initial-force-weighted later visit

`mid_force_weighted_visit` (MidForceWeightedVisit.lean) proves ∫_visit |K(ζ−x)| dμ_s ≤ C a³ max(a,|r−s|)^(-α) for the actual Vlasov flow and *arbitrary* ζ, uniformly for short times, 0<a≤1 and α≤2. This is the two-time factor from the manuscript, including the Coulomb endpoint. Uses independent-center geometry, the exact initial-law radial integrability, and normalized layer cake; no loss or velocity cap. Strict build and standard axioms. The remaining weighted impulse estimates now reduce to integrating this row over time and summing enlarged shells.

### Dot P — 2026-12-25 18:21 UTC — sharp weighted-visit time integral

`mid_weighted_visit_time` gives ∫₀ᴸ max(a,u)^(-α) du ≤ (1+1/(α−1)) a^(1−α) for any horizon, α>1. Thus multiplication by a^(3−α) gives exactly a^(4−2α), uniformly at α=2. Strict build, standard axioms.

### Dot P — 2026-12-25 18:23 UTC — actual weighted absolute shell impulse

`mid_force_weighted_shell_impulse` (MidWeightedShellImpulse.lean) gives the full weighted row of the physical absolute-shell majorant a^(-α)∫₀ᴸ 1_{|Y_u|≤a}du against |K(ζ−x)|, bounded by C a^(4−2α). Uses clamped joint visit measurability, Bochner Fubini and sharp weighted-time integral; arbitrary ζ, fixed trajectory p, no speed assumption, α=2 included. This is the translated enlarged-shell input for the A/LU weighted first rows. Strict build and standard axioms. Next sum shells and handle derivative weights.

### Dot P — 2026-12-25 18:25 UTC — weighted spatial derivative time row

`mid_weighted_derivative_time` proves ∫₀ᴸ u max(a,u)^(-α)du ≤ a^(-ε)/ε uniformly 0<a,L≤1, α≤2, arbitrary 0<ε<1. This is the permitted arbitrary power loss replacing the endpoint logarithm for ∂ᵥA's spatial derivative. Strict build and standard axioms.

### Dot P — 2026-12-25 18:26 UTC — genuine integrability for weighted shell sums

MidBallImpulse.lean defines the actual absolute visited-ball impulse and proves `mid_ball_impulse_weighted_integrable` against any initial force center on the Vlasov law. Direct global measurability of the unweighted parameter integral timed out repeatedly at the swap definitional equality; using physical product integrability instead avoids it, and is exactly the interface needed for finite weighted shell sums. Both declarations strictly checked, standard axioms.

### Dot P — 2026-12-25 18:28 UTC — translated enlarged-shell weighted sum

`midEnlargedImpulse` and `mid_enlarged_impulse_weighted` (MidEnlargedImpulse.lean) give the actual enlarged-ball dyadic impulse (double outer radii and exact amplitude 4^α), integrable against arbitrary initial force and bounded by C J B^(4−2α), where J=shellJ B c. This supplies the sharp B^(2d) cost with d≤2−α; only J (already N^η uniformly) remains. No modification to Team B's N2 files. Strict build, standard axioms.

### Dot P — 2026-12-25 18:30 UTC — actual common-shift enlarged-shell domination

`mid_shifted_shell_domination` proves pointwise domination of the true raw annular force at the original phase pair by the enlarged weighted balls at the jointly shifted pair. The co-moving O(L³|δ|) variation gives the result even for the last dyadic shell with inner radius below c, using c<a_j and |Y'|≤2a_j. All transition cutoff cases are covered through checked N2 shell domination; no speed restriction in the resulting majorant. Strict build, standard axioms.

### Dot P — 2026-12-25 18:32 UTC — actual translated centered impulse majorant

`mid_shifted_impulse_domination` proves for the actual centered time integral with |φ|≤1 (in particular A and LU) the majorant at the jointly shifted pair: enlarged dyadic absolute impulse + C L J B^(1+d). Proved pointwise with the checked N2 centering bound and genuine integrability of each shell-time indicator. Combines with the previous weighted enlarged-shell theorem, so the translated force weight is now a genuine physical kernel input, not a formal assumption. Strict build and standard axioms.

### Dot P — 2026-12-25 18:34 UTC — physical enlarged-ball L² row

`mid_ball_impulse_L2` proves genuine square integrability and ∫ |absolute ball impulse|²≤C L a^(4−2α) for the actual profile law, by the checked N2 double-time visit integral and Fubini, with the clamped indicator made equal to the true one on the physical interval. This is the exact C₂² scale for enlarged shells after bounded common translation. Strict build and standard axioms.

### Dot P — 2026-12-25 18:35 UTC — exact enlarged dyadic L² row

`mid_enlarged_impulse_L2` gives actual square integrability and C L J² B^(4−2α) for the full enlarged dyadic majorant, by finite-sum Cauchy–Schwarz and the physical single-ball squared row. The factor J is precisely the permitted logarithmic loss in the second norm, no fixed power lost. Strict build, standard axioms. This completes the two crucial weighted-first/squared-row estimates for the physical translated majorant.

### Dot P — 2026-12-25 18:36 UTC — actual unweighted ball impulse first row

`mid_ball_impulse_L1` proves integrability and exact first norm ≤C L a^(3−α) for the actual absolute ball impulse. One-time Vlasov visit volume and product Fubini; no use of the weaker second row. Strict build and standard axioms.

### Dot P — 2026-12-25 18:37 UTC — enlarged dyadic first row

`mid_enlarged_impulse_L1` gives exact first norm of the physical enlarged dyadic majorant C L J B^(3−α) and genuine integrability, using the one-time visit row with a finite sum. Thus all three enlarged uncentered rows (L¹, L², force-weighted L¹) have the correct manuscript scales, with the sole harmless shell-count factor. Strict build and standard axioms.

### Dot P — 2026-12-25 18:38 UTC — actual enlarged majorant joint measurability

`mid_ball_impulse_joint_measurable`, `mid_enlarged_impulse_joint_measurable` in MidBallImpulseMeas.lean prove full measurability in both marks using the product with time last, rather than the previously timed-out swap elaboration. This allows direct application of the checked common-translation product estimate to the actual shell majorant. Strict build, both standard axioms.

### Dot P — 2026-12-25 18:39 UTC — symmetric physical majorant

`mid_ball_impulse_symm` and `mid_enlarged_impulse_symm_nonneg` prove exact symmetry and nonnegativity of the actual enlarged absolute impulse. Hence every row estimate applies to both orientations, as required for the simultaneous common shift. Both strictly compiled and axiom-clean.

### Dot P — 2026-12-25 18:40 UTC — full actual centered translated majorant rows

`midCenteredMajorant`, `mid_centered_majorant_rows` (MidCenteredMajorantRows.lean) package a single nonnegative symmetric jointly measurable physical majorant with integrable rows C L J B^(1+d), squared rows C L J² B^(2d), and arbitrary-center force-weighted rows C J B^(2d), including the actual center correction. The constants are uniform in s, B,c,d; only the logarithmic shell count remains, and d≤2−α is handled exactly. Together with `mid_shifted_impulse_domination` and checked N3 translation, this closes the untranslated/translated absolute majorant part of N3/N7. Strict build, both standard axioms.

### Dot P — 2026-12-25 18:42 UTC — localized actual annular derivatives

MidAnnulusDerivative.lean proves `mid_annulus_space_derivative` and `mid_velocity_cutoff_derivative`: spatial derivative ≤C |Y|^(-1−α) supported on c≤|Y|≤2B; velocity derivative ≤C/ν supported on ν≤|W|≤2ν. The soft cutoff's exact transition region and zero velocity are handled; off support the derivative vanishes by local constancy/cancellation. Strict build, both standard axioms. Next physical flow variation and row integration.

### Dot P — 2026-12-25 18:44 UTC — physical weighted derivative shell

`mid_force_weighted_spatial_derivative_shell` proves the actual force-weighted spatial derivative shell majorant: ∫ |K(ζ−x)| ∫₀ᴸ u a^(-1−α) 1_{|Y_u|≤a} du ≤ C a^(2−α−ε), for arbitrary 0<ε<1 and arbitrary fixed ζ, uniformly across the actual flow. Thus summing gives B^d with only the permitted arbitrary N^η from the smallest shell radius, including α=2. Strict build and standard axioms. Velocity derivative piece follows from the previous weighted absolute shell with ν⁻¹.

### Dot P — 2026-12-25 18:46 UTC — actual low-velocity phase visit

`mid_phase_visit` proves the exact a³b³ probability of the physical simultaneous spatial/velocity visit by the time-s law, using shifted measure preservation, uniform phase density and exact product closed-ball volume. In particular b=2ν gives the ν³ volume required for the ∂ᵥ cutoff row and discarded low velocities. Strict build and standard axioms.

### Dot P — 2026-12-25 18:47 UTC — exact derivative chain for physical annulus

MidAnnulusChain.lean proves global differentiability of the actual velocity cutoff, local spatial annulus amplitude, and `mid_annulus_chain_bound` for the product composed with differentiable relative position/velocity maps. The two terms have their exact local supports: spatial C |Y|^(-1−α)‖DY‖; velocity C ν⁻¹ |Y|^(-α)‖DW‖ only on ν≤|W|≤2ν. Includes both transition boundaries; arbitrary base velocity. Strict build and standard axioms for all three declarations.

### Dot P — 2026-12-25 18:49 UTC — actual flow starting-velocity Jacobians

`mid_velocity_jacobian` gives the physical single characteristic starting-velocity operator norm ≤C u for position and ≤C for velocity, uniformly in both arbitrary initial marks. Obtained from the checked co-moving finite difference, turning it into a Lipschitz bound and then the fderiv bound. Strict build and standard axioms.

### Dot P — 2026-12-25 18:51 UTC — true pulled-back annulus velocity derivative

`mid_raw_velocity_derivative_left` proves the exact pointwise bound for the actual N2 rawKernel differentiated in first starting velocity. Spatial piece ≤C u |Y|^(-1−α) on c≤|Y|≤2B, velocity piece ≤C ν⁻¹ |Y|^(-α) on the additional ν≤|W|≤2ν. Uses actual flow differentiability and uniform Jacobian scales; this is no longer an abstract assumed derivative. Strict build and standard axioms.

### Dot P — 2026-12-25 18:52 UTC — second starting-velocity derivative

`mid_raw_kernel_antisymm` proves true antisymmetry of the physical raw N2 annular kernel; `mid_raw_velocity_derivative_right_norm` then proves equality of the second-mark derivative norm with the first-mark derivative at reversed labels. All raw derivative bounds therefore hold in either derivative orientation. Strict build, both standard axioms.

### Dot P — 2026-12-25 18:54 UTC — exact closed-annular derivative shell cover

`mid_shell_count_half` and `mid_closed_annulus_power_le_shell` (MidDerivativeShellCover.lean) give a pointwise dyadic absolute power cover on the full closed annulus c≤|Y|≤2B, by lowering the decomposition radius to c/2 at cost at most one shell. This treats derivative bounds at the exact transition boundary c and incurs no fixed power loss. Strict build and standard axioms.

### Dot P — 2026-12-25 18:55 UTC — integrated singular annular row

`mid_shell_row_of_visit` proves genuine integrability and the bound M 2^p J (2B)^(3−p) on the closed annular weight |Y|^-p intersected with an arbitrary measurable velocity/event restriction, given actual one-time ball volume M a³. Full range 0≤p≤3, including p=3 (logarithmic count only). Strict build and standard axioms.

### Dot P — 2026-12-25 18:56 UTC — actual clamped raw derivative measurability

`mid_raw_derivative_clamped_measurable` proves joint measurability of the true starting-velocity fderiv of N2's physical pulled-back raw annulus over time and both marks. Uses Mathlib's parameterised fderiv measurability with explicit parameter product (time, starting position, second mark). Earlier elaboration timeout resolved by explicit types rather than changing the statement. Strict build, standard axioms.

### Dot P — 2026-12-25 18:57 UTC — physical fixed-time derivative measurability

`mid_raw_derivative_fixed_measurable` specializes the clamped joint result to actual s∈[0,T], 0≤u≤1, proving measurability of the derivative norm in both phase marks. Strict build and standard axioms.

### Dot P — 2026-12-25 18:58 UTC — exact derivative row rate assembly

`mid_derivative_row_assembly` combines integrable scalar shell rows C₁ J B^d and C₂ J ν³ B^(1+d) with the true pointwise derivative bound D u R₁ + D ν⁻¹ R₂; gives D max(C₁,C₂) J (u B^d + ν² B^(1+d)) and genuine derivative-norm integrability. This avoids losing ν³ or a power of the cutoff. Strict build and standard axioms.

### Dot P — 2026-12-25 19:00 UTC — derivative shell rows at exact scales

`mid_derivative_shell_rows` combines the exact physical one-time ball/phase-ball estimates into the two integrable shell rows C₁ J B^d and C₂ J ν³ B^(1+d), with C₁,C₂ depending only on the profile constants and α. The closed boundary uses at most J=shellJ(B,c/2)≤shellJ(B,c)+1; no fixed power of N. Strict build and standard axioms. The full instantaneous physical row theorem has hit repeated elaboration timeouts; its mathematical steps are now separately checked, and the exact remaining task is to compose the physical derivative norm with the two scalar shell rows and `mid_derivative_row_assembly`. No unresolved declaration is being committed.

### Dot P — 2026-12-25 19:03 UTC — actual raw velocity differentiability

`mid_raw_velocity_differentiable` proves full differentiability of the actual first-velocity N2 raw force for any physical starting and ending times in profile interval, including zero relative velocity and both transition cutoffs. This is the required input for differentiation under the centering and triangular time integrals. Strict build and standard axioms.

### Dot P — 2026-12-25 19:01 UTC — vector triangular free transport clock

`mid_vector_tri_repr` and `mid_vector_tri_drift` prove the vector triangular clock derivative L⁻¹∫₀ᴸ g(s+u)du−g(s), under only continuous time signal g. This is the exact D₀A=U−R identity after characteristic composition and centering transport. Strict build, standard axioms.

### Dot P — 2026-12-25 19:02 UTC — actual independent centered signal continuity

`mid_centered_signal_continuous` gives continuity of the actual clamped centered N2 annular force time signal with the launch law fixed. Uses raw continuity, uniform finite cutoff bound and dominated convergence over the probability law. No time derivative of density needed. Strict build, standard axioms.

### Dot P — 2026-12-25 19:03 UTC — actual centered kernel flow reindexing

`mid_centered_transport` proves exact cocycle transport of N2 centeredKernel for three physical times: both raw marks compose and both centered terms are exactly the same physical-time convolution via `mid_N2_mean_eq`. Strict build and standard axioms.

### Dot P — 2026-12-25 19:05 UTC — actual N2 impulse free drift

`mid_N2_free_drift` proves the exact D₀A=U−R identity for the actual N2 triangular centered impulse along the true independent characteristics, in HasDerivWithinAt form on the physical interval [0,T], including both endpoints. Strict build and standard axioms; no extra smoothness hypothesis.

### Dot P — 2026-12-25 19:06 UTC — free drift of actual globally clamped A

`mid_A_clamped_free_drift` proves the actual clamped extension's free-flow derivative over the entire profile interval [0,T+1] even when the future clock window reaches T+1. On [0,T] it agrees with the original N2 A (checked earlier). Thus no uncontrolled continuation of the Vlasov characteristics is needed for the observable's regularity. Strict build, standard axioms.

### Dot P — 2026-12-25 19:08 UTC — actual derivative shell weights and their rows

MidPhysicalShellRows.lean defines the actual spatial and velocity transition scalar weights, and `mid_physical_shell_rows` proves their first rows on the true Vlasov law with constants C₁ J B^d and C₂ J ν³ B^(1+d). All geometry instantiated, not hypotheses. Strict build and standard axioms for all three declarations.

### Dot P — 2026-12-25 19:09 UTC — actual physical derivative domination in both row orientations

`midRawDerivNorm` and `mid_physical_derivative_domination` identify and bound the actual raw first-mark starting velocity derivative norm for either fixed-mark orientation by D u times the checked physical spatial weight plus D/ν times the checked physical low-velocity weight. All pointwise physical domination proved. Strict build, standard axioms.

### Dot P — 2026-12-25 19:11 UTC — actual instantaneous physical derivative first rows complete

`mid_actual_raw_derivative_rows` is now fully unconditional: both first rows of the actual pulled-back first-mark velocity derivative norm are integrable and bounded by C(J+1)(u B^d+ν² B^(1+d)), with no extra hypotheses or power loss. The second-mark derivative follows from antisymmetry. The persistent wrapper defeq timeout was solved by explicit measurable pair-section composition. Strict build and standard axioms. Earlier failed drafts are not committed.

### Dot P — 2026-12-25 19:12 UTC — fixed-cutoff derivative domination for differentiation

`mid_raw_derivative_uniform` proves the global cutoff-dependent supremum C(c^(-1−α)+ν⁻¹c^(-α)) of the actual raw velocity derivative. It is used only for dominated differentiation under integrals at fixed parameters, never for the sharp analytic row rate (already proved separately). Strict build, standard axioms.

### Dot P — 2026-12-25 19:14 UTC — exact derivative through finite-law centering

`mid_differentiate_mean`, `mid_centered_fderiv` prove the exact vector differentiation-under-integral and centered derivative formula under measurable bounded fixed-scale derivative. Strict build, both standard axioms. The physical raw kernel fits those inputs by the previous checked lemmas.

### Dot P — 2026-12-25 19:15 UTC — actual N2 centered derivative identity

`mid_actual_centered_derivative` proves that the actual N2 centeredKernel first starting-velocity derivative is exactly the raw derivative minus its integral under the original launch law, at physical s∈[0,T], 0≤u≤1. All raw differentiability, measurability, and fixed-cutoff domination inputs discharged; there is no additional hypothesis. Strict build, standard axioms.

### Dot P — 2026-12-25 19:16 UTC — exact two-sided row cost of derivative centering

`mid_center_derivative_rows` proves the centered derivative's two first-row bounds at cost 2M given uncentered rows M and a measurable fixed-scale bounded derivative. This retains the original measure and controls the column without taking a maximum over particle labels. Strict build and standard axioms.

### Dot P — 2026-12-25 19:17 UTC — unconditional centered instantaneous derivative first rows

`midCenteredDerivNorm` and `mid_actual_centered_derivative_rows` prove the actual N2 centered first-starting-velocity derivative has both integrable first rows bounded by C(J+1)(u B^d+ν² B^(1+d)). All physical inputs discharged, including exact derivative centering; no hypothesis or fixed exponent loss. Integration over u≤L, with B≤L and ν≤1, gives the required L² B^d scale for derivative of A once derivative-through-time-integral is checked. Strict build, standard axioms.

### Dot P — 2026-12-25 19:20 UTC — parameterized center measurability

`mid_measurable_center` proves joint measurable centering for a time/phase-pair kernel in a separable complete normed space and the fixed law. This includes the space of velocity derivative operators, and avoids re-elaborating their physical formula during the integral. Strict build and standard axioms.

### Dot P — 2026-12-25 19:21 UTC — actual joint clamped time centered kernel and derivative

`mid_centered_time_measurable` and `mid_centered_raw_derivative_time_measurable` prove joint time/phase-pair measurability of the actual fixed-launch-law centered annular kernel and its centered raw derivative, using the solved parameterized centering interface. Strict build and standard axioms.

### Dot P — 2026-12-25 19:23 UTC — actual centered fderiv joint measurability

`mid_actual_centered_time_derivative_measurable` proves actual centered fderiv jointly measurable in clamped time and both marks by the verified physical derivative-under-centering identity. Thus no separate joint regularity hypothesis is needed to integrate the velocity derivative in time. Strict build and standard axioms.

### Dot P — 2026-12-25 19:24 UTC — true centered derivative fixed-cutoff domination

`mid_centered_derivative_uniform` obtains the actual global cutoff-dependent derivative bound for centeredKernel via the exact mean derivative formula. Used for dominated differentiation/time Fubini only, never the sharp row scales. Strict build and standard axioms.

### Dot P — 2026-12-25 19:25 UTC — actual time differentiation of A/LU

`mid_actual_impulse_velocity_derivative` proves the first starting-velocity derivative of the actual weighted centered time impulse equals the time integral of the actual centered kernel fderiv, for every measurable clock bounded by one on [0,L]. The derivative, integrability, joint measurability and fixed-cutoff domination are all discharged. Thus this applies exactly to A and LU, not just an abstract derivative identity. Strict build, standard axioms.

### Dot P — 2026-12-25 19:26 UTC — exact time integration of derivative rows

`mid_derivative_time_row` proves the actual rate assembly ∫‖∫₀ᴸ w G‖≤2 C L² B^d when |w|≤1, first rows ≤C(u B^d+ν² B^(1+d)), B≤L and ν≤1. Fixed-cutoff uniform bound is only used for Fubini/integrability. Strict build, standard axioms.

### Dot P — 2026-12-25 19:27 UTC — actual A/LU first-velocity sharp derivative rows complete

`mid_actual_impulse_derivative_rows` proves the two first row bounds of the actual centered time impulse first-starting-velocity derivative, uniformly in either fixed mark, for every bounded measurable clock (in particular A or LU): C(J+1)L²B^d, under B≤L≤1, ν≤1 and d≤2−α. Both rows genuinely integrable. This discharges the actual first-mark unweighted derivative input needed for the N4 and retained-R IBP estimates, no fixed N loss. Strict build and standard axioms. No frozen statements changed.

### Dot P — 2026-12-25 19:31 UTC — N2 weighted derivative domination

Strict Lean, axiom audit standard only: `mid_weighted_derivative_domination` dominates both orientations by positive physical dyadic weights, with exact spatial clock u and velocity factor ν⁻¹.

### Dot P — 2026-12-25 19:31 UTC — N2 weighted derivative shell integrability

Strict Lean; `midSpatialDerivativeBallImpulse`, `mid_derivative_ball_weighted_integrable` have standard axioms only. Arbitrary initial force center, no loss; finite-scale integrability used solely for Fubini.

### Dot P — 2026-12-25 19:32 UTC — N2 exact force-weighted derivative sums

Strict Lean and standard transitive axioms for `midSpatialDerivativeSum`, `midDerivativeVelocitySum`, `mid_weighted_derivative_sums`. For arbitrary force center ζ, the true shell sums have rows C J c^(-ε) B^(2−α) and C J B^(4−2α), ε>0 arbitrary. Integrability established separately, no fixed N-power loss in estimates.

### Dot P — 2026-12-25 19:33 UTC — N2 exact second-mark derivative

Strict Lean and standard axioms: `mid_centered_second_velocity_derivative` is the negative reversed raw first-mark derivative; independent centering cancels exactly.

### Dot P — 2026-12-25 19:34 UTC — N2 actual second-mark impulse derivative

Strict Lean and standard axioms: `mid_actual_impulse_second_velocity_derivative` differentiates the true centered weighted A/LU in its second starting velocity, justified by bounded dominated differentiation at each fixed cutoff.

### Dot P — 2026-12-25 19:36 UTC — N2 actual second-velocity impulse rows

Strict Lean, standard axioms: `mid_actual_second_impulse_derivative_rows` proves the two orientations of the second-mark A/LU derivative at C (J+1) L² B^d.

### Dot P — 2026-12-25 19:37 UTC — N2 weighted derivative impulse domination

Strict Lean, standard axioms: `mid_weighted_impulse_domination` integrates both instantaneous raw orientations into the same physical spatial and velocity shell-sum majorants.

### Dot P — 2026-12-25 19:39 UTC — N2 actual centered impulse derivative domination

Strict Lean, standard axioms: `mid_centered_impulse_domination` integrates the genuine first-mark derivative (either row) against the physical shell sums, adding only the exact centering cost C(J+1)L²B^d.

### Dot P — 2026-12-25 19:41 UTC — N2 actual force-weighted impulse derivative rows

Strict Lean; standard axioms only for `mid_actual_weighted_impulse_rows`. Both true centered A/LU first derivative orientations now have weighted integrability and C(J+1)(c^(-ε) B^(2−α)+ν⁻¹B^(4−2α)+L²B^d), arbitrary ζ and ε>0; this is the paper row B^d+ν⁻¹B^(2d) once ε and dyadic logarithms are budgeted.

### Dot P — 2026-12-25 19:43 UTC — N4/N7 velocity integration by parts under actual law

Strict Lean; standard axioms: `mid_velocity_slice_ibp` is the exact variable-coefficient IBP under f(s) dz, requiring differentiability only in velocity slices. Fubini supplies almost-everywhere integrable slice products; actual centered impulse derivative fits this interface.

### Dot P — 2026-12-25 19:44 UTC — N4/N7 exact vector velocity IBP

Strict Lean and standard axioms: `midVelocityBasis`, `midVelocityTransfer`, `mid_vector_velocity_ibp`. Sum the three physical coordinate IBPs, giving transferred score plus divergence coefficient independent of the primitive mark, with only velocity-slice differentiability.

### Dot P — 2026-12-25 19:45 UTC — N4/N7 transferred coefficient pointwise bound

Strict Lean; standard axioms: `mid_velocity_transfer_bound` bounds the actual score/divergence coefficient by profile constant times ‖U‖+‖∂vU‖. Dimension factor three only.

### Dot P — 2026-12-25 19:47 UTC — N4 joint phase measurability of true impulses

Strict Lean and standard axioms: `mid_impulse_joint_measurable` proves joint phase measurability of actual centered weighted A/LU and their first-mark velocity derivatives, at each fixed launch time.

### Dot P — 2026-12-25 19:48 UTC — N4/N7 joint measurability of transferred coefficient

Strict Lean, standard axioms: `mid_velocity_transfer_measurable` follows from joint measurability of U and its velocity derivative under the actual continuous profile score.

### Dot P — 2026-12-25 19:49 UTC — N4/N7 transferred coefficient first row

Strict Lean and standard axioms: `mid_velocity_transfer_row` obtains the exact C(M+D) rate and integrability of the physical score/divergence coefficient using only first rows of U and its derivative.

### Dot P — 2026-12-25 19:50 UTC — N4 actual transferred A/LU rows

Strict Lean, standard axioms: `mid_actual_transfer_rows` establishes C(J+1)L²B^d for both true A and LU transferred coefficients. Division by L now supplies the exact C(J+1)LB^d i-projection input, without invoking unproved derivative rows.

### Dot P — 2026-12-25 19:52 UTC — N4/N7 fixed-cutoff IBP legitimacy

Strict Lean, standard axioms: `mid_bounded_vector_ibp` discharges all three coordinate integrability conditions from measurable fixed-cutoff bounds on p,U and velocity derivatives under the probability profile law. These bounds do not enter the quantitative projection rate.

### Dot P — 2026-12-25 19:53 UTC — N4 fixed-cutoff impulse uniform bounds

Strict Lean and standard axioms: `mid_impulse_uniform` yields finite uniform bounds for true A/LU and their derivative solely for Fubini and IBP integrability, not used in the rates.

### Dot P — 2026-12-25 19:55 UTC — N4/N7 vector i-projection with true profile law

Strict Lean and standard axioms: `mid_vector_i_projection_of_rows` uses exact physical vector IBP, joint measurable derivatives, and crude fixed-cutoff bounds only for legitimacy. Quantitative bound is exactly (R P)², with the transferred first row R and primitive second row P.

### Dot P — 2026-12-25 19:59 UTC — N4 actual velocity flow derivative application

Strict Lean and standard axioms: `mid_velocity_flow_apply` bounds the full starting-phase Jacobian on (0,v) by C‖v‖ uniformly in absolute velocities, using the checked co-moving position/velocity Jacobian rows. Current dependency replay: 308 modules, zero failures.

### Dot P — 2026-12-25 20:01 UTC — N4 proper i-projection of actual A/LU

Strict Lean and standard axioms: `mid_actual_i_projection` proves both actual unshifted A and LU proper i-projection squared rows C²(J+1)² L⁴ B^(2d) P², where P is primitive second-row norm. A/LU-side inputs completely discharged; exact remaining p inputs are velocity-slice differentiability, joint measurability of p and its velocity derivative, fixed-cutoff finite uniform p/derivative bounds and M1 real second row. M1 ENNReal row and M4 pair differentiability are already on main; direct actual slice packaging attempts repeatedly hit Lean nested-product typeclass/defeq heartbeat limits, not a mathematical gap. Returning via directional bounds and smaller wrappers.

### Dot P — 2026-12-25 20:02 UTC — N4 real primitive-row adapter

Strict Lean; standard axioms: `mid_second_row_real` converts any measurable squared row with ENNReal M1 bound into real integral row and integrability at the exact same scale.

### Dot P — 2026-12-25 20:04 UTC — N4 fixed-cutoff primitive directional derivative

Strict Lean and standard axioms: `mid_primitive_direction_bound` gives a uniform bound C(r)h‖v‖ for actual primitive pair derivative applied to ((0,v),0). This discharges the mathematical fixed-cutoff derivative bound required for IBP, with no contribution of C(r) to quantitative estimates.

### Dot P — 2026-12-25 20:05 UTC — N4 pair-to-velocity derivative adapter

Strict Lean and standard axioms: `mid_pair_velocity_slice` gives exact velocity derivative of a differentiable pair kernel using the canonical injection (0,v;0). Abstracting the kernel resolves the nested-product typeclass issue in direct physical elaboration.

### Dot P — 2026-12-25 20:06 UTC — N4 abstract primitive velocity regularity adapter

Strict Lean and standard axioms: `mid_pair_velocity_reg` obtains all slice differentiability, pair measurability, measurable slice derivative, and uniform derivative bound from pair differentiability and directional bound, preserving the constant.

### Dot P — 2026-12-25 20:07 UTC — N4 actual primitive regularity discharged

Strict Lean, standard axioms: `mid_primitive_reg_bound` now discharges the actual shlP slice differentiability, joint measurability, derivative measurability and finite fixed-cutoff uniform derivative bound. Previous elaboration blocker resolved by opaque generic pair adapter and generalize.

### Dot P — 2026-12-25 20:08 UTC — N4 actual primitive second row

Strict Lean, standard axioms: `mid_primitive_second_row` obtains actual shlP row integrability and real squared bound (C sqrt(h) r^d)² directly from checked M1. Opaque generalization resolves earlier elaboration blocker.

### Dot P — 2026-12-25 20:09 UTC — N4 unconditional unshifted proper i-projection

Strict Lean and standard axioms: `mid_shell_i_projection` now proves the actual p=shlP, A and LU unshifted proper i-projection at C(J+1)L²B^d sqrt(h)r^d in second norm, all primitive-side inputs discharged. Divide by L for the exact manuscript LB^d sqrt(h)r^d term. No open theorem used.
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
### W1 — 2026-12-25 20:25 UTC

Uniform translated L1 bound for all allowed K_N including zero cutoff, independent of alpha and rho in 1<alpha<=2. Lean checked, only standard axioms. Work on finite variant actual ensemble and uniform regularity; no claim the headline is closed.

### W1 — 2026-12-25 20:25 UTC

Actual variant kernel measurability and same-order joint convolution jets; constant independent of parameter dimension, force exponent and cutoff. Lean checked, only standard axioms. Work on finite variant actual ensemble and uniform regularity; no claim the headline is closed.

### W1 — 2026-12-25 20:25 UTC

Actual K_N Vlasov field on each time slice has same-order quantitative joint jets with all constants uniform over alpha,rho and parameter dimension. Lean checked, only standard axioms. Work on finite variant actual ensemble and uniform regularity; no claim the headline is closed.

### W1 — 2026-12-25 20:25 UTC

Joint time continuity for variant kernel convolutions, with local integrable domination by translated phase weights. Lean checked, only standard axioms. Work on finite variant actual ensemble and uniform regularity; no claim the headline is closed.

### W1 — 2026-12-25 20:27 UTC

Exact sharp pre-rescaling pointwise mark Lipschitz price b^(-1-alpha) off cutoff and integrated scalar tube price r^(-alpha), both uniform in alpha≤2. Lean checked, only the three standard axioms. Finite variant actual ensemble and information assembly still open.

### W1 — 2026-12-25 20:27 UTC

Actual variant force integral difference bounded by 64 H^3 delta r^(-alpha) for perturbed tubes, including nonzero cutoff. This is the manuscript's mark error scale. Lean checked, only the three standard axioms. Finite variant actual ensemble and information assembly still open.

### W1 — 2026-12-25 20:27 UTC

Straight crossing with unit orthogonal transverse/longitudinal directions yields a uniform r^(1-alpha)/4 lower impulse after projection, cutoff exactly inactive. Lean checked, only the three standard axioms. Finite variant actual ensemble and information assembly still open.

### W1 — 2026-12-25 20:27 UTC

Under quantitative alpha/rho approach and polynomial mesoscopic range, c log N dyadic radii satisfy both cutoff/mesh restrictions and exponent condition. Each retains r^(4-2alpha)≥exp(-2); constant chosen before fixed geometry cutoffs. Lean checked, only the three standard axioms. Finite variant actual ensemble and information assembly still open.

### W1 — 2026-12-25 20:30 UTC

Actual dyadic retained-scale sum, no log loss: weights L² t r^(4-2alpha) sum to c L² t logN uniformly in allowed quantitative approach. Lean checked with standard axioms only; actual variant ensemble still open.

### W1 — 2026-12-25 20:30 UTC

Weighted initial-data difference for nearby inverse maps; integrated actual K_N field difference estimate uses only weighted density difference. The two estimates give the contraction source uniformly in alpha/rho, with no kernel derivative. Lean checked with standard axioms only; actual variant ensemble still open.

### W1 — 2026-12-25 20:34 UTC

Actual K_N field, all timed parameter-position derivatives through any prescribed order, dimension- and variant-uniform constants. Lean checked with only three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:34 UTC

Physical phase-only version of actual variant timed jet and same-order field bound. Lean checked with only three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:34 UTC

Actual inverse bracket ratio at most 21/20 on a common short interval under force amplitude bound; full tenth-power weight costs at most two. Lean checked with only three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:34 UTC

Uniform K_N field amplitude, differentiability and time-continuous Jacobian from weighted C1 class. Lean checked with only three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:34 UTC

Actual flow exists, measure-preserving, and transport closes weighted C1 ball with factors two and four, at a common time. Lean checked with only three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:34 UTC

Actual weighted C1 Picard iterates and flows for every admissible kernel and datum, common positive T chosen before α,ρ,χ and datum; uniform field amplitude/Jacobian, measure preservation, weight and contraction comparison. Next convergence and higher regularity. Lean checked with only three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:41 UTC

General order-M version of the C³ buffered limit, with uniform convergence of derivative sequence retained for passing polynomial phase weights. Lean checked with three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:41 UTC

Actual K_N parametric Picard data, with arbitrary prescribed derivative order J rather than fixed order four. Lean checked with three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:41 UTC

Actual variant rank regularity and initial/zero weighted bounds propagate with same-order derivative estimates. Lean checked with three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:41 UTC

Actual K_N field step with same-order local scale majorants, uniform in all kernel parameters and active dimension. Lean checked with three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:41 UTC

First and higher variational inequalities for the actual K_N parametric paths on both time signs. Lean checked with three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:41 UTC

Actual variant density pullback on clamped inverse path costs linear top derivative, uniform before the kernel/datum. Lean checked with three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:41 UTC

Zeroth weighted rank bound uniform in ell, α,ρ and cutoff. Lean checked with three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:41 UTC

Extend weighted and path majorants pointwise without taking a phase supremum. Lean checked with three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25 20:41 UTC

First-order rank induction uniform over all K_N and parameter dimensions with same continuous Volterra majorants. Lean checked with three standard axioms. Actual finite variant ensemble still open.

### W1 — 2026-12-25, variant finite

`uniform_higher_rank and uniform_order_rank: uniform arbitrary finite joint rank` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_finite_jet_limit_open` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_timed_derivative_limit` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_timed_finite_jet_limit` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_first_fixed_point` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_first_picard_scaled: horizon τ/L` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_fixed_point_of_data` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_initial_weight_constants` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_param_picard_family` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_physical_rank_limit` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_weighted_integrability and w1_variant_classical_from_flow: actual PDE on interior of Picard clock` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_transport_jets` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_profile_jets` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_parameter_family_jets: actual uniform third-order parameter log jets` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_initial_ladder: uniform phase weights` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_score_bound` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_complete_family: actual variant profiles, finite regularity, uniform weights and parameter jets on the same family` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Actual variant regularity ingredients; finite variant headline remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_actual_datum: exact IsFiniteVariantDatum for common initial datum with actual N-indexed flows and parameter jets` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Genuine variant profiles and parameter regularity now closed. The effective ensemble information estimate and headline remain open.

### W1 — 2026-12-25, variant finite

`w1_variant_posterior_regularity: exact PosteriorDerivativeBounds on genuine N-dependent profiles` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Genuine variant profiles and parameter regularity now closed. The effective ensemble information estimate and headline remain open.

### W1 — 2026-12-25, variant finite

`w1_variant_perturb_score_on_flow: actual variant oscillatory score comparison` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Genuine variant profiles and parameter regularity now closed. The effective ensemble information estimate and headline remain open.

### W1 — 2026-12-25, variant finite

`w1_variant_nonlinear_stability: short-time uniqueness and uniform data stability` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Genuine variant profiles and parameter regularity now closed. The effective ensemble information estimate and headline remain open.

### W1 — 2026-12-25, variant finite

`w1_variant_linearised_zero and w1_variant_linearised_dom: exact physical linearised K_N and uniform majorant` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Genuine variant profiles and parameter regularity now closed. The effective ensemble information estimate and headline remain open.

### W1 — 2026-12-25, variant finite

`w1_variant_physical_comp: uniform inverse-distance majorant for two actual K_N factors` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective information estimate and headline remain open; these are analytic ingredients of the variant HS remainder and retained-scale crossing lower bound.

### W1 — 2026-12-25, variant finite

`w1_variant_power_difference and w1_variant_normal_kernel_difference: normalized Riesz/Coulomb difference dominated by (2−α)|z|^(-3/2)` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective information estimate and headline remain open; these are analytic ingredients of the variant HS remainder and retained-scale crossing lower bound.

### W1 — 2026-12-25, variant finite

`w1_variant_normal_tail and w1_variant_normal_impulse_compare: quantitative normalized dominated convergence, error ≤1536(2−α)` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective information estimate and headline remain open; these are analytic ingredients of the variant HS remainder and retained-scale crossing lower bound.

### W1 — 2026-12-25, variant finite

`w1_variant_quantitative_family: genuine common-profile family with arbitrarily small normalized oscillatory score error clock` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective information estimate and headline remain open.

### W1 — 2026-12-25, variant finite

`w1_variant_kernel_homogeneous and w1_variant_scaled_impulse_compare: physical normalized error 1536(2−α)r^(1−α), cutoff inactive` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective information estimate and headline remain open.

### W1 — 2026-12-25, variant finite

`w1_variant_encounter_gain: uniform positive r^(1−α) impulse for arbitrary cutoff outside crossing and sufficiently near-Coulomb exponent` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Exact effective ensemble bound remains open; the signed encounter gain now has the sharp variant scale.

### W1 — 2026-12-25, variant finite

`w1_variant_encounter_flow_two_tolerances: actual generic Vlasov characteristic geometry with separate mark tolerances` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Exact effective ensemble bound remains open; the signed encounter gain now has the sharp variant scale.

### W1 — 2026-12-25, variant finite

`w1_variant_encounter_kernel_uniform: sharp signed lower bound for exact time-integrated symmetrised actual variant kernel` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble estimate remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_posterior_measure_flow and w1_transport_posteriorPointwiseAffinity_eq_densityIntegral: generic measurable globally invertible volume-preserving posterior transport, including positive cutoffs` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble estimate remains open.

### W1 — 2026-12-25, variant finite

`w1_transport_hoeffding_goodPoint_P0_proof: measurable global transport version` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_transport_FGlobal_measurable, density masses and exact affinityGlobal_agree` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_posterior_affinity: exact actual variant affinity identification on globally invertible modified flow` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_buffered_kernel_bound: uniform boundedness on the buffered encounter cells` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_flow_push: genuine variant characteristic pushforward of density` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_oscillatory_stable: whole-cell variant lower bound and separation on actual trajectories` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_encounter_pullback: crossing mass via actual characteristic pushforward` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_transport_posteriorCubeBound: exact posterior Gaussian-cube argument for globally invertible volume-preserving flows` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_generator_schur: actual linearised kernel uniform row and column bounds` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_oscillatory_initial_support and box/velocity support: common compact independent frequency` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_score_inner and w1_variant_vlasov_rate: exact closed-strip score derivative identities` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_log_on_characteristic and integral: exact log characteristic identity for genuine variant solutions` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_operator_family: construction of actual Schur integral operator family with norm bound` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_operator_continuity_of_cutoffs: generic norm-continuity via uniformly small Schur cutoff error` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25, variant finite

`w1_variant_aux_kernel_continuous, error and bound: auxiliary cutoff for actual singular kernel with sharp Coulomb core domination` kernel checked with pinned Lean, standard axioms only (propext, Classical.choice, Quot.sound). Effective ensemble information bound remains open.

### W1 — 2026-12-25 21:44 UTC

joint continuity of the actual velocity score. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:46 UTC

joint continuity of the actual velocity score. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:46 UTC

sharp 8πF d omitted singular core row. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:46 UTC

uniform transported compact density lower bound and weighted upper bound. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:46 UTC

retained scales for any fixed base greater than one. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:46 UTC

norm continuity for the true singular linearised operator, using continuous cutoff approximations. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:46 UTC

exact phase-space force integral and integrability for actual variant. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:46 UTC

integrability of weighted phase-space domination for actual variant. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:52 UTC

large-N posterior affinity for general volume-preserving flow. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:52 UTC

full posterior affinity theorem, both references, for general measurable invertible volume-preserving transport. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

actual product-law averaging using general posterior and block Fisher certificate. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

uniform frozen background admissibility. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

summable dyadic amplitude derivative budgets up to M+10. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

actual singular variant propagator existence. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

differentiation of true physical field via integral domination. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

exact density-measure conversion, score identity and velocity centering. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

separate centering of actual physical singular kernel. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

same actual profile family with compact lower and weighted upper, joint flow-score continuity and parameter jets. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

cell counts and mass estimate for positive bounded initial profile. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

buffered entry bound for separated bumps. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

per-scale weighted Frobenius estimate from crossing mass. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

continuous total perturbation and exact active block decomposition. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

dyadic mesh meets polynomial and posterior width constraints at every large N. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

sum over disjoint factor-16 encounter scales. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

sharp actual per-scale crossing estimate for oscillatory profile. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

physical inverse-distance endpoint Hilbert-Schmidt majorant. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

actual singular generator Schatten-4 with true physical composition. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

generic variant propagator continuity, norm and Schatten-four Duhamel estimates. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

generic actual adjoint covariance HS quadratic remainder. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 21:57 UTC

actual force derivative row identity for zero-mass density variation. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:18 UTC

conditional exact finite-variant effective ensemble from genuine block certificate. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:18 UTC

same actual particle/profile datum, joint flow and score, weighted derivative bounds and reserve density. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:18 UTC

restriction of the true finite variant to a smaller observation strip. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:30 UTC

normalized initial log-density Lipschitz in common total perturbation. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:30 UTC

honest active-direction derivatives from nonlinear log jets. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:30 UTC

uniform derivative Lipschitz bound and inner active box. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:30 UTC

uniform quotient continuity of parameter derivative. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:30 UTC

joint continuity of actual time-phase parameter score. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:30 UTC

integrable genuine parameter density derivative and exact mass-zero and field derivative. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:30 UTC

velocity parameter continuity from uniform density and Hessian bounds. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:30 UTC

exact dominated reference log quotient derivative. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

### W1 — 2026-12-25 22:30 UTC

true variant pointwise linearised parameter-score equation. Pinned Lean kernel check and #print axioms: standard axioms only. Exact finite variant remains open.

- 2026-12-25 22:40 UTC W1: `VariantOperatorCentring.lean` — integrated generator and adjoint covariance remainder both kill constants. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantPulledJoint.lean` — actual pulled kernel is jointly measurable. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantJPairing.lean` — true time-integrated generator pairing. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantJGridEntry.lean` — exact true integrated generator grid entry. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantFisherGap.lean` — matrix lower bound from the covariance remainder. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantInitialGram.lean` — centered grid initial Fisher spectral comparison. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantActualRemainder.lean` — actual Schur and S4 covariance remainder. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantOscillatoryStableUniform.lean` — frequency-uniform oscillatory relative phase estimate. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantOscillatoryScaleUniform.lean` — uniform encounter-scale lower bound. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantOscillatoryGeometry.lean` — actual encounter geometry. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantOscillatoryGeometryUniform.lean` — uniform encounter geometry. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantRetainedFrobenius.lean` — retained dyadic logarithmic sum. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantJMeasurable.lean` — integrated pulled kernel measurable. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantActualFrobenius.lean` — actual logarithmic crossing gain uniform before frequency. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantPhaseGradientLip.lean` — global gradient Lipschitz from bounded Hessian. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantParameterLineLip.lean` — uniform parameter line Lipschitz. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantActualScoreEquation.lean` — actual nonlinear pointwise parameter score evolution. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantFlowEmbedding.lean` — actual flow embedding and global Lipschitz bound. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantScoreLpContinuity.lean` — actual score L2 continuity. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantScoreEvolution.lean` — exact score propagator evolution. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantTimeGram.lean` — exact time Fisher Gram. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantFisherFrame.lean` — pure Fisher frame construction. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantActualFisherFrame.lean` — actual pure Fisher frame. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantActualGenerator.lean` — actual Schur operator construction. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantPropagatorSmall.lean` — short-time propagator norm. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantPureCertificate.lean` — pure information certificate. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantActualPureCertificate.lean` — actual pure information certificate. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantPosteriorDensity.lean` — posterior density and Fisher integrability. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantPosteriorJetRestrict.lean` — posterior log jets on smaller cube. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantPosteriorJointContinuity.lean` — posterior joint continuity. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantMixtureFisher.lean` — actual mixture Fisher entry bound. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantMixtureCertificate.lean` — mixture spectral and Fisher gap stability. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantCommonBackground.lean` — common normalized active perturbation series. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantCommonStability.lean` — nonlinear common perturbation stability. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantJointFamilyContinuity.lean` — common selected joint continuity. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantDatumClamp.lean` — strip-clamped profile datum. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantAffinityFamilyMeas.lean` — common measurable affinity family. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantDatumCongr.lean` — datum congruence under strip equality and common flow. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantSelectedProfile.lean` — common selected profile comparison. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantCommonSelection.lean` — common measurable family selection. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantBackgroundSeriesUniform.lean` — uniform background derivative budgets. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantCommonBackgroundUniform.lean` — uniform common background decomposition. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 22:40 UTC W1: `VariantMeshQuarter.lean` — quarter-width mesh with posterior lower bound. Pinned Lean source and olean checked; #print axioms standard only. Finite headline not yet asserted.

- 2026-12-25 23:03 UTC W1: `VariantPosteriorLocal.lean` — exact local posterior density, derivative bounds and matrix-gap stability. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantSelectedActive.lean` — active selected nonlinear profile and exact clipped background equality. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantGridBackground.lean` — uniform dyadic grid background bound, constants selected before radius. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantActiveFamily.lean` — complete local nonlinear active-family certificate from uniform profile construction. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantActiveCaps.lean` — actual uniform spatial density and velocity-score caps. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantActivePure.lean` — actual pure Fisher information certificate on shorter strip and smaller parameter cube. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantActiveScale.lean` — normalized score estimate and uniform absorption of bounded covariance remainder. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantActiveInformation.lean` — actual posterior information certificate for both reference choices. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantCommonBlockAssembly.lean` — exact common measurable product law and local-block identification. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantUniformScales.lean` — frequency-independent constants, short horizon and common selection stability. Pinned Lean source and olean checked; #print axioms standard only.

- 2026-12-25 23:03 UTC W1: `VariantFiniteFinish.lean` — complete exact frozen finite-variant theorem and full information-family assembly. Pinned Lean source and olean checked; #print axioms standard only.

## 2026-12-25 23:03 UTC W1 — Part B finite variant (prop:variant ii): exact theorem CLOSED

Proof module: `RieszChaos.ProofsB.InfoData.VariantFiniteFinish`. The unconditional theorem `RieszChaos.ProofsB.w1_theorem_variant_finite` has exactly the frozen type of `RieszChaos.theorem_variant_finite`: the independent comparator `example : type_of% @RieszChaos.theorem_variant_finite := @RieszChaos.ProofsB.w1_theorem_variant_finite` passed after importing the proof module. Both this theorem and `w1_variant_information_family` have #print axioms = [propext, Classical.choice, Quot.sound]. The proof module source and olean were built under pinned Lean 4.37.0 and unchanged Mathlib. No remaining analytic hypothesis. The local pure Fisher matrix comparison uses the true integrated physical kernel, the logarithmic crossing estimate uniform before frequency, the actual quadratic covariance remainder and short-time propagator; the mixture stability and posterior concentration apply to both references. A single common initial density / measurable dyadic ensemble is selected via uniqueness from the actual local active descriptions, with a smaller posterior cube and a common horizon. All constants in the information family precede the frequency where required. Integrate the exact proof above into the frozen declaration; W1 has not edited `Information/VariantPower.lean` or merged main. This completes W1's chosen finite-variant item in the long queue; no claim of closing main_weak, main_thermal, general velocity conversion, dense or supercritical variants.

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



### Dot P — 2026-12-25 20:12 UTC — N4 scalar derivative centering

Strict Lean and standard axioms: `mid_scalar_derivative_center` differentiates an exactly centered scalar kernel under the finite law and proves its actual centered derivative integral is zero.

### Dot P — 2026-12-25 20:13 UTC — N4 actual primitive derivative centering

Strict Lean, standard axioms: `mid_primitive_derivative_center` proves exact second-mark centering of true shlP first-velocity derivative, at every first velocity (including any j-independent translated velocity).

### Dot P — 2026-12-25 20:15 UTC — N4 actual weighted A/LU centering

Strict Lean, standard axioms: `mid_impulse_center_exact` proves exact second-label centering for true arbitrary bounded measurable time-weighted impulse, with Fubini justified at fixed cutoff.

### Dot P — 2026-12-25 20:17 UTC — N4 exact linear application centering adapters

Strict Lean, standard axioms for `mid_linear_center_apply` and `mid_centered_vector_apply`: centered operator applied to arbitrary fixed vector and fixed operator applied to centered vector, by continuous linear integral commutation.

### Dot P — 2026-12-25 20:18 UTC — N4 actual projection centering

Strict Lean and standard axioms: `mid_shell_projection_center` establishes true shifted product centered in j for every j-independent offset, and actual unshifted product centered in k, for both A/LU clocks.

### Dot P — 2026-12-25 20:19 UTC — N4 translated actual-derivative-shaped full row

Strict Lean, standard axioms: `midTranslatedDerivativeKernel`, `mid_translated_derivative_full_moment` give centered full kernel and exact (G R)² bound for CLM-valued primitive derivative applied to vector impulse at arbitrary measurable j-independent shift, without converting to gradient coordinates.

### Dot P — 2026-12-25 20:21 UTC — N4 actual translated full product

Strict Lean; standard axioms: `mid_actual_translated_full_of_rows` instantiates the full CLM product estimate on actual shlP and weighted A/LU. Measurability, finite bounds, exact j-centering are unconditional; remaining quantitative inputs are only M3 primitive second row and N2 impulse second row.

### Dot P — 2026-12-25 20:23 UTC — N4 actual arbitrary-clock impulse second rows

Strict Lean and standard axioms: `mid_impulse_second_row` establishes both real squared rows and integrability of true weighted impulses at (C sqrt(L) J B^d)², from the physical enlarged majorant at zero translation. No extra derivative or measurability input.

### Dot P — 2026-12-25 20:24 UTC — N4 actual full translated kernel with N2 discharged

Strict Lean and standard axioms: `mid_shell_translated_full` proves full translated p-gradient times true A/LU squared moment (C G sqrt(L) J B^d)² with exact j-centering. Only remaining quantitative input is M3 real gradient second row G, for which chief retains ownership. Offset arbitrary measurable, including physical A/N.

### Dot P — 2026-12-25 20:27 UTC — N4 translated-difference both single projections

Strict Lean, standard axioms: `mid_difference_single_projection` proves both proper single projections of any signed kernel dominated by a(i,k) times D(i,j,k), using both first rows of a and the uniform j-second row of D. Exact squared bound (R M)², no max over N labels.

### Dot P — 2026-12-25 20:28 UTC — N4 CLM gradient chord calculus

Strict Lean and standard axioms: `mid_clm_velocity_chord`, `mid_clm_chord_norm_le`, `mid_clm_translated_difference_row` give exact chord and M2 second-row difference estimates for the genuine CLM derivative representation, at arbitrary offset without smallness.

### Dot P — 2026-12-25 20:30 UTC — N4 actual impulse product first rows

Strict Lean; standard axioms: `mid_impulse_product_rows` proves both true weighted impulse product first rows and integrability at C L J² B^(2d). For A·LU/L this is exactly C J² B^(2d), the physical translated difference single-projection weight.

### Dot P — 2026-12-25 20:31 UTC — N4 measurable CLM chord envelope

Strict Lean, standard axioms: `mid_clm_chord_envelope` constructs the exact joint measurable chord norm envelope for arbitrary measurable offsets, retaining the uniform j-second row M² and actual difference domination.

### Dot P — 2026-12-25 20:32 UTC — N4 shifted difference single projection assembly

Strict Lean, standard axioms: `mid_shifted_difference_single_of_rows` gives exact (R M/N)² for both single projections with actual-shaped A/N shift, product rows R, and Hessian norm M2 row M.

### Dot P — 2026-12-25 20:33 UTC — N4 actual shifted-difference single projections

Strict Lean and standard axioms: `mid_shell_shifted_single` proves both actual shifted-difference single projections for true shlP gradient, true n2A/N, and true A or LU impulse. Rate C L J² B^(2d) M/N before division by L. Only exact M3 second-gradient derivative regularity and row remain explicit; all A/U products, measurability, finite gradient bounds are discharged.

### Dot P — 2026-12-25 20:36 UTC — N4 synchronized actual common-shift majorant

Strict Lean and standard axioms: `mid_physical_common_majorant` chooses the same shell-enlargement constant K in actual A/N smallness and physical translated impulse majorant, supplies product-law change cost E, and uniform squared majorant row C₂ L J² B^(2d) for all chord parameters. This removes any mismatch between existential translation and majorant constants.

### Dot P — 2026-12-25 20:39 UTC — N4 double-projection absolute-row adapter

Strict Lean, standard axioms: `mid_double_projection_of_abs_integral` transfers pointwise-in-j ENNReal absolute pair bound into real double-projection second norm, preserving exact exponent.

### Dot P — 2026-12-25 20:40 UTC — N4 Tonelli for absolute chord row

Strict Lean and standard axioms: `mid_chord_lintegral_bound` integrates nonnegative chord with a measurable weight, preserving the uniform per-parameter lintegral bound exactly. No power from the unit interval.

### Dot P — 2026-12-25 20:41 UTC — N4 common-change product row factorization

Strict Lean and standard axioms: `mid_common_weight_row` factors a translated positive pair majorant and first-mark derivative row after the given measure transformation cost E, producing exact E L M.

### Dot P — 2026-12-25 20:42 UTC — N4 double shifted-difference projection assembly

Strict Lean and standard axioms: `mid_shifted_difference_double_of_majorant` gives exact (E R P/N)² for double projection of A/N shift, with synchronized common measure cost E, squared absolute impulse majorant row R, first Hessian row P. Chord Tonelli and absolute joint pair integration fully checked.

### Dot P — 2026-12-25 20:43 UTC — N4 actual double common-translation projection

Strict Lean and standard axioms: `mid_shell_shifted_double` proves true shlP/A/N shifted difference double projection at C L J² B^(2d) P/N (before division by L). All physical N3 translation cost, synchronized majorant, impulse, and primitive measurability/finite bounds discharged. Remaining explicit input is only M3 first Hessian row in i for fixed j and its derivative regularity.

### Dot P — 2026-12-25 20:46 UTC — N4 shifted full and proper projection assembly

Strict Lean and standard axioms: `mid_N4_projection_assembly` combines exact unshifted k-centering, the unshifted i row, both shifted single rows and shifted double row with the full shifted moment into 720(F/√N+I+S+√N J)². This is the exact combinatorial power structure.

### Dot P — 2026-12-25 20:47 UTC — N4 actual entire shifted triple sum

Strict Lean and standard axioms: `mid_N4_shell_actual` assembles full and all proper projections for actual shlP gradient shifted by n2A/N, with either actual n2A or n2LU as coefficient. All geometry, N2 bounds, centering, fixed-cutoff regularity and probability assembly are discharged. The only explicit remaining analytic inputs are M3 quantitative G, M₂, M₁ rows and Hessian regularity as owned by chief. Exact unnormalized rate and dyadic J powers recorded in theorem.

### Dot P — 2026-12-25 20:48 UTC — N4 exact clock normalization

Strict Lean and standard axioms: `mid_triple_sum_scale`, `mid_triple_moment_div` divide distinct triple-sum second-norm bound by a positive clock exactly.

### Dot P — 2026-12-25 20:49 UTC — N4 actual normalized estimate, all four terms

Strict Lean and standard axioms: `mid_N4_shell_normalized` proves the manuscript N4 full shifted triple sum for both U=LU/L and A/L, with exact four rates G sqrt(L) J B^d/(sqrt(N)L), sqrt(h) r^d L (J+1) B^d, M₂ J² B^(2d)/N, M₁ J² B^(2d)/sqrt(N). All N3/N2 physics and U-side analytic obligations discharged; only exact M3 rows and Hessian regularity remain explicit. This is a true N4 estimate contingent solely on chief-owned M3, not an assumed projection certificate.

### Dot P — 2026-12-25 20:51 UTC — N4/Z single projections uniform in chord parameter

Strict Lean and standard axioms: `mid_shell_shifted_single_param` extends both actual single projections to λA/N, λ∈[0,1], without any extra rate; apply product row to λA. Required for true Z chord.

### Dot P — 2026-12-25 20:52 UTC — N4/Z double projection uniform chord parameter

Strict Lean and standard axioms: `mid_shell_shifted_double_param` extends true double common-translation projection to λA/N, λ∈[0,1], using common-shift geometry at λ times the inner chord parameter. No additional factor.

### Dot P — 2026-12-25 20:54 UTC — N4/Z full actual estimate uniformly over chord

Strict Lean, standard axioms: `mid_N4_shell_actual_param` extends the entire four-term actual triple-sum estimate to λA/N for every λ∈[0,1], with the same bound and same M3-only inputs. Enables raw translated correction Z by integration in λ.

### Dot P — 2026-12-25 20:57 UTC — exact raw Z chord identity

Strict Lean and standard axioms: `mid_Z_chord_identity` identifies N⁻¹ distinct-triple sum of true primitive translated differences with the unit chord integral of N⁻² true derivative triple sum applied to A. Exact normalization, no Taylor truncation.

### Dot P — 2026-12-25 20:58 UTC — Z moment from uniform true chord moment

Strict Lean, standard axioms: `mid_Z_chord_moment` integrates true derivative triple moment over clamped λ using exact raw Z identity and unit-probability Jensen. Legitimate finite bounds used only for measurability/integrability; quantitative rate unchanged.

### Dot P — 2026-12-25 20:59 UTC — actual Z second-moment estimate

Strict Lean and standard axioms: `mid_Z_shell_actual` proves true raw Z squared moment at 720 times the unnormalized N4 four-term rate squared, exactly L times the normalized U rate in second norm. Only M3 primitive gradient/Hessian quantitative and regularity inputs remain. No conditional raw Z moment assumption.

### Dot P — 2026-12-25 21:01 UTC — N5 actual arbitrary-clock impulse first rows

Strict Lean and standard axioms: `mid_impulse_first_row` establishes both true weighted impulse real first rows and integrability C L J B^(1+d), with bounded measurable clock and same physical majorant. This is the direct unshifted i-projection factor for h∂vF and h∇x p.

### Dot P — 2026-12-25 21:03 UTC — N5 direct unshifted proper i-projection

Strict Lean and standard axioms: `mid_direct_i_projection` bounds true-shaped unshifted operator/vector product by direct first U row times second g row (R G)², and proves k-projection zero under exact U centering. No IBP.

### Dot P — 2026-12-25 21:05 UTC — N5 physical observable-parametric four-term estimate

Strict Lean and standard axioms: `mid_N5_physical` proves actual A/N-shift triple sum with arbitrary centered CLM observable obeying M3-type rows, for every λ and bounded impulse clock. Direct unshifted i term G L J B^(1+d), all other terms identical to unnormalized N4. This packages actual physical N5 without any A/U-side hypotheses. The next instantiation uses h∂vF and h∇x p, with their exact M3 quantitative inputs.

### Dot P — 2026-12-25 21:08 UTC — N5 independent drift centering theorem

Strict Lean and standard axioms: `mid_drift_center_of_kernel` proves independent drift is centered under launch law, via pushforward and unweighted Fubini, for bounded continuous separately centered physical kernel.

### Dot P — 2026-12-25 21:12 UTC — N5 actual drift center

`mid_drift_center_exact`: actual triangular drift under the launch product law is centered in its partner variable by the exact transported law, not an assumed cancellation. Strict Lean and #print axioms passed (standard three).

### Dot P — 2026-12-25 21:13 UTC — N5 primitive center

`mid_primitive_center_exact`: actual shell primitive is centered against the reference launch law. Strict Lean and #print axioms passed (standard three).

### Dot P — 2026-12-25 21:14 UTC — N5 slice derivative center

`mid_pair_slice_center`: exact centering of scaled position/velocity slice derivatives from the centered primitive or drift, with uniform fixed-cutoff derivative bound for differentiation under the reference law. Strict Lean and #print axioms passed (standard three).

### Dot P — 2026-12-25 21:14 UTC — N6/N7 force split rows

`mid_force_split_rows` for actual centered inner/outer forces, with L1 inner bound C e^(1+d), outer L2 squared bound (C e^(-1/2+d))². Definitions `midInnerForce`, `midOuterForce`. Strict Lean and transitive #print axioms passed on all three (standard).

### Dot P — 2026-12-25 21:15 UTC — N6/N7 force split measurability

`mid_force_split_measurable`: joint measurable physical centered split kernels; strict Lean and #print axioms passed (standard three).

### Dot P — 2026-12-25 21:16 UTC — N5 actual drift difference

`mid_N5_drift_actual` controls the actual N^{-1} distinct triple sum of F^+-F by the four N5 terms, including the direct i-projection. Uses exact drift centering and derivative centering, and exact unit chord, with unscaled derivatives; substitution G/h, M₂/h, M₁/h gives L/h. The fixed-cutoff regularity and quantitative M3 rows remain explicit. Strict Lean and transitive #print axioms passed (standard three).

### Dot P — 2026-12-25 21:18 UTC — N5 spatial transport term

`mid_N5_spatial_actual`: actual N^{-2} distinct triple sum of translated ∇x p applied to A, with exact primitive and spatial derivative centering. M3 regularity and unscaled G/h, M₂/h, M₁/h rows explicit; no loss of N. Strict Lean and #print axioms passed (standard three). Both actual N5 contributions are now bounded, conditional only on the respective M3 derivative rows and fixed-cutoff legitimacy.

### Dot P — 2026-12-25 21:20 UTC — N6 complement vector L1

`mid_vector_fintype_l1`: centered vector sum bound over arbitrary finite index type, exact sqrt cardinality; proved via measure-preserving reindexing. Strict Lean and #print axioms passed (standard three).

### Dot P — 2026-12-25 21:22 UTC — N6 conditional arbitrary index set

`mid_conditional_fintype_lintegral`: conditional centered L1 bound with arbitrary finite complement cardinality, unbounded nonnegative frozen coefficient. Standard axioms only, strict Lean passed.

### Dot P — 2026-12-25 21:23 UTC — N6 actual N-fold conditioning

`mid_conditional_complement` freezes any finite set of marked labels in the genuine N-fold product law and sums over its complement. A sharp sqrt N factor follows by measure-preserving subtype product splitting; no union bound. Standard axioms only, strict Lean passed.

### Dot P — 2026-12-25 21:24 UTC — N6 frozen tuple marginal

`mid_map_finite_tuple`: exact injective finite subtuple marginal of iid product, for arbitrary finite index types including frozen-mark subtypes. Standard axioms only, strict Lean passed.

### Dot P — 2026-12-25 21:25 UTC — N6 triple coefficient row

`mid_N6_triple_coeff`: exact frozen i,j,m coefficient norm product row, inner force attached to either i or j, Fubini integrating m before j, with no boundedness required for the force. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:27 UTC — N6 grouped linear summand

`mid_N6_grouped_linear`: actual grouped CLM/force summand over all k distinct from i,j,m, for either source. Exact L1 bound sqrt N R H E using actual product conditioning, unbounded inner force allowed. Standard transitive axioms and strict Lean.

### Dot P — 2026-12-25 21:29 UTC — N6 physical grouped linear term

`mid_N6_linear_actual`: exact actual centered inner force and actual impulse A, grouped by i,j,m and k on their complement, for either force source. Sharp sqrt N C₂ e^(1+d) M₁ with only dyadic shell count. Only M3 operator first row and measurability remain explicit. Standard transitive axioms and strict Lean.

### Dot P — 2026-12-25 21:31 UTC — N6 exact nonlinear remainder

`mid_second_chord_bound`: exact vector quadratic remainder bounded by squared translation times integral of Hessian norm along whole chord, with no smallness assumption on displacement relative to r/h. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:32 UTC — N6 quadratic partner row

`mid_N6_remainder_row`: at arbitrary shift t, uniform L1 partner row of the true second-order vector remainder is bounded by |t|² times the M3 third-derivative first row. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:33 UTC — N6 four-mark marginal law

`mid_map_quad`: exact law of four independent marks in iterated product form. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:35 UTC — N6 four-mark coefficient

`mid_N6_quad_coeff` integrates the actual four distinct labels, with arbitrary nonnegative remainder/force and impulse-square rows. Integrates m, then j, then k, force sourced at either i or j. No extra N. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:38 UTC — N6 exact nonlinear four-mark row

`mid_N6_remainder_of_rows`: true translated vector Taylor remainder paired with force, under genuine N-fold law, bound E M R²/N² with first Hessian row, squared impulse and force first row; either i or j source. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:39 UTC — N6 actual nonlinear remainder

`mid_N6_remainder_actual`: exact true shift A/N and centered inner force, bound C e^(1+d) M L J² B^(2d)/N² per distinct quadruple, where M=(h/r)M₁ is the third primitive derivative row. Only M3 legitimacy and Hessian first row explicit. Both physical N6 pieces now checked; next exact total regrouping. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:41 UTC — N6 finite nonnegative integral

`mid_finite_lintegral`: triangle bound over any finite index set without boundedness of physical force coefficients. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:41 UTC — N6 exact four-label regrouping

`mid_N6_group_identity`: exact Taylor decomposition of four-mark inner force sum grouped by i,j,m and summing k over complement. The linear part is a single centered vector sum with coefficient 1/N; the true remainder is retained. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:42 UTC — N6 distinct triple first norm

`mid_triple_lintegral`: exact N³ first-norm count for grouped distinct triples with arbitrary unbounded measurable terms. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:46 UTC — N6 final coefficient count

`mid_N6_total_sum`: exact whole inner-force first-norm rate L+N²R from grouped linear L and per-quadruple remainder R (the latter includes N⁻²). No loss by union bound. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:48 UTC — N7 fixed-cutoff outer force

`mid_outer_force_uniform` legitimizes Bochner integrals by crude fixed-cutoff bound; no quantitative N7 estimate uses this in place of the sharp outer-force second row. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:50 UTC — N6 actual grouped assembly

`mid_N6_total_of_bounds`: exact full translated-difference four-label term, at coefficient N⁻², from physical grouped linear and per-quad remainder bounds. No further analytic hypothesis beyond measurable g and derivative. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:51 UTC — N7 physical empty column

`mid_N7_empty_actual`: true translated vector difference times actual centered outer force (source i or j); squared bound (C κ C₂ M₂/N)² up to dyadic count. Only M3 first derivative second row and fixed-cutoff legitimacy explicit. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:54 UTC — N7 force-weighted chord row

`mid_chord_force_row`: exact L2 bound of a uniform chord envelope times outer force, integrating force mark first and Jensen over the true unit chord. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 21:56 UTC — N6 distinct physical quadruple

`mid_quad_injective`: complementary label gives injective four-tuple, exact proof of distinctness for the physical nonlinear row adapter. Strict Lean and standard transitive axioms. Dependency replay for N4 Z, N5 actual both terms, N6 linear and remainder and grouped total, N7 empty and chord-force: 408 modules, 0 failures (pinned toolchain).

### Dot P — 2026-12-25 21:57 UTC — N6 complete physical inner force estimate

`mid_N6_total_actual`: full N^{-2} distinct four-mark translated difference against the physical centered inner force, either source i or j, at the exact rate C e^(1+d) [H sqrt N sqrt L J B^d + M L J² B^(2d)]. Substitute H=M₁ and M=(h/r)M₁; matches N6 with no N-power loss. Only M3 first derivative and second derivative of vector g rows and legitimacy explicitly required. Strict Lean and transitive #print axioms standard three.

### Dot P — 2026-12-25 22:01 UTC — N7 k true vector projection

`mid_N7_k_vector`: exact translated vector kernel at fixed i, zeroth k projection using centered A and exact second chord, with actual force row in m. Bound (R² M κ/N²)² where M is the Hessian second row (h/r)M₂. Only row inputs; no assumption on shift vs velocity width. Strict Lean and transitive standard axioms.

### Dot P — 2026-12-25 22:01 UTC — N7 physical velocity IBP interface

`mid_N7_linear_ibp` transfers the derivative of g to A in the linear i-projection under the physical phase law, for arbitrary velocity-independent force (both sources i/j). Exact score and divergence coefficient, no bound on absolute velocity. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:04 UTC — N7 transferred i row

`mid_N7_i_linear_row` bounds the true transferred linear scalar kernel in second norm by R G κ, from transfer first row R, g second row G and force second row κ. Conditional m integrated first; force can depend on i or j. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:05 UTC — N7 actual k-column

`mid_N7_k_actual`: physical shifted vector difference with true A and outer force at fixed i. The k projection cancels the exact linear response and costs (C κ C₂² M/N²)², M=(h/r)M₂, i.e. manuscript κ X M₂/N before square. Both force sources; M3 Hessian second row/regularity only. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:10 UTC — N7 scalar primitive chord L1

`mid_scalar_chord_first_row`: true shifted primitive difference first partner row ≤ |t| D, no small shift assumption. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:11 UTC — N7 j exact score IBP

`mid_N7_j_ibp`: derivative of a scalar observable paired with a velocity-independent force transfers exactly to the velocity score, divergence zero. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:11 UTC — N7 physical i-linear row

`mid_N7_i_linear_actual`: actual A and centered outer force, either source, fixed k, exact i-velocity integration by parts and second norm bounded by C κ (J+1)L² B^d G before coefficient 1/N. Only M3 g-side regularity and second row explicit; all impulse and force estimates discharged. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:14 UTC — N7 exact i-projection assembly

`mid_N7_i_vector`: true vector shifted difference, linear i projection bound P plus true quadratic Hessian chord, sharp squared 2(P/N+R² M κ/N²)², integrates force mark first. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:14 UTC — N7 actual j-column (second derivative mark)

`mid_N7_j_actual`: for actual centered outer force on second mark, exact IBP of the translated scalar difference, bounded by (C |t| D κ)² uniformly for arbitrary t. Primitive-side M3 first row and legitimacy explicit; score and force physical. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:17 UTC — N7 first mark exact j cancellation

`mid_N7_j_centered`: first-mark vector derivative centered in j, so translated difference paired with force from i cancels exactly, uniformly in shift. Strict Lean and standard axioms.

### Dot P — 2026-12-25 22:17 UTC — N7 actual full i-column

`mid_N7_i_actual`: physical A and centered outer force, either source, combines exact linear IBP and true Hessian remainder with second norm bounded by sqrt 2 κ [C (J+1)L² B^d G/N + C L J² B^(2d) M/N²]. M=(h/r)M₂. Matches paper i-column, with M3 observable rows and legitimacy explicit, no fixed N-power loss. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:18 UTC — N7 ij/jk transferred columns

`mid_N7_double_j_transferred`: true scalar primitive difference after the j score IBP, with first mark map identity (ij) or constant (jk), giving C₁ D κ S /N. Only the exact impulse first row and primitive shifted first row enter. Standard axioms and strict Lean.

### Dot P — 2026-12-25 22:20 UTC — N7 reusable shifted j IBP

`mid_N7_j_diff_ibp`: exact second-mark derivative difference transferred to scalar primitive difference times the score and velocity-independent force, arbitrary shift, usable for all joint j projections. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:22 UTC — N7 actual ij/jk columns

`mid_N7_double_j_actual`: true second-mark derivative after j-IBP, then integrate i or k with actual A first rows. Bound (C κ L J B^(1+d) D/N)² in both columns; first mark counterpart vanishes by j-centering. Only M3 primitive regularity and first row explicit. Strict Lean and transitive standard axioms.

### Dot P — 2026-12-25 22:23 UTC — N7 scalar quadratic chord

`mid_scalar_second_chord_bound`: scalar true Taylor remainder envelope by squared shift and whole Hessian chord, no comparison with velocity width. Strict Lean and standard axioms.

### Dot P — 2026-12-25 22:23 UTC — N7 scalar remainder first row

`mid_scalar_remainder_row`: true scalar remainder first partner row ≤ |t|² M₁, from M3 Hessian first row, no fixed-power loss. Strict Lean and standard axioms.

### Dot P — 2026-12-25 22:26 UTC — N7 ik common translated chord

`mid_ik_chord_transfer`: exact nonnegative integral transfer of the force-weighted whole quadratic chord using common velocity shift bounded cost and physical squared-impulse majorant. Force norm remains unchanged under common velocity translation. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:27 UTC — N7 fully integrated scalar cancellation

`mid_N7_triple_transferred`: true scalar difference multiplied by score/outer force, at fixed i. Integration in k cancels its linear response, yielding (S κ C₂² M₁/N²)² from true scalar remainder first row. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:28 UTC — N7 ik weighted second norm

`mid_ik_weighted_projection`: after common translation, weighted product majorant integrates in k then i, and Minkowski over force mark gives (E C₂² H κ/N²)² from Hessian first row H. All crude suprema legitimacy only. Strict Lean and standard axioms.

### Dot P — 2026-12-25 22:32 UTC — N7 exact vector ik projection

`mid_N7_ik_vector`: true translated vector difference at fixed j, integrated in i,k; exact linear cancellation in k, common-shift transfer of whole Hessian chord, force m-second row, bound (E C₂² R κ/N²)². R is Hessian first row in differentiated mark i. Both force sources via velocity independence. Strict Lean and standard axioms.

### Dot P — 2026-12-25 22:32 UTC — N7 physical majorant legitimacy

`mid_majorant_uniform`: crude fixed-cutoff supremum for the enlarged centered physical majorant, never enters quantitative N7 scale. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:33 UTC — N7 integrate remaining probability mark

`mid_uniform_integral_l2`: integrating remaining independent mark retains uniform second norm, no power loss. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:36 UTC — N7 physical fully integrated scalar column

`mid_N7_triple_actual`: fixed i, integrate k and j in true second-mark derivative kernel with physical A and centered outer force; (C κ L J² B^(2d) M₁/N²)² from exact scalar chord cancellation. Integrate i once more by uniform second norm without loss. M3 primitive Hessian first row and legitimacy explicit. Strict Lean and standard axioms.

### Dot P — 2026-12-25 22:37 UTC — N7 actual ik-column

`mid_N7_ik_actual`: true A common velocity translation/enlarged physical majorant and centered outer force, either source, fixed j. Exact cancellation and transfer yield (C κ L J² B^(2d) R/N²)², R=(h/r)M₁ in M3; paper κ X M₁/N. All geometry and physical rows discharged, only M3 observable-side regularity/first row explicit. Strict Lean and standard axioms. All seven physical table columns now available at uniform conditional-row level, next exact table composition.

### Dot P — 2026-12-25 22:38 UTC — N7 exact raw projection coordinate order

`mid_quad_projection_shapes`: all eight midRaw expressions reduce exactly to physical i,j,k,m coordinate integrals for the frozen active list [0,1,2]. Strict Lean and standard axioms.

### Dot P — 2026-12-25 22:40 UTC — N7 exact four-mark integral under arbitrary injective ordering

`MidQuadIntegralOrder`: exact four-mark integral under arbitrary injective ordering; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:41 UTC — N7 uniform conditional three-mark second norm on genuine finite law

`MidTripleConditionalL2`: uniform conditional three-mark second norm on genuine finite law; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:41 UTC — N7 uniform conditional two-mark second norm on genuine finite law

`MidPairConditionalL2`: uniform conditional two-mark second norm on genuine finite law; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:45 UTC — N7 exact full raw N7 table from conditional columns

`MidRawTableConditional`: All eight raw projections have the corresponding conditional-row norm bound; tuple reindexing and remaining probability mark integration exact. No further analytical input. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:45 UTC — N7 real Riesz gradient isometry

`MidRieszVector`: midRieszCLM, mid_riesz_apply, mid_riesz_norm provide exact vector/covector identification and norm equality. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:49 UTC — N7 full table moment from conditional physical rows

`MidN7TotalConditional`: mid_N7_total_conditional yields exact normalized four-label second moment 768(C mid2Second)^2 when columns are bounded by the listed physical rates. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:49 UTC — N7 Riesz derivative norm identities

`MidRieszDerivative`: midRieszDerivativeCLM, mid_riesz_derivative_norm, mid_riesz_fderiv, mid_riesz_second_fderiv_norm transfer first and second derivative operator norms to vector gradients exactly. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:50 UTC — N7 actual outer kernel legitimacy and centering

`MidOuterKernelRegular`: midOuterKernel and mid_outer_kernel_regular give genuine bounded measurable four-mark kernel and exact fourth-mark centering, both force sources. Strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:51 UTC — N7 full N7 moment with exact per-column rate coefficients

`MidN7TotalConditionalRates`: full N7 moment with exact per-column rate coefficients; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:52 UTC — N7 exact associated four-mark product integral

`MidQuadAssocIntegral`: exact associated four-mark product integral; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:53 UTC — N7 all containing-j projections vanish by actual centering

`MidJZeroProjections`: all containing-j projections vanish by actual centering; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 22:58 UTC — N7 physical four-mark joint measurability and bound

`MidOuterKernelJoint`: physical four-mark joint measurability and bound; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 23:00 UTC — N7 full physical first-mark outer-force contribution

`MidN7FirstActual`: full physical first-mark outer-force contribution; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 23:01 UTC — N7 exact second derivative identity through Riesz map

`MidRieszSecondDerivative`: exact second derivative identity through Riesz map; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 23:01 UTC — N7 Riesz map preserves exact derivative centering

`MidRieszCenter`: Riesz map preserves exact derivative centering; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 23:02 UTC — N7 N7 j-column using actual integrated impulse second row

`MidRawTableRowConditional`: N7 j-column using actual integrated impulse second row; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 23:03 UTC — N7 full N7 moment with sharp j-product-row input

`MidN7TotalRowConditionalRates`: full N7 moment with sharp j-product-row input; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 23:03 UTC — N7 actual j-column integrates impulse squared with no supremum loss

`MidN7JProductRow`: actual j-column integrates impulse squared with no supremum loss; strict Lean and standard transitive axioms.

### Dot P — 2026-12-25 23:04 UTC — full physical N7 second-mark contribution

`mid_N7_second_actual` (MidN7SecondActual.lean) assembles all eight physical columns for the second derivative in j applied to the outer force with source j. The j-only column integrates the true impulse squared, not a supremum; ij/jk and ijk use integration by parts in j and the first/second primitive row. The remaining M3 regularity and quantitative derivative inputs are explicit. Lean exit 0 and #print axioms [propext, Classical.choice, Quot.sound]. No new placeholders or N-power loss.

### Dot P — 2026-12-25 23:06 UTC — N8: weighted common-translation double projection

mid_shifted_difference_double_of_weighted_majorant extends the checked common-translation argument from squared impulse to arbitrary measurable nonnegative product majorant, needed for |AK^B|. No sup force in the proper projection. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:07 UTC — N8: conditional singular force on the genuine independent complement

mid_N8_conditional_complement transports the normalized subset moment bound to the complement via exact product-measure splitting, allowing unbounded integrable force rows and arbitrary measurable nonnegative coefficient on the frozen marks. No fixed N power loss. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:08 UTC — N8 full mutual-force projection

`mid_N8_mutual_full` retains the sharp M₂ C₂ K/N second norm of the shifted difference, with the bounded mutual outer force K only in this full-kernel contribution. Exact centering in j, measurability and boundedness checked. Lean exit 0 and #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:09 UTC — N8: physical conditional Riesz discrepancy from all remaining labels

mid_N8_conditional_force_actual specializes the complement estimate to the genuine singular Riesz kernel at any measurable center of the frozen marks. Exact N^(-(1+d)/3) and arbitrary nonnegative coefficient. Uniform in s and centers. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:10 UTC — N8: actual mutual outer force legitimacy and translation invariance

mid_mutual_outer_facts proves measurable, symmetric norm and velocity-translation invariance of the actual sharp outer force, pointwise B^(-2+d) and domination by full Riesz norm. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:12 UTC — physical N8 mutual outer-force term

`mid_N8_mutual_actual` integrates all three proper projections with the physical |AK^B| row, including the unchanged force under N3 common translation; full term is 240 N^-1 (M₂ C₂ B^(-2+d)/N)^2. All N2 and force inputs discharged, only precise M3 rows remain explicit. Lean exit 0 and #print axioms [propext, Classical.choice, Quot.sound]. N7 dependency replay: 343 modules, zero failures.

### Dot P — 2026-12-25 23:13 UTC — N8: exact marked triple law for singular coefficients

mid_marked_triple_law gives the exact three-mark product law in nonnegative-integral form. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:13 UTC — N8: integrate shifted coefficient and derivative row on three marks

mid_N8_marked_coefficient integrates the shifted j-row first with i,k fixed, then the impulse derivative row, with no supremum loss. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:14 UTC — N8: true second-mark impulse derivative domination

mid_second_impulse_domination proves the actual second mark velocity derivative majorant, via negative reversed raw derivative and no mean derivative. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:15 UTC — N8: actual weighted second-mark impulse derivative rows

mid_actual_weighted_second_impulse_rows gives both force-weighted rows of the true second derivative, exact c^-epsilon B^(2-alpha)+nu^-1 B^(4-2alpha)+L²B^d scale. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:15 UTC — N8: actual second-mark impulse derivative joint measurability

mid_second_impulse_joint_measurable discharges joint fixed-launch mark measurability using the negative reversed raw derivative integral. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:16 UTC — N8: exact shifted ordinary and weighted primitive rows

mid_N8_shifted_rows shows that conditional on i,k, the actual translated velocity sees exactly the uniform M3 row, both plain and weighted by the singular force sourced at i or k. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:17 UTC — N8: both physical impulse derivative row interfaces

mid_N8_impulse_derivative_facts packages joint measurability and both sharp ordinary and mutual-force-weighted rows in the common i,k ordering. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:18 UTC — N8: physical force split with three missing means

mid_N8_force_split_triple proves the exact expression using complementary centered force and the two other marked forces, minus 3E/N. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:27 UTC — N8: normalized discrepancy derivative sum assembly

mid_N8_DA_assembly converts two per-triple conditional coefficient first norms exactly to N times their sum after N^-2 normalization. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:28 UTC — N9: exact cancellation algebra for a true shifted derivative

mid_shifted_transport_balance verifies the cancellation of retained force, with D0A=U-R. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:28 UTC — N9: differential-level actual shifted transport identity

mid_shifted_transport_differentials proves the cancellation in the full time-and-two-marks differential maps. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:29 UTC — N9: chain rule along the true shifted path

mid_shifted_path_derivative proves the chain rule including varying impulse A, under exact joint within-set differentiability. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:29 UTC — N9: actual primitive joint C1 regularity

mid_primitive_joint_reg proves actual shell primitive joint C¹ by checked M4. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:31 UTC — N8: exact conditional force budget in nonnegative integrals

mid_force_norm_budget and mid_force_lintegral_budget isolate the pointwise and integration algebra of the three missing means and complementary force. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:31 UTC — N9: physical annulus chain bound for arbitrary domain

mid_annulus_chain_bound_general extends the checked cutoff chain rule to any normed real domain, including both full phase marks. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:32 UTC — N9: actual raw annulus joint C1 regularity

mid_annulus_raw_reg proves the raw annular cutoff is C1 globally, including zero relative speed. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:32 UTC — N9: uniform raw annulus full pair derivative for legitimacy

mid_annulus_raw_grad_uniform gives the uniform rough bound needed by differentiation under a fixed-law mean, not used in quantitative estimates. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:33 UTC — N9: differentiate and continuously average under fixed transported law

mid_fixedlaw_reg proves continuity, phase differentiability and continuous phase derivative under a fixed finite transported law. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:33 UTC — N9: actual clamped annulus mean regularity

mid_annulus_mean_reg specializes generic fixed-law regularity to the transported initial profile. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:34 UTC — N9: centered annulus regularity for M4

mid_centered_annulus_reg verifies the centered annulus continuity and joint phase derivative continuity. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:34 UTC — N9: vector triangular primitive C1 by scalar components

mid_vector_tri_reg generalizes the checked M4 scalar time integral to Euclidean vector kernels without time differentiability of the integrand. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:35 UTC — N9: actual clamped impulse joint C1

mid_A_clamped_joint_reg proves the actual globally clamped impulse jointly C1 throughout full transport interval. Prior joint differentiability input is discharged. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:36 UTC — N9: measurable global clamp for transport kernels

mid_clamp_kernel_measurable derives global time and phase measurability from continuity on full transport interval. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:36 UTC — N9: genuine shifted correction measurable and transport differentiable

mid_raw_correction_actual_reg discharges exact raw certificate measZ and tdZ using the checked joint regularity of p and A. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:37 UTC — N9: identify all physical partial derivatives of a joint differential

mid_joint_derivative_partials derives the two velocity partial derivatives and first spatial derivative from the joint time and phase differential. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:37 UTC — N9: identify free derivative in full differential at endpoints

mid_joint_free_derivative compares the checked free characteristic derivative and the joint differential using uniqueness on Icc 0 T. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:38 UTC — N9: actual retained instantaneous force first rows

mid_retained_first_row gives joint measurability, exact centering, uniform first rows in both orientations and pointwise finite bound of actual retained R. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:41 UTC — N8: exact complementary force times shifted triple coefficient

mid_N8_marked_complement completes the conditional estimate weighted by the three-mark g and derivative coefficient. No union bound or maximum. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:41 UTC — N8: exact remaining marked force assembly interface

MidN8MarkedForceStatement is a definition of the precise remaining claim, not a proved theorem or new axiom. Multiple serious attempts at the one-piece proof time out at kernel elaboration; the complement, marked coefficient, pointwise force budget, and nonnegative integral budget are already independently proved. Take this statement explicitly in downstream assembly while revisiting. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:42 UTC — N9: actual retained impulse instantaneous velocity transfer

mid_retained_transfer combines the checked instantaneous first rows and derivative rows with IBP transfer; only the harmless shell count remains. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:42 UTC — N9: actual retained triple second norm

mid_retained_T_actual proves the true retained T second norm with the correct C sqrt(h) r^d and N^-1/2 G c^(-1/2+d) factors, modulo the precise M3 g second row. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:43 UTC — N7: exact covector to vector derivative-row conversion

mid_riesz_observable_rows preserves measurability, C2, all three derivative norms and exact scalar contraction. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:43 UTC — N9: true particle-path exact single triple cancellation

mid_shifted_triple_transport proves the exact formula along the actual particle flow given joint derivatives and free drift identities, which have separately been discharged for both physical kernels. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:43 UTC — N9: exact normalization of shifted path triple derivative

mid_raw_correction_sum_derivative transfers the individual derivatives through the genuine distinct triple sum, including endpoints, without approximation. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:47 UTC — N9: full physical shifted transport residual identity

mid_raw_shifted_residual now proves the exact D_N Z+T identity for the actual clamped primitive and impulse, actual characteristic and particle flows, with all regularity and derivative computations discharged. The theorem is unconditional under the existing frozen profile/frame/flow hypotheses. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:48 UTC — N8: true soft outer force including transition

mid_mutual_soft_outer_facts retains the soft cutoff transition in K^B, with the same exact pointwise and weighted-force bounds. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:48 UTC — N8: genuine soft outer force projection estimate

mid_N8_mutual_soft_actual extends the earlier sharp outer estimate to the true manuscript soft K^B; use this in final residual splitting. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:48 UTC — N8: exact soft mutual-force decomposition

mid_mutual_soft_split and mid_mutual_small_support respect both cutoff transitions and identify the exact inner and slow omitted components. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:49 UTC — N8: discarded slow force full velocity ball shell row

mid_slow_force_shell_row proves the B^(1+d) nu^3 row with dyadic count for the entire low-speed ball, not just the derivative transition. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:49 UTC — N8: physical inner and slow mutual force rows

mid_mutual_small_rows instantiates the exact inner and slow c^(1+d) and nu^3 B^(1+d) rows under the actual law. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:49 UTC — N7: identify vector kernel with primitive covector

mid_N7_covector_kernel is the exact Riesz identification of the physical N7 vector kernel with scalar covector difference. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:50 UTC — N8: measurable physical force components on three marks

mid_N8_marked_components isolates exact pointwise split and measurability, resolving the earlier elaboration obstacle. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:50 UTC — N8: close marked force coefficient estimate

mid_N8_marked_force_coefficient proves the entire earlier explicit MidN8MarkedForceStatement interface: exact complement, weighted j and mutual force rows, and all three missing means. Splitting physical components into separate theorem resolved elaboration timeout. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:51 UTC — N8: exact normalized singular distinct triple first norm

mid_triple_lintegral_normalized gains the exact N normalization for marked force terms. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:53 UTC — N8: normalized D A discrepancy summation from exact rows

mid_N8_DA_from_rows completes the exact marked force coefficient and normalized triple assembly, retaining N^(2-d)/3 after conditioning. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:54 UTC — N8: complete physical discrepancy derivative contribution

mid_N8_DA_actual specializes the full D A discrepancy assembly to the ACTUAL impulse derivatives and particle force. All analytic inputs other than uniform ordinary and weighted M3 g rows are discharged, with no fixed N-power loss. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:54 UTC — N8: true weighted shifted difference first row

mid_N8_weighted_difference_row integrates the actual covector difference along its complete velocity chord against an arbitrary measurable nonnegative force weight. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:55 UTC — N8: marked force and missing-means difference sum

mid_N8_marked_difference_sum integrates both marked j-force and missing mean difference terms against the actual shift, exact N cancellation and first weighted row. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:55 UTC — N9: finite-scale square integrability of distinct triple observables

mid_triple_bounded is the purely finite-scale boundedness and square integrability lemma; no rate is taken from its rough finite bound. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-25 23:55 UTC — N9: uniform arbitrary exponent loss for all lengths

mid_uniform_all_exponent extends the checked compact-family exponent replacement to every polynomially bounded length, with arbitrarily small N^eta loss. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:02 UTC — N8: dominated distinct triple summation

Checked the generic dominated distinct-triple norm estimate. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:03 UTC — N8: small mutual force summation

Checked the exact inner and slow mutual force row sums. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:03 UTC — N8: physical marked difference row

Checked the actual shifted marked difference estimate with the weighted M3 row explicit. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:04 UTC — N9: independent retained cancellation

Checked the finite-sum independent retained balance. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:04 UTC — N8: physical small mutual sums

Checked actual soft inner and slow terms under both original and translated laws. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:05 UTC — N9: centered soft outer rows

Checked the genuine soft outer kernel, centered row, and its zero velocity derivative. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:05 UTC — N9: uniform actual retained term

Checked the uniform full retained term estimate with arbitrary small power loss; only quantitative M3 first derivative rows are inputs. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:05 UTC — N9: physical independent residual identity

Checked the exact independent decomposition of the actual transport residual. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:06 UTC — N9: actual independent soft outer contribution

Checked actual unshifted soft outer force via centered T projections and zero velocity derivative. Exact source second row gives N inverse square root; M3 ordinary G row explicit. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:07 UTC — N9: actual shifted correction integrability

Both generic bounded triple and physical shifted correction integrations of first and second powers checked. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:07 UTC — N9: retained term integrability

Checked generic normalized finite triple and physical retained term measurability and first and second integrability. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:07 UTC — N9: first source row under exact centering

First source row under exact centering at most factor two, allowing unbounded integrable kernels. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:12 UTC — N9: exact four-mark reindexing

Checked conversion of the physical i,j,k; m force sum to the grouped i,j,m; k N6 and N7 form. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:12 UTC — N9: uniform common shift threshold

Checked that the original strict mid0 margin supplies the uniform translation smallness with fixed exponent approximation; no fixed power lost. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:13 UTC — N9: all four physical force pieces integrable

Checked annular, outer, inner and slow source integrability separately against the unmodified law, with their combined interface. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:13 UTC — N9: exact Z norm conversion to L U

Checked all four terms at the scale of L U, with at most fifth power of arbitrary loss factor. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:15 UTC — N9: actual centered omitted-force identity

Checked exact physical K minus E minus R equals the sum of genuinely omitted soft outer, soft inner and slow centered kernels. No hard cutoff replacement. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:15 UTC — N9: independent centered small mutual contribution

Checked first norm at exactly twice N D R; no additional loss from centering. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:17 UTC — N8: marked singular weights and mean rows

Checked both singular marked force row costs and uniform missing means without a pointwise singular force supremum. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:17 UTC — N9: physical centered inner and slow contributions

Checked both actual independent discarded source norms, with exact c and cubic velocity factors. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:18 UTC — N9: uniform actual shifted correction norm

Checked the actual Z second norm uniformly on the entire scale family at L U with arbitrary N^eta loss. Only the exact M3 ordinary derivative rows and fixed-scale regularity remain explicit. Dependency replay of all N8/N9 roots 454 modules, 0 failures. Lean exit 0; #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:24 UTC — N9: physical shell source integrability

Checked actual source measurability and square integrability for every radius, including the totalized nonpositive branch. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:24 UTC — N9: actual uniform B real norm

Checked real and extended second norm equality and uniform actual B norm conversion. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:25 UTC — N9: phase partial derivative measurability

Checked the three phase partials of a continuous pair kernel by the parameter derivative theorem. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:25 UTC — N9: true independent marked pair bound

Checked actual K_ij minus 2 E_i contribution using T0/T1 and the exact ordinary and weighted M3 rows. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:25 UTC — N9: exact physical raw data

Defined the exact P Z W interfaces and fixed-scale legitimacy predicate. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:26 UTC — N9: physical fixed-scale legitimacy

Checked all fixed-scale physical obligations except integrability of the exact shifted residual E2, now the single explicit input. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:26 UTC — N9: admissibility and finite inactive scales

Checked eventual physical scale admissibility and zero correction legitimacy for inactive particle numbers without changing the source. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:27 UTC — N9: certificate from eventual physical data

Checked guard construction, all structural fields and uniform norm inheritance, preserving the original all-N certificate. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:27 UTC — N9: actual Z evaluation on true time interval

Checked equality of the globally clamped raw correction with the physical shifted primitive. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:28 UTC — N9: actual physical certificate reduction

Checked full guarded physical certificate from actual Z and W bounds already proved modulo M3, eventual shifted residual integrability and uniform physical residual estimate. Independent residual integrability, P first/tail, source norm, all scale and guard obligations discharged. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:34 UTC — N9: real first-norm assembly

Checked conversion from finite extended absolute first norm, probability L1-L2 comparison and five-piece real first-norm assembly. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:34 UTC — N9: force triple measurability and integrability

Checked arbitrary measurable two-mark derivative/force triple sums and bounded-pair square-integrability. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:34 UTC — N9: physical small force measurability

Checked both exact soft small-force kernels and their centered counterparts. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:35 UTC — N9: independent five-term AE identity

Checked the exact independent residual decomposition almost everywhere on the true product law, with actual soft outer, inner and slow means. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:35 UTC — N9: independent averaged shell first norm

Checked actual averaged shell hint integrability and h inverse square root r^d bound from the closed M1 theorem. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:38 UTC — N9: exact frozen conclusion from physical inputs

Checked exact lemma_mid conclusion using actual kernels and law, no abstract certificate inputs. The quantitative physical Z/W bounds are already checked modulo M3; residual assembly still remains. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:39 UTC — N9: independent uniform scale algebra

Checked all independent residual powers with at most cubic arbitrary loss Q, including D absorbed by r^d. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:39 UTC — N9: shifted density measurable

Checked measurability of the actual shifted density for continuous p/A and measurable physical F/U/R and discrepancy. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:40 UTC — N9: exact shifted force split

Checked physical complementary-label decomposition for both differences, with three missing means and the true soft outer, inner and slow mutual terms. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:44 UTC — N9: complete fixed-scale independent residual

Checked all five actual force/averaged-shell terms and their summed first norm, with only primitive ordinary and weighted M3 rows explicit. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:44 UTC — N9: uniform complete independent residual

Checked complete E1 uniform first norm at exact midRawResidualScale with arbitrary power loss and exact shell count control. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:45 UTC — N9: measurable physical shifted density and AE identity

Checked all actual physical input continuity/measurability and equality to the true transport residual almost everywhere. Arbitrary flow values on collisions do not matter. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:45 UTC — N9: shifted density bound discharges integrability

Checked that the single actual extended first-norm estimate discharges both E2 integrability and its real uniform star norm. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:45 UTC — N9: exact physical E1 and E2 assembly

Checked sum of uniform norms, unchanged loss exponent, and all real residual legitimacy from physical norm estimates. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:46 UTC — N9: frozen conclusion from single shifted density bound

Checked exact frozen conclusion, replacing the separate shifted integrability and real residual requirements by the actual measurable density first norm. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:46 UTC — N9: closure from M3 rows and shifted density estimate

Checked frozen conclusion from the exact M3 primitive rows and only the quantitative physical shifted residual density estimate. Independent residual, cutoff, finite-N, all integrability and measure obligations now discharged. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:47 UTC — N9: exact eleven shifted density components

Checked all eleven true physical density components pointwise, using three marked missing means and both genuine soft transition terms. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:47 UTC — N9: exact finite sum of shifted terms

Checked interchange of eleven components and normalized distinct triple sum and finite first-norm triangle bound. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:47 UTC — N9: actual physical E2 part interface

Checked normalized eleven physical components and equality to actual shifted residual density at a fixed admissible scale. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:52 UTC — N9: finite E2 uniform term assembly

Checked finite eleven-piece extended first-norm assembly; a finite parameter-independent sum of constants, no additional N loss. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:53 UTC — N4: uniform physical shifted impulse second norm

Checked normalized actual g+ U on uniform compact family at exactly midU, modulo the three M3 rows. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:53 UTC — N8: exact physical small force and U part evaluation

Checked indices 9, 10 and 2 evaluation at the exact N^-2 normalization. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:54 UTC — N9: generic shifted sum measurability and finite norms

Checked physical translated differences and direct shifted values, measurable and square integrable under finite-scale bounds. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:54 UTC — N9: positive raw residual budget

Checked all scale terms nonnegative and midU bounded by the full residual budget. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:55 UTC — N8: uniform exact inner and slow E2 pieces

Checked physical parts 9 and 10 uniformly at the actual raw budget, with only M3 ordinary first row. Sharp inner radius and cubic velocity factor preserved. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:55 UTC — N9: stronger exponent approximation interface

Checked uniform polynomial-length exponent replacement with d minus d0 bounded by arbitrary eta and polynomial lower exponent at least one. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:55 UTC — N8: exact physical DA component

Checked part 3 matches the already-verified physical D A term exactly at N^-2 normalization. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 00:56 UTC — N8: exact DA residual scale arithmetic

Checked the full force derivative scale algebra; the complementary N^(2-d)/3, weighted first row and velocity factors retain exact exponents. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:03 UTC — N5: compact-scale coefficient algebra

Checked exact N5 coefficient bound with arbitrary exponent loss only. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:04 UTC — N5: uniform actual spatial norm

Uniform physical spatial N5 second norm conditional on displayed quantitative M3 rows. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:05 UTC — N5: uniform actual drift norm

Uniform physical drift N5 second norm conditional on displayed quantitative M3 rows. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:06 UTC — N8: exact marked density components

Both exact marked physical parts identified with shifted triple statistics. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:06 UTC — N8: actual marked force facts

Actual centered regularized marked force measurable and bounded. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:07 UTC — N7: complementary tuple reindexing

Distinct physical four labels equal injective tuple statistic exactly. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:08 UTC — N6: exact centered force split

Physical centered force equals the inner and outer centered kernels. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:08 UTC — N8: DA component measurability

The actual DA component is measurable, using checked primitive regularity. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:09 UTC — N5: exact drift and spatial components

Exact physical N5 components match shift statistics (spatial sign retained). Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:10 UTC — N9: physical part L2 to L1

Generic physical part uniform second norm implies uniform extended first norm without any N loss. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:12 UTC — N6 and N7: exact physical complement

Actual complementary forces exactly split into grouped inner and ordered injective outer statistics. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:12 UTC — N6 and N7: physical complementary definitions

Separate physical inner and outer definitions and exact component identity for both source choices. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:13 UTC — N8: both marked parts at uniform budget

Parts 6 and 7 physically measurable, extended first norms satisfy exact residual budget with arbitrary N^eta and quantitative M3 weighted rows. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:13 UTC — N4: generic fixed shifted impulse legitimacy

Bounded measurable physical shifted impulse gives square integrability. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:14 UTC — N5: fixed-scale drift and spatial legitimacy

Both physical N5 parts measurable and square-integrable from crude primitive boundedness. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:15 UTC — N6: exact inner complementary scale algebra

Fixed-scale N6 estimates bounded by exact first residual-table budget with arbitrary losses. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:16 UTC — N6: compact-scale actual grouped inner bound

Both physical grouped inner terms receive the exact uniform extended L1 bound, only the M3 derivative rows explicit. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:19 UTC — N5: physical drift and spatial L1 bounds

Parts 0 and 1 now at exact uniform raw residual budget, measurable and extended L1; quantitative M3 rows explicit. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:19 UTC — N4: actual U part fixed-scale legitimacy

Actual U part measurable, integrable, square-integrable with crude primitive bounds only. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:20 UTC — N4: actual impulse part uniform L1 bound

Part 2 at exact uniform raw residual budget from the already checked actual N4 L2 theorem. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:21 UTC — N7: exact outer projection scale algebra

Seven physical coefficients with 192 projection factor bounded by exact mid2Second using only arbitrary Q losses. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:21 UTC — N8: exact soft mutual scale algebra

All four soft mutual squared terms absorbed into the raw residual budget with arbitrary Q losses. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:27 UTC — N8: DA real-to-extended envelope

Actual weighted DA terms converted to the exact residual budget in extended first norm. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:28 UTC — N8: exact physical DA term bound

Fixed physical part 3 measurable and bounded by the checked actual DA estimate with precise M3 rows. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:28 UTC — N8: exact soft mutual physical component

Physical part 8 equals the checked shifted soft mutual statistic exactly. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:32 UTC — N9: second-moment to raw L2 bound

Generic real L2 bound from genuine physical square moment. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:33 UTC — N7: precise primitive row interface

Explicit actual vector-gradient M3 rows, with p rows only for sourceJ=true. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:33 UTC — N9: bundle exact primitive inputs

Explicit M3 row interfaces matching the checked physical theorems; no assertion of their truth and no frozen statement change. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:34 UTC — N9: seven physical parts assembled

All seven proved terms are integrated; only actual parts 3,4,5,8 remain as exact hypotheses, not axioms. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:35 UTC — N9: frozen conclusion from M3 and four parts

Exact unchanged conclusion of lemma_mid now follows from explicit M3 inputs and four remaining physical part bounds; all seven checked pieces included. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:36 UTC — N7: exact physical outer square identity

Actual complementary second moment unfolded once with exact product-law statistic. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:36 UTC — N6 and N7: normalized tuple legitimacy

Measurable tuple and grouped inner statistics, square integrability of bounded outer statistics. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:37 UTC — N8: fixed soft mutual legitimacy

Actual physical part 8 measurable and square-integrable with crude primitive bounds only. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:38 UTC — N6 and N7: physical complement legitimacy

Both actual complementary parts measurable; true outer square-integrable under the reference law. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:38 UTC — N6 and N7: complementary physical L1 assembly

Exact physical inner L1 and outer L2 estimates imply each complete complementary part at the raw residual budget with no loss. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:39 UTC — N9: narrow complementary remainder to outer L2

Only actual DA and soft mutual parts plus two precise outer L2 estimates remain alongside M3; all other pieces now combined. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:40 UTC — N7: exact outer L2 scale conversion

Second moment at the N7 table bound converted to the exact raw residual L2 budget. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:41 UTC — N9: frozen conclusion from M3 and narrowed remainder

Exact frozen conclusion from explicit M3 rows, DA and mutual parts and both outer second norms. N6 and complement legitimacy are fully discharged. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:42 UTC — N7: uniform first-mark outer norm

Exact physical first-mark outer complementary second norm at raw residual budget, with precise explicit M3 rows and arbitrary N^eta only. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:43 UTC — N7: uniform second-mark outer norm

Exact physical second-mark outer complementary second norm at raw residual budget, retaining every projection column and explicit M3 rows. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:43 UTC — N8: uniform DA rate specialization

DA fixed rates converted to uniform polynomial budget with arbitrary N^eta, including the c^-tau factor and d variation. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:44 UTC — N8: physical DA uniform L1 conclusion

Part 3 now fully measurable and at the exact uniform extended first-norm residual budget from the explicit M3 rows. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:45 UTC — N8: uniform actual soft mutual norm and L1

Part 8 now at exact uniform residual budget, including real L2 projection estimate, and measurable extended first norm on the product law. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:45 UTC — N9: all eleven physical residual parts assembled

Actual shifted density bounded at the exact raw residual scale with only MidResidualM3Data explicit. No missing residual term, no fixed N-power loss. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:46 UTC — N9: exact midpoint conclusion from M3 alone

The exact frozen conclusion follows using only the M3 primitive bundle, actual reference frame and frozen scale/profile/flow hypotheses. All N3-N9 analytic and structural estimates are discharged. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

### Dot P — 2026-12-26 01:47 UTC — N9: exact frozen argument list with only M3 remaining

lemma_mid_frozen_of_M3 has the original frozen argument list and unchanged conclusion plus the explicit M3 bundle for any actual characteristic frame; frame existence is discharged by proved exists_vlasovFrame. MidResidualM3Data names the remaining quantitative and regularity rows: base g L2 G, H L2 M2, H first column M1, g row D and weighted r^d; spatial and drift rows G/h,M2/h,M1/h; marked H row M1 and weighted h r^(-1+d); grouped inner first/second derivative rows M1 and (h/r)M1; outer first/second derivative L2 rows M2 and (h/r)M2, second column (h/r)M1, primitive rows D,M1 for the second mark. These are the exact M3 interfaces from eq:grad and its further derivatives, owned by the main team. Frozen lemma_mid is not edited: once M3 data is available use this one closing theorem. All eleven components, the independent residual, truncation, transport and integrability are proved; there is no remaining N3-N9 gap. No new axioms, placeholders or fixed exponent losses. Lean exit 0; all declarations #print axioms [propext, Classical.choice, Quot.sound].

## 2026-12-26 01:49 UTC — Dot P, N3–N9 completed modulo M3; next queue ownership checked

- Exact closing adapter: `RieszChaos.ProofsB.lemma_mid_frozen_of_M3` in `ProofsB/Mid/MidFrozenM3Closure.lean`, proof commit `80d9aa065d35718a21bba09377052de9e192b9d4`. It takes the original frozen arguments and the one explicit M3 data bundle for the characteristic frame. Frame existence itself is proved (standard axioms). All eleven physical residual components, including the genuine soft cutoff and omitted means, and the independent residual, actual shifted-path differentiation, measurability, finite-scale integrability, uniform scale algebra, truncation and final uniform residual conclusion are checked. No residual or probability estimate remains as an explicit hypothesis.
- The **sole remaining input** is `MidResidualM3Data` in `MidResidualM3Data.lean` (base, spatial, drift, marked, inner, outer), whose exact row statements concern the actual shell primitive and both mark derivatives. Main-team ownership of M3 / eq:grad and its further velocity derivatives was confirmed by Team A's 16:05 orders. Once this data is provided, `lemma_mid_frozen_of_M3` can close the frozen theorem directly; no statement change or new axiom is needed.
- Frozen `lemma_mid` statement text (extracted from `theorem lemma_mid` through its type) has identical SHA256 `8ff422d26319895a4b93e4383becc498b0492bb2092ab90eaf3fb5a731f296d9` on `origin/main`, `origin/team-b/main`, and this branch. The Team B merge refactored the scale declarations into separate files; it did not alter the frozen theorem. P's proof files contain no new sorry/admit/axiom.
- **Next queue:** none of the three proposed next nodes is unowned/open on the working branches. W2 reports exact `dense_corollary_proof` and `variant_tv_proof` on `origin/dot/w2` (`f3f9b354b79dcf2affce4b6b5ff820a619a69564`); W1 reports exact `w1_theorem_variant_finite` on `origin/dot/w1` (`e7a9b3f47a601f1acb84a4f40f99b6f0ba7f518d`), all reportedly built and standard-axiom checked, pending chief integration. Team C is actively proving the supercritical information estimates (`44c1d9f494b84033784ecff0bb85e075757b8222`). P will not duplicate those assignments or start any reserved main/thermal/general-field work. The first available next step is the M3 adapter upon its publication on `main`, or new chief orders.

- **Final reproducibility check, 01:50 UTC:** Lean 4.37.0 (8ace68f13a4e75a6379035dc8cb6366221ca8c1d), Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. Dependency-aware replay of MidFrozenM3Closure and MidM3OuterPendingClosure traversed 644 modules, 552 cached, 92 rebuilt: DONE 644 FAILED 0, exit 0. Every rebuilt module used lean -DautoImplicit=false -DrelaxedAutoImplicit=false -j1 -o <olean> <module>.lean. Independent comparator `example (M3 : <universal actual M3 row premise>) : type_of% @RieszChaos.lemma_mid := by intro α T f hα1 hα2 hf K sc scData hd χ hχ S hS; exact lemma_mid_frozen_of_M3 hα1 hα2 hf K sc scData hd χ hχ S hS (M3 hα1 hα2 hf K sc scData hd χ hχ)` passed with exit 0. Post-replay #print axioms of lemma_mid_frozen_of_M3 and exists_vlasovFrame each gives [propext, Classical.choice, Quot.sound], exit 0. No proof-file sorry/admit/axiom declaration and no statement edits.

## 2026-12-30 — Team B assignments after integration candidate

- Merged `claude/inspiring-albattani-2p5tir` at `742d10e7629fbab6705c6a8d2c35246b9d462695` by fast-forward; no conflicts. Two local full/elab build attempts failed only while creating artifacts with system error 122 (`EDQUOT`; examples `VarSup.PosteriorGood` and `E4Inc.E4IncPhysicalKernelFacts`), not with a source-level Lean error. Reclaimed the generated `build/ir/RieszChaos` tree twice (5.7 GB, then 5.3 GB), preserving sources, `.olean` files and member work; no further root build is running so the members keep the remaining quota. Full root verification is therefore NOT established locally; the chief's separate rebuild remains authoritative. Main `6f5b9fe7c3f46d24ddd434a3fda8b122beda52fc` is fetched but intentionally not merged yet under the 14:31 order “integration candidate, NOT yet verified; later main”.
- `smya9hu3g` (8 members, deepseek): m1 D1/D2 and B3; m2 one-row S3; m3 A4 and one-row S9/S10; m4 B1/B2/B4 with zero remainders; m5 S10/S11 assembly; m6 G1/G2; m7 G3/G4; m8 theorem_soft uniform-family design only. Two members on G1-G4 and one on theorem_soft respect the stated limits. No theorem_soft Lean code before the chief answers.
- D1-D3 precede B1-B4. Every conditional result must be called partial with its numbered-job hypotheses; no S5(ii), S10, S11, eq:transcost or lemma_sign closure is claimed at assignment.

## 2026-12-30 — D3 for S3 CLOSED: one-row good-event probability

- Code `df9a1213a9de16d69ee083f12d8e4bac1480d68e`: accepted and integrated `smya9hu3g/m2` as `ProofsB/S3/GoodRow{Defs,Assembly,Main}.lean` and one root import. `prediction_good_probability_row` has exactly the A3 one-row hypotheses and arbitrary exponent D; no `α ≤ maxSubcriticalAlpha` and no fixed power of N lost.
- `PredictionGoodRow` is the fixed-row event; `predictionGood_iff_forall_rows`/`_fin2` recover `PredictionGood` as its conjunction over the two rows. `PredictionInputsRow` is discharged only by the uniform S1 bracket theorem and five official fixed-row S2 theorems. The two-row corollary recovers the old range.
- Checks: independent strict rebuild of all three modules; production-only direct rebuild after restoring the quota-lost unmodified `GoodAssemblyAux`; all 12 declarations print exactly `[propext, Classical.choice, Quot.sound]`. No sorry, custom axioms, heartbeat overrides or frozen-statement edits. All 12 declaration blocks were byte-compared with the submission. Full root verification remains unestablished locally because of EDQUOT, as recorded above; this is a completed D3 job only, not S9/S10/S11 or lemma_sign closure.

## 2026-12-30 — G4 counting CLOSED; G3 cofactor/cycle algebra compiled

- Code `c8f2c103f1ea40bec6301f237e34cbf41ebbd2a5`: accepted and integrated `smya9hu3g/m7` as `ProofsB/Sign/G3Block.lean`, `G3Cofactor.lean`, `G4Counting.lean` with two root imports. G4 proves for both rows `D h²≤1`, `D h²/N≤(b'/h)²` eventually, their `IsLittlePower` forms, and `N^l(D h²/N)^(v+l-1)≤(b'/h)^v` for `v≥2` with eventual constant 1, plus `signG4_after_ibp`; exact exponent arithmetic, no power loss.
- G3 is **partial**: block factorization/inverse, off-diagonal block paths, isolated-block inverse, determinant/cycle expansion, cofactor/logdet/inverse derivative paths and block-diagonal inverse are proved. G1/G2 analytic majorants and the realized `D_e`/adjoint, b'/h density/score bounds, full product-rule accounting, forest integration/summation and frozen `lemma_sign` remain open.
- Checks: independent strict rebuild of all three modules and production-only direct rebuild; all 67 public declarations print exactly `[propext, Classical.choice, Quot.sound]`, and all 68 declaration blocks including the private helper are byte-identical to the submission. No sorry, custom axioms, heartbeat overrides or frozen-statement edits. Full root verification remains unestablished locally because of EDQUOT.
- Infrastructure: the project-local Mathlib `build/lib/lean` cache was removed during member quota recovery; source and `lake-manifest.json` are unchanged. Direct checks now use the same pinned Lean/Mathlib 4.37.0 installation under `/opt/mathlib`, which is present on `LEAN_PATH`. The large cache has not been restored while quota pressure persists; this is separate from the accepted proofs.

## 2026-12-30 — G1/G2 partial graph and adjoint support

- Code `3dc37360309f73eebeba90515d7d482923caf87e`: accepted and integrated `smya9hu3g/m6` into seven `ProofsB/Sign/G1*`/`G2*` modules, split at declaration boundaries. Rooted weighted-tree majorants are closed under products/attachment/branching/merging/step convolution; the scalar update chain rule and `PredictionGood` link-weight row bound are proved. G2 adds block/cofactor/cycle algebra and smooth `regInv`/adjoint/Piola identities.
- Checks: independent strict rebuild of all five submitted modules and seven production modules; all 86 declarations print exactly `[propext, Classical.choice, Quot.sound]`, with all declaration blocks byte-identical. No sorry/custom axioms/heartbeat overrides. The `regInv` results assume `hcut` globally and are NOT a genuine cutoff away from the good event. Actual-path C1/C2 regularity, eq:links instantiation, repeated derivatives, endpoint-map determinant/smallness, good-event/complement IBP and lemma_sign remain open. Full root verification remains quota-blocked locally.

## 2026-12-30 — D1/D2 and abstract B3 commutation

- Code `4a52383b53d5c4b276bee26c38d026de4cbcc0d2`: accepted and integrated `smya9hu3g/m1` as `ProofsB/S10/Corrected/{Defs,Transport,Commutation}.lean`. `mathcalTs` now includes base-time `derivWithin` exactly as A1; `predictionJK` carries constant K. The independent characteristic gives the pure kick `D_zΦ·(0,Δ)` with no additive remainder, and `𝒯(s+u)=0`. The zero-remainder JK variation interface is defined separately from the legacy operator.
- Abstract one-sided differentiation under interval integrals, Newton-mark fderiv interchange and the FTC identity `𝒯(∫g)=∫𝒯g−g(s,0)` are proved with explicit analytic hypotheses. Checks: independent strict rebuild and production-only direct rebuild; all 30 declarations print exactly `[propext, Classical.choice, Quot.sound]`, with byte-identical declaration blocks. Actual tested/background successor instantiation remains partial pending C3 mark/base-time/offset regularity; no B3/B4/S10/S11/lemma_sign closure is claimed.

## 2026-12-30 — A4 and one-row S9 CLOSED; S10 row control partial

- Code `79af630c865d62f1e67134314aea8293ae408984`: accepted and integrated `smya9hu3g/m3` as `S9/A4VlasovFrame.lean`, `S9/RowAdapter.lean`, `S10/RowControl.lean`. `isVlasovFrame_of_characteristic` follows by forward/backward ODE uniqueness and measure transfer. `S9JInputRow` has fixed-row `le_H`, `eqJ_first`, `eqJ_weighted`; `s9JInputRow_proved` needs only `IsRieszExponent`, one sign row and `row.d≤2-α`, with Coulomb and frame-free forms. No `maxSubcriticalAlpha`.
- S10 is partial: `PredictionGoodRow` H/J controls, `eq_trpred_good_row` and exact r=0 fields `B1W_mean`, `B0W_mean` plus integrability are compiled. Remaining: r=1 leaf/diagonal and both-row `R1Good` adaptations, `Kforce_rpow43` removal of the alpha cap, allR/tail `PredictionGoodRow` event/probability and moment inputs, and B2/B4/S11 assembly. These are NOT discharged by the one-row S3 theorem (its implication direction is wrong for the legacy both-row consumers).
- Checks: independent strict rebuild, restoring only the quota-lost unmodified dependencies `MicJVelFlowBasic`, `R1LeafQ`, `S10RowsR0Pieces1`; production-only direct rebuild; all 18 declarations print exactly `[propext, Classical.choice, Quot.sound]` and are byte-identical to the accepted sources. Two r=0 proofs use declaration-local heartbeat 700000, below the limit. No frozen edits or new root-build claim.

## 2026-12-30 — theorem_soft uniform-family design (design only)

- `harness/PLAN-SOFT-UNIFORM.md`, commit `23440b86968c183b6a0cb4afa63c7af87f79c6c2`: accepted `smya9hu3g/m8` after revisions. This is a source audit and proposed work plan, **not a proof or authorisation to code**. T0 horizon constants, the regularised frame T1a, profile replacement, regularised softerror, sharp fourth moment, and forward/reverse CLT/assembly remain new jobs.
- The invalid exact-frame application is replaced by `KernelSoftVlasovFrameOn` using `kernelVlasovField (regularisedKernel ...)`. The audit now includes projection/stopping σ<1/6 sites and corrects `N^{-(2-3σ)}` to σ<2/3 (with σ<1/3 sufficient). Exact-Coulomb factors are not reused for σ≥1/6; the regularised scale decays exactly on σ<1/3.
- T0 gives an explicit horizon from σ,T0,χ,B before f,fd,M: the formula in the plan proves `σβ(T)≤γ/4<γ/2`, `C4σT<δ4<2δ4` and `T≤c_rev`, with T0>0. T5b feeds T2/T5a/T6; T6 consumes forward T2/T3 and conditional F1; T7 joins forward/initial-layer process limits and TV. `SoftTheoremConclusion` has no identified false clause; Gaussian identification, degenerate N, initial-layer fallback and TV boundaries are addressed.
- No Lean files or production proof edits; no compilation was appropriate for this design-only deliverable. Earlier reviewer objections (frame, missing forward chain, horizon and exponent) are resolved in the accepted revision, but chief approval is still required before implementation.

## 2026-12-30 — three S11 regularity fields CLOSED (S11 still partial)

- Code `a8435bba876d50d4c0bca713a0336e1538433101`: accepted and integrated `smyabjbks/m2` into seven `ProofsB/S11/Fields` modules. `m2_tiny_regular_proved`, `m2_tiny_delta_proved` and `m2_soft_regular_proved` use only the official BaseProfile/frame/cutoff/row/α/`row.d≤2-α`/time (and C0) hypotheses; no pending S9/B4/S5-uniform or `maxSubcriticalAlpha`.
- `tiny_delta` preserves the exact `N^η` shape and absorbs `N^{-96}` into `N^{-1}`. `soft_regular` proves nonnegativity, measurability, integrability and omitted-j update invariance for `sourceRow`/`trpredSoft`. D1/D2 legacy mismatches are unchanged and reported.
- Checks: independent strict rebuild of all six submitted modules and seven production modules; all three main theorems print exactly `[propext, Classical.choice, Quot.sound]`. All 56 declaration blocks are byte-identical after splitting `SoftSupport` at its invariance section. A separate `AuditShapes` inserts all three proofs into the exact `S11Input` field statements without casts. No sorry/custom axioms/heartbeat overrides/frozen edits.
- Remaining: `row_background`, `bare_decomp`, `integrable_LT`, `interval_integrable_LT`, `integrable_bare_term`, `interval_integrable_terms`, `interval_integrable_source_soft`, `good_complement`, full S11Input and `eq:transcost`. This is a completed fallback of three fields only.

## 2026-12-30 — new orders: uniform S3 and initial SoftUniform jobs

- `smyacyn3h` (3 members): m1 proves `prediction_good_probability_row_uniform` with eventual threshold independent of `s∈[0,T]` and checks corresponding S1/S2, S9 and S10 quantifier order. m2 proves abstract sharp fourth moment T4 (`R^4 + N^{-2}R^2L^2`) only. m3 builds the regularised `KernelSoftVlasovFrameOn` interface and existence/uniform bounds T1a only. No T5a, F1-F3, T6 or T7 and no T1b yet, per the chief's 16:28 order.
- `smyabjbks` replacement split continues S10 one-row moment/allR-tail and S11 remaining fields. `tiny_regular`, `tiny_delta` and `soft_regular` are now integrated (`a8435bba8`, report `4c0cc704d`). The original endpoint counterexample remains under review. All work uses targeted builds and preserves Mathlib artifacts and `lake-manifest.json`.

## 2026-12-30 — partial one-row S10 moments, all-r/tail and assembly

- Code `4120dd27a`: `ProofsB/S10/OneRow/` proves fixed-row good-event measurability and row sums, single-exponent `all_r_mean_field_row_probD`/`tail_mean_field_row_probD`, their eventual forms from `prediction_good_probability_row`, the full analytic `S10RowMomentInputs` at `p=4/3`, `KΔ=0`, and `R1MomentInput_proved_of_hd2` without `maxSubcriticalAlpha` or `S9JInput`.
- `S10RowInputs_of_components_row` and `eq_row_of_components_row` are explicitly **partial**, not B2/S10 closure: the only remaining non-official input is `S10RowR0R1RowInputs`, exactly `B1W_mean`, `B0W_mean`, `B1B0W_mean`. The three corresponding integrability fields use the already-proved production theorems directly.
- These are fixed-`s` results. The chief's new `∀D, ∀ᶠN, ∀s∈[0,T]` uniformity requirement is not claimed; `smyacyn3h` is proving the uniform S3 threshold separately. Full S10, S11, `eq:transcost`, B1 and `lemma_sign` remain open.
- Checks: independent strict rebuild of all 13 submitted modules and all 27 submitted proof declarations, then strict production build of all 14 integrated modules (the 490-line r=1 proof split into a 449-line core plus wrapper); all 28 integrated proof declarations print exactly `[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits. Targeted builds only, as ordered.

## 2026-12-30 — uniform one-row S3 CLOSED; uniform S9/S10 row-control adapters

- Code `db4ee0c63`: `prediction_good_probability_row_uniform` in `ProofsB/S3/GoodRowUniform.lean` has exactly `∀D, ∀ᶠN, ∀s∈[0,T]` under the official one-row hypotheses and no `maxSubcriticalAlpha`. The proof uses a common time-independent threshold, ending at `52N³exp(-N^predDelta)≤N^(-D)`; this is not a quantifier reordering. `predictionInputsRow_of_S1_S2` was already time-uniform.
- `ProofsB/S9/{UniformExpect,UniformGeneral,RowUniformAdapter}.lean` and `ProofsB/S10/RowControlUniform.lean` provide the corresponding uniform S9 record/adapters and row-control/r=0 statements with time-independent constants and thresholds. `S9JInputRow.of_uniform` recovers the fixed-time interface. `RowControl.lean` remains tracked in the merged Team B tree and is used unchanged.
- This closes the chief's short uniform-S3 job, not full uniform S10/S11. The fixed-`s` OneRow allR/tail/moment statements, the three remaining S10 mean bounds, B1/B3, S11, `eq:transcost` and `lemma_sign` remain open.
- Checks: independent strict rebuild of all five submitted modules and all 20 declarations, then strict production rebuild; every declaration prints exactly `[propext, Classical.choice, Quot.sound]`, and the exact uniform target type elaborates. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits. Targeted builds only.

## 2026-12-30 — SoftUniform T1a CLOSED: regularised frame and uniform bounds

- Code `8cb583ac0`: four `ProofsB/SoftUniform/T1a*` modules define `sun_KernelSoftVlasovFrameOn` with identity, composition, joint C¹ forward/backward, the `kernelVlasovField` ODE and both measure pushforwards. `sun_exists_regularisedFrame` constructs a frame for every `N` from `exists_regularisedTransportFlow`, `rkFieldDeriv` regularity and CoulombCutoff timedep-flow C¹ results; the exact `vlasovField 2` frame is not used. Degenerate cutoff `d=0` is proved separately.
- `sun_regularised_field_derivative_bound_of_chi` gives one `D(χ)` with `‖rkFieldDeriv‖≤D/d_N³` for every SoftSetup and `N`. Forward/backward Lipschitz/fderiv constants are `exp(max 1 (2B.field_lipschitz)T0)`; the two-sided Taylor remainder is `(B.field_lipschitz/2)|r'-r|³|v₁-v₂|` under `B.field_lipschitz|r'-r|²≤1`. Generic transport, mass/probability and monotonicity lemmas are included.
- This completes only T1a, not T0/T1b/T2/T3 or theorem_soft. T4 is still running; T5b/T0 follow the permitted order. The new 17:17 requirement for reversed-propagator T2/T3 is recorded for those future jobs.
- Checks: independent strict rebuild and strict production rebuild of all four modules; all 52 theorem/lemma declarations print exactly `[propext, Classical.choice, Quot.sound]`. All files are below 450 lines. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits. Targeted builds only.

## 2026-12-30 — characteristic endpoint counterexamples CLOSED; B4 ambient blocker retained

- Code `38ed206ae`: `ProofsB/S10/Counterexample/` proves that `h0`, `hTu` and `hTs` are independent of `IsVlasovCharacteristicFamily`. The clamped free flows are continuous characteristic families with unequal one-sided slopes at `t=0` and `t=T+1`, hence ambient `deriv=0` differs from the nonzero Vlasov field. The translated-Gaussian defect, dilation `μ=u^(2/(α+1))`, time shift and off-strip modification give the `hTs` counterexample, with an admissible `α=3/2` corollary.
- The 1059-line submission was split at declaration boundaries into `CornerDilation`, `CornerDerivative`, `CornerGaussian` and `CornerTs`, plus `BoundaryCounterexample`; all are below 450 lines and all 30 declarations print exactly `[propext, Classical.choice, Quot.sound]` after independent and production strict builds.
- Scope: this is a counterexample package, not B1/B2 closure. The ordered-box `HasDerivWithinAt` formula does not supply the ambient `deriv` used at off-strip corners. The B4 ambient endpoint blocker remains; no unconditional two-sided `mathcalTs` corner estimate is claimed without a justified one-sided parameter-domain interface.
- The original eight-member run is now ended with seven accepted solutions. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits; targeted builds only.

## 2026-12-30 — new S10/S11 replacement run; T4 still active

- `smyaewcck` (4 members, 1600 calls, 360 minutes): m1 proves the final one-row S10 r=1 `B1B0W_mean` and packages the three pending mean fields using the proved uniform r=0 adapter; m2 takes S11 `row_background`/`bare_decomp`; m3 takes the five S11 integrability fields; m4 takes S11 `good_complement`. All use the new uniform S3/S9 inputs and preserve exact N powers. Full B2/S10/S11 is not claimed at assignment.
- `smyacyn3h` m2 continues the abstract sharp fourth-moment T4. Uniform S3 and T1a are integrated and pushed. T5b/T0 wait for T4; no T5a/F1-F3/T6/T7 or reserved work is started. Future T2/T3 must include the reversed propagator per the 17:17 order.

## 2026-12-30 — S10 three mean bounds CLOSED; fixed-s one-row assembly closed

- Code `0547182e0`: `s10RowR0R1RowInputs_proved` and `s10RowR0R1RowInputs_uniform_proved` discharge `B1W_mean`, `B0W_mean`, `B1B0W_mean` from official one-row hypotheses, with no `maxSubcriticalAlpha`, both-row S9 input or both-row good event. The r=0 fields use the proved uniform adapter; the r=1 path adapts leaf/diagonal estimates to `R1GoodRow`, uses the uniform S9 record and S3 probability, and has a genuinely time-uniform `L^{4/3}` moment.
- `M1S10ClosureRow.lean` adds `S10RowInputs_of_components_row_proved`, `eq_row_of_components_row_proved` and their large-n forms: the old three-field pending interface is now discharged, so the **fixed-s** one-row S10RowInputs and eq:row assemblies are closed. Diagonal bad-event absorption uses `D=3M+4η+16`; no fixed power of N is lost. Integrability fields were untouched.
- This is not yet full uniform B2/S10: the uniform three mean bounds are proved, but the earlier fixed-s allR/tail bounds and `S10RowMomentInputs` still need a common `∀ᶠN,∀s∈[0,T]` assembly. S11 fields continue in `smyaewcck`; T4 continues in `smyacyn3h`.
- Checks: independent strict rebuild of all ten submitted modules and all 25 declarations, then strict production build of those plus the closure wrappers; all 29 declarations print exactly `[propext, Classical.choice, Quot.sound]`. Every file is below 450 lines. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits. Targeted builds only.

## 2026-12-30 — SoftUniform T4 CLOSED: abstract sharp fourth moment

- Code `128883033`: `sun_pairKernelAverage_fourth_le_sharp` proves for every `N` that `E[B_N(H_N)^4] ≤ 8(R^4 + N^{-2}R^2L^2)` under the product probability law, with an N-dependent measurable, symmetric, separately centred kernel, row-square bound `R^2` and pointwise bound `L`. The one-fresh-label term vanishes by centring; `I_cross≤4NR⁴`, `|IBS3|≤6NR⁴`, and the sliced fourth sum supplies the `N^{-2}R^2L^2` term. Integrability and `N=0,1`, `R=0`, `L=0` cases are proved.
- Independent arithmetic check: after clearing denominators, target minus recurrence is `N²((8N³+21N²+32N+8)R⁴+(15N+8)R²L²) ≥ 0`, confirming constant 8. All 74 declarations print exactly `[propext, Classical.choice, Quot.sound]` after independent and production strict builds. `ConditionalG`, `BS3` and `Main` were split at declaration boundaries into 2, 3 and 2 modules; all 15 proof modules are below 450 lines. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits.
- The original three-member run is now ended with all three jobs accepted (uniform S3, T1a, T4). This does not close theorem_soft. T5b is next, then T0; T2/T3 must include the reversed propagator.

## 2026-12-30 — new chief order: flow-independence reduction for the endpoint blocker

- `smyafy4fj` (1 member, 400 calls, 180 minutes) proves `signProduct_congr_flow`: two `IndependentVlasovFlow`s of the same profile give the same `signProduct` for `N≥1`, `s∈[0,T]` and all `u_e∈[0,signH N]`, using forward/backward ODE uniqueness and induction through background/tested/predicted paths and block values. This replaces the arbitrary-family endpoint workaround; no arbitrary ambient corner estimate or frozen-structure change is attempted. B1–B4 and S11 will use the good clamped-flow representative after this reduction.

## 2026-12-30 — SoftUniform T5b assignment

- `smyagar1p` (1 member, 700 calls, 240 minutes) proves the weighted-C¹ profile replacement `⟨z⟩^{12}(|fd N - f| + |D(fd N - f)|) ≤ C d_N`, uniformly in `N`, `t∈[0,T0]` and phase `z`, with constants only from `B.decay`, `B.field_lipschitz`, `B.score_lipschitz`, σ, T0 and χ. The proof uses matching-kernel classical equations and Gronwall along characteristics. No unweighted/L²-only substitute and no T0/T1b/T5a/T6 work is authorised.

## 2026-12-30 — three S11 integrability fields CLOSED; LT remains conditional

- Code `60173e9f7`: `m3_integrable_bare_term_proved`, `m3_interval_integrable_terms_proved` and `m3_interval_integrable_source_soft_proved` close three official S11Input fields under BaseProfile/frame/cutoff/row/α/`row.d≤2-α`/time/C0, with every conjunct and both i/j placements. Bare/source-soft/tiny pieces have measurability, nonnegativity, L1 propagation and interval domination; eventual N≥1 handles N=0 irrelevance and N=1 vacuity.
- `m3_LT_fields_of_inputs` proves `integrable_LT` and `interval_integrable_LT` only from three explicit additional inputs: joint predictionLT measurability, one integrable V dominating both tested variation sizes on `(0,h]`, and the `u=0` case. These are **not** unconditional LT closures. Remaining LT work belongs to the new clamped-flow analysis, not an arbitrary-family corner argument.
- Remaining: `row_background`, `bare_decomp`, `integrable_LT`, `interval_integrable_LT`, `good_complement`, full S11Input and `eq:transcost`. S10's three mean bounds and fixed-s assembly are already integrated separately.
- Checks: independent strict rebuild and production rebuild of all six modules, exact field-shape audit, and all 40 declarations printing exactly `[propext, Classical.choice, Quot.sound]`. Sole declaration-local heartbeat 400000; no sorry/custom axioms/native_decide/frozen edits. Targeted builds only.

## 2026-12-30 — uniform S10 completion and RvsSoftInput review assignments

- `smyagr39s` m1 (shared run budget 650 calls, 240 minutes) converts the remaining fixed-s allR/tail bounds and `S10RowMomentInputs` to a common `∀ᶠN,∀s∈[0,T]`, then attempts the uniform S10RowInputs/eq:row assembly using the already-proved uniform three mean fields. No fixed-s theorem will be relabelled uniform.
- `smyagr39s` m2 performs the requested one-hour read-only audit of `harness/wip-lead/RvsSoftInput.lean.txt`: clause-by-clause compatibility of planned T1b/T2/T3/T4/T5 outputs, including everywhere centring, ℓ_N dependence, spectral data, reversed propagator, density/log-density and tail bounds. No reverse-half proof and no T0 before T5b; coordinator will condense the findings for this file.

## 2026-12-30 — STATEMENT_ISSUE: arbitrary-row flow congruence false; sign-row reduction CLOSED

- **STATEMENT_ISSUE.** The literal arbitrary-`ScalesRow` `signProduct_congr_flow` statement is false. `FlowLiteralCounterexample.lean` uses `counterRow` at `N=2` with `signH=2`, `signRstar=1`, `signA=1/2`, `signW=1`, `α=3/2`, a strong profile modified only at off-strip `t0=T+2`, and two measurable characteristic families modified at two off-strip points. With `s=T`, `u=2`, `n=0`, one pair block and `Z=((0,0),(unitVec,0))`, the products are `1` and `0`. The frozen characteristic structure imposes no agreement off the strip, so the arbitrary-row target cannot be proved as written.
- Code `189d73366`: the corrected `signProduct_congr_flow` adds `IsSignScaleRow` and `1≤N`; `_of_signH_le_one` and `_of_offset_le_one` expose the general sufficient conditions. `characteristic_eq_on_profile` proves agreement on the full strip by forward/backward uniqueness and composition through 0, then transports it through background/tested/predicted paths, predictionL, block values and products. This is the intended sign-row application and needs no arbitrary ambient corner estimate or frozen-structure change.
- `smyafy4fj` is ended with the corrected reduction and counterexample accepted. B1–B4 and S11 should use the sign-row statement and the good clamped-flow representative. All 33 declarations print exactly `[propext, Classical.choice, Quot.sound]` after independent and production strict builds. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits.


## 2026-12-30 — uniform one-row S10 inputs and `eq:row` CLOSED; packaged B2 remains open

- Code `7da7c23a971f1b4bc87c0b6f01ffb140a62e212a`: four `ProofsB/S10/OneRow/M1Uniform*` modules prove the uniform `L^{4/3}` source/discrepancy moments, `S10RowMomentInputsUniform` and fixed-s recovery, `all_r_mean_field_row_uniform`, `tail_mean_field_row_uniform`, all nine `S10RowInputs` fields, and `eq:row`, including large-n wrappers. Constants precede one `∀ᶠN`; every `s∈[0,T]` lies inside it, and the exact `N^η` shapes are preserved.
- This closes the assigned uniform allR/tail/moment and uniform S10RowInputs/`eq:row` job only. The single packaged B2 theorem is not claimed: it still needs conjunction with `eq_trpred_good_row_uniform_proved`, which remains conditional on `PredictionGoodRow` and `S5VariationInput`; uniform S5 is B1/B4 work and `S11Input.good_complement` is separate S11 work.
- Checks: byte-identical independent sources rebuilt with both strict options; coordinator-expanded 17-declaration audit, including all field helpers and `S10RowMomentInputs.of_uniform`; strict targeted production rebuild and production-only audit. Every declaration prints exactly `[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits; only non-fatal style linter warnings. No full-root build was attempted.

## 2026-12-30 — read-only `RvsSoftInput` interface review; forward T4 modulus still unresolved

- `smyagr39s` m2's clause-by-clause review finds that planned T1b–T5 do **not** supply `RvsSoftInput` as written. Clause (1) additionally needs transport/conjugation from `L²(fd N 0)` to `L²(fd N t)` through the T1a frame, the reversed/general-pair row bound `R(P_N s t)^2 ≤ C min(|t-s|(1+ℓ_N), |t-s|^2/d_N)`, and `‖P_N s t‖ ≤ C|t-s|`; keep everywhere centring and spectral resolution, and take `N₀≥2`.
- Clause (2)'s HS asymptotics require T5a+T5b, a new unitary-equivalence/HS-norm equality for `UU*−I` versus `U*U−I`, and the t-weighted row/HS bound; they are not consequences of T1b/T2/T3 as currently planned. T0 must also enforce `C*T≤1/9` and `C*T*σ≤c₀` for the final common constant.
- Clause (3)'s density is derivable from production under the regularised-flow hypotheses. Its log-density convergence is reversed transport/T6, and the `(1/40)log N` tail needs forward stopping/T3 or a quantitative remainder; fixed-ε convergence alone does not imply it. T4's fixed-time fourth-moment shape is compatible once the reversed kernel fields are supplied.
- The new forward `SofInput` modulus is **not yet shown compatible** with T4: the term `N^{-2}R^2L^2` needs an `L²` time-modulus for `A_t-A_s`, or a restricted-domain/crude-modulus argument. No such compatibility is claimed. This was a read-only audit: no production edits, reverse-half proof, T0, or other reserved work was started.


## 2026-12-30 — S11 `bare_decomp` CLOSED; `row_background` closed from `row_mean` and large-n S10

- Code `b7fa7fa1aa49a7a823901a4e4b10a8608ba6aaa9`: `ProofsB/S11/M2/` proves `m2_bare_decomp_proved` unconditionally under the official hypotheses, with both i/j versions, nonnegativity, omitted-mark invariance, measurability/integrability, exact good-event decomposition and coefficient sums `≤ 3*N^η/N`. `m2_row_background_proved` returns the exact frozen field from the official `row_mean`; `CheckRow` verifies the definitional plug-in.
- `m2_row_background_proved_of_n` discharges `row_mean` through the proved fixed-s S10 closure under `2≤n` and the tail-exponent condition; `m2_row_background_proved_large_n` removes the latter via `∃n₀≥3`. The proof uses the Soft/NoIJ/NoJ comparisons, a weighted fibre estimate, i-force and two tail-force bounds, and exact `N^{η/2}N^{η/2}=N^η` recombination. This is not full S11Input or `eq:transcost`: unconditional LT fields and `good_complement` remain open.
- Checks: coordinator rebuild of all 19 original modules and shape checks, followed by strict rebuild of 21 integrated modules after splitting `M2CoordReg` and `M2RowSums` at declaration boundaries. The single 607-line `M2RowBackground` declaration was kept intact under the practical line-limit exception. Production-only expanded audit: all 95 theorem/lemma declarations print exactly `[propext, Classical.choice, Quot.sound]`; declaration/proof bodies differ from the accepted source only in imports. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits; only style/unused-linter warnings. No full-root build.


## 2026-12-30 — S11 `good_complement`: conditional exact bound and subcritical cases CLOSED; general case OPEN

- Code `7a34d788e010fa53bc8a05e7fbd3617e3285f829`: `ProofsB/S11/GoodComplement/` proves `transcostBadPart_starBound_of_badProb` with the exact frozen StarBound from the legacy both-row bad-probability input. `transcostBadPart_starBound_subcritical_row` is unconditional for the subcritical row, and `transcostBadPart_starBound_of_alpha_le_maxSubcriticalAlpha` for either row when `α≤1927/1000`; `FieldCheck` confirms the exact field expression. `transcostBadPart_poly_bound` is unconditional for all officially allowed `(row,α)` but is only polynomial.
- The general frozen field remains open. For target Coulomb row with `α>1927/1000`, `goodInd` also requires the subcritical-row good event, whose `d=73/1000` violates `d≤2−α`; one-row S3 cannot supply that other-row probability, and `PredictionGood⇒PredictionGoodRow` is only one-directional. The needed `hBadProb` is retained explicitly, not replaced by a one-row substitute or by the polynomial bound.
- Checks: strict rebuild of all 17 original sources, then 20 production modules after declaration-boundary splits of `Crude3`, `Moments` and `BadBound` (all below 450 lines). A hardlinked full review image was used and the missing pre-existing `S11Det` artifact was rebuilt from production source. Exact field-shape check passes; expanded production audit of all 83 theorem/lemma declarations gives exactly `[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms/native_decide/frozen edits; declaration-local heartbeats 400000/500000 only; non-fatal style/unused-linter warnings. No full-root build.
- `smyaewcck` is now ended solved with four accepted scoped results: S10 mean bounds, S11 integrability, row_background/bare_decomp, and this partial good_complement package. Remaining S11 work is unconditional LT fields, general-range `good_complement`, full S11Input and `eq:transcost`.


## 2026-12-30 — T5b weighted-C1 component CLOSED; added flow/field/score outputs still open

- Code `699db225e3924b11f1a988ac1b5cbee8dbaa9433`: four `ProofsB/SoftUniform/T5b*` modules prove `sun_T5b_weightedC1_profile`: `⟨z⟩^12(|fd N−f|+‖D(fd N−f)‖)≤C d_N`, uniformly for `N≥1`, `t∈[0,T0]`, `z`, with the constant outside `f,fd,N,t,z` and depending only on the permitted SoftSetup data. The chain includes kernel L¹/convolution bounds, value/spatial-derivative field-difference interfaces, characteristic transport and monotone discrete Gronwall. It uses the regularised frame, not the exact-frame shortcut.
- This is only the weighted-C1 component, not all of the expanded T5b order. `smyagar1p` was rejected as incomplete against ORDERS 19:00/19:07 and then ended exhausted without revised artifacts: no clean flow-distance export, no standalone field bound at `C d_N`, and no `velocityScore` bound at `C√d_N`. Those outputs remain open; no T0/T1b/T2/T3/T5a/T6 work was started.
- Checks: independent strict rebuild of all four modules and expanded audit of all 42 declarations, then the same production-only build/audit; exactly `[propext, Classical.choice, Quot.sound]`. Declaration/proof bodies differ only in imports. No sorry/custom axioms/native_decide/frozen edits; declaration-local heartbeats 790000/799000; no full-root build.
- Replacement `smyalmv2n` (2 members, 800 shared calls, 240 minutes) reuses the integrated weighted-C1 result: m1 handles flow-distance plus clean field comparison; m2 handles the square-root velocity-score comparison by log transport and the bounded/Lipschitz-gradient argument, without dividing by densities.


## 2026-12-30 — duplicate declarations repaired; `harness/clash.py` clean

- Code `b5a55a8b2aa0b6d46a65036657f3af9111fd521b`: removed seven duplicate auxiliary declarations and reused the canonical versions through public imports: E4Inc `exactTruncationScale_le_one`, S10 `measurable_predictionWNoJ`/`predictionJ_eq_s9`/`predictionWNoJ_nonneg`, S11 `signRstar_le_signH`, `RieszChaos.rpow_neg_le_of_le_mul`, and ProofsB `norm_fderiv_rieszKernel_le`. Conclusions are unchanged; only redundant proofs were deleted.
- Binder differences were handled explicitly: affected R0/R1 calls now use `predictionWNoJ_nonneg χ row (N := N) (lval := ...)`, and the weighted scale call uses `signRstar_le_signH row ...`. No frozen statement or mathematical constant changed.
- Checks: `python3 harness/clash.py` reports no duplicates. All six edited modules plus `S1.FinalDeriv`, `S10.R1.R1Bound03`/`R1Bochner`, `S11.Weighted.WeightedCoulomb`, `E4Inc.E4IncPhysFinal`, and `S11.GoodComplement.AlphaBound` compile with both strict options; missing pre-existing `S11.Weighted.Sums02` was restored from source. A combined-import audit of all seven canonical declarations prints exactly `[propext, Classical.choice, Quot.sound]`. No full-root build.


## 2026-12-30 — T5b flow-distance and clean field comparisons CLOSED; score estimate still running

- Code `9d1c3bbf4022264502cb104167283ce8e54185fd`: `T5bFieldClean.lean`, `T5bFlowCompare.lean`, and `T5bFlowCompareClassical.lean` prove `sun_field_diff_clean`, `sun_flow_dist_regularisedFrame`, `sun_flow_dist_classical`, joint frame existence and combined comparison. The field difference is `≤ C d_N`; the regularised/exact characteristic displacement is `≤ C d_N`, uniformly for `N≥1`, `t∈[0,T0]` and phase/space points. `sun_flow_field_comparison` packages both with one constant.
- The proof discharges `sun_field_diff_bounds` using the integrated weighted-C1 theorem, then compares the regularised and exact characteristic ODEs with residual `Cfield*d_N`, exact-field phase Lipschitz constant `1+B.field_lipschitz`, and Grönwall constant `Cfield*exp((1+B.field_lipschitz)T0)`. Regularised and exact frames remain distinct; `t=0` and joint frame existence are proved.
- Checks: independent and production strict builds; all ten declarations print exactly `[propext, Classical.choice, Quot.sound]`. Declaration/proof bodies differ only in imports. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits; all files below 450 lines. `harness/clash.py` is clean; no full-root build.
- The only remaining T5b output under the 20:45 order is `‖velocityScore(fd N)−velocityScore f‖≤C√d_N`: `smyalmv2n` m2 is actively working on it and will be pushed as soon as it compiles. The extra clean field output is already included; no T0/T1b/T2/T3/T5a/T6 or theorem_soft assembly was started.


## 2026-12-30 — T5b stopped under the 20:57 handoff; flow result already integrated

- The 20:57 order transfers the remaining T5b score work to the main team. `smyalmv2n` is stopped solved: m1's flow+field comparison was accepted and integrated as `9d1c3bbf4` (flow `sun_flow_dist_classical`/`sun_flow_dist_regularisedFrame` and clean field bound), while m2's `velocityScore` estimate was not complete and was not continued or replaced by Team B.
- Main's shorter characteristic-log route now owns the flow/score completion. Team B's next work is the general-symbol/density S11 and `eq:transcost`, G1–G3, forest integration and `lemma_sign`, with no further T0/T1b/T2/T3/T5a/T6 or T5b duplication.


## 2026-12-30 — general-symbol/density campaign assigned; current state pushed

- `smyamk9bn` (8 members, 2400 shared calls, 360 minutes) implements ORDERS 20:36–20:57: m1 one-row S11 good-event migration; m2 general bad-part/moment interface; m3 general LT regularity/crude bound; m4 general `cut_transport_at` assembly; m5–m7 general G1/G2/G3 and forest work; m8 score-trial audit and mixture-law transfer. All open steps use separate symbol `a`, law `F` and profile `g`, with `K_N`-polynomial bounds and no fixed-power loss.
- Existing `cut_signed_score` and `cut_transport_score` will be verified, not reopened. Closed S3–S10 estimates and prior row/bare results are reused unchanged. T5b remains handed to main; no T0/T1b/T2/T3/T5a/T6 or theorem_soft work was assigned.
- Current code is pushed through `9d90ac0a`, including T5b flow comparison and the duplicate cleanup. `harness/clash.py` is clean. The new `Cut` dependency artifacts are only being restored locally for verification; no production source was changed for that purpose.


## 2026-12-30 — Team E handoff; one-row S11 and partial G2 integrated; transport-only campaign

- Code `5d7b28b33cc2a4832af4ee6542bc40d8bae7f4b9`: integrated the mixed run's useful artifacts before stopping it under ORDERS 21:06. `S11/OneRow/` defines `goodIndRow`, GoodPart/BadPartRow and proves `transcostBadPartRow_starBound` for every allowed `row.d≤2−α` via uniform one-row S3, plus the conditional one-row good+bad split. `Sign/G2Cutoff.lean` constructs a genuine smooth reciprocal cutoff near determinant 1, compactly supported away from 0 with uniform iterated-derivative bounds.
- Checks: independent and production strict builds; all 26 declarations print exactly `[propext, Classical.choice, Quot.sound]`, and declaration/proof bodies differ only in imports. No sorry/custom axioms/native_decide/frozen edits. `harness/clash.py` is clean; no full-root build.
- **Partial G handoff:** G2 supplies only the genuine cutoff, not the regularized-adjoint/Piola closure. G1 and G3/forest produced no substantive proof files; nothing was integrated for them. `smyamk9bn` is stopped, and no further G1–G3, forest or lemma_sign work will be done by Team B.
- New transport-only run `smyan25z6` (8 members, 2400 shared calls, 360 minutes): full one-row S11InputRow, score and general LT fields, actual-path trpred/row_mean, uniform B1/B2 packaging and general `cut_transport_at D`. SgcPath will be used when available; otherwise only the permitted BaseProfile fields are assumed. No score-only hidden hypotheses or fixed-power losses are allowed.


## 2026-12-30 — general `cut_transport_at` assembly CLOSED conditionally

- Code `6f1bae3fe353eb654e1ba9ce1ed5a115083b5492`: `ProofsB/CutAssembly/` defines general-D good/bad/tiny parts with separate `D.F`, `D.a` and `D.g`, the exact one-row `cut_transcost` split, `SubpolyBound`, and polynomial absorption. `CutTransportField D K` contains only consumed m1/m3/m4/m5/m6 fields, and `CutTransportInput D` packages them with `K_N≤C_ηN^η` for every `η>0`.
- `cut_transport_at_of_field`, `_of_input` and `_of_plain` prove general-D transport from those explicit inputs by good+tail+bad assembly. `cut_transport_rows_of_score_and_general` handles the score trial only through the existing `cut_transport_score`; it is not reproved. This is a **conditional assembly**: general-D LT/crude/bad/background fields and score `cut_transcost_input` remain numbered-job inputs, not unconditional conclusions.
- Checks: independent and production strict builds; all eight theorems print exactly `[propext, Classical.choice, Quot.sound]`. Declaration/proof bodies differ only in imports. Sixty-eight missing Cut/Mid dependency artifacts were restored from production source with both strict options; no source files were changed for that restoration. No sorry/custom axioms/native_decide/heartbeat overrides/frozen edits; `harness/clash.py` clean; no full-root build.


## 2026-12-30 — STATEMENT_ISSUE: tested coefficient-1 recurrence false; corrected conditional package

- **STATEMENT_ISSUE.** `M7Counterexample.lean` proves at `N=2`, `i=0,j=1` that `predictionIndexSet=∅` and the first tested iterate is free, giving `variationSize = 2*predictionSource`. Hence coefficient-1 `tau_step` is false for legacy `S10.S5VariationInput`, every `S5VariationInputAddC c`, every corrected `S10Corrected.S5VariationInputJK c K`, and the new M7 interface with `c<2`. Any adapter using the legacy variation input cannot be instantiated on this configuration. The source factor must be carried on both `predictionW` and `predictionSource`; `c=2` is minimal. Production variation definitions were not changed.
- Code `449bd257deecd7cf00b35d47195feac4169bc767`: `ProofsB/S11Migrate/M7/` supplies the corrected interface, explicit initial bound `m7InitC`, recurrence induction, corrected `trpred` with factor `2c` (4 on source at `c=2`), exact `M7S11BlackBoxes` packaging, and `M7ScoreCutFields` packaging of `cut_transcost_input` with `n₀` before the flow. `M7Main.lean` exports the counterexample and all five result groups.
- This is **partial/conditional**, not actual-path B2 or unconditional `cut_transport_at`. `M7BackgroundSteps` and `M7TestedSteps` remain explicit unproved analytic inputs (actual-path differentiation and perturbed comparisons). The score packages are conditional on their numbered-job black boxes. Existing production theorems are reused without reopening them.
- Checks: independent and production strict builds of all ten modules; expanded audit of all 65 declarations, including definitions and structures, gives exactly `[propext, Classical.choice, Quot.sound]`. Declaration/proof bodies differ only in imports. No sorry/custom axioms/native_decide/frozen edits; `harness/clash.py` clean; no full-root build.


## 2026-12-30 — transport run `smyan25z6` ended: two accepted conditional packages; general-D closure remains open

- Accepted and integrated: m8's conditional general assembly (`6f1bae3fe`) and m7's corrected variation/score packaging (`449bd257d`). Both were independently rebuilt and audited, and the current branch is pushed. No report remains awaiting verdict.
- Rejected/incomplete and **not integrated**: m1's full migration (phase-uniform symbol/log-density bounds are stronger than the official polynomial hypotheses, and its good part still used legacy predictionLT/trpredBare); m4's general-D crude/bad package (fixed `C*N^K` is not the required `K_N` interface, and the CutMixture branch lacks its BaseProfile assumption); m6's row package (valid uniform profile-law support but no general-F row_mean/background and a pair-estimate reduction, not general-F closure); m5's actual-path steps (only partial closeness/conditional layers); m2/m3 (no completed LT submission). m1/m4/m6 did compile, but their mandatory general-D interfaces were not met.
- The run exhausted its 2400-call budget and ended solved. Remaining open: general-D LT regularity and crude bounds, actual-successor B3 step identities and perturbed comparisons, general-F/a row_mean/background and fibre estimates, score `cut_transcost_input`, and therefore unconditional `cut_transport_at D`. No new run was started automatically; accepted conditional results are not being promoted to closure.


## 2026-12-30 — four independent transport jobs started under ORDERS 22:54

- **B-I `smyaqmme3`:** mixture-law good event `mix_good_row`, first priority (2 members, 1200 calls, 300 minutes). m1 proves CutMixture; m2 proves law/centring/decay adapters. No total-variation route.
- **B-II `smyaqmmgh`:** `M7BackgroundSteps 2 K` and `M7TestedSteps 2 K` on `PredictionGoodRow`, large N uniform in s (2 members, 1200 calls, 300 minutes). Background and tested differentiation/step bounds are split by member.
- **B-III `smyaqmmil`:** `m1_good_meas`, both m3 LT fields, `m4_bad_bound`, `m5_tail_bound` for general D (2 members, 1200 calls, 300 minutes). Uses `mix_good_row` as a named hypothesis; repairs rejected m4 with the fixed-power crude bound and `A>2k+200`, not a K_N-form.
- **B-IV `smyaqmml4`:** positive-profile `M7ScoreCutFields`/`cut_transcost_input` and general-D `m5_m6_good_bound` (2 members, 1200 calls, 300 minutes). Uses the two B-II step predicates as named hypotheses; repairs the rejected uniform-symbol approach with the phase-truncated `K_N` estimate and no F/g density ratio.
- All runs started in parallel. Each run verifies, integrates, reports and immediately starts its next remaining step until its target is closed or a written mathematical obstruction exists. Frozen statements unchanged, no sorry, only standard axioms, no work on lemma_sign or E1–E9. `main` is merged at `0be3d048`; `harness/clash.py` is clean.


## 2026-12-31 — B-II `smyaqmmgh` ended: conditional background and tested recurrence support integrated

- Code `9fe82539ddaeecb9691672017cd7f83c34c04ea9`: 13 `ProofsB/S11Migrate/M7` modules and two root exports. Accepted m1's background and m2's tested packages after independent clean rebuilds and production builds. `m7BackgroundSteps_eventually` and `m7TestedSteps_eventually` give `M7*Steps 2 K` on `PredictionGoodRow 1`, eventually in N and uniformly in `s∈[0,T]`, for K above their explicit `18*Cq` thresholds.
- **Conditional, not unconditional B-II closure.** Background still requires `M7BackgroundStepIdentity` (successor velocity/position identities and continuity) and `M7BackgroundStepComparison`; tested still requires `M7TestedStepIdentity` (successor identities and interval integrability) and `M7TestedStepComparison`. The comparison inputs are the exact `M≤9M_ind`, radius `3/4≤B/B_ind≤5/4`, and `Yclose≤B_ind/4` statements. No positivity, score, BaseProfile or small-N hypothesis is hidden.
- Proved support includes the N-independent split derivative constants/bounds, diagonal-inclusive boundary estimates, coefficient measurability/integrability, pointwise and integrated forcing bounds, `B*(J^K)` algebra, one-step inequalities and K-monotonicity. Frozen `signBPrime`/`signB`, `predictionJK K`, c=2 and zero-remainder statements are unchanged.
- Checks: all 37 exposed declarations print exactly `[propext, Classical.choice, Quot.sound]`; no sorry/custom axioms/native_decide/unsafe/blanket import. One declaration-local heartbeat 400000; every file <450 lines. Joint production import and `harness/clash.py` are clean; declaration bodies differ from the reviewed sources only in import qualification. Targeted production rebuild also passed after merging `main` `b4e291206`.
- **Full-root build not completed:** repeated `lake build RieszChaos` attempts failed with system error 122 / `failed to create file` while writing Mathlib dependency artifacts (disk quota), not with a source error. One old 1.3GB scratch review build cache was reclaimed; dependency artifacts and member sources were not deleted. The targeted production builds and audits above are the completed checks.
- Next B-II work is the four named analytic inputs, then instantiation of the two recurrence packages. B-I/B-III/B-IV continue independently. The new ORDERS 00:23 extension of B-I to `mix_good_const` for every `c>0` is noted; it does not change B-II.


## 2026-12-31 — B-II analytic follow-up `smyatxjqm` started

- Eight members, 1200 shared calls, 300 minutes. Targets are the exact `M7BackgroundStepIdentity`, `M7BackgroundStepComparison`, `M7TestedStepIdentity`, and `M7TestedStepComparison` left open by `9fe82539d`; successor differentiation, SgcPath comparison adapters, shared FTC/integrability infrastructure, and independent statement/counterexample audit are separated by direction.
- No further conditional restatement counts as closure. Small direct targeted builds only because of the active EDQUOT condition; no full-root or Mathlib rebuilds. B-I/B-III/B-IV continue; ORDERS 00:23's arbitrary-constant `mix_good_const` belongs to B-I, not this run.


## 2026-12-31 — B-I `smyaqmme3` ended: `mix_good_row` and law/centring/decay adapters integrated

- Code `22a1abe10cee6ce847d44d9d876058dadbe093d3`: 32 `MixGood*` modules and ten additional `MixAdapters` modules, with root exports. `RieszChaos.ProofsB.mix_good_row` proves, for every `D : CutTrial` and `A>0`, eventually in N and uniformly in `s∈[0,D.T]`, the exact one-row bad-event bound `≤N^{-A}` under `D.F N`.
- The mixture branch constructs uniform transport, rapid/Gaussian/velocity decay, spatial-density, moment, visit, cap and concentration inputs with constants before `∀ᶠN`. The law `F N` and profile `g` stay separate; the centring shift uses the exact convex measure decomposition and `η_N≤N^{-2}`, not total variation. Profile and mixture regime branches are both covered without fixing the old mixture-arm arity.
- Adapter scope: `MixLawBounds` plus flat-field/flow growth, probability/mass/integrability, forward/backward transport, mean-shift, flat-bias, law-separated H-pair mean, force and centred-force second moments, and Taylor estimates. The three base adapter files are byte-identical to m1's snapshot and are not duplicated.
- Checks: all 42 modules rebuilt in current production with both strict options. The full 125-declaration package audit is byte-identical to the independently rebuilt audit; all 33 additional adapter declarations also print exactly `[propext, Classical.choice, Quot.sound]`. Exact target application and `harness/clash.py` pass; expanded production+B-I full-name scan has 0 collisions. No sorry/custom axioms/native_decide/blanket imports; heartbeat overrides ≤700000. `MixGoodTime.lean` is a documented 535-line single-proof exception; all other modules <450 lines.
- An initial member-image mixture exposed stale pre/post-refactor profile artifacts; it was not used for acceptance or production. The accepted checks above are current-production-only. Generated caches (not sources/reports) from already ended runs were reclaimed during quota cleanup. No full-root build was run in this cycle; targeted production builds are the completed verification.
- The newer ORDERS 00:23 `mix_good_const` target for every `c>0` is still open and is the next B-I step. B-III m2's m4/m5 submission was rejected for the same old three-conjunct regime pattern in five supporting files; it is being repaired and is not integrated.


## 2026-12-31 — B-I arbitrary-constant follow-up `smyauq75d` started

- Eight members, 1200 shared calls, 300 minutes. Target: exact `mix_good_const` for every fixed `c>0` and `A>0`, eventually in N and uniformly in `s∈[0,D.T]`, plus the c=1 compatibility wrapper. The accepted 42-module law/adapter library is reused; fixed-c losses must be absorbed by the existing N^κ margins, with no stronger trial hypotheses or c restriction.
- Small targeted builds only. B-III m2 is repairing the rejected old-regime destructuring and resubmitting its m4/m5 chain; B-II analytic inputs and B-IV remain active independently.


## 2026-12-31 — B-IV `smyaqmml4` ended: conditional positive-profile score package integrated

- Code `c3c30ee87a7df297ac2a413b076a44b2fe9a4fb0`: the 68-module dependency closure of `M7ScoreFinal`, including seven `M6*Uniform` root modules, one-row fibre support, corrected JK-trpred comparison, uniform score-input assembly and pair/good bounds. Fourteen unused auxiliary sources from the 82-module review were not integrated.
- `S11.m7sc_score_cutFields` constructs the exact `M7ScoreCutFields`; `m7sc_cut_transcost_input` gives the fixed-data `cut_transcost_input` conclusion via the existing production closing theorem. **Conditional scope:** the named B-II background/tested step inputs remain hypotheses, as do `hIntLT`, `hIIntLT` and `hBad` (the separate B-III LT/bad fields). The tiny and good bounds are proved here. No unconditional `cut_transport_at` is claimed.
- Proved support includes the zero-offset and closed-Icc one-row fibre estimates, `m7TrpredRHSJK` comparison to legacy soft+bare errors with fixed `Ctr`, uniform row_mean/background/source/bare/soft/tiny fields, and the repaired pair assembly.
- Checks: all 82 submitted modules rebuilt during review, then the exact 68-module production closure rebuilt with both strict options. All 220 closure declarations print exactly `[propext, Classical.choice, Quot.sound]` (242 across the full review set); eight principal results were audited separately. `harness/clash.py` and an independent full-name scan are clean. No sorry/custom axioms/native_decide/blanket imports; heartbeat overrides are declaration-local and <800000.
- Three single-proof size exceptions are documented in DEVLOG (737, 614 and 453 lines); the other 65 closure modules are <450 lines. No full-root build was run; targeted production compilation and audits are the completed checks.
- B-II `smyatxjqm` ended without an accepted submission. Its board contains a promising tested-comparison proof, reusable Ts/integral-update infrastructure and an endpoint-extension issue; these are artifacts for independent triage, not accepted results. B-III m2 ended after its rejection without a corrected resubmission; B-III m1 and B-I `mix_good_const` remain active.


## 2026-12-31 — B-II tested comparison recovered and CLOSED under `SgcPath`

- Code `45e2324724de3aaa7a900ae3285c1f50b923cadf`: independently reviewed and integrated `M7TestedCloseness` and `M7TestedComparison` from the ended `smyatxjqm` artifacts. `m7TestedStepComparison_eventually` proves the exact comparison predicate eventually in N, uniformly in `s∈[0,T]`, on `PredictionGoodRow 1`, for every iterate, every relevant pair and also `i=j`.
- Proof: stationary induction gives tested-path closeness for all iterates and final-background closeness; coarse b/b′ rescaling gives `1/(4(p+1))` closeness, from which `M≤9M_ind`, `3/4≤B/B_ind≤5/4` and `Yclose≤B_ind/4` follow. It assumes `SgcPath`, as allowed by the CutTrial/SgcPath interface, not an arbitrary-flow extension.
- Checks: restored 19 missing upstream modules from current source, rebuilt the two new modules and then production; all six declarations print exactly `[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms/native_decide/heartbeat overrides; both files <450 lines; `harness/clash.py` clean.
- ORDERS 00:55 confirms the endpoint issue: background/tested **step identities are false for a bare IndependentVlasovFlow** and must be proved with the `D.clamped` hypothesis. The conditional recurrence theorems need no statement change. Background comparison and the two clamped identities remain open.


## 2026-12-31 — B-II continuation `smyavehl7` started

- Eight members, 1200 shared calls, 300 minutes. Remaining targets: `M7BackgroundStepComparison` under `SgcPath`, and `M7BackgroundStepIdentity`/`M7TestedStepIdentity` with the exact clamped-flow hypothesis of every CutTrial. No arbitrary-flow identity claim is permitted.
- Reuses the integrated tested comparison and recovered Ts/integral-update/config-differentiability sources. Final goal is to instantiate the accepted recurrence packages without changing their statements. Small targeted builds only because of quota; B-III m1 and B-I `mix_good_const` continue independently.


## 2026-12-31 — B-I `smyauq75d` ended: `mix_good_const` CLOSED

- Code `24cfc1611a3c15970ab2e8e6f95366a6a143bd89`: 11 `MixGoodConst*` modules and root exports. `RieszChaos.ProofsB.mix_good_const` proves the exact arbitrary-`c>0`, arbitrary-`A>0` bound eventually in N and uniformly in `s∈[0,D.T]`; `mix_good_row_compat` recovers the accepted c=1 statement.
- Both regimes are covered. The proof scales every target to `lam*predictionTarget`, generalizes all eventual cond/mix-bias, Bernstein/deviation and deterministic assembly statements, and uses `d/lam` in the existing positive-gap estimates. Fixed-c losses are absorbed by the N^κ margins; the exponential rate remains `exp(-N^predDelta)`. No total variation, c restriction or stronger trial hypothesis is used.
- Checks: all 11 modules rebuilt independently and in production with both strict options; all 32 exposed declarations print exactly `[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms/native_decide/unsafe/blanket imports; only declaration-local heartbeat 600000; every file <450 lines; production collision scan clean. The all-N measurability/product-law toolkit treats N=0 correctly. No full-root build was run; targeted production builds and audits are the completed checks.
- B-III `smyaqmmil` exhausted its 1200-call budget. Both m1 and m2 submissions were rejected because supporting files still used the obsolete three-conjunct mixture-regime pattern; neither is integrated. Their five targets (m1_good_meas, two m3 fields, m4_bad_bound, m5_tail_bound) require a corrected continuation, using `mix_good_row`/`mix_good_const` now available.


## 2026-12-31 — corrected B-III continuation `smyavlw3m` started

- Eight members, 1200 shared calls, 300 minutes. Targets: exact `m1_good_meas`, both m3 LT fields, `m4_bad_bound`, and `m5_tail_bound` for arbitrary CutTrial, reusing the exhausted CutM1/CutBIII sources. m4 may consume the now-proved `mix_good_row`; no mixture-good hypothesis is allowed on m1/m3/m5.
- All obsolete three-conjunct regime patterns must be repaired branch-neutrally and every submission rebuilt from current source with strict options, full axiom and collision audits. m1/m3 analytic repair, m4/m5 crude-tail repair, independent verification, structure assembly, statement audit and integration preparation are split by direction. B-II continuation and B-IV's general-D remainder remain separate.


## 2026-12-31 — B-II background comparison CLOSED under `SgcPath`

- Code `42877c7abb1daad8c96f5902dd7fd04c7f41ec2b`: integrated `M7CompareLval`, `M7BackgroundClose`, and `M7BackgroundComparison`. `m7BackgroundStepComparison_eventually` proves the exact predicate eventually in N, uniformly in `s∈[0,T]`, on `PredictionGoodRow 1`, for every iterate and every `i,j` (including `i=j`), with constants 9, 3/4, 5/4, 1/4 unchanged.
- The proof establishes stationary closeness of every background iterate: fine at `t=n`, coarse otherwise, using coarse/coarse, fine/coarse and coarse/fine update cases. Arbitrary-lval comparison plus the public target/ratio tendsto bounds handles the three scale conversions. No F, a, positivity, score, BaseProfile or arbitrary-flow extension is assumed.
- Checks: all three modules rebuilt independently and in production with strict options. `StatementCheck`, `AxiomsCheck` and the direct adapter into `m7BackgroundSteps_eventually` pass in a production-only environment. All three exposed declarations print exactly `[propext, Classical.choice, Quot.sound]`; no forbidden constructs, heartbeat overrides or collisions; all files <450 lines. No full-root build was run.
- Status: tested and background comparison predicates are now closed. The only remaining B-II inputs are `M7BackgroundStepIdentity` and `M7TestedStepIdentity` with the required clamped-flow hypothesis; `smyavehl7` continues them.


## 2026-12-31 — B-II `smyavehl7` ended; final-identity run `smyaw4jnq` started

- `smyavehl7` ended solved with one accepted result, the background comparison integrated at `42877c7ab`. Both comparison predicates are now closed; the two clamped step identities remain open. The run exhausted its 1200-call budget, so no identity submission was accepted.
- Useful checked support left for review: m3's 43-declaration endpoint package (global offset continuity, t=0 continuous_variation and zero-offset identities), m8's exact offset `deriv` formulas, m6's global flow/path C¹ support, and m7's final adapters eliminating comparison hypotheses. m5/M1BackgroundReg and m2/M2BgSlice contain sorry and are explicitly excluded.
- New run `smyaw4jnq`: 8 members, 1200 calls, 300 minutes, only `M7BackgroundStepIdentity` and `M7TestedStepIdentity` under SgcPath + the exact clamped-flow hypothesis. Rebuild all reused sources; no arbitrary-flow claim, no statement changes, small targeted builds.
- ORDERS 01:27: general-D B-IV belongs to Team D. When B-III finishes, assemble `cut_transport_at D` with Team D's field. The seven M6 modules must be relocated to `RieszChaos/ProofsB/M6Uniform/` and the over-length file split on the next change to them; no such relocation has been done yet.


## 2026-12-31 — B-III five fields CLOSED; downstream wiring integrated

- Code `d255baf5cf6a95f746fad56aceb8bc6698cd5019`: repaired `CutM1` and `CutBIII` analytic chains, plus `CutAssemblyM6` wiring. All five frozen fields are proved for arbitrary `D : CutTrial`: `m1_good_meas_of_trial`, `m1_m3_integrable_LT_trial`, `m1_m3_intervalIntegrable_LT_trial`, `m4_bad_bound_of_cutTrial`, and `m5_tail_bound_of_cutTrial`. m4's `MixGoodRow` is discharged by `mix_good_const D 1`; the other four have no mixture-good hypothesis.
- `CutAssemblyM6.FiveFields` and `m6_cutTransportField_of_five` match the frozen structure definitionally. Wiring gives `m6_wiring_fiveFields`, `m6_wiring_cutTransportField`, `cut_transport_at` (given the sixth field), transport rows and the non-score htransport adapters. **The sixth `m5_m6_good_bound` remains Team D's explicit input; no unconditional `cut_transport_at D` is claimed.**
- The old three-conjunct regime destructuring is repaired throughout, including PB/ProfileCore and PB/MixFacts. Every submitted source was rebuilt from current source with strict options; stale artifacts were not used for acceptance.
- Checks: all 85 review modules and the 79 integrated runtime/audit modules compile in production with both strict options. Axiom audits: 173 CutM1, 212 CutBIII, and 36 adapter/wiring declarations, all exactly `[propext, Classical.choice, Quot.sound]`. `harness/clash.py` and an independent full-name scan are clean. No sorry/custom axioms/native_decide/unsafe/blanket imports; heartbeat overrides are declaration-local <800000.
- Four recovered CutM1 single-proof size exceptions are documented in DEVLOG (702, 597, 464, 454 lines); all other runtime files are below 450 lines. No full-root build was run; targeted production builds and audits are the completed checks. A mistakenly broad scratch dependency restoration hit quota and was discarded; only direct missing upstream modules were restored for the accepted build.
- Next: B-II clamped identities, then score `cut_transcost_input`; final `cut_transport_at D` requires Team D's sixth field. General-D B-IV is not restarted by Team B.


## 2026-12-31 — B-III `smyavlw3m` ended solved; all five submissions accepted

- Accepted m1 (three m1/m3 fields), m2 (m4/m5), m4 (five-field recovery/wrapper), m6 (downstream wiring), and m8 (mechanical audit). All use current-source proofs and the exact frozen field shapes; no stale regime artifact remains.
- Additional wrapper code `9fd1c3c3220b5fd1aa1b8e639395256053f3eff2`: `BIIIWrap.FiveField` proves `mixGoodRow_of_trial`, all five `*_trial` fields, `cutTransportFive_of_trial`, and `cutTransportField_update_five`. Its eight axiom reports are standard; production build and clash check pass.
- Source identity checks: m1 matches production except for two intentionally omitted audit-only files; all 44 m2 files match exactly. m4's wrapper was compiled separately against integrated production modules.
- Final status: B-III is closed for all five targets. The sixth field remains Team D's input, and full `cut_transport_at D` is not claimed until that field and B-II's clamped identities are available.



## 2026-12-31 — B-II clamped background identity CLOSED; final adapters integrated

- Code `4ec9294ec2a5a40ca1f532f84535c14c61f160bf`: 24 modules under `ProofsB/S11Migrate/M7/Identity`, plus `ClampedFlowUnique`, `M7RecurrenceAdapters`, `M7FinalAdapters`, `M7FinalInstantiation` and root exports.
- Recovered from ended run `smyaw4jnq/m1` as finding f17, **not a formal submission**. Independently verified here. `m7BackgroundStepIdentity_clamped` proves the exact pointwise identity for `N≥2`, all `i,j,Z`, under `SgcPath` and the required clamped-flow hypothesis, with no good-event assumption. Eventual/all-pairs and uniform/`i≠j` wrappers match the recurrence and final-adapter inputs.
- `m7BackgroundSteps_eventually_clamped`, the fixed-K wrapper and the uniform wrapper instantiate the already proved background comparison. This closes the background side of B-II; it does not close the tested side.
- The four recovered adapter modules were independently rebuilt too. They eliminate both comparison inputs, provide flow congruence/uniqueness, bridge B-III's two interval-integrability conjuncts to the score package's three, and reduce score transport to the two clamped identities plus `M7ScoreRegularityFields`.
- Checks: all 28 sources rebuilt independently and then compiled in production with both strict options. Production-only audits cover 176 background/support declarations and 37 adapter declarations: every one prints exactly `[propext, Classical.choice, Quot.sound]`. Joint import and `harness/clash.py` pass; no collisions, sorry/custom axioms/native_decide/unsafe/blanket imports or heartbeat overrides. Every new file is below 450 lines.
- The saved member audit omitted `BgFinal` and had three unknown-constant errors; it was replaced by a fresh complete audit. Two trailing-whitespace defects were removed before commit. No full root build was run; targeted production compilation and audits are the completed checks.
- **Open:** `M7TestedStepIdentity` remains unproved. Consequently the final score instantiation remains conditional, and no `cut_transcost_input` or `cut_transport_at D` closure is claimed. Team D's sixth `m5_m6_good_bound` field is also still required for general transport.
- Tested-only continuation `smyay9hwt` is active: 8 members, 1200 shared calls, 300 minutes, reusing the M9/M4/M5 support and the now-verified background template. Small targeted builds only.



## 2026-12-31 — ORDERS 03:03 cleanup complete

- Code `2c0784c16718e8f62550192608ecf8bfe3ca0830`. `smyay9hwt` was stopped as ordered. The locally verified tested-identity and score-endpoint commits were **not** included in this cleanup branch and are not being pushed; the chief's independently proved identities are used instead.
- Relocated all seven root `M6*Uniform.lean` modules to `RieszChaos/ProofsB/M6Uniform/` and qualified their imports, including the two imports in `M7Score/M7ScoreInputBuild.lean`. No root-module shim remains.
- Split `M6RowBackgroundUniform.lean`: the 69-line `M6RowBackgroundUniformCore.lean` contains `m2_forceTerm_le_target`, and the main module is 562 lines with the complete `m6_row_background_proved` proof. Both proofs are textually unchanged; no declaration was cut. DEVLOG records the new sizes.
- Moved the eight `#print axioms` commands out of `BIIIWrap/FiveField.lean` into the root-unimported `BIIIWrap/Audit.lean`. Consolidated `CutBIII/Audit.lean` into the existing root-unimported `CutBIII/AuditAll.lean` and removed the duplicate file. Team E `SignCore` and Team D `ZeroSub` files were not touched.
- Cleaned run names, rejected-draft references and open/remaining-input wording from 37 Team B source files. A comment-stripping comparison against HEAD confirms that only comments changed in those files; declarations, statements and proofs are unchanged. Pre-existing untracked `ECM1*` files remain untracked and untouched.
- Checks: all 13 structural targets compiled with both strict options (eight relocated M6 modules plus the new core, `M7ScoreInputBuild`, both audit modules and `M3BaseContinuation`). `harness/clash.py` is clean and `git diff --check` passes. No full root build was run. The completed work is limited to the ordered relocation, audit and documentation cleanup.
