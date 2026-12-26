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

### Dot P — 2026-12-25 14:49 UTC — claim N3, common-velocity fibre change of variables

Part F translated mat-specific proof delivered at a1c2210. I now take N3–N9 in the new directory `RieszChaos/ProofsB/Mid/` as ordered. N1/N2 statements are not yet on team-b/main (checked 3b8edbc8); will reuse when present.

First root `RieszChaos.ProofsB.mid_common_translation_fibre` in MidShiftDensity.lean, helpers `mid_near_identity_volume`, `mid_near_identity_weighted`, `mid_velocity_density_ratio`: a 1/2-Lipschitz perturbation of the identity on each common velocity fibre has inverse-volume cost 8 via normalized 3-dimensional Hausdorff measure; the bounded strong log derivative gives the pair density ratio exp(2M) for shifts ≤1. Exact weighted fibre inequality, fixed x_i,x_k and relative velocity, no independence of impulse, no N-loss. Four declarations compiled with pinned Lean 4.37.0, standard three axioms only. Next: product-fibre upgrade and common shift variations/annular impulse bounds.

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
