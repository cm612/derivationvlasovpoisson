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
