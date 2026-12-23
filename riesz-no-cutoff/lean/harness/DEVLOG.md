# Deviation log

## D1 — Smoothness exponent and non-vacuity

- **Paper:** `χ` is smooth and non-increasing (389–390); profiles are uniformly
  Schwartz (106–120).
- **Lean before correction:** used `ContDiff ℝ ⊤`, which is real-analytic in
  this Mathlib version, for `SmoothCutoff` and `UniformSchwartz`.
- **Lean now:** uses `ContDiff ℝ (⊤ : ℕ∞)` at Prelude.lean:224 and
  Profile.lean:162,252,262. `standardCutoff x = smoothTransition (2 - x)` proves
  `exists_smoothCutoff`; `exists_baseProfile` and `exists_strongProfile` record
  the local-time example of TeX 122–126 as separate open nodes.
- **Effect:** correction of the definition to the paper's intended generality,
  not a weakening. All other hypothesis structures were checked for elements;
  constructive witnesses were added for the Vlasov, propagator, centring,
  Schatten, covariance and second-chaos predicates as appropriate.
