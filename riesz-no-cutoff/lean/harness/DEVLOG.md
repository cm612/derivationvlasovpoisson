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

## D2 — Local profile existence is restricted to `1 < α ≤ 2`

- **Before:** `exists_baseProfile`, `exists_strongProfile` and `exists_flatProfile` accepted any `IsRieszExponent α`, asserting local existence for all `1 < α < 3`.
- **Review:** for `α > 2` the field loses `α - 2` derivatives and no suitable local smooth-space theory is available here.
- **Now:** all three existence statements require `1 < α ≤ 2`. `exists_baseProfile` is derived from `exists_strongProfile` via `StrongProfile.toBaseProfile`; only the strong and flat examples remain open proof nodes.
- **Effect:** no headline theorem loses any case, since every use lies in the restricted range.
