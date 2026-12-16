# Phase 2 review findings and resolutions

Status: OPEN until the fix round is applied, then RESOLVED (with the commit).

| # | Source | Item | Finding | Resolution |
|---|---|---|---|---|
| F1 | auditor S1–S2 | `FixedTimeEstimate` (S2Log/FixedTime) | N₀, N₁ chosen after fin, f, ψ; Theorem 1 needs them uniform over the data class | Reorder: N₀, N₁ depend only on ω, T, c, M, B, Ψ, A, δ (∃ before ∀ fin f ψ). Keep P chosen after fin, f, ψ |
| F2 | auditor S1–S2 | `increment_bound_of_exceptional_times` (S2Log/Bootstrap) | false: missing 0 ≤ a, 0 ≤ Lq, 0 ≤ η | add the three hypotheses |
| F3 | auditor S1–S2 | `abs_le_of_mesh` (S2Log/Mesh) | missing 0 ≤ L | add it |
| F4 | auditor S1–S2, infra | docstrings (Conventions, Main, Challenge, TVBound, TVDeduction) | say tvDist is half the paper's TV; Mathlib's tvDist is the full L¹ mass |μ−ν|(univ) | fix docstrings; PLAN S8/D2 becomes "same normalisation (L¹ mass); the paper does not define ‖·‖_TV" |
| F5 | auditor S1–S2 | `IsShortDatum` | derivative norms are max-norm on Phase, not Euclidean on ℝ⁶ | Part A entry (B changes by a bounded factor; B is universally quantified) |
| F6 | auditor infra | `ode_unique_of_logLipschitz` | uniform-in-t global hypothesis; classical solution gives only compact-interval bounds | moot after F7 (characteristics of a classical solution have a C¹ field; Osgood node A.I1.6 dropped unless a use remains) |
| F7 | auditor infra | `IsClassicalVPSolution`, `exists_vlasovCharacteristic`, `measurePreserving_characteristic` | with only ρ bounded, E is only log-Lipschitz and t-continuity of E is not given: characteristics and Liouville not derivable | Adopt the usual notion of classical solution in the Vlasov–Poisson literature (as in Rein's survey): f ∈ C¹(ℝ×ℝ⁶), f ≥ 0, f_t integrable, the self field E jointly continuous, C¹ in x with ∇ₓE jointly continuous, and bounded on [−T,T]×ℝ³ for every T; Vlasov equation pointwise. Drop `density_bounded` (derived from bounded E by transport and the data's velocity decay). Liouville for characteristics takes Lipschitz E as hypothesis, discharged by eq:bounds after transport |
| F8 | auditor infra | `law_exchangeable` | no measurability of fin | add `Measurable fin` and `0 ≤ fin` (or IsShortDatum) |
| F9 | prover S3 | eq:force outer part | needs a signed (variance) Bernstein; `bernstein_sum_le` is for non-negative variables | add `bernstein_signed` (Bennett/Bernstein for centred bounded variables, vector-valued by coordinates) to Infra/Probability/Bernstein.lean |
| F10 | prover S3 | `SlicedBounds.mass` | needs mass conservation | add `vp_mass_eq_one` to Infra/VP/Bounds.lean (or into `VPBounds`, which already bundles ∫ f_t = 1) |
| F11 | prover S1–S2 | `VPBounds.fieldContDiff` | E_t ∈ C² needs Hölder ρ via A.I3.5 | no change; route note for A.I4.7 |
| F12 | auditor S3 | `SlicedBounds` (S3Product/Defs) | no measurability of f t: withDensity and Bochner junk values break the field cancellation | add `Continuous (f t)` (true for classical solutions) |
| F13 | auditor S3 | `omit_failure_prob_le`, `omit_base_le` | range 1 ≤ Λ ≤ C₁(log N)^{C₁} empty for C₁ ≤ 0 | no change; proof of `OmitStatement` replaces C₁ by max C₁ 1 |
| F14 | prover S5 | `productLaw_eq_pi` | declared in both S2Log/Defs and S3Product/Defs: modules importing both fail | move one copy to Setting/Densities.lean, delete both duplicates, fix imports (S5 ForceDefect then imports ForceAssembly) |
| F15 | prover S5 | Remark 7 `FluctuationStatement` | allows a different time t_k per pairing (paper: one t) | accept, deviation *stronger* |
| F16 | prover S5 | `fluct_derivative_identity` | merges steps (2)–(3) of the Remark 7 sketch; sign −𝓡 per the paper | no change; prover reports STATEMENT_ISSUE if the sign is wrong |
| F17 | prover S4 | `fixed_time_holds` placeholder in S2Log/FixedTime | name clash, import direction S4 → S2 | delete the placeholder; `fixed_time_of_averaging` (S4Average/Assembly) proves `FixedTimeEstimate`; MainTheorem combines `main_of_fixedTime` with it |
| F18 | auditor S5 | `EncounterStatement` (b) | `∀ i : (N : ℕ) → Fin N` has no inhabitants (Fin 0 empty): vacuous | index the tagged label inside N ≥ 2 (label 0 of Fin (N+2), or ∀ N ≥ 2, ∀ i : Fin N in a sup) |
| F19 | auditor S5 | `FluctuationPathLimit` | covariance not identified | Stage B replaces it by rev3 Thm 4 (D13); keep as Prop |
| F20 | auditor S5 | `FluctuationStatement` | b_k hypotheses, uniqueness of the adjoint solution not stated | no change: the proof gives ⟨𝒵_N(t),φ⟩ ≈ ⟨𝒵_N(0), b_0⟩ for every admissible b, so limits coincide |
| F21 | auditor S5 | Remark 5 chaos clause | Measure.map junk unless maps measurable | no change: measurability follows from continuity of flows (proof obligation) |
| F22 | auditor S4 | `FixedTimeEstimate` clause 1, `averaging_core`, `DN_primitive_eq` | P at t uses data up to t + l; Lipschitz claimed on (−1, T+1) is false near T+1 | restrict to t ∈ (−1/2, T + 1/2) and l ≤ 1/2 (→ expert review) |
| F23 | auditor S4 | `goodSet_exists` | only at one K; consumers need ActiveBounds and IsGoodFor at the same K | state for every K ≥ C(log N)^κ |
| F24 | auditor S4 | `caps_bound` | no pointwise bound for the centred g^l; deterministic estimates of the bad colourings need it | add the g-remainder and a crude sup bound ‖gP‖ ≤ N^κ |
| F25 | auditor S4 | colouring | E_ξ colourSum = lastSumTriple/8 and the union over 𝒢 not stated | add `colourSum_expectation` |
| F26 | auditor S4 | `averaging_exponent_inequalities` | missing p/(N m ε)·polylog → 0 | add it |
| F27 | auditor S4 | assembly | max_i |ΔF_i| ≲ pM for labels with w_i = 0 | from `force_row_bound`; assembly note |
| F28 | auditor S4 | `FixedTimeEstimate`, `DN_primitive_eq`, `FixedTimeBad` | 𝔇_N P required at every fixed t for a.e. Z; the paper has it only for a.e. t along trajectories (K_ε only Lipschitz) | → expert review: reformulate with an explicit derivative Q (eq:translation) and the integral identity along trajectories |
