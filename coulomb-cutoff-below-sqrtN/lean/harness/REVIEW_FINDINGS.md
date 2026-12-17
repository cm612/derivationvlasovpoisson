# Phase 2 review findings and resolutions

Status: RESOLVED 2026-12-16 (fix rounds 1 and 2 applied; statements frozen, H5).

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
| F29 | expert | Challenge.lean module doc, PLAN S4 | describe the pre-F7 class | fix texts |
| F30 | expert | PLAN S8, D2 | say tvDist is half | PLAN updated (orchestrator) |
| F31 | expert | `FixedTimeEstimate` (F22, F28) | 𝔇_N P interface unusable by §2 (measurability, FTC) and false near T+1 | adopt notes/prop_fixed_statement.md: explicit Q, integral identity for a.e. Z₀, measurable G; P may depend on A, δ (D7); S2Log helpers and S4 `averaging_core` restated accordingly; DN_primitive_eq kept as an internal §4 lemma (true at fixed t for a.e. Z) |
| F32 | expert | A.I4.4 `velocity_decay`, `vp_bounds` | `field_bounded` is qualitative; uniform constants need sup_{|t|≤T+1} ‖E_t‖∞ ≤ C(ω,T,c,M,B) for every classical solution | add `vp_field_apriori_bound` (retarget A.I5.1) as a dependency of A.I4.4; route Lions–Perthame moments or Pfaffelmoser–Schaeffer–Horst, energy bound for ω = −1, time reversal for t < 0 |
| F18' | expert | EncounterStatement (b) | confirmed | `Tendsto (fun N => ⨆ i : Fin N, initialLaw fin N (encounterEvent (Φ N) T (r N) i)) atTop (𝓝 0)` |
| F23' | expert | goodSet_exists | confirmed | ∀ C₀ ≥ C₁₂, κ₀ ≥ κ, N₀ after them, N ≥ 3 |
| F24' | expert | caps_bound | confirmed | per shell ‖∇_v(primPQ − primPUncQ)‖ ≤ C₄ l r_k / N; crude ‖g^l‖ ≤ N^κ |
| F25' | expert | colourSum_expectation | confirmed | E_ξ colourSum = (1/8) Σ_{i≠j ∈ 𝒢, k ∉ {i,j}} |
| F26' | expert | exponents | confirmed | add log^κ N · p/(N m ε) → 0 and the log^κ versions of m(pM)² → 0, mτpM → 0, p/(Nτε) → 0 |

# Stage B (rev3) Phase 2 review findings

Status: OPEN (auditor rounds in progress; resolutions decided with the lean-expert REVIEW).

| # | Source | Item | Finding | Resolution |
|---|---|---|---|---|
| G1 | auditor B1 (statement layer, §1, §2) | `IsLongDatum` (Setting/Data) in LongMainStatement, Visits, FluctRate, Props 5/6 | constants of eq:data hidden under ∃, so C is chosen after the datum: no uniformity over data with given constants (paper: C depends on the datum only through its constants) | OPEN: candidate fix a constants-exposing class `IsLongDatumWith` (new definition, Stage A unchanged) and ∀ constants ∃ C ∀ datum |
| G2 | auditor B1 | `LogCorrectionStatement` (PropLog) | "locally Lipschitz P with 𝔇_N P" replaced by the a.e. integral identity along flows; P need not be continuous; bounds only on [0,T] | OPEN: likely accept as different form (as rev4 Prop 3, D7) and log a deviation |
| G3 | auditor B1 | eq:manytests, eq:bias, Remark 2(i)/(ii), Remark 8, Remark 9 | no statements yet | being written (third skeleton writer, B.1.x) |
| G4 | auditor B1 | `FluctLimitStatement`, `fluctElement`, `fluctPath` | junk values (fluctElement = 0 off L², fluctPath = 0 if not continuous, Bochner 0 if non-measurable) not excluded; paper asserts Z_N ∈ C([0,T], H^{-r}) | OPEN: consider adding the regularity clause (a.s. L² and continuity of paths) to the statement |
| G5 | auditor B1 | `FluctRateStatement` | `∫⁻` of a possibly non-measurable sup is a lower integral; `IsAdjointFamily` assumed (existence = adjoint_solution_C2b, proved) | OPEN: add measurability clause or accept; adjoint family assumption acceptable (existence proved separately) |
| G6 | auditor B1 | `collisionRate` in VisitsStatement | main term π/2∫∫|v−v'| f f' is a Bochner integral without integrability; with f ≲ ⟨v⟩^{-n}, n > 3 only, ∫|v| f may diverge (n ≤ 4) | RESOLVED (orchestrator): no change. The paper proves finiteness itself (eq:flux, L2030-2038: "we need no first moment"), node B.6.1 `flux_finite`, so the Bochner integral is not junk once B.6.1 is proved |
| G7 | auditor B1 | `forest_lemma_general`, `tree_incident_sum_le` | extra claims beyond the paper (stronger) | accept (writer's auxiliary statements; risk only) |
| G8 | auditor B1 | `delete_lemma` | hypothesis N sup∫H ≤ C₁ N^{σ₀(θ)} weaker than ≲ 1 (stronger lemma) | accept |
| G9 | auditor B1 | `long_deduction` | concludes relative to g; Theorem 1 relies on `return_from_g_to_f` (B.1.8, not yet audited) | audit B.1.8 in the §1-rest round |
| G10 | auditor B1 | solution class | wider than "the" classical solution | accepted (D1, D4) |
| G11 | writer §4 | `PairShift N`, `PairShift.Spec` (Long/S4Pair/Defs) | §4 abstracts the §3 velocity shift instead of using `velocityShift` (B.3.3, written in parallel) | OPEN: fix round instantiates §4 with `velocityShift` or proves Spec from §3 (see §4 audit) |
| G12 | auditor §3 | `H_row_bound` (S3Shift/ExpLinear) | σ, C_Λ unrestricted while c₀ is chosen after them: false for large σ (row sum ~ L^{2σ}m⁴C_Λ²) | OPEN: fix round: σ ≤ σ₀ (σ₀ before c₀) or the paper's b̂ = N^{o(1)}b reading with σ chosen small first |
| G13 | auditor §3 | `ShiftImage`, `H_row_bound`, `bHat` (ExpLinear) | ShiftImage needs the H-row bound at the new points Z̃; H_row_bound gives it at Z with radius 4m, no enlarged majorants: no link from good Z to Z̃ ∈ ShiftImage | OPEN: fix round: enlarge the majorants (radius 8m) as the paper says (L1043-1047) and state the bound at Z̃, or add the bridge lemma |
| G14 | auditor §3 | `velocityChange_exists` (S3Shift/Inverse) | conclusion ‖Z̃ − Z‖ ≤ C_σ L^σ mM₁ without the paper's ≪ η and σ unrestricted; det_expansion/ShiftImage assume ‖ṽ − v‖ ≤ η separately | OPEN: fix round: add the η-smallness conclusion (for σ ≤ σ₀, N ≥ N₀) |
| G15 | auditor §3 | `exp_linear_term_le`, `transfer_through_change` | hypothesis |h| ≤ b̂ may be unsatisfiable for arbitrary constants (vacuous) | accept: instantiated with the constants of `hShift_dominated` |
| G16 | auditor §4 | `PairShift.Spec` and all `PairFixedTimeShift` statements (S4Pair/Defs, Each, Active, WeightDeriv, BiEi, Replace, ADiff) | Spec leaves B, J as bare functions with only upper domination: B, J huge satisfy Spec and falsify qLab ≤ CA D0 A_*, J_i bounds, B_i(|e|+B_i) ≪ p, the N^k bound | OPEN: fix round: drop `PairShift`, use the §3 objects (velocityShift, shiftCutoff, explicit B, J, d) and §3's conclusions as hypotheses or lemmas (G11) |
| G17 | auditor §4 | `PairShift.Spec` vs §3 | not implied by §3: domination only for t ∈ [0,T], N ≥ N₀ (Spec: all t); transport identity D₀d = −K^m/N + A not stated in §3; tilde_locLip absent; cutoff evaluated at the new variables in §4 but at the original Z in §3 and the paper (L1001-1006, L1275); tilde_eq demanded globally (§3: in a ball) | OPEN: fix round (with G16); add the transport identity to §3 as a claim |
| G18 | auditor §4 | `taylor_identity` (Taylor) | arbitrary `PairEnv`: no transport of g, no cut = 1 near (t, Z), no differentiability of d: false for general g | OPEN: fix round: add the hypotheses the paper uses (g transported, cut = 1 locally, d differentiable) |
| G19 | auditor §4 | `RowsAbsStatement` third conjunct (R) | CA L^σ (τ + p/(Nτε)) ≤ CA L^{-c₁} with c₁ before ∀σ: false for σ > 4 − c₁ | OPEN: fix round: no L^σ on the "≪ 1" bracket (as printed L1259-1262) |
| G20 | auditor §4 | `ADiffStatement` clause 3 (ADiff) | N^k bound for every solution of the implicit residual system, not the actual path; system may be singular off the good set | OPEN: fix round: state it along the actual path (cut-contracted), as the paper |
| G21 | auditor §4 | `PairSol.disp`, `DispersionHyp` (S1Intro/Defs) | eq:disp only on 0 ≤ s < t ≤ T; §4 paths run on [t − m log²N, t + τ log²N] and leave [0,T]; the paper works on [−1, T+1] | OPEN: check paper L242/L515/L1448; widen `DispersionHyp` to the window the paper uses if so |
| G22 | auditor §4 | `CapStatement` (Cap) | dropped clause "for r ≤ 2l the last estimate gains ⟨u⟩^{-1}" (L1137-1139), used in the short average | OPEN: fix round: add the clause |
| G23 | auditor §4 | `pair_derivative` (CommonLabel) | no continuity in t of u ↦ U_u(φ_u z, φ_u z') | OPEN: fix round: add the hypothesis (or specialise to g) |
| G24 | auditor §4 | `IsRowGoodLong` clause 4, `HDg` | diagonal excluded (harmless); Bochner junk if non-integrable makes the row condition trivial | OPEN: fix round: add integrability to the row condition or use lintegral |
| G25 | auditor §4 | `ShortAverageStatement` | no measurability of 𝒢fun, sh: junk integral 0 makes it vacuous | OPEN: fix round: add measurability hypotheses |
| G26 | auditor §4 | `PairFixedTime(Shift)` | ∀ C₁ C₂ : ℝ (stronger than the fixed eq:occ constants) | accept |
| G27 | auditor §5 | `slowKernel` (S5Paths/SlowPartners) | `∫ s in 0..LJ,` body swallows the `+ η²·1{…}/max(S,d)` term (precedence): wrong kernel | OPEN: fix round: parenthesise |
| G28 | auditor §5 | `ThirdParticleConclusionStatement`, `same_third_particle_bound` | budget ℳ log²N per test; paper O(ℳ) per test and log²N from the number of tests (combined ℳ log⁴N ≠ required ℳ log²N) | OPEN: fix round: budget O(ℳ) per test |
| G29 | auditor §5 | `MultiplicityStatement`, `multiplicity_bound` | exceptional set chosen per (w,l,q) inside the negation (paper: one set for all centres and intervals); last window not capped at a + LJ | OPEN: fix round: ∃ one set before ∀ (w,l,q); cap the window |
| G30 | auditor §5 | `VisitTwiceStatement` (ProofPaths) | translation by the representative path e (|e| ≲ ρ) missing (e ≡ 0) | OPEN: fix round: quantify over e with |e| ≲ ρ |
| G31 | auditor §5 | `NearLabelsStatement` | only the mean N·μ(ball) ≤ C L^{3.9}; the count of labels near z_i (Bernstein) is not stated and paths_of_pathcount has no premise for it | OPEN: fix round: state the probabilistic count as the claim |
| G32 | auditor §5 | `impulse_of_speed` (Impulse) | missing the shell bound C/(N l w) for l ≥ ε, the time bound C l/w, the low-speed clause and "faster contacts cost O(η²/N)" | OPEN: fix round: add the clauses |
| G33 | auditor §5 | `Exponents.lean` (extended range) | most extended-range inequalities absent (γ₁+w ≤ 7.72, γ₁ ≥ h, Mη/(UH) ≤ L^{-0.009}, L^{-0.04}, eq:pathK L^{-0.03}, L^{-0.38}, L^{-0.40}, 1.10−h/2−z/2, L^{-0.19}ξ, 2.29−z, L^{-0.09}) | OPEN: fix round: add them |
| G34 | auditor §5 | `Exponents.lean` (standard range) | not stated: eq:pathK, L^{-1.465}, L^{9.268−Q} and b/η, Nπ ≲ L^{-7}, ‖B‖∞ ≤ L^{-δ}ξ, L^{9.24−Q−3h/4−2.25z}, combined L^{-0.025}, θ < 5.008 − z_*, l + Hξ ≲ KW (hypothesis of first_estimate never derived) | OPEN: fix round: add them; derive the first_estimate hypothesis |
| G35 | auditor §5 | `low_mid_sum` (LowMid) | hard-wired to 4.73, β ≤ 67/120; no extended-range version (4.77, L^{-0.03}) | OPEN: fix round: add the extended version |
| G36 | auditor §5 | `MultiplicityStatement`, `ThirdParticleConclusionStatement` | count up to the global stop; paper up to the individual stop of j; with the global stop they hold only after eq:partner, while partner_bound's route uses them (circular) | OPEN: fix round: individual stops (|ė_j| = ξ) |
| G37 | auditor §5 | `PathCountStatement` (Pathcount) | restricted to l ∈ [ε, b]; paper "for each i, J, l" and the bound shrinks with l | OPEN: fix round: all l as printed, or justify the range from its uses |
| G38 | auditor §5 | `FarFieldTimesStatement` | existential C' in C'e^{-c'𝒫} | accept (O(·) claim) |
| G39 | auditor §6/§1 | `return_from_g_to_f` (S1Intro/Vacuum), `long_deduction` clause 3 | the TV conclusion of Theorem 1 (vs f_t^{⊗k}, C√k N^{-b_β+ν}) is not transferred: only the event is; long_deduction gives TV vs g^{⊗k}; LongMainStatement clause 3 unreachable from the stated pieces | OPEN: fix round: add the TV transfer (paper step 6, L737-751, conditioning relative to f_t^{⊗N}) |
| G40 | auditor §6 | `pair_count_concentration`, `pair_count_sum` vs `cylinder_tests` | concentration only for the cylinder tests; the endpoint and slow tests in the upper bound have probability bounds but no count bounds | OPEN: fix round: state the count concentration for every indicator ("for each indicator", L2113-2126) |
| G41 | auditor §6 | `visit_grid_monotone` vs `VisitsStatement` | the choice κ ≤ cν (10κ/126 ≤ ν) and existence of ϕ, C_g (`exists_mollifierConstant`) are implicit in the assembly | OPEN: fix round: add an assembly lemma `visits_of_pieces` stating Theorem 3 from the §6 pieces with κ, ϕ, C_g chosen |
| G42 | auditor §1 | `positive_isLongDatum` (S1Intro/DataExamples) | hypothesis `IsShortDatum` (exponential moment, n = 4) stronger than the paper's positive C² density with f_in ≲ ⟨v⟩^{-n} and bounded log-derivatives | OPEN: fix round: state with the paper's hypotheses |
| G43 | auditor §6 | `VisitsStatement`, `Remark8Statement` | C may depend on the G bound of ‖∇E‖ (paper: only h₀) | accept (‖∇E‖ is bounded by the datum and T) |
| G44 | auditor §6 | `return_from_g_to_f`, `long_deduction` clause 1 | event for g has no positivity clause (log 0 = 0 junk) | accept (true; proof derives positivity) — or add positivity in the fix round |
| G45 | auditor §1 | `manytests_bound` | finite family Fin m of tests (paper: arbitrary tests) | accept (the paper's use is a finite family) |
