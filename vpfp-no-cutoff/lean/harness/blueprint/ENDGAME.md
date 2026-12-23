# ENDGAME: comparison, close encounters, centred force, entropy, the frozen statements (paper L750-1186, companion note)

Scope: `VPFP-rev1.tex` L750-1186 (comparison paths, close encounters, centred force, likelihood transfer, bound of `𝒜(T)`, transfer to
`P_N^{(k)}`, the forward equation) and `VPFP-occupation.tex` (pair occupation, `k = o(N^{1/3})`); each part of the frozen statements
`VPFPMainStatement` (`LimitEquation`, `IIDBound`, `EntropyCase`, `Empirical`, `Forward`) and of `SecondaryStatements`
(`RepulsionNoExplosionPart`, `RepulsiveIIDBoundPart/Claim`, `PathBoundPart`, `OccupationPart`, `EntropyRangePart`, `OccupationClaim`).
Scratch file: `scratch/blueprint/Endgame.lean` (namespace `VPFPChaos.Blueprint.Endgame`; imports the scratch files `Hierarchy, Stops, Girsanov, Limit`
(all oleans fresh in `scratch/blueprint`), `Setting/MainStatement`, `Setting/SecondaryStatements`, `Infra/Matching/ExpMoment`, `Infra/Entropy/Gibbs`,
`Stops/AngularProfile`, Part A `Superadditivity`, `Pinsker`; compiles with `LEAN_PATH=$LEAN_PATH:$PWD/scratch/blueprint`; `sorry` only). Every statement below is copied from it.
Conventions: `p = 256`, `p' = 256/255`, `d_0 = 3(1 - 1/p) = 765/256`, `b = N^{-2/3}` (`bR N`), `D = N^{-3/8}` (`Dd N`), `L = log N`, `q_N = failureRate`.

## 0. Plan, design decisions, settled questions

### 0.1 The two questions of the orchestrator

* **Which frozen statement needs `Λ_t` or `E sup|Λ_t|` (paper L922-923)? None.** The sentence "this estimate concerns the comparison only" is literal: `E sup_t|Λ_t|` is used
  nowhere downstream. The only consequence of the Girsanov change is the entropy bound `KL(law of comparison paths ‖ π^{⊗N}) ≤ 𝒜(t)/(4σ)` (`girsanov_klDiv`, GIRSANOV), and
  `likelihood_transfer` replaces the paper's `E e^{V - Λ_t}` argument by the Gibbs variational inequality `gibbs_le` (`Infra/Entropy/Gibbs`) on the time-`t` law (`comp_entropy_time`):
  `E V ≤ KL + log E_{ρ^{⊗N}} e^V`, with `V` *bounded* (`Vfun_bounded`: `0 ≤ V ≤ qNC_A²`), so no exponential moment of `Λ_t` and no stopping-time localisation of `Λ` is needed.
  No frozen or secondary statement mentions `Λ`.
* **Order of the constants, from `A_0` to `N_0`, for every final statement.** The order is the same for all of them; it is written in the docstring of `iid_bound_part` and repeated here:

  | step | constants | depends on | source |
  |---|---|---|---|
  | 1 LIMIT | `T_1, C_ρ, C_ℓ` (the solution `(f,E)` of `solution_data`: `ℓ(t) = C_ℓ t^{-9/512}`, `ρ_t ∈ L^{256}`, `K` integrable) | `I, α, M_α, Λ` | `solution_data` |
  | 2 STOPS | `A_0m`; `A_0 ≥ A_0m`; `l_0, C_0`; `A_1, M_1`; `M := max(M_1, 1)`; `A > max(A_1, A_0)`; `κ, C_s, C_A, T_0`; `C_stop, N_0^{stop}`; `T_stop := min(T_0, log 2/κ)` | `I, α, M_α, Λ` (not on `f`) | `stop_exists` (= `stop_in_original_variables`) |
  | 3 | `T := min(T_stop, T_1)` (any `T ≤` this works) | | |
  | 4 ENDGAME | `A_0^E := A_0^*(C_ρ)` (auxiliary sample threshold for the comparison, independent of STOPS' `A_0`: no circularity), `A_1^E := C_K(1 + A)`, `C_A`, `q`; then `C` of sections E3-E5; `N_0 := max` of all thresholds; `C` enlarged so that `N < N_0` is trivial (`tvDist ≤ 2`, `2 ≤ C q_N`) | all above | `iid_bound_part` |

  Dependencies never go back: `T, C_ρ, C_ℓ, A, M` are chosen before anything of section E3-E5, `N_0` last. For the occupation statements: `T, c` from `stop_exists`, then `K_0, C_1, C_occ` of `OccStar` (depends on `ε, c, σ, λ_0, r_0`), then `C_pair, N_0`, then `C`.
  For `ForwardPart`: the constants of `iid_bound_part` give `EntropyCasePart`; the forward statement adds no constant (contraction).

### 0.2 Design decisions

* **The comparison lives on `Sp N = Samp (Config N × ℝ) N`** (DYNKIN's sample space: marks `(z_0, e)`, `e` the exponential clock variable, plus `N` Wiener paths). `margin fIn N = f_in^{⊗N} ⊗ Exp(1)`; `toSp` (measure preserving, `toSp_measurePreserving`) identifies STOPS' `(Config N × noise) × ℝ` with `Sp N`.
* **`IsGoodStop`** packages the conclusion (i)-(iv) of `stop_in_original_variables` (probability `≤ C q_N`, `Good` before `ζ`, dual bound) with the properties the comparison needs and STOPS does not state (gap G-E1, G-E2, G-E3 below).
* **`CompSetting`** bundles one `(N, f_in, f, W, ζ)` with the hypotheses (`hsol`, `hstop`, `hρ`, `hF`, `hE`, `hmarg`). The comparison drift `δ_i(u) = 1_{u ≤ τ_i}(…)` is progressive and bounded (`delta_good`), so `girsanov_klDiv` applies.
* **Inner/outer force.** `K_D` and `K_{b,D}` are defined with the periodic `dper`; `K_{b,D} = K_D` away from `b ≤ r < D`.
* **`+1` terms** of `eq:close` are absorbed in `D^{-1}`. **Likelihood transfer** by `gibbs_le`. **`Gronwall`** in the integral pointwise-in-`t` form (`gronwall_source`), also with time-dependent source `r(t)` for the note.
* **`tvDist` is Mathlib's `L¹` normalisation** (twice the paper's `sup_A`); Pinsker `tvDist ≤ √(2 KL)` (Part A `tvDist_le_sqrt_klDiv`); all constants absorb the factor 2.
* **Forward equation**: `survLaw` (law restricted to `t < ξ_N`, wrapped positions) dominated by `ν_t` (`forward_dominate`), proved in the separate blueprint `FORWARD.md` (`scratch/blueprint/Forward.lean`; **no differentiation of the flow**: the `feynman_kac_sub` of the first version is dropped), which uses `weak_timedep` (corrected form); contraction by a Markov kernel (`forward_contraction`); equality for `ε = 1` (`forward_equality_repulsion`).
* **Common `T`.** Every part is proved for a `T_0` and all `T ≤ T_0` (monotone), so the master statements (`main_statement`, `occupation_claim`) take the minimum of the `T_0` and the maximum of the `C` of the parts.

### 0.3 Torus lift audit (every `ℝ³` / `ℝ^{3k}` integral in ENDGAME)

For `geom = torus` the particles live on `ℝ³`; the laws `ν_t`, `ρ_t` live on the cell `𝒪`. In every statement the positions enter through `rd` (periodic distance), `dper`, `wrap`, or periodic `K`; the checks:

| item | integral | torus reading |
|---|---|---|
| `shell_integral` (`E3`) | `∫_{r<2b}` of two independent `ρ`-points | density of `wrap x - wrap y` on the cell is `≤ ‖ρ‖_2²` by Cauchy-Schwarz in the cell; the ball `B_{2b} ⊂` cell for `N ≥ N_0` (`b → 0`); statement uses `rd`, no lattice sum needed |
| `initial_pair_close` | two initial positions within `2b` | same, with `f_in` bounded by `M_α`, density of the difference `≤ M_α` |
| `pair_reach_bound`, `labels_bound` | reach of a pair | `rd`; lifts only through the Dynkin step (STOPS audit) |
| `inner_integrals` (a),(b) | `∫ |K_{b,D}(x - y)|^s ρ(y) dy` | `K_{b,D}` periodic with support in `{rd ≤ D}`; the cell contains one lattice representative per point (`D < 1/2`); bound `C b^{d_0-4}` via `‖ρ‖_∞`-free Hölder: `‖ρ‖_{256}`, torus `L^{256}` norm of the periodised density |
| `thin_exp_bound` | densities of `x_i - x_j` | difference of wrapped points, density `≤ ‖ρ_t‖_2^2` (`ρ_t ∈ L^1 ∩ L^{256}`, so `L²`) |
| `bias_bound` | `∫ K_D(x - y) ρ(y) dy - F(x)` | `F = canonicalField` is the periodic field (`solution_data`, K integrable on the cell); `dper` convolution |
| `force_decomposition`, `deleted_columns` | none (finite sums) | pointwise algebra |
| `likelihood_transfer`, `comp_entropy_time` | `KL(wrapped law ‖ ρ_t^{⊗N})` | both sides on the cell; the map `wrapConfig` is measurable, `klDiv_map_le` (Mathlib) gives KL of wrapped ≤ KL of lifted (not needed in the other direction) |
| `forward_dominate`, `forward_contraction` | `ν_t` on the cell | `wrapConfig` in `survLaw`; weak form tested with `IsForwardTest I.geom` (functions on the cell) |
| `occ_shell` (`OccStar`) | `∫_{|z| ≥ r_*}`, `z = x_1 - x_2` | for the torus the relative variable is on the cell; `starIntE` taken over `‖q.1‖` ≥ `rmin` with `q.1` the representative of least norm, the lattice-sum of the relative-variable integral is the 10-line `∑_n e^{-|n|/(2(p-1))} < ∞` computation of STOPS (G3); the weight `e^{±λ a/r}` is bounded away from `r ≈ 0` and `Ψ` is cut at `r_0 < 1/4 <` half the cell |

No integral over `ℝ^{3k}` without a cell restriction occurs; the only one with a lift is `occ_shell`, handled as in STOPS (G3).

### 0.4 Default values (each hypothesis)

* **`solAt` after the lifetime** (`z_0` junk): used only at `t < ζ` (`Z = solAt(t ∧ ζ)`, `delta` has the indicator `u ≤ τ_i`); `ζ < lifetime` a.s. when finite (`lt_life`); in `DynkinPair`/`FluxBound` the integrands carry `1_{t<ζ}`.
* **`toReal`**: only in `switch_cost` (finite probabilities, `ℙ(ζ ≤ T) ≤ 1`) and `exponents`; `tvDist` is in `ℝ`, built from `ENNReal` with finite masses.
* **`g` at 0 / `K` at coinciding points**: `force` is used only on `Good` configurations (`r_ij > r_* > b`), and in `inner_bound` the kernel `K_{b,D}` is evaluated only for `rd ≥ b > 0`; `KD` vanishes at lattice points by definition (no value assigned there).
* **`Real.log N`** only for `N ≥ 3` (`log N ≥ 1`); `failureRate` positive.
* **Integrals / `canonicalField`**: `canonicalField` is `0` where the integral diverges; `solution_data` gives integrability of `K(x - ·)ρ_t` a.e. in `t` and `x` (field bounded by `ℓ(t)`).
* **`E t` for `t > T`**: `E` is only used on `[0,T]`; `delta` carries `1_{u ≤ T}`.
* **`pathMap`** is all-`†` when `T ≥ lifetime` (`forward_contraction` uses survival to `T ≥ t`).
* **`margAt`** at `t = 0` equals `f_in` (hypothesis `hmarg` on all `[0,T]`).
* **`ENNReal` subtraction**: only `ofReal` of nonnegative reals; `tvDist ≤ 2`.
* **Shift invariance (orchestrator's correction 4).** Every `h` passed to `IsGoodStop.dual`, `.flux`, `.dynkin` is invariant under a common shift of positions *and* velocities (`shift a b z`): `shellH` (function of `rd`), `|K_{b,D}|`-products and pair-distance functions (functions of `x_i - x_j`), the centred-force quadratic forms (sums of `K(x_i - x_j)`), `occPsi` (function of `(z,u) = (x_1 - x_2, v_1 - v_2)`), `fluxTerm` (depends on `x_{ι m} - x_l` and `∇_v ψ` of a shift-invariant `ψ`); the `DualBound` statement quantifies over shift-invariant `h` only.

### 0.5 Independent groups (to give to provers)

| group | contents | lines | depends on |
|---|---|---|---|
| E-A | E0 (defs, `toSp`), `IsGoodStop.mono`, `solution_data` (from LIMIT) | 80-150 | LIMIT |
| E-B | `delta_good`, `comp_eq_original`, `comp_exchangeable` | 100-150 | E-A, GIRSANOV |
| E-C | `comp_entropy_path`, `comp_entropy_time` | 60-100 | E-B, `girsanov_klDiv` |
| E-D | `shell_integral`, `initial_pair_close`, `pair_reach_bound`, `mAct_le_reach`, `labels_bound` | 120-180 | E-A, STOPS `dual` |
| E-E | `inner_integrals`, `inner_bound`, `bias_bound` | 100-150 | E-A |
| E-F | `deleted_columns`, `force_decomposition`, `iid_Q_bound`, `Vfun_bounded` | 120-180 | `schur_test` |
| E-G | `thin_inequality`, `thin_exp_bound` | 150-250 | `exp_moment_bound`, `PartitionMean` |
| E-H | `likelihood_transfer`, `Y_second_moment`, `integrand_bound`, `gronwall_source`, `exponents`, `calA_bound` | 150-250 | E-C..E-G |
| E-I | `comp_block_tv`, `switch_cost`, `iid_bound_part` | 120-200 | E-H, Part A |
| E-J | `transfer_small`, `particle_klDiv_le`, `particleLaw_symmetric`, `blockAvg`, `block_variance`, `entropy_case_part`, `empirical_part` | 150-250 | `transfer_le`, E-I |
| E-K | `weak_timedep` (time-mesh proof) | 60-100 | none (independent) |
| E-L | `forward_dominate` = FORWARD.md groups F-A..F-H | 700-1000 | E-K, Part A Liouville |
| E-M | `forward_equality_repulsion`, `forward_contraction`, `forward_part` | 100-200 | E-K, E-L, E-J, STOPS |
| E-N | `OccStar` (angular d = K_0 h and inner part) | 400-600 | `Stops/Angular*` |
| E-O | `occ_shell`, `occ_pair`, `occupation_part`, `labels_bound_note`, `inner_bound_timeint`, `calA_bound_note`, `path_bound_part`, `entropy_range_part` | 250-350 | E-N, E-H, `IsGoodStop.dynkin/flux` |
| E-P | assembly (`main_statement`, `repulsive_claim`, `occupation_claim`, `all_frozen`) | 60-100 | all |

Independent: E-K, E-L (inside, see FORWARD.md), E-N, E-F; E-D and E-E can run in parallel.

## 1. E0: sample space, stop, setting

```lean
/-- The sample space of the comparison: `((z_0, e), w)`: initial configuration, the independent exponential threshold `e`, and the noise paths. -/
abbrev Sp (N : ℕ) : Type := Samp (Config N × ℝ) N

```

```lean
/-- The law of the initial data and the threshold: `f_in^{⊗N} ⊗ Exp(1)`. -/
noncomputable def margin (fIn : Phase → ℝ) (N : ℕ) : Measure (Config N × ℝ) :=
  (Measure.pi fun _ : Fin N => initialMeasure fIn).prod (expMeasure 1)

```

```lean
/-- Reordering of the sample space used by `OccupationPart` and `stop_in_original_variables`, `((z_0, w), e) ↦ ((z_0, e), w)`. -/
def toSp {N : ℕ} : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → Sp N := fun ω => ((ω.1.1, ω.2), ω.1.2)

```

```lean
/-- `toSp` is a measure preserving measurable equivalence (a product rearrangement). -/
theorem toSp_measurePreserving (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)] (N : ℕ)
    (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure W] :
    MeasurePreserving (toSp (N := N))
      (((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod (expMeasure 1))
      (PP fIn N W) := by sorry
```

```lean
/-- Relabelling of the sample: `(z_0 ∘ σ, e, w ∘ σ)`. -/
def permSp {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Sp N) : Sp N :=
  (((fun i => p.1.1 (σ i)), p.1.2), fun i => p.2 (σ i))

```

```lean
/-- The constants delivered by the exit estimates (STOPS): `Good` with `(M, A)`, the weight `(λ_0, κ, C_0)` of the dual bound, and the constant `C` of `P(ζ ≤ T) ≤ C q_N`. -/
structure StopConsts where
  A : ℝ
  M : ℝ
  l0 : ℝ
  κ : ℝ
  C0 : ℝ
  C : ℝ
  CF : ℝ
```

```lean
/-- Sanity conditions on the constants of `prop_weights`/STOPS: `λ_0 > 0`, `2cλ_0 ≤ 1`, `κ ≥ 0` and `κ T ≤ log 2` (so that `λ(t) = λ_0 e^{-κt} ∈ [λ_0/2, λ_0]` for `t ≤ T`), `A ≥ 0`, `M ≥ 1`, `C_0 ≥ 1`. -/
def StopConsts.Ok (c : StopConsts) (I : Interaction) (T : ℝ≥0) : Prop :=
  0 < c.l0 ∧ 2 * I.c * c.l0 ≤ 1 ∧ 0 ≤ c.κ ∧ (T : ℝ) * c.κ ≤ Real.log 2 ∧ 0 ≤ c.A ∧ 1 ≤ c.M ∧ 1 ≤ c.C0

```

```lean
/-- **The dual bound for the original process** (the conclusion (iv) of `stop_in_original_variables`), for translation invariant `h` (shifts of positions and of velocities). -/
def DualBound (I : Interaction) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (T : ℝ≥0) (c : StopConsts)
    (ζ : Sp N → ℝ≥0∞) : Prop :=
  ∀ (k : ℕ) (hk : 0 < k) (ι : Fin k → Fin N), Function.Injective ι → ∀ t : ℝ≥0, t ≤ T →
    ∀ h : (Fin k → Phase) → ℝ≥0∞, Measurable h → (∀ a b z, h (shift a b z) = h z) →
      ∫⁻ p, (if (t : ℝ≥0∞) < ζ p then h (fun l => solAt I p.2 p.1.1 t (ι l)) else 0) ∂(PP fIn N W)
        ≤ ENNReal.ofReal (c.C0 ^ k) ^ (1 / 256 : ℝ) *
          (∫⁻ z in Aset I.ε I.geom N c.A k, h z ^ (256 / 255 : ℝ) *
            ENNReal.ofReal (wk I N hk c.l0 c.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)

```

```lean
/-- `∑_m |∇_{v_m} ψ|` for a function of two labels. -/
noncomputable def gradV (ψ : (Fin 2 → Phase) → ℝ) (z : Fin 2 → Phase) : ℝ :=
  ∑ m : Fin 2, ‖gradient (fun v => ψ (Function.update z m ((z m).1, v))) (z m).2‖

```

```lean
open Classical in
/-- The external flux on the pair `ι` from the other labels: `∑_{l ∉ ι} (1/N) ∑_m ⟨K(x_{ι m} - x_l), ∇_{v_m} ψ(Z_ι)⟩` (the term `((N-2)/N)∫ ⟨K(x_i - y), ∇_{v_i}ψ⟩ dμ^{(3)}` of `hier_stopped_ineq`, before averaging). -/
noncomputable def fluxTerm (I : Interaction) (N : ℕ) (ι : Fin 2 → Fin N) (ψ : (Fin 2 → Phase) → ℝ) (z : Config N) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l => ∀ m, l ≠ ι m), ∑ m : Fin 2, (N : ℝ)⁻¹ *
    inner ℝ (I.K ((z (ι m)).1 - (z l).1))
      (gradient (fun v => ψ (Function.update (fun m' => z (ι m')) m ((z (ι m)).1, v))) (z (ι m)).2)

```

```lean
/-- **The flux bound for the original process** (the analogue of `DualBound` for the second conclusion of `prop_weights`, `LpW (Jflux) ≤ C_A C_0^{k+1}`, relabelled and transported like `stop_in_original_variables` (iv); gap G-E2). `prop_weights` bounds the *signed conditional average* `J`,
so the absolute value is **outside** the expectation: for `ψ` of class `C³_b` (`IsC3b`; for arbitrary `ψ` the Bochner integral below would be a default value) and shift invariant,
`|E[1_{t<ζ} fluxTerm(ψ)]| ≤ C_F (∫_{𝒜_2} |∇_vψ|^{p'} w_2^{-1/(p-1)})^{1/p'}`. On `{t < ζ}` the configuration is `Good`, so `fluxTerm` is bounded by `C(A) ‖∇_vψ‖_∞` and the Bochner integral is a genuine integral (measurability from `adapted`). -/
def FluxBound (I : Interaction) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (T : ℝ≥0) (c : StopConsts) (ζ : Sp N → ℝ≥0∞) : Prop :=
  ∀ (ι : Fin 2 → Fin N), Function.Injective ι → ∀ t : ℝ≥0, t ≤ T → ∀ (ψ : (Fin 2 → Phase) → ℝ) (K : ℝ), IsC3b ψ K → (∀ a b z, ψ (shift a b z) = ψ z) →
    ENNReal.ofReal |∫ p, (if (t : ℝ≥0∞) < ζ p then fluxTerm I N ι ψ (solAt I p.2 p.1.1 t) else 0) ∂(PP fIn N W)|
      ≤ ENNReal.ofReal c.CF * (∫⁻ z in Aset I.ε I.geom N c.A 2, ENNReal.ofReal (gradV ψ z) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I N (by norm_num : 0 < 2) c.l0 c.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)

```

```lean
/-- **Dynkin's formula for a pair, stopped at `ζ`, for the original process** (the original-variable form of `hier_stopped_ineq`; gap G-E3). For `ψ ≥ 0` of class `C³_b` on two labels and `φ ≥ 0`:
`(1/2) E ∫_0^{T∧ζ} φ(Z_ι) du ≤ E[1_{0<ζ} ψ(Z_ι(0))] + ∫_0^T E[1_{u<ζ} (𝒢^{int}ψ + φ/2)_+(Z_ι(u))] du + ∫_0^T |E[1_{u<ζ} fluxTerm(ψ)(Z(u))]| du`,
where `𝒢^{int}ψ = genK σ ψ z (intForce z)`. The signed flux average (`J` of `prop_weights`) is taken **before** the absolute value, as in `FluxBound` and in the companion ("pair the signed external drift"). Proof: `dynkin_killed` (D8) for the regularised original process (`stoppedSys_of_regProcess`, `IsRegProcess`; killing rate `W_N ≥ W_2 ≥ 0`, dropped since `ψ ≥ 0`), `1_{u<ζ} = 1_{u<ζ_1}1_{A_u<e}` and the average over `e` (`clock_survival`),
exchangeability to reduce the `N`-label generator to the pair `ι` (`genK_eq_configGen`, splitting `b = b⁰ + ext` as in `hier_weak_ineq`); `ψ(Z_{T∧ζ}) ≥ 0` is dropped. -/
def DynkinPair (I : Interaction) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (T : ℝ≥0) (ζ : Sp N → ℝ≥0∞) : Prop :=
  ∀ (ι : Fin 2 → Fin N), Function.Injective ι → ∀ (ψ : (Fin 2 → Phase) → ℝ) (K : ℝ), IsC3b ψ K → (∀ z, 0 ≤ ψ z) →
    ∀ φ : (Fin 2 → Phase) → ℝ, Measurable φ → (∀ z, 0 ≤ φ z) →
      (1 / 2 : ℝ≥0∞) * ∫⁻ p, (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
          ENNReal.ofReal (φ (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))) else 0)) ∂(PP fIn N W)
        ≤ (∫⁻ p, (if 0 < ζ p then ENNReal.ofReal (ψ (fun l => solAt I p.2 p.1.1 0 (ι l))) else 0) ∂(PP fIn N W))
          + ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, (if (u.toNNReal : ℝ≥0∞) < ζ p then
              ENNReal.ofReal (max (genK I.σ ψ (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))
                (intForce I N (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))) + φ (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l)) / 2) 0)
              else 0) ∂(PP fIn N W)
            + ENNReal.ofReal |∫ p, (if (u.toNNReal : ℝ≥0∞) < ζ p then fluxTerm I N ι ψ (solAt I p.2 p.1.1 u.toNNReal) else 0) ∂(PP fIn N W)|)

```

```lean
/-- **The stop of STOPS as used by the comparison**: the properties (i)-(iv) of `stop_in_original_variables`, transported to `Sp N`, plus the four properties the comparison needs and the
statement of STOPS does not give (see `stop_exists`, gap G-E1): `stop` (a stopping time of the filtration `filt`), `symm` (permutation invariance), `adapted` (the stopped solution is adapted) and
`lt_life` (strictly below the lifetime when finite), and two for the pair occupation (gaps G-E2, G-E3): `flux` and `dynkin`. -/
structure IsGoodStop (I : Interaction) (T : ℝ≥0) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (c : StopConsts)
    (ζ : Sp N → ℝ≥0∞) : Prop where
  meas : Measurable ζ
  stop : IsStopTime ζ
  symm : ∀ (σ : Equiv.Perm (Fin N)) (p : Sp N), ζ (permSp σ p) = ζ p
  adapted : ∀ t : ℝ≥0, Measurable[filt t] (fun p : Sp N => solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (ζ p)).toNNReal)
  le_life : ∀ p : Sp N, ζ p ≤ lifetime I p.2 p.1.1
  lt_life : ∀ p : Sp N, ζ p = 0 ∨ ζ p = ⊤ ∨ ζ p < lifetime I p.2 p.1.1
  prob : PP fIn N W {p | ζ p ≤ (T : ℝ≥0∞)} ≤ ENNReal.ofReal (c.C * failureRate I N)
  good : ∀ (p : Sp N) (t : ℝ≥0) (h : (t : ℝ≥0∞) < lifetime I p.2 p.1.1), (t : ℝ≥0∞) < ζ p →
    Good I.ε I.geom N c.M c.A 0 (solOf I h t)
  dual : DualBound I N fIn W T c ζ
  flux : FluxBound I N fIn W T c ζ
  dynkin : ∀ T' : ℝ≥0, T' ≤ T → DynkinPair I N fIn W T' ζ
```

```lean
/-- The wrapped position law `ρ_t` of the solution (a probability measure on `ℝ³`, carried by the cell, with density `r ∈ L^p`, `p = 256`; `‖r‖_1 = 1`). -/
structure PosLaw (G : Geometry) (ρ : Measure Pos) (Cρ : ℝ) : Prop where
  cell : ρ G.cellᶜ = 0
  dens : ∃ r : Pos → ℝ, Measurable r ∧ (∀ x, 0 ≤ r x) ∧
    ρ = volume.withDensity (fun x => ENNReal.ofReal (r x)) ∧
    eLpNorm r 256 (volume.restrict G.cell) ≤ ENNReal.ofReal Cρ
```

## 2. E1: inputs from STOPS and LIMIT

```lean
/-- **The stop for the comparison** = `stop_in_original_variables` (STOPS, as corrected by the orchestrator: `T := min(T, log 2/κ)`, shift invariant `h`) transported by `toSp_measurePreserving`,
**plus six properties not stated there** (gaps G-E1 to G-E3; all are properties of the construction or consequences of the marked estimates, no new estimate):
(v) `ζ` is a stopping time of `filt` (`ζ = ζ_1 ∧ clock` is the first exit of the adapted regularised process `Z_r` from the closed set `¬Good`, D6 `isStopTime_hitting`, or the first time `A_t ≥ e`, `e` a coordinate of `U`);
(vi) `ζ` is invariant under relabelling (the construction is symmetric);
(vii) `solAt(t ∧ ζ)` is `ℱ_t`-measurable (`regProcess_eq_solOf` identifies it with `Z_r(t ∧ ζ)`, adapted and continuous);
(viii) for **every** sample point `p` (not a.e.: `delta_good` asks `IsProg`/`IsStopTime` for all `p`, and `mAct_le_reach` is a pointwise statement, while `Z(t ∧ ζ)` may be discontinuous on a null set) `ζ p = 0 ∨ ζ p = ⊤ ∨ ζ p < lifetime`: `ζ = 0` when the datum is bad (`w(0) ≠ 0`, `z_0` a collision, or `¬Good` at time `0`), and otherwise `ζ` is the first exit time, at which the configuration is separated (`lt_lifetime_of_sep`: on `[0, ζ]` the configuration is `r_*`-separated (`Good`), so the regularised kernel with `ρ = r_*/2` coincides with `K` on a neighbourhood and the solution exists beyond `ζ`);
(ix) the flux bound `FluxBound` and (x) Dynkin's formula for a pair `DynkinPair` for the *original* process (needed only by the occupation; they are the original-variable forms of the second conclusion of `prop_weights` (`LpW (Jflux)`) and of `hier_stopped_ineq`,
obtained by the same relabelling/`ρ_0 → ∞` transport as (iv)). The constants do not depend on `f_in, W, N`. -/
theorem stop_exists (I : Interaction) (hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T : ℝ≥0) (c : StopConsts), 0 < T ∧ T ≤ 1 ∧ c.Ok I T ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ N : ℕ, 3 ≤ N → ∃ ζ : Sp N → ℝ≥0∞,
        IsGoodStop I T N fIn W c ζ := by sorry
```

```lean
/-- The properties of `IsGoodStop` are inherited by smaller `T`. -/
theorem IsGoodStop.mono {I : Interaction} {T T' : ℝ≥0} {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {c : StopConsts}
    {ζ : Sp N → ℝ≥0∞} (h : IsGoodStop I T N fIn W c ζ) (hT : T' ≤ T) : IsGoodStop I T' N fIn W c ζ := by sorry
```

```lean
/-- **The solution data** (LIMIT; `T ≤ T_1` is the `T_0` of `limit_equation_part`, `T_1 ≤ 1`). For every probability solution `(f, E)` on `[0,T]`: the canonical field is Lipschitz with the integrable
modulus `ℓ(t) = C_ℓ t^{-9/(2p)}` (`lip_bound`, eq:lip; this gives `OneField`), bounded (`field_continuous`), the position laws `ρ_t` are carried by the cell with density in `L^p`, `L^1`
(`rho_bounds`, `prob_solution_is_B`; so also `L^2`), `K(x - ·)` is `ρ_t`-integrable, and (`onePath_marginals_weak` and uniqueness of the linear equation, `linear_exists_unique`, `IsProbSolution.toLin`)
the wrapped time-`t` marginal of the one-particle law is `f_t`. All constants depend only on `(I, α, M_α, Λ)`. -/
theorem solution_data (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T1 : ℝ≥0) (Cρ Cℓ : ℝ), 0 < T1 ∧ T1 ≤ 1 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T1 → ∀ fIn : Phase → ℝ,
      IsInitialDensity I.geom α Mα Λ fIn → ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos),
        IsProbSolution I T fIn f E →
        OneField T (canonicalField I f) (fun t => Cℓ * t ^ (-(9 / (2 * 256) : ℝ))) ∧
        (∃ ME : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖canonicalField I f t x‖ ≤ ME) ∧
        (∀ t ∈ Icc (0 : ℝ) T, PosLaw I.geom (marginalX (f t)) Cρ) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x, Integrable (fun y => I.K (x - y)) (marginalX (f t))) ∧
        (∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ t ∈ Icc (0 : ℝ) T,
          margAt I T fIn (canonicalField I f) W t = f t) := by sorry
```

```lean
/-- **The bundle of the comparison** (as `ExitData` in STOPS): the parameters `(I, α, M_α, Λ, T, c, C_ρ, C_ℓ)` are fixed before everything else, so that every lemma below reads
`∃ C N_0, ∀ S : CompSetting …, N_0 ≤ S.N → …` and the constants depend on the parameters only (not on `f_in`, `f`, `W`, `N`, `ζ`). -/
structure CompSetting (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ) where
  N : ℕ
  hN : 3 ≤ N
  fIn : Phase → ℝ
  f : ℝ → Measure Phase
  W : Measure C(ℝ≥0, Pos)
  ζ : Sp N → ℝ≥0∞
  hα : 0 < α
  hT : 0 < T
  hT1 : T ≤ 1
  hc : c.Ok I T
  hfIn : IsInitialDensity I.geom α Mα Λ fIn
  hW : IsWienerMeasure W
  hsol : ∃ E : ℝ → Pos → Pos, IsProbSolution I T fIn f E
  hstop : IsGoodStop I T N fIn W c ζ
  hρ : ∀ t ∈ Icc (0 : ℝ) T, PosLaw I.geom (marginalX (f t)) Cρ
  hF : OneField T (canonicalField I f) (fun t => Cℓ * t ^ (-(9 / (2 * 256) : ℝ)))
  hE : ∃ ME : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖canonicalField I f t x‖ ≤ ME
  hmarg : ∀ t ∈ Icc (0 : ℝ) T, margAt I T fIn (canonicalField I f) W t = f t
```

## 3. E2: the comparison

```lean
/-- `b = N^{-2/3}`. -/
noncomputable def bR (N : ℕ) : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ))

```

```lean
/-- `d_0 = 3(1 - 1/p) = 3/p'` with `p = 256`. -/
noncomputable def d0 : ℝ := 3 * (1 - 1 / 256)

```

```lean
/-- The original probability. -/
noncomputable def P : Measure (Sp S.N) := PP S.fIn S.N S.W

```

```lean
/-- The original configuration stopped at `ζ`: `Z(t ∧ ζ)` (continuous in `t`, defined for every sample point). -/
noncomputable def Z (t : ℝ≥0) (p : Sp S.N) : Config S.N :=
  solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (S.ζ p)).toNNReal

```

```lean
/-- `τ_i = ζ ∧ inf{t : min_{j ≠ i} r_ij(t) ≤ b}` (paper L754). -/
noncomputable def tau (i : Fin S.N) (p : Sp S.N) : ℝ≥0∞ :=
  min (S.ζ p) (⨅ (t : ℝ≥0) (_ : ∃ j, j ≠ i ∧ rd I.geom (S.Z t p i).1 (S.Z t p j).1 ≤ bR S.N), (t : ℝ≥0∞))

```

```lean
/-- `δ_i(u) = 1_{u<τ_i} (F_i(X(u)) - E_u(X_i(u)))/√(2σ)` (paper L768); the indicator `u ≤ T` keeps `δ` supported where `E` is controlled and bounded (as in `compPaths_eq_of_sol`). -/
noncomputable def delta : ℝ≥0 → Sp S.N → Fin S.N → Pos := fun u q j =>
  open Classical in
  if u ≤ T ∧ (u : ℝ≥0∞) < S.tau j q then
    (Real.sqrt (2 * I.σ))⁻¹ • (force I S.N (S.Z u q) j - canonicalField I S.f (u : ℝ) (S.Z u q j).1)
  else 0

```

```lean
/-- `𝒜(t) = 2σ E ∫_0^t ∑_i |δ_i|² ds` (paper L770). -/
noncomputable def calA (t : ℝ≥0) : ℝ :=
  2 * I.σ * driftEnergy (margin S.fIn S.N) S.W t S.delta

```

```lean
/-- The integrand `E ∑_i |δ_i(t)|²` (so `𝒜(t) = 2σ ∫_0^t drift2`). -/
noncomputable def drift2 (t : ℝ≥0) : ℝ := ∫ p, ∑ i, ‖S.delta t p i‖ ^ 2 ∂S.P

```

```lean
/-- The comparison paths `Z̃_i` (paper L755: `Z̃_i = Ψ(z_i(0), w_i + ∫δ_i)`), at the time `s ∈ [0,T]`. -/
noncomputable def compMap (s : Set.Icc (0 : ℝ) (T : ℝ)) (p : Sp S.N) (i : Fin S.N) : Phase :=
  compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i s

```

```lean
open Classical in
/-- `I = {i : t < τ_i}` for `t < ζ`, `I = ∅` for `t ≥ ζ` (paper L795). -/
noncomputable def Iact (t : ℝ≥0) (p : Sp S.N) : Finset (Fin S.N) :=
  if (t : ℝ≥0∞) < S.ζ p then Finset.univ.filter (fun i => (t : ℝ≥0∞) < S.tau i p) else ∅

```

```lean
open Classical in
/-- `m(t) = N - |I|` for `t < ζ`, `m = 0` for `t ≥ ζ`. -/
noncomputable def mAct (t : ℝ≥0) (p : Sp S.N) : ℕ :=
  if (t : ℝ≥0∞) < S.ζ p then S.N - (S.Iact t p).card else 0

```

```lean
/-- The wrapped position law at time `t`. -/
noncomputable def rho (t : ℝ≥0) : Measure Pos := marginalX (S.f t)

```

```lean
/-- **The stopped solution is continuous and adapted; the `τ_i` are stopping times; `δ` is progressive, measurable and bounded** (paper L755-768: "The comparison paths are adapted"; "for fixed `N` this change of drift is bounded").
Proof. Continuity of `t ↦ Z(t ∧ ζ)`: a.s. `ζ < lifetime` or `ζ = ∞ = lifetime` (`lt_life`), and `solOf` is continuous on `[0,t]` for `t < lifetime`. Adaptedness: `IsGoodStop.adapted`. `τ_i` is the minimum of `ζ` (a stopping time) and the
hitting time of the closed set `{min_{j ≠ i} r_ij ≤ b}` by a continuous adapted process (`isStopTime_hitting`, D6); `δ` is `isProg_indicator_lt` (with `τ_i`) applied to the continuous adapted process
`(F_i(Z) - E(X_i))/√(2σ)` (`isProg_of_continuous_adapted`, `isProg_comp`; `F_i` is continuous on `{r_ij > b}` and `E` continuous: `OneField.cont`). Bound: for `u < τ_i`, `u ≤ ζ`, `Good` gives `Q_i < A`; `|K(x)| ≤ C_K Q(r)` for
`r ≥ b ≥ D` (`kernel_bounds`), so `|F_i| ≤ C_K A`; `|E| ≤ ME`. The bound is `C_δ = (C_K A + ME)/√(2σ)`, independent of `N`. -/
theorem delta_good : IsProg S.delta ∧ (Measurable fun q : ℝ≥0 × Sp S.N => S.delta q.1 q.2) ∧
    (∃ Cδ : ℝ, ∀ u p i, ‖S.delta u p i‖ ≤ Cδ) ∧ (∀ i, IsStopTime (S.tau i)) := by sorry
```

```lean
/-- **The comparison paths equal the true particles up to `τ_i`** (GIRSANOV G11 = `compPaths_eq_of_sol` applied to `Z = S.Z`, `b = force ∘ Z`; hypotheses `hpos, hvel` are the integral form of eq:sde on `[0, τ_i]`, which holds because
`τ_i ≤ ζ < lifetime`, and `ζ = ∞` forces `lifetime = ∞`; `hZ0` since `Z(0) = z_0`; a.s. `w_i(0) = 0`). In particular for `t < τ_i`, `X̃_i(t) = X_i(t)`. -/
theorem comp_eq_original : ∀ᵐ p ∂S.P, ∀ (i : Fin S.N) (s : Set.Icc (0 : ℝ) (T : ℝ)),
    (s.1.toNNReal : ℝ≥0∞) ≤ S.tau i p → S.compMap s p i = S.Z s.1.toNNReal p i := by sorry
```

```lean
/-- **The comparison paths are exchangeable** (paper L757: "adapted and exchangeable"): the law of `(Z̃_i)_{i<N}` under `ℙ` is invariant under relabelling. Proof: `ζ`, `τ`, `δ`, `compPaths` commute with `permSp σ` (`IsGoodStop.symm`,
`solAt` is equivariant by uniqueness `isParticleSol_unique`, `force` and `rd` are symmetric), and `ν⊗W^{⊗N}` is invariant under `permSp σ`. -/
theorem comp_exchangeable : ∀ σ : Equiv.Perm (Fin S.N),
    (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i)).map
        (fun Z : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => Z (σ i))
      = S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i) := by sorry
```

```lean
/-- **Entropy of the comparison paths** (paper `eq:likelihood`-`eq:entropy`; GIRSANOV `girsanov_klDiv`): `H(Law_ℙ(Z̃_{[0,T]}) | P^{⊗N}) ≤ 𝒜(T)/(4σ)`, where `P = onePathLaw`. Note `driftEnergy/2 = 𝒜/(4σ)`.
The expected value `E Λ_t = 𝒜(t)/(4σ)` of the paper is exactly this inequality with the likelihood as the density of the `Q`-change; **no property of the process `Λ_t` is used, and `E sup |Λ_t|` is never used**
(see section 0). Proof: `girsanov_klDiv` with `δ = S.delta` (`delta_good`: progressive, bounded), `z_0 = pr_1`, `hz0law` from `margin`. -/
theorem comp_entropy_path :
    klDiv (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i))
        (Measure.pi fun _ : Fin S.N => onePathLaw I T S.fIn (canonicalField I S.f) S.W)
      ≤ ENNReal.ofReal (S.calA T / (4 * I.σ)) := by sorry
```

```lean
/-- **Entropy of the time-`t` positions** (paper L1006 / L898: "the likelihood transfer on the comparison paths"). For `t ≤ T`: `H(Law_ℙ(wrap X̃(t)) | ρ_t^{⊗N}) ≤ 𝒜(t)/(4σ)`.
Proof: `girsanov_klDiv` with horizon `t` (`OneField T E ℓ ⇒ OneField t E ℓ` for `t ≤ T`: `Icc_subset_Icc`, `IntervalIntegrable.mono_set`) and drift `δ 1_{u ≤ t}`; the comparison paths on `[0,t]` do not depend on `δ` after `t` (causality of `onePath`, `oneEq_global_unique`), hence equal those of
`S.delta` on `[0,t]`; `driftEnergy` up to `t` is the same. Then data processing (`klDiv_map_le`) for the map `γ ↦ wrap(γ(t).1)` and `margAt = f_t` (`hmarg`): `(onePathLaw).map(γ ↦ γ(t))` wrapped is `f_t`, whose position marginal is `ρ_t`. -/
theorem comp_entropy_time (t : ℝ≥0) (ht : t ≤ T) :
    klDiv (S.P.map (fun p => fun i => I.geom.wrap (S.compMap ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩ p i).1))
        (Measure.pi fun _ : Fin S.N => S.rho t)
      ≤ ENNReal.ofReal (S.calA t / (4 * I.σ)) := by sorry
```

## 4. E3: close encounters (paper L795-860)

```lean
/-- `K_{b,D} = K 1_{b ≤ |x| < D}` (paper L819), with the distance to the lattice on the torus. -/
noncomputable def KbD (b D : ℝ) (x : Pos) : Pos := if b ≤ dper I.geom x ∧ dper I.geom x < D then I.K x else 0

```

```lean
/-- `K_D = K 1_{|x| ≥ D}`, value `0` at the lattice. -/
noncomputable def KD (D : ℝ) (x : Pos) : Pos := if D ≤ dper I.geom x then I.K x else 0

```

```lean
/-- The pair weight of the shell: `|u| 1_{b ≤ r ≤ 2b}`, a function of two labels invariant under common shifts of positions and velocities (`u = V_1 - V_2`). -/
noncomputable def shellH (b : ℝ) : (Fin 2 → Phase) → ℝ≥0∞ := fun z =>
  open Classical in
  ENNReal.ofReal ‖(z 0).2 - (z 1).2‖ * (if b ≤ rd I.geom (z 0).1 (z 1).1 ∧ rd I.geom (z 0).1 (z 1).1 ≤ 2 * b then 1 else 0)

```

```lean
/-- **The shell integral** (paper L805-809: "on this shell `1/(N r_ij)` is bounded ... the velocity factor is integrable against the Gaussian in the dual weight"):
`∫_{𝒜_2} (|u| 1_{b ≤ r ≤ 2b})^{p'} w_2^{-1/(p-1)} ≤ C b³`, for `λ(t) ∈ [λ_0/2, λ_0]`.
Proof. On `𝒜_2`: `r_12 > r_* `; the potential factor `e^{-λ(t)(2/N) g/(p-1)} ≤ e^{λ a/(r (p-1))}`, `a = 2c/N`, is `≤ e^{2cλ_0/(N b (p-1))} ≤ e^{1/(N b)} ≤ e` (attraction; `≤ 1` for repulsion) since `N b = N^{1/3} ≥ 1`;
the torus regular part of `g` is bounded. Integrate the Gaussian `e^{-(λ_0/2)(|v_1|²+|v_2|²)/(p-1)}` in `(v_1+v_2)/2` and `u`: `∫|u|^{p'} e^{-λ_0|u|²/(4(p-1))} du < ∞`, the weight `ω^{-1/(p-1)}`
in `x_1` (resp. `ω(x_1)^{-1/(p-1)}ω(x_2)^{-1/(p-1)}` on the torus) is integrable, and the volume of the shell in `x_1 - x_2` modulo the lattice is `≤ C b³` (torus: `∑_n` over lattice translates, `|n|`-summable by the weight). -/
theorem shell_integral : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    ∫⁻ z in Aset I.ε I.geom S.N c.A 2, shellH I (bR S.N) z ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I S.N (by norm_num : 0 < 2) c.l0 c.κ t z) ^ (-(1 / 255 : ℝ))
      ≤ ENNReal.ofReal (C * bR S.N ^ 3) := by sorry
```

```lean
/-- **Initial pairs at distance `≤ s`** (paper L810: "including the initial pairs at distance at most `2b`"): `ℙ(r_ij(0) ≤ s) ≤ C s³` for `s ≤ 1/2` (the density of the difference of two independent
points with density `ρ_0 ∈ L²` is `≤ ‖ρ_0‖_2² ≤ C_ρ²`, Cauchy-Schwarz, and the ball of radius `s` modulo the lattice has volume `≤ C s³`). -/
theorem initial_pair_close : ∃ C : ℝ, ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, ∀ (i j : Fin S.N), i ≠ j → ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
    S.P {p | rd I.geom (p.1.1 i).1 (p.1.1 j).1 ≤ s} ≤ ENNReal.ofReal (C * s ^ 3) := by sorry
```

```lean
/-- A pair reaches distance `b` by time `T`, before `ζ`. -/
def Reach (S : CompSetting I α Mα Λ T c Cρ Cℓ) (i j : Fin S.N) (p : Sp S.N) : Prop :=
  ∃ t : ℝ≥0, t ≤ T ∧ (t : ℝ≥0∞) ≤ S.ζ p ∧ rd I.geom (S.Z t p i).1 (S.Z t p j).1 ≤ bR S.N

```

```lean
/-- **A pair which reaches `b`** (paper L797-803): `ℙ(Reach_ij) ≤ C (b^{d_0 - 1} + b³)`.
Proof. If `r_ij(0) ≤ 2b` use `initial_pair_close` (`s = 2b`). Otherwise the pair crosses the shell `b ≤ r ≤ 2b` before `ζ`; `r` is `C¹` with `|r'| ≤ |V_i - V_j|` (a.e. differentiable, `|d/dt |z|| ≤ |u|`, lattice representative),
so `b ≤ ∫_0^{T∧ζ}|u| 1_{b ≤ r ≤ 2b} ds`. Markov: `ℙ ≤ b^{-1} ∫_0^T E[1_{s<ζ} shellH(Z_s(i,j))] ds` (Tonelli), and `IsGoodStop.dual` with `k = 2`, `ι = (i,j)`, `h = shellH` (invariant under shifts of positions and velocities) and `shell_integral`
give `E[...] ≤ C_0^{2/p} (C b³)^{1/p'} = C b^{d_0}`. Total `T C b^{d_0 - 1}`. -/
theorem pair_reach_bound : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ i j : Fin S.N, i ≠ j →
    S.P {p | Reach I α Mα Λ T c Cρ Cℓ S i j p} ≤ ENNReal.ofReal (C * (bR S.N ^ (d0 - 1) + bR S.N ^ 3)) := by sorry
```

```lean
open Classical in
/-- **Counting the removed labels** (deterministic): for `t ≤ T`, `m(t) ≤ #{(i,j) : i ≠ j, Reach_ij}` (`τ_i ≤ t < ζ` means `τ_i` is attained (closed set, continuity) so a pair `(i,j)` is at distance `≤ b` at some `s ≤ t ∧ ζ`). -/
theorem mAct_le_reach (S : CompSetting I α Mα Λ T c Cρ Cℓ) (t : ℝ≥0) (ht : t ≤ T) (p : Sp S.N) :
    (S.mAct t p : ℝ≥0∞) ≤ ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i, (if Reach I α Mα Λ T c Cρ Cℓ S i j p then (1 : ℝ≥0∞) else 0) := by sorry
```

```lean
/-- **`eq:labels`** (paper L811-814): `sup_{t ≤ T} E m(t) ≲ N² b^{d_0 - 1}` (the term `N² b³` is smaller). Sum of `pair_reach_bound` over `N(N-1)` pairs, `mAct_le_reach`. -/
theorem labels_bound : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    ∫⁻ p, (S.mAct t p : ℝ≥0∞) ∂S.P ≤ ENNReal.ofReal (C * (S.N : ℝ) ^ 2 * bR S.N ^ (d0 - 1)) := by sorry
```

```lean
/-- **The two kernel integrals of `eq:inner`** (paper L825-832), for `N` large, `b = N^{-2/3}`, `D = N^{-3/8}`, `w_k` as in `IsGoodStop.dual`:
(a) `k = 2`: `(∫_{𝒜_2} (|K_{b,D}(x_1 - x_2)|²)^{p'} w_2^{-1/(p-1)})^{1/p'} ≤ C b^{d_0 - 4}` (`‖K_{b,D}‖_{2p'}^{2p'} ≲ ∫_b r^{-4p'} r² dr = b^{3 - 4p'}/(4p'-3)`, power `1/p'`; the potential factor and Gaussians as in `shell_integral` with `r ≥ b`);
(b) `k = 3`: `(∫_{𝒜_3} (|K_{b,D}(x_1 - x_2)| |K_{b,D}(x_1 - x_3)|)^{p'} w_3^{-1/(p-1)})^{1/p'} ≤ C N^{1/p} D^{2(d_0 - 2)}`: integrate the Gaussians and the weight, then `‖K_{b,D}‖_{p'}^{p'} ≲ ∫_{r<D} r^{-2p'} r² dr ≈ D^{3 - 2p'}`
for `x_2` and `x_3` separately; the only coupling is the potential factor of the pair `(2,3)`, bounded by `sup_{r ≥ r_*} e^{λ a/(r(p-1))} ≤ e^{2cλ_0 L/(2(p-1))} ≤ N^{1/(2(p-1))}`, whose power `1/p'` is `≤ N^{1/p}` ("only the mutual potential of the two partners can cost `N^{1/p}`"). -/
theorem inner_integrals : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    (∫⁻ z in Aset I.ε I.geom S.N c.A 2,
        ENNReal.ofReal (‖KbD I (bR S.N) (Dd S.N) ((z 0).1 - (z 1).1)‖ ^ 2) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I S.N (by norm_num : 0 < 2) c.l0 c.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)
      ≤ ENNReal.ofReal (C * bR S.N ^ (d0 - 4)) ∧
    (∫⁻ z in Aset I.ε I.geom S.N c.A 3,
        ENNReal.ofReal (‖KbD I (bR S.N) (Dd S.N) ((z 0).1 - (z 1).1)‖ * ‖KbD I (bR S.N) (Dd S.N) ((z 0).1 - (z 2).1)‖) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I S.N (by norm_num : 0 < 3) c.l0 c.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)
      ≤ ENNReal.ofReal (C * (S.N : ℝ) ^ (1 / 256 : ℝ) * Dd S.N ^ (2 * (d0 - 2))) := by sorry
```

```lean
/-- **`eq:inner`** (paper L815-832): `E ∑_{i ∈ I} |(1/N) ∑_{j ≠ i} K_{b,D}(X_i - X_j)|² ≲ b^{d_0 - 4} + N^{1 + 1/p} D^{2(d_0 - 2)}`, `t ≤ T`.
Proof. `I ⊆ univ` after taking absolute values, retaining `t < ζ` (here `Iact = ∅` if `t ≥ ζ`). Expand the square: `N^{-2} ∑_i ∑_{j,l ≠ i}`; diagonal `j = l`: `N(N-1)` terms, each `N^{-2} E[1_{t<ζ}|K_{b,D}(X_i - X_j)|²] ≤ N^{-2} C_0^{2/p} (a)`; off-diagonal
`j ≠ l`: `N³` terms, each `N^{-2} E[...] ≤ N^{-2} C_0^{3/p} (b)`; the test functions are shift invariant (differences of positions only). Total `C(b^{d_0-4} + N·N^{1/p}D^{2(d_0-2)})`. -/
theorem inner_bound : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    ∫⁻ p, ENNReal.ofReal (∑ i ∈ S.Iact t p, ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        KbD I (bR S.N) (Dd S.N) ((S.Z t p i).1 - (S.Z t p j).1)‖ ^ 2) ∂S.P
      ≤ ENNReal.ofReal (C * (bR S.N ^ (d0 - 4) + (S.N : ℝ) ^ (1 + 1 / 256 : ℝ) * Dd S.N ^ (2 * (d0 - 2)))) := by sorry
```

```lean
/-- **The bias** (paper L832-833): `‖K_D ∗ ρ_t - E_t‖_∞ ≲ D^{d_0 - 2}`, `D = N^{-3/8} ≤ 1/2`. Proof: `E_t = K ∗ ρ_t`, so the difference is `-∫_{dper(x-y) < D} K(x-y) ρ_t(y) dy` over the cell, bounded by
`kconv_near_bound` with `r = D`, `‖ρ_t‖_p ≤ C_ρ` (`hρ`): `C D^{1 - 3/p} C_ρ = C D^{d_0 - 2}` since `d_0 - 2 = 1 - 3/p`. -/
theorem bias_bound : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T → ∀ x : Pos,
    ‖(∫ y, KD I (Dd S.N) (x - y) ∂(S.rho t)) - canonicalField I S.f (t : ℝ) x‖ ≤ C * Dd S.N ^ (d0 - 2) := by sorry
```

## 5. E4: the centred force (paper L860-925)

```lean
/-- `K_D ∗ ρ`, the field of the far part (`h` in the paper). -/
noncomputable def hD (D : ℝ) (ρ : Measure Pos) (x : Pos) : Pos := ∫ y, KD I D (x - y) ∂ρ

```

```lean
open Classical in
/-- `𝒴_i = 0` off `J`, and for `i ∈ J`: `𝒴_i = (1/N) ∑_{j ∈ J∖{i}} [K_D(x_i - x_j) - h(x_i)]` (paper L843-848). `J` is the set `I` of active labels, `x = X̃(t)`. -/
noncomputable def Yvec (N : ℕ) (D : ℝ) (h : Pos → Pos) (x : Fin N → Pos) (J : Finset (Fin N)) (i : Fin N) : Pos :=
  if i ∈ J then (N : ℝ)⁻¹ • ∑ j ∈ J.erase i, (KD I D (x i - x j) - h (x i)) else 0

```

```lean
/-- The random partition of the labels: `0 ↦ S_1` (probability `1/4`), `1 ↦ S_2` (`1/4`), `2 ↦` neither (`1/2`) (paper L856). -/
noncomputable def assignLaw : Measure (Fin 3) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

```

```lean
/-- `(a_i)_{i<N}` independent with law `assignLaw`. -/
noncomputable def thinLaw (N : ℕ) : Measure (Fin N → Fin 3) := Measure.pi fun _ => assignLaw

```

```lean
/-- `𝖬_ij = (1/N) 1_{i ∈ S_1, j ∈ S_2} [K_D(x_i - x_j) - K_D(x_i - x'_j)]` (paper L858). -/
noncomputable def Mmat (N : ℕ) (D : ℝ) (x x' : Fin N → Pos) (a : Fin N → Fin 3) (i j : Fin N) : Pos :=
  if a i = 0 ∧ a j = 1 then (N : ℝ)⁻¹ • (KD I D (x i - x j) - KD I D (x i - x' j)) else 0

```

```lean
/-- `(𝖬 1)_i = ∑_j 𝖬_ij`. -/
noncomputable def Mone (N : ℕ) (D : ℝ) (x x' : Fin N → Pos) (a : Fin N → Fin 3) (i : Fin N) : Pos :=
  ∑ j, Mmat I N D x x' a i j

```

```lean
/-- The event `𝒢`: row and column sums of `|𝖬_ij|` at most `C_A`. -/
def GoodM (N : ℕ) (D CA : ℝ) (x x' : Fin N → Pos) (a : Fin N → Fin 3) : Prop :=
  (∀ i, ∑ j, ‖Mmat I N D x x' a i j‖ ≤ CA) ∧ (∀ j, ∑ i, ‖Mmat I N D x x' a i j‖ ≤ CA)

```

```lean
open Classical in
/-- `𝒱(x) = log E_* exp(q 1_𝒢 |𝖬 1|²)`, `E_*` the average over `x' ∼ ρ^{⊗N}` and the partition (paper L860-862). -/
noncomputable def Vfun (N : ℕ) (D q CA : ℝ) (ρ : Measure Pos) (x : Fin N → Pos) : ℝ :=
  Real.log (∫ y : (Fin N → Pos) × (Fin N → Fin 3),
    Real.exp (q * (if GoodM I N D CA x y.1 y.2 then 1 else 0) * ∑ i, ‖Mone I N D x y.1 y.2 i‖ ^ 2)
    ∂((Measure.pi fun _ : Fin N => ρ).prod (thinLaw N)))

```

```lean
/-- `Q_i` for positions only: `N^{-1} ∑_j Q(r_ij)`. -/
noncomputable def QiP (G : Geometry) (N : ℕ) (x : Fin N → Pos) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, Qf N (rd G (x i) (x j))

```

```lean
/-- **Deleting columns costs `A² m`** (paper L849-851, "By Schur's test applied to the indicator of the `m` removed columns"): for a nonnegative matrix with row and column sums `≤ A` and a set `J` of columns,
`∑_i (∑_{j ∈ J} a_ij)² ≤ A² |J|`. Proof: `schur_test` (Infra/Matching/SignComparison) applied to the vector `y = 1_J` (the matrix is nonnegative, so `|a_ij| = a_ij`). -/
theorem deleted_columns {N : ℕ} (a : Fin N → Fin N → ℝ) (ha : ∀ i j, 0 ≤ a i j) {A : ℝ} (hA : 0 ≤ A)
    (hrow : ∀ i, ∑ j, a i j ≤ A) (hcol : ∀ j, ∑ i, a i j ≤ A) (J : Finset (Fin N)) :
    ∑ i, (∑ j ∈ J, a i j) ^ 2 ≤ A ^ 2 * J.card := by sorry
```

```lean
/-- **Decomposition of the force on the active labels** (deterministic; paper L798-800 "`F_i - E = ...`", L835, L843-851). Let `J` be the active set (`b < r_ij` for `i ∈ J`, all `j`), `m = N - |J|`,
`x_i = (z_i).1` on `J`, `h` with `‖h - E‖ ≤ B_b`, `‖h‖ ≤ B_h` everywhere, and the row sums of `N^{-1}|K_D(z_i - z_j)|` at most `A_1`. Then
`∑_{i ∈ J} |F_i(z) - E(x_i)|² ≤ C (∑_{i ∈ J} |N^{-1} ∑_{j ≠ i} K_{b,D}(z_i - z_j)|² + ∑_i |𝒴_i|² + A_1² m + (m+1)² B_h²/N + N B_b²)`.
Proof. For `i ∈ J`, `K = K_{b,D} + K_D` on `{dper ≥ b}` so `F_i - E(x_i) = N^{-1}∑ K_{b,D} + [N^{-1}∑_{j ≠ i} K_D - h(x_i)] + [h - E](x_i)`; the middle term is `𝒴_i + N^{-1} ∑_{j ∉ J, j ≠ i} K_D(z_i - z_j) - ((m+1)/N) h(x_i)` (paper's second form of `𝒴_i`);
`|a+b+c+d+e|² ≤ 5 ∑|·|²`; the column term is `deleted_columns` with `a_ij = N^{-1}|K_D(z_i - z_j)|`, `J^c` columns (the matrix is symmetric, so column sums = row sums). -/
theorem force_decomposition : ∃ C : ℝ, ∀ (N : ℕ) (z : Config N) (J : Finset (Fin N)) (x : Fin N → Pos)
    (E h : Pos → Pos) (b D A1 Bb Bh : ℝ) (m : ℕ), 0 ≤ A1 → J.card + m = N → (∀ i ∈ J, x i = (z i).1) →
    (∀ i ∈ J, ∀ j, j ≠ i → b < rd I.geom (z i).1 (z j).1) → (∀ i, (N : ℝ)⁻¹ * ∑ j, ‖KD I D ((z i).1 - (z j).1)‖ ≤ A1) →
    (∀ y, ‖h y - E y‖ ≤ Bb) → (∀ y, ‖h y‖ ≤ Bh) →
      ∑ i ∈ J, ‖force I N z i - E (x i)‖ ^ 2 ≤ C * (∑ i ∈ J, ‖(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, KbD I b D ((z i).1 - (z j).1)‖ ^ 2
        + ∑ i, ‖Yvec I N D h x J i‖ ^ 2 + A1 ^ 2 * m + ((m : ℝ) + 1) ^ 2 * Bh ^ 2 / N + N * Bb ^ 2) := by sorry
```

```lean
/-- **`eq:iid`** (paper L338-346): for `ρ` with density in `L^1 ∩ L^p` (`‖ρ‖_p ≤ C_ρ`), `sup_x ∫ Q(|x - y|) ρ(y) dy ≲ 1` (Hölder: `Q(r) ≤ r^{-2}` and `2p' = 2.0078 < 3`, so `Q ∈ L^{p'}_{loc}`; the far part is bounded by `‖ρ‖_1`).
Conditioning on `x_i`, the variables `Q(r_ij)/N^{3/4}`, `j ≠ i`, are independent with values in `[0,1]` (`Q ≤ D^{-2} = N^{3/4}`), and `e^u ≤ 1 + (e - 1)u` for `0 ≤ u ≤ 1` gives the Chernoff bound `E exp(N^{1/4} Q_i) ≤ exp(C N^{1/4})`
(the term `j = i` is `D^{-2}/N = N^{-1/4}`). Hence for `A_0 ≥ A_0^*(C_ρ)`: `ρ^{⊗N}(max_i Q_i ≥ A_0) ≤ N exp(1 - (A_0 - C) N^{1/4}) ≤ C N^{-10}`. -/
theorem iid_Q_bound (G : Geometry) (Cρ : ℝ) : ∃ A0s : ℝ, ∀ A0 : ℝ, A0s ≤ A0 → ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ],
    PosLaw G ρ Cρ → (Measure.pi fun _ : Fin N => ρ) {x | ∃ i, A0 ≤ QiP G N x i} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(10 : ℝ))) := by sorry
```

```lean
/-- `𝒱` is measurable in `x` and `0 ≤ 𝒱 ≤ q N C_A²` (on `𝒢` the vector `𝖬 1` has `|𝖬 1|_i ≤ C_A` for all `i`, so `|𝖬 1|² ≤ N C_A²`; `E_* ≥ 1` by `exp ≥ 1`): bounded measurable, so `gibbs_le` applies. -/
theorem Vfun_bounded (N : ℕ) (D q CA : ℝ) (hq : 0 ≤ q) (ρ : Measure Pos) [IsProbabilityMeasure ρ] :
    Measurable (Vfun I N D q CA ρ) ∧ ∀ x, 0 ≤ Vfun I N D q CA ρ x ∧ Vfun I N D q CA ρ x ≤ q * N * CA ^ 2 := by sorry
```

```lean
/-- **`eq:thin`** (paper L866-880). Let `x ∈ (ℝ³)^N`, `J ⊆ Fin N` with `m = N - |J|` and `h = K_D ∗ ρ`, `‖h‖ ≤ B_h` (`B_h ≤ C D^{-1/2}`: `‖K_D‖_{L^{p'}}`; it is `≤ C_ρ`-bounded by `kconv_bound`, `C_ρ`), the row sums of `N^{-1}Q(r_ij)`, `i ∈ J`, `j ∈ J`, at most `A_1`
(this is what `Good` gives: `Q_i < A`; the *sums of `Q`*, not of `|K_D|`, are needed: with all `x_i`, `i ∈ J`, at one point the `K_D`-sums vanish, yet the column sums of `𝖬` at a centre `x'_j` at distance `≈ D` are huge. The `K_D`-sums are then derived from `|K_D| ≤ C_K Q`, `C_K = C_K(I)`), and `ρ^{⊗N}(max Q_i(x') ≥ A_0) ≤ N^{-10}`. For `C_A = C_A(A_1, A_0)` (the recentering: sums `≤ A_0` at the points of `x'` give `≤ 4 A_0` at any centre, `K_D ≤ C Q`) and
`0 < q ≤ min(1/4, 1/(4C_A²))`, `N ≥ N_0`: `(q/256) ∑_i |𝒴_i|² ≤ C + m log 2 + 𝒱(x)`.
Proof. (1) `𝒴 = 16 E_*[𝖬 1 | 𝒞]`, `𝒞 = {S_1 ∪ S_2 ⊆ J}` (`P_*(𝒞) = 2^{-m}`, independent of `x'`): conditional on `𝒞` the labels of `J` are assigned independently with the same probabilities, `P(i ∈ S_1, j ∈ S_2) = 1/16` for `i ≠ j`, and `E_{x'_j} K_D(x_i - x'_j) = h(x_i)`. (2) Jensen for the square: `|𝒴|² ≤ 256 E_*[|𝖬 1|² | 𝒞]`.
(3) On `𝒞 ∩ {x' good}` the event `𝒢` holds with `C_A` (row sums of `N^{-1}|K_D(x_i - x_j)|` over `J` plus the sums of `N^{-1}|K_D(x_i - x'_j)|`), and off it `|𝖬 1|² ≤ C N D^{-4}` (`‖𝖬_ij‖ ≤ 2N^{-1}D^{-2}`), with probability `≤ N^{-10}` (independent of the assignment), so `E_*[|𝖬 1|² | 𝒞] ≤ E_*[1_𝒢 |𝖬 1|² | 𝒞] + C N^{-10} N D^{-4}`, `N·N^{-10}·N^{3/2} = o(1)`.
(4) Jensen for the exponential: `exp((q/256)|𝒴|²) ≤ exp(q E_*[1_𝒢|𝖬 1|² | 𝒞] + o(1)) ≤ E_*[exp(q 1_𝒢 |𝖬 1|²) | 𝒞] e^{o(1)} ≤ 2^m e^{𝒱} e^{o(1)}` (dropping the conditioning costs `P(𝒞)^{-1} = 2^m`). -/
theorem thin_inequality (A1 A0 Cρ Bh : ℝ) : ∃ CA : ℝ, 0 < CA ∧ ∀ q : ℝ, 0 < q → q ≤ min (1 / 4) (1 / (4 * CA ^ 2)) →
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ], PosLaw I.geom ρ Cρ →
    ∀ (x : Fin N → Pos) (J : Finset (Fin N)) (h : Pos → Pos) (m : ℕ), J.card + m = N → (∀ y, ‖h y‖ ≤ Bh) →
      (∀ i ∈ J, (N : ℝ)⁻¹ * ∑ j ∈ J, Qf N (rd I.geom (x i) (x j)) ≤ A1) →
      (Measure.pi fun _ : Fin N => ρ) {x' | ∃ i, A0 ≤ QiP I.geom N x' i} ≤ ENNReal.ofReal ((N : ℝ) ^ (-(9 : ℝ))) →
      (∀ y, h y = hD I (Dd N) ρ y) →
        (q / 256) * ∑ i, ‖Yvec I N (Dd N) h x J i‖ ^ 2 ≤ C + m * Real.log 2 + Vfun I N (Dd N) q CA ρ x := by sorry
```

```lean
/-- **The claim `log E_{ρ^{⊗N}} e^{𝒱} ≲ D^{-1}`** (paper L882-912). Since `e^{𝒱(x)} = E_*[exp(q 1_𝒢 |𝖬 1|²)]` by definition, Fubini gives `E_x e^{𝒱} = E_a E_{x,x'} exp(q 1_𝒢 |𝖬 1|²)` and it suffices to bound, for each fixed assignment `a` (`S_1 = {a = 0}`, `S_2 = {a = 1}`),
the integral over the pairs `(x_i, x'_i)`, which is **exactly `exp_moment_bound`** (`Infra/Matching/ExpMoment`: sign flips `flipConf` preserve the product law and `𝒢`, `schur_test` + `sign_comparison` replace the Gaussian comparison of HKZ, the matching partition function `Zfun` with `integral_Zfun_le_exp`)
with `D = D_{ij}(x_i, x_j, x'_j) = N^{-1}(K_D(x_i - x_j) - K_D(x_i - x'_j))` (antisymmetric in `(x_j, x'_j)`, `|D| ≤ 2 N^{-1} D^{-2} =: B`, `B A ≤ 1/2` for `N` large, `A = C_A`): `E e^{...} ≤ exp(∑_{i ∈ S_1, j ∈ S_2} E|D_ij|²)`.
Finally `E|D_ij|² ≤ 2N^{-2}(E|K_D(x_i-x_j)|² + E|K_D(x_i-x'_j)|²) ≤ 4 N^{-2} ‖ρ‖_2² ‖K_D‖_2²`: the difference of two independent points has density `≤ ‖ρ‖_2²`, `‖K_D‖_2² ≲ ∫_{r ≥ D} r^{-4} r² dr = D^{-1}` (on the torus `∫_{cell}`: `K_D` periodic, `dper ≥ D`;
the density of `x_i - x_j` modulo the lattice is `≤ ‖ρ‖_2²` with the periodised density of the wrapped points, `PosLaw` carried by the cell). `∑_{i,j} N^{-2} ≤ 1`, hence `≤ e^{C/D}`. -/
theorem thin_exp_bound (Cρ : ℝ) (CA : ℝ) (hCA : 0 < CA) (q : ℝ) (hq : 0 < q) (hq4 : q ≤ min (1 / 4) (1 / (4 * CA ^ 2))) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ], PosLaw I.geom ρ Cρ →
      Real.log (∫ x, Real.exp (Vfun I N (Dd N) q CA ρ x) ∂(Measure.pi fun _ : Fin N => ρ)) ≤ C / Dd N := by sorry
```

## 6. E5: end of the comparison (paper L925-985)

```lean
/-- **Likelihood transfer** (paper L925-928: "Use the likelihood transfer of [cut, Sections 2.2-2.3] on the comparison paths. By `eq:likelihood`, `E_ℙ e^{𝒱(X̃(t)) - Λ_t} ≤ e^{C/D}`"). In the form used (Gibbs variational inequality, `gibbs_le`):
`E_ℙ 𝒱(wrap X̃(t)) ≤ H(Law_ℙ(wrap X̃(t)) | ρ_t^{⊗N}) + log E_{ρ_t^{⊗N}} e^{𝒱} ≤ 𝒜(t)/(4σ) + C/D`.
Proof. `Vfun_bounded` (measurable, bounded: `gibbs_le` applies to `μ = Law(wrap X̃(t))`, `ν = ρ_t^{⊗N}`, `hfin` from `comp_entropy_time`), `comp_entropy_time`, `thin_exp_bound` (here `ρ = ρ_t`, `PosLaw` from `hρ`).
The paper's identity `E_ℙ e^{𝒱 - Λ_t} = E_ℚ e^{𝒱}` is not used: `Λ_t` does not appear. -/
theorem likelihood_transfer (CA q : ℝ) (hCA : 0 < CA) (hq : 0 < q) (hq4 : q ≤ min (1 / 4) (1 / (4 * CA ^ 2))) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, (ht : t ≤ T) →
      ∫ p, Vfun I S.N (Dd S.N) q CA (S.rho t)
          (fun i => I.geom.wrap (S.compMap ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩ p i).1) ∂S.P
        ≤ S.calA t / (4 * I.σ) + C / Dd S.N := by sorry
```

```lean
/-- **`E|𝒴|² ≲ 𝒜 + D^{-1} + E m`** (paper L928-929: "Jensen's inequality and `eq:thin` give `E_ℙ|𝒴|² ≲ 𝒜(t) + D^{-1} + E m`"; the additive constant of `eq:thin` is absorbed, `D^{-1} ≥ 1`).
Proof. On `t < ζ`, `eq:thin` (`thin_inequality`) with `x = wrap X̃(t)`, `J = Iact`, `h = K_D ∗ ρ_t = hD` (bounded: `kconv_bound`), hypotheses: `Q_i < A` from `Good`, `x_i = X_i` on `J` (`comp_eq_original`), `iid_Q_bound` for `ρ_t`, `A_0` large; for `t ≥ ζ`, `𝒴 = 0`.
Integrate and use `likelihood_transfer`. -/
theorem Y_second_moment : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, (ht : t ≤ T) →
    ∫ p, ∑ i, ‖Yvec I S.N (Dd S.N) (hD I (Dd S.N) (S.rho t))
        (fun i => I.geom.wrap (S.compMap ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩ p i).1) (S.Iact t p) i‖ ^ 2 ∂S.P
      ≤ C * (S.calA t + (Dd S.N)⁻¹ + ∫ p, (S.mAct t p : ℝ) ∂S.P) := by sorry
```

```lean
/-- **The drift is controlled by `𝒜` and the sources** (paper `eq:close`, L929-937: `𝒜'(t) ≲ 𝒜(t) + D^{-1} + N² b^{d_0 - 1} + b^{d_0 - 4} + N^{1+1/p} D^{2(d_0-2)}`): for every `t ≤ T`
`E ∑_i |δ_i(t)|² ≤ C (𝒜(t) + D^{-1} + N² b^{d_0-1} + b^{d_0-4} + N^{1+1/p} D^{2(d_0-2)})`.
(The `+1`s of the proof, `A_1² m ≤ C m`, `(m+1)²/N ≤ 2(m+1)` and `N B_b² ≤ N D^{2(d_0-2)} ≤ N^{1+1/p}D^{2(d_0-2)}`, are absorbed in these terms: `+1 ≤ D^{-1}`.)
Proof. For a.e. sample, `force_decomposition` with `J = Iact`, `x = X̃(t)` (equal to `X` on `J`: `comp_eq_original`), `h = hD`, `B_b` from `bias_bound`, `A_1 = C(1+A)` from `Good` (`row_bound`: `|K_D| ≤ C Q`), then take expectations:
`inner_bound`, `Y_second_moment`, `labels_bound` (`E m`, `E(m+1)²/N ≤ 2E(m+1)`). Pointwise in `t` (no a.e. needed): `E` is over `ℙ` at fixed time. -/
theorem integrand_bound : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    S.drift2 t ≤ C * (S.calA t + (Dd S.N)⁻¹ + (S.N : ℝ) ^ 2 * bR S.N ^ (d0 - 1) + bR S.N ^ (d0 - 4)
      + (S.N : ℝ) ^ (1 + 1 / 256 : ℝ) * Dd S.N ^ (2 * (d0 - 2))) := by sorry
```

```lean
/-- **Gronwall** (paper L938: "Gronwall's inequality gives `𝒜(T) ≲ N^{17/25}`"). Generic form with a time dependent source: if `u ≥ 0` is bounded measurable on `[0,T]`, `u(t) = ∫_0^t a`, `a(s) ≤ C_1 (u(s) + r(s))`, `r ≥ 0` integrable with `∫_0^T r ≤ R`, then
`u(T) ≤ C_1 R e^{C_1 T}`. Proof: `(e^{-C_1 t} u)' = e^{-C_1 t}(a - C_1 u) ≤ C_1 e^{-C_1 t} r` a.e. (`u` is absolutely continuous), integrate. -/
theorem gronwall_source {T : ℝ} (hT : 0 ≤ T) {u a r : ℝ → ℝ} {C1 R : ℝ} (hC1 : 0 ≤ C1)
    (hu : ∀ t ∈ Icc 0 T, u t = ∫ s in (0 : ℝ)..t, a s) (hai : IntervalIntegrable a volume 0 T)
    (hr : IntervalIntegrable r volume 0 T) (hr0 : ∀ t ∈ Icc 0 T, 0 ≤ r t) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hrR : ∫ s in (0 : ℝ)..T, r s ≤ R) (ha : ∀ t ∈ Icc 0 T, a t ≤ C1 * (u t + r t)) :
    u T ≤ C1 * R * Real.exp (C1 * T) := by sorry
```

```lean
/-- **The exponents** (paper L934-936 and L940): with `p = 256`, `d_0 = 3(1-1/p)`, `b = N^{-2/3}`, `D = N^{-3/8}`:
`N² b^{d_0-1} = b^{d_0-4} = N^{259/384}` (`259/384 = 2/3 + 1/128 = 2/3 + 2/p`), `D^{-1} = N^{3/8} ≤ N^{259/384}`, `N^{1+1/p} D^{2(d_0-2)} = N^{269/1024} ≤ N^{259/384}`, `259/384 < 17/25` (`6475 < 6528`),
and `N b^{d_0-1} = N^{-125/384}` (the exponent of the switching cost `k E m(T)/N`, used in the proof of `iid_bound_part`: `k N^{-125/384} ≤ √k N^{-4/25}` for `k ≤ N^{8/25}`). All are real-number identities for `N ≥ 1`. -/
theorem exponents (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 * bR N ^ (d0 - 1) = (N : ℝ) ^ (259 / 384 : ℝ) ∧ bR N ^ (d0 - 4) = (N : ℝ) ^ (259 / 384 : ℝ) ∧
    (Dd N)⁻¹ ≤ (N : ℝ) ^ (259 / 384 : ℝ) ∧
    (N : ℝ) ^ (1 + 1 / 256 : ℝ) * Dd N ^ (2 * (d0 - 2)) ≤ (N : ℝ) ^ (259 / 384 : ℝ) ∧
    (N : ℝ) ^ (259 / 384 : ℝ) ≤ (N : ℝ) ^ (17 / 25 : ℝ) ∧
    (N : ℝ) * bR N ^ (d0 - 1) = (N : ℝ) ^ (-(125 / 384 : ℝ)) := by sorry
```

```lean
/-- **`𝒜(T) ≲ N^{17/25}`** (paper L937-938). `𝒜(t) = 2σ ∫_0^t drift2` (definition of `driftEnergy`), `integrand_bound` and the exponents give `drift2(t) ≤ C(𝒜(t) + N^{17/25})`, hence `gronwall_source` with `r ≡ N^{17/25}`. -/
theorem calA_bound : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → S.calA T ≤ C * (S.N : ℝ) ^ (17 / 25 : ℝ) := by sorry
```

```lean
/-- **Block entropy and total variation** (paper L940-948 first half: "By exchangeability and superadditivity of relative entropy on `⌊N/k⌋` disjoint blocks, `eq:entropy` and Pinsker's inequality give a total variation error at most `C √(k/N^{8/25})` for the first `k` comparison paths").
In Mathlib's `L¹` normalisation (`tvDist` is twice the paper's): `tvDist ≤ C √(k/N^{8/25})`.
Proof. `comp_exchangeable`, `klDiv_marginal_mul_le` (Part A, `n = ⌊N/k⌋`, `n k ≤ N`, `n ≥ N/(2k)`): `KL_k ≤ KL_N/n ≤ 2k 𝒜(T)/(4σ N)`; `comp_entropy_path`, `calA_bound`; `tvDist_le_sqrt_klDiv` (Part A): `tvDist ≤ √(2 KL_k) ≤ C √(k N^{17/25 - 1})`. -/
theorem comp_block_tv : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ (k : ℕ) (hk : k ≤ S.N), 1 ≤ k →
    tvDist (firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i)))
        (Measure.pi fun _ : Fin k => onePathLaw I T S.fIn (canonicalField I S.f) S.W)
      ≤ C * Real.sqrt ((k : ℝ) / (S.N : ℝ) ^ (8 / 25 : ℝ)) := by sorry
```

```lean
/-- **Switching cost** (paper L944-947: "These agree with the original ones except at cost `2ℙ(ζ ≤ T) + 2k E m(T)/N` in total variation"). Here `tvDist` is the `L¹` distance of Mathlib (twice the paper's `sup_A`), and the statement is
`tvDist ≤ 2 (ℙ(ζ ≤ T) + k E m(T)/N)`, that is `2 ×` the probability that the two `k`-tuples differ.
Proof. `pathMap I T z_0 w` is `Sum.inl(Z)` for all labels on `{T < lifetime}`, and `ζ > T ⇒ T < lifetime` (`le_life`). On `{ζ > T}` the `i`-th comparison path equals the original path iff `T < τ_i` (`comp_eq_original` on `[0,T]`), so the tuples differ only on
`{ζ ≤ T} ∪ ⋃_{i<k} {τ_i ≤ T < ζ}`. By the relabelling symmetry of `τ` (`IsGoodStop.symm`), `ℙ(τ_i ≤ T < ζ) = E m(T)/N` for every `i`. The total variation of two images of one measure is at most twice the measure of the set where they differ. -/
theorem switch_cost : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ (k : ℕ) (hk : k ≤ S.N),
    tvDist (firstMarginal hk (S.P.map (fun p => pathMap I T p.1.1 p.2)))
        ((firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i))).map
          (fun Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => (Sum.inl (Z i) : CemPath T)))
      ≤ 2 * ((S.P {p | S.ζ p ≤ (T : ℝ≥0∞)}).toReal + k * (∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P).toReal / S.N) := by sorry
```

## 7. E6: transfer to `P_N^{(k)}`, `IIDBound`, `EntropyCase`, `Empirical`

```lean
/-- **`eq:transfer`, in the form used** (paper L975-983, `transfer_le` of `Infra/Entropy/Gibbs`): if `μ ≪ ν` with `KL(μ‖ν) ≤ H_0` then `E_μ W ≤ (H_0 + log 2)/log(1 + 1/E_ν W)` for measurable `0 ≤ W ≤ 1`, `E_ν W > 0`; `E_ν W = 0 ⇒ E_μ W = 0`
(`integral_eq_zero_of_transfer_zero`). Consequently the transfer is a modulus: `∀ ε > 0 ∃ δ > 0, E_ν W ≤ δ ⇒ E_μ W ≤ ε`, uniformly in `W` and in `(μ, ν)` with `KL ≤ H_0`. -/
theorem transfer_small {α : Type*} [MeasurableSpace α] (H0 : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], klDiv μ ν ≤ ENNReal.ofReal H0 →
      ∀ W : α → ℝ, Measurable W → (∀ x, 0 ≤ W x) → (∀ x, W x ≤ 1) → ∫ x, W x ∂ν ≤ δ → ∫ x, W x ∂μ ≤ ε := by sorry
```

```lean
/-- **The relative entropy of the path laws is at most that of the initial laws** (paper L970-972: "Since both initial laws pass through the same Markov kernel, `H(P_N | P_N°) ≤ C` by `eq:entr`"): for the Markov kernel
`(z_0, w) ↦ pathMap I T z_0 w` (a measurable map up to a null set, `pathMap_aemeasurable_of`), with the same noise `W^{⊗N}`: `KL(μ ⊗ W^{⊗N}‖ν ⊗ W^{⊗N}) = KL(μ‖ν)` (same second factor) and `klDiv_map_le`. -/
theorem particle_klDiv_le (I : Interaction) (T : ℝ≥0) {N : ℕ} (μ ν : Measure (Config N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    klDiv (particleLaw I T μ W) (particleLaw I T ν W) ≤ klDiv μ ν := by sorry
```

```lean
/-- **Exchangeability of the particle law** (needed for the block average and `klDiv_marginal_mul_le`): if `μ` is symmetric, `particleLaw I T μ W` is invariant under relabelling. Proof: `pathMap` is equivariant under `(z_0, w) ↦ (z_0 ∘ σ, w ∘ σ)`:
`lifetime` is invariant and `solOf` is equivariant by uniqueness of solutions (`isParticleSol_unique`, `Setting/Sanity`); the product measure `μ ⊗ W^{⊗N}` is invariant (`μ` probability, `W` Wiener: `pathMap` is measurable and the product of probability measures is a measure on which `Measure.pi_map_piCongrLeft`-type invariance applies). -/
theorem particleLaw_symmetric (I : Interaction) (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ] (hμ : IsSymmetric μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (σ : Equiv.Perm (Fin N)) :
    (particleLaw I T μ W).map (fun ω : Fin N → CemPath T => fun i => ω (σ i)) = particleLaw I T μ W := by sorry
```

```lean
/-- The block average of a test function `ψ` on `k` labels over `n` disjoint blocks `e(b, ·)`. -/
noncomputable def blockAvg {α : Type*} {N n k : ℕ} (ψ : (Fin k → α) → ℝ) (e : Fin n × Fin k → Fin N) (ω : Fin N → α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ b : Fin n, ψ (fun i => ω (e (b, i)))

```

```lean
/-- **Variance of the block average** (paper L985-990: "`E_{P_N°} W² ≲ k/N + ‖(P_N°)^{(2k)} - P^{⊗2k}‖_TV`", `W = |ψ̄ - P^{⊗k}ψ|/2`, `|ψ| ≤ 1`). For an exchangeable probability `Q` on `α^N`, `e` injective (`n ≥ 2` blocks, so `2k ≤ nk ≤ N`)
and `P_1` a probability on `α`: `E_Q (ψ̄ - P_1^{⊗k}ψ)² ≤ 4/n + 4 tvDist(Q^{(2k)}, P_1^{⊗2k})` (`tvDist` in the `L¹` normalisation).
Proof. Expand `(1/n²)∑_{a,b}`; diagonal terms `≤ 4/n`. For `a ≠ b` the pair of blocks has law `Q^{(2k)}` by exchangeability (`hQ`, `e` injective); `E_Q ψ_aψ_b - (P_1^{⊗k}ψ)²` and `E_Qψ_a - P_1^{⊗k}ψ` are bounded by
`tvDist(Q^{(2k)}, P_1^{⊗2k})` (`|ψ ⊗ ψ| ≤ 1`, and contraction under marginals); `E (ψ_a - Pψ)(ψ_b - Pψ)` is the sum of four such terms. -/
theorem block_variance {α : Type*} [MeasurableSpace α] {N : ℕ} (Q : Measure (Fin N → α)) [IsProbabilityMeasure Q]
    (hQ : ∀ σ : Equiv.Perm (Fin N), Q.map (fun ω i => ω (σ i)) = Q) (P1 : Measure α) [IsProbabilityMeasure P1]
    {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hnk : n * k ≤ N) (e : Fin n × Fin k → Fin N) (he : Function.Injective e)
    (ψ : (Fin k → α) → ℝ) (hψ : Measurable ψ) (hψ1 : ∀ z, |ψ z| ≤ 1) :
    ∫ ω, (blockAvg ψ e ω - ∫ z, ψ z ∂(Measure.pi fun _ : Fin k => P1)) ^ 2 ∂Q
      ≤ 4 / n + 4 * tvDist (firstMarginal (le_trans (Nat.mul_le_mul_right k hn) hnk : 2 * k ≤ N) Q) (Measure.pi fun _ : Fin (2 * k) => P1) := by sorry
```

```lean
/-- **The i.i.d. bound** `IIDBoundPart` (paper `eq:claim`, L121-126; L940-948) **and its repulsive form** `RepulsiveIIDBoundPart` (`rem:rep`, L739-748), with one `T` and one `C`.

**Order of the constants** (everything depends on `(I, α, M_α, Λ)` only, never on `f_in`, `f`, `W`, `N`, `k`):
1. LIMIT (`solution_data`): `T_1 ≤ 1`, `C_ρ`, `C_ℓ`. (Independent of the exits.)
2. STOPS (`stop_exists`, built from `exit_total` and `prop_weights`): `A_{0,m}`; any `A_0 ≥ A_{0,m}`, say `A_0 = A_{0,m}`; `(λ_0, C_0)` of `prop_weights(A_0)`; `(A_1, M_1)` of `exit_total`; `M := max(M_1, 1)`; `A > max(A_1, A_0)`;
   `(κ, C_s, C_A^{hier}, T_0)` of `prop_weights(A_0, A, M)` and `T_{0}`, `C_{s,0}` for `exit_total`; then `C_{stop}`, `N_{0,stop}`; `T_{stop} := min(T_0, log 2/κ)`. These give `c = (A, M, λ_0, κ, C_0, C_{stop})` (`StopConsts`, `c.Ok`).
3. `T := min(T_{stop}, T_1)` (`IsGoodStop.mono`).
4. ENDGAME, in this order (the dependence is on the previous ones only): `A_0^E := A_0^*(C_ρ)` of `iid_Q_bound` (a threshold for the *auxiliary independent sample* `x'`; it is unrelated to the `A_0` of STOPS and depends on `C_ρ` only: no circularity);
   `A_1^E := C_K(1 + A)` (row sums of `|K_D|/N` from `Good`, `row_bound`); `C_A := C_A(A_1^E, A_0^E)`, `q := min(1/4, 1/(4C_A²))` (`thin_inequality`); then the constants of section E3 (`C_shell, C_pair, C_lab, C_inn, C_bias`: depend on `(I, c, C_ρ, T)`),
   `C_thin` (`thin_exp_bound`: `C_ρ, C_A, q`), `C_V, C_Y, C_drift`, `C_G = C_drift e^{C_drift T}` (Gronwall), `C_tv`, `C_sw`; `N_0 :=` the maximum of all the `N_0` above and `N_{0,stop}`; finally `C := max(C_{stop} + C_sw..., 2 log N_0, ...)`,
   large enough that for `N < N_0` the bound is trivial (`tvDist ≤ 2` and `C/log N_0 ≥ 2`; for `N ≥ 3` we have `log N ≥ 1`, so also `P(†) ≤ 1 ≤ C/log N_0`).
Proof of the two bounds for fixed `N ≥ N_0`, `1 ≤ k ≤ N`, a probability solution `(f, E)` and a Wiener measure `W`: build `S : CompSetting` (`stop_exists`, `solution_data`, applied to the `E` of `IsProbSolution` (`hsol : ∃ E, …`; `canonicalField` is used on `[0,T]` only: in `delta` (indicator `u ≤ T`), in `onePathLaw`/`onePathLawCem` (field on `[0,T]`), in `margAt`); and `IsOneParticleSol` only involves `canonicalField` in the definition of `onePathLawCem`).
(1) `P(all †) = P(lifetime ≤ T) ≤ P(ζ ≤ T) ≤ C q_N` by `le_life`, `prob` (and `toSp_measurePreserving` to pass from `particleLaw` to `S.P`); `q_N ≤ C/log N` for both signs.
(2) triangle inequality: `‖P_N^{(k)} - P^{⊗k}‖ ≤ switch_cost + comp_block_tv` (with `onePathLawCem = Sum.inl_*`): `≤ 2(C q_N + k C N^{-125/384}) + C√(k/N^{8/25})`; for `k ≤ N^{8/25}`: `k N^{-125/384} ≤ √k N^{-4/25}` (`exponents`), for `k > N^{8/25}` the trivial bound `tvDist ≤ 2 ≤ 2√k N^{-4/25}`.
For `ε = 1` use `q_N = N^{-1/5}` throughout (`failureRate`). -/
theorem iid_bound_part (hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T0 : ℝ≥0) (C : ℝ), 0 < T0 ∧ 0 < C ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      IIDBoundPart I T C fIn ∧ (I.ε = 1 → RepulsiveIIDBoundPart I T C fIn) := by sorry
```

```lean
/-- **The entropy case** `EntropyCasePart` (paper L964-1000, first two parts of `(c)`). Let `μ_N` be symmetric probabilities with `sup_N H(μ_N | f_in^{⊗N}) ≤ H_0 < ∞`. (i) `P_N(†^N) → 0`: `particle_klDiv_le` gives `KL(P_N | P_N°) ≤ H_0`; `W = 1_{†^N}` has `E_{P_N°}W ≤ C q_N → 0` (`iid_bound_part`);
`transfer_small`. (ii) For `k = o(N^{8/25})`: `n = ⌊N/k⌋ → ∞`; for `ψ` with `|ψ| ≤ 1` on `CemPath^k`, `block_variance` with `Q = P_N°` (symmetric by `particleLaw_symmetric`), `P_1 = onePathLawCem` and `tvDist(P_N°^{(2k)}, P^{⊗2k}) ≤ C(1/log N + √(2k) N^{-4/25}) → 0`
(`iid_bound_part` with `2k`; `2k ≤ N` for large `N`) give `E_{P_N°}W² ≤ ε_N → 0` **uniformly in `ψ`**, `W = |ψ̄ - P^{⊗k}ψ|/2`; Cauchy-Schwarz and `transfer_small` give `E_{P_N}W ≤ ε'_N → 0` uniformly; `P_N` is symmetric so `P_N(ψ̄) = P_N^{(k)}ψ`, whence
`|P_N^{(k)}ψ - P^{⊗k}ψ| ≤ 2E_{P_N}W` and the supremum over `ψ` is `tvDist` (`L¹` normalisation: `tvDist = sup_{|ψ| ≤ 1} |∫ψ d(μ-ν)|`).
The constants `T_0` are those of `iid_bound_part` (the proof applies to every `T ≤ T_0`); `C` is not used in the conclusion. -/
theorem entropy_case_part (hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T0 : ℝ≥0) (C : ℝ), 0 < T0 ∧ 0 < C ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      EntropyCasePart I T fIn := by sorry
```

```lean
/-- **Empirical measures** `EmpiricalPart` (paper L991-993: "Taking `k = 1` and a countable convergence-determining family of bounded continuous tests gives weak convergence in probability"). For `φ` bounded continuous and `ε > 0`, `W := 1_{|⟨L_N, φ⟩ - Pφ| > ε}`
(measurable; `empiricalPairing T N φ` is the block average of `ψ = Sum.elim φ 0` with `k = 1`, `n = N`; `φ` is scaled to `|φ| ≤ 1`): `block_variance` with `Q = P_N°` and `tvDist(P_N°^{(2)}, P^{⊗2}) → 0` gives `E_{P_N°}(⟨L,φ⟩ - Pφ)² ≤ 4/N + o(1)`, Chebyshev gives
`E_{P_N°}W ≤ ε^{-2}(4/N + o(1)) → 0`, and `transfer_small` gives `E_{P_N}W → 0`. (The convergence-determining family is not needed: the frozen statement is for each `φ` separately.) -/
theorem empirical_part (hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T0 : ℝ≥0) (C : ℝ), 0 < T0 ∧ 0 < C ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      EmpiricalPart I T fIn := by sorry
```

## 8. E7: the forward equation (paper L1000-1065)

```lean
/-- Positions wrapped into the cell (the identity on `ℝ³`): the paths of the particles live in the lift, the measures `ν_t` on the cell representation. -/
noncomputable def wrapConfig (G : Geometry) {N : ℕ} (z : Config N) : Config N := fun i => (G.wrap (z i).1, (z i).2)

```

```lean
/-- The time-`t` law of the particle system started from `μ`, restricted to survival (`t < ξ_N`): `ℙ_μ(Z(t) ∈ ·, t < ξ_N)`, wrapped. -/
noncomputable def survLaw {N : ℕ} (μ : Measure (Config N)) (W : Measure C(ℝ≥0, Pos)) (t : ℝ≥0) : Measure (Config N) :=
  ((μ.prod (Measure.pi fun _ : Fin N => W)).restrict {q | (t : ℝ≥0∞) < lifetime I q.2 q.1}).map
    (fun q => wrapConfig I.geom (solAt I q.2 q.1 t))

```

```lean
/-- **Weak formulation with time dependent test functions** (gap G-E4; the paper uses it silently: "testing gives"). Let `ν` be a probability solution (`IsForwardSol`) and `w : ℝ → Config N → ℝ` with
* `w s ∈ IsForwardTest` for every `s ∈ [0,T]`, **with `δ` and `R` uniform in `s`** (`hunif`: supports at distance `≥ δ` from the collisions, velocities `≤ R`, positions `≤ R` if `geom = whole`; without uniformity `K·∇_v w` can be unbounded as the supports approach the collisions and the statement is false),
* `s ↦ w s z` differentiable on `[0,T]` (within `Icc`) with derivative `dw s z`, for each `z`;
* `dw` and `(s,z) ↦ configGen I N (w s) z` jointly continuous on `[0,T] × Config N` (**no joint smoothness**).
Then for `t ∈ [0,T]`: `ν_t(w_t) = μ(w_0) + ∫_0^t ν_s(dw_s + 𝓛 w_s) ds`.
Proof (time mesh, no density of tensor products). For `0 ≤ s ≤ t' ≤ T` apply `weakForm` to the fixed test function `w_{t'}` at times `s` and `t'`: `ν_{t'}(w_{t'}) - ν_s(w_{t'}) = ∫_s^{t'} ν_a(𝓛 w_{t'}) da`. Also `w_{t'} - w_s = ∫_s^{t'} dw_a da` pointwise (FTC with `HasDerivWithinAt` and continuity of `dw`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`-type lemma on `Icc`), so `ν_s(w_{t'} - w_s) = ∫_s^{t'} ν_s(dw_a) da`.
Hence `ν_{t'}(w_{t'}) - ν_s(w_s) = ∫_s^{t'} ν_a(𝓛 w_{t'}) da + ∫_s^{t'} ν_s(dw_a) da`. Sum over a mesh `0 = s_0 < … < s_n = t`, `t' = s_{k+1}`, `s = s_k`: the sum equals `∑_k ∫_{s_k}^{s_{k+1}} [ν_a(𝓛 w_{s_{k+1}}) + ν_{s_k}(dw_a)] da`. The integrands converge to `ν_a(𝓛 w_a + dw_a)` uniformly in `a` as the mesh `→ 0`:
all functions `dw_a`, `𝓛w_a`, `w_a` vanish off the set `{|v_i| ≤ R, rd ≥ δ, |x_i| ≤ R (whole)}` which is compact modulo the periods, on which `dw` and `𝓛 w` are uniformly continuous (jointly continuous on a compact set; periodic in `z` on the torus); `ν_·` are probabilities. The `ν_s(dw_a)` term needs `s ↦ ν_s(dw_a)`-continuity, which comes from narrow continuity (`dw_a` is bounded continuous and periodic, `IsConfigBCF`). Size 60-100 lines. -/
theorem weak_timedep (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N)) (ν : ℝ → Measure (Config N)) (hν : IsForwardSol I T μ ν)
    (w dw : ℝ → Config N → ℝ) (hw : ∀ s ∈ Icc (0 : ℝ) T, IsForwardTest I.geom N (w s))
    (hunif : ∃ δ R : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ z : Config N, w s z ≠ 0 →
      (∀ i j : Fin N, i ≠ j → ∀ y ∈ I.geom.periods, δ ≤ ‖(z i).1 - (z j).1 - y‖) ∧ (∀ i, ‖(z i).2‖ ≤ R) ∧
        (I.geom = Geometry.whole → ∀ i, ‖(z i).1‖ ≤ R))
    (hder : ∀ z : Config N, ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s' => w s' z) (dw s z) (Icc (0 : ℝ) T) s)
    (hdw : ContinuousOn (fun q : ℝ × Config N => dw q.1 q.2) (Icc (0 : ℝ) T ×ˢ univ))
    (hL : ContinuousOn (fun q : ℝ × Config N => configGen I N (w q.1) q.2) (Icc (0 : ℝ) T ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ z, w t z ∂(ν t) = ∫ z, w 0 z ∂μ + ∫ s in (0 : ℝ)..t, ∫ z, (dw s z + configGen I N (w s) z) ∂(ν s) := by sorry
```

```lean
/-- **`eq:dominate`** (paper L1000-1029). For every probability solution `ν` of the forward equation with initial law `μ` (`IsForwardSol`), `t ∈ [0,T]` and every Wiener measure `W`:
`ν_t|_𝒪 ≥ ℙ_μ(wrap Z(t) ∈ ·, t < ξ_N)`.
The proof is the sub-plan `harness/blueprint/FORWARD.md` (statements in `scratch/blueprint/Forward.lean`), which **does not differentiate the flow** (the Feynman-Kac lemma `feynman_kac_sub` of the first version of this blueprint is dropped): regularised drift, Lipschitz `u_j`, Liouville duality for the regularised flow,
Dynkin for the dual process, mollification in `z`, then `weak_timedep` for `w = φ_δ(u_{j,ε})`. -/
theorem forward_dominate (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ] (ν : ℝ → Measure (Config N))
    (hν : IsForwardSol I T μ ν) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) (ht : t ≤ T) :
    survLaw I μ W t ≤ (ν t).restrict (collisionFree I.geom N) := by sorry
```

```lean
/-- **Repulsion: equality** (paper L1055-1065: "Hence `ξ_N = ∞` almost surely and `eq:dominate` is equality"): for `ε = 1`, `survLaw` has full mass (`repulsion_no_explosion`, STOPS: `lifetime = ⊤` a.s. for `μ`-a.e. `z_0` in `𝒪`, `μ` carried by `Ω^N ∩ 𝒪`), and `ν_t` is a probability, so the inequality of `forward_dominate` is an equality of measures on `𝒪`, and `ν_t(𝒪^c) = 0`. -/
theorem forward_equality_repulsion (hε : I.ε = 1) (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (hμ : μ (collisionFree I.geom N)ᶜ = 0) (ν : ℝ → Measure (Config N)) (hν : IsForwardSol I T μ ν)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) (ht : t ≤ T) :
    survLaw I μ W t = (ν t).restrict (collisionFree I.geom N) := by sorry
```

```lean
/-- **The contraction** (paper L1030-1045: "Evaluate ordinary paths at `t` and send `†^k` to the normalised excess of `ν_t^{(k)}` over this projection ... This kernel contracts total variation"). Let `(f,E)` be a probability solution with `margAt = f_t` (`solution_data`), `ν` a forward solution with initial law `μ`
and `forward_dominate`'s conclusion (`hdom`), `k ≤ N`. Then `tvDist(ν_t^{(k)}, f_t^{⊗k}) ≤ tvDist(P_N^{(k)}, P^{⊗k})`.
Proof. Let `π_t : C([0,T],Phase) → Phase` the evaluation (wrapped) and `s := ℙ(T < ξ_N)`. The `k`-marginal of `survLaw(t)` dominates (marginalisation preserves `≤`) the image under `π_t^{⊗k}` of the part of `P_N^{(k)}` on `C^k` (all-or-nothing: `pathMap` gives `†` for all labels or for none, `pathMap_allCem_iff`; survival to `T ≥ t` implies survival to `t`),
whose mass is `s`. The excess `e := ν_t^{(k)} - (π_t^{⊗k})_*(P_N^{(k)}|_{C^k})` is a positive measure of mass `1 - s`, the mass of `†^k`. The kernel `κ(ω) = δ_{π_t^{⊗k}ω}` on `C^k`, `κ(†^k) = e/(1-s)` (arbitrary probability if `s = 1`) is a Markov kernel with `κ_*P_N^{(k)} = ν_t^{(k)}`, and `κ_*(P^{⊗k}) = (π_t^{⊗k})_*P^{⊗k} = f_t^{⊗k}` (`margAt`).
A Markov kernel is a contraction of total variation. -/
theorem forward_contraction (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ] (ν : ℝ → Measure (Config N))
    (hν : IsForwardSol I T μ ν) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (fIn : Phase → ℝ) (f : ℝ → Measure Phase)
    (hmarg : ∀ t ∈ Icc (0 : ℝ) T, margAt I T fIn (canonicalField I f) W t = f t) (k : ℕ) (hk : k ≤ N) (t : ℝ≥0) (ht : t ≤ T)
    (hdom : survLaw I μ W t ≤ (ν t).restrict (collisionFree I.geom N)) :
    tvDist (firstMarginal hk (ν t)) (Measure.pi fun _ : Fin k => f t)
      ≤ tvDist (firstMarginal hk (particleLaw I T μ W)) (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W) := by sorry
```

```lean
/-- **`ForwardPart`** (paper L135-137, L1000-1050): from `entropy_case_part` (`EntropyCasePart`: `tvDist(P_N^{(k)}, P^{⊗k}) → 0` for `k = o(N^{8/25})`), `forward_dominate` and `forward_contraction`, for every `t ≤ T` with a bound that does not depend on `t` (the right side of `forward_contraction`
does not); hence `∀ ε > 0, ∀ᶠ N, ∀ t ∈ [0,T], tvDist ≤ ε`. (For `t ∈ [0,T]` real, `t = (t.toNNReal)`.) -/
theorem forward_part (hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T0 : ℝ≥0) (C : ℝ), 0 < T0 ∧ 0 < C ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ForwardPart I T fIn := by sorry
```

## 9. E8: the pair occupation and the companion note

```lean
/-- `q_y = (|u|² + y^{2δ})^{-1/2}`, `δ = 1/16` (companion L67). -/
noncomputable def qy (y : ℝ) (u : Pos) : ℝ := (‖u‖ ^ 2 + y ^ (2 * (1 / 16 : ℝ))) ^ (-(1 / 2 : ℝ))

```

```lean
/-- `U = ⟨u⟩ q_h (5h - z·u q_h)` (companion L69). -/
noncomputable def occU (h : ℝ) (z u : Pos) : ℝ := jb u * qy h u * (5 * h - inner ℝ z u * qy h u)

```

```lean
/-- `V = C_1 h q_r e^{β|u|²} Φ`, `Φ = angPhi` (the incoming test function of `lem:angular` with `d = K_0 h`; companion L70). -/
noncomputable def occV (a d σ r0 C1 β h : ℝ) (z u : Pos) : ℝ :=
  C1 * h * qy ‖z‖ u * Real.exp (β * ‖u‖ ^ 2) * angPhi a d σ r0 z u

```

```lean
/-- The cut-off `ψ`: smooth, nonincreasing, `= 1` up to `2`, `= 0` from `4` on (companion L71). -/
noncomputable def occCut (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 2)

```

```lean
/-- `Ψ = ψ(r/h) U + (1 - ψ(r/h)) V` (companion L71). -/
noncomputable def occPsi (a d σ r0 C1 β h : ℝ) (z u : Pos) : ℝ :=
  occCut (‖z‖ / h) * occU h z u + (1 - occCut (‖z‖ / h)) * occV a d σ r0 C1 β h z u

```

```lean
/-- The reduced weighted `L^{p'}` integral of the norm `‖·‖_∘` of the companion (L33-40), for either sign: weight `e^{(-ε λ a/|z| - λ|u|²/2)/(p-1)}` on `|z| ≥ r_min` (`ε = -1`: `e^{λ a/r}`, as `starInt`; `ε = 1`: `e^{-λ a/r} ≤ 1`). -/
noncomputable def starIntE (ε rmin a lam : ℝ) (g : Pos → Pos → ℝ) : ℝ≥0∞ :=
  ∫⁻ q in {q : Phase | rmin ≤ ‖q.1‖}, ENNReal.ofReal (|g q.1 q.2| ^ (256 / 255 : ℝ) *
    Real.exp ((-ε * lam * a / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255))

```

```lean
/-- **The occupation test function** (companion L58-151, eq. `(*)`: the one new analytic lemma of the note; gap G-E6, group O). For every sign `ε`, `c, σ, λ_0 > 0` with `2cλ_0 ≤ 1`, `0 < r_0 < 1/4`, there are `K_0, C_1, C` and `N_0` such that for `N ≥ N_0`,
`b ≤ h ≤ D` (`b = N^{-2/3}`, `D = N^{-3/8}`), `a = 2c/N`, `Ψ = occPsi a (K_0 h) σ r_0 C_1 (λ_0/(8p)) h` (with `Φ = angPhi` and `d = K_0 h`): `Ψ ≥ 0`, `Ψ` is smooth on `z ≠ 0`, and for `λ ∈ [λ_0/2, λ_0]`
`‖Ψ‖_∘ + ‖∇_uΨ‖_∘ + ‖(𝒟Ψ + ½⟨u⟩ 1_{r ≤ 2h})_+‖_∘ ≲ h³` (each `starIntE` of the three functions is `≤ (C h³)^{p'}`), the norm taken on `|z| ≥ r_* ` with `r_* = rStarE N ε`.
Proof (companion): inner part `r ≤ 4h`: `u·∇_z U = -⟨u⟩|u|² q_h²`, derivative bounds, the cut-off term has the favourable sign except for `|s| ≲ h^γ`; radial integrals `∫_0^{4h} r^{2-1/(p-1)}...` and the velocity integral give `C h^{3-4/p}[h^{1-3δ}(1+a/h²) + h^{γ-δ} + h^{3δ/p'}] ≲ h³`
(`a/h² ≲ h^{-1/2}`, each power gained `≥ 1/16 > 4/p`); outer part `2h ≤ r ≤ r_0`: the pointwise bounds `(𝒟Φ)_+ ≲ (1+|s|)r^{-7/8}G`, `|∇_uΦ| ≲ (1+|s|)r^{-1/2}G` of `lem:angular` with `d = K_0 h` (valid since `a^{23/10} ≲ d²`: the existing `AngularBounds` lemmas are stated for general `d`), `V ≥ U` on `2h ≤ r ≤ 4h`
for `K_0` then `C_1` large, and `∫ G^{p'} du_⊥ ≲ d^{2p'} r^{-3/(p-1)}(1+|s|)^{1/(p-1)}` (the angular lemma's integral for general `d`), giving `C (h d²)^{p'} ∫_0^{r_0} r^{-4/(p-1)}(r^{-15p'/16} + r^{-p'+δ}) dr ≲ h^{3p'}`; the exponents `244/255 < 1`, `260/255 - 1/16 < 1`.
Size: 400-600 lines (the angular lemma's three norms redone for `d = K_0 h` and the inner part). Real new content, not a rewording: `AngularStatement` itself (with `d = r_*√L`) is not enough. -/
def OccStar : Prop :=
  ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ c σ lam0 r0 : ℝ, 0 < c → 0 < σ → 0 < lam0 → 2 * c * lam0 ≤ 1 → 0 < r0 → r0 < 1 / 4 →
    ∃ (K0 C1 C : ℝ), 1 ≤ K0 ∧ 0 < C1 ∧ 0 < C ∧ ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ h : ℝ, bR N ≤ h → h ≤ Dd N →
      (∀ z u, 0 ≤ occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h z u) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h q.1 q.2) {q | q.1 ≠ 0} ∧
      ∀ lam ∈ Icc (lam0 / 2) lam0,
        starIntE ε (rStarE N ε) (2 * c / N) lam (occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h)
            ≤ ENNReal.ofReal ((C * h ^ 3) ^ (256 / 255 : ℝ)) ∧
        starIntE ε (rStarE N ε) (2 * c / N) lam
            (fun z u => ‖gradient (fun u' => occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h z u') u‖)
            ≤ ENNReal.ofReal ((C * h ^ 3) ^ (256 / 255 : ℝ)) ∧
        starIntE ε (rStarE N ε) (2 * c / N) lam
            (fun z u => max (pairOp ε (2 * c / N) σ (occPsi (2 * c / N) (K0 * h) σ r0 C1 (lam0 / (8 * 256)) h) z u
              + 1 / 2 * jb u * (if ‖z‖ ≤ 2 * h then 1 else 0)) 0)
            ≤ ENNReal.ofReal ((C * h ^ 3) ^ (256 / 255 : ℝ))

```

```lean
/-- **Time spent by a pair at short distances** (companion L26-34 and the Itô step L136-148): `E ∫_0^{T∧ζ} ⟨u⟩ 1_{r ≤ 2h} dt ≲ h³` for `b ≤ h ≤ D`. Here `u = V_i - V_j`, `r = r_ij`, and the stop is any `IsGoodStop`.
Proof. Apply `IsGoodStop.dynkin` with `ι = (i,j)`, `ψ = Ψ` (a function of `(z,u) = (x_1 - x_2, v_1 - v_2)`, hence shift invariant; modified inside `r < r_*/2` to be `C³_b` exactly as `Φ` in STOPS `first_approach_pair`, which does not change the three norms; `Ψ ≥ 0`) and `φ = ⟨u⟩1_{r ≤ 2h}`:
`½ E∫_0^{T∧ζ}φ ≤ E[1_{0<ζ}Ψ(Z_0)] + ∫_0^T E[1_{u<ζ}(𝒢^{int}Ψ + φ/2)_+] + ∫_0^T E[1_{u<ζ}|flux|]`. `𝒢^{int}Ψ = 𝒟Ψ + (the external-free part)` where the relative generator `𝒟` of the pair is the sum of the two single-particle generators in the relative variables
(the centre-of-mass part acts trivially on a function of `(z,u)`, `σΔ_{v_1} + σΔ_{v_2} = 2σΔ_u + ...`), the mutual force gives `ε a z/|z|³·∇_u`, with `a = 2c/N` (`pairOp`), the regular torus part of `K` is bounded and contributes `C|∇_uΨ|`. Then `IsGoodStop.dual` (iv) for `k = 2`, `t = 0` and each `u`, with the three terms controlled by `OccStar` (`‖Ψ‖_∘`, `‖(…)_+‖_∘`):
`E[1_{u<ζ}H] ≤ C_0^{2/p}‖H‖_∘ (λ(u) ∈ [λ_0/2, λ_0]`, comparison of the weights `w_2` and `ŵ` as in STOPS `first_approach_pair`); the flux through `IsGoodStop.flux` with `ψ = Ψ` and `‖∇_uΨ‖_∘`. Total `C h³` (`T ≤ 1`). -/
theorem occ_shell (hocc : OccStar) (T : ℝ≥0) (c : StopConsts) (hc : c.Ok I T) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (ζ : Sp N → ℝ≥0∞), N0 ≤ N → IsGoodStop I T N fIn W c ζ →
      ∀ (i j : Fin N), i ≠ j → ∀ h : ℝ, bR N ≤ h → h ≤ Dd N →
        ∫⁻ p, (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
            ENNReal.ofReal (jb ((solAt I p.2 p.1.1 u.toNNReal i).2 - (solAt I p.2 p.1.1 u.toNNReal j).2)) *
              (if rd I.geom (solAt I p.2 p.1.1 u.toNNReal i).1 (solAt I p.2 p.1.1 u.toNNReal j).1 ≤ 2 * h then 1 else 0)
            else 0)) ∂(PP fIn N W) ≤ ENNReal.ofReal (C * h ^ 3) := by sorry
```

```lean
/-- **`OccupationPart` for the stop**: `E ∫_0^{T∧ζ} r^{-4} 1_{b ≤ r < D} dt ≲ b^{-1} = N^{2/3}` for every pair (companion L172-176). Dyadic shells: `r^{-4}1_{b ≤ r < D} ≤ ∑_{j=0}^{J} (2^j b)^{-4} 1_{r < 2^{j+1}b}`, `2^J b ≈ D`, and
`1_{r < 2h} ≤ ⟨u⟩1_{r ≤ 2h}` (`⟨u⟩ ≥ 1`), so by `occ_shell` with `h = 2^j b ∈ [b, D]` each term is `≤ C (2^jb)^{-4}(2^jb)³`; sum of the geometric series `≲ b^{-1}`. (`pairOccupation` is defined with `solOf` and `ofReal t < ζ`; for `t < ζ ≤ lifetime`, `solOf = solAt`.) -/
theorem occ_pair (hocc : OccStar) (T : ℝ≥0) (c : StopConsts) (hc : c.Ok I T) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (ζ : Sp N → ℝ≥0∞), N0 ≤ N → IsGoodStop I T N fIn W c ζ →
      ∀ (i j : Fin N), i ≠ j →
        ∫⁻ p, pairOccupation I T (bR N) (Dd N) i j p.1.1 p.2 (ζ p) ∂(PP fIn N W) ≤ ENNReal.ofReal (C * (N : ℝ) ^ (2 / 3 : ℝ)) := by sorry
```

```lean
/-- **`OccupationPart`** (companion L172-176; `PathBound`/`Occupation` share `T, C`). For `N ≥ N_0` take `ζ' := S.ζ ∘ toSp` from `stop_exists`: measurable (`meas`, `toSp` measurable), `ζ' ≤ lifetime`, `P(ζ' ≤ T) ≤ C q_N` (`toSp_measurePreserving`), and `occ_pair` (the same measure
preserving map); for `3 ≤ N < N_0` take `ζ' = 0`: then `pairOccupation = 0` (empty time set) and `P(ζ' ≤ T) = 1 ≤ C q_N` for `C ≥ 1/q_{N_0}`-type constant (`q_N ≥ 1/log N_0`, resp. `N_0^{-1/5}`).
**Order of the constants**: `T, c` from `stop_exists`; `K_0, C_1, C_occ` of `OccStar` (depends on `ε, c, σ, λ_0, r_0` with `r_0` the radius of `Φ`, fixed `< 1/4`); `C_pair`, `N_0`; `C := max(C_stop, C_pair, 1/q_{N_0}...)`. No solution `(f, E)` is involved (the statement `OccupationPart` quantifies over `W, N` only). -/
theorem occupation_part (hang : AngularStatement) (hocc : OccStar) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T0 : ℝ≥0) (C : ℝ), 0 < T0 ∧ 0 < C ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn → OccupationPart I T C fIn := by sorry
```

```lean
/-- **`sup E m(t) ≲ N² b²`** (companion L158-164): `ℙ(Reach_ij) ≤ C b²`. From `occ_shell` with `h = b`: if `r_ij(0) > 2b` the pair must cross the shell, `b ≤ ∫_0^{T∧ζ}|u|1_{r ≤ 2b}`, Markov: `ℙ ≤ b^{-1}·C b³ = C b²`; if `r_ij(0) ≤ 2b` (probability `≲ b³` by `initial_pair_close`). Summing over `N²` pairs (`mAct_le_reach`): `E m(t) ≲ N² b² = N^{2/3}`. -/
theorem labels_bound_note (hocc : OccStar) : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ t : ℝ≥0, t ≤ T →
    ∫⁻ p, (S.mAct t p : ℝ≥0∞) ∂S.P ≤ ENNReal.ofReal (C * (S.N : ℝ) ^ 2 * bR S.N ^ 2) := by sorry
```

```lean
/-- **The time-integrated inner bound** (companion L177-183: "`E ∫_0^{T∧ζ} r^{-4}1_{b ≤ r < D} dt ≲ b^{-1}` ... controls the diagonal terms of the squared inner force after time integration, since `N(N-1)` pairs each carry a factor `N^{-2}`"):
`∫_0^T E ∑_{i ∈ I}|N^{-1}∑_j K_{b,D}(X_i - X_j)|² dt ≲ b^{-1} + N^{1+1/p}D^{2(d_0-2)}`. Diagonal terms: `|K_{b,D}(x)|² ≤ C r^{-4}1_{b ≤ r < D}` and `occ_pair` (`N(N-1)N^{-2} ≤ 1`); off-diagonal: `inner_integrals` (b) integrated over `t ∈ [0,T]`. -/
theorem inner_bound_timeint (hocc : OccStar) : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N →
    ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ p, ENNReal.ofReal (∑ i ∈ S.Iact t.toNNReal p, ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        KbD I (bR S.N) (Dd S.N) ((S.Z t.toNNReal p i).1 - (S.Z t.toNNReal p j).1)‖ ^ 2) ∂S.P
      ≤ ENNReal.ofReal (C * (bR S.N ^ (-(1 : ℝ)) + (S.N : ℝ) ^ (1 + 1 / 256 : ℝ) * Dd S.N ^ (2 * (d0 - 2)))) := by sorry
```

```lean
/-- **`𝒜(T) ≲ N^{2/3}`** (companion L184-188): `drift2(t) ≤ C(𝒜(t) + D^{-1} + N²b² + N^{1+1/p}D^{2(d_0-2)} + e(t))`, `e(t) := E ∑_{i ∈ I}|…K_{b,D}…|²(t)`, `∫_0^T e ≤ C(b^{-1} + N^{1+1/p}D^{2(d_0-2)})` (`inner_bound_timeint`), the other terms as in `integrand_bound` with
`labels_bound_note` in place of `labels_bound`; exponents `b^{-1} = N²b² = N^{2/3}`, `D^{-1} = N^{3/8}`, `N^{1+1/p}D^{...} = N^{269/1024}`; `gronwall_source` with `r(t) = const + e(t)`. -/
theorem calA_bound_note (hocc : OccStar) : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → S.calA T ≤ C * (S.N : ℝ) ^ (2 / 3 : ℝ) := by sorry
```

```lean
/-- **`PathBoundPart`** (companion L48-55): `‖P_N^{(k)} - P^{⊗k}‖_TV ≲ q_N + √(k/N^{1/3})`. Block entropy with `𝒜(T) ≲ N^{2/3}` (`calA_bound_note`, `comp_block_tv`'s proof with `N^{2/3}` in place of `N^{17/25}`: `KL_k ≤ 2k𝒜/(4σN) ≲ k N^{-1/3}`, Pinsker) and the switching cost
`2(ℙ(ζ ≤ T) + k E m(T)/N) ≲ q_N + k N b² = q_N + k N^{-1/3}` (`labels_bound_note`); `k N^{-1/3} ≤ √(k N^{-1/3})` for `k ≤ N^{1/3}`, and for `k > N^{1/3}` the trivial bound `tvDist ≤ 2 ≤ 2√(k/N^{1/3})`. Same order of constants as `iid_bound_part`, with `OccStar` for the occupation constants. -/
theorem path_bound_part (hang : AngularStatement) (hocc : OccStar) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T0 : ℝ≥0) (C : ℝ), 0 < T0 ∧ 0 < C ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn → PathBoundPart I T C fIn := by sorry
```

```lean
/-- **`EntropyRangePart`** (companion L187-190: "The same block transfer for symmetric initial laws of bounded total relative entropy applies whenever `k = o(N^{1/3})`"): exactly the proof of `entropy_case_part` (ii) with `PathBoundPart` (for `2k`: `tvDist(P_N°^{(2k)}, P^{⊗2k}) ≲ q_N + √(2k/N^{1/3}) → 0`)
in place of `IIDBoundPart`. -/
theorem entropy_range_part (hang : AngularStatement) (hocc : OccStar) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T0 : ℝ≥0) (C : ℝ), 0 < T0 ∧ 0 < C ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      EntropyRangePart I T fIn := by sorry
```

## 10. E9: assembly

```lean
/-- **`VPFPMainStatement`** (`theo:main`). For `(I, α, M_α, Λ)`: `T_0 := min` of the `T_0` of `limit_equation_part` (LIMIT, all `T ≤ T_0`), `iid_bound_part`, `entropy_case_part`, `empirical_part`, `forward_part` (each holds for every `T ≤ T_0`), `T := T_0`;
`C :=` the maximum of the constants of the `IIDBoundPart` (the statement is monotone in `C`). The five conjuncts are, in order: `limit_equation_part`, `iid_bound_part`, `entropy_case_part`, `empirical_part`, `forward_part`. -/
theorem main_statement (hang : AngularStatement) : VPFPMainStatement := by sorry
```

```lean
/-- **`RepulsiveIIDBoundClaim`**: the second conjunct of `iid_bound_part` (for `ε = 1` it states the bound with `q_N = N^{-1/5}`). -/
theorem repulsive_claim (hang : AngularStatement) : RepulsiveIIDBoundClaim := by sorry
```

```lean
/-- **`OccupationClaim`**: `path_bound_part`, `occupation_part`, `entropy_range_part` (the same `T_0`, `C` after taking minima and maxima; all three statements hold for every `T ≤ T_0` and are monotone in `C`). -/
theorem occupation_claim (hang : AngularStatement) (hocc : OccStar) : OccupationClaim := by sorry
```

```lean
/-- **All the frozen statements** of Part C: the main theorem, `RepulsionNoExplosionPart` (STOPS, `repulsion_no_explosion`), the repulsive sharpening and the companion note, under the two analytic statements `AngularStatement` (`lem:angular`, existing in `Stops/Angular*`) and
`OccStar` (the occupation test function, section E8: new). -/
theorem all_frozen (hang : AngularStatement) (hocc : OccStar) :
    VPFPMainStatement ∧ RepulsionNoExplosionPart ∧ RepulsiveIIDBoundClaim ∧ OccupationClaim := by sorry
```

`RepulsionNoExplosionPart` is `repulsion_no_explosion` of STOPS (unchanged). `LimitEquationPart` is `limit_equation_part` of LIMIT (all `T ≤ T_0`).

## 11. Deviations from the paper

1. `tvDist` is `L¹` (factor 2 in all constants); Pinsker with `√(2 KL)`.
2. `+1` terms of `eq:close` absorbed in `D^{-1}` (`1 ≤ D^{-1}`).
3. Likelihood transfer by `gibbs_le` instead of `E e^{V - Λ_t}`; `V` is bounded (`≤ qNC_A²`), needed for `gibbs_le`.
4. Gronwall in pointwise-in-`t` integral form; for the note with a time-dependent source (inner diagonal term integrated through `occ_pair`).
5. Paper's `E(m+1)²/N ≤ 2E(m+1)` kept as the bound used in `Y_second_moment`.
6. `T := min(T_stop, T_1)`; common `T_0` for all parts; STOPS' `T := min(T, log 2/κ)` (orchestrator's correction 5).
7. Constants' order made explicit (section 0.1); `A_0^E` auxiliary sample threshold separate from STOPS' `A_0`.
8. The occupation statement `OccupationPart` is stated for all `W, N` (no solution `(f,E)`).
9. The forward statement is proved with a Feynman-Kac subsolution `φ_δ(u_j)` made explicit; the paper writes "testing gives".
10. For `ε = 1` the weight in `starIntE` has the favourable sign `e^{-λ a/r}`; `lem:angular` is not used for `ε = 1` in the inner part, but `OccStar` is stated for both signs.

## 12. Real gaps

* **G-E1 (interface of `stop_in_original_variables`).** STOPS' statement lacks: (v) `ζ` is a stopping time of `filt`; (vi) permutation invariance of `ζ`; (vii) adaptedness of `solAt(t ∧ ζ)`; (viii) `ζ < lifetime` a.s. when finite. All four are properties of the construction (not new estimates) but must be added to STOPS' conclusion (they are fields of `IsGoodStop`). Without (v) the comparison drift is not progressive; without (vi) the paths are not exchangeable.
* **G-E2 (flux for the original process).** `FluxBound` (second conclusion of `prop_weights` for the original process) is needed by `occ_shell`; analogous to (iv), also shift-invariant.
* **G-E3 (Dynkin formula for a pair).** `DynkinPair`: original-variable form of `hier_stopped_ineq` for pairs, with the external flux; transport as (iv). Needed only for the note.
* **G-E4.** `weak_timedep`: time-dependent test functions from the time-independent `IsForwardSol.weakForm`. Corrected after review: the first form was false (supports approaching collisions, `K·∇_v w` unbounded); now uniform `δ, R`, `HasDerivWithinAt` in `s` plus joint continuity of `dw` and `configGen (w s)`, proof on a time mesh (60-100 lines; no density of tensor products).
* **G-E5.** (dropped) `feynman_kac_sub` needed the `C²` dependence of the flow and `V` open; replaced by FORWARD.md.
* **G-E6.** `OccStar`: the analytic lemma (*) of the companion (three `∘`-norms of `Ψ` are `≲ h³`) with `d = K_0 h` in `angPhi`: `AngularStatement` (stated with `d = r_*√L`) is **not** enough; 400-600 lines of new analysis (both signs).
* **G-E7.** `inner_integrals`/`bias_bound` use `ρ_t ∈ L^{256}` with a constant uniform on `[0,T]` (`solution_data`: `C_ρ` independent of `t`); LIMIT states it on `(0,T]` — this is what `PosLaw` records.

## 13. Exponent table (`p = 256`, `d_0 = 765/256`)

| quantity | exponent of `N` | note |
|---|---|---|
| `D^{-1}` | `3/8 = 144/384` | |
| `N² b^{d_0-1} = b^{d_0-4}` | `259/384` | `< 17/25` (`6475 < 6528`) |
| `N^{1+1/p}D^{2(d_0-2)}` | `269/1024` | |
| `N b^{d_0-1}` | `-125/384` | bias term |
| `𝒜(T)` | `17/25` | `comp_block_tv`: `KL_k ≲ k N^{-8/25}` |
| note: `N²b² = b^{-1}` | `2/3` | `𝒜(T) ≲ N^{2/3}`, `KL_k ≲ kN^{-1/3}` |
| `k N b²` | `-1/3` | `switch_cost` in the note |

## 14. Degenerate-case review

* `N < N_0`: `tvDist ≤ 2 ≤ C q_N` by enlarging `C`; `ζ' = 0` for `occupation_part`.
* `k = 0` or `k > N/2`: `block_variance` requires `2k ≤ N`; `tvDist ≤ 2` otherwise; `k > N^{8/25}`, resp. `k > N^{1/3}`: trivial bounds.
* `T` small: all parts are monotone in `T`.
* Empty restriction (`ζ = 0` on a set): contributes `0` to every integral with `1_{t<ζ}`.
* `ε = ±1`: attractive case uses `2cλ_0 ≤ 1`; repulsive case has `g ≥ -C_g` and no `lem:angular`; `OccStar` has both signs; `forward_equality_repulsion` only for `ε = 1`.
* Torus: section 0.3.


## 16. Corrections by the orchestrator (all entered above and in `Endgame.lean`)

1. `thin_inequality`: the row-sum hypothesis is now on `Q` (`N⁻¹ ∑_{j∈J} Qf N (rd I.geom (x i) (x j)) ≤ A_1`, what `Good` gives); `|K_D|`-sums derived from `|K_D| ≤ C_K Q`. (Counterexample to the old form: all `x_i`, `i ∈ J`, at one point.)
2. `thin_inequality`, `thin_exp_bound`: no free `G : Geometry`; `I.geom` throughout (also `QiP I.geom`).
3. `CompSetting.hsol : ∃ E, IsProbSolution I T fIn f E` (the `fieldBorel` condition is on all times). `canonicalField I f` is used only on `[0,T]`: in `delta` (indicator `u ≤ T`), in `onePathLaw`/`onePathLawCem` (field on `[0,T]` only) and in `margAt`.
4. `IsGoodStop.lt_life : ∀ p, ζ p = 0 ∨ ζ p = ⊤ ∨ ζ p < lifetime …` (everywhere). STOPS' `stop_in_original_variables` now carries `StopExtras` with this property.
5. `FluxBound`, `DynkinPair`: the absolute value is outside the expectation (`|E[1_{t<ζ} fluxTerm]|`, as `prop_weights` bounds the signed `J`); `FluxBound` for `IsC3b` `ψ` only.
6. `particleLaw_symmetric`: `[IsProbabilityMeasure μ]` and `hW : IsWienerMeasure W`.
7. `weak_timedep` rewritten (G-E4 above).
8. `feynman_kac_sub` dropped; `forward_dominate` is proved in FORWARD.md.

## 15. Names

Confirmed in the scratch file (compiled): `Samp, filt, IsStopTime, Pr` (DYNKIN), `IsProg, girsanov_klDiv, driftEnergy, compPaths` (GIRSANOV), `dper, kconv, onePath_marginals_weak` (LIMIT), `Good, Dd, rStarE, wk, LpW` (HIERARCHY), `shift, Aset, solAt, ExitData, stop_in_original_variables` (STOPS), `exp_moment_bound, schur_test, sign_comparison, gibbs_le, transfer_le, tvDist_le_sqrt_klDiv, klDiv_marginal_mul_le, angPhi, pairOp, jb` (project).
Mathlib: `klDiv_map_le`, `Real.smoothTransition`, `gradient`, `Laplacian.laplacian`, `Measure.pi`, `iteratedFDeriv`.

## Correction (found by dot W2)

`force_decomposition` needs `0 < D` and `0 ≤ b` (the values of `K` on the lattice are free in the structure `Interaction`), and a bound for the column sums of `K_D`: from the row sums if `K` is odd off the periods, which must be proved for the torus.

## Correction (found by the writer of `Endgame/Setting.lean`)

In `IsGoodStop` the field `dynkin` is now `∀ T' ≤ T, DynkinPair I N fIn W T' ζ`. The right side of `DynkinPair` contains `∫_0^T`, so the statement at `T` does not give the one at `T' < T`, and `IsGoodStop.mono` was not provable. `stop_exists` has to deliver the formula for every horizon `T' ≤ T` (the stop does not depend on the horizon, and `hier_stopped_ineq` holds for each). No change with respect to the paper.
