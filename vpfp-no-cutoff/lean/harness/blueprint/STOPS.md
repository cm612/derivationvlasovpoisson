# STOPS: the exit estimates of Section 3 (paper L526-748), `eq:survive`, and `RepulsionNoExplosionPart`

Scope: `VPFP-rev1.tex` L526-748 ("The auxiliary exits", "An incoming test function" (`lem:angular`, already in `Stops/Angular*`), "First approach to the singularity", `rem:rep`),
plus `RepulsionNoExplosionPart` (`SecondaryStatements.lean`; paper L142-150, L1026-1035). Output of this blueprint: **`P(ζ ≤ T) ≤ C q_N`** with `q_N = failureRate I N` (`exit_total`), the link with the particle
system (`z1_le_lifetime`, `lifetime_theta`) and the **stop in the original variables** `stop_in_original_variables`, which is the interface consumed by `OccupationPart` and by ENDGAME (comparison paths).
`eq:thin` is in the centred-force section (ENDGAME), not here.
Scratch file: `scratch/blueprint/Stops.lean` (namespace `VPFPChaos.Blueprint.Stops`; imports the scratch files `Dynkin`, `Hierarchy` and `VPFPChaos.Stops.AngularDefs`, `Setting.SecondaryStatements`, `Infra.Wiener.MaxBound`;
compile with `LEAN_PATH=$LEAN_PATH:$PWD/scratch/blueprint`; `sorry` only). Every statement below is copied from it.
Conventions as in HIERARCHY: `p = 256`, `p' = 256/255`, `L = log N`, `R = N^{-13/20}`, `D = N^{-3/8}`, `r_* = (NL)^{-1}` (`ε = -1`) or `(NL²)^{-1}` (`ε = 1`), `d_0 = 3(1 - 1/p) = 3/p'`.

## 0. Plan, design decisions, what is not in the paper

* **The data of an estimate is a bundle `ExitData I`** (structure in S0): `N`, the initial density `f_in ∈ IsInitialDensity`, `ρ_0`, `A_0 < A`, `M`, `C_s`, `λ_0`, `κ`, `T`, a regularised kernel `K̃` (`ρ = r_*/2`), a Wiener measure `W`, the regularised process `Z_r` from the
  marks `ν = nuH(f_in^{⊗N}|_{B_{ρ_0}})`, and **the conclusion of `prop_weights`** as hypotheses (`hY: Y_k(t) ≤ C_0^k` for `t ≤ T`, `k ≤ N`). Every lemma below is `∃ constants, ∀ D : ExitData I, (parameters) → …`; the
  quantifier order is the real content (e.g. `A_1` of `exit_Q` depends on `(λ_0, C_0)` only, not on `M, T, A_0, κ, C_s`: this is the "independently of `A, M`" of L536).
* **Masses instead of probabilities.** The clock of the paper is averaged out (HIERARCHY). `exitMass D Ex = ∫ 1_{ζ_1 ≤ T, ¬Disc, Ex(Z_{ζ_1})} e^{-A_{ζ_1}} d(ν⊗W)` is `P(ζ ≤ T and the exit at ζ_1 is of type Ex)` for the paper's `ζ = ζ_1 ∧ clock`
  (the clock survives until `ζ_1` with probability `e^{-A_{ζ_1}}`); `clockMass = ∫(1 - e^{-A_T})` is `P(clock rings before ζ_1 ∧ T)`; `discMass = ν{Disc}`; and `totalExit = ν(univ) - μ^{(N)}_T(univ) = P(ζ ≤ T)` (`totalExit_eq`, via
  `clock_survival`). `exit_decomposition` is `P(ζ ≤ T) ≤` discard `+` clock `+` the four exit types. All estimates are *masses with the weights `e^{-A} ≤ 1`*: upper bounds by dropping the weight are allowed.
* **The exits are first hits of closed sets.** `Good` is the open complement of `BadR ∪ BadV ∪ BadQ ∪ BadM` (`good_iff_not_bad`); at `ζ_1 ∈ [0,T]` the process is in the closed set `¬Good`, so in at least one of the four (categories may overlap: union bound).
  Zero-time exits: `BadR` and `BadQ` are impossible after `¬Disc` (`r_ij > D² > r_*`, `Q_i < A_0 < A`); `BadV` and `BadM` at time `0` are the initial events `initial_speed`, `initial_matching` (the paper's "initial test by `eq:initial`" and "at zero use independence").
* **Dual estimate for any labels (PLAN I6, made explicit).** The paper writes "take `i` as origin in `eq:dual`", but `w_k` has `ω(x_1)` at the label `1` and `Y_k` is the norm of the first `k` labels of the process in the frame centred at label `1`.
  `dual_relabel` states it for arbitrary distinct labels `ι(1..k)` and **translation invariant** `h`; the proof is the relabelling argument of its docstring (frame centred at `ι(1)` differs from the frame centred at `1` by a translation of positions by
  the same marks, under which `Good`, `ζ_1`, `A_t` and `h` are invariant). All our events are translation invariant (distances, row sums `Q_i`, velocities in the primed variables `|V'_i| ≥ s`, which is how the velocity event is expressed, using `|B_0| ≤ 1`).
* **Pathwise facts are separated from probabilistic ones** (section 4): `rd_move`, `exitQ_mesh`, `exitM_mesh`, `exitV_mesh` are deterministic statements about continuous paths; `noise_event`, `Qf_move`, `ordered_sum_lower` are the only probabilistic/combinatorial inputs.
* **The paper's Itô formula is replaced by DYNKIN** (`dynkin_killed`, killing rate `W_N`): `hier_stopped_ineq` (new, section 6) is `hier_weak_ineq` with the stopped value on the left; no continuous-time martingale appears.
* **Torus lift audit** (coordinator request; every integral over `ℝ³` or `ℝ^{3k}` below). On the torus the positions are lifted and `K, g, rd` are periodic, so all weights carry `ω` in *every* position (HIERARCHY, `omegaFac`). Checked:
  (a) `freeW` (`dual_free_bound`) has `∏ω(x_i)^{-1/(p-1)}` on the torus (`ω(x_1)^{-1/(p-1)}` on `ℝ³`): it is integrable in all positions;
  (b) `Q`-exit: `h = ∏_s Q(r_{ij_s})1_{R<r≤1}` is periodic in each `x_{j_s}`; the integral over the lifted `x_{j_s} ∈ ℝ³` is `∑_{n ∈ ℤ³}∫_{|y| ≤ 1}Q(|y|)^{p'}ω(x_i + y + n)^{-1/(p-1)} dy ≤ C_τ ∫Q1_{r≤1}^{p'}`, `C_τ = ∑_n e^{-|n|/(p-1)}·C` (a constant of the lattice, independent of `N,k`:
  it is part of the `C_1` of the `Q`-exit, raised to the power `l+1`, harmless), then `∫ω(x_i)^{-1/(p-1)}dx_i < ∞`;
  (c) matching exit and clock exit: the same lattice sum with `r_ij ≤ 2R`, `R`;
  (d) first approach: the paper's `‖h‖_* = ‖h‖_{L^{p'}(ŵ^{-1/(p-1)}1_{r ≥ r_*})}` with `ŵ = ω(x_1)e^{λ(…)}` has to be read on the torus as `ŵ = ω(x_1)ω(x_2)e^{λ(…)}` (it is then `≲ w_2`, the comparison the paper uses: `ŵ ≲ w_2`); the
  `x_1`-integral `∫ω(x_1)^{-1/(p-1)}ω(x_1 - z - n)^{-1/(p-1)}dx_1 ≤ C e^{-|n|/(2(p-1))}` is summable over the periodic copies of `Φ`; `AngularStatement` is in the relative variables `z ∈ ℝ³` with `Φ` supported in `r ≤ r_0` and is used for
  `Φ_per = ∑_n Φ(· - n)` on the torus, `r_0 < 1/4` so the copies do not overlap;
  (e) the initial events (`initial_discard`, `initial_speed`, `initial_matching`) are for positions in the cell (`f_in = 0` off `Ω`) and need no weight;
  (f) `energy_exit_prob` has `ν = δ_{z_0}`, no integrals over `ℝ³`.
  No other integral over `ℝ³`/`ℝ^{3k}` occurs in this blueprint.
* **`r_*` is sign dependent** (`rStarE`, see the note in HIERARCHY): `rem:rep` is the case `ε = 1` of the same machinery with `r_* = (NL²)^{-1}`; the first-approach lemma `lem:angular` is used only for `ε = -1` (`first_approach_pair`).
* **`P(ξ_N ≤ T) ≤ P(ζ ≤ T)`** (paper, `eq:survive`) is `z1_le_lifetime` + `totalExit_eq` + `lifetime_theta`: the three little facts the paper leaves implicit. The measurability of `ζ` that `OccupationPart` asks for *everywhere* (not a.e.) is obtained by
  building `ζ` from the regularised process, which is a continuous (hence measurable) function of `(z_0,w)` everywhere (`stop_in_original_variables`).

### Independent groups and sizes (for different writers)

| group | items | lines | needs |
|---|---|---|---|
| **Q** reductions | `good_iff_not_bad`, `exit_decomposition`, `clock_mass_eq`, `clock_pair_reduction`, `mu_supported`, `E_eq_mu` | 120-180 total | D10, HIERARCHY defs |
| **R** relabel / dual | `dual_relabel`, `dual_free_bound` | 120-170 | HIERARCHY `dual_estimate`, `frame_shift`, `prop_weights` |
| **P** potential | `g_lower_bound`, `potential_on_Aset`, `potential_separated` | 80-130 | Part C `Interaction` fields only; independent |
| **I** initial | `initial_discard`, `initial_speed`, `initial_matching` | 120-180 | product measures, Chernoff; independent of everything else |
| **M** mesh | `Qf_move`, `rd_move`, `exitQ_mesh`, `exitM_mesh`, `noise_event`, `exitV_mesh`, `ordered_sum_lower` | 250-350 | `wiener_osc_tail_uniform`; `ordered_sum_lower` and `Qf_move` independent; `rd_move`, `exit*_mesh` need only `IsRegProcess` |
| **X** exits | `exit_V`, `exit_Q`, `exit_M`, `exit_clock` | 4 × (80-150) | R, P, I, M |
| **A** first approach | `hier_stopped_ineq`, `hit_sign`, `first_approach_pair`, `exit_R_attractive`, `exit_R_repulsive` | 100-160 each; `first_approach_pair` 150-200 | DYNKIN D8, `angular_holds` (hypothesis), R |
| **T** total | `exit_total`, `totalExit_eq`, `z1_le_lifetime`, `lifetime_theta`, `stop_in_original_variables` | 60-120 each | all above, D11, `Infra/ODE/Measurability` |
| **E** repulsion | `energy_exit_prob`, `repulsion_no_explosion` | 100-150 + 60 | D6, D8, D11; independent of everything else here |

## S0. Definitions

```lean
/-- Two particles at distance `≤ r` (modulo the lattice). -/
def BadR (G : Geometry) (N : ℕ) (r : ℝ) (z : Config N) : Prop :=
  ∃ i j, i ≠ j ∧ rd G (z i).1 (z j).1 ≤ r

```

```lean
/-- A speed `|V_i| ≥ M √L`, in the original velocities `V = V' - B_0`. -/
def BadV (G : Geometry) (N : ℕ) (M : ℝ) (B0 : Pos) (z : Config N) : Prop :=
  ∃ i, M * Real.sqrt (Lg N) ≤ ‖(z i).2 - B0eff G B0‖

```

```lean
/-- A row sum `Q_i ≥ A`. -/
def BadQ (G : Geometry) (N : ℕ) (A : ℝ) (z : Config N) : Prop :=
  ∃ i, A ≤ Qi G N z i

```

```lean
/-- Two neighbours of one particle within `R`: the matching condition fails. -/
def BadM (G : Geometry) (N : ℕ) (z : Config N) : Prop :=
  ∃ i j j', j ≠ i ∧ j' ≠ i ∧ j ≠ j' ∧ rd G (z i).1 (z j).1 ≤ Rr N ∧ rd G (z i).1 (z j').1 ≤ Rr N

```

```lean
/-- The set `𝒜_k` of the paper (L527-529): among the first `k` labels, `r_ij > r_*`, the edges of length `≤ R` form a matching,
and `N^{-1} ∑_{j ≤ k} Q(r_ij) < A` for each `i ≤ k`. -/
def Aset (ε : ℝ) (G : Geometry) (N : ℕ) (A : ℝ) (k : ℕ) : Set (Fin k → Phase) :=
  {z | (∀ i j, i ≠ j → rStarE N ε < rd G (z i).1 (z j).1) ∧
    (∀ i j j', j ≠ i → j' ≠ i → j ≠ j' → ¬ (rd G (z i).1 (z j).1 ≤ Rr N ∧ rd G (z i).1 (z j').1 ≤ Rr N)) ∧
    (∀ i : Fin k, (N : ℝ)⁻¹ * ∑ j : Fin k, Qf N (rd G (z i).1 (z j).1) < A)}

```

```lean
/-- Translation of all positions by `a` (velocities unchanged). -/
def translate {k : ℕ} (a : Pos) (z : Fin k → Phase) : Fin k → Phase := fun l => ((z l).1 + a, (z l).2)

/-- Common shift of all positions by `a` and of all velocities by `b`. -/
def shift {k : ℕ} (a b : Pos) (z : Fin k → Phase) : Fin k → Phase := fun l => ((z l).1 + a, (z l).2 + b)

```

```lean
/-- The free weight `ω^{-1/(p-1)} e^{-(λ_0/2)|v|²/(p-1)}` (`p = 256`), the integrand of the dual bound once the potential is removed:
`ω(x_1)` on `ℝ³`, `∏ω(x_i)` on the torus (`omegaFac`). -/
noncomputable def freeW (G : Geometry) (l0 : ℝ) {k : ℕ} (hk : 0 < k) (z : Fin k → Phase) : ℝ :=
  (omegaFac G hk z) ^ (-(1 / 255 : ℝ)) * Real.exp (-(l0 / 2) * ∑ i, ‖(z i).2‖ ^ 2 / 255)

```

```lean
/-- **All the data of an exit estimate** (everything a lemma of this blueprint quantifies over, bundled): the interaction `I` is fixed;
`N`, the initial density `f_in` (`IsInitialDensity`), the ball radius `ρ_0` of the truncation, the parameters `A_0, A, M, C_s, λ_0, κ`, the horizon `T`,
a regularised kernel `K̃` (`ρ = r_*/2`), a Wiener measure `W`, the regularised process `Z_r` from the marks `ν = nuH(f_in^{⊗N}|_{B_{ρ_0}})`,
and the **conclusion of `prop_weights`** (`hY`, `hJ`): `Y_k(t) ≤ C_0^k` for `k ≤ N`, `t ≤ T`, and the flux bound. -/
structure ExitData (I : Interaction) where
  N : ℕ
  [hN : NeZero N]
  α : ℝ
  Mα : ℝ
  Λ : ℝ
  fIn : Phase → ℝ
  ρ0 : ℝ
  A0 : ℝ
  A : ℝ
  M : ℝ
  Cs : ℝ
  l0 : ℝ
  κ : ℝ
  C0 : ℝ
  CA : ℝ
  T : ℝ≥0
  Kt : Pos → Pos
  W : Measure C(ℝ≥0, Pos)
  Zr : ℝ≥0 → Samp (UH N) N → Config N
  hα : 0 < α
  hf : IsInitialDensity I.geom α Mα Λ fIn
  hl0 : 0 < l0
  h4l0 : 4 * l0 < α
  h2c : 2 * I.c * l0 ≤ 1
  hκ : 0 ≤ κ
  hCs : 0 ≤ Cs
  hT : (T : ℝ) * κ ≤ Real.log 2
  hC0 : 1 ≤ C0
  hCA : 0 ≤ CA
  hA : A0 < A
  hM : 1 ≤ M
  hK : RegKernel I (rStarE N I.ε / 2) Kt
  hW : IsWienerMeasure W
  hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ
    (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr
  hY : ∀ t : ℝ≥0, t ≤ T → ∀ (k : ℕ) (hk : 0 < k) (hkN : k ≤ N),
    Ynorm I N hk l0 κ t
      (muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr hkN t)
      ≤ ENNReal.ofReal (C0 ^ k)
  hJ : ∀ t : ℝ≥0, t ≤ T → ∀ (k : ℕ) (hk : 0 < k) (hlt : k < N) (i : Fin k),
    LpW I N hk l0 κ t (Jflux I N k i
      (muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr (Nat.succ_le_of_lt hlt) t))
      ≤ ENNReal.ofReal (CA * C0 ^ (k + 1))
```

Members of `ExitData` (in `namespace ExitData`, `D : ExitData I`): the law of the marks, the sampling measure, the stop, the survival weight, the first-`k` measure, the expectation, and the masses.

```lean
/-- The law of the marks. -/
noncomputable def ν : Measure (UH D.N) := nuH I D.N (Measure.pi fun _ : Fin D.N => initialMeasure D.fIn) D.ρ0

```

```lean
/-- The sampling measure `ν ⊗ W^{⊗N}`. -/
noncomputable def P : Measure (Samp (UH D.N) D.N) := Pr D.ν D.W

```

```lean
/-- The stop `ζ_1`. -/
noncomputable def z1 : Samp (UH D.N) D.N → ℝ≥0∞ := zeta1 I.ε D.A0 D.A D.M I.geom D.Zr

```

```lean
/-- The weight `e^{-A_t}` of survival of the clock. -/
noncomputable def surv (t : ℝ≥0) (p : Samp (UH D.N) D.N) : ℝ :=
  Real.exp (-Aint I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p)

```

```lean
/-- The measure `g_k(t) dz` of `HIERARCHY`. -/
noncomputable def mu {k : ℕ} (hk : k ≤ D.N) (t : ℝ≥0) : Measure (Fin k → Phase) :=
  muK I.ε D.A0 D.A D.M D.Cs I.geom D.ν D.W D.Zr hk t

```

```lean
open Classical in
/-- `E[1_{t<ζ} h(Z_t)]` for the full configuration (clock averaged out): `∫ 1_{t<ζ_1} e^{-A_t} h(Z_t) d(ν ⊗ W)`. -/
noncomputable def E (t : ℝ≥0) (h : Config D.N → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p, (if (t : ℝ≥0∞) < D.z1 p then ENNReal.ofReal (D.surv t p) * h (D.Zr t p) else 0) ∂D.P

```

```lean
open Classical in
/-- Weighted mass of the exits at the time `ζ_1 ≤ T` (`ζ_1 = 0` allowed, but not on the initial discard) whose frozen configuration satisfies `Ex`:
`∫ 1_{ζ_1 ≤ T, ¬Disc, Ex(Z_{ζ_1})} e^{-A_{ζ_1}} d(ν ⊗ W)`. This is `P(ζ ≤ T, the exit is of type Ex)` for the full stop `ζ = ζ_1 ∧ clock`. -/
noncomputable def exitMass (Ex : UH D.N → Config D.N → Prop) : ℝ≥0∞ :=
  ∫⁻ p, (if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧ Ex p.1 (D.Zr (D.z1 p).toNNReal p)
      then ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) else 0) ∂D.P

```

```lean
/-- Mass of the initial discard: `ν{Disc}` (here `ζ_1 = 0`). -/
noncomputable def discMass : ℝ≥0∞ := D.ν {u | Disc I.geom D.N D.A0 u.1}

```

```lean
/-- Mass of the clock ringing before `ζ_1 ∧ T`: `∫ (1 - e^{-A_T}) d(ν ⊗ W)`. -/
noncomputable def clockMass : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (1 - D.surv D.T p) ∂D.P

```

```lean
/-- `P(ζ ≤ T)` for the full stop, as a mass: `ν(univ) - μ^{(N)}_T(univ)`. -/
noncomputable def totalExit : ℝ≥0∞ := D.ν Set.univ - D.mu (le_refl D.N) D.T Set.univ

```

## 1. Reductions (group Q)

### Q1. `good_iff_not_bad`

```lean
/-- `Good` is the complement of the union of the four closed bad sets: so the first exit from `Good` is of (at least) one kind. -/
theorem good_iff_not_bad (ε : ℝ) (G : Geometry) (N : ℕ) (M A : ℝ) (B0 : Pos) (z : Config N) :
    Good ε G N M A B0 z ↔
      ¬ (BadR G N (rStarE N ε) z ∨ BadV G N M B0 z ∨ BadQ G N A z ∨ BadM G N z) := by sorry
```

*Proof.* Unfold `Good` (S): `rStarE < r_ij`, `|V_i| < M√L`, `Q_i < A`, matching; negate each clause (`not_forall`, `not_lt`): `r_ij ≤ r_*` is `BadR`, etc. ∎ (≈ 15 lines)

### Q2. `exit_decomposition`  (40-70 lines)

```lean
/-- **Decomposition of the exit mass** (paper L527-529 "all exits by time `T`"): `1 - 1_{T<ζ_1} e^{-A_T} = (1 - e^{-A_T}) + 1_{ζ_1 ≤ T} e^{-A_{ζ_1}}`
(the stopped integral), and at `ζ_1 ≤ T` finite the process is in the closed set `¬Good` (continuity and `good_isOpen`), i.e. in one of the four bad sets
(`good_iff_not_bad`); the initial discard is `ζ_1 = 0`. -/
theorem exit_decomposition :
    D.totalExit ≤ D.discMass + D.clockMass +
      (D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) + D.exitMass (fun u z => BadV I.geom D.N D.M u.2 z)
        + D.exitMass (fun _ z => BadQ I.geom D.N D.A z) + D.exitMass (fun _ z => BadM I.geom D.N z)) := by sorry
```

*Proof.* Pointwise in `p`: `1 - 1_{T<ζ_1}e^{-A_T} = (1 - e^{-A_T}) + 1_{ζ_1 ≤ T}e^{-A_T}` and `A_T = A_{ζ_1}` on `{ζ_1 ≤ T}` (`A` is stopped: `Aint` integrates `1_{u<ζ_1}c`). Integrate against `Pr ν W` (`lintegral_add`):
the first term is `clockMass`; `ν(univ) - μ_T^{(N)}(univ)` is that integral (`integral_survMeasure` with `k = N`: `survMeasure ν W ζ Z A T univ = ∫ 1_{T<ζ_1}e^{-A_T}`, `map_apply`).
Split `{ζ_1 ≤ T}` as `{Disc}` (there `ζ_1 = 0`, `A = 0`, weight `1`: `discMass`) and `{¬Disc, ζ_1 ≤ T}`; on the latter, `ζ_1 < ⊤` is attained by continuity of `Zr` and closedness of `¬Good` (`good_isOpen`, the infimum of a nonempty closed set of times is attained),
so `Z(ζ_1) ∈ ¬Good`, i.e. one of the four `Bad` (Q1), so the indicator is `≤` the sum of the four indicators. (`ENNReal` subtraction: both sides are finite since `ν` is finite.) ∎

### Q3. `clock_mass_eq`, `clock_pair_reduction`  (40-80 lines each)

```lean
/-- **Clock mass as a rate integral.** `1 - e^{-A_T} = ∫_0^T c_u 1_{u<ζ_1} e^{-A_u} du` (`A` absolutely continuous), and the integrand is `μ^{(N)}_u`-integrated
(`integral_survMeasure`, `clock_survival`). Here `c = min(W_N, C_* N² L)` as in `cW`. -/
theorem clock_mass_eq :
    D.clockMass = ∫⁻ u in Set.Icc (0 : ℝ) D.T, ∫⁻ z, ENNReal.ofReal (min (Wk I.geom D.N D.N D.Cs z) (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N))
      ∂(D.mu (le_refl D.N) u.toNNReal) := by sorry
```

*Proof.* `A_t = ∫_0^t 1_{u<ζ_1}c_u du` is absolutely continuous with derivative `1_{t<ζ_1}c_t`, so `1 - e^{-A_T} = ∫_0^T c_u1_{u<ζ_1}e^{-A_u}du` (`intervalIntegral.integral_eq_sub_of_hasDerivAt` for `e^{-A}`, or `∫ c e^{-A} = 1 - e^{-A_T}` by the chain rule for the
Lipschitz function `A`); Tonelli (`lintegral_lintegral_swap`; measurability of `(u,p) ↦ c_u(p)`, `KillRate.meas`); for each `u`, `∫ 1_{u<ζ_1}e^{-A_u}c_u(p)dPr` is the integral of `min(W_N, C_*N²L)` against `survMeasure … u` (`integral_survMeasure`, `cW` is a function of `Z_u`). ∎

```lean
/-- **Clock mass through the pair marginal.** `min(W_N, ·) ≤ W_N = C_* ∑_{i<j} U_ij 1_{r_ij ≤ R}`, and the marginal of the pair `(i,j)` of `μ^{(N)}_u` is, for
every `i ≠ j`, the same as the marginal of `(1,2)` *for the relabelled process in the frame centred at `i`* (relabelling, see `dual_relabel`; the integrand is
translation invariant). With `(N choose 2) ≤ N²/2` terms: `≤ (C_* N²/2) ∫_0^T ∫ U_12 1_{r_12 ≤ R} dμ^{(2)}_u du` *with `μ^{(2)}` replaced by the
expectation `E` of the relabelled version* (all pairs); in the statement we keep the sum over pairs to avoid the relabelling in the *statement*. -/
theorem clock_pair_reduction (hN2 : 2 ≤ D.N) :
    D.clockMass ≤ ∫⁻ u in Set.Icc (0 : ℝ) D.T, ∑ i : Fin D.N, ∑ j : Fin D.N,
      (if i < j then D.E u.toNNReal (fun z => ENNReal.ofReal (D.Cs *
          (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0))) else 0) := by sorry
```

*Proof.* `min(W_N, ·) ≤ W_N = C_*∑_{i<j}U_ij1_{r_ij ≤ R}` (definition `Wk`, `k = N`); `E` of a function of the pair `(i,j)` is the right quantity of `dual_relabel` for `ι = (i,j)`: that is why the statement keeps the double sum (so the relabelling is not hidden in the statement),
`E_eq_mu` for the `(1,2)` pair is the special case. ∎

### Q4. `mu_supported`, `E_eq_mu`  (40-60 lines each)

```lean
/-- **Support.** The measure `μ^{(k)}_t` is carried by `𝒜_k` (before `ζ_1` the whole configuration is `Good`, and `Q ≥ 0` so partial row sums are
`≤` full row sums). -/
theorem mu_supported {k : ℕ} (hk : k ≤ D.N) {t : ℝ≥0} (ht : t ≤ D.T) :
    D.mu hk t (Aset I.ε I.geom D.N D.A k)ᶜ = 0 := by sorry
```

*Proof.* For `p` with `t < ζ_1 p`, `Good` holds at time `t` (definition of `ζ_1` as an infimum): all pair distances `> r_*`, matching, and `Q_i < A` for all `N` labels; a partial row sum `N^{-1}∑_{j ≤ k}Q(r_ij) ≤ Q_i` as `Q ≥ 0`. So `Zk … t p ∈ Aset` for such `p`, and `muK … (Aset)ᶜ = ∫ 1_{t<ζ_1}e^{-A}1_{(Aset)ᶜ}(Zk) = 0`. ∎

```lean
/-- `E` for a function of the first `k` labels is the integral against `μ^{(k)}_t` (`integral_survMeasure`, `lintegral_map`). -/
theorem E_eq_mu {k : ℕ} (hk : k ≤ D.N) (t : ℝ≥0) {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ z, h z ∂(D.mu hk t) = D.E t (fun z => h (fun i => z (Fin.castLE hk i))) := by sorry
```

*Proof.* `lintegral_map` for `survMeasure` (`Z_t` is measurable: `Zr.adapted` and `filt_le`). ∎

### Q5. `dual_relabel`  (paper `eq:dual`, 100-150 lines)

```lean
/-- **`eq:dual` for any labels (the relabelling lemma, PLAN I6).** For distinct labels `ι(1), …, ι(k)` and `h ≥ 0` measurable and *translation invariant in the positions*
(all our events are: distances, `Q_i`, row sums, velocities in the primed variables),
`E[1_{t<ζ} h(Z_{ι(1)}, …, Z_{ι(k)})] ≤ C_0^{k/p} (∫_{𝒜_k} h^{p'} w_k^{-1/(p-1)})^{1/p'}`, with `p = 256`.
Proof: the datum `ν` is built from `μ_N = f^{⊗N}|_{ball}` symmetric; for `π` with `π(1) = ι(1)` the relabelled datum has the frame centred at `ι(1)`; it differs from the
frame centred at `1` by a translation of all positions (the same marks), under which `Good`, `ζ_1`, `A_t` and `h` are invariant (`frame_shift`); the relabelled
process is the process of the same blueprint for the relabelled data (symmetry of `W^{⊗N}`), so `hY` (hence `Y_k ≤ C_0^k`) and `dual_estimate` apply to it
with `ι(1)` as the first label. -/
theorem dual_relabel {k : ℕ} (hk : 0 < k) (ι : Fin k → Fin D.N) (hι : Function.Injective ι) {t : ℝ≥0} (ht : t ≤ D.T)
    {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) (hinv : ∀ a z, h (translate a z) = h z) :
    D.E t (fun z => h (fun l => z (ι l))) ≤ ENNReal.ofReal (D.C0 ^ k) ^ (1 / 256 : ℝ) *
      (∫⁻ z in Aset I.ε I.geom D.N D.A k, h z ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ) := by sorry
```

*Proof.* (1) *Case `ι = castLE`:* `E_eq_mu`, `dual_estimate` (HIERARCHY, applicable since `μ^{(k)}_t ≪ dz`: `muK_density`), `hY`, and `mu_supported` (restrict the integral to `𝒜_k`: `h^{p'}w_k^{-1/(p-1)}1_{𝒜_k}`; the factor
`Y_k^{1/p} ≤ (C_0^k)^{1/p}`). (2) *General injective `ι`:* choose `π ∈ Perm(Fin N)` with `π(0) = ι(0)` and `π(l) = ι(l)` for `l < k` (extend the injection to a permutation). The process `Z^π_t := Z_t∘π` is the regularised process (D11,
uniqueness) started from the datum `θ(z_0∘π, Y, B_0)∘π⁻¹` for the noise `w∘π`: this datum is `θ^{(ι(0))}(z_0, Y, B_0)`, the frame centred at label `ι(0)`; its law is `ν` again since `μ_N = f_in^{⊗N}|_{ball}` is symmetric and `W^{⊗N}` is permutation invariant
(a cousin of `nuH_exchangeable`, which only covers permutations fixing label 1: the proof is the same computation with `θ^{(i)}` in place of `θ`). `Good`, `Disc` are permutation invariant, and `Good` ,`Disc`, `A_t`, `ζ_1` are invariant under the common
translation `x ↦ x + a(p)` of positions (`rd`, `Qi`, `Wk` use differences) so `ζ_1`, `A_t` agree for `Z^π` and `Z`; `frame_shift` gives `Z^{π}_t = translate(a(p))(Z_t)∘π` hence `h(Z_t∘ι) = h(Z^π_t∘id_k)` by `hinv`. Apply (1) to the data `π_*(ν)`, which is `ν`:
the `hY` hypothesis of `D` is for the first `k` labels of `Z` and holds for `Z^π` since the law is the same. (On the torus `θ = id` and `Z^π = Z∘π` exactly.) ∎  *Degenerate:* `k = 1` is the `i`-origin statement; `ι` not injective is false (not used).
**Paper difference:** the paper takes this for granted ("take `i` as origin").

### Q6. `dual_free_bound`  (60-90 lines)

```lean
/-- **Removing the potential from the dual weight.** `w_k^{-1/(p-1)} = Ω^{-1/(p-1)} e^{-λH_k/(p-1)}`, `λ ∈ [λ_0/2, λ_0]` (`0 ≤ t ≤ T`, `κT ≤ log 2`), and
`-λH_k ≤ -λ∑|v_i|² + λ B` on a set where `-(2/N)∑_{i<j} g ≤ B`. Hence for `h` vanishing off such a set `S ⊆ 𝒜_k`:
`E[1_{t<ζ} h(Z∘ι)] ≤ C_0^{k/p} e^{λ_0 B/p} (∫ h^{p'} freeW)^{1/p'}`, with `freeW` a Gaussian in the velocities. -/
theorem dual_free_bound {k : ℕ} (hk : 0 < k) (ι : Fin k → Fin D.N) (hι : Function.Injective ι) {t : ℝ≥0} (ht : t ≤ D.T)
    {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) (hinv : ∀ a z, h (translate a z) = h z)
    (S : Set (Fin k → Phase)) (hS : S ⊆ Aset I.ε I.geom D.N D.A k) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ S, -(2 / (D.N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ B)
    (hS0 : ∀ z, z ∉ S → h z = 0) :
    D.E t (fun z => h (fun l => z (ι l))) ≤ ENNReal.ofReal (D.C0 ^ k) ^ (1 / 256 : ℝ) *
      ENNReal.ofReal (Real.exp (D.l0 * B / 256)) *
      (∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) ^ (255 / 256 : ℝ) := by sorry
```

*Proof.* From `dual_relabel` with the integrand `h^{p'}w_k^{-1/(p-1)}1_{𝒜_k} ≤ h^{p'}1_S w_k^{-1/(p-1)}`. Now `w_k^{-1/(p-1)} = Ω^{-1/(p-1)}e^{-λH_k/(p-1)}`, `H_k = ∑|v_i|² + (2/N)∑_{i<j}g ≥ ∑|v_i|² - B` on `S`; and `λ ∈ [λ_0/2, λ_0]`
(`0 ≤ t ≤ T`, `κT ≤ log 2`, `hκ`): `e^{-λH/(p-1)} ≤ e^{-(λ_0/2)∑|v|²/(p-1)}e^{λ_0B/(p-1)}` for the first factor, with `B ≥ 0`. So `w_k^{-1/(p-1)} ≤ freeW · e^{λ_0B/255}`; raise to `1/p'= 255/256`: `e^{λ_0B/256}`. ∎
(`freeW` is exactly `Ω^{-1/255}e^{-(λ_0/2)∑|v|²/255}`.) Degenerate: `B < 0` is excluded since `B ≥ 0` is needed for `e^{λ B/(p-1)} ≤ e^{λ_0B/(p-1)}`; `S = ∅` gives `h = 0` and the left side is `0`.

## 2. The potential on the sets of the dual bound (group P)

### P1. `g_lower_bound`  (40-70 lines)

```lean
/-- **Lower bound of `g`** (`g_whole`, `g_singular`, `g_periodic`, compactness of the cell): `g(x) ≥ -c/rd(x) - C_g` off the periods (for `ε = 1` even
`g ≥ -C_g`). -/
theorem g_lower_bound : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x : Pos, x ∉ I.geom.periods →
    -(I.c / Metric.infDist x I.geom.periods) - Cg ≤ I.g x ∧ (I.ε = 1 → -Cg ≤ I.g x) := by sorry
```

*Proof.* `ℝ³`: `g = εc/|x|` (`g_whole`), `≥ -c/|x|` (and `≥ 0` for `ε = 1`), `C_g = 0`. Torus: `g` periodic and smooth off the lattice (`g_smooth`, `g_periodic`); near `0`, `g = εc/|x| + h(x)` with `h` smooth on `B_r` (`g_singular`): `|h| ≤ C` on `B_{r/2}` and `g` is continuous on the compact `{x ∈ cell : infDist(x, periods) ≥ r/2}`, so bounded; `infDist(x,periods)` is the distance to the nearest lattice point, and the lattice translate of `x` into the cell
preserves it. For `ε = 1`: `εc/|x| ≥ 0`, so `g ≥ -C_g`. ∎

**Correction (orchestrator, counterexample by dot W2).** `potential_on_Aset` has the hypothesis `2 ≤ N`: for `N = 1`, `L = 0`, `r_* = 0`, the set `𝒜_2` contains pairs at any distance.

### P2. `potential_on_Aset`, `potential_separated`  (30-50 lines each)

```lean
/-- **Potential on `𝒜_k`.** On `𝒜_k` (all `r_ij > r_*`, with `r_* = (NL)^{-1}` for `ε = -1`): `-(2/N)∑_{i<j} g ≤ k²(cL + C_g/N)` for `ε = -1`
and `≤ k² C_g/N` for `ε = 1`. -/
theorem potential_on_Aset : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (A : ℝ) (k : ℕ) (z : Fin k → Phase),
    z ∈ Aset I.ε I.geom N A k →
      -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤
        (k : ℝ) ^ 2 * ((if I.ε = 1 then 0 else I.c * Lg N) + Cg / N) := by sorry
```

*Proof.* `-(2/N)g((x_i - x_j)) ≤ (2/N)(c/r_ij + C_g)` (P1; `ε = 1`: `≤ 2C_g/N`), `r_ij > r_*` on `𝒜_k`, so `1/(N r_ij) < L` (`r_* = (NL)^{-1}`, `ε = -1`); at most `k²/2` pairs with `i < j`. Total `≤ (k²/2)(2cL + 2C_g/N) = k²(cL + C_g/N)`. ∎

```lean
/-- **Potential on `R`-separated points.** If all `r_ij > R` then `-(2/N)∑_{i<j} g ≤ k²(c/(N R) + C_g/N)` (`≤ o(1)` for `k ≤ log N + 2`, `R = N^{-13/20}`). -/
theorem potential_separated : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (N : ℕ) [NeZero N] (k : ℕ) (z : Fin k → Phase),
    (∀ i j, i ≠ j → Rr N < rd I.geom (z i).1 (z j).1) →
      -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤
        (k : ℝ) ^ 2 * (I.c / (N * Rr N) + Cg / N) := by sorry
```

*Proof.* Same with `r_ij > R`: `1/(N r_ij) < 1/(NR) = N^{-7/20}`. ∎

## 3. The initial events (group I)

### I1. `initial_discard`  (paper `eq:iid`, L350-354; 60-100 lines)

```lean
/-- **`eq:iid` and the initial discard** (paper L350-354, L545-560 of `eq:initial`-type bounds): there is `A_0` (depending on `α, M_α, Λ`) such that
`ν{Disc} ≤ C N^{-1/4}`. (a) `Q_i ≥ A_0`: Chernoff for the row sum of `N-1` i.i.d. copies with `Q ≤ N^{3/4}` (`e^u ≤ 1+(e-1)u`, `∫Q(|x-y|)ρ ≲ 1` by Hölder,
`ρ(x) = ∫f dv ≤ C`): `≤ N exp(1-(A_0-C)N^{1/4}) ≲ N^{-10}`. (b) a pair at distance `≤ D²`: `N² C D⁶ ‖ρ‖²_{L²} = O(N^{-1/4})`. -/
theorem initial_discard (α Mα Λ : ℝ) (hα : 0 < α) : ∃ A0m C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ →
    A0m ≤ D.A0 → N0 ≤ D.N → D.discMass ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 4 : ℝ))) := by sorry
```

*Proof.* `ν(Disc) ≤ μ_N(Disc)` (`θ` preserves pair distances, `nuH` is a mass-`≤ 1` push-forward of a restriction). Positions of the i.i.d. points have density `ρ(x) = ∫f dv ≤ ‖ρ‖_∞ ≤ C(Λ, M_α)` (`f ≤ Λ`, `∫e^{α|v|²}f ≤ M_α` gives `∫_{|v|>R}f ≤ M_αe^{-αR²}`, so `ρ ≤ Λ|B_R| + M_αe^{-αR²}`), and `ρ ∈ L¹ ∩ L^∞`, so
`ρ ∈ L²`. (a) *Pairs at distance `≤ D²`:* `P(r_{12} ≤ D²) = ∫∫1_{r ≤ D²}ρρ ≤ ‖ρ‖_∞|B_{D²}| = C D⁶`; union over `N²/2` pairs: `C N²D⁶ = C N^{2-9/4} = C N^{-1/4}`. (b) *`Q_i ≥ A_0`:* given `x_i`, `Q_i = N^{-1}Q(0) + N^{-1}∑_{j ≠ i}Q(r_ij)` with
`Q(0)/N = N^{-1/4}`, the `Q(r_ij)` i.i.d. given `x_i`, `0 ≤ Q(r_ij)/N ≤ D^{-2}/N = N^{-1/4}`, mean `m := ∫Q(|x-y|)ρ(y)dy ≤ C(Λ, M_α)` (split `|x-y| ≤ 1`: `∫r^{-2}1_{r ≤ 1}dy ≤ C`, times `‖ρ‖_∞`; `|x-y| > 1`: `Q ≤ 1`, `∫ρ = 1`; torus: distance mod lattice, same).
Chernoff with `e^u ≤ 1 + (e-1)u` for `u ∈ [0,1]` (`u = N^{1/4}Q(r)/N·`): `E e^{N^{1/4}Q_i} ≤ e^{N^{1/4}N^{-1/4}}e^{(e-1)N^{1/4}m}`, so `P(Q_i ≥ A_0) ≤ exp(1 - (A_0 - (e-1)m)N^{1/4})` hmm precisely `≤ exp(1 + (e-1)mN^{1/4} - A_0N^{1/4})`; for `A_0 ≥ A_{0,m} := (e-1)C + 11` this is `≤ e^{1-11N^{1/4}} ≤ N^{-12}` for `N ≥ N_0`. Union over `N` labels. Total `≤ C N^{-1/4}`. ∎
*Degenerate:* `N ≥ 3`; the constant `A_{0,m}` depends on `(α, M_α, Λ, I)` only (sup over `t` of the i.i.d. law is not needed here, only `t = 0`).

### I2. `initial_speed`  (30-50 lines)

```lean
/-- **Initial speeds** (`eq:initial`): `P(|V_i| ≥ M√L) ≤ M_α e^{-αM²L} = M_α N^{-αM²}`; union over `N` labels: `≤ N^{-10}` for `αM² ≥ 11`. -/
theorem initial_speed (α Mα Λ : ℝ) (hα : 0 < α) : ∃ M1 C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ →
    M1 ≤ D.M → N0 ≤ D.N → D.ν {u | BadV I.geom D.N D.M u.2 u.1} ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(10 : ℝ))) := by sorry
```

*Proof.* `BadV` for the transformed datum: `‖v_i' - B_{0,eff}‖ = |V_i|` (whole space: `v' = v + B_0`, `B_{0,eff} = B_0`; torus: `θ = id`, `B_{0,eff} = 0`). `P(|V_i| ≥ s) ≤ e^{-αs²}∫e^{α|v|²}f ≤ M_αe^{-αs²}` (Markov, `s = M√L`, `e^{-αM²L} = N^{-αM²}`); union over `N` labels `≤ M_αN^{1-αM²} ≤ M_αN^{-10}` iff `αM² ≥ 11`; `M_1 = √(11/α)`. ∎

### I3. `initial_matching`  (30-50 lines)

```lean
/-- **Initial matching** (paper "At zero use independence"): `P(∃ i, j ≠ j': r_ij, r_ij' ≤ R) ≤ N³ (C R³)² = C N³ R⁶` (bounded position density `ρ ≤ C`). -/
theorem initial_matching (α Mα Λ : ℝ) (hα : 0 < α) : ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ →
    N0 ≤ D.N → D.ν {u | BadM I.geom D.N u.1} ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ 3 * Rr D.N ^ 6) := by sorry
```

*Proof.* `P(r_ij ≤ R, r_ij' ≤ R) = ∫ρ(x_i)[∫_{r ≤ R}ρ]²≤ ‖ρ‖_∞²|B_R|² = CR⁶` by independence of the three points, `≤ N³` triples. ( `N³R⁶ = N^{3 - 39/10}`.) ∎

**Correction to the proofs of I1 and I3 (orchestrator).** `IsInitialDensity` has only the *global* moment `∫∫e^{α|v|²}f ≤ M_α`, so the position density `ρ` need not be bounded. It is in every `L^p`, `p < ∞`, with a norm bounded by `(α, M_α, Λ, p)`
(Hölder in `v`: `ρ(x)^p ≤ C_{p,α}∫f(x,v)^p e^{α|v|²}dv ≤ C_{p,α}Λ^{p-1}∫e^{α|v|²}f(x,v)dv`). The statements are true with this:
pairs `∫ρ(ρ∗1_{B_r}) ≤ ‖ρ‖_2²|B_r|`; mean of `Q`: Hölder with `r^{-2}1_{r ≤ 1} ∈ L^{5/4}`, `ρ ∈ L^5`; triples `∫ρ(ρ∗1_{B_R})² ≤ ‖ρ‖_3‖ρ∗1_{B_R}‖_3² ≤ ‖ρ‖_3³|B_R|²` (Hölder and Young).

## 4. Pathwise and combinatorial lemmas (group M)

### M1. `Qf_move`  (20-30 lines)

```lean
/-- `Q(r') ≥ Q(r)/4` when `|r - r'| ≤ R/5`, for `N` large (`(r ∨ D)/(r' ∨ D) ≤ 1 + R/(5D)`, and `R/D = N^{-11/40} → 0`). -/
theorem Qf_move : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → |r - r'| ≤ Rr N / 5 → Qf N r ≤ 4 * Qf N r' := by sorry
```

*Proof.* `(r ∨ D)/(r' ∨ D) ≤ 1 + |r - r'|/(r' ∨ D) ≤ 1 + R/(5D) = 1 + N^{-11/40}/5 ≤ 2` for `N ≥ N_0`; so `Q(r') = (r'∨D)^{-2} ≥ (r∨D)^{-2}/4`. ∎ (`R/D = N^{-13/20+3/8} = N^{-11/40}`.)

### M2. `rd_move`, `exitQ_mesh`, `exitM_mesh`  (pathwise; 40-70 lines each)

```lean
/-- **Distances move slowly before `ζ_1`.** For `s ≤ t ≤ ζ_1`: `|r_ij(t) - r_ij(s)| ≤ 2 (t - s) M √L` (`|V_i - V_j| < 2M√L` before `ζ_1`, by continuity also at `ζ_1`;
`rd` is 1-Lipschitz, being an `infDist`; the velocity difference is the same in primed and original variables). -/
theorem rd_move : ∀ᵐ p ∂D.P, ∀ s t : ℝ≥0, s ≤ t → (t : ℝ≥0∞) ≤ D.z1 p → ∀ i j : Fin D.N,
    |rd I.geom (D.Zr t p i).1 (D.Zr t p j).1 - rd I.geom (D.Zr s p i).1 (D.Zr s p j).1| ≤
      2 * ((t : ℝ) - s) * D.M * Real.sqrt (Lg D.N) := by sorry
```

*Proof.* A.e. `p`: `Zr` continuous and `position` equation of `IsRegProcess`; for `s ≤ t ≤ ζ_1`, `Z_t,i - Z_s,i` position increments `∫_s^t v_i'` and the difference `(x_i-x_j)(t) - (x_i-x_j)(s) = ∫_s^t(v_i' - v_j') = ∫_s^t(V_i - V_j)`, `|V_i - V_j| < 2M√L` for `u < ζ_1` (`Good`) and at `u = ζ_1` by continuity (it is a measure-zero endpoint of an integral anyway). `rd = infDist(·,periods)` is 1-Lipschitz (`Metric.lipschitz_infDist_pt`, confirm the name). ∎

```lean
/-- **Closing the exit at a preceding mesh point (`Q`).** With step `δ = R/(10 M √L)`: if `ζ_1 ∈ (0,T]` and `Q_i ≥ A` at `ζ_1`, there is a mesh point `mδ < ζ_1`,
`m ≤ T/δ`, with `Q_i(mδ) ≥ A/4` (`rd_move`, `Qf_move`; distances change by `≤ R/5`). -/
theorem exitQ_mesh (hN : Classical.choose (Qf_move) ≤ D.N) : ∀ᵐ p ∂D.P, 0 < D.z1 p → D.z1 p ≤ D.T →
    BadQ I.geom D.N D.A (D.Zr (D.z1 p).toNNReal p) →
      ∃ m : ℕ, (m : ℝ) ≤ D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N))) ∧
        ((((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
        ∃ i, D.A / 4 ≤ Qi I.geom D.N (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p) i := by sorry
```

*Proof.* `ζ_1 ∈ (0,T]` with `Q_i(Z_{ζ_1}) ≥ A`. Let `δ = R/(10M√L)` and `m` with `mδ < ζ_1 ≤ (m+1)δ` (the unique `m = ⌈ζ_1/δ⌉ - 1 ≥ 0` as `ζ_1 > 0`; `m ≤ T/δ`). By `rd_move`, `|r_ij(ζ_1) - r_ij(mδ)| ≤ 2δM√L = R/5`; `Qf_move` gives `Q(r_ij(mδ)) ≥ Q(r_ij(ζ_1))/4` for each `j`, hence
`Q_i(mδ) ≥ A/4`. (The paper: "the sum is at least `A/4`".) ∎

```lean
/-- **Closing the exit at a preceding mesh point (matching).** Same mesh: if two neighbours of `i` are within `R` at `ζ_1`, then at the preceding mesh point
`r_ij, r_ij' ≤ R + R/5 ≤ 2R`. -/
theorem exitM_mesh : ∀ᵐ p ∂D.P, 0 < D.z1 p → D.z1 p ≤ D.T → BadM I.geom D.N (D.Zr (D.z1 p).toNNReal p) →
    ∃ m : ℕ, (m : ℝ) ≤ D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N))) ∧
      ((((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
      ∃ i j j' : Fin D.N, j ≠ i ∧ j' ≠ i ∧ j ≠ j' ∧
        rd I.geom (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p i).1
          (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p j).1 ≤ 2 * Rr D.N ∧
        rd I.geom (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p i).1
          (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p j').1 ≤ 2 * Rr D.N := by sorry
```

*Proof.* Same mesh: `r_ij(mδ) ≤ r_ij(ζ_1) + R/5 ≤ R + R/5 ≤ 2R`. ∎

### M3. `noise_event`, `exitV_mesh`  (60-100 lines in total)

```lean
/-- **The noise event** (velocity mesh `h = N^{-3}`): all noise increments from the left end of every mesh interval are `< r_0 := 1/(2√σ)`-small, except with probability
`≤ C N^{-10}`. (`wiener_osc_tail_uniform` with `h = N^{-3}`, `r = r_0`: `C e^{-r_0² N³/C}`; union over `N` labels and `T N³` intervals.) -/
theorem noise_event : ∃ C : ℝ, ∀ T0 : ℝ≥0, ∃ N0 : ℕ, ∀ D : ExitData I, D.T ≤ T0 → N0 ≤ D.N →
    D.P {p | ∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
      1 / Real.sqrt (2 * I.σ) ≤ VPFPChaos.oscSup (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal)
        (((D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (p.2 i)} ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(10 : ℝ))) := by sorry
```

*Proof.* For fixed `i, m`: the noise `w_i` is a Brownian motion under `W` (`IsWienerMeasure`), and `p.2 i` has law `W` under `Pr ν W` (`Measure.pi`, `measurePreserving_eval`); `wiener_osc_tail_uniform` (`Infra/Wiener/MaxBound`, confirmed): `W{r ≤ oscSup a h} ≤ C e^{-r²/(Ch)}` with `h = N^{-3}`, `r = 1/√(2σ)`: `C e^{-N³/(2σC)}`.
Union over `N` labels and `≤ T N³ + 1` mesh points: `≤ C N·TN³ e^{-cN³} ≤ C N^{-10}` (`N ≥ N_0(T_0)`). ∎

```lean
/-- **Closing the exit at a preceding mesh point (speed).** Mesh `δ = N^{-3}`. Outside the noise event, the force is `≤ C(NL)²` before `ζ_1` and the noise increment
`< 1`, so a speed `|V_i| ≥ M√L` at `ζ_1` forces `|V'_i - B_0| ≥ M√L - 3` at the preceding mesh point: stated for the primed velocity `|V'_i| ≥ M√L - 4` (`|B_0| ≤ 1`). -/
theorem exitV_mesh : ∃ N0 : ℕ, ∀ T0 : ℝ≥0, ∀ D : ExitData I, D.T ≤ T0 → N0 ≤ D.N →
    ∀ᵐ p ∂D.P, ¬ (∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
      1 / Real.sqrt (2 * I.σ) ≤ VPFPChaos.oscSup (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal)
        (((D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (p.2 i)) →
      0 < D.z1 p → D.z1 p ≤ D.T → BadV I.geom D.N D.M p.1.2 (D.Zr (D.z1 p).toNNReal p) →
      ∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
        ((((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
        D.M * Real.sqrt (Lg D.N) - 4 ≤ ‖(D.Zr (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) p i).2‖ := by sorry
```

*Proof.* On the complement of the noise event, for `ζ_1 ∈ (0,T]` with `|V_i - 0| ≥ M√L` at `ζ_1` (original velocity `V = V' - B_0eff`): `mδ < ζ_1 ≤ (m+1)δ`, `δ = N^{-3}`; for `s ∈ [mδ, ζ_1]`: `V'_i(s) - V'_i(mδ) = ∫_{mδ}^s F_i + √(2σ)(w_i(s) - w_i(mδ))`; `|F_i| ≤ c r_*^{-2}·1 = c(NL)²` before `ζ_1` (`Good ⇒ r > r_*`, `|K| ≤ c/r²` and `Kt = K`; torus: `|K|` bounded by `c/r² + C`) so the drift part is `≤ c(NL)²N^{-3} → 0`, and the noise part `≤ √(2σ)·oscSup ≤ 1`: total `≤ 2`. Hence `|V'_i(mδ)| ≥ M√L - 2 - |B_0| ≥ M√L - 3`; we state `-4` for room (`N` large absorbs the drift). ∎

### M4. `ordered_sum_lower`  (40-70 lines; pure combinatorics, independent)

```lean
/-- **Greedy ordered choices** (the combinatorial step of the `Q`-exit, paper L535-541): if `q ≥ 0`, `∑ q ≥ η`, and after any prefix of fewer than `l` choices the excluded
set `E(prefix)` has `q`-mass `≤ η`, then the sum over admissible ordered `l`-tuples of `∏ q(j_s)` is `≥ (∑ q - η)^l`. Induction on `l` (peel the first choice). -/
theorem ordered_sum_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (hq : ∀ j, 0 ≤ q j) (l : ℕ) (E : List ι → Finset ι)
    (η : ℝ) (hη : η ≤ ∑ j, q j) (hE : ∀ pre : List ι, pre.length < l → ∑ j ∈ E pre, q j ≤ η) :
    (∑ j, q j - η) ^ l ≤ ∑ tup : Fin l → ι, (if ∀ s : Fin l, tup s ∉ E ((List.ofFn tup).take s) then ∏ s, q (tup s) else 0) := by sorry
```

*Proof.* Induction on `l`, peeling the **first** coordinate: `∑_{tup}(valid)∏q = ∑_{j ∉ E([])} q_j ∑_{tup'}(valid after prefix [j])∏q`, where the valid tuples of length `l` starting with `j` correspond to valid tuples of length `l - 1` for the exclusion function `E' pre := E(j :: pre)`. Induction hypothesis (the statement for `l-1` and `E'`, which has the same `η`-bound for prefixes of length `< l-1`)
and `∑_{j ∉ E([])}q_j ≥ ∑q - η ≥ 0`. `(a - η)^l = (a-η)(a-η)^{l-1}`. (`Fin.consEquiv`/`Fin.cons`, `Finset.sum_comm`, `List.ofFn_succ`: the prefix `take s` of `Fin.cons j tup'` is `j :: take (s-1) tup'`.) ∎

## 5. The exit estimates (group X)

### X1. `exit_V`  (paper L546-553; 80-120 lines)

```lean
/-- **Velocity exit** (paper L546-553). For `M ≥ M_1` (depending on `λ_0` only, through `c_1 = λ_0/(2(p-1))`): the mass of the exits by speed is `≤ C N^{-5}`.
At zero: `initial_speed`. At positive times: outside `noise_event`, `exitV_mesh` gives a label `i` and a mesh point `m ≤ T N³` with `|V'_i| ≥ M√L - 4` and `mδ < ζ_1`;
`dual_free_bound` with `k = 1`, `h = 1_{|v| ≥ M√L - 4}`, `∫ h^{p'}freeW = ∫ω^{-1/(p-1)}dx ∫_{|v| ≥ s}e^{-λ_0|v|²/(2·255)}dv ≲ e^{-c_1 s²}`, `s²≥ M²L/2`: `C N^{-c_1M²/2}` per label and mesh
point, times `N · T N³`: `≤ C N^{4 - c_1 M²/2} ≤ C N^{-5}` for `M² ≥ 18/c_1`. (Translation invariance of `h`: the event only uses velocities, and the frame is irrelevant by `dual_relabel`.) -/
theorem exit_V (l0 C0 : ℝ) (α Mα Λ : ℝ) (hα : 0 < α) : ∃ M1 : ℝ, ∀ M : ℝ, M1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun u z => BadV I.geom D.N D.M u.2 z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ))) := by sorry
```

*Proof.* Decompose the exit event: at `ζ_1 = 0` it is `initial_speed`; at `ζ_1 ∈ (0,T]` (and outside `noise_event`, mass `≤ CN^{-10}`) `exitV_mesh` gives `(m,i)`, `m ≤ TN³`, `mδ < ζ_1`, `|V'_i(mδ)| ≥ M√L - 4`. Since `A` is nondecreasing (`KillRate.nonneg`), `e^{-A_{ζ_1}} ≤ e^{-A_{mδ}}` and `mδ < ζ_1`, so the mass of these exits is `≤ ∑_{m ≤ TN³}∑_iE[1_{mδ<ζ_1}e^{-A_{mδ}}h_s(Z_{mδ,i})] = ∑_{m,i}E(mδ, h_s∘ι_i)` with `h_s(z) = 1_{|v| ≥ s}`, `s = M√L - 4`. `dual_free_bound` with `k = 1`, `ι = (i)`, `S = 𝒜_1`, `B = 0` (`k = 1`: no pairs), `h(z) = 1_{|v| ≥ s}`, `s = M√L - 4`, translation invariant ✓:
`E ≤ C_0^{1/p}(∫ω^{-1/255}dx·∫_{|v| ≥ s}e^{-(λ_0/2)|v|²/255}dv)^{255/256} ≤ C e^{-c_1s²}`, `c_1 = λ_0/(2·256)`-type (any `c_1 < λ_0/(2·255)·(255/256)`); `s² ≥ M²L/2` for `N` large, so `≤ C N^{-c_1M²/2}`. Sum over `N·(TN³+1)` pairs `(i,m)`: `≤ C(T+1)N^{4-c_1M²/2} ≤ N^{-5}` for `M² ≥ 18/c_1`; `M_1` also `≥ √(11/α)` and `≥ 1`. Torus: `∫ω^{-1/255}`, lattice sum not needed for `k = 1` (the weight has `ω(x_1)` already, `h` independent of positions). ∎

### X2. `exit_Q`  (paper L531-543; 120-200 lines; the longest)

```lean
/-- **`Q`-exit** (paper L531-543). There is `A_1` depending only on `(l0, C0)` (not on `M`, `T`, `A_0`, `κ`, `C_s`) such that for `A ≥ A_1` the mass of the `Q`-exits is `≤ C_M N^{-5}`.
Proof: `exitQ_mesh`; keep terms `r_ij ≤ 1` (lose `≤ 1` since `Q ≤ 1` beyond); choose `l = ⌈L⌉` ordered neighbours (`ordered_sum_lower` with `q_j = Q(r_ij)1_{R<r_ij ≤ 1}/N`,
`E` = `{i, partner of i, earlier choices, their partners}`, each excluded point has `q ≤ D^{-2}/N = N^{-1/4}`, so `η = (2l+2)N^{-1/4}`; `∑ q ≥ A/4 - 1 - (partners) `): so `(A/8)^l ≤ ∑_{tuples} ∏ Q/N`
on the event. Markov, then `dual_free_bound` with `k = l + 1`, all `l+1` points mutually `> R` apart (neighbours `> R` from `i` by matching, from each other by the exclusion of partners),
`potential_separated`: `B ≤ (l+1)² (c/(NR) + C_g/N) = o(1)`; `h = ∏_s Q(r_{i j_s})1_{R<r ≤ 1}` with `i` as origin, `‖Q1_{r ≤ 1}‖_{L^{p'}} ≲ 1` (`2p' < 3`), the normalisation `N^{-l}` against `N^l` choices.
`E[∑ ∏ Q/N] ≤ C_1^{l+1}` with `C_1` independent of `A, M`; hence `P ≤ (8 C_1/A)^l C_1 ≤ N^{-7}` for `A ≥ 8C_1e^8`; union over `N` labels and `T/δ = 10 T M √L/R` mesh points. -/
theorem exit_Q (l0 C0 : ℝ) : ∃ A1 : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → A1 ≤ D.A → N0 ≤ D.N →
      D.exitMass (fun _ z => BadQ I.geom D.N D.A z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ))) := by sorry
```

*Proof.* (0) *No exit at zero:* `¬Disc ⇒ Q_i < A_0 < A`. (1) *Mesh:* `exitQ_mesh`: `∃ i, m ≤ T/δ`, `δ = R/(10M√L)`, `mδ < ζ_1`, `Q_i(mδ) ≥ A/4`; `e^{-A_{ζ_1}} ≤ e^{-A_{mδ}}`, so the mass is `≤ ∑_i∑_m P_{mδ}(Q_i ≥ A/4)` where `P_t(F) := E[1_{t<ζ_1}e^{-A_t}1_F]`.
(2) *Greedy choices:* at `mδ < ζ_1` the configuration is `Good`: for `i`, `q_j := Q(r_ij)1_{R<r_ij≤1}1_{j ∉ \{i, \text{partner}(i)\}}/N`: terms with `r_ij > 1` contribute `≤ 1` in total (`Q ≤ 1`: `N^{-1}·N`), the terms `j = i` and the partner (unique `j` with `r_ij ≤ R`, matching) contribute `≤ 2D^{-2}/N = 2N^{-1/4}`, and the others have `r_ij > R`.
So `∑q ≥ A/4 - 1 - 2N^{-1/4} ≥ A/4 - 2`. With `l := ⌈L⌉` and `E(pre) := \{i\} ∪ \{\text{partner}(i)\} ∪ pre ∪ \text{partners}(pre)`: each excluded point has `q ≤ N^{-1/4}` (as `Q ≤ D^{-2} = N^{3/4}`), `|E(pre)| ≤ 2l+2`, so `η = (2l+2)N^{-1/4} = o(1)`.
`ordered_sum_lower`: `Σ_{tuples} ∏_s Q(r_{ij_s})/N ≥ (A/4 - 2 - η)^l ≥ (A/8)^l` for `A ≥ 16`, `N ≥ N_0`. Each admissible tuple has `i, j_1..j_l` pairwise `> R` apart: `r_{ij_s} > R` (matching), `r_{j_sj_{s'}} > R` (else `j_{s'}` is the partner of `j_s`, excluded).
(3) *Markov and dual:* `P_{mδ}(Q_i ≥ A/4) ≤ (A/8)^{-l}E_{mδ}[Σ_{tuples} ∏ Q(r_{ij_s})/N·1_{\text{separated}}]` and the sum over ordered `l`-tuples of distinct labels `≠ i` has `≤ N^l` terms; with `ι = (i, j_1..j_l)` and `h(z) = ∏_{s=1}^lQ(r_{1,s+1})1_{R<r_{1,s+1}≤1}1_{\text{pairwise} > R}` (translation invariant), `S = \{\text{all pairs} > R\} ∩ 𝒜_{l+1}`, `B = (l+1)²(c/(NR) + C_g/N) = o(1)` (`potential_separated`; `(l+1)² ≲ L²` against `N^{7/20}`), `dual_free_bound`:
`E_{mδ}[h(Z∘ι)] ≤ C_0^{(l+1)/p}e^{λ_0B/256}(∫h^{p'}freeW)^{1/p'}`; `∫h^{p'}freeW = ∫ω(x_i)^{-1/255}dx_i(∫_{r ≤ 1}Q(r)^{p'}dy)^l(\int e^{-(λ_0/2)|v|²/255}dv)^{l+1}`, with `∫_{r ≤ 1}Q^{p'}dy ≤ ∫_{r ≤ 1}r^{-2p'}dy + (D^{-2p'}|B_D|)`, finite as `2p' < 3`, `≤ C_Q` independent of `N`;
(on the torus `C_τ` from the lattice sum of the audit (b) per point). So `E[∏…] ≤ C_1^{l+1}` with `C_1` depending on `λ_0, C_0, c, I` only. The factor `N^{-l}·N^l` cancels exactly: `E_{mδ}[Σ_{tuples}∏Q/N·1] = N^{-l}Σ_{tuples}E[…] ≤ N^{-l}N^lC_1^{l+1}`. Hence
`P_{mδ}(Q_i ≥ A/4) ≤ C_1(8C_1/A)^l`. (4) *Sum:* `l = ⌈L⌉ ≥ log N`; `A ≥ A_1 := 8C_1e^8` gives `(8C_1/A)^l ≤ e^{-8L} = N^{-8}`; union over `N` labels and `T_0/δ + 1 = 10T_0M√L/R + 1 ≤ C_MN^{13/20}\sqrt L` mesh points: `≤ C_M N^{1+13/20-8}√L ≤ C N^{-5}`. ∎
*Degenerate:* `A_1` does not depend on `M, T, A_0, κ, C_s`; `M` enters only through the mesh count (so `C = C(M,T_0)`); `A_0 < A` is automatic for `A_1 ≥ A_0`: **we need `A_1 ≥ A_{0,m}` too** (the discard constant), which is why `exit_total` takes `A_1` after `A_{0,m}`.

### X3. `exit_M`  (paper L544-548; 60-100 lines)

```lean
/-- **Matching exit** (paper L544-548). At zero: `initial_matching`, `C N³R⁶ ≤ C N^{-9/10}`. At positive times: `exitM_mesh`, a triple with two distances `≤ 2R` at a mesh
point; `dual_free_bound` with `k = 3`, `B = k²(cL + C_g/N)` (`potential_on_Aset`; `e^{λ_0B/p} ≤ C N^{c λ_0 · 9 L/ (p L)} `: precisely `exp(l0·B/256) ≤ C N^{9/256}` as `2cl_0 ≤ 1`), `h = 1_{r_ij, r_ij' ≤ 2R}`, `∫ h^{p'} freeW ≲ (R³)^{2}`; i.e. per triple and mesh point
`≲ N^{3/p} R^{2d_0}` with `d_0 = 3(1-1/p)`; union `N³ · T/δ = N³ · 10TM√L/R`: `C_M √L N^{3+3/p} R^{2d_0 - 1} = O(N^{-571/2560})`. -/
theorem exit_M (l0 C0 : ℝ) (α Mα Λ : ℝ) (hα : 0 < α) : ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun _ z => BadM I.geom D.N z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) := by sorry
```

*Proof.* At `ζ_1 = 0`: `initial_matching` (`CN³R⁶ ≤ CN^{-9/10}`). At `ζ_1 ∈ (0,T]`: `exitM_mesh`: `(i,j,j')` distinct, `m ≤ T/δ`, `mδ < ζ_1`, `r_ij, r_ij' ≤ 2R` at `mδ`. `e^{-A_{ζ_1}} ≤ e^{-A_{mδ}}`. For a fixed triple: `dual_free_bound` with `k = 3`, `ι = (i,j,j')`, `S = 𝒜_3`,
`B = 9(cL + C_g/N)` (`potential_on_Aset`; `ε = 1`: `B = 9C_g/N`), `e^{λ_0B/256} ≤ C e^{9cλ_0L/256} ≤ CN^{9/512}` using `2cλ_0 ≤ 1` (so `cλ_0 ≤ 1/2`: `9L/512`; the paper's `N^{C(3,2)/p} = N^{3/256}` is the sharper pair count `3` pairs, `2c λ_0 · 3 · L/256`; we use the number of pairs `3` : `B = 3·2cL`: `e^{λ_0 B/256} ≤ N^{3/256}`);
`h = 1_{r_ij ≤ 2R}1_{r_ij' ≤ 2R}` translation invariant, `∫h^{p'}freeW ≤ (C R³)²·∫ω^{-1/255}dx_i·C` (two balls of radius `2R` around `x_i`; torus: lattice sum audit (c)), so `(∫)^{1/p'} ≤ C R^{6/p'} = CR^{2d_0}`. Per triple per mesh point: `C N^{3/256}R^{2d_0}`. Union: `N³` triples `×` `T_0/δ + 1 = C_M√LR^{-1}`: `C_M√L N^{3+3/256}R^{2d_0-1}`, `d_0 = 765/256`, `2d_0 - 1 = 1274/256`, exponent `3 + 3/256 - (13/20)(1274/256) = -571/2560 ≈ -0.223 < -1/5`, so `√L ≤ C N^{0.02}`. ∎

### X4. `exit_clock`  (paper L549-552; 50-90 lines)

```lean
/-- **Clock exit** (paper L549-552): by `clock_mass_eq`, `clock_pair_reduction`, `dual_free_bound` with `k = 2`, `h = r_12^{-1}1_{r_12 ≤ R}` (translation invariant), `B = 4(cL+C_g/N)`, `e^{λ_0B/p} ≤ N^{1/p}`,
`‖h‖_{L^{p'}} = R^{d_0 - 1}` (as `∫_{r ≤ R} r^{-p'} r² dr` converges: `p' < 3`), `T` times `N²` pairs times `C_*`: `C N^{1 + 1/p} R^{d_0 - 1}`, exponent `-0.288 ≤ -1/4`. -/
theorem exit_clock (l0 C0 : ℝ) (α Mα Λ : ℝ) (hα : 0 < α) : ∀ T0 : ℝ≥0, ∀ Cs0 : ℝ, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.T ≤ T0 → D.Cs ≤ Cs0 → N0 ≤ D.N →
      D.clockMass ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 4 : ℝ))) := by sorry
```

*Proof.* `clock_pair_reduction`: `clockMass ≤ ∫_0^T∑_{i<j}E_u[C_s1_{r_ij≤R}U_ij]du`, `N²/2` terms, each (by `dual_free_bound`, `k = 2`, `ι = (i,j)`, translation invariant `h(z) = (N r_12)^{-1}1_{r_12 ≤ R}`, `B = 2(2cL)·` ... one pair: `B = 2cL + 2C_g/N`, `e^{λ_0B/256} ≤ CN^{1/256}`, `S = 𝒜_2`):
`E ≤ C_0^{2/p}CN^{1/p}(∫h^{p'}freeW)^{1/p'}`, `∫h^{p'}freeW = N^{-p'}(∫_{r≤R}r^{-p'}dy)(∫ω^{-1/255})C = CN^{-p'}R^{3-p'}` (`p' < 3`), so `(·)^{1/p'} = CN^{-1}R^{3/p'-1} = CN^{-1}R^{d_0-1}`. Total `C_sTN²·N^{-1}N^{1/p}R^{d_0-1}`: `C N^{1+1/p}R^{d_0-1}`, exponent `1 + 1/256 - (13/20)(509/256) = -0.2876 ≤ -1/4`. (`C_s ≤ C_{s,0}`.) ∎

## 6. First approach to the singularity (group A)

### A1. `hier_stopped_ineq`  (60-100 lines; same proof family as `hier_weak_ineq`)

```lean
/-- **Stopped-value form of the weak hierarchy** (new, used only here; `hier_weak_ineq` with the restriction `1_{T<ζ_1}` removed). For `ψ ≥ 0` of class `C³_b` on `k = 2` labels,
`E[1_{¬Disc} e^{-A_{T∧ζ_1}} ψ(Z_{T∧ζ_1})] ≤ ∫ψ dμ^{(2)}_0 + ∫_0^T [∫(𝒢^{int}ψ - W_2ψ) dμ^{(2)}_u + ((N-2)/N)∫ ∑_i⟨K(x_i - y), ∇_{v_i}ψ⟩ dμ^{(3)}_u] du`.
Proof: `dynkin_killed` (D8) for the frozen system (`StoppedSys`, `ζ = ζ_1`), killing rate `c = W_N` (`KillRate`): `E[e^{-A_T}ψ(Z_{T∧ζ_1})] = Eψ(Z_0) + E∫_0^T 1_{u<ζ_1}e^{-A_u}(𝓛ψ - cψ)(Z_u)du`
(Itô formula replaced by Dynkin: no martingale is needed); the same splitting `b = b⁰ + ext`, the same exchangeability (`k = 2 < N`), `c ≥ W_2 ≥ 0` and `ψ ≥ 0` as in `hier_weak_ineq`; the difference is that the left side is the
*stopped* value, which is where the exit contributes. -/
theorem hier_stopped_ineq (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) :
    ∫ p in {p | 0 < D.z1 p}, Real.exp (-Aint I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p) *
        ψ (Zk I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p) ∂D.P
      ≤ ∫ z, ψ z ∂(D.mu h2 0) + ∫ u in (0 : ℝ)..(D.T : ℝ),
        ((∫ z, (genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z) ∂(D.mu h2 u.toNNReal))
          + (((D.N : ℝ) - 2) / D.N) * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
              inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
                (gradient (fun v => ψ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
                  ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2)
              ∂(D.mu h3 u.toNNReal)) := by sorry
```


*Proof.* As in `hier_weak_ineq` (glue `stoppedSys_of_regProcess` for the first two labels with `ζ = ζ_1`, `ρ = r_*/2`), but conclude with `dynkin_killed` (D8: `E[e^{-A_T}ψ(Z_{T∧ζ_1})] = Eψ(Z_0) + E∫_0^T1_{u<ζ_1}e^{-A_u}(𝓛ψ - cψ)(Z_u)du`) instead of `dynkin_marginal`, applied to the datum `ν|_{¬Disc}`
(`ℱ_0`-measurable restriction; (corrected below: the restriction is to `{ζ_1 > 0}`) its marginal at time `0` is exactly the retained `μ^{(2)}_0` of `D`, `muK_zero_le`; this is the paper's "Itô's formula on `{ζ > 0}`", and the restriction is *necessary*: the discarded mass `≤ CN^{-1/4}` is far larger than the target `d²`).
Then the same splitting `b = b⁰ + ext` (`b⁰ =` intForce, `ext = N^{-1}∑_{j>2}K̃(X_i - X_j)`), the same exchangeability for `j > 2` (`2 < N`; `nuH_exchangeable`), `c ≥ W_2` and `ψ ≥ 0`. The only difference with `hier_weak_ineq` is that the left side is the *stopped* value (the contribution of the exit is included) and that `1_{u<ζ_1}` appears only in the time integrals. ∎
*Degenerate:* `N = 3` has `μ^{(3)}` the full measure and `(N-2)/N = 1/3`. The Lean statement is the pair case `k = 2` only; no general `k` is needed.

**Correction (orchestrator, reported by the writer of group A).** The left side was over `{¬Disc}`. This is false in general: `ζ_1 = 0` also when the initial state is not discarded but is not good for another reason
(initial speed `≥ M√L`, or the matching condition); there the left side contains `ψ(Z_0)` and `μ^{(2)}_0` gives no mass. The set is now `{0 < ζ_1}` (`ℱ_0`-measurable). The application is not affected: by `hit_sign` every hit has `ζ_1 > 0`.

### A2. `hit_sign`  (60-100 lines)

```lean
/-- **What happens at the first approach** (pathwise, in the paper "If this pair reaches `r_*` at `0 < ζ ≤ T` then `s ≥ 0` by differentiability of `r` and `|u| ≤ 2M√L` by continuity").
If the pair `(i,j)` is at distance `≤ r_*` at `ζ_1 ≤ T` (and no discard), then `0 < ζ_1`; the distance is exactly `r_*`, attained from above: at the lattice representative `z = x_i - x_j - y` of
norm `r_*`, `z · u ≤ 0` (`r(t) ≥ r_*` for `t < ζ_1` and `C¹`: the derivative `z·u/r` at `ζ_1` is `≤ 0`), and `|u| = |V_i - V_j| ≤ 2M√L` (continuity from `|V_i - B_0|, |V_j - B_0| < M√L`).
`N_0` ensures `D² > r_*` (the initial pair distance `> D²`). -/
theorem hit_sign : ∃ N0 : ℕ, ∀ D : ExitData I, N0 ≤ D.N → ∀ᵐ p ∂D.P, D.z1 p ≤ D.T → ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) →
    ∀ i j : Fin D.N, i ≠ j →
      rd I.geom (D.Zr (D.z1 p).toNNReal p i).1 (D.Zr (D.z1 p).toNNReal p j).1 ≤ rStarE D.N I.ε →
      0 < D.z1 p ∧ ∃ y ∈ I.geom.periods,
        ‖(D.Zr (D.z1 p).toNNReal p i).1 - (D.Zr (D.z1 p).toNNReal p j).1 - y‖ = rStarE D.N I.ε ∧
        inner ℝ ((D.Zr (D.z1 p).toNNReal p i).1 - (D.Zr (D.z1 p).toNNReal p j).1 - y)
          ((D.Zr (D.z1 p).toNNReal p i).2 - (D.Zr (D.z1 p).toNNReal p j).2) ≤ 0 ∧
        ‖(D.Zr (D.z1 p).toNNReal p i).2 - (D.Zr (D.z1 p).toNNReal p j).2‖ ≤ 2 * D.M * Real.sqrt (Lg D.N) := by sorry
```

*Proof.* `¬Disc ⇒ r_ij(0) > D² > r_*` for `N ≥ N_0` (`D² = N^{-3/4}`, `r_* ≤ N^{-1}`), so a hit has `ζ_1 > 0`. `ζ_1 = inf{t: ¬Good}` is attained (closedness, as in Q2) and before `ζ_1`, `rd > r_*`; by continuity `rd(ζ_1) ≥ r_*`, so with the hypothesis `rd(ζ_1) = r_*`.
Take the lattice vector `y` realising the `infDist` at `ζ_1` (`periods` closed, `infDist` attained); `φ(t) := ‖x_i(t) - x_j(t) - y‖² ≥ rd(t)² > r_*²` for `t < ζ_1` and `φ(ζ_1) = r_*²`. `φ` is `C¹` (`position` equation of `IsRegProcess`: `φ' = 2z·u`), so the left derivative at `ζ_1` satisfies `φ'(ζ_1) ≤ 0`: `z·u ≤ 0` with `z = x_i - x_j - y`, `u = v_i - v_j` at `ζ_1`.
`|u| ≤ |V_i - B_0| + |V_j - B_0| ≤ 2M√L` (continuity of `Zr` and `|V - B_0| < M√L` before `ζ_1`). ∎ (Mathlib: a one-sided extremum lemma for `HasDerivWithinAt`; name to confirm, else a difference quotient argument of 10 lines.)

### A3. `first_approach_pair`  (paper L612-737 and L690-715; 150-220 lines)

```lean
/-- **Mass of the hits of `r_*` by a given pair (attraction)**: `≤ C e^{4M²} d²`, `d = r_*√L`, uniformly in the pair. Uses `lem:angular` (`AngularStatement`, a hypothesis here; proved in `Stops/Angular*`):
with `Φ` the test function at `λ_0, r_0 = 1/8`, `ψ(z) = Φ(x_i-x_j, v_i-v_j)` (torus: through the nearest lattice representative, `r_0 < 1/4`) modified inside `r < r_*/2`
to be `C³_b` (never visited before `ζ_1`, and at `ζ_1` we have `r ≥ r_*`), `ψ ≥ 0`. By `hit_sign`, `Φ ≥ e^{-4M²}/2` at a hit. So
`(e^{-4M²}/2)·hitMass ≤ E[e^{-A_{ζ_1∧T}}ψ(Z_{ζ_1∧T})]` (other exits: `ψ ≥ 0`), and `hier_stopped_ineq` (relabelled: `dual_relabel`'s argument, `ψ` is translation invariant) bounds the right side by
`∫Φ g_2(0) + ∫_0^T∫((𝒟Φ)_+ g_2 + |∇_uΦ||J|) ≲ d²`: terms `∫Φ g_2(0)`, `∫(𝒟Φ)_+ g_2` by Hölder against `‖·‖_*` (`dual_estimate`, `‖Φ‖_*, ‖(𝒟Φ)_+‖_* ≲ d²`, `ŵ ≲ w_2`),
and `∫|∇_uΦ||J| ≤ ‖∇_uΦ‖_* ‖J‖_{L^p(w_2)}` with `‖J‖^p_{L^p(w_2)} ≤ C_A C_0^3` (`hJ`-type bound: `Jflux` bound of `prop_weights`), on the torus with the regular part of the mutual
acceleration added to `J`. The drift terms `-W_2ψ ≤ 0`. -/
theorem first_approach_pair (hang : AngularStatement) (hε : I.ε = -1) (l0 C0 CA : ℝ) (T0 : ℝ≥0) :
    ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → ∀ ι : Fin 2 → Fin D.N, Function.Injective ι →
        D.exitMass (fun _ z => rd I.geom (z (ι 0)).1 (z (ι 1)).1 ≤ rStarE D.N I.ε) ≤
          ENNReal.ofReal (C * Real.exp (4 * M ^ 2) * dStar D.N ^ 2) := by sorry
```

*Proof.* Let `hang := AngularStatement` with `(ε, c, σ, λ_0, r_0) = (-1, I.c, I.σ, l0, 1/8)`: constants `C_ang`, and for `M` an `N_0` and `Φ`. Put `ψ(z) := Φ(x_i - x_j, v_i - v_j)` (the pair `(1,2)` after relabelling; on the torus with `x_i - x_j` replaced by the lattice
representative of norm `< 1/2`, the periodic copy of `Φ` supported in `r ≤ r_0 < 1/4`), multiplied by `χ(r/r_*)` with `χ = 0` on `[0,1/2]`, `1` on `[1,∞)`, smooth, to make `ψ ∈ C³_b` (`IsC3b`; the constant depends on `N` only: `Φ` is smooth for `z ≠ 0` and has bounded derivatives on `r ≥ r_*/2`). The modification is invisible: before `ζ_1` and at `ζ_1`, `r ≥ r_*`.
1. *Lower bound at a hit.* If the pair hits `r_*` at `ζ_1 ≤ T` (and `¬Disc`): `hit_sign` gives `z·u ≤ 0`, `|u| ≤ 2M√L`, `|z| = r_*`, so `ψ(Z_{ζ_1}) ≥ e^{-4M²}/2`. Hence `(e^{-4M²}/2)·exitMass(hit_{ij}) ≤ E[1_{¬Disc}e^{-A_{T∧ζ_1}}ψ(Z_{T∧ζ_1})]` (`ψ ≥ 0`; other exits contribute `≥ 0`; `A_{T∧ζ_1} = A_{ζ_1}` when `ζ_1 ≤ T`).
2. *Weak form:* `hier_stopped_ineq` (for the pair `(ι 0, ι 1)` use the relabelled frame as in `dual_relabel`; `ψ` is translation invariant) bounds the left side of 1 by
`∫ψ dμ^{(2)}_0 + ∫_0^T[∫(𝒢^{int}ψ - W_2ψ)dμ^{(2)}_u + ((N-2)/N)∫∑_i⟨K(x_i-y),∇_{v_i}ψ⟩dμ^{(3)}_u]du`.
3. *Terms.* (a) `ψ ≤ Φ`, so `∫ψ dμ_0^{(2)} ≤ ∫Φ dμ_0^{(2)}`. (b) In the relative variables `(z,u)`, `z = x_1 - x_2`: `𝒢^{int}ψ = 𝒟Φ` (`pairOp ε a σ Φ z u` with `a = 2c/N`: relative acceleration `2K(z)/N = εa z/|z|³`, relative noise variance `2·2σ`, so `2σΔ_u`) on `r ≥ r_*/2`, and `-W_2ψ ≤ 0` (`C_s ≥ 0`).
(c) The external term `∑_i⟨K(x_i - y),∇_{v_i}ψ⟩` integrated in `(y,u')` over `μ^{(3)}` is `∇_uΦ·J`, `J = J_{1,2} - J_{2,2}` (`Jflux`: the net external force on the relative velocity; the pair `(1,2)` against the third particle), plus on the torus the bounded regular part of the mutual acceleration, absorbed in `J`.
4. *Bounds.* Hölder with `dual_estimate` for `k = 2`: `∫Φ dμ ≤ Y_2^{1/p}‖Φ‖_*` and `∫(𝒟Φ)_+dμ^{(2)}_u ≤ Y_2^{1/p}‖(𝒟Φ)_+‖_*`, using `ŵ ≲ w_2` (on `ℝ³`, `ε = -1`: `w_2 = ω(x_1)e^{λ(|v_1|²+|v_2|²-a/r)} = ŵ` exactly; torus: audit (d)) after integrating out `x_1` and `(v_1+v_2)/2`; and
`∫|∇_uΦ||J| ≤ ‖∇_uΦ‖_*(∫|J|^pw_2)^{1/p} ≤ ‖∇_uΦ‖_*(C_AC_0^3)^{1/p}` by the flux bound of `prop_weights` (`k = 2`, `i = 1, 2`). The three `‖·‖_*` are `≤ Cd²` by `AngularStatement` (stated for `starInt = ‖·‖_*^{p'}`: `‖h‖_* = starInt^{1/p'} ≤ (C d²)`), uniformly in `λ ∈ [λ_0/2, λ_0]`, as `λ(t)` stays in this range for `t ≤ T`.
Time integral over `[0,T_0]`: total `≤ C(1+T_0)d²`.
5. *Conclusion.* `exitMass(hit_{ij}) ≤ 2e^{4M²}C(1+T_0)d²`. ∎
*Degenerate:* `N ≥ N_0(M)`; `ι` injective. **Paper difference:** the paper writes the bound for the pair `1,2` and sums over pairs: the relabelled pair is stated explicitly. `ψ` must be `C³_b` for `dynkin_*` while the paper's `Φ` is only smooth for `z ≠ 0`: the cutoff `χ` costs `N`-dependent but finite constants that never enter the final bound.

### A4. `exit_R_attractive`, `exit_R_repulsive`

```lean
/-- **`R`-exit, attraction** (eq:survive): union over the `N²` pairs, `N² d² = N² r_*² L = 1/L`: mass `≤ C e^{4M²}/log N`. -/
theorem exit_R_attractive (hang : AngularStatement) (hε : I.ε = -1) (l0 C0 CA : ℝ) (T0 : ℝ≥0) :
    ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) ≤
        ENNReal.ofReal (C * Real.exp (4 * M ^ 2) / Lg D.N) := by sorry
```

*Proof.* `BadR` at `ζ_1`: `∃ i ≠ j` with `rd(Z_i,Z_j) ≤ r_*`; union over the `N²` pairs (injective `ι : Fin 2 → Fin N`) of `first_approach_pair`: `N²Ce^{4M²}d² = Ce^{4M²}N²r_*²L = Ce^{4M²}/L` (`r_*² N² L = 1/L`, `d² = r_*²L`). ∎ (≈ 20 lines)

```lean
/-- **`R`-exit, repulsion** (`rem:rep`): with `r_* = (NL²)^{-1}` (`rStarE`), `r_ij(0) > D² > 2 r_*` after the discard, a hit needs the pair to spend time `≥ r_*/(2M√L)` in `r ∈ [r_*, 2r_*]` before `ζ_1`
(speeds `< M√L` before the exit, relative speed `< 2M√L`). Markov: `P ≤ (2M√L/r_*) E∫_0^{T∧ζ}1_{r_12 ∈ [r_*,2r_*]}dt`; `dual_free_bound` with `k = 2` (the repulsive potential only improves it: `g ≥ 0` up to `C_g`, in fact the weight carries
`e^{-λ a/(255 r)}`, with `a/r ≥ cL²` for `r ≤ 2r_*`, `e^{-c' L²}`), `‖h‖ ≲ r_*^{d_0}`: per pair `≲ C √L r_*^{d_0-1} e^{-c'L²}`, times `N²` pairs: super-polynomially small. -/
theorem exit_R_repulsive (hε : I.ε = 1) (l0 C0 : ℝ) :
    ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) := by sorry
```

*Proof.* (`rem:rep`; 60-100 lines.) `ε = 1`, `r_* = (NL²)^{-1}`. After `¬Disc`, `r_ij(0) > D² = N^{-3/4} > 2r_*`. A hit of `r_*` at `ζ_1 ≤ T` means that the pair comes down from `r = 2r_*` to `r_*`; after its last visit to `2r_*` and until `ζ_1` it stays in `[r_*, 2r_*]` and its relative speed is `< 2M√L` (`rd_move`),
so it spends time `≥ r_*/(2M√L)` in `{r ∈ [r_*,2r_*]}`: `1 ≤ (2M√L/r_*)∫_0^{T∧ζ_1}1_{r_ij ∈ [r_*,2r_*]}dt`. Weighted by `e^{-A_{ζ_1}} ≤ e^{-A_u}` (`u ≤ ζ_1`, `A` nondecreasing): `exitMass(hit_{ij}) ≤ (2M√L/r_*)∫_0^TE(u, 1_{r_ij ∈ [r_*,2r_*]})du`.
Then `dual_relabel`, `k = 2`, with the **favourable sign** of the potential: for `ε = 1`, `H_2 = |v|²+(2/N)g` with `g = c/r + O(1)`, so `(2/N)g ≥ 2c/(Nr) - C_g/N` and `w_2^{-1/(p-1)} ≤ freeW·e^{-λ(2c/(Nr))/255}e^{C}`; on `r ≤ 2r_*`, `2c/(Nr) ≥ c/(N r_*) = cL²`, `λ ≥ λ_0/2`: a factor `e^{-c'L²}`, `c' = cλ_0/510`.
(This is the paper's "the positive singularity only improves the dual weights" in quantitative form; `dual_free_bound` is stated with an *upper* bound `B` on `-(2/N)∑g`; here one needs the lower bound of `+(2/N)g`: a 10-20 line variant of `dual_free_bound` used inside this proof, not a separate Lean item.)
`∫h^{p'}freeW ≤ C r_*^3e^{-c'p'L²}`, `(·)^{1/p'} = Cr_*^{d_0}e^{-c'L²}`. So `exitMass(hit_{ij}) ≤ C(M√L/r_*)T r_*^{d_0}e^{-c'L²} = C√L r_*^{d_0-1}e^{-c'L²}`, and the union over `N²` pairs gives `CN²√L r_*^{d_0-1}e^{-c'L²}` (as in the paper), where `e^{-c'L²} = N^{-c'L}` beats every power: `≤ CN^{-1/5}`. ∎
*Degenerate:* `d_0 - 1 > 0`. For `ε = 1` the Lean item states only the final bound; `lem:angular` is not used (the paper's "This suffices for the first hit in place of Lemma `lem:angular`").

## 7. Total exit probability and the link with the particle system (group T)

### T1. `exit_total`  (40-80 lines; assembly)

```lean
/-- **`P(ζ ≤ T)`** (eq:survive and the auxiliary exits): choose `A_0` (`initial_discard`), then `M ≥ M_1` (`exit_V`, `initial_speed`), then `A ≥ A_1` (`exit_Q`); with the horizon `T` (from `prop_weights`)
the total exit mass is `≤ C q_N`, `q_N = failureRate I N` (`1/log N` for `ε = -1`, `N^{-1/5}` for `ε = 1`). Adds `exit_decomposition`, `initial_discard` (`N^{-1/4}`), `exit_clock` (`N^{-1/4}`),
`exit_V` (`N^{-5}`), `exit_Q` (`N^{-5}`), `exit_M` (`N^{-1/5}`), `exit_R_attractive` (`1/log N`) or `exit_R_repulsive` (`N^{-1/5}`).
The two initial contributions `initial_speed` (`N^{-10}`), `initial_matching` are included in `exit_V`, `exit_M`. -/
theorem exit_total (hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ A0m : ℝ, ∀ l0 C0 : ℝ, ∃ A1 M1 : ℝ, ∀ M : ℝ, max M1 1 ≤ M → ∀ (CA : ℝ) (T0 : ℝ≥0) (Cs0 : ℝ), ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I,
      D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 → D.Cs ≤ Cs0 →
        A0m ≤ D.A0 → A1 ≤ D.A → N0 ≤ D.N →
        D.totalExit ≤ ENNReal.ofReal (C * failureRate I D.N) := by sorry
```

*Proof.* Choose, in this order: `A_{0,m}` (`initial_discard`; `α, M_α, Λ` fixed); `M_1` (`exit_V`; it contains `initial_speed`'s `M_1`); `A_1 ≥ A_{0,m}` (`exit_Q`; `A_1` depends only on `l0, C0`, then enlarged to `≥ A_{0,m}` so that `A > A_0` is compatible). For `M ≥ max(M_1, 1)`: `exit_decomposition` gives
`totalExit ≤ discMass + clockMass + R + V + Q + M`, i.e.
`CN^{-1/4}` (`initial_discard`) `+ CN^{-1/4}` (`exit_clock`) `+ C/L` or `CN^{-1/5}` (`exit_R_attractive` for `ε = -1`, `exit_R_repulsive` for `ε = 1`) `+ CN^{-5}` (`exit_V`) `+ CN^{-5}` (`exit_Q`) `+ CN^{-1/5}` (`exit_M`).
`N^{-1/4}, N^{-5} ≤ N^{-1/5}`, and `N^{-1/5} ≤ 1/L` (`ε = -1`): `≤ C·failureRate I N`. `hang` is used only for `ε = -1`. ∎
*Remark.* In the final theorem `A, M` are fixed first, then `T := T(A,M)` comes from `prop_weights` (`∃ κ Cs CA T N0` after `A, M`), then `exit_total` is used with `T_0 = T`; `C` depends on `T_0`, `Cs_0`, `M`.

### T2. `zetaFull`, `totalExit_eq`  (40-60 lines)

```lean
/-- The full stop `ζ = ζ_1 ∧ (clock)`: the clock rings at the first `t` with `A_t ≥ e`, `e ~ Exp(1)` the independent mark. -/
noncomputable def zetaFull (D : ExitData I) (q : Samp (UH D.N × ℝ) D.N) : ℝ≥0∞ :=
  min (D.z1 (q.1.1, q.2)) (⨅ (t : ℝ≥0) (_ : q.1.2 ≤ Aint I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t (q.1.1, q.2)), (t : ℝ≥0∞))

```

```lean
/-- `totalExit` is `P(ζ ≤ T)` for the full stop: `P(ζ > T) = E[1_{T<ζ_1}e^{-A_T}]` (`clock_survival`; the law of the clock mark is `Exp(1)`; `ν` is finite: apply `clock_survival` to `ν/ν(univ)`). -/
theorem totalExit_eq (D : ExitData I) :
    D.totalExit = (Pr (N := D.N) (D.ν.prod (ProbabilityTheory.expMeasure 1)) D.W) {q | zetaFull D q ≤ (D.T : ℝ≥0∞)} := by sorry
```

*Proof.* `Pr(ν⊗Exp(1), W){ζ > T} = ∫1_{T<ζ_1}(∫1_{A_T<e}dExp(e))dPr = ∫1_{T<ζ_1}e^{-A_T}dPr` (the clock rings at the first `t` with `A_t ≥ e`, so `{clock > T} = {A_T < e}` by continuity and monotonicity of `A`; `clock_survival` with `Ψ = 1_{T<ζ_1}` is exactly this).
Total mass is `ν(univ)`, so `P(ζ ≤ T) = ν(univ) - μ^{(N)}_T(univ)` (`integral_survMeasure`, `k = N`). (`ν` finite: apply `clock_survival` to `ν/ν(univ)`.) ∎

### T3. `z1_le_lifetime`, `lifetime_theta`  (40-60 lines each)

```lean
/-- The stop `ζ_1` never exceeds the lifetime of the particle system (hence `ξ_N ≥ ζ_1 ≥ ζ` and `P(ξ_N ≤ T) ≤ P(ζ ≤ T)`): while `t < ζ_1`, `Good ⇒ r_ij > r_* > ρ = r_*/2`, so the regularised
process is `ρ`-separated and, by `regProcess_eq_solOf` (D11), the singular solution exists on `[0,t]`. -/
theorem z1_le_lifetime (D : ExitData I) : ∀ᵐ p ∂D.P, D.z1 p ≤ lifetime I p.2 p.1.1 := by sorry
```

*Proof.* For a.e. `p`, take `T' < ζ_1(p)`: for `t ≤ T'`, `Good` holds, so `rd(Z_i,Z_j) > r_* > ρ = r_*/2` for all `i ≠ j`: `IsSep I ρ (Zr t p)` (`rd > ρ ⇒ ‖x_i - x_j - y‖ > ρ` for all `y ∈ periods`, `Metric.infDist_le_dist_of_mem`). `regProcess_eq_solOf` (D11) gives `T' < lifetime`. Let `T' ↑ ζ_1`. (The statement is for the datum `p.1.1 = θ(z,Y,B_0)`.) ∎

```lean
/-- **Invariance of the lifetime under the frame change** (`theta`): `lifetime I w (θ(z,Y,B_0)) = lifetime I w z` (the system is invariant under translations
of the positions and Galilean shifts of the velocities; `frame_shift` and uniqueness (`isParticleSol_unique`), the torus has `θ = id`). -/
theorem lifetime_theta (I : Interaction) {N : ℕ} [NeZero N] (w : Fin N → C(ℝ≥0, Pos)) (z : Config N) (Y B : Pos) :
    lifetime I w (Hier.theta I N z Y B) = lifetime I w z := by sorry
```

*Proof.* A particle solution on `[0,T]` from `θ(z,Y,B_0)` is, after `X ↦ X - X_1(0) + Y + tB_0`, `V ↦ V + B_0` (inverse shift), a solution from `z` and conversely (the equations involve only differences of positions; `isParticleSol_unique`, `Setting/Sanity`); the collision-free condition is invariant (lattice distances).
`lifetime` is the supremum of times of existing solutions. Torus: `θ = id`. ∎

### T4. `stop_in_original_variables`  (the interface; 120-200 lines)

```lean
/-- The solution at time `t` (junk value `z0` after the lifetime). -/
noncomputable def solAt (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) (t : ℝ≥0) : Config N :=
  open Classical in if h : (t : ℝ≥0∞) < lifetime I w z0 then solOf I h t else z0

```

```lean
/-- **Structural properties of the stop** needed by the comparison paths of ENDGAME (gap G-E1; all are properties of the construction of `stop_in_original_variables`, no new estimate).
With `ζ' (z_0, e, w) = ζ ((z_0, w), e)` (the sample space `Samp (Config N × ℝ) N` of DYNKIN):
(v) `ζ'` is a stopping time of `filt` (so that `τ_i` and the comparison drift `δ_i` are progressive);
(vi) `ζ'` is invariant under relabelling `(z_0 ∘ σ, e, w ∘ σ)` (exchangeability of the comparison paths);
(vii) `solAt(t ∧ ζ)` is `ℱ_t`-measurable (adapted; `regProcess_eq_solOf` identifies it with the adapted regularised process up to `ζ`);
(viii) for **every** sample point: `ζ = 0 ∨ ζ = ⊤ ∨ ζ < lifetime` (`ζ = 0` when the datum is bad: `w(0) ≠ 0`, `z_0` a collision, or `¬Good` at time `0`; otherwise `ζ` is the first exit time at which the configuration is `r_*`-separated, so by `lt_lifetime_of_sep` the solution exists beyond `ζ`).
Everywhere, not almost everywhere: `Z(t ∧ ζ)` must be continuous for every `p` so that `IsProg`/`IsStopTime` for the comparison hold pointwise. -/
def StopExtras (I : Interaction) {N : ℕ} (ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞) : Prop :=
  IsStopTime (fun p : Samp (Config N × ℝ) N => ζ ((p.1.1, p.2), p.1.2)) ∧
  (∀ (σ : Equiv.Perm (Fin N)) (p : Samp (Config N × ℝ) N),
    ζ (((fun i => p.1.1 (σ i)), fun i => p.2 (σ i)), p.1.2) = ζ ((p.1.1, p.2), p.1.2)) ∧
  (∀ t : ℝ≥0, Measurable[filt t] (fun p : Samp (Config N × ℝ) N =>
    solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (ζ ((p.1.1, p.2), p.1.2))).toNNReal)) ∧
  (∀ ω : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ, ζ ω = 0 ∨ ζ ω = ⊤ ∨ ζ ω < lifetime I ω.1.2 ω.1.1)

```

```lean
/-- **The stop in the original variables** (the interface used by `OccupationPart` and by the comparison paths of ENDGAME).
For the data class of the theorem (`∀ I α Mα Λ`) there are `T, C, A, M, l_0, κ, C_0` such that for every initial density and every `N ≥ 3` there is a **measurable** stop
`ζ(z_0, w, e)` with: (i) `ζ ≤ lifetime`; (ii) `P(ζ ≤ T) ≤ C q_N`; (iii) before `ζ` the configuration is `Good` (original variables, `B_0 = 0`); (iv) **the dual bound for the original
process**: for every injective `ι`, `t ≤ T` and `h ≥ 0` invariant under common shifts of the positions *and of the velocities* (the marked process has the velocities `V + B_0`), `E[1_{t<ζ} h(Z_t∘ι)] ≤ C_0^{k/p}(∫_{𝒜_k}h^{p'}w_k^{-1/(p-1)})^{1/p'}`.
Construction: `ζ := ζ_1 ∧ clock` computed from the *regularised* process with `Kt` (so that it is a measurable function of `(z_0, w, e)` *everywhere*: `regSol` is continuous in `(z_0,w)`;
set `ζ := 0` on the null set `{∃ i, w_i(0) ≠ 0}`) and with `B_0 = 0`; `ζ_1` is invariant under the frame change (`Good` uses `V'-B_0`, `Disc` and `Good` are translation invariant), so
`ζ` has the law of the `ζ` of `exit_total` for the marked process; (i) is `z1_le_lifetime` and `lifetime_theta` (for *every* `(z_0, w)` with `w(0) = 0`, from `lt_lifetime_of_sep` in `Infra/ODE/Measurability`);
(ii) is `exit_total` and `totalExit_eq` after `ρ_0 → ∞` (monotone convergence; on the torus the ball restriction is void for `ρ_0 ≥ 2`; `ν(univ) → 1`);
(iv) is `dual_relabel` for each `ρ_0`, then monotone convergence in `ρ_0` (`Ynorm` bounds are uniform in `ρ_0`, `prop_weights`). For `N < N_0` take `ζ = 0` (then (ii) holds with `C ≥ 1/q_3` and (iv) is trivial).
**Added after ENDGAME (gap G-E1)**: `StopExtras` (stopping time, relabelling invariance, adaptedness of `solAt(t ∧ ζ)`, `ζ = 0 ∨ ⊤ ∨ < lifetime` everywhere). Two further consequences, `FluxBound` and `DynkinPair`, are stated with their definitions in ENDGAME.md (E0) because they use `fluxTerm`, `IsC3b`: see section T5 of STOPS.md. -/
theorem stop_in_original_variables (hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T : ℝ≥0) (C A M l0 κ C0 : ℝ), 0 < T ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ N : ℕ, 3 ≤ N → ∃ ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞,
        Measurable ζ ∧ StopExtras I ζ ∧ (∀ ω, ζ ω ≤ lifetime I ω.1.2 ω.1.1) ∧
        (((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
          (ProbabilityTheory.expMeasure 1)) {ω | ζ ω ≤ (T : ℝ≥0∞)} ≤ ENNReal.ofReal (C * failureRate I N) ∧
        (∀ (ω : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ) (t : ℝ≥0) (h : (t : ℝ≥0∞) < lifetime I ω.1.2 ω.1.1), (t : ℝ≥0∞) < ζ ω →
          Good I.ε I.geom N M A 0 (solOf I h t)) ∧
        (∀ (k : ℕ) (hk : 0 < k) (ι : Fin k → Fin N), Function.Injective ι → ∀ t : ℝ≥0, t ≤ T →
          ∀ h : (Fin k → Phase) → ℝ≥0∞, Measurable h → (∀ a b z, h (shift a b z) = h z) →
            ∫⁻ ω, (if (t : ℝ≥0∞) < ζ ω then h (fun l => solAt I ω.1.2 ω.1.1 t (ι l)) else 0)
              ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
                (ProbabilityTheory.expMeasure 1))
            ≤ ENNReal.ofReal (C0 ^ k) ^ (1 / 256 : ℝ) *
              (∫⁻ z in Aset I.ε I.geom N A k, h z ^ (256 / 255 : ℝ) *
                ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)) := by sorry
```

*Proof.* The construction and the five properties are in the docstring. Steps: (1) *Constants:* `l0, C0` from `prop_weights`; `A_{0,m}, A_1, M_1` from `exit_total`; then `M`, `A`; then `κ, C_s, C_A, T, N_0` from `prop_weights`.
(2) *Datum and process:* `K̃` from `exists_regKernel` (`ρ = rStarE/2`), the regularised process is `regSol` for the datum (`isRegProcess_eq_regSol`); the marks `(Y,B_0)` are *not* part of the original sample space; `ζ_1` does not depend on them: by `frame_shift` the process from `θ(z_0,Y,B_0)` is the shifted process from `z_0`, and `Good(·, B_0)` (which tests `V' - B_{0,eff}`), `Disc`, `W_N` are invariant under the shift, so we define `ζ_1` with `Y = 0, B_0 = 0`.
Everything is then a measurable function of `(z_0,w,e)` *everywhere*: `regSol` is continuous in `(z_0,w)` (`regPath_continuous`, `regSol_dist_le`); `Good`, `Disc` are open/closed conditions on continuous paths; hitting times of closed sets are measurable (`isStopTime_hitting`); `A_t` is an integral of a measurable function of the path. Set `ζ = 0` where `∃ i, w_i(0) ≠ 0` (a null set, needed for `lt_lifetime_of_sep`).
(3) *(i):* `z1_le_lifetime` holds for all `(z_0,w)` with `w(0) = 0` (`lt_lifetime_of_sep`, `Infra/ODE/Measurability`, deterministic) and `lifetime_theta`. (4) *(ii):* `totalExit_eq` for each `ρ_0` and `exit_total`: `P_{ρ_0}(ζ ≤ T) ≤ Cq_N`; the unrestricted law differs from the `ρ_0`-restricted one on `{max|x_i| > ρ_0}`, mass `→ 0` as `ρ_0 → ∞` (torus: for `ρ_0 ≥ 2` the cell lies in the ball, no restriction); monotone convergence.
(5) *(iii):* definition of `ζ_1`. (6) *(iv):* `dual_relabel` for each `ρ_0` (`hY` from `prop_weights`, uniform in `ρ_0`), then monotone convergence in `ρ_0` on the left side (nonnegative integrand); the right side does not depend on `ρ_0`. For `N < N_0` set `ζ ≡ 0`. ∎
*Why this is needed:* `OccupationPart` asks for `ζ` measurable on the original sample space with `ζ ≤ lifetime`, `P(ζ ≤ T) ≤ Cq_N`: items (i)-(ii) with the `T` of the theorem; ENDGAME uses (iii)-(iv) for the comparison paths (valid up to `ζ`).

### T5. The flux and the pair Dynkin formula for the original process (added after ENDGAME; gaps G-E2, G-E3; 60-100 lines each)

ENDGAME (comparison, companion note) uses, besides (i)-(iv) and `StopExtras`, two more consequences of the construction. They are **stated in ENDGAME.md E0** (`FluxBound`, `DynkinPair`; definitions of `fluxTerm`, `gradV`, `IsC3b`); they belong to this blueprint for their proofs. Corrected form (orchestrator, review of ENDGAME): the absolute value is **outside** the expectation, because `prop_weights` bounds the signed conditional average `J`, and `ψ` must be `IsC3b`.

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

*Proof of `FluxBound`.* `dual_relabel`-type transport of the second conclusion of `prop_weights` (`LpW (Jflux) ≤ C_A C_0^{k+1}` for `k = 2`, `J` the conditional average of the external drift pairing `⟨K(x_{ι m} - x_l), ∇_{v_m}ψ⟩` given the pair): relabelling (exchangeability of the datum), the frame change `θ` (the pair term depends on `x_{ιm} - x_l` and `∇_vψ`, shift invariant), monotone convergence in `ρ_0`. Size 60-90 lines.
*Proof of `DynkinPair`.* `hier_stopped_ineq` for `k = 2` in the regularised variables (`dynkin_killed` with rate `W_N ≥ W_2 ≥ 0` dropped since `ψ ≥ 0`), transported to the original process by `regProcess_eq_solOf` and `ρ_0 → ∞`; the flux term is the average of the signed external drift (`fluxTerm`), its absolute value taken after the expectation; `ψ(Z_{T∧ζ}) ≥ 0` dropped. Size 60-100 lines.

## 8. `RepulsionNoExplosionPart` (group E)

### E1. `energy_exit_prob`  (100-150 lines)

```lean
/-- **Energy exit probability for repulsion** (for a fixed `N`, no uniformity needed). For `ε = 1`, `g ≥ -C_g` (`g_lower_bound`), so `h := H_N + C_gN + 1 ≥ 1 + ∑|v_i|²` (`Hk`, `k = N`). Let `Ψ_E` be smooth,
concave, nondecreasing, `= s` on `[0,E]`, constant on `[E+1, ∞)`. Then `ψ = Ψ_E ∘ h` is smooth on the whole configuration space (it is constant near collisions, where `h ≥ E+1`), `0 ≤ ψ`, and
`𝓛ψ = Ψ_E'(h)·6σN + σΨ_E''(h)·4∑|v_i|² ≤ 6σN` (the energy is conserved by the drift: `𝒯H = 0`). Choose `ρ = ρ(E+1) > 0` with `h(z) ≤ E+1 ⇒ z` is `ρ`-separated (`g(r) → ∞`, `ε = 1`), and `K̃` a `ρ`-regularised
kernel: `𝓛_{K̃}ψ = 𝓛ψ` everywhere (`ψ` is locally constant where `K̃ ≠ K`). `dynkin_killed` with `c = 0` applied to the regularised process with the hitting time `τ_E` of `{h ≥ E}` (D6: `isStopTime_hitting`), `ψ ≤ E + 1`... gives
`E[ψ(Z_{T∧τ_E})] ≤ ψ(z_0) + 6σNT`, hence `P(τ_E ≤ T) ≤ (h(z_0) + 6σNT)/E` (`ψ(Z_{τ_E}) ≥ E`). On `{τ_E > T}` the process is `ρ`-separated on `[0,T]`. -/
theorem energy_exit_prob (I : Interaction) (hε : I.ε = 1) : ∃ Cg0 : ℝ, 0 ≤ Cg0 ∧ ∀ (N : ℕ) [NeZero N] (z0 : Config N), z0 ∈ collisionFree I.geom N → ∀ (E : ℝ), 1 ≤ E →
    ∀ (T : ℝ≥0) (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∃ (ρ : ℝ) (Kt : Pos → Pos) (Zr : ℝ≥0 → Samp Unit N → Config N), 0 < ρ ∧ RegKernel I ρ Kt ∧
        IsRegProcess Kt (fun _ : Unit => z0) I.σ (Measure.dirac ()) W Zr ∧
        (Pr (N := N) (Measure.dirac ()) W) {p | ¬ ∀ t : ℝ≥0, t ≤ T → IsSep I ρ (Zr t p)} ≤
          ENNReal.ofReal ((Hk I N z0 + Cg0 * N + 1 + 6 * I.σ * N * T) / E) := by sorry
```

*Proof.* (i) `g_lower_bound` (`ε = 1`): `g ≥ -C_g'`, so `h := Hk I N z + C_g'N + 1 ≥ 1 + ∑|v_i|²` (`C_{g0} = C_g'`, as `(2/N)·C(N,2) ≤ N`). (ii) `Ψ_E`: smooth, concave, nondecreasing, `Ψ_E(s) = s` on `[0,E]`, constant on `[E+1,∞)`, `0 ≤ Ψ_E' ≤ 1`, `Ψ_E'' ≤ 0` (mollify `min(s,E)`: 20 lines).
(iii) `ψ(z) := Ψ_E(h(z))`, extended by the constant `Ψ_E(∞)` where `h ≥ E+1`, is `C^∞` on all of `Config N`: on `{h < E+1}` the pair distances are `≥ ρ_1 := ρ(E+1) > 0` (as `g(r) → ∞` at `r → 0` for `ε = 1`, uniformly on the torus by periodicity) where `h` is smooth; on `{h > E+1/2}` `ψ` is constant; these two open sets cover.
(iv) *Generator:* with the true force `K = -∇g`: `𝓛h = ∑v_i·∇_{x_i}h + F_i·∇_{v_i}h + σΔ_vh = 0 + 6σN` (`𝒯H = 0` pair by pair as in `weight_bracket_bound`; `Δ_v∑|v_i|² = 6N`) and `|∇_vh|² = 4∑|v_i|²`: `𝓛ψ = Ψ_E'(h)·6σN + σΨ_E''(h)·4∑|v|² ≤ 6σN`.
With the regularised kernel `K̃` (equal to `K` outside the `ρ`-balls, `ρ ≤ ρ_1`) the generator of the regularised system applied to `ψ` is the same function: `ψ` is constant (`∇ψ = 0`) wherever `K̃ ≠ K` (there some pair has `r < ρ ≤ ρ_1`, so `h ≥ E+1`).
(v) `τ_E := inf{t: h(Z_t) ≥ E}` (D6 `isStopTime_hitting`, closed set `{h ≥ E}`, `Z` continuous); `StoppedSys` via `stoppedSys_of_regProcess` with `ζ = τ_E`: for `t < τ_E`, `h < E`, so pair distances `> ρ_1` and `|v|² ≤ E`: `IsSep I ρ`, `M = √E`; `dynkin_killed` with `c = 0`, `ν = δ_{z_0}`:
`E[ψ(Z_{T∧τ_E})] = ψ(z_0) + E∫_0^T1_{u<τ_E}𝓛ψ(Z_u)du ≤ ψ(z_0) + 6σNT`, with `ψ(z_0) ≤ h(z_0)`. On `{τ_E ≤ T}`, `h(Z_{τ_E}) ≥ E` (continuity) so `ψ(Z_{τ_E}) ≥ E`: `E·P(τ_E ≤ T) ≤ h(z_0) + 6σNT` (`ψ ≥ 0`). (vi) On `{τ_E > T}`, `h(Z_t) < E` for `t ≤ T`, so `IsSep I ρ` (`ρ = ρ_1`). ∎
*Degenerate:* `z_0 ∈ collisionFree` is used only for `h(z_0) < ∞`. `N = 1`: no pairs, `h = 1 + |v|²`. Torus: `K̃`, `g` periodic; `ρ_1` from the minimum of `g` over the cell minus a ball.

### E2. `repulsion_no_explosion`  (40-60 lines)

```lean
/-- **`RepulsionNoExplosionPart`.** From `energy_exit_prob` with `E = m → ∞` and `regProcess_eq_solOf` (D11): on `{∀ t ≤ T, IsSep ρ (Z_t)}` the singular solution exists on `[0,T]`, so
`P(lifetime ≤ T) ≤ (H(z_0) + C_gN + 1 + 6σNT)/E → 0` for every `T ∈ ℕ`; hence `lifetime = ⊤` a.s. (`ν = δ_{z_0}`, so no initial discard and no weights are involved). -/
theorem repulsion_no_explosion : VPFPChaos.RepulsionNoExplosionPart := by sorry
```

*Proof.* Fix `N`, `z_0 ∈ collisionFree`, `W`. For `T ∈ ℕ` and `E = m ≥ 1`: `energy_exit_prob` and `regProcess_eq_solOf` (D11): off the event `{¬∀ t ≤ T, IsSep ρ (Z_t)}` (probability `≤ (h(z_0)+6σNT)/m`) one has `T < lifetime`. So `P(lifetime ≤ T) ≤ (h(z_0)+6σNT)/m` for every `m`, i.e. `0`; union over `T ∈ ℕ`: `lifetime = ⊤` a.s.
The noise space is `Fin N → C(ℝ≥0,Pos)` with `Measure.pi W`, the second marginal of `Pr (dirac ()) W` (`Measure.dirac_prod`, `Measure.map_snd_prod`). ∎ *Paper:* L142-150 and L1026-1035, two lines ("the energy is conserved by the drift").

## 9. Differences with the paper, real gaps, exponents, degenerate cases

### 9.1 Where the statement or argument differs from the paper

1. **Relabelling** (`dual_relabel`): an explicit lemma; the paper says "take `i` as origin".
2. **Torus weight** `∏ω(x_i)` (HIERARCHY) and `ŵ = ω(x_1)ω(x_2)e^{λ(…)}` on the torus in the first approach (paper: `ω = 1` on the torus; `ŵ` with `ω(x_1)` only).
3. **`r_*` for repulsion** (`rStarE`): the paper changes it only in `rem:rep`; here it is used throughout for `ε = 1` (HIERARCHY note).
4. **Itô formula → `dynkin_killed`** (`hier_stopped_ineq`): the paper applies Itô to `Φ(z,u)` with a bounded martingale integrand; here no stochastic integral is used.
5. **Masses weighted by `e^{-A_{ζ_1}}`** instead of probabilities of the paper's `ζ`; equivalence is `totalExit_eq` and `clock_survival`. The step `e^{-A_{ζ_1}} ≤ e^{-A_{mδ}}` (moves the weight to the mesh point) is not mentioned in the paper.
6. **Velocity mesh** statement in primed velocities `|V'_i| ≥ M√L - 4` (paper: `-3`; same argument, `-4` leaves room for `|B_0| ≤ 1` and the drift).
7. **Measurable `ζ` everywhere** (`stop_in_original_variables`): built from the regularised process, set to `0` on `{w(0) ≠ 0}`; the paper has only a.s. statements.
8. **`C³_b` modification** of `Φ` inside `r < r_*/2` (not mentioned in the paper; needed for `dynkin_*`, which assume `IsC3b`).
9. **Restriction to `¬Disc`** in the first approach (the paper writes "on `{ζ > 0}`"): the discarded mass `N^{-1/4}` is much larger than `d²`, so the restriction is essential, not cosmetic.

### 9.2 Real gaps (none blocking; each is a small lemma)

* **G1.** `dual_relabel` for `ι(0) ≠ 0` needs a `θ^{(i)}`-version of `nuH_exchangeable` (law of the frame centred at `i` equals `ν` after relabelling): same computation, 10-20 lines; to be added to HIERARCHY group D.
* **G2.** `hier_stopped_ineq` is not literally `hier_weak_ineq` (stopped value, datum restricted to `¬Disc`); it needs `dynkin_killed` for the restricted datum; `muK_zero_le` handles `¬Disc` inside `ν` and is consistent.
* **G3.** The torus reading of `‖·‖_*` (audit (d)): the lattice sum of the relative-variable integral; the proof is a 10-line `∑_n e^{-|n|/(2(p-1))} < ∞` computation, absent from the paper.
* **G4.** `exit_R_repulsive` uses the *favourable sign* of the potential (a variant of `dual_free_bound`, 10-20 lines inside the item).
* **G5.** The order of the choices `A_0 → M → A ≥ max(A_1, A_{0,m}) → T` (explicit in `exit_total`), implicit in the paper ("We choose `A, M`").
* **G6.** `energy_exit_prob`: `g(r) → ∞` uniformly on the torus for `ε = 1` and the smooth cutoff `Ψ_E`: elementary; the paper has no details.
* **G7.** `E sup|Λ_t|` does not occur in this blueprint (settled in ENDGAME).

### 9.3 Exponent table (computed; `p = 256`, `R = N^{-13/20}`, `D = N^{-3/8}`, `d_0 = 765/256 ≈ 2.988`)

| step | quantity | exponent of `N` | needs |
|---|---|---|---|
| discard pairs | `N²D⁶` | `-1/4` | |
| initial matching | `N³R⁶` | `-9/10` | |
| matching exit | `N^{3+3/p}R^{2d_0-1}√L` | `-571/2560 ≈ -0.223` | `p ≥ 138` |
| clock | `N^{1+1/p}R^{d_0-1}` | `-0.2876` | `p ≥ 59` |
| `Q` exit | `N^{2}(8C_1/A)^{⌈L⌉}R^{-1}` | `≤ -5` for `A ≥ 8C_1e^8` | `l = ⌈L⌉` |
| velocity | `N^4e^{-c_1M²L/2}` | `≤ -5` for `M² ≥ 18/c_1` | |
| first approach | `N²d² = 1/L` | `1/log N` | `lem:angular` |
| repulsion first hit | `N²√L r_*^{d_0-1}e^{-c'L²}` | super-polynomially small | |

### 9.4 Degenerate-case review

* `N < N_0`: all `ExitData` lemmas say `N_0 ≤ D.N`; `stop_in_original_variables` takes `ζ = 0` for small `N`. `N ≥ 3`: `log N > 0`, `failureRate > 0`.
* `k = 1` (velocity exit): `Aset` has no pair constraint, potential `B = 0`. `k = l+1 ≈ log N` (`Q` exit): `B = o(1)` only on `R`-separated sets, hence `potential_separated`; the number of tuples `≤ N^l` is matched exactly by the normalisation `N^{-l}`.
* `ν(univ) = 0` (empty restriction): everything is `0`; `ENNReal` subtraction in `totalExit` is exact since `μ^{(N)}_T(univ) ≤ ν(univ)`.
* `T = 0`: only the mesh point `m = 0`; the statements hold trivially. `T_0` large but fixed: constants depend on it only through the number of mesh points.
* Torus: `rd` is periodic; a hit has a lattice representative `y` (`hit_sign`); `θ = id`, `B_{0,eff} = 0`; audit in section 0.
* Wrong-sign checks: `ε = 1` has `g ≥ -C_g` (no `cL` term in `potential_on_Aset`) and `lem:angular` is not used; `ε = -1` uses `2cλ_0 ≤ 1` in `exit_M`, `exit_clock`. The sign enters `exit_R_*` and `rStarE`.
* Signs of weights: `Φ ≥ 0`, `ψ ≥ 0`, so dropping other exit contributions and `-W_2ψ ≤ 0` are legitimate (all nonnegative terms).

## 10. Mathlib / project names

Confirmed in earlier sessions: `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `Measure.map_apply`, `lintegral_map`, `Metric.infDist`, `Real.add_one_le_exp`, `ProbabilityTheory.expMeasure`, `Measure.pi`.
Project (confirmed in files): `VPFPChaos.oscSup`, `wiener_osc_tail_uniform` (`Infra/Wiener/MaxBound`), `AngularStatement`, `starInt`, `pairOp`, `dStar` (`Stops/AngularDefs`), `lt_lifetime_of_sep`, `solOf_eq_regSol`, `regSol_isParticleSol`, `pathMap_aemeasurable_of` (`Infra/ODE/Measurability`), `isParticleSol_unique` (`Setting/Sanity`), `RepulsionNoExplosionPart`, `failureRate`, `OccupationPart`.
To confirm when proving: `Metric.lipschitz_infDist_pt`, a one-sided-minimum derivative lemma, `Measure.map_snd_prod`, `Measure.dirac_prod`, `Metric.infDist_le_dist_of_mem`.

## 11. Corrections by the orchestrator (all entered above)

1. `exit_total`: order of the constants. `prop_weights` takes `A_0`, gives `(λ_0, C_0)`, then for `(A, M)` gives `(κ, C_s, C_A, T)`. So the discard constant `A_{0,m}` must come before `(λ_0, C_0)`, and `(A_1, M_1)` before `C_A`; the first version was circular when used. Order now: `A_{0,m}`; `l0, C0`; `A_1, M_1`; `M`; `CA, T0, Cs0`; `C, N_0`. `A_1` must still be taken `> A_0` by the user of the statement.
2. `first_approach_pair`, `exit_R_attractive`: the bound contains `∫_0^T`, so `C` depends on `T0`; `T0` now comes before `C`.
3. `energy_exit_prob`: hypothesis `z0 ∈ collisionFree`. Without it the statement is false: `g` has a default value at a collision, so the right side tends to `0` as `E → ∞` and the left side is `1`. In the proof, use the closed set `{ψ ≥ E}` with the continuous `ψ`, not `{h ≥ E}`, which need not be closed at collisions.
4. `stop_in_original_variables` (iv): `h` must also be invariant under a common shift of the velocities, since the marked process has velocities `V + B_0` and the dual bound is averaged over `B_0`. The uses (distances, relative velocities) satisfy this. `dual_relabel` keeps position translations only (same `B_0` in all frames).
5. `T` in `stop_in_original_variables`: replace the `T` of `prop_weights` by `min(T, log 2/κ)` to have `hT`.

### 11b. Corrections entered after the review of ENDGAME

6. `stop_in_original_variables` now has `StopExtras` (stopping time of `filt`, relabelling invariance, adaptedness of `solAt(t ∧ ζ)`, and `ζ = 0 ∨ ζ = ⊤ ∨ ζ < lifetime` for **every** sample point) as an extra conclusion (gap G-E1; compiled in `Stops.lean`).
7. New section T5: `FluxBound` and `DynkinPair` for the original process, with the signed flux inside the absolute value (gaps G-E2, G-E3).

### 11c. Decompositions of A3 and X2

* `harness/blueprint/lean/FirstApproachPlan.lean`: `first_approach_pair` proved from 28 lemmas (statements with `sorry`). **Correction:** the angular lemma does not bound the derivatives of `Φ` as `|u| → ∞`, so `Φ` cut only near `r = 0` need not be `C³_b`.
  The test function is also cut at `|u| ~ 2M√L + 1`. This does not change the argument: `|V_i - V_j| < 2M√L` before `ζ_1` and `≤ 2M√L` at `ζ_1`. The paper applies Itô's formula to a stopped process with bounded velocities, so there is no gap in the paper.
* `harness/blueprint/lean/ExitQPlan.lean`: `exit_Q` proved from 38 lemmas.
