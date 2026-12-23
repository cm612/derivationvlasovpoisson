# HIERARCHY: definitions of Section 3.1 and `prop:weights` (paper L331-523)

Scope: `VPFP-rev1.tex` L331-523 (scales, stops, change of origin, hierarchy, `prop:weights`), up to and including the dual form
`eq:dual` (L526-530). The exit estimates after L525 (probability of each exit) belong to a later blueprint and consume only
`prop_weights`, `dual_estimate`, `frame_shift` and the definition of `Good`/`ζ_1` below.
Scratch file: `scratch/blueprint/Hierarchy.lean` (namespace `VPFPChaos.Blueprint.Hier`; imports the scratch file `Dynkin`, so it compiles
with `LEAN_PATH=$LEAN_PATH:$PWD/scratch/blueprint`; `sorry` only). Every statement below is copied from it.
Conventions: `p = 256`, `p' = 256/255`; `L = log N`; constants `C` depend on `I` (`σ, c, geometry`), `A_0, A, α, M_α, Λ`, never on `N, k, ρ_0, t`.

## 0. Plan, design decisions, what is not in the paper

* **No exponential variable among the marks.** The clock of the paper (stop when `∫W_N` reaches `Exp(1)`) is averaged out *at once*:
  `survMeasure` (DYNKIN D10) is the unnormalised law with density `e^{-A_t} 1_{t<ζ_1}`, and `clock_survival` identifies it with the paper's
  `{t < ζ}`, `ζ = ζ_1 ∧ clock`. So `ζ` of the paper is `ζ_1` plus the clock; every statement about `g_k` is a statement about `muK`.
* **The frame change is done at the level of the datum.** We never construct the original process: the regularised process `Zr` is started
  from `θ(z_0, Y, B_0)` (marks `(z_0', B_0)`), and the stops that concern the original velocities use `V' - B_0` (`Good`). The torus has
  `θ = id`, `B_0eff = 0`. `frame_shift` (ℝ³) records that this *is* the paper's `eq:frame` (needed by the later blueprint for exits).
  "By symmetry any particle can play the role of label 1": apply the results to the datum permuted by a transposition (`μ_N = f_in^{⊗N}` is
  permutation invariant); no extra lemma.
* **`g_k` as a density.** The paper's `g_k(t)` is `rnDeriv (muK … t) volume`. Why it exists: group B (antilipschitz flow of the regularised
  system for fixed noise + bounded density of the datum on the retained ball), so before the energy argument `g_k` is bounded with compact
  support and `Y_k < ∞` a priori. The passage `ρ_0 → ∞` is the monotone lemma `Ynorm_iSup_le` (where `μ ≪ dz` is *proved* from the
  `L^p(w)` bound, not assumed).
* **`ν` is a finite, not a probability measure** (`nuH` restricts the positions to `B_{ρ_0}` and does not renormalise, L489). DYNKIN's lemmas
  are stated for `[IsProbabilityMeasure ν]`. Take the option: apply them to `ν/ν(univ)` and multiply by `ν(univ)` (all of D8-D10 are linear
  in `ν`); if `ν(univ) = 0` everything is `0`. No change to DYNKIN.md.
* **Regularisation.** Process `Zr` = regularised system with `Kt` (`RegKernel`, `ρ = r_*/2`, DYNKIN D11). Before `ζ_1` all pair distances
  exceed `r_*`, so `Kt = K` there (`regProcess_eq_solOf`), and `forceReg` is the true force. The weight `w_k`, the drift `b` and `W_k`
  used inside the energy inequality are the regularised ones (smooth/Lipschitz/bounded); they agree with the true ones on the support of
  `g_k` (a.e.), because `g_k(t) = 0` a.e. outside `{all pair distances > r_*}` (`t < ζ_1 ⇒ Good`). The statements `hier_weak_ineq` and
  `energy_inequality` are written with the *true* (singular) objects resp. the regularised ones accordingly; the glue is item P1 below.
* **Where the paper is imprecise / differs** (everything is also in section 7):
  (i) `Q_i` has the term `j = i` (`Q(0) = D^{-2}`, contributes `N^{-1/4}`), as in the paper's formula; (ii) the stop "`r_ij ≤ r_*`, `|V_i| ≥ M√L`,
  `Q_i ≥ A`, two neighbours within `R`" is the first exit from the *open* set `Good`, i.e. a hitting time of a closed set (D6), and it is `0`
  when the datum is outside `Good` or in the discard; (iii) the constant in the energy inequality is not sharp (`p(p-1)/(2σ)+p/2` instead of
  `p(p-1)/(4σ)+p/2`); (iv) `Y_k' ≤ …` is used only in integrated form `Y_k(t)-Y_k(s) ≤ ∫_s^t …` (this is all the paper's argument gives).

* **Torus lift (deviation from the paper, coordinator correction).** Positions on the torus are lifted to `ℝ³` (the paths are not wrapped and `K`, `g` are
  `ℤ³`-periodic), so a weight in *one* position (`ω = 1` on the torus, as in the paper) makes `∫_{ℝ³}|K(x_i−y)|^{p'}(w_k/w_{k+1})^{1/(p−1)}dy` diverge (infinitely many
  cells) and `𝒰` has infinite measure. We take `w_k = ∏_{i≤k} ω(x_i) e^{λH_k}` on the torus (`omegaFac`), `ω(x) = e^{√(1+|x|²)}`, and `w_k = ω(x_1)e^{λH_k}` on `ℝ³`.
  Consequences: (a) flux: the factor `ω(y)^{-1/(p-1)}` makes the sum over cells converge, and `|𝒰 ∩ cell| ≲ N^{-2}` in each cell (`ω` varies by a bounded factor
  on a cell); (b) bracket: transport costs `∑_i |v_i|` instead of `|v_1|`, absorbed by `−λ∑|v_i|²` at cost `C k`; `weight_bracket_bound` is stated with `∑_i ‖v_i‖`
  for both geometries; (c) initial estimate: on the torus the positions start in the cell and `θ = id`, so `∏ω ≤ C^k`; (d) `dual_estimate` is stated with the same `w_k`.
  All other integrals over `ℝ³` or `ℝ^{3k}` in this blueprint are over *transformed* variables (`ℝ³` case, weight in `x_1`) or carried by the cell plus a bounded displacement
  (compact `𝒦` in `muK_density`), hence finite; the LIMIT blueprint works with densities carried by the cell and the periodic extension `perExt`, which has no such problem.

* **`r_*` depends on the sign (added when writing STOPS).** The paper uses `r_* = (NL)^{-1}` and changes it to `(NL²)^{-1}` for `ε = 1` in `rem:rep` only. All
  HIERARCHY statements are insensitive to the numerical value: it enters through `Good`, `ρ = r_*/2` and `hsupp`; the potential lower bound `g ≥ −c/r − C_geom` with `r > r_*`
  (cost `2cL` on `𝒰`) is used only for `ε = −1`, for `ε = 1` one has `g ≥ −C_geom`. In the Lean file `rStarE N ε` is used (`Good`, `zeta1`, `muK`, … take `ε` first, `I.ε` in the statements);
  `rStar N = (NL)^{-1}` is kept for `ε = −1` (and in `Stops/Angular`).

### Independent groups (for different writers)

* **S** (scales, `Good`, `row_bound`, `isStopTime_zeta1`): needs only D6; independent of everything else.
* **B** (`regSol_antilipschitz`, `regSol_preimage_volume_le`, `isRegProcess_eq_regSol`, `muK_density`, `muK_measurable_coe`, `frame_shift`): needs D11 + Lebesgue/Hausdorff measure facts; independent of E, W, F, I, G.
* **D** (`muK_zero_le`, `Ynorm_mono`, `nuH_exchangeable`, `hier_weak_ineq`): needs DYNKIN D9/D10/D11, S.
* **E** (`pow_increment_le`, `energy_inequality`): pure analysis, no probability, no `Interaction`; independent of all others. Biggest item.
* **W** (`weight_bracket_bound`): pure algebra/inequalities; independent.
* **F** (`flux_bound`): pure inequalities on `ℝ^{3k}`; independent (needs only `Qf`, `rd`, `Hk`).
* **I** (`initial_Y_bound`): independent (Minkowski integral inequality: see LIMIT.md `minkowski_integral`, group G0 there, shared statement).
* **G** (`logistic_bound`, `gronwall_int`, `descending_comparison`, `Ynorm_iSup_le`): independent, elementary.
* **P** (`Y_ineq`, `prop_weights`, `dual_estimate`): assembly, needs everything.

## 1. Scales, stops, change of origin (paper L331-380)

### S0. Definitions

```lean
/-- `L = log N`. -/
noncomputable def Lg : ℝ := Real.log N

```

```lean
/-- `r_* = (N L)^{-1}`. -/
noncomputable def rStar : ℝ := ((N : ℝ) * Real.log N)⁻¹

```

```lean
/-- `R = N^{-13/20}`. -/
noncomputable def Rr : ℝ := (N : ℝ) ^ (-(13 / 20 : ℝ))

```

```lean
/-- `D = N^{-3/8}`. -/
noncomputable def Dd : ℝ := (N : ℝ) ^ (-(3 / 8 : ℝ))

```

```lean
/-- `Q(r) = (r ∨ D)^{-2}`. -/
noncomputable def Qf (r : ℝ) : ℝ := (max r (Dd N)) ^ (-(2 : ℝ))

```

`rd G x y` is the spatial distance modulo the lattice (`infDist (x-y) G.periods`, equal to `|x-y|` for `periods = {0}`; for `ℤ³` it is the
usual torus distance, `≤ √3/2`). `periods` is closed, nonempty, so `infDist` is attained and `rd = 0 ↔ x - y ∈ periods`.

```lean
/-- Spatial distance of two positions, modulo the periods (`|x - y|` on `ℝ³`, distance to `ℤ³` of `x - y` on the torus). -/
noncomputable def rd (G : Geometry) (x y : Pos) : ℝ := Metric.infDist (x - y) G.periods

```

```lean
/-- `Q_i = N^{-1} ∑_{j=1}^N Q(r_ij)` (the sum includes `j = i`, `Q(0) = D^{-2}`, as in the paper). -/
noncomputable def Qi (G : Geometry) (N : ℕ) (z : Config N) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, Qf N (rd G (z i).1 (z j).1)

```

```lean
/-- `U_ij = 1/(N r_ij)`. -/
noncomputable def Uij (G : Geometry) (N : ℕ) (x y : Pos) : ℝ := ((N : ℝ) * rd G x y)⁻¹

```

```lean
/-- `W_k = C_* ∑_{i<j≤k} U_ij 1_{r_ij ≤ R}` on the first `k` particles (denominator `N`). -/
noncomputable def Wk (G : Geometry) (N k : ℕ) (Cs : ℝ) (z : Fin k → Phase) : ℝ :=
  Cs * ∑ i, ∑ j, if i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0

```

```lean
/-- Velocity shift `B_0` of the frame change (`0` on the torus, where the frame is the identity). -/
def B0eff (G : Geometry) (B0 : Pos) : Pos := if G = .torus then 0 else B0

```

`Good` is the open set on which the process lives before `ζ_1` (`<` in all four conditions, exactly the complement of the stop):

```lean
/-- The *good* configurations (paper L355-361), in the transformed variables with the mark `B_0`
(the stops concern the original velocities `V = V' - B_0`): all pairs `r_ij > r_*`,
`|V_i| < M √L`, `Q_i < A`, and the edges of length `≤ R` form a matching (no particle has two
neighbours within `R`). It is an open set. -/
def Good (ε : ℝ) (G : Geometry) (N : ℕ) (M A : ℝ) (B0 : Pos) (z : Config N) : Prop :=
  (∀ i j, i ≠ j → rStarE N ε < rd G (z i).1 (z j).1) ∧
  (∀ i, ‖(z i).2 - B0eff G B0‖ < M * Real.sqrt (Lg N)) ∧
  (∀ i, Qi G N z i < A) ∧
  (∀ i j j', j ≠ i → j' ≠ i → j ≠ j' →
    ¬ (rd G (z i).1 (z j).1 ≤ Rr N ∧ rd G (z i).1 (z j').1 ≤ Rr N))

```

```lean
/-- Initial discard (paper L350-354): some `Q_i ≥ A_0` or some pair at distance `≤ D²`. -/
def Disc (G : Geometry) (N : ℕ) (A0 : ℝ) (z : Config N) : Prop :=
  (∃ i, A0 ≤ Qi G N z i) ∨ ∃ i j, i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Dd N ^ 2

```

### S1. `rd_continuous`, `good_isOpen`, `disc_isClosed`  (30-50 lines, Mathlib: `Metric.continuous_infDist_pt`, `continuous_finset_sum`, `Continuous.min`)

```lean
theorem rd_continuous (G : Geometry) : Continuous fun q : Pos × Pos => rd G q.1 q.2 := by sorry
```

```lean
theorem good_isOpen (ε : ℝ) (G : Geometry) (N : ℕ) (M A : ℝ) (B0 : Pos) :
    IsOpen {z : Config N | Good ε G N M A B0 z} := by sorry
```

```lean
theorem disc_isClosed (G : Geometry) (N : ℕ) (A0 : ℝ) : IsClosed {z : Config N | Disc G N A0 z} := by sorry
```

*Proof.* `rd` is continuous (`Metric.infDist` is 1-Lipschitz in the first argument). `Qf N` is continuous (`max r D` is continuous and `≥ D > 0` when `N ≥ 1`, so `rpow (-2)` is continuous there). **Degenerate case:** for `N = 0`, `D = 0^{-3/8} = 0` (junk value), `Qf = (r ∨ 0)^{-2}` is discontinuous at `r = 0`. For `N = 0`, `Config 0` is a point and both sets are trivially open/closed, so the statements are true as written; only the proof splits `N = 0` / `N ≥ 1`.
`Good` is a finite intersection of strict inequalities between continuous functions (the matching condition is `¬(a ≤ R ∧ b ≤ R)` = `a > R ∨ b > R`, open);
`Disc` is a finite union of non-strict inequalities, closed. ∎

### S2. `row_bound`  (paper `eq:row`, 40-70 lines)

```lean
/-- **eq:row** (paper L367-369): on `Good`, `∑_{j ≠ i, r_ij ≥ R} U_ij ≤ 1 + A` (`1/r ≤ Q(r)` for `D² ≤ r ≤ 1`, `R ≥ D²`,
terms with `r > 1` are at most `1/N` each; on the torus `r ≤ √3/2 < 1`). -/
theorem row_bound (ε : ℝ) (G : Geometry) {N : ℕ} {M A : ℝ} {B0 : Pos} {z : Config N} (hz : Good ε G N M A B0 z) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, (if Rr N ≤ rd G (z i).1 (z j).1 then Uij G N (z i).1 (z j).1 else 0) ≤ 1 + A := by
  sorry
```

*Proof.* On `Good`: `Q_i < A` and `1/r ≤ Q(r)` for `D² ≤ r ≤ 1` (`r ≥ D`: `Q = r^{-2} ≥ r^{-1}` as `r ≤ 1`; `D² ≤ r ≤ D`: `Q = D^{-2} ≥ r^{-1}` since
`r ≥ D²`). For `j` with `r_ij ≥ R ≥ D²` (`N^{-13/20} ≥ N^{-3/4}`: true for `N ≥ 1`) and `r_ij ≤ 1`: `U_ij = 1/(N r) ≤ Q(r)/N`; the sum of these is
`≤ Q_i < A`. For `r_ij > 1`: `U_ij < 1/N`, at most `N` terms: `≤ 1`. Total `≤ A + 1`. Torus: `r ≤ √3/2 < 1`, no second case.
Degenerate: `N = 0` no terms; `A < 0` impossible on `Good` as `Q_i ≥ 0` (then `Good` is empty, the statement is vacuous). ∎

### S3. `isStopTime_zeta1`  (60-100 lines; DYNKIN D6)

```lean
/-- The stop `ζ_1`: `0` on the initial discard, otherwise the first time the (regularised, hence global) process leaves `Good`. -/
noncomputable def zeta1 (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N) : ℝ≥0∞ :=
  open Classical in
  if Disc G N A0 (Zr 0 p) then 0
  else ⨅ (t : ℝ≥0) (_ : ¬ Good ε G N M A p.1.2 (Zr t p)), (t : ℝ≥0∞)

```

```lean
/-- The stop `ζ_1` is a stopping time (D6: the hitting time of the closed set `¬Good(B_0)`, whose section depends measurably
on the mark `B_0`: `infEDist z (S b)` is lower semicontinuous in `b` for a jointly closed set in a proper space; the initial-discard case is `ℱ_0`-measurable). -/
theorem isStopTime_zeta1 (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t)) :
    IsStopTime (zeta1 I.ε A0 A M I.geom Zr) := by sorry
```

*Proof.* Same as D6, with the mark-dependent closed set `S(u) = (Good(B_0(u)))ᶜ` (jointly closed in `(z, B_0)`: complement of the jointly open set).
`Metric.infEDist z (S b)` is then lower semicontinuous in `b`, hence Borel. The discard branch is an `ℱ_0`-measurable event (`Disc` is closed, `Zr 0` is `ℱ_0`-measurable) on which `ζ_1 = 0`;
`{ζ_1 ≤ t} = {Disc(Zr 0)} ∪ ({¬Disc(Zr 0)} ∩ {hitting ≤ t})`, a union of `ℱ_t`-measurable sets, so `ζ_1` is a stopping time. (The branch cannot be absorbed into the hitting
time: `Disc` is not contained in `¬Good`.) ∎

### S4. The clock and the killing rate

```lean
/-- The killing rate `W_N` of the clock, truncated at a level it never reaches before `ζ_1` (matching ⇒ `W_N ≤ C_* N L`). -/
noncomputable def cW (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N) (u : ℝ≥0) (p : Samp (UH N) N) : ℝ :=
  min (Wk G N N Cs (Zr u p)) (Cs * (N : ℝ) ^ 2 * Lg N)

```

```lean
/-- `A_t = ∫_0^{t ∧ ζ_1} W_N(Z_s) ds`; the clock rings at the first `t` with `A_t ≥ e`. -/
noncomputable def Aint (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N) (t : ℝ≥0) (p : Samp (UH N) N) : ℝ :=
  open Classical in
  ∫ u in (0 : ℝ)..(t : ℝ), (if live (zeta1 ε A0 A M G Zr p) u then cW Cs G Zr u.toNNReal p else 0)

```

`cW` is `W_N` truncated at `C_* N² L` (so that `KillRate` holds with `Cc = C_* N² L`; before `ζ_1` the matching gives `W_N ≤ C_* N L`, so the
truncation is inactive: `W_N ≤ C_* ∑_i max_j U_ij 1 ≤ C_* N · (1/(N r_*)) = C_* N L`). Measurability/progressivity of `c` and adaptedness of `A_t` are the
`KillRate.meas/A_adapted` fields, immediate from continuity of `Zr`.

### S5. The marks, the frame change, `muK`

```lean
/-- Marks `(z_0', B_0)`: the transformed initial datum and the velocity shift (kept to express the stops through the
original velocities). The exponential clock of the paper is *not* a mark: it is averaged out at once by `clock_survival`
(`survMeasure` carries the density `e^{-A_t} 1_{t<ζ_1}`). -/
abbrev UH (N : ℕ) : Type := Config N × Pos

```

```lean
/-- The frame change of the initial datum (paper `eq:frame` at `t = 0`): `X_i' = X_i - X_1(0) + Y`, `V_i' = V_i + B_0`;
the identity on the torus. -/
noncomputable def theta (z : Config N) (Y B0 : Pos) : Config N :=
  if I.geom = .torus then z else fun i => ((z i).1 - (z 0).1 + Y, (z i).2 + B0)

```

```lean
/-- The normalised uniform measure on the unit ball of `ℝ³`. -/
noncomputable def unifBall : Measure Pos :=
  (volume (Metric.ball (0 : Pos) 1))⁻¹ • volume.restrict (Metric.ball (0 : Pos) 1)

```

```lean
/-- The law of the marks: from `μ_N` restricted to positions in the ball `B_{ρ_0}` (not renormalised, paper L489-490), `Y, B_0`
independent uniform on the unit ball. A finite (not probability) measure of mass `≤ 1`; the Dynkin lemmas are linear in `ν`
(statement change to be made in D1-D11: `[IsFiniteMeasure ν]`, or normalise and multiply by the mass at the end). -/
noncomputable def nuH (μN : Measure (Config N)) (ρ0 : ℝ) : Measure (UH N) :=
  ((μN.restrict {z | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod (unifBall.prod unifBall)).map
    (fun q => (theta I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2))

```

```lean
/-- The first `k` particles of the process, frozen at `ζ_1`. -/
noncomputable def Zk (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N) {k : ℕ} (hk : k ≤ N) (t : ℝ≥0)
    (p : Samp (UH N) N) : Fin k → Phase :=
  fun i => Zr (stopT (zeta1 ε A0 A M G Zr p) t) p (Fin.castLE hk i)

```

```lean
/-- `g_k(t) dz`: the unnormalised law of the first `k` particles of the transformed system on `{t < ζ}`, `ζ = ζ_1 ∧ clock`
(clock averaged out, `clock_survival`). -/
noncomputable def muK (G : Geometry) (ν : Measure (UH N)) (W : Measure C(ℝ≥0, Pos)) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    {k : ℕ} (hk : k ≤ N) (t : ℝ≥0) : Measure (Fin k → Phase) :=
  survMeasure ν W (zeta1 ε A0 A M G Zr) (Zk ε A0 A M G Zr hk) (Aint ε A0 A M Cs G Zr) t

```

```lean
/-- **Frame change** (paper `eq:frame`, `ℝ³`): the regularised process started from `θ(z_0, Y, B_0)` is the pathwise shift
`X' = X - X_1(0) + Y + t B_0`, `V' = V + B_0` of the process started from `z_0` (same noise). Both solve the same Lipschitz
system (the force depends on differences only, so it is unchanged, `dX' = (V + B_0) dt`); uniqueness (Gronwall) gives equality.
On the torus `θ = id` and there is nothing to prove. This is how the stops, written for the original velocities, are expressed
through the transformed process (`Good` uses `V' - B_0`), and how the exit estimates of the later blueprint come back to the original system. -/
theorem frame_shift {U' : Type} [MeasurableSpace U'] {I : Interaction} {N : ℕ} [NeZero N] (hG : I.geom = .whole) {Kt : Pos → Pos}
    (z0 : U' → Config N) (Y B : U' → Pos) {ν' : Measure U'} {W : Measure C(ℝ≥0, Pos)}
    {Zr0 Zr1 : ℝ≥0 → Samp U' N → Config N} (h0 : IsRegProcess Kt z0 I.σ ν' W Zr0)
    (h1 : IsRegProcess Kt (fun u => theta I N (z0 u) (Y u) (B u)) I.σ ν' W Zr1) :
    ∀ᵐ p ∂(Pr ν' W), ∀ (t : ℝ≥0) (i : Fin N), Zr1 t p i =
      (((Zr0 t p i).1 - (z0 p.1 0).1 + Y p.1 + (t : ℝ) • B p.1), (Zr0 t p i).2 + B p.1) := by sorry
```

*Proof of `frame_shift`* (40-80 lines): the shifted process `Zs_t := (X - x_1(0) + Y + tB_0, V + B_0)` satisfies the integral equations of
`IsRegProcess` for the datum `θ(z_0,Y,B_0)` (position: `∫ (V + B_0)`; velocity: `forceReg` depends on differences, noise unchanged), is continuous and adapted
(`Y, B_0` are `ℱ_0`-measurable). Uniqueness for the globally Lipschitz system with additive noise (Gronwall on the difference of two solutions, for each
fixed noise path) gives the pathwise equality `Zr1 = Zs`. ∎

## 2. Existence and regularity of `g_k` (group B, "why is `g_k` a density")

### B1. `regSol_antilipschitz`, `regSol_preimage_volume_le`, `isRegProcess_eq_regSol`  (40-90 lines in total; items of `Infra/ODE/RegFlow.lean`)

```lean
/-- **Antilipschitz flow** (replaces the bi-Lipschitz flow; no backward flow is needed). For a globally `L`-Lipschitz force `F` and fixed noise
`w`, the map `z_0 ↦ regSol c F w z_0 t` (positions and velocities of the regularised system, `Infra/ODE/RegFlow.lean`) satisfies
`dist (Φ z) (Φ z') ≥ e^{-(1+L)t} dist z z'`: the two shifted solutions `Ξ, Ξ'` of the *same* non-autonomous ODE `Ξ' = regField(t,Ξ)` satisfy
`dist(Ξ_t, Ξ'_t) ≥ dist(Ξ_0, Ξ'_0) e^{-(1+L)t}` (Gronwall run backwards between two existing solutions, `dist_le_of_trajectories_ODE`
applied to `s ↦ Ξ_{t-s}`, `Ξ'_{t-s}`), and `regSol` differs from `solODE` by the same noise shift for both. -/
theorem regSol_antilipschitz {N : ℕ} {L : ℝ≥0} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F) (c : ℝ)
    (w : Fin N → C(ℝ≥0, Pos)) {t : ℝ} (ht : 0 ≤ t) :
    AntilipschitzWith (Real.toNNReal (Real.exp ((1 + (L : ℝ)) * t))) (fun z0 : Config N => regSol c F w z0 t) := by sorry
```

*Proof.* `regSol c F w z_0 t` is `(X(t), Y(t) + noise(t))` where `Ξ = (X,Y) = solODE c F w z_0` solves `Ξ' = regField(t, Ξ)` (existing in `RegFlow.lean`: `solODE_spec`);
for two initial points the noise shift is the same, so `dist(regSol z, regSol z') = dist(Ξ_t, Ξ'_t)` up to the common shift of the second component, i.e. exactly `dist(Ξ_t, Ξ'_t)`
(the shift cancels in the difference; same bookkeeping as in `regSol_dist_le`). Apply the Gronwall lemma `dist_le_of_trajectories_ODE` (already used in `solODE_unique`) to the
reversed trajectories `s ↦ Ξ_{t−s}`, `Ξ'_{t−s}`, which solve the reversed ODE `-regField(t-s, ·)`, Lipschitz with constant `1 + L` (`regField_lipschitz`): `dist(Ξ_0, Ξ'_0) ≤ e^{(1+L)t} dist(Ξ_t, Ξ'_t)`.
No backward *existence* is needed: both curves are given. `AntilipschitzWith K f` is `∀ x y, edist x y ≤ K * edist (f x) (f y)`. ∎

```lean
/-- Consequence used for the density (Hausdorff measure of preimages: `AntilipschitzWith.hausdorffMeasure_preimage_le`, confirmed:
`μH[d] (f ⁻¹' s) ≤ K^d μH[d] s`; and `μH[6N] = c_{6N} • volume` on `Config N` by uniqueness of Haar measure, `isAddHaarMeasure_hausdorffMeasure`):
the law of `Φ_{w,t}(z_0')` has a density `≤ c_N K^{6N} ×` (density bound of the law of `z_0'`). -/
theorem regSol_preimage_volume_le {N : ℕ} {L : ℝ≥0} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F) (c : ℝ)
    (w : Fin N → C(ℝ≥0, Pos)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Cv : ℝ≥0∞, Cv ≠ ⊤ ∧ ∀ s : Set (Config N), MeasurableSet s →
      volume ((fun z0 : Config N => regSol c F w z0 t) ⁻¹' s) ≤ Cv * volume s := by sorry
```

*Proof.* `AntilipschitzWith.hausdorffMeasure_preimage_le` (confirmed: `μH[d] (f ⁻¹' s) ≤ K^d μH[d] s`) with `d = finrank = 6N`; on the finite-dimensional normed space `Config N`,
`μH[6N]` is an additive Haar measure (instance `isAddHaarMeasure_hausdorffMeasure`), so `μH[6N] = c • volume` with `c ∈ (0,∞)` by uniqueness of Haar measure
(`Measure.addHaarMeasure_unique`; name to confirm), whence `Cv = c^{-1}c·K^{6N}`-type constant. Measurability of `f = Φ_{w,t}` follows from continuity (`regPath_continuous`). ∎

```lean
/-- The regularised process is `regSol` for the noise path, pathwise (uniqueness of the Lipschitz ODE: `solODE_unique`). -/
theorem isRegProcess_eq_regSol {Kt : Pos → Pos} {ρ : ℝ} (hK : RegKernel (I := I) ρ Kt) {U' : Type} [MeasurableSpace U']
    (z0 : U' → Config N) (ν' : Measure U') (W' : Measure C(ℝ≥0, Pos)) (Zr' : ℝ≥0 → Samp U' N → Config N)
    (h : IsRegProcess Kt z0 I.σ ν' W' Zr') :
    ∀ᵐ p ∂(Pr ν' W'), ∀ t : ℝ≥0, Zr' t p = regSol (Real.sqrt (2 * I.σ)) (forceReg Kt N) p.2 (z0 p.1) (t : ℝ) := by sorry
```

*Proof.* The integral equations of `IsRegProcess` for `(X, V)` become, for `Y = V - noise`, the ODE `Ξ' = regField(t,Ξ)` (this is how `regSol_position`/`regSol_velocity` in `RegFlow.lean` were obtained,
in the converse direction); `solODE_unique` identifies `Ξ`. The noise increment is `p.2`-measurable, and `w 0 = 0` for `W^{⊗N}`-a.e. `w` (`wiener_ae_zero`, confirmed in `OnePath.lean`) makes `noise(t) = √(2σ)w(t)`. ∎

### B2. `muK_density`  (100-160 lines)

```lean
/-- **`g_k(t)` exists, is bounded and compactly supported** (the answer to "why is `g_k` a density"): `μ^{(k)}_t ≪ dz`, with a bounded
density vanishing outside a compact set `𝒦` (depending on `N, ρ_0, M, A, T` but not on `t ∈ [0,T]`). Proof: before `ζ_1` all
original velocities are `< M√L` and positions in `B_{ρ_0} + t(M√L)`; the law of the transformed datum is bounded by `Λ^N vol(B_{ρ_0})`
(sup of `f_in^{⊗N}` times the ball factor, integrating out `x_1`, `Y`, `B_0`); `Z_t = Φ_w(z_0')` with `Φ_w` bi-Lipschitz, so the law of `Z_t`
has density `≤ Λ^N vol(B) Lf^{6N}` (`LipschitzWith` image of Lebesgue measure: `volume (Ψ '' s) ≤ Lf^{6N} volume s`); restrict to `{t < ζ}`
(density below the same bound, weight `e^{-A_t} ≤ 1`), marginalise over the compact set `𝒦` for the first `k` coordinates. -/
theorem muK_density {ρ : ℝ} (hK : RegKernel I ρ Kt) (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {Λ : ℝ} {μN : Measure (Config N)} {ρ0 : ℝ} (hμ : μN ≤ ENNReal.ofReal Λ • (volume : Measure (Config N)))
    (hν : ν = nuH I N μN ρ0) {k : ℕ} (hk : k ≤ N) (T : ℝ≥0) :
    ∃ (Cg : ℝ) (𝒦 : Set (Fin k → Phase)), IsCompact 𝒦 ∧ ∀ t ≤ T, muK I.ε A0 A M Cs I.geom ν W Zr hk t ≪ volume ∧
      ∀ᵐ z, (muK I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z ≤ ENNReal.ofReal Cg ∧
        (z ∉ 𝒦 → (muK I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z = 0) := by sorry
```

*Proof* (the paper's L483-489).
1. *Density of the datum.* `ν = map (z,Y,B_0) ↦ (θ(z,Y,B_0), B_0)` of `μ_N|_{B_{ρ_0}} ⊗ unif ⊗ unif` with `μ_N ≤ Λ vol` (`Λ = ‖f_in‖_∞^N` in the application). The law of `θ`
has `vol`-density `≤ Λ vol(B_{ρ_0}^{...})·|B_1|^{-2}`: given `(Y, B_0, x_1)` the map `z ↦ θ(z)` is a translation of `Config N` (Lebesgue preserving: `measurePreserving_add_right`),
and `Y = x_1'` is read off from the transformed first position, so only the integral over `x_1 ∈ B_{ρ_0}` remains: density `≤ Λ |B_1|^{-2} |B_{ρ_0}|`. Torus: `θ = id`, density `≤ Λ`.
2. *Push forward.* By `isRegProcess_eq_regSol` the transformed process is `Φ_{w,t}(z_0')` with `Φ_{w,t} = regSol …` (`regSol_antilipschitz`, constant `K = e^{(1+L_{Kt})T}`). For a Borel set `s`:
`P(Φ_{w,t}(z_0') ∈ s) = P(z_0' ∈ Φ_{w,t}⁻¹ s) ≤ Λ' volume(Φ_{w,t}⁻¹ s) ≤ Λ' C_v volume(s)` by `regSol_preimage_volume_le` (`C_v` independent of `w` and `t ≤ T`). Fubini over the noise
(`Pr = ν ⊗ W^{⊗N}`; `(w,z) ↦ Φ_{w,t}(z)` jointly measurable, continuity in both): the law of `Z_t` is `≤ Λ' C_v · volume`; restrict to `{t < ζ_1}` and multiply by `e^{-A_t} ≤ 1`: the density bound persists.
(No bi-Lipschitz or backward flow is used.)
3. *Compact support.* On `{t < ζ_1}`: `|V_i'| ≤ M√L + 1`, `|X_i'| ≤ 2ρ_0 + 1 + T(M√L + 1)` (positions move at speed `≤ M√L` in the original frame, `|X_1(0)|,|X_i(0)| ≤ ρ_0`;
torus: unwrapped positions, same bound). So the `N`-point measure is carried by a fixed compact `𝒦_N`; the first-`k` marginal has density `≤ Cg vol(𝒦_N slice)`, carried by the projection of `𝒦_N`.
4. *Absolute continuity* follows from the density bound. ∎

```lean
/-- **Measurability in time** (needed to pick a jointly measurable density: `Kernel.rnDeriv`, whose sections are a.e. the `rnDeriv` of each `μ_t`).
`t ↦ muK … t s` is measurable: the integrand `(t,p) ↦ 1_{t<ζ_1(p)} e^{-A_t(p)} 1_s(Z_{t∧ζ_1}(p))` is jointly measurable
(continuous paths, `{(t,p) : t < ζ_1 p}` measurable as `ζ_1` is measurable) and one applies `Measurable.lintegral_prod_right'`. -/
theorem muK_measurable_coe {ρ : ℝ} (hK : RegKernel I ρ Kt) (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {k : ℕ} (hk : k ≤ N) {s : Set (Fin k → Phase)} (hs : MeasurableSet s) :
    Measurable fun t : ℝ≥0 => muK I.ε A0 A M Cs I.geom ν W Zr hk t s := by sorry
```

*Proof.* Joint measurability of `(t,p) ↦ 1_{t<ζ_1 p} e^{-A_t p} 1_s(Zk t p)` (continuity of `Zk`, `A` in `t`; `{(t,p): t < ζ_1 p}` is measurable since `ζ_1` is measurable
and `t ↦ ⊤`-comparison is monotone), then `Measurable.lintegral_prod_right'` and `lintegral_map`. (≈40 lines.) Consequence used in P: `t ↦ muK … t` is a kernel; Mathlib's
`ProbabilityTheory.Kernel.rnDeriv` (confirmed, with `Kernel.measurable_rnDeriv`, `Kernel.rnDeriv_eq_rnDeriv_measure`) gives a jointly measurable `g(t,z)` whose `t`-sections are a.e. the
`rnDeriv` of `μ_t` (all that `Ynorm` and the energy inequality see). The kernel needs `IsFiniteKernel` (uniformly finite: total mass `≤ ν(univ)`) and `Kernel.rnDeriv` needs `CountableOrCountablyGenerated`
(true on `ℝ^{6k}`).

## 3. The weak hierarchy (group D; Dynkin consequences in the form `eq:marginal` needs)

### D1. Three small lemmas (50-100 lines in total)

```lean
/-- The first-`k` marginal of the retained initial law (restricted to `B_{ρ_0}`, minus the discard `Disc`), not renormalised. -/
noncomputable def initMarg (I : Interaction) (N : ℕ) [NeZero N] (A0 : ℝ) {k : ℕ} (hk : k ≤ N) (μN : Measure (Config N)) (ρ0 : ℝ) :
    Measure (Fin k → Phase) :=
  ((nuH I N μN ρ0).restrict {u | ¬ Disc I.geom N A0 u.1}).map (fun u i => u.1 (Fin.castLE hk i))

```

```lean
/-- At time `0` the survival measure is dominated by the retained initial law (`e^{-A_0} = 1`, `1_{0 < ζ_1} ≤ 1_{¬Disc}`, `Zr 0 = z_0'`). -/
theorem muK_zero_le {Kt : Pos → Pos} {A0 A M Cs : ℝ} {ν : Measure (UH N)} {W : Measure C(ℝ≥0, Pos)}
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (hW : IsWienerMeasure W) {μN : Measure (Config N)} {ρ0 : ℝ} (hν : ν = nuH I N μN ρ0) {k : ℕ} (hk : k ≤ N) :
    muK I.ε A0 A M Cs I.geom ν W Zr hk 0 ≤ initMarg I N A0 hk μN ρ0 := by sorry
```

```lean
/-- Monotonicity of `Y_k` in the measure (`rnDeriv` is monotone a.e. for `μ ≤ μ' ≪ volume`). -/
theorem Ynorm_mono {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) {μ μ' : Measure (Fin k → Phase)} (hle : μ ≤ μ') (hμ' : μ' ≪ volume) :
    Ynorm I N hk l0 κ t μ ≤ Ynorm I N hk l0 κ t μ' := by sorry
```

```lean
/-- The marks of `nuH` for an exchangeable law (`μ_N = f_in^{⊗N}`) are invariant under permutations of the labels `2, …, N`
(`theta` commutes with such permutations: it uses only particle `1`; on the torus `theta = id`). -/
theorem nuH_exchangeable (μ1 : Measure Phase) [IsProbabilityMeasure μ1] (ρ0 : ℝ) (π : Equiv.Perm (Fin N)) (hπ : ∀ i : Fin N, i.val = 0 → π i = i) :
    (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0).map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0 := by sorry
```

* `muK_zero_le`: at `t = 0` `Zk 0 = (Zr 0)∘castLE = z_0'∘castLE` (`IsRegProcess.start`), `A_0 = 0`, `{0 < ζ_1} ⊂ {¬Disc(z_0')}`; apply `integral_survMeasure`-type
  identity, or directly `Measure.map_mono`/`withDensity_mono`.
* `Ynorm_mono`: `μ ≤ μ' ≪ dz` ⇒ `μ ≪ dz` (`Measure.absolutelyContinuous_of_le`), and `rnDeriv μ ≤ rnDeriv μ'` a.e.: `withDensity_rnDeriv_eq` for both and
  `ae_le_of_forall_setLIntegral_le_of_sigmaFinite` (confirmed in `Function/AEEqOfLIntegral.lean`); then `lintegral_mono_ae`.
* `nuH_exchangeable`: `Measure.pi_map_piCongrLeft`/`measurePreserving_piCongrLeft` for the permutation (fixing label `0`), and `θ` commutes with such permutations
  (`θ` uses only `z 0`).

### D2. `hier_weak_ineq`  (the weak form of `eq:marginal`; 100-160 lines)

```lean
/-- The internal force among the first `k` particles with coefficient `1/N`. -/
noncomputable def intForce (I : Interaction) (N : ℕ) {k : ℕ} (z : Fin k → Phase) (i : Fin k) : Pos :=
  ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1)

```

```lean
/-- **The weak form of `eq:marginal`** (`k < N`): for `ψ ∈ C_c^∞`, `ψ ≥ 0`, and `0 ≤ s ≤ t ≤ T`,
`∫ψ dμ^{(k)}_t ≤ ∫ψ dμ^{(k)}_s + ∫_s^t [∫(𝒢_k^{int}ψ - W_kψ) dμ^{(k)}_u + ((N-k)/N) ∫ ∑_i ⟨K(x_i - y), ∇_{v_i}ψ(z)⟩ dμ^{(k+1)}_u(z,y,u')] du`.
Proof: `dynkin_marginal` (D9) for the frame-changed regularised process (`stoppedSys_of_regProcess`, `ρ = r_*/2`, `C` from `Kt`,
`M' = M√L + 1`), `b0 = intForce` (true force, bounded by `(NL)²k` before `ζ_1`, `hb0b`), `c' = W_k ≤ W_N = c`, `ψ ≥ 0`; the external drift is
`(1/N) ∑_{j>k} K(X_i - X_j)`; labels `k+1..N` are exchangeable (`ν`, `W^{⊗N}` and `ζ_1`, `A` are invariant under permutations of those
labels; `Zr` is equivariant) so each `j > k` contributes the same, `= ∫ ⟨K(x_i - y), ∇ψ⟩ dμ^{(k+1)}_u`
(`integral_survMeasure` for the first `k+1` labels); the clock is averaged out by `clock_survival` (D10). -/
theorem hier_weak_ineq {ρ : ℝ} (hK : RegKernel I ρ Kt) (hρ : ρ = rStarE N I.ε / 2)
    (hCs : 0 ≤ Cs) (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr) (hW : IsWienerMeasure W)
    (hsym : ∀ π : Equiv.Perm (Fin N), (∀ i : Fin N, i.val = 0 → π i = i) → ν.map (fun u => (fun i => u.1 (π i), u.2)) = ν)
    {k : ℕ} (hk : k < N) (T : ℝ≥0) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ z, ψ z ∂(muK I.ε A0 A M Cs I.geom ν W Zr hk.le t) ≤ ∫ z, ψ z ∂(muK I.ε A0 A M Cs I.geom ν W Zr hk.le s)
      + ∫ u in (s : ℝ)..(t : ℝ),
        ((∫ z, (genK I.σ ψ z (intForce I N z) - Wk I.geom N k Cs z * ψ z) ∂(muK I.ε A0 A M Cs I.geom ν W Zr hk.le u.toNNReal))
          + ((N - k : ℝ) / N) * ∫ zyu : Fin (k + 1) → Phase, ∑ i : Fin k,
              inner ℝ (I.K ((zyu (Fin.castSucc i)).1 - (zyu (Fin.last k)).1))
                (gradient (fun v => ψ (Function.update (fun j : Fin k => zyu (Fin.castSucc j)) i
                  ((zyu (Fin.castSucc i)).1, v))) (zyu (Fin.castSucc i)).2)
              ∂(muK I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hk) u.toNNReal)) := by sorry
```

*Proof.*
1. *Glue.* `stoppedSys_of_regProcess` (D11) with the first `k` labels, `ζ = ζ_1` (`hsep` since `t < ζ_1 ⇒ Good ⇒ r_ij > r_* > ρ`, `ρ = r_*/2`), `M' = M√L + 1`: gives `StoppedSys` with
`b = forceReg` for the first `k` particles (internal + external), `C = C(ρ,N,I)`. `KillRate` for `c = cW`, `Cc = C_* N² L`.
2. *Splitting the drift.* `b_i = b0_i(Z_{1:k}) + ext_i`, `b0_i = intForce` computed with `Kt` (= `K` while `t < ζ_1`), `ext_i = N^{-1} ∑_{j>k} Kt(X_i - X_j)`. `dynkin_marginal` (D9;
form: `ψ ≥ 0`, `ψ ∈ C³_b`, `c ≥ c'(Z)`, drift `= b0(Z)+ext`) with `c' = W_k ≤ W_N = c` (`W_N - W_k ≥ 0` is the sum over pairs not both `≤ k`) gives
`∫ψ dμ_t ≤ ∫ψ dμ_s + ∫_s^t [∫(genK ψ − W_kψ) dμ_u + E_u(ext·∇_vψ)] du`, where `E_u(f) = E[1_{u<ζ_1} e^{-A_u} f]` (the clock is already integrated: this *is* `survMeasure`, D10).
3. *Exchangeability.* `ν`, `W^{⊗N}`, `ζ_1`, `A`, `Zr` are invariant (equivariant) under permutations of the labels `{2..N}` (`nuH_exchangeable`; the regularised ODE is equivariant;
`Good`, `Disc`, `W_N` are symmetric; `Wiener^{⊗N}` is permutation invariant). Hence `E_u(∑_{j>k} ⟨Kt(X_i − X_j), ∇_{v_i}ψ⟩) = (N−k) E_u(⟨Kt(X_i − X_{k+1}), ∇_{v_i}ψ(Z_{1:k})⟩)`, and the
latter is an integral against `muK … (k+1) u` by `integral_survMeasure` (integrand bounded since `Kt` bounded). On the support `r > r_*`, `Kt = K`, `muK`-a.e.: replace `Kt` by `K`.
4. *`ψ` class.* `C_c^∞ ⊂ C³_b`. ∎

Hypothesis `0 ≤ Cs` is needed (`W_k ≤ W_N` fails for `Cs < 0`: the pair sum has the sign of `Cs`). `s = t`: trivial.

**Top level `k = N`** (no external particles, so no flux term; `hier_weak_ineq` is for `k < N`):

```lean
/-- **The top level `k = N`** (no external particles, no flux term): the same inequality for `ψ ∈ C_c^∞(Config N)`, `ψ ≥ 0`.
Proof: `dynkin_marginal` with `ext ≡ 0`, `b = b0 = intForce`, `c' = W_N = c`. -/
theorem hier_weak_ineq_top {ρ : ℝ} (hK : RegKernel I ρ Kt) (hρ : ρ = rStarE N I.ε / 2) (hCs : 0 ≤ Cs)
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr) (hW : IsWienerMeasure W)
    (T : ℝ≥0) {ψ : Config N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ z, ψ z ∂(muK I.ε A0 A M Cs I.geom ν W Zr (le_refl N) t) ≤ ∫ z, ψ z ∂(muK I.ε A0 A M Cs I.geom ν W Zr (le_refl N) s)
      + ∫ u in (s : ℝ)..(t : ℝ),
        ∫ z, (genK I.σ ψ z (intForce I N z) - Wk I.geom N N Cs z * ψ z) ∂(muK I.ε A0 A M Cs I.geom ν W Zr (le_refl N) u.toNNReal) := by sorry
```

*Proof.* The same glue with `k = N` (`Fin N → Phase = Config N`, `castLE` the identity), `ext ≡ 0`, `b = b0 = intForce` (with `Kt`; equal to the true force on the support), `c' = W_N = c`: `dynkin_marginal`
gives the inequality directly. The `ψ`-class and exchangeability steps are not needed. ∎

## 4. The energy inequality (group E; independent analysis)

### E1. `pow_increment_le`  (80-130 lines)

```lean
/-- Pointwise chain inequality behind `energy_inequality`: if `a ≥ 0` is bounded measurable and `a(t) - a(s) ≤ ∫_s^t F` for all `s ≤ t`
(`F` bounded measurable), and `ϖ > 0` is `C¹`, then `a(t)^p ϖ(t) - a(s)^p ϖ(s) ≤ ∫_s^t (p a^{p-1} F ϖ + a^p ϖ')`, `p ≥ 1`
(mesh sums, convexity `φ(y) - φ(x) ≤ φ'(y)(y - x)`, `a` is BV hence continuous a.e.; no chain rule for BV functions needed). -/
theorem pow_increment_le (p : ℝ) (hp : 1 ≤ p) {a F : ℝ → ℝ} (ha0 : ∀ t, 0 ≤ a t) (haM : Measurable a)
    {Ca : ℝ} (hab : ∀ t, a t ≤ Ca) (hFm : Measurable F) {CF : ℝ} (hFb : ∀ t, |F t| ≤ CF)
    (hinc : ∀ s t, s ≤ t → a t - a s ≤ ∫ u in s..t, F u) {ϖ : ℝ → ℝ} (hϖ : ContDiff ℝ 1 ϖ) (hϖ0 : ∀ t, 0 < ϖ t) (s t : ℝ)
    (hst : s ≤ t) :
    a t ^ p * ϖ t - a s ^ p * ϖ s ≤ ∫ u in s..t, (p * a u ^ (p - 1) * F u * ϖ u + a u ^ p * deriv ϖ u) := by sorry
```

*Proof* (the paper's "chain rule for the p-th power ... jumps are downwards", made elementary). Let `Φ(t) = a(t) - ∫_0^t F`; the hypothesis says `Φ` is nonincreasing, so `a = Φ + ∫F` is of bounded
variation, with at most countably many discontinuities (`Monotone.countable_not_continuousAt`, applied to `-Φ`; `∫F` is Lipschitz). Mesh `t_m = s + m(t-s)/n`. By convexity of `x ↦ x^p` on `[0,∞)`
(`p ≥ 1`) `φ(y)-φ(x) ≤ φ'(y)(y-x)` with `φ'(y) = p y^{p-1} ≥ 0`. Hence
`a(t_{m+1})^pϖ(t_{m+1}) − a(t_m)^pϖ(t_m) = (φ(a_{m+1})−φ(a_m))ϖ_{m+1} + φ(a_m)(ϖ_{m+1}−ϖ_m) ≤ φ'(a_{m+1}) ϖ_{m+1} ∫_{t_m}^{t_{m+1}}F + φ(a_m)∫_{t_m}^{t_{m+1}}ϖ'`
(`ϖ_{m+1} > 0` is used to multiply the one-sided hypothesis by it). Sum over `m` and let `n → ∞`: the right side equals `∫ [φ'(a(⌈u⌉_n))ϖ(⌈u⌉_n) F(u) + φ(a(⌊u⌋_n))ϖ'(u_n)] du`, and at every
continuity point `u` of `a` the integrand converges (`⌈u⌉_n, ⌊u⌋_n → u`); dominated convergence (all bounded). Left telescopes. Mathlib: `ConvexOn.slope_le`/`ConvexOn.deriv_le_slope` for the convexity inequality
(`convexOn_rpow` for `p ≥ 1` and `ConvexOn.deriv_le_slope`/`ConvexOn.slope_le_of_hasDerivAt`, all confirmed; the inequality `y^p − x^p ≤ p y^{p-1}(y−x)` is the tangent line at `y`). Degenerate: `s = t`: both sides zero;
`p = 1` is allowed; `a` may vanish (then `a^{p-1}` with `p-1 ≥ 0`: `Real.rpow` at `0` is `0` for `p > 1`, `1` for `p = 1`, consistent with `φ'`). ∎

### E2. `energy_inequality`  (the `L^p(w)` estimate behind `eq:test`; 5 sub-lemmas EN1-EN5, 60-150 lines each; the paper's "integrated form" L470-497)

```lean
/-- **`L^p(w)` energy inequality for measure-valued weak subsolutions** (paper `eq:test` with its integrated-form justification, L470-497).
Data: `b` globally Lipschitz drift of the first `k` particles (the internal force with the regularised kernel, `b_i` depends only on positions),
`W ≥ 0` bounded measurable, `J_i` flux densities, `g_t ≥ 0` bounded, compactly supported densities (`μ_t = g_t dz`), a weight `w > 0`
of class `C²`. Hypothesis (HI): for every `ψ ∈ C_c^∞`, `ψ ≥ 0` and `s ≤ t` in `[0,T]`
`∫ψ g_t ≤ ∫ψ g_s + ∫_s^t (∫ (𝒢ψ - Wψ) g_u dz + ∑_i ∫ ⟨J_i(u,z), ∇_{v_i}ψ⟩ dz) du`. Conclusion: with `Y(t) = ∫ g_t^p w_t`,
`Y(t) - Y(s) ≤ ∫_s^t [∫ g^p w ((∂_u w + b·∇_z w + σΔ_v w)/w + (p/2)|∇_v log w|² - pW) + C_{p,σ} ∑_i ∫ g^{p-2}|J_i|² w] du`,
`C_{p,σ} = p(p-1)/(2σ) + p/2`, `p = 256`, `|∇_v log w|² = ∑_i|∇_{v_i} log w|²`. -/
theorem energy_inequality (σ : ℝ) (hσ : 0 < σ) (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0}
    (hb : LipschitzWith Lb b) (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z) {CW : ℝ} (hWb : ∀ z, Wf z ≤ CW)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos) (hJ : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    (g : ℝ → (Fin k → Phase) → ℝ) (hg : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2)
    (hg0 : ∀ t z, 0 ≤ g t z) {T : ℝ} (hT : 0 ≤ T) {Cg : ℝ} (𝒦 : Set (Fin k → Phase)) (h𝒦 : IsCompact 𝒦)
    (hgb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, g t z ≤ Cg) (hgs : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, z ∉ 𝒦 → g t z = 0)
    (w : ℝ → (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => w q.1 q.2) (hw0 : ∀ t z, 0 < w t z)
    (hJp : ∀ i, ∃ CJ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ z, (‖J t i z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ)
    (HI : ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z)
          + ∫ u in s..t, ((∫ z, (genK σ ψ z (b z) - Wf z * ψ z) * g u z)
            + ∑ i : Fin k, ∫ z, inner ℝ (J u i z)
                (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2))) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ z, g t z ^ (256 : ℕ) * w t z ≤ (∫ z, g s z ^ (256 : ℕ) * w s z)
        + ∫ u in s..t, ((∫ z, g u z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
              - 256 * Wf z))
          + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k,
              ∫ z, g u z ^ (254 : ℕ) * ‖J u i z‖ ^ 2 * w u z) := by sorry
```

Reading the statement: `T(z) = (v_i, b_i(x))_i` is the transport field (`hbx`: `b` depends on positions only, so `T` is divergence free, and Lipschitz). `HI` is the weak
inequality (paper `eq:marginal`) *integrated against test functions*, with the exit measure already dropped (`≤`). The conclusion is `eq:test` in integrated form. `g, J` are jointly
measurable, bounded, with compact support, `w ∈ C²` positive.

*Sub-lemmas.*
* **EN1 (mollify).** `φ_δ` a standard mollifier on `ℝ^{6k}` (`ContDiffBump`, `Analysis/Calculus/BumpFunction/Convolution.lean`: confirmed `ContDiffBump.convolution_tendsto_right`). Put `g^δ_t = φ_δ ⋆ g_t`,
`J^δ = φ_δ ⋆ J`, `(Wg)^δ = φ_δ ⋆ (W g)`. For a fixed `z_0`, apply `HI` with the test function `ψ = φ_δ(z_0 − ·)` (smooth, compactly supported, `≥ 0`; `φ_δ` even for definiteness):
`g^δ_t(z_0) − g^δ_s(z_0) ≤ ∫_s^t F_δ(u,z_0) du`, `F_δ = σΔ_v g^δ − T·∇g^δ − (Wg)^δ − ∑_i ∇_{v_i}·J^δ_i − R_δ`, with the **commutator** `R_δ = φ_δ ⋆ (T·∇g) − T·∇(φ_δ ⋆ g)` (as distributions;
`φ_δ ⋆ ∇·(Tg) − ∇·(T g^δ)`; `div T = 0` converts `∇·(Tg) = T·∇g`). Explicitly `R_δ(z) = ∫ g(y) (T(y) − T(z))·∇φ_δ(z−y) dy`. `F_δ` is bounded and measurable in `u` (dominated differentiation under the integral: `hasFDerivAt_integral_of_dominated_of_fderiv_le`, confirmed).
* **EN2 (pointwise `p`-th power).** Apply E1 (`pow_increment_le`, `p = 256`) pointwise in `z_0` to `a = g^δ(·,z_0)`, `F = F_δ(·,z_0)`, `ϖ = w(·,z_0)` (`C²`, positive): get the inequality for `(g^δ)^p w`; integrate in `z_0` (Fubini/Tonelli; everything bounded with compact support).
* **EN3 (integration by parts, `δ` fixed, `g^δ ∈ C_c^∞`).** With `Θ = (g^δ)^{p−1}w`: 
  `∫ p Θ σΔ_v g^δ = −σp(p−1)∫ (g^δ)^{p−2}|∇_v g^δ|² w + σ∫(g^δ)^pΔ_v w`;
  `−∫ pΘ T·∇g^δ = ∫(g^δ)^p T·∇w` (`div T = 0`);
  `−∫pΘ ∇_{v_i}·J^δ_i = p(p−1)∫(g^δ)^{p−2}w J^δ_i·∇_{v_i}g^δ + p∫(g^δ)^{p−1} J^δ_i·∇_{v_i}w`.
* **EN4 (Young).** `p(p−1) g^{p−2}w|J||∇_v g| ≤ σp(p−1)g^{p−2}w|∇_vg|² + (p(p−1)/(4σ)) g^{p−2}w|J|²` (absorbed by the first term of EN3) and
  `p g^{p−1}|J||∇_vw| ≤ (p/2)(g^{p−2}|J|²w + g^p w |∇_v log w|²)`. This gives the constant `p(p−1)/(4σ)+p/2 ≤ 256·255/(2σ)+256/2` and the `(p/2)|∇_v log w|²` of the statement. `−p(g^δ)^{p−1}w (Wg)^δ`: drop nothing; it converges, see EN5.
* **EN5 (δ → 0).** `g_u ∈ L^∞ ∩ L^1` with compact support so `g^δ_u → g_u` in every `L^q`, `q < ∞`, **for each `u`** (mollifier convergence in `L^q`: `ContDiffBump.convolution_tendsto_right` for continuous
compactly supported functions + density, `MemLp.exists_hasCompactSupport_eLpNorm_sub_le`, confirmed), and `‖g^δ_u‖_∞ ≤ ‖g_u‖_∞`; likewise `J^δ_u → J_u` in `L^p` (`J ∈ L^p`), `(Wg)^δ → Wg`. The terms are of the form `∫ (g^δ)^{p−1}w(\cdot)`,
so by Hölder they converge for each `u`, dominated in `u` by the uniform `L^p` bounds (`hgb`, `hJp`). Endpoints: `∫(g^δ_t)^p w_t → ∫ g_t^p w_t` for every `t` (spatial `L^p` convergence, no time regularity: this is the paper's
"right-continuous convention"). **Commutator** (DiPerna–Lions): `‖R_δ(u)‖_{L^p} ≤ C Lip(T) ‖g_u‖_{L^p}` uniformly in `δ` (Minkowski again, using `|T(y)−T(z)| ≤ Lip|y−z|` and `∫|z||∇φ_δ(z)|dz ≤ C`) and `R_δ(u) → 0`
in `L^p` for `g_u` continuous with compact support (then `R_δ = ∫ g(y)(T(y)-T(z))·∇φ_δ(z−y)dy` converges to `g(z) · (∇·T)(z) = 0` after the integration by parts `∇_y φ_δ(z−y) = −∇_zφ_δ(z−y)`, using `div T = 0`; or: `T·∇g^δ − φ_δ⋆(T·∇g) → 0` uniformly for `g ∈ C_c^1`), then for `g_u` by density (`g_u^δ`-approximation in `L^p`, the uniform bound). Then
`∫ p (g^δ)^{p−1}w R_δ → 0` (Hölder with `L^{p'}×L^p`).
Not in Mathlib: the commutator lemma, the mollifier `L^p`-convergence for `L^p` (not continuous) functions in the form needed (use `Lp` density + `Convolution` norm bounds: `ENNReal`
Young is *not* in Mathlib; use the pointwise-Jensen version: `|φ_δ ⋆ g|^p ≤ φ_δ ⋆ |g|^p`, `ConvexOn.map_integral_le`, confirmed).

Dependencies: E1 for E2 (EN2); nothing else. Hypothesis `hJp` (finite `L^p` norm of `J`) and `hgb, hgs` (bounded, compact support) are exactly what group B delivers (`J` is bounded with compact support too: `K ∈ L¹_loc`, `g_{k+1}` bounded and compactly supported).

*Degenerate review.* `k = 0`: `Fin 0 → Phase` is a point; `Lebesgue = δ`, all sums empty; the statement degenerates to `g^p`-monotone along `a_t ≤ a_s − ∫Wg…`; fine but not used (`k ≥ 1`). `s = t`: equality. `W` truncation: the lemma needs `W ≤ C_W`, we use `min(W_k, C_* k² N² L)` (agrees with `W_k` on the support).
`σ > 0` is needed for the Young constant (`hσ`).

### E2, division into files (orchestrator)

Notation: `p = 256`, `T(z) = (v_i, b_i(z))_i`, `φ = φ_δ`, `G = φ_δ ⋆ g` , `𝒥_i = φ_δ ⋆ J_i`, `R = commK δ T g`.
**Signs, checked.** With `ψ(y) = φ(z - y)`: `∇ψ(y) = -(∇φ)(z-y)`, `Δ_vψ(y) = (Δ_vφ)(z-y)`, so
`∫ (𝒢ψ) g = σΔ_vG(z) - ∫ g(y) Dφ(z-y)(T y) dy = σΔ_vG(z) - T(z)·∇G(z) - R(z)`, and `∑_i ∫⟨J_i, ∇_{v_i}ψ⟩ = -∑_i ∇_{v_i}·𝒥_i(z)`. Hence
`F_δ = σΔ_vG - T·∇G - R - φ⋆(W g) - ∑_i ∇_{v_i}·𝒥_i`.

* **`EnergyStatic.lean`** (EN3 + EN4, one fixed time, no mollifier). Let `G ≥ 0` be `C²` with compact support, `𝒥_i` of class `C¹`, `w > 0` of class `C²` (in `z`), `b` Lipschitz depending on positions only. Then
  `∫ p G^{p-1} w (σΔ_vG - T·∇G - ∑_i ∇_{v_i}·𝒥_i) ≤ ∫ G^p (T·∇w + σΔ_v w) + (p/2) ∫ G^p w ∑_i|∇_{v_i} log w|² + (p(p-1)/(2σ) + p/2) ∑_i ∫ G^{p-2}|𝒥_i|² w`.
  Ingredients: (i) `∫ Dχ(T) = 0` for `χ ∈ C¹_c` (Fubini in one coordinate: each component of `T` does not depend on the conjugate variable; also needed as `hdiv` for the commutator), applied to `χ = G^p w`;
  (ii) integration by parts in `v_i`; (iii) Young, pointwise. `𝒥_i` need not have compact support: every integrand contains `G` or `∇G`.
* **`EnergyMoll.lean`** (EN1 + EN2, `δ` fixed): the pointwise increment of `G` with `F_δ`, `pow_increment_le` for each `z`, and integration in `z`:
  `∫ G_t^p w_t ≤ ∫ G_s^p w_s + ∫_s^t ∫ (p G^{p-1} w F_δ + G^p ∂_u w) dz du`; then insert the static inequality.
* **`Energy.lean`** (EN5): `δ_n → 0` with `MollifyLim`, dominated convergence in `u`.

## 5. The weight computation (group W), the flux estimate (group F)

### W1. `weight_bracket_bound`  (paper L440-452; 80-140 lines)

```lean
/-- `ω(x) = e^{⟨x⟩}`, `⟨x⟩ = √(1+|x|²)`, in both geometries. -/
noncomputable def omegaW (x : Pos) : ℝ := Real.exp (Real.sqrt (1 + ‖x‖ ^ 2))

```

```lean
/-- `H_k = ∑_{i≤k}|v_i|² + (2/N) ∑_{i<j≤k} g(x_i - x_j)`. -/
noncomputable def Hk (I : Interaction) (N : ℕ) {k : ℕ} (z : Fin k → Phase) : ℝ :=
  ∑ i, ‖(z i).2‖ ^ 2 + 2 / (N : ℝ) * ∑ i, ∑ j, if i < j then I.g ((z i).1 - (z j).1) else 0

```

```lean
/-- `λ(t) = λ_0 e^{-κ t}`. -/
noncomputable def lam (l0 κ t : ℝ) : ℝ := l0 * Real.exp (-κ * t)

```

```lean
/-- `w_k = (ω(x_1) \text{ or } ∏_i ω(x_i)) e^{λ(t) H_k}` (`k ≥ 1`; see `omegaFac`). -/
noncomputable def wk (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (z : Fin k → Phase) : ℝ :=
  omegaFac I.geom hk z * Real.exp (lam l0 κ t * Hk I N z)

```

```lean
/-- **The bracket of `eq:test`** (paper L440-452). On the support (`z` with all pair distances `> r_*`, edge matching, row bound `≤ 1 + A`),
with `λ ∈ [λ_0/2, λ_0]`, `2cλ_0 ≤ 1`, `κ ≥ (4σ + 2p)λ_0 + 1`, `p C_* ≥ 2cκλ_0`:
`(∂_t + 𝒯_k + σΔ_v) w/w + (p/2)|∇_v log w|² - pW_k ≤ C_{A,κ} k` (the `|v_1|` term from `𝒯_k ω(x_1) = v_1·∇ω ≤ |v_1| ω` is absorbed by
`-(κλ - (4σ + 2p)λ²)|v_1|²`). `𝒯_k H_k = 0` is the cancellation `K = -∇g`; `Δ_v e^{λH} = (6kλ + 4λ²∑|v_i|²) e^{λH}`;
`-κλ (2/N) ∑ g(x_i - x_j) ≤ 2cκλ ∑ U_ij` (`g ≥ -c/r - C_geom`, `C_geom = 0` on `ℝ³`). The statement is for a smooth weight with the
regularised potential, equal to the true one on the support. -/
theorem weight_bracket_bound (I : Interaction) (A Cs l0 κ : ℝ)
    (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1) (hκ : (4 * I.σ + 2 * 256) * l0 + 1 ≤ κ) (hCs : 2 * I.c * κ * l0 ≤ 256 * Cs) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (N : ℕ) [NeZero N] {k : ℕ} (hk : 0 < k) (hkN : k ≤ N),
      ∀ (t : ℝ), 0 ≤ t → t ≤ Real.log 2 / κ → ∀ (z : Fin k → Phase),
      (∀ i j, i ≠ j → rStarE N I.ε < rd I.geom (z i).1 (z j).1) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, (if Rr N ≤ rd I.geom (z i).1 (z j).1 then Uij I.geom N (z i).1 (z j).1 else 0) ≤ 1 + A) →
      (∀ i j j', j ≠ i → j' ≠ i → j ≠ j' → ¬ (rd I.geom (z i).1 (z j).1 ≤ Rr N ∧ rd I.geom (z i).1 (z j').1 ≤ Rr N)) →
      (-(κ * lam l0 κ t) * Hk I N z
        + (6 * I.σ * lam l0 κ t) * k + (4 * I.σ * lam l0 κ t ^ 2 + 2 * 256 * lam l0 κ t ^ 2) * ∑ i, ‖(z i).2‖ ^ 2
        + ∑ i, ‖(z i).2‖ - 256 * Wk I.geom N k Cs z) ≤ Cb * k := by sorry
```

*Proof.* Write `w = Ω e^{λH}` with `Ω = ω(x_1)` (`ℝ³`) or `∏_iω(x_i)` (torus) (`λ = λ(t)`, `λ' = −κλ`). Then, with `𝒯 = ∑ v_i·∇_{x_i} + b_i·∇_{v_i}`, `b_i = −(1/N)∑_j ∇g(x_i − x_j)` (i.e. `K = −∇g`, field `K_eq` of `Interaction`):
* `∂_t w / w = −κλ H`;
* `𝒯 e^{λH}/e^{λH} = 0` (`𝒯H = ∑ 2 v_i·b_i + (2/N)∑_{i<j} (v_i−v_j)·∇g(x_i−x_j) = 0`: the cancellation, pair by pair: for the pair `(i,j)`, `2 b_{ij}`-terms and `v_i − v_j` terms sum to zero); `𝒯Ω/Ω ≤ ∑_i|v_i|` (`|∇ω| ≤ ω` as `|∇⟨x⟩| ≤ 1`; on `ℝ³` only `|v_1|` occurs, we bound it by `∑_i|v_i|`: one estimate for both geometries);
* `Δ_v e^{λH}/e^{λH} = λΔ_vH + λ²|∇_vH|² = 6kλ + 4λ²∑|v_i|²`; `(p/2)|∇_v log w|² = 2pλ²∑|v_i|²`.
Total: `−κλ(H) + 6σkλ + (4σ+2p)λ²∑|v_i|² + ∑_i|v_i| − pW_k`. Now `−κλH = −κλ∑|v_i|² − κλ(2/N)∑_{i<j}g(x_i−x_j)`, and `g ≥ −c/r − C_geom` (`g_singular` field; `C_geom = 0` on `ℝ³`, a constant on the torus) gives
`−κλ(2/N)∑_{i<j} g ≤ 2cκλ ∑_{i<j}U_{ij} + 2κλC_geom k²/N ≤ 2cκλ ∑_{i<j}U_{ij} + 2κλC_geom k`. Split `∑_{i<j}U_{ij} = ∑ U 1_{r≤R} + ∑ U 1_{r>R} ≤ ∑ U1_{r ≤ R} + k(1+A)` (`eq:row`).
With `λ ≥ λ_0/2`, `κ ≥ (4σ+2p)λ_0 + 1`: `−κλ + (4σ+2p)λ² ≤ −λ(κ − (4σ+2p)λ_0) ≤ −λ ≤ −λ_0/2·1`... precisely `−λ|v_i|² + |v_i| ≤ 1/(4λ) ≤ 1/(2λ_0)` for each `i`, i.e. `k/(2λ_0)` in total; sum:
`≤ [6σλ_0 + 2cκλ_0(1+A) + 2κλ_0C_geom + 1/(2λ_0)] k + (2cκλ − pC_*)∑_{i<j}U1_{r≤R} ≤ C_b k` as `2cκλ ≤ 2cκλ_0 ≤ pC_*` (`hCs`). The hypothesis `2cλ_0 ≤ 1` is not used here (it enters F). ∎
Degenerate: `k = 1` (no pairs, `W = 0`, `H = |v|²`); `κ`, `Cs > 0` forced by hypotheses (`hκ ⇒ κ ≥ 1`). `t ≤ log 2 / κ ⇒ λ ≥ λ_0/2`. The matching hypothesis is not needed here (it only enters `W_N ≤ C_*NL`); we keep it so that the statement matches the support `Good` (`W_k` only needs `Cs`). Wrong-sign check: the sign of the `κ` term: `−κλ(2/N)∑ g`; when `g` is positive and large (repulsive, `ε = +1`) this term is `≤ 0` and `g ≥ -c/r` is the only used bound; for the attractive sign `g ≈ −c/r` it is `+2cκλ∑U`, compensated by `W_k`, which is the whole point of the killing rate.

**F1, note on the sign (orchestrator).** In step 2(b) use the sign of the interaction. For `ε = 1` the stop radius is `r_* = (N L²)^{-1}`, so the crude bound `g ≥ -c/r - C` would give a loss
`2cL²` in the exponent and a factor `N^{L/(p-1)}`: false route. For `ε = 1` one has `g ≥ -C_geom` (a lemma to prove: `0` on `ℝ³`, compactness on the torus), so there is no loss at all; for `ε = -1`, `r > r_* = (NL)^{-1}` gives the loss `2cL`.
In step 3 no bathtub principle is needed: for `|U| ≤ m`, `ρ³ = m`, `∫_U |y|^{-2p'} ≤ ∫_{B_ρ} |y|^{-2p'} + ρ^{-2p'} m ≤ C ρ^{3-2p'}`.

### F1. `flux_bound`  (paper L453-466; 100-150 lines)

```lean
/-- `J_{i,k}(z) = (N-k)/N ∫ K(x_i - y) g_{k+1}(z, y, u) dy du` (`i < k < N`). -/
noncomputable def Jflux (I : Interaction) (N k : ℕ) (i : Fin k) (μ1 : Measure (Fin (k + 1) → Phase))
    (z : Fin k → Phase) : Pos :=
  (((N : ℝ) - k) / N) • ∫ yu : Phase, (μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) z yu)).toReal • I.K ((z i).1 - yu.1)

```

```lean
/-- **Flux estimate** `eq:flux` (paper L453-466) for `k < N`, `p = 256`:
`‖J_{i,k}‖_{L^p(w_k)}^p ≤ C_A (Y_k + Y_{k+1})`, with `C_A` depending only on `(I, A, l_0)` (quantified *before* `N, k, t, μ, μ1`).
The measure `μ1` is carried a.e. by the set where the first `k+1` labels satisfy: pair distances `> r_*`, the *matching* condition (no label has two
neighbours within `R`, used in step 2(b): at most one `h` with `r < R`), and the partial row bound `N^{-1}∑_{j ≤ k+1} Q(r_ij) < A`.
Hölder in the added point with the weight ratio `(w_k/w_{k+1})^{1/(p-1)}` (on the torus this contains `ω(y)^{-1/(p-1)}`, which makes the sum over lattice cells
converge, with `|𝒰 ∩ cell| ≲ N^{-2}` per cell); `H_{k+1} - H_k ≥ |u|² - C_A - 2cL 1_𝒰(y)`; `N^{1/(p-1)} (N^{-2})^{1 - 2p'/3} ≲ 1` iff `p ≥ 9/2`;
far field `≤ C g_k` as `∫ g_{k+1} dy du = g_k`. -/
theorem flux_bound (I : Interaction) (A l0 κ : ℝ) (hl0 : 0 < l0) (hκ : 0 ≤ κ) (h2c : 2 * I.c * l0 ≤ 1) :
    ∃ CA : ℝ, 0 ≤ CA ∧ ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ {k : ℕ} (hk : 0 < k) (hkN : k < N) (t : ℝ), 0 ≤ t →
      l0 / 2 ≤ lam l0 κ t → ∀ (μ : Measure (Fin k → Phase)) (μ1 : Measure (Fin (k + 1) → Phase)) [IsFiniteMeasure μ1],
      μ = μ1.map (fun z => fun i : Fin k => z (Fin.castSucc i)) →
      (∀ᵐ z ∂μ1, (∀ i j, i ≠ j → rStarE N I.ε < rd I.geom (z i).1 (z j).1) ∧
        (∀ i j j', j ≠ i → j' ≠ i → j ≠ j' → ¬ (rd I.geom (z i).1 (z j).1 ≤ Rr N ∧ rd I.geom (z i).1 (z j').1 ≤ Rr N)) ∧
        (∀ i : Fin (k + 1), (N : ℝ)⁻¹ * ∑ j : Fin (k + 1), Qf N (rd I.geom (z i).1 (z j).1) < A)) →
      μ1 ≪ volume → ∀ i : Fin k,
      LpW I N hk l0 κ t (Jflux I N k i μ1) ≤
        ENNReal.ofReal CA * (Ynorm I N hk l0 κ t μ + Ynorm I N (Nat.succ_pos k) l0 κ t μ1) := by sorry
```

*Proof.* (`p = 256`, `p' = 256/255`.) For `z ∈ Fin k → Phase` in the support:
1. *Hölder in the added point.* `|J_i(z)| ≤ ∫|K(x_i − y)| g_{k+1}(z,y,u) dy du`. Split `|x_i − y| ≤ 1` and `> 1` (`|K| ≤ C_K` there, from Part A: `LocalIntegrability`/`SupBound`, constant `C_K` of `Interaction`;
torus: `|x_i−y|` is the lattice distance, `≤ √3/2`: only the near part). Far part: `|J^{far}| ≤ C_K ∫ g_{k+1}dy du·(N−k)/N ≤ C_K g_k(z)` (marginal), so `∫|J^{far}|^pw_k ≤ C Y_k` (`dual` marginal, `w_k` does not depend on `y,u`).
Near part: `|J^{near}| ≤ (∫|K|^{p'}w_{k+1}^{-p'/p})^{1/p'}(∫g_{k+1}^p w_{k+1})^{1/p}` over `{|x_i−y|≤1}`, whence
`∫|J^{near}|^p w_k dz ≤ 𝒦^{p−1}·Y_{k+1}`, `𝒦 := sup_z ∫_{admissible}|K(x_i−y)|^{p'} (w_k/w_{k+1})^{1/(p−1)} dy du` (`p'/p = 1/(p−1)`). Since `w_k/w_{k+1} = e^{−λ(H_{k+1}−H_k)}` on `ℝ³` (`ω(x_1)` cancels, `k ≥ 1`) and `= ω(y)^{-1}e^{−λ(H_{k+1}−H_k)}` on the torus (`ω(y)` is the new factor of `∏ω`): in that case the integral over `y ∈ ℝ³` is a sum over cells `y = y_0 + n`, `y_0` in the cell, `n ∈ ℤ³`, with `ω(y_0+n)^{-1/(p−1)} ≤ C e^{−|n|/(p−1)}`; every cell contributes the bound below (`|K|`, `g`, `𝒰` are periodic and `|𝒰 ∩ cell| ≲ N^{-2}`), so `𝒦` is multiplied by `∑_n e^{−|n|/(p−1)} < ∞`. On `ℝ³` there is one cell.
2. *Lower bound for `H_{k+1} − H_k`* `= |u|² + (2/N)∑_{h≤k} g(x_h − y)`; `g(r) ≥ −c/r − C_geom`: (a) distances `≥ R` from `y` to the `x_h`: `∑ 2c/(N r) ≤ 2c(1+A)` by `row_bound` for the particle `k+1`
(the row bound `eq:row` for the `(k+1)`-st particle against the first `k` labels; it follows from the partial sum `N^{-1}∑_{j≤k+1}Q(r_{ij}) < A`, part of `hsupp`, exactly as in `row_bound`: `1/r ≤ Q(r)` for `D² ≤ r ≤ 1`, and `R ≥ D²`); (b) at most one `h` with `r < R`: the *matching* condition, now part of `hsupp` (`Q < A` alone does *not* control `∑ 1/(N r)` below `D²`, where `Q` is capped at `D^{-2}` and `1/r > Q`), contributing `≥ −2c/(N r) ≥ −2cL` (`r > r_*`), and `≥ −2c` if `r ≥ 1/N`; so the bad set is `𝒰 = ∪_h B_{1/N}(x_h)`. Therefore
`H_{k+1} − H_k ≥ |u|² − C_A − 2cL·1_𝒰(y)` and `(w_k/w_{k+1})^{1/(p−1)} ≤ e^{λ C_A/(p−1)} e^{−λ|u|²/(p−1)} e^{2cλL 1_𝒰/(p−1)}`, with `λ ≤ λ_0`, `2cλ_0 ≤ 1`: `e^{2cλL/(p−1)} ≤ N^{1/(p−1)}`. The `u`-integral gives a constant.
3. *Spatial integral.* `∫_{|x_i−y|≤1}|x_i−y|^{−2p'}dy` is finite iff `2p' < 3 ⇔ p > 3`; the part on `𝒰` is, by the bathtub principle, at most the integral over a centred ball of volume `|𝒰| ≤ k N^{−3} ≤ N^{−2}`: `∫_𝒰 |x_i−y|^{−2p'} dy ≤ C |𝒰|^{1−2p'/3} ≤ C N^{−2(1−2p'/3)}`. Hence `𝒦 ≲ 1 + N^{1/(p−1)}N^{−2(p−3)/(3(p−1))}` since `1−2p'/3 = (p−3)/(3(p−1))`. The exponent is `≤ 0` iff `3 ≤ 2(p−3) ⇔ p ≥ 9/2`
(for `p = 256`: `1/255 − 2·253/765 = −503/765`). `0 ≤ κ` is needed (`hκ`): for `κ < 0`, `λ(t) = λ_0e^{-κt}` is unbounded in `t` and the proof uses `λ ≤ λ_0` (hence `2cλ ≤ 1`); `0 ≤ t` gives `λ ≤ λ_0`. (`initial_Y_bound` is at `t = 0`, `dual_estimate` does not use the size of `λ`: no change.) Constants `C_A` depend on `A` (and `C_K, c, C_geom, λ_0`), not on `N, k, t, μ_1`: this is the quantifier order of the statement (`∃ CA N0` first). `[IsFiniteMeasure μ1]` and `μ1 ≪ volume` are used to write `μ1 = g_{k+1} dz` and apply Hölder/Tonelli.
4. Combine: `‖J_i‖^p_{L^p(w_k)} ≤ C_A(Y_k + Y_{k+1})`. ∎
Degenerate: `k = N` has no `J` (`Jflux` has factor `(N−k)/N = 0`, and `μ1` would be a `(N+1)`-particle measure: excluded by `hkN : k < N`); the statement is only used with `Y_{N+1} := 0`; `N = 0, k = 0` excluded (`0 < k`). The `K ∈ L^{p'}_{loc}` requirement fails for the exponent `p ≤ 3`: noted in the table below. Wrong-sign: the lower bound on `g` is the only place where the sign `ε` enters; for repulsive `g ≥ 0 ≥ −c/r − C_geom`.

## 6. Initial estimate, comparison, assembly (groups I, G, P)

### I1. `initial_Y_bound`  (paper L420-430; 100-170 lines)

```lean
/-- **Initial estimate** (paper L420-430). For `f_in` with `‖f_in‖_∞ ≤ Λ`, `∫ e^{α|v|²} f_in ≤ M_α`, `4λ_0 < α`, `A_0` fixed, the first-`k`
marginal of the retained initial law (restricted to `B_{ρ_0}`, not renormalised) satisfies `Y_k(0) ≤ C_in^k` with `C_in` depending on
`(I, Λ, α, M_α, A_0)` only (not on `A, M, N, k, ρ_0`). Proof: condition on the original first point `(x,v)`; the transformed first point has density
`|B_1|^{-2} 1_{|x_1'| ≤ 1} 1_{|v_1' - v| ≤ 1}`, the others have density `f_in(x_i' + x - x_1', v_i' - v_1' + v)` (paper's formula); on the retained set
`|(2/N)∑ g| ≤ C_{A_0} k` (`1/r ≤ Q(r)`); Minkowski's integral inequality in `(x,v)` and `|v_i'|² ≤ 2|u_i|² + 2`. -/
theorem initial_Y_bound (α Mα Λ : ℝ) (hα : 0 < α) (A0 : ℝ) : ∃ Cin : ℝ, 1 ≤ Cin ∧
    ∀ (fIn : Phase → ℝ), IsInitialDensity I.geom α Mα Λ fIn → ∀ (l0 κ : ℝ), 0 < l0 → 4 * l0 < α → 2 * I.c * l0 ≤ 1 →
      ∀ (ρ0 : ℝ) (N : ℕ) [NeZero N] {k : ℕ} (hk0 : 0 < k) (hk : k ≤ N),
        Ynorm I N hk0 l0 κ 0 (initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0)
          ≤ ENNReal.ofReal (Cin ^ k) := by sorry
```

*Proof.* On the retained set (`¬Disc`): `Q_i < A_0`, so `|(2/N)∑_{i<j≤k} g(x_i − x_j)| ≤ C_{A_0}k` (`g ≤ c/r + C_geom`, `∑_j 1/(N r_ij) ≤ A_0 + 1` as in `row_bound` for all `r ≥ D²` — exactly the retained set: `r_ij > D²`, `1/r ≤ Q(r)` for `D² ≤ r ≤ 1`).
So `w_k(z) ≤ C^k Ω(z) e^{λ_0∑|v_i|²}` at `t=0`, `λ(0) = λ_0` (`l0`), with `Ω = ω(x_1)` on `ℝ³` and `∏ω(x_i)` on the torus. On the torus `θ = id` and the positions lie in the cell (`f_in = 0` off the domain), so `∏_iω(x_i) ≤ e^{k√4}`:
no condition on the positions is needed. On `ℝ³` the transformed first point has `|x_1'| ≤ 1`, so `ω(x_1') ≤ e^{√2}`. Write `h_{x,v}(z')` for the retained conditional density of `z'_{1:k}` given the original first point `(x,v)` (density `f_in(x,v)`); it is dominated by
`|B_1|^{−2}1_{|x_1'|≤1}1_{|v_1'−v|≤1}∏_{i=2}^k f_in(x_i'+x−x_1', v_i'−v_1'+v)` (restriction to the retained set only lowers it; unobserved labels integrate to `≤ 1`).
Its `L^p(w_k)`-norm is `≤ C^k e^{2λ_0|v|²/p}`: `f_in^p ≤ Λ^{p−1}f_in`, `|v_i'|² ≤ 2|v_i'−v_1'+v|² + 2|v_1'−v|² + …`, so `∫ f_in(·, u) e^{cλ_0|u|²}du ≤ M_α` for `cλ_0 ≤ 4λ_0 < α`
(this is where `4λ_0 < α` is used), while particle 1 contributes `C e^{2λ_0|v|²}` (`|v_1'−v| ≤ 1`), hence the factor `e^{2λ_0|v|²/p}` after the `1/p`. Then **Minkowski's integral inequality** in `(x,v)` (`minkowski_integral`, the shared statement G0 of LIMIT.md):
`‖∫ h_{x,v} f_in(x,v) dxdv‖_{L^p(w_k)} ≤ ∫ ‖h_{x,v}‖_{L^p(w_k)} f_in(x,v) dxdv ≤ C^k ∫ e^{2λ_0|v|²/p} f_in(x,v) dxdv ≤ C^k M_α`, as `2λ_0/p < α`. Take `p`-th powers: `Y_k(0) ≤ C_in^k`. Torus: `θ = id`, `f_in ≤ Λ`, `ω = 1`: `g_k(0) ≤ Λ^k` on the retained set and `∫ g^p w ≤ Λ^{p−1}∫ g e^{λ_0∑|v|²} ≤ (Λ^{p−1} C)^k` by `∫ f_in e^{4λ_0|v|²} ≤ M_α`. Output `C_in`: independent of `A, M, N, k, ρ_0` (only `A_0` enters: `C_{A_0}`). **Check:** `Y_k` of the *restricted* measure is `≤` the unrestricted one (`Ynorm_mono`), so `ρ_0` drops out.
Degenerate: `k = N` is covered (no extra particles to integrate out); `k = 1`: `H_1 = |v_1|²`, `Y_1(0) ≤ ∫ g_1^p ω e^{λ_0|v|²} ≤ Λ^{p−1}∫ ... ≤ C`. `C_in ≥ 1` by taking max.

### G1. `logistic_bound`, `gronwall_int`  (30-60 lines each)

```lean
/-- The logistic bound `y(t) ≤ 2 y_0` for `t ≤ T_0 = (1/C) log(2(1+y_0)/(1+2y_0))` (explicit solution of `y' = C y (1+y)`). -/
theorem logistic_bound (C y0 : ℝ) (hC : 0 < C) (hy0 : 0 < y0) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ Real.log (2 * (1 + y0) / (1 + 2 * y0)) / C) :
    y0 * Real.exp (C * t) / (1 + y0 - y0 * Real.exp (C * t)) ≤ 2 * y0 := by sorry
```

*Proof.* `y = y_0e^{Ct}/(1 + y_0 − y_0e^{Ct})` (denominator `> 0` on the range: `e^{Ct} ≤ 2(1+y_0)/(1+2y_0) < (1+y_0)/y_0 ⇔ 2y_0 < 1 + 2y_0`); `y ≤ 2y_0 ⇔ e^{Ct} ≤ 2(1+y_0)/(1+2y_0)`, the hypothesis `ht` (`Real.exp_log`). `T_0 > 0` since `2(1+y_0) > 1+2y_0`. ∎ (Nothing says this is the *solution* of the ODE; only the closed form is used.)

```lean
/-- Integral Gronwall for one-sided integral inequalities (no regularity beyond boundedness/measurability). -/
theorem gronwall_int (C : ℝ) (hC : 0 ≤ C) {u : ℝ → ℝ} (hum : Measurable u) {Cu : ℝ} (hub : ∀ t, |u t| ≤ Cu) {T : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ u 0 + ∫ s in (0 : ℝ)..t, C * u s) : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ u 0 * Real.exp (C * t) := by sorry
```

*Proof.* `v(t) = u_0 + ∫_0^t C u`, continuous, `v' = C u ≤ C v` a.e.; `(v e^{−Ct})' ≤ 0` a.e.; this needs monotonicity from an a.e. derivative for absolutely continuous functions, awkward in Mathlib. **Recommended instead**: iterate the inequality `n` times, `u(t) ≤ u_0∑_{j<n}(Ct)^j/j! + C_u (Ct)^n/n!` for all `n` and `t ∈ [0,T]` (induction on `n`: `n = 0` is `u ≤ C_u`; the step inserts the bound for `n` under `∫_0^t C u`; this uses only `C ≥ 0`
(monotonicity of `∫`) and holds for either sign of `u_0`). Let `n → ∞`: `∑_{j<n}(Ct)^j/j! → e^{Ct}` (`Real.exp` series, `NormedSpace.expSeries`/`Real.summable_pow_div_factorial`) and `(Ct)^n/n! → 0`
(`FloorSemiring.tendsto_pow_div_factorial_atTop`, confirmed). Needs only `intervalIntegral.integral_mono_on`. ∎

### G2. `descending_comparison`  (paper L510-520; 60-100 lines)

```lean
/-- **Descending comparison** (paper L510-520). `Y_k` (`1 ≤ k ≤ N`) bounded measurable with
`Y_k(t) - Y_k(s) ≤ ∫_s^t C k (Y_k + Y_{k+1})` (`Y_{N+1} = 0`) and `Y_k(0) ≤ y_0^k`, `y_0 ≥ 1`, then
`Y_k(t) ≤ y(t)^k ≤ (2y_0)^k` for `t ≤ T_0`, where `y' = C y (1 + y)`, `y(0) = y_0`. Descending induction on `k` from `k = N`;
`u = Y_k - y^k` satisfies `u(t) ≤ ∫_0^t C k u^+`, so `u^+ = 0` by `gronwall_int`. -/
theorem descending_comparison (N : ℕ) (C y0 : ℝ) (hC : 0 < C) (hy0 : 1 ≤ y0) (Y : ℕ → ℝ → ℝ) {CY : ℝ}
    (hYm : ∀ k, Measurable (Y k)) (hYb : ∀ k t, |Y k t| ≤ CY) (hY0 : ∀ k, 1 ≤ k → k ≤ N → Y k 0 ≤ y0 ^ k)
    (hYN : ∀ t, Y (N + 1) t = 0) (hYnn : ∀ k t, 0 ≤ Y k t) {T : ℝ}
    (hY : ∀ k, 1 ≤ k → k ≤ N → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      Y k t - Y k s ≤ ∫ u in s..t, C * k * (Y k u + Y (k + 1) u))
    (hT : T ≤ Real.log (2 * (1 + y0) / (1 + 2 * y0)) / C) :
    ∀ k, 1 ≤ k → k ≤ N → ∀ t, 0 ≤ t → t ≤ T → Y k t ≤ (2 * y0) ^ k := by sorry
```

*Proof.* Let `y(t) = y_0e^{Ct}/(1+y_0−y_0e^{Ct})`, `y' = Cy(1+y)`, so `(y^k)' = Ck(y^k + y^{k+1})`, `y ≥ y_0 ≥ 1`, `y ≤ 2y_0` on `[0,T]` (`logistic_bound`, `T ≤ T_0`). Descending induction on `k = N+1, N, …, 1`: claim `Y_k ≤ y^k` on `[0,T]`
(`k = N+1`: `Y_{N+1} = 0 ≤ y^{N+1}`). Given the claim for `k+1`, `u = Y_k − y^k` satisfies `u(t) ≤ u(0) + ∫_0^t Ck[u + (Y_{k+1} − y^{k+1})] ≤ u(0) + ∫_0^t Ck u` and `u(0) ≤ y_0^k − y_0^k = 0`; `gronwall_int` with `C·k`
gives `u ≤ 0`. Finally `y^k ≤ (2y_0)^k`. Hypotheses on `Y`: measurable, bounded, `Y(0) ≤ y_0^k`. ∎

```lean
/-- Monotone limit `ρ_0 → ∞` (paper L519-520): if `μ_n ≪ dz` increase (`μ_n ≤ μ_{n+1}`) to a measure `μ`
and `Y(μ_n) ≤ B`, then `μ ≪ dz` and `Y(μ) ≤ B`. Proof: `μ(s) = sup μ_n(s) ≤ B^{1/p} (∫_s w^{-1/(p-1)})^{1/p'}` (Hölder), so `μ ≪ dz`
(`w > 0` is locally bounded below); `g_n = rnDeriv μ_n` increases a.e. to `g = rnDeriv μ` (`rnDeriv` monotone: `μ_n ≤ μ_{n+1}` and
`ae_le_of_forall_setLIntegral_le_of_sigmaFinite`), `lintegral_iSup`. -/
theorem Ynorm_iSup_le {I : Interaction} {N : ℕ} {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (μs : ℕ → Measure (Fin k → Phase))
    (hmono : Monotone μs) (hac : ∀ n, μs n ≪ volume) (μ : Measure (Fin k → Phase))
    (hlim : ∀ s, MeasurableSet s → μ s = ⨆ n, μs n s) {B : ℝ≥0∞} (hB : ∀ n, Ynorm I N hk l0 κ t (μs n) ≤ B) :
    μ ≪ volume ∧ Ynorm I N hk l0 κ t μ ≤ B := by sorry
```

### P1. `Y_ineq`  (the integrated differential inequality; 100-150 lines of assembly, no new analysis)

```lean
/-- `Y_k(t)` as a real number, `0` outside `1 ≤ k ≤ N` (so that `Y_{N+1} = 0`). -/
noncomputable def Yr (I : Interaction) (N : ℕ) (l0 κ : ℝ) (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (k : ℕ) (t : ℝ≥0) : ℝ :=
  if h : 0 < k ∧ k ≤ N then (Ynorm I N h.1 l0 κ t (μs k h.2 t)).toReal else 0

```

```lean
/-- **The differential inequality** `Y_k' ≤ C k (Y_k + Y_{k+1})` (paper L506-509): the assembly of `muK_density`, `muK_measurable_coe`,
`hier_weak_ineq`, `energy_inequality` (with `b` the regularised internal force, `W` truncated, `w` with the regularised potential: they agree
with the true objects `g_u`-a.e., because `g_u` vanishes unless all pair distances `> r_*`), `weight_bracket_bound`, `flux_bound`
and the bound `‖J‖² g^{p-2} ≤ (g^p ‖J‖^p)^{2/p} ... ` i.e. Hölder `∫ g^{p-2}|J|² w ≤ Y_k^{(p-2)/p} ‖J‖_{L^p(w)}²`
and Young (all exponents are written out in the blueprint, section 5). `C` depends on `(I, A, Cs, l0, κ)` but not on `N, k, ρ_0, M`. -/
theorem Y_ineq (A0 A M Cs l0 κ : ℝ) (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1) (hκ : (4 * I.σ + 2 * 256) * l0 + 1 ≤ κ)
    (hCs : 2 * I.c * κ * l0 ≤ 256 * Cs) (hAA : A0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N ≥ N0, ∀ [NeZero N] (μ1 : Measure Phase) [IsProbabilityMeasure μ1] (hμ1 : μ1 ≪ volume)
      (hbd : ∃ Λ : ℝ, μ1 ≤ ENNReal.ofReal Λ • volume) (ρ0 : ℝ) {Kt : Pos → Pos} (hK : RegKernel I (rStarE N I.ε / 2) Kt)
      (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (Zr : ℝ≥0 → Samp (UH N) N → Config N),
      IsRegProcess Kt (fun u : UH N => u.1) I.σ (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr →
      ∀ (k : ℕ), 1 ≤ k → k ≤ N → ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) ≤ Real.log 2 / κ →
        Yr I N l0 κ (fun k hk t => muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) k t
          - Yr I N l0 κ (fun k hk t => muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) k s
          ≤ ∫ u in (s : ℝ)..(t : ℝ), C * k *
              (Yr I N l0 κ (fun k hk t => muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) k u.toNNReal
                + Yr I N l0 κ (fun k hk t => muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0) W Zr hk t) (k + 1) u.toNNReal) := by
  sorry
```

*Proof* (paper L497-509). Fix `1 ≤ k ≤ N`, `ρ_0`, `N ≥ N_0`.
1. *Inputs.* `muK_density` (`g_k, g_{k+1}` bounded, carried by a compact set, **for fixed `ρ_0`**), `muK_measurable_coe` (joint version `g(t,z)` by `Kernel.rnDeriv`), `hier_weak_ineq` for `k < N` (HI with `J_i = Jflux`, `b =` regularised internal force with `Kt`) and `hier_weak_ineq_top` for `k = N` (HI with `J = 0`).
2. *Regularised data for `energy_inequality`.* `b = forceReg`-internal (Lipschitz, positions only); `W_f = min(W_k, C_* k²N²L)` (measurable, `0 ≤ W_f ≤ C_W`); weight `w̃_k = Ω e^{λ(t)H̃_k}` (`omegaFac`) with `H̃_k` the energy with `g̃` regularised below `r_*/2` and equal to `g` for `r ≥ r_*/2`: `C²` jointly in `(t,z)`, positive. By `Good ⇒ r_ij > r_*` and `g_k` a.e. supported there, all of `b, W_f, w̃` agree with the true objects `muK`-a.e. in `HI` and in the conclusion (`g^p w`: on the complement `g = 0`). The measure inequality `HI` for the *true* `genK` with `intForce` holds with `b` replaced by the regularised internal force (same on the support).
3. *Apply `energy_inequality`* (`σ>0`): `Y_k(t) − Y_k(s) ≤ ∫_s^t [∫ g^pw·(bracket) + C_{p,σ}∑_i∫g^{p−2}|J_i|²w]`, `bracket = (∂_t + 𝒯 + σΔ_v)w/w + (p/2)|∇_v log w|² − pW_k ≤ C_b k` pointwise on the support (`weight_bracket_bound`, using `row_bound`, `Good`).
4. *Flux term.* Hölder: `∫g^{p−2}|J_i|²w ≤ Y_k^{1−2/p}‖J_i‖_{L^p(w)}^2`; `flux_bound`: `‖J_i‖_{L^p(w)}^p ≤ C_A(Y_k + Y_{k+1})`, so `‖J_i‖² ≤ C(Y_k^{2/p}+Y_{k+1}^{2/p})`; Young `ab ≤ ((p−2)/p)a^{p/(p−2)} + (2/p)b^{p/2}`: `Y_k^{1−2/p}Y_{k+1}^{2/p} ≤ Y_k + Y_{k+1}`. Sum over `i ≤ k`: `≤ C_A k (Y_k + Y_{k+1})`. Total: `C k(Y_k + Y_{k+1})` with `C = C_b + C_{p,σ}C_A`, independent of `N, k, ρ_0`.
5. *Finiteness.* `Y_k(t) ≤ Cg^p ∫_𝒦 w < ∞` (group B) so `Yr` is a real number; `Y_{N+1} := 0` (the case `k = N`: `J_{N} = 0`, no flux term at all). `t ≤ log 2/κ` gives `λ ≥ λ_0/2` for the bracket. ∎

### P2. `prop_weights`

```lean
/-- **`prop:weights`** (paper L406-415; `p = 256`). Fix `λ_0` with `0 < 4λ_0 < α`, `2cλ_0 ≤ 1`. There is `C_0 ≥ 1` independent of `A, M`
such that for fixed `A_0 < A`, `M ≥ 1` there are `κ, C_*, C_A, T > 0` and `N_0` such that for `N ≥ N_0`, every initial law
`μ_N = f_in^{⊗N}`, every `ρ_0`, the transformed system (for a regularised process `Zr` with `ρ = r_*/2`) satisfies, for `t ∈ [0,T]`
and `1 ≤ i ≤ k ≤ N`: `Y_k(t) ≤ C_0^k` and (`k < N`) `‖J_{i,k}‖_{L^p(w_k)}^p ≤ C_A C_0^{k+1}`. The statement is for the full `g_k`
(`ρ_0 = ∞`, by monotone convergence from the large-ball versions, where the a priori finiteness holds); here it is stated for each
finite `ρ_0` with constants independent of `ρ_0`, which is what the limit needs. -/
theorem prop_weights (α Mα Λ : ℝ) (hα : 0 < α) (A0 : ℝ) :
    ∃ l0 : ℝ, 0 < l0 ∧ 4 * l0 < α ∧ 2 * I.c * l0 ≤ 1 ∧
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ A M : ℝ, A0 < A → 1 ≤ M → ∃ (κ Cs CA : ℝ) (T : ℝ≥0) (N0 : ℕ), 0 < κ ∧ 0 < Cs ∧ 0 ≤ CA ∧ 0 < T ∧
      ∀ N ≥ N0, ∀ [NeZero N] (fIn : Phase → ℝ), IsInitialDensity I.geom α Mα Λ fIn →
        ∀ (ρ0 : ℝ) {Kt : Pos → Pos} (hK : RegKernel I (rStarE N I.ε / 2) Kt) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
          (Zr : ℝ≥0 → Samp (UH N) N → Config N),
          IsRegProcess Kt (fun u : UH N => u.1) I.σ
            (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr →
          ∀ t : ℝ≥0, t ≤ T → ∀ k (hk : 0 < k) (hkN : k ≤ N),
            Ynorm I N hk l0 κ t
              (muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr hkN t)
              ≤ ENNReal.ofReal (C0 ^ k) ∧
            (∀ (hlt : k < N) (i : Fin k),
              LpW I N hk l0 κ t (Jflux I N k i
                (muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr (Nat.succ_le_of_lt hlt) t))
              ≤ ENNReal.ofReal (CA * C0 ^ (k + 1))) := by sorry
```

*Proof.* (i) *Choice of constants (the paper's "choosing first κ, then C_*, then T").* `λ_0` (`l0`): fix with `4λ_0 < α`, `2cλ_0 ≤ 1`, `λ_0 > 0`. `C_in = initial_Y_bound`, `y_0 := max(1, C_in)` (`≥ 1`), `C_0 := 2y_0` (independent of `A, M`; it depends on `A_0` through `C_in`). Given `A > A_0`, `M ≥ 1`:
`κ := (4σ+2p)λ_0 + 1` (so `hκ`), `C_* := 2cκλ_0/p + 1` (`hCs`, `> 0`), `C = Y_ineq`'s constant (depends on `A, C_*, κ, λ_0`), `T := min(1, log 2/κ, (1/C) log(2(1+y_0)/(1+2y_0)))` and `N_0` from `Y_ineq` (and from the later blueprint's requirement `N ≥ N_0`).
(ii) *Finite `ρ_0`.* `Yr` for `ρ_0` fixed: `Y_ineq` gives the differential inequality; the initial condition `Y_k(0) ≤ Y(initMarg) ≤ C_in^k ≤ y_0^k` (`muK_zero_le`, `Ynorm_mono`, `initial_Y_bound`); `Y_k` is measurable (Tonelli with the joint density) and bounded (group B); `descending_comparison` gives
`Y_k(t) ≤ (2y_0)^k = C_0^k` for `t ≤ T`. (iii) *Flux.* `flux_bound` at each `t` gives `‖J_{i,k}‖^p_{L^p(w_k)} ≤ C_A(C_0^k + C_0^{k+1}) ≤ 2C_AC_0^{k+1}`.
(iv) The statement for the whole `g_k` (no ball) is the monotone limit in `ρ_0` (`Ynorm_iSup_le`; `muK` is monotone in `ν`, `ν_{ρ_0} ↑ ν_∞` by monotone convergence, `survMeasure` is linear in `ν`); the flux bound for `ρ_0 = ∞` is then `flux_bound` again, **applied to the limit measure** ("apply (eq:flux) again for the signed fluxes", L520).
Degenerate: the constants are chosen *before* `N` and `ρ_0` (quantifier order `l0, C0, ∀ A M, ∃ κ Cs CA T N0, ∀ N, ρ_0`); `k = N` has `Y_{N+1} = 0` and no `J`. `T > 0`: all three entries are positive (`log 2/κ > 0` since `κ ≥ 1`). ∎

### P3. `dual_estimate` (paper `eq:dual`, L526-530)

```lean
/-- **`eq:dual`** (paper L526-530), the form used by the exit estimates: for `h ≥ 0` measurable,
`E[1_{t<ζ} h(Z'_{1:k})] = ∫ h dμ^{(k)}_t ≤ Y_k(t)^{1/p} (∫ h^{p'} w_k^{-1/(p-1)})^{1/p'}` (clock averaged out by `clock_survival`;
Hölder against the density, `p' = p/(p-1)`). -/
theorem dual_estimate (I : Interaction) (N : ℕ) [NeZero N] {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (μ : Measure (Fin k → Phase))
    (hμ : μ ≪ volume) {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ z, h z ∂μ ≤ (Ynorm I N hk l0 κ t μ) ^ (1 / (256 : ℝ)) *
      (∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ) := by sorry
```

*Proof.* `μ = g dz`: `∫ h dμ = ∫ h g = ∫ (h w^{-1/p}) (g w^{1/p}) ≤ (∫ h^{p'} w^{−p'/p})^{1/p'}(∫ g^pw)^{1/p}` (`ENNReal.lintegral_mul_le_Lp_mul_Lq`, confirmed; the `rpow` of `w` is applied to `ENNReal.ofReal w` with `w > 0`, `p'/p = 1/(p−1) = 1/255`).
This is the form used for exits: `E[1_{t<ζ}h(Z'_{1:k})] = ∫ h dμ^{(k)}_t` (`clock_survival` for the clock; the other stops are in `ζ_1` and the original `1_{t<ζ}`). The result has to be applied with `h` the indicator of an exit event expressed in the first `k` transformed labels. ∎

## 7. Where `p = 256` enters; exponent table (computed)

| step | condition on `p` | at `p = 256` |
|---|---|---|
| `K ∈ L^{p'}_{loc}(ℝ³)`, `|K| ≲ r^{-2}` (flux, near part) | `2p' < 3 ⇔ p > 3` | `2p' = 512/255 ≈ 2.008 < 3` |
| flux step `N^{1/(p−1)}(N^{-2})^{1−2p'/3} ≲ 1` | `1/(p−1) ≤ 2(p−3)/(3(p−1)) ⇔ p ≥ 9/2` | exponent `−503/765 ≈ −0.657` |
| energy inequality (`g^{p−2}`, Young) | `p ≥ 2` | ok |
| initial estimate | none beyond `4λ_0 < α`, `2λ_0/p < α` (`f_in^p ≤ Λ^{p−1}f_in`) | independent of `p` |
| `|𝒰| ≲ N^{-2}` | none (`k ≤ N`) | |
| later exit estimates (later blueprint; computed from L560-575) | `N^{3+3/p}R^{2d_0−1}`, `R = N^{−13/20}`, `d_0 = 3(1−1/p)`: exponent `−1/4 + 6.9/p ≤ −1/5 ⇔ p ≥ 138` (`p = 256`: `−0.223`); clock: `N^{1+1/p}R^{d_0−1}`: `−0.3 + 2.95/p ≤ −1/4 ⇔ p ≥ 59`; zero-set term `C N³R^{2d_0}`: `−0.9 + 3.9/p` | `p = 256 ≥ 138` |

So in *this* blueprint any `p ≥ 9/2` works; `p = 256` is dictated by the exit estimates (`p ≥ 138`) and is a power of two for convenience. All statements above carry `256` literally; a writer who prefers a parameter `p` should use `(hp : 9/2 ≤ p)` in `flux_bound`, `(hp : 2 ≤ p)` in `energy_inequality`, `weight_bracket_bound`, `Y_ineq`.

## 8. Degenerate-case review (consolidated)

* `N` small / `N = 0`: every theorem about `Good`, `row_bound`, `Qf` continuity needs `N ≥ 2` (`log N > 0`, `D, R > 0`); all uses are for `N ≥ N_0`.
* `k = 0`: excluded everywhere (`Y_k` needs `0 < k` for `w_k = Ω e^{λH}`); `k = N`: `J = 0`, `Y_{N+1} = 0` (`Yr` returns `0` outside `1 ≤ k ≤ N`).
* Empty sets: `Good` or retained set empty ⇒ `muK = 0`, `Y = 0`, all inequalities trivial; `Ynorm` of the zero measure is `0` (`rnDeriv 0 = 0` a.e.).
* `s > t`: every integrated inequality carries `s ≤ t`; `∫ u in s..t` is never used with `t < s`.
* Large steps: `t ≤ log 2/κ` (`λ ≥ λ_0/2`) and `T ≤ T_0` (denominator of `y` positive) are explicit hypotheses.
* Non-measurable functions under integrals: `Ynorm` uses `rnDeriv` (measurable) and `ENNReal` `lintegral` (no integrability needed); `Jflux` uses a Bochner integral of a measurable function (junk `0` if not integrable: it is integrable, `K ∈ L¹_loc`, `g_{k+1}` bounded and compactly supported). `Kernel.rnDeriv` replaces a non-measurable choice of the time-dependent density.
* Wrong-sign constants: `hCs : 2cκλ_0 ≤ pC_*` and `hκ` are the only sign-sensitive choices (checked in W1); `g ≥ −c/r − C_geom` covers both signs of `ε`; the Young constant is positive for `σ > 0`; `logistic_bound` needs `C > 0, y_0 > 0`.
* `ν` finite not probability: handled by scaling (section 0). `Zr` regularised vs singular: handled in P1 step 2.

## 9. Mathlib names confirmed in this blueprint

`ProbabilityTheory.Kernel.rnDeriv`, `Kernel.measurable_rnDeriv`, `Kernel.rnDeriv_eq_rnDeriv_measure`; `LipschitzWith.hausdorffMeasure_image_le`, instance `isAddHaarMeasure_hausdorffMeasure`;
`ae_le_of_forall_setLIntegral_le_of_sigmaFinite`; `Measure.withDensity_rnDeriv_le`, `Measure.absolutelyContinuous_of_le`; `LocallyBoundedVariationOn.ae_differentiableWithinAt`;
`ContDiffBump.convolution_tendsto_right`; `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `ConvexOn.map_integral_le`, `MemLp.exists_hasCompactSupport_eLpNorm_sub_le`,
`hasFDerivAt_integral_of_dominated_of_fderiv_le`, `measurePreserving_add_right`, `Measure.pi_map_piCongrLeft`, `Measurable.lintegral_prod_right'`, `Measure.measurable_of_measurable_coe`, `Real.add_one_le_exp`.
Not in Mathlib (to be proved): DiPerna–Lions commutator estimate, Minkowski's integral inequality (see LIMIT.md), monotonicity of `rnDeriv` under `≤` (derived from the lemma above), the antilipschitz bound of the flow of a Lipschitz ODE (`regSol_antilipschitz`, Gronwall run backwards between two existing solutions; item of `Infra/ODE/RegFlow`).

## Addition for STOPS (orchestrator): the frame centred at any label

`nuH_exchangeable` covers permutations that fix the first label. STOPS `dual_relabel` also needs, for every label `i`, that the law of the data in the frame centred at `i`, relabelled by a permutation sending the first label to `i`, is again `nuH`. Same computation (symmetry of the product law, the common marks `(Y, B_0)` do not move), 10-20 lines; belongs to group D.

## Correction to `Ynorm_mono`, `Ynorm_iSup_le`, `dual_estimate` (orchestrator)

All measures are assumed `SFinite` (in `Ynorm_iSup_le`: each `μs n` and the limit `μ`). `Measure.rnDeriv` is the density only if a Lebesgue decomposition exists; otherwise it is `0` by default and `dual_estimate` is false. All measures in the application are finite.

## Correction to the definition of `ζ_1` (orchestrator)

`zeta1 p = 0` also if `1 < ‖B0eff G B_0‖`, not only on `Disc`. Reason: before `ζ_1` the set `Good` bounds only `V - B_0`, whereas `StoppedSys.v_bdd` asks for a bound of `V` for *all* marks. The added event is null for `nuH` (`B_0` in the open unit ball), so `muK` and all exit probabilities are unchanged.
Bound before `ζ_1`: `‖V_i‖ ≤ M√L + 1`. In STOPS, `exit_decomposition` holds a.e.; at time `0` the new event is a null set.

## Shorter proof of I1 `initial_Y_bound` (orchestrator; replaces the text of I1; statements in `harness/blueprint/lean/InitY.lean`)

No Minkowski inequality and no explicit density. If `μ ≤ S dz` then `g = dμ/dz ≤ S`, so `∫ g^p w dz ≤ S^{p-1} ∫ g w dz = S^{p-1} ∫ w dμ`. It remains to bound the density of the initial marginal by `S^k` and to bound `∫ w_k dμ` by `C^k`.
1. `Ynorm_le_of_le_smul`: the interpolation above (`p - 1 = 255`).
2. `pi_map_castLE`: the first `k` factors of a product of `N` equal probability measures.
3. `initMarg_le`: drop the retained set and the ball `B_{ρ_0}` (both only lower the measure). `θ` on the first `k` particles depends only on `z_1,…,z_k,Y,B_0`, and the centre is label `0 < k`; so the marginal is `≤` the law of `θ_k` under `μ_1^{⊗k} ⊗ unif ⊗ unif`.
4. `theta_law_le`. Torus: `θ = id`, `μ_1^{⊗k} ≤ Λ^k dz`, `unif` has mass `1`. `ℝ³`: for `φ ≥ 0`, `∫ φ dlaw = |B_1|^{-2} ∫ μ_1(dz_1) ∫_{B×B} dY dB_0 ∫ ∏_{i≥2} μ_1(dz_i) φ((Y, v_1+B_0), (x_i-x_1+Y, v_i+B_0)_i)`; bound `μ_1(dz_i) ≤ Λ dz_i` for `i ≥ 2`,
   translate `z_i` for fixed `(z_1,Y,B_0)`, drop the restriction to the balls, translate `B_0`; there remains `|B_1|^{-2} Λ^{k-1} ∫ φ dz · μ_1(1)`. Take `S = max(1, Λ, |B_1|^{-2})`, so that `|B_1|^{-2}Λ^{k-1} ≤ S^k`.
5. `pair_g_sum`: `ℝ³` is `pair_g_sum_whole` (proved). Torus: `|g(x)| ≤ c/dist(x,ℤ³) + C_g` (`g_singular` near the lattice, `g_smooth`, periodicity and compactness of the cell away from it), then the same sum.
6. `initMarg_weight`: on the retained set `w_k ≤ Ω e^{l0 ∑|v_i|²} e^{l0 C k}` (`wk_zero_le_whole` is proved; same for the torus), `|v_i + B_0|² ≤ 2|v_i|² + 2`; `Ω ≤ e^{√2}` on `ℝ³` (`|Y| ≤ 1`) and `Ω ≤ e^{2k}` on the torus (`f_in = 0` off the cell, so the positions are in the cell a.e.).
   The integral factorises over particles: `(e^{…} ∫ e^{2 l0 |v|²} f_in)^k ≤ C^k`, as `2 l0 < α`. `l0 < α/4` bounds all constants independently of `l0`.

## Assembly of P1 and P2 (orchestrator; statements in `harness/blueprint/lean/Yineq.lean`; replaces the texts of P1, P2 where they differ)

**File 1, `Setting/Oddness.lean`: `g_neg`, `K_neg`.** Whole space: from `g_whole`; `K_neg` by the chain rule from `g_neg` (periods closed, so `g (-·) = g` near `x`), with `K_eq`.
Torus: put `u x = 0` if `x ∈ ℤ³`, `u x = g x - g (-x)` otherwise. `u` is periodic and `C^∞`: off `ℤ³` from `g_smooth`; near `n ∈ ℤ³`, `u (n + y) = h y - h (-y)` for `|y| < r` (also at `y = 0`) by `g_singular`.
`Δu = 0` off `ℤ³` by `g_laplacian`, hence everywhere by continuity (the complement of `ℤ³` is dense). Integration by parts on the closed unit cube (`MeasureTheory.integral_divergence_of_hasFDerivAt…` in
`Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean`, coordinates `Fin 3 → ℝ`) for the field `u ∇u`: opposite faces cancel by periodicity, so `∫_cube |∇u|² = -∫_cube u Δu = 0`, so `∇u = 0` on the cube by continuity,
everywhere by periodicity, `u` is constant, and `u 0 = 0`. No use of `g_mean`.

**File 2, `Hierarchy/WeightReg.lean`.** `exists_regPot`: `gt = θ g`, `θ` smooth, `0` on the closed set `{infDist ≤ ρ/2}` and `1` on the closed set `{infDist ≥ ρ}` (smooth Urysohn, `Mathlib/Geometry/Manifold/PartitionOfUnity.lean`).
Neither periodicity nor evenness of `gt` is needed. `wReg_bracket_le`: the set `{z : ∀ i ≠ j, ρ < rd}` with `ρ = r_*/2` is open and contains `z`, so all derivatives may be computed with `g`. With `λ = λ(t)`, `E = H_k(z)`:
* `∂_t w/w = -κ λ E`;
* `∇_{x_i} E = -(2/N) ∑_{j≠i} K(x_i - x_j) = -2 b_i` (for `j < i` the term is `+(2/N) K(x_j - x_i)`, use `K_neg`), and `∇_{v_i} E = 2 v_i`, so `∑_i (v_i·∇_{x_i}E + b_i·∇_{v_i}E) = 0`;
* `v·∇_x log Ω ≤ ∑_i |v_i|`, since `|∇⟨x⟩| ≤ 1`;
* `σ Δ_{v_i} w/w = σ (6 λ + 4 λ² |v_i|²)`; `|∇_{v_i} log w|² = 4 λ² |v_i|²`, times `128` gives `2·256 λ² |v_i|²`.

The sum is at most the left side of `weight_bracket_bound`, whose row hypothesis follows from `GoodConf` as in `row_bound` (S2).

**File 3, `Hierarchy/JointDensity.lean`.** `muK_ae_good`: `good_of_lt_zeta1` restricted to the first `k` labels (the sum over `j < k` is at most the sum over `j < N`). `exists_joint_density`: `t ↦ muK t` is a kernel (`muK_measurable_coe`), take
`Kernel.rnDeriv` with respect to the constant kernel `volume`, `t.toNNReal`, and multiply by the indicators of `t ≤ T`, `z ∈ 𝒦`, `GoodConf`, `rnDeriv ≤ Cg` (`muK_density`, `muK_ae_good`). `Jreg_bdd`: where `g ≠ 0` the pair `(i, last)` has
distance `> r_*`, so `|K| ≤ B` there (`K_region_bound`); integrate over the compact projection. `Jreg_pairing`: Fubini through `Fin.snoc` as in `marginal_withDensity`; everything is bounded with compact support.

**File 4, `Hierarchy/YIneq.lean`.** `energy_inequality` is applied with `b z i = N⁻¹ ∑_{j≠i} Kt (x_i - x_j)` (equal to `intForce` on `GoodConf`, Lipschitz, positions only), `Wf = min (Wk) (Cs N² L)` (equal to `Wk` on `GoodConf`: extend the row argument of
`Wk_le_of_good`; or use any bound valid on `GoodConf`), `J = Jreg` of the joint density of level `k + 1` (`0` if `k = N`), `g` the joint density, `w = wReg`, `T = t`. As `g = 0` off `GoodConf`, in every integral the regularised
objects may be replaced by the true ones pointwise. The flux term needs no Hölder inequality: pointwise `g^254 |J|² ≤ g^256 + |J|^256`, so `∑_i ∫ g^254 |J_i|² w ≤ k Y_k + ∑_i LpW(J_i) ≤ k (Y_k + C_A (Y_k + Y_{k+1}))` by `flux_bound`
(its hypothesis `l0/2 ≤ lam` is `t ≤ log 2/κ`). `C = Cb + C_{p,σ}(1 + C_A) + 1`. The constants come from `wReg_bracket_le` and `flux_bound`, before `N`.

**File 5, `Hierarchy/PropWeights.lean`.** `λ_0 = min(α/8, 1/(2c))`-like, `κ = (4σ+512)λ_0 + 1`, `C_* = 2cκλ_0/256 + 1`, `C_0 = 2 C_in`, `T = min(1, log 2/κ, log(2(1+C_in)/(1+2C_in))/C)`. `descending_comparison` is applied to
`Y k t = Yr k (max 0 (min t T))`; its measurability and bound come from `Ynorm_muK_bdd`; at `t = 0`: `muK_zero_le`, `Ynorm_mono`, `initial_Y_bound`. Then `flux_bound` with `CA' = 2 C_A`.
