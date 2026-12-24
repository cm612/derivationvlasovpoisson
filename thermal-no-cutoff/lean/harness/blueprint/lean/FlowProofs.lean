import Mathlib
import ThermalChaos.Infra.Flow

/-!
# Blueprint statements for the 10 open theorems of `Infra/Flow.lean` (Gate E2a)

Statements only (`sorry`).  Routes, sources and sizes: `harness/blueprint/E-PROOFS.md`, section 2.
Part A (`CoulombCutoff`) is a dependency of `ThermalChaos`: its lemmas are imported, not copied.
Parts C and D are copied with provenance.  `[R]` = risky / at the 150-line limit.

Global conventions of this file: `N ≥ 2` and `ValidGeometry g` as in the frozen statements; time `t ≥ 0`;
`liveFlow`/`liveLift` for `t < 0` or after death are junk (`lift`/`project` of the initial state): every statement
below mentions survival explicitly.  Constants `C, B, L` are existentially quantified BEFORE `ρ`, `N`, `Z`
only when the frozen statement does so (`B_correction`: `C` before `ρ`, `N`, `X`; here `C` depends on `g, Cρ` only).
-/

namespace ThermalChaos.FlowProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-! ## Notation used only in the plan -/

/-- Lift of a cell configuration. -/
def liftConfig (g : Geometry) {N : ℕ} (Z : Config g N) : LiftConfig N := fun i => lift g (Z i)

/-- Wrap every particle back to the cell. -/
noncomputable def projectConfig (g : Geometry) {N : ℕ} (Z : LiftConfig N) : Config g N :=
  fun i => project g (Z i)

/-- Survival on the lift (same body as `survives`, with the initial lift as variable). -/
def liftSurvives (g : Geometry) (s : Sign) {N : ℕ} (t : ℝ) (Z : LiftConfig N) : Prop :=
  0 ≤ t ∧ ∃ S : ℝ, t < S ∧ ∃ γ, TrajectoryOn g s Z S γ

/-- Canonical lifted flow (same choice as `liveLift`, which equals `liftFlow` at `liftConfig`). -/
noncomputable def liftFlow (g : Geometry) (s : Sign) {N : ℕ} (t : ℝ) (Z : LiftConfig N) : LiftConfig N := by
  classical
  exact if h : liftSurvives g s t Z then Classical.choose (Classical.choose_spec h.2).2 t else Z

/-- Energy on the lift: `hamiltonian` of the wrapped configuration, written on lifts. -/
noncomputable def hamLift (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) : ℝ :=
  (∑ i, (‖(Z i).2‖^2/2 + W g (Z i).1)) -
    s.val * q N * (∑ i, ∑ j ∈ Finset.Ioi i, green g ((Z i).1 - (Z j).1))

/-- Time reversal of a lifted configuration. -/
def flipVel {N : ℕ} (Z : LiftConfig N) : LiftConfig N := fun i => ((Z i).1, -(Z i).2)

/-- Pairs at periodic distance greater than `ρ` (strictly) on `[0,T]` along a path. -/
def SepOn (g : Geometry) {N : ℕ} (ρ T : ℝ) (γ : ℝ → LiftConfig N) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ i j : Fin N, i ≠ j → ρ < distance g (γ t i).1 (γ t j).1

/-- `liveLift` is `liftFlow` at the initial lift: definitional (both unfold to the same `dite`). -/
theorem liveLift_eq_liftFlow (g : Geometry) (s : Sign) {N : ℕ} (t : ℝ) (Z : Config g N) :
    liveLift g s t Z = liftFlow g s t (liftConfig g Z) := by
  rfl

/-! ## FA. `local_particle_flow` -/

/-- FA1. The singular set is closed (torus: coordinates in `ℤ`, `Int.isClosedEmbedding_coe_real`; trap `{0}`).
Part C `Infra/ODE/Field.lean` `isOpen_collisionFree` is the same fact for the `Interaction` structure.  15 lines. -/
theorem fa_singular_closed (g : Geometry) : IsClosed (singularSet g) := by
  sorry

/-- FA2. `green g` is `C^∞` off the singular set (torus: spec `smooth`; trap: `‖x‖⁻¹`, `contDiffAt_norm`).
Part of the frozen `green_bounds`: quote it (`green_bounds g hg`, second component) to avoid duplicating. -/
theorem fa_green_smooth (g : Geometry) (hg : ValidGeometry g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (green g) (singularSet g)ᶜ := by
  sorry

/-- FA3. Clauses 1-2 of `local_particle_flow`: the distinct set is open (finite intersection of preimages of the open
`(singularSet g)ᶜ` under the continuous maps `Z ↦ Z i .1 - Z j .1`) and the field is `C^∞` on it.
`gradient` of a `C^∞` function is `C^∞` on the open set (Part C `Infra/ODE/Field.lean` `kernel_contDiffOn`,
`force_contDiffOn`: same proof with `-∇W` added, `W` a polynomial; Part C has no `W`).  Here `N` arbitrary. 60 lines. -/
theorem fa_open_smooth (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) :
    IsOpen {Z : LiftConfig N | distinct g Z} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (particleField g s (N := N)) {Z | distinct g Z} := by
  sorry

/-- FA4. Local existence.  Mathlib: `IsPicardLindelof.of_contDiffAt_one` + `exists_eq_forall_mem_Icc_eq_picard`
(file `Analysis/ODE/PicardLindelof.lean`) for the autonomous `C^1` field at a distinct point, then
`hasDerivWithinAt_picard_Icc`; positivity of `S`: Picard gives a symmetric interval, restrict to `Icc 0 S`.
Alternative: Part C `Infra/ODE/LocalExistence.lean` `exists_local_partSol` (noise-free: the Wiener path is `0`).
Distinctness of `γ t` along the solution: the distinct set is open and `γ` is continuous (shrink `S`).  80 lines. -/
theorem fa_local_exist (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (Z : LiftConfig N)
    (hZ : distinct g Z) : ∃ S : ℝ, ∃ γ, TrajectoryOn g s Z S γ := by
  sorry

/-- FA5. Uniqueness on the common interval.  Mathlib `ODE_solution_unique_of_mem_Icc_right` (needs
`LipschitzOnWith K F U` for a set `U` containing both paths): take `U = ` a compact neighbourhood of the compact
union of the two paths inside the open distinct set (`closedThickening`), `ContDiffOn` ⇒ locally Lipschitz ⇒
`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` (Mathlib `Topology/Algebra/MetricSpace/Lipschitz.lean`).
Part C `Infra/ODE/Uniqueness.lean` `isParticleSol_unique` is the same statement with noise.  60 lines.
Hidden hypothesis: both `TrajectoryOn` give `distinct` along the path (so the paths lie in the open set). -/
theorem fa_unique (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (Z : LiftConfig N)
    (S S' : ℝ) (γ γ' : ℝ → LiftConfig N) (h : TrajectoryOn g s Z S γ) (h' : TrajectoryOn g s Z S' γ') :
    ∀ t ∈ Icc 0 (min S S'), γ t = γ' t := by
  sorry

/-! ## FB. `lifetime_facts` -/

/-- FB1. Canonical value of `liftFlow`: for any trajectory `γ` of `Z` on `[0,S]` and `liftSurvives t Z` with
`t ≤ S`, `liftFlow t Z = γ t` (FA5: the chosen trajectory and `γ` agree on `[0, min]`).  Hidden: `t ≤ S` is needed, otherwise
the chosen trajectory may live longer than `γ`.  30 lines. -/
theorem fb_liftFlow_eq (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : LiftConfig N)
    (S : ℝ) (γ : ℝ → LiftConfig N) (hγ : TrajectoryOn g s Z S γ) (t : ℝ) (ht : t ∈ Icc 0 S)
    (hs : liftSurvives g s t Z) : liftFlow g s t Z = γ t := by
  sorry

/-- FB2. Lifetime and survival (clauses 1-2 of `lifetime_facts`): `lifetime ≥ ofReal S > 0` for the `S` of FA4;
`survives t ↔ ofReal t < lifetime` from the definition of `sSup` in `ℝ≥0∞`: (`→`) `t < S ≤ lifetime`; (`←`) `lt_sSup_iff`
gives `r = ofReal S` with `ofReal t < ofReal S`, hence `t < S` as `0 ≤ t`.  `t < 0` is excluded by the hypothesis `0 ≤ t`
(for `t < 0`, `survives` is false while `ofReal t = 0 < lifetime` may hold).  Empty set: `lifetime = 0` and `survives`
false, consistent.  50 lines. -/
theorem fb_lifetime_survives (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (hN : 2 ≤ N)
    (Z : Config g N) (hd : distinct g (liftConfig g Z)) :
    0 < lifetime g s Z ∧ ∀ t : ℝ, 0 ≤ t → (survives g s t Z ↔ ENNReal.ofReal t < lifetime g s Z) := by
  sorry

/-- FB3. Clause 3: for `T > 0` surviving, `fun t => liveLift t Z` is a trajectory on `[0,T]`: by FB1 it agrees on
`[0,T]` with a trajectory `γ` of length `S > T`, and `TrajectoryOn` is preserved by shrinking `S` to `T`
(`HasDerivWithinAt.mono`, `ContinuousOn.mono`, `Icc_subset_Icc`).  40 lines. -/
theorem fb_trajectory_restrict (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (Z : Config g N)
    (T : ℝ) (hT : 0 < T) (hs : survives g s T Z) :
    TrajectoryOn g s (liftConfig g Z) T (fun t => liveLift g s t Z) := by
  sorry

/-! ## FC. Energy, velocity bound, `finite_lifetime_close` -/

/-- FC1. Lattice invariance of the acceleration, torus: shifting each particle by its own lattice vector does not change
any acceleration (`green` periodic, hence `gradient (green)` periodic; `W = 0`).  Trap: no statement.  20 lines.
Also `hamLift` is invariant (so `hamiltonian (projectConfig Z) = hamLift Z`, FC2). -/
theorem fc_shift_invariant {N : ℕ} (s : Sign) (Z : LiftConfig N) (k : Fin N → Pos)
    (hk : ∀ i, k i ∈ lattice) (i : Fin N) :
    particleAcceleration .torus s (fun j => ((Z j).1 + k j, (Z j).2)) i = particleAcceleration .torus s Z i := by
  sorry

/-- FC2. `hamiltonian` of the wrapped configuration is `hamLift` of the lift (`project` shifts positions by lattice
vectors; `green` periodic, `W = 0` on the torus; trap: `project` is the identity on positions).  15 lines. -/
theorem fc_hamiltonian_project (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) :
    hamiltonian g s (projectConfig g Z) = hamLift g s Z := by
  sorry

/-- FC3 [R]. Energy conservation along a trajectory: `d/dt hamLift (γ t) = 0`.  With
`a_i = −∇W(x_i) + s q Σ_{j≠i}∇G(x_i−x_j)`:
`d/dt = Σ_i v_i·∇W(x_i) + Σ_i v_i·a_i − s q Σ_{i<j}∇G(x_i−x_j)·(v_i−v_j)
      = s q [Σ_i Σ_{j≠i}∇G(x_i−x_j)·v_i − Σ_{i<j}∇G(x_i−x_j)·(v_i−v_j)] = 0`,
because `∇G` is odd (`green` even by `green_bounds`, differentiable off the singular set; `distinct` along the path), which
turns `Σ_{j≠i}` over ordered pairs into `Σ_{i<j}∇G(x_i−x_j)·(v_i−v_j)`.  Then `constant_of_derivWithin_zero` on `Icc`.
Hidden: `HasDerivWithinAt` at the endpoints is one-sided; the chain rule needs `DifferentiableAt (green g)` at `x_i − x_j`,
true because `distinct`.  Sign: `s.val = ±1` enters linearly, both signs checked.  120 lines (split: derivative formula,
oddness double sum). -/
theorem fc_energy_const (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S : ℝ)
    (γ : ℝ → LiftConfig N) (h : TrajectoryOn g s Z S γ) : ∀ t ∈ Icc 0 S, hamLift g s (γ t) = hamLift g s Z := by
  sorry

/-- FC4. Velocity bound when pairs are separated: constants BEFORE `b`, `N`, `Z` (from `green_bounds`):
`∃ C, ∀ N b Z, (∀ i≠j, b ≤ distance g (Z i).1 (Z j).1) → Σ‖v_i‖²/2 ≤ hamLift Z + N C (1 + b⁻¹)`.
Proof: `kin = hamLift − ΣW + s q Σ_{i<j}G ≤ hamLift + q·(N(N−1)/2)·C(1+1/b)` using `W ≥ 0` (`W g x = ω²‖x‖²/2` or `0`),
`|G(x)| ≤ C(1+1/distance)` and `−G ≤ C` (the attract case needs the upper bound of `G`, the repel case the lower bound `−C`).
`b > 0` is needed (`b⁻¹`); for `b ≤ 0` no pair statement is false but vacuous only if one adds `0 < b`.  Check: `N = 2`, `b → 0`
the bound blows up as it should.  40 lines. -/
theorem fc_velocity_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (b : ℝ), 0 < b → ∀ Z : LiftConfig N,
      (∀ i j : Fin N, i ≠ j → b ≤ distance g (Z i).1 (Z j).1) →
        ∑ i, ‖(Z i).2‖^2/2 ≤ hamLift g s Z + N * (C * (1 + b⁻¹)) := by
  sorry

/-- FC5 [R]. Exit lemma: a trajectory with finite lifetime leaves every compact `K ⊆ {distinct}`.  Port of Part C
`Infra/ODE/Continuation.lean` `particle_lifetime_exit` (+ `exists_uniform_step`, `particle_lifetime_pos`), autonomous and
noise-free (delete `w`).  Route: if `liveLift t Z ∈ K` for all `t < L := lifetime < ⊤`, the field is bounded on `K`
(continuous), so `γ` is Lipschitz, extends continuously to `L` with `γ L ∈ K` (closed), a local solution at `γ L` (FA4)
glued to `γ` (derivative at `L`: both one-sided derivatives equal `F(γ L)` by continuity of `F`) gives a trajectory of length
`> L`, contradicting `sSup`.  Hidden: `Z` distinct (else `lifetime = 0`).  120 lines. -/
theorem fc_exit (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : Config g N)
    (hd : distinct g (liftConfig g Z)) (hf : lifetime g s Z < ⊤) (K : Set (LiftConfig N))
    (hK : IsCompact K) (hKd : K ⊆ {Z | distinct g Z}) :
    ∃ t : ℝ, survives g s t Z ∧ liveLift g s t Z ∉ K := by
  sorry

/-- FC6. Compactness of the set used in FC5: `K(R, b, V) = {Z : ‖x_i‖ ≤ R, ‖v_i‖ ≤ V, pairs at periodic distance ≥ b}` is compact
in `LiftConfig N` and contained in `distinct g` (`distance = 0 ↔ x−y ∈ singularSet`, `geometry_facts`, with `b > 0`).
Closedness: `distance` continuous (`geometry_facts`).  For the torus the positions of the LIFT are bounded as well since the
trajectory starts in the cell and `‖x_i(t)‖ ≤ ‖x_i(0)‖ + ∫‖v‖`.  40 lines. -/
theorem fc_compact_set (g : Geometry) (N : ℕ) (R V b : ℝ) (hb : 0 < b) :
    IsCompact {Z : LiftConfig N | (∀ i, ‖(Z i).1‖ ≤ R ∧ ‖(Z i).2‖ ≤ V) ∧
      ∀ i j : Fin N, i ≠ j → b ≤ distance g (Z i).1 (Z j).1} ∧
    {Z : LiftConfig N | (∀ i, ‖(Z i).1‖ ≤ R ∧ ‖(Z i).2‖ ≤ V) ∧
      ∀ i j : Fin N, i ≠ j → b ≤ distance g (Z i).1 (Z j).1} ⊆ {Z | distinct g Z} := by
  sorry

/-- FC7. Position bound along a trajectory: `‖x_i(t)‖ ≤ ‖x_i(0)‖ + t·V` when `‖v_i‖ ≤ V` on `[0,t]` (mean value inequality
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`).  20 lines. -/
theorem fc_position_bound (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S : ℝ)
    (γ : ℝ → LiftConfig N) (h : TrajectoryOn g s Z S γ) (V : ℝ) (hV : ∀ t ∈ Icc 0 S, ∀ i, ‖(γ t i).2‖ ≤ V) :
    ∀ t ∈ Icc 0 S, ∀ i, ‖(γ t i).1‖ ≤ ‖(Z i).1‖ + t * V := by
  sorry

/-! ## FD. Regularised flows: measurability, openness, volume (`flow_measurable`, `flow_volume`) -/

/-- FD1 [R]. Globally Lipschitz regularisation of the acceleration, in the Hamiltonian form needed by Part A
`hamFlow_measurePreserving` (`E = Fin N → Pos`, field `(v, a(x))`).  `a_i(x) = −∇W(x_i) + s q Σ_{j≠i} θ(d(x_i−x_j)/ρ) ∇G(x_i−x_j)`
with `θ = 0` on `[0,1/2]`, `1` on `[1,∞)`, smooth (Part C `RegKernel.lean` `theta`, `regKernel`, `RegKernel` structure,
`fderiv_K_region_bound`, `K_region_bound`, `bound_region_torus`; Part C `Measurability.lean` `forceReg`, `forceReg_lipschitz`).
Lipschitz: `−∇W` is linear (`ω² x`, or `0`); `z ↦ θ(d(z)/ρ)∇G(z)` is `C^1` on `Pos` (it vanishes near the singular set),
with derivative bounded by `green_bounds` (`d ≥ ρ/2`) AND globally (torus: periodic and continuous on the compact quotient; trap:
`≤ C(1+(ρ/2)^{-3})`), so Lipschitz by the mean value inequality on the convex `Pos`.  Needs `ρ > 0` and the periodic distance
`d` Lipschitz (GA4).  `N = 0, 1`: `a` linear or zero, fine.  Agreement on `ρ`-separated configurations as stated. 150 lines [R]. -/
theorem fd_reg_acc (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (L : NNReal) (a : (Fin N → Pos) → (Fin N → Pos)), LipschitzWith L a ∧
      ∀ Z : LiftConfig N, (∀ i j : Fin N, i ≠ j → ρ ≤ distance g (Z i).1 (Z j).1) →
        ∀ i, a (fun k => (Z k).1) i = particleAcceleration g s Z i := by
  sorry

/-- FD2. Regularised flow of `fd_reg_acc` and its properties, all from Part A: `exists_flow_of_lipschitz` (`IsFlow`),
`flow_lipschitz_in_initial`, `continuous_flow` (joint continuity), `flow_neg_comp`/`flow_bijective` (inverse `Φ(−t)`),
`hamFlow_measurePreserving` (Liouville; conjugate by `MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N)` exactly as in
Part A `particleFlow_measurePreserving`, Liouville.lean 228-262, with the autonomous `G := fun _ => a`).  Statement: for the
field `fieldReg Z = (v, a(x))` there is `Φ` jointly continuous, measure preserving and bijective for every `t`.  70 lines
(assembly only). -/
theorem fd_reg_flow {N : ℕ} (L : NNReal) (a : (Fin N → Pos) → (Fin N → Pos)) (ha : LipschitzWith L a) :
    ∃ Φ : ℝ → LiftConfig N → LiftConfig N,
      Continuous (Function.uncurry Φ) ∧ (∀ Z, Φ 0 Z = Z) ∧
      (∀ Z t, HasDerivAt (fun r => Φ r Z) (fun i => ((Φ t Z i).2, a (fun k => (Φ t Z k).1) i)) t) ∧
      (∀ t, MeasurePreserving (Φ t) (volume : Measure (LiftConfig N)) volume) ∧
      (∀ t Z, Φ (-t) (Φ t Z) = Z) := by
  sorry

/-- FD3. Agreement: if the regularised path stays `ρ`-separated (strictly) on `[0,T]`, then it is a true trajectory on a longer
interval: strictness gives a margin (Part C `Measurability.lean` `exists_margin`, `exists_extension`), on the margin the field
equals `particleField` (FD1), so `TrajectoryOn` with `S > T`.  Port of Part C `lt_lifetime_of_sep`/`regSol_isParticleSol`.
Hidden: `T ≥ 0`; `ρ > 0`.  50 lines. -/
theorem fd_agree (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (L : NNReal)
    (a : (Fin N → Pos) → (Fin N → Pos)) (ha : LipschitzWith L a)
    (hag : ∀ Z : LiftConfig N, (∀ i j : Fin N, i ≠ j → ρ ≤ distance g (Z i).1 (Z j).1) →
        ∀ i, a (fun k => (Z k).1) i = particleAcceleration g s Z i)
    (Φ : ℝ → LiftConfig N → LiftConfig N) (hΦ0 : ∀ Z, Φ 0 Z = Z)
    (hΦd : ∀ Z t, HasDerivAt (fun r => Φ r Z) (fun i => ((Φ t Z i).2, a (fun k => (Φ t Z k).1) i)) t)
    (Z : LiftConfig N) (T : ℝ) (hT : 0 ≤ T) (hsep : SepOn g ρ T (fun t => Φ t Z)) :
    ∃ S : ℝ, T < S ∧ ∃ γ, TrajectoryOn g s Z S γ ∧ ∀ t ∈ Icc 0 T, γ t = Φ t Z := by
  sorry

/-- FD4. Exhaustion (converse of FD3): a trajectory on `[0,S]`, `T < S`, is eventually separated: its pair distances are
continuous and positive on the compact `[0,T]` (`distance g x y = 0 ↔ x - y ∈ singularSet`, and `distinct`), so `≥ m > 0`;
for `ρ < m` the regularised path agrees with `γ` (uniqueness of the regularised ODE: the two coincide as long as
`ρ`-separated, a connectedness argument on `[0,T]`: Part C `exists_sepSet_of_lt`).  Quantifier: `∃ ρ > 0` (equivalently `∃ n`,
`ρ = 1/(n+1)`) AFTER `Z, T`.  70 lines. -/
theorem fd_exhaust (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S T : ℝ)
    (γ : ℝ → LiftConfig N) (hγ : TrajectoryOn g s Z S γ) (hT : 0 ≤ T) (hTS : T < S) :
    ∃ ρ : ℝ, 0 < ρ ∧ SepOn g ρ T γ := by
  sorry

/-- FD5 [R]. Continuity of the lifted flow on the survival domain, and its openness.  `liftSurvives` contains the closed condition
`0 ≤ t`, so the domain `D = {(t,Z) | liftSurvives t Z}` is NOT open in `ℝ × LiftConfig N` (at `t = 0`, `(−1/n, Z) → (0, Z)`).  Correct
statement: `D = U ∩ {t ≥ 0}` with `U = {(t,Z) | ∃ S > t, ∃ γ, TrajectoryOn Z S γ}` OPEN (no sign condition on `t`: for `t < 0` it is
`{Z | distinct}`, open by FA3), hence `D` is measurable (open ∩ closed half space) and every slice `{Z | liftSurvives t Z}`, `t ≥ 0`, is open
(preimage of `U` under the continuous `Z ↦ (t,Z)`).  Continuity of `liftFlow` on `D` (relative topology): around `(t₀,Z₀) ∈ D` pick `T' > t₀`
and `ρ` (FD4), `Φ_ρ` (FD2); the set `{(t,Z) | t < T', SepOn ρ T' (Φ_ρ · Z)}` is open (joint continuity of `Φ_ρ` and compactness of `[0,T']`:
tube lemma), contained in `U` by FD3, and on its intersection with `{t ≥ 0}` `liftFlow = Φ_ρ` by FB1.  The slice `t = 0`:
`liftFlow 0 Z = Z`.  Strict `t < T'` is essential because `liftSurvives` has `t < S`.  100 lines [R]. -/
theorem fd_lift_open_continuous (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) :
    (∃ U : Set (ℝ × LiftConfig N), IsOpen U ∧
        {p : ℝ × LiftConfig N | liftSurvives g s p.1 p.2} = U ∩ {p | 0 ≤ p.1}) ∧
      (∀ t : ℝ, 0 ≤ t → IsOpen {Z : LiftConfig N | liftSurvives g s t Z}) ∧
      ContinuousOn (fun p : ℝ × LiftConfig N => liftFlow g s p.1 p.2) {p | liftSurvives g s p.1 p.2} := by
  sorry

/-- FD6. Descent from the lift to the cell: `{Z : Config g N | survives t Z}` is open in the subspace topology (preimage of the open
lift domain under the continuous `liftConfig g` (`Subtype.val` continuous)), `survives t Z ↔ liftSurvives t (liftConfig g Z)`
(by definition).  Torus: no periodic invariance is needed for openness.  Measurability of `lifetime`: for `a : ℝ≥0∞`,
`{a < lifetime} = ⋃`: use `measurable_of_Ioi`, `a = ⊤` empty, `a = ofReal t` the survival domain (FB2) (`t ≥ 0`), `a < ... ` fine.
Joint measurability of `liveFlow`: on the measurable domain `{(t,Z) | survives}` (open ∩ closed half space `t ≥ 0`, FD5; only the slices `t ≥ 0` are open) it is
`projectConfig ∘ liftFlow ∘ (id × liftConfig)`, continuous composed with measurable `wrap`/`project` (GA5); off the domain it
is `Z`.  `Measurable.piecewise`.  killedFlow: `Sum.inl`/`Sum.inr` of measurable pieces on measurable domain.  80 lines. -/
theorem fd_cell_measurable (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) :
    (∀ t : ℝ, 0 ≤ t → IsOpen (survivalDomain g s N t)) ∧
    Measurable (lifetime g s (N := N)) ∧
    Measurable (fun p : ℝ × Config g N => liveFlow g s p.1 p.2) ∧
    Measurable (fun p : ℝ × Config g N => killedFlow g s p.1 p.2) := by
  sorry

/-- FD7. Permutation symmetry: `π` permutes particles, `particleAcceleration` is equivariant (`q N` unchanged, sum over `j ≠ i`
reindexed), so `γ ∘ π` is a trajectory of `Z ∘ π`; with FB1: `liftFlow t (Z ∘ π) = liftFlow t Z ∘ π`, `survives` symmetric; then
`killedFlow` and `SymmetricEvent` of the survival domain.  `Equiv.Perm` acts by `Z ↦ Z ∘ π`.  60 lines. -/
theorem fd_symmetric (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    SymmetricEvent g (survivalDomain g s N t) ∧
      ∀ (π : Equiv.Perm (Fin N)) (Z : Config g N),
        killedFlow g s t (fun i => Z (π i)) = fun i => killedFlow g s t Z (π i) := by
  sorry

/-- FD8. Time reversal.  If `γ` is a trajectory of `Z` on `[0,S]` then `r ↦ flipVel (γ (S − r))` is a trajectory of
`flipVel (γ S)` on `[0,S]`: `x̃(r) = x(S−r)`, `ṽ(r) = −v(S−r)`, `x̃' = −v(S−r) = ṽ`, `ṽ' = v'(S−r) = a(x(S−r)) = a(x̃)`.
Accelerations depend on positions only.  40 lines. -/
theorem fd_reverse (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S : ℝ) (γ : ℝ → LiftConfig N)
    (h : TrajectoryOn g s Z S γ) :
    TrajectoryOn g s (flipVel (γ S)) S (fun r => flipVel (γ (S - r))) := by
  sorry

/-- FD9a. Backward uniqueness on the lift: `liftFlow t` is injective on `{Z | liftSurvives t Z}`.  Two initial lifts with the same
value at time `t` have trajectories `γ, γ'` of length `S > t`; restrict to length `t` (TrajectoryOn shrink), reverse both (FD8): the
reversed paths solve the same ODE from the same point, FA5 gives equality on `[0,t]`, hence `Z = γ t reversed = Z'`.  Hidden: `t > 0`
for `TrajectoryOn` (positive length); `t = 0` is `liftFlow 0 Z = Z` (the trajectory value at `0`).  40 lines. -/
theorem fd_lift_injOn (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    InjOn (liftFlow g s t) {Z : LiftConfig N | liftSurvives g s t Z} := by
  sorry

/-- FD9 [R]. Injectivity on the cell.  (a) is FD9a.  (b) Torus: if `Z, Z'` are cell configurations
surviving at `t` and `projectConfig (liftFlow t (liftConfig Z)) = projectConfig (liftFlow t (liftConfig Z'))`, then the two
end points differ by a per-particle lattice vector `k`; the path `γ' − k` (FC1: shift invariance) is a trajectory ending at the
end point of `γ`, so by FD9a `lift Z' − k = lift Z`; both lie in the cell, so `k = 0` (`x ∈ cell, x + k ∈ cell, k ∈ lattice ⇒ k = 0`)
and `Z = Z'`.  Trap: `project` is the identity.  Statement is the `InjOn` clause of `flow_volume`.  100 lines. -/
theorem fd_injOn (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    InjOn (liveFlow g s t) (survivalDomain g s N t) := by
  sorry

/-- FD10 [R]. Volume on the lift: on `liftSurvives`-domain `D_t = {Z | liftSurvives t Z}` the map `liftFlow t` is injective (FD9a),
and for measurable `A ⊆ D_t` with `A ⊆ {Z | SepOn ρ T (Φ_ρ · Z)}` (`T > t`) we have `liftFlow t = Φ_ρ t` on `A`, so
`volume (liftFlow t '' A) = volume A` by FD2 (`MeasurePreserving.measure_preimage_equiv`/injectivity).  The sets
`A_n = D_t ∩ Sep_{1/(n+1)}` increase to `D_t` (FD4) and are measurable (open slices of FD5, `t ≥ 0`); monotone convergence for `A ∩ A_n`.  Also
measurability of the image: `liftFlow t '' A_n = Φ_ρ t '' A_n` image of an open set under a homeomorphism (`Φ(-t)` inverse),
hence open, so `liftFlow t '' D_t = ⋃_n` is measurable (an `F_σ`/open-union).  Statement: for measurable `A ⊆ D_t`,
`liftFlow t '' A` measurable and `volume (liftFlow t '' A) = volume A`.  120 lines [R]. -/
theorem fd_lift_volume (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (A : Set (LiftConfig N)) (hA : MeasurableSet A) (hAD : ∀ Z ∈ A, liftSurvives g s t Z) :
    MeasurableSet (liftFlow g s t '' A) ∧ volume (liftFlow g s t '' A) = volume A := by
  sorry

/-- FD11. Descent of the measure.  (a) `configMeasure g N` is the pushforward/restriction of `volume` on `LiftConfig N` to the set
`liftConfig '' univ` (cell positions, all velocities), i.e. `configMeasure g N B = volume (liftConfig g '' B)` for measurable `B`
(`positionMeasure = volume.comap Subtype.val` and `MeasurableEmbedding.comap_apply`; `Measure.pi` of comaps: `Measure.pi_map_pi`
reversed, or compare on boxes with `Measure.pi_eq`).  (b) For measurable `A ⊆ LiftConfig N` on which `projectConfig g` is injective,
`configMeasure g N (projectConfig g '' A) = volume A`: decompose `A = ⨆_{k ∈ (ℤ^3)^N}` over the countable family of
translates of `cell^N × ℝ^{3N}` (the `IsAddFundamentalDomain` of `box_isAddFundamentalDomain` for the product lattice, Part C
`Limit/Kernel.lean`), `projectConfig` is the translation by `−k` on each piece, the images are disjoint by injectivity.  Trap:
`projectConfig` is the identity.  100 lines. -/
theorem fd_descent (g : Geometry) (N : ℕ) (A : Set (LiftConfig N)) (hA : MeasurableSet A)
    (hinj : InjOn (projectConfig g) A) :
    MeasurableSet (projectConfig g '' A) ∧ configMeasure g N (projectConfig g '' A) = volume A := by
  sorry

/-! ## FE. Laws, `B`, likelihood, paths -/

/-- FE1. Product of `withDensity`: `Measure.pi (fun _ => μ.withDensity (ofReal ∘ f)) = (Measure.pi (fun _ => μ)).withDensity
(fun x => ∏ i, ofReal (f (x i)))` for σ-finite `μ` and measurable real `f` (finite values: the `ofReal` makes `withDensity`
σ-finite, which `Measure.pi` needs).  Route: `Measure.pi_eq` on measurable boxes + Part A `lintegral_fin_prod_pi`; Part A
`initialLaw_eq_withDensity` is this statement for `Phase` and `volume`, copy its proof.  40 lines.  Hidden: `f` real-valued, NOT
`ℝ≥0∞`-valued with `∞` (not σ-finite then). -/
theorem fe_pi_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (f : α → ℝ)
    (hf : Measurable f) (N : ℕ) :
    Measure.pi (fun _ : Fin N => μ.withDensity (fun x => ENNReal.ofReal (f x))) =
      (Measure.pi (fun _ : Fin N => μ)).withDensity (fun x => ∏ i, ENNReal.ofReal (f (x i))) := by
  sorry

/-- FE2. Collision diagonals are null for the product of absolutely continuous laws: `{Z | ¬ distinct (liftConfig Z)} =
⋃_{i ≠ j} {Z | (Z i).1 − (Z j).1 ∈ singularSet g}`; `configMeasure` of each is `0` (Fubini over `Z i`: for fixed `Z j`, the set of
admissible `(Z i).1` is countable (lattice translate) or a point, null for `volume`; `Set.Countable.measure_zero`).  Absolutely
continuous: `initialLaw ≪ configMeasure` since it has a density (FE1).  `N` arbitrary.  50 lines. -/
theorem fe_diagonal_null (g : Geometry) (hg : ValidGeometry g) (N : ℕ) :
    configMeasure g N {Z | ¬ distinct g (liftConfig g Z)} = 0 := by
  sorry

/-- FE3. Equilibrium density in product form: `initialLaw = configMeasure.withDensity (ofReal ∘ canonicalProductDensity)`
since `thermalDensity z = ρ z.1 · maxwell z.2` and `ρ = canonicalRho` a.e. (`gibbs`); `∏` of a.e. equalities along `Measure.pi`
(`Measure.ae_pi`-type statement: `∀ᵐ Z ∂pi, ∀ i, P (Z i)` from `∀ᵐ z ∂μ, P z`; Mathlib: `MeasureTheory.Measure.ae_pi_le_pi` /
`ae_eval_...`, to be `#check`ed).  Positivity: both are `≥ 0`.  The second clause: `ofReal` of an a.e.-equal product.  30 lines.
Also `Q = initialLaw.map (inl ∘ ·)`: `Measure.pi_map_pi` (Mathlib `Constructions/Pi.lean`, line 389) with `Measure.map_map`.  20 lines. -/
theorem fe_initial_density (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) :
    initialLaw g β ρ N = (configMeasure g N).withDensity
      (fun Z => ENNReal.ofReal (canonicalProductDensity g s β ρ Z)) ∧
    Q g β ρ N = (initialLaw g β ρ N).map (fun Z i => Sum.inl (Z i)) := by
  sorry

/-- FE4. `phaseLaw` is a probability: `∫ ρ = 1` and `∫ maxwell β = 1` (the two normalisations from `equilibrium_regular` /
`mu_probability`, `Measure.prod_withDensity`-type Fubini: `phaseMeasure = positionMeasure.prod volume`).  Then
`IsProbabilityMeasure (initialLaw)` = `Measure.pi` of probabilities, `Q` likewise (`Measure.map` of a probability measure under
measurable `Sum.inl`), `F t = initialLaw.map killedFlow` (FD6 measurability).  Hidden: `β > 0` (Gaussian normalisation).  50 lines. -/
theorem fe_phase_probability (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) : IsProbabilityMeasure (phaseLaw g β ρ) := by
  sorry

/-- FE5. The identity `B = BG − q ΣU + ½ Ū` (clause 1 of `B_correction`), with `U = potential`, `Ū = ∫ U dμ`.  Expand
`BG = q Σ_{i<j}[G_ij − U_i − U_j + Ū]` (`centered`, `rowMean x = ∫ G(x − y) dμ = U x`, requires the row integrals to exist:
`green_bounds` last clause), `Σ_{i<j}(U_i + U_j) = (N−1) Σ_i U_i` and `q N = 1`: `BG = qΣG − (1−q)ΣU + ((N−1)/2)Ū`.
`N ≥ 1` needed for `q N N = 1` (for `N = 0`, `q = 0⁻¹ = 0` and the identity `N/2 Ū = 0` also holds, but the frozen statement assumes `N ≥ 1`).
Test: `N = 1`: `B = −U + ½Ū`, `BG = 0`, `q = 1`: `0 − U + ½Ū` ✓.  40 lines. -/
theorem fe_B_identity (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 1 ≤ N) (X : Fin N → Position g) :
    B g ρ X = BG g ρ X - q N * (∑ i, potential g ρ (X i).val) + (1/2 : ℝ) * (∫ x, potential g ρ x.val ∂mu g ρ) := by
  sorry

/-- FE6. Uniform bound of the potential (constant BEFORE `ρ, N, X`): `∃ U₀ > 0, ∀ ρ, probabilityDensity g Cρ ρ → ∀ x, |potential g ρ x| ≤ U₀`
from `green_bounds`, last clause (`∫ |G(x−y)| dμ ≤ B`).  Then `|B − BG| ≤ q N U₀ + ½ U₀ ≤ (3/2) U₀`.  Part of `potential_bounds`; do not
duplicate: derive it from `green_bounds` alone to avoid a cyclic dependence (`potential_bounds` in Equilibrium does not use `B_correction`).
15 lines. -/
theorem fe_potential_sup (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ x : Pos, |potential g ρ x| ≤ U₀ := by
  sorry

/-- FE7. Likelihood ratio.  (a) `hamiltonian (liveFlow t Z) = hamiltonian Z` for `survives t Z`: FC2 + FC3 + FB1 (`liveFlow t Z =
projectConfig (liveLift t Z)`, `liveLift t Z = γ t`).  (b) `canonicalProductDensity Z = c^N (β/2π)^{3N/2}
exp(−βΣ_i(W(x_i)+|v_i|²/2) + sβΣ_i U(x_i))` with `c = thermalNorm⁻¹ > 0` (`thermalNorm_facts`).  Write
`K+ΣW = H + s q Σ_{i<j}G`; since `H` is conserved,
`canon(Z)/canon(Z_t) = exp(sβ[(ΣU − qΣ_{i<j}G)(Z) − (ΣU − qΣ_{i<j}G)(Z_t)]) = exp(sβ(B(X_t) − B(X)))`
(`B = qΣG − ΣU + (N/2)Ū`, the `(N/2)Ū` terms cancel).  Sign checked for both `s`.  The statement uses `B g ρ` on `Position g`.
40 lines + the product formula (30). -/
theorem fe_likelihood (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (Z : Config g N)
    (hs : survives g s t Z) :
    canonicalProductDensity g s β ρ Z =
      likelihoodFactor g s β ρ Z t * canonicalProductDensity g s β ρ (liveFlow g s t Z) := by
  sorry

/-- FE8. Change of variables for the sublaw (`sublaw_density`): `G ⊆ survivalDomain` measurable; `liveFlow t` injective on `G`
(FD9), `liveFlow '' G` measurable and volume preserving (FD10/FD11, applied to `A = liftConfig '' G ∩ ...`; or directly the
statement `flow_volume`).  Then for measurable `B`: `(initialLaw.restrict G).map Φ B = ∫⁻_{G ∩ Φ⁻¹B} p dvol` with `p` the density
(FE3), `= ∫⁻_{Φ(G) ∩ B} p(Φ⁻¹Y) dY` by measure preservation, `p(Φ⁻¹ Y) = L(Φ⁻¹Y,t) p(Y)` by FE7 applied at `Z = Φ⁻¹Y`
(survives).  Part D `Infra/Flow/Density.lean` `particleLaw_density_proof` and Part A `map_withDensity_of_measurePreserving`
(needs a measure-preserving self map; here the map is only a measure-preserving bijection between restrictions: use
`MeasurePreserving.lintegral_comp_emb`-type argument with the measurable embedding `liveFlow t` restricted to `G`).  Statement:
exactly the density identity of `sublaw_density`.  Hidden: `inverseLive` is only defined on the image; use `Y ∈ liveFlow '' G` (the
`restrict` kills the rest).  100 lines. -/
theorem fe_sublaw (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (G : Set (Config g N)) (hG : MeasurableSet G) (hs : G ⊆ survivalDomain g s N t) :
    ((initialLaw g β ρ N).restrict G).map (liveFlow g s t) =
      ((initialLaw g β ρ N).restrict (liveFlow g s t '' G)).withDensity
        (fun Y => ENNReal.ofReal (likelihoodFactor g s β ρ (inverseLive g s N t Y) t)) := by
  sorry

/-- FE9. Acceleration of a lifted path equals the acceleration of the wrapped path (FC1): for `survives T Z`, `t ≤ T`:
`particleAcceleration g s (liveLift t Z) i = particleAcceleration g s (liftConfig (liveFlow t Z)) i`.  So the integrand of
`pathError` is `‖accelC (liveFlow t Z) i − E (referenceFlow t (Z i)).1.val‖` with `accelC := particleAcceleration ∘ liftConfig`
measurable on `Config g N` (the `gradient` of the measurable `green` is measurable: `measurable_fderiv`).  30 lines. -/
theorem fe_accel_wrap (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) (i : Fin N) :
    particleAcceleration g s Z i =
      particleAcceleration g s (liftConfig g (projectConfig g Z)) i := by
  sorry

/-- FE10 [R]. Path events, assembly (`path_events_measurable`).  On the measurable set `SD_T` (FD6) every function is
continuous in `t ∈ [0,T]`: `t ↦ liveFlow t Z` (FD5), `t ↦ phaseDistance` (GA4 and continuity of `referenceFlow`: it is
`project ∘ referenceLift ∘ lift`, with `referenceLift` jointly continuous by `referenceFlow_facts`; `project`'s discontinuity at
the seam is harmless since `phaseDistance` is the PERIODIC distance, continuous across the seam), `t ↦ ‖accel − E‖` (continuous: the path avoids collisions on the compact `[0,T]`).
(i) `sSup {r | ∃ t ∈ Icc 0 T, r = h t}` = `⨆ q ∈ ℚ ∩ [0,T] ∪ {T}` for continuous bounded `h` (junk-value check: the set is non-empty and
bounded on `SD_T`; off `SD_T` the value is the junk `0` or an arbitrary real but `pathBad` already holds by `¬ survives`).  Use `Measurable.iSup`
(Mathlib `BorelSpace/Order.lean`, countable index, `ConditionallyCompleteLinearOrder ℝ`).  (ii) Bochner integral:
`StronglyMeasurable.integral_prod_right'` (Mathlib `Integral/Prod.lean`) for the jointly measurable integrand `(t,Z) ↦ …`; on `SD_T`
the integrand is continuous in `t`, so the integral is the genuine one.  (iii) `closeBad`/`taggedBad`: `∃ t ∈ Icc 0 T, ∃ i ≠ j, d_{ij}(t) ≤ b`
iff `inf_{rational t ∈ [0,T] ∪ {T}} min_{i≠j} d_{ij}(t) ≤ b` on `SD_T` (continuous function on compact `[0,T]` attains its minimum, the set
`{d ≤ b}` is closed).  Combined with `¬ survives T Z` (measurable by FD6): `MeasurableSet`.  `N ≥ 2` makes `i ≠ j` non-empty;
for `N` small the statement is also fine (empty index set, `⨅ = ⊤`-type junk): `closeBad` reduces to `¬ survives`.  150 lines [R], split by event. -/
theorem fe_path_events (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (T C b : ℝ) (hT : 0 < T) :
    MeasurableSet {Z : Config g N | pathBad g s ρ T C Z} ∧
    MeasurableSet {Z : Config g N | closeBad g s T b Z} ∧
    ∀ i : Fin N, MeasurableSet {Z : Config g N | taggedBad g s i T b Z} := by
  sorry

end ThermalChaos.FlowProofs
