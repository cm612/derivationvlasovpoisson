import Dynkin
import VPFPChaos.Setting.Limit
import VPFPChaos.Infra.ODE.RegFlow

/-! Blueprint statements for HIERARCHY.md (all proofs `sorry`). Imports the scratch file `Dynkin`. -/

open MeasureTheory ProbabilityTheory CoulombCutoff Filter Topology Set
open scoped NNReal ENNReal

set_option warn.classDefReducibility false

namespace VPFPChaos.Blueprint.Hier
open VPFPChaos.Blueprint

/-! ## 0. Scales (paper L331-340, L355-361) -/

section scales
variable (N : ℕ)

/-- `L = log N`. -/
noncomputable def Lg : ℝ := Real.log N

/-- `r_* = (N L)^{-1}`. -/
noncomputable def rStar : ℝ := ((N : ℝ) * Real.log N)⁻¹

/-- The radius `r_*` used in the stops: `(N L)^{-1}` for attraction, `(N L²)^{-1}` for repulsion (`ε = 1`, paper `rem:rep`).
**Deviation from the earlier draft of this blueprint:** the paper takes `r_* = (NL)^{-1}` in section 3 and changes it to `(NL²)^{-1}` only
in `rem:rep`; everything in HIERARCHY is insensitive to this value (it enters through `Good`, `ρ = r_*/2` and the support hypothesis; the lower bound
`g ≥ -c/r - C_geom` used with `r > r_*` is needed only for `ε = -1`). -/
noncomputable def rStarE (ε : ℝ) : ℝ := if ε = 1 then ((N : ℝ) * Real.log N ^ 2)⁻¹ else rStar N

/-- `R = N^{-13/20}`. -/
noncomputable def Rr : ℝ := (N : ℝ) ^ (-(13 / 20 : ℝ))

/-- `D = N^{-3/8}`. -/
noncomputable def Dd : ℝ := (N : ℝ) ^ (-(3 / 8 : ℝ))

/-- `Q(r) = (r ∨ D)^{-2}`. -/
noncomputable def Qf (r : ℝ) : ℝ := (max r (Dd N)) ^ (-(2 : ℝ))

end scales

/-- Spatial distance of two positions, modulo the periods (`|x - y|` on `ℝ³`, distance to `ℤ³` of `x - y` on the torus). -/
noncomputable def rd (G : Geometry) (x y : Pos) : ℝ := Metric.infDist (x - y) G.periods

/-- `Q_i = N^{-1} ∑_{j=1}^N Q(r_ij)` (the sum includes `j = i`, `Q(0) = D^{-2}`, as in the paper). -/
noncomputable def Qi (G : Geometry) (N : ℕ) (z : Config N) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, Qf N (rd G (z i).1 (z j).1)

/-- `U_ij = 1/(N r_ij)`. -/
noncomputable def Uij (G : Geometry) (N : ℕ) (x y : Pos) : ℝ := ((N : ℝ) * rd G x y)⁻¹

/-- `W_k = C_* ∑_{i<j≤k} U_ij 1_{r_ij ≤ R}` on the first `k` particles (denominator `N`). -/
noncomputable def Wk (G : Geometry) (N k : ℕ) (Cs : ℝ) (z : Fin k → Phase) : ℝ :=
  Cs * ∑ i, ∑ j, if i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0

/-- Velocity shift `B_0` of the frame change (`0` on the torus, where the frame is the identity). -/
def B0eff (G : Geometry) (B0 : Pos) : Pos := if G = .torus then 0 else B0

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

/-- Initial discard (paper L350-354): some `Q_i ≥ A_0` or some pair at distance `≤ D²`. -/
def Disc (G : Geometry) (N : ℕ) (A0 : ℝ) (z : Config N) : Prop :=
  (∃ i, A0 ≤ Qi G N z i) ∨ ∃ i j, i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Dd N ^ 2

theorem rd_continuous (G : Geometry) : Continuous fun q : Pos × Pos => rd G q.1 q.2 := by sorry

theorem good_isOpen (ε : ℝ) (G : Geometry) (N : ℕ) (M A : ℝ) (B0 : Pos) :
    IsOpen {z : Config N | Good ε G N M A B0 z} := by sorry

theorem disc_isClosed (G : Geometry) (N : ℕ) (A0 : ℝ) : IsClosed {z : Config N | Disc G N A0 z} := by sorry

/-- **eq:row** (paper L367-369): on `Good`, `∑_{j ≠ i, r_ij ≥ R} U_ij ≤ 1 + A` (`1/r ≤ Q(r)` for `D² ≤ r ≤ 1`, `R ≥ D²`,
terms with `r > 1` are at most `1/N` each; on the torus `r ≤ √3/2 < 1`). -/
theorem row_bound (ε : ℝ) (G : Geometry) {N : ℕ} {M A : ℝ} {B0 : Pos} {z : Config N} (hz : Good ε G N M A B0 z) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, (if Rr N ≤ rd G (z i).1 (z j).1 then Uij G N (z i).1 (z j).1 else 0) ≤ 1 + A := by
  sorry

/-! ## 1. The setting: marks, initial law, stops, killing, subsystems -/

/-- Marks `(z_0', B_0)`: the transformed initial datum and the velocity shift (kept to express the stops through the
original velocities). The exponential clock of the paper is *not* a mark: it is averaged out at once by `clock_survival`
(`survMeasure` carries the density `e^{-A_t} 1_{t<ζ_1}`). -/
abbrev UH (N : ℕ) : Type := Config N × Pos

section system
variable (I : Interaction) (N : ℕ) [NeZero N]

/-- The frame change of the initial datum (paper `eq:frame` at `t = 0`): `X_i' = X_i - X_1(0) + Y`, `V_i' = V_i + B_0`;
the identity on the torus. -/
noncomputable def theta (z : Config N) (Y B0 : Pos) : Config N :=
  if I.geom = .torus then z else fun i => ((z i).1 - (z 0).1 + Y, (z i).2 + B0)

/-- The normalised uniform measure on the unit ball of `ℝ³`. -/
noncomputable def unifBall : Measure Pos :=
  (volume (Metric.ball (0 : Pos) 1))⁻¹ • volume.restrict (Metric.ball (0 : Pos) 1)

/-- The law of the marks: from `μ_N` restricted to positions in the ball `B_{ρ_0}` (not renormalised, paper L489-490), `Y, B_0`
independent uniform on the unit ball. A finite (not probability) measure of mass `≤ 1`; the Dynkin lemmas are linear in `ν`
(statement change to be made in D1-D11: `[IsFiniteMeasure ν]`, or normalise and multiply by the mass at the end). -/
noncomputable def nuH (μN : Measure (Config N)) (ρ0 : ℝ) : Measure (UH N) :=
  ((μN.restrict {z | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod (unifBall.prod unifBall)).map
    (fun q => (theta I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2))

variable {N}
variable (ε A0 A M Cs : ℝ)

/-- The stop `ζ_1`: `0` on the initial discard, otherwise the first time the (regularised, hence global) process leaves `Good`. -/
noncomputable def zeta1 (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N) : ℝ≥0∞ :=
  open Classical in
  if Disc G N A0 (Zr 0 p) then 0
  else ⨅ (t : ℝ≥0) (_ : ¬ Good ε G N M A p.1.2 (Zr t p)), (t : ℝ≥0∞)

/-- The killing rate `W_N` of the clock, truncated at a level it never reaches before `ζ_1` (matching ⇒ `W_N ≤ C_* N L`). -/
noncomputable def cW (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N) (u : ℝ≥0) (p : Samp (UH N) N) : ℝ :=
  min (Wk G N N Cs (Zr u p)) (Cs * (N : ℝ) ^ 2 * Lg N)

/-- `A_t = ∫_0^{t ∧ ζ_1} W_N(Z_s) ds`; the clock rings at the first `t` with `A_t ≥ e`. -/
noncomputable def Aint (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N) (t : ℝ≥0) (p : Samp (UH N) N) : ℝ :=
  open Classical in
  ∫ u in (0 : ℝ)..(t : ℝ), (if live (zeta1 ε A0 A M G Zr p) u then cW Cs G Zr u.toNNReal p else 0)

/-- The first `k` particles of the process, frozen at `ζ_1`. -/
noncomputable def Zk (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N) {k : ℕ} (hk : k ≤ N) (t : ℝ≥0)
    (p : Samp (UH N) N) : Fin k → Phase :=
  fun i => Zr (stopT (zeta1 ε A0 A M G Zr p) t) p (Fin.castLE hk i)

/-- `g_k(t) dz`: the unnormalised law of the first `k` particles of the transformed system on `{t < ζ}`, `ζ = ζ_1 ∧ clock`
(clock averaged out, `clock_survival`). -/
noncomputable def muK (G : Geometry) (ν : Measure (UH N)) (W : Measure C(ℝ≥0, Pos)) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    {k : ℕ} (hk : k ≤ N) (t : ℝ≥0) : Measure (Fin k → Phase) :=
  survMeasure ν W (zeta1 ε A0 A M G Zr) (Zk ε A0 A M G Zr hk) (Aint ε A0 A M Cs G Zr) t

end system

/-! ## 2. Weights, `Y_k`, fluxes (paper L396-405) -/

/-- `ω(x) = e^{⟨x⟩}`, `⟨x⟩ = √(1+|x|²)`, in both geometries. -/
noncomputable def omegaW (x : Pos) : ℝ := Real.exp (Real.sqrt (1 + ‖x‖ ^ 2))

/-- The spatial weight factor of `w_k`: `ω(x_1)` on `ℝ³`; `∏_{i ≤ k} ω(x_i)` on the torus. **Deviation from the paper:** on the torus
the paper takes `ω = 1`, but our positions are *lifted* to `ℝ³` (`K` is `ℤ³`-periodic, the paths are not wrapped), so without a weight in
every position the integral of `|K|^{p'}` against the added point runs over infinitely many cells and diverges. -/
noncomputable def omegaFac (G : Geometry) {k : ℕ} (hk : 0 < k) (z : Fin k → Phase) : ℝ :=
  if G = .whole then omegaW (z ⟨0, hk⟩).1 else ∏ i, omegaW (z i).1

/-- `H_k = ∑_{i≤k}|v_i|² + (2/N) ∑_{i<j≤k} g(x_i - x_j)`. -/
noncomputable def Hk (I : Interaction) (N : ℕ) {k : ℕ} (z : Fin k → Phase) : ℝ :=
  ∑ i, ‖(z i).2‖ ^ 2 + 2 / (N : ℝ) * ∑ i, ∑ j, if i < j then I.g ((z i).1 - (z j).1) else 0

/-- `λ(t) = λ_0 e^{-κ t}`. -/
noncomputable def lam (l0 κ t : ℝ) : ℝ := l0 * Real.exp (-κ * t)

/-- `w_k = (ω(x_1) \text{ or } ∏_i ω(x_i)) e^{λ(t) H_k}` (`k ≥ 1`; see `omegaFac`). -/
noncomputable def wk (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (z : Fin k → Phase) : ℝ :=
  omegaFac I.geom hk z * Real.exp (lam l0 κ t * Hk I N z)

/-- `Y_k(t) = ∫ g_k^p w_k`, `p = 256`, with `g_k = dμ/dz` (the Radon-Nikodym derivative; `H2` shows that `μ ≪ dz`). -/
noncomputable def Ynorm (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (μ : Measure (Fin k → Phase)) : ℝ≥0∞ :=
  ∫⁻ z, (μ.rnDeriv volume z) ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z)

/-- `J_{i,k}(z) = (N-k)/N ∫ K(x_i - y) g_{k+1}(z, y, u) dy du` (`i < k < N`). -/
noncomputable def Jflux (I : Interaction) (N k : ℕ) (i : Fin k) (μ1 : Measure (Fin (k + 1) → Phase))
    (z : Fin k → Phase) : Pos :=
  (((N : ℝ) - k) / N) • ∫ yu : Phase, (μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) z yu)).toReal • I.K ((z i).1 - yu.1)

/-- The `L^p(w_k)` norm to the power `p` of a vector function. -/
noncomputable def LpW (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (J : (Fin k → Phase) → Pos) : ℝ≥0∞ :=
  ∫⁻ z, (‖J z‖₊ : ℝ≥0∞) ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z)

/-! ## 3. Existence of the densities (group B) -/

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

/-- Monotone limit `ρ_0 → ∞` (paper L519-520): if `μ_n ≪ dz` increase (`μ_n ≤ μ_{n+1}`) to a measure `μ`
and `Y(μ_n) ≤ B`, then `μ ≪ dz` and `Y(μ) ≤ B`. Proof: `μ(s) = sup μ_n(s) ≤ B^{1/p} (∫_s w^{-1/(p-1)})^{1/p'}` (Hölder), so `μ ≪ dz`
(`w > 0` is locally bounded below); `g_n = rnDeriv μ_n` increases a.e. to `g = rnDeriv μ` (`rnDeriv` monotone: `μ_n ≤ μ_{n+1}` and
`ae_le_of_forall_setLIntegral_le_of_sigmaFinite`), `lintegral_iSup`. -/
theorem Ynorm_iSup_le {I : Interaction} {N : ℕ} {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (μs : ℕ → Measure (Fin k → Phase))
    (hmono : Monotone μs) (hac : ∀ n, μs n ≪ volume) (μ : Measure (Fin k → Phase))
    (hlim : ∀ s, MeasurableSet s → μ s = ⨆ n, μs n s) {B : ℝ≥0∞} (hB : ∀ n, Ynorm I N hk l0 κ t (μs n) ≤ B) :
    μ ≪ volume ∧ Ynorm I N hk l0 κ t μ ≤ B := by sorry

section density
variable {I : Interaction} {N : ℕ} [NeZero N] {Kt : Pos → Pos} {A0 A M Cs : ℝ}
  {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)}
  {Zr : ℝ≥0 → Samp (UH N) N → Config N}

/-- The stop `ζ_1` is a stopping time (D6: the hitting time of the closed set `¬Good(B_0)`, whose section depends measurably
on the mark `B_0`: `infEDist z (S b)` is lower semicontinuous in `b` for a jointly closed set in a proper space; the initial-discard case is `ℱ_0`-measurable). -/
theorem isStopTime_zeta1 (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t)) :
    IsStopTime (zeta1 I.ε A0 A M I.geom Zr) := by sorry

/-- **Antilipschitz flow** (replaces the bi-Lipschitz flow; no backward flow is needed). For a globally `L`-Lipschitz force `F` and fixed noise
`w`, the map `z_0 ↦ regSol c F w z_0 t` (positions and velocities of the regularised system, `Infra/ODE/RegFlow.lean`) satisfies
`dist (Φ z) (Φ z') ≥ e^{-(1+L)t} dist z z'`: the two shifted solutions `Ξ, Ξ'` of the *same* non-autonomous ODE `Ξ' = regField(t,Ξ)` satisfy
`dist(Ξ_t, Ξ'_t) ≥ dist(Ξ_0, Ξ'_0) e^{-(1+L)t}` (Gronwall run backwards between two existing solutions, `dist_le_of_trajectories_ODE`
applied to `s ↦ Ξ_{t-s}`, `Ξ'_{t-s}`), and `regSol` differs from `solODE` by the same noise shift for both. -/
theorem regSol_antilipschitz {N : ℕ} {L : ℝ≥0} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F) (c : ℝ)
    (w : Fin N → C(ℝ≥0, Pos)) {t : ℝ} (ht : 0 ≤ t) :
    AntilipschitzWith (Real.toNNReal (Real.exp ((1 + (L : ℝ)) * t))) (fun z0 : Config N => regSol c F w z0 t) := by sorry

/-- Consequence used for the density (Hausdorff measure of preimages: `AntilipschitzWith.hausdorffMeasure_preimage_le`, confirmed:
`μH[d] (f ⁻¹' s) ≤ K^d μH[d] s`; and `μH[6N] = c_{6N} • volume` on `Config N` by uniqueness of Haar measure, `isAddHaarMeasure_hausdorffMeasure`):
the law of `Φ_{w,t}(z_0')` has a density `≤ c_N K^{6N} ×` (density bound of the law of `z_0'`). -/
theorem regSol_preimage_volume_le {N : ℕ} {L : ℝ≥0} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F) (c : ℝ)
    (w : Fin N → C(ℝ≥0, Pos)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Cv : ℝ≥0∞, Cv ≠ ⊤ ∧ ∀ s : Set (Config N), MeasurableSet s →
      volume ((fun z0 : Config N => regSol c F w z0 t) ⁻¹' s) ≤ Cv * volume s := by sorry

/-- The regularised process is `regSol` for the noise path, pathwise (uniqueness of the Lipschitz ODE: `solODE_unique`). -/
theorem isRegProcess_eq_regSol {Kt : Pos → Pos} {ρ : ℝ} (hK : RegKernel (I := I) ρ Kt) {U' : Type} [MeasurableSpace U']
    (z0 : U' → Config N) (ν' : Measure U') (W' : Measure C(ℝ≥0, Pos)) (Zr' : ℝ≥0 → Samp U' N → Config N)
    (h : IsRegProcess Kt z0 I.σ ν' W' Zr') :
    ∀ᵐ p ∂(Pr ν' W'), ∀ t : ℝ≥0, Zr' t p = regSol (Real.sqrt (2 * I.σ)) (forceReg Kt N) p.2 (z0 p.1) (t : ℝ) := by sorry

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

/-- **Measurability in time** (needed to pick a jointly measurable density: `Kernel.rnDeriv`, whose sections are a.e. the `rnDeriv` of each `μ_t`).
`t ↦ muK … t s` is measurable: the integrand `(t,p) ↦ 1_{t<ζ_1(p)} e^{-A_t(p)} 1_s(Z_{t∧ζ_1}(p))` is jointly measurable
(continuous paths, `{(t,p) : t < ζ_1 p}` measurable as `ζ_1` is measurable) and one applies `Measurable.lintegral_prod_right'`. -/
theorem muK_measurable_coe {ρ : ℝ} (hK : RegKernel I ρ Kt) (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {k : ℕ} (hk : k ≤ N) {s : Set (Fin k → Phase)} (hs : MeasurableSet s) :
    Measurable fun t : ℝ≥0 => muK I.ε A0 A M Cs I.geom ν W Zr hk t s := by sorry

end density

/-! ## 4. The weak hierarchy (Dynkin consequences, group D) -/

section hierarchy
variable {I : Interaction} {N : ℕ} [NeZero N] {Kt : Pos → Pos} {A0 A M Cs : ℝ}
  {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)}
  {Zr : ℝ≥0 → Samp (UH N) N → Config N}

/-- The internal force among the first `k` particles with coefficient `1/N`. -/
noncomputable def intForce (I : Interaction) (N : ℕ) {k : ℕ} (z : Fin k → Phase) (i : Fin k) : Pos :=
  ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1)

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

/-- **The top level `k = N`** (no external particles, no flux term): the same inequality for `ψ ∈ C_c^∞(Config N)`, `ψ ≥ 0`.
Proof: `dynkin_marginal` with `ext ≡ 0`, `b = b0 = intForce`, `c' = W_N = c`. -/
theorem hier_weak_ineq_top {ρ : ℝ} (hK : RegKernel I ρ Kt) (hρ : ρ = rStarE N I.ε / 2) (hCs : 0 ≤ Cs)
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr) (hW : IsWienerMeasure W)
    (T : ℝ≥0) {ψ : Config N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ z, ψ z ∂(muK I.ε A0 A M Cs I.geom ν W Zr (le_refl N) t) ≤ ∫ z, ψ z ∂(muK I.ε A0 A M Cs I.geom ν W Zr (le_refl N) s)
      + ∫ u in (s : ℝ)..(t : ℝ),
        ∫ z, (genK I.σ ψ z (intForce I N z) - Wk I.geom N N Cs z * ψ z) ∂(muK I.ε A0 A M Cs I.geom ν W Zr (le_refl N) u.toNNReal) := by sorry

end hierarchy

/-! ## 5. The energy inequality (analysis, group E; independent of probability) -/

section energy
variable {k : ℕ}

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

/-- Pointwise chain inequality behind `energy_inequality`: if `a ≥ 0` is bounded measurable and `a(t) - a(s) ≤ ∫_s^t F` for all `s ≤ t`
(`F` bounded measurable), and `ϖ > 0` is `C¹`, then `a(t)^p ϖ(t) - a(s)^p ϖ(s) ≤ ∫_s^t (p a^{p-1} F ϖ + a^p ϖ')`, `p ≥ 1`
(mesh sums, convexity `φ(y) - φ(x) ≤ φ'(y)(y - x)`, `a` is BV hence continuous a.e.; no chain rule for BV functions needed). -/
theorem pow_increment_le (p : ℝ) (hp : 1 ≤ p) {a F : ℝ → ℝ} (ha0 : ∀ t, 0 ≤ a t) (haM : Measurable a)
    {Ca : ℝ} (hab : ∀ t, a t ≤ Ca) (hFm : Measurable F) {CF : ℝ} (hFb : ∀ t, |F t| ≤ CF)
    (hinc : ∀ s t, s ≤ t → a t - a s ≤ ∫ u in s..t, F u) {ϖ : ℝ → ℝ} (hϖ : ContDiff ℝ 1 ϖ) (hϖ0 : ∀ t, 0 < ϖ t) (s t : ℝ)
    (hst : s ≤ t) :
    a t ^ p * ϖ t - a s ^ p * ϖ s ≤ ∫ u in s..t, (p * a u ^ (p - 1) * F u * ϖ u + a u ^ p * deriv ϖ u) := by sorry

end energy

/-! ## 6. The weight computation (group W) -/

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

/-! ## 7. Initial estimate, flux, comparison, assembly -/

section init
variable {I : Interaction} {N : ℕ} [NeZero N]

/-- The first-`k` marginal of the retained initial law (restricted to `B_{ρ_0}`, minus the discard `Disc`), not renormalised. -/
noncomputable def initMarg (I : Interaction) (N : ℕ) [NeZero N] (A0 : ℝ) {k : ℕ} (hk : k ≤ N) (μN : Measure (Config N)) (ρ0 : ℝ) :
    Measure (Fin k → Phase) :=
  ((nuH I N μN ρ0).restrict {u | ¬ Disc I.geom N A0 u.1}).map (fun u i => u.1 (Fin.castLE hk i))

/-- At time `0` the survival measure is dominated by the retained initial law (`e^{-A_0} = 1`, `1_{0 < ζ_1} ≤ 1_{¬Disc}`, `Zr 0 = z_0'`). -/
theorem muK_zero_le {Kt : Pos → Pos} {A0 A M Cs : ℝ} {ν : Measure (UH N)} {W : Measure C(ℝ≥0, Pos)}
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (hW : IsWienerMeasure W) {μN : Measure (Config N)} {ρ0 : ℝ} (hν : ν = nuH I N μN ρ0) {k : ℕ} (hk : k ≤ N) :
    muK I.ε A0 A M Cs I.geom ν W Zr hk 0 ≤ initMarg I N A0 hk μN ρ0 := by sorry

/-- Monotonicity of `Y_k` in the measure (`rnDeriv` is monotone a.e. for `μ ≤ μ' ≪ volume`). -/
theorem Ynorm_mono {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) {μ μ' : Measure (Fin k → Phase)} (hle : μ ≤ μ') (hμ' : μ' ≪ volume) :
    Ynorm I N hk l0 κ t μ ≤ Ynorm I N hk l0 κ t μ' := by sorry

/-- The marks of `nuH` for an exchangeable law (`μ_N = f_in^{⊗N}`) are invariant under permutations of the labels `2, …, N`
(`theta` commutes with such permutations: it uses only particle `1`; on the torus `theta = id`). -/
theorem nuH_exchangeable (μ1 : Measure Phase) [IsProbabilityMeasure μ1] (ρ0 : ℝ) (π : Equiv.Perm (Fin N)) (hπ : ∀ i : Fin N, i.val = 0 → π i = i) :
    (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0).map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0 := by sorry

end init

section assembly2
variable {I : Interaction} {N : ℕ} [NeZero N]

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

/-- The logistic bound `y(t) ≤ 2 y_0` for `t ≤ T_0 = (1/C) log(2(1+y_0)/(1+2y_0))` (explicit solution of `y' = C y (1+y)`). -/
theorem logistic_bound (C y0 : ℝ) (hC : 0 < C) (hy0 : 0 < y0) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ Real.log (2 * (1 + y0) / (1 + 2 * y0)) / C) :
    y0 * Real.exp (C * t) / (1 + y0 - y0 * Real.exp (C * t)) ≤ 2 * y0 := by sorry

/-- Integral Gronwall for one-sided integral inequalities (no regularity beyond boundedness/measurability). -/
theorem gronwall_int (C : ℝ) (hC : 0 ≤ C) {u : ℝ → ℝ} (hum : Measurable u) {Cu : ℝ} (hub : ∀ t, |u t| ≤ Cu) {T : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ u 0 + ∫ s in (0 : ℝ)..t, C * u s) : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ u 0 * Real.exp (C * t) := by sorry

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

end assembly2

/-! ## 8. The proposition and its dual form -/

section final
variable {I : Interaction} {N : ℕ} [NeZero N] {Kt : Pos → Pos} {ν : Measure (UH N)} [IsFiniteMeasure ν]
  {W : Measure C(ℝ≥0, Pos)} {Zr : ℝ≥0 → Samp (UH N) N → Config N}

/-- `Y_k(t)` as a real number, `0` outside `1 ≤ k ≤ N` (so that `Y_{N+1} = 0`). -/
noncomputable def Yr (I : Interaction) (N : ℕ) (l0 κ : ℝ) (μs : (k : ℕ) → k ≤ N → ℝ≥0 → Measure (Fin k → Phase)) (k : ℕ) (t : ℝ≥0) : ℝ :=
  if h : 0 < k ∧ k ≤ N then (Ynorm I N h.1 l0 κ t (μs k h.2 t)).toReal else 0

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

/-- **`eq:dual`** (paper L526-530), the form used by the exit estimates: for `h ≥ 0` measurable,
`E[1_{t<ζ} h(Z'_{1:k})] = ∫ h dμ^{(k)}_t ≤ Y_k(t)^{1/p} (∫ h^{p'} w_k^{-1/(p-1)})^{1/p'}` (clock averaged out by `clock_survival`;
Hölder against the density, `p' = p/(p-1)`). -/
theorem dual_estimate (I : Interaction) (N : ℕ) [NeZero N] {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (μ : Measure (Fin k → Phase))
    (hμ : μ ≪ volume) {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ z, h z ∂μ ≤ (Ynorm I N hk l0 κ t μ) ^ (1 / (256 : ℝ)) *
      (∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ) := by sorry

end final

end VPFPChaos.Blueprint.Hier
