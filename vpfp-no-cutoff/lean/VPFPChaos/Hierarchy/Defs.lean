module

public import VPFPChaos.Setting.Limit
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Group W/F definitions: scales, weights, energies and fluxes (blueprint `HIERARCHY.md`)

Definitions of Section 3.1 of the paper, copied verbatim from the blueprint statements in
`scratch/blueprint/Hierarchy.lean` (namespace changed to `VPFPChaos.Hierarchy`):

* scales `Lg`, `rStar`, `rStarE`, `Rr`, `Dd`, `Qf` (paper L331-340, L355-361), the distance `rd`,
  the row sums `Qi`, `Uij`, the killing functional `Wk`, the good set `Good` (with `B0eff`);
* the weight `omegaW`, `omegaFac`, the energy `Hk`, the time profile `lam`, the weight `wk`;
* the norms `Ynorm`, `LpW` and the flux `Jflux` (paper L396-405, L453-466).

Main declarations: `rd`, `Uij`, `Wk`, `Hk`, `lam`, `wk`, `Good`, `Ynorm`, `Jflux`, `LpW`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory
open scoped NNReal ENNReal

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

end VPFPChaos.Hierarchy
