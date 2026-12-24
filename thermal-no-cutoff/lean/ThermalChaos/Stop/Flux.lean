module
public import ThermalChaos.Stop.Work

/-! Gate E2b, block A.  A8, A9: crossing an annulus, exits through (iv) and (ii) (TeX L638-662). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- "Some pair reaches `≤ b` by `T ∧ τ_M` on `{τ_M > 0}`" (TeX L640-642): the stopping time is
positive (so the initial requirements held, all distances `> 4q`), and at some alive time
`t ≤ T`, `t ≤ τ_M`, some pair has distance `≤ b`. -/
def closeEncounter (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (M A T : ℝ) (N : ℕ)
    (b : ℝ) : Set (Config g N) :=
  {Z | 0 < stopTime g s a ρ M A Z ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧
    ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧ survives g s t Z ∧
    ∃ i j : Fin N, i < j ∧ pairDist g (configPos (liveFlow g s t Z)) i j ≤ b}

/-- A8a, `eq:flux` (TeX L638-651): for `0 < b ≤ q`,
`P(close encounter at scale b before T ∧ τ_M) ≤ C(1+T) e^{C M e^{AT}} (N² b² + N b)`
(the paper's `C_T e^{C_T M}`, time dependence explicit).
Proof route: a pair starting outside `2b` (as `r_ij(0) > 4q ≥ 4b`) that reaches `b` crosses the annulus
`b ≤ r ≤ 2b` travelling relative distance `≥ b`; hence `1 ≤ b⁻¹ ∫_0^{T∧τ} Σ_{i<j} 1_{b ≤ r_ij ≤ 2b} |w_ij| dt`;
Markov and Tonelli; `velocity_integration` (speed, `d` = unit vector of the pair, retained one-pair
restriction), `marked_bound` with `p = 1` and `k = 2`: spatial integral
`b⁻¹ N² ∫_b^{2b} r² (1 + q/r) dr ≤ C (N² b² + N b)`, `q N = 1`; time integral gives `T`, factor
`e^{β(M+K(t))} ≤ e^{C_T M}`.  The two terms: geometric cross-section and gravitational focusing. -/
theorem crossing_estimate (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
      ∀ b : ℝ, 0 < b → b ≤ q N →
        initialLaw g β ρ N (closeEncounter g s a ρ M A T N b) ≤
          ENNReal.ofReal (timeWeight C M A T * ((N:ℝ)^2 * b^2 + N * b)) := by
  sorry

/-- A8b (TeX L647): exit through (iv) (some distance reaches `q²`) costs `≤ C(1+T) e^{C M e^{AT}}/N`:
the case `b = q²` of A8a, `N² q⁴ + N q² = q² + q ≤ 2q`, since an exit through (iv) is a close encounter
at scale `q²` (alive at `τ`, `τ > 0` by `stopTime_facts` 2).  The paper's "gives the required bound
for (iv)". -/
theorem closeReach_exit (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => CloseReach g (configPos Y))) ≤
          ENNReal.ofReal (timeWeight C M A T / N) := by
  sorry

/-- A9 (TeX L652-662): exit through (ii) (two distinct pairs within `2q` simultaneously) costs
`≤ C(1+T) e^{C M e^{AT}} N⁴ q⁵ = C(1+T) e^{C M e^{AT}}/N`.
Proof route: fix two different pairs; their maximum distance decreases from `3q` to `2q`, so the sum of
the endpoint speeds integrated while both distances `≤ 3q` is `≥ q`; Markov, Tonelli,
`velocity_integration` (speed bound with the retained restriction), then the spatial integral over
three or four endpoints is `O(q⁶)`: each distance restriction gives `O(q³)` by integrating a free
endpoint; for a term `q/r_ij`, `r_ij < q`, of `marked_bound` retain it together with one original
restriction on a different pair (`∫_{|x|≤q} q/|x| dx = O(q³)`); at most `N⁴` pairs of pairs,
`N⁴ q⁶ · q⁻¹ = N⁴ q⁵`.  Pairs sharing one endpoint are the three-endpoint case. -/
theorem twoPairs_exit (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y))) ≤
          ENNReal.ofReal (timeWeight C M A T * (N:ℝ)^4 * (q N)^5) := by
  sorry

end ThermalChaos
