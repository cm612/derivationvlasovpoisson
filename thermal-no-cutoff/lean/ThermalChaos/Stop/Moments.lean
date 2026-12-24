module
public import ThermalChaos.Stop.Transfer.Moments
public import ThermalChaos.Stop.Maxwell

/-! Gate E2b, block A.  A6: `L²` bound and marked-position bound (TeX L582-599). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- A6a, `eq:l2` (TeX L582-587): `‖P S‖_{L²(μ^{⊗N})} ≤ C`, stated as `∫ (P S)² ≤ C` for a constant
`C = C(g, β, Cρ, a)` (the same `a` as in `RowEstimate`).  Any density `ρ ≤ Cρ`, either sign.
Proof route: Hölder with exponents `8` and `8/3`: `‖P S‖₂ ≤ ‖P‖₈ ‖S‖_{8/3}`; `P^8 = 1_{R≤100} e^{8σβD}`
is bounded by `RowEstimate (1)` with `k = 0`, `λ = ±8β`; `S ≤ 1 + Σ_{i<j} q/r_ij` and radial integration
gives `E S^{8/3} ≤ 1 + C N² q³ ≤ C` (the singularity `r^{-8/3} r²` is integrable).
Difference from the paper: squared form; no condition other than `RowEstimate`. -/
theorem l2_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∫⁻ X, ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X)^2)
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C :=
  StopProofs.l2_bound_proof g hg s β Cρ a hβ hCρ hrow

/-- A6b, `eq:marked` (TeX L588-599): for `p ∈ {1/2, 1}` and `k` prescribed *distinct* positions
(explicit product integral over `markedLaw`, not a conditional expectation):
`E[P S^p | X_1..X_k] ≤ C_k (1 + Σ_{i<j≤k} 1_{r_ij<q} (q/r_ij)^p)`, uniformly in the marks and `ρ`.
Proof route: `S^p ≤ 1 + Σ_{pairs} (q/r)^p 1_{r<q}`; for each pair prescribe its endpoints in
addition to the `k` marks and use `RowEstimate (1)` with `k+2` marks; a pair with at least one free
endpoint contributes `≤ C_k q³` after radial integration (`∫_{|x|≤q} (q/|x|)^p dx = O(q³)`), at most
`N²` pairs, `N² q³ ≤ 1`; pairs inside the marks give the explicit sum.
Differences from the paper: distinct marks are assumed (coinciding marks make `S = ∞`);
`N₀` depends on `k` (and `C_k` on `k`). -/
theorem marked_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (p : ℝ) (hp : p = 1/2 ∨ p = 1) (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → k ≤ N → ∀ x : Fin N → Position g, MarksDistinct g k x →
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^p) ∂markedLaw g ρ k x ≤
          ENNReal.ofReal (Ck * (1 + ∑ i : Fin N, ∑ j : Fin N,
            if (i : ℕ) < k ∧ (j : ℕ) < k ∧ i < j ∧ pairDist g x i j < q N
            then (q N / pairDist g x i j)^p else 0)) :=
  StopProofs.marked_bound_proof g hg s β Cρ a hβ hCρ hrow p hp k

end ThermalChaos
