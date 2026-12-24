module
public import ThermalChaos.Chaos.LongTime
public import Mathlib.Probability.Moments.Variance

/-! Gate E2b, block T.  T1, T2: mean absolute force error and its variance (TeX L775-802). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set ProbabilityTheory
open scoped ENNReal

/-- `Y_d(X) = q Σ_i | q Σ_{j≠i} 1_{r_ij ≥ d} ∇G(X_i - X_j) - ∇U(X_i) |` (TeX L775-778); `d = 0` is the
full expression `Y_0`.  `∇G` is `gradient (green g)` (periodic on the torus, so cell representatives
may be used); at coinciding points Lean's value is junk on a null set only. -/
noncomputable def Yforce (g : Geometry) (ρ : Position g → ℝ) (d : ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  q N * ∑ i, ‖(q N) • ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    (if d ≤ distance g (X i).val (X j).val then gradient (green g) ((X i).val - (X j).val) else 0) -
      gradient (potential g ρ) (X i).val‖

/-- `A_i = q Σ_{j≠i} r_ij^{-2} 1_{r_ij ≥ q}` (TeX L793-795). -/
noncomputable def Aforce (g : Geometry) {N : ℕ} (X : Fin N → Position g) (i : Fin N) : ℝ :=
  q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    if q N ≤ distance g (X i).val (X j).val
    then (distance g (X i).val (X j).val) ^ (-2 : ℝ) else 0

/-- T1 (TeX L778-786): `E_Q Y_q ≤ C ℓ`, `ℓ = N^{-1/3}`, `C = C(g, Cρ)`; uniform in `ρ`, valid for all
`N ≥ 2`.  Conditional on `X_i`: the part `q ≤ r_ij < ℓ` has mean `≤ C ℓ` by radial integration
(`ρ ≤ Cρ`); the part `r_ij ≥ ℓ` has variance `≤ C q/ℓ` (`∫ r^{-4}`) and its mean differs from
`∇U(X_i)` by `≤ C(ℓ + q)` (`potential_bounds`/`green_bounds`: `‖∇G‖ ≤ C(1+r^{-2})`);
`√(q/ℓ) = ℓ`.  Only the product law `μ^{⊗N}` is used, so any bounded probability density qualifies. -/
theorem force_error_mean (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∫⁻ X, ENNReal.ofReal (Yforce g ρ (q N) X) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
        ENNReal.ofReal (C * (N:ℝ)^(-(1/3 : ℝ))) := by
  sorry

/-- T2a (TeX L788-795): deterministic replacement bound: replacing the position `X_i` by `y` changes
`Y_q` by at most `C q (1 + A_i + A_i')`, `A_i' = A_i` of the replaced array (own term plus all other
rows).  Constant uniform in `ρ`, `N`, the arrays (no distinctness needed: `1_{r ≥ q}` removes
coincidences). -/
theorem force_replacement (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ (X : Fin N → Position g) (i : Fin N) (y : Position g),
        |Yforce g ρ (q N) X - Yforce g ρ (q N) (Function.update X i y)| ≤
          C * q N * (1 + Aforce g X i + Aforce g (Function.update X i y) i) := by
  sorry

/-- T2b (TeX L795-802): `Var_Q Y_q ≤ C/N` (extended variance, so non-integrability would show as `∞`).
Proof route: `force_replacement`; `E_Q A_i² ≤ C(1 + q ∫_q^1 r^{-2} dr) ≤ C` by conditional independence
given `X_i`; Efron-Stein by successive revealing (Doob martingale differences are conditional
expectations of the replacement differences; conditional Jensen, `L²` orthogonality: no cited
theorem assumed): `Var ≤ Σ_i E (Y_q - Y_q^{(i)})_+² ≤ N · C q² = C/N`. -/
theorem force_variance (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      evariance (fun X : Fin N → Position g => Yforce g ρ (q N) X)
        (Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C / N) := by
  sorry

end ThermalChaos
