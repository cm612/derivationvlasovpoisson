module

public import RieszChaos.Soft.Setup
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.Schatten
public import RieszChaos.Infra.TraceLog

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Reversed-kernel data at one time `t` for the regularised particle law with
one-particle density measure `μ` (TeX 3262–3300).  The fields record the
integral kernel `H` of the quadratic form `𝒞 = (I+D)⁻¹ - I` (centred,
symmetric, bounded, with uniformly bounded row second moments of size `ℓ`),
the operator `𝒞` with its norm bound `θ`, the Hilbert–Schmidt operator `D`,
the inverse relation `(I+𝒞)(I+D) = 1 = (I+D)(I+𝒞)`, and a spectral resolution
of `𝒞` (as a proposition, so that `m 𝒞` is the chosen spectral value). -/
structure RvsRevKernel (μ : Measure Phase) (ℓ Csup Crow θ : ℝ) where
  /-- Symmetric integral kernel of `𝒞`. -/
  H : Phase → Phase → ℝ
  /-- The operator `𝒞 = (I+D)⁻¹ - I` on `L²(μ)`. -/
  𝒞 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ
  /-- The operator `D` with `(I+𝒞)(I+D) = 1 = (I+D)(I+𝒞)`. -/
  D : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ
  /-- Joint measurability of the kernel. -/
  meas : Measurable (Function.uncurry H)
  /-- Symmetry of the kernel. -/
  symm : ∀ z w, H z w = H w z
  /-- Centring: `∫ H(z,w) dμ(w) = 0` for every `z`. -/
  centred : ∀ z, ∫ w, H z w ∂μ = 0
  /-- Uniform pointwise bound `|H| ≤ Csup`. -/
  bdd : ∀ z w, |H z w| ≤ Csup
  /-- Row second moments: `∫ H(z,w)² dμ(w) ≤ Crow · ℓ`. -/
  rowL2 : ∀ z, ∫ w, (H z w) ^ 2 ∂μ ≤ Crow * ℓ
  /-- `𝒞` is the integral operator with kernel `H`. -/
  rep : RepresentsIntegralOperator H 𝒞
  /-- Operator-norm bound `‖𝒞‖ ≤ θ`. -/
  norm_le : ‖𝒞‖ ≤ θ
  /-- Inverse relation, left side. -/
  inv_left : (1 + 𝒞) * (1 + D) = 1
  /-- Inverse relation, right side. -/
  inv_right : (1 + D) * (1 + 𝒞) = 1
  /-- `D` is Hilbert–Schmidt. -/
  hsD : IsHilbertSchmidt D
  /-- A spectral resolution of `𝒞` exists. -/
  res : Nonempty (HasSpectralResolution 𝒞)

/-- Input of the total-variation half of `theo:soft` (TeX 3258–3352), for the
regularised particle law `S N` with one-particle profiles `fd N t`, the
initial profile `fin` and the coefficient `β`.

The statement records, with explicit constants `C`, `N₀`:
* a family `K N t` of reversed-kernel data (`none` allowed outside the range
  `N ≥ N₀`, `t ∈ [0,T]`; for `N ≥ N₀` and `t ∈ [0,T]` the kernel exists:
  this is the first clause, without which the other clauses would be empty); the kernel of `N, t` has `ℓ = ℓ_N`, `Csup = C N^σ`, `Crow = C`,
  `θ = C t`;
* the Hilbert–Schmidt bounds on `hs2 = ‖D‖_HS²` (TeX 3300–3310);
* a density `ρ N t` of the particle law `F_t` with respect to the product law
  `G_t = f_t^{⊗N}`, with the two uniform-in-`t` convergence statements
  (TeX 3311–3340).

The uniform limit `N → ∞` is written as `∀ η > 0, ∀ᶠ N, ∀ t ∈ [0,T], …`. -/
def RvsSoftInput (c₀ σ : ℝ) (β : ℝ → ℝ) (T : ℝ) (fin : Phase → ℝ)
    (fd : ℕ → ℝ → Phase → ℝ) (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∃ C : ℝ, 0 < C ∧ C * T ≤ 1 / 9 ∧ C * T * σ ≤ c₀ ∧ ∃ N₀ : ℕ,
    ∃ K : (N : ℕ) → (t : ℝ) →
      Option (RvsRevKernel (vlasovMeasure (fd N) t) (softLogScale σ N)
        (C * (N : ℝ) ^ σ) C (C * t)),
    (∀ N : ℕ, N₀ ≤ N → ∀ t ∈ softTimeInterval T, ∃ r, K N t = some r) ∧
    (∀ N : ℕ, N₀ ≤ N → ∀ t ∈ softTimeInterval T, ∀ r, K N t = some r →
        (hsNorm r.D r.hsD) ^ 2 ≤ C * t * softLogScale σ N) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ softTimeInterval T, ∀ r, K N t = some r →
      |(hsNorm r.D r.hsD) ^ 2 - 4 * softLogScale σ N * β t|
        ≤ ε * (1 + t * softLogScale σ N)) ∧
    ∃ ρ : (N : ℕ) → ℝ → Config N → ℝ,
      (∀ N : ℕ, N₀ ≤ N → ∀ t ∈ softTimeInterval T,
        Measurable (ρ N t) ∧ (∀ Z, 0 ≤ ρ N t Z) ∧
        ∫ Z, ρ N t Z ∂(productLaw (fd N) t N) = 1 ∧
        particleLaw (S N) fin t
          = (productLaw (fd N) t N).withDensity (fun Z => ENNReal.ofReal (ρ N t Z))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
        ∀ t ∈ softTimeInterval T, ∀ r, K N t = some r →
          (particleLaw (S N) fin t
              {Z | 0 < ρ N t Z ∧
                ε < |Real.log (ρ N t Z) - (-RieszChaos.m r.𝒞 - pairKernelAverage r.H Z)|}).toReal
            ≤ η ∧
          (particleLaw (S N) fin t
              {Z | (1 / 40) * Real.log (N : ℝ) < Real.log (ρ N t Z)}).toReal ≤ η)

end RieszChaos.ProofsB
