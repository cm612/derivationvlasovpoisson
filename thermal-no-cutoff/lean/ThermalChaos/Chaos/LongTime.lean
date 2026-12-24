module
public import ThermalChaos.Chaos.Long.TV
public import ThermalChaos.Chaos.Event.JumpMean
public import ThermalChaos.Chaos.Long.Entropy
public import ThermalChaos.Chaos.Long.Mass
public import ThermalChaos.Chaos.Marginals
public import ThermalChaos.Chaos.Defs

/-! Gate E2b, block A.  A14: growing time `T = (2A)^{-1} log log N` (TeX L753-765, `rem:time`). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- A14a (TeX L753-765): entropy on the common set for the growing time `T_N`.  Hypotheses: `a`
as in `RowEstimate`, `A > 0` with the explicit-time loss estimate `LongLossEstimate` (A3b: the first
term `C e^{-cM}` is time-independent since `∫_0^∞ e^{-K(t)} dt ≤ C e^{-2M}`, the others are
`C(1+T) e^{C M e^{AT}}/N` with `e^{A T_N} = √(log N)`).  For `κ` below a threshold and `N ≥ N₀`,
with `𝒢_N = {τ_{M_N} > T_N}`:
 - measurable, symmetric, inside `{T_N < ζ_N}`;
 - the discarded mass tends to `0`, uniformly in `ρ`: `∀ ε > 0, ∃ N₁, ∀ N ≥ N₁, P(𝒢_Nᶜ) ≤ ε`;
 - `E[m 1_𝒢] ≤ C P(𝒢)` (the conditional mean of `m` stays bounded);
 - `sup_{t ≤ T_N} H(P_t | Q) ≤ C √(log N)`  (threshold form in `κ`; since `|L(t)| ≤ 2 m √log N` on `𝒢`, absorbing `D` as in A12d,
   `∫ J dP_t` unchanged).
Proof route: as A12a-A12d with `K(t) ≤ 2 m e^{A T_N} = 2m√log N`, `e^{C M_N e^{A T_N}} = N^{Cκ κ'}` small,
`likelihood_bound` with `C_T m` replaced by `C m √log N` (the constant of `likelihood_bound` grows like
`e^{AT}`, tracked explicitly: `C(1+e^{AT}) m`), `gibbs_variational`, `RowEstimate (1)`.
Differences from the paper: all uniform in `ρ`; no claim beyond `N → ∞`. -/
theorem long_time_entropy (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 < A)
    (hloss : LongLossEstimate g .attract β Cρ a A) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
        ∀ G : Set (Config g N),
          G = commonLevel g .attract a ρ A (Tlong A N) N (MstarSqrt κ N) →
          MeasurableSet G ∧ SymmetricEvent g G ∧
          (∀ Z ∈ G, ENNReal.ofReal (Tlong A N) < lifetime g .attract Z) ∧
          0 < initialLaw g β ρ N G ∧
          ∫⁻ Z in G, (leastLevel g .attract a ρ A (Tlong A N) Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal C * initialLaw g β ρ N G ∧
          ∀ t ∈ Icc 0 (Tlong A N),
            klDiv (conditionalF g .attract β ρ G t) (Q g β ρ N) ≤
              ENNReal.ofReal (C * Real.sqrt (Real.log N)) :=
  ChaosProofs.long_time_entropy_of g hg β Cρ a hβ hCρ hrow A hA hloss (ChaosProofs.lt_jump_mean g hg .attract β Cρ a hβ hCρ hrow)

/-- A14b (TeX L753-765): the discarded mass tends to zero, uniformly in `ρ`; threshold form in `κ`,
so that it combines with `long_time_entropy` at the same event (take `κ = min` of the two thresholds). -/
theorem long_time_mass (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 < A)
    (hloss : LongLossEstimate g .attract β Cρ a A) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ,
      ∀ ρ : Position g → ℝ, Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
        initialLaw g β ρ N (commonLevel g .attract a ρ A (Tlong A N) N (MstarSqrt κ N))ᶜ ≤
          ENNReal.ofReal ε :=
  ChaosProofs.long_time_mass_proof g hg β Cρ a hβ hCρ hrow A hA hloss

/-- A14c (TeX L753-765): convergence in total variation up to time `T_N` for `k = o(N/√log N)`:
for every `ε > 0` there are `η > 0` and `N₁` such that for all `N ≥ N₁`, all `ρ` and all
`k ≤ η N/√(log N)`, `sup_{t ≤ T_N} TV(F_N^{(k)}(t), f^{⊗k}) ≤ ε`.
Proof route: `long_time_mass`, `long_time_entropy`, `marginal_tv_common_set` (A13a) with
`C₁ = C √(log N)`: `TV ≤ P(𝒢ᶜ) + √(C k √(log N)/N)`; choose `η` with `√(C η) ≤ ε/2` and
`N₁` with `P(𝒢ᶜ) ≤ ε/2`. -/
theorem long_time_tv (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 < A)
    (hloss : LongLossEstimate g .attract β Cρ a A) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, (k:ℝ) * Real.sqrt (Real.log N) ≤ η * N →
          ∀ t ∈ Icc 0 (Tlong A N),
            tvDist (marginal g hk (F g .attract β ρ N t)) (Q g β ρ k) / 2 ≤ ε :=
  ChaosProofs.long_time_tv_of g hg β Cρ a hβ hCρ hrow A hA hloss (long_time_entropy g hg β Cρ a hβ hCρ hrow A hA hloss)

end ThermalChaos
