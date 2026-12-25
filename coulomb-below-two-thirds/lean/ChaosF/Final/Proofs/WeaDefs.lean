module

public import ChaosF.Final.ExtrasDefs
public import ChaosF.Gen.Defs

/-! # Job W: definitions for `main_weak` from the work bound (prefix `wea_`)

* `weaCentred`: the doubly centred pair kernel under `f_t` (kernel minus both one-variable projections plus the mean).
* `weaPairKernel`: the uncentred pair kernel `K_eps(x_i - x_j) . (A(Z_i) - A(Z_j))` of a vector test `A`.
* `weaQ`: the centred pair sum `Q^phi_t(Z)` over `i < j`, with the factor `q = 1/N` (`A_t = nabla_v phi_t`).
* `WeakWorkGood`, `WeakWorkStmt`: the work bound and its probabilistic form (the open input of `main_weak`).

The one-variable projections and the mean are taken with respect to `f_t`, so that the centred kernel has zero
marginal means; this is the double centring of the programme (the library has no other definition of `Q_t`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The uncentred pair kernel `K_eps(z - z') . (A(z) - A(z'))`, `eps = coreRadius beta N`, of the vector test `A`. -/
noncomputable def weaPairKernel (ζ : ℝ → ℝ) (β : ℝ) (N : ℕ) (A : Phase → Pos) (z z' : Phase) : ℝ :=
  inner ℝ (coreForce ζ (coreRadius β N) (z.1 - z'.1)) (A z - A z')

/-- The doubly centred kernel under the density `f` (kernel minus both one-variable projections plus the mean). -/
noncomputable def weaCentred (f : Phase → ℝ) (k : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  k z z' - (∫ w, k z w * f w) - (∫ w, k w z' * f w) + ∫ w, ∫ w', k w w' * f w * f w'

/-- `Q^phi_t(Z) = q sum_{i<j} (centred pair kernel of A_t = nabla_v phi_t)(Z_i, Z_j)`, `q = 1/N`. -/
noncomputable def weaQ (ζ : ℝ → ℝ) (β : ℝ) (f φ : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
    if i < j then weaCentred (f t) (weaPairKernel ζ β N (velocityGrad φ t)) (Z i) (Z j) else 0

/-- The work bound on the good event: `|∫_0^t Q^phi_u(Phi_u Z_0) du| <= C p` for all `t` in `[0,T]`,
`p = likelihoodScale N`. -/
def WeakWorkGood {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (Z₀ : Config N) : Prop :=
  ∀ t ∈ Icc 0 T,
    |∫ u in (0 : ℝ)..t, weaQ ζ β f φ u (particleFlow ζ β u Z₀)| ≤ C * likelihoodScale N

/-- The open input for a class `Cls` of data: the work bound holds with probability `>= 1 - C e^{-c p}` for every datum
of `Cls` and every test of the class `WeakTest` with bound `K`, for all `N >= 2`. -/
def WeakWorkStmtG (ζ : ℝ → ℝ) (β : ℝ) (T pad K : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ Cw C c : ℝ, 0 < Cw ∧ 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ → ∀ N : ℕ, 2 ≤ N →
      (productLaw f 0 N) {Z₀ : Config N | ¬ WeakWorkGood ζ β T Cw f φ Z₀} ≤
        ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

/-- The open input: the work bound for the class `ChaosData`. -/
def WeakWorkStmt (ζ : ℝ → ℝ) (β : ℝ) (T pad C₀ c₀ K : ℝ) : Prop :=
  WeakWorkStmtG ζ β T pad K (fun f => ChaosData T pad C₀ c₀ f)

end ChaosF
