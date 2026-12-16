module

public import CoulombCutoff.Conventions
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.ParticleSystem
public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Setting.CutoffKernel
public import CoulombCutoff.Setting.Data
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# Notation of rev4 Section 2

Realises the notation of rev4 §2 (node A.S2.3): `μ_t = f_t dz`, the score
`ψ_t = ∇_v log f_t` (`eq:score`), the force defect `ΔF_i = F_i - E_t(x_i)`, the pair function
`h^Q_t(z, z') = (ψ_t(z) - ψ_t(z')) · Q(x - x')`, the projections `Π₁, Π₂`, the doubly centred
kernel `U^Q_t = (1 - Π₁)(1 - Π₂) h^Q_t`, the sum `𝓡 = -(1/N) ∑_{i<j} U^{K_ε}_t(z_i, z_j)`
(`eq:centred`) and the derivative `𝔇_N` along the particle flow.

Differs from the paper: `𝔇_N P` is not a function (the paper's `P` is only locally Lipschitz,
so the derivative along the flow exists almost everywhere): it is the predicate
`HasDNDerivAt Φ P t Z d`, "`s ↦ P (t + s) (Φ s Z)` has derivative `d` at `s = 0`", which
includes the time derivative (D7 of the plan).  `ψ` is an arbitrary family of vector fields
(Proposition 3); the Vlasov score is `score f`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The one-particle measure `μ_t = f_t dz` of the Vlasov solution (rev4 §1.4). -/
noncomputable def vlasovMeasure (f : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (f t z))

/-- `productLaw f t k` is `μ_t^{⊗k}` (bookkeeping, A.S2.3). -/
theorem productLaw_eq_pi (f : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) :
    productLaw f t k = Measure.pi (fun _ : Fin k => vlasovMeasure f t) := rfl

/-- The score `ψ_t(z) = ∇_v log f_t(z)` (rev4 `eq:score`; A.S2.3). -/
noncomputable def score (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  gradient (fun v : Pos => Real.log (f t (z.1, v))) z.2

/-- The force defect `ΔF_i = F_i(Z) - E_t(x_i)` for the cutoff `K_ε`, `ε = N^{-51/100}`
(rev4 §2.1; A.S2.3). -/
noncomputable def forceDefect (ω : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (t : ℝ) (Z : Config N)
    (i : Fin N) : Pos :=
  particleForce (maxCutoffKernel ω (shortCutoff N)) Z i - selfField ω f t (Z i).1

/-- The pair function `h^Q(z, z') = (ψ(z) - ψ(z')) · Q(x - x')` (rev4 §2.1; A.S2.3). -/
noncomputable def hQ (ψ : Phase → Pos) (Q : Pos → Pos) (z z' : Phase) : ℝ :=
  inner ℝ (ψ z - ψ z') (Q (z.1 - z'.1))

/-- `Π₁ H (z') = ∫ H(z, z') dμ(z)`: integration of the first variable against `μ`
(rev4 §2.1; A.S2.3). -/
noncomputable def projFirst (μ : Measure Phase) (H : Phase → Phase → ℝ) (z' : Phase) : ℝ :=
  ∫ z, H z z' ∂μ

/-- `Π₂ H (z) = ∫ H(z, z') dμ(z')`: integration of the second variable against `μ`
(rev4 §2.1; A.S2.3). -/
noncomputable def projSecond (μ : Measure Phase) (H : Phase → Phase → ℝ) (z : Phase) : ℝ :=
  ∫ z', H z z' ∂μ

/-- The doubly centred kernel `U^Q_t = (1 - Π₁)(1 - Π₂) h^Q_t`, expanded as
`h - Π₁ h - Π₂ h + Π₁Π₂ h` (rev4 §2.1; A.S2.3). -/
noncomputable def UQ (μ : Measure Phase) (ψ : Phase → Pos) (Q : Pos → Pos) (z z' : Phase) : ℝ :=
  hQ ψ Q z z' - projFirst μ (hQ ψ Q) z' - projSecond μ (hQ ψ Q) z +
    ∫ w, projSecond μ (hQ ψ Q) w ∂μ

/-- The centred pair sum `𝓡(t, Z) = -(1/N) ∑_{i<j} U^{K_ε}_t(z_i, z_j)` for the family `ψ`,
`ε = N^{-51/100}` and `μ_t = f_t dz` (rev4 `eq:centred`; A.S2.3). -/
noncomputable def Rcal (ψ : ℝ → Phase → Pos) (ω : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (t : ℝ)
    (Z : Config N) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
    UQ (vlasovMeasure f t) (ψ t) (maxCutoffKernel ω (shortCutoff N)) (Z i) (Z j)

/-- `d` is the derivative of `P` along the particle flow `Φ`, time derivative included:
`d/ds P (t + s, Φ_s Z)|_{s=0} = d`.  This is the paper's `𝔇_N P (t, Z)` where it exists
(rev4 §2.2; A.S2.3, D7). -/
def HasDNDerivAt {N : ℕ} (Φ : ℝ → Config N → Config N) (P : ℝ → Config N → ℝ) (t : ℝ)
    (Z : Config N) (d : ℝ) : Prop :=
  HasDerivAt (fun s : ℝ => P (t + s) (Φ s Z)) d 0

end CoulombCutoff
