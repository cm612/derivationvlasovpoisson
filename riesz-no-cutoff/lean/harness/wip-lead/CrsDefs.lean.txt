module

public import RieszChaos.ProofsB.SoftShellBound
public import RieszChaos.Soft.Coefficient

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

/-- The variables `((x, v), (w, y))` of the two-time asymptotic. -/
abbrev CrsVar : Type := (Pos × Pos) × (Pos × Pos)

/-- The free integrand `f_r(x,v) f_r(x,w) ⟨Δ, K(y)⟩ ⟨Δ, K(y + v - w)⟩`, `Δ = ψ_r(x,v) - ψ_r(x,w)`. -/
noncomputable def crsFree (f : ℝ → Phase → ℝ) (r : ℝ) (p : CrsVar) : ℝ :=
  f r (p.1.1, p.1.2) * f r (p.1.1, p.2.1) *
    (⟪velocityScore f r (p.1.1, p.1.2) - velocityScore f r (p.1.1, p.2.1), rieszKernel 2 p.2.2⟫_ℝ *
     ⟪velocityScore f r (p.1.1, p.1.2) - velocityScore f r (p.1.1, p.2.1),
        rieszKernel 2 (p.2.2 + (p.1.2 - p.2.1))⟫_ℝ)

/-- The second particle in physical variables: `(x - h y, w)`. -/
def crsSnd (h : ℝ) (p : CrsVar) : Phase := (p.1.1 - h • p.2.2, p.2.1)

/-- The rescaled difference of the positions at time `r + h`. -/
noncomputable def crsY (Φ : ℝ → ℝ → Phase → Phase) (r h : ℝ) (p : CrsVar) : Pos :=
  h⁻¹ • ((Φ (r + h) r (p.1.1, p.1.2)).1 - (Φ (r + h) r (crsSnd h p)).1)

/-- The physical integrand, after the change of variables `x' = x - h y`, with the regularised kernels. -/
noncomputable def crsPhys (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (r h : ℝ) (p : CrsVar) : ℝ :=
  f r (p.1.1, p.1.2) * f r (crsSnd h p) *
    (⟪velocityScore f r (p.1.1, p.1.2) - velocityScore f r (crsSnd h p),
        h ^ 2 • regularisedKernel 2 χ d (h • p.2.2)⟫_ℝ *
     ⟪velocityScore f (r + h) (Φ (r + h) r (p.1.1, p.1.2)) -
          velocityScore f (r + h) (Φ (r + h) r (crsSnd h p)),
        h ^ 2 • regularisedKernel 2 χ d (h • crsY Φ r h p)⟫_ℝ)

/-- The set where the two rescaled positions are neither small nor large. -/
def crsGood (ρ : ℝ) : Set CrsVar :=
  {p | ρ < ‖p.2.2‖ ∧ ‖p.2.2‖ < ρ⁻¹ ∧ 2 * ρ < ‖p.2.2 + (p.1.2 - p.2.1)‖}

/-- The symmetrised attraction kernel in the Vlasov frame. -/
noncomputable def crsSym (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (r : ℝ) (z z' : Phase) : ℝ :=
  regRawPulledBackKernel χ d f Φ r z z' + regRawPulledBackKernel χ d f Φ r z' z

end RieszChaos.ProofsB
