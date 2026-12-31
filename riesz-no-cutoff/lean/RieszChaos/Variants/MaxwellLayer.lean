module

public import RieszChaos.ProofsB.MaxwellLayer.MxwMain
public import RieszChaos.ProofsB.MaxwellLayer.MxwConv

/-! # The initial layer for Maxwellian velocities (TeX 2154–2233)

`MaxwellProfile` collects the assumptions of the section. The only input which is not proved here is
the part of `lem:micro` on general smooth symbols for this profile, whose score grows linearly in the
velocity; it is the explicit hypothesis `ProofsB.Mxw.SymbolInput T f` of both theorems. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos

/-- `eq:maxwell`, TeX 2162–2166: the distance of the particle law to the product law in the initial
layer, uniformly in the particle flow and in time. -/
theorem maxwell_layer_of_symbol {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f) (hsym : ProofsB.Mxw.SymbolInput T f) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ t ∈ Icc (0 : ℝ) T,
          tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤
            C * (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt t +
              t ^ 3 * (N : ℝ) ^ coulombOmega) :=
  ProofsB.Mxw.mxw_target hf hsym

/-- Convergence up to the time `N^(-γ)` for every `γ > ω/3`, TeX 2167–2168. -/
theorem maxwell_layer_convergence_of_symbol {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f) (hsym : ProofsB.Mxw.SymbolInput T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N)) {γ : ℝ}
    (hγ : coulombOmega / 3 < γ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) (min T ((N : ℝ) ^ (-γ))),
      tvDistPaper (particleLaw (S N) (f 0) t) (productLaw f t N) ≤ ε :=
  ProofsB.Mxw.mxw_convergence ProofsB.Mxw.mxw_target hf hsym S hS hγ

end RieszChaos
