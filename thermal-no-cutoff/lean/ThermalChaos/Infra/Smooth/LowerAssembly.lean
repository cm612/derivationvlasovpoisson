module

public import ThermalChaos.Infra.Smooth.FormExpansion
public import ThermalChaos.Infra.Smooth.Lower
public import ThermalChaos.Infra.Torus.SplitBound
public import ThermalChaos.Infra.Torus.SplitShort
public import ThermalChaos.Infra.Torus.SplitSmooth
public import ThermalChaos.Setting.Equilibrium.Gaussian

/-!
# GF3a part 3: the lower bound `smooth_B_lower_proof`

`smooth_B_lower_of` (Smooth/Lower.lean) gives the lower bound from five hypotheses. Here each is
discharged: probability of `mu` (`mu_probability_proof`), positivity of the form
(`smooth_positive_form_full`), the uniform bound (`ge_smooth_bound`), evenness (`ge_smooth_even`),
and measurability (continuity of `smoothGreen`, `ge_smooth`).
-/

@[expose] public section

namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set

/-- K3: diagonal subtraction after positive form, uniform in all arrays (the frozen `smooth_B_lower`). -/
theorem smooth_B_lower_proof (g : Geometry) (hg : ValidGeometry g)
    (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 1 ≤ N →
        ∀ X : Fin N → Position g,
          -C/a ≤ Bkernel (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val)) N X :=
  smooth_B_lower_of g hg Cρ hC
    (fun ρ hρ => EquilibriumProofs.mu_probability_proof g Cρ ρ hρ)
    (fun ρ hρ a ha ha' N X => smooth_positive_form_full g hg Cρ hC ρ hρ a ha ha' N X)
    (ge_smooth_bound g hg)
    (fun a ha _ x => ge_smooth_even g hg a ha x)
    (fun a ha _ =>
      (ge_smooth g hg a ha).continuous.measurable.comp
        ((measurable_subtype_coe.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd)))

end ThermalChaos.GreenProofs
