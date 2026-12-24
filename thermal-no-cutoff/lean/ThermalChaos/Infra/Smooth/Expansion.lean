module

public import ThermalChaos.Infra.Smooth.Mfun
public import ThermalChaos.Infra.Smooth.TorusPositive
public import ThermalChaos.Infra.Smooth.TrapPositive
public import ThermalChaos.Infra.GreenDefs
public import ThermalChaos.Setting.Law
public import ThermalChaos.Setting.Equilibrium.Gaussian

/-!
# GF task 3: positivity of the smoothed Coulomb form

`smooth_positive_form_proof` is the frozen statement `smooth_positive_form` (Infra/Green.lean) with one
extra hypothesis `hexp`, the expansion identity `gf_form_expansion` for the given data.  The expansion
itself is NOT proved here: it is taken as a hypothesis (fallback of the task brief).

Given `hexp`, the proof is complete:
* trap: `gf_trap_form_nonneg` with `gf_Mfun_trap`;
* torus: `gf_torus_form_nonneg` with `gf_Mfun_torus`.
-/

@[expose] public section

namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal ContDiff

/-- Positivity of the smoothed form, given the expansion identity for the data. -/
theorem smooth_positive_form_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (N : ℕ) (X : Fin N → Position g)
    (hexp : ∑ i, ∑ j, centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j) =
      formIntegral g (green g) (Mfun g a ρ X)) :
    0 ≤ ∑ i, ∑ j, centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j) := by
  rw [hexp]
  cases g with
  | torus =>
    obtain ⟨hC1, hC2, hC3⟩ := gf_Mfun_torus Cρ hC ρ hρ a ha ha' N X
    exact gf_torus_form_nonneg hC1 hC2 hC3
  | trap om =>
    obtain ⟨hm, hb, hi, _⟩ := gf_Mfun_trap om hg Cρ hC ρ hρ a ha ha' N X
    have := (gf_trap_form_nonneg hm hb hi).2
    simpa [formIntegral, green, invRadius] using this

end ThermalChaos.GreenProofs
