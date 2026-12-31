module

public import RieszChaos.ProofsB.MaxwellLayer.MxtA
public import RieszChaos.ProofsB.MaxwellLayer.MxrC

/-! # Part 1 (continued): polynomial log-derivative bounds and the polynomial profile

The bound `mxt_log_poly` of the log-derivatives of `f_t` is read off from `mxr_log`. It is kept
out of `MxtA`, since `MxrC` depends on `MxtA`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- Polynomial bounds on all positive-order phase derivatives of `log f_t` (from `mxr_log`). -/
theorem mxt_log_poly {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) : UniformPolynomialLogDerivativeBounds T f := by
  refine ⟨fun n _ => ?_⟩
  obtain ⟨k, C, hC, H⟩ := (mxr_log h).bound n
  exact ⟨k, C, hC, fun s hs z => by simpa using H s hs z⟩

/-- A Maxwell profile is a polynomial profile (TeX 2157–2161, `StepProfile`). -/
theorem mxt_profile : StepProfile := by
  intro β T ρ₀ f h
  exact
    { hT := h.hT
      positive := mxt_positive h
      classical := h.classical
      schwartz := h.schwartz
      field_boundedLipschitz := mxt_field_bl h
      initial_mass_one := h.initial_mass_one
      log_poly := mxt_log_poly h }

end ProofsB.Mxw

end RieszChaos
