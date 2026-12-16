module

public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Infra.VP.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Classical solution bounds (`eq:bounds`)

Realises `eq:bounds` (rev4 (2.1), R4.2.1), node A.S2.1: for the classical solution on
`[-1, T+1]` and some `c' > 0`, `f_t(x,v) ≲ e^{-c'|v|}` and
`‖∇ log f_t‖_{C_b^1} + ‖E_t‖_{C_b^2} ≲ 1`.

Differs from the paper (D4, Q1): the bounds are not a hypothesis of the theorem, they are
*derived* (`vp_bounds_holds`) for every `IsClassicalVPSolution` with a short datum, with
constants depending only on `ω, T, c, M, B`.  The paper's "positive `f_t`" and "`∫ f_t = 1`"
(needed for `λ`, `μ_t`) are included in the bundle `VPBounds`.  `C_b^1`, `C_b^2` norms are the
sup of the norms of the derivatives up to the order, one constant `C` for each.
The exponential velocity moment `∫ e^{c'|v|} f_t ≤ C` is also in the bundle: the paper proves it
in the discussion of `eq:bounds` (L284, "propagation of an exponential velocity moment") and uses
it for `max_i |v_i| ≲_A p` (L637); the pointwise decay alone does not give it (DEVLOG).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The bundle of `eq:bounds` at one time `t` for constants `c', C`: positivity, unit mass,
`f_t ≤ C e^{-c'|v|}`, `log f_t ∈ C_b^{2}` with `‖∇ log f_t‖, ‖∇² log f_t‖ ≤ C`, and
`E_t ∈ C_b^2` with `‖E_t‖, ‖∇E_t‖, ‖∇²E_t‖ ≤ C` (R4.2.1; A.S2.1). -/
structure VPBounds (ω : ℝ) (f : ℝ → Phase → ℝ) (t c' C : ℝ) : Prop where
  /-- `f_t > 0`. -/
  pos : ∀ z, 0 < f t z
  /-- `∫ f_t = 1`. -/
  integral_eq_one : ∫ z, f t z = 1
  /-- `f_t(x, v) ≤ C e^{-c'|v|}`. -/
  decay : ∀ z, f t z ≤ C * Real.exp (-(c' * ‖z.2‖))
  /-- Exponential velocity moment `∫ e^{c'|v|} f_t ≤ C` (rev4 L284, used at L637). -/
  exp_moment : ∫⁻ z, ENNReal.ofReal (Real.exp (c' * ‖z.2‖) * f t z) ≤ ENNReal.ofReal C
  /-- `log f_t` is `C²`. -/
  logContDiff : ContDiff ℝ 2 (fun z => Real.log (f t z))
  /-- `‖∇ log f_t‖ ≤ C`. -/
  grad_log_le : ∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ C
  /-- `‖∇² log f_t‖ ≤ C`. -/
  hess_log_le : ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (f t z)) z‖ ≤ C
  /-- `E_t` is `C²`. -/
  fieldContDiff : ContDiff ℝ 2 (selfField ω f t)
  /-- `‖E_t‖ ≤ C`. -/
  field_le : ∀ x, ‖selfField ω f t x‖ ≤ C
  /-- `‖∇E_t‖ ≤ C`. -/
  fderiv_field_le : ∀ x, ‖fderiv ℝ (selfField ω f t) x‖ ≤ C
  /-- `‖∇²E_t‖ ≤ C`. -/
  hess_field_le : ∀ x, ‖iteratedFDeriv ℝ 2 (selfField ω f t) x‖ ≤ C

/-- rev4 `eq:bounds` (R4.2.1; A.S2.1): for every classical solution `f` with a short datum,
there are `c', C` depending only on `ω, T, c, M, B` with `VPBounds ω f t c' C` for all
`t ∈ [-1, T+1]`. -/
def VPBoundsStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ c' > 0, ∃ C : ℝ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), VPBounds ω f t c' C

/-- rev4 `eq:bounds` holds (A.S2.1); assembles A.I4.4, A.I4.6, A.I4.7. -/
theorem vp_bounds_holds : VPBoundsStatement := by
  intro ω hω' T hT c _ M B
  have hω : ω = 1 ∨ ω = -1 := by simpa using hω'
  obtain ⟨c', hc', C, hC⟩ := vp_bounds hω hT.le c M B
  refine ⟨c', hc', C, fun fin hfin f hf hf0 t ht => ?_⟩
  obtain ⟨hpos, hC2, hE2, hdec, hmom, hlog, hE⟩ := hC fin f hfin hf hf0 t ht
  have hE0 := fun x => hE 0 (by norm_num) x
  have hE1 := fun x => hE 1 (by norm_num) x
  simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at hE0 hE1
  exact ⟨hpos, vp_mass_eq_one hω hfin hf hf0 t, hdec, hmom, hC2.log fun z => (hpos z).ne',
    fun z => (hlog z).1, fun z => (hlog z).2, hE2, hE0, hE1, fun x => hE 2 le_rfl x⟩

end CoulombCutoff
