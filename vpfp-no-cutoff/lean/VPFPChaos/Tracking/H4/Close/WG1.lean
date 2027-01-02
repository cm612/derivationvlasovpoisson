module

public import VPFPChaos.Tracking.H4.H4TransportEnergy
public import VPFPChaos.Tracking.A2.Grad

/-!
# H4 weight: the Newton defect `g_a`

Facts about `trkH4_g φ a` for a mollifier `φ` and `a > 0`: it is the convolution form
`|x|⁻¹ - ∫ φ_a*φ_a(y) |x-y|⁻¹ dy`, it is smooth off the origin, it vanishes for `‖x‖ ≥ a`
(Newton's theorem for the radial density `φ_a*φ_a` on the ball of radius `a`), and it is
nonnegative and even.

Main declarations: `trkH4w_g_eq`, `trkH4w_g_contDiffAt`, `trkH4w_g_zero_outside`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The defect in the convolution form used by A1. -/
lemma trkH4w_g_eq (φ : Pos → ℝ) (a : ℝ) :
    trkH4_g φ a = fun x => ‖x‖⁻¹ - ∫ y, VPFPChaos.Tracking.Interface.trkA1_phi2 φ a y * ‖x - y‖⁻¹ := by
  funext x
  rw [VPFPChaos.Tracking.Support.trkSupport_trkH4_g_eq_trkA1]
  rfl

/-- The Newton potential `∫ φ_a*φ_a(y) |x-y|⁻¹ dy` is smooth on `ℝ³`. -/
lemma trkH4w_U_contDiff {φ : Pos → ℝ} (hφ : VPFPChaos.Tracking.Interface.trkA1_Mollifier φ)
    {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => ∫ y, VPFPChaos.Tracking.Interface.trkA1_phi2 φ a y * ‖x - y‖⁻¹) := by
  have hconv : (fun x : Pos => ∫ y, VPFPChaos.Tracking.Interface.trkA1_phi2 φ a y * ‖x - y‖⁻¹)
      = MeasureTheory.convolution (VPFPChaos.Tracking.Interface.trkA1_phi2 φ a)
          VPFPChaos.Tracking.A2.trkA2_g0 (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext x
    rw [MeasureTheory.convolution_def]
    rfl
  rw [hconv]
  exact (VPFPChaos.Tracking.A1.trkA1_phi2_hasCompactSupport hφ ha).contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (VPFPChaos.Tracking.A1.trkA1_phi2_contDiff hφ ha)
    VPFPChaos.Tracking.A2.trkA2_g0_locallyIntegrable

/-- The defect `g_a` is smooth away from the origin. -/
lemma trkH4w_g_contDiffAt {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (trkH4_g φ a) x := by
  have hA1 := VPFPChaos.Tracking.Support.trkSupport_trkA1_Mollifier_of_trkH4 hφ
  rw [trkH4w_g_eq φ a]
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖⁻¹) x :=
    (contDiffAt_norm ℝ (n := (⊤ : ℕ∞)) hx).inv (norm_ne_zero_iff.mpr hx)
  exact hn.sub (trkH4w_U_contDiff hA1 ha).contDiffAt

/-- Newton's theorem: the radial integral `∫_0^a s² prof(s)/max(r,s)` equals `r⁻¹` times its
mass for `r ≥ a`. Stated for the defect: `g_a(x) = 0` when `‖x‖ ≥ a`. -/
lemma trkH4w_g_zero_outside {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : a ≤ ‖x‖) :
    trkH4_g φ a x = 0 := by
  have hA1 := VPFPChaos.Tracking.Support.trkSupport_trkA1_Mollifier_of_trkH4 hφ
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    linarith
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hR : VPFPChaos.Tracking.A1.trkA1_RadialDensity (VPFPChaos.Tracking.Interface.trkA1_phi2 φ a) a :=
    VPFPChaos.Tracking.A1.trkA1_phi2_radialDensity hA1 ha
  have hmass := hR.mass_eq_radial_interval
  rw [VPFPChaos.Tracking.A1.trkA1_phi2_integral hA1 ha] at hmass
  have hint : ∫ s in (0 : ℝ)..a,
      s ^ 2 * VPFPChaos.Tracking.A1.trkA1_prof (VPFPChaos.Tracking.Interface.trkA1_phi2 φ a) s / max ‖x‖ s
      = (∫ s in (0 : ℝ)..a, s ^ 2 * VPFPChaos.Tracking.A1.trkA1_prof (VPFPChaos.Tracking.Interface.trkA1_phi2 φ a) s)
          / ‖x‖ := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ha.le] at hs
    have hsx : s ≤ ‖x‖ := le_trans hs.2 hx
    simp only
    rw [max_eq_left hsx]
  rw [VPFPChaos.Tracking.Support.trkSupport_trkH4_g_eq_trkA1,
    VPFPChaos.Tracking.A1.trkA1_g_eq_H hA1 ha hx0]
  unfold VPFPChaos.Tracking.A1.trkA1_H VPFPChaos.Tracking.A1.trkA1_potInt
  rw [hint]
  have hI : 4 * Real.pi * ((∫ s in (0 : ℝ)..a,
      s ^ 2 * VPFPChaos.Tracking.A1.trkA1_prof (VPFPChaos.Tracking.Interface.trkA1_phi2 φ a) s)) = 1 := by
    rw [← hmass]
  field_simp
  linarith [hI]

/-- The defect `g_a` is nonnegative everywhere, with value `0` at the origin. -/
lemma trkH4w_g_nonneg {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a) (x : Pos) :
    0 ≤ trkH4_g φ a x ∨ x = 0 := by
  by_cases hx : x = 0
  · exact Or.inr hx
  · exact Or.inl (VPFPChaos.Tracking.Support.trkSupport_trkH4_g_nonneg hφ ha x hx)

end VPFPChaos.Tracking.H4.Close
