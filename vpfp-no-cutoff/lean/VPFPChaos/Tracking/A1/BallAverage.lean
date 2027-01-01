module

public import VPFPChaos.Tracking.A1.RadialField
public import VPFPChaos.Tracking.A1.Mollifier
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Block A1: one-ball averages of the Coulomb field

For the rescaled mollifier `φ_a` and any centre `c`, the translated density
`y ↦ φ_a(y - c)` is radial about `c`.  Translating the convolution `K * φ_a` shows that
the average of `K` against this density is `θ • K(x - c)` with `θ ∈ [0,1]`, and that it
equals the point force `K(x - c)` outside the closed ball of radius `a / 2`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The rescaled mollifier `φ_a` is a radial probability density supported in the
closed ball of radius `a / 2`. -/
lemma trkA1_phiA_radialDensity {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    trkA1_RadialDensity (trkA1_phiA φ a) (a / 2) where
  nonneg_R := by positivity
  continuous := trkA1_phiA_continuous hφ a
  nonneg := trkA1_phiA_nonneg hφ ha
  radial := trkA1_phiA_radial hφ ha
  support := fun _x hx => trkA1_phiA_support hφ ha hx
  mass := trkA1_phiA_integral hφ ha

/-- Translation of the kernel convolution: convolving a density shifted by `c`
evaluates the unshifted convolution at `x - c`. -/
lemma trkA1_convK_translate (ψ : Pos → ℝ) (c x : Pos) :
    trkA1_convK (fun y => ψ (y - c)) x = trkA1_convK ψ (x - c) := by
  unfold trkA1_convK
  rw [← integral_sub_right_eq_self (fun t : Pos => ψ t • kC ((x - c) - t)) c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [sub_sub_sub_cancel_right]

/-- The translated rescaled mollifier depends only on the distance to `c`. -/
lemma trkA1_phiA_shift_radial {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (c : Pos) :
    ∃ g : ℝ → ℝ, ∀ y : Pos, trkA1_phiA φ a (y - c) = g ‖y - c‖ := by
  obtain ⟨g, hg⟩ := trkA1_phiA_radial hφ ha
  exact ⟨g, fun y => hg (y - c)⟩

/-- **One-ball average, radial formula.** For any centre `c` and evaluation point `x`, the
average of `K` against the rescaled mollifier centred at `c` is a multiple in `[0,1]` of the
point force `K(x - c)`. -/
theorem trkA1_convK_ball_average {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∀ (c x : Pos), ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      trkA1_convK (fun y => trkA1_phiA φ a (y - c)) x = θ • kC (x - c) := by
  intro c x
  have hρ : trkA1_RadialDensity (trkA1_phiA φ a) (a / 2) :=
    trkA1_phiA_radialDensity hφ ha
  by_cases hxc : x - c = 0
  · refine ⟨0, le_refl 0, by norm_num, ?_⟩
    rw [trkA1_convK_translate (trkA1_phiA φ a) c x, hxc,
      trkA1_convK_zero (trkA1_phiA_radial hφ ha)]
    simp
  · have hpos : 0 < ‖x - c‖ := norm_pos_iff.mpr hxc
    refine ⟨trkA1_theta (trkA1_phiA φ a) ‖x - c‖,
      trkA1_theta_nonneg hρ hpos.le, trkA1_theta_le_one hρ hpos.le, ?_⟩
    rw [trkA1_convK_translate (trkA1_phiA φ a) c x,
      trkA1_convK_radial_eq hρ hxc]

/-- **One-ball average, disjoint balls.** Once `a / 2 ≤ |x - c|`, the one-ball average
equals the point force `K(x - c)`. -/
theorem trkA1_convK_ball_disjoint {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∀ (c x : Pos), a / 2 ≤ ‖x - c‖ →
      trkA1_convK (fun y => trkA1_phiA φ a (y - c)) x = kC (x - c) := by
  intro c x hx
  have hρ : trkA1_RadialDensity (trkA1_phiA φ a) (a / 2) :=
    trkA1_phiA_radialDensity hφ ha
  rw [trkA1_convK_translate (trkA1_phiA φ a) c x]
  exact trkA1_convK_eq_kC_of_le hρ hx

/-- The two one-ball clauses of the frozen `trkA1All`. -/
theorem trkA1_oneBall {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    (∀ (c x : Pos), ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      trkA1_convK (fun y => trkA1_phiA φ a (y - c)) x = θ • kC (x - c)) ∧
    (∀ (c x : Pos), a / 2 ≤ ‖x - c‖ →
      trkA1_convK (fun y => trkA1_phiA φ a (y - c)) x = kC (x - c)) :=
  ⟨trkA1_convK_ball_average hφ ha, trkA1_convK_ball_disjoint hφ ha⟩

end VPFPChaos.Tracking.A1
