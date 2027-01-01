module

public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.H3.H3InitialZero
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import VPFPChaos.Tracking.Interface.H4

/-!
# H4 weight integrability and bounds for `g_j = ‖ |G|^j ‖_{L^{q'}(w)}`

The single-particle weight `w(x,v) = ⟨x⟩^{-m} e^{-λ_* |v|²}` is integrable on phase
space for `m > 3` and `λ_* > 0`.  Consequently, if `|G| ≤ M` pointwise, then
`trkH4_gj m q j λ_* G ≤ M^j * (∫ w)^{1/q'}` with `q' = q/(q - 1)`.
This discharges the coefficient bounds needed by the H4 comparison from a pointwise
backward-gradient bound and the weight integral.

Main declarations: `trkH4_weight_integrable`, `trkH4_weight_integral_nonneg`,
`trkH4_weight_integral_le`, `trkH4_gj_le_of_pointwise`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The single-particle weight is integrable on phase space for `m > 3`, `λ_* > 0`. -/
theorem trkH4_weight_integrable {m lamStar : ℝ} (hm : 3 < m) (hlam : 0 < lamStar) :
    Integrable (trkH4_w m lamStar) (volume : Measure Phase) := by
  have hx : Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
      (volume : Measure Pos) := H3.trkH3_init0_integrable_jap hm
  have hκ : 0 < lamStar / 2 := half_pos hlam
  have hv0 : Integrable (fun v : Pos => Real.exp (-(2 * (lamStar / 2)) * ‖v‖ ^ 2))
      (volume : Measure Pos) := H3.trkH3_init0_integrable_gaussian hκ
  have hv : Integrable (fun v : Pos => Real.exp (-(lamStar * ‖v‖ ^ 2)))
      (volume : Measure Pos) := by
    convert hv0 using 1
    ext v
    congr 1
    ring
  have hprod := MeasureTheory.Integrable.mul_prod hx hv
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl]
  change Integrable (fun z : Pos × Pos =>
    (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lamStar * ‖z.2‖ ^ 2)))
    ((volume : Measure Pos).prod volume)
  exact hprod

/-- The single-particle weight has nonnegative integral. -/
lemma trkH4_weight_integral_nonneg (m lamStar : ℝ) :
    0 ≤ ∫ z : Phase, trkH4_w m lamStar z := by
  refine integral_nonneg fun z => ?_
  unfold trkH4_w
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

/-- The weight integral is bounded by the product of the spatial and velocity integrals. -/
theorem trkH4_weight_integral_le {m lamStar : ℝ} (hm : 3 < m) (hlam : 0 < lamStar) :
    ∫ z : Phase, trkH4_w m lamStar z ≤
      (∫ x : Pos, (1 + ‖x‖ ^ 2) ^ (-(m / 2))) *
        (∫ v : Pos, Real.exp (-(lamStar * ‖v‖ ^ 2))) := by
  have hx : Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
      (volume : Measure Pos) := H3.trkH3_init0_integrable_jap hm
  have hκ : 0 < lamStar / 2 := half_pos hlam
  have hv0 : Integrable (fun v : Pos => Real.exp (-(2 * (lamStar / 2)) * ‖v‖ ^ 2))
      (volume : Measure Pos) := H3.trkH3_init0_integrable_gaussian hκ
  have hv : Integrable (fun v : Pos => Real.exp (-(lamStar * ‖v‖ ^ 2)))
      (volume : Measure Pos) := by
    convert hv0 using 1
    ext v
    congr 1
    ring
  have hEq := MeasureTheory.integral_prod_mul
    (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
    (f := fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
    (g := fun v : Pos => Real.exp (-(lamStar * ‖v‖ ^ 2)))
  have hImg : ∫ z : Phase, trkH4_w m lamStar z =
      ∫ z : Pos × Pos, ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) *
        Real.exp (-(lamStar * ‖z.2‖ ^ 2))) := by
    rfl
  rw [hImg, show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl]
  change (∫ (z : Pos × Pos), (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) *
      Real.exp (-(lamStar * ‖z.2‖ ^ 2)) ∂((volume : Measure Pos).prod volume)) ≤ _
  exact le_of_eq (MeasureTheory.integral_prod_mul
    (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
    (f := fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
    (g := fun v : Pos => Real.exp (-(lamStar * ‖v‖ ^ 2))))

/-- If `|G| ≤ M` pointwise, then `trkH4_gj m q j λ_* G ≤ M^j * (∫ w)^{1/q'}`. -/
theorem trkH4_gj_le_of_pointwise
    {m lamStar M : ℝ} {q j : ℕ} {G : Phase → Pos}
    (hm : 3 < m) (hlam : 0 < lamStar) (hM : 0 ≤ M)
    (hq : 2 ≤ q) (hG : ∀ z : Phase, ‖G z‖ ≤ M) :
    trkH4_gj m q j lamStar (fun _ : ℝ => G) 0 ≤
      M ^ j * (∫ z : Phase, trkH4_w m lamStar z) ^
        (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ) := by
  let qpr : ℝ := (q : ℝ) / ((q : ℝ) - 1)
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqpr_pos : 0 < qpr := div_pos (by exact_mod_cast (by omega : 0 < q)) hq1
  have hqpr_nn : 0 ≤ qpr := hqpr_pos.le
  let p : ℝ := (j : ℝ) * qpr
  have hp_nn : 0 ≤ p := mul_nonneg (Nat.cast_nonneg j) hqpr_nn
  let w : Phase → ℝ := trkH4_w m lamStar
  have hw_int : Integrable w (volume : Measure Phase) := trkH4_weight_integrable hm hlam
  have hw_nn : ∀ z : Phase, 0 ≤ w z := by
    intro z
    unfold w trkH4_w
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hWint_nn : 0 ≤ ∫ z : Phase, w z := integral_nonneg hw_nn
  have hpoint : ∀ z : Phase, ‖G z‖ ^ p * w z ≤ M ^ p * w z := by
    intro z
    have h1 : ‖G z‖ ^ p ≤ M ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hG z) hp_nn
    exact mul_le_mul_of_nonneg_right h1 (hw_nn z)
  have hf_nn : ∀ z : Phase, 0 ≤ ‖G z‖ ^ p * w z := by
    intro z
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw_nn z)
  have hint_le : ∫ z : Phase, ‖G z‖ ^ p * w z ≤ M ^ p * ∫ z : Phase, w z := by
    have hmono := integral_mono_of_nonneg (f := fun z : Phase => ‖G z‖ ^ p * w z)
      (g := fun z : Phase => M ^ p * w z)
      (Filter.Eventually.of_forall hf_nn) (hw_int.const_mul (M ^ p))
      (Filter.Eventually.of_forall hpoint)
    calc ∫ z : Phase, ‖G z‖ ^ p * w z
        ≤ ∫ z : Phase, M ^ p * w z := hmono
      _ = M ^ p * ∫ z : Phase, w z := integral_const_mul _ _
  have hInt_nn : 0 ≤ ∫ z : Phase, ‖G z‖ ^ p * w z :=
    integral_nonneg hf_nn
  have hgj_eq : trkH4_gj m q j lamStar (fun _ : ℝ => G) 0 =
      (∫ z : Phase, ‖G z‖ ^ p * w z) ^ (1 / qpr : ℝ) := rfl
  rw [hgj_eq]
  have hpow_le := Real.rpow_le_rpow hInt_nn hint_le (by positivity : (0 : ℝ) ≤ 1 / qpr)
  have hrhs : (M ^ p * ∫ z : Phase, w z) ^ (1 / qpr : ℝ) =
      M ^ j * (∫ z : Phase, w z) ^ (1 / qpr : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hM p) hWint_nn]
    congr 1
    rw [← Real.rpow_mul hM]
    have hp : p * (1 / qpr : ℝ) = (j : ℝ) := by
      dsimp [p]
      field_simp [hqpr_pos.ne']
    rw [hp, Real.rpow_natCast]
  exact hpow_le.trans_eq hrhs

end VPFPChaos.Tracking.H4
