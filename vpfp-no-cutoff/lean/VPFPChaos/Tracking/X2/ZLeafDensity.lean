module

public import VPFPChaos.Tracking.X2.KernelMajorant
public import VPFPChaos.Tracking.X2.ZLeaf

/-!
# X2 Z_* support: leaf integral bound with the initial density
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Algebraic identity relating the close-pair radius and the particle scale. -/
lemma trkX2_NR_rpow_eq {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ)
      = c ^ (3 / 2 : ℝ) * ((N : ℝ) ^ 2)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold trkX2_R trkX2_ell
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hNpos.le _)]
  have hell : ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_mul hNpos.le]
    congr 1
    norm_num
  rw [hell]
  have hpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ))
      = ((N : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_add hNpos, show -(3 / 2 : ℝ) + -(1 / 2 : ℝ) = -2 by norm_num]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le]
    norm_num [Real.rpow_natCast]
  calc (N : ℝ) ^ (-(3 / 2 : ℝ)) * (c ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)))
      = c ^ (3 / 2 : ℝ) *
          ((N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    _ = c ^ (3 / 2 : ℝ) * ((N : ℝ) ^ 2)⁻¹ := by rw [hpow]

/-- Cast the inverse square of the particle count to `ENNReal.ofReal`. -/
lemma trkX2_ofReal_Npow_inv {N : ℕ} (hN : 0 < N) :
    ((N : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : ((N : ℝ≥0∞) ^ 2) = ENNReal.ofReal ((N : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow hNpos.le 2, ENNReal.ofReal_natCast]
  rw [hpow, ENNReal.ofReal_inv_of_pos (by positivity)]

/-- Bound one leaf expectation of the close-pair majorant under the initial density. -/
lemma trkX2_leaf_integral_bound {fIn : Phase → ℝ} {C0 m κ c : ℝ} {N : ℕ}
    (hc : 0 < c) (hN : 2 ≤ N)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    (y : Pos) :
    ∫⁻ z : Phase, trkX2_wpos c N z.1 y ∂(initialMeasure fIn)
      ≤ ENNReal.ofReal (216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ)) *
          ((N : ℝ≥0∞) ^ 2)⁻¹ := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hR : 0 < trkX2_R c N := by
    unfold trkX2_R trkX2_ell
    exact mul_pos hc (Real.rpow_pos_of_pos hNpos _)
  have hwmeas : Measurable fun z : Phase => trkX2_wpos c N z.1 y :=
    (trkX2_measurable_wpos_left c N y).comp measurable_fst
  have hfm' : Measurable fun z : Phase => ENNReal.ofReal (fIn z) :=
    ENNReal.measurable_ofReal.comp hfm
  have h1 : ∫⁻ z : Phase, trkX2_wpos c N z.1 y ∂(initialMeasure fIn)
      = ∫⁻ z : Phase, ENNReal.ofReal (fIn z) * trkX2_wpos c N z.1 y ∂volume := by
    unfold initialMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm' hwmeas]
    rfl
  have hdens : ∀ z : Phase, ENNReal.ofReal (fIn z) ≤
      ENNReal.ofReal C0 * ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2))) := by
    intro z
    have hle := hbound z
    have hpoly : (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) ≤ 1 :=
      trkX2_poly_le_one m (by linarith) z.1
    have hexp_pos : 0 ≤ Real.exp (-(κ * ‖z.2‖ ^ 2)) := (Real.exp_pos _).le
    have hle' : fIn z ≤ C0 * Real.exp (-(κ * ‖z.2‖ ^ 2)) := by
      calc fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) *
            Real.exp (-(κ * ‖z.2‖ ^ 2)) := hle
        _ ≤ C0 * 1 * Real.exp (-(κ * ‖z.2‖ ^ 2)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpoly hC0.le) hexp_pos
        _ = C0 * Real.exp (-(κ * ‖z.2‖ ^ 2)) := by ring
    calc ENNReal.ofReal (fIn z)
        ≤ ENNReal.ofReal (C0 * Real.exp (-(κ * ‖z.2‖ ^ 2))) :=
          ENNReal.ofReal_le_ofReal hle'
      _ = ENNReal.ofReal C0 * ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2))) :=
          ENNReal.ofReal_mul hC0.le
  have hint_le : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) * trkX2_wpos c N z.1 y ∂volume
      ≤ ∫⁻ z : Phase,
          (ENNReal.ofReal C0 * ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2)))) *
            trkX2_wpos c N z.1 y ∂volume := by
    apply lintegral_mono
    intro z
    exact mul_le_mul_of_nonneg_right (hdens z)
      (by positivity : (0 : ℝ≥0∞) ≤ trkX2_wpos c N z.1 y)
  have hposmeas : Measurable fun x : Pos => trkX2_wpos c N x y :=
    trkX2_measurable_wpos_left c N y
  have hexpmeas : Measurable fun v : Pos => ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))) := by
    have hcont : Continuous fun v : Pos => Real.exp (-(κ * ‖v‖ ^ 2)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hprod : ∫⁻ z : Phase,
        (ENNReal.ofReal C0 * ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2)))) *
          trkX2_wpos c N z.1 y ∂volume
      = ENNReal.ofReal C0 *
          ((∫⁻ x : Pos, trkX2_wpos c N x y ∂volume) *
            ENNReal.ofReal (trkX2_velInt κ)) := by
    have hEq : (fun z : Phase =>
          (ENNReal.ofReal C0 * ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2)))) *
            trkX2_wpos c N z.1 y)
        = fun z : Phase => ENNReal.ofReal C0 *
            (trkX2_wpos c N z.1 y * ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2)))) := by
      funext z
      ring
    rw [hEq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [Measure.volume_eq_prod,
      lintegral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
        (f := fun x : Pos => trkX2_wpos c N x y)
        (g := fun v : Pos => ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))))
        hposmeas.aemeasurable hexpmeas.aemeasurable]
    rw [trkX2_velInt_eq_lintegral κ hκ]
  have hleaf := trkX2_pos_wpos_integral_le (c := c) hc hN y
  have hvel_nonneg : 0 ≤ trkX2_velInt κ := trkX2_velInt_nonneg κ
  have hstep : ∫⁻ z : Phase,
        (ENNReal.ofReal C0 * ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2)))) *
          trkX2_wpos c N z.1 y ∂volume
      ≤ ENNReal.ofReal C0 *
          (ENNReal.ofReal (216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ)) *
            ENNReal.ofReal (trkX2_velInt κ)) := by
    rw [hprod]
    gcongr
  have hNR := trkX2_NR_rpow_eq (c := c) hc hN0
  have hpowinv := trkX2_ofReal_Npow_inv hN0
  have hof : ENNReal.ofReal C0 *
        (ENNReal.ofReal (216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ)) *
          ENNReal.ofReal (trkX2_velInt κ))
      = ENNReal.ofReal (C0 * (216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ)) *
          trkX2_velInt κ) := by
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc ∫⁻ z : Phase, trkX2_wpos c N z.1 y ∂(initialMeasure fIn)
      = ∫⁻ z : Phase, ENNReal.ofReal (fIn z) * trkX2_wpos c N z.1 y ∂volume := h1
    _ ≤ ∫⁻ z : Phase,
          (ENNReal.ofReal C0 * ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2)))) *
            trkX2_wpos c N z.1 y ∂volume := hint_le
    _ ≤ ENNReal.ofReal C0 *
          (ENNReal.ofReal (216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ)) *
            ENNReal.ofReal (trkX2_velInt κ)) := hstep
    _ = ENNReal.ofReal (C0 * (216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          (trkX2_R c N) ^ (3 / 2 : ℝ)) * trkX2_velInt κ) := hof
    _ ≤ ENNReal.ofReal (216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ)) *
          ((N : ℝ≥0∞) ^ 2)⁻¹ := by
        rw [hpowinv, ← ENNReal.ofReal_mul (by positivity :
          0 ≤ 216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ))]
        apply ENNReal.ofReal_le_ofReal
        rw [show C0 * (216 * (N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ)) *
              trkX2_velInt κ
            = C0 * 216 * trkX2_velInt κ *
                ((N : ℝ) ^ (-(3 / 2 : ℝ)) * (trkX2_R c N) ^ (3 / 2 : ℝ)) by ring,
          hNR]
        apply le_of_eq
        ring

end VPFPChaos.Tracking.X2
