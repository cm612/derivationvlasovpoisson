module

public import RieszChaos.ProofsB.SoftReverse.SdtFub

/-! # Product kernel bound `∫_{I₁×I₂} c (d+|u-v|)^{-α} ≤ |I₁| 2c ∫_0^1 (d+w)^{-α}` (prefix `sdt_`) -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
open RieszChaos

namespace RieszChaos.ProofsB

/-- The inner integral over `v ∈ I₂ ⊆ [0,1]` of the kernel, for `u ∈ [0,1]`. -/
lemma sdt_inner_kernel {d α c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {a2 b2 : ℝ} (ha2 : 0 ≤ a2) (hb2 : b2 ≤ 1) (_hα : 0 ≤ α) :
    ∫ v in Ioc a2 b2, c * (d + |u - v|) ^ (-α) ≤ 2 * c * ∫ w in (0:ℝ)..1, (d + w) ^ (-α) := by
  rw [integral_const_mul]
  have hsub : Ioc a2 b2 ⊆ Ioc 0 1 := Ioc_subset_Ioc ha2 hb2
  have hg : Continuous (fun v : ℝ => (d + |u - v|) ^ (-α)) := by
    apply Continuous.rpow_const (by fun_prop)
    intro v
    left
    have : 0 < d + |u - v| := by linarith [abs_nonneg (u - v)]
    exact this.ne'
  have hmono : ∫ v in Ioc a2 b2, (d + |u - v|) ^ (-α) ≤ ∫ v in Ioc (0:ℝ) 1, (d + |u - v|) ^ (-α) := by
    apply setIntegral_mono_set
    · exact (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · exact (ae_restrict_mem measurableSet_Ioc).mono
        (fun v _ => Real.rpow_nonneg (by linarith [abs_nonneg (u - v)]) _)
    · exact ae_of_all _ (fun v hv => hsub hv)
  have hk2 : ∫ v in Ioc (0:ℝ) 1, (d + |u - v|) ^ (-α) ≤ 2 * ∫ w in (0:ℝ)..1, (d + w) ^ (-α) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact sdt_kin d α hd hu0 hu1
  calc c * ∫ v in Ioc a2 b2, (d + |u - v|) ^ (-α)
      ≤ c * (2 * ∫ w in (0:ℝ)..1, (d + w) ^ (-α)) := mul_le_mul_of_nonneg_left (hmono.trans hk2) hc
    _ = 2 * c * ∫ w in (0:ℝ)..1, (d + w) ^ (-α) := by ring

/-- The product kernel integral over `I₁ × I₂ ⊆ [0,1]²`. -/
lemma sdt_kprod {d α c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) (hα : 0 ≤ α)
    {a1 b1 a2 b2 : ℝ} (ha1 : 0 ≤ a1) (hb1 : b1 ≤ 1) (h1 : a1 ≤ b1)
    (ha2 : 0 ≤ a2) (hb2 : b2 ≤ 1) (h2 : a2 ≤ b2) :
    ∫ p, c * (d + |p.1 - p.2|) ^ (-α)
        ∂((volume.restrict (Ioc a1 b1)).prod (volume.restrict (Ioc a2 b2))) ≤
      (b1 - a1) * (2 * c * ∫ w in (0:ℝ)..1, (d + w) ^ (-α)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a1 b1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc a2 b2)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  set P := (volume.restrict (Ioc a1 b1)).prod (volume.restrict (Ioc a2 b2)) with hPdef
  have hK : Continuous (fun p : ℝ × ℝ => c * (d + |p.1 - p.2|) ^ (-α)) := by
    apply Continuous.mul continuous_const
    apply Continuous.rpow_const (by fun_prop)
    intro p
    left
    have : 0 < d + |p.1 - p.2| := by linarith [abs_nonneg (p.1 - p.2)]
    exact this.ne'
  have hbd : ∀ p : ℝ × ℝ, ‖c * (d + |p.1 - p.2|) ^ (-α)‖ ≤ c * d ^ (-α) := by
    intro p
    have hpos : 0 < d + |p.1 - p.2| := by linarith [abs_nonneg (p.1 - p.2)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (Real.rpow_nonneg hpos.le _))]
    apply mul_le_mul_of_nonneg_left _ hc
    exact Real.rpow_le_rpow_of_nonpos hd (by linarith [abs_nonneg (p.1 - p.2)]) (neg_nonpos.mpr hα)
  have hint : Integrable (fun p : ℝ × ℝ => c * (d + |p.1 - p.2|) ^ (-α)) P :=
    Integrable.mono' (integrable_const (c * d ^ (-α))) hK.aestronglyMeasurable
      (ae_of_all _ hbd)
  have hInt1 : Integrable (fun u : ℝ => ∫ v, c * (d + |u - v|) ^ (-α) ∂(volume.restrict (Ioc a2 b2)))
      (volume.restrict (Ioc a1 b1)) := hint.integral_prod_left
  set B := 2 * c * ∫ w in (0:ℝ)..1, (d + w) ^ (-α) with hB
  rw [integral_prod _ hint]
  calc ∫ u, ∫ v, c * (d + |u - v|) ^ (-α) ∂(volume.restrict (Ioc a2 b2)) ∂(volume.restrict (Ioc a1 b1))
      ≤ ∫ _u, B ∂(volume.restrict (Ioc a1 b1)) := by
        apply integral_mono_ae hInt1 (integrable_const B)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact sdt_inner_kernel hd hc (ha1.trans hu.1.le) (le_trans hu.2 hb1) ha2 hb2 hα
    _ = (b1 - a1) * B := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]

end RieszChaos.ProofsB
