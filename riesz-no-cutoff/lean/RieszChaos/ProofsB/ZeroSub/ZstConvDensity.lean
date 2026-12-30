module

public import RieszChaos.ProofsB.ZeroSub.ZstConv
public import RieszChaos.ProofsB.ZeroSub.ZstWeight

@[expose] public section

open Filter MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- A product of fourth-power spatial and velocity weights bounds every admissible translated kernel. -/
theorem zst_kernel_rows_decay (g : Phase → ℝ) (hg : Measurable g) {c : ℝ} (hc : 0 ≤ c)
    (hdom : ∀ z, g z ≤ c * ((1 + ‖z.1‖) ^ (-(4 : ℝ)) * (1 + ‖z.2‖) ^ (-(4 : ℝ)))) :
    ZstKernelRows (volume.withDensity (fun z => ENNReal.ofReal (g z))) := by
  intro β hβ
  let w (x : Pos) := (1 + ‖x‖) ^ (-(4:ℝ))
  have hw (x : Pos) : 0 ≤ w x := Real.rpow_nonneg (by positivity) _
  have hwm : Measurable w := (measurable_const.add measurable_norm).pow_const _
  let J := ∫⁻ u : Pos, ENNReal.ofReal (w u)
  let Q := ∫⁻ u : Pos, ENNReal.ofReal (pr_q β u)
  let M := ENNReal.ofReal c * (Q+J) * J
  have hJ : J < ∞ := pr_weight_lintegral_lt_top pr_ipow4_integrable hw
  have hQ : Q < ∞ := pr_weight_lintegral_lt_top (pr_q_integrable hβ) (pr_q_nonneg β)
  have hM : M < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hQ,hJ⟩)) hJ
  refine ⟨M.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro x
  let K (y : Pos) := ‖rieszKernel β (x-y)‖
  have hKm : Measurable K :=
    ((pr_rieszKernel_measurable β).comp (measurable_const.sub measurable_id)).norm
  have hK0 (y : Pos) : 0 ≤ K y := norm_nonneg _
  have hbound : (∫⁻ z : Phase, ENNReal.ofReal (K z.1) ∂(volume.withDensity (fun z : Phase => ENNReal.ofReal (g z)))) ≤ M := by
    have hfm := hg.ennreal_ofReal
    change (∫⁻ z : Phase, ENNReal.ofReal (K z.1)
      ∂volume.withDensity (fun z => ENNReal.ofReal (g z))) ≤ _
    have hKm' : Measurable (fun z : Phase => ENNReal.ofReal (K z.1)) :=
      (hKm.comp measurable_fst).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm hKm']
    calc
      _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (K z.1 * (c * w z.1)) * ENNReal.ofReal (w z.2) := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal (g z) * ENNReal.ofReal (K z.1) ≤
          ENNReal.ofReal (K z.1 * (c * w z.1)) * ENNReal.ofReal (w z.2)
        rw [mul_comm (ENNReal.ofReal (g z)), ← ENNReal.ofReal_mul (hK0 z.1),
          ← ENNReal.ofReal_mul (mul_nonneg (hK0 z.1) (mul_nonneg hc (hw z.1)))]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ K z.1 * (c * (w z.1 * w z.2)) := mul_le_mul_of_nonneg_left (hdom z) (hK0 z.1)
          _ = _ := by ring
      _ = (∫⁻ y : Pos, ENNReal.ofReal (K y * (c * w y))) * J := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul ((hKm.mul (measurable_const.mul hwm)).ennreal_ofReal.aemeasurable)
          hwm.ennreal_ofReal.aemeasurable
      _ ≤ M := by
        refine mul_le_mul_of_nonneg_right ?_ (zero_le : 0 ≤ J)
        simp_rw [ENNReal.ofReal_mul (hK0 _)]
        exact pr_row_yintegral hβ hc x
  have hKi : Integrable (fun z : Phase => K z.1) ((volume.withDensity (fun z : Phase => ENNReal.ofReal (g z)))) :=
    ⟨(hKm.comp measurable_fst).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z : Phase => hK0 z.1)).mpr
        (hbound.trans_lt hM)⟩
  have hre (z : Phase) : K z.1 = ‖rieszKernel β (z.1 - x)‖ :=
    be_K_norm_comm β x z.1
  simp_rw [← hre]
  refine ⟨hKi, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hKi
    (Eventually.of_forall fun z : Phase => hK0 z.1)
  rw [← heq] at hbound
  exact (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp hbound

#print axioms zst_kernel_rows_decay

end RieszChaos.ProofsB
