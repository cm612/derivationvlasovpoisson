module

public import RieszChaos.Proofs.SchurOperator

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- The force has a uniformly bounded (7/5) moment under the one-particle
law when the Riesz exponent is at most two. -/
theorem varSup_force_power {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hf : BaseProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Phase,
      Integrable (fun y => ‖rieszKernel α (position x - position y)‖ ^ (7/5:ℝ))
        (vlasovMeasure f s) ∧
      (∫ y, ‖rieszKernel α (position x - position y)‖ ^ (7/5:ℝ) ∂vlasovMeasure f s) ≤ C := by
  let β := α * (7/5)
  have hβ : IsRieszExponent β := ⟨by dsimp [β]; linarith [hα.one_lt], by dsimp [β]; linarith⟩
  have hp (u : Pos) : ‖rieszKernel α u‖ ^ (7/5:ℝ) = ‖rieszKernel β u‖ := by
    by_cases hu : u = 0
    · subst u
      rw [rieszKernel_zero, rieszKernel_zero, norm_zero, Real.zero_rpow (by norm_num)]
    · rw [norm_rieszKernel α hu, norm_rieszKernel β hu, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      dsimp [β]
      ring
  obtain ⟨C, hC, hdec⟩ := pr_decay_value hf.toC2
  let c : ℝ := C * 2^8
  have hc : 0 ≤ c := mul_nonneg hC (by positivity)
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
  intro s hs x
  simp_rw [hp]
  let K (y : Pos) := ‖rieszKernel β (position x-y)‖
  have hKm : Measurable K :=
    ((pr_rieszKernel_measurable β).comp (measurable_const.sub measurable_id)).norm
  have hK0 (y : Pos) : 0 ≤ K y := norm_nonneg _
  have hdom (z : Phase) : f s z ≤ c * (w z.1 * w z.2) := by
    calc
      _ ≤ ‖f s z‖ := Real.le_norm_self _
      _ ≤ C * japaneseBracket z ^ (-(8:ℝ)) := hdec s hs z
      _ ≤ C * (2^8 * (w z.1 * w z.2)) := mul_le_mul_of_nonneg_left (pr_jb_pow_bound z) hC
      _ = _ := by dsimp [c]; ring
  have hbound : (∫⁻ z : Phase, ENNReal.ofReal (K z.1) ∂vlasovMeasure f s) ≤ M := by
    have hfm := pr_density_measurable hf.toC2 hs
    change (∫⁻ z : Phase, ENNReal.ofReal (K z.1)
      ∂volume.withDensity (fun z => ENNReal.ofReal (f s z))) ≤ _
    have hKm' : Measurable (fun z : Phase => ENNReal.ofReal (K z.1)) :=
      (hKm.comp measurable_fst).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm hKm']
    calc
      _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (K z.1 * (c * w z.1)) * ENNReal.ofReal (w z.2) := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal (f s z) * ENNReal.ofReal (K z.1) ≤
          ENNReal.ofReal (K z.1 * (c * w z.1)) * ENNReal.ofReal (w z.2)
        rw [mul_comm (ENNReal.ofReal (f s z)), ← ENNReal.ofReal_mul (hK0 z.1),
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
        exact pr_row_yintegral hβ hc (position x)
  have hKi : Integrable (fun z : Phase => K z.1) (vlasovMeasure f s) :=
    ⟨(hKm.comp measurable_fst).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z : Phase => hK0 z.1)).mpr
        (hbound.trans_lt hM)⟩
  refine ⟨hKi, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hKi
    (Eventually.of_forall fun z : Phase => hK0 z.1)
  rw [← heq] at hbound
  exact (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp hbound

end RieszChaos.ProofsB
