module

public import RieszChaos.ProofsB.Cut.CutRepeatDuration

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace ENNReal

/-- The shell's speed factor cancels the inverse speed in visit duration. -/
theorem cut_repeat_visit_mass_conditional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : ℝ → E} (hX : Measurable (fun u => ‖X u‖))
    {L : ℝ → ℝ} {h r U K : ℝ} (hh : 0 ≤ h) (hr : 0 < r)
    (hU : 0 < U) (hK : 0 ≤ K) (e : E) (he : ‖e‖ ≤ 1)
    (hprogress : ∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, u ≤ v →
      U * (v - u) ≤ ⟪X v, e⟫_ℝ - ⟪X u, e⟫_ℝ)
    (hL : ∀ u ∈ Ioc 0 h,
      |L u| ≤ if ‖X u‖ ≤ r then K * U else 0) :
    ∫ u in (0 : ℝ)..h, |L u| ≤ 2 * K * r := by
  let S : Set ℝ := {u | u ∈ Icc 0 h ∧ ‖X u‖ ≤ r}
  let F : ℝ → ℝ := S.indicator (fun _ => K * U)
  have hS : MeasurableSet S := measurableSet_Icc.inter (measurableSet_le hX measurable_const)
  have hv : volume S ≤ ENNReal.ofReal (2 * r / U) :=
    cut_repeat_visit_volume hr.le hU e he hprogress
  have hfin : volume S ≠ ⊤ := (hv.trans_lt ENNReal.ofReal_lt_top).ne
  have hF : Integrable F :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin)
  have hM : ∀ᵐ u ∂volume.restrict (Ioc 0 h), |L u| ≤ F u := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    refine ae_of_all _ fun u hu => ?_
    by_cases hxu : ‖X u‖ ≤ r
    · have hs : u ∈ S := ⟨Ioc_subset_Icc_self hu, hxu⟩
      rw [show F u = K * U from indicator_of_mem hs _]
      simpa only [ite_eq_left hxu] using hL u hu
    · rw [show F u = 0 from indicator_of_notMem (fun hs : u ∈ S => hxu hs.2) _]
      simpa only [ite_eq_right hxu] using hL u hu
  rw [intervalIntegral.integral_of_le hh]
  calc
    _ ≤ ∫ u in Ioc 0 h, F u :=
      integral_mono_of_nonneg (ae_of_all _ fun u => abs_nonneg _) hF.integrableOn hM
    _ ≤ ∫ u, F u :=
      setIntegral_le_integral hF (ae_of_all _ fun u =>
        Set.indicator_nonneg (fun _ _ => mul_nonneg hK hU.le) u)
    _ = volume.real S * (K * U) := by
      unfold F
      rw [integral_indicator_const _ hS, smul_eq_mul]
    _ ≤ (2 * r / U) * (K * U) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK hU.le)
      rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r / U)]
      exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hv
    _ = _ := by field_simp

end RieszChaos.ProofsB
