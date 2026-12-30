module

public import RieszChaos.ProofsB.ShlL2Kernel
public import RieszChaos.ProofsB.VarSup.EncounterVolume
public import RieszChaos.Proofs.RegKernel2
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped Topology

private theorem varSup_grad_convolution {K : Pos → Pos} {ρ : Pos → ℝ}
    (hd : Differentiable ℝ K) (hρ : Integrable ρ)
    {B A : ℝ} (hb : ∀ v, ‖K v‖ ≤ B) (ha : ∀ v, ‖fderiv ℝ K v‖ ≤ A) (x : Pos) :
    HasFDerivAt (fun x => ∫ y, ρ y • K (x - y))
      (∫ y, ρ y • fderiv ℝ K (x - y)) x := by
  have hm (z : Pos) : AEStronglyMeasurable (fun y => ρ y • K (z - y)) volume :=
    hρ.aestronglyMeasurable.smul
      (hd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun z y => ρ y • K (z - y)) (F' := fun z y => ρ y • fderiv ℝ K (z - y))
    (s := univ) (bound := fun y => A * ‖ρ y‖) univ_mem
    (Eventually.of_forall hm) ?_ ?_ ?_ (hρ.norm.const_mul A) ?_
  · exact (hρ.norm.mul_const B).mono' (hm x) (ae_of_all _ fun y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  · exact hρ.aestronglyMeasurable.smul
      ((measurable_fderiv (𝕜 := ℝ) (f := K)).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun y z _ => by
      rw [norm_smul, mul_comm A]
      exact mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)
  · refine ae_of_all _ fun y z _ => ?_
    have hf := (hd (z - y)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
    rw [ContinuousLinearMap.comp_id] at hf
    exact hf.const_smul (ρ y)

/-- The compact support of the shell derivative gives a gain of three powers
of the radius after convolution with the bounded spatial density. -/
theorem varSup_grad_field {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hK : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      Differentiable ℝ (shellRieszKernel α χ r) ∧
      ∀ x : Pos, ‖fderiv ℝ (shellRieszKernel α χ r) x‖ ≤
        C * r ^ (-1-α) * (if ‖x‖ ≤ 2*r then 1 else 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval T,
      Differentiable ℝ (shellRieszField α χ r f t) ∧
      ∀ x : Pos, ‖fderiv ℝ (shellRieszField α χ r f t) x‖ ≤ C * r ^ (2-α) := by
  obtain ⟨C, hC, hK⟩ := hK
  obtain ⟨B, hB, hρ⟩ := exists_spatialDensity_bound hf.toC2
  refine ⟨B * C * 8 * varSupW, by positivity [varSupW_pos], ?_⟩
  intro r hr t ht
  let ρ := spatialDensity f t
  let K := shellRieszKernel α χ r
  let A := C * r ^ (-1 - α)
  have hA : 0 ≤ A := by positivity
  have hb (v : Pos) : ‖K v‖ ≤ 2 ^ α * r ^ (-α) := by
    have hk := shl_shell_kernel_le (by linarith [hα.one_lt] : 0 < α) hχ hr v
    by_cases hv : ‖v‖ ≤ 2 * r
    · simpa only [ite_eq_left hv, mul_one] using hk
    · rw [ite_eq_right hv] at hk
      exact hk.trans (by positivity)
  obtain ⟨hd, hdk⟩ := hK r hr
  have ha (v : Pos) : ‖fderiv ℝ K v‖ ≤ A := by
    have hv := hdk v
    by_cases hz : ‖v‖ ≤ 2 * r
    · simpa only [ite_eq_left hz, mul_one] using hv
    · rw [ite_eq_right hz, mul_zero] at hv
      exact hv.trans hA
  have hder (x : Pos) : HasFDerivAt (shellRieszField α χ r f t)
      (∫ y, ρ y • fderiv ℝ K (x - y)) x :=
    varSup_grad_convolution hd (pr_spatialDensity_integrable hf.toC2 ht) hb ha x
  refine ⟨fun x => (hder x).differentiableAt, fun x => ?_⟩
  rw [(hder x).fderiv]
  let S := Metric.closedBall x (2 * r)
  have hpt (y : Pos) : ‖ρ y • fderiv ℝ K (x - y)‖ ≤
      (B * A) * S.indicator (fun _ => (1 : ℝ)) y := by
    have heq : (if ‖x - y‖ ≤ 2 * r then (1 : ℝ) else 0) =
        S.indicator (fun _ => 1) y := by
      have hm : y ∈ S ↔ ‖x - y‖ ≤ 2 * r := by
        simp only [S, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev y x]
      by_cases hy : y ∈ S
      · rw [ite_eq_left (hm.mp hy), indicator_of_mem hy]
      · rw [ite_eq_right (fun h => hy (hm.mpr h)), indicator_of_notMem hy]
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hρ t ht y) (by simpa only [heq] using hdk (x - y))
      (norm_nonneg _) hB
  have hi : Integrable (fun y => (B * A) * S.indicator (fun _ => (1 : ℝ)) y) :=
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (measure_closedBall_lt_top.ne))).const_mul _
  calc
    _ ≤ ∫ y, (B * A) * S.indicator (fun _ => (1 : ℝ)) y :=
      norm_integral_le_of_norm_le hi (ae_of_all _ hpt)
    _ = (B * A) * volume.real S := by
      rw [integral_const_mul, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
        smul_eq_mul, mul_one]
    _ = (B * A) * ((2 * r) ^ 3 * varSupW) := by
      rw [measureReal_def, varSup_volume_closedBall x (by positivity : 0 ≤ 2 * r),
        ENNReal.toReal_ofReal (by positivity [varSupW_pos])]
    _ = _ := by
      have he : (2 - α : ℝ) = 3 + (-1 - α) := by ring
      rw [he, Real.rpow_add hr, show r ^ (3 : ℝ) = r ^ (3 : ℕ) by norm_cast]
      unfold A
      ring

end RieszChaos.ProofsB
