module
public import ChaosF.Gen.DensBasicF
public import ChaosF.Gen.KernelOuter
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.GuardKernel
public import RepulsiveChaos.Likelihood.Outer.NearForce

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set CoulombCutoff RepulsiveChaos ChaosF.S6
open scoped ENNReal

theorem coarseKR_le_coulomb {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos} (h : IsTrunc Bs R KR) (hR : 0 < R) (x : Pos) :
    ‖KR x‖ ≤ max 0 (Bs 0)*‖coulombKernel 1 x‖ := by
  by_cases hx : x=0
  · obtain ⟨g,hg⟩ := h.radial
    subst x
    rw [hg,smul_zero,norm_zero]
    positivity
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_coulombKernel_eq,abs_one,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
    have hh : 1/(R+‖x‖)^2 ≤ 1/‖x‖^2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ hpos.le (by linarith) 2)
    refine (guard_KR_norm h hR x).trans ?_
    rw [div_eq_mul_inv,←one_div,←one_div]
    exact mul_le_mul_of_nonneg_left hh (le_max_left _ _)

/-- First absolute force mean under the reference law, uniform in the
centre and the truncation radius. -/
theorem coarseKR_abs {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos} (h : IsTrunc Bs R KR) (hR : 0 < R)
    {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    ∫ z, ‖KR (x-z.1)‖ ∂markLaw f t ≤
      max 0 (Bs 0)*(4*Real.pi*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))+1) := by
  let B := max 0 (Bs 0)
  let M := |C| *(∫ v : Pos, Real.exp (-(c*‖v‖)))
  let ρ := spatialDensity f t
  have hm : ∀ y, ‖ρ y‖ ≤ M := dns_rho_bound' hf.toDensData ht
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have hB : 0 ≤ B := le_max_left _ _
  have hρ0 (y : Pos) : 0 ≤ ρ y := integral_nonneg fun v => (hf.positive t ht (y,v)).le
  have hρi : Integrable ρ := dns_spatial_integrable hf.toDensData ht
  have hρmass : (∫ y, ρ y)=1 := by unfold ρ spatialDensity; rw [←integral_prod _ (hf.probability t ht).1]; exact (hf.probability t ht).2
  have hc : Measurable (fun y : Pos => ‖KR (x-y)‖) := (h.smooth.continuous.measurable.comp (measurable_const.sub measurable_id)).norm
  have hb (y : Pos) : ‖‖KR (x-y)‖‖ ≤ B/R^2 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (guard_KR_norm h hR _).trans (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hR.le (by linarith [norm_nonneg (x-y)]) _))
  rw [gen_outer_mark_spatial hf.toDensData ht _ hc hb]
  let g : Pos → ℝ := fun y => ‖coulombKernel 1 (x-y)‖*(Metric.ball x 1).indicator 1 y
  have hg := aux_near_int 1 one_pos x
  have hpt (y : Pos) : ρ y*‖KR (x-y)‖ ≤ B*(M*g y+ρ y) := by
    have h1 := aux_pointwise 1 (ρ:=ρ) (fun y => by simpa [Real.norm_eq_abs] using hm y) (r:=1) one_pos x y
    rw [norm_smul,Real.norm_of_nonneg (hρ0 y)] at h1
    calc
      _ ≤ ρ y*(B*‖coulombKernel 1 (x-y)‖) := mul_le_mul_of_nonneg_left (coarseKR_le_coulomb h hR _) (hρ0 y)
      _ = B*(ρ y*‖coulombKernel 1 (x-y)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [g,abs_of_nonneg (hρ0 y)] using h1) hB
  calc
    _ ≤ ∫ y, B*(M*g y+ρ y) := integral_mono_of_nonneg
      (ae_of_all _ fun y => mul_nonneg (hρ0 y) (norm_nonneg _)) (((hg.const_mul M).add hρi).const_mul B) (ae_of_all _ hpt)
    _ = _ := by rw [integral_const_mul,integral_add (hg.const_mul M) hρi,integral_const_mul,hρmass,aux_near_integral 1 one_pos x]; change B*(M*(4*Real.pi*|(1:ℝ)| * 1)+1)=B*(4*Real.pi*M+1); simp only [abs_one,mul_one]; ring

theorem coarseKR_spatial {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos} (h : IsTrunc Bs R KR) (hR : 0 < R)
    {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    forceMean KR f t x = ∫ y, spatialDensity f t y • KR (x-y) := by
  have hK := h.smooth.continuous.measurable
  have hB : ∀ y, ‖KR y‖ ≤ max 0 (Bs 0)/R^2 := fun y =>
    (guard_KR_norm h hR y).trans (div_le_div_of_nonneg_left (le_max_left _ _) (by positivity) (pow_le_pow_left₀ hR.le (by linarith [norm_nonneg y]) _))
  have hint : Integrable (fun z : Phase => f t z • KR (x-z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' ((dns_phase_probability_integrable hf.toDensData ht).norm.mul_const (max 0 (Bs 0)/R^2)) ?_ ?_
    · exact ((dns_reference_slice_smooth hf.toDensData ht).continuous.aestronglyMeasurable).smul (hK.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
    · exact ae_of_all _ fun z => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  unfold forceMean
  rw [dns_mark_integral_eq_vec hf.toDensData ht]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  congr 1
  funext y
  exact integral_smul_const (fun v => f t (y,v)) (KR (x-y))

/-- Absolute O(R) comparison of the cutoff mean to the Coulomb field;
oddness would yield a stronger bound, which is not needed here. -/
theorem coarseKR_bias {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos} (h : IsTrunc Bs R KR) (hR : 0 < R)
    {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    ‖forceMean KR f t x - RepulsiveChaos.E f t x‖ ≤
      (max 0 (Bs 0)+1)*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))*4*Real.pi*R := by
  let B := max 0 (Bs 0)
  let M := |C| *(∫ v : Pos, Real.exp (-(c*‖v‖)))
  let ρ := spatialDensity f t
  have hm : ∀ y, ‖ρ y‖ ≤ M := dns_rho_bound' hf.toDensData ht
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have hB : 0 ≤ B := le_max_left _ _
  have hρ0 (y : Pos) : 0 ≤ ρ y := integral_nonneg fun v => (hf.positive t ht (y,v)).le
  have hρi : Integrable ρ := dns_spatial_integrable hf.toDensData ht
  have hKRi : Integrable (fun y => ρ y • KR (x-y)) := by
    refine (hρi.norm.mul_const (B/R^2)).mono' ((dns_rho_measurable hf.toDensData ht).smul (h.smooth.continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((guard_KR_norm h hR _).trans (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hR.le (by linarith [norm_nonneg (x-y)]) 2))) (norm_nonneg _)
  let g : Pos → ℝ := fun y => ‖coulombKernel 1 (x-y)‖*(Metric.ball x 1).indicator 1 y
  have hKi : Integrable (fun y => ρ y • coulombKernel 1 (x-y)) := by
    have hg := aux_near_int 1 one_pos x
    refine ((hg.const_mul M).add hρi.norm).mono' ((dns_rho_measurable hf.toDensData ht).smul (coul_measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      simpa [g,Real.norm_eq_abs] using aux_pointwise 1 (ρ:=ρ) (fun y => by simpa [Real.norm_eq_abs] using hm y) (r:=1) one_pos x y
  rw [coarseKR_spatial h hR hf ht,RepulsiveChaos.E,selfField,←integral_sub hKRi hKi]
  let G : Pos → ℝ := fun y => ‖coulombKernel 1 (x-y)‖*(Metric.ball x R).indicator 1 y
  have hGi := aux_near_int 1 hR x
  have hpt (y : Pos) : ‖ρ y • KR (x-y)-ρ y • coulombKernel 1 (x-y)‖ ≤ (B+1)*M*G y := by
    rw [←smul_sub,norm_smul]
    by_cases hy : ‖x-y‖ < R
    · have hyB : y ∈ Metric.ball x R := by rw [Metric.mem_ball,dist_comm,dist_eq_norm]; exact hy
      have hK := coarseKR_le_coulomb h hR (x-y)
      have hh : ‖KR (x-y)-coulombKernel 1 (x-y)‖ ≤ (B+1)*‖coulombKernel 1 (x-y)‖ := (norm_sub_le _ _).trans (by linarith)
      calc
        _ ≤ M*((B+1)*‖coulombKernel 1 (x-y)‖) := mul_le_mul (hm y) hh (norm_nonneg _) hM
        _ = _ := by simp [G,indicator_of_mem hyB]; ring
    · rw [h.outside _ (le_of_not_gt hy),sub_self,norm_zero,mul_zero]
      have hy' : y ∉ Metric.ball x R := by rw [Metric.mem_ball,dist_comm,dist_eq_norm]; exact hy
      simp [G,indicator_of_notMem hy']
  calc
    _ ≤ ∫ y, (B+1)*M*G y := norm_integral_le_of_norm_le (hGi.const_mul _) (ae_of_all _ hpt)
    _ = _ := by rw [integral_const_mul,aux_near_integral 1 hR x]; simp [B,M] <;> ring
end ChaosF.Proofs
