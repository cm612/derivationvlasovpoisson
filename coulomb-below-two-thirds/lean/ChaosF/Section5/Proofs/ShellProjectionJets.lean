module
public import ChaosF.Section5.Proofs.SpatialIntegralC3
public import ChaosF.Section5.Proofs.DensityIntegralJets
public import ChaosF.Section7.Proofs.CurProjectionKernel
public import ChaosF.Section5.Proofs.PieceKernelMass

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter CoulombCutoff RepulsiveChaos

/-- A shell-force projection gains its spatial mass at every derivative
through order three: all derivatives are moved to the spatial density,
not the singularly scaled kernel. -/
theorem shellProjection_jets {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (t : ℝ) (ht : t∈Icc (-pad/2) (T+pad/2))
    (K : Pos → Pos) (hKm : Measurable K) (R B : ℝ) (hR : 0≤R) (hB : 0≤B)
    (hK : ∀ y,‖K y‖≤B) (hSupp : ∀ y,R<‖y‖ → K y=0) :
    let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
    ContDiff ℝ 3 (forceMean K f t) ∧ ∀ n≤3,∀ x,
      ‖iteratedFDeriv ℝ n (forceMean K f t) x‖ ≤ D*B*sp_C0*R^3 := by
  let ρ := spatialDensity f t
  let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
  have hD : 0≤D := mul_nonneg hf.C_pos.le (integral_nonneg fun _=>(Real.exp_pos _).le)
  obtain ⟨hρ,hρD,h0,h1,h2,h3⟩ := clampedDensity_jets hf
  have he : clampedDensity T pad f t = ρ := by unfold clampedDensity ρ; rw [fieldClamp_eq ht]
  have hc : ContDiff ℝ 3 ρ := by
    rw [← he,show (3:WithTop ℕ∞)=2+1 by norm_num,contDiff_succ_iff_fderiv]
    exact ⟨hρ.first.diff t,by simp,hρD.contDiff t⟩
  have hb (n : ℕ) (hn : n≤3) (x : Pos) : ‖iteratedFDeriv ℝ n ρ x‖ ≤ D := by
    have hx : Real.exp (-(c*‖x‖))≤1 := Real.exp_le_one_iff.mpr (by nlinarith [hf.c_pos,norm_nonneg x])
    have hbd : ‖iteratedFDeriv ℝ n ρ x‖ ≤ D*Real.exp (-(c*‖x‖)) := by
      rw [← he]
      interval_cases n
      · rw [norm_iteratedFDeriv_zero]; exact h0 t x
      · rw [norm_iteratedFDeriv_one]; exact h1 t x
      · rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]; exact h2 t x
      · rw [← norm_iteratedFDeriv_fderiv (n:=2),← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]; exact h3 t x
    exact hbd.trans (mul_le_of_le_one_right hD hx)
  let S := Metric.closedBall (0:Pos) R
  let μ : Measure Pos := volume.restrict S
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let F := fun y x=>ρ (x-y) • K y
  have hm (x : Pos) : Measurable (fun y=>F y x) :=
    ((hc.continuous.comp (continuous_const.sub continuous_id)).measurable).smul hKm
  have hFc (y : Pos) : ContDiff ℝ 3 (F y) :=
    (hc.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
  have hFb (y : Pos) (n : ℕ) (hn : n≤3) (x : Pos) : ‖iteratedFDeriv ℝ n (F y) x‖≤D*B := by
    let L : ℝ →L[ℝ] Pos := (ContinuousLinearMap.lsmul ℝ ℝ).flip (K y)
    have hL : ‖L‖≤B := L.opNorm_le_bound hB fun a=>by
      change ‖a • K y‖≤B*‖a‖
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hK y) (norm_nonneg _)
    have hρc : ContDiff ℝ 3 (fun x=>ρ (x-y)) := hc.comp (contDiff_id.sub contDiff_const)
    have hbound : ‖iteratedFDeriv ℝ n (fun x=>ρ (x-y)) x‖≤D := by
      rw [show (fun x=>ρ (x-y))=(fun x=>ρ (x+(-y))) from by simp only [sub_eq_add_neg]]
      rw [iteratedFDeriv_comp_add_right]
      exact hb n hn _
    change ‖iteratedFDeriv ℝ n (L ∘ (fun x=>ρ (x-y))) x‖≤_
    exact (L.norm_iteratedFDeriv_comp_left hρc.contDiffAt (by exact_mod_cast hn)).trans
      ((mul_le_mul hL hbound (norm_nonneg _) hB).trans_eq (mul_comm _ _))
  obtain ⟨hG,hGb⟩ := integral_spatial_C3 μ F hm hFc (D*B) hFb
  have htp : t∈paddedWindow T pad := ⟨by linarith [ht.1,hf.pad_pos],by linarith [ht.2,hf.pad_pos]⟩
  have hEq : forceMean K f t = fun x=>∫ y,F y x ∂μ := by
    funext x
    rw [cur_forceMean_shifted hf.toRepulsive htp K hKm B hK]
    change (∫ y,F y x) = ∫ y in S,F y x
    rw [← integral_indicator measurableSet_closedBall]
    congr 1
    funext y
    by_cases hy : y∈S
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have h := hSupp y (by simpa [S,Metric.mem_closedBall,dist_zero_right,not_le] using hy)
      simp [F,h]
  rw [hEq]
  refine ⟨hG,?_⟩
  intro n hn x
  refine (hGb n hn x).trans ?_
  have hM : Integrable (fun _ : Pos=>D*B) μ := integrable_const _
  have hMe : AEStronglyMeasurable (fun y=>‖iteratedFDeriv ℝ n (F y) x‖) μ := by
    -- Measurability follows by successive spatial differentiation.
    have hm1 (x : Pos) := measurable_spatial_fderiv F hm (fun a=>(hFc a).differentiable (by norm_num)) x
    have hc1 (a : Pos) : ContDiff ℝ 2 (fderiv ℝ (F a)) := (hFc a).fderiv_right (by norm_num)
    have hm2 (x : Pos) := measurable_spatial_fderiv (fun a=>fderiv ℝ (F a)) hm1 (fun a=>(hc1 a).differentiable (by norm_num)) x
    have hc2 (a : Pos) : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (F a))) := (hc1 a).fderiv_right (by norm_num)
    have hm3 (x : Pos) := measurable_spatial_fderiv (fun a=>fderiv ℝ (fderiv ℝ (F a))) hm2 (fun a=>(hc2 a).differentiable (by norm_num)) x
    interval_cases n
    · simp only [norm_iteratedFDeriv_zero]; exact (hm x).norm.aestronglyMeasurable
    · simp only [norm_iteratedFDeriv_one]; exact (hm1 x).norm.aestronglyMeasurable
    · simp only [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]; exact (hm2 x).norm.aestronglyMeasurable
    · simp only [← norm_iteratedFDeriv_fderiv (n:=2),← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]; exact (hm3 x).norm.aestronglyMeasurable
  have hInt : Integrable (fun y=>‖iteratedFDeriv ℝ n (F y) x‖) μ :=
    hM.mono' hMe (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hFb y n hn x)
  refine (integral_mono hInt hM (fun y=>hFb y n hn x)).trans_eq ?_
  rw [integral_const,smul_eq_mul,Measure.real_def,show μ univ = volume S by simp [μ],vp_vol_ball _ _ hR]
  rw [ENNReal.toReal_ofReal (by positivity [sp_C0_nonneg])]
  ring

end ChaosF.Proofs
