module

public import RieszChaos.ProofsB.Mid.MidCenteredDerivativeRow

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Time-integrated sharp derivative row. The fixed-scale uniform
bound ensures Fubini/integrability only; the instantaneous actual
row bound is what produces L²B^d. -/
theorem mid_derivative_time_row {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (G : ℝ→X→(Pos→L[ℝ] Pos)) (w : ℝ→ℝ)
    (hG : Measurable (Function.uncurry G)) (hw : Measurable w)
    {L B d ν C M : ℝ} (hL : 0<L) (hB : 0<B) (hBL : B≤L) (hν : 0<ν) (hν1 : ν≤1)
    (hC : 0≤C) (hM : 0≤M)
    (hGb : ∀ u∈Ioc 0 L,∀ z,‖G u z‖≤M) (hwb : ∀ u∈Ioc 0 L,|w u|≤1)
    (hrow : ∀ u∈Ioc 0 L,∫ z,‖G u z‖ ∂μ≤C*(u*B^d+ν^2*B^(1+d))) :
    Integrable (fun z=>‖∫ u in (0:ℝ)..L,w u • G u z‖) μ ∧
    ∫ z,‖∫ u in (0:ℝ)..L,w u • G u z‖ ∂μ≤2*C*L^2*B^d := by
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let H (q : ℝ×X) := w q.1 • G q.1 q.2
  have hHm : Measurable H := (hw.comp measurable_fst).smul hG
  have hH : Integrable H (τ.prod μ) := by
    refine (integrable_const M).mono' hHm.aestronglyMeasurable ?_
    have ha : ∀ᵐ q ∂(τ.prod μ),q.1∈Ioc 0 L :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
    filter_upwards [ha] with q hq
    unfold H
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwb q.1 hq)).trans (hGb q.1 hq q.2)
  simp only [intervalIntegral.integral_of_le hL.le]
  have hnorm : Integrable (fun z=>∫ u,‖H (u,z)‖ ∂τ) μ := hH.norm.integral_prod_right
  have hInt : Integrable (fun z=>∫ u,H (u,z) ∂τ) μ := hH.integral_prod_right
  have hPoint (z : X) : ‖∫ u,H (u,z) ∂τ‖≤∫ u,‖H (u,z)‖ ∂τ := norm_integral_le_integral_norm _
  change Integrable (fun z=>‖∫ u,H (u,z) ∂τ‖) μ ∧ _
  refine ⟨hInt.norm,?_⟩
  change (∫ z,‖∫ u,H (u,z) ∂τ‖ ∂μ)≤_
  refine (integral_mono hInt.norm hnorm hPoint).trans ?_
  rw [←integral_prod_symm _ hH.norm,integral_prod _ hH.norm]
  have hsection (u : ℝ) (hu : u∈Ioc 0 L) : ∫ z,‖H (u,z)‖ ∂μ≤C*(u*B^d+ν^2*B^(1+d)) := by
    have hm : Measurable (fun z=>G u z) := hG.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun z=>‖G u z‖) μ := (integrable_const M).mono' hm.norm.aestronglyMeasurable
      (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact hGb u hu z)
    have h' : (fun z=>‖H (u,z)‖)=(fun z=>|w u| *‖G u z‖) := by funext z; unfold H; rw [norm_smul,Real.norm_eq_abs]
    rw [h',integral_const_mul]
    exact (mul_le_of_le_one_left (integral_nonneg fun _=>norm_nonneg _) (hwb u hu)).trans (hrow u hu)
  have hsmall (u : ℝ) (hu : u∈Ioc 0 L) : C*(u*B^d+ν^2*B^(1+d))≤2*C*L*B^d := by
    have hν2 : ν^2≤1 := by nlinarith
    have he : B^(1+d)=B*B^d := by rw [Real.rpow_add hB,Real.rpow_one]
    rw [he]
    have h1 := mul_le_mul_of_nonneg_right hu.2 (Real.rpow_nonneg hB.le d)
    have h2 : ν^2*(B*B^d)≤L*B^d :=
      (mul_le_of_le_one_left (by positivity) hν2).trans (mul_le_mul_of_nonneg_right hBL (Real.rpow_nonneg hB.le _))
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC).trans_eq (by ring)
  have HH := integral_mono_ae hH.norm.integral_prod_left (integrable_const (2*C*L*B^d)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hsection u hu).trans (hsmall u hu))
  rw [integral_const,smul_eq_mul] at HH
  have hv : τ.real univ=L := by
    rw [measureReal_def]
    change ((volume.restrict (Ioc 0 L)) univ).toReal=L
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    simp [ENNReal.toReal_ofReal hL.le]
  rw [hv] at HH
  exact HH.trans_eq (by ring)

end RieszChaos.ProofsB
