module

public import RieszChaos.ProofsB.Mid.MidVectorVelocityIBP

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped InnerProduct InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Discharge all integrability conditions in vector velocity IBP
by fixed-cutoff bounds and measurability; these bounds are used
for legitimacy only, not for any midpoint estimate. -/
theorem mid_bounded_vector_ibp {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s∈profileTimeInterval T)
    (p : Phase→ℝ) (U : Phase→Pos)
    (hp : ∀ x : Pos,Differentiable ℝ (fun v : Pos=>p (x,v)))
    (hU : ∀ x : Pos,Differentiable ℝ (fun v : Pos=>U (x,v)))
    (hpm : Measurable p) (hUm : Measurable U)
    (hDpm : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2))
    (hDUm : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2))
    {P M : ℝ} (hP : 0≤P) (hM : 0≤M)
    (hpb : ∀ z, ‖p z‖≤P) (hUb : ∀ z,‖U z‖≤M)
    (hDpb : ∀ z : Phase,‖fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2‖≤P)
    (hDUb : ∀ z : Phase,‖fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2‖≤M) :
    (∫ z : Phase,fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 (U z) ∂(vlasovMeasure f s)) =
      ∫ z : Phase,midVelocityTransfer f s U z*p z ∂(vlasovMeasure f s) := by
  obtain ⟨K,hK,HK⟩ := RieszChaos.Proofs.pr_score_bound hbase.toC2
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hψ : Measurable (velocityScore f s) := (RieszChaos.Proofs.pr_score_continuous hbase.toC2 hs).measurable
  let e := midVelocityBasis
  have he (j : Fin 3) : ‖e j‖=1 := e.orthonormal.norm_eq_one j
  have h1 (j : Fin 3) : Measurable (fun z : Phase=>⟪e j,U z⟫_ℝ) := measurable_const.inner hUm
  have h2 (j : Fin 3) : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 (e j)) :=
    (continuous_id.clm_apply continuous_const).measurable.comp hDpm
  have h3 (j : Fin 3) : Measurable (fun z : Phase=>⟪velocityScore f s z,e j⟫_ℝ) := hψ.inner measurable_const
  have h4 (j : Fin 3) : Measurable (fun z : Phase=>⟪e j,fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 (e j)⟫_ℝ) :=
    measurable_const.inner ((continuous_id.clm_apply continuous_const).measurable.comp hDUm)
  have hb1 (j : Fin 3) (z : Phase) : ‖⟪e j,U z⟫_ℝ‖≤M := by
    refine (norm_inner_le_norm _ _).trans ?_; rw [he,one_mul]; exact hUb z
  have hb2 (j : Fin 3) (z : Phase) : ‖fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 (e j)‖≤P := by
    refine ((fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2).le_opNorm (e j)).trans ?_
    rw [he,mul_one]
    exact hDpb z
  have hb3 (j : Fin 3) (z : Phase) : ‖⟪velocityScore f s z,e j⟫_ℝ‖≤K := by
    refine (norm_inner_le_norm _ _).trans ?_; rw [he,mul_one]; exact HK s hs z
  have hb4 (j : Fin 3) (z : Phase) : ‖⟪e j,fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 (e j)⟫_ℝ‖≤M := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [he,one_mul]
    refine ((fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2).le_opNorm (e j)).trans ?_
    rw [he,mul_one]
    exact hDUb z
  apply mid_vector_velocity_ibp hbase hs p U hp hU
  · intro j
    refine (integrable_const (M*P)).mono' ((h1 j).mul (h2 j)).aestronglyMeasurable (ae_of_all _ fun z=>?_ )
    rw [norm_mul]
    exact mul_le_mul (hb1 j z) (hb2 j z) (norm_nonneg _) hM
  · intro j
    refine (integrable_const (P*(K*M+M))).mono' (hpm.mul (((h3 j).mul (h1 j)).add (h4 j))).aestronglyMeasurable (ae_of_all _ fun z=>?_ )
    rw [norm_mul]
    exact mul_le_mul (hpb z) ((norm_add_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul (hb3 j z) (hb1 j z) (norm_nonneg _) hK)) (hb4 j z))) (norm_nonneg _) hP
  · intro j
    refine (integrable_const (M*P)).mono' ((h1 j).mul hpm).aestronglyMeasurable (ae_of_all _ fun z=>?_ )
    rw [norm_mul]
    exact mul_le_mul (hb1 j z) (hpb z) (norm_nonneg _) hM

end RieszChaos.ProofsB
