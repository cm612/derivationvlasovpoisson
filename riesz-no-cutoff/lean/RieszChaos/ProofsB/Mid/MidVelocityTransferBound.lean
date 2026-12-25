module

public import RieszChaos.ProofsB.Mid.MidVectorVelocityIBP

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Finset
open scoped InnerProduct InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- Pointwise transfer bound with dimension-only factor three, and
a profile score constant. This yields the first row at the actual
A/LU derivative scale, not a fixed-cutoff supremum. -/
theorem mid_velocity_transfer_bound {α T : ℝ} {f : ℝ→Phase→ℝ}
    (hbase : BaseProfile α T f) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ U : Phase→Pos,∀ z : Phase,
       |midVelocityTransfer f s U z|≤C*(‖U z‖+‖fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2‖) := by
  obtain ⟨K,hK,HK⟩ := RieszChaos.Proofs.pr_score_bound hbase.toC2
  refine ⟨3*(K+1),by positivity,?_⟩
  intro s hs U z
  let e := midVelocityBasis
  let D := fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2
  have he (j : Fin 3) : ‖e j‖=1 := e.orthonormal.norm_eq_one j
  unfold midVelocityTransfer
  rw [abs_neg,←Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  have hrow (j : Fin 3) : ‖⟪velocityScore f s z,e j⟫_ℝ*⟪e j,U z⟫_ℝ+
    ⟪e j,D (e j)⟫_ℝ‖ ≤ K*‖U z‖+‖D‖ := by
    have h1 : ‖⟪velocityScore f s z,e j⟫_ℝ‖≤K := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [he,mul_one]
      exact HK s hs z
    have h2 : ‖⟪e j,U z⟫_ℝ‖≤‖U z‖ := by
      refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [he,one_mul]
    have h3 : ‖⟪e j,D (e j)⟫_ℝ‖≤‖D‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [he,one_mul]
      exact (D.le_opNorm (e j)).trans_eq (by rw [he,mul_one])
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul h1 h2 (norm_nonneg _) hK)) h3)
  refine (Finset.sum_le_sum (fun j _=>hrow j)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  change 3*(K*‖U z‖+‖D‖)≤3*(K+1)*(‖U z‖+‖D‖)
  nlinarith [norm_nonneg (U z),norm_nonneg D,mul_nonneg hK (norm_nonneg D)]

end RieszChaos.ProofsB
