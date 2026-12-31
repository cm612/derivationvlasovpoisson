module

public import RieszChaos.ProofsB.Cut.MovingResidual
public import RieszChaos.ProofsB.Cut.MovingTransport
public import RieszChaos.ProofsB.Cut.AsmJointDom

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- Integrability of the full moving derivative from joint pairwise
integrability and the shell endpoint source. -/
theorem cut_asm_moving_integrable (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) :
    let μ := productLaw (D.F N) s N
    let ν := volume.restrict (Ioc 0 (signH D.row N))
    (∀ᵐ Z ∂μ, IsCollisionFree Z) →
    Integrable (fun Z => pairKernelAverage (cut_Q D N s) Z) μ →
    (∀ i j : Fin N, i < j → Integrable (fun p : ℝ × Config N =>
        fderiv ℝ (cut_moving_taper D n N i j (s+p.1)) (s,p.2)
          (1,RieszChaos.rieszParticleField D.α p.2)) (ν.prod μ)) →
    Integrable (particleTransportDerivative D.T (D.S N) (cut_primitive D n N) s) μ := by
  intro μ ν hfree hQ hI
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hh : 0 ≤ signH D.row N := (signH_pos D.row hN).le
  have hpair (i j : Fin N) (hij : i < j) :
      Integrable (cut_moving_integral D n N s i j) μ := by
    unfold cut_moving_integral
    simp_rw [intervalIntegral.integral_of_le hh]
    exact (hI i j hij).integral_prod_right
  have hT : Integrable (cut_moving_total D n N s) μ :=
    (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j hj => hpair i j (Finset.mem_filter.mp hj).2).const_mul _
  refine (hT.sub hQ).congr ?_
  filter_upwards [hfree] with Z hZ
  have h := cut_moving_residual D hf n hN ha s hs Z hZ
  change cut_moving_total D n N s Z - pairKernelAverage (cut_Q D N s) Z =
    particleTransportDerivative D.T (D.S N) (cut_primitive D n N) s Z
  linarith only [h]

/-- Inputs for joint integrability of the moving pair derivative. -/
def cut_asm_joint_input : Prop :=
  ∀ D : CutTrial, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    let μ := productLaw (D.F N) s N
    let ν := volume.restrict (Ioc 0 (signH D.row N))
    ∀ i j : Fin N, i < j → Integrable (fun p : ℝ × Config N =>
      fderiv ℝ (cut_moving_taper D n N i j (s+p.1)) (s,p.2)
        (1,RieszChaos.rieszParticleField D.α p.2)) (ν.prod μ)

/-- The E0 derivative integrability reduces to the joint moving pair
estimate. Collisions are null for every sampling density in the trial. -/
theorem cut_asm_moving_transport_integrable
    (hFlow : ∀ D : CutTrial, cut_flow_smooth D)
    (hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hJoint : cut_asm_joint_input) (hsource : cut_E8source) :
    cut_moving_transport_integrable := by
  intro D
  obtain ⟨C,hC,H⟩ := hsource D
  filter_upwards [hJoint D] with n Hn
  filter_upwards [Hn,H,eventually_ge_atTop (1:ℕ)] with N Hn HQ hN
  intro s hs
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  have hnull : productLaw (D.F N) s N (collisionSet N) = 0 :=
    productMeasure_collisionSet_eq_zero (D.meas N hN s hs') N
  have hfree : ∀ᵐ Z ∂productLaw (D.F N) s N, IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro Z hZ
    by_contra hz
    exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hz)
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure (productLaw (D.F N) s N) := by rw [productLaw_eq_pi]; infer_instance
  exact cut_asm_moving_integrable D (hFlow D) n hN (hSymbol D N hN)
    s hs' hfree ((HQ s hs).1.integrable (by norm_num)) (Hn s hs)

end RieszChaos.ProofsB
