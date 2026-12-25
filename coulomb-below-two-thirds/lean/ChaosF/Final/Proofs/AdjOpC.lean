module

public import ChaosF.Final.Proofs.AdjOpB

/-! # ADJ-OP (C): measurability, the component (Parseval) form of `K * J`, and the order-zero bound (iii)

`adj_kernelConvolution J x = ∑_k ⟪e_k, kernelConv 1 ρ_k x⟫` with `ρ_k y = ⟪e_k, J y⟫`
(`adj_op_kernel_parseval`). With `|ρ_k| ≤ C M e^{-c/2 ‖y‖}` this gives (iii). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The gradient of the slices of `h` depends continuously on `(y,v)`. -/
theorem adj_op_grad_cont {h : Phase → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (fun p : Phase => gradient (fun w : Pos => h (p.1, w)) p.2) := by
  have hL : ∀ p : Phase, fderiv ℝ (fun w : Pos => h (p.1, w)) p.2 =
      (fderiv ℝ h p).comp ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) := by
    intro p
    ext e
    simpa using adj_fderiv_slice (hh.differentiable (by norm_num)) p.1 p.2 e
  have hfun : (fun p : Phase => gradient (fun w : Pos => h (p.1, w)) p.2) =
      fun p => (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ h p).comp ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) := by
    funext p
    unfold gradient
    rw [hL p]
  rw [hfun]
  exact ((InnerProductSpace.toDual ℝ Pos).symm.continuous).comp
    ((hh.continuous_fderiv (by norm_num)).clm_comp continuous_const)

/-- The velocity current is strongly measurable in `y`. -/
theorem adj_op_Jvec_sm {g h : Phase → ℝ} (hg : Continuous g) (hh : ContDiff ℝ 1 h) :
    StronglyMeasurable (fun y : Pos => adj_Jvec g h y) := by
  unfold adj_Jvec
  have hF : Continuous (fun p : Phase => g p • gradient (fun w : Pos => h (p.1, w)) p.2) :=
    hg.smul (adj_op_grad_cont hh)
  exact hF.stronglyMeasurable.integral_prod_right'

/-- `⟪e_k, ·⟫` of a kernel convolution, componentwise: `K * J = ∑_k ⟪e_k, kernelConv ρ_k⟫`. -/
theorem adj_op_kernel_parseval (J : Pos → Pos) (x : Pos) {R : ℝ}
    (hρ : ∀ k : Fin 3, Integrable (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ)) (J y)))
    (hR : ∀ k : Fin 3, ∀ y : Pos, |inner ℝ (EuclideanSpace.single k (1 : ℝ)) (J y)| ≤ R) :
    adj_kernelConvolution J x = ∑ k : Fin 3,
      inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (CoulombCutoff.kernelConv 1 (fun y : Pos => inner ℝ (EuclideanSpace.single k (1 : ℝ)) (J y)) x) := by
  have hK : ∀ k : Fin 3, Integrable (fun y : Pos =>
      (inner ℝ (EuclideanSpace.single k (1 : ℝ)) (J y)) •
        CoulombCutoff.coulombKernel 1 (x - y)) :=
    fun k => CoulombCutoff.integrable_kernelConv_integrand 1 (hρ k) (hR k) x
  have hterm : ∀ k : Fin 3, Integrable (fun y : Pos =>
      inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) (EuclideanSpace.single k (1 : ℝ)) *
        inner ℝ (EuclideanSpace.single k (1 : ℝ)) (J y)) := by
    intro k
    refine ((hK k).inner_const (EuclideanSpace.single k (1 : ℝ))).congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [real_inner_smul_left]
    ring
  have hP : ∀ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) (J y) =
      ∑ k : Fin 3, inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) (EuclideanSpace.single k (1 : ℝ)) *
        inner ℝ (EuclideanSpace.single k (1 : ℝ)) (J y) := fun y => by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner
      (CoulombCutoff.coulombKernel 1 (x - y)) (J y)
    simpa [EuclideanSpace.basisFun_apply] using this.symm
  unfold adj_kernelConvolution
  rw [integral_congr_ae (ae_of_all _ hP), integral_finsetSum _ (fun k _ => hterm k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold CoulombCutoff.kernelConv
  rw [← integral_inner (hK k)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_comm]
  ring

end ChaosF.Proofs
