module

public import RieszChaos.ProofsB.ZeroSub.ZstReferenceTensor
public import RieszChaos.Proofs.KernelAdjoint

/-! # Bounded integral operators of square-integrable kernels -/

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem zst_kernel_apply_mem {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    (u : Lp ℝ 2 μ) :
    MemLp (fun x => ∫ y, K x y * u y ∂μ) 2 μ := by
  have hKT : IsHilbertSchmidtKernel μ (fun y x => K x y) :=
    hK.comp_measurePreserving Measure.measurePreserving_swap
  exact op_memLp_transpose_hs hKT u

theorem zst_kernel_apply_pair {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    (u v : Lp ℝ 2 μ) :
    ⟪(zst_kernel_apply_mem hK u).toLp _, v⟫_ℝ =
      ⟪hK.toLp _, zstTensor v u⟫_ℝ := by
  have hi := op_integrable_kernel_mul hK u v
  calc
    _ = ∫ x, ∫ y, K x y * u y * v x ∂μ ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(zst_kernel_apply_mem hK u).coeFn_toLp] with x hx
      rw [integral_mul_const]
      change v x * ((zst_kernel_apply_mem hK u).toLp _ : Lp ℝ 2 μ) x = _
      rw [show ((zst_kernel_apply_mem hK u).toLp _ : Lp ℝ 2 μ) x =
        ∫ y, K x y * u y ∂μ from hx, mul_comm]
    _ = ∫ p : X × X, K p.1 p.2 * u p.2 * v p.1 ∂(μ.prod μ) := (integral_prod _ hi).symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hK.coeFn_toLp, (zst_tensor_mem v u).coeFn_toLp] with p hp hq
      change _ = zstTensor v u p * (hK.toLp _ : Lp ℝ 2 (μ.prod μ)) p
      rw [show zstTensor v u p = v p.1 * u p.2 from hq,
        show (hK.toLp _ : Lp ℝ 2 (μ.prod μ)) p = K p.1 p.2 from hp]
      ring

theorem zst_rep_of_pair {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (h : ∀ u v, ⟪T u,v⟫_ℝ = ⟪hK.toLp _, zstTensor v u⟫_ℝ) :
    RepresentsIntegralOperator K T := by
  intro u
  have he : T u = (zst_kernel_apply_mem hK u).toLp _ :=
    ext_inner_right ℝ fun v => by rw [h u v, zst_kernel_apply_pair]
  rw [he]
  exact (zst_kernel_apply_mem hK u).coeFn_toLp

theorem zst_spectral_rep {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (r : HasSpectralResolution A) :
    ∃ K : X → X → ℝ, Measurable (Function.uncurry K) ∧ IsHilbertSchmidtKernel μ K ∧
      RepresentsIntegralOperator K A := by
  let k : Lp ℝ 2 (μ.prod μ) := ∑' i, r.lam i • zstTensor (r.b i) (r.b i)
  let K (x y : X) := k (x,y)
  have hK : IsHilbertSchmidtKernel μ K := Lp.memLp k
  have he : hK.toLp _ = k := (Lp.toLp_coeFn k hK)
  refine ⟨K, (Lp.stronglyMeasurable k).measurable, hK, zst_rep_of_pair hK A ?_⟩
  intro u v
  rw [he, zst_spectral_tensor_pair r]

#print axioms zst_kernel_apply_mem
#print axioms zst_kernel_apply_pair
#print axioms zst_rep_of_pair
#print axioms zst_spectral_rep

end RieszChaos.ProofsB
