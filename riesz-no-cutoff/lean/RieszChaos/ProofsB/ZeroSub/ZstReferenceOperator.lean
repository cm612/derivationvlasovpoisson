module

public import RieszChaos.ProofsB.ZeroSub.ZstReferenceSection

/-! # Continuous map from square-integrable kernels to bounded operators -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem zst_tensor_norm (u v : Lp ℝ 2 μ) :
    ‖zstTensor u v‖ = ‖u‖ * ‖v‖ := by
  have h := zst_tensor_inner u v u v
  simp only [real_inner_self_eq_norm_sq, ← mul_pow] at h
  nlinarith [norm_nonneg (zstTensor u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

noncomputable def zstKernelOperatorAux (k : Lp ℝ 2 (μ.prod μ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let K (x y : X) := k (x,y)
  have hK : IsHilbertSchmidtKernel μ K := Lp.memLp k
  let F (u : Lp ℝ 2 μ) : Lp ℝ 2 μ := (zst_kernel_apply_mem hK u).toLp _
  have hF (u v : Lp ℝ 2 μ) : ⟪F u,v⟫_ℝ = ⟪k, zstTensor v u⟫_ℝ := by
    rw [zst_kernel_apply_pair hK, show hK.toLp _ = k from Lp.toLp_coeFn k hK]
  refine LinearMap.mkContinuous ⟨⟨F, ?_⟩, ?_⟩ ‖k‖ ?_
  · intro u v
    apply (Lp.ext)
    filter_upwards [(zst_kernel_apply_mem hK (u+v)).coeFn_toLp,
      (zst_kernel_apply_mem hK u).coeFn_toLp, (zst_kernel_apply_mem hK v).coeFn_toLp,
      Lp.coeFn_add (F u) (F v), Proofs.op_ae_memLp_section hK] with x ha hu hv hsum hx
    change F (u+v) x = (F u + F v) x
    rw [show F (u+v) x = _ from ha, hsum, Pi.add_apply,
      show F u x = _ from hu, show F v x = _ from hv]
    have hi : Integrable (fun y => K x y * u y) μ := hx.integrable_mul (Lp.memLp u)
    have hj : Integrable (fun y => K x y * v y) μ := hx.integrable_mul (Lp.memLp v)
    rw [← integral_add hi hj]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with y hy
    rw [hy, Pi.add_apply, mul_add]
  · intro c u
    apply (Lp.ext)
    filter_upwards [(zst_kernel_apply_mem hK (c • u)).coeFn_toLp,
      (zst_kernel_apply_mem hK u).coeFn_toLp, Lp.coeFn_smul c (F u)] with x ha hu hs
    change F (c • u) x = (c • F u) x
    rw [show F (c • u) x = _ from ha, hs, Pi.smul_apply,
      show F u x = _ from hu, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with y hy
    rw [hy, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring
  · intro u
    change ‖F u‖ ≤ ‖k‖ * ‖u‖
    have h : ‖⟪k, zstTensor (F u) u⟫_ℝ‖ ≤ ‖k‖ * ‖zstTensor (F u) u‖ :=
      norm_inner_le_norm _ _
    rw [← hF, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), zst_tensor_norm] at h
    by_cases hz : F u = 0
    · rw [hz, norm_zero]
      positivity
    · have hp := norm_pos_iff.mpr hz
      apply le_of_mul_le_mul_left ?_ hp
      nlinarith

theorem zst_kernel_operator_aux_pair (k : Lp ℝ 2 (μ.prod μ)) (u v : Lp ℝ 2 μ) :
    ⟪zstKernelOperatorAux k u,v⟫_ℝ = ⟪k, zstTensor v u⟫_ℝ := by
  let K (x y : X) := k (x,y)
  have hK : IsHilbertSchmidtKernel μ K := Lp.memLp k
  change ⟪(zst_kernel_apply_mem hK u).toLp _,v⟫_ℝ = _
  rw [zst_kernel_apply_pair hK, show hK.toLp _ = k from Lp.toLp_coeFn k hK]

noncomputable def zstKernelOperator :
    Lp ℝ 2 (μ.prod μ) →L[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := by
  refine LinearMap.mkContinuous ⟨⟨zstKernelOperatorAux, ?_⟩, ?_⟩ 1 ?_
  · intro k l
    apply ContinuousLinearMap.ext
    intro u
    change zstKernelOperatorAux (k+l) u = zstKernelOperatorAux k u + zstKernelOperatorAux l u
    exact ext_inner_right ℝ fun v => by
      simp only [inner_add_left, zst_kernel_operator_aux_pair]
  · intro c k
    apply ContinuousLinearMap.ext
    intro u
    change zstKernelOperatorAux (c • k) u = c • zstKernelOperatorAux k u
    exact ext_inner_right ℝ fun v => by
      simp only [inner_smul_left, zst_kernel_operator_aux_pair,
        RCLike.conj_to_real]
  · intro k
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    let y := zstKernelOperatorAux k u
    have h : ‖⟪k, zstTensor y u⟫_ℝ‖ ≤ ‖k‖ * ‖zstTensor y u‖ := norm_inner_le_norm _ _
    rw [← zst_kernel_operator_aux_pair, show zstKernelOperatorAux k u = y from rfl,
      real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), zst_tensor_norm] at h
    change ‖y‖ ≤ ‖k‖ * ‖u‖
    by_cases hz : y = 0
    · rw [hz, norm_zero]
      positivity
    · apply le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr hz)
      nlinarith

theorem zst_kernel_operator_rep {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K) :
    RepresentsIntegralOperator K (zstKernelOperator (hK.toLp _)) :=
  zst_rep_of_pair hK _ fun u v => zst_kernel_operator_aux_pair (hK.toLp _) u v

#print axioms zst_tensor_norm
#print axioms zstKernelOperatorAux
#print axioms zst_kernel_operator_aux_pair
#print axioms zstKernelOperator
#print axioms zst_kernel_operator_rep

end RieszChaos.ProofsB
