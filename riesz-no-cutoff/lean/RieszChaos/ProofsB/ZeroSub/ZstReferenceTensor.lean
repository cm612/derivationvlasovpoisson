module

public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.Infra.TraceLog

/-! # Products of square-integrable functions in the spectral expansion -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
theorem zst_tensor_mem (u v : Lp ℝ 2 μ) :
    MemLp (fun p : X × X => u p.1 * v p.2) 2 (μ.prod μ) := by
  have hm : Measurable (fun p : X × X => u p.1 * v p.2) := (((Lp.stronglyMeasurable u).measurable.comp measurable_fst).mul
    ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simpa only [mul_pow] using (Lp.memLp u).integrable_sq.mul_prod (Lp.memLp v).integrable_sq

noncomputable def zstTensor (u v : Lp ℝ 2 μ) : Lp ℝ 2 (μ.prod μ) :=
  (zst_tensor_mem u v).toLp _

theorem zst_tensor_inner (u v a b : Lp ℝ 2 μ) :
    ⟪zstTensor u v, zstTensor a b⟫_ℝ = ⟪u,a⟫_ℝ * ⟪v,b⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def u a, L2.inner_def v b, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [(zst_tensor_mem u v).coeFn_toLp, (zst_tensor_mem a b).coeFn_toLp]
    with p hp hq
  change (zstTensor a b p) * (zstTensor u v p) = (a p.1 * u p.1) * (b p.2 * v p.2)
  rw [show zstTensor u v p = u p.1 * v p.2 from hp,
      show zstTensor a b p = a p.1 * b p.2 from hq]
  ring

theorem zst_spectral_tensor_summable {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (r : HasSpectralResolution A) :
    Summable fun i => r.lam i • zstTensor (r.b i) (r.b i) := by
  classical
  let F (i : r.ι) := zstTensor (r.b i) (r.b i)
  have hF : Orthonormal ℝ F := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show ⟪F i,F j⟫_ℝ = _ from zst_tensor_inner _ _ _ _,
      orthonormal_iff_ite.mp r.b.orthonormal i j]
    split_ifs <;> norm_num
  apply (hF.orthogonalFamily.summable_iff_norm_sq_summable r.lam).mpr
  simpa [Real.norm_eq_abs] using r.summable_sq

theorem zst_spectral_tensor_pair {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (r : HasSpectralResolution A) (x y : Lp ℝ 2 μ) :
    ⟪∑' i, r.lam i • zstTensor (r.b i) (r.b i), zstTensor y x⟫_ℝ = ⟪A x,y⟫_ℝ := by
  let L := (innerSL ℝ (zstTensor y x))
  let N := (innerSL ℝ y).comp A
  have ht := (zst_spectral_tensor_summable r).hasSum.mapL L
  have hA := (r.b.hasSum_repr x).mapL N
  rw [show ⟪∑' i, r.lam i • zstTensor (r.b i) (r.b i), zstTensor y x⟫_ℝ =
      L (∑' i, r.lam i • zstTensor (r.b i) (r.b i)) from real_inner_comm _ _,
    real_inner_comm y (A x)]
  change _ = N x
  refine ht.unique (hA.congr fun s => Finset.sum_congr rfl fun i _ => ?_)
  simp only [N, L, ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
    HilbertBasis.repr_apply_apply, zst_tensor_inner, r.eigen, smul_eq_mul]
  rw [real_inner_comm x (r.b i)]
  ring

#print axioms zst_tensor_mem
#print axioms zst_tensor_inner
#print axioms zst_spectral_tensor_summable
#print axioms zst_spectral_tensor_pair

end RieszChaos.ProofsB
