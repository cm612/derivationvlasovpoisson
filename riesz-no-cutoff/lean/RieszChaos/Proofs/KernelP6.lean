module

public import RieszChaos.Proofs.KernelP5

/-!
# Pairing identities for integral operators with global kernels
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

set_option linter.unusedSectionVars false

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

lemma kp_inner_sec (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) (g : Lp ℝ 2 μ) :
    inner ℝ (kpSec hK r z) g = ∫ w, Kx r z w * (g : Phase → ℝ) w ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kpSec_ae hK r z] with w hw
  rw [hw]
  simp [RCLike.inner_apply, mul_comm]

lemma kp_inner_secL (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) (g : Lp ℝ 2 μ) :
    inner ℝ (kpSecL hK r z) g = ∫ w, Kx r w z * (g : Phase → ℝ) w ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kpSecL_ae hK r z] with w hw
  rw [hw]
  simp [RCLike.inner_apply, mul_comm]

/-- Integrability of `z ↦ g z • kpSecL r z` as a Bochner integrand in `L²(μ)`. -/
lemma kp_integrable_smulL (hK : GlobalKernel μ Kx) (r : ℝ) (g : Lp ℝ 2 μ) :
    Integrable (fun z => (g : Phase → ℝ) z • kpSecL hK r z) μ := by
  obtain ⟨C, hC0, hC⟩ := hK.bd
  have hgi : Integrable (g : Phase → ℝ) μ := (Lp.memLp g).integrable one_le_two
  refine Integrable.mono' (hgi.norm.const_mul C) ?_ ?_
  · exact (Lp.aestronglyMeasurable g).smul
      ((kpSecL_cont hK).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (kpSecL_norm_le hK hC0 hC r z) (abs_nonneg _)

variable {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}

/-- Pairing of `T_r g` with `h`: `⟪T_r g, h⟫ = ∫ z, ⟪kpSec r z, g⟫ h z`. -/
lemma kp_inner_T (hK : GlobalKernel μ Kx) (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    (r : ℝ) (g h : Lp ℝ 2 μ) :
    inner ℝ (Tx r g) h = ∫ z, inner ℝ (kpSec hK r z) g * (h : Phase → ℝ) z ∂μ := by
  rw [L2.inner_def]
  have := integral_congr_ae (μ := μ) (f := fun z => inner ℝ ((Tx r g) z) (h z))
    (g := fun z => inner ℝ (kpSec hK r z) g * (h : Phase → ℝ) z) (by
      filter_upwards [hR r g] with z hz
      rw [kp_inner_sec, hz, RCLike.inner_apply, conj_trivial, mul_comm])
  simpa [RCLike.inner_apply, mul_comm] using this

/-- Integrability of `(z,w) ↦ f z * (Kx r w z * v w)` on the product measure. -/
lemma kp_integrable_prod (hK : GlobalKernel μ Kx) (r : ℝ) (f v : Lp ℝ 2 μ) :
    Integrable (fun p : Phase × Phase => (f : Phase → ℝ) p.1 * (Kx r p.2 p.1 * (v : Phase → ℝ) p.2))
      (μ.prod μ) := by
  obtain ⟨C, hC0, hC⟩ := hK.bd
  have hfi : Integrable (f : Phase → ℝ) μ := (Lp.memLp f).integrable one_le_two
  have hvi : Integrable (v : Phase → ℝ) μ := (Lp.memLp v).integrable one_le_two
  have hKc : Continuous (fun p : Phase × Phase => Kx r p.2 p.1) :=
    hK.cont.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
  refine Integrable.mono' ((hfi.norm.mul_prod hvi.norm).const_mul C) ?_ ?_
  · exact ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))).mul
      (hKc.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))))
  · refine ae_of_all _ fun p => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hK' : |Kx r p.2 p.1| ≤ C := hC r p.2 p.1
    have hm : |Kx r p.2 p.1| * |(v : Phase → ℝ) p.2| ≤ C * |(v : Phase → ℝ) p.2| :=
      mul_le_mul_of_nonneg_right hK' (abs_nonneg _)
    calc |(f : Phase → ℝ) p.1| * (|Kx r p.2 p.1| * |(v : Phase → ℝ) p.2|)
        ≤ |(f : Phase → ℝ) p.1| * (C * |(v : Phase → ℝ) p.2|) :=
          mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = C * (|(f : Phase → ℝ) p.1| * |(v : Phase → ℝ) p.2|) := by ring
      _ = C * (‖(f : Phase → ℝ) p.1‖ * ‖(v : Phase → ℝ) p.2‖) := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]

/-- Bochner expansion `T_r f = ∫ f z • kpSecL r z dμ(z)` in `L²(μ)`. -/
lemma kp_T_eq_integral (hK : GlobalKernel μ Kx) (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    (r : ℝ) (f : Lp ℝ 2 μ) :
    Tx r f = ∫ z, (f : Phase → ℝ) z • kpSecL hK r z ∂μ := by
  apply ext_inner_left ℝ
  intro v
  rw [← integral_inner (kp_integrable_smulL hK r f) v]
  have h1 : ∀ z, inner ℝ v ((f : Phase → ℝ) z • kpSecL hK r z)
      = (f : Phase → ℝ) z * ∫ w, Kx r w z * (v : Phase → ℝ) w ∂μ := by
    intro z
    rw [real_inner_smul_right, real_inner_comm, kp_inner_secL]
  simp_rw [h1]
  rw [real_inner_comm, L2.inner_def]
  have h2 : ∫ w, inner ℝ ((Tx r f) w) (v w) ∂μ = ∫ w, (∫ z, Kx r w z * (f : Phase → ℝ) z ∂μ)
      * (v : Phase → ℝ) w ∂μ := by
    apply integral_congr_ae
    filter_upwards [hR r f] with w hw
    rw [hw]
    simp [RCLike.inner_apply, mul_comm]
  rw [h2]
  have hswap := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun z w => (f : Phase → ℝ) z * (Kx r w z * (v : Phase → ℝ) w))
    (kp_integrable_prod hK r f v)
  calc ∫ w, (∫ z, Kx r w z * (f : Phase → ℝ) z ∂μ) * (v : Phase → ℝ) w ∂μ
      = ∫ w, ∫ z, (f : Phase → ℝ) z * (Kx r w z * (v : Phase → ℝ) w) ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards with w
        rw [← integral_mul_const]
        congr 1
        ext z
        ring
    _ = ∫ z, ∫ w, (f : Phase → ℝ) z * (Kx r w z * (v : Phase → ℝ) w) ∂μ ∂μ := hswap.symm
    _ = ∫ z, (f : Phase → ℝ) z * ∫ w, Kx r w z * (v : Phase → ℝ) w ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [integral_const_mul]

/-- Pairing of `A (T_{r'} g)` with a kernel section, as an integral against `g`. -/
lemma kp_inner_sec_comp (hK : GlobalKernel μ Kx)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (r r' : ℝ) (g : Lp ℝ 2 μ) (c : Lp ℝ 2 μ) :
    inner ℝ c (A (Tx r' g))
      = ∫ z', (g : Phase → ℝ) z' * inner ℝ c (A (kpSecL hK r' z')) ∂μ := by
  rw [kp_T_eq_integral hK hR r' g, ← ContinuousLinearMap.integral_comp_comm A
    (kp_integrable_smulL hK r' g),
    ← integral_inner (ContinuousLinearMap.integrable_comp A (kp_integrable_smulL hK r' g))]
  apply integral_congr_ae
  filter_upwards with z'
  rw [map_smul, real_inner_smul_right]

end RieszChaos.Proofs
