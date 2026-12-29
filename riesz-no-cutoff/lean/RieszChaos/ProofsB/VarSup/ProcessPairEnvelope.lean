module

public import RieszChaos.ProofsB.VarSup.ProcessPairL2
public import RieszChaos.ProofsB.VarSup.ProcessEnvelope
public import RieszChaos.ProofsB.VarSup.ProcessSelf

/-! # Uniform particle bounds for continuous pair statistics (TeX 580–626) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

theorem varSup_process_pair_l1 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry K))
    (h2 : MemLp (Function.uncurry K) 2 (μ.prod μ))
    (hc : IsSeparatelyCentred μ K) {B : ℝ} (hB : 0 ≤ B)
    (hb : (∫ p, (K p.1 p.2)^2 ∂μ.prod μ) ≤ B^2) (n : ℕ) :
    (∫⁻ z : Config n, ENNReal.ofReal |pairKernelAverage K z| ∂productMeasure μ n) ≤
      ENNReal.ofReal B := by
  letI : IsProbabilityMeasure (productMeasure μ n) := by unfold productMeasure; infer_instance
  obtain ⟨hi,hk⟩ := varSup_process_pair_l2 hm h2 hc n
  have hn : 0 ≤ ∫ z : Config n, (pairKernelAverage K z)^2 ∂productMeasure μ n :=
    integral_nonneg fun _ => sq_nonneg _
  refine (lintegral_abs_le_sqrt_sq (measurable_pairKernelAverage hm).aemeasurable).trans ?_
  rw [smb_lintegral_ofReal_sq_eq_ofReal_integral_sq hi,
    ENNReal.ofReal_rpow_of_nonneg hn (by norm_num), ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (hk.trans hb)).trans_eq (Real.sqrt_sq hB))

theorem varSup_process_pair_envelope {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {T s L : ℝ} (hT : 0 < T) (hs : s ∈ Icc (0 : ℝ) T)
    (hL : 0 ≤ L) (hzero : ∀ x y, K s x y = 0)
    (hm : ∀ t ∈ Icc (0 : ℝ) T, Measurable (Function.uncurry (K t)))
    (hcont : ∀ x y, ContinuousOn (fun t => K t x y) (Icc (0 : ℝ) T))
    (hinc : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      let H := fun x y => K t x y - K u x y
      MemLp (Function.uncurry H) 2 (μ.prod μ) ∧ IsSeparatelyCentred μ H ∧
        (∫ p, (H p.1 p.2)^2 ∂μ.prod μ) ≤ (L * dist t u)^2) (n : ℕ) :
    ∃ e : Config n → ℝ≥0∞, Measurable e ∧
      (∫⁻ z, e z ∂productMeasure μ n) ≤ ENNReal.ofReal (2 * L * T) ∧
      ∀ z t, t ∈ Icc (0 : ℝ) T → ENNReal.ofReal |pairKernelAverage (K t) z| ≤ e z := by
  let X (t : ℝ) (z : Config n) := pairKernelAverage (K t) z
  have hc (z : Config n) : ContinuousOn (fun t => X t z) (Icc 0 T) := by
    apply continuousOn_const.mul
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact hcont (z i) (z j)
    · simp only [if_neg hij]
      exact continuousOn_const
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      (∫⁻ z, ENNReal.ofReal |X t z - X u z| ∂productMeasure μ n) ≤
        ENNReal.ofReal (L * dist t u) := by
    let H := fun x y => K t x y - K u x y
    have he (z : Config n) : X t z - X u z = pairKernelAverage H z := by
      simp only [X, pairKernelAverage, ← mul_sub, ← Finset.sum_sub_distrib, H]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split <;> simp
    simp_rw [he]
    obtain ⟨h2,hc',hb⟩ := hinc t ht u hu
    exact varSup_process_pair_l1 (K := H) ((hm t ht).sub (hm u hu)) h2 hc'
      (by positivity : 0 ≤ L * dist t u) hb n
  have h0 := hi 0 ⟨le_rfl,hT.le⟩ s hs
  have hz (z : Config n) : X s z = 0 := by simp [X, pairKernelAverage,hzero]
  simp_rw [hz,sub_zero,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hs.1] at h0
  obtain ⟨e,he,he',hb⟩ := varSup_process_envelope hT (productMeasure μ n) X
    (fun t ht => measurable_pairKernelAverage (hm t ht)) hc hL h0 hi
  refine ⟨e,he,he'.trans ?_,hb⟩
  rw [← ENNReal.ofReal_add (mul_nonneg hL hs.1) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hs.2 hL]

end RieszChaos.ProofsB
