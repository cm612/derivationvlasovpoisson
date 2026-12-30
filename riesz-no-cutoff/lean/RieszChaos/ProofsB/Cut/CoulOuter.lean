module

public import RieszChaos.ProofsB.Cut.SourceRaw
public import RieszChaos.ProofsB.Cut.CoulOuterRows
public import RieszChaos.ProofsB.MshKernel
public import RieszChaos.Proofs.BackwardPairing
public import RieszChaos.Setting.LinearisedNodes

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

set_option maxHeartbeats 450000 in
/-- Beyond the outer shell, orthogonality leaves a cost of order
the inverse square root of the outer regularisation radius. -/
theorem cut_coul_outer_first {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ s ∈ profileTimeInterval T, ∀ N : ℕ,
      let Q := pairKernelAverage (N := N) (bKernel (regularisedLinearisedKernel 2 χ R f) s)
      Integrable Q (productLaw f s N) ∧ configL1Norm f s Q ≤ C * R^(-(1:ℝ)/2) := by
  obtain ⟨D,hD,hForce⟩ := cut_coul_outer_force_row hf hχ
  obtain ⟨L,hL,hScore⟩ := hf.score_boundedLipschitz.bounded
  refine ⟨2*L*Real.sqrt D,by positivity,?_⟩
  intro R hR hR₁ s hs N Q
  let μ := vlasovMeasure f s
  let K := regularisedLinearisedKernel 2 χ R f s
  let P := bKernel (regularisedLinearisedKernel 2 χ R f) s
  let B := 2*L*Real.sqrt D * R^(-(1:ℝ)/2)
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨Φ,hFrame⟩ := exists_vlasovFrame hf (by constructor <;> norm_num)
  let _ : IsProbabilityMeasure μ :=
    hFrame.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hf) hs
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hKm : Measurable (Function.uncurry K) :=
    bp_regLin_measurable (α := 2) (T := T) hf hχ hR hs
  have hKms : Measurable (Function.uncurry K ∘ (Prod.swap : Phase × Phase → Phase × Phase)) :=
    hKm.comp measurable_swap
  have hPm : Measurable (Function.uncurry P) :=
    Measurable.add (f := Function.uncurry K) (g := Function.uncurry K ∘ Prod.swap) hKm hKms
  obtain ⟨C,hC,hC'⟩ := msh_rkPhys_bound (α := 2) (T := T) (f := f) hα hf hχ hR
  have hKb (z w : Phase) : |K z w| ≤ C := by
    change |regularisedLinearisedKernel 2 χ R f s z w| ≤ C
    rw [msh_regularisedLinearisedKernel_eq_rkPhys]
    exact hC' s hs (z,w)
  have hKi₁ (z : Phase) : Integrable (fun w => K z w) μ := by
    have hm : Measurable (fun w : Phase => (z,w)) := measurable_const.prodMk measurable_id
    exact (integrable_const C).mono' (hKm.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => (Real.norm_eq_abs _).symm ▸ hKb z w)
  have hKi₂ (w : Phase) : Integrable (fun z => K z w) μ := by
    have hm : Measurable (fun z : Phase => (z,w)) := measurable_id.prodMk measurable_const
    exact (integrable_const C).mono' (hKm.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (Real.norm_eq_abs _).symm ▸ hKb z w)
  have hkcent := regularisedLinearisedKernel_separatelyCentred_proof hf.toC2 hα hχ hR hs
  have hPc : IsSeparatelyCentredKernel μ P := by
    constructor
    · intro z
      change (∫ w, K z w + K w z ∂μ) = 0
      rw [integral_add (hKi₁ z) (hKi₂ z),hkcent.1 z,hkcent.2 z,add_zero]
    · intro w
      change (∫ z, K z w + K w z ∂μ) = 0
      rw [integral_add (hKi₂ w) (hKi₁ w),hkcent.2 w,hkcent.1 w,add_zero]

  have hKi : Integrable (fun p : Phase × Phase => K p.1 p.2 ^ 2) (μ.prod μ) := by
    refine (integrable_const (C^2)).mono' (hKm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (K p.1 p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hKb _ _) _
  have hKsi : Integrable (fun p : Phase × Phase => K p.2 p.1 ^ 2) (μ.prod μ) := hKi.swap
  have hPi : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ) := by
    refine (hKi.add hKsi).const_mul (2:ℝ) |>.mono' (hPm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖(K p.1 p.2+K p.2 p.1)^2‖ ≤ 2*(K p.1 p.2^2 + K p.2 p.1^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (K p.1 p.2-K p.2 p.1)]
  have hRow (z : Phase) : (∫ w, K z w ^ 2 ∂μ) ≤ L^2 * (D * R^(-1:ℝ)) := by
    have hF (w : Phase) :
        K z w ^ 2 ≤ L^2 * ‖regularisedForceKernel 2 χ R f s z w‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) _
      exact mul_le_mul_of_nonneg_right (hScore s hs z) (norm_nonneg _)
    have hRowK : Integrable (fun w => K z w ^ 2) μ := by
      refine (integrable_const (C^2)).mono' ((hKm.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hKb z w) _
    have hFint : Integrable (fun w => ‖regularisedForceKernel 2 χ R f s z w‖ ^ 2) μ := by
      have hm : Measurable (fun w : Phase => regularisedKernel 2 χ R (position z-position w)) :=
      (pr_regKernel_measurable (α := 2) hχ hR).comp (measurable_const.sub measurable_fst)
      have hn (w : Phase) : ‖regularisedForceKernel 2 χ R f s z w‖ ≤ 2*R^(-2:ℝ) :=
        (norm_sub_le _ _).trans (by
          have h1 := pr_regKernel_bound hα hχ hR (position z-position w)
          have h2 := pr_kernel_field_bound hf.toC2 hs (pr_regKernel_bound hα hχ hR) (position z)
          change ‖regularisedRieszField 2 χ R f s (position z)‖ ≤ R^(-2:ℝ) at h2
          simpa only [two_mul] using add_le_add h1 h2)
      refine (integrable_const ((2*R^(-2:ℝ))^2)).mono'
        (((hm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hn w) _
    refine (integral_mono hRowK (hFint.const_mul _) hF).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hForce R hR hR₁ s hs z) (sq_nonneg L)
  have hKA : (∫ p : Phase × Phase, K p.1 p.2^2 ∂(μ.prod μ)) ≤ L^2 * (D * R^(-1:ℝ)) := by
    rw [integral_prod _ hKi]
    exact (integral_mono hKi.integral_prod_left (integrable_const _) hRow).trans_eq (by simp)
  have hKsa : (∫ p : Phase × Phase, K p.2 p.1^2 ∂(μ.prod μ)) ≤ L^2 * (D * R^(-1:ℝ)) := by
    rw [integral_prod_symm _ hKsi]
    exact (integral_mono hKsi.integral_prod_right (integrable_const _) hRow).trans_eq (by simp)
  have hPs : (∫ p : Phase × Phase, P p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤ B^2 := by
    have h := integral_mono hPi ((hKi.add hKsi).const_mul (2:ℝ)) (fun p : Phase × Phase => by
      change (K p.1 p.2+K p.2 p.1)^2 ≤ 2*(K p.1 p.2^2+K p.2 p.1^2)
      nlinarith [sq_nonneg (K p.1 p.2-K p.2 p.1)])
    refine h.trans ?_
    change (∫ p : Phase × Phase, 2*(K p.1 p.2^2+K p.2 p.1^2) ∂(μ.prod μ)) ≤ _
    rw [integral_const_mul,integral_add hKi hKsi]
    have hBsq : B^2 = 4*(L^2*(D*R^(-1:ℝ))) := by
      unfold B
      simp only [mul_pow,Real.sq_sqrt hD]
      rw [← Real.rpow_mul_natCast hR.le,show (-(1:ℝ)/2)*((2:ℕ):ℝ) = -1 by norm_num]
      ring
    rw [hBsq]
    linarith [hKA,hKsa]
  let ν := Measure.pi fun _ : Fin N => μ
  have hMem : MemLp Q 2 ν := indc_pairAvg_memLp μ P hPm hPi
  have hBound : eLpNorm Q 2 ν ≤ ENNReal.ofReal B := by
    refine indc_pairAvg_L2 μ P hPm hPi hPc.2 hPc.1 hB ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hPi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hPs
  have hAbsBound : eLpNorm (fun Z => ‖Q Z‖) 2 ν ≤ ENNReal.ofReal B := by
    rwa [eLpNorm_norm _ hMem.aestronglyMeasurable]
  rw [productLaw_eq_pi]
  refine ⟨hMem.integrable (by norm_num),?_⟩
  unfold configL1Norm
  rw [productLaw_eq_pi]
  have hlast := cut_source_mean_bound hMem.norm hB hAbsBound
  simpa only [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun Z => abs_nonneg (Q Z))] using hlast

end RieszChaos.ProofsB
