module
public import RieszChaos.ProofsB.Mid.MidUniformB
public import RieszChaos.ProofsB.Mid.MidRawCertificate
public import RieszChaos.Proofs.SchurOperator
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- The real second norm and the extended Lp norm agree on actual
square-integrable observables. -/
theorem mid_real_L2_eq {X : Type} [MeasurableSpace X] {μ : Measure X}
    (F : X→ℝ) (hF : AEStronglyMeasurable F μ) (hF2 : Integrable (fun x=>F x^2) μ) :
    Real.sqrt (∫ x,F x^2 ∂μ)=(eLpNorm F 2 μ).toReal := by
  have H := pr_eLpNorm_sq F ((memLp_two_iff_integrable_sq hF).mpr hF2)
  have he (x : X) : ‖F x‖ₑ^2=ENNReal.ofReal (F x^2) := by
    rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _) 2,Real.norm_eq_abs,sq_abs]
  simp_rw [he] at H
  rw [←ofReal_integral_eq_lintegral_ofReal hF2 (ae_of_all _ fun _=>sq_nonneg _),ENNReal.toReal_ofReal (integral_nonneg fun _=>sq_nonneg _)] at H
  rw [←H,Real.sqrt_sq ENNReal.toReal_nonneg]
/-- Exact uniform real square norm of B, using the checked extended
norm and only the ordinary square integrability of the source. -/
theorem mid_uniform_B_actual {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase} {χ : ℝ→ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hB : ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 T,
      let B := fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X
      AEStronglyMeasurable B (productLaw f s N) ∧ Integrable (fun X=>B X^2) (productLaw f s N)) :
    UniformShellTimeStarBound K T
      (fun z N s=>midRawL2 f s (fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X))
      (fun z N=>midSourceB (sc z) N) := by
  obtain ⟨C,hC,HC⟩ := mid_uniform_B_norm hsc hα.1 hα2 hdα hb hframe hχ
  intro η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,hB,hsc.positive_lengths,eventually_ge_atTop (1:ℕ)] with N hc hb hp hN z hz s hs
  let B := fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X
  have hBnorm : 0 ≤ midSourceB (sc z) N := by unfold midSourceB; exact Real.rpow_nonneg ((hp z hz).1.le) _
  have h1 : 1 ≤ (N:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hN) hη.le
  unfold midRawL2
  rw [mid_real_L2_eq B (hb z hz s hs).1 (hb z hz s hs).2]
  simp only [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,abs_of_nonneg hBnorm]
  calc
    _  ≤  C*midSourceB (sc z) N := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC hBnorm) (hc z hz s hs)
    _  ≤  _ := by gcongr; exact le_mul_of_one_le_right hC h1
end RieszChaos.ProofsB
