module
public import RieszChaos.ProofsB.Mid.MidRawCertificate
public import RieszChaos.ProofsB.IndBDischarge
public import RieszChaos.ProofsB.IndDBnd0
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 512
/-- Bounded continuous scalar pair averages are square integrable. -/
theorem mid_pair_bounded_integrable {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (β : Phase→Phase→ℝ) (hβc : Continuous (Function.uncurry β)) {C : ℝ} (hC : 0≤C)
    (HC : ∀ i j,|β i j|≤C) :
    let B₀ := fun X : Config N=>pairKernelAverage β X
    Measurable B₀ ∧ Integrable (fun X=>B₀ X^2) μ := by
  intro B₀
  have hBm : Measurable B₀ := ind_pairAvg_measurable _ hβc
  have hBb (X : Config N) : |B₀ X| ≤ (N:ℝ)⁻¹*(N:ℝ)^2*C := by
    unfold B₀ pairKernelAverage
    rw [abs_mul,abs_of_nonneg (by positivity : 0  ≤  (N:ℝ)⁻¹)]
    have H (i j : Fin N) : |(if i<j then β (X i) (X j) else 0)| ≤ C := by
      split_ifs
      · exact HC _ _
      · simpa using hC
    have hsum : |∑ i : Fin N,∑ j : Fin N,if i<j then β (X i) (X j) else 0| ≤ (N:ℝ)^2*C := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _=>(abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _=>H i j)))).trans_eq ?_)
      simp [pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  refine ⟨hBm,(integrable_const (((N:ℝ)⁻¹*(N:ℝ)^2*C)^2)).mono' (hBm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun X=>?_)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hBb X) 2

/-- Fixed-scale square integrability of the genuine shell source
for every real radius, including the totalized nonpositive branch. -/
theorem mid_raw_B_integrable {α T r : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {N : ℕ} {s : ℝ} (hs : s∈Icc 0 T) :
    let B₀ := fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ r f s) X
    Measurable B₀ ∧ Integrable (fun X=>B₀ X^2) (productLaw f s N) := by
  intro B₀
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure (productLaw f s N) := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe hs')
  by_cases hr : 0<r
  · obtain ⟨C,hC,HC⟩ := msh_shell_bounded hα hb hχ hr
    have hdiff := msh_shell_differentiableAt hα hb hχ hr hs'
    have hβc : Continuous (fun q : Phase×Phase=>shellSymmetrisedKernel α χ r f s q.1 q.2) :=
      continuous_iff_continuousAt.mpr fun w=>(hdiff w).continuousAt
    exact mid_pair_bounded_integrable _ hβc hC (HC s hs')

  · have hzero : shellSymmetrisedKernel α χ r f s = fun _ _=>0 := by
      funext i j
      simp [shellSymmetrisedKernel,shellLinearisedKernel,shellRieszKernel,hr,shellRieszField,bKernel,symmetrisedKernel,transposedKernel]
    have hZ : B₀=fun _=>0 := by
      unfold B₀ pairKernelAverage
      simp [hzero]
    rw [hZ]
    simp
end RieszChaos.ProofsB
