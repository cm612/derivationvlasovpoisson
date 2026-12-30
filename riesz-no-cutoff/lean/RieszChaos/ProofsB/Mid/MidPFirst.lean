module

public import RieszChaos.ProofsB.Mid.MidUniformB

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Filter Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Actual first norm of the independent shell correction. The exact
centered pair variance gives sqrt(h) r^d without the inverse-moment
term which is needed only in higher moments. -/
theorem mid_P_first_fixed {α T d : ℝ} {f : ℝ  →  Phase  →  ℝ} {Φ : ℝ  →  ℝ  →  Phase  →  Phase}
    {χ : ℝ  →  ℝ} (hα1 : 1 < α) (hα2 : α  ≤  2) (hd0 : 0 ≤ d) (hdα : d ≤ 2-α) (hd : d < 1/2)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) :
    ∃ h₀ : ℝ,0 < h₀ ∧ ∃ C : ℝ,0 ≤ C ∧ ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ →
      ∀ s∈Set.Icc (0:ℝ) T,∀ N : ℕ,
      configL1Norm f s (mshPClamp T h (shellSymmetrisedKernel α χ r f) Φ s : Config N → ℝ) ≤ C*Real.sqrt h*r^d := by
  obtain ⟨h₀,hh₀,C,hC,HM⟩ := indf_M1L2 hα1 hα2 hd0 hdα hd hχ hbase hframe
  refine ⟨h₀,hh₀,C,hC,?_⟩
  intro r h hr hrh hhh s hs N
  have hh : 0 < h := hr.trans_le hrh
  let μ := vlasovMeasure f s
  let q := micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s
  have hsub : s∈profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  have hR : IsRieszExponent α := ⟨hα1,by linarith⟩
  have hprob : ∀ t∈profileTimeInterval T,IsProbabilityMeasure (vlasovMeasure f t) := fun t ht=>msh_mass hbase hframe ht
  haveI : IsProbabilityMeasure μ := hprob s hsub
  have hqm : Measurable (Function.uncurry q) := (indc_micTri_continuous hR hbase hframe hχ hr hs).measurable
  have hsym : ∀ x y,q x y=q y x := mic_tri_symmetric (fun t z z'=>mic_shell_symmetric α χ r f t z z') s
  have hcR : ∀ x,∫ y,q x y ∂μ=0 := fun z=>mic_tri_centre_first hbase.hT hframe hh hprob
      (fun t ht w=>msh_shell_differentiableAt hR hbase hχ hr ht w)
      (fun t ht=>msh_shell_separatelyCentred hR hbase hχ hr ht) hsub
      (fun z'=>msh_shell_hfub hR hbase hframe hχ hr hh hsub z') z
  have hcL (y : Phase) : ∫ x,q x y ∂μ=0 := by simp_rw [hsym _ y]; exact hcR y
  let b := C*Real.sqrt h*r^d
  have hb : 0 ≤ b := by unfold b; positivity
  have hsq : b^2=C^2*h*r^(2*d) := by
    unfold b
    have he : (r^d)^2=r^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]; congr 1; ring
    rw [mul_pow,mul_pow,Real.sq_sqrt hh.le,he]
  have hK : ∫⁻ p : Phase×Phase,ENNReal.ofReal (q p.1 p.2^2) ∂(μ.prod μ) ≤ ENNReal.ofReal (b^2) := by
    change (∫⁻ p,ENNReal.ofReal (Function.uncurry q p^2) ∂(μ.prod μ))≤_
    rw [lintegral_prod _ ((hqm.pow_const 2).ennreal_ofReal.aemeasurable)]
    have H := lintegral_mono (μ:=μ) (fun z=>show (∫⁻ y, ENNReal.ofReal (q z y^2) ∂μ) ≤ ENNReal.ofReal (b^2) by
      rw [hsq]; exact (HM r h s hr hrh hhh hs).1 z)
    exact H.trans_eq (by simp)
  have hI : Integrable (fun p : Phase×Phase=>q p.1 p.2^2) (μ.prod μ) := by
    refine ⟨(hqm.pow_const 2).aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    have he (p : Phase×Phase) : ‖q p.1 p.2^2‖ₑ=ENNReal.ofReal (q p.1 p.2^2) := by rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg _)]
    simp only [he]
    exact hK.trans_lt ENNReal.ofReal_lt_top
  let G (X : Config N) := pairKernelAverage q X
  have hG2 : Integrable (fun X=>G X^2) (Measure.pi fun _ : Fin N=>μ) :=
    (memLp_two_iff_integrable_sq (indc_pairAvg_memLp (N:=N) μ q hqm hI).aestronglyMeasurable).mp
      (indc_pairAvg_memLp (N:=N) μ q hqm hI)
  have H := inda_A0 (N:=N) μ q hqm hI hcL hcR
  have hraw : ∫ p : Phase×Phase,q p.1 p.2^2 ∂(μ.prod μ) ≤ b^2 := by
    have H : ENNReal.ofReal (∫ p : Phase×Phase,q p.1 p.2^2 ∂(μ.prod μ)) ≤ ENNReal.ofReal (b^2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun p=>sq_nonneg _)]; exact hK
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp H
  have hGsq : ∫ X,G X^2 ∂(Measure.pi fun _ : Fin N=>μ) ≤ b^2 := H.trans hraw
  have hGabs : Integrable (fun X=>|G X|^2) (Measure.pi fun _ : Fin N=>μ) := by simp only [sq_abs]; exact hG2
  have hGb : Real.sqrt (∫ X,|G X|^2 ∂(Measure.pi fun _ : Fin N=>μ)) ≤ b := by
    simp only [sq_abs]
    exact (Real.sqrt_le_sqrt hGsq).trans_eq (Real.sqrt_sq hb)
  obtain ⟨_,H'⟩ := mid_row_product_bound (μ:=Measure.pi fun _ : Fin N=>μ) (fun X=>|G X|) (fun _=>1)
    (fun _=>abs_nonneg _) (fun _=>zero_le_one) hGabs (by simp) hb zero_le_one hGb (by simp)
  unfold configL1Norm mshPClamp
  rw [indc_micClamp_of_mem hs]
  change (∫ X,|G X| ∂(Measure.pi fun _ : Fin N=>μ))≤b
  simpa using H'

end RieszChaos.ProofsB
