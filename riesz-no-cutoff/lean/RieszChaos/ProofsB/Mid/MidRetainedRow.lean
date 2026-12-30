module

public import RieszChaos.ProofsB.Mid.MidN8ForceActual
public import RieszChaos.ProofsB.Mid.MidActualAClamped

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The retained raw annulus is pointwise dominated by the sharp
outer cut at c, including the soft cutoff transition and low speeds. -/
theorem mid_retained_norm_le_outer {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {c B ν : ℝ} (hc : 0<c) (hB : c ≤ B) (hν : 0<ν) (z z' : Phase) :
    ‖midAnnulusRaw α χ c B ν z z'‖ ≤ ‖ind_Kout α c (z.1-z'.1)‖ := by
  change ‖N2.cutFactor χ B c ν (z.1-z'.1) (z.2-z'.2) • rieszKernel α (z.1-z'.1)‖ ≤ _
  by_cases hY : ‖z.1-z'.1‖ ≤ c
  · rw [N2.cutFactor_eq_zero_of_le_c hχ (hc.trans_le hB) hc hB hY,zero_smul,norm_zero]
    exact norm_nonneg _
  · unfold ind_Kout ind_Kin
    rw [if_neg hY,sub_zero,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (N2.cutFactor_abs_le_one hχ (hc.trans_le hB) hc hν hB _ _)

/-- N9 retained instantaneous force: its actual centered second row
has sharp c^(-1/2+d) scaling, uniformly in the fixed source and time,
with no assumption about the absolute velocity of that source. -/
theorem mid_retained_second_row {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 1<α) (hd : 0 ≤ d) (hd2 : d<1/2) (hαd : α ≤ 2-d)
    (h : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ s∈profileTimeInterval T,∀ c B ν : ℝ,0<c→c ≤ 1→c ≤ B→0<ν→∀ z : Phase,
      ∫ z',‖midAnnulusRaw α χ c B ν z z'-midAnnulusMean α χ c B ν f s z‖^2 ∂(vlasovMeasure f s)
         ≤ C*c^(-1+2*d) := by
  obtain ⟨M,hMfinite,hM⟩ := inddb_spatial_unif h
  obtain ⟨Cr,hCr,hr⟩ := mid_annulus_real_nonneg d α hα hd hd2 hαd
  let C := max M.toReal 0*Cr+1
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro s hs c B ν hc hc1 hcB hν z
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := h.isProbabilityMeasure_vlasovMeasure hframe hs
  let F (z' : Phase) := midAnnulusRaw α χ c B ν z z'
  let O (z' : Phase) := ind_Kout α c (z.1-z'.1)
  have hfm := (h.schwartz.contDiff s hs).continuous.measurable
  have hOen : ∫⁻ z',ENNReal.ofReal (‖O z'‖^2) ∂μ ≤ ENNReal.ofReal (C*c^(-1+2*d)) :=
    mid_kout_spatial_explicit α d hα hd hd2 hαd f s M.toReal Cr hfm
      (fun u=>by rw [ENNReal.ofReal_toReal hMfinite]; exact hM s hs u) inferInstance hCr hr c hc hc1 z.1
  have hFm : Measurable F := by
    have H := (mid_annulus_raw_continuous hα hχ hc hcB hν).measurable.comp
      (measurable_const.prodMk measurable_id : Measurable (fun z' : Phase=>(z,z')))
    convert H using 1 <;> rfl
  have hFbd (z' : Phase) : ‖F z'‖ ≤ ‖O z'‖ := mid_retained_norm_le_outer hχ hc hcB hν z z'
  have hF2en : ∫⁻ z',ENNReal.ofReal (‖F z'‖^2) ∂μ ≤ ENNReal.ofReal (C*c^(-1+2*d)) :=
    (lintegral_mono (fun z'=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hFbd z') 2))).trans hOen
  let D := Real.sqrt (c^(-(2*α)))
  have hDb (z' : Phase) : ‖F z'‖ ≤ D := by
    have hO2 : ‖O z'‖^2 ≤ c^(-(2*α)) := by
      unfold O
      rw [indeb_kout_sq α c hc]
      split_ifs with H
      · exact Real.rpow_le_rpow_of_nonpos hc H.le (by linarith)
      · positivity
    exact (hFbd z').trans ((Real.sqrt_sq (norm_nonneg (O z'))).symm.le.trans (Real.sqrt_le_sqrt hO2))
  have hFI : Integrable F μ := (integrable_const D).mono' hFm.aestronglyMeasurable (ae_of_all _ hDb)
  have hF2 : Integrable (fun z'=>‖F z'‖^2) μ :=
    (integrable_const (D^2)).mono' (hFm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z'=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hDb z') 2)
  have hraw : ∫ z',‖F z'‖^2 ∂μ ≤ C*c^(-1+2*d) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z'=>sq_nonneg _) hF2.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hF2en
  have hmean : ∫ z',F z' ∂μ=midAnnulusMean α χ c B ν f s z :=
    densityPackage_vlasov_integral h.toC2 hs F
  rw [←hmean]
  change (∫ z',‖F z'-(∫ y,F y ∂μ)‖^2 ∂μ) ≤ _
  rw [mid_centered_vector_row F hFI hF2]
  exact (sub_le_self _ (sq_nonneg _)).trans hraw

end RieszChaos.ProofsB
