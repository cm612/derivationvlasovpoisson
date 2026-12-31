module

public import RieszChaos.Proofs.BeKernel

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal

theorem cut_coul_reg_le (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (y : Pos) :
    ‖regularisedKernel 2 χ R y‖ ≤ ‖rieszKernel 2 y‖ := by
  have hc := div_nonneg (norm_nonneg y) hR.le
  unfold regularisedKernel
  rw [ite_eq_left hR,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hχ.le_one hc))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ.nonneg hc))

set_option maxHeartbeats 650000 in
theorem cut_coul_outer_force_row {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ s ∈ profileTimeInterval T,
      ∀ x : Phase, [IsProbabilityMeasure (vlasovMeasure f s)] →
        (∫ w : Phase, ‖regularisedForceKernel 2 χ R f s x w‖^2 ∂vlasovMeasure f s) ≤
          D * R^(-1:ℝ) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  obtain ⟨C,hC,H⟩ := bk_Kb_row hf hα le_rfl
  obtain ⟨E,hE,HE⟩ := bk_Ks_row hf hα le_rfl
  have hC₀ : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  have hE₀ : 0 ≤ E.toReal := ENNReal.toReal_nonneg
  refine ⟨2*C.toReal+2*(E.toReal+1)^2,by positivity,?_⟩
  intro R hR hR₁ s hs x hμ
  let _ := hμ
  let μ := vlasovMeasure f s
  let K := regularisedKernel 2 χ R
  let F := fun w : Phase => K (position x-position w)
  let field := regularisedRieszField 2 χ R f s (position x)
  have hKm := pr_regKernel_measurable (α := 2) hχ hR
  have hKb := pr_regKernel_bound hα hχ hR
  have hFm : Measurable F := hKm.comp (measurable_const.sub measurable_fst)
  have hF₂ : Integrable (fun w => ‖F w‖^2) μ := by
    refine (integrable_const ((R^(-(2:ℝ)))^2)).mono' (hFm.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hKb _) _
  have hFbound : (∫ w, ‖F w‖^2 ∂μ) ≤ C.toReal*R^(-1:ℝ) := by
    rw [Real.rpow_neg_one]
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀ (inv_nonneg.mpr hR.le))).1
    rw [ofReal_integral_eq_lintegral_ofReal hF₂ (ae_of_all _ fun _ => sq_nonneg _),
      ENNReal.ofReal_mul hC₀,ENNReal.ofReal_toReal hC.ne]
    refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ _)).trans
      (H R hR hR₁ s hs (position x))
    let y := position x - position w
    change ‖K y‖ ≤ ‖bkKb 2 R y‖
    by_cases hy : R < ‖y‖
    · simpa only [bkKb,ite_eq_left hy] using cut_coul_reg_le χ hχ hR y
    · unfold K
      rw [regularisedKernel_eq_zero_of_norm_le hχ hR (le_of_not_gt hy),norm_zero]
      exact norm_nonneg _
  have hFI : Integrable (fun w => ‖F w‖) μ := by
    refine (integrable_const (R^(-(2:ℝ)))).mono' hFm.norm.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hKb _
  have hF₁ : (∫ w, ‖F w‖ ∂μ) ≤ E.toReal+1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ E.toReal+1)).1
    rw [ofReal_integral_eq_lintegral_ofReal hFI (ae_of_all _ fun _ => norm_nonneg _),
      ENNReal.ofReal_add hE₀ zero_le_one,ENNReal.ofReal_toReal hE.ne,ENNReal.ofReal_one]
    let g := fun w : Phase => ENNReal.ofReal ‖bkKs 2 1 (position x-position w)‖
    have hm : Measurable g := (bk_Ks_measurable 2 1).comp (measurable_const.sub measurable_fst)
    calc
      _ ≤ ∫⁻ w, g w + 1 ∂μ := by
        apply lintegral_mono
        intro w
        let y := position x-position w
        by_cases hy : ‖y‖ ≤ 1
        · apply le_add_right
          change ENNReal.ofReal ‖K y‖ ≤ ENNReal.ofReal ‖bkKs 2 1 y‖
          exact ENNReal.ofReal_le_ofReal (by
            simpa only [bkKs,ite_eq_left hy] using cut_coul_reg_le χ hχ hR y)
        · apply le_add_left
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          exact (cut_coul_reg_le χ hχ hR y).trans
            ((pr_norm_riesz_le hα y).trans (Real.rpow_le_one_of_one_le_of_nonpos
              (le_of_lt (lt_of_not_ge hy)) (by norm_num)))
      _ = (∫⁻ w, g w ∂μ) + 1 := by rw [lintegral_add_left hm]; simp
      _ ≤ _ := by
        have hb := HE 1 zero_lt_one le_rfl s hs (position x)
        rw [ENNReal.ofReal_one,mul_one] at hb
        exact add_le_add hb le_rfl
  have hfield : ‖field‖ ≤ E.toReal+1 := by
    have heq : (∫ w, F w ∂μ) = field := by
      unfold μ
      rw [pr_vlasov_integral hf.toC2 hs]
      exact pr_fubini_bounded hf.toC2 hs hKm hKb (position x)
    rw [← heq]
    exact (norm_integral_le_integral_norm _).trans hF₁
  have hInt : Integrable (fun w => 2*(‖F w‖^2 + ‖field‖^2)) μ :=
    (hF₂.add (integrable_const _)).const_mul (2:ℝ)
  have hb (w : Phase) : ‖F w-field‖^2 ≤ 2*(‖F w‖^2 + ‖field‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖F w‖-‖field‖)]
  have hFc : Integrable (fun w => ‖F w-field‖^2) μ := hInt.mono'
    ((hFm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb w)
  change (∫ w, ‖F w-field‖^2 ∂μ) ≤ _
  refine (integral_mono hFc hInt hb).trans ?_
  rw [integral_const_mul,integral_add hF₂ (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul]
  have hRinv : 1 ≤ R^(-1:ℝ) := by
    rw [Real.rpow_neg_one,← one_div]
    exact (one_le_div hR).2 hR₁
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hfield 2
  have hl := mul_le_mul_of_nonneg_left hRinv (sq_nonneg (E.toReal+1))
  nlinarith [hFbound,hsquare,hl]

end RieszChaos.ProofsB
