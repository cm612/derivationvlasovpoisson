module

public import RieszChaos.ProofsB.Cut.SymbolReg
public import RieszChaos.ProofsB.Cut.SourcePolynomial

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal

theorem cut_symbol_reg_point {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (y : Pos) :
    ENNReal.ofReal (‖regularisedKernel 2 χ R y‖ ^ 2) ≤ bkAnn R y + 1 := by
  have h : ‖regularisedKernel 2 χ R y‖ ≤ ‖bkKb 2 R y‖ := by
    by_cases hy : R < ‖y‖
    · simpa only [bkKb,ite_eq_left hy] using cut_coul_reg_le χ hχ hR y
    · rw [regularisedKernel_eq_zero_of_norm_le hχ hR (le_of_not_gt hy),norm_zero]
      exact norm_nonneg _
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)).trans
    ((bk_Kb_sq_le (show IsRieszExponent (2:ℝ) by constructor <;> norm_num) le_rfl hR y).trans
      (add_le_add le_rfl (bkOut_le_one _)))

set_option maxHeartbeats 680000 in
theorem cut_symbol_reg_second {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {a : ℝ → Phase → Pos} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hSym : ∀ s ∈ profileTimeInterval T, ∀ z w : Phase,
      ‖a s z - a s w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ s ∈ profileTimeInterval T, ∀ z,
      (∫⁻ w, ENNReal.ofReal (cut_symbol_reg a χ R s z w ^ 2) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal ((A*R^(-(1:ℝ)/2))^2 * (japaneseBracket z ^ k)^2) := by
  obtain ⟨C,hC,hweight⟩ := cut_source_polynomial_weight hf (2*k)
  obtain ⟨G,hG,hGi⟩ := cut_repeat_sym_mark_moment hf (2*k)
  let g := fun z => japaneseBracket z ^ (2*k)
  let W := cut_chart_weight C
  let c := (∫⁻ v : Pos, W v).toReal
  have hg : Measurable g := by
    apply Continuous.measurable
    unfold g japaneseBracket phaseNormSq
    fun_prop
  have hg₀ (z : Phase) : 0 ≤ g z := pow_nonneg (japaneseBracket_pos z).le _
  have hW : Measurable W := cut_chart_weight_meas C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hci : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal c := (ENNReal.ofReal_toReal hwf.ne).ge
  let L := (∫⁻ x, bkOutW x).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  refine ⟨M * Real.sqrt (L*c+G),by positivity,?_⟩
  intro R hR hR₁ s hs z
  let μ := vlasovMeasure f s
  have hgm : Integrable g μ := cut_repeat_sym_mark_integrable hf hs (2*k)
  have hgz := hg₀ z
  have hU := bkAnn_measurable R
  have hn := cut_source_weighted_row (f := f) (s := s)
    (hf.schwartz.contDiff s hs).continuous.measurable (fun z => (hf.positive s hs z).le)
    hg hW hU (V := fun _ => 1) measurable_const (hweight s hs) z
  simp only [mul_one] at hn
  have hu : (∫⁻ y : Pos, bkAnn R y) ≤ ENNReal.ofReal (R⁻¹ * L) := by
    rw [ENNReal.ofReal_mul (by positivity),show ENNReal.ofReal L = ∫⁻ x, bkOutW x from
      ENNReal.ofReal_toReal bk_outW_integral_lt_top.ne]
    exact bk_annulus_lintegral hR hR₁
  have hfar : (∫⁻ w, ENNReal.ofReal (g w) ∂μ) ≤ ENNReal.ofReal (R⁻¹*G) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgm (ae_of_all _ hg₀)]
    exact ENNReal.ofReal_le_ofReal ((hGi s hs).trans
      (le_mul_of_one_le_left hG (one_le_inv₀ hR |>.mpr hR₁)))
  let U := fun w => ENNReal.ofReal (g w) * bkAnn R (position z-position w)
  have hr : Measurable U := hg.ennreal_ofReal.mul (hU.comp (measurable_const.sub measurable_fst))
  have hb : (∫⁻ w, U w ∂μ) ≤ ENNReal.ofReal (R⁻¹*L) * ENNReal.ofReal c :=
    hn.trans (mul_le_mul' hu hci)
  have he (x : Phase) : (japaneseBracket x ^ k)^2 = g x := by
    unfold g
    rw [← pow_mul,mul_comm k]
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (M^2*g z) * (U w + ENNReal.ofReal (g w)) ∂μ := by
      refine lintegral_mono fun w => ?_
      have hw := hg₀ w
      have hl : |cut_symbol_reg a χ R s z w| ≤
          (M*japaneseBracket z^k*japaneseBracket w^k)*‖regularisedKernel 2 χ R (position z-position w)‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hSym s hs z w) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hl 2
      simp only [sq_abs,mul_pow,he] at hsq
      refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),mul_assoc]
      refine mul_le_mul' le_rfl ?_
      simpa only [U,mul_add,mul_one] using
        mul_le_mul' (le_refl (ENNReal.ofReal (g w))) (cut_symbol_reg_point hχ hR (position z-position w))
    _ ≤ ENNReal.ofReal (M^2*g z) *
        (ENNReal.ofReal (R⁻¹*L) * ENNReal.ofReal c + ENNReal.ofReal (R⁻¹*G)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hr]
      exact mul_le_mul' le_rfl (add_le_add hb hfar)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity),he,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
        ← Real.rpow_mul_natCast hR.le,show (-(1:ℝ)/2)*((2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
      congr 1
      ring

end RieszChaos.ProofsB
