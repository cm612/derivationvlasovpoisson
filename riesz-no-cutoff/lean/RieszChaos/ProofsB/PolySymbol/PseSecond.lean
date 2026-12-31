module

public import RieszChaos.ProofsB.Cut.SymbolSecond
public import RieszChaos.ProofsB.PolySymbol.PseWeight

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 680000 in
/-- The regularised second row moment under the mixture sampling law, with
a constant uniform in particle number and over all symbols satisfying the
same polynomial difference bound. -/
theorem pse_symbol_reg_second (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {k : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ a : ℝ → Phase → Pos,
      (∀ s ∈ profileTimeInterval D.T, ∀ z w : Phase,
        ‖a s z - a s w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k) →
      ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ s ∈ profileTimeInterval D.T, ∀ z,
        (∫⁻ w, ENNReal.ofReal (cut_symbol_reg a χ R s z w ^ 2)
          ∂vlasovMeasure (D.F N) s) ≤
          ENNReal.ofReal ((A * R ^ (-(1 : ℝ) / 2)) ^ 2 * (japaneseBracket z ^ k) ^ 2) := by
  obtain ⟨C, hC, hweight⟩ := pse_polynomial_weight D hmix (2*k)
  obtain ⟨G, hG, hGi⟩ := cut_asm_mix_bracket_moment D hmix (2*k)
  obtain ⟨_, _, hDensity⟩ := cut_mix_density_bracket D hmix 0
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
  intro N hN a hSym R hR hR₁ s hs z
  let μ := vlasovMeasure (D.F N) s
  obtain ⟨hgm, hmoment⟩ := hGi N hN s hs
  have hgz := hg₀ z
  have hU := bkAnn_measurable R
  have hn := cut_source_weighted_row (f := D.F N) (s := s)
    (D.meas N hN s hs) (fun z => (hDensity N s hs z).1)
    hg hW hU (V := fun _ => 1) measurable_const (hweight N s hs) z
  simp only [mul_one] at hn
  have hu : (∫⁻ y : Pos, bkAnn R y) ≤ ENNReal.ofReal (R⁻¹ * L) := by
    rw [ENNReal.ofReal_mul (by positivity),show ENNReal.ofReal L = ∫⁻ x, bkOutW x from
      ENNReal.ofReal_toReal bk_outW_integral_lt_top.ne]
    exact bk_annulus_lintegral hR hR₁
  have hfar : (∫⁻ w, ENNReal.ofReal (g w) ∂μ) ≤ ENNReal.ofReal (R⁻¹*G) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgm (ae_of_all _ hg₀)]
    exact ENNReal.ofReal_le_ofReal (hmoment.trans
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

#print axioms pse_symbol_reg_second

end RieszChaos.ProofsB
