module

public import RieszChaos.ProofsB.Cut.OuterAnnulusGradL1
public import RieszChaos.ProofsB.VarSup.ProcessGradW

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal Interval

variable {α T d : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase}

private theorem varSup_grad_w_row {μ : Measure Phase} {A : Set Phase}
    (hA : MeasurableSet A) {W : Phase → ℝ} (hm : Measurable W)
    (hw : ∀ y, 0 ≤ W y) {a b c U V : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hU : (∫⁻ y, ENNReal.ofReal (A.indicator W y) ∂μ) ≤ ENNReal.ofReal U)
    (hV : (∫⁻ y, ENNReal.ofReal (W y) ∂μ) ≤ ENNReal.ofReal V)
    (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) :
    (∫⁻ y, ENNReal.ofReal (a * (b * A.indicator (fun _ => (1 : ℝ)) y + c) * W y) ∂μ) ≤
      ENNReal.ofReal (a * b * U + a * c * V) := by
  have heq (y : Phase) :
      a * (b * A.indicator (fun _ => (1 : ℝ)) y + c) * W y =
        a * b * A.indicator W y + a * c * W y := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
      ring
  have hp (y : Phase) :
      ENNReal.ofReal (a * (b * A.indicator (fun _ => (1 : ℝ)) y + c) * W y) =
        ENNReal.ofReal (a*b) * ENNReal.ofReal (A.indicator W y) +
          ENNReal.ofReal (a*c) * ENNReal.ofReal (W y) := by
    rw [heq, ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg ha hb) (indicator_nonneg (fun y _ => hw y) y))
      (mul_nonneg (mul_nonneg ha hc) (hw y)),
      ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul (mul_nonneg ha hc)]
  simp_rw [hp]
  have hmA : Measurable (fun y => ENNReal.ofReal (a*b) *
      ENNReal.ofReal (A.indicator W y)) :=
    measurable_const.mul (hm.indicator hA).ennreal_ofReal
  rw [lintegral_add_left hmA,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ENNReal.ofReal (a * b) * ENNReal.ofReal U +
        ENNReal.ofReal (a * c) * ENNReal.ofReal V :=
      add_le_add (mul_le_mul_right hU _) (mul_le_mul_right hV _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg ha hb), ← ENNReal.ofReal_mul (mul_nonneg ha hc),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem varSup_grad_w_time {h d a b : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ u in Ioc (0 : ℝ) h, ENNReal.ofReal (a * u ^ (-1 + d) + b)) ≤
      ENNReal.ofReal (a / d + b) := by
  have hI := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := h)
    (r := -1 + d) (by linarith : -1 < -1 + d)
  have hI' := hI.1
  have hnn : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) h)), 0 ≤ a * u ^ (-1 + d) + b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Ioc (0 : ℝ) h)
    exact add_nonneg (mul_nonneg ha (Real.rpow_nonneg hu.1.le _)) hb
  have hconv := ofReal_integral_eq_lintegral_ofReal
    ((hI'.const_mul a).add (integrable_const b)) hnn
  simp only [Pi.add_apply] at hconv
  rw [← hconv,
    integral_add (hI'.const_mul a) (integrable_const b), integral_const_mul, integral_const,
    measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_eq_mul,
    ← intervalIntegral.integral_of_le hh.le, integral_rpow (.inl (by linarith : -1 < -1+d)),
    show (-1+d+1 : ℝ) = d by ring, Real.zero_rpow hd.ne', sub_zero]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.rpow_le_one hh.le hh1 hd.le
  calc
    _ ≤ a * (1 / d) + 1 * b :=
      add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hd.le) ha)
        (mul_le_mul_of_nonneg_right hh1 hb)
    _ = _ := by ring

/-- Positive shell gain for the spatially weighted gradient. -/
theorem cut_outer_annulus_grad_weighted (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hΦ : IsVlasovFrame α T f Φ)
    (hd : 0 < d) (hd2 : d < 1 / 2) (had : d ≤ 2 - α)
    (hα₂ : α ≤ 2) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ 1 → r ≤ h → h ≤ h₀ → s ∈ Icc (0 : ℝ) T →
        ∀ (zi : Phase) (ζ : Pos),
        (0 < d → ∫⁻ zj, ENNReal.ofReal (cut_outer_annulus_grad T h α χ a r f Φ s zi zj *
            ‖rieszKernel α (position zj - ζ)‖) ∂(vlasovMeasure f s)
              ≤ ENNReal.ofReal (C * r ^ d)) ∧
        (d = 0 → ∫⁻ zj, ENNReal.ofReal (cut_outer_annulus_grad T h α χ a r f Φ s zi zj *
            ‖rieszKernel α (position zj - ζ)‖) ∂(vlasovMeasure f s)
              ≤ ENNReal.ofReal (C * (1 + |Real.log r|))) := by
  obtain ⟨H, hH, B, hB, hb⟩ := cut_outer_annulus_grad_integral hf hα hα₂ hχ hΦ
  obtain ⟨J, hJ, D, hD, hj⟩ := shl_M2_weighted (χ := χ) hα.1
    (by linarith : α ≤ 2) hd.le had hd2 hf hΦ
  obtain ⟨M, hM, hm⟩ := varSup_aux_row hf hα
  refine ⟨min (min H J) 1, lt_min (lt_min hH hJ) (by norm_num), B * D / d + B * 2 * M,
    by positivity, ?_⟩
  intro a r h s ha har hra hr1 hrh hh hs x ζ
  have hr : 0 < r := ha.trans_le har
  refine ⟨fun _ => ?_, fun eq => (hd.ne' eq).elim⟩
  have hhH := hh.trans ((min_le_left _ _).trans (min_le_left H J))
  have hhJ := hh.trans ((min_le_left _ _).trans (min_le_right H J))
  have hh1 := hh.trans (min_le_right _ _)
  have hh0 := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  let W (y : Phase) := ‖rieszKernel α (position y - ζ)‖
  have hW : Measurable W :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).norm
  obtain ⟨hi, hI⟩ := hm s hs' ζ
  have hWint : (∫⁻ y, ENNReal.ofReal (W y) ∂μ) ≤ ENNReal.ofReal M := by
    dsimp [W, μ, position]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hI
  refine (cut_outer_annulus_ton hf (cut_outer_annulus_grad T h α χ a r f Φ s x) hΦ hr hh0 hh1 hs hB x
    (hb a r h s ha har hra hrh hhH hs x) hW (fun _ => norm_nonneg _)).trans ?_
  have hfactor : 0 ≤ r ^ d := by positivity
  have hrow : (∫⁻ u in Ioc (0 : ℝ) h, ∫⁻ y,
      ENNReal.ofReal (varSupGradBound α B r Φ s x y u * W y) ∂μ) ≤
        ∫⁻ u in Ioc (0 : ℝ) h, ENNReal.ofReal (r ^ d) *
          ENNReal.ofReal (B * D * u ^ (-1 + d) + B * 2 * M) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Ioc (0 : ℝ) h)
    have hsu : s + u ∈ profileTimeInterval T := ⟨by linarith [hs.1, hu.1],
      by linarith [hs.2, hu.2]⟩
    let A : Set Phase := {y | ‖position (Φ (s + u) s x) - position (Φ (s + u) s y)‖ ≤ 2 * r}
    have hA : MeasurableSet A := measurableSet_le
      (continuous_const.sub (continuous_fst.comp
        (flow_two_time_continuous hΦ hs' hsu))).norm.measurable measurable_const
    have hu0 : 0 < u := hu.1
    have hrow' := varSup_grad_w_row hA hW (fun _ => norm_nonneg _)
      (show 0 ≤ B * (r + u) by positivity) (show 0 ≤ r ^ (-1-α) by positivity)
      (show 0 ≤ r ^ (2-α) by positivity)
      (hj r h s u hr hrh hh0 hhJ hs hu.1.le hu.2 ζ x) hWint (by positivity) hM
    refine hrow'.trans ?_
    rw [← ENNReal.ofReal_mul hfactor]
    apply ENNReal.ofReal_le_ofReal
    have hru : 0 < r + u := by positivity
    have hpow : (r + u) ^ (-1 + d) ≤ u ^ (-1 + d) :=
      Real.rpow_le_rpow_of_nonpos hu.1 (by linarith) (by linarith)
    have hexp : r ^ (2 - α) ≤ r ^ d := Real.rpow_le_rpow_of_exponent_ge hr hr1 had
    have hrExp : r ^ (-1 - α) * r ^ 3 = r ^ (2 - α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    have hruExp : (r+u) * (r+u) ^ (-2 + d) = (r+u) ^ (-1+d) := by
      rw [mul_comm, ← Real.rpow_add_one hru.ne']
      congr 1
      ring
    calc
      _ = B * D * ((r+u) * (r+u) ^ (-2+d)) * (r ^ (-1-α) * r^3) +
          B * (r+u) * r ^ (2-α) * M := by ring
      _ ≤ B * D * u ^ (-1+d) * r ^ d + B * 2 * r ^ d * M := by
        rw [hrExp, hruExp]
        refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
          hexp (by positivity) (by positivity)) ?_
        gcongr
        linarith [hu.2]
      _ = _ := by ring
  refine hrow.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity),
    mul_comm (ENNReal.ofReal (B * D / d + B * 2 * M))]
  exact mul_le_mul_right (varSup_grad_w_time hh0 hh1 hd (show 0 ≤ B * D by positivity)
    (show 0 ≤ B * 2 * M by positivity)) _

end RieszChaos.ProofsB
