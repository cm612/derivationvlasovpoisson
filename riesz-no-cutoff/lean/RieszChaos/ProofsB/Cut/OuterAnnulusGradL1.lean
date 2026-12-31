module

public import RieszChaos.ProofsB.Cut.OuterAnnulusGradIntegral
public import RieszChaos.ProofsB.VarSup.ProcessGradL1

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal Interval

theorem cut_outer_annulus_ton {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (g : Phase → ℝ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1) (hs : s ∈ Icc (0:ℝ) T)
    {C : ℝ} (hC : 0 ≤ C) (x : Phase)
    (hg : ∀ y, g y ≤ ∫ u in (0:ℝ)..h, varSupGradBound α C r Φ s x y u)
    {W : Phase → ℝ} (hw : Measurable W) (hw0 : ∀ y, 0 ≤ W y) :
    (∫⁻ y, ENNReal.ofReal (g y * W y) ∂vlasovMeasure f s) ≤
      ∫⁻ u in Ioc (0:ℝ) h, ∫⁻ y, ENNReal.ofReal
        (varSupGradBound α C r Φ s x y u * W y) ∂vlasovMeasure f s ∂volume := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let _ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  let V := fun u y => (shgVis T Φ s r x u).indicator (fun _ => (1:ℝ)) y
  let F := fun u y => C*(r+u)*(r^(-1-α)*V u y + r^(2-α)) * W y
  have hvm : Measurable (fun p : ℝ × Phase => V p.1 p.2) := by
    have hi := (show Measurable (fun _ : ℝ × Phase => (1:ℝ)) from measurable_const).indicator
      (shgVis_joint (r := r) hf.hT hΦ hs' x)
    exact hi
  have hm : Measurable (fun p : ℝ × Phase => ENNReal.ofReal (F p.1 p.2)) := by
    unfold F
    fun_prop
  have he (u : ℝ) (hu : u ∈ Ioc (0:ℝ) h) (y : Phase) :
      F u y = varSupGradBound α C r Φ s x y u * W y := by
    unfold F V varSupGradBound
    rw [shgVis_eq hf.hT hs hh1 (Ioc_subset_Icc_self hu)]
  have he' : (∫⁻ u in Ioc (0:ℝ) h, ∫⁻ y, ENNReal.ofReal (F u y) ∂vlasovMeasure f s ∂volume) =
      ∫⁻ u in Ioc (0:ℝ) h, ∫⁻ y, ENNReal.ofReal
        (varSupGradBound α C r Φ s x y u * W y) ∂vlasovMeasure f s ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp_rw [he u hu]
  rw [← he',lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_mono fun y => ?_
  have hbd := mul_le_mul_of_nonneg_right (hg y) (hw0 y)
  rw [intervalIntegral.integral_of_le hh.le,← integral_mul_const] at hbd
  refine (ENNReal.ofReal_le_ofReal hbd).trans ?_
  by_cases hi : Integrable (fun u => varSupGradBound α C r Φ s x y u * W y)
      (volume.restrict (Ioc 0 h))
  · rw [ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg (varSup_grad_nonneg hC hr Φ s x y hu.1.le) (hw0 y))]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [he u hu]
  · rw [integral_undef hi,ENNReal.ofReal_zero]
    exact zero_le


private theorem varSup_grad_l1_row {α T d C M : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (had : d ≤ 2 - α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hvisit : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ∀ (x : Pos) (b : ℝ), 0 < b →
        vlasovMeasure f s {y : Phase | ‖position (Φ t s y) - x‖ ≤ b} ≤
          ENNReal.ofReal (M * b ^ 3))
    {r h s u : ℝ} (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) T) (hu : u ∈ Ioc (0 : ℝ) h) (x : Phase) :
    (∫⁻ y, ENNReal.ofReal (varSupGradBound α C r Φ s x y u) ∂vlasovMeasure f s) ≤
      ENNReal.ofReal (2 * C * (8 * M + 1) * h * r ^ d) := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have ht' : s + u ∈ profileTimeInterval T := ⟨by linarith [hs.1, hu.1],
    by linarith [hs.2, hu.2]⟩
  let μ := vlasovMeasure f s
  let : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  let E : Set Phase :=
    {y | ‖position (Φ (s+u) s x) - position (Φ (s+u) s y)‖ ≤ 2*r}
  have hm : MeasurableSet E := by
    have hc := flow_two_time_continuous hΦ hs' ht'
    exact ((continuous_const.sub (continuous_fst.comp hc)).norm.measurable measurableSet_Iic)
  have hE : μ E ≤ ENNReal.ofReal (M * (2 * r) ^ 3) := by
    simpa only [μ, E, norm_sub_rev (position (Φ (s+u) s x))] using
      hvisit s hs' (s+u) ht' (position (Φ (s+u) s x)) (2*r) (by positivity)
  have hu0 : 0 ≤ u := hu.1.le
  let a := C * (r+u) * r ^ (-1-α)
  let b := C * (r+u) * r ^ (2-α)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have heq (y : Phase) : ENNReal.ofReal (varSupGradBound α C r Φ s x y u) =
      E.indicator (fun _ => ENNReal.ofReal a) y + ENNReal.ofReal b := by
    by_cases hy : y ∈ E
    · change ENNReal.ofReal (C * (r+u) * (r ^ (-1-α) *
        E.indicator (fun _ => (1 : ℝ)) y + r ^ (2-α))) = _
      rw [indicator_of_mem hy, indicator_of_mem hy, mul_one, mul_add, ENNReal.ofReal_add ha hb]
    · change ENNReal.ofReal (C * (r+u) * (r ^ (-1-α) *
        E.indicator (fun _ => (1 : ℝ)) y + r ^ (2-α))) = _
      rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, zero_add, zero_add]
  change (∫⁻ y, ENNReal.ofReal (varSupGradBound α C r Φ s x y u) ∂μ) ≤ _
  simp_rw [heq]
  rw [lintegral_add_right _ measurable_const, lintegral_indicator hm, setLIntegral_const,
    lintegral_const, measure_univ, mul_one]
  refine (show ENNReal.ofReal a * μ E + ENNReal.ofReal b ≤
    ENNReal.ofReal a * ENNReal.ofReal (M * (2 * r) ^ 3) + ENNReal.ofReal b by gcongr).trans ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (by positivity) hb]
  apply ENNReal.ofReal_le_ofReal
  have hp : r ^ (-1-α) * r ^ (3 : ℕ) = r ^ (2-α) := by
    rw [← Real.rpow_natCast r, ← Real.rpow_add hr]
    norm_num
    congr 1
    ring
  have he : a * (M * (2*r)^3) + b = C * (r+u) * (8*M+1) * r ^ (2-α) := by
    dsimp [a, b]
    linear_combination (8 * C * (r+u) * M) * hp
  rw [he]
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hru : r + u ≤ 2*h := by linarith [hu.2]
  have hdle : r ^ (2-α) ≤ r ^ d :=
    Real.rpow_le_rpow_of_exponent_ge hr (hrh.trans hh1) had
  calc
    _ ≤ C * (2*h) * (8*M+1) * r ^ d  := by gcongr <;> positivity
    _ = _ := by ring

/-- The integrated gradient majorant has uniformly small row mass. -/
theorem cut_outer_annulus_grad_l1 {α T d : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (_hd : 0 < d) (_hd2 : d < 1/2) (had : d ≤ 2-α)
    (hα₂ : α ≤ 2) :
    ∃ H : ℝ, 0 < H ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ H →
      s ∈ Icc (0 : ℝ) T → ∀ x : Phase,
        (∫⁻ y, ENNReal.ofReal (cut_outer_annulus_grad T h α χ a r f Φ s x y) ∂vlasovMeasure f s) ≤
          ENNReal.ofReal (C * h ^ 2 * r ^ d) := by
  obtain ⟨H, hH, C, hC, hgrad⟩ := cut_outer_annulus_grad_integral hf hα hα₂ hχ hΦ
  obtain ⟨M, hM, hvisit⟩ := shl_one_radius_bound hf hΦ
  let K := 2 * C * (8 * M + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min H 1, lt_min hH zero_lt_one, K, hK, ?_⟩
  intro a r h s ha har hra hrh hh hs x
  have hr : 0 < r := ha.trans_le har
  have hhH := hh.trans (min_le_left H 1)
  have hh1 := hh.trans (min_le_right H 1)
  have hhpos := hr.trans_le hrh
  have hton := cut_outer_annulus_ton hf (cut_outer_annulus_grad T h α χ a r f Φ s x) hΦ hr hhpos hh1 hs hC x
    (hgrad a r h s ha har hra hrh hhH hs x) (W := fun _ => 1) measurable_const (fun _ => zero_le_one)
  simp only [mul_one] at hton
  refine hton.trans ?_
  calc
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) h, ENNReal.ofReal (K * h * r ^ d) ∂volume :=
      setLIntegral_mono' measurableSet_Ioc fun u hu =>
        varSup_grad_l1_row hf hΦ had hC hM hvisit hr hrh hh1 hs hu x
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end RieszChaos.ProofsB
