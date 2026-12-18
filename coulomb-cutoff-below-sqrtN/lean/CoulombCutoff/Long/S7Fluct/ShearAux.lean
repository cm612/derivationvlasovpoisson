module

public import CoulombCutoff.Long.S1Intro.FluctDefs
public import CoulombCutoff.Infra.Fluct.GaussianProcess
public import CoulombCutoff.Long.S7Fluct.Adjoint
public import CoulombCutoff.Long.S7Fluct.LinFluctAux

/-!
# Auxiliary lemmas for the shear on `H^{-r}` (rev3 §7, B.7.7)

The weight comparison `(vShear h id)_# hNegWeight r ≤ (1+|h|)^{2r} hNegWeight r` for `r ≥ 0`, which
makes `u ↦ u ∘ vShear h id` a bounded operator on `HNeg r` (support for `hNegVShear_clm`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Pointwise comparison of the weights under the shear (`r ≥ 0`). -/
theorem hNegWeight_density_shear_le {r : ℝ} (hr : 0 ≤ r) (h : ℝ) (η : Phase) :
    (1 + phaseNormSq (vShear (-h) id η)) ^ (-r) ≤
      ((1 + |h|) ^ r) ^ 2 * (1 + phaseNormSq η) ^ (-r) := by
  set ξ := vShear (-h) id η with hξ
  have hη : η = vShear h id ξ := by
    simp [hξ, vShear]
  have h1 : phaseNormSq η ≤ (1 + |h|) ^ 2 * phaseNormSq ξ := by
    rw [hη]
    unfold phaseNormSq vShear
    simp only [id]
    set a := ‖ξ.1‖
    set b := ‖ξ.2‖
    have ht : ‖ξ.2 + h • ξ.1‖ ≤ b + |h| * a := by
      calc ‖ξ.2 + h • ξ.1‖ ≤ ‖ξ.2‖ + ‖h • ξ.1‖ := norm_add_le _ _
        _ = b + |h| * a := by rw [norm_smul, Real.norm_eq_abs]
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hH : 0 ≤ |h| := abs_nonneg _
    have : ‖ξ.2 + h • ξ.1‖ ^ 2 ≤ (b + |h| * a) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht 2
    nlinarith [mul_nonneg hH (sq_nonneg (a - b)), mul_nonneg hH (sq_nonneg b), sq_nonneg |h|,
      mul_nonneg (sq_nonneg |h|) (sq_nonneg b)]
  have h2 : 1 + phaseNormSq η ≤ (1 + |h|) ^ 2 * (1 + phaseNormSq ξ) := by
    have : (1 : ℝ) ≤ (1 + |h|) ^ 2 := by nlinarith [abs_nonneg h]
    nlinarith
  have hp : 0 < 1 + phaseNormSq ξ := by
    unfold phaseNormSq; positivity
  have hq : 0 < 1 + phaseNormSq η := by
    unfold phaseNormSq; positivity
  have h3 : (1 + phaseNormSq η) ^ r ≤ ((1 + |h|) ^ 2 * (1 + phaseNormSq ξ)) ^ r :=
    Real.rpow_le_rpow hq.le h2 hr
  rw [Real.mul_rpow (by positivity) hp.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_neg hp.le,
    Real.rpow_neg hq.le]
  push_cast at h3 ⊢
  rw [mul_comm r 2]
  have hP : 0 < (1 + phaseNormSq ξ) ^ r := Real.rpow_pos_of_pos hp _
  have hQ : 0 < (1 + phaseNormSq η) ^ r := Real.rpow_pos_of_pos hq _
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hP hQ]
  linarith

/-- `vShear h id` and `vShear (-h) id` are mutually inverse. -/
theorem vShear_neg_vShear (h : ℝ) (z : Phase) : vShear (-h) id (vShear h id z) = z := by
  simp [vShear]

/-- `vShear h id` is a measurable map of `Phase`. -/
theorem measurable_vShear_id (h : ℝ) : Measurable (vShear h (id : Pos → Pos) : Phase → Phase) :=
  (measurePreserving_vShear h (G := (id : Pos → Pos)) measurable_id).measurable

/-- The shear pushes the weight forward to a measure bounded by `(1+|h|)^{2r}` times the weight. -/
theorem map_hNegWeight_shear_le {r : ℝ} (hr : 0 ≤ r) (h : ℝ) :
    (hNegWeight r).map (vShear h id) ≤
      ENNReal.ofReal (((1 + |h|) ^ r) ^ 2) • hNegWeight r := by
  have hmp := measurePreserving_vShear h (G := (id : Pos → Pos)) measurable_id
  have hmeas : ∀ (c : ℝ), Measurable (fun ξ : Phase => ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-c))) := by
    intro c
    refine ENNReal.measurable_ofReal.comp ?_
    unfold phaseNormSq
    fun_prop
  refine Measure.le_iff.2 fun s hs => ?_
  · rw [Measure.map_apply (measurable_vShear_id h) hs, smul_apply, hNegWeight,
      withDensity_apply _ hs, withDensity_apply _ ((measurable_vShear_id h) hs)]
    rw [← lintegral_indicator ((measurable_vShear_id h) hs)]
    have hg : Measurable (s.indicator (fun η : Phase =>
        ENNReal.ofReal ((1 + phaseNormSq (vShear (-h) id η)) ^ (-r)))) := by
      refine Measurable.indicator ?_ hs
      refine ENNReal.measurable_ofReal.comp ?_
      have : Measurable (vShear (-h) (id : Pos → Pos) : Phase → Phase) := measurable_vShear_id _
      unfold phaseNormSq
      fun_prop
    have key : ∀ ξ : Phase, (vShear h id ⁻¹' s).indicator
        (fun ξ => ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r))) ξ =
        s.indicator (fun η : Phase =>
          ENNReal.ofReal ((1 + phaseNormSq (vShear (-h) id η)) ^ (-r))) (vShear h id ξ) := by
      intro ξ
      by_cases hξ : vShear h id ξ ∈ s
      · rw [Set.indicator_of_mem (by exact hξ), Set.indicator_of_mem hξ, vShear_neg_vShear]
      · rw [Set.indicator_of_notMem (by exact hξ), Set.indicator_of_notMem hξ]
    simp_rw [key]
    rw [hmp.lintegral_comp hg, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator hs]
    refine lintegral_mono fun η => ?_
    by_cases hη : η ∈ s
    · rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hNegWeight_density_shear_le hr h η)
    · simp [Set.indicator_of_notMem hη]

theorem quasiMeasurePreserving_vShear {r : ℝ} (hr : 0 ≤ r) (h : ℝ) :
    QuasiMeasurePreserving (vShear h (id : Pos → Pos)) (hNegWeight r) (hNegWeight r) :=
  ⟨(measurable_vShear_id h).aemeasurable,
    Measure.absolutelyContinuous_of_le_smul (map_hNegWeight_shear_le hr h)⟩

/-- Norm bound for composition with the shear. -/
theorem eLpNorm_comp_vShear_le {r : ℝ} (hr : 0 ≤ r) (h : ℝ) (u : HNeg r) :
    eLpNorm (fun ξ => (u : Phase → ℂ) (vShear h id ξ)) 2 (hNegWeight r) ≤
      ENNReal.ofReal ((1 + |h|) ^ r) * eLpNorm (u : Phase → ℂ) 2 (hNegWeight r) := by
  have hq := quasiMeasurePreserving_vShear hr h
  have hu : AEStronglyMeasurable (u : Phase → ℂ) ((hNegWeight r).map (vShear h id)) :=
    (Lp.aestronglyMeasurable u).mono_ac hq.absolutelyContinuous
  have h1 : eLpNorm (fun ξ => (u : Phase → ℂ) (vShear h id ξ)) 2 (hNegWeight r) =
      eLpNorm (u : Phase → ℂ) 2 ((hNegWeight r).map (vShear h id)) :=
    (eLpNorm_map_measure hu hq.aemeasurable).symm
  rw [h1]
  refine (eLpNorm_mono_measure _ (map_hNegWeight_shear_le hr h)).trans ?_
  have hKp : 0 < (1 + |h|) ^ r := Real.rpow_pos_of_pos (by positivity) _
  have hK : 0 ≤ (1 + |h|) ^ r := hKp.le
  rw [eLpNorm_smul_measure_of_ne_zero
    (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
  refine le_of_eq ?_
  rw [smul_eq_mul]
  congr 1
  have ht : (1 / 2 : ENNReal).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div]; norm_num
  rw [ht, ENNReal.ofReal_rpow_of_nonneg (x := ((1 + |h|) ^ r) ^ 2) (p := 1 / 2) (by positivity) (by norm_num)]
  have : (((1 + |h|) ^ r) ^ 2) ^ (1 / 2 : ℝ) = (1 + |h|) ^ r := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_sq hK
  rw [this]

/-- For `r > 3` the weight `(1 + |ξ|²)^{-r} dξ` is a finite measure (B.7.7). -/
theorem isFiniteMeasure_hNegWeight {r : ℝ} (hr : 3 < r) : IsFiniteMeasure (hNegWeight r) := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have hint : Integrable (fun ξ : Phase => (1 + ‖ξ‖) ^ (-(2 * r))) volume := by
    refine integrable_one_add_norm ?_
    have : Module.finrank ℝ Phase = 6 := by
      simp [Module.finrank_prod, finrank_euclideanSpace]
    rw [this]; push_cast; linarith
  have hmeas : Measurable (fun ξ : Phase => (1 + phaseNormSq ξ) ^ (-r)) := by
    unfold phaseNormSq; fun_prop
  refine ⟨?_⟩
  rw [hNegWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∀ ξ : Phase, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) ≤
      ENNReal.ofReal (2 ^ r * (1 + ‖ξ‖) ^ (-(2 * r))) := by
    intro ξ
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖ξ‖ ^ 2 ≤ phaseNormSq ξ := by
      unfold phaseNormSq
      have a := norm_fst_le ξ
      have b := norm_snd_le ξ
      rcases le_total ‖ξ.1‖ ‖ξ.2‖ with h | h
      · have : ‖ξ‖ ≤ ‖ξ.2‖ := by
          rw [Prod.norm_def]; exact max_le h le_rfl
        nlinarith [norm_nonneg ξ, norm_nonneg ξ.1, sq_nonneg ‖ξ.1‖]
      · have : ‖ξ‖ ≤ ‖ξ.1‖ := by
          rw [Prod.norm_def]; exact max_le le_rfl h
        nlinarith [norm_nonneg ξ, norm_nonneg ξ.2, sq_nonneg ‖ξ.2‖]
    have h2 : (1 + ‖ξ‖) ^ 2 ≤ 2 * (1 + phaseNormSq ξ) := by
      nlinarith [sq_nonneg (1 - ‖ξ‖)]
    have hp : 0 < 1 + phaseNormSq ξ := by unfold phaseNormSq; positivity
    have hq : 0 < 1 + ‖ξ‖ := by positivity
    have h3 : ((1 + ‖ξ‖) ^ 2) ^ r ≤ (2 * (1 + phaseNormSq ξ)) ^ r :=
      Real.rpow_le_rpow (by positivity) h2 (by linarith)
    rw [Real.mul_rpow (by norm_num) hp.le] at h3
    have h4 : ((1 + ‖ξ‖) ^ 2) ^ r = (1 + ‖ξ‖) ^ (2 * r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
    rw [h4] at h3
    have h5 : (1 + phaseNormSq ξ) ^ (-r) = ((1 + phaseNormSq ξ) ^ r)⁻¹ := Real.rpow_neg hp.le r
    have h6 : (1 + ‖ξ‖) ^ (-(2 * r)) = ((1 + ‖ξ‖) ^ (2 * r))⁻¹ := Real.rpow_neg hq.le _
    rw [h5, h6]
    have hP : 0 < (1 + phaseNormSq ξ) ^ r := Real.rpow_pos_of_pos hp _
    have hQ : 0 < (1 + ‖ξ‖) ^ (2 * r) := Real.rpow_pos_of_pos hq _
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hP hQ]
    linarith
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  exact (hint.const_mul (2 ^ r)).lintegral_lt_top

/-- A bounded a.e.-strongly measurable function is in `L²` of the weight, `r > 3`. -/
theorem memLp_hNegWeight_of_bounded {r : ℝ} (hr : 3 < r) {g : Phase → ℂ}
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ ξ, ‖g ξ‖ ≤ B) :
    MemLp g 2 (hNegWeight r) := by
  haveI := isFiniteMeasure_hNegWeight hr
  refine MemLp.of_bound (hg.mono_ac ?_) B (Filter.Eventually.of_forall hB)
  exact withDensity_absolutelyContinuous _ _

/-- **Boundedness of `ξ ↦ 𝒴̂_N(t)(ξ)`** (rev3 L2188-2206, B.7.7 via `adjoint_bounds` and
`adjoint_unique`): `|⟨𝒵_N(0), b_0^{t,cos⟨ξ,·⟩}⟩| ≤ 2 √N C` since `|cos|, |sin| ≤ 1`, `∫ f_0 = 1`.
Proof: `linFluctFourier_bounded_uniform` (`LinFluctAux.lean`). -/
theorem linFluctFourier_bounded {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    ∃ B : ℝ, ∀ ξ : Phase, ‖linFluctFourier f b t Z₀ ξ‖ ≤ B := by
  obtain ⟨B, hB⟩ := linFluctFourier_bounded_uniform hω hT hfin hf hf0 hb N
  exact ⟨B, hB t ht Z₀⟩

/-- **Measurability in the frequency** of `ξ ↦ 𝒴̂_N(t)(ξ)` (B.7.7, rev3 L2188-2206): continuity of
`ξ ↦ b_0^{t,cos⟨ξ,·⟩}(z)` from the finite-measure representation `adjoint_signed_kernel` (rev3
L2258-2263) and dominated convergence (`continuous_linFluctFourier_freq`; the paper does not discuss
this point). -/
theorem linFluctFourier_aestronglyMeasurable {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    AEStronglyMeasurable (linFluctFourier f b t Z₀) volume :=
  (continuous_linFluctFourier_freq hω hT hfin hf hf0 hb ht Z₀).aestronglyMeasurable

/-- `𝒴̂_N(t)` lies in `L²((1+|ξ|²)^{-r} dξ)` for `r > 3` (no junk value). -/
theorem memLp_linFluctFourier {r : ℝ} (hr : 3 < r) {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    MemLp (linFluctFourier f b t Z₀) 2 (hNegWeight r) := by
  obtain ⟨B, hB⟩ := linFluctFourier_bounded hω hT hfin hf hf0 hb ht Z₀
  exact memLp_hNegWeight_of_bounded hr
    (linFluctFourier_aestronglyMeasurable hω hT hfin hf hf0 hb ht Z₀) B hB

end CoulombCutoff
