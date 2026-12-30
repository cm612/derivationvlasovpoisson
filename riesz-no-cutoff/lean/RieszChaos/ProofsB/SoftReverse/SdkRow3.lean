module

public import RieszChaos.ProofsB.SoftReverse.SdkRow2

/-! # Row and column bounds of `sdyW` (prefix `sdk_`): the main statement -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

lemma sdk_push {f : Phase → Phase} {μ ν : Measure Phase} (hpm : MeasurePreserving f μ ν)
    {H : Phase → ℝ≥0∞} (hH : Measurable H) : ∫⁻ a, H (f a) ∂μ = ∫⁻ b, H b ∂ν := by
  rw [← hpm.map_eq, lintegral_map hH hpm.measurable]

lemma sdk_E_continuous (a : ℝ) {d : ℝ} (hd : 0 < d) : Continuous (fun u : Pos => sdyE a d u) := by
  unfold sdyE
  refine Continuous.rpow_const (continuous_norm.max continuous_const) (fun u => Or.inl ?_)
  exact (lt_of_lt_of_le hd (le_max_right _ _)).ne'

lemma sdk_E_sub_comm (x y : Pos) (d : ℝ) : sdyE 2 d (x - y) = sdyE 2 d (y - x) := by
  unfold sdyE; rw [norm_sub_rev]

lemma sdk_density_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T) :
    Continuous (fun y : Pos => spatialDensity g t y) :=
  sun_spatialDensity_continuous hD.regularity ht

lemma sdk_density_nonneg {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T) (y : Pos) :
    0 ≤ spatialDensity g t y :=
  integral_nonneg fun v => (hD.pos t ht _).le

/-- The mass of the spatial density is at most one in lintegral form. -/
lemma sdk_density_lint_le_one {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T) :
    ∫⁻ y : Pos, ENNReal.ofReal (spatialDensity g t y) ≤ 1 := by
  have h := sdk_lint_marg hD ht (F := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one] at h
  rw [← h, lintegral_one]
  refine le_of_eq ?_
  unfold vlasovMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hD.classical.integrable t ht)
      (Filter.Eventually.of_forall fun z => (hD.pos t ht z).le),
    sdk_mass_one hD ht, ENNReal.ofReal_one]

lemma sdk_K0_ne_top : sdkK0 ≠ ⊤ := sdk_K0_lt_top.ne

/-- Row integral of the kernel bound against a fixed point `p`. -/
lemma sdk_fixed_row {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {M : ℝ}
    (hρM : ∀ y, spatialDensity g s y ≤ M) (hM0 : 0 ≤ M) (p : Pos) :
    ∫⁻ z', ENNReal.ofReal (sdyE 2 d (p - position (Φ s 0 z')) + 1) ∂(vlasovMeasure g 0) ≤
      2 + ENNReal.ofReal M * sdkK0 := by
  have hdpos : 0 < d := hD.d_pos
  have hF : Measurable (fun y : Pos => ENNReal.ofReal (sdyE 2 d (y - p) + 1)) :=
    ENNReal.measurable_ofReal.comp
      (((sdk_E_continuous 2 hdpos).comp (continuous_id.sub continuous_const)).measurable.add_const 1)
  have hG : Measurable (fun y : Pos => ENNReal.ofReal (sdyE 2 d (p - y) + 1)) :=
    ENNReal.measurable_ofReal.comp
      (((sdk_E_continuous 2 hdpos).comp (continuous_const.sub continuous_id)).measurable.add_const 1)
  have hρm : Measurable (fun y : Pos => spatialDensity g s y) :=
    (sdk_density_cont hD hs).measurable
  have hρI := sdk_density_lint_le_one hD hs
  have hρ0 := sdk_density_nonneg hD hs
  have hpush := sdk_push (hD.frame.pushes_measure s hs) (H := fun w : Phase =>
    ENNReal.ofReal (sdyE 2 d (p - position w) + 1)) (ENNReal.measurable_ofReal.comp
      (((sdk_E_continuous 2 hdpos).comp (continuous_const.sub
        (continuous_fst))).measurable.add_const 1))
  calc ∫⁻ z', ENNReal.ofReal (sdyE 2 d (p - position (Φ s 0 z')) + 1) ∂(vlasovMeasure g 0)
      = ∫⁻ w : Phase, ENNReal.ofReal (sdyE 2 d (p - position w) + 1) ∂(vlasovMeasure g s) := hpush
    _ = ∫⁻ y : Pos, ENNReal.ofReal (spatialDensity g s y) *
          ENNReal.ofReal (sdyE 2 d (p - y) + 1) :=
        sdk_lint_marg hD hs (F := fun y : Pos => ENNReal.ofReal (sdyE 2 d (p - y) + 1)) hG
    _ = ∫⁻ y : Pos, ENNReal.ofReal (spatialDensity g s y) *
          ENNReal.ofReal (sdyE 2 d (y - p) + 1) := lintegral_congr fun y => by
        rw [sdk_E_sub_comm]
    _ ≤ 2 + ENNReal.ofReal M * sdkK0 :=
        sdk_row_E2 hdpos _ hρm hρ0 hρM hM0 hρI p

/-- Column integral of the kernel bound against a fixed point `p`. -/
lemma sdk_fixed_col {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {M : ℝ}
    (hρM : ∀ y, spatialDensity g s y ≤ M) (hM0 : 0 ≤ M) (p : Pos) :
    ∫⁻ z, ENNReal.ofReal (sdyE 2 d (position (Φ s 0 z) - p) + 1) ∂(vlasovMeasure g 0) ≤
      2 + ENNReal.ofReal M * sdkK0 := by
  have hdpos : 0 < d := hD.d_pos
  have hF : Measurable (fun y : Pos => ENNReal.ofReal (sdyE 2 d (y - p) + 1)) :=
    ENNReal.measurable_ofReal.comp
      (((sdk_E_continuous 2 hdpos).comp (continuous_id.sub continuous_const)).measurable.add_const 1)
  have hρm : Measurable (fun y : Pos => spatialDensity g s y) :=
    (sdk_density_cont hD hs).measurable
  have hρI := sdk_density_lint_le_one hD hs
  have hρ0 := sdk_density_nonneg hD hs
  have hpush := sdk_push (hD.frame.pushes_measure s hs) (H := fun w : Phase =>
    ENNReal.ofReal (sdyE 2 d (position w - p) + 1)) (ENNReal.measurable_ofReal.comp
      (((sdk_E_continuous 2 hdpos).comp (continuous_fst.sub
        continuous_const)).measurable.add_const 1))
  calc ∫⁻ z, ENNReal.ofReal (sdyE 2 d (position (Φ s 0 z) - p) + 1) ∂(vlasovMeasure g 0)
      = ∫⁻ w : Phase, ENNReal.ofReal (sdyE 2 d (position w - p) + 1) ∂(vlasovMeasure g s) := hpush
    _ = ∫⁻ y : Pos, ENNReal.ofReal (spatialDensity g s y) *
          ENNReal.ofReal (sdyE 2 d (y - p) + 1) :=
        sdk_lint_marg hD hs (F := fun y : Pos => ENNReal.ofReal (sdyE 2 d (y - p) + 1)) hF
    _ ≤ 2 + ENNReal.ofReal M * sdkK0 :=
        sdk_row_E2 hdpos _ hρm hρ0 hρM hM0 hρI p

/-- Pointwise kernel bound in lintegral form. -/
lemma sdk_pt_bound {d : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {s : ℝ} {CW : ℝ} (hCW0 : 0 ≤ CW)
    (hb : ∀ z z' : Phase, |sdyW χ d g Φ s z z'| ≤ CW * (sdyE 2 d (sdyX Φ s z z') + 1))
    (z z' : Phase) :
    ‖sdyW χ d g Φ s z z'‖ₑ ≤ ENNReal.ofReal CW *
      ENNReal.ofReal (sdyE 2 d (position (Φ s 0 z) - position (Φ s 0 z')) + 1) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hCW0]
  exact ENNReal.ofReal_le_ofReal (hb z z')

/-- Generic identity between the Bochner and lintegral forms for continuous functions. -/
lemma sdk_abs_eq (μ : Measure Phase) {f : Phase → ℝ} (hf : Continuous f) :
    ∫ z, |f z| ∂μ = (∫⁻ z, ‖f z‖ₑ ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hf.abs.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun z => (Real.eNorm_eq_ofReal_abs _).symm

/-- Row bound in lintegral form at a fixed `z`. -/
lemma sdk_row_lint {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {M CW : ℝ}
    (hCW0 : 0 ≤ CW) (hM0 : 0 ≤ M) (hρM : ∀ y, spatialDensity g s y ≤ M)
    (hb : ∀ z z' : Phase, |sdyW χ d g Φ s z z'| ≤ CW * (sdyE 2 d (sdyX Φ s z z') + 1))
    (z : Phase) :
    ∫⁻ z', ‖sdyW χ d g Φ s z z'‖ₑ ∂(vlasovMeasure g 0) ≤
      ENNReal.ofReal CW * (2 + ENNReal.ofReal M * sdkK0) := by
  calc ∫⁻ z', ‖sdyW χ d g Φ s z z'‖ₑ ∂(vlasovMeasure g 0)
      ≤ ∫⁻ z', ENNReal.ofReal CW *
          ENNReal.ofReal (sdyE 2 d (position (Φ s 0 z) - position (Φ s 0 z')) + 1)
          ∂(vlasovMeasure g 0) := lintegral_mono fun z' => sdk_pt_bound hCW0 hb z z'
    _ = ENNReal.ofReal CW * ∫⁻ z', ENNReal.ofReal
          (sdyE 2 d (position (Φ s 0 z) - position (Φ s 0 z')) + 1) ∂(vlasovMeasure g 0) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal CW * (2 + ENNReal.ofReal M * sdkK0) :=
        mul_le_mul_of_nonneg_left (sdk_fixed_row hD hs hρM hM0 (position (Φ s 0 z))) (zero_le)

/-- Column bound in lintegral form at a fixed `z'`. -/
lemma sdk_col_lint {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {M CW : ℝ}
    (hCW0 : 0 ≤ CW) (hM0 : 0 ≤ M) (hρM : ∀ y, spatialDensity g s y ≤ M)
    (hb : ∀ z z' : Phase, |sdyW χ d g Φ s z z'| ≤ CW * (sdyE 2 d (sdyX Φ s z z') + 1))
    (z' : Phase) :
    ∫⁻ z, ‖sdyW χ d g Φ s z z'‖ₑ ∂(vlasovMeasure g 0) ≤
      ENNReal.ofReal CW * (2 + ENNReal.ofReal M * sdkK0) := by
  calc ∫⁻ z, ‖sdyW χ d g Φ s z z'‖ₑ ∂(vlasovMeasure g 0)
      ≤ ∫⁻ z, ENNReal.ofReal CW *
          ENNReal.ofReal (sdyE 2 d (position (Φ s 0 z) - position (Φ s 0 z')) + 1)
          ∂(vlasovMeasure g 0) := lintegral_mono fun z => sdk_pt_bound hCW0 hb z z'
    _ = ENNReal.ofReal CW * ∫⁻ z, ENNReal.ofReal
          (sdyE 2 d (position (Φ s 0 z) - position (Φ s 0 z')) + 1) ∂(vlasovMeasure g 0) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal CW * (2 + ENNReal.ofReal M * sdkK0) :=
        mul_le_mul_of_nonneg_left (sdk_fixed_col hD hs hρM hM0 (position (Φ s 0 z'))) (zero_le)

/-- Continuity of the kernel in each slot, from the `C¹` statement. -/
lemma sdk_slices_gen (F : Phase → Phase → ℝ) (hF : ContDiff ℝ 1 (fun q : Phase × Phase => F q.1 q.2)) :
    (∀ z : Phase, Continuous (fun z' : Phase => F z z')) ∧
      (∀ z' : Phase, Continuous (fun z : Phase => F z z')) := by
  have hc : Continuous (fun q : Phase × Phase => F q.1 q.2) := hF.continuous
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · have hp : Continuous (fun z' : Phase => (z, z')) := continuous_const.prodMk continuous_id
    exact hc.comp hp
  · have hp : Continuous (fun z : Phase => (z, z')) := continuous_id.prodMk continuous_const
    exact hc.comp hp

/-- The row and column `L¹` bounds of `sdyW` at a fixed time, with constant independent of `d`. -/
theorem sdk_rowcol (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ s ∈ softTimeInterval T,
        (∀ z : Phase, ∫ z', |sdyW χ d g Φ s z z'| ∂(vlasovMeasure g 0) ≤ C') ∧
        (∀ z' : Phase, ∫ z, |sdyW χ d g Φ s z z'| ∂(vlasovMeasure g 0) ≤ C') ∧
        (∀ z : Phase, ∫⁻ z', ‖sdyW χ d g Φ s z z'‖ₑ ∂(vlasovMeasure g 0) ≤ ENNReal.ofReal C') ∧
        (∀ z' : Phase, ∫⁻ z, ‖sdyW χ d g Φ s z z'‖ₑ ∂(vlasovMeasure g 0) ≤ ENNReal.ofReal C') := by
  obtain ⟨CW, hCW0, hW⟩ := sdk_W_bound C
  obtain ⟨_, _, hDW⟩ := sdk_W_diff C
  refine ⟨(ENNReal.ofReal CW * (2 + ENNReal.ofReal (max C 0 * 2 ^ 7 * sdkK14) * sdkK0)).toReal,
    ENNReal.toReal_nonneg, ?_⟩
  intro d T χ g Φ hD s hs
  have hC : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hmC : max C 0 = C := max_eq_left hC
  have hK14 : 0 ≤ sdkK14 := integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  have hM0 : 0 ≤ max C 0 * 2 ^ 7 * sdkK14 :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (by norm_num)) hK14
  have hρM : ∀ y, spatialDensity g s y ≤ max C 0 * 2 ^ 7 * sdkK14 := fun y => by
    rw [hmC]; exact sdk_density_bound hD hs y
  have hb : ∀ z z' : Phase, |sdyW χ d g Φ s z z'| ≤ CW * (sdyE 2 d (sdyX Φ s z z') + 1) :=
    fun z z' => (hW d T χ g Φ hD s hs z z').1
  obtain ⟨hWc, hWc'⟩ := sdk_slices_gen (fun z z' => sdyW χ d g Φ s z z') (hDW d T χ g Φ hD s hs).1
  have hBne : ENNReal.ofReal CW * (2 + ENNReal.ofReal (max C 0 * 2 ^ 7 * sdkK14) * sdkK0) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofNat_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top sdk_K0_ne_top⟩)
  refine ⟨fun z => ?_, fun z' => ?_, fun z => ?_, fun z' => ?_⟩
  · rw [sdk_abs_eq _ (hWc z)]
    exact ENNReal.toReal_mono hBne (sdk_row_lint hD hs hCW0 hM0 hρM hb z)
  · rw [sdk_abs_eq _ (hWc' z')]
    exact ENNReal.toReal_mono hBne (sdk_col_lint hD hs hCW0 hM0 hρM hb z')
  · rw [ENNReal.ofReal_toReal hBne]; exact sdk_row_lint hD hs hCW0 hM0 hρM hb z
  · rw [ENNReal.ofReal_toReal hBne]; exact sdk_col_lint hD hs hCW0 hM0 hρM hb z'

end RieszChaos.ProofsB
