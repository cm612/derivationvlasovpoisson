module

public import RieszChaos.Variants.ZeroDensityDefs
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.Centring
public import RieszChaos.Setting.Linearised

/-!
# Auxiliary estimates for the pulled-back operator of a flat profile

For a `FlatProfile α T f` (nonnegative classical Vlasov solution, uniformly
Schwartz, initial mass one) we collect the estimates which do not use
strict positivity of the density:

* decay of `f t` from the Schwartz bounds;
* measurability of the density and of the velocity score;
* the uniform Riesz-kernel row bound and the boundedness/measurability of
  the field `E_t`;
* the density identity `f 0 z = f t (Φ t 0 z)` along the Vlasov frame;
* the pointwise bound `‖ψ_t(z)‖² f_t(z) ≤ C` following from nonnegativity
  and the uniform `C²` bound.

These feed the weighted Schur representation of `pulledBackKernel`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

universe u

/-! ## Decay and measurability -/

/-- Decay of a flat profile in the phase variable, from `UniformSchwartz`. -/
theorem m2_flat_decay_value {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hf.schwartz.bound 0 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le zero_lt_one hb1
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  have hD : 0 ≤ ‖f t z‖ := norm_nonneg _
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖f t z‖ * japaneseBracket z ^ 8 ≤
      ‖f t z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

/-- Uniform bound on the second phase derivative of a flat profile. -/
theorem m2_flat_second_deriv_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hf.schwartz.bound 2 0
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have h := hC t ht z
  simpa using h

/-- Uniform bound on the phase derivative of a flat profile. -/
theorem m2_flat_fderiv_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hf.schwartz.bound 1 0
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have h := hC t ht z
  rw [norm_iteratedFDeriv_one] at h
  simpa using h

/-- Uniform bound on the value of a flat profile. -/
theorem m2_flat_value_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖f t z‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hf.schwartz.bound 0 0
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have h := hC t ht z
  rw [norm_iteratedFDeriv_zero] at h
  simpa using h

/-- Measurability of the density of a flat profile. -/
theorem m2_flat_density_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((hf.schwartz.contDiff t ht).continuous.measurable).ennreal_ofReal

/-- The density `f t` is continuous. -/
theorem m2_flat_density_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) : Continuous (f t) :=
  (hf.schwartz.contDiff t ht).continuous

/-- Integrals against `vlasovMeasure f t` are Lebesgue integrals of `f_t • g`. -/
theorem m2_flat_vlasov_integral {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (m2_flat_density_measurable hf ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hf.nonnegative t ht z)]

/-- Integrability against `vlasovMeasure f t` can be read on Lebesgue measure. -/
theorem m2_flat_vlasov_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔
      Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (m2_flat_density_measurable hf ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) = fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (hf.nonnegative t ht z)]
  rw [e]

/-- Spatial density of a flat profile is nonnegative. -/
theorem m2_flat_spatialDensity_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (y : Pos) : 0 ≤ spatialDensity f t y :=
  integral_nonneg fun v => hf.nonnegative t ht (y, v)

/-- The phase integrand `f_t • K(x - x')` is integrable on phase space. -/
theorem m2_flat_riesz_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z : Phase => f t z • rieszKernel α (x - z.1)) (volume : Measure Phase) := by
  have hF : Measurable (fun z : Phase => f t z • rieszKernel α (x - z.1)) :=
    (m2_flat_density_continuous hf ht).measurable.smul
      ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst))
  rw [Measure.volume_eq_prod, integrable_prod_iff hF.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun y =>
      (hf.classical.spatialDensity_integrable t ht y).smul_const (rieszKernel α (x - y))
  · have hfield := (hf.classical.field_integrable t ht x).norm
    refine hfield.congr (Filter.Eventually.of_forall fun y => ?_)
    have hρ := m2_flat_spatialDensity_nonneg hf ht y
    calc ‖spatialDensity f t y • rieszKernel α (x - y)‖
        = spatialDensity f t y * ‖rieszKernel α (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ]
      _ = ∫ v : Pos, ‖f t (y, v) • rieszKernel α (x - y)‖ := by
          rw [spatialDensity, ← integral_mul_const]
          congr 1
          funext v
          rw [norm_smul, Real.norm_of_nonneg (hf.nonnegative t ht (y, v))]

/-- Fubini identity on the phase space: `E_t(x)` is the phase integral of
`f_t(z') K(x - x')`. -/
theorem m2_flat_riesz_fubini {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫ z : Phase, f t z • rieszKernel α (x - z.1) = rieszField α f t x := by
  have hint := m2_flat_riesz_integrable hf ht x
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  unfold rieszField
  congr 1
  funext y
  show ∫ v : Pos, f t (y, v) • rieszKernel α (x - y) = spatialDensity f t y • rieszKernel α (x - y)
  rw [spatialDensity, integral_smul_const]

/-- Uniform phase-space row bound for the Riesz kernel under a flat profile:
`∫ |K(x - x')| f_t dz'` is bounded uniformly in `t ∈ [0,T+1]` and `x`. -/
theorem m2_flat_phase_row_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ CK : ENNReal, CK < ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(vlasovMeasure f t) ≤ CK := by
  obtain ⟨C, hC0, hC⟩ := m2_flat_decay_value hf
  have hc0 : 0 ≤ C * 2 ^ 8 := mul_nonneg hC0 (by positivity)
  have hA0 : ∀ y : Pos, 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := fun y =>
    Real.rpow_nonneg (by positivity) _
  have hpt : ∀ t ∈ profileTimeInterval T, ∀ w : Phase, f t w ≤ C * 2 ^ 8 *
      ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro t ht w
    calc f t w ≤ ‖f t w‖ := Real.le_norm_self _
      _ ≤ C * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
          (hC t ht w).trans (mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) hC0)
      _ = C * 2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by ring
  have hq := pr_weight_lintegral_lt_top (pr_q_integrable hα) (pr_q_nonneg α)
  have hA := pr_weight_lintegral_lt_top pr_ipow4_integrable hA0
  refine ⟨ENNReal.ofReal (C * 2 ^ 8) * ((∫⁻ y, ENNReal.ofReal (pr_q α y) ∂(volume : Measure Pos)) +
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
      ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨hq, hA⟩)) hA, fun t ht x => ?_⟩
  have hs : Measurable (fun w : Phase => x - w.1) := measurable_const.sub measurable_fst
  have hmeasK : Measurable (fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x - w.1)‖) :=
    ((pr_rieszKernel_measurable α).comp hs).norm.ennreal_ofReal
  have hwd : ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(vlasovMeasure f t) =
      ∫⁻ w, ENNReal.ofReal (f t w) * ENNReal.ofReal ‖rieszKernel α (x - w.1)‖
        ∂(volume : Measure Phase) :=
    lintegral_withDensity_eq_lintegral_mul _ (m2_flat_density_measurable hf ht) hmeasK
  have hpw2 : ∀ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ * ENNReal.ofReal (f t w) ≤
      (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro w
    have hK0 := norm_nonneg (rieszKernel α (x - w.1))
    have hA1 : 0 ≤ (1 + ‖w.1‖) ^ (-(4 : ℝ)) := hA0 w.1
    have hA2 : 0 ≤ (1 + ‖w.2‖) ^ (-(4 : ℝ)) := hA0 w.2
    have hkey : ‖rieszKernel α (x - w.1)‖ * f t w ≤
        (‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ)) := by
      calc ‖rieszKernel α (x - w.1)‖ * f t w ≤
            ‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 *
              ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hpt t ht w) hK0
        _ = _ := by ring
    have e1 : ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ * ENNReal.ofReal (f t w) =
        ENNReal.ofReal (‖rieszKernel α (x - w.1)‖ * f t w) := (ENNReal.ofReal_mul hK0).symm
    have e2 : ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
        ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ))) =
        ENNReal.ofReal (‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) :=
      (ENNReal.ofReal_mul hK0).symm
    have e3 : ENNReal.ofReal (‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) =
        ENNReal.ofReal ((‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ))) :=
      (ENNReal.ofReal_mul (mul_nonneg hK0 (mul_nonneg hc0 hA1))).symm
    rw [e1, e2, e3]
    exact ENNReal.ofReal_le_ofReal hkey
  have hKy : Measurable (fun y : Pos => ENNReal.ofReal ‖rieszKernel α (x - y)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)).norm.ennreal_ofReal
  have hAy : Measurable (fun y : Pos => ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ)))) :=
    ((measurable_const.mul ((measurable_const.add measurable_norm).pow_const _))).ennreal_ofReal
  have hGv : Measurable (fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ)))) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  rw [hwd]
  calc ∫⁻ w, ENNReal.ofReal (f t w) * ENNReal.ofReal ‖rieszKernel α (x - w.1)‖
        ∂(volume : Measure Phase)
      = ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ * ENNReal.ofReal (f t w)
          ∂(volume : Measure Phase) :=
        lintegral_congr fun w => mul_comm _ _
    _ ≤ ∫⁻ w, (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) ∂(volume : Measure Phase) :=
        lintegral_mono hpw2
    _ = (∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
          ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
        lintegral_prod_mul (f := fun y : Pos => ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))))
          (g := fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))))
          (((hKy.mul hAy)).aemeasurable) (hGv.aemeasurable)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pr_row_yintegral hα hc0 x) zero_le

/-- Boundedness of the field `E_t` for a flat profile. -/
theorem m2_flat_rieszField_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ M := by
  obtain ⟨CK, hCK, hrow⟩ := m2_flat_phase_row_bound hf hα
  have hM0 : 0 ≤ CK.toReal := ENNReal.toReal_nonneg
  refine ⟨CK.toReal, hM0, fun t ht x => ?_⟩
  have hEq := m2_flat_riesz_fubini hf ht x
  have hI := m2_flat_riesz_integrable hf ht x
  have h1 : ‖rieszField α f t x‖ ≤ ∫ z : Phase, ‖f t z • rieszKernel α (x - z.1)‖
      ∂(volume : Measure Phase) := by
    rw [← hEq]
    exact norm_integral_le_integral_norm _
  have h2 : ∫ z : Phase, ‖f t z • rieszKernel α (x - z.1)‖ ∂(volume : Measure Phase) =
      ∫ z : Phase, f t z * ‖rieszKernel α (x - z.1)‖ ∂(volume : Measure Phase) := by
    congr 1
    funext z
    rw [norm_smul, Real.norm_of_nonneg (hf.nonnegative t ht z)]
  have h3 : ∫ z : Phase, f t z * ‖rieszKernel α (x - z.1)‖ ∂(volume : Measure Phase) ≤
      CK.toReal := by
    have hmeas : Measurable (fun z : Phase => f t z * ‖rieszKernel α (x - z.1)‖) :=
      (m2_flat_density_continuous hf ht).measurable.mul
        (((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm)
    have hnn : 0 ≤ᵐ[volume] (fun z : Phase => f t z * ‖rieszKernel α (x - z.1)‖) :=
      Filter.Eventually.of_forall fun z =>
        mul_nonneg (hf.nonnegative t ht z) (norm_nonneg _)
    have hint2 : Integrable (fun z : Phase => f t z * ‖rieszKernel α (x - z.1)‖)
        (volume : Measure Phase) := by
      have := hI.norm
      refine this.congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (hf.nonnegative t ht z)]
    have hlint : ∫ z : Phase, f t z * ‖rieszKernel α (x - z.1)‖ ∂(volume : Measure Phase) =
        (∫⁻ z : Phase, ENNReal.ofReal ‖rieszKernel α (x - z.1)‖ ∂(vlasovMeasure f t)).toReal := by
      have hmeasK : Measurable (fun z : Phase => ENNReal.ofReal ‖rieszKernel α (x - z.1)‖) :=
        ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm.ennreal_ofReal
      rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
      congr 1
      unfold vlasovMeasure
      rw [lintegral_withDensity_eq_lintegral_mul _ (m2_flat_density_measurable hf ht) hmeasK]
      congr 1
      funext z
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hf.nonnegative t ht z)]
    rw [hlint]
    exact ENNReal.toReal_mono hCK.ne (hrow t ht x)
  linarith

/-- Measurability of the field `E_t` for a flat profile. -/
theorem m2_flat_rieszField_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun x : Pos => rieszField α f t x) := by
  have hρ : StronglyMeasurable (fun y : Pos => spatialDensity f t y) :=
    (((m2_flat_density_continuous hf ht).stronglyMeasurable :
      StronglyMeasurable (f t)) : StronglyMeasurable (fun z : Pos × Pos => f t z)).integral_prod_right'
  have hK : Measurable (fun p : Pos × Pos => rieszKernel α (p.1 - p.2)) :=
    (pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_snd)
  have hF : StronglyMeasurable (fun p : Pos × Pos =>
      spatialDensity f t p.2 • rieszKernel α (p.1 - p.2)) :=
    (hρ.comp_measurable measurable_snd).smul (hK.stronglyMeasurable)
  have hmeas : Measurable (fun x : Pos => ∫ y : Pos,
      spatialDensity f t y • rieszKernel α (x - y) ∂(volume : Measure Pos)) :=
    (hF.integral_prod_right' (ν := (volume : Measure Pos))).measurable
  exact hmeas

/-! ## Density identity along the flat Vlasov frame -/

/-- Along the characteristics of a flat Vlasov frame the density is constant:
`f_0(z) = f_t(Φ_{t,0} z)`. -/
theorem m2_flat_density_identity {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    f 0 z = f t (Φ t 0 z) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hchar := hframe.characteristics
  have hcurveC : ContinuousOn (fun r : ℝ => Φ r 0 z) (profileTimeInterval T) := by
    have hcomp := hchar.contDiffOn.continuousOn.comp
      (g := fun p : ℝ × Phase => Φ p.1 0 p.2)
      (f := fun r : ℝ => (r, z))
      ((continuous_id.prodMk continuous_const).continuousOn)
      (fun r hr => ⟨hr, Set.mem_univ z⟩)
    simpa [Function.comp_def] using hcomp
  have hgC : ContinuousOn (fun r : ℝ => f r (Φ r 0 z)) (profileTimeInterval T) := by
    have hmap : ContinuousOn (fun r : ℝ => (r, Φ r 0 z)) (profileTimeInterval T) :=
      continuousOn_id.prodMk hcurveC
    have hcomp := hf.classical.contDiffOn.continuousOn.comp hmap
      (fun r hr => ⟨hr, Set.mem_univ _⟩)
    simpa [Function.comp_def] using hcomp
  have hdiff : ∀ r ∈ profileTimeInterval T,
      HasDerivWithinAt (fun r' => f r' (Φ r' 0 z)) 0 (profileTimeInterval T) r := by
    intro r hr
    have hcur : HasDerivWithinAt (fun r' : ℝ => (r', Φ r' 0 z))
        ((1 : ℝ), vlasovField α f r (Φ r 0 z))
        (profileTimeInterval T) r :=
      (hasDerivWithinAt_id (s := profileTimeInterval T) (x := r)).prodMk
        (hchar.deriv r hr 0 h0 z)
    have hFD := ((hf.classical.contDiffOn.differentiableOn (by norm_num))
      (r, Φ r 0 z) ⟨hr, Set.mem_univ _⟩).hasFDerivWithinAt
    have hcomp := hFD.comp_hasDerivWithinAt r hcur
      (fun r' hr' => Set.mk_mem_prod hr' (Set.mem_univ _))
    have hvec : ((1 : ℝ), vlasovField α f r (Φ r 0 z)) =
        ((1 : ℝ), (velocity (Φ r 0 z), rieszField α f r (position (Φ r 0 z)))) := rfl
    rw [hvec, hf.classical.equation r hr (Φ r 0 z)] at hcomp
    exact hcomp
  have hder : ∀ x ∈ Ico (0 : ℝ) (T + 1),
      HasDerivWithinAt (fun r' => f r' (Φ r' 0 z)) 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ profileTimeInterval T := ⟨hx.1, hx.2.le⟩
    refine (hdiff x hxI).mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) ?_
    intro y hy
    exact ⟨le_trans hx.1 hy.1, hy.2⟩
  have hconst := constant_of_has_deriv_right_zero hgC hder t ht
  have h0id := hchar.identity 0 h0 z
  simp only [h0id] at hconst
  exact hconst.symm

/-! ## The velocity score of a flat profile -/

/-- At a nonzero density the velocity score satisfies
`f_t(z) ψ_t(z) = ∂_v f_t(z)` in inner-product form. -/
theorem m2_flat_score_inner {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {z : Phase} (hz : f t z ≠ 0) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hd : Differentiable ℝ (f t) := (hf.schwartz.contDiff t ht).differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
      ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hz)
  have hval : velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hz]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
  field_simp

/-- Formula for the velocity score as a continuous linear map in the velocity
derivative at a nonzero point. -/
theorem m2_flat_velocityScore_formula {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {z : Phase} (hz : f t z ≠ 0) :
    velocityScore f t z =
      (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_smul_left]
  have hL : ⟪(InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)), w⟫_ℝ =
      (fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos) w := by
    rw [InnerProductSpace.toDual_symm_apply]
  rw [hL]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [← m2_flat_score_inner hf ht hz w]
  have hone : (starRingEnd ℝ) (f t z)⁻¹ * (f t z * ⟪velocityScore f t z, w⟫_ℝ) =
      ⟪velocityScore f t z, w⟫_ℝ := by
    rw [show (starRingEnd ℝ) (f t z)⁻¹ = (f t z)⁻¹ by simp]
    rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  rw [hone]

/-! ## Pointwise score-square bound -/

/-- Derivative of `s ↦ F(z + s • d)`. -/
theorem m2_flat_phase_curve_hasDerivAt (F : Phase → ℝ) (hF : Differentiable ℝ F)
    (z d : Phase) (s : ℝ) :
    HasDerivAt (fun r : ℝ => F (z + r • d)) (fderiv ℝ F (z + s • d) d) s := by
  have hcurve : HasDerivAt (fun r : ℝ => z + r • d) d s := by
    simpa using ((hasDerivAt_id s).smul_const d).const_add z
  exact (hF (z + s • d)).hasFDerivAt.comp_hasDerivAt s hcurve

/-- Derivative of `s ↦ (DF)(z + s • d) d`. -/
theorem m2_flat_phase_curve_hasDerivAt_fderiv (F : Phase → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (z d : Phase) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fderiv ℝ F (z + r • d) d)
      (fderiv ℝ (fderiv ℝ F) (z + s • d) d d) s := by
  have hderiv : Differentiable ℝ (fderiv ℝ F) := by
    have h := (contDiff_infty_iff_fderiv.1 hF).2
    exact h.differentiable (by simp)
  have hcurve : HasDerivAt (fun r : ℝ => z + r • d) d s := by
    simpa using ((hasDerivAt_id s).smul_const d).const_add z
  have hc : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (z + s • d)) (z + s • d) :=
    (hderiv (z + s • d)).hasFDerivAt
  have hu : HasFDerivAt (fun _ : Phase => d) (0 : Phase →L[ℝ] Phase) (z + s • d) :=
    hasFDerivAt_const d _
  have happ : HasFDerivAt (fun y : Phase => fderiv ℝ F y d)
      ((fderiv ℝ (fderiv ℝ F) (z + s • d)).flip d) (z + s • d) := by
    have h := hc.clm_apply hu
    have hzero : (fderiv ℝ F (z + s • d)).comp (0 : Phase →L[ℝ] Phase) +
        (fderiv ℝ (fderiv ℝ F) (z + s • d)).flip d =
        (fderiv ℝ (fderiv ℝ F) (z + s • d)).flip d := by simp
    exact h.congr_fderiv hzero
  have hcomp := happ.comp_hasDerivAt s hcurve
  have hval : ((fderiv ℝ (fderiv ℝ F) (z + s • d)).flip d) d =
      fderiv ℝ (fderiv ℝ F) (z + s • d) d d := rfl
  exact hcomp.congr_deriv hval

/-- Bound on the second directional derivative from `‖iteratedFDeriv 2 F‖ ≤ M`. -/
theorem m2_flat_phase_second_deriv_bound {F : Phase → ℝ}
    {M : ℝ} (hM : ∀ y : Phase, ‖iteratedFDeriv ℝ 2 F y‖ ≤ M) (y d : Phase) :
    ‖fderiv ℝ (fderiv ℝ F) y d d‖ ≤ M * ‖d‖ * ‖d‖ := by
  have hseq : fderiv ℝ (fderiv ℝ F) y d d = iteratedFDeriv ℝ 2 F y ![d, d] := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hseq]
  calc ‖iteratedFDeriv ℝ 2 F y ![d, d]‖
      ≤ ‖iteratedFDeriv ℝ 2 F y‖ * ∏ i : Fin 2, ‖(![d, d] : Fin 2 → Phase) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 F y‖ * (‖d‖ * ‖d‖) := by
        congr 1
        simp [Fin.prod_univ_two]
    _ = ‖iteratedFDeriv ℝ 2 F y‖ * ‖d‖ * ‖d‖ := by ring
    _ ≤ M * ‖d‖ * ‖d‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hM y) (norm_nonneg d)) (norm_nonneg d)

/-- One-dimensional Taylor bound from a bound on the second derivative. -/
theorem m2_flat_taylor_bound_of_hasDerivAt_deriv
    {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {g2 : ℝ → ℝ} (hg2 : ∀ s, HasDerivAt (deriv g) (g2 s) s) {B : ℝ}
    (hB : ∀ s, ‖g2 s‖ ≤ B) :
    |g 1 - g 0 - deriv g 0| ≤ B := by
  have hderivd : ∀ s : ℝ, deriv (deriv g) s = g2 s := fun s => (hg2 s).deriv
  have hdiffd : ∀ s : ℝ, DifferentiableAt ℝ (deriv g) s := fun s => (hg2 s).differentiableAt
  have hboundd : ∀ s : ℝ, ‖deriv (deriv g) s‖ ≤ B := fun s => by
    rw [hderivd s]; exact hB s
  have hB0 : 0 ≤ B := (norm_nonneg (g2 0)).trans (hB 0)
  have hLip : ∀ s : ℝ, ‖deriv g s - deriv g 0‖ ≤ B * ‖s‖ := by
    intro s
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (s := (univ : Set ℝ)) (C := B)
      (fun x _ => hdiffd x) (fun x _ => hboundd x) convex_univ (mem_univ 0) (mem_univ s)
    simpa [sub_zero] using h
  let H : ℝ → ℝ := fun s => g s - g 0 - s * deriv g 0
  have hH : ∀ s : ℝ, HasDerivAt H (deriv g s - deriv g 0) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => g s - g 0) (deriv g s) s :=
      (hg s).hasDerivAt.sub_const (g 0)
    have h2 : HasDerivAt (fun s : ℝ => s * deriv g 0) (deriv g 0) s := by
      simpa using (hasDerivAt_id s).mul_const (deriv g 0)
    exact h1.sub h2
  have hHdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ H s := fun s _ => (hH s).differentiableAt
  have hHbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv H s‖ ≤ B := by
    intro s hs
    rw [(hH s).deriv]
    have hle1 : ‖s‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    calc ‖deriv g s - deriv g 0‖ ≤ B * ‖s‖ := hLip s
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hle1 hB0
      _ = B := mul_one B
  have hM := Convex.norm_image_sub_le_of_norm_deriv_le (f := H) (s := Icc (0 : ℝ) 1) (C := B)
    hHdiff hHbound (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hH0 : H 0 = 0 := by simp [H]
  have hH1 : H 1 = g 1 - g 0 - deriv g 0 := by simp [H]
  rw [hH1, hH0, sub_zero, Real.norm_eq_abs] at hM
  simpa using hM

/-- Velocity gradient of a nonnegative `C²` function with bounded second
derivative: `‖∇_v F‖² ≤ 4 M F`. -/
theorem m2_flat_velocityGrad_sq_le {F : Phase → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hnn : ∀ z : Phase, 0 ≤ F z)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z : Phase, ‖iteratedFDeriv ℝ 2 F z‖ ≤ M) (z : Phase) :
    ‖(InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ ^ 2 ≤ 4 * M * F z := by
  let G : Pos := (InnerProductSpace.toDual ℝ Pos).symm
    ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ Pos Pos))
  have hFdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hG : ∀ u : Pos, fderiv ℝ F z (0, u) = ⟪G, u⟫_ℝ := by
    intro u
    change ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) u = ⟪G, u⟫_ℝ
    exact (InnerProductSpace.toDual_symm_apply).symm
  have key : ∀ τ : ℝ, 0 < τ →
      τ * ‖G‖ ^ 2 ≤ F z + M * τ ^ 2 * ‖G‖ ^ 2 := by
    intro τ hτ
    let d : Phase := (0, -(τ • G))
    have hd_norm : ‖d‖ = τ * ‖G‖ := by
      simp only [d, Prod.norm_def, norm_zero, norm_neg, norm_smul,
        Real.norm_of_nonneg hτ.le]
      rw [max_eq_right (mul_nonneg hτ.le (norm_nonneg G))]
    let g : ℝ → ℝ := fun s => F (z + s • d)
    have hgderiv : ∀ s, HasDerivAt g (fderiv ℝ F (z + s • d) d) s := fun s =>
      m2_flat_phase_curve_hasDerivAt F hFdiff z d s
    have hg_diff : Differentiable ℝ g := fun s => (hgderiv s).differentiableAt
    have hderivg : deriv g = fun s => fderiv ℝ F (z + s • d) d := by
      funext s
      exact (hgderiv s).deriv
    have hg2 : ∀ s, HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ F) (z + s • d) d d) s := by
      intro s
      rw [hderivg]
      exact m2_flat_phase_curve_hasDerivAt_fderiv F hF z d s
    have hB : ∀ (s : ℝ), ‖fderiv ℝ (fderiv ℝ F) (z + s • d) d d‖ ≤ M * ‖d‖ * ‖d‖ :=
      fun s => m2_flat_phase_second_deriv_bound hM (z + s • d) d
    have hTay := m2_flat_taylor_bound_of_hasDerivAt_deriv hg_diff hg2 hB
    have hg0 : g 0 = F z := by simp [g]
    have hg0' : deriv g 0 = -τ * ‖G‖ ^ 2 := by
      have hz0 : z + (0 : ℝ) • d = z := by rw [zero_smul, add_zero]
      rw [hderivg]
      change fderiv ℝ F (z + (0 : ℝ) • d) d = -τ * ‖G‖ ^ 2
      rw [hz0]
      show fderiv ℝ F z (0, -(τ • G)) = -τ * ‖G‖ ^ 2
      rw [hG, ← neg_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hg1_nonneg : 0 ≤ g 1 := by
      show 0 ≤ F (z + (1 : ℝ) • d)
      exact hnn _
    have hle := (abs_le.mp hTay).2
    rw [hg0, hg0'] at hle
    have hBval : M * ‖d‖ * ‖d‖ = M * τ ^ 2 * ‖G‖ ^ 2 := by
      rw [hd_norm]; ring
    rw [hBval] at hle
    nlinarith
  by_cases hM_eq : M = 0
  · have hGnorm : ‖G‖ ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < ‖G‖ ^ 2 := lt_of_le_of_ne (sq_nonneg ‖G‖) (Ne.symm hne)
      have hτpos : 0 < (F z + 1) / ‖G‖ ^ 2 :=
        div_pos (by linarith [hnn z]) hpos
      have hle := key ((F z + 1) / ‖G‖ ^ 2) hτpos
      rw [hM_eq, zero_mul, zero_mul, add_zero] at hle
      have hmul : ((F z + 1) / ‖G‖ ^ 2) * ‖G‖ ^ 2 = F z + 1 := by
        exact div_mul_cancel₀ _ (ne_of_gt hpos)
      rw [hmul] at hle
      linarith [hnn z]
    rw [hGnorm, hM_eq]
    simp
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM_eq)
    have hτ : 0 < (2 * M)⁻¹ := inv_pos.mpr (by positivity)
    have hle := key (2 * M)⁻¹ hτ
    have h1 : (4 * M)⁻¹ * ‖G‖ ^ 2 ≤ F z := by
      have hle2 : (2 * M)⁻¹ * ‖G‖ ^ 2 - M * ((2 * M)⁻¹) ^ 2 * ‖G‖ ^ 2 ≤ F z := by
        linarith
      have hcoef : (2 * M)⁻¹ - M * ((2 * M)⁻¹) ^ 2 = (4 * M)⁻¹ := by
        field_simp
        ring
      calc (4 * M)⁻¹ * ‖G‖ ^ 2 =
            ((2 * M)⁻¹ - M * ((2 * M)⁻¹) ^ 2) * ‖G‖ ^ 2 := by rw [hcoef]
        _ = (2 * M)⁻¹ * ‖G‖ ^ 2 - M * ((2 * M)⁻¹) ^ 2 * ‖G‖ ^ 2 := by ring
        _ ≤ F z := hle2
    have hpos4 : 0 < 4 * M := by positivity
    have h2 : ‖G‖ ^ 2 ≤ F z * (4 * M) := by
      have h := mul_le_mul_of_nonneg_left h1 hpos4.le
      have hleft : (4 * M) * ((4 * M)⁻¹ * ‖G‖ ^ 2) = ‖G‖ ^ 2 := by
        field_simp
      have hright : (4 * M) * F z = F z * (4 * M) := by ring
      rwa [hleft, hright] at h
    have hnormmap : ‖(InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ =
        ‖(fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ :=
      (InnerProductSpace.toDual ℝ Pos).symm.norm_map _
    have h2' : ‖(InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ ^ 2 ≤ F z * (4 * M) := h2
    rw [hnormmap] at h2'
    rw [hnormmap]
    simpa [mul_comm] using h2'

/-- Pointwise bound `‖ψ_t(z)‖² f_t(z) ≤ C` for a flat profile
(no strict positivity or bounded score needed). -/
theorem m2_flat_score_sq_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ‖velocityScore f t z‖ ^ 2 * f t z ≤ C := by
  obtain ⟨M, hM0, hM⟩ := m2_flat_second_deriv_bound hf
  refine ⟨4 * M, ?_, fun z => ?_⟩
  · nlinarith [hM0]
  · by_cases hz : f t z = 0
    · rw [velocityScore_of_zero f t z hz]
      simp [hM0]
    · have hzpos : 0 < f t z := lt_of_le_of_ne (hf.nonnegative t ht z) (Ne.symm hz)
      have hformula := m2_flat_velocityScore_formula hf ht hz
      have hG := m2_flat_velocityGrad_sq_le (hf.schwartz.contDiff t ht) (hf.nonnegative t ht)
        hM0 (hM t ht) z
      rw [hformula, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le)]
      have hcalc : ((f t z)⁻¹ * ‖(InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖) ^ 2 * f t z =
          ‖(InnerProductSpace.toDual ℝ Pos).symm
            ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ ^ 2 / f t z := by
        field_simp
      rw [hcalc]
      exact (div_le_iff₀ hzpos).mpr hG

/-- Measurability of the velocity score for a flat profile. -/
theorem m2_flat_score_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => velocityScore f t z) := by
  have hcont : Continuous (fun z : Phase => f t z) := m2_flat_density_continuous hf ht
  have hDcont : Continuous (fun z : Phase =>
      (fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    ((hf.schwartz.contDiff t ht).continuous_fderiv (by simp)).clm_comp continuous_const
  let cand : Phase → Pos := fun z =>
    if f t z = 0 then 0 else
      (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))
  have hcand : Measurable cand := by
    have hset : MeasurableSet {z : Phase | f t z = 0} :=
      hcont.measurable (measurableSet_singleton (0 : ℝ))
    have hbranch : Measurable (fun z : Phase =>
        (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))) := by
      have hinv : Measurable (fun z : Phase => (f t z)⁻¹) := hcont.measurable.inv
      have hdual : Measurable (fun z : Phase =>
          (InnerProductSpace.toDual ℝ Pos).symm
            ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))) :=
        (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp hDcont.measurable
      exact hinv.smul hdual
    exact Measurable.ite hset measurable_const hbranch
  have heq : cand = fun z : Phase => velocityScore f t z := by
    funext z
    by_cases hz : f t z = 0
    · simp [cand, hz, velocityScore_of_zero f t z hz]
    · have hpos : 0 < f t z := lt_of_le_of_ne (hf.nonnegative t ht z) (Ne.symm hz)
      apply ext_inner_right ℝ
      intro w
      have h1 := m2_flat_score_inner hf ht hz w
      have h2 : ⟪cand z, w⟫_ℝ = (f t z)⁻¹ * fderiv ℝ (f t) z (0, w) := by
        have hc : cand z = (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
            ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
          simp [cand, hz]
        rw [hc, inner_smul_left, InnerProductSpace.toDual_symm_apply]
        simp [real_inner_comm]
      rw [h2, ← h1]
      field_simp
  rw [← heq]
  exact hcand

/-! ## Integrability against `f_t^{1/2}` and the physical force kernel -/

/-- Stronger Schwartz decay `‖f_t‖ ≤ C ⟨z⟩^{-16}`, used for square roots. -/
theorem m2_flat_decay_value16 {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * japaneseBracket z ^ (-(16 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hf.schwartz.bound 0 16
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hjb := japaneseBracket_pos z
  have hb := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hb
  have h16 : japaneseBracket z ^ (16 : ℝ) = japaneseBracket z ^ (16 : ℕ) :=
    Real.rpow_natCast (japaneseBracket z) 16
  rw [← h16] at hb
  have hpow : japaneseBracket z ^ (-(16 : ℝ)) =
      (japaneseBracket z ^ (16 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hjb.le]
  rw [hpow]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hjb 16)).2 (by simpa [mul_comm] using hb)

/-- Uniform integrability and integral bound of `f_t^{1/2}` on phase space. -/
theorem m2_flat_sqrt_integral_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    ∃ Cint : ℝ, 0 ≤ Cint ∧ ∀ t ∈ profileTimeInterval T,
      Integrable (fun z : Phase => (f t z) ^ (1 / 2 : ℝ)) (volume : Measure Phase) ∧
        ∫ z : Phase, (f t z) ^ (1 / 2 : ℝ) ∂(volume : Measure Phase) ≤ Cint := by
  obtain ⟨C0, hC0, hC⟩ := m2_flat_decay_value16 hf
  let g : Phase → ℝ := fun z => Real.sqrt C0 * japaneseBracket z ^ (-(8 : ℝ))
  have hgI : Integrable g (volume : Measure Phase) :=
    (pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul (Real.sqrt C0)
  have hg0 : 0 ≤ Real.sqrt C0 := Real.sqrt_nonneg C0
  have hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      0 ≤ (f t z) ^ (1 / 2 : ℝ) ∧ (f t z) ^ (1 / 2 : ℝ) ≤ g z := by
    intro t ht z
    have hnn := hf.nonnegative t ht z
    have hle := hC t ht z
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hle
    refine ⟨Real.rpow_nonneg hnn _, ?_⟩
    calc (f t z) ^ (1 / 2 : ℝ)
        ≤ (C0 * japaneseBracket z ^ (-(16 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hnn hle (by norm_num)
      _ = Real.sqrt C0 * japaneseBracket z ^ (-(8 : ℝ)) := by
          rw [Real.mul_rpow hC0 (Real.rpow_nonneg (japaneseBracket_pos z).le _),
            Real.sqrt_eq_rpow]
          congr 1
          rw [← Real.rpow_mul (japaneseBracket_pos z).le]
          norm_num
  refine ⟨∫ z : Phase, g z ∂(volume : Measure Phase), ?_, fun t ht => ?_⟩
  · exact integral_nonneg fun z => mul_nonneg hg0
      (Real.rpow_nonneg (japaneseBracket_pos z).le _)
  have hmeas : AEStronglyMeasurable (fun z : Phase => (f t z) ^ (1 / 2 : ℝ))
      (volume : Measure Phase) :=
    ((m2_flat_density_continuous hf ht).rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable
  have hI : Integrable (fun z : Phase => (f t z) ^ (1 / 2 : ℝ)) (volume : Measure Phase) :=
    hgI.mono' hmeas (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpt t ht z).1]
      exact (hpt t ht z).2)
  exact ⟨hI, integral_mono hI hgI (fun z => (hpt t ht z).2)⟩

/-- Uniform bound of `∫ |K(x - y)| sqrt(f_t(y,v)) dw` over phase space,
with no density inside the Riesz kernel integral. -/
theorem m2_flat_K_half_integral_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ CK2 : ENNReal, CK2 < ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ x0 : Pos,
      ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x0 - w.1)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤ CK2 := by
  obtain ⟨C, hC0, hC⟩ := m2_flat_decay_value16 hf
  let D : ℝ := Real.sqrt C * 2 ^ 8
  have hD0 : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg C) (by positivity)
  have hpt : ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      (f t w) ^ (1 / 2 : ℝ) ≤
        D * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro t ht w
    have hnn := hf.nonnegative t ht w
    have hle := hC t ht w
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hle
    calc (f t w) ^ (1 / 2 : ℝ)
        ≤ (C * japaneseBracket w ^ (-(16 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hnn hle (by norm_num)
      _ = Real.sqrt C * japaneseBracket w ^ (-(8 : ℝ)) := by
          rw [Real.mul_rpow hC0 (Real.rpow_nonneg (japaneseBracket_pos w).le _),
            Real.sqrt_eq_rpow]
          congr 1
          rw [← Real.rpow_mul (japaneseBracket_pos w).le]
          norm_num
      _ ≤ Real.sqrt C * (2 ^ 8 *
            ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) := by
          gcongr
          exact pr_jb_pow_bound w
      _ = D * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
          dsimp only [D]
          ring
  have hA0 : ∀ y : Pos, 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := fun y =>
    Real.rpow_nonneg (by positivity) _
  have hq := pr_weight_lintegral_lt_top (pr_q_integrable hα) (pr_q_nonneg α)
  have hA := pr_weight_lintegral_lt_top pr_ipow4_integrable hA0
  refine ⟨ENNReal.ofReal D * ((∫⁻ y, ENNReal.ofReal (pr_q α y) ∂(volume : Measure Pos)) +
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
      ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨hq, hA⟩)) hA, fun t ht x0 => ?_⟩
  have hKy : Measurable (fun y : Pos => ENNReal.ofReal ‖rieszKernel α (x0 - y)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)).norm.ennreal_ofReal
  have hAy : Measurable (fun y : Pos => ENNReal.ofReal (D * (1 + ‖y‖) ^ (-(4 : ℝ)))) :=
    (measurable_const.mul ((measurable_const.add measurable_norm).pow_const _)).ennreal_ofReal
  have hAv : Measurable (fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ)))) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  have hstep : ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x0 - w.1)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)
      ≤ ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x0 - w.1)‖ *
        ENNReal.ofReal (D * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ)))) ∂(volume : Measure Phase) := by
    refine lintegral_mono fun w => ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hpt t ht w)) zero_le
  refine hstep.trans ?_
  have hmaj : (fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x0 - w.1)‖ *
        ENNReal.ofReal (D * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ))))) =
      fun w : Phase => (ENNReal.ofReal ‖rieszKernel α (x0 - w.1)‖ *
          ENNReal.ofReal (D * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    funext w
    have hD1 : 0 ≤ D * (1 + ‖w.1‖) ^ (-(4 : ℝ)) := mul_nonneg hD0 (hA0 w.1)
    conv_rhs => rw [mul_assoc, ← ENNReal.ofReal_mul hD1]
    congr 2
    ring
  rw [hmaj]
  calc ∫⁻ w : Phase, (ENNReal.ofReal ‖rieszKernel α (x0 - w.1)‖ *
          ENNReal.ofReal (D * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) ∂(volume : Measure Phase)
      = (∫⁻ y : Pos, ENNReal.ofReal ‖rieszKernel α (x0 - y)‖ *
            ENNReal.ofReal (D * (1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
          ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
        lintegral_prod_mul (f := fun y : Pos => ENNReal.ofReal ‖rieszKernel α (x0 - y)‖ *
            ENNReal.ofReal (D * (1 + ‖y‖) ^ (-(4 : ℝ))))
          (g := fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))))
          (hKy.mul hAy).aemeasurable hAv.aemeasurable
    _ ≤ _ := mul_le_mul_of_nonneg_right (pr_row_yintegral hα hD0 x0) zero_le

/-- Uniform bound of the physical force kernel integrated against
`f_t^{1/2}` over phase space. -/
theorem m2_flat_force_half_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ w0 : Phase,
      ∫⁻ w : Phase, ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤
          ENNReal.ofReal C := by
  obtain ⟨CK2, hCK2, hKbound⟩ := m2_flat_K_half_integral_bound hf hα
  obtain ⟨ME, hME0, hME⟩ := m2_flat_rieszField_bounded hf hα
  obtain ⟨Cint, hCint0, hCint⟩ := m2_flat_sqrt_integral_bound hf
  refine ⟨CK2.toReal + ME * Cint, ?_, fun t ht w0 => ?_⟩
  · have h1 : 0 ≤ CK2.toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ ME * Cint := mul_nonneg hME0 hCint0
    linarith
  obtain ⟨hInt, hIntle⟩ := hCint t ht
  have hg : (fun w : Phase => (f t w) ^ (1 / 2 : ℝ)) =
      fun w : Phase => (f t w) ^ (1 / 2 : ℝ) := rfl
  have hlint_sqrt : ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))
      ∂(volume : Measure Phase) ≤ ENNReal.ofReal Cint := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hf.nonnegative t ht z) _)]
    exact ENNReal.ofReal_le_ofReal hIntle
  have hpt : ∀ w : Phase,
      ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal ME * ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) := by
    intro w
    have h1 : ‖linearisedForceKernel α f t w0 w‖ ≤
        ‖rieszKernel α (position w0 - w.1)‖ + ME := by
      unfold linearisedForceKernel
      have hKsame : position w = w.1 := rfl
      rw [hKsame]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hME t ht (position w0)))
    have h2 : ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ ≤
        ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ + ENNReal.ofReal ME := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) hME0]
      exact ENNReal.ofReal_le_ofReal h1
    have h3 : ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ≤
        (ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ + ENNReal.ofReal ME) *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 zero_le
    rwa [add_mul] at h3
  have hlin : ∫⁻ w : Phase, ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤
      CK2 + ENNReal.ofReal ME * ENNReal.ofReal Cint := by
    calc ∫⁻ w : Phase, ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)
        ≤ ∫⁻ w : Phase, (ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) +
            ENNReal.ofReal ME * ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))
            ∂(volume : Measure Phase) := lintegral_mono hpt
      _ = (∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)) +
            ENNReal.ofReal ME * (∫⁻ w : Phase,
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)) := by
          rw [lintegral_add_left]
          · congr 1
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          · exact (((pr_rieszKernel_measurable α).comp
              (measurable_const.sub measurable_fst)).norm.ennreal_ofReal).mul
              (((m2_flat_density_continuous hf ht).rpow_const
                (fun _ => Or.inr (by norm_num))).measurable.ennreal_ofReal)
      _ ≤ CK2 + ENNReal.ofReal ME * ENNReal.ofReal Cint := by
          refine add_le_add (hKbound t ht (position w0)) ?_
          exact mul_le_mul_of_nonneg_left hlint_sqrt bot_le
  refine hlin.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hME0]
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hME0 hCint0)]
  rw [ENNReal.ofReal_toReal hCK2.ne]

/-- Uniform column bound of the physical force kernel integrated against
`f_t^{1/2}` over phase space (first argument varies). -/
theorem m2_flat_force_half_col_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ w0 : Phase,
      ∫⁻ w : Phase, ENNReal.ofReal ‖linearisedForceKernel α f t w w0‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤
          ENNReal.ofReal C := by
  obtain ⟨CK2, hCK2, hKbound⟩ := m2_flat_K_half_integral_bound hf hα
  obtain ⟨ME, hME0, hME⟩ := m2_flat_rieszField_bounded hf hα
  obtain ⟨Cint, hCint0, hCint⟩ := m2_flat_sqrt_integral_bound hf
  refine ⟨CK2.toReal + ME * Cint, ?_, fun t ht w0 => ?_⟩
  · have h1 : 0 ≤ CK2.toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ ME * Cint := mul_nonneg hME0 hCint0
    linarith
  obtain ⟨hInt, hIntle⟩ := hCint t ht
  have hlint_sqrt : ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))
      ∂(volume : Measure Phase) ≤ ENNReal.ofReal Cint := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hf.nonnegative t ht z) _)]
    exact ENNReal.ofReal_le_ofReal hIntle
  have hpt : ∀ w : Phase,
      ENNReal.ofReal ‖linearisedForceKernel α f t w w0‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal ME * ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) := by
    intro w
    have h1 : ‖linearisedForceKernel α f t w w0‖ ≤
        ‖rieszKernel α (position w0 - w.1)‖ + ME := by
      unfold linearisedForceKernel
      have hKeq : ‖rieszKernel α (position w - position w0)‖ =
          ‖rieszKernel α (position w0 - w.1)‖ := by
        simpa [position] using pr_norm_riesz_sub_comm α (position w) (position w0)
      exact (norm_sub_le _ _).trans (add_le_add hKeq.le (hME t ht (position w)))
    have h2 : ENNReal.ofReal ‖linearisedForceKernel α f t w w0‖ ≤
        ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ + ENNReal.ofReal ME := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) hME0]
      exact ENNReal.ofReal_le_ofReal h1
    have h3 : ENNReal.ofReal ‖linearisedForceKernel α f t w w0‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ≤
        (ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ + ENNReal.ofReal ME) *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 zero_le
    rwa [add_mul] at h3
  have hlin : ∫⁻ w : Phase, ENNReal.ofReal ‖linearisedForceKernel α f t w w0‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤
      CK2 + ENNReal.ofReal ME * ENNReal.ofReal Cint := by
    calc ∫⁻ w : Phase, ENNReal.ofReal ‖linearisedForceKernel α f t w w0‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)
        ≤ ∫⁻ w : Phase, (ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) +
            ENNReal.ofReal ME * ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))
            ∂(volume : Measure Phase) := lintegral_mono hpt
      _ = (∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (position w0 - w.1)‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)) +
            ENNReal.ofReal ME * (∫⁻ w : Phase,
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)) := by
          rw [lintegral_add_left]
          · congr 1
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          · exact (((pr_rieszKernel_measurable α).comp
              (measurable_const.sub measurable_fst)).norm.ennreal_ofReal).mul
              (((m2_flat_density_continuous hf ht).rpow_const
                (fun _ => Or.inr (by norm_num))).measurable.ennreal_ofReal)
      _ ≤ CK2 + ENNReal.ofReal ME * ENNReal.ofReal Cint := by
          refine add_le_add (hKbound t ht (position w0)) ?_
          exact mul_le_mul_of_nonneg_left hlint_sqrt bot_le
  refine hlin.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hME0]
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hME0 hCint0)]
  rw [ENNReal.ofReal_toReal hCK2.ne]

end RieszChaos.ProofsB
