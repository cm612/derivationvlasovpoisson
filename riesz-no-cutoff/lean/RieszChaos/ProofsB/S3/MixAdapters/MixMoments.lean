module

public import RieszChaos.ProofsB.S3.MixAdapters.MixLawProps

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Uniform moments of the transported second component `h_t = G ∘ Φ_{0,t}`. -/
lemma mixture_component_moment_bound {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {G : Phase → ℝ}
    (hT : 0 < T) (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGcont : Continuous G)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      ∫ z : Phase, (1 + ‖z‖) ^ k * |mixComp G Φ t z|
        ∂(volume : Measure Phase) ≤ C := by
  obtain ⟨C0, hC00, hC0⟩ :=
    mixComp_rapid_decay hT hchar hGdec hfgrow (k + 8)
  let I : ℝ := ∫ z : Phase, (1 + ‖z‖) ^ (-(8 : ℝ)) ∂(volume : Measure Phase)
  have hIint := one_add_norm_phase_integrable_neg_eight
  have hI0 : 0 ≤ I := integral_nonneg fun z => Real.rpow_nonneg (by positivity) _
  refine ⟨C0 * I, mul_nonneg hC00 hI0, ?_⟩
  intro t ht
  have hmeas : Measurable (fun z : Phase =>
      (1 + ‖z‖) ^ k * |mixComp G Φ t z|) :=
    ((continuous_const.add continuous_norm).pow k).measurable.mul
      (mixComp_measurable hchar hGcont ht).norm
  have hdec : ∀ z : Phase, ‖(1 + ‖z‖) ^ k * |mixComp G Φ t z|‖ ≤
      C0 * (1 + ‖z‖) ^ (-(8 : ℝ)) := by
    intro z
    have h := hC0 t ht z
    have hpos : 0 < 1 + ‖z‖ := by positivity
    have hA0 : 0 ≤ (1 + ‖z‖) ^ k * |mixComp G Φ t z| :=
      mul_nonneg (by positivity) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hA0]
    have hle : (1 + ‖z‖) ^ k * |mixComp G Φ t z| ≤
        C0 / (1 + ‖z‖) ^ 8 := by
      rw [le_div_iff₀ (pow_pos hpos 8)]
      have heq : ((1 + ‖z‖) ^ k * |mixComp G Φ t z|) * (1 + ‖z‖) ^ 8 =
          (1 + ‖z‖) ^ (k + 8) * |mixComp G Φ t z| := by
        rw [pow_add]; ring
      rw [heq]
      simpa [mul_comm] using h
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
      RieszChaos.Proofs.pr_rpow_neg_nat hpos 8]
    rw [div_eq_mul_inv] at hle
    exact hle
  have hint : Integrable (fun z : Phase =>
      (1 + ‖z‖) ^ k * |mixComp G Φ t z|) (volume : Measure Phase) := by
    refine (hIint.const_mul C0).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    exact hdec z
  calc ∫ z : Phase, (1 + ‖z‖) ^ k * |mixComp G Φ t z|
        ∂(volume : Measure Phase)
      ≤ ∫ z : Phase, C0 * (1 + ‖z‖) ^ (-(8 : ℝ)) ∂(volume : Measure Phase) := by
        apply integral_mono hint (hIint.const_mul C0)
        intro z
        have h := hdec z
        rwa [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))] at h
    _ = C0 * I := by rw [integral_const_mul]

/-- Uniform moments of the transported component law
`vlasovMeasure (mixComp G Φ) t` itself. -/
lemma mixture_component_vlasovMeasure_moment_bound {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {G : Phase → ℝ}
    (hT : 0 < T) (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGcont : Continuous G)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      ∫ z : Phase, (1 + ‖z‖) ^ k
        ∂(vlasovMeasure (mixComp G Φ) t) ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    mixture_component_moment_bound hT hchar hGcont hGdec hfgrow k
  refine ⟨C, hC0, fun t ht => ?_⟩
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (mixComp G Φ t z)) :=
    ENNReal.measurable_ofReal.comp (mixComp_measurable hchar hGcont ht)
  have heq : (∫ z : Phase, (1 + ‖z‖) ^ k ∂(vlasovMeasure (mixComp G Φ) t)) =
      ∫ z : Phase, (1 + ‖z‖) ^ k * |mixComp G Φ t z|
        ∂(volume : Measure Phase) := by
    unfold vlasovMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)
      (fun z : Phase => (1 + ‖z‖) ^ k)]
    apply integral_congr_ae
    filter_upwards with z
    have hnn : 0 ≤ mixComp G Φ t z := hGpos (Φ 0 t z)
    rw [ENNReal.toReal_ofReal hnn, abs_of_nonneg hnn, smul_eq_mul, mul_comm]
  rw [heq]
  exact hC t ht

/-- Product moments `(1+‖x‖)^a (1+‖v‖)^b` of the mixture law, uniform in `N`. -/
lemma mixture_F_product_moment_bound {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hflat : FlatProfile α T g)
    (hchar : IsVlasovCharacteristicFamily α T g Φ)
    (hGcont : Continuous G)
    (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      ∫ z : Phase, (1 + ‖z.1‖) ^ a * (1 + ‖z.2‖) ^ b * F N t z
        ∂(volume : Measure Phase) ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    mixture_F_moment_bound hflat hchar hGdec hGcont hfgrow hnonneg hGpos hF (a + b)
  refine ⟨C, hC0, fun N hN t ht => ?_⟩
  have hmajor : Integrable (fun z : Phase =>
      (1 + ‖z‖) ^ (a + b) * F N t z) (volume : Measure Phase) := by
    -- dominated by the same `(1+‖z‖)^(-8)` envelope used above
    obtain ⟨C8, hC80, hC8⟩ :=
      mixture_F_decay hflat hchar hGdec hfgrow hnonneg hGpos hF (a + b + 8)
    have hmeas : Measurable (fun z : Phase =>
        (1 + ‖z‖) ^ (a + b) * F N t z) :=
      ((continuous_const.add continuous_norm).pow (a + b)).measurable.mul
        (mixture_F_measurable hflat hchar hGcont hF N ht)
    refine (one_add_norm_phase_integrable_neg_eight.const_mul C8).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    have h := hC8 N hN t ht z
    have hnn := mixture_F_nonneg hnonneg hGpos hF N ht z
    have hpos : 0 < 1 + ‖z‖ := by positivity
    have hle : (1 + ‖z‖) ^ (a + b) * F N t z ≤ C8 / (1 + ‖z‖) ^ 8 := by
      rw [le_div_iff₀ (pow_pos hpos 8)]
      have heq : ((1 + ‖z‖) ^ (a + b) * F N t z) * (1 + ‖z‖) ^ 8 =
          (1 + ‖z‖) ^ (a + b + 8) * F N t z := by
        rw [pow_add]; ring
      rw [heq]
      have hFabs : |F N t z| = F N t z := abs_of_nonneg hnn
      rw [hFabs] at h
      simpa [mul_comm] using h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
      RieszChaos.Proofs.pr_rpow_neg_nat hpos 8]
    rw [div_eq_mul_inv] at hle
    exact hle
  have hmeas : Measurable (fun z : Phase =>
      (1 + ‖z.1‖) ^ a * (1 + ‖z.2‖) ^ b * F N t z) :=
    ((((continuous_const.add continuous_norm).comp continuous_fst).pow a).mul
      (((continuous_const.add continuous_norm).comp continuous_snd).pow b)).measurable.mul
        (mixture_F_measurable hflat hchar hGcont hF N ht)
  have hle : ∀ z : Phase, (1 + ‖z.1‖) ^ a * (1 + ‖z.2‖) ^ b * F N t z ≤
      (1 + ‖z‖) ^ (a + b) * F N t z := by
    intro z
    have hnn := mixture_F_nonneg hnonneg hGpos hF N ht z
    have h1 : 1 + ‖z.1‖ ≤ 1 + ‖z‖ := by
      have : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      linarith
    have h2 : 1 + ‖z.2‖ ≤ 1 + ‖z‖ := by
      have : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      linarith
    have hprod : (1 + ‖z.1‖) ^ a * (1 + ‖z.2‖) ^ b ≤ (1 + ‖z‖) ^ (a + b) := by
      calc (1 + ‖z.1‖) ^ a * (1 + ‖z.2‖) ^ b
          ≤ (1 + ‖z‖) ^ a * (1 + ‖z‖) ^ b :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 a)
              (pow_le_pow_left₀ (by positivity) h2 b) (by positivity) (by positivity)
        _ = (1 + ‖z‖) ^ (a + b) := by rw [← pow_add]
    exact mul_le_mul_of_nonneg_right hprod hnn
  have hint : Integrable (fun z : Phase =>
      (1 + ‖z.1‖) ^ a * (1 + ‖z.2‖) ^ b * F N t z) (volume : Measure Phase) := by
    refine hmajor.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    have hnn := mixture_F_nonneg hnonneg hGpos hF N ht z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
    exact hle z
  calc ∫ z : Phase, (1 + ‖z.1‖) ^ a * (1 + ‖z.2‖) ^ b * F N t z
        ∂(volume : Measure Phase)
      ≤ ∫ z : Phase, (1 + ‖z‖) ^ (a + b) * F N t z
        ∂(volume : Measure Phase) :=
        integral_mono hint hmajor hle
    _ ≤ C := hC N hN t ht

/-- Gaussian spatial and velocity decay of the flat profile `g`. -/
lemma flat_g_gaussian_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hflat : FlatProfile α T g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      g t (x, v) ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := FlatM4.schwartz_value_bound hflat
  refine ⟨C, hC0, fun t ht x v => ?_⟩
  have h := hC t ht (x, v)
  have hnn := hflat.nonnegative t ht (x, v)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn] at h
  have hprod : (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 ≤
      (1 + phaseNormSq ((x, v) : Phase)) ^ 4 := by
    have hbase : (1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2) ≤
        (1 + phaseNormSq ((x, v) : Phase)) ^ 2 := by
      unfold phaseNormSq
      simp only
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖v‖, mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖v‖)]
    calc (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2
        = ((1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2)) ^ 2 := by ring
      _ ≤ ((1 + phaseNormSq ((x, v) : Phase)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hbase 2
      _ = (1 + phaseNormSq ((x, v) : Phase)) ^ 4 := by ring
  have hphase_pos : 0 ≤ 1 + phaseNormSq ((x, v) : Phase) := by
    linarith [phaseNormSq_nonneg ((x, v) : Phase)]
  have hkey : (1 + phaseNormSq ((x, v) : Phase)) ^ 4 * g t (x, v) ≤ C := by
    have hphase_pos' : 0 < 1 + phaseNormSq ((x, v) : Phase) := by
      linarith [phaseNormSq_nonneg ((x, v) : Phase)]
    have h4pos : 0 < (1 + phaseNormSq ((x, v) : Phase)) ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h h4pos.le
    have hcancel : (1 + phaseNormSq ((x, v) : Phase)) ^ 4 *
        (C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ)) = C := by
      rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num,
        RieszChaos.Proofs.pr_rpow_neg_nat hphase_pos' 4]
      field_simp
    rw [← hcancel]
    exact hmul
  have hbig : (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 * g t (x, v) ≤ C := by
    have := mul_le_mul_of_nonneg_right hprod hnn
    calc (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2 * g t (x, v)
        ≤ (1 + phaseNormSq ((x, v) : Phase)) ^ 4 * g t (x, v) := by
          simpa [mul_assoc] using this
      _ ≤ C := hkey
  have hpx : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hpv : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hdiv : g t (x, v) ≤
      C / ((1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2) := by
    rw [le_div_iff₀ (mul_pos (pow_pos hpx 2) (pow_pos hpv 2))]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hbig
  calc g t (x, v) ≤ C / ((1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖v‖ ^ 2) ^ 2) := hdiv
    _ = C * (((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹) := by
        rw [div_eq_mul_inv, mul_inv]
    _ = C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
        rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
          RieszChaos.Proofs.pr_rpow_neg_nat hpx 2,
          RieszChaos.Proofs.pr_rpow_neg_nat hpv 2]
        ring

/-- Velocity decay of the flat profile `g`. -/
lemma flat_g_velocity_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hflat : FlatProfile α T g) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      g t (x, v) ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := FlatM4.schwartz_value_bound hflat
  refine ⟨C, hC0, fun t ht x v => ?_⟩
  have h := hC t ht (x, v)
  have hnn := hflat.nonnegative t ht (x, v)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn] at h
  have hle : 1 + ‖v‖ ^ 2 ≤ 1 + phaseNormSq ((x, v) : Phase) := by
    unfold phaseNormSq; simp only
    nlinarith [sq_nonneg ‖x‖]
  have hpow : (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) ≤
      (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
    exact Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2) hle (by norm_num)
  calc g t (x, v) ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
    _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by gcongr

end RieszChaos.ProofsB.MixAdapters
