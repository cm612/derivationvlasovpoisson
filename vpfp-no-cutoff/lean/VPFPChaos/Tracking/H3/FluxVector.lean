module

public import VPFPChaos.Tracking.H3.FluxDensity
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Order.Filter.Finite

/-!
# M6: vector flux representatives from scalar densities

Assembles the componentwise Radon--Nikodym densities of `FluxDensity.lean` into
a `Pos`-valued flux representative.  The exact norm bound `‖J z‖ ≤ M h z` is
recovered from the pairing by testing against the measurable unit vector field
`1_A J / ‖J‖`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M6

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Coordinate norm bound in `Pos = ℝ³`. -/
lemma trkH3_flux_pos_norm_le_sum_coords (v : Pos) : ‖v‖ ≤ ∑ r : Fin 3, ‖v.ofLp r‖ := by
  have hv : ‖v‖ = Real.sqrt (∑ r : Fin 3, ‖v.ofLp r‖ ^ 2) := EuclideanSpace.norm_eq v
  rw [hv]
  have hSnn : 0 ≤ ∑ r : Fin 3, ‖v.ofLp r‖ := Finset.sum_nonneg fun r _ => norm_nonneg _
  have hsq : (∑ r : Fin 3, ‖v.ofLp r‖ ^ 2) ≤ (∑ r : Fin 3, ‖v.ofLp r‖) ^ 2 := by
    calc ∑ r : Fin 3, ‖v.ofLp r‖ ^ 2
        ≤ ∑ r : Fin 3, (∑ s : Fin 3, ‖v.ofLp s‖) * ‖v.ofLp r‖ := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hxr : ‖v.ofLp r‖ ≤ ∑ s : Fin 3, ‖v.ofLp s‖ :=
            Finset.single_le_sum (fun s _ => norm_nonneg (v.ofLp s)) (Finset.mem_univ r)
          have hx0 : 0 ≤ ‖v.ofLp r‖ := norm_nonneg _
          nlinarith [sq_nonneg ‖v.ofLp r‖]
      _ = (∑ s : Fin 3, ‖v.ofLp s‖) * (∑ r : Fin 3, ‖v.ofLp r‖) := by
          rw [← Finset.mul_sum]
      _ = (∑ r : Fin 3, ‖v.ofLp r‖) ^ 2 := by ring
  calc Real.sqrt (∑ r : Fin 3, ‖v.ofLp r‖ ^ 2)
      ≤ Real.sqrt ((∑ r : Fin 3, ‖v.ofLp r‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ r : Fin 3, ‖v.ofLp r‖ := Real.sqrt_sq hSnn

/-- Coordinate projection is measurable on `Pos`. -/
lemma trkH3_flux_measurable_ofLp : Measurable (fun v : Pos => v.ofLp) :=
  WithLp.measurable_ofLp 2 (Fin 3 → ℝ)


/-- The normalized vector of a `Pos` vector pairs to its norm. -/
lemma trkH3_flux_inner_inv_norm_smul (v : Pos) :
    inner ℝ v ((‖v‖)⁻¹ • v) = ‖v‖ := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  · field_simp [hv]

/-- The normalized vector of a `Pos` vector has norm at most one. -/
lemma trkH3_flux_norm_inv_norm_smul_le (v : Pos) : ‖(‖v‖)⁻¹ • v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  · rw [inv_mul_cancel₀ hv]

/-- Vector-valued Radon--Nikodym flux representative for a bounded measurable
`F : Ω → Fin k → Pos` pushed through `φ` with density `h`. -/
theorem trkH3_flux_vector_density_exists
    {Ω X : Type*} [MeasurableSpace Ω] [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : Ω → X} (hφ : Measurable φ)
    {h : X → ℝ} (hh_nn : ∀ z, 0 ≤ h z) (hh_meas : Measurable h)
    (hdens : μ.map φ = (volume : Measure X).withDensity (fun z => ENNReal.ofReal (h z)))
    {k : ℕ} {F : Ω → Fin k → Pos}
    (hF_meas : ∀ (i : Fin k) (r : Fin 3), Measurable (fun ω => (F ω i).ofLp r))
    {M : ℝ} (hM : 0 ≤ M) (hF_bound : ∀ᵐ ω ∂μ, ∀ i, ‖F ω i‖ ≤ M) :
    ∃ J : Fin k → X → Pos, (∀ i, Measurable (J i)) ∧
      (∀ᵐ z ∂(volume : Measure X), ∀ i, ‖J i z‖ ≤ M * h z) ∧
      (∀ (Y : Fin k → X → Pos),
        (∀ i, Measurable (Y i)) → (∃ CY : ℝ, 0 ≤ CY ∧ ∀ i z, ‖Y i z‖ ≤ CY) →
        ∫ z, ∑ i, inner ℝ (J i z) (Y i z) ∂(volume : Measure X) =
          ∫ ω, ∑ i, inner ℝ (F ω i) (Y i (φ ω)) ∂μ) := by
  classical
  have hscalar : ∀ (i : Fin k) (r : Fin 3),
      ∃ j : X → ℝ, Measurable j ∧
        (∀ᵐ z ∂(volume : Measure X), |j z| ≤ M * h z) ∧
        (∀ g : X → ℝ, Measurable g → (∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ z, |g z| ≤ Cg) →
          ∫ z, j z * g z ∂(volume : Measure X) = ∫ ω, (F ω i).ofLp r * g (φ ω) ∂μ) := by
    intro i r
    refine trkH3_flux_scalar_density_exists (μ := μ) (φ := φ) hφ hh_nn hh_meas hdens
      (f := fun ω => (F ω i).ofLp r) (hF_meas i r) hM ?_
    filter_upwards [hF_bound] with ω hω
    have hcoord : ‖(F ω i).ofLp r‖ ≤ ‖F ω i‖ := PiLp.norm_apply_le (F ω i) r
    rw [Real.norm_eq_abs] at hcoord
    exact le_trans hcoord (hω i)
  let j : Fin k → Fin 3 → X → ℝ := fun i r => Classical.choose (hscalar i r)
  have hj_spec : ∀ (i : Fin k) (r : Fin 3),
      Measurable (j i r) ∧
        (∀ᵐ z ∂(volume : Measure X), |j i r z| ≤ M * h z) ∧
        (∀ g : X → ℝ, Measurable g → (∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ z, |g z| ≤ Cg) →
          ∫ z, j i r z * g z ∂(volume : Measure X) =
            ∫ ω, (F ω i).ofLp r * g (φ ω) ∂μ) :=
    fun i r => Classical.choose_spec (hscalar i r)
  let J : Fin k → X → Pos := fun i z => WithLp.toLp 2 (fun r : Fin 3 => j i r z)
  have hJ_meas : ∀ i, Measurable (J i) := by
    intro i
    have hpi : Measurable (fun z : X => fun r : Fin 3 => j i r z) :=
      measurable_pi_iff.2 fun r => (hj_spec i r).1
    exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp hpi
  have hJ_coord : ∀ (i : Fin k) (r : Fin 3) (z : X), (J i z).ofLp r = j i r z := by
    intro i r z
    simp [J]
  have hh_fin : (∫⁻ z, ENNReal.ofReal (h z) ∂(volume : Measure X)) ≠ ⊤ := by
    have h := congrArg (fun η : Measure X => η Set.univ) hdens
    rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ] at h
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h]
    exact (measure_lt_top μ Set.univ).ne
  have hh_integrable : Integrable h (volume : Measure X) := by
    refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
    exact (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hh_nn)).2 (lt_top_iff_ne_top.mpr hh_fin)
  have hMfin : (∫⁻ z, ENNReal.ofReal (M * h z) ∂(volume : Measure X)) ≠ ⊤ := by
    have h : (∫⁻ z, ENNReal.ofReal (M * h z) ∂(volume : Measure X)) =
        ENNReal.ofReal M * ∫⁻ z, ENNReal.ofReal (h z) ∂(volume : Measure X) := by
      rw [← lintegral_const_mul (μ := (volume : Measure X))
        (f := fun z => ENNReal.ofReal (h z)) (ENNReal.ofReal M)
        (ENNReal.measurable_ofReal.comp hh_meas)]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul hM]
    rw [h]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh_fin
  have hJ_coord_bound : ∀ (i : Fin k) (r : Fin 3),
      ∀ᵐ z ∂(volume : Measure X), |j i r z| ≤ M * h z := fun i r => (hj_spec i r).2.1
  have hJ_coarse : ∀ i, ∀ᵐ z ∂(volume : Measure X), ‖J i z‖ ≤ 3 * M * h z := by
    intro i
    filter_upwards [Filter.eventually_all.2 (fun r : Fin 3 => hJ_coord_bound i r)] with z hz
    calc ‖J i z‖ ≤ ∑ r : Fin 3, ‖(J i z).ofLp r‖ := trkH3_flux_pos_norm_le_sum_coords _
      _ ≤ ∑ r : Fin 3, M * h z := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hc := hz r
        rw [hJ_coord]
        rwa [Real.norm_eq_abs]
      _ = 3 * M * h z := by
        simp [Finset.sum_const, Finset.card_fin]
        ring
  have hJ_norm_integrable : ∀ i, Integrable (fun z => ‖J i z‖) (volume : Measure X) := by
    intro i
    refine Integrable.mono' (hh_integrable.const_mul (3 * M)) ?_ ?_
    · exact (continuous_norm.measurable.comp (hJ_meas i)).aestronglyMeasurable
    · filter_upwards [hJ_coarse i] with z hz
      simpa [Real.norm_of_nonneg (norm_nonneg _), mul_assoc] using hz
  have hJ_pair : ∀ (Y : Fin k → X → Pos),
      (∀ i, Measurable (Y i)) → (∃ CY : ℝ, 0 ≤ CY ∧ ∀ i z, ‖Y i z‖ ≤ CY) →
      ∫ z, ∑ i, inner ℝ (J i z) (Y i z) ∂(volume : Measure X) =
        ∫ ω, ∑ i, inner ℝ (F ω i) (Y i (φ ω)) ∂μ := by
    intro Y hY_meas hY_bd
    obtain ⟨CY, hCY0, hCY⟩ := hY_bd
    have hYr_abs : ∀ (i : Fin k) (z : X) (r : Fin 3), |(Y i z).ofLp r| ≤ CY := by
      intro i z r
      have h1 : ‖(Y i z).ofLp r‖ ≤ ‖Y i z‖ := PiLp.norm_apply_le (Y i z) r
      have h2 : ‖(Y i z).ofLp r‖ = |(Y i z).ofLp r| := Real.norm_eq_abs _
      rw [h2] at h1
      exact le_trans h1 (hCY i z)
    -- a.e. version of hFr_abs
    have hFr_abs_ae : ∀ᵐ ω ∂μ, ∀ (i : Fin k) (r : Fin 3), |(F ω i).ofLp r| ≤ M := by
      filter_upwards [hF_bound] with ω hω i r
      have h1 : ‖(F ω i).ofLp r‖ ≤ ‖F ω i‖ := PiLp.norm_apply_le (F ω i) r
      have h2 : ‖(F ω i).ofLp r‖ = |(F ω i).ofLp r| := Real.norm_eq_abs _
      rw [← h2]
      exact le_trans h1 (hω i)
    have hmeasYr : ∀ i r, Measurable (fun z : X => (Y i z).ofLp r) := by
      intro i r
      exact (measurable_pi_apply r).comp (trkH3_flux_measurable_ofLp.comp (hY_meas i))
    have hmeasF_r : ∀ (i : Fin k) (r : Fin 3), Measurable (fun ω : Ω => (F ω i).ofLp r) := hF_meas
    have hlam : ∀ (i : Fin k),
        (∫ z, inner ℝ (J i z) (Y i z) ∂(volume : Measure X)) =
          ∫ ω, inner ℝ (F ω i) (Y i (φ ω)) ∂μ := by
      intro i
      have hcomp : ∀ r : Fin 3,
          (∫ z, (J i z).ofLp r * (Y i z).ofLp r ∂(volume : Measure X)) =
            ∫ ω, (F ω i).ofLp r * (Y i (φ ω)).ofLp r ∂μ := by
        intro r
        refine (hj_spec i r).2.2 (fun z => (Y i z).ofLp r) (hmeasYr i r) ?_
        exact ⟨CY, hCY0, fun z => hYr_abs i z r⟩
      have hinnerL : ∀ z, inner ℝ (J i z) (Y i z) =
          ∑ r : Fin 3, (J i z).ofLp r * (Y i z).ofLp r := by
        intro z
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [RCLike.inner_apply]
        simp [mul_comm]
      have hinnerR : ∀ ω, inner ℝ (F ω i) (Y i (φ ω)) =
          ∑ r : Fin 3, (F ω i).ofLp r * (Y i (φ ω)).ofLp r := by
        intro ω
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [RCLike.inner_apply]
        simp [mul_comm]
      have hintL : ∀ r : Fin 3, Integrable
          (fun z => (J i z).ofLp r * (Y i z).ofLp r) (volume : Measure X) := by
        intro r
        refine Integrable.mono' ((hh_integrable.const_mul M).mul_const CY) ?_ ?_
        · exact ((hj_spec i r).1.mul (hmeasYr i r)).aestronglyMeasurable
        · filter_upwards [(hj_spec i r).2.1] with z hz
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul hz (hYr_abs i z r) (abs_nonneg _) (mul_nonneg hM (hh_nn z))
      have hintR : ∀ r : Fin 3, Integrable
          (fun ω => (F ω i).ofLp r * (Y i (φ ω)).ofLp r) μ := by
        intro r
        refine Integrable.mono' (integrable_const (M * CY)) ?_ ?_
        · exact ((hmeasF_r i r).mul ((hmeasYr i r).comp hφ)).aestronglyMeasurable
        · filter_upwards [hFr_abs_ae] with ω hω
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hω i r) (hYr_abs i (φ ω) r) (abs_nonneg _) hM
      have hsumL : ∀ z, ∑ r : Fin 3, (J i z).ofLp r * (Y i z).ofLp r =
          inner ℝ (J i z) (Y i z) := fun z => (hinnerL z).symm
      calc ∫ z, inner ℝ (J i z) (Y i z) ∂(volume : Measure X)
          = ∫ z, ∑ r : Fin 3, (J i z).ofLp r * (Y i z).ofLp r ∂(volume : Measure X) :=
              integral_congr_ae (Filter.Eventually.of_forall hinnerL)
        _ = ∑ r : Fin 3, ∫ z, (J i z).ofLp r * (Y i z).ofLp r ∂(volume : Measure X) :=
              integral_finsetSum Finset.univ (fun r _ => hintL r)
        _ = ∑ r : Fin 3, ∫ ω, (F ω i).ofLp r * (Y i (φ ω)).ofLp r ∂μ := by
              exact Finset.sum_congr rfl fun r _ => hcomp r
        _ = ∫ ω, ∑ r : Fin 3, (F ω i).ofLp r * (Y i (φ ω)).ofLp r ∂μ :=
              (integral_finsetSum Finset.univ (fun r _ => hintR r)).symm
        _ = ∫ ω, inner ℝ (F ω i) (Y i (φ ω)) ∂μ := by
              exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hinnerR ω).symm)
    have hmeasF_i : ∀ i : Fin k, Measurable (fun ω : Ω => F ω i) := by
      intro i
      have hpi : Measurable (fun ω : Ω => fun r : Fin 3 => (F ω i).ofLp r) :=
        measurable_pi_iff.2 fun r => hF_meas i r
      exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp hpi
    have hintJL : ∀ i : Fin k, Integrable (fun z => inner ℝ (J i z) (Y i z)) (volume : Measure X) := by
      intro i
      have hinner_meas : Measurable (fun z : X => inner ℝ (J i z) (Y i z)) :=
        continuous_inner.measurable.comp ((hJ_meas i).prodMk (hY_meas i))
      refine Integrable.mono' ((hh_integrable.const_mul (3 * M)).mul_const CY) ?_ ?_
      · exact hinner_meas.aestronglyMeasurable
      · filter_upwards [hJ_coarse i] with z hz
        rw [Real.norm_eq_abs]
        calc |inner ℝ (J i z) (Y i z)|
            ≤ ‖J i z‖ * ‖Y i z‖ := abs_real_inner_le_norm _ _
          _ ≤ (3 * M * h z) * CY := by
              exact mul_le_mul hz (hCY i z) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) hM) (hh_nn z))
          _ = ((3 * M) * h z) * CY := by ring
    have hintJR : ∀ (i : Fin k), Integrable (fun ω : Ω => inner ℝ (F ω i) (Y i (φ ω))) μ := by
      intro i
      have hinner_meas : Measurable (fun ω : Ω => inner ℝ (F ω i) (Y i (φ ω))) :=
        continuous_inner.measurable.comp ((hmeasF_i i).prodMk ((hY_meas i).comp hφ))
      refine Integrable.mono' (integrable_const (M * CY)) hinner_meas.aestronglyMeasurable ?_
      filter_upwards [hF_bound] with ω hω
      rw [Real.norm_eq_abs]
      calc |inner ℝ (F ω i) (Y i (φ ω))|
          ≤ ‖F ω i‖ * ‖Y i (φ ω)‖ := abs_real_inner_le_norm _ _
        _ ≤ M * CY := mul_le_mul (hω i) (hCY i (φ ω)) (norm_nonneg _) hM
    calc ∫ z, ∑ i, inner ℝ (J i z) (Y i z) ∂(volume : Measure X)
        = ∑ i : Fin k, ∫ z, inner ℝ (J i z) (Y i z) ∂(volume : Measure X) :=
            integral_finsetSum Finset.univ (fun i _ => hintJL i)
      _ = ∑ i : Fin k, ∫ ω, inner ℝ (F ω i) (Y i (φ ω)) ∂μ := by
            exact Finset.sum_congr rfl fun i _ => hlam i
      _ = ∫ ω, ∑ i, inner ℝ (F ω i) (Y i (φ ω)) ∂μ :=
            (integral_finsetSum Finset.univ (fun i _ => hintJR i)).symm
  refine ⟨J, hJ_meas, ?_, hJ_pair⟩
  have hper : ∀ i : Fin k, ∀ᵐ z ∂(volume : Measure X), ‖J i z‖ ≤ M * h z := by
    intro i
    have hle_enn := trkH3_flux_ae_le_of_withDensity_le
      (f := fun z => ENNReal.ofReal ‖J i z‖)
      (g := fun z => ENNReal.ofReal (M * h z))
      (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hJ_meas i)))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul hh_meas)) hMfin ?_
    · filter_upwards [hle_enn] with z hz
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (hh_nn z))).mp hz
    · rw [Measure.le_iff]
      intro s hs
      rw [withDensity_apply _ hs, withDensity_apply _ hs]
      have hIntJ : IntegrableOn (fun z => ‖J i z‖) s (volume : Measure X) :=
        (hJ_norm_integrable i).integrableOn
      have hIntMh : IntegrableOn (fun z => M * h z) s (volume : Measure X) :=
        (hh_integrable.const_mul M).integrableOn
      have hlintJ : (∫⁻ z in s, ENNReal.ofReal ‖J i z‖ ∂(volume : Measure X)) =
          ENNReal.ofReal (∫ z in s, ‖J i z‖ ∂(volume : Measure X)) := by
        exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (μ := (volume : Measure X).restrict s) (f := fun z => ‖J i z‖) hIntJ
          (Filter.Eventually.of_forall fun z => norm_nonneg _)).symm
      have hlintMh : (∫⁻ z in s, ENNReal.ofReal (M * h z) ∂(volume : Measure X)) =
          ENNReal.ofReal (∫ z in s, M * h z ∂(volume : Measure X)) := by
        exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (μ := (volume : Measure X).restrict s) (f := fun z => M * h z) hIntMh
          (Filter.Eventually.of_forall fun z => mul_nonneg hM (hh_nn z))).symm
      rw [hlintJ, hlintMh]
      refine ENNReal.ofReal_le_ofReal ?_
      -- test vector `Yf`
      let Yf : Fin k → X → Pos := fun i' =>
        if i' = i then s.indicator (fun z => (‖J i z‖)⁻¹ • J i z) else 0
      have hYf_meas : ∀ i', Measurable (Yf i') := by
        intro i'
        by_cases hi : i' = i
        · have hfun : Yf i' = s.indicator (fun z => (‖J i z‖)⁻¹ • J i z) := by
            funext z; simp [Yf, hi]
          rw [hfun]
          have hbase : Measurable (fun z : X => (‖J i z‖)⁻¹ • J i z) := by measurability
          exact hbase.indicator hs
        · have hfun : Yf i' = fun _ : X => (0 : Pos) := by
            funext z; simp [Yf, hi]
          rw [hfun]
          exact measurable_const
      have hYf_bd : ∀ i' z, ‖Yf i' z‖ ≤ 1 := by
        intro i' z
        by_cases hi : i' = i
        · have hval : Yf i' z = s.indicator (fun z => (‖J i z‖)⁻¹ • J i z) z := by
            simp [Yf, hi]
          rw [hval]
          by_cases hz : z ∈ s
          · rw [Set.indicator_of_mem hz]
            exact trkH3_flux_norm_inv_norm_smul_le _
          · rw [Set.indicator_of_notMem hz]
            simp
        · have hval : Yf i' z = 0 := by simp [Yf, hi]
          rw [hval, norm_zero]
          norm_num
      have hpair := hJ_pair Yf hYf_meas ⟨1, zero_le_one, hYf_bd⟩
      have hleft_point : ∀ z : X, ∑ i' : Fin k, inner ℝ (J i' z) (Yf i' z) =
          if z ∈ s then ‖J i z‖ else 0 := by
        intro z
        rw [Finset.sum_eq_single i]
        · have hYfi : Yf i z = s.indicator (fun z => (‖J i z‖)⁻¹ • J i z) z := by
            simp [Yf]
          rw [hYfi]
          by_cases hz : z ∈ s
          · rw [Set.indicator_of_mem hz, if_pos hz, trkH3_flux_inner_inv_norm_smul]
          · rw [Set.indicator_of_notMem hz, if_neg hz, inner_zero_right]
        · intro i' _ hi'
          have hYfne : Yf i' z = 0 := by simp [Yf, hi']
          rw [hYfne, inner_zero_right]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hleft_int : (∫ z, ∑ i', inner ℝ (J i' z) (Yf i' z) ∂(volume : Measure X)) =
          ∫ z in s, ‖J i z‖ ∂(volume : Measure X) := by
        calc ∫ z, ∑ i', inner ℝ (J i' z) (Yf i' z) ∂(volume : Measure X)
            = ∫ z, s.indicator (fun z => ‖J i z‖) z ∂(volume : Measure X) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
              change (∑ i', inner ℝ (J i' z) (Yf i' z)) = s.indicator (fun z => ‖J i z‖) z
              rw [hleft_point z]
              by_cases hz : z ∈ s
              · rw [if_pos hz, Set.indicator_of_mem hz]
              · rw [if_neg hz, Set.indicator_of_notMem hz]
          _ = ∫ z in s, ‖J i z‖ ∂(volume : Measure X) :=
              integral_indicator hs
      have hright_point : ∀ᵐ ω ∂μ, ∑ i' : Fin k, inner ℝ (F ω i') (Yf i' (φ ω)) ≤
          M * (s.indicator (fun _ : X => (1 : ℝ)) (φ ω)) := by
        filter_upwards [hF_bound] with ω hω
        rw [Finset.sum_eq_single i]
        · by_cases hz : φ ω ∈ s
          · simp only [Yf, if_true, Set.indicator_of_mem hz, if_pos hz]
            calc inner ℝ (F ω i) ((‖J i (φ ω)‖)⁻¹ • J i (φ ω))
                ≤ |inner ℝ (F ω i) ((‖J i (φ ω)‖)⁻¹ • J i (φ ω))| := le_abs_self _
              _ ≤ ‖F ω i‖ * ‖(‖J i (φ ω)‖)⁻¹ • J i (φ ω)‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ M * 1 := mul_le_mul (hω i) (trkH3_flux_norm_inv_norm_smul_le _)
                  (norm_nonneg _) hM
              _ = M * 1 := rfl
          · simp only [Yf, if_true, Set.indicator_of_notMem hz, if_neg hz,
              inner_zero_right]
            have hM0 : 0 ≤ M := hM
            simp [Set.indicator_of_notMem hz, hM0]
        · intro i' _ hi'
          have hYfne : Yf i' (φ ω) = 0 := by simp [Yf, hi']
          rw [hYfne, inner_zero_right]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hright_int : (∫ ω, ∑ i', inner ℝ (F ω i') (Yf i' (φ ω)) ∂μ) ≤
          ∫ ω, M * (s.indicator (fun _ : X => (1 : ℝ)) (φ ω)) ∂μ := by
        have hmeasR : Integrable (fun ω : Ω => ∑ i' : Fin k, inner ℝ (F ω i') (Yf i' (φ ω))) μ := by
          have hsum : ∀ i' : Fin k, Integrable (fun ω : Ω => inner ℝ (F ω i') (Yf i' (φ ω))) μ := by
            intro i'
            have hinner_meas : Measurable (fun ω : Ω => inner ℝ (F ω i') (Yf i' (φ ω))) := by
              have hFi : Measurable (fun ω : Ω => F ω i') := by
                have hpi : Measurable (fun ω : Ω => fun r : Fin 3 => (F ω i').ofLp r) :=
                  measurable_pi_iff.2 fun r => hF_meas i' r
                exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp hpi
              exact continuous_inner.measurable.comp (hFi.prodMk ((hYf_meas i').comp hφ))
            refine Integrable.mono' (integrable_const M) hinner_meas.aestronglyMeasurable ?_
            filter_upwards [hF_bound] with ω hω
            rw [Real.norm_eq_abs]
            calc |inner ℝ (F ω i') (Yf i' (φ ω))|
                ≤ ‖F ω i'‖ * ‖Yf i' (φ ω)‖ := abs_real_inner_le_norm _ _
              _ ≤ M * 1 := mul_le_mul (hω i') (hYf_bd i' (φ ω)) (norm_nonneg _) hM
              _ = M := mul_one M
          exact integrable_finsetSum Finset.univ (fun i' _ => hsum i')
        have hmeasR' : Integrable (fun ω : Ω => M * (s.indicator (fun _ : X => (1 : ℝ)) (φ ω))) μ := by
          have hind_meas : Measurable (fun ω : Ω => s.indicator (fun _ : X => (1 : ℝ)) (φ ω)) :=
            (Measurable.indicator measurable_const hs).comp hφ
          refine Integrable.mono' (integrable_const M) (hind_meas.const_mul M).aestronglyMeasurable ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM (Set.indicator_nonneg (fun _ _ => zero_le_one) _))]
          have hle1 : s.indicator (fun _ : X => (1 : ℝ)) (φ ω) ≤ 1 := by
            by_cases hz : φ ω ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
          have hge0 : 0 ≤ s.indicator (fun _ : X => (1 : ℝ)) (φ ω) :=
            Set.indicator_nonneg (fun _ _ => zero_le_one) _
          nlinarith
        exact integral_mono_ae hmeasR hmeasR' hright_point
      have hmap_eq : (∫ ω, s.indicator (fun _ : X => (1 : ℝ)) (φ ω) ∂μ) =
          ∫ z in s, h z ∂(volume : Measure X) := by
        have hmap_ind : (∫ ω, s.indicator (fun _ : X => (1 : ℝ)) (φ ω) ∂μ) =
            ∫ z, s.indicator (fun _ : X => (1 : ℝ)) z ∂(μ.map φ) := by
          exact (integral_map hφ.aemeasurable
            (Measurable.indicator measurable_const hs).aestronglyMeasurable).symm
        rw [hmap_ind, hdens]
        rw [integral_withDensity_eq_integral_toReal_smul
          (f := fun z => ENNReal.ofReal (h z))
          (ENNReal.measurable_ofReal.comp hh_meas)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
          (fun z => s.indicator (fun _ : X => (1 : ℝ)) z)]
        calc ∫ z, (ENNReal.ofReal (h z)).toReal • s.indicator (fun _ : X => (1 : ℝ)) z
              ∂(volume : Measure X)
            = ∫ z, s.indicator (fun z => h z) z ∂(volume : Measure X) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
              change (ENNReal.ofReal (h z)).toReal •
                s.indicator (fun _ : X => (1 : ℝ)) z = s.indicator (fun z => h z) z
              rw [ENNReal.toReal_ofReal (hh_nn z), smul_eq_mul]
              by_cases hz : z ∈ s
              · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_one]
              · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
          _ = ∫ z in s, h z ∂(volume : Measure X) := integral_indicator hs
      calc ∫ z in s, ‖J i z‖ ∂(volume : Measure X)
          = ∫ z, ∑ i', inner ℝ (J i' z) (Yf i' z) ∂(volume : Measure X) := hleft_int.symm
        _ = ∫ ω, ∑ i', inner ℝ (F ω i') (Yf i' (φ ω)) ∂μ := hpair
        _ ≤ ∫ ω, M * (s.indicator (fun _ : X => (1 : ℝ)) (φ ω)) ∂μ := hright_int
        _ = M * ∫ ω, s.indicator (fun _ : X => (1 : ℝ)) (φ ω) ∂μ := by
              rw [integral_const_mul]
        _ = M * ∫ z in s, h z ∂(volume : Measure X) := by rw [hmap_eq]
        _ = ∫ z in s, M * h z ∂(volume : Measure X) := by
              rw [integral_const_mul]
  filter_upwards [Filter.eventually_all.2 hper] with z hz i
  exact hz i


end VPFPChaos.Tracking.M6
