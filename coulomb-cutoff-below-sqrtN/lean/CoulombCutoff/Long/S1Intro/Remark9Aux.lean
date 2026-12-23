module

public import CoulombCutoff.Long.S2Law.VPLongDatum
public import CoulombCutoff.Infra.Fluct.FournierGuillin

/-!
# Auxiliary lemmas for Remark 9 (`W₁` rate on path space)

Generic lemmas used by `remark9_lower`, `remark9_upper`, `remark9_lln`: a bounded density, the
probability property of the one-particle initial measure, the volume of balls in `Phase`, the
integral against an empirical measure, and comparison inequalities for `wasserstein1`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology Set

/-- The initial density is bounded: `f_in ≤ C W` and `W ≤ C` (from `W_decay`, `n > 0`). -/
theorem exists_fin_bound_of_isLongDatum {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) : ∃ M : ℝ, 0 < M ∧ ∀ z, fin z ≤ M := by
  obtain ⟨C1, -, hfin⟩ := hD.vpLong_fin_le
  obtain ⟨Cw, hCw⟩ := hD.W_decay
  refine ⟨|C1| * |Cw| + 1, by positivity, fun z => ?_⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) :=
    le_trans (le_of_eq Real.sqrt_one.symm) (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z.2‖]))
  have hs : Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith [hD.n_gt])
  have hs0 : 0 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := Real.rpow_nonneg (by linarith) _
  have hWle : W z ≤ |Cw| := by
    have h1 := hCw z
    have h2 : Cw * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) ≤ |Cw| := by
      calc Cw * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) ≤ |Cw| * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hs0
        _ ≤ |Cw| * 1 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ = |Cw| := mul_one _
    linarith
  have hWpos := hD.W_pos z
  calc fin z ≤ C1 * W z := hfin z
    _ ≤ |C1| * W z := mul_le_mul_of_nonneg_right (le_abs_self _) hWpos.le
    _ ≤ |C1| * |Cw| := mul_le_mul_of_nonneg_left hWle (abs_nonneg _)
    _ ≤ |C1| * |Cw| + 1 := by linarith

/-- The one-particle initial measure `f_in dz` is a probability measure. -/
theorem isProbabilityMeasure_initialMeasure_of_isLongDatum {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hD : IsLongDatum W n fin) : IsProbabilityMeasure (initialMeasure fin) := by
  refine ⟨?_⟩
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hD.integrable (Filter.Eventually.of_forall hD.nonneg),
    hD.integral_eq_one]
  simp

/-- The volume of a ball in the phase space: `vol B(x, r) = r⁶ vol B(0, 1)`. -/
theorem volume_ball_phase (x : Phase) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ 6) * volume (Metric.ball (0 : Phase) 1) := by
  have : (volume : Measure Phase).IsAddHaarMeasure := by
    show (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
    infer_instance
  have hfr : Module.finrank ℝ Phase = 6 := by
    simp [Phase, Pos, Module.finrank_prod]
  rw [Measure.addHaar_ball volume x hr, hfr]

/-- The integral of a measurable function against the empirical measure `N⁻¹ ∑ δ_{Z i}`. -/
theorem remark9_integral_empiricalMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {N : ℕ} (Z : Fin N → α) {g : α → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂(empiricalMeasure Z) = (N : ℝ)⁻¹ * ∑ i, g (Z i) := by
  unfold empiricalMeasure
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · intro i _
    exact integrable_dirac' hg.stronglyMeasurable (by simp)

/-- Lower bound for `wasserstein1` from one admissible test function. -/
theorem ofReal_integral_sub_le_wasserstein1 {α : Type*} [MetricSpace α] [MeasurableSpace α]
    (μ ν : Measure α) (g : α → ℝ) (hg : LipschitzWith 1 g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν) ≤ wasserstein1 μ ν :=
  le_iSup_of_le (⟨g, hg, C, hC⟩ : {g : α → ℝ // LipschitzWith 1 g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C})
    le_rfl

/-- The test function `p ↦ -min(dist(ev p, S), r)` is 1-Lipschitz when `ev` is. -/
theorem lipschitz_neg_min_infDist {X : Type*} [MetricSpace X] {ev : X → Phase}
    (hev : LipschitzWith 1 ev) (S : Set Phase) (r : ℝ) :
    LipschitzWith 1 (fun p : X => -min (Metric.infDist (ev p) S) r) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have h1 : dist (Metric.infDist (ev p) S) (Metric.infDist (ev q) S) ≤ dist (ev p) (ev q) := by
    simpa using (Metric.lipschitz_infDist_pt S).dist_le_mul (ev p) (ev q)
  have h2 : dist (ev p) (ev q) ≤ dist p q := by
    simpa using hev.dist_le_mul p q
  have key : |min (Metric.infDist (ev q) S) r - min (Metric.infDist (ev p) S) r| ≤ dist p q := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← Real.dist_eq, dist_comm]; exact h1.trans h2
    · rw [sub_self, abs_zero]; exact dist_nonneg
  rw [Real.dist_eq, neg_sub_neg, NNReal.coe_one, one_mul]
  exact key

/-- The test function `p ↦ -min(dist(ev p, S), r)` is bounded by `r`. -/
theorem abs_neg_min_infDist_le {X : Type*} (ev : X → Phase) (S : Set Phase) {r : ℝ} (hr : 0 < r)
    (p : X) : |-min (Metric.infDist (ev p) S) r| ≤ r := by
  have h0 : 0 ≤ min (Metric.infDist (ev p) S) r := le_min Metric.infDist_nonneg hr.le
  have h1 : min (Metric.infDist (ev p) S) r ≤ r := min_le_right _ _
  rw [abs_le]
  constructor <;> linarith

/-- Comparison of `W₁` between the empirical law of `P` and the image of `μ₀` under `refP`, with a
uniform bound `δ` on `dist (P i) (refP (Z i))` and `refP` `K`-Lipschitz (B.1.15). -/
theorem wasserstein1_empirical_map_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {N : ℕ} (hN : 0 < N) (P : Fin N → X) (Z : Fin N → Phase)
    (μ0 : Measure Phase) [IsProbabilityMeasure μ0] (refP : Phase → X) (hrefm : Measurable refP)
    {K δ : ℝ} (hK : 0 < K) (hlip : ∀ z z', dist (refP z) (refP z') ≤ K * dist z z') (hδ : 0 ≤ δ)
    (hP : ∀ i, dist (P i) (refP (Z i)) ≤ δ) :
    wasserstein1 (empiricalMeasure P) (μ0.map refP) ≤
      ENNReal.ofReal δ + ENNReal.ofReal K * wasserstein1 (empiricalMeasure Z) μ0 := by
  unfold wasserstein1
  refine iSup_le ?_
  rintro ⟨g, hg1, Cg, hCg⟩
  have hgm : Measurable g := hg1.continuous.measurable
  have hh : ∀ z z', |g (refP z) - g (refP z')| ≤ K * dist z z' := fun z z' => by
    have h1 := hg1.dist_le_mul (refP z) (refP z')
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact h1.trans (hlip z z')
  -- the test function `k = g ∘ refP / K` is 1-Lipschitz and bounded
  have hk1 : LipschitzWith 1 (fun z => g (refP z) / K) := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hK, div_le_iff₀ hK]
    simp only [NNReal.coe_one, one_mul]
    linarith [hh z z']
  have hkb : ∀ z, |g (refP z) / K| ≤ Cg / K := fun z => by
    rw [abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right (hCg _) hK.le
  have hW := ofReal_integral_sub_le_wasserstein1 (empiricalMeasure Z) μ0
    (fun z => g (refP z) / K) hk1 (Cg / K) hkb
  -- the two integrals in terms of the empirical measures
  have hI1 : ∫ x, g x ∂(empiricalMeasure P) = (N : ℝ)⁻¹ * ∑ i, g (P i) :=
    remark9_integral_empiricalMeasure P hgm
  have hI2 : ∫ x, g x ∂(μ0.map refP) = ∫ z, g (refP z) ∂μ0 :=
    integral_map hrefm.aemeasurable hgm.aestronglyMeasurable
  have hI3 : ∫ z, g (refP z) ∂(empiricalMeasure Z) = (N : ℝ)⁻¹ * ∑ i, g (refP (Z i)) :=
    remark9_integral_empiricalMeasure Z (hgm.comp hrefm)
  have hI4 : ∫ z, g (refP z) / K ∂(empiricalMeasure Z) - ∫ z, g (refP z) / K ∂μ0 =
      (∫ z, g (refP z) ∂(empiricalMeasure Z) - ∫ z, g (refP z) ∂μ0) / K := by
    rw [integral_div, integral_div, ← sub_div]
  -- the first bracket is at most `δ`
  have hsum : ∑ i, (g (P i) - g (refP (Z i))) ≤ (N : ℝ) * δ := by
    have hterm : ∀ i, g (P i) - g (refP (Z i)) ≤ δ := fun i => by
      have h1 := hg1.dist_le_mul (P i) (refP (Z i))
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      exact (le_abs_self _).trans (h1.trans (hP i))
    calc ∑ i, (g (P i) - g (refP (Z i))) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => hterm i
      _ = (N : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hfirst : (N : ℝ)⁻¹ * ∑ i, g (P i) - (N : ℝ)⁻¹ * ∑ i, g (refP (Z i)) ≤ δ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    calc (N : ℝ)⁻¹ * ∑ i, (g (P i) - g (refP (Z i))) ≤ (N : ℝ)⁻¹ * ((N : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN0.le)
      _ = δ := by field_simp
  -- assemble: `∫ g dμ_N - ∫ g dν ≤ δ + K · (∫ k dμ_N' - ∫ k dμ0)`
  have hfield : K * ((N : ℝ)⁻¹ * ∑ i, g (refP (Z i)) - ∫ z, g (refP z) ∂μ0) / K =
      (N : ℝ)⁻¹ * ∑ i, g (refP (Z i)) - ∫ z, g (refP z) ∂μ0 := by
    field_simp
  have hreal : ∫ x, g x ∂(empiricalMeasure P) - ∫ x, g x ∂(μ0.map refP) ≤
      δ + K * (∫ z, g (refP z) / K ∂(empiricalMeasure Z) - ∫ z, g (refP z) / K ∂μ0) := by
    rw [hI1, hI2, hI4, hI3, mul_div_assoc', hfield]
    linarith [hfirst]
  calc ENNReal.ofReal (∫ x, g x ∂(empiricalMeasure P) - ∫ x, g x ∂(μ0.map refP))
      ≤ ENNReal.ofReal (δ + K * (∫ z, g (refP z) / K ∂(empiricalMeasure Z) -
          ∫ z, g (refP z) / K ∂μ0)) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (K * (∫ z, g (refP z) / K ∂(empiricalMeasure Z) -
          ∫ z, g (refP z) / K ∂μ0)) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal δ + ENNReal.ofReal K *
          ENNReal.ofReal (∫ z, g (refP z) / K ∂(empiricalMeasure Z) -
          ∫ z, g (refP z) / K ∂μ0) := by
        rw [ENNReal.ofReal_mul hK.le]
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal K * wasserstein1 (empiricalMeasure Z) μ0 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hW zero_le)

/-- The triangle inequality for `wasserstein1`. -/
theorem wasserstein1_triangle {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ ν ρ : Measure X) :
    wasserstein1 μ ν ≤ wasserstein1 μ ρ + wasserstein1 ρ ν := by
  unfold wasserstein1
  refine iSup_le fun g => ?_
  calc ENNReal.ofReal (∫ x, g.1 x ∂μ - ∫ x, g.1 x ∂ν)
      = ENNReal.ofReal ((∫ x, g.1 x ∂μ - ∫ x, g.1 x ∂ρ) + (∫ x, g.1 x ∂ρ - ∫ x, g.1 x ∂ν)) := by
        congr 1; ring
    _ ≤ ENNReal.ofReal (∫ x, g.1 x ∂μ - ∫ x, g.1 x ∂ρ) +
          ENNReal.ofReal (∫ x, g.1 x ∂ρ - ∫ x, g.1 x ∂ν) := ENNReal.ofReal_add_le
    _ ≤ (⨆ h : {g : X → ℝ // LipschitzWith 1 g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C},
          ENNReal.ofReal (∫ x, h.1 x ∂μ - ∫ x, h.1 x ∂ρ)) +
        (⨆ h : {g : X → ℝ // LipschitzWith 1 g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C},
          ENNReal.ofReal (∫ x, h.1 x ∂ρ - ∫ x, h.1 x ∂ν)) :=
        add_le_add (le_iSup (fun h : {g : X → ℝ // LipschitzWith 1 g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C} =>
          ENNReal.ofReal (∫ x, h.1 x ∂μ - ∫ x, h.1 x ∂ρ)) g)
          (le_iSup (fun h : {g : X → ℝ // LipschitzWith 1 g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C} =>
          ENNReal.ofReal (∫ x, h.1 x ∂ρ - ∫ x, h.1 x ∂ν)) g)

/-- The empirical `W₁` between two configurations is at most the mean of the pairwise distances. -/
theorem wasserstein1_empirical_pairwise_le {N : ℕ} (hN : 0 < N) (P Z : Fin N → Phase) :
    wasserstein1 (empiricalMeasure P) (empiricalMeasure Z) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, dist (P i) (Z i)) := by
  unfold wasserstein1
  refine iSup_le ?_
  rintro ⟨g, hg1, Cg, hCg⟩
  have hgm : Measurable g := hg1.continuous.measurable
  rw [remark9_integral_empiricalMeasure P hgm, remark9_integral_empiricalMeasure Z hgm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg N))
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hg1.dist_le_mul (P i) (Z i)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  exact (le_abs_self _).trans h1

/-- The image of `μ₀` under a measurable map is within `∫ dist(z, T z)` of `μ₀` in `W₁`. -/
theorem wasserstein1_map_le_integral (μ0 : Measure Phase) [IsProbabilityMeasure μ0]
    (T : Phase → Phase) (hT : Measurable T) (hint : Integrable (fun z => dist z (T z)) μ0) :
    wasserstein1 (μ0.map T) μ0 ≤ ENNReal.ofReal (∫ z, dist z (T z) ∂μ0) := by
  unfold wasserstein1
  refine iSup_le ?_
  rintro ⟨g, hg1, Cg, hCg⟩
  have hgm : Measurable g := hg1.continuous.measurable
  rw [integral_map hT.aemeasurable hgm.aestronglyMeasurable]
  refine ENNReal.ofReal_le_ofReal ?_
  have hgT : Integrable (fun z => g (T z)) μ0 :=
    Integrable.of_bound (hgm.comp hT).aestronglyMeasurable Cg (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hCg _)
  have hg0 : Integrable (fun z => g z) μ0 :=
    Integrable.of_bound hgm.aestronglyMeasurable Cg (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hCg _)
  rw [← integral_sub hgT hg0]
  refine integral_mono (hgT.sub hg0) hint fun z => ?_
  have h1 := hg1.dist_le_mul z (T z)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  have h2 : |g (T z) - g z| ≤ dist z (T z) := by rw [abs_sub_comm]; exact h1
  exact (le_abs_self _).trans h2

/-- The sample map `Y ↦ W₁(empirical Y, μ)` is measurable (a supremum of continuous functions). -/
theorem measurable_wasserstein1_empirical {N : ℕ} (μ : Measure Phase) :
    Measurable (fun Y : Fin N → Phase => wasserstein1 (empiricalMeasure Y) μ) := by
  have hfun : (fun Y : Fin N → Phase => wasserstein1 (empiricalMeasure Y) μ) =
      fun Y => ⨆ g : {g : Phase → ℝ // LipschitzWith 1 g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C},
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, g.1 (Y i) - ∫ x, g.1 x ∂μ) := by
    funext Y
    unfold wasserstein1
    refine iSup_congr fun g => ?_
    rw [remark9_integral_empiricalMeasure Y g.2.1.continuous.measurable]
  rw [hfun]
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun g => ?_
  refine Continuous.lowerSemicontinuous (ENNReal.continuous_ofReal.comp ?_)
  refine Continuous.sub ?_ continuous_const
  refine Continuous.mul continuous_const ?_
  exact continuous_finsetSum _ fun i _ => g.2.1.continuous.comp (continuous_apply i)

/-- Radial truncation of `Phase` to the closed ball of radius `R` (helper for the LLN). -/
noncomputable def truncR (R : ℝ) (z : Phase) : Phase :=
  if ‖z‖ ≤ R then z else (R / ‖z‖) • z

/-- The truncation is measurable. -/
theorem measurable_truncR (R : ℝ) : Measurable (truncR R) := by
  unfold truncR
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    ((measurable_const.div measurable_norm).smul measurable_id)

/-- The truncation has norm at most `R` when `R > 0`. -/
theorem truncR_norm_le {R : ℝ} (hR : 0 < R) (z : Phase) : ‖truncR R z‖ ≤ R := by
  unfold truncR
  split_ifs with h
  · exact h
  · push_neg at h
    have hne : ‖z‖ ≠ 0 := (lt_trans hR h).ne'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR.le (norm_nonneg _))]
    exact le_of_eq (div_mul_cancel₀ R hne)

/-- The truncation does not move points of the ball. -/
theorem dist_truncR_eq_zero {R : ℝ} {z : Phase} (h : ‖z‖ ≤ R) : dist z (truncR R z) = 0 := by
  unfold truncR
  rw [if_pos h, dist_self]

/-- The truncation moves a point by at most its norm. -/
theorem dist_truncR_le {R : ℝ} (hR : 0 ≤ R) (z : Phase) : dist z (truncR R z) ≤ ‖z‖ := by
  unfold truncR
  split_ifs with h
  · rw [dist_self]; exact norm_nonneg _
  · push_neg at h
    have hpos : 0 < ‖z‖ := lt_of_le_of_lt hR h
    have hne : ‖z‖ ≠ 0 := hpos.ne'
    have hq : R / ‖z‖ ≤ 1 := (div_le_one hpos).2 h.le
    rw [dist_eq_norm]
    have e : z - (R / ‖z‖) • z = (1 - R / ‖z‖) • z := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - R / ‖z‖),
      sub_mul, one_mul, div_mul_cancel₀ R hne]
    linarith

/-- For fixed `z`, the truncation distance vanishes along `R = n → ∞`. -/
theorem tendsto_ofReal_dist_truncR (z : Phase) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (dist z (truncR (n : ℝ) z))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  have hz : ‖z‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [dist_truncR_eq_zero hz, ENNReal.ofReal_zero]

/-- Dominated convergence: the truncation errors have lintegral tending to zero. -/
theorem tendsto_lintegral_dist_truncR (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hint : Integrable (fun z : Phase => ‖z‖) μ) :
    Tendsto (fun n : ℕ => ∫⁻ z, ENNReal.ofReal (dist z (truncR (n : ℝ) z)) ∂μ) atTop (𝓝 0) := by
  have hfin : ∫⁻ z, ENNReal.ofReal ‖z‖ ∂μ ≠ ⊤ :=
    ne_top_of_lt ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => norm_nonneg z)).1
      hint.hasFiniteIntegral)
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun (n : ℕ) (z : Phase) => ENNReal.ofReal (dist z (truncR (n : ℝ) z)))
    (f := fun _ => 0) (fun z => ENNReal.ofReal ‖z‖)
    (fun n => (measurable_id.dist (measurable_truncR _)).ennreal_ofReal)
    (fun n => ae_of_all _ fun z =>
      ENNReal.ofReal_le_ofReal (dist_truncR_le (Nat.cast_nonneg n) z))
    hfin (ae_of_all _ fun z => tendsto_ofReal_dist_truncR z)
  simpa using h

/-- Marginals of a product probability measure. -/
theorem lintegral_pi_coord {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    {F : Phase → ENNReal} (hF : Measurable F) (i : Fin N) :
    ∫⁻ Z, F (Z i) ∂(Measure.pi fun _ : Fin N => μ) = ∫⁻ x, F x ∂μ :=
  (measurePreserving_eval (fun _ : Fin N => μ) i).lintegral_comp hF

/-- Uniform first-moment bound for the empirical `W₁` after radial truncation. -/
theorem exists_emp_truncated_bound (μ0 : Measure Phase) [IsProbabilityMeasure μ0]
    (hint : Integrable (fun z : Phase => ‖z‖) μ0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ N : ℕ, 1 ≤ N →
      ∫⁻ Z, wasserstein1 (empiricalMeasure Z) μ0 ∂(Measure.pi fun _ : Fin N => μ0) ≤
        2 * ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂μ0 +
          ENNReal.ofReal (C * R * (N : ℝ) ^ (-(1 / 6 : ℝ))) := by
  obtain ⟨Cfg, hCfg0, hFG⟩ := fournierGuillin_W1 (q := 2) (by norm_num) (by norm_num)
  refine ⟨2 * Cfg, by linarith, fun R hR N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by omega
  have hTm : Measurable (truncR R) := measurable_truncR R
  haveI hμR : IsProbabilityMeasure (μ0.map (truncR R)) :=
    (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 inferInstance
  have hEm : Measurable (fun Z : Fin N → Phase => fun i => truncR R (Z i)) :=
    measurable_pi_iff.2 fun i => hTm.comp (measurable_pi_apply i)
  have hpt : ∀ Z : Fin N → Phase, wasserstein1 (empiricalMeasure Z) μ0 ≤
      ENNReal.ofReal (∑ i, (N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i))) +
        wasserstein1 (empiricalMeasure (fun i => truncR R (Z i))) (μ0.map (truncR R)) +
        wasserstein1 (μ0.map (truncR R)) μ0 := by
    intro Z
    have h1 := wasserstein1_triangle (empiricalMeasure Z) μ0
      (empiricalMeasure (fun i => truncR R (Z i)))
    have h2 := wasserstein1_triangle (empiricalMeasure (fun i => truncR R (Z i))) μ0
      (μ0.map (truncR R))
    have h3 : wasserstein1 (empiricalMeasure Z) (empiricalMeasure (fun i => truncR R (Z i))) ≤
        ENNReal.ofReal (∑ i, (N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i))) := by
      rw [← Finset.mul_sum]
      exact wasserstein1_empirical_pairwise_le hNpos Z (fun i => truncR R (Z i))
    exact (h1.trans (add_le_add h3 h2)).trans (le_of_eq (add_assoc _ _ _).symm)
  have hd_int : Integrable (fun z : Phase => dist z (truncR R z)) μ0 :=
    Integrable.mono' hint (measurable_id.dist hTm).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg dist_nonneg]; exact dist_truncR_le hR.le z)
  have hc : wasserstein1 (μ0.map (truncR R)) μ0 ≤
      ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂μ0 := by
    refine (wasserstein1_map_le_integral μ0 (truncR R) hTm hd_int).trans ?_
    exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hd_int (ae_of_all _ fun z => dist_nonneg))
  have hN_inv : (N : ENNReal) * ENNReal.ofReal ((N : ℝ)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_inv_cancel₀ hN0.ne', ENNReal.ofReal_one]
  have hG : ∫⁻ Z, ENNReal.ofReal (∑ i, (N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i)))
      ∂(Measure.pi fun _ : Fin N => μ0) ≤ ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂μ0 := by
    have hnn : ∀ Z : Fin N → Phase, ENNReal.ofReal (∑ i, (N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i)))
        = ∑ i, ENNReal.ofReal ((N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i))) := fun Z =>
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (inv_nonneg.2 hN0.le) dist_nonneg
    have hmeas : ∀ i : Fin N, Measurable (fun Z : Fin N → Phase =>
        ENNReal.ofReal ((N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i)))) := fun i =>
      (measurable_const.mul ((measurable_pi_apply i).dist
        (hTm.comp (measurable_pi_apply i)))).ennreal_ofReal
    have hcoord : ∀ i : Fin N, ∫⁻ Z, ENNReal.ofReal ((N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i)))
        ∂(Measure.pi fun _ : Fin N => μ0) =
        ENNReal.ofReal (N : ℝ)⁻¹ * ∫⁻ x, ENNReal.ofReal (dist x (truncR R x)) ∂μ0 := by
      intro i
      rw [lintegral_pi_coord μ0 (F := fun x => ENNReal.ofReal ((N : ℝ)⁻¹ * dist x (truncR R x)))
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_id.dist hTm))) i,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      ext x
      exact ENNReal.ofReal_mul (inv_nonneg.2 hN0.le)
    simp only [hnn]
    rw [lintegral_finsetSum _ fun i _ => hmeas i]
    simp only [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      hN_inv, one_mul]
  have hH : ∫⁻ Z, wasserstein1 (empiricalMeasure (fun i => truncR R (Z i)))
      (μ0.map (truncR R)) ∂(Measure.pi fun _ : Fin N => μ0) ≤
      ENNReal.ofReal (2 * Cfg * R * (N : ℝ) ^ (-(1 / 6 : ℝ))) := by
    have hFm : Measurable (fun Y : Fin N → Phase =>
        wasserstein1 (empiricalMeasure Y) (μ0.map (truncR R))) :=
      measurable_wasserstein1_empirical _
    have hcomp : ∫⁻ Z, wasserstein1 (empiricalMeasure (fun i => truncR R (Z i)))
        (μ0.map (truncR R)) ∂(Measure.pi fun _ : Fin N => μ0) =
        ∫⁻ Y, wasserstein1 (empiricalMeasure Y) (μ0.map (truncR R))
          ∂((Measure.pi fun _ : Fin N => μ0).map
            (fun Z : Fin N → Phase => fun i => truncR R (Z i))) :=
      (lintegral_map hFm hEm).symm
    have hpm : (Measure.pi fun _ : Fin N => μ0).map
        (fun Z : Fin N → Phase => fun i => truncR R (Z i))
        = Measure.pi fun _ : Fin N => μ0.map (truncR R) :=
      Measure.pi_map_pi (fun _ => hTm.aemeasurable)
    rw [hcomp, hpm]
    have hmeas1 : Measurable (fun z : Phase => ‖truncR R z‖ ^ (2:ℝ)) :=
      (measurable_norm.comp hTm).pow_const (2:ℝ)
    have hint3 : Integrable (fun z : Phase => ‖truncR R z‖ ^ (2:ℝ)) μ0 :=
      Integrable.of_bound hmeas1.aestronglyMeasurable (R ^ (2:ℝ))
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (truncR_norm_le hR z) (by norm_num))
    have hint2 : Integrable (fun z : Phase => ‖z‖ ^ (2:ℝ)) (μ0.map (truncR R)) := by
      rw [integrable_map_measure (measurable_norm.pow_const (2:ℝ)).aestronglyMeasurable
        hTm.aemeasurable]
      exact hint3
    have hS : (∫ z, ‖z‖ ^ (2:ℝ) ∂(μ0.map (truncR R))) ≤ R ^ (2:ℝ) := by
      rw [integral_map hTm.aemeasurable (measurable_norm.pow_const (2:ℝ)).aestronglyMeasurable]
      calc ∫ z, ‖truncR R z‖ ^ (2:ℝ) ∂μ0 ≤ ∫ _z, R ^ (2:ℝ) ∂μ0 :=
            integral_mono hint3 (integrable_const _) fun z =>
              Real.rpow_le_rpow (norm_nonneg _) (truncR_norm_le hR z) (by norm_num)
        _ = R ^ (2:ℝ) := by simp
    have hS' : (∫ z, ‖z‖ ^ (2:ℝ) ∂(μ0.map (truncR R))) ^ (1 / (2:ℝ)) ≤ R := by
      calc _ ≤ (R ^ (2:ℝ)) ^ (1 / (2:ℝ)) :=
            Real.rpow_le_rpow (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _) hS
              (by norm_num)
        _ = R := by rw [← Real.rpow_mul hR.le]; norm_num
    have hFGb := hFG (μ0.map (truncR R)) hint2 N hN
    refine hFGb.trans (ENNReal.ofReal_le_ofReal ?_)
    have ha : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg hN0.le _
    have hb : (N : ℝ) ^ (-((2 - 1) / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have key : (∫ z, ‖z‖ ^ (2:ℝ) ∂(μ0.map (truncR R))) ^ (1 / (2:ℝ)) *
        ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((2 - 1) / 2 : ℝ))) ≤
        R * (2 * (N : ℝ) ^ (-(1 / 6 : ℝ))) :=
      mul_le_mul hS' (by linarith) (add_nonneg ha (Real.rpow_nonneg hN0.le _)) hR.le
    have key2 := mul_le_mul_of_nonneg_left key hCfg0.le
    calc Cfg * (∫ z, ‖z‖ ^ (2:ℝ) ∂(μ0.map (truncR R))) ^ (1 / (2:ℝ)) *
          ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((2 - 1) / 2 : ℝ)))
        = Cfg * ((∫ z, ‖z‖ ^ (2:ℝ) ∂(μ0.map (truncR R))) ^ (1 / (2:ℝ)) *
          ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((2 - 1) / 2 : ℝ)))) := by ring
      _ ≤ Cfg * (R * (2 * (N : ℝ) ^ (-(1 / 6 : ℝ)))) := key2
      _ = 2 * Cfg * R * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by ring
  have hAm : Measurable (fun Z : Fin N → Phase =>
      ENNReal.ofReal (∑ i, (N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i)))) :=
    (Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((measurable_pi_apply i).dist (hTm.comp (measurable_pi_apply i)))).ennreal_ofReal
  have hBm : Measurable (fun Z : Fin N → Phase => wasserstein1
      (empiricalMeasure (fun i => truncR R (Z i))) (μ0.map (truncR R))) :=
    (measurable_wasserstein1_empirical (μ0.map (truncR R))).comp hEm
  calc ∫⁻ Z, wasserstein1 (empiricalMeasure Z) μ0 ∂(Measure.pi fun _ : Fin N => μ0)
      ≤ ∫⁻ Z, (ENNReal.ofReal (∑ i, (N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i))) +
          wasserstein1 (empiricalMeasure (fun i => truncR R (Z i))) (μ0.map (truncR R)) +
          wasserstein1 (μ0.map (truncR R)) μ0) ∂(Measure.pi fun _ : Fin N => μ0) :=
        lintegral_mono hpt
    _ = (∫⁻ Z, ENNReal.ofReal (∑ i, (N : ℝ)⁻¹ * dist (Z i) (truncR R (Z i)))
          ∂(Measure.pi fun _ : Fin N => μ0)) +
        (∫⁻ Z, wasserstein1 (empiricalMeasure (fun i => truncR R (Z i))) (μ0.map (truncR R))
          ∂(Measure.pi fun _ : Fin N => μ0)) +
        wasserstein1 (μ0.map (truncR R)) μ0 := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left hAm, lintegral_const,
          measure_univ, mul_one]
    _ ≤ ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂μ0 +
          ENNReal.ofReal (2 * Cfg * R * (N : ℝ) ^ (-(1 / 6 : ℝ))) +
          ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂μ0 :=
        add_le_add (add_le_add hG hH) hc
    _ = 2 * ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂μ0 +
          ENNReal.ofReal (2 * Cfg * R * (N : ℝ) ^ (-(1 / 6 : ℝ))) := by ring

end CoulombCutoff
