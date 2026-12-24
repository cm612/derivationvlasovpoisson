module

public import ChaosF.Section3.Proofs.MeetProb
public import ChaosF.Section3.Proofs.GtTypes

/-! # Part F, Section 3: box bounds for the general one-mark test (File 2, part 1 of GtMass)

The one-mark box bound `gm_box_min`: a box `{z | ‖pos_v z - pos_v z'‖ ≤ ρ₁, ‖vel_v z - vel_v z'‖ ≤ ρ₂}`
has mass `≤ C ρ₁³ min(1,ρ₂)³`, and the two-trajectory velocity bootstrap `gm_bootstrap`; mesh lemmas. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- `exp(-c t) ≤ K (1+t)^(-4)` for `t ≥ 0`. -/
lemma gm_exp_bound (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-c * t) ≤ K * (1 + t) ^ (-4 : ℝ) := by
  set a : ℝ := c ^ 4 / 24 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  refine ⟨16 * (1 + 1 / a), by positivity, fun t ht => ?_⟩
  have h1 : 1 ≤ Real.exp (c * t) := Real.one_le_exp (mul_nonneg hc.le ht)
  have h2 : a * t ^ 4 ≤ Real.exp (c * t) := by
    have := Real.pow_div_factorial_le_exp (c * t) (mul_nonneg hc.le ht) 4
    norm_num [Nat.factorial] at this
    have e : a * t ^ 4 = (c * t) ^ 4 / 24 := by rw [ha]; ring
    rw [e]; exact this
  have hP : (1 + t) ^ 4 ≤ 16 * (1 + 1 / a) * Real.exp (c * t) := by
    have e1 : (1 + t) ^ 4 ≤ 8 * (1 + t ^ 4) := by
      nlinarith [mul_nonneg (sq_nonneg (t - 1)) (by positivity : (0:ℝ) ≤ 7 * t ^ 2 + 10 * t + 7)]
    have e2 : 1 + t ^ 4 ≤ (1 + 1 / a) * (1 + a * t ^ 4) := by
      have : 0 ≤ 1 / a := by positivity
      have : 0 ≤ a * t ^ 4 := by positivity
      have hinv : 1 / a * a = 1 := by field_simp
      nlinarith [hinv]
    have e3 : 1 + a * t ^ 4 ≤ 2 * Real.exp (c * t) := by linarith
    have e4 : 0 ≤ 1 + 1 / a := by positivity
    calc (1 + t) ^ 4 ≤ 8 * (1 + t ^ 4) := e1
      _ ≤ 8 * ((1 + 1 / a) * (1 + a * t ^ 4)) := by linarith
      _ ≤ 8 * ((1 + 1 / a) * (2 * Real.exp (c * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 e4) (by norm_num)
      _ = 16 * (1 + 1 / a) * Real.exp (c * t) := by ring
  have key : Real.exp (-(c * t)) * (1 + t) ^ 4 ≤ 16 * (1 + 1 / a) := by
    have hm : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-(c * t)) * (1 + t) ^ 4
        ≤ Real.exp (-(c * t)) * (16 * (1 + 1 / a) * Real.exp (c * t)) :=
          mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
      _ = 16 * (1 + 1 / a) := by linear_combination (16 * (1 + 1 / a)) * hm
  have e4 : (1 + t) ^ (-4 : ℝ) = ((1 + t) ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
  rw [e4, show -c * t = -(c * t) by ring]
  have hp : 0 < (1 + t) ^ 4 := by positivity
  calc Real.exp (-(c * t)) = Real.exp (-(c * t)) * (1 + t) ^ 4 * ((1 + t) ^ 4)⁻¹ := by
        field_simp
    _ ≤ 16 * (1 + 1 / a) * ((1 + t) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right key (inv_nonneg.2 hp.le)

/-- The velocity decay integral `∫⁻ exp(-c |w|) dw` over the phase velocity space is finite. -/
lemma gm_exp_int (c : ℝ) (hc : 0 < c) :
    ∫⁻ w : Pos, ENNReal.ofReal (Real.exp (-c * ‖w‖)) < ⊤ := by
  obtain ⟨K, hK, hb⟩ := gm_exp_bound c hc
  have hfin : Integrable (fun w : Pos => (1 + ‖w‖) ^ (-4 : ℝ)) volume :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace_fin])
  have h1 : ∫⁻ w : Pos, ENNReal.ofReal (Real.exp (-c * ‖w‖))
      ≤ ∫⁻ w : Pos, ENNReal.ofReal K * ENNReal.ofReal ((1 + ‖w‖) ^ (-4 : ℝ)) := by
    refine lintegral_mono fun w => ?_
    rw [← ENNReal.ofReal_mul hK.le]
    exact ENNReal.ofReal_le_ofReal (hb _ (norm_nonneg w))
  refine lt_of_le_of_lt h1 ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have := hfin.lintegral_lt_top
  simpa [ENNReal.ofReal] using this

/-- The velocity-marginal constant. -/
noncomputable def gm_J (c : ℝ) : ℝ≥0∞ := ∫⁻ w : Pos, ENNReal.ofReal (Real.exp (-c * ‖w‖))

lemma gm_J_ne_top (c : ℝ) (hc : 0 < c) : gm_J c ≠ ⊤ := (gm_exp_int c hc).ne

/-- The density of the one-mark law is bounded by an exponential in the velocity. -/
lemma gm_dens_decay (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (t : ℝ) (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z ≤ Cf * Real.exp (-cf * ‖z.2‖) := by
  have hb := hf.density_derivatives t ht z 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive t ht z).le] at hb
  refine hb.trans ?_
  apply mul_le_mul_of_nonneg_left _ hf.C_pos.le
  apply Real.exp_le_exp.2
  have := hf.c_pos
  nlinarith [norm_nonneg z.1, norm_nonneg z.2, mul_nonneg this.le (norm_nonneg z.1)]

/-- The volume of a closed ball of the position space. -/
lemma gm_vol_ball (c : Pos) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume (Metric.closedBall c ρ) = ENNReal.ofReal (sp_C0 * ρ ^ 3) := by
  rw [Measure.addHaar_closedBall _ c hρ, finrank_euclideanSpace_fin, sp_ball_ofReal,
    ← ENNReal.ofReal_mul (pow_nonneg hρ 3), mul_comm]

/-- The scaled velocity integral. -/
lemma gm_scaled (Cf cf : ℝ) (hCf : 0 ≤ Cf) :
    ∫⁻ w : Pos, ENNReal.ofReal (Cf * Real.exp (-cf * ‖w‖)) = ENNReal.ofReal Cf * gm_J cf := by
  unfold gm_J
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  rw [ENNReal.ofReal_mul hCf]

/-- The box with the velocity marginal controlled by the decay: mass `≤ C ρ₁³`. -/
lemma gm_box_decay (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (v : ℝ) (hv : t₀ + v ∈ Icc (-pad / 2) (T + pad / 2)) (z' : Phase) (ρ1 ρ2 : ℝ) (h1 : 0 ≤ ρ1) :
    CoulombCutoff.initialMeasure (f t₀)
        {z | ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ ρ1 ∧ ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ ρ2}
      ≤ ENNReal.ofReal (Cf * (sp_C0 * ρ1 ^ 3)) * gm_J cf := by
  have hpad : 0 < pad := hf.pad_pos
  have hT : 0 < T := hf.T_pos
  have hwin : ∀ w ∈ Icc (-pad / 2) (T + pad / 2), w ∈ paddedWindow T pad :=
    fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have ht0' : t₀ ∈ Ioo (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  obtain ⟨_, hmap⟩ := sp_flow_push T pad Cf cf f hf φ hφ hpad hT (t₀ + v) hv t₀ ht0'
  have hcont : Continuous (φ (t₀ + v) t₀) :=
    sp_cont T pad f φ hφ (t₀ + v) t₀ (hwin _ hv) (hwin _ (Ioo_subset_Icc_self ht0'))
  have hmeas : AEMeasurable (φ (t₀ + v) t₀) (CoulombCutoff.initialMeasure (f t₀)) :=
    hcont.measurable.aemeasurable
  set B := Metric.closedBall (ref φ t₀ v z').1 ρ1 ×ˢ (univ : Set Pos) with hB
  have hS : {z | ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ ρ1 ∧
      ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ ρ2} ⊆ (φ (t₀ + v) t₀) ⁻¹' B := by
    intro z hz
    refine ⟨?_, trivial⟩
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1
  have hBm : MeasurableSet B := (Metric.isClosed_closedBall.measurableSet).prod MeasurableSet.univ
  have hA : MeasurableSet (Metric.closedBall (ref φ t₀ v z').1 ρ1) := measurableSet_closedBall
  calc CoulombCutoff.initialMeasure (f t₀)
        {z | ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ ρ1 ∧ ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ ρ2}
      ≤ CoulombCutoff.initialMeasure (f t₀) ((φ (t₀ + v) t₀) ⁻¹' B) := measure_mono hS
    _ ≤ (CoulombCutoff.initialMeasure (f t₀)).map (φ (t₀ + v) t₀) B :=
        Measure.le_map_apply hmeas B
    _ = CoulombCutoff.initialMeasure (f (t₀ + v)) B := by rw [hmap]
    _ = ∫⁻ z in B, ENNReal.ofReal (f (t₀ + v) z) := by
        unfold CoulombCutoff.initialMeasure; rw [withDensity_apply']
    _ = ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (f (t₀ + v) z)) z := by
        rw [lintegral_indicator hBm]
    _ ≤ ∫⁻ z : Phase, (Metric.closedBall (ref φ t₀ v z').1 ρ1).indicator (fun _ => (1 : ℝ≥0∞)) z.1 *
          ENNReal.ofReal (Cf * Real.exp (-cf * ‖z.2‖)) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ B
        · have hz1 : z.1 ∈ Metric.closedBall (ref φ t₀ v z').1 ρ1 := hz.1
          rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz1, one_mul]
          exact ENNReal.ofReal_le_ofReal (gm_dens_decay T pad Cf cf f hf (t₀ + v) (hwin _ hv) z)
        · rw [Set.indicator_of_notMem hz]; exact zero_le
    _ = (∫⁻ x, (Metric.closedBall (ref φ t₀ v z').1 ρ1).indicator (fun _ => (1 : ℝ≥0∞)) x) *
          ∫⁻ w : Pos, ENNReal.ofReal (Cf * Real.exp (-cf * ‖w‖)) := by
        have key := lintegral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
          (f := (Metric.closedBall (ref φ t₀ v z').1 ρ1).indicator (fun _ => (1 : ℝ≥0∞)))
          (g := fun w : Pos => ENNReal.ofReal (Cf * Real.exp (-cf * ‖w‖)))
          (measurable_const.indicator hA).aemeasurable
          (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
        rw [Measure.volume_eq_prod]
        exact key
    _ = ENNReal.ofReal (Cf * (sp_C0 * ρ1 ^ 3)) * gm_J cf := by
        have hone : (fun _ : Pos => (1 : ℝ≥0∞)) = 1 := rfl
        rw [hone, lintegral_indicator_one hA, gm_vol_ball _ _ h1, gm_scaled Cf cf hf.C_pos.le,
          ENNReal.ofReal_mul hf.C_pos.le]
        ring

/-- The box constant. -/
noncomputable def gm_Cb (Cf cf : ℝ) : ℝ := Cf * sp_C0 * sp_C0 + Cf * sp_C0 * (gm_J cf).toReal

/-- The box bound with the velocity radius capped at `1`: mass `≤ C ρ₁³ min(1,ρ₂)³`. -/
lemma gm_box_min (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (v : ℝ) (hv : t₀ + v ∈ Icc (-pad / 2) (T + pad / 2)) (z' : Phase) (ρ1 ρ2 : ℝ)
    (h1 : 0 ≤ ρ1) (h2 : 0 ≤ ρ2) :
    CoulombCutoff.initialMeasure (f t₀)
        {z | ‖(ref φ t₀ v z).1 - (ref φ t₀ v z').1‖ ≤ ρ1 ∧ ‖(ref φ t₀ v z).2 - (ref φ t₀ v z').2‖ ≤ ρ2}
      ≤ ENNReal.ofReal (gm_Cb Cf cf * (ρ1 ^ 3 * (min 1 ρ2) ^ 3)) := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hJr : 0 ≤ (gm_J cf).toReal := ENNReal.toReal_nonneg
  have hJ : gm_J cf = ENNReal.ofReal (gm_J cf).toReal :=
    (ENNReal.ofReal_toReal (gm_J_ne_top cf hf.c_pos)).symm
  have hS0 : 0 ≤ sp_C0 := sp_C0_nonneg
  have hρ3 : 0 ≤ ρ1 ^ 3 := pow_nonneg h1 3
  rcases le_total ρ2 1 with hρ | hρ
  · rw [min_eq_right hρ]
    refine (sp_box T pad Cf cf f hf φ hφ hf.pad_pos hf.T_pos t₀ ht₀ v hv z' ρ1 ρ2 h1 h2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hn : 0 ≤ Cf * sp_C0 * (gm_J cf).toReal * (ρ1 ^ 3 * ρ2 ^ 3) := by
      have := mul_nonneg (mul_nonneg hCf hS0) hJr
      exact mul_nonneg this (mul_nonneg hρ3 (pow_nonneg h2 3))
    have e : gm_Cb Cf cf * (ρ1 ^ 3 * ρ2 ^ 3) = Cf * ((sp_C0 * ρ1 ^ 3) * (sp_C0 * ρ2 ^ 3))
        + Cf * sp_C0 * (gm_J cf).toReal * (ρ1 ^ 3 * ρ2 ^ 3) := by
      unfold gm_Cb; ring
    rw [e]; linarith
  · rw [min_eq_left hρ, one_pow, mul_one]
    refine (gm_box_decay T pad Cf cf f hf φ hφ t₀ ht₀ v hv z' ρ1 ρ2 h1).trans ?_
    rw [hJ, ← ENNReal.ofReal_mul (mul_nonneg hCf (mul_nonneg hS0 hρ3))]
    apply ENNReal.ofReal_le_ofReal
    have hn : 0 ≤ Cf * sp_C0 * ρ1 ^ 3 * (gm_J cf).toReal := by
      have := mul_nonneg (mul_nonneg hCf hS0) hρ3
      exact mul_nonneg this hJr
    have e : gm_Cb Cf cf * ρ1 ^ 3 = Cf * sp_C0 * sp_C0 * ρ1 ^ 3
        + Cf * sp_C0 * ρ1 ^ 3 * (gm_J cf).toReal := by
      unfold gm_Cb; ring
    have hn2 : 0 ≤ Cf * sp_C0 * sp_C0 * ρ1 ^ 3 := by
      have := mul_nonneg (mul_nonneg hCf hS0) hS0
      exact mul_nonneg this hρ3
    rw [e]; nlinarith [hn2, hn]

/-- The two-trajectory velocity bootstrap: if the launch velocities are within `R0` and the positions
at time `u` within `ρ`, then the velocities at `u` are within `2 (R0 + Cf u ρ)`. -/
lemma gm_bootstrap (Cf u R0 ρ : ℝ) (hCf : 0 ≤ Cf) (hu0 : 0 ≤ u) (hu : Cf * u ^ 2 ≤ 1 / 4)
    (a b : ℝ → Phase) (F : ℝ → Pos → Pos)
    (ha : ∀ s ∈ Icc 0 u, HasDerivAt a ((a s).2, F s (a s).1) s)
    (hb : ∀ s ∈ Icc 0 u, HasDerivAt b ((b s).2, F s (b s).1) s)
    (hF : ∀ s ∈ Icc 0 u, ∀ x y : Pos, ‖F s x - F s y‖ ≤ Cf * ‖x - y‖)
    (h0 : ‖(a 0).2 - (b 0).2‖ ≤ R0) (hP : ‖(a u).1 - (b u).1‖ ≤ ρ) :
    ‖(a u).2 - (b u).2‖ ≤ 2 * (R0 + Cf * u * ρ) := by
  have hD : ∀ s ∈ Icc 0 u, HasDerivAt (fun τ => a τ - b τ)
      (((a s).2, F s (a s).1) - ((b s).2, F s (b s).1)) s :=
    fun s hs => (ha s hs).sub (hb s hs)
  have hf1 : ∀ s ∈ Icc 0 u, HasDerivWithinAt (fun τ => (a τ - b τ).1) ((a s).2 - (b s).2)
      (Icc 0 u) s := by
    intro s hs
    have := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s (hD s hs)
    exact this.hasDerivWithinAt
  have hf2 : ∀ s ∈ Icc 0 u, HasDerivWithinAt (fun τ => (a τ - b τ).2)
      (F s (a s).1 - F s (b s).1) (Icc 0 u) s := by
    intro s hs
    have := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s (hD s hs)
    exact this.hasDerivWithinAt
  have hcont : ContinuousOn (fun τ => ‖(a τ).2 - (b τ).2‖) (Icc 0 u) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have ca := (ha s hs).continuousAt
    have cb := (hb s hs).continuousAt
    exact ((continuous_snd.continuousAt.comp ca).sub (continuous_snd.continuousAt.comp cb)).norm
  obtain ⟨s0, hs0, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by constructor <;> linarith⟩ : (Icc 0 u).Nonempty) hcont
  set M := ‖(a s0).2 - (b s0).2‖ with hM
  have hWM : ∀ s ∈ Icc 0 u, ‖(a s).2 - (b s).2‖ ≤ M := fun s hs => hmax hs
  have hMn : 0 ≤ M := norm_nonneg _
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hP
  have hR0 : 0 ≤ R0 := le_trans (norm_nonneg _) h0
  -- position difference, bounded using the velocity bound M
  have hPb : ∀ s ∈ Icc 0 u, ‖(a s).1 - (b s).1‖ ≤ ρ + u * M := by
    intro s hs
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => (a τ - b τ).1)
      (f' := fun τ => (a τ).2 - (b τ).2) (C := M) hf1 (fun τ hτ => hWM τ hτ) (convex_Icc 0 u) hs
      ⟨hu0, le_refl u⟩
    simp only [Prod.fst_sub] at key
    have hsu : ‖u - s‖ ≤ u := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hg := key.trans (mul_le_mul_of_nonneg_left hsu hMn)
    have e : (a s).1 - (b s).1 = ((a u).1 - (b u).1) - (((a u).1 - (b u).1) - ((a s).1 - (b s).1)) := by
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hP, hg]
  have hV : ∀ s ∈ Icc 0 u, ‖F s (a s).1 - F s (b s).1‖ ≤ Cf * (ρ + u * M) := fun s hs =>
    (hF s hs _ _).trans (mul_le_mul_of_nonneg_left (hPb s hs) hCf)
  have key2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => (a τ - b τ).2)
    (f' := fun τ => F τ (a τ).1 - F τ (b τ).1) (C := Cf * (ρ + u * M)) hf2 (fun τ hτ => hV τ hτ)
    (convex_Icc 0 u) ⟨le_refl 0, hu0⟩ hs0
  simp only [Prod.snd_sub] at key2
  have hs0u : ‖s0 - 0‖ ≤ u := by
    rw [sub_zero, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs0.1, hs0.2]
  have hC2 : Cf * (ρ + u * M) * ‖s0 - 0‖ ≤ Cf * (ρ + u * M) * u :=
    mul_le_mul_of_nonneg_left hs0u (mul_nonneg hCf (by nlinarith [hρ0, hMn, hu0]))
  have hMs : M ≤ R0 + Cf * (ρ + u * M) * u := by
    have e : (a s0).2 - (b s0).2 = ((a 0).2 - (b 0).2) + (((a s0).2 - (b s0).2) - ((a 0).2 - (b 0).2)) := by
      abel
    have h1 := norm_add_le ((a 0).2 - (b 0).2) (((a s0).2 - (b s0).2) - ((a 0).2 - (b 0).2))
    rw [← e] at h1
    have : M = ‖(a s0).2 - (b s0).2‖ := rfl
    linarith [key2, h1, h0, hC2]
  have hfin : M ≤ 4 / 3 * (R0 + Cf * u * ρ) := by
    have h4 : Cf * u ^ 2 * M ≤ M / 4 := by nlinarith [mul_le_mul_of_nonneg_right hu hMn]
    nlinarith [hMs, h4]
  have hu_in : u ∈ Icc 0 u := ⟨hu0, le_refl u⟩
  have := hWM u hu_in
  have hpos : 0 ≤ R0 + Cf * u * ρ := by positivity
  linarith [hfin, this]

/-- The reference path at time `0` is the identity. -/
lemma gm_ref_zero (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ paddedWindow T pad) (z : Phase) :
    ref φ t₀ 0 z = z := by
  unfold ref; rw [add_zero]; exact hφ.self t₀ ht₀ z

lemma gm_win (T pad t₀ w : ℝ) (hpad : 0 < pad) (ht₀ : t₀ ∈ Icc 0 T) (hw0 : 0 ≤ w)
    (hw : w ≤ pad / 2) : t₀ + w ∈ paddedWindow T pad :=
  ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩

/-- The nearest mesh point after a time `u` of `[s, s+l]`. -/
lemma gm_mesh_index (s l δ u : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) (hu : u ∈ Icc s (s + l)) :
    ⌈(u - s) / δ⌉₊ ≤ ⌈l / δ⌉₊ ∧ u ≤ s + (⌈(u - s) / δ⌉₊ : ℝ) * δ ∧
      s + (⌈(u - s) / δ⌉₊ : ℝ) * δ < u + δ := by
  have hu0 : 0 ≤ (u - s) / δ := div_nonneg (by linarith [hu.1]) hδ.le
  refine ⟨Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [hu.2]) hδ.le), ?_, ?_⟩
  · have h := (div_le_iff₀ hδ).1 (Nat.le_ceil ((u - s) / δ))
    linarith
  · have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hu0) hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
    linarith

/-- A hit at a time `u` gives, at the next mesh point, a position and velocity box about `z0`. -/
lemma gm_hit_mesh (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (H : ℝ) (hHp : H ≤ pad / 8)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (z0 y : Phase) (s l B V δ u : ℝ) (hs : 0 ≤ s) (hl : 0 ≤ l)
    (hsl : s + l ≤ 3 * H) (hB : 0 < B) (hV : 0 < V) (hrV : B / 10 ≤ V) (hδ : 0 < δ)
    (hδp : δ ≤ pad / 8) (hδ1 : δ * (21 * V) ≤ B / 10) (hδ2 : δ * (21 * max 1 Cf) ≤ 1)
    (hu : u ∈ Icc s (s + l)) (hu1 : ‖(ref φ t₀ u z0).1 - (ref φ t₀ u y).1‖ ≤ B)
    (hu2 : ‖(ref φ t₀ u z0).2 - (ref φ t₀ u y).2‖ ≤ 20 * V) :
    ∃ k : ℕ, k ≤ ⌈l / δ⌉₊ ∧ s + (k : ℝ) * δ ∈ Icc (0 : ℝ) (3 * H + δ) ∧
      ‖(ref φ t₀ (s + (k : ℝ) * δ) z0).1 - (ref φ t₀ (s + (k : ℝ) * δ) y).1‖ ≤ 11 * (B / 10) ∧
      ‖(ref φ t₀ (s + (k : ℝ) * δ) z0).2 - (ref φ t₀ (s + (k : ℝ) * δ) y).2‖ ≤ 21 * V := by
  obtain ⟨hk1, hk2, hk3⟩ := gm_mesh_index s l δ u hs hδ hu
  have hpad : 0 < pad := hf.pad_pos
  have hr : 0 < B / 10 := by linarith
  have hv : s + (⌈(u - s) / δ⌉₊ : ℝ) * δ ∈ Icc u (u + δ) := ⟨hk2, hk3.le⟩
  have hW : ∀ w ∈ Icc u (u + δ), t₀ + w ∈ paddedWindow T pad := fun w hw =>
    gm_win T pad t₀ w hpad ht₀ (le_trans (by linarith [hu.1]) hw.1) (by linarith [hw.2, hu.2])
  have ht₀p : t₀ ∈ paddedWindow T pad := by
    simpa using gm_win T pad t₀ 0 hpad ht₀ le_rfl (by linarith)
  obtain ⟨b1, b2⟩ := sp_mesh_step T pad Cf cf f hf φ hφ t₀ ht₀p z0 y u δ (B / 10) V hr hV hrV
    hδ.le hδ1 hδ2 hW (by rw [show 10 * (B / 10) = B by ring]; exact hu1) hu2 _ hv
  refine ⟨⌈(u - s) / δ⌉₊, hk1, ⟨by nlinarith [hs, hδ.le], ?_⟩, b1, b2⟩
  linarith [hk3, hu.2, hsl, hδp, hHp]

/-- The min of two positive reals inverted. -/
lemma gm_inv_min (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 1 / min x y ≤ 1 / x + 1 / y := by
  rcases min_choice x y with h | h <;> rw [h]
  · have : 0 < 1 / y := by positivity
    linarith [show 0 < 1 / x from by positivity]
  · have : 0 < 1 / x := by positivity
    linarith [show 0 < 1 / y from by positivity]

/-- `min(1, c R) ≤ max(1,c) min(1,R)`. -/
lemma gm_min_mul (c R : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R) :
    min 1 (c * R) ≤ max 1 c * min 1 R := by
  rcases le_total R 1 with h | h
  · rw [min_eq_right h]
    have : c * R ≤ max 1 c * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR
    exact (min_le_right _ _).trans this
  · rw [min_eq_left h, mul_one]
    exact (min_le_left _ _).trans (le_max_left _ _)

end ChaosF.Proofs

end
