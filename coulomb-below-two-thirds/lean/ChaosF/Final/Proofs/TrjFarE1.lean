module

public import ChaosF.Final.Proofs.TrjFarG
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `F3`, helper file E1 for `trf_ker` (prefix `trf_`)

* `trfGs N`: majorant of `‖K_D‖²`, its integral `trfC4 · D⁻¹` (`trfGs_integral`).
* `trfH1`: majorant of `‖K_D‖` (`trf_K_le_H1`), with `∫ trfH1 = 3 |B₁|`.
* `trf_conv_le`: `∫ ρ(y) g(x - y) dy ≤ R ∫ g` for a bounded density `ρ ≤ R` of mass one.
* `trfE_marg`: the first marginal of `markLaw f t` is the spatial density.
* `trf_M_bound`: `‖m_t(x)‖ ≤ A1 = R·3|B₁| + 1` (uniform in `N`, `x`, `t`).
* `trf_rates`: `charge N = D³`, `D⁵ = N^(-5/3)`, `D⁶ = N^(-2)`, `D = N^(-1/3) ≤ 1`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- Majorant of `‖K_D‖²`: `D⁻⁴ 1{‖z‖ ≤ D} + ‖z‖⁻⁴ 1{D < ‖z‖}`. -/
noncomputable def trfGs (N : ℕ) (z : ChaosF.Pos) : ℝ :=
  (if ‖z‖ ≤ trfD N then (trfD N ^ 4)⁻¹ else 0) + (if trfD N < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0)

/-- Majorant of `‖K_D‖`: `‖z‖⁻² 1{‖z‖ ≤ 1}`. -/
noncomputable def trfH1 (z : ChaosF.Pos) : ℝ := if ‖z‖ ≤ 1 then (‖z‖ ^ 2)⁻¹ else 0

/-- The constant `|B̄₁| + 3|B₁|` of the integrals of `trfGs`. -/
noncomputable def trfC4 : ℝ :=
  (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal + 3 * RepulsiveChaos.ballVol

lemma trfD_le_one {N : ℕ} (hN : 1 ≤ N) : trfD N ≤ 1 := by
  unfold trfD
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)

lemma trfGs_nonneg (N : ℕ) (z : ChaosF.Pos) : 0 ≤ trfGs N z := by
  unfold trfGs
  split_ifs <;> positivity

lemma trfGs_le {N : ℕ} (hN : 1 ≤ N) (z : ChaosF.Pos) : trfGs N z ≤ (trfD N ^ 4)⁻¹ := by
  have hD := trfD_pos hN
  unfold trfGs
  by_cases h : ‖z‖ ≤ trfD N
  · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
  · rw [if_neg h, if_pos (not_le.1 h), zero_add]
    have hle : trfD N ^ 4 ≤ ‖z‖ ^ 4 := pow_le_pow_left₀ hD.le (not_le.1 h).le 4
    gcongr

lemma trfGs_measurable (N : ℕ) : Measurable (trfGs N) := by
  unfold trfGs
  exact (Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const
      measurable_const).add
    (Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      ((measurable_norm.pow_const 4).inv) measurable_const)

lemma trfGs_comm (N : ℕ) (a b : ChaosF.Pos) : trfGs N (a - b) = trfGs N (b - a) := by
  unfold trfGs
  rw [norm_sub_rev a b]

lemma trfK_sq_le {N : ℕ} (hN : 1 ≤ N) (w : ChaosF.Pos) : ‖trfK N w‖ ^ 2 ≤ trfGs N w := by
  unfold trfGs
  by_cases h : ‖w‖ ≤ trfD N
  · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
    have h1 := trfK_norm_le hN w
    calc ‖trfK N w‖ ^ 2 ≤ ((trfD N ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (trfD N ^ 4)⁻¹ := by ring
  · have hlt : trfD N < ‖w‖ := not_le.1 h
    have hD := trfD_pos hN
    have hw : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlt
      linarith
    rw [if_neg h, if_pos hlt, zero_add]
    have h1 := trfK_norm_le_sq hN hw
    calc ‖trfK N w‖ ^ 2 ≤ ((‖w‖ ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (‖w‖ ^ 4)⁻¹ := by ring

lemma trfGs_integrable {N : ℕ} (hN : 1 ≤ N) : Integrable (trfGs N) := by
  have hD := trfD_pos hN
  unfold trfGs
  exact (trf_integrable_ball_const _ _).add (RepulsiveChaos.integrable_inv_fourth_tail hD)

lemma trfGs_integral {N : ℕ} (hN : 1 ≤ N) : ∫ z, trfGs N z = trfC4 * (trfD N)⁻¹ := by
  have hD := trfD_pos hN
  have hD0 : trfD N ≠ 0 := hD.ne'
  unfold trfGs
  rw [integral_add (trf_integrable_ball_const _ _) (RepulsiveChaos.integrable_inv_fourth_tail hD),
    trf_integral_ball_const hD.le, RepulsiveChaos.integral_inv_fourth_tail hD]
  unfold trfC4
  field_simp

lemma trfH1_measurable : Measurable trfH1 := by
  unfold trfH1
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) (measurable_norm.pow_const 2).inv
    measurable_const

lemma trfH1_integrable : Integrable trfH1 := by
  unfold trfH1
  exact RepulsiveChaos.integrable_inv_sq_ball 1

lemma trfH1_integral : ∫ z, trfH1 z = 3 * RepulsiveChaos.ballVol := by
  unfold trfH1
  rw [RepulsiveChaos.integral_inv_sq_ball zero_le_one, mul_one]

lemma trfH1_nonneg (z : ChaosF.Pos) : 0 ≤ trfH1 z := by
  unfold trfH1
  split_ifs <;> positivity

lemma trf_K_le_H1 {N : ℕ} (hN : 1 ≤ N) (w : ChaosF.Pos) : ‖trfK N w‖ ≤ trfH1 w + 1 := by
  unfold trfH1
  by_cases h : ‖w‖ ≤ 1
  · rw [if_pos h]
    rcases eq_or_ne w 0 with hw | hw
    · subst hw
      simp [trfK]
    · have := trfK_norm_le_sq hN hw
      linarith
  · rw [if_neg h, zero_add]
    have hw : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact h (by norm_num)
    have h1 := trfK_norm_le_sq hN hw
    have h2 : 1 ≤ ‖w‖ ^ 2 := by
      have : 1 ≤ ‖w‖ := le_of_lt (not_le.1 h)
      nlinarith
    have h3 : (‖w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
    linarith

/-- Convolution bound: for a density `0 ≤ ρ ≤ R` of mass one and an integrable majorant `g`. -/
lemma trf_conv_le {ρ : ChaosF.Pos → ℝ} {R : ℝ} (hρm : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρR : ∀ y, ρ y ≤ R) (_hρi : Integrable ρ) {g : ChaosF.Pos → ℝ} (hgm : Measurable g)
    (hg0 : ∀ w, 0 ≤ g w) (hgi : Integrable g) (x : ChaosF.Pos) :
    Integrable (fun y => ρ y * g (x - y)) ∧ ∫ y, ρ y * g (x - y) ≤ R * ∫ w, g w := by
  have hgx : Integrable (fun y => g (x - y)) := hgi.comp_sub_left x
  have hint : Integrable (fun y => ρ y * g (x - y)) := by
    refine Integrable.mono' (hgx.const_mul R) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (hρm.mul (hgm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ0 y) (hg0 _))]
      exact mul_le_mul_of_nonneg_right (hρR y) (hg0 _)
  refine ⟨hint, ?_⟩
  calc ∫ y, ρ y * g (x - y) ≤ ∫ y, R * g (x - y) :=
        integral_mono hint (hgx.const_mul R) (fun y => mul_le_mul_of_nonneg_right (hρR y) (hg0 _))
    _ = R * ∫ w, g w := by rw [integral_const_mul, integral_sub_left_eq_self g volume x]

/-- The spatial density has mass one. -/
lemma trf_rho_int1 (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) :
    ∫ y, CoulombCutoff.spatialDensity f t y = 1 := by
  have hint : Integrable (f t) ((volume : Measure ChaosF.Pos).prod (volume : Measure ChaosF.Pos)) := by
    rw [← Measure.volume_eq_prod]
    exact (hf.probability t htw).1
  have h := integral_prod (f t) hint
  rw [← Measure.volume_eq_prod] at h
  rw [← (hf.probability t htw).2, h]
  rfl

lemma trf_rho_facts (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) :
    Measurable (CoulombCutoff.spatialDensity f t) ∧ Integrable (CoulombCutoff.spatialDensity f t) ∧
      (∀ y, 0 ≤ CoulombCutoff.spatialDensity f t y) ∧
      (∀ y, CoulombCutoff.spatialDensity f t y ≤ RepulsiveChaos.rhoBound Cf cf) :=
  ⟨ChaosF.Tba.tba_spatial_measurable hf.toDensData htw,
    ChaosF.Tba.tba_spatial_integrable hf.toDensData htw,
    ChaosF.Tba.tba_spatial_nonneg hf.toDensData htw,
    ChaosF.Tba.tba_spatial_le hf.toDensData htw⟩

/-- The first marginal of `markLaw f t` is the spatial density (bounded measurable test functions). -/
lemma trfE_marg {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : ChaosF.Pos → E) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) :
    ∫ z, g z.1 ∂(RepulsiveChaos.markLaw f t) = ∫ y, CoulombCutoff.spatialDensity f t y • g y := by
  have hfm : Measurable (f t) := (gen_dens_contDiff hf.toDensData htw).continuous.measurable
  have hfi : Integrable (f t) (volume : Measure ChaosF.Phase) := (hf.probability t htw).1
  have hpos : ∀ z, 0 < f t z := fun z => hf.positive t htw z
  unfold RepulsiveChaos.markLaw CoulombCutoff.initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have htr : ∀ z, (ENNReal.ofReal (f t z)).toReal = f t z :=
    fun z => ENNReal.toReal_ofReal (hpos z).le
  simp_rw [htr]
  have hint : Integrable (fun z : ChaosF.Phase => f t z • g z.1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine Integrable.mono' (hfi.mul_const C) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (hfm.smul (hg.comp measurable_fst)).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z)]
      exact mul_le_mul_of_nonneg_left (hC _) (hpos z).le
  rw [Measure.volume_eq_prod ChaosF.Pos ChaosF.Pos, integral_prod _ hint]
  congr 1
  funext y
  dsimp only
  rw [integral_smul_const]
  rfl

/-- The cutoff mean is bounded uniformly: `‖m_t(x)‖ ≤ A1`, with `A1 = R·3|B₁| + 1`. -/
lemma trf_L1_bound (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) (x : ChaosF.Pos) :
    ∫ y, CoulombCutoff.spatialDensity f t y * ‖trfK N (x - y)‖ ≤
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
  obtain ⟨hm, hi, hnn, hle⟩ := trf_rho_facts T pad Cf cf f hf htw
  have hI1 := hi
  have hint1 := trf_rho_int1 T pad Cf cf f hf htw
  obtain ⟨hint, hconv⟩ := trf_conv_le hm hnn hle hi trfH1_measurable (fun w => trfH1_nonneg w)
    trfH1_integrable x
  rw [trfH1_integral] at hconv
  have hA : ∫ y, CoulombCutoff.spatialDensity f t y * ‖trfK N (x - y)‖ ≤
      ∫ y, (CoulombCutoff.spatialDensity f t y * trfH1 (x - y) + CoulombCutoff.spatialDensity f t y) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hnn y) (norm_nonneg _))
      (hint.add hi) (ae_of_all _ fun y => ?_)
    have h1 := trf_K_le_H1 hN (x - y)
    have h2 := hnn y
    nlinarith
  rw [integral_add hint hi, hint1] at hA
  linarith

lemma trf_M_bound (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) (x : ChaosF.Pos) :
    ‖trfM f t N x‖ ≤ RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
  obtain ⟨_, _, hnn, _⟩ := trf_rho_facts T pad Cf cf f hf htw
  unfold trfM
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (le_of_eq ?_) (trf_L1_bound T pad Cf cf f hf htw hN x)
  congr 1
  funext y
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn y)]

lemma trfM_measurable (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (htw : t ∈ paddedWindow T pad) (N : ℕ) : Measurable (trfM f t N) := by
  have hm := (trf_rho_facts T pad Cf cf f hf htw).1
  have hU : StronglyMeasurable (Function.uncurry fun (x y : ChaosF.Pos) =>
      CoulombCutoff.spatialDensity f t y • trfK N (x - y)) := by
    refine Measurable.stronglyMeasurable ?_
    exact (hm.comp measurable_snd).smul ((trf_K_measurable N).comp (measurable_fst.sub measurable_snd))
  exact (hU.integral_prod_right (ν := volume)).measurable

lemma trf_rates {N : ℕ} (hN : 1 ≤ N) :
    ChaosF.charge N = trfD N ^ 3 ∧ trfD N ^ 5 = (N : ℝ) ^ (-(5 / 3 : ℝ)) ∧
      trfD N ^ 6 = (N : ℝ) ^ (-2 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h3 : trfD N ^ 3 = (N : ℝ) ^ (-1 : ℝ) := by
    unfold trfD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have h5 : trfD N ^ 5 = (N : ℝ) ^ (-(5 / 3 : ℝ)) := by
    unfold trfD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have h6 : trfD N ^ 6 = (N : ℝ) ^ (-2 : ℝ) := by
    unfold trfD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  refine ⟨?_, h5, h6⟩
  rw [h3, Real.rpow_neg_one]
  rfl

end ChaosF.Proofs
