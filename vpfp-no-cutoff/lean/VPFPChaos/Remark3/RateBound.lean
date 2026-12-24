module

public import VPFPChaos.Remark3.MomentIneq

/-!
# Remark 3: the rate bound `m_R' ≲ (1 + m_R)^2`

Proof of `mR_rate_bound` (R3.16): the field of the density `h` is split as
`E[h] = E[q] + E[h - q]` with `q = qTr Λ R h`. The part `E[q]` is controlled by
`field_sup_bound`; the part `E[h - q]` by the kernel test bound with `r = R^{-2}`,
the uniform bound on `j` and the mass bound `∫ ρ_{h-q} ≤ m_R / R^{10}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open CoulombCutoff
open scoped NNReal ENNReal

namespace VPFPChaos.Remark3


/-- Auxiliary lemma `ae_slice_integrable` for the proof of `mR_rate_bound`. -/
lemma ae_slice_integrable (G : Geometry) {f : Phase → ℝ} (hf : IntegrableOn f G.domain) :
    ∀ᵐ y ∂(volume.restrict G.cell), Integrable (fun v : Pos => f (y, v)) := by
  have hprod : (volume.restrict G.cell).prod (volume.restrict (univ : Set Pos))
      = (volume : Measure Phase).restrict (G.cell ×ˢ (univ : Set Pos)) := by
    rw [show (volume : Measure Phase) = (volume : Measure Pos).prod (volume : Measure Pos) from rfl,
      Measure.prod_restrict]
  have hf' : Integrable f ((volume.restrict G.cell).prod (volume.restrict (univ : Set Pos))) := by
    rw [hprod]; exact hf
  have := hf'.prod_right_ae
  simpa [Measure.restrict_univ] using this

/-- Auxiliary lemma `rhoOf_sub_slice` for the proof of `mR_rate_bound`. -/
lemma rhoOf_sub_slice (G : Geometry) {f g : Phase → ℝ} (hf : IntegrableOn f G.domain)
    (hg : IntegrableOn g G.domain) :
    ∀ᵐ y ∂(volume.restrict G.cell), rhoOf (fun z => f z - g z) y = rhoOf f y - rhoOf g y := by
  filter_upwards [ae_slice_integrable G hf, ae_slice_integrable G hg] with y h1 h2
  unfold rhoOf
  exact integral_sub h1 h2

/-- The cell integral of the density `ofReal (ρ_f)` is bounded by the domain integral of `f`. -/
lemma lintegral_cell_rhoOf_le (G : Geometry) {f : Phase → ℝ} (hf : Measurable f)
    (hf0 : ∀ z, 0 ≤ f z) :
    ∫⁻ y in G.cell, ENNReal.ofReal (rhoOf f y) ≤ ∫⁻ z in G.domain, ENNReal.ofReal (f z) := by
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f z)) :=
    ENNReal.measurable_ofReal.comp hf
  have key : ∫⁻ z in G.cell ×ˢ (univ : Set Pos), ENNReal.ofReal (f z)
      = ∫⁻ x in G.cell, ∫⁻ v, ENNReal.ofReal (f (x, v)) := lintegral_prod_cell G.cell _ hmeas
  show ∫⁻ y in G.cell, ENNReal.ofReal (rhoOf f y) ≤ ∫⁻ z in G.cell ×ˢ (univ : Set Pos), ENNReal.ofReal (f z)
  rw [key]
  refine lintegral_mono fun y => ?_
  exact ofReal_integral_le_lintegral_nonneg (fun v => f (y, v)) (fun v => hf0 (y, v))

/-- Tonelli for the kernel: the swap used to bound `∫_x (∫_y ρ(y)|K(x-y)|) j(x)`. -/
lemma lintegral_swap_kernel (I : Interaction) (ρ : Pos → ℝ) (hρ : Measurable ρ)
    (j : Pos → ℝ≥0∞) (hj : Measurable j) :
    ∫⁻ x in I.geom.cell, (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ) * j x
      = ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x := by
  have hK := kernel_measurable I
  have hF : Measurable (fun p : Pos × Pos => ENNReal.ofReal (ρ p.2) * ‖I.K (p.1 - p.2)‖ₑ * j p.1) :=
    ((ENNReal.measurable_ofReal.comp (hρ.comp measurable_snd)).mul
      (hK.comp (measurable_fst.sub measurable_snd)).eNorm).mul (hj.comp measurable_fst)
  calc ∫⁻ x in I.geom.cell, (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ) * j x
      = ∫⁻ x in I.geom.cell, ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ * j x := by
        refine lintegral_congr fun x => ?_
        have hfx : Measurable fun y => ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ :=
          (ENNReal.measurable_ofReal.comp hρ).mul
            ((hK.comp (measurable_const.sub measurable_id)).eNorm)
        exact (lintegral_mul_const (j x) hfx).symm
    _ = ∫⁻ y in I.geom.cell, ∫⁻ x in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ * j x :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x := by
        refine lintegral_congr fun y => ?_
        have hm : Measurable fun x => ‖I.K (x - y)‖ₑ * j x :=
          ((hK.comp (measurable_id.sub_const y)).eNorm).mul hj
        simp only [mul_assoc]
        rw [lintegral_const_mul _ hm]

/-- Auxiliary lemma `pow9_le` for the proof of `mR_rate_bound`. -/
lemma pow9_le {t : ℝ} (ht : 0 ≤ t) : t ^ 9 ≤ 1 + t ^ 10 := by
  rcases le_total t 1 with h1 | h1
  · have : t ^ 9 ≤ 1 := pow_le_one₀ ht h1
    have : 0 ≤ t ^ 10 := pow_nonneg ht 10
    linarith
  · have : t ^ 9 ≤ t ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    linarith

/-- Auxiliary lemma `pow8_le` for the proof of `mR_rate_bound`. -/
lemma pow8_le {t : ℝ} (ht : 0 ≤ t) : t ^ 8 ≤ 1 + t ^ 10 := by
  rcases le_total t 1 with h1 | h1
  · have : t ^ 8 ≤ 1 := pow_le_one₀ ht h1
    have : 0 ≤ t ^ 10 := pow_nonneg ht 10
    linarith
  · have : t ^ 8 ≤ t ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    linarith

/-- `x ^ (3/13) ≤ 1 + x` for `x ≥ 0`. -/
lemma rpow_three_thirteenth_le {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 13 : ℝ) ≤ 1 + x := by
  rcases le_total x 1 with h1 | h1
  · have : x ^ (3 / 13 : ℝ) ≤ 1 := Real.rpow_le_one hx h1 (by norm_num)
    linarith
  · have : x ^ (3 / 13 : ℝ) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [Real.rpow_one] at this
    linarith

/-- Cell mass of `j = ∫|v|^9 q dv` is bounded by the mass and the tenth moment of `q`. -/
lemma lintegral_cell_jTr_mass (I : Interaction) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    {h : ℝ → Phase → ℝ} {τ : ℝ} (hm : Measurable (h τ)) (hnn : ∀ z, 0 ≤ h τ z) :
    ∫⁻ x in I.geom.cell, ENNReal.ofReal (jTr Λ R h τ x)
      ≤ (∫⁻ z in I.geom.domain, ENNReal.ofReal (qTr Λ R h τ z))
        + ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h τ z) := by
  have e : ∀ x : Pos, ENNReal.ofReal (jTr Λ R h τ x)
      = ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 9 * qTr Λ R h τ (x, v)) := fun x =>
    ofReal_integral_eq_lintegral_ofReal (integrable_v9_qTr hΛ hR hm hnn x)
      (ae_of_all _ fun v => mul_nonneg (pow_nonneg (norm_nonneg _) 9)
        (qTr_nonneg' (R := R) hΛ hnn (x, v)))
  have hg : Measurable (fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 9 * qTr Λ R h τ z)) :=
    ENNReal.measurable_ofReal.comp (((measurable_norm.comp measurable_snd).pow_const 9).mul
      (measurable_qTr_slice hm))
  have hA : Measurable (fun z : Phase => ENNReal.ofReal (qTr Λ R h τ z)) :=
    ENNReal.measurable_ofReal.comp (measurable_qTr_slice hm)
  have hpt : ∀ z : Phase, ENNReal.ofReal (‖z.2‖ ^ 9 * qTr Λ R h τ z)
      ≤ ENNReal.ofReal (qTr Λ R h τ z) + ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h τ z) := by
    intro z
    have hq0 : 0 ≤ qTr Λ R h τ z := qTr_nonneg' (R := R) hΛ hnn z
    have h10 : 0 ≤ ‖z.2‖ ^ 10 * qTr Λ R h τ z := mul_nonneg (pow_nonneg (norm_nonneg _) 10) hq0
    have h9 := pow9_le (norm_nonneg z.2)
    rw [← ENNReal.ofReal_add hq0 h10]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_right h9 hq0]
  calc ∫⁻ x in I.geom.cell, ENNReal.ofReal (jTr Λ R h τ x)
      = ∫⁻ x in I.geom.cell, ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 9 * qTr Λ R h τ (x, v)) :=
        lintegral_congr fun x => e x
    _ = ∫⁻ z in I.geom.cell ×ˢ (univ : Set Pos), ENNReal.ofReal (‖z.2‖ ^ 9 * qTr Λ R h τ z) :=
        (lintegral_prod_cell I.geom.cell _ hg).symm
    _ ≤ ∫⁻ z in I.geom.cell ×ˢ (univ : Set Pos), (ENNReal.ofReal (qTr Λ R h τ z)
          + ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h τ z)) := lintegral_mono fun z => hpt z
    _ = (∫⁻ z in I.geom.domain, ENNReal.ofReal (qTr Λ R h τ z))
          + ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h τ z) :=
        lintegral_add_left hA _

/-- Pointwise split of the field: `‖E[h](x)‖ ≤ ‖E[q](x)‖ + ∫_cell ρ_{h-q}(y)|K(x-y)|`. -/
lemma field_split_pt (I : Interaction) {h q : Phase → ℝ} (hh : IntegrableOn h I.geom.domain)
    (hq : IntegrableOn q I.geom.domain) (hq0 : ∀ z, 0 ≤ q z) (hqh : ∀ z, q z ≤ h z)
    (hQint : ∀ x : Pos, Integrable (fun y => rhoOf q y • I.K (x - y)) (volume.restrict I.geom.cell))
    (x : Pos) :
    ‖kconv I (rhoOf h) x‖ₑ ≤ ‖kconv I (rhoOf q) x‖ₑ
      + ∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf (fun z => h z - q z) y) * ‖I.K (x - y)‖ₑ := by
  have hr0 : ∀ y, 0 ≤ rhoOf (fun z => h z - q z) y := fun y =>
    integral_nonneg fun v => sub_nonneg.2 (hqh (y, v))
  by_cases hint : Integrable (fun y => rhoOf h y • I.K (x - y)) (volume.restrict I.geom.cell)
  · have hae := rhoOf_sub_slice I.geom hh hq
    have hrint : Integrable (fun y => rhoOf (fun z => h z - q z) y • I.K (x - y))
        (volume.restrict I.geom.cell) := by
      refine (hint.sub (hQint x)).congr ?_
      filter_upwards [hae] with y hy
      simp only [Pi.sub_apply]
      rw [hy, sub_smul]
    have hsplit : kconv I (rhoOf h) x = kconv I (rhoOf q) x
        + ∫ y in I.geom.cell, rhoOf (fun z => h z - q z) y • I.K (x - y) := by
      unfold kconv
      rw [← integral_add (hQint x) hrint]
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy, ← add_smul]
      congr 1
      ring
    rw [hsplit]
    refine (eNorm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
    rw [eNorm_smul, Real.eNorm_of_nonneg (hr0 y)]
  · have h0 : kconv I (rhoOf h) x = 0 := by
      unfold kconv
      exact integral_undef hint
    rw [h0, enorm_zero]
    exact zero_le

/-- Auxiliary lemma `qTr_le_Lam` for the proof of `mR_rate_bound`. -/
lemma qTr_le_Lam {Λ R : ℝ} (hΛ : 0 ≤ Λ) {h : ℝ → Phase → ℝ} {τ : ℝ} (z : Phase) :
    qTr Λ R h τ z ≤ Λ := by
  unfold qTr
  split_ifs
  · exact min_le_right _ _
  · exact hΛ

/-- Uniform bound `j(x) ≤ Λ R^{12} vol(B_1)` for `j = ∫|v|^9 q dv`. -/
lemma jTr_bound {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) {h : ℝ → Phase → ℝ} {τ : ℝ}
    (hm : Measurable (h τ)) (hnn : ∀ z, 0 ≤ h τ z) (x : Pos) :
    ENNReal.ofReal (jTr Λ R h τ x)
      ≤ ENNReal.ofReal (Λ * R ^ 12 * (volume (ball (0 : Pos) 1)).toReal) := by
  have hV : volume (ball (0 : Pos) 1) < ⊤ := measure_ball_lt_top
  have e : ENNReal.ofReal (jTr Λ R h τ x)
      = ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 9 * qTr Λ R h τ (x, v)) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_v9_qTr hΛ hR hm hnn x)
      (ae_of_all _ fun v => mul_nonneg (pow_nonneg (norm_nonneg _) 9)
        (qTr_nonneg' (R := R) hΛ hnn (x, v)))
  have hpt : ∀ v : Pos, ENNReal.ofReal (‖v‖ ^ 9 * qTr Λ R h τ (x, v))
      ≤ (ball (0 : Pos) R).indicator (fun _ => ENNReal.ofReal (R ^ 9 * Λ)) v := by
    intro v
    by_cases hv : ‖v‖ < R
    · have hvB : v ∈ ball (0 : Pos) R := mem_ball_zero_iff.2 hv
      rw [indicator_of_mem hvB]
      refine ENNReal.ofReal_le_ofReal ?_
      have hq : qTr Λ R h τ (x, v) ≤ Λ := qTr_le_Lam hΛ (x, v)
      have hq0 := qTr_nonneg' (R := R) hΛ hnn (x, v)
      have hv9 : ‖v‖ ^ 9 ≤ R ^ 9 := pow_le_pow_left₀ (norm_nonneg _) hv.le 9
      exact mul_le_mul hv9 hq hq0 (pow_nonneg hR 9)
    · have hq : qTr Λ R h τ (x, v) = 0 := by simp [qTr, hv]
      rw [hq, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hlint : ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 9 * qTr Λ R h τ (x, v))
      ≤ ∫⁻ v, (ball (0 : Pos) R).indicator (fun _ => ENNReal.ofReal (R ^ 9 * Λ)) v :=
    lintegral_mono hpt
  rw [lintegral_indicator_const measurableSet_ball, Measure.addHaar_ball volume (0 : Pos) hR,
    finrank_euclideanSpace_fin] at hlint
  rw [e]
  refine hlint.trans (le_of_eq ?_)
  calc ENNReal.ofReal (R ^ 9 * Λ) * (ENNReal.ofReal (R ^ 3) * volume (ball (0 : Pos) 1))
      = ENNReal.ofReal (R ^ 9 * Λ) * (ENNReal.ofReal (R ^ 3)
          * ENNReal.ofReal (volume (ball (0 : Pos) 1)).toReal) := by
        rw [ENNReal.ofReal_toReal hV.ne]
    _ = ENNReal.ofReal (Λ * R ^ 12 * (volume (ball (0 : Pos) 1)).toReal) := by
        rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ R ^ 3 by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hR 9) hΛ)]
        congr 1
        ring

/-- The `|v|^8` moment is bounded by the mass and the tenth moment. -/
lemma lint_v8_le (I : Interaction) {Λ R m : ℝ} (hΛ : 0 ≤ Λ) (hm0 : 0 ≤ m) {h : ℝ → Phase → ℝ}
    {τ : ℝ} (hm : Measurable (h τ)) (hnn : ∀ z, 0 ≤ h τ z)
    (hq1 : ∫⁻ z in I.geom.domain, ENNReal.ofReal (qTr Λ R h τ z) ≤ 1)
    (hqm : ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h τ z) ≤ ENNReal.ofReal m) :
    ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z) ≤ ENNReal.ofReal (1 + m) := by
  have hA : Measurable (fun z : Phase => ENNReal.ofReal (qTr Λ R h τ z)) :=
    ENNReal.measurable_ofReal.comp (measurable_qTr_slice hm)
  have hpt : ∀ z : Phase, ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z)
      ≤ ENNReal.ofReal (qTr Λ R h τ z) + ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h τ z) := by
    intro z
    have hq0 : 0 ≤ qTr Λ R h τ z := qTr_nonneg' (R := R) hΛ hnn z
    have h10 : 0 ≤ ‖z.2‖ ^ 10 * qTr Λ R h τ z := mul_nonneg (pow_nonneg (norm_nonneg _) 10) hq0
    rw [← ENNReal.ofReal_add hq0 h10]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_right (pow8_le (norm_nonneg z.2)) hq0]
  calc ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z)
      ≤ ∫⁻ z in I.geom.domain, (ENNReal.ofReal (qTr Λ R h τ z)
          + ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h τ z)) := lintegral_mono fun z => hpt z
    _ = (∫⁻ z in I.geom.domain, ENNReal.ofReal (qTr Λ R h τ z))
          + ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * qTr Λ R h τ z) :=
        lintegral_add_left hA _
    _ ≤ 1 + ENNReal.ofReal m := add_le_add hq1 hqm
    _ = ENNReal.ofReal (1 + m) := by
        rw [ENNReal.ofReal_add (zero_le_one : (0 : ℝ) ≤ 1) hm0, ENNReal.ofReal_one]

/-- Splitting the weighted kernel integral and applying the kernel test bound. -/
lemma partB_bound (I : Interaction) {ρ : Pos → ℝ} (hρ : Measurable ρ) (j : Pos → ℝ≥0∞)
    (hj : Measurable j) {C r J : ℝ}
    (hC : ∀ y : Pos, ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x ≤
        ENNReal.ofReal (C * r * J) + ENNReal.ofReal (C * (r⁻¹) ^ 2) * ∫⁻ x in I.geom.cell, j x) :
    ∫⁻ x in I.geom.cell, (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ) * j x
      ≤ (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y)) *
          (ENNReal.ofReal (C * r * J) + ENNReal.ofReal (C * (r⁻¹) ^ 2) * ∫⁻ x in I.geom.cell, j x) := by
  rw [lintegral_swap_kernel I ρ hρ j hj]
  calc ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x
      ≤ ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * (ENNReal.ofReal (C * r * J)
          + ENNReal.ofReal (C * (r⁻¹) ^ 2) * ∫⁻ x in I.geom.cell, j x) :=
        lintegral_mono fun y => by
          gcongr
          exact hC y
    _ = _ := lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hρ)

/-- **R3.16 (`mR_rate_bound`).** The rate is bounded by `C (1 + m_R)^2`, `C` depending on `I` and `Λ` only. -/
theorem mR_rate_bound (I : Interaction) {Λ : ℝ} (hΛ : 0 < Λ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (fIn : Phase → ℝ)
    (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h → ∀ R : ℝ, 2 ≤ R → ∀ τ ∈ Ioo (0 : ℝ) T,
      mRate I Λ R h τ ≤ ENNReal.ofReal (C * (1 + mR I.geom Λ R h τ) ^ 2) := by
  obtain ⟨Cs, hCs0, hCs⟩ := field_sup_bound I
  obtain ⟨Ck, hCk0, hCk⟩ := kernel_test_bound I
  set K0 : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hK0def
  have hK0 : 0 ≤ K0 := ENNReal.toReal_nonneg
  have hp : 0 ≤ Λ ^ (10 / 13 : ℝ) := Real.rpow_nonneg hΛ.le _
  have hCa : 0 ≤ Cs * (1 + Λ ^ (10 / 13 : ℝ)) := mul_nonneg hCs0 (by linarith)
  have hCb : 0 ≤ Ck * (Λ * K0 + 1) :=
    mul_nonneg hCk0 (by have := mul_nonneg hΛ.le hK0; linarith)
  refine ⟨10 * (Cs * (1 + Λ ^ (10 / 13 : ℝ)) + Ck * (Λ * K0 + 1)) + 110 * I.σ,
    by have := I.σ_pos; nlinarith, ?_⟩
  intro T fIn h hS R hR τ hτ
  obtain ⟨hm0, -, hq1, hqmom, hdiff⟩ := mR_bounds hS hΛ hR hτ
  set m : ℝ := mR I.geom Λ R h τ with hmdef
  have hR0 : 0 < R := by linarith
  have hm : Measurable (h τ) := (slice_contDiff hS hτ).continuous.measurable
  have hh0 : ∀ z, 0 ≤ h τ z := hS.nonneg τ hτ
  have hqm : Measurable (qTr Λ R h τ) := measurable_qTr_slice hm
  have hq0 : ∀ z, 0 ≤ qTr Λ R h τ z := fun z => qTr_nonneg' (R := R) hΛ.le hh0 z
  have hqh : ∀ z, qTr Λ R h τ z ≤ h τ z := qTr_le_self hh0
  have hqle : ∀ z, qTr Λ R h τ z ≤ Λ := fun z => qTr_le_Lam hΛ.le z
  have hhI : IntegrableOn (h τ) I.geom.domain :=
    integrable_dom_of_lintegral hm hh0 (by rw [hS.mass τ hτ]; exact ENNReal.one_ne_top)
  have hqI : IntegrableOn (qTr Λ R h τ) I.geom.domain :=
    integrableOn_of_nonneg_le hqm hq0 hqh (hS.mass τ hτ).le
  have hSup := hCs Λ hΛ _ hqm hq0 hqle hq1 m hm0 hqmom
  have hQint : ∀ x : Pos, Integrable (fun y => rhoOf (qTr Λ R h τ) y • I.K (x - y))
      (volume.restrict I.geom.cell) := fun x => (hSup x).1
  have hbound : Cs * (1 + Λ ^ (10 / 13 : ℝ) * m ^ (3 / 13 : ℝ))
      ≤ Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m) := by
    have hs : m ^ (3 / 13 : ℝ) ≤ 1 + m := rpow_three_thirteenth_le hm0
    have h1 : 1 + Λ ^ (10 / 13 : ℝ) * m ^ (3 / 13 : ℝ) ≤ (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m) := by
      nlinarith [mul_le_mul_of_nonneg_left hs hp]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hCs0
  have hkq : ∀ x : Pos, ‖kconv I (rhoOf (qTr Λ R h τ)) x‖ₑ
      ≤ ENNReal.ofReal (Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m)) := by
    intro x
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hSup x).2.trans hbound)
  have hJm : Measurable (fun x : Pos => ENNReal.ofReal (jTr Λ R h τ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_jTr hm)
  have hjmass : ∫⁻ x in I.geom.cell, ENNReal.ofReal (jTr Λ R h τ x) ≤ ENNReal.ofReal (1 + m) := by
    refine (lintegral_cell_jTr_mass I hΛ.le hR0.le hm hh0).trans ?_
    rw [ENNReal.ofReal_add (zero_le_one : (0 : ℝ) ≤ 1) hm0, ENNReal.ofReal_one]
    exact add_le_add hq1 hqmom
  -- Part A: the field of the truncated density
  have hA : ∫⁻ x in I.geom.cell, ‖kconv I (rhoOf (qTr Λ R h τ)) x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x)
      ≤ ENNReal.ofReal (Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m)) * ENNReal.ofReal (1 + m) := by
    refine (lintegral_mono fun x => mul_le_mul_of_nonneg_right (hkq x) (by positivity)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left hjmass (by positivity)
  -- Part B: the remainder h - q
  set ρ : Pos → ℝ := rhoOf (fun z => h τ z - qTr Λ R h τ z) with hρdef
  have hρm : Measurable ρ := measurable_rhoOf (hm.sub hqm)
  have hd0 : ∀ z, 0 ≤ h τ z - qTr Λ R h τ z := fun z => sub_nonneg.2 (hqh z)
  have hρmass : ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) ≤ ENNReal.ofReal (m / R ^ 10) := by
    have hRp : 0 < R ^ 10 := by positivity
    have hX : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z - qTr Λ R h τ z)
        ≤ (ENNReal.ofReal (R ^ 10))⁻¹ * ENNReal.ofReal m := by
      calc ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z - qTr Λ R h τ z)
          = (ENNReal.ofReal (R ^ 10))⁻¹ * (ENNReal.ofReal (R ^ 10)
              * ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z - qTr Λ R h τ z)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hRp).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (R ^ 10))⁻¹ * ENNReal.ofReal m :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hmR : ENNReal.ofReal (m / R ^ 10) = (ENNReal.ofReal (R ^ 10))⁻¹ * ENNReal.ofReal m := by
      rw [ENNReal.ofReal_div_of_pos hRp, ENNReal.div_eq_inv_mul]
    exact (lintegral_cell_rhoOf_le I.geom (hm.sub hqm) hd0).trans (hX.trans hmR.symm.le)
  have hrpos : (0 : ℝ) < 1 / R ^ 2 := by positivity
  have hr2 : 1 / R ^ 2 ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ R ^ 2 := by nlinarith
    calc 1 / R ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ ≤ 1 / 2 := by norm_num
  have hJb0 : 0 ≤ Λ * R ^ 12 * K0 := mul_nonneg (mul_nonneg hΛ.le (by positivity)) hK0
  have hC : ∀ y : Pos, ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * ENNReal.ofReal (jTr Λ R h τ x)
      ≤ ENNReal.ofReal (Ck * (1 / R ^ 2) * (Λ * R ^ 12 * K0))
        + ENNReal.ofReal (Ck * ((1 / R ^ 2)⁻¹) ^ 2)
          * ∫⁻ x in I.geom.cell, ENNReal.ofReal (jTr Λ R h τ x) :=
    fun y => hCk (1 / R ^ 2) hrpos hr2 _ hJm (Λ * R ^ 12 * K0) hJb0
      (fun x => jTr_bound hΛ.le hR0.le hm hh0 x) y
  have hcoef : Ck * ((1 / R ^ 2)⁻¹) ^ 2 = Ck * R ^ 4 := by
    rw [one_div, inv_inv]; ring
  have hB := partB_bound I hρm (fun x => ENNReal.ofReal (jTr Λ R h τ x)) hJm hC
  rw [hcoef] at hB
  beta_reduce at hB
  have hB' : ∫⁻ x in I.geom.cell, (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ)
        * ENNReal.ofReal (jTr Λ R h τ x)
      ≤ ENNReal.ofReal (m / R ^ 10) * (ENNReal.ofReal (Ck * (1 / R ^ 2) * (Λ * R ^ 12 * K0))
          + ENNReal.ofReal (Ck * R ^ 4) * ENNReal.ofReal (1 + m)) :=
    hB.trans (mul_le_mul hρmass (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hjmass (by positivity))) (by positivity) (by positivity))
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Ck * (1 / R ^ 2) * (Λ * R ^ 12 * K0) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Ck * R ^ 4 := ⟨_, rfl⟩
  rw [← hX, ← hY] at hB'
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (mul_nonneg hCk0 (by positivity)) hJb0
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  -- Field splitting
  have hkJ : Measurable (fun x : Pos =>
      ‖kconv I (rhoOf (qTr Λ R h τ)) x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x)) :=
    ((measurable_kconv' I _ (measurable_rhoOf hqm)).eNorm).mul hJm
  have hsum : ∫⁻ x in I.geom.cell, (‖kconv I (rhoOf (qTr Λ R h τ)) x‖ₑ
        * ENNReal.ofReal (jTr Λ R h τ x)
        + (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ)
          * ENNReal.ofReal (jTr Λ R h τ x))
      = (∫⁻ x in I.geom.cell, ‖kconv I (rhoOf (qTr Λ R h τ)) x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x))
        + (∫⁻ x in I.geom.cell, (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ)
          * ENNReal.ofReal (jTr Λ R h τ x)) :=
    lintegral_add_left hkJ _
  have hT1 : ∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x)
      ≤ (∫⁻ x in I.geom.cell, ‖kconv I (rhoOf (qTr Λ R h τ)) x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x))
        + (∫⁻ x in I.geom.cell, (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ)
          * ENNReal.ofReal (jTr Λ R h τ x)) := by
    rw [← hsum]
    refine lintegral_mono fun x => ?_
    have hs := field_split_pt I hhI hqI hq0 hqh hQint x
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have hT1' := hT1.trans (add_le_add hA hB')
  have hT2 := lint_v8_le I hΛ.le hm0 hm hh0 hq1 hqmom
  -- real arithmetic
  have hmR0 : 0 ≤ m / R ^ 10 := div_nonneg hm0 (by positivity)
  have hm1 : 0 ≤ 1 + m := by linarith
  have hY2 : 0 ≤ Y * (1 + m) := mul_nonneg hY0 hm1
  have hE1a : 0 ≤ Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m) := mul_nonneg hCa hm1
  have e1 : ENNReal.ofReal (Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m)) * ENNReal.ofReal (1 + m)
      = ENNReal.ofReal (Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m) * (1 + m)) :=
    (ENNReal.ofReal_mul hE1a).symm
  have e2 : ENNReal.ofReal (m / R ^ 10) * (ENNReal.ofReal X + ENNReal.ofReal Y * ENNReal.ofReal (1 + m))
      = ENNReal.ofReal (m / R ^ 10 * (X + Y * (1 + m))) := by
    rw [← ENNReal.ofReal_mul hY0, ← ENNReal.ofReal_add hX0 hY2, ← ENNReal.ofReal_mul hmR0]
  rw [e1, e2] at hT1'
  have hRne : R ≠ 0 := hR0.ne'
  have hE2 : m / R ^ 10 * (X + Y * (1 + m)) ≤ Ck * (Λ * K0 + 1) * (1 + m) ^ 2 := by
    have ea : m / R ^ 10 * X = Ck * (Λ * K0) * m := by
      rw [hX]; field_simp
    have eb : m / R ^ 10 * (Y * (1 + m)) ≤ Ck * (1 + m) * m := by
      have hR6 : (1 : ℝ) ≤ R ^ 6 := one_le_pow₀ (by linarith)
      have : m / R ^ 10 * (Y * (1 + m)) = Ck * (1 + m) * m / R ^ 6 := by
        rw [hY]; field_simp
      rw [this]
      exact div_le_self (mul_nonneg (mul_nonneg hCk0 hm1) hm0) hR6
    have hm2 : m ≤ (1 + m) ^ 2 := by nlinarith
    have hm3 : m * (1 + m) ≤ (1 + m) ^ 2 := by nlinarith
    have hCKK : 0 ≤ Ck * (Λ * K0) := mul_nonneg hCk0 (mul_nonneg hΛ.le hK0)
    have ec : Ck * (Λ * K0) * m ≤ Ck * (Λ * K0) * (1 + m) ^ 2 :=
      mul_le_mul_of_nonneg_left hm2 hCKK
    have ed : Ck * (1 + m) * m ≤ Ck * (1 + m) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hm3 hCk0]
    calc m / R ^ 10 * (X + Y * (1 + m)) = m / R ^ 10 * X + m / R ^ 10 * (Y * (1 + m)) := by ring
      _ ≤ Ck * (Λ * K0) * (1 + m) ^ 2 + Ck * (1 + m) ^ 2 := by linarith [ea, eb, ec, ed]
      _ = Ck * (Λ * K0 + 1) * (1 + m) ^ 2 := by ring
  have hm2' : 1 + m ≤ (1 + m) ^ 2 := by nlinarith
  have h110 : 110 * I.σ * (1 + m) ≤ 110 * I.σ * (1 + m) ^ 2 :=
    mul_le_mul_of_nonneg_left hm2' (by have := I.σ_pos; positivity)
  have key : 10 * (Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m) * (1 + m) + m / R ^ 10 * (X + Y * (1 + m)))
      + 110 * I.σ * (1 + m)
      ≤ (10 * (Cs * (1 + Λ ^ (10 / 13 : ℝ)) + Ck * (Λ * K0 + 1)) + 110 * I.σ) * (1 + m) ^ 2 := by
    nlinarith [hE2, h110]
  have hE1n : 0 ≤ Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m) * (1 + m) := mul_nonneg hE1a hm1
  have hE2n : 0 ≤ m / R ^ 10 * (X + Y * (1 + m)) := mul_nonneg hmR0 (add_nonneg hX0 hY2)
  have h110σ : 0 ≤ 110 * I.σ := by have := I.σ_pos; positivity
  have h110n : 0 ≤ 110 * I.σ * (1 + m) := mul_nonneg h110σ hm1
  have h10n : 0 ≤ 10 * (Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m) * (1 + m)
      + m / R ^ 10 * (X + Y * (1 + m))) := by positivity
  unfold mRate
  calc ENNReal.ofReal 10 * (∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x))
        + ENNReal.ofReal (110 * I.σ)
          * (∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z))
      ≤ ENNReal.ofReal 10 * (ENNReal.ofReal (Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m) * (1 + m))
          + ENNReal.ofReal (m / R ^ 10 * (X + Y * (1 + m))))
        + ENNReal.ofReal (110 * I.σ) * ENNReal.ofReal (1 + m) :=
        add_le_add (mul_le_mul_of_nonneg_left hT1' (by positivity))
          (mul_le_mul_of_nonneg_left hT2 (by positivity))
    _ = ENNReal.ofReal (10 * (Cs * (1 + Λ ^ (10 / 13 : ℝ)) * (1 + m) * (1 + m)
          + m / R ^ 10 * (X + Y * (1 + m))) + 110 * I.σ * (1 + m)) := by
        rw [← ENNReal.ofReal_add hE1n hE2n, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10),
          ← ENNReal.ofReal_mul h110σ, ← ENNReal.ofReal_add h10n h110n]
    _ ≤ ENNReal.ofReal ((10 * (Cs * (1 + Λ ^ (10 / 13 : ℝ)) + Ck * (Λ * K0 + 1)) + 110 * I.σ)
          * (1 + m) ^ 2) := ENNReal.ofReal_le_ofReal key

end VPFPChaos.Remark3
