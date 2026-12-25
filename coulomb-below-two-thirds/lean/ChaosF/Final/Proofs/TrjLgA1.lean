module

public import ChaosF.Final.Proofs.TrjWeight
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `trj_large`: kernel bounds for the one-mark law (prefix `lga_`)

The kernel `K_ρ(z,z') = 1{‖x-x'‖ ≤ 3ρ} min(1+|v'|, B)` on the phase space. For the reference law
`μ = markLaw f t` (density `f t z ≤ C e^{-c|v|}`, the `x`-decay dropped) its row and column integrals
are at most `Dm B ρ³` and its row means at most `Db ρ³`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

/-- The kernel of the large-scale pair count. -/
noncomputable def lgaK (ρ B : ℝ) (z z' : Phase) : ℝ :=
  if ‖z.1 - z'.1‖ ≤ 3 * ρ then min (1 + ‖z'.2‖) B else 0

/-- Volume of the unit ball of `Pos`, as a real number. -/
noncomputable def lgaV : ℝ := (volume (Metric.closedBall (0 : Pos) 1)).toReal

/-- `∫ e^{-c|v|} dv` on `Pos`. -/
noncomputable def lgaI0 (c : ℝ) : ℝ := ∫ v : Pos, Real.exp (-c * ‖v‖)

/-- `∫ (1+|v|) e^{-c|v|} dv` on `Pos`. -/
noncomputable def lgaI1 (c : ℝ) : ℝ := ∫ v : Pos, (1 + ‖v‖) * Real.exp (-c * ‖v‖)

/-- Constant of the row and column bounds: `M = lgaDm · B · ρ³`. -/
noncomputable def lgaDm (Cf cf : ℝ) : ℝ := 27 * lgaV * Cf * lgaI0 cf

/-- Constant of the row-mean bound: `β = lgaDb · ρ³`. -/
noncomputable def lgaDb (Cf cf : ℝ) : ℝ := 27 * lgaV * Cf * lgaI1 cf

lemma lga_Vb : volume (Metric.closedBall (0 : Pos) 1) = ENNReal.ofReal lgaV :=
  (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm

lemma lga_V_nonneg : 0 ≤ lgaV := ENNReal.toReal_nonneg

lemma lga_I0_nonneg (c : ℝ) : 0 ≤ lgaI0 c :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma lga_I1_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ lgaI1 c :=
  integral_nonneg fun v => mul_nonneg (by positivity) (Real.exp_pos _).le

lemma lga_ball_vol (y : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall y r) = ENNReal.ofReal (r ^ 3) * volume (Metric.closedBall (0 : Pos) 1) := by
  rw [Measure.addHaar_closedBall' (μ := volume) y hr, finrank_euclideanSpace_fin]

/-- Integral of an indicator of a ball in the position times a function of the velocity. -/
lemma lga_ball_lint (y : Pos) {r : ℝ} (h : Pos → ℝ≥0∞) (hh : AEMeasurable h volume) :
    ∫⁻ z : Phase, (Metric.closedBall y r).indicator 1 z.1 * h z.2 =
      volume (Metric.closedBall y r) * ∫⁻ v : Pos, h v := by
  rw [Measure.volume_eq_prod, lintegral_prod_mul]
  · rw [lintegral_indicator_one measurableSet_closedBall]
  · exact ((measurable_const.indicator measurableSet_closedBall)).aemeasurable
  · exact hh

/-- The density bound of `BaseData`, with the `x`-decay dropped. -/
lemma lga_dens {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z ≤ Cf * Real.exp (-cf * ‖z.2‖) := by
  have h0 := hf.density_derivatives t ht z 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive t ht z).le] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ hf.C_pos.le)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hf.c_pos.le (norm_nonneg z.1), norm_nonneg z.2]

/-- Measurability of the density at a padded time. -/
lemma lga_meas {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Measurable (f t) := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hcont : ∀ z : Phase, ContinuousAt (fun z : Phase => f t z) z := by
    intro z
    have h1 : ContinuousAt (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
      hf.smooth.continuousOn.continuousAt (hopen.mem_nhds ⟨ht, mem_univ _⟩)
    exact h1.comp (f := fun z : Phase => (t, z)) (continuousAt_const.prodMk continuousAt_id)
  exact (continuous_iff_continuousAt.2 hcont).measurable

lemma lga_markLaw_eq (f : ℝ → Phase → ℝ) (t : ℝ) :
    RepulsiveChaos.markLaw f t = volume.withDensity (fun z => ENNReal.ofReal (f t z)) := rfl

/-- Row and column integrals against a density, in lintegral form. -/
lemma lga_int_abs_le {f : Phase → ℝ} (hfm : Measurable f) (hf0 : ∀ z, 0 ≤ f z) {g : Phase → ℝ}
    (hgm : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal |g z| ≤ ENNReal.ofReal M) :
    ∫ z, |g z| ∂(volume.withDensity fun z => ENNReal.ofReal (f z)) ≤ M := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => abs_nonneg _)
    hgm.abs.aestronglyMeasurable]
  rw [lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal hgm.abs.ennreal_ofReal]
  exact ENNReal.toReal_le_of_le_ofReal hM h

lemma lga_K_meas (ρ B : ℝ) : Measurable (Function.uncurry (lgaK ρ B)) := by
  show Measurable fun p : Phase × Phase => lgaK ρ B p.1 p.2
  unfold lgaK
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (by fun_prop) measurable_const
  · fun_prop

lemma lga_abs_le (ρ B : ℝ) (hB : 0 < B) (z z' : Phase) :
    |lgaK ρ B z z'| ≤ B ∧ |lgaK ρ B z z'| ≤ 1 + ‖z'.2‖ := by
  unfold lgaK
  by_cases h : ‖z.1 - z'.1‖ ≤ 3 * ρ
  · simp only [h, ite_true]
    have h0 : 0 ≤ min (1 + ‖z'.2‖) B := le_min (by positivity) hB.le
    rw [abs_of_nonneg h0]
    exact ⟨min_le_right _ _, min_le_left _ _⟩
  · rw [if_neg h, abs_zero]; exact ⟨hB.le, by positivity⟩


lemma lga_meas_r (ρ B : ℝ) (z : Phase) : Measurable fun z' : Phase => lgaK ρ B z z' := by
  unfold lgaK
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

lemma lga_meas_c (ρ B : ℝ) (z' : Phase) : Measurable fun z : Phase => lgaK ρ B z z' := by
  unfold lgaK
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const

/-- Pointwise bound for the row integrals (integration over the second variable). -/
lemma lga_pt_row {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ρ B : ℝ) (hB : 0 < B) (φ : Pos → ℝ) (hφ0 : ∀ v, 0 ≤ φ v)
    (hφ : ∀ v : Pos, min (1 + ‖v‖) B ≤ φ v) (z z' : Phase) :
    ENNReal.ofReal (f t z') * ENNReal.ofReal |lgaK ρ B z z'| ≤
      (Metric.closedBall z.1 (3 * ρ)).indicator 1 z'.1 *
        ENNReal.ofReal (Cf * (φ z'.2 * Real.exp (-cf * ‖z'.2‖))) := by
  by_cases h : ‖z.1 - z'.1‖ ≤ 3 * ρ
  · have hmem : z'.1 ∈ Metric.closedBall z.1 (3 * ρ) := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact h
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul, ← ENNReal.ofReal_mul (hf.positive t ht z').le]
    apply ENNReal.ofReal_le_ofReal
    have hK : |lgaK ρ B z z'| ≤ φ z'.2 := by
      unfold lgaK
      rw [if_pos h]
      have h0 : 0 ≤ min (1 + ‖z'.2‖) B := le_min (by positivity) hB.le
      rw [abs_of_nonneg h0]
      exact hφ z'.2
    have hd := lga_dens hf ht z'
    calc f t z' * |lgaK ρ B z z'|
        ≤ (Cf * Real.exp (-cf * ‖z'.2‖)) * φ z'.2 :=
          mul_le_mul hd hK (abs_nonneg _) (mul_nonneg hf.C_pos.le (Real.exp_pos _).le)
      _ = Cf * (φ z'.2 * Real.exp (-cf * ‖z'.2‖)) := by ring
  · have hK : lgaK ρ B z z' = 0 := by unfold lgaK; rw [if_neg h]
    have hz : z'.1 ∉ Metric.closedBall z.1 (3 * ρ) := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact h
    rw [hK, abs_zero, ENNReal.ofReal_zero, mul_zero]
    exact zero_le

/-- Pointwise bound for the column integrals (integration over the first variable, weight `B`). -/
lemma lga_pt_col {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ρ B : ℝ) (hB : 0 < B) (z z' : Phase) :
    ENNReal.ofReal (f t z) * ENNReal.ofReal |lgaK ρ B z z'| ≤
      (Metric.closedBall z'.1 (3 * ρ)).indicator 1 z.1 *
        ENNReal.ofReal (Cf * (B * Real.exp (-cf * ‖z.2‖))) := by
  by_cases h : ‖z.1 - z'.1‖ ≤ 3 * ρ
  · have hmem : z.1 ∈ Metric.closedBall z'.1 (3 * ρ) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact h
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul, ← ENNReal.ofReal_mul (hf.positive t ht z).le]
    apply ENNReal.ofReal_le_ofReal
    have hK : |lgaK ρ B z z'| ≤ B := (lga_abs_le ρ B hB z z').1
    have hd := lga_dens hf ht z
    calc f t z * |lgaK ρ B z z'|
        ≤ (Cf * Real.exp (-cf * ‖z.2‖)) * B :=
          mul_le_mul hd hK (abs_nonneg _) (mul_nonneg hf.C_pos.le (Real.exp_pos _).le)
      _ = Cf * (B * Real.exp (-cf * ‖z.2‖)) := by ring
  · have hK : lgaK ρ B z z' = 0 := by unfold lgaK; rw [if_neg h]
    rw [hK, abs_zero, ENNReal.ofReal_zero, mul_zero]
    exact zero_le

/-- The mass of a ball times a velocity weight. -/
lemma lga_mass (y : Pos) {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℝ) (hk : 0 ≤ k) (g : Pos → ℝ)
    (hg0 : ∀ v, 0 ≤ g v) (hgi : Integrable g) :
    ∫⁻ z : Phase, (Metric.closedBall y (3 * ρ)).indicator 1 z.1 * ENNReal.ofReal (k * g z.2) =
      ENNReal.ofReal ((3 * ρ) ^ 3 * lgaV * (k * ∫ v : Pos, g v)) := by
  have hint : Integrable (fun v => k * g v) := hgi.const_mul k
  have hnn : 0 ≤ᵐ[volume] (fun v => k * g v) := ae_of_all _ fun v => mul_nonneg hk (hg0 v)
  have hm : AEMeasurable (fun v => ENNReal.ofReal (k * g v)) volume :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine (lga_ball_lint y (fun v => ENNReal.ofReal (k * g v)) hm).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    lga_ball_vol y (by linarith : (0 : ℝ) ≤ 3 * ρ), lga_Vb,
    ← ENNReal.ofReal_mul (p := (3 * ρ) ^ 3) (pow_nonneg (by linarith) 3),
    ← ENNReal.ofReal_mul (p := (3 * ρ) ^ 3 * lgaV) (mul_nonneg (pow_nonneg (by linarith) 3) lga_V_nonneg)]

/-- Row, column and row-mean bounds of the kernel `lgaK` against the one-mark law. -/
theorem lga_kernel {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B) :
    (∀ z : Phase, ∫ z', |lgaK ρ B z z'| ∂(RepulsiveChaos.markLaw f t) ≤ lgaDm Cf cf * B * ρ ^ 3) ∧
    (∀ z' : Phase, ∫ z, |lgaK ρ B z z'| ∂(RepulsiveChaos.markLaw f t) ≤ lgaDm Cf cf * B * ρ ^ 3) ∧
    (∀ z : Phase, |∫ z', lgaK ρ B z z' ∂(RepulsiveChaos.markLaw f t)| ≤ lgaDb Cf cf * ρ ^ 3) := by
  have hc : 0 < cf := hf.c_pos
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hI0 : Integrable (fun v : Pos => Real.exp (-cf * ‖v‖)) volume :=
    ChaosF.BarrierProofs.pb_exp_integrable hc
  have hI1 : Integrable (fun v : Pos => (1 + ‖v‖) * Real.exp (-cf * ‖v‖)) volume :=
    tw_vel_integrable cf hc
  have hfm : Measurable (f t) := lga_meas hf ht
  have hf0 : ∀ z, 0 ≤ f t z := fun z => (hf.positive t ht z).le
  have hDm : 0 ≤ lgaDm Cf cf := by
    unfold lgaDm; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) lga_V_nonneg) hCf)
      (lga_I0_nonneg cf)
  have hDb : 0 ≤ lgaDb Cf cf := by
    unfold lgaDb; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) lga_V_nonneg) hCf)
      (lga_I1_nonneg hc)
  have hρ3 : 0 ≤ ρ ^ 3 := pow_nonneg hρ.le 3
  have hM0 : 0 ≤ lgaDm Cf cf * B * ρ ^ 3 := mul_nonneg (mul_nonneg hDm hB.le) hρ3
  have hβ0 : 0 ≤ lgaDb Cf cf * ρ ^ 3 := mul_nonneg hDb hρ3
  have hg0B : ∀ v : Pos, 0 ≤ B * Real.exp (-cf * ‖v‖) := fun v => mul_nonneg hB.le (Real.exp_pos _).le
  have hg0I : ∀ v : Pos, 0 ≤ (1 + ‖v‖) * Real.exp (-cf * ‖v‖) := fun v =>
    mul_nonneg (by positivity) (Real.exp_pos _).le
  refine ⟨fun z => ?_, fun z' => ?_, fun z => ?_⟩
  · rw [lga_markLaw_eq]
    refine lga_int_abs_le (f := f t) hfm hf0 (g := fun z' => lgaK ρ B z z') ?_ hM0 ?_
    · exact lga_meas_r ρ B z
    · calc ∫⁻ z', ENNReal.ofReal (f t z') * ENNReal.ofReal |lgaK ρ B z z'|
          ≤ ∫⁻ z', (Metric.closedBall z.1 (3 * ρ)).indicator 1 z'.1 *
              ENNReal.ofReal (Cf * (B * Real.exp (-cf * ‖z'.2‖))) :=
            lintegral_mono fun z' => by
              have h := lga_pt_row hf ht ρ B hB (fun _ => B) (fun _ => hB.le)
                (fun v => min_le_right _ _) z z'
              exact h
        _ = ENNReal.ofReal (lgaDm Cf cf * B * ρ ^ 3) := by
            refine (lga_mass z.1 hρ.le Cf hCf (fun v => B * Real.exp (-cf * ‖v‖)) hg0B
              (hI0.const_mul B)).trans ?_
            congr 1
            simp only [integral_const_mul]
            unfold lgaDm lgaI0
            ring
  · rw [lga_markLaw_eq]
    refine lga_int_abs_le (f := f t) hfm hf0 (g := fun z => lgaK ρ B z z') ?_ hM0 ?_
    · exact lga_meas_c ρ B z'
    · calc ∫⁻ z, ENNReal.ofReal (f t z) * ENNReal.ofReal |lgaK ρ B z z'|
          ≤ ∫⁻ z, (Metric.closedBall z'.1 (3 * ρ)).indicator 1 z.1 *
              ENNReal.ofReal (Cf * (B * Real.exp (-cf * ‖z.2‖))) :=
            lintegral_mono fun z => by
              have h := lga_pt_col hf ht ρ B hB z z'
              exact h
        _ = ENNReal.ofReal (lgaDm Cf cf * B * ρ ^ 3) := by
            refine (lga_mass z'.1 hρ.le Cf hCf (fun v => B * Real.exp (-cf * ‖v‖)) hg0B
              (hI0.const_mul B)).trans ?_
            congr 1
            simp only [integral_const_mul]
            unfold lgaDm lgaI0
            ring
  · rw [lga_markLaw_eq]
    refine (abs_integral_le_integral_abs).trans ?_
    refine lga_int_abs_le (f := f t) hfm hf0 (g := fun z' => lgaK ρ B z z') ?_ hβ0 ?_
    · exact lga_meas_r ρ B z
    · calc ∫⁻ z', ENNReal.ofReal (f t z') * ENNReal.ofReal |lgaK ρ B z z'|
          ≤ ∫⁻ z', (Metric.closedBall z.1 (3 * ρ)).indicator 1 z'.1 *
              ENNReal.ofReal (Cf * ((1 + ‖z'.2‖) * Real.exp (-cf * ‖z'.2‖))) :=
            lintegral_mono fun z' => lga_pt_row hf ht ρ B hB (fun v => 1 + ‖v‖)
              (fun v => by positivity) (fun v => min_le_left _ _) z z'
        _ = ENNReal.ofReal (lgaDb Cf cf * ρ ^ 3) := by
            refine (lga_mass z.1 hρ.le Cf hCf (fun v => (1 + ‖v‖) * Real.exp (-cf * ‖v‖)) hg0I
              hI1).trans ?_
            congr 1
            unfold lgaDb lgaI1
            ring

lemma lga_Dm_nonneg {Cf cf : ℝ} (hCf : 0 ≤ Cf) : 0 ≤ lgaDm Cf cf := by
  unfold lgaDm
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) lga_V_nonneg) hCf) (lga_I0_nonneg cf)

lemma lga_Db_nonneg {Cf cf : ℝ} (hCf : 0 ≤ Cf) (hc : 0 < cf) : 0 ≤ lgaDb Cf cf := by
  unfold lgaDb
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) lga_V_nonneg) hCf) (lga_I1_nonneg hc)

end ChaosF.Proofs
