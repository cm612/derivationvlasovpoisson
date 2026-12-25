module

public import ChaosF.Final.Proofs.SgfPh3

/-! # Part B (sgf): the abstract phase theorem `sgf_phase`.

The form bound (Job B2) enters only through the hypothesis `sgp_FormStmt`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal

/-- Form bound (Job B2, to be proved in SgfForm.lean); taken as a hypothesis. -/
def sgp_FormStmt : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (a b : Pos → ℝ) (Ma Mb Sa Sb B₂ : ℝ),
    Measurable a → Measurable b → (∀ y, 0 ≤ a y) → (∀ y, 0 ≤ b y) →
    (∀ y, a y ≤ Ma) → (∀ y, b y ≤ Mb) → Integrable a → Integrable b →
    0 < Ma → 0 ≤ Mb → 0 < Sa → (∫ y, a y) ≤ Sa → (∫ y, b y) ≤ Sb → (∫ y, b y ^ 2) ≤ B₂ →
    Integrable (fun p : Pos × Pos =>
        (a p.1 + b p.1) * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * (a p.2 + b p.2)))
      (volume.prod volume) ∧
    (∫ x, (a x + b x) * (∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * (a y + b y))) ≤
      C₀ * (Sa ^ (4 / 3 : ℝ) * Ma ^ (2 / 3 : ℝ) + Sa * (Mb + Sb) + B₂ + Sb ^ 2)

/-- `W_w(x) = int ||K(x-y)|| w(y) dy`. -/
noncomputable def sgp_W (w : Pos → ℝ) (x : Pos) : ℝ :=
  ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y

lemma sgp_W_meas (w : Pos → ℝ) (hwm : Measurable w) : Measurable (sgp_W w) :=
  sgf_kconv_meas w hwm

lemma sgp_W_nonneg (w : Pos → ℝ) (hw0 : ∀ y, 0 ≤ w y) (x : Pos) : 0 ≤ sgp_W w x :=
  integral_nonneg fun y => mul_nonneg (norm_nonneg _) (hw0 y)

lemma sgp_A_meas (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) : Measurable (sgpA g f) :=
  ((sgpFA_meas g f hf).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable

lemma sgp_B_meas (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) : Measurable (sgpB g f) :=
  ((sgpFB_meas g f hf).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable

lemma sgp_A_nonneg (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (y : Pos) :
    0 ≤ sgpA g f y :=
  integral_nonneg fun v => sgpFA_nonneg g f hfpos (y, v)

lemma sgp_B_nonneg (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (y : Pos) :
    0 ≤ sgpB g f y :=
  integral_nonneg fun v => sgpFB_nonneg g f hfpos (y, v)

/-- `|rho_N - rho_f| <= A + B` a.e. -/
lemma sgp_rho_diff (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfi : Integrable f) (hac : g ≪ sgpNu f)
    (hfy : ∀ y : Pos, Integrable (fun v => f (y, v))) :
    ∀ᵐ y ∂(volume : Measure Pos),
      |((g.map Prod.fst).rnDeriv volume y).toReal - ∫ v, f (y, v)| ≤ sgpA g f y + sgpB g f y := by
  filter_upwards [sgp_rho_identity g f hf hfpos hac hfy, sgp_phi_le g f hf hfpos hfi] with y h1 h2
  rw [← h1]
  have h3 := norm_integral_le_integral_norm (μ := (volume : Measure Pos)) (fun v => sgpPsi g f (y, v))
  simp only [Real.norm_eq_abs] at h3
  exact h3.trans h2

/-- Pointwise bound on the field difference: `||Delta(x)|| <= W_w(x)` where `w = A + B` a.e. -/
lemma sgp_delta_le (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfi : Integrable f) (hac : g ≪ sgpNu f)
    (hfy : ∀ y : Pos, Integrable (fun v => f (y, v))) {M R : ℝ}
    (hρNb : ∀ᵐ y ∂(volume : Measure Pos), ((g.map Prod.fst).rnDeriv volume y).toReal ≤ M)
    (hρfb : ∀ y : Pos, (∫ v, f (y, v)) ≤ R)
    (ww : Pos → ℝ) (hww : ∀ᵐ y ∂(volume : Measure Pos), ww y = sgpA g f y + sgpB g f y)
    (hw0 : ∀ y, 0 ≤ ww y) (hwi : Integrable ww) {Mw : ℝ} (hwM : ∀ y, ww y ≤ Mw) (x : Pos) :
    ‖sgpDelta g f x‖ ≤ sgp_W ww x := by
  have hρf : Integrable (fun y : Pos => ∫ v, f (y, v)) := (sgp_fubini f hfi).1
  have hρf0 : ∀ y : Pos, 0 ≤ ∫ v, f (y, v) := fun y => integral_nonneg fun v => (hfpos (y, v)).le
  have hρN : Integrable (fun y => ((g.map Prod.fst).rnDeriv volume y).toReal) :=
    Measure.integrable_toReal_rnDeriv
  rw [sgp_delta_eq g f (sgp_fst_ac g f hf hac) hρN hρNb hρf hρfb hρf0 x]
  unfold sgp_W
  refine norm_integral_le_of_norm_le (sgf_kint x ww hw0 hwi Mw hwM) ?_
  filter_upwards [sgp_rho_diff g f hf hfpos hfi hac hfy, hww] with y hd hwy
  have hK := norm_nonneg (CoulombCutoff.coulombKernel 1 (x - y))
  have h3 : |((g.map Prod.fst).rnDeriv volume y).toReal - ∫ v, f (y, v)| ≤ ww y := by
    rw [hwy]; exact hd
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [mul_nonneg (sub_nonneg.2 h3) hK]

/-- The main chain: `|int G dg - int G f dz| <= K * int w W_w` for bounded `G`. -/
lemma sgp_chain (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfi : Integrable f) (hac : g ≪ sgpNu f)
    (hfy : ∀ y : Pos, Integrable (fun v => f (y, v))) (ww : Pos → ℝ) (hwm : Measurable ww)
    (hw0 : ∀ y, 0 ≤ ww y) (hwi : Integrable ww)
    (hww : ∀ᵐ y ∂(volume : Measure Pos), ww y = sgpA g f y + sgpB g f y)
    (G : Phase → ℝ) (hGm : Measurable G) {K : ℝ} (hK0 : 0 ≤ K)
    (hGb : ∀ z, |G z| ≤ K * sgp_W ww z.1) {Wb : ℝ} (hWb : ∀ x, sgp_W ww x ≤ Wb) :
    |(∫ z, G z ∂g) - (∫ z, G z * f z)| ≤ K * ∫ y, ww y * sgp_W ww y := by
  have hWm := sgp_W_meas ww hwm
  have hGbd : ∀ z, |G z| ≤ K * Wb := fun z => (hGb z).trans (mul_le_mul_of_nonneg_left (hWb _) hK0)
  have hI2 : Integrable (fun z => G z * f z) volume := by
    refine Integrable.mono' (hfi.const_mul (K * Wb)) (hGm.mul hf).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hfpos z).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hGbd z) (hfpos z).le
  have hSf : Measurable (fun z => (g.rnDeriv (sgpNu f) z).toReal * f z) :=
    ((Measure.measurable_rnDeriv g (sgpNu f)).ennreal_toReal).mul hf
  have hI1 : Integrable (fun z => ((g.rnDeriv (sgpNu f) z).toReal * f z) * G z) volume := by
    refine Integrable.mono' ((sgp_Sf_int g f hf hfpos).mul_const (K * Wb))
      (hSf.mul hGm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hsf : 0 ≤ (g.rnDeriv (sgpNu f) z).toReal * f z :=
      mul_nonneg ENNReal.toReal_nonneg (hfpos z).le
    rw [norm_mul, Real.norm_of_nonneg hsf, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hGbd z) hsf
  have e2 := sgp_int_dg g f hf hfpos hac G
  have e3 : (∫ z, G z ∂g) - (∫ z, G z * f z) = ∫ z, sgpPsi g f z * G z := by
    rw [e2, ← integral_sub hI1 hI2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    unfold sgpPsi sgpS
    ring
  have hSp : Integrable (fun z : Phase => sgpS g f z * f z) ((volume : Measure Pos).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact sgp_Sf_int g f hf hfpos
  have hFA := sgpFA_int g f hf hfpos
  have hFB := sgpFB_int g f hf hfpos hfi
  have hFAB : Integrable (fun z => sgpFA g f z + sgpFB g f z) volume := hFA.add hFB
  have hFABm : Measurable (fun z => sgpFA g f z + sgpFB g f z) :=
    (sgpFA_meas g f hf).add (sgpFB_meas g f hf)
  have hbig : Integrable (fun z => (sgpFA g f z + sgpFB g f z) * (K * sgp_W ww z.1)) volume := by
    refine Integrable.mono' (hFAB.mul_const (K * Wb))
      (hFABm.mul (measurable_const.mul (hWm.comp measurable_fst))).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hp : 0 ≤ sgpFA g f z + sgpFB g f z :=
      add_nonneg (sgpFA_nonneg g f hfpos z) (sgpFB_nonneg g f hfpos z)
    have hw : 0 ≤ sgp_W ww z.1 := sgp_W_nonneg ww hw0 z.1
    rw [Real.norm_of_nonneg (mul_nonneg hp (mul_nonneg hK0 hw))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWb _) hK0) hp
  have e4 : |∫ z, sgpPsi g f z * G z| ≤
      ∫ z, (sgpFA g f z + sgpFB g f z) * (K * sgp_W ww z.1) := by
    have h1 : |∫ z, sgpPsi g f z * G z| ≤ ∫ z, |sgpPsi g f z * G z| := by
      have h := norm_integral_le_integral_norm (μ := (volume : Measure Phase)) (fun z => sgpPsi g f z * G z)
      simp only [Real.norm_eq_abs] at h
      exact h
    refine h1.trans (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hbig
      (ae_of_all _ fun z => ?_))
    dsimp only
    rw [abs_mul]
    exact mul_le_mul (sgp_psi_le g f hfpos z) (hGb z) (abs_nonneg _)
      (add_nonneg (sgpFA_nonneg g f hfpos z) (sgpFB_nonneg g f hfpos z))
  have e5 : ∫ z, (sgpFA g f z + sgpFB g f z) * (K * sgp_W ww z.1) =
      K * ∫ z, (sgpFA g f z + sgpFB g f z) * sgp_W ww z.1 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hF : Integrable (fun z => (sgpFA g f z + sgpFB g f z) * sgp_W ww z.1) volume := by
    refine Integrable.mono' (hFAB.mul_const Wb)
      (hFABm.mul (hWm.comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hp : 0 ≤ sgpFA g f z + sgpFB g f z :=
      add_nonneg (sgpFA_nonneg g f hfpos z) (sgpFB_nonneg g f hfpos z)
    have hw : 0 ≤ sgp_W ww z.1 := sgp_W_nonneg ww hw0 z.1
    rw [Real.norm_of_nonneg (mul_nonneg hp hw)]
    exact mul_le_mul_of_nonneg_left (hWb _) hp
  have e6 : ∫ z, (sgpFA g f z + sgpFB g f z) * sgp_W ww z.1 = ∫ y, ww y * sgp_W ww y := by
    calc ∫ z, (sgpFA g f z + sgpFB g f z) * sgp_W ww z.1
        = ∫ y, ∫ v, (sgpFA g f (y, v) + sgpFB g f (y, v)) * sgp_W ww y :=
          (sgp_fubini _ hF).2.symm
      _ = ∫ y, (sgpA g f y + sgpB g f y) * sgp_W ww y := by
          refine integral_congr_ae ?_
          filter_upwards [hSp.prod_right_ae] with y hy
          have hFAy : Integrable (fun v => sgpFA g f (y, v)) :=
            Integrable.mono' hy ((sgpFA_meas g f hf).comp measurable_prodMk_left).aestronglyMeasurable
              (ae_of_all _ fun v => by
                rw [Real.norm_of_nonneg (sgpFA_nonneg g f hfpos _)]
                exact sgpFA_le g f hfpos _)
          rw [integral_mul_const]
          congr 1
          exact integral_add hFAy
            (sgp_slice_of_bound (sgpFB_meas g f hf) (sgpFB_nonneg g f hfpos) (sgpFB_le g f hfpos) y (hfy y))
      _ = ∫ y, ww y * sgp_W ww y := integral_congr_ae (hww.mono fun y hy => by dsimp only; rw [hy])
  rw [e3]
  calc |∫ z, sgpPsi g f z * G z|
      ≤ ∫ z, (sgpFA g f z + sgpFB g f z) * (K * sgp_W ww z.1) := e4
    _ = K * ∫ z, (sgpFA g f z + sgpFB g f z) * sgp_W ww z.1 := e5
    _ = K * ∫ y, ww y * sgp_W ww y := by rw [e6]

/-- The abstract phase bound (Job B3). The form bound enters through `hForm`. -/
theorem sgf_phase (hForm : sgp_FormStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) (R M D : ℝ),
      Measurable f → (∀ z, 0 < f z) → Integrable f → (∫ z, f z) = 1 →
      (∀ x : Pos, Integrable (fun v => f (x, v))) → (∀ x : Pos, (∫ v, f (x, v)) ≤ R) → 0 ≤ R →
      1 ≤ M → 0 < D →
      klDiv g (volume.withDensity (fun z => ENNReal.ofReal (f z))) ≤ ENNReal.ofReal D →
      (∀ᵐ x ∂(volume : Measure Pos), (g.map Prod.fst).rnDeriv volume x ≤ ENNReal.ofReal M) →
      ∀ (Aφ : Phase → Pos) (K : ℝ), Measurable Aφ → 0 ≤ K → (∀ z, ‖Aφ z‖ ≤ K) →
        Integrable (fun z => inner ℝ (Aφ z) (sgpDelta g f z.1)) g ∧
        Integrable (fun z => inner ℝ (Aφ z) (sgpDelta g f z.1) * f z) volume ∧
        |(∫ z, inner ℝ (Aφ z) (sgpDelta g f z.1) ∂g) -
            (∫ z, inner ℝ (Aφ z) (sgpDelta g f z.1) * f z)| ≤
          C * K * (D ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ) + (1 + R) * (D + D ^ (3 / 2 : ℝ))) := by
  obtain ⟨C₀, hC₀, hH⟩ := hForm
  refine ⟨15 * C₀, by positivity, ?_⟩
  intro g _ f R M D hf hfpos hfi hint hfy hslice hR hM hD hKL hρM Aφ K hAφm hK0 hAφK
  haveI : IsFiniteMeasure (sgpNu f) := isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  have hac : g ≪ sgpNu f :=
    (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL)).1
  have hMpos : 0 < M := by linarith
  have hρNb : ∀ᵐ y ∂(volume : Measure Pos), ((g.map Prod.fst).rnDeriv volume y).toReal ≤ M :=
    hρM.mono fun y hy => ENNReal.toReal_le_of_le_ofReal hMpos.le hy
  have hAi := sgp_A_int g f hf hfpos
  have hAm := sgp_A_meas g f hf
  have hBi := sgp_B_int g f hf hfpos hfi
  have hBm := sgp_B_meas g f hf
  have hB0 := sgp_B_nonneg g f hfpos
  have hBR : ∀ y, sgpB g f y ≤ R := sgp_B_le g f hf hfpos hfy hslice
  have hBS := sgp_B_bound g f hf hfpos hfi hint hD hKL
  have hB2 := sgp_B_sq_int g f hf hfpos hfi hfy hR hslice hD hKL
  have hA6 := sgp_A_bound g f hf hfpos hfi hD hKL
  have haeq : ∀ᵐ y ∂(volume : Measure Pos), min (sgpA g f y) M = sgpA g f y :=
    ((sgp_A_le_rho g f hf hfpos hac).and hρNb).mono fun y h => min_eq_left (h.1.trans h.2)
  obtain ⟨ww, hwwdef⟩ : ∃ ww : Pos → ℝ, ww = fun y => min (sgpA g f y) M + sgpB g f y :=
    ⟨_, rfl⟩
  have hwwy : ∀ y, ww y = min (sgpA g f y) M + sgpB g f y := fun y => by rw [hwwdef]
  have hww : ∀ᵐ y ∂(volume : Measure Pos), ww y = sgpA g f y + sgpB g f y :=
    haeq.mono fun y hy => by rw [hwwy y, hy]
  have hw0 : ∀ y, 0 ≤ ww y := fun y => by
    rw [hwwy y]
    exact add_nonneg (le_min (sgp_A_nonneg g f hfpos y) hMpos.le) (hB0 y)
  have hwM : ∀ y, ww y ≤ M + R := fun y => by
    rw [hwwy y]
    exact add_le_add (min_le_right _ _) (hBR y)
  have hai : Integrable (fun y => min (sgpA g f y) M) :=
    Integrable.mono' hAi (hAm.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (le_min (sgp_A_nonneg g f hfpos y) hMpos.le)]
        exact min_le_left _ _)
  have hA6' : (∫ y, min (sgpA g f y) M) ≤ 6 * D :=
    le_trans (integral_mono hai hAi (fun y => min_le_left _ _)) hA6
  have hwi : Integrable ww := by
    rw [hwwdef]
    exact hai.add hBi
  have hwm : Measurable ww := by
    rw [hwwdef]
    exact (hAm.min measurable_const).add hBm
  have hbound := hH (fun y => min (sgpA g f y) M) (sgpB g f) M R (6 * D) (Real.sqrt (6 * D))
    (6 * R * D) (hAm.min measurable_const) hBm (fun y => le_min (sgp_A_nonneg g f hfpos y) hMpos.le)
    hB0 (fun y => min_le_right _ _) hBR hai hBi hMpos hR (by linarith) hA6' hBS hB2
  have hPb : (∫ x, ww x * sgp_W ww x) ≤
      C₀ * ((6 * D) ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ) + 6 * D * (R + Real.sqrt (6 * D)) +
        6 * R * D + (Real.sqrt (6 * D)) ^ 2) := by
    rw [hwwdef]
    exact hbound.2
  obtain ⟨Wb, hWb⟩ : ∃ Wb : ℝ, ∀ x, sgp_W ww x ≤ Wb :=
    ⟨(M + R) * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) + (1 : ℝ)⁻¹ ^ 2 * ∫ y, ww y,
      fun x => sgf_kern_one (M := M + R) ww hw0 hwM hwi x⟩
  have hΔW := sgp_delta_le g f hf hfpos hfi hac hfy hρNb hslice ww hww hw0 hwi hwM
  have hGm : Measurable (fun z : Phase => inner ℝ (Aφ z) (sgpDelta g f z.1)) :=
    continuous_inner.measurable.comp (hAφm.prodMk ((sgp_delta_meas g f hf).comp measurable_fst))
  have hGb : ∀ z : Phase, |inner ℝ (Aφ z) (sgpDelta g f z.1)| ≤ K * sgp_W ww z.1 := fun z =>
    calc |inner ℝ (Aφ z) (sgpDelta g f z.1)| ≤ ‖Aφ z‖ * ‖sgpDelta g f z.1‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ K * ‖sgpDelta g f z.1‖ := mul_le_mul_of_nonneg_right (hAφK z) (norm_nonneg _)
      _ ≤ K * sgp_W ww z.1 := mul_le_mul_of_nonneg_left (hΔW z.1) hK0
  have hchain := sgp_chain g f hf hfpos hfi hac hfy ww hwm hw0 hwi hww
    (fun z : Phase => inner ℝ (Aφ z) (sgpDelta g f z.1)) hGm hK0 hGb hWb
  have hGg : Integrable (fun z : Phase => inner ℝ (Aφ z) (sgpDelta g f z.1)) g :=
    Integrable.mono' (integrable_const (K * Wb)) hGm.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (hGb z).trans (mul_le_mul_of_nonneg_left (hWb _) hK0))
  have hGf : Integrable (fun z : Phase => inner ℝ (Aφ z) (sgpDelta g f z.1) * f z) volume := by
    refine Integrable.mono' (hfi.const_mul (K * Wb)) (hGm.mul hf).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hfpos z).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((hGb z).trans (mul_le_mul_of_nonneg_left (hWb _) hK0)) (hfpos z).le
  refine ⟨hGg, hGf, ?_⟩
  calc |(∫ z, inner ℝ (Aφ z) (sgpDelta g f z.1) ∂g) -
        (∫ z, inner ℝ (Aφ z) (sgpDelta g f z.1) * f z)|
      ≤ K * ∫ y, ww y * sgp_W ww y := hchain
    _ ≤ K * (C₀ * ((6 * D) ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ) + 6 * D * (R + Real.sqrt (6 * D)) +
          6 * R * D + (Real.sqrt (6 * D)) ^ 2)) := mul_le_mul_of_nonneg_left hPb hK0
    _ ≤ K * (C₀ * (15 * (D ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ) + (1 + R) * (D + D ^ (3 / 2 : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sgp_arith hD hMpos hR) hC₀.le) hK0
    _ = 15 * C₀ * K * (D ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ) + (1 + R) * (D + D ^ (3 / 2 : ℝ))) := by
      ring

end ChaosF.Proofs
