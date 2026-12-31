module

public import VPFPChaos.Tracking.A2.Duality

/-!
# A2: the dual `L^r` estimate for every measurable field (`r > 2`)

The smooth duality estimate `trkA2_duality_smooth_r` is extended from smooth compactly
supported fields to every measurable vector field at a fixed exponent `r > 2`, with the
weak `(1,1)` estimate kept as an explicit hypothesis.  The passage uses approximation of
measurable `L^r` fields by smooth compactly supported fields, a pointwise Hölder bound
for the difference of two convolutions coming from `trkA2_DKQ_Lr_representation`, and
Fatou's lemma for the limiting `L^r` integral.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Pointwise Hölder bound for the difference of two `DK_a *` convolutions of measurable
`L^r` fields, when the conjugate exponent `p` makes the kernel integrable. -/
lemma trkA2_DKQ_diff_bound_Lr {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {p r : ℝ} (hpq : p.HolderConjugate r)
    {Q1 Q2 : Pos → Pos} (hQ1m : Measurable Q1) (hQ2m : Measurable Q2)
    (hQ1r : Integrable (fun z : Pos => ‖Q1 z‖ ^ r) (volume : Measure Pos))
    (hQ2r : Integrable (fun z : Pos => ‖Q2 z‖ ^ r) (volume : Measure Pos)) (y : Pos) :
    ‖trkA2_DKQ φ a Q1 y - trkA2_DKQ φ a Q2 y‖ ≤
      (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ p) ^ (1 / p) *
        (∫ z : Pos, ‖Q1 z - Q2 z‖ ^ r) ^ (1 / r) := by
  have hpq' := Real.holderConjugate_iff.mp hpq
  have hp1 : 1 < p := hpq'.1
  have hr1 : 1 < r := (Real.holderConjugate_iff.mp hpq.symm).1
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have h1 := trkA2_DKQ_Lr_representation hφ ha hpq hQ1m hQ1r y
  have h2 := trkA2_DKQ_Lr_representation hφ ha hpq hQ2m hQ2r y
  have hQ1mem : MemLp Q1 (ENNReal.ofReal r) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hQ1m.aestronglyMeasurable hr0 hQ1r
  have hQ2mem : MemLp Q2 (ENNReal.ofReal r) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hQ2m.aestronglyMeasurable hr0 hQ2r
  have hQdiffm : Measurable (fun z : Pos => Q1 z - Q2 z) := hQ1m.sub hQ2m
  have hQdiffmem : MemLp (fun z : Pos => Q1 z - Q2 z) (ENNReal.ofReal r)
      (volume : Measure Pos) := hQ1mem.sub hQ2mem
  have hQdiffr : Integrable (fun z : Pos => ‖Q1 z - Q2 z‖ ^ r) (volume : Measure Pos) := by
    have h := hQdiffmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0)
      ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hr0.le] using h
  have hdiff_rep := trkA2_DKQ_Lr_representation hφ ha hpq hQdiffm hQdiffr y
  have hEq : trkA2_DKQ φ a Q1 y - trkA2_DKQ φ a Q2 y =
      ∫ z : Pos, trkA2_DKernelCLM φ a (y - z) (Q1 z - Q2 z) := by
    rw [trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Q1) y,
      trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Q2) y]
    rw [← integral_sub h1.1 h2.1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact (map_sub (trkA2_DKernelCLM φ a (y - z)) (Q1 z) (Q2 z)).symm
  rw [hEq]
  have hKcont : Continuous (fun z : Pos => trkA2_DKernelCLM φ a (y - z)) :=
    (trkA2_DKernelCLM_continuous hφ ha).comp (continuous_const.sub continuous_id)
  have hKp : Integrable (fun x : Pos => ‖trkA2_DKernelCLM φ a x‖ ^ p)
      (volume : Measure Pos) :=
    trkA2_DKernelCLM_integrable_pow hφ ha hp1
  have hKp_shift : Integrable (fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z)‖ ^ p)
      (volume : Measure Pos) := hKp.comp_sub_left y
  have hMemK : MemLp (fun z : Pos => trkA2_DKernelCLM φ a (y - z))
      (ENNReal.ofReal p) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hKcont.aestronglyMeasurable hp0 hKp_shift
  have hHT : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) 1 := by
    simpa using Real.HolderConjugate.ennrealOfReal hpq
  have hprod_int : Integrable
      (fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z)‖ * ‖Q1 z - Q2 z‖)
      (volume : Measure Pos) := by
    have hprod_raw : Integrable
        ((fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z)‖) *
          (fun z : Pos => ‖Q1 z - Q2 z‖)) (volume : Measure Pos) := by
      have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) 1 := hHT
      exact hMemK.norm.integrable_mul hQdiffmem.norm
    refine hprod_raw.congr (Filter.Eventually.of_forall fun z => ?_)
    rfl
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hMemK.norm hQdiffmem.norm
  have hholder' : (∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ * ‖Q1 z - Q2 z‖) ≤
      (∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ ^ p) ^ (1 / p) *
        (∫ z : Pos, ‖Q1 z - Q2 z‖ ^ r) ^ (1 / r) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hholder
  calc ‖∫ z : Pos, trkA2_DKernelCLM φ a (y - z) (Q1 z - Q2 z)‖
      ≤ ∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z) (Q1 z - Q2 z)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ * ‖Q1 z - Q2 z‖ := by
        refine integral_mono hdiff_rep.1.norm hprod_int fun z => ?_
        exact (trkA2_DKernelCLM φ a (y - z)).le_opNorm (Q1 z - Q2 z)
    _ ≤ (∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ ^ p) ^ (1 / p) *
          (∫ z : Pos, ‖Q1 z - Q2 z‖ ^ r) ^ (1 / r) := hholder'
    _ = (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ p) ^ (1 / p) *
          (∫ z : Pos, ‖Q1 z - Q2 z‖ ^ r) ^ (1 / r) := by
        rw [integral_sub_left_eq_self (fun x : Pos => ‖trkA2_DKernelCLM φ a x‖ ^ p)
          (volume : Measure Pos) y]

/-- Extension of the dual `L^r` estimate (`r > 2`) from smooth compactly supported fields
to every measurable field, assuming the smooth strong `L^p` bound at the conjugate
exponent `p`. -/
theorem trkA2_duality_measurable_r {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {p r : ℝ} (hp1 : 1 < p) (hr2 : 2 < r)
    (hp_eq : p = r / (r - 1)) {B : ℝ} (hB : 0 < B)
    (hstrong : ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
      trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal B * trkA2_lp p G)
    {Q : Pos → Pos} (hQm : Measurable Q) :
    trkA2_lp r (trkA2_DKQ φ a Q) ≤ ENNReal.ofReal B * trkA2_lp r Q := by
  have hr0 : 0 < r := by linarith
  have hr1ne : r - 1 ≠ 0 := by linarith
  have hr1pos : 0 < r - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate r := by
    rw [Real.holderConjugate_iff]
    constructor
    · linarith
    · rw [hp_eq]
      field_simp [hr1ne, hr0.ne']
      ring
  by_cases hQtop : trkA2_lp r Q = ⊤
  · rw [hQtop]
    have hBne : ENNReal.ofReal B ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hB
    rw [ENNReal.mul_top hBne]
    exact le_top
  · have hlin_ne_top : (∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ r)) ≠ ⊤ := by
      intro htop
      apply hQtop
      unfold trkA2_lp
      rw [htop]
      exact ENNReal.rpow_eq_top_iff.mpr (Or.inr ⟨rfl, by positivity⟩)
    have hQr_int : Integrable (fun z : Pos => ‖Q z‖ ^ r) (volume : Measure Pos) := by
      have hmeas : AEStronglyMeasurable (fun z : Pos => ‖Q z‖ ^ r) (volume : Measure Pos) :=
        (hQm.norm.pow_const r).aestronglyMeasurable
      exact (lintegral_ofReal_ne_top_iff_integrable hmeas
        (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) r)).mp hlin_ne_top
    have hQmem : MemLp Q (ENNReal.ofReal r) (volume : Measure Pos) :=
      trkA2_memLp_of_integrable_rpow hQm.aestronglyMeasurable hr0 hQr_int
    have hr_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hex : ∀ n : ℕ, ∃ g : Pos → Pos, HasCompactSupport g ∧
        ContDiff ℝ (⊤ : ℕ∞) g ∧
        eLpNorm (Q - g) (ENNReal.ofReal r) (volume : Measure Pos) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro n
      exact MemLp.exist_eLpNorm_sub_le (p := ENNReal.ofReal r) ENNReal.ofReal_ne_top
        hr_ge_one hQmem (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    choose gn hgn_cs hgn_cd hgn_close using hex
    have hgn_cd1 : ∀ n : ℕ, ContDiff ℝ 1 (gn n) := fun n => (hgn_cd n).of_le (by simp)
    have hgn_r_int : ∀ n : ℕ, Integrable (fun z : Pos => ‖gn n z‖ ^ r)
        (volume : Measure Pos) := fun n =>
      trkA2_integrable_norm_rpow_of_compact (hgn_cd1 n).continuous (hgn_cs n) hr0
    have hgn_smooth_r : ∀ n : ℕ,
        trkA2_lp r (trkA2_DKQ φ a (gn n)) ≤ ENNReal.ofReal B * trkA2_lp r (gn n) :=
      fun n => trkA2_duality_smooth_r hφ ha hp1 hr2 hp_eq hB.le hstrong
        (hgn_cd1 n) (hgn_cs n)
    have hgn_shift_le : ∀ n : ℕ, trkA2_lp r (gn n) ≤
        trkA2_lp r Q + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro n
      have hgnm : AEStronglyMeasurable (gn n) (volume : Measure Pos) :=
        (hgn_cd1 n).continuous.aestronglyMeasurable
      have hshift := eLpNorm_add_le (μ := (volume : Measure Pos))
        (p := ENNReal.ofReal r) (f := gn n - Q) (g := Q) hr_ge_one
      have hsum : (gn n - Q) + Q = gn n := by
        funext z
        simp
      rw [hsum] at hshift
      have hsub : eLpNorm (gn n - Q) (ENNReal.ofReal r) (volume : Measure Pos) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [eLpNorm_sub_comm]
        exact hgn_close n
      calc trkA2_lp r (gn n)
          = eLpNorm (gn n) (ENNReal.ofReal r) (volume : Measure Pos) :=
            trkA2_lp_eq_eLpNorm_ofReal hr0 hgnm
        _ ≤ eLpNorm (gn n - Q) (ENNReal.ofReal r) (volume : Measure Pos) +
              eLpNorm Q (ENNReal.ofReal r) (volume : Measure Pos) := hshift
        _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) + trkA2_lp r Q := by
            refine add_le_add hsub ?_
            exact (trkA2_lp_eq_eLpNorm_ofReal hr0 hQm.aestronglyMeasurable).symm.le
        _ = trkA2_lp r Q + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := add_comm _ _
    have hTn_le : ∀ n : ℕ, trkA2_lp r (trkA2_DKQ φ a (gn n)) ≤
        ENNReal.ofReal B * (trkA2_lp r Q + ENNReal.ofReal (1 / ((n : ℝ) + 1))) := by
      intro n
      calc trkA2_lp r (trkA2_DKQ φ a (gn n))
          ≤ ENNReal.ofReal B * trkA2_lp r (gn n) := hgn_smooth_r n
        _ ≤ ENNReal.ofReal B * (trkA2_lp r Q + ENNReal.ofReal (1 / ((n : ℝ) + 1))) := by
            gcongr
            exact hgn_shift_le n
    have hQgn_r : ∀ n : ℕ, Integrable (fun z : Pos => ‖Q z - gn n z‖ ^ r)
        (volume : Measure Pos) := by
      intro n
      have hgn_mem : MemLp (gn n) (ENNReal.ofReal r) (volume : Measure Pos) :=
        trkA2_memLp_of_integrable_rpow (hgn_cd1 n).continuous.aestronglyMeasurable hr0
          (hgn_r_int n)
      have hmem : MemLp (fun z : Pos => Q z - gn n z) (ENNReal.ofReal r)
          (volume : Measure Pos) := hQmem.sub hgn_mem
      have h := hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0)
        ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hr0.le] using h
    have hQgn_real : ∀ n : ℕ,
        (∫ z : Pos, ‖Q z - gn n z‖ ^ r) ^ (1 / r) ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have hmeas_diff : AEStronglyMeasurable (fun z : Pos => Q z - gn n z)
          (volume : Measure Pos) :=
        hQm.aestronglyMeasurable.sub (hgn_cd1 n).continuous.aestronglyMeasurable
      have hlp_le : trkA2_lp r (fun z : Pos => Q z - gn n z) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [trkA2_lp_eq_eLpNorm_ofReal hr0 hmeas_diff]
        exact hgn_close n
      rw [trkA2_lp_eq_ofReal_integral_rpow hr0 hmeas_diff (hQgn_r n)] at hlp_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlp_le
    have hpoint_tend : ∀ y : Pos,
        Tendsto (fun n : ℕ => trkA2_DKQ φ a (gn n) y) atTop
          (𝓝 (trkA2_DKQ φ a Q y)) := by
      intro y
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hpre : (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ p) ^ (1 / p) ≥ 0 :=
        Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
      have hupper_tend : Tendsto (fun n : ℕ =>
          (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ p) ^ (1 / p) *
            (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          ((∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ p) ^ (1 / p))
        simpa using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend ?_ ?_
      · intro n
        exact norm_nonneg _
      · intro n
        have hdiff := trkA2_DKQ_diff_bound_Lr hφ ha hpq
          (hgn_cd1 n).continuous.measurable hQm (hgn_r_int n) hQr_int y
        have hEqint : (∫ z : Pos, ‖gn n z - Q z‖ ^ r) =
            ∫ z : Pos, ‖Q z - gn n z‖ ^ r := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [norm_sub_rev]
        rw [hEqint] at hdiff
        calc ‖trkA2_DKQ φ a (gn n) y - trkA2_DKQ φ a Q y‖
            ≤ (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ p) ^ (1 / p) *
                (∫ z : Pos, ‖Q z - gn n z‖ ^ r) ^ (1 / r) := hdiff
          _ ≤ (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ p) ^ (1 / p) *
                (1 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (hQgn_real n) hpre
    let Fn : ℕ → Pos → ℝ≥0∞ := fun n y =>
      ENNReal.ofReal (‖trkA2_DKQ φ a (gn n) y‖ ^ r)
    let FQ : Pos → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (‖trkA2_DKQ φ a Q y‖ ^ r)
    have hFn_meas : ∀ n : ℕ, Measurable (Fn n) := by
      intro n
      have hcont : Continuous (trkA2_DKQ φ a (gn n)) :=
        trkA2_DKQ_continuous hφ ha (hgn_cd1 n) (hgn_cs n)
      have hcont2 : Continuous (fun y : Pos =>
          ENNReal.ofReal (‖trkA2_DKQ φ a (gn n) y‖ ^ r)) :=
        ENNReal.continuous_ofReal.comp (hcont.norm.rpow_const (fun _ => Or.inr hr0.le))
      exact hcont2.measurable
    have hFn_liminf : ∀ y : Pos, liminf (fun n : ℕ => Fn n y) atTop = FQ y := by
      intro y
      refine Filter.Tendsto.liminf_eq ?_
      have hcont : Continuous (fun v : Pos => ENNReal.ofReal (‖v‖ ^ r)) :=
        ENNReal.continuous_ofReal.comp (continuous_norm.rpow_const (fun _ => Or.inr hr0.le))
      exact hcont.continuousAt.tendsto.comp (hpoint_tend y)
    have hfatou := lintegral_liminf_le (μ := (volume : Measure Pos)) (u := atTop)
      (f := fun n y => Fn n y) hFn_meas
    have hfatou' : (∫⁻ y : Pos, FQ y) ≤ liminf (fun n : ℕ => ∫⁻ y : Pos, Fn n y) atTop := by
      have hleft : (∫⁻ y : Pos, FQ y) =
          ∫⁻ y : Pos, liminf (fun n : ℕ => Fn n y) atTop := by
        refine lintegral_congr fun y => ?_
        exact (hFn_liminf y).symm
      rw [hleft]
      exact hfatou
    let U : ℕ → ℝ≥0∞ := fun n =>
      ENNReal.ofReal B * (trkA2_lp r Q + ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    have hInt_le : ∀ n : ℕ, (∫⁻ y : Pos, Fn n y) ≤ (U n) ^ r := by
      intro n
      have h1 : (∫⁻ y : Pos, Fn n y) = (trkA2_lp r (trkA2_DKQ φ a (gn n))) ^ r :=
        (trkA2_lp_rpow_eq_lintegral hr0 (trkA2_DKQ φ a (gn n))).symm
      rw [h1]
      exact ENNReal.rpow_le_rpow (hTn_le n) hr0.le
    have hsmall_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h
    have hsum_tend : Tendsto (fun n : ℕ =>
        trkA2_lp r Q + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (trkA2_lp r Q)) := by
      have h := (tendsto_const_nhds (x := trkA2_lp r Q)).add hsmall_tend
      simpa using h
    have hU_tend : Tendsto U atTop (𝓝 (ENNReal.ofReal B * trkA2_lp r Q)) := by
      have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hsum_tend
        (Or.inr ENNReal.ofReal_ne_top)
      simpa [U] using h
    have hUr_tend : Tendsto (fun n : ℕ => (U n) ^ r) atTop
        (𝓝 ((ENNReal.ofReal B * trkA2_lp r Q) ^ r)) :=
      (ENNReal.continuous_rpow_const (y := r)).tendsto _
        |>.comp hU_tend
    have hliminf_U : liminf (fun n : ℕ => (U n) ^ r) atTop =
        (ENNReal.ofReal B * trkA2_lp r Q) ^ r := hUr_tend.liminf_eq
    have hliminf_le : liminf (fun n : ℕ => ∫⁻ y : Pos, Fn n y) atTop ≤
        (ENNReal.ofReal B * trkA2_lp r Q) ^ r := by
      have h1 : liminf (fun n : ℕ => ∫⁻ y : Pos, Fn n y) atTop ≤
          liminf (fun n : ℕ => (U n) ^ r) atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => hInt_le n)
      rwa [hliminf_U] at h1
    have hL_TQ_le : (∫⁻ y : Pos, FQ y) ≤ (ENNReal.ofReal B * trkA2_lp r Q) ^ r :=
      hfatou'.trans hliminf_le
    have hrpow_le := ENNReal.rpow_le_rpow hL_TQ_le
      (by positivity : (0 : ℝ) ≤ 1 / r)
    have hright_eq : ((ENNReal.ofReal B * trkA2_lp r Q) ^ r) ^ (1 / r) =
        ENNReal.ofReal B * trkA2_lp r Q := by
      rw [show (1 : ℝ) / r = r⁻¹ by rw [one_div]]
      exact ENNReal.rpow_rpow_inv hr0.ne' _
    calc trkA2_lp r (trkA2_DKQ φ a Q)
        = (∫⁻ y : Pos, FQ y) ^ (1 / r) := rfl
      _ ≤ ((ENNReal.ofReal B * trkA2_lp r Q) ^ r) ^ (1 / r) := hrpow_le
      _ = ENNReal.ofReal B * trkA2_lp r Q := hright_eq

/-- All-measurable dual `L^r` estimate (`r > 2`) with the weak `(1,1)` estimate as an
explicit hypothesis, giving the interpolation constant of `trkA2_interp_smooth_p_bound`. -/
theorem trkA2_duality_measurable_r_weak11 {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {p r : ℝ} (hp1 : 1 < p) (hr2 : 2 < r)
    (hp_eq : p = r / (r - 1)) {A₁ : ℝ} (hA₁ : 0 ≤ A₁)
    (hweak : trkA2_WeakType11 (trkA2_DKQ φ a) A₁)
    {Q : Pos → Pos} (hQm : Measurable Q) :
    trkA2_lp r (trkA2_DKQ φ a Q) ≤
      ENNReal.ofReal ((p * (2 * A₁ / (p - 1) +
        4 * (4 * Real.pi) ^ 2 / (2 - p))) ^ (1 / p)) *
        trkA2_lp r Q := by
  have hp2 : p < 2 := by
    rw [hp_eq]
    have hrm1 : 0 < r - 1 := by linarith
    rw [div_lt_iff₀ hrm1]
    linarith
  have hbase_pos : 0 < p * (2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p)) := by
    have hp1' : 0 < p - 1 := by linarith
    have hp2' : 0 < 2 - p := by linarith
    have hpi : (0 : ℝ) < (4 * Real.pi) ^ 2 := by positivity
    have h1 : 0 ≤ 2 * A₁ / (p - 1) := by positivity
    have h2 : 0 < 4 * (4 * Real.pi) ^ 2 / (2 - p) := by positivity
    positivity
  have hB : 0 < (p * (2 * A₁ / (p - 1) +
      4 * (4 * Real.pi) ^ 2 / (2 - p))) ^ (1 / p) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hstrong : ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
      trkA2_lp p (trkA2_DKQ φ a G) ≤
        ENNReal.ofReal ((p * (2 * A₁ / (p - 1) +
          4 * (4 * Real.pi) ^ 2 / (2 - p))) ^ (1 / p)) * trkA2_lp p G :=
    fun G hG hGs => trkA2_interp_smooth_p_bound hφ ha hA₁ hweak hp1 hp2 hG hGs
  exact trkA2_duality_measurable_r hφ ha hp1 hr2 hp_eq hB hstrong hQm

end VPFPChaos.Tracking.A2
