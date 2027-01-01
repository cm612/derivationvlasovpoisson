module

public import VPFPChaos.Hierarchy.Energy
public import VPFPChaos.Tracking.Interface.H1

/-!
# H1: general-exponent auxiliary bounds

General-`q` versions of the mollification, flux and `F_δ` bounds used in the weighted
energy inequality `trkH1All` (`q ≥ 3`), including joint measurability of the time-sliced
`F_δ` when the killing rate depends on time.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1

open VPFPChaos.Hierarchy

/-- `x ≤ 1 + x^q` for `x ≥ 0` and `q ≥ 1`. -/
theorem trkH1_le_one_add_pow (q : ℕ) (hq : 1 ≤ q) (x : ℝ) (hx : 0 ≤ x) :
    x ≤ 1 + x ^ q := by
  by_cases h1 : x ≤ 1
  · have : (0 : ℝ) ≤ x ^ q := pow_nonneg hx q
    linarith
  · push Not at h1
    have hx' : x ≤ x ^ q := le_self_pow₀ h1.le (by omega)
    have : (0 : ℝ) ≤ x ^ q := pow_nonneg hx q
    linarith

/-- Real exponent `q` of a natural number coincides with the natural power. -/
theorem trkH1_rpow_q (q : ℕ) (x : ℝ) : x ^ (q : ℝ) = x ^ q := by
  rw [Real.rpow_natCast]

/-- Real exponent `q - 1` of a natural number coincides with the natural power `q - 1`. -/
theorem trkH1_rpow_qm1 {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    x ^ ((q : ℝ) - 1) = x ^ (q - 1) := by
  have h : (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hq]; push_cast; ring
  rw [h, Real.rpow_natCast]

/-- An `L^q` bound (as lintegral) gives integrability of `‖f‖^q` and the real bound. -/
theorem trkH1_integrable_pow_of_lint {k : ℕ} {f : (Fin k → Phase) → Pos} {q : ℕ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal C) :
    Integrable (fun y => ‖f y‖ ^ q) volume ∧ ∫ y, ‖f y‖ ^ q ≤ C := by
  have hm : Measurable fun y => ‖f y‖ ^ q := hf.norm.pow_const q
  have hnn : ∀ y, 0 ≤ ‖f y‖ ^ q := fun y => by positivity
  have hl : ∀ y, ENNReal.ofReal (‖f y‖ ^ q) = (‖f y‖₊ : ℝ≥0∞) ^ (q : ℝ) := by
    intro y
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast]
    congr 1
    rw [ofReal_norm]; rfl
  have heq : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ q) = ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (q : ℝ) :=
    lintegral_congr fun y => hl y
  have hlt : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ q) < ⊤ :=
    lt_of_le_of_lt (heq ▸ h) ENNReal.ofReal_lt_top
  have hint : Integrable (fun y => ‖f y‖ ^ q) volume :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).2 hlt⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC (heq ▸ h)

/-- Uniform bound on a mollified `L^q` function (no translation invariance needed). -/
theorem trkH1_exists_norm_mollConv_le {k : ℕ} {q : ℕ} (hq : 1 ≤ q) (δ : ℝ) (hδ : 0 < δ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ (f : (Fin k → Phase) → Pos), Measurable f →
      (∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal C) →
      ∀ z, ‖mollConv (mollifier (E := Fin k → Phase) δ hδ) f z‖ ≤ K := by
  obtain ⟨Mφ, hMφ⟩ : ∃ Mφ : ℝ, ∀ x, mollifier (E := Fin k → Phase) δ hδ x ≤ Mφ := by
    obtain ⟨C0, hC0⟩ := (((mollifier_contDiff (E := Fin k → Phase) 0 δ hδ).continuous).bounded_above_of_compact_support
      (mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ))
    exact ⟨C0, fun x => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hC0 x : ‖mollifier (E := Fin k → Phase) δ hδ x‖ ≤ C0))⟩
  have hφ0 := mollifier_nonneg (E := Fin k → Phase) δ hδ
  have hφc : Continuous (mollifier (E := Fin k → Phase) δ hδ) :=
    (mollifier_contDiff (E := Fin k → Phase) 0 δ hδ).continuous
  have hMφ0 : 0 ≤ Mφ := (hφ0 0).trans (hMφ 0)
  set Cb := (volume (Metric.closedBall (0 : Fin k → Phase) δ)).toReal with hCb
  refine ⟨Mφ * Cb + Mφ * C, fun f hf h z => ?_⟩
  obtain ⟨hint, hJC⟩ := trkH1_integrable_pow_of_lint hf hC h
  have hψcs : HasCompactSupport (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y)) :=
    (mollifier_hasCompactSupport (E := Fin k → Phase) δ hδ).comp_homeomorph (Homeomorph.subLeft z)
  have hψi : Integrable (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y)) :=
    (hφc.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport hψcs
  have hψle : ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) ≤ Mφ * Cb := by
    have hind : ∀ y, mollifier (E := Fin k → Phase) δ hδ (z - y)
        ≤ Mφ * (Metric.closedBall z δ).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ Metric.closedBall z δ
      · rw [Set.indicator_of_mem hy, mul_one]; exact hMφ _
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hfar : δ ≤ ‖z - y‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hy
          rw [norm_sub_rev]; push Not at hy; exact hy.le
        rw [mollifier_eq_zero δ hδ hfar]
    have hib : Integrable (fun y => Mφ * (Metric.closedBall z δ).indicator (fun _ => (1 : ℝ)) y) :=
      ((integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := z) (r := δ)).ne).integrable_indicator
        Metric.isClosed_closedBall.measurableSet).const_mul Mφ
    calc ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y)
        ≤ ∫ y, Mφ * (Metric.closedBall z δ).indicator (fun _ => (1 : ℝ)) y := integral_mono hψi hib hind
      _ = Mφ * Cb := by
        rw [integral_const_mul, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
          smul_eq_mul, mul_one, measureReal_def, Measure.addHaar_closedBall_center]
  have hprod : Integrable (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ q) volume := by
    refine Integrable.bdd_mul (c := Mφ) hint (hφc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 _)]; exact hMφ _
  have hsplit : (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) * (1 + ‖f y‖ ^ q))
      = fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) + mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ q := by
    funext y; ring
  have hRHS : Integrable (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) * (1 + ‖f y‖ ^ q)) := by
    rw [hsplit]; exact hψi.add hprod
  have hbd : ∀ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖
      ≤ mollifier (E := Fin k → Phase) δ hδ (z - y) * (1 + ‖f y‖ ^ q) :=
    fun y => mul_le_mul_of_nonneg_left (trkH1_le_one_add_pow q hq _ (norm_nonneg _)) (hφ0 _)
  have hLint : Integrable (fun y => mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖) volume := by
    refine hRHS.mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((hφc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.norm.aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (mul_nonneg (hφ0 _) (norm_nonneg _))]; exact hbd y
  have hpow : ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ q ≤ Mφ * C := by
    have h1 : ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ q
        ≤ ∫ y, Mφ * ‖f y‖ ^ q := by
      refine integral_mono hprod (hint.const_mul Mφ) fun y => ?_
      exact mul_le_mul_of_nonneg_right (hMφ _) (by positivity)
    rw [integral_const_mul] at h1
    have := mul_le_mul_of_nonneg_left hJC hMφ0
    linarith
  calc ‖mollConv (mollifier (E := Fin k → Phase) δ hδ) f z‖
      ≤ ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ := norm_mollConv_le hφ0 f z
    _ ≤ ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * (1 + ‖f y‖ ^ q) :=
        integral_mono hLint hRHS hbd
    _ = (∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y)) + ∫ y, mollifier (E := Fin k → Phase) δ hδ (z - y) * ‖f y‖ ^ q := by
        rw [hsplit, integral_add hψi hprod]
    _ ≤ Mφ * Cb + Mφ * C := add_le_add hψle hpow

/-- An extended-real inequality `x ≤ 1 + x^q` for `q ≥ 1`. -/
theorem trkH1_enorm_le_one_add_pow {q : ℕ} (hq : 1 ≤ q) (x : ℝ≥0) :
    ((x : ℝ≥0∞)) ≤ 1 + (x : ℝ≥0∞) ^ (q : ℝ) := by
  rcases le_total x 1 with h | h
  · exact le_add_right ((by exact_mod_cast h : (x : ℝ≥0∞) ≤ 1))
  · have h1 : (x : ℝ≥0∞) ≤ (x : ℝ≥0∞) ^ (q : ℝ) := by
      rw [ENNReal.rpow_natCast]
      exact le_self_pow₀ (by exact_mod_cast h) (by omega)
    exact le_add_of_le_right h1

/-- The flux term of `F_δ` for one slice is bounded uniformly in the centre `z`, for `q ≥ 1`. -/
theorem trkH1_norm_flux_integral_le {k : ℕ} {q : ℕ} (hq : 1 ≤ q) (δ : ℝ) (hδ : 0 < δ)
    {K1 CL : ℝ}
    (hK1 : ∀ w : Fin k → Phase, ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w‖ ≤ K1)
    (hK1' : 0 ≤ K1) (hL : ∀ i : Fin k, ‖linV i‖ ≤ CL) (hCL0 : 0 ≤ CL)
    (z : Fin k → Phase) (i : Fin k) {J : (Fin k → Phase) → Pos} {CJ : ℝ} (hCJ0 : 0 ≤ CJ)
    (hJ : ∫⁻ y, (‖J y‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal CJ) :
    ‖∫ y, inner ℝ (J y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖
      ≤ (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ) := by
  have hKC : 0 ≤ K1 * CL := mul_nonneg hK1' hCL0
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpt : ∀ y : Fin k → Phase,
      ENNReal.ofReal ‖inner ℝ (J y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖
        ≤ (closedBall z δ).indicator
            (fun y => ENNReal.ofReal (K1 * CL) * (1 + (‖J y‖₊ : ℝ≥0∞) ^ (q : ℝ))) y := by
    intro y
    by_cases hy : y ∈ closedBall z δ
    · rw [Set.indicator_of_mem hy]
      have hfl : ‖inner ℝ (J y)
          (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖
          ≤ (K1 * CL) * ‖J y‖ := by
        rw [inner_grad_shift_eq (mollifier_contDiff (E := Fin k → Phase) 1 δ hδ) z y i (J y),
          norm_neg]
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y))
          (linV i (J y))
        have h2 : ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)‖ ≤ K1 := hK1 _
        have h3 : ‖linV i (J y)‖ ≤ CL * ‖J y‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hL i) le_rfl (norm_nonneg _) hCL0)
        calc ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (linV i (J y))‖
            ≤ ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)‖ * ‖linV i (J y)‖ := h1
          _ ≤ K1 * (CL * ‖J y‖) := mul_le_mul h2 h3 (norm_nonneg _) hK1'
          _ = (K1 * CL) * ‖J y‖ := by ring
      calc ENNReal.ofReal ‖inner ℝ (J y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖
          ≤ ENNReal.ofReal ((K1 * CL) * ‖J y‖) := ENNReal.ofReal_le_ofReal hfl
        _ = ENNReal.ofReal (K1 * CL) * ENNReal.ofReal ‖J y‖ := ENNReal.ofReal_mul hKC
        _ ≤ ENNReal.ofReal (K1 * CL) * (1 + (‖J y‖₊ : ℝ≥0∞) ^ (q : ℝ)) := by
          gcongr
          rw [ofReal_norm]
          exact trkH1_enorm_le_one_add_pow hq _
    · rw [Set.indicator_of_notMem hy]
      have hfar : δ < ‖z - y‖ := by
        have h' : ¬ (dist y z ≤ δ) := fun h => hy (mem_closedBall.mpr h)
        rw [dist_eq_norm] at h'
        rw [norm_sub_rev]
        exact not_le.mp h'
      rw [inner_grad_shift_eq (mollifier_contDiff (E := Fin k → Phase) 1 δ hδ) z y i (J y),
        fderiv_mollifier_eq_zero_of_far δ hδ hfar]
      simp
  have hVr : volume (closedBall z δ) = ENNReal.ofReal (volume (closedBall (0 : Fin k → Phase) δ)).toReal := by
    rw [Measure.addHaar_closedBall_center, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have hint := norm_integral_le_lintegral_norm (μ := volume)
    (fun y => inner ℝ (J y)
      (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2))
  refine hint.trans ?_
  have hlin := lintegral_mono (μ := (volume : Measure (Fin k → Phase))) hpt
  rw [lintegral_indicator measurableSet_closedBall] at hlin
  have hbound : ∫⁻ y in closedBall z δ,
      ENNReal.ofReal (K1 * CL) * (1 + (‖J y‖₊ : ℝ≥0∞) ^ (q : ℝ))
        ≤ ENNReal.ofReal (K1 * CL) * (volume (closedBall z δ) + ENNReal.ofReal CJ) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, one_mul]
    gcongr
    exact (setLIntegral_le_lintegral _ _).trans hJ
  have hfin : ENNReal.ofReal (K1 * CL) * (volume (closedBall z δ) + ENNReal.ofReal CJ)
      = ENNReal.ofReal ((K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ)) := by
    rw [hVr, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hCJ0, ← ENNReal.ofReal_mul hKC]
  have hne : ENNReal.ofReal (K1 * CL) * (volume (closedBall z δ) + ENNReal.ofReal CJ) ≠ ⊤ := by
    rw [hfin]; exact ENNReal.ofReal_ne_top
  calc (∫⁻ y, ENNReal.ofReal ‖inner ℝ (J y)
          (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖).toReal
      ≤ (ENNReal.ofReal (K1 * CL) * (volume (closedBall z δ) + ENNReal.ofReal CJ)).toReal :=
        ENNReal.toReal_mono hne (hlin.trans hbound)
    _ = (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ) := by
        rw [hfin, ENNReal.toReal_ofReal (mul_nonneg hKC (add_nonneg ENNReal.toReal_nonneg hCJ0))]

/-- The generator `genK` applied to the shifted kernel `φ(z - ·)` and the drift `b(y)`. -/
noncomputable def trkH1_genKernel {k : ℕ} (σ : ℝ)
    (b : (Fin k → Phase) → Fin k → Pos) (φ : (Fin k → Phase) → ℝ)
    (z y : Fin k → Phase) : ℝ :=
  genK σ (fun y' : Fin k → Phase => φ (z - y')) y (b y)

/-- Continuity of `trkH1_genKernel` in `(z, y)` for a `C²` kernel and Lipschitz drift. -/
theorem trkH1_genKernel_continuous {k : ℕ} (σ : ℝ)
    (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {φ : (Fin k → Phase) → ℝ} (hφ2 : ContDiff ℝ 2 φ) :
    Continuous (fun q : (Fin k → Phase) × (Fin k → Phase) => trkH1_genKernel σ b φ q.1 q.2) := by
  have hD : Continuous (fderiv ℝ φ) := hφ2.continuous_fderiv (by norm_num)
  have hTc : Continuous (Tfield b) := continuous_Tfield hb
  have c1 : Continuous (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      fderiv ℝ φ (q.1 - q.2) (Tfield b q.2)) :=
    (hD.comp (continuous_fst.sub continuous_snd)).clm_apply (hTc.comp continuous_snd)
  have c2 : Continuous (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      ∑ i : Fin k, ∑ j : Fin 3,
        fderiv ℝ (fun w => fderiv ℝ φ w
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (q.1 - q.2)
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hχ : ContDiff ℝ 1 (fun w => fderiv ℝ φ w
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
      (hφ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact ((hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (continuous_fst.sub continuous_snd)
  have heq : (fun q : (Fin k → Phase) × (Fin k → Phase) => trkH1_genKernel σ b φ q.1 q.2)
      = fun q => (- fderiv ℝ φ (q.1 - q.2) (Tfield b q.2)
        + σ * ∑ i : Fin k, ∑ j : Fin 3,
            fderiv ℝ (fun w => fderiv ℝ φ w
              (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (q.1 - q.2)
              (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) := by
    funext q
    unfold trkH1_genKernel
    rw [genK_shift σ hφ2 q.1 q.2 (b q.2)]
    unfold Tfield
    rfl
  rw [heq]
  exact c1.neg.add (continuous_const.mul c2)

/-- Joint measurability in `(u, z)` of the time-sliced vector field `F_δ` when `Wf` depends on time. -/
theorem trkH1_measurable_Fdel_param {k : ℕ} {Lb : ℝ≥0} (σ : ℝ)
    (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (Wf : ℝ → (Fin k → Phase) → ℝ)
    (hWm : Measurable fun q : ℝ × (Fin k → Phase) => Wf q.1 q.2)
    (δ : ℝ) (hδ : 0 < δ)
    {J : ℝ → Fin k → (Fin k → Phase) → Pos}
    (hJm : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    {g : ℝ → (Fin k → Phase) → ℝ}
    (hgm : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2) :
    Measurable (fun q : ℝ × (Fin k → Phase) => Fdel σ b (Wf q.1) δ hδ (g q.1) (J q.1) q.2) := by
  unfold Fdel
  refine Measurable.add ?_ ?_
  · let φ : (Fin k → Phase) → ℝ := mollifier (E := Fin k → Phase) δ hδ
    have hφ2 : ContDiff ℝ 2 φ := mollifier_contDiff 2 δ hδ
    have hφc : Continuous φ := hφ2.continuous
    have hgenc : Continuous (fun q : (Fin k → Phase) × (Fin k → Phase) =>
        trkH1_genKernel σ b φ q.1 q.2) :=
      trkH1_genKernel_continuous σ b hb hφ2
    have hproj : Continuous (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        (X.1.2, X.2)) := (continuous_snd.comp continuous_fst).prodMk continuous_snd
    have hgenm : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        trkH1_genKernel σ b φ X.1.2 X.2) :=
      (hgenc.comp hproj).measurable
    have hWm' : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        Wf X.1.1 X.2) :=
      hWm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hφm' : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        φ (X.1.2 - X.2)) :=
      hφc.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
    have hgm' : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        g X.1.1 X.2) :=
      hgm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hF : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        (trkH1_genKernel σ b φ X.1.2 X.2
          - Wf X.1.1 X.2 * φ (X.1.2 - X.2)) * g X.1.1 X.2) :=
      (hgenm.sub (hWm'.mul hφm')).mul hgm'
    exact measurable_integral_param hF
  · exact Finset.measurable_sum _ fun i _ => measurable_flux_param δ hδ i hJm

/-- A uniform bound for the first term of `F_δ`, over all centres `z` and all killing rates
bounded by `CW0` in absolute value. -/
theorem trkH1_exists_bound_first_term_unif {k : ℕ} (σ : ℝ)
    (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {CW0 : ℝ} (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (Cg : ℝ) :
    ∃ C1 : ℝ, ∀ (Wf : (Fin k → Phase) → ℝ), (∀ y, |Wf y| ≤ CW0) →
      ∀ (z : Fin k → Phase) (f : (Fin k → Phase) → ℝ), Measurable f → (∀ y, |f y| ≤ Cg) →
      (∀ y, y ∉ 𝒦 → f y = 0) →
      |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y)) * f y| ≤ C1 := by
  obtain ⟨K1, hK1⟩ := exists_bound_fderiv_mollifier (E := Fin k → Phase) δ hδ
  obtain ⟨K0, hK0⟩ := exists_bound_mollifier (E := Fin k → Phase) δ hδ
  obtain ⟨MT, hMT⟩ := h𝒦.exists_bound_of_continuousOn (continuous_Tfield hb).continuousOn
  have hD : ∀ i : Fin k, ∀ j : Fin 3, ∃ K : ℝ, ∀ w : Fin k → Phase,
      ‖fderiv ℝ (fun w' => fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w'
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) w
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ ≤ K :=
    fun i j => exists_bound_second_mollifier δ hδ _ _
  choose KD hKD using hD
  set M2 : ℝ := ∑ i : Fin k, ∑ j : Fin 3, KD i j with hM2
  have hM2' : ∀ w : Fin k → Phase, ‖∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w' => fderiv ℝ
      (mollifier (E := Fin k → Phase) δ hδ) w' (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) w
      (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ ≤ M2 := by
    intro w
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← Real.norm_eq_abs]
    exact hKD i j w
  have hK1nn : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = K1 * MT + |σ| * M2 + CW0 * K0 := ⟨_, rfl⟩
  refine ⟨volume.real 𝒦 * (K * max Cg 0), fun Wf hWb z f hfm hfb hfs => ?_⟩
  have hpt : ∀ y : Fin k → Phase,
      ‖(genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y)) * f y‖
        ≤ 𝒦.indicator (fun _ => K * max Cg 0) y := by
    intro y
    by_cases hy : y ∈ 𝒦
    · rw [Set.indicator_of_mem hy, norm_mul]
      have hgen := genK_shift σ (mollifier_contDiff (E := Fin k → Phase) 2 δ hδ) z y (b y)
      have ha : ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (fun i => ((y i).2, b y i))‖
          ≤ K1 * MT := by
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y))
          (fun i => ((y i).2, b y i))
        have h2 : ‖(fun i => ((y i).2, b y i))‖ ≤ MT := hMT y hy
        exact h1.trans (mul_le_mul (hK1 (z - y)) h2 (norm_nonneg _) hK1nn)
      have hb2 : ‖Wf y * mollifier δ hδ (z - y)‖ ≤ CW0 * K0 := by
        rw [norm_mul, Real.norm_eq_abs (Wf y)]
        exact mul_le_mul (hWb y) (hK0 (z - y)) (norm_nonneg _) ((abs_nonneg _).trans (hWb y))
      have hX : ‖(genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y))‖ ≤ K := by
        rw [hgen]
        have hS := hM2' (z - y)
        calc ‖(-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (fun i => ((y i).2, b y i))
              + σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ
                (mollifier (E := Fin k → Phase) δ hδ) w
                  (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) - Wf y * mollifier δ hδ (z - y)‖
            ≤ ‖-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (fun i => ((y i).2, b y i))
              + σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ
                (mollifier (E := Fin k → Phase) δ hδ) w
                  (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ + ‖Wf y * mollifier δ hδ (z - y)‖ :=
              norm_sub_le _ _
          _ ≤ (‖-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (fun i => ((y i).2, b y i))‖
              + ‖σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ
                (mollifier (E := Fin k → Phase) δ hδ) w
                  (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖) + ‖Wf y * mollifier δ hδ (z - y)‖ := by
              gcongr
              exact norm_add_le _ _
          _ ≤ (K1 * MT + |σ| * M2) + CW0 * K0 := by
              rw [norm_neg, norm_mul, Real.norm_eq_abs σ]
              have hσ := mul_le_mul_of_nonneg_left hS (abs_nonneg σ)
              linarith [ha, hσ, hb2]
          _ = K := hKdef.symm
      have hf' : ‖f y‖ ≤ max Cg 0 := by
        rw [Real.norm_eq_abs]
        exact (hfb y).trans (le_max_left _ _)
      exact mul_le_mul hX hf' (norm_nonneg _) ((norm_nonneg _).trans hX)
    · simp only [hfs y hy, mul_zero, norm_zero, Set.indicator_of_notMem hy, le_refl]
  calc |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y)) * f y|
      = ‖∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y)) * f y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, 𝒦.indicator (fun _ => K * max Cg 0) y :=
        norm_integral_le_of_norm_le (integrable_indicator_const_of_isCompact h𝒦 _)
          (Eventually.of_forall hpt)
    _ = volume.real 𝒦 * (K * max Cg 0) := by
        rw [integral_indicator_const _ h𝒦.measurableSet, smul_eq_mul]

/-- Uniform bound on `F_δ` over all centres `z`, all killing rates bounded by `CW0`, and all
slices `J` with an `L^q` bound, for `q ≥ 1`. -/
theorem trkH1_exists_bound_Fdel_unif_q {k : ℕ} {q : ℕ} (hq : 1 ≤ q) (σ : ℝ)
    (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {CW0 : ℝ} (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (Cg : ℝ)
    (CJ : Fin k → ℝ) (hCJ0 : ∀ i, 0 ≤ CJ i) :
    ∃ C : ℝ, ∀ (Wf : (Fin k → Phase) → ℝ), (∀ y, |Wf y| ≤ CW0) →
      ∀ (J : Fin k → (Fin k → Phase) → Pos),
      (∀ i, ∫⁻ y, (‖J i y‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal (CJ i)) →
      ∀ (z : Fin k → Phase) (f : (Fin k → Phase) → ℝ), Measurable f → (∀ y, |f y| ≤ Cg) →
        (∀ y, y ∉ 𝒦 → f y = 0) → |Fdel σ b Wf δ hδ f J z| ≤ C := by
  obtain ⟨C1, hC1⟩ := trkH1_exists_bound_first_term_unif (k := k) σ b hb
    (CW0 := CW0) δ hδ h𝒦 Cg
  obtain ⟨K1, hK1⟩ := exists_bound_fderiv_mollifier (E := Fin k → Phase) δ hδ
  have hK1' : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  set CL : ℝ := ∑ i : Fin k, ‖linV (k := k) i‖ with hCLdef
  have hCL0 : 0 ≤ CL := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hL : ∀ i : Fin k, ‖linV (k := k) i‖ ≤ CL := fun i =>
    Finset.single_le_sum (f := fun i => ‖linV (k := k) i‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
  refine ⟨C1 + ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i),
    fun Wf hWb J hJ z f hfm hfb hfs => ?_⟩
  unfold Fdel
  have hA := hC1 Wf hWb z f hfm hfb hfs
  have hB : |∑ i : Fin k, ∫ y, inner ℝ (J i y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)|
      ≤ ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Real.norm_eq_abs]
    exact trkH1_norm_flux_integral_le hq δ hδ hK1 hK1' hL hCL0 z i (hCJ0 i) (hJ i)
  calc |(∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
            - Wf y * mollifier δ hδ (z - y)) * f y)
          + ∑ i : Fin k, ∫ y, inner ℝ (J i y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)|
      ≤ |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
            - Wf y * mollifier δ hδ (z - y)) * f y|
        + |∑ i : Fin k, ∫ y, inner ℝ (J i y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)| :=
          abs_add_le _ _
    _ ≤ C1 + ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i) :=
          add_le_add hA hB

end VPFPChaos.Tracking.H1
