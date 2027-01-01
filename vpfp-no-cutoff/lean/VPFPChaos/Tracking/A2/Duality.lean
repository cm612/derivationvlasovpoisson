module

public import VPFPChaos.Tracking.A2.DualityTools

/-!
# A2: duality to `L^r` (`r > 2`) for smooth compactly supported fields

Using self-adjointness and the strong `L^p` bound for `1 < p < 2`, the dual
estimate `‖TQ‖_r ≤ B ‖Q‖_r` is proved for `r = p / (p - 1) > 2`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

lemma trkA2_duality_smooth_r {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {p r : ℝ} (hp1 : 1 < p) (hr2 : 2 < r)
    (hp_eq : p = r / (r - 1)) {B : ℝ} (hB : 0 ≤ B)
    (hstrong : ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
      trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal B * trkA2_lp p G)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    trkA2_lp r (trkA2_DKQ φ a Q) ≤ ENNReal.ofReal B * trkA2_lp r Q := by
  have hr0 : 0 < r := by linarith
  have hr1ne : r - 1 ≠ 0 := by linarith
  have hp0 : 0 < p := by linarith
  have hpq : r.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    constructor
    · linarith
    · rw [hp_eq]
      field_simp [hr1ne, hr0.ne']
      ring
  let F : Pos → Pos := trkA2_DKQ φ a Q
  have hFcont : Continuous F := trkA2_DKQ_continuous hφ ha hQ hQs
  have hF_int_r : Integrable (fun y : Pos => ‖F y‖ ^ r) (volume : Measure Pos) :=
    trkA2_DKQ_integrable_norm_rpow hφ ha hQ hQs (by linarith)
  have hQ_int_r : Integrable (fun z : Pos => ‖Q z‖ ^ r) (volume : Measure Pos) :=
    trkA2_integrable_norm_rpow_of_compact hQ.continuous hQs hr0
  have hF_lp_r : trkA2_lp r F =
      ENNReal.ofReal ((∫ y : Pos, ‖F y‖ ^ r) ^ (1 / r)) :=
    trkA2_lp_eq_ofReal_integral_rpow hr0 hFcont.aestronglyMeasurable hF_int_r
  have hQ_lp_r : trkA2_lp r Q =
      ENNReal.ofReal ((∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r)) :=
    trkA2_lp_eq_ofReal_integral_rpow hr0 hQ.continuous.aestronglyMeasurable hQ_int_r
  let Gfun : Pos → Pos := fun z => (‖F z‖ ^ (r - 2)) • F z
  have hGnorm : ∀ z : Pos, ‖Gfun z‖ = ‖F z‖ ^ (r - 1) := fun z =>
    trkA2_norm_rpow_sub_two_smul_self r (by linarith) (F z)
  have hGcont : Continuous Gfun := by
    have hscalar : Continuous (fun z : Pos => ‖F z‖ ^ (r - 2)) :=
      hFcont.norm.rpow_const (fun z => Or.inr (by linarith : 0 ≤ r - 2))
    exact hscalar.smul hFcont
  have hGpow : ∀ z : Pos, ‖Gfun z‖ ^ p = ‖F z‖ ^ r := by
    intro z
    rw [hGnorm z, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    rw [hp_eq]
    field_simp [hr1ne]
  have hG_int_p : Integrable (fun z : Pos => ‖Gfun z‖ ^ p) (volume : Measure Pos) :=
    hF_int_r.congr (Filter.Eventually.of_forall fun z => (hGpow z).symm)
  have hGint_eq : (∫ z : Pos, ‖Gfun z‖ ^ p) = ∫ y : Pos, ‖F y‖ ^ r := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact hGpow z
  have hGMem_p : MemLp Gfun (ENNReal.ofReal p) (volume : Measure Pos) :=
    trkA2_memLp_of_integrable_rpow hGcont.aestronglyMeasurable hp0 hG_int_p
  have hpENN_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hex : ∀ n : ℕ, ∃ g : Pos → Pos, HasCompactSupport g ∧
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      eLpNorm (Gfun - g) (ENNReal.ofReal p) (volume : Measure Pos) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    MemLp.exist_eLpNorm_sub_le (p := ENNReal.ofReal p) (f := Gfun)
      ENNReal.ofReal_ne_top h1le hGMem_p (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose gn hgn_cs hgn_cd hgn_close using hex
  have hgn_cd1 : ∀ n : ℕ, ContDiff ℝ 1 (gn n) := fun n => (hgn_cd n).of_le (by simp)
  have hgn_strong : ∀ n : ℕ, trkA2_lp p (trkA2_DKQ φ a (gn n)) ≤
      ENNReal.ofReal B * trkA2_lp p (gn n) :=
    fun n => hstrong (gn n) (hgn_cd1 n) (hgn_cs n)
  have hInnerG : (∫ y : Pos, inner ℝ (F y) (Gfun y)) = ∫ y : Pos, ‖F y‖ ^ r := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact trkA2_inner_rpow_sub_two_smul_self r (by linarith) (F y)
  have hgn_mem : ∀ n : ℕ, MemLp (gn n) (ENNReal.ofReal p) (volume : Measure Pos) := by
    intro n
    have hgn_int_p : Integrable (fun x : Pos => ‖gn n x‖ ^ p) (volume : Measure Pos) :=
      trkA2_integrable_norm_rpow_of_compact (hgn_cd1 n).continuous (hgn_cs n) hp0
    exact trkA2_memLp_of_integrable_rpow (hgn_cd1 n).continuous.aestronglyMeasurable hp0 hgn_int_p
  have hdiff_mem : ∀ n : ℕ, MemLp (gn n - Gfun) (ENNReal.ofReal p) (volume : Measure Pos) :=
    fun n => (hgn_mem n).sub hGMem_p
  have hgn_data : ∀ n : ℕ,
      Integrable (fun x : Pos => ‖gn n x‖ ^ p) (volume : Measure Pos) ∧
      Integrable (fun x : Pos => ‖(gn n - Gfun) x‖ ^ p) (volume : Measure Pos) ∧
      Integrable (fun x : Pos => ‖trkA2_DKQ φ a (gn n) x‖ ^ p) (volume : Measure Pos) := by
    intro n
    have hgn_int_p : Integrable (fun x : Pos => ‖gn n x‖ ^ p) (volume : Measure Pos) :=
      trkA2_integrable_norm_rpow_of_compact (hgn_cd1 n).continuous (hgn_cs n) hp0
    have hdiff_int_p : Integrable (fun x : Pos => ‖(gn n - Gfun) x‖ ^ p)
        (volume : Measure Pos) := by
      have h := (hdiff_mem n).integrable_norm_rpow hpENN_ne0 ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hp0.le] using h
    have hTG_mem : MemLp (trkA2_DKQ φ a (gn n)) (ENNReal.ofReal p) (volume : Measure Pos) :=
      trkA2_memLp_TG_of_strong_bound hφ ha hp0 hstrong (hgn_cd1 n) (hgn_cs n)
    have hTG_int_p : Integrable (fun x : Pos => ‖trkA2_DKQ φ a (gn n) x‖ ^ p)
        (volume : Measure Pos) := by
      have h := hTG_mem.integrable_norm_rpow hpENN_ne0 ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hp0.le] using h
    exact ⟨hgn_int_p, hdiff_int_p, hTG_int_p⟩
  have hdiff_le : ∀ n : ℕ,
      (∫ x : Pos, ‖(gn n - Gfun) x‖ ^ p) ^ (1 / p) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hdiff_cont : Continuous (gn n - Gfun) := by
      exact (hgn_cd1 n).continuous.sub hGcont
    have hdiff_real_eq := trkA2_realLp_eq_toReal_eLpNorm hdiff_cont hp0 (hgn_data n).2.1
    rw [hdiff_real_eq]
    have heLp_le : eLpNorm (gn n - Gfun) (ENNReal.ofReal p) (volume : Measure Pos) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [eLpNorm_sub_comm]
      exact hgn_close n
    have hfin := (hdiff_mem n).eLpNorm_ne_top
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))] at hle
    exact hle
  have hgn_shift_le : ∀ n : ℕ,
      (∫ x : Pos, ‖gn n x‖ ^ p) ^ (1 / p) ≤
        (∫ x : Pos, ‖Gfun x‖ ^ p) ^ (1 / p) + 1 / ((n : ℝ) + 1) := by
    intro n
    have htri := eLpNorm_add_le (p := ENNReal.ofReal p) (μ := (volume : Measure Pos))
      (f := Gfun) (g := gn n - Gfun) h1le
    have hsum_eq : Gfun + (gn n - Gfun) = gn n := by
      funext x
      simp
    rw [hsum_eq] at htri
    have hG_fin := hGMem_p.eLpNorm_ne_top
    have hdiff_fin := (hdiff_mem n).eLpNorm_ne_top
    have hsum_fin : eLpNorm Gfun (ENNReal.ofReal p) (volume : Measure Pos) +
        eLpNorm (gn n - Gfun) (ENNReal.ofReal p) (volume : Measure Pos) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hG_fin, hdiff_fin⟩
    have hle := ENNReal.toReal_mono hsum_fin htri
    rw [ENNReal.toReal_add hG_fin hdiff_fin] at hle
    have hgn_rteq := trkA2_realLp_eq_toReal_eLpNorm (hgn_cd1 n).continuous hp0 (hgn_data n).1
    have hG_rteq := trkA2_realLp_eq_toReal_eLpNorm hGcont hp0 hG_int_p
    have hdiff_cont : Continuous (gn n - Gfun) :=
      (hgn_cd1 n).continuous.sub hGcont
    have hdiff_rteq := trkA2_realLp_eq_toReal_eLpNorm hdiff_cont hp0 (hgn_data n).2.1
    rw [← hgn_rteq, ← hG_rteq, ← hdiff_rteq] at hle
    exact hle.trans (by
      have := hdiff_le n
      linarith)
  have hstrong_real_n : ∀ n : ℕ,
      (∫ x : Pos, ‖trkA2_DKQ φ a (gn n) x‖ ^ p) ^ (1 / p) ≤
        B * (∫ x : Pos, ‖gn n x‖ ^ p) ^ (1 / p) := by
    intro n
    have hTG_cont : Continuous (trkA2_DKQ φ a (gn n)) :=
      trkA2_DKQ_continuous hφ ha (hgn_cd1 n) (hgn_cs n)
    have hTG_lp_eq := trkA2_lp_eq_ofReal_integral_rpow hp0 hTG_cont.aestronglyMeasurable
      (hgn_data n).2.2
    have hgn_lp_eq := trkA2_lp_eq_ofReal_integral_rpow hp0
      (hgn_cd1 n).continuous.aestronglyMeasurable (hgn_data n).1
    have h := hgn_strong n
    rw [hTG_lp_eq, hgn_lp_eq, ← ENNReal.ofReal_mul hB] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hTgn_le : ∀ n : ℕ,
      (∫ x : Pos, ‖trkA2_DKQ φ a (gn n) x‖ ^ p) ^ (1 / p) ≤
        B * ((∫ x : Pos, ‖Gfun x‖ ^ p) ^ (1 / p) + 1 / ((n : ℝ) + 1)) := by
    intro n
    calc (∫ x : Pos, ‖trkA2_DKQ φ a (gn n) x‖ ^ p) ^ (1 / p)
        ≤ B * (∫ x : Pos, ‖gn n x‖ ^ p) ^ (1 / p) := hstrong_real_n n
      _ ≤ B * ((∫ x : Pos, ‖Gfun x‖ ^ p) ^ (1 / p) + 1 / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hgn_shift_le n) hB
  have hpair_le : ∀ n : ℕ,
      |∫ y : Pos, inner ℝ (F y) (gn n y)| ≤
        B * (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) *
          ((∫ x : Pos, ‖Gfun x‖ ^ p) ^ (1 / p) + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hpair := trkA2_pairing_le_smooth hφ ha hpq hB hstrong hQ hQs
      (hgn_cd1 n) (hgn_cs n)
    calc |∫ y : Pos, inner ℝ (F y) (gn n y)|
        ≤ B * (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) *
            (∫ x : Pos, ‖gn n x‖ ^ p) ^ (1 / p) := hpair
      _ ≤ B * (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) *
            ((∫ x : Pos, ‖Gfun x‖ ^ p) ^ (1 / p) + 1 / ((n : ℝ) + 1)) := by
        gcongr
        exact hgn_shift_le n
  have hinner_tend : Tendsto (fun n : ℕ => ∫ y : Pos, inner ℝ (F y) (gn n y))
      atTop (𝓝 (∫ y : Pos, ‖F y‖ ^ r)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper_tend : Tendsto (fun n : ℕ =>
        (∫ y : Pos, ‖F y‖ ^ r) ^ (1 / r) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        ((∫ y : Pos, ‖F y‖ ^ r) ^ (1 / r))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend ?_ ?_
    · intro n
      exact norm_nonneg _
    · intro n
      dsimp only
      rw [Real.norm_eq_abs]
      have hInnerGnInt := trkA2_integrable_inner_of_Lp_Lq hpq.symm hFcont
        (hgn_cd1 n).continuous hF_int_r (hgn_data n).1
      have hInnerGInt := trkA2_integrable_inner_of_Lp_Lq hpq.symm hFcont hGcont
        hF_int_r hG_int_p
      have hInnerDiffInt := trkA2_integrable_inner_of_Lp_Lq hpq.symm hFcont
        ((hgn_cd1 n).continuous.sub hGcont) hF_int_r (hgn_data n).2.1
      have hsub_eq : (∫ y : Pos, inner ℝ (F y) (gn n y)) -
          (∫ y : Pos, inner ℝ (F y) (Gfun y)) =
            ∫ y : Pos, inner ℝ (F y) ((gn n - Gfun) y) := by
        rw [← integral_sub hInnerGnInt hInnerGInt]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        change inner ℝ (F y) (gn n y) - inner ℝ (F y) (Gfun y) =
          inner ℝ (F y) (gn n y - Gfun y)
        rw [inner_sub_right]
      have hdiff_bound := trkA2_abs_integral_inner_le_Lp_Lq hpq.symm hFcont
        ((hgn_cd1 n).continuous.sub hGcont) hF_int_r (hgn_data n).2.1
      calc |(∫ y : Pos, inner ℝ (F y) (gn n y)) - ∫ y : Pos, ‖F y‖ ^ r|
          = |∫ y : Pos, inner ℝ (F y) ((gn n - Gfun) y)| := by
            rw [← hInnerG, hsub_eq]
        _ ≤ (∫ y : Pos, ‖F y‖ ^ r) ^ (1 / r) *
              (∫ y : Pos, ‖(gn n - Gfun) y‖ ^ p) ^ (1 / p) := hdiff_bound
        _ ≤ (∫ y : Pos, ‖F y‖ ^ r) ^ (1 / r) * (1 / ((n : ℝ) + 1)) := by
            gcongr
            exact hdiff_le n
  have hRHS_tend : Tendsto (fun n : ℕ =>
      B * (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) *
        ((∫ x : Pos, ‖Gfun x‖ ^ p) ^ (1 / p) + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (B * (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) *
        ((∫ x : Pos, ‖Gfun x‖ ^ p) ^ (1 / p) + 0))) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
      ((∫ x : Pos, ‖Gfun x‖ ^ p) ^ (1 / p))
    have h' := h.const_mul (B * (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r))
    simpa [add_comm, add_left_comm, add_assoc] using h'
  have hI_le : ∫ y : Pos, ‖F y‖ ^ r ≤
      B * (∫ z : Pos, ‖Q z‖ ^ r) ^ (1 / r) * (∫ x : Pos, ‖Gfun x‖ ^ p) ^ (1 / p) := by
    have hlim_le := le_of_tendsto_of_tendsto hinner_tend hRHS_tend
      (Filter.Eventually.of_forall fun n => (le_abs_self _).trans (hpair_le n))
    simpa [hGint_eq, add_zero] using hlim_le
  -- Algebra: from `I ≤ B J^{1/r} I^{1/p}` to `I^{1/r} ≤ B J^{1/r}`.
  have hGint_eq_I : (∫ x : Pos, ‖Gfun x‖ ^ p) = ∫ y : Pos, ‖F y‖ ^ r := hGint_eq
  have hI_rpow_eq : (∫ y : Pos, ‖F y‖ ^ r) ^ (1 / p) =
      ((∫ y : Pos, ‖F y‖ ^ r) ^ (1 / r)) ^ (r - 1) := by
    rw [hp_eq]
    have hexp : (1 : ℝ) / (r / (r - 1)) = (1 / r) * (r - 1) := by
      field_simp [hr1ne, hr0.ne']
    rw [hexp, Real.rpow_mul (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) r)]
  have hI_rpow_r : ((∫ y : Pos, ‖F y‖ ^ r) ^ (1 / r)) ^ r =
      ∫ y : Pos, ‖F y‖ ^ r := by
    rw [← Real.rpow_mul (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) r)]
    have hexp : (1 / r) * r = 1 := by field_simp [hr0.ne']
    rw [hexp, Real.rpow_one]
  by_cases hI0 : ∫ y : Pos, ‖F y‖ ^ r = 0
  · have hleft : trkA2_lp r F = 0 := by
      rw [hF_lp_r, hI0, Real.zero_rpow (by positivity : (1 / r) ≠ 0)]
      simp
    rw [hleft]
    simp
  · have hIpos : 0 < ∫ y : Pos, ‖F y‖ ^ r :=
      lt_of_le_of_ne (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) r) (Ne.symm hI0)
    set I : ℝ := ∫ y : Pos, ‖F y‖ ^ r with hIdef
    set J : ℝ := ∫ z : Pos, ‖Q z‖ ^ r with hJdef
    set A : ℝ := I ^ (1 / r) with hAdef
    have hApos : 0 < A := Real.rpow_pos_of_pos hIpos _
    have hIeqA : I = A ^ r := by
      rw [hAdef, ← Real.rpow_mul hIpos.le]
      have hexp : (1 / r) * r = 1 := by field_simp [hr0.ne']
      rw [hexp, Real.rpow_one]
    have hIpeq : I ^ (1 / p) = A ^ (r - 1) := by
      rw [hI_rpow_eq, hAdef]
    have hJnonneg : 0 ≤ J := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) r
    have hIne := hI_le
    rw [hGint_eq_I, hIpeq, hIeqA] at hIne
    have hApowpos : 0 < A ^ (r - 1) := Real.rpow_pos_of_pos hApos _
    have hdiv : A ^ r / A ^ (r - 1) ≤ B * J ^ (1 / r) := by
      rw [div_le_iff₀ hApowpos]
      exact hIne
    have hA_simpl : A ^ r / A ^ (r - 1) = A := by
      rw [Real.rpow_sub hApos r 1, Real.rpow_one]
      field_simp [hApos.ne']
    have hA_le : A ≤ B * J ^ (1 / r) := by
      rwa [hA_simpl] at hdiv
    calc trkA2_lp r F = ENNReal.ofReal A := by rw [hF_lp_r, hAdef]
      _ ≤ ENNReal.ofReal (B * J ^ (1 / r)) := ENNReal.ofReal_le_ofReal hA_le
      _ = ENNReal.ofReal B * ENNReal.ofReal (J ^ (1 / r)) :=
          ENNReal.ofReal_mul hB
      _ = ENNReal.ofReal B * trkA2_lp r Q := by rw [hQ_lp_r]

end VPFPChaos.Tracking.A2
