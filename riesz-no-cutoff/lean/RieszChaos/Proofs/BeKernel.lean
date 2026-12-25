module

public import RieszChaos.Proofs.SchurOperator

/-!
# Truncated Riesz kernel: uniform row bounds

For `0 < δ ≤ 1` the short-range and long-range parts `K^s = K 1_{‖·‖ ≤ δ}` and
`K^b = K 1_{‖·‖ > δ}` of the Riesz kernel satisfy, uniformly in `s ∈ [0, T+1]` and in the base
point `x`, with `μ_s = vlasovMeasure f s`:
* `∫ |K^s(x - x')| dμ_s(x') ≤ K δ`,
* `∫ |K^b(x - x')|² dμ_s(x') ≤ K / δ`,
with constants depending only on `α`, `T`, `f`.  The proof uses the density bound
`f_s(y,v) ≤ c A(y) A(v)`, `A(y) = (1+‖y‖)^{-4}`, together with radial scaling.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.Proofs

/-- Short-range part `K^s(u) = K(u) 1_{‖u‖ ≤ δ}` of the Riesz kernel. -/
noncomputable def bkKs (α δ : ℝ) (u : Pos) : Pos :=
  if ‖u‖ ≤ δ then rieszKernel α u else 0

/-- Long-range part `K^b(u) = K(u) 1_{‖u‖ > δ}` of the Riesz kernel. -/
noncomputable def bkKb (α δ : ℝ) (u : Pos) : Pos :=
  if δ < ‖u‖ then rieszKernel α u else 0

/-- The truncation is a splitting: `K = K^s + K^b`. -/
theorem bk_split (α δ : ℝ) (u : Pos) : rieszKernel α u = bkKs α δ u + bkKb α δ u := by
  unfold bkKs bkKb
  by_cases h : ‖u‖ ≤ δ
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

theorem bk_rpow_sq (x a : ℝ) (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

/-- Radial scaling of a lintegral on `Pos`: `∫⁻ ψ(δ x) dx = δ^{-3} ∫⁻ ψ`. -/
theorem bk_lintegral_smul {δ : ℝ} (hδ : 0 < δ) {ψ : Pos → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x, ψ (δ • x) = ENNReal.ofReal ((δ ^ 3)⁻¹) * ∫⁻ u, ψ u := by
  have hmap := Measure.map_addHaar_smul (volume : Measure Pos) hδ.ne'
  rw [finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.2 (pow_nonneg hδ.le 3))] at hmap
  calc ∫⁻ x, ψ (δ • x) = ∫⁻ u, ψ u ∂(Measure.map (fun x : Pos => δ • x) volume) :=
        (lintegral_map hψ (measurable_const_smul δ)).symm
    _ = _ := by rw [hmap, lintegral_smul_measure, smul_eq_mul]

/-- Radial weight of the short-range kernel: `1_{‖u‖ ≤ δ} ‖u‖^{-α}`. -/
noncomputable def bkBall (α δ : ℝ) (u : Pos) : ℝ≥0∞ :=
  (Metric.closedBall (0 : Pos) δ).indicator (fun u => ENNReal.ofReal (‖u‖ ^ (-α))) u

/-- Outer radial weight of the long-range kernel: `1_{‖u‖ ∈ (δ,1)} ‖u‖^{-4}`. -/
noncomputable def bkAnn (δ : ℝ) (u : Pos) : ℝ≥0∞ :=
  {u : Pos | δ < ‖u‖ ∧ ‖u‖ < 1}.indicator (fun u => ENNReal.ofReal (‖u‖ ^ (-(4 : ℝ)))) u

/-- The tail indicator `1_{‖u‖ ≥ 1}`. -/
noncomputable def bkOut (u : Pos) : ℝ≥0∞ :=
  {u : Pos | 1 ≤ ‖u‖}.indicator (fun _ => (1 : ℝ≥0∞)) u

/-- The weight `A(y) = (1+‖y‖)^{-4}`. -/
noncomputable def bkA (y : Pos) : ℝ := (1 + ‖y‖) ^ (-(4 : ℝ))

theorem bkA_nonneg (y : Pos) : 0 ≤ bkA y :=
  Real.rpow_nonneg (by positivity) _

theorem bkA_le_one (y : Pos) : bkA y ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)

theorem bkA_integral_lt_top : ∫⁻ y, ENNReal.ofReal (bkA y) ∂(volume : Measure Pos) < ⊤ := by
  have hI : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    pr_ipow4_integrable
  have h0 : ∀ y : Pos, 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := fun y => Real.rpow_nonneg (by positivity) _
  unfold bkA
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall h0)]
  exact ENNReal.ofReal_lt_top

/-- The ball integral of `‖x‖^{-α}` is finite (`α < 3`). -/
theorem bk_ball_integral_lt_top {α : ℝ} (hα : IsRieszExponent α) :
    ∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α)) < ⊤ := by
  have hI : IntegrableOn (fun x : Pos => ‖x‖ ^ (-α)) (Metric.ball (0 : Pos) 2) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos))
      (f := fun x : Pos => ‖x‖ ^ (-α)) (C := 1) (α := α) (r := 2) (by simp) (by simp; exact hα.2)
      (Filter.Eventually.of_forall fun x => ?_) ?_
    · rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    · exact ((measurable_norm.pow_const (-α))).aestronglyMeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun x =>
    Real.rpow_nonneg (norm_nonneg x) _)]
  exact ENNReal.ofReal_lt_top

theorem bkBall_measurable (α δ : ℝ) : Measurable (bkBall α δ) := by
  unfold bkBall
  exact ((measurable_norm.pow_const (-α)).ennreal_ofReal).indicator measurableSet_closedBall

theorem bkAnn_measurable (δ : ℝ) : Measurable (bkAnn δ) := by
  unfold bkAnn
  have hset : MeasurableSet {u : Pos | δ < ‖u‖ ∧ ‖u‖ < 1} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  exact ((measurable_norm.pow_const (-(4 : ℝ))).ennreal_ofReal).indicator hset

theorem bkOut_measurable : Measurable bkOut := by
  unfold bkOut
  exact measurable_const.indicator (measurableSet_le measurable_const measurable_norm)

theorem bkOut_le_one (u : Pos) : bkOut u ≤ 1 := by
  unfold bkOut
  by_cases h : 1 ≤ ‖u‖
  · simp [h]
  · simp [h]

/-- The short-range radial integral: `∫⁻ bkBall ≤ δ · C0`. -/
theorem bk_ball_lintegral {α δ : ℝ} (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∫⁻ u, bkBall α δ u ≤
      ENNReal.ofReal δ * ∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α)) := by
  have hscale := bk_lintegral_smul hδ (bkBall_measurable α δ)
  have hpos : ENNReal.ofReal ((δ ^ 3)⁻¹) * ENNReal.ofReal (δ ^ 3) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hδ.le 3)), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  have hid : ∫⁻ u, bkBall α δ u = ENNReal.ofReal (δ ^ 3) * ∫⁻ x, bkBall α δ (δ • x) := by
    rw [hscale, ← mul_assoc, mul_comm (ENNReal.ofReal (δ ^ 3)), hpos, one_mul]
  have hpt : ∀ x : Pos, bkBall α δ (δ • x) ≤
      ENNReal.ofReal (δ ^ (-α)) *
        (Metric.ball (0 : Pos) 2).indicator (fun x => ENNReal.ofReal (‖x‖ ^ (-α))) x := by
    intro x
    unfold bkBall
    by_cases hx : ‖x‖ ≤ 1
    · have hmem : δ • x ∈ Metric.closedBall (0 : Pos) δ := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le]
        have : δ * ‖x‖ ≤ δ * 1 := mul_le_mul_of_nonneg_left hx hδ.le
        linarith
      have hxb : x ∈ Metric.ball (0 : Pos) 2 := by
        rw [mem_ball_zero_iff]; linarith
      rw [indicator_of_mem hmem, indicator_of_mem hxb, norm_smul, Real.norm_of_nonneg hδ.le,
        Real.mul_rpow hδ.le (norm_nonneg x), ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
    · by_cases hm : δ • x ∈ Metric.closedBall (0 : Pos) δ
      · exfalso
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le] at hm
        apply hx
        have h1 : δ * ‖x‖ ≤ δ * 1 := by linarith
        exact le_of_mul_le_mul_left h1 hδ
      · rw [indicator_of_notMem hm]
        exact zero_le
  have hexp : δ ^ 3 * δ ^ (-α) ≤ δ := by
    have h3 : δ ^ 3 = δ ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h3, ← Real.rpow_add hδ]
    calc δ ^ ((3 : ℝ) + -α) ≤ δ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ = δ := Real.rpow_one δ
  calc ∫⁻ u, bkBall α δ u = ENNReal.ofReal (δ ^ 3) * ∫⁻ x, bkBall α δ (δ • x) := hid
    _ ≤ ENNReal.ofReal (δ ^ 3) * ∫⁻ x, ENNReal.ofReal (δ ^ (-α)) *
          (Metric.ball (0 : Pos) 2).indicator (fun x => ENNReal.ofReal (‖x‖ ^ (-α))) x :=
        by gcongr; exact hpt _
    _ = ENNReal.ofReal (δ ^ 3 * δ ^ (-α)) *
          ∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α)) := by
        rw [ENNReal.ofReal_mul (pow_nonneg hδ.le 3),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball,
          mul_assoc]
    _ ≤ ENNReal.ofReal δ * ∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α)) :=
        by gcongr

/-- Outer weight `1_{‖x‖ ≥ 1} ‖x‖^{-4}`, used for the annulus integral. -/
noncomputable def bkOutW (x : Pos) : ℝ≥0∞ :=
  {x : Pos | 1 ≤ ‖x‖}.indicator (fun x => ENNReal.ofReal (‖x‖ ^ (-(4 : ℝ)))) x

theorem bk_outW_le (x : Pos) : bkOutW x ≤ 16 * ENNReal.ofReal (bkA x) := by
  unfold bkOutW
  by_cases h : 1 ≤ ‖x‖
  · rw [indicator_of_mem (show x ∈ {x : Pos | 1 ≤ ‖x‖} from h)]
    have h2 : (2 * ‖x‖) ^ (-(4 : ℝ)) ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have h3 : (2 * ‖x‖) ^ (-(4 : ℝ)) = (2 : ℝ) ^ (-(4 : ℝ)) * ‖x‖ ^ (-(4 : ℝ)) :=
      Real.mul_rpow (by norm_num) (norm_nonneg x)
    have h16 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_ofNat]
      norm_num
    have hle : ‖x‖ ^ (-(4 : ℝ)) ≤ 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
      rw [h3, h16] at h2
      linarith
    calc ENNReal.ofReal (‖x‖ ^ (-(4 : ℝ))) ≤ ENNReal.ofReal (16 * (1 + ‖x‖) ^ (-(4 : ℝ))) :=
          ENNReal.ofReal_le_ofReal hle
      _ = 16 * ENNReal.ofReal (bkA x) := by
          unfold bkA
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  · rw [indicator_of_notMem (show x ∉ {x : Pos | 1 ≤ ‖x‖} from h)]
    exact zero_le

theorem bk_outW_integral_lt_top : ∫⁻ x, bkOutW x < ⊤ := by
  calc ∫⁻ x, bkOutW x ≤ ∫⁻ x, 16 * ENNReal.ofReal (bkA x) := lintegral_mono bk_outW_le
    _ = 16 * ∫⁻ x, ENNReal.ofReal (bkA x) := lintegral_const_mul' _ _ (by norm_num)
    _ < ⊤ := ENNReal.mul_lt_top (by norm_num) bkA_integral_lt_top

/-- Scaling identity `∫⁻ ψ = δ^3 ∫⁻ ψ(δ x)`. -/
theorem bk_scale_id {δ : ℝ} (hδ : 0 < δ) {ψ : Pos → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ u, ψ u = ENNReal.ofReal (δ ^ 3) * ∫⁻ x, ψ (δ • x) := by
  have hpos : ENNReal.ofReal ((δ ^ 3)⁻¹) * ENNReal.ofReal (δ ^ 3) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hδ.le 3)), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  rw [bk_lintegral_smul hδ hψ, ← mul_assoc, mul_comm (ENNReal.ofReal (δ ^ 3)), hpos, one_mul]

/-- Annulus integral: `∫⁻ bkAnn δ ≤ δ^{-1} · K4`. -/
theorem bk_annulus_lintegral {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ u, bkAnn δ u ≤ ENNReal.ofReal δ⁻¹ * ∫⁻ x, bkOutW x := by
  have hexp : δ ^ 3 * δ ^ (-(4 : ℝ)) = δ⁻¹ := by
    have h3 : δ ^ 3 = δ ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h3, ← Real.rpow_add hδ]
    norm_num [Real.rpow_neg_one]
  have hpt : ∀ x : Pos, bkAnn δ (δ • x) ≤ ENNReal.ofReal (δ ^ (-(4 : ℝ))) * bkOutW x := by
    intro x
    unfold bkAnn bkOutW
    by_cases h : δ < ‖δ • x‖ ∧ ‖δ • x‖ < 1
    · have hn : ‖δ • x‖ = δ * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
      have hx1 : 1 ≤ ‖x‖ := by
        have h1 : δ * 1 < δ * ‖x‖ := by rw [← hn]; linarith [h.1]
        exact le_of_lt (lt_of_mul_lt_mul_left h1 hδ.le)
      rw [indicator_of_mem (show δ • x ∈ {u : Pos | δ < ‖u‖ ∧ ‖u‖ < 1} from h),
        indicator_of_mem (show x ∈ {x : Pos | 1 ≤ ‖x‖} from hx1)]
      rw [hn, Real.mul_rpow hδ.le (norm_nonneg x), ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
    · rw [indicator_of_notMem (show δ • x ∉ {u : Pos | δ < ‖u‖ ∧ ‖u‖ < 1} from h)]
      exact zero_le
  calc ∫⁻ u, bkAnn δ u = ENNReal.ofReal (δ ^ 3) * ∫⁻ x, bkAnn δ (δ • x) :=
        bk_scale_id hδ (bkAnn_measurable δ)
    _ ≤ ENNReal.ofReal (δ ^ 3) * ∫⁻ x, ENNReal.ofReal (δ ^ (-(4 : ℝ))) * bkOutW x := by
        gcongr
        exact hpt _
    _ = ENNReal.ofReal (δ ^ 3 * δ ^ (-(4 : ℝ))) * ∫⁻ x, bkOutW x := by
        rw [ENNReal.ofReal_mul (pow_nonneg hδ.le 3),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    _ = ENNReal.ofReal δ⁻¹ * ∫⁻ x, bkOutW x := by rw [hexp]

/-- Pointwise bound of the short-range kernel by the radial weight. -/
theorem bk_Ks_le_ball {α : ℝ} (hα : IsRieszExponent α) (δ : ℝ) (u : Pos) :
    ENNReal.ofReal ‖bkKs α δ u‖ ≤ bkBall α δ u := by
  unfold bkKs bkBall
  by_cases h : ‖u‖ ≤ δ
  · rw [if_pos h, indicator_of_mem (show u ∈ Metric.closedBall (0 : Pos) δ from
      mem_closedBall_zero_iff.2 h)]
    exact ENNReal.ofReal_le_ofReal (pr_norm_riesz_le hα u)
  · rw [if_neg h, indicator_of_notMem (show u ∉ Metric.closedBall (0 : Pos) δ from
      fun hm => h (mem_closedBall_zero_iff.1 hm))]
    simp

/-- Pointwise bound of the squared long-range kernel by the annulus and tail weights. -/
theorem bk_Kb_sq_le {α : ℝ} (hα : IsRieszExponent α) (hα2 : α ≤ 2) {δ : ℝ} (hδ : 0 < δ)
    (u : Pos) : ENNReal.ofReal (‖bkKb α δ u‖ ^ 2) ≤ bkAnn δ u + bkOut u := by
  have hα1 : 1 < α := hα.1
  unfold bkKb
  by_cases h : δ < ‖u‖
  · rw [if_pos h]
    have hu : 0 < ‖u‖ := lt_trans hδ h
    have hK : ‖rieszKernel α u‖ ≤ ‖u‖ ^ (-α) := pr_norm_riesz_le hα u
    have hsq : ‖rieszKernel α u‖ ^ 2 ≤ (‖u‖ ^ (-α)) ^ 2 := by gcongr
    by_cases h1 : ‖u‖ < 1
    · have hexp : (‖u‖ ^ (-α)) ^ 2 = ‖u‖ ^ (2 * (-α)) := bk_rpow_sq _ _ (norm_nonneg u)
      have hle : ‖u‖ ^ (2 * (-α)) ≤ ‖u‖ ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hu h1.le (by linarith)
      have hfin : ‖rieszKernel α u‖ ^ 2 ≤ ‖u‖ ^ (-(4 : ℝ)) :=
        hsq.trans ((le_of_eq hexp).trans hle)
      calc ENNReal.ofReal (‖rieszKernel α u‖ ^ 2) ≤ ENNReal.ofReal (‖u‖ ^ (-(4 : ℝ))) :=
            ENNReal.ofReal_le_ofReal hfin
        _ = bkAnn δ u := by
            unfold bkAnn
            rw [indicator_of_mem (show u ∈ {u : Pos | δ < ‖u‖ ∧ ‖u‖ < 1} from ⟨h, h1⟩)]
        _ ≤ bkAnn δ u + bkOut u := le_self_add
    · have hK1 : ‖rieszKernel α u‖ ≤ 1 :=
        hK.trans (Real.rpow_le_one_of_one_le_of_nonpos (not_lt.1 h1) (by linarith))
      have hsq1 : ‖rieszKernel α u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hK1
      calc ENNReal.ofReal (‖rieszKernel α u‖ ^ 2) ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal hsq1
        _ = bkOut u := by
            rw [ENNReal.ofReal_one, bkOut, indicator_of_mem (show u ∈ {u : Pos | 1 ≤ ‖u‖} from
              not_lt.1 h1)]
        _ ≤ bkAnn δ u + bkOut u := le_add_self
  · rw [if_neg h]
    simp

/-- Density weight: the phase-space row integral is controlled by the spatial weight `A(y)`. -/
theorem bk_weight {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) :
    ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ g : Pos → ℝ≥0∞, Measurable g →
      ∀ x : Pos, ∫⁻ w, g (x - w.1) ∂(vlasovMeasure f s) ≤
        c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by
  obtain ⟨C, hC0, hC⟩ := pr_decay_value h.toC2
  have hpt : ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      f t w ≤ C * 2 ^ 8 * (bkA w.1 * bkA w.2) := by
    intro t ht w
    calc f t w ≤ ‖f t w‖ := Real.le_norm_self _
      _ ≤ C * japaneseBracket w ^ (-(8 : ℝ)) := hC t ht w
      _ ≤ C * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) hC0
      _ = C * 2 ^ 8 * (bkA w.1 * bkA w.2) := by unfold bkA; ring
  have hcc : 0 ≤ C * 2 ^ 8 := mul_nonneg hC0 (by positivity)
  refine ⟨ENNReal.ofReal (C * 2 ^ 8) * (∫⁻ v, ENNReal.ofReal (bkA v)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top bkA_integral_lt_top, ?_⟩
  intro s hs g hg x
  have hA : Measurable (fun y : Pos => ENNReal.ofReal (bkA y)) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  have hF : Measurable (fun y : Pos => g (x - y) * ENNReal.ofReal (bkA y)) :=
    (hg.comp (measurable_const.sub measurable_id)).mul hA
  have hG : Measurable (fun v : Pos => ENNReal.ofReal (bkA v)) := hA
  have hdens : ∫⁻ w, g (x - w.1) ∂(vlasovMeasure f s) =
      ∫⁻ w, ENNReal.ofReal (f s w) * g (x - w.1) ∂(volume : Measure Phase) :=
    lintegral_withDensity_eq_lintegral_mul _ (pr_density_measurable h.toC2 hs)
      (hg.comp (measurable_const.sub measurable_fst))
  have hprod : ∫⁻ w : Phase, (g (x - w.1) * ENNReal.ofReal (bkA w.1)) * ENNReal.ofReal (bkA w.2)
      ∂(volume : Measure Phase) =
      (∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) * (∫⁻ v, ENNReal.ofReal (bkA v)) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_mul hF.aemeasurable hG.aemeasurable
  rw [hdens]
  calc ∫⁻ w, ENNReal.ofReal (f s w) * g (x - w.1) ∂(volume : Measure Phase)
      ≤ ∫⁻ w, ENNReal.ofReal (C * 2 ^ 8) *
          ((g (x - w.1) * ENNReal.ofReal (bkA w.1)) * ENNReal.ofReal (bkA w.2))
          ∂(volume : Measure Phase) := by
        refine lintegral_mono fun w => ?_
        have h1 : ENNReal.ofReal (f s w) ≤
            ENNReal.ofReal (C * 2 ^ 8) * (ENNReal.ofReal (bkA w.1) * ENNReal.ofReal (bkA w.2)) := by
          rw [← ENNReal.ofReal_mul (bkA_nonneg w.1), ← ENNReal.ofReal_mul hcc]
          exact ENNReal.ofReal_le_ofReal (hpt s hs w)
        calc ENNReal.ofReal (f s w) * g (x - w.1)
            ≤ (ENNReal.ofReal (C * 2 ^ 8) * (ENNReal.ofReal (bkA w.1) *
                ENNReal.ofReal (bkA w.2))) * g (x - w.1) := by gcongr
          _ = ENNReal.ofReal (C * 2 ^ 8) * ((g (x - w.1) * ENNReal.ofReal (bkA w.1)) *
                ENNReal.ofReal (bkA w.2)) := by ring
    _ = ENNReal.ofReal (C * 2 ^ 8) * ((∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) *
          (∫⁻ v, ENNReal.ofReal (bkA v))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod]
    _ = ENNReal.ofReal (C * 2 ^ 8) * (∫⁻ v, ENNReal.ofReal (bkA v)) *
          ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by ring

theorem bk_Ks_measurable (α δ : ℝ) : Measurable (fun u : Pos => ENNReal.ofReal ‖bkKs α δ u‖) := by
  have hK : Measurable (bkKs α δ) := by
    unfold bkKs
    exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (pr_rieszKernel_measurable α) measurable_const
  exact hK.norm.ennreal_ofReal

theorem bk_Kb_measurable (α δ : ℝ) :
    Measurable (fun u : Pos => ENNReal.ofReal (‖bkKb α δ u‖ ^ 2)) := by
  have hK : Measurable (bkKb α δ) := by
    unfold bkKb
    exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      (pr_rieszKernel_measurable α) measurable_const
  exact (hK.norm.pow_const 2).ennreal_ofReal

/-- **Short-range row bound.** Uniformly in `s ∈ [0, T+1]` and `x`,
`∫ |K^s(x - x')| dμ_s(x', v') ≤ K δ` for `0 < δ ≤ 1`, with `K` depending on `α`, `T`, `f` only. -/
theorem bk_Ks_row {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) (hα : IsRieszExponent α)
    (hα2 : α ≤ 2) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal ‖bkKs α δ (x - w.1)‖ ∂(vlasovMeasure f s) ≤
        K * ENNReal.ofReal δ := by
  obtain ⟨c, hc, hw⟩ := bk_weight h
  refine ⟨c * (∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α))),
    ENNReal.mul_lt_top hc (bk_ball_integral_lt_top hα), ?_⟩
  intro δ hδ hδ1 s hs x
  refine (hw s hs _ (bk_Ks_measurable α δ) x).trans ?_
  have hpt : ∀ y : Pos, ENNReal.ofReal ‖bkKs α δ (x - y)‖ * ENNReal.ofReal (bkA y) ≤
      bkBall α δ (x - y) := by
    intro y
    calc ENNReal.ofReal ‖bkKs α δ (x - y)‖ * ENNReal.ofReal (bkA y)
        ≤ bkBall α δ (x - y) * 1 :=
          mul_le_mul' (bk_Ks_le_ball hα δ (x - y)) (ENNReal.ofReal_le_one.2 (bkA_le_one y))
      _ = bkBall α δ (x - y) := mul_one _
  calc c * ∫⁻ y, ENNReal.ofReal ‖bkKs α δ (x - y)‖ * ENNReal.ofReal (bkA y)
      ≤ c * ∫⁻ y, bkBall α δ (x - y) := mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
    _ = c * ∫⁻ u, bkBall α δ u := by
        rw [lintegral_sub_left_eq_self (μ := (volume : Measure Pos)) (bkBall α δ) x]
    _ ≤ c * (ENNReal.ofReal δ * ∫⁻ x in Metric.ball (0 : Pos) 2,
          ENNReal.ofReal (‖x‖ ^ (-α))) :=
        mul_le_mul_of_nonneg_left (bk_ball_lintegral hα hα2 hδ hδ1) zero_le
    _ = c * (∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α))) * ENNReal.ofReal δ := by
        ring

/-- **Long-range row bound.** Uniformly in `s ∈ [0, T+1]` and `x`,
`∫ |K^b(x - x')|² dμ_s(x', v') ≤ K / δ` for `0 < δ ≤ 1`, with `K` depending on `α`, `T`, `f` only. -/
theorem bk_Kb_row {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) (hα : IsRieszExponent α)
    (hα2 : α ≤ 2) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (‖bkKb α δ (x - w.1)‖ ^ 2) ∂(vlasovMeasure f s) ≤
        K * ENNReal.ofReal δ⁻¹ := by
  obtain ⟨c, hc, hw⟩ := bk_weight h
  have hA : ∫⁻ y, ENNReal.ofReal (bkA y) < ⊤ := bkA_integral_lt_top
  refine ⟨c * ((∫⁻ x, bkOutW x) + ∫⁻ y, ENNReal.ofReal (bkA y)),
    ENNReal.mul_lt_top hc (ENNReal.add_lt_top.2 ⟨bk_outW_integral_lt_top, hA⟩), ?_⟩
  intro δ hδ hδ1 s hs x
  refine (hw s hs _ (bk_Kb_measurable α δ) x).trans ?_
  have hpt : ∀ y : Pos, ENNReal.ofReal (‖bkKb α δ (x - y)‖ ^ 2) * ENNReal.ofReal (bkA y) ≤
      bkAnn δ (x - y) + ENNReal.ofReal (bkA y) := by
    intro y
    calc ENNReal.ofReal (‖bkKb α δ (x - y)‖ ^ 2) * ENNReal.ofReal (bkA y)
        ≤ (bkAnn δ (x - y) + bkOut (x - y)) * ENNReal.ofReal (bkA y) :=
          mul_le_mul' (bk_Kb_sq_le hα hα2 hδ (x - y)) le_rfl
      _ = bkAnn δ (x - y) * ENNReal.ofReal (bkA y) + bkOut (x - y) * ENNReal.ofReal (bkA y) :=
          add_mul _ _ _
      _ ≤ bkAnn δ (x - y) + ENNReal.ofReal (bkA y) :=
          add_le_add (mul_le_of_le_one_right zero_le
              (ENNReal.ofReal_le_one.2 (bkA_le_one y)))
            (mul_le_of_le_one_left zero_le (bkOut_le_one _))
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ⁻¹ := by
    have : 1 ≤ δ⁻¹ := by
      have := one_div_le_one_div_of_le hδ hδ1
      simpa using this
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal this
  have hmeasA : Measurable (fun y : Pos => bkAnn δ (x - y)) :=
    (bkAnn_measurable δ).comp (measurable_const.sub measurable_id)
  calc c * ∫⁻ y, ENNReal.ofReal (‖bkKb α δ (x - y)‖ ^ 2) * ENNReal.ofReal (bkA y)
      ≤ c * ∫⁻ y, (bkAnn δ (x - y) + ENNReal.ofReal (bkA y)) :=
        mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
    _ = c * ((∫⁻ u, bkAnn δ u) + ∫⁻ y, ENNReal.ofReal (bkA y)) := by
        rw [lintegral_add_left' hmeasA.aemeasurable,
          lintegral_sub_left_eq_self (μ := (volume : Measure Pos)) (bkAnn δ) x]
    _ ≤ c * (ENNReal.ofReal δ⁻¹ * (∫⁻ x, bkOutW x) +
          ENNReal.ofReal δ⁻¹ * ∫⁻ y, ENNReal.ofReal (bkA y)) :=
        mul_le_mul_of_nonneg_left (add_le_add (bk_annulus_lintegral hδ hδ1)
          (le_mul_of_one_le_left zero_le hone)) zero_le
    _ = c * ((∫⁻ x, bkOutW x) + ∫⁻ y, ENNReal.ofReal (bkA y)) * ENNReal.ofReal δ⁻¹ := by ring

end RieszChaos.Proofs
