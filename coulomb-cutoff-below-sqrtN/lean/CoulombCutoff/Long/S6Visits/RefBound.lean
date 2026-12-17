module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.Bounds
public import CoulombCutoff.Long.S3Shift.TwoAux
public import CoulombCutoff.Long.S6Visits.Cylinders
public import CoulombCutoff.Long.S2Law.VPLongDatum

/-!
# Pointwise bound and normalisation of the reference density (rev3 §6.1, auxiliary)

Auxiliary to `endpoint_prob_le`, `slow_prob_le` and the concentration statements of rev3 §6.1
(B.6.4-B.6.5). From `eq:score` (`g_t ≤ C W_t`, `referenceDensity_bounds`) and `eq:weight`
(`W_t ≲ ⟨v⟩^{-n}`, `weight_bound`): the reference measure `μ_s = g_s dz` is a probability measure
and `0 ≤ g_s(z) ≤ K ⟨v⟩^{-n}` for `s ∈ [0, T]`, `N ≥ 2`, with `K` depending only on the data.
Not printed in the paper (used implicitly as "bounded phase density").

Main declarations: `visitRef_bounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The reference measure `μ_s` is a probability measure and `g_s ≤ K ⟨v⟩^{-n}`
(rev3 `eq:score`, `eq:weight`; auxiliary to B.6.4-B.6.5). -/
theorem visitRef_bounds :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ K : ℝ, 0 < K ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) ∧
      ∀ z : Phase, 0 ≤ referenceDensity ϕ Cg W fin φ N s z ∧
        referenceDensity ϕ Cg W fin φ N s z ≤ K * angleBr z.2 ^ (-n) := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cw, hCw0, hCw⟩ := weight_bound ω hD.sign T hD.time_pos W n fin hD.datum
  obtain ⟨Cr, Cs, Csα, hR⟩ :=
    referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier hD.mollifierConstant
  refine ⟨|Cr| * (Cw * Cw) + 1, by positivity, fun f φ hsol N hN s hs => ?_⟩
  have hs' : s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨-, -, hRt⟩ := hR f hsol.solution hsol.initial φ hsol.characteristic N hN
  obtain ⟨-, hpos, hint1, -, -, -, hW, -, -⟩ := hRt s hs'
  refine ⟨vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint1, fun z => ⟨(hpos z).le, ?_⟩⟩
  have h3 : 0 ≤ ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N s) z‖ := norm_nonneg _
  have h4 : 0 ≤ referenceDensity ϕ Cg W fin φ N s z *
      ‖score (referenceDensity ϕ Cg W fin φ N) s z‖ ^ 2 := by
    have := (hpos z).le
    positivity
  have h2 : referenceDensity ϕ Cg W fin φ N s z ≤ Cr * transportedWeight W φ s z := by
    have := hW z
    linarith
  obtain ⟨-, hwb1, hwb2⟩ := hCw f hsol.solution hsol.initial φ hsol.characteristic s hs' z.1 z.2
  have hWt : transportedWeight W φ s z ≤ Cw * (Cw * angleBr z.2 ^ (-n)) := by
    unfold transportedWeight
    have := mul_le_mul_of_nonneg_left hwb2 hCw0.le
    exact (by simpa using hwb1 : W (φ 0 s z) ≤ Cw * W (z.1 - s • z.2, z.2)).trans this
  have hWpos : 0 ≤ transportedWeight W φ s z := (hD.datum.W_pos _).le
  have hang : 0 ≤ angleBr z.2 ^ (-n) := by
    unfold angleBr; positivity
  calc referenceDensity ϕ Cg W fin φ N s z ≤ Cr * transportedWeight W φ s z := h2
    _ ≤ |Cr| * transportedWeight W φ s z := by gcongr; exact le_abs_self _
    _ ≤ |Cr| * (Cw * (Cw * angleBr z.2 ^ (-n))) := by gcongr
    _ = |Cr| * (Cw * Cw) * angleBr z.2 ^ (-n) := by ring
    _ ≤ (|Cr| * (Cw * Cw) + 1) * angleBr z.2 ^ (-n) := by nlinarith

/-- Mass of a box `A × B` under a density bounded by `K ⟨v⟩^{-n}` (auxiliary; B.6.4). -/
theorem visitRef_box_le {g : Phase → ℝ} {K n : ℝ}
    (hg : ∀ z : Phase, g z ≤ K * angleBr z.2 ^ (-n)) {A B : Set Pos}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume.withDensity (fun z => ENNReal.ofReal (g z)) (A ×ˢ B) ≤
      volume A * ∫⁻ v in B, ENNReal.ofReal (K * angleBr v ^ (-n)) := by
  have hm : Measurable (fun v : Pos => ENNReal.ofReal (K * angleBr v ^ (-n))) := by
    refine Measurable.ennreal_ofReal ?_
    have : Continuous (fun v : Pos => angleBr v) := by unfold angleBr; fun_prop
    exact (this.measurable.pow_const _).const_mul _
  rw [withDensity_apply _ (hA.prod hB)]
  calc ∫⁻ z in A ×ˢ B, ENNReal.ofReal (g z)
      ≤ ∫⁻ z in A ×ˢ B, ENNReal.ofReal (K * angleBr z.2 ^ (-n)) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hg z)
    _ = volume A * ∫⁻ v in B, ENNReal.ofReal (K * angleBr v ^ (-n)) := by
        have hm2 : Measurable (fun z : Pos × Pos => ENNReal.ofReal (K * angleBr z.2 ^ (-n))) :=
          hm.comp measurable_snd
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hm2.aemeasurable]
        simp only [lintegral_const]
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]

/-- `|B_r(x)| = r³ |B_1|` in `ℝ³` (auxiliary; closed balls). -/
theorem visitRef_vol_closedBall (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ 3 * (volume (Metric.ball (0 : Pos) 1)).toReal) := by
  rw [Measure.addHaar_closedBall volume x hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- `|B_r(x)| = r³ |B_1|` in `ℝ³` (auxiliary; open balls). -/
theorem visitRef_vol_ball (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) =
      ENNReal.ofReal (r ^ 3 * (volume (Metric.ball (0 : Pos) 1)).toReal) := by
  rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

end CoulombCutoff
