module

public import RieszChaos.ProofsB.S5.Counterexample.GaussField
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Differentiability of the Gaussian Riesz field

We prove that `gaussField α` is `C¹` when `1 < α < 2`, with derivative
`gaussFieldDeriv α`.  The proof uses the second-order Taylor estimate for
`K` and explicit ball/annulus integrals of inverse powers.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal

namespace S5Counterexample

open RieszChaos RieszChaos.ProofsB RieszChaos.Geometry

/-- Exact annular integral of the inverse norm for `q > 3`. -/

lemma integral_annulus_rpow_norm_gt_three {q a b : ℝ} (hq : 3 < q)
    (ha : 0 < a) (hab : a < b) :
    (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b}, ‖x‖ ^ (-q) ∂(volume : Measure Pos)) =
      4 * Real.pi * (b ^ (3 - q) - a ^ (3 - q)) / (3 - q) := by
  have hdim : Module.finrank ℝ Pos = 3 := finrank_pos_eq_three
  let S : Set Pos := {x : Pos | a < ‖x‖ ∧ ‖x‖ < b}
  let g : ℝ → ℝ := fun y => if a < y ∧ y < b then y ^ (-q) else 0
  have hSmeas : MeasurableSet S := by
    have h1 : MeasurableSet {x : Pos | a < ‖x‖} :=
      measurableSet_lt measurable_const measurable_norm
    have h2 : MeasurableSet {x : Pos | ‖x‖ < b} :=
      measurableSet_lt measurable_norm measurable_const
    exact h1.inter h2
  have hpoint : ∀ x : Pos, S.indicator (fun x : Pos => ‖x‖ ^ (-q)) x = g ‖x‖ := by
    intro x
    rw [Set.indicator]
    by_cases hx : x ∈ S
    · have hx' : a < ‖x‖ ∧ ‖x‖ < b := hx
      have hpos : 0 < ‖x‖ := lt_trans ha hx'.1
      simp [hx, g, hx', hpos]
    · have hx' : ¬ (a < ‖x‖ ∧ ‖x‖ < b) := fun h => hx h
      simp [hx, g, hx']
  have hrw : (∫ x in S, ‖x‖ ^ (-q) ∂(volume : Measure Pos)) =
      ∫ x : Pos, S.indicator (fun x : Pos => ‖x‖ ^ (-q)) x ∂(volume : Measure Pos) := by
    rw [MeasureTheory.integral_indicator hSmeas]
  rw [hrw]
  simp_rw [hpoint]
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Pos)) g]
  rw [hdim]
  have hrad : (∫ y : ℝ in Set.Ioi 0, (y ^ (3 - 1 : ℕ) : ℝ) • g y) =
      ∫ y : ℝ in Set.Ioo a b, y ^ (2 - q) := by
    have hfun : (fun y : ℝ => (y ^ (3 - 1 : ℕ) : ℝ) • g y) =
        (Set.Ioo a b).indicator (fun y : ℝ => y ^ (2 - q)) := by
      funext y
      by_cases hy : y ∈ Set.Ioo a b
      · have hy0 : 0 < y := lt_trans ha hy.1
        rw [Set.indicator_of_mem hy]
        dsimp [g]
        rw [if_pos ⟨hy.1, hy.2⟩]
        rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
        congr 1
      · rw [Set.indicator_of_notMem hy]
        have hnot : ¬ (a < y ∧ y < b) := fun h => hy ⟨h.1, h.2⟩
        simp [g, hnot]
    have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioo a b = Set.Ioo a b := by
      ext y
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_trans ha h.1, h⟩
    rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Ioo, hset]
  rw [hrad]
  have hIoo : (∫ y : ℝ in Set.Ioo a b, y ^ (2 - q)) =
      ∫ y : ℝ in a..b, y ^ (2 - q) := by
    rw [intervalIntegral.integral_of_le hab.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoo]
  have hnotzero : (2 - q : ℝ) ≠ -1 := by linarith
  have hnotin : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]
    intro h
    have h0 : 0 < a := ha
    linarith [h.1]
  rw [integral_rpow (Or.inr ⟨hnotzero, hnotin⟩)]
  have hcast : (2 - q + 1 : ℝ) = 3 - q := by ring
  rw [hcast]
  rw [volume_real_ball_one_pos]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have h3 : (3 : ℝ) * (4 * Real.pi / 3) = 4 * Real.pi := by ring
  calc
    (3 : ℝ) * (4 * Real.pi / 3 * ((b ^ (3 - q) - a ^ (3 - q)) / (3 - q)))
        = ((3 : ℝ) * (4 * Real.pi / 3)) * ((b ^ (3 - q) - a ^ (3 - q)) / (3 - q)) := by ring
    _ = 4 * Real.pi * (b ^ (3 - q) - a ^ (3 - q)) / (3 - q) := by
      rw [h3]
      ring


/-- Weighted bound on a ball for inverse powers: repeated in a convenient form. -/
lemma setIntegral_gaussPos_mul_rpow_annulus_le (x0 : Pos) {q a b : ℝ}
    (hq0 : 0 < q) (hq3 : 3 < q) (ha : 0 < a) (hab : a < b) :
    (∫ y in {y : Pos | a < ‖x0 - y‖ ∧ ‖x0 - y‖ < b},
        gaussPos y * ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos)) ≤
      gaussPos 0 * (4 * Real.pi * (b ^ (3 - q) - a ^ (3 - q)) / (3 - q)) := by
  let S : Set Pos := {y : Pos | a < ‖x0 - y‖ ∧ ‖x0 - y‖ < b}
  have hSmeas : MeasurableSet S := by
    have h1 : MeasurableSet {y : Pos | a < ‖x0 - y‖} :=
      measurableSet_lt measurable_const ((measurable_const.sub measurable_id).norm)
    have h2 : MeasurableSet {y : Pos | ‖x0 - y‖ < b} :=
      measurableSet_lt ((measurable_const.sub measurable_id).norm) measurable_const
    exact h1.inter h2
  have hmeas_f : Measurable (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q)) := by
    have h1 : Measurable gaussPos := gaussPos_continuous.measurable
    have h2 : Measurable (fun y : Pos => ‖x0 - y‖ ^ (-q)) :=
      ((measurable_const.sub measurable_id).norm).pow_const _
    exact h1.mul h2
  have hbound_f : IntegrableOn (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q)) S volume := by
    have hbase : IntegrableOn (fun y : Pos => gaussPos y * a ^ (-q)) S volume := by
      simpa [IntegrableOn, mul_comm] using
        (gaussPos_integrable.integrableOn).const_mul (a ^ (-q))
    refine hbase.mono' hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSmeas] with y hy
    have hyge : a ≤ ‖x0 - y‖ := le_of_lt hy.1
    have hrpow : ‖x0 - y‖ ^ (-q) ≤ a ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos ha hyge (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussPos_nonneg y)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul_of_nonneg_left hrpow (gaussPos_nonneg y)
  have hbase_int : IntegrableOn (fun y : Pos => ‖x0 - y‖ ^ (-q)) S volume := by
    have hfin : volume S ≠ ⊤ := by
      have hsub : S ⊆ Metric.ball x0 b := by
        intro y hy
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        exact hy.2
      exact ne_top_of_le_ne_top (measure_ball_lt_top (μ := volume)).ne
        (measure_mono hsub)
    have hconst : IntegrableOn (fun _ : Pos => a ^ (-q)) S volume :=
      MeasureTheory.integrableOn_const (μ := volume) (s := S) hfin (by finiteness)
    refine hconst.mono' ((measurable_const.sub measurable_id).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSmeas] with y hy
    have hyge : a ≤ ‖x0 - y‖ := le_of_lt hy.1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos ha hyge (by linarith)
  have hmono : (∫ y in S, gaussPos y * ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos)) ≤
      ∫ y in S, gaussPos 0 * ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos) := by
    refine setIntegral_mono_on hbound_f (hbase_int.const_mul (gaussPos 0)) hSmeas ?_
    intro y hy
    exact mul_le_mul_of_nonneg_right (gaussPos_le_const y)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hch : (∫ y in S, ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos)) =
      ∫ z in {z : Pos | a < ‖z‖ ∧ ‖z‖ < b}, ‖z‖ ^ (-q) ∂(volume : Measure Pos) := by
    have hmp : MeasurePreserving (fun y : Pos => x0 - y) volume volume :=
      Measure.measurePreserving_sub_left volume x0
    have hemb : MeasurableEmbedding (fun y : Pos => x0 - y) :=
      Homeomorph.measurableEmbedding (Homeomorph.subLeft x0)
    have hpre : (fun y : Pos => x0 - y) ⁻¹'
        {z : Pos | a < ‖z‖ ∧ ‖z‖ < b} = S := by
      ext y
      simp [S, norm_sub_rev]
    have h := hmp.setIntegral_preimage_emb hemb
      (fun z : Pos => ‖z‖ ^ (-q)) {z : Pos | a < ‖z‖ ∧ ‖z‖ < b}
    rw [hpre] at h
    exact h
  refine hmono.trans ?_
  rw [integral_const_mul, hch, integral_annulus_rpow_norm_gt_three hq3 ha hab]

/-- The Gaussian tail outside a unit ball is at most its total mass. -/
lemma setIntegral_gaussPos_mul_rpow_compl_le_one (x0 : Pos) {q : ℝ} (hq : 0 ≤ q) :
    (∫ y in {y : Pos | 1 ≤ ‖x0 - y‖},
        gaussPos y * ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos)) ≤ 1 := by
  let S : Set Pos := {y : Pos | 1 ≤ ‖x0 - y‖}
  have hSmeas : MeasurableSet S :=
    measurableSet_le measurable_const ((measurable_const.sub measurable_id).norm)
  have hmeas_f : Measurable (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q)) := by
    have h2 : Measurable (fun y : Pos => ‖x0 - y‖ ^ (-q)) :=
      ((measurable_const.sub measurable_id).norm).pow_const _
    exact gaussPos_continuous.measurable.mul h2
  have hle : (∫ y in S, gaussPos y * ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos)) ≤
      ∫ y in S, gaussPos y ∂(volume : Measure Pos) := by
    refine setIntegral_mono_on ?_ gaussPos_integrable.integrableOn hSmeas ?_
    · refine (gaussPos_integrable.integrableOn).mono' hmeas_f.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hSmeas] with y hy
      have hy1 : 1 ≤ ‖x0 - y‖ := hy
      have hrpow : ‖x0 - y‖ ^ (-q) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (gaussPos_nonneg y)
        (Real.rpow_nonneg (norm_nonneg _) _))]
      calc gaussPos y * ‖x0 - y‖ ^ (-q) ≤ gaussPos y * 1 :=
            mul_le_mul_of_nonneg_left hrpow (gaussPos_nonneg y)
        _ = gaussPos y := mul_one _
    · intro y hy
      have hy1 : 1 ≤ ‖x0 - y‖ := hy
      have hrpow : ‖x0 - y‖ ^ (-q) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
      calc gaussPos y * ‖x0 - y‖ ^ (-q) ≤ gaussPos y * 1 :=
            mul_le_mul_of_nonneg_left hrpow (gaussPos_nonneg y)
        _ = gaussPos y := mul_one _
  refine hle.trans ?_
  have htail : (∫ y in S, gaussPos y ∂(volume : Measure Pos)) ≤
      ∫ y : Pos, gaussPos y ∂(volume : Measure Pos) :=
    setIntegral_le_integral gaussPos_integrable (Filter.Eventually.of_forall gaussPos_nonneg)
  simpa [gaussPos_integral] using htail


lemma integrable_gaussPos_mul_normK {α : ℝ} (hα : IsRieszExponent α) (y0 : Pos) :
    Integrable (fun y : Pos => gaussPos y * ‖rieszKernel α (y0 - y)‖)
      (volume : Measure Pos) := by
  have h := (gaussField_integrand_integrable hα y0).norm
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  change ‖gaussPos y • rieszKernel α (y0 - y)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]

lemma integrable_gaussPos_mul_normDK {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (y0 : Pos) :
    Integrable (fun y : Pos => gaussPos y * ‖DKsmooth α (y0 - y)‖)
      (volume : Measure Pos) := by
  have h := (gaussFieldDeriv_integrand_integrable hα1 hα2 y0).norm
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  change ‖gaussPos y • DKsmooth α (y0 - y)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]

lemma setIntegral_ball_gaussPos_normK_le {α : ℝ} (hα : IsRieszExponent α)
    (y0 : Pos) {r : ℝ} (hr : 0 < r) :
    (∫ y in Metric.ball y0 r, gaussPos y * ‖rieszKernel α (y0 - y)‖
        ∂(volume : Measure Pos)) ≤
      gaussPos 0 * (4 * Real.pi * r ^ (3 - α) / (3 - α)) := by
  have hmono : (∫ y in Metric.ball y0 r,
      gaussPos y * ‖rieszKernel α (y0 - y)‖ ∂(volume : Measure Pos)) ≤
      ∫ y in Metric.ball y0 r, gaussPos y * ‖y0 - y‖ ^ (-α)
        ∂(volume : Measure Pos) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_ball ?_
    · exact (integrable_gaussPos_mul_normK hα y0).integrableOn
    · exact (integrable_gaussPos_mul_rpow_sub hα.pos.le hα.lt_three y0).integrableOn
    · intro y hy
      exact mul_le_mul_of_nonneg_left (norm_rieszKernel_le_rpow hα.pos (y0 - y))
        (gaussPos_nonneg y)
  exact hmono.trans (setIntegral_gaussPos_mul_rpow_le_ball y0 hα.pos hα.lt_three hr)

lemma setIntegral_ball_gaussPos_normDK_le {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (y0 : Pos) {r : ℝ} (hr : 0 < r) :
    (∫ y in Metric.ball y0 r, gaussPos y * ‖DKsmooth α (y0 - y)‖
        ∂(volume : Measure Pos)) ≤
      gaussPos 0 * ((2 + α) * (4 * Real.pi * r ^ (2 - α) / (2 - α))) := by
  have hq2 : 0 < 1 + α := by linarith
  have hq3 : 1 + α < 3 := by linarith
  have hmono : (∫ y in Metric.ball y0 r,
      gaussPos y * ‖DKsmooth α (y0 - y)‖ ∂(volume : Measure Pos)) ≤
      ∫ y in Metric.ball y0 r, gaussPos y * ((2 + α) * ‖y0 - y‖ ^ (-(1 + α)))
        ∂(volume : Measure Pos) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_ball ?_
    · exact (integrable_gaussPos_mul_normDK hα1 hα2 y0).integrableOn
    · have hbase : IntegrableOn (fun y : Pos => gaussPos y * ‖y0 - y‖ ^ (-(1 + α)))
          (Metric.ball y0 r) volume :=
        (integrable_gaussPos_mul_rpow_sub hq2.le hq3 y0).integrableOn
      refine (hbase.const_mul (2 + α)).congr (Filter.Eventually.of_forall fun y => ?_)
      ring
    · intro y hy
      exact mul_le_mul_of_nonneg_left (norm_DKsmooth_le hα1 (y0 - y))
        (gaussPos_nonneg y)
  refine hmono.trans ?_
  have hfun : (fun y : Pos => gaussPos y * ((2 + α) * ‖y0 - y‖ ^ (-(1 + α)))) =
      fun y : Pos => (2 + α) * (gaussPos y * ‖y0 - y‖ ^ (-(1 + α))) := by
    funext y; ring
  rw [hfun, integral_const_mul]
  have hball := setIntegral_gaussPos_mul_rpow_le_ball y0 hq2 hq3 hr
  have hexp : 3 - (1 + α) = 2 - α := by ring
  rw [hexp] at hball
  calc (2 + α) * (∫ y in Metric.ball y0 r,
          gaussPos y * ‖y0 - y‖ ^ (-(1 + α)) ∂(volume : Measure Pos))
      ≤ (2 + α) * (gaussPos 0 * (4 * Real.pi * r ^ (2 - α) / (2 - α))) :=
        mul_le_mul_of_nonneg_left hball (by linarith)
    _ = gaussPos 0 * ((2 + α) * (4 * Real.pi * r ^ (2 - α) / (2 - α))) := by ring

lemma measurable_gaussPos_mul_rpow_sub (x0 : Pos) (q : ℝ) :
    Measurable (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q)) := by
  have h1 : Measurable gaussPos := gaussPos_continuous.measurable
  have h2 : Measurable (fun y : Pos => ‖x0 - y‖ ^ (-q)) :=
    ((measurable_const.sub measurable_id).norm).pow_const _
  exact h1.mul h2

/-- Integrability away from the singularity: `gaussPos(y) |x-y|^{-q}` is
integrable on `{a ≤ |x-y|}` for any `a > 0` and `q > 0` (even when `q ≥ 3`). -/
lemma integrableOn_gaussPos_mul_rpow_ge (x0 : Pos) {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    IntegrableOn (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q))
      {y : Pos | a ≤ ‖x0 - y‖} volume := by
  let S : Set Pos := {y : Pos | a ≤ ‖x0 - y‖}
  let B : Set Pos := Metric.ball x0 1
  have hSmeas : MeasurableSet S :=
    measurableSet_le measurable_const ((measurable_const.sub measurable_id).norm)
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hmeas_f : Measurable (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q)) :=
    measurable_gaussPos_mul_rpow_sub x0 q
  have hpart1 : IntegrableOn (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q))
      (S ∩ B) volume := by
    have hfin : volume (S ∩ B) ≠ ⊤ := by
      have hsub : S ∩ B ⊆ B := Set.inter_subset_right
      exact ne_top_of_le_ne_top (measure_ball_lt_top (μ := volume)).ne (measure_mono hsub)
    have hconst : IntegrableOn (fun _ : Pos => gaussPos 0 * a ^ (-q))
        (S ∩ B) volume :=
      MeasureTheory.integrableOn_const (μ := volume) (s := S ∩ B) hfin (by finiteness)
    refine hconst.mono' hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hSmeas.inter hBmeas)] with y hy
    have hyS : a ≤ ‖x0 - y‖ := hy.1
    have hrpow : ‖x0 - y‖ ^ (-q) ≤ a ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos ha hyS (by linarith)
    have hg : gaussPos y ≤ gaussPos 0 := gaussPos_le_const y
    rw [Real.norm_of_nonneg (mul_nonneg (gaussPos_nonneg y)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    calc gaussPos y * ‖x0 - y‖ ^ (-q) ≤ gaussPos 0 * ‖x0 - y‖ ^ (-q) :=
          mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ gaussPos 0 * a ^ (-q) :=
          mul_le_mul_of_nonneg_left hrpow (gaussPos_nonneg 0)
  have hpart2 : IntegrableOn (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q))
      (S ∩ Bᶜ) volume := by
    refine gaussPos_integrable.integrableOn.mono' hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hSmeas.inter hBmeas.compl)] with y hy
    have hyB : y ∉ Metric.ball x0 1 := hy.2
    have hdist : 1 ≤ ‖x0 - y‖ := by
      have hnot : ¬ dist y x0 < 1 := by simpa [B, Metric.mem_ball] using hyB
      have hdist' : 1 ≤ dist y x0 := le_of_not_gt hnot
      simpa [dist_eq_norm, norm_sub_rev] using hdist'
    have hrpow : ‖x0 - y‖ ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdist (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussPos_nonneg y)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    calc gaussPos y * ‖x0 - y‖ ^ (-q) ≤ gaussPos y * 1 :=
          mul_le_mul_of_nonneg_left hrpow (gaussPos_nonneg y)
      _ = gaussPos y := mul_one _
  have hunion : IntegrableOn (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q))
      ((S ∩ B) ∪ (S ∩ Bᶜ)) volume := hpart1.union hpart2
  have hset : (S ∩ B) ∪ (S ∩ Bᶜ) = S := by
    ext y
    by_cases hy : y ∈ B <;> simp [hy]
  rwa [hset] at hunion


end S5Counterexample
