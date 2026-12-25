module

public import RieszChaos.ProofsB.N2.N2RowAux
public import RieszChaos.ProofsB.N2Deriv.N2DerivRowMain
public import RieszChaos.ProofsB.ShlM2
public import RieszChaos.ProofsB.DensityBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# N2: force-weighted visit and shell bounds

This file defines the Riesz force weight `|K(x - x')|` and proves the
force-weighted convolution and two-time visit estimates used for the
force-weighted row and column bounds of `A`, `LU` and `∂_v A`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- The norm of the Riesz force between the positions of two phase points. -/
noncomputable def forceWeight (α : ℝ) (z w : Phase) : ℝ :=
  ‖rieszKernel α (position z - position w)‖

lemma forceWeight_nonneg (α : ℝ) (z w : Phase) : 0 ≤ forceWeight α z w :=
  norm_nonneg _

lemma forceWeight_comm (α : ℝ) (z w : Phase) : forceWeight α z w = forceWeight α w z := by
  unfold forceWeight
  rw [show position w - position z = -(position z - position w) by abel, rieszKernel_neg, norm_neg]

/-- Norm of the Riesz kernel is integrable on the unit ball in `ℝ³`. -/
lemma integrableOn_rieszKernel_norm_ball {α : ℝ} (hα0 : 0 < α) (hα3 : α < 3) :
    IntegrableOn (fun u : Pos => ‖rieszKernel α u‖) (Metric.ball (0 : Pos) 1) volume := by
  have hfin : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hdim : 1 ≤ Module.finrank ℝ Pos := by rw [hfin]; norm_num
  have hmeas : AEStronglyMeasurable (fun u : Pos => ‖rieszKernel α u‖)
      (volume : Measure Pos) :=
    (pr_rieszKernel_measurable α).norm.aestronglyMeasurable
  refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos))
    (f := fun u : Pos => ‖rieszKernel α u‖) (C := 1) (α := α) (r := 1)
    hdim (by rw [hfin]; exact hα3) ?_ hmeas
  filter_upwards with u
  by_cases hu : u = 0
  · subst u
    have h0 : (0 : ℝ) ^ (-α) = 0 := Real.zero_rpow (by linarith : -α ≠ 0)
    simp [rieszKernel_zero, h0]
  · rw [norm_rieszKernel α hu, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _), one_mul]

/-- The shifted Riesz kernel is integrable on any unit spatial ball, with a
uniform integral bound. -/
lemma integral_ball_rieszKernel_norm_le {α : ℝ} (hα0 : 0 < α) (hα3 : α < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      IntegrableOn (fun y : Pos => ‖rieszKernel α (x - y)‖) (Metric.ball x 1) volume ∧
        ∫ y in Metric.ball x 1, ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos) ≤ C := by
  let C : ℝ := ∫ u in Metric.ball (0 : Pos) 1, ‖rieszKernel α u‖ ∂(volume : Measure Pos)
  have hC0 : 0 ≤ C := integral_nonneg fun u => norm_nonneg _
  refine ⟨C, hC0, fun x => ?_⟩
  have hmp : MeasurePreserving (fun y : Pos => x - y) (volume : Measure Pos) volume :=
    Measure.measurePreserving_sub_left volume x
  have emb : MeasurableEmbedding (fun y : Pos => x - y) :=
    (Homeomorph.subLeft x).measurableEmbedding
  have hpre : (fun y : Pos => x - y) ⁻¹' (Metric.ball (0 : Pos) 1) = Metric.ball x 1 := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hset := hmp.setIntegral_preimage_emb emb (fun u : Pos => ‖rieszKernel α u‖)
    (Metric.ball (0 : Pos) 1)
  rw [hpre] at hset
  have hfun : (fun y : Pos => ‖rieszKernel α (x - y)‖) =
      (fun u : Pos => ‖rieszKernel α u‖) ∘ (fun y : Pos => x - y) := rfl
  have hEq : (∫ y in Metric.ball x 1, ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos)) = C := by
    simpa [C, Function.comp_def] using hset
  have hint_comp : IntegrableOn ((fun u : Pos => ‖rieszKernel α u‖) ∘ (fun y : Pos => x - y))
      ((fun y : Pos => x - y) ⁻¹' (Metric.ball (0 : Pos) 1)) volume :=
    (hmp.integrableOn_comp_preimage emb).2 (integrableOn_rieszKernel_norm_ball (α := α) hα0 hα3)
  rw [hpre] at hint_comp
  have hint : IntegrableOn (fun y : Pos => ‖rieszKernel α (x - y)‖) (Metric.ball x 1) volume := by
    simpa [Function.comp_def] using hint_comp
  exact ⟨hint, hEq.le⟩

/-- Force-weighted convolution bound: for every fixed spatial point, the
`|K(x - x')|` is integrable against the Vlasov marginal with a uniform bound. -/
lemma force_weight_conv_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hα0 : 0 < α) (hα3 : α < 3)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun z : Phase => ‖rieszKernel α (x - position z)‖) (vlasovMeasure f s) ∧
        (∫ z : Phase, ‖rieszKernel α (x - position z)‖ ∂(vlasovMeasure f s)) ≤ C := by
  let hC2 : C2Profile α T f := hbase.toC2
  obtain ⟨M, hM0, hM⟩ := densityPackage_spatialDensity_uniform_bound hC2
  obtain ⟨Cb, hCb0, hball⟩ := integral_ball_rieszKernel_norm_le (α := α) hα0 hα3
  let C : ℝ := M * Cb + 1
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun s hs x => ?_⟩
  have hρ_int : Integrable (spatialDensity f s) (volume : Measure Pos) :=
    densityPackage_spatialDensity_integrable hC2 hs
  have hρ_nonneg : ∀ y : Pos, 0 ≤ spatialDensity f s y := fun y =>
    densityPackage_spatialDensity_nonneg hC2 hs y
  have hρ_le : ∀ y : Pos, spatialDensity f s y ≤ M := by
    intro y
    have h := hM s hs y
    rwa [abs_of_nonneg (hρ_nonneg y)] at h
  have hρ_cont : Continuous (spatialDensity f s) := spatialDensity_continuous hC2 hs
  have hfs_meas : Measurable (f s) := (hbase.schwartz.contDiff s hs).continuous.measurable
  have hK_phase : Measurable (fun z : Phase => ‖rieszKernel α (x - position z)‖) := by
    have hpos : Measurable (fun z : Phase => position z) := measurable_fst
    exact (((pr_rieszKernel_measurable α).comp (measurable_const.sub hpos)).norm)
  let B : Set Pos := Metric.ball x 1
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hKB : IntegrableOn (fun y : Pos => ‖rieszKernel α (x - y)‖) B volume :=
    (hball x).1
  have hKind : Integrable (Set.indicator B (fun y : Pos => ‖rieszKernel α (x - y)‖)) volume :=
    (integrable_indicator_iff hBmeas).2 hKB
  let Gmaj : Pos → ℝ := fun y =>
    M * Set.indicator B (fun y : Pos => ‖rieszKernel α (x - y)‖) y + spatialDensity f s y
  have hGmaj_int : Integrable Gmaj (volume : Measure Pos) :=
    (hKind.const_mul M).add hρ_int
  have hK_y_meas : Measurable (fun y : Pos => ‖rieszKernel α (x - y)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)).norm
  have hprod_spatial_meas : Measurable
      (fun y : Pos => spatialDensity f s y * ‖rieszKernel α (x - y)‖) :=
    hρ_cont.measurable.mul hK_y_meas
  have hprod_spatial_le : (fun y : Pos => spatialDensity f s y * ‖rieszKernel α (x - y)‖) ≤ Gmaj := by
    intro y
    have hρnn := hρ_nonneg y
    have hKnn : 0 ≤ ‖rieszKernel α (x - y)‖ := norm_nonneg _
    by_cases hy : y ∈ B
    · have hle : spatialDensity f s y * ‖rieszKernel α (x - y)‖ ≤
          M * ‖rieszKernel α (x - y)‖ :=
        mul_le_mul_of_nonneg_right (hρ_le y) hKnn
      simp only [Gmaj, Set.indicator_of_mem hy]
      linarith
    · have hnorm : 1 ≤ ‖x - y‖ := by
        have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
        have hdeq : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
        rw [hdeq] at hnot
        exact le_of_not_gt hnot
      have hne : x - y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm
        norm_num at hnorm
      have hKle : ‖rieszKernel α (x - y)‖ ≤ 1 := by
        rw [norm_rieszKernel α hne]
        exact Real.rpow_le_one_of_one_le_of_nonpos hnorm (by linarith)
      have hmul : spatialDensity f s y * ‖rieszKernel α (x - y)‖ ≤ spatialDensity f s y := by
        calc spatialDensity f s y * ‖rieszKernel α (x - y)‖
            ≤ spatialDensity f s y * 1 :=
              mul_le_mul_of_nonneg_left hKle hρnn
          _ = spatialDensity f s y := mul_one _
      simp only [Gmaj, Set.indicator_of_notMem hy, mul_zero, zero_add]
      exact hmul
  have hprod_spatial_pt : ∀ y : Pos,
      ‖spatialDensity f s y * ‖rieszKernel α (x - y)‖‖ ≤ Gmaj y := by
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ_nonneg y) (norm_nonneg _))]
    exact hprod_spatial_le y
  have hprod_spatial_int : Integrable
      (fun y : Pos => spatialDensity f s y * ‖rieszKernel α (x - y)‖) volume :=
    Integrable.mono' hGmaj_int hprod_spatial_meas.aestronglyMeasurable
      (Eventually.of_forall hprod_spatial_pt)
  have houter_eq : (fun y : Pos => ∫ v : Pos,
      ‖f s (y, v) * ‖rieszKernel α (x - y)‖‖ ∂(volume : Measure Pos)) =
      fun y : Pos => spatialDensity f s y * ‖rieszKernel α (x - y)‖ := by
    funext y
    have hslice : Integrable (fun v : Pos => f s (y, v)) (volume : Measure Pos) :=
      hbase.classical.spatialDensity_integrable s hs y
    calc (∫ v : Pos, ‖f s (y, v) * ‖rieszKernel α (x - y)‖‖ ∂(volume : Measure Pos))
        = ∫ v : Pos, f s (y, v) * ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos) := by
          refine integral_congr_ae ?_
          filter_upwards with v
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (hbase.positive s hs (y, v)).le (norm_nonneg _))]
      _ = (∫ v : Pos, f s (y, v) ∂(volume : Measure Pos)) * ‖rieszKernel α (x - y)‖ := by
          rw [integral_mul_const]
      _ = spatialDensity f s y * ‖rieszKernel α (x - y)‖ := rfl
  have hinner : ∀ᵐ y : Pos ∂(volume : Measure Pos),
      Integrable (fun v : Pos => f s (y, v) * ‖rieszKernel α (x - y)‖) (volume : Measure Pos) := by
    filter_upwards with y
    exact (hbase.classical.spatialDensity_integrable s hs y).mul_const _
  have hprod_prod : Integrable
      (fun z : Phase => f s z * ‖rieszKernel α (x - position z)‖)
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    have hmeas_phase : Measurable
        (fun z : Phase => f s z * ‖rieszKernel α (x - position z)‖) :=
      hfs_meas.mul hK_phase
    exact (integrable_prod_iff hmeas_phase.aestronglyMeasurable).2
      ⟨hinner, by
        have houter_target : (fun x₁ : Pos => ∫ y : Pos,
            ‖f s (x₁, y) * ‖rieszKernel α (x - position (x₁, y))‖‖ ∂(volume : Measure Pos))
            = fun y : Pos => spatialDensity f s y * ‖rieszKernel α (x - y)‖ := by
          funext y
          simpa [position] using congrFun houter_eq y
        rw [houter_target]
        exact hprod_spatial_int⟩
  have hprod_vol_int : Integrable
      (fun z : Phase => f s z * ‖rieszKernel α (x - position z)‖) (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    exact hprod_prod
  have hK_vlasov_int : Integrable (fun z : Phase => ‖rieszKernel α (x - position z)‖)
      (vlasovMeasure f s) := by
    refine (densityPackage_vlasov_integrable_iff hC2 hs
      (fun z : Phase => ‖rieszKernel α (x - position z)‖)).2 ?_
    simpa [smul_eq_mul] using hprod_vol_int
  refine ⟨hK_vlasov_int, ?_⟩
  rw [densityPackage_vlasov_integral hC2 hs (fun z : Phase => ‖rieszKernel α (x - position z)‖)]
  have hsmul : (fun z : Phase => f s z • ‖rieszKernel α (x - position z)‖) =
      fun z : Phase => f s z * ‖rieszKernel α (x - position z)‖ := by
    funext z; rw [smul_eq_mul]
  rw [hsmul]
  have hvol_eq : (∫ z : Phase, f s z * ‖rieszKernel α (x - position z)‖ ∂(volume : Measure Phase))
      = ∫ y : Pos, spatialDensity f s y * ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos) := by
    rw [Measure.volume_eq_prod]
    have hprod_prod' : Integrable
        (fun z : Phase => f s z * ‖rieszKernel α (x - position z)‖)
        ((volume : Measure Pos).prod (volume : Measure Pos)) := hprod_prod
    rw [MeasureTheory.integral_prod _ hprod_prod']
    congr 1
    funext y
    have hslice : Integrable (fun v : Pos => f s (y, v)) (volume : Measure Pos) :=
      hbase.classical.spatialDensity_integrable s hs y
    calc (∫ v : Pos, f s (y, v) * ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos))
        = (∫ v : Pos, f s (y, v) ∂(volume : Measure Pos)) * ‖rieszKernel α (x - y)‖ := by
          rw [integral_mul_const]
      _ = spatialDensity f s y * ‖rieszKernel α (x - y)‖ := rfl
  rw [hvol_eq]
  have hmono := integral_mono hprod_spatial_int hGmaj_int hprod_spatial_le
  refine hmono.trans ?_
  have hGmaj_eval : (∫ y : Pos, Gmaj y ∂(volume : Measure Pos)) =
      M * (∫ y in B, ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos)) + 1 := by
    dsimp only [Gmaj]
    rw [integral_add (hKind.const_mul M) hρ_int, integral_const_mul,
      ← integral_indicator hBmeas (μ := (volume : Measure Pos))]
    rw [densityPackage_spatialDensity_integral_eq_one hC2 hframe hs]
  rw [hGmaj_eval]
  have hball_le : (∫ y in B, ‖rieszKernel α (x - y)‖ ∂(volume : Measure Pos)) ≤ Cb :=
    (hball x).2
  nlinarith [hM0, hCb0]

/-- **Force-weighted two-time shell/visit bound** (`eq:weighted`):
for fixed first phase and radius `a`, the integral of `|K(x - x')|` over
relative positions at time `s + u` of size at most `a` is bounded by
`C a^3 (a + u)^{-2+d}`. -/
lemma weighted_visit_le {α T d : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α)
    (hd : d < 1 / 2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u ∈ Set.Icc (0 : ℝ) h₁,
        ∀ a : ℝ, 0 < a → a ≤ h₁ → ∀ p : Phase,
          Integrable (fun x : Phase => forceWeight α p x *
              Set.indicator {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ a}
                (fun _ => (1 : ℝ)) x) (vlasovMeasure f s) ∧
            (∫ x : Phase, forceWeight α p x *
                Set.indicator {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ a}
                  (fun _ => (1 : ℝ)) x ∂(vlasovMeasure f s)) ≤
              C * a ^ 3 * (a + u) ^ (-2 + d) := by
  have hα0 : 0 < α := by linarith
  have hα3 : α < 3 := by linarith
  obtain ⟨h0, hh0pos, C0, hC00, hM2⟩ :=
    shl_M2_weighted (χ := fun _ : ℝ => (0 : ℝ)) hα1 hα2 hd0 hdα hd (f := f) (Φ := Φ)
      hbase hframe
  obtain ⟨Cconv, hCconv0, hconv⟩ := force_weight_conv_le (α := α) (T := T)
    (f := f) (Φ := Φ) hα0 hα3 hbase hframe
  set h₁ : ℝ := min h0 (1 / 4) with hh₁def
  have hh₁pos : 0 < h₁ := lt_min hh0pos (by norm_num)
  have hh₁le0 : h₁ ≤ h0 := min_le_left _ _
  have hh₁le14 : h₁ ≤ 1 / 4 := min_le_right _ _
  refine ⟨h₁, hh₁pos, 2 * C0, by positivity, ?_⟩
  intro s hs u hu a ha hah p
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hrI : s + u ∈ profileTimeInterval T := by
    refine ⟨by linarith [hs.1, hu.1], ?_⟩
    linarith [hs.2, hu.2, hh₁le14]
  have hu0 : 0 ≤ u := hu.1
  have huh0 : u ≤ h0 := le_trans hu.2 hh₁le0
  have hah0 : a / 2 ≤ h0 := by linarith [hah, hh₁le0, ha.le]
  have hM2app := hM2 (a / 2) h0 s u (by positivity) hah0 hh0pos le_rfl hs hu0 huh0
    (position p) p
  let E : Set Phase := {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ a}
  let g : Phase → ℝ := fun x : Phase =>
    forceWeight α p x * Set.indicator E (fun _ => (1 : ℝ)) x
  change Integrable g (vlasovMeasure f s) ∧
    (∫ x : Phase, g x ∂(vlasovMeasure f s)) ≤
      (2 * C0) * a ^ 3 * (a + u) ^ (-2 + d)
  have hEmeas : MeasurableSet E :=
    measurableSet_relPos_row hframe hrI hsI p a
  have hKint : Integrable (fun x : Phase => forceWeight α p x) (vlasovMeasure f s) := by
    have h := (hconv s hsI (position p)).1
    simpa [forceWeight] using h
  have hKrev_meas : Measurable
      (fun x : Phase => ‖rieszKernel α (position x - position p)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).norm
  have hg_eq : g = Set.indicator E
      (fun x : Phase => ‖rieszKernel α (position x - position p)‖) := by
    funext x
    simp only [g]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      simp only [mul_one]
      rw [forceWeight_comm]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hG_meas : Measurable (Set.indicator E
      (fun x : Phase => ‖rieszKernel α (position x - position p)‖)) :=
    hKrev_meas.indicator hEmeas
  have hg_int : Integrable g (vlasovMeasure f s) := by
    rw [hg_eq]
    refine Integrable.mono' hKint hG_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hcomm : forceWeight α p x = ‖rieszKernel α (position x - position p)‖ := by
        rw [forceWeight_comm]
        rfl
      rw [← hcomm]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact forceWeight_nonneg α p x
  have hg_nonneg : ∀ x : Phase, 0 ≤ g x := by
    intro x
    exact mul_nonneg (forceWeight_nonneg α p x)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _)
  have hEeq : E = {x : Phase |
      ‖position (Φ (s + u) s p) - position (Φ (s + u) s x)‖ ≤ 2 * (a / 2)} := by
    rw [show 2 * (a / 2) = a by ring]
    ext x
    simp [E, relPos]
  have hlint_congr : (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂(vlasovMeasure f s)) =
      ∫⁻ x : Phase, ENNReal.ofReal
        (Set.indicator {x : Phase |
          ‖position (Φ (s + u) s p) - position (Φ (s + u) s x)‖ ≤ 2 * (a / 2)}
          (fun x => ‖rieszKernel α (position x - position p)‖) x)
        ∂(vlasovMeasure f s) := by
    apply lintegral_congr_ae
    filter_upwards with x
    congr 1
    rw [hg_eq, hEeq]
  have hlint_bound : (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂(vlasovMeasure f s)) ≤
      ENNReal.ofReal (C0 * (a / 2) ^ 3 * (a / 2 + u) ^ (-2 + d)) := by
    rw [hlint_congr]
    exact hM2app
  have hR0 : 0 ≤ C0 * (a / 2) ^ 3 * (a / 2 + u) ^ (-2 + d) := by
    have hpow : 0 ≤ (a / 2 + u) ^ (-2 + d) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  have htoReal : (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂(vlasovMeasure f s)).toReal ≤
      C0 * (a / 2) ^ 3 * (a / 2 + u) ^ (-2 + d) :=
    ENNReal.toReal_le_of_le_ofReal hR0 hlint_bound
  refine ⟨hg_int, ?_⟩
  have hInt_nonneg : 0 ≤ ∫ x : Phase, g x ∂(vlasovMeasure f s) :=
    integral_nonneg hg_nonneg
  calc (∫ x : Phase, g x ∂(vlasovMeasure f s))
      = (ENNReal.ofReal (∫ x : Phase, g x ∂(vlasovMeasure f s))).toReal :=
        (ENNReal.toReal_ofReal hInt_nonneg).symm
    _ = (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂(vlasovMeasure f s)).toReal := by
        rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg)]
    _ ≤ C0 * (a / 2) ^ 3 * (a / 2 + u) ^ (-2 + d) := htoReal
    _ ≤ (2 * C0) * a ^ 3 * (a + u) ^ (-2 + d) := by
        have hrneg : -2 + d ≤ 0 := by linarith
        have hpos4 : 0 < (a + u) / 4 := by positivity
        have hle : (a / 2 + u) ^ (-2 + d) ≤ ((a + u) / 4) ^ (-2 + d) :=
          Real.rpow_le_rpow_of_nonpos hpos4 (by linarith) hrneg
        have hdiv : ((a + u) / 4) ^ (-2 + d) =
            ((1 / 4 : ℝ) ^ (-2 + d)) * ((a + u) ^ (-2 + d)) := by
          rw [show (a + u) / 4 = (a + u) * (1 / 4) by ring,
            Real.mul_rpow (by positivity) (by norm_num), mul_comm]
        have h14 : ((1 / 4 : ℝ) ^ (-2 + d)) ≤ 16 := by
          have h := Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4) (-2 + d)
          rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, h]
          rw [show (((4 : ℝ) ^ (-2 + d))⁻¹) = (4 : ℝ) ^ (-(-2 + d)) by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]]
          have hexp : -(-2 + d) ≤ 2 := by linarith [hd0]
          have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hexp
          have h16 : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
          simpa [h16] using hpow
        have hcube : (a / 2) ^ (3 : ℕ) = a ^ 3 / 8 := by ring
        have hpow_nonneg : 0 ≤ (a + u) ^ (-2 + d) := Real.rpow_nonneg (by positivity) _
        have hhalf_le : (a / 2 + u) ^ (-2 + d) ≤
            16 * (a + u) ^ (-2 + d) := by
          calc (a / 2 + u) ^ (-2 + d)
              ≤ ((a + u) / 4) ^ (-2 + d) := hle
            _ = ((1 / 4 : ℝ) ^ (-2 + d)) * ((a + u) ^ (-2 + d)) := hdiv
            _ ≤ 16 * ((a + u) ^ (-2 + d)) := by
                exact mul_le_mul_of_nonneg_right h14 hpow_nonneg
        have hmul : (a / 2) ^ (3 : ℕ) * (a / 2 + u) ^ (-2 + d) ≤
            (a ^ 3 / 8) * (16 * (a + u) ^ (-2 + d)) := by
          rw [hcube]
          exact mul_le_mul_of_nonneg_left hhalf_le (by positivity)
        have hC0le := mul_le_mul_of_nonneg_left hmul hC00
        calc C0 * (a / 2) ^ (3 : ℕ) * (a / 2 + u) ^ (-2 + d)
            = C0 * ((a / 2) ^ (3 : ℕ) * (a / 2 + u) ^ (-2 + d)) := by ring
          _ ≤ C0 * ((a ^ 3 / 8) * (16 * (a + u) ^ (-2 + d))) := hC0le
          _ = (2 * C0) * a ^ 3 * (a + u) ^ (-2 + d) := by ring
