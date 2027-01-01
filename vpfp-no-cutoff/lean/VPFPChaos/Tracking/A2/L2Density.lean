module

public import VPFPChaos.Tracking.A2.L2Kernel
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# A2: smoothing approximation in `L²`

We show that convolution with the rescaled mollifier `φ_b` approximates a compactly
supported continuous function uniformly as `b → 0`, hence in `L²`, and combine this with
the density of compactly supported continuous functions in `L²`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- `trkA2_R φ b g` is smooth when `g` is continuous. -/
lemma trkA2_R_contDiff {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {b : ℝ} (hb : 0 < b)
    {g : Pos → Pos} (hgc : Continuous g) :
    ContDiff ℝ (⊤ : ℕ∞) (trkA2_R φ b g) := by
  unfold trkA2_R
  exact HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := (volume : Measure Pos)) (trkA2_phiA_hasCompactSupport hφ hb)
    (trkA2_phiA_contDiff hφ b) hgc.locallyIntegrable

/-- `trkA2_R φ b g` is continuous when `g` is continuous. -/
lemma trkA2_R_continuous_of_continuous {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {b : ℝ}
    {g : Pos → Pos} (hgc : Continuous g) (hgs : HasCompactSupport g) :
    Continuous (trkA2_R φ b g) := by
  unfold trkA2_R
  exact HasCompactSupport.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := (volume : Measure Pos)) hgs
    ((trkA2_phiA_contDiff hφ b).continuous.locallyIntegrable) hgc

/-- Uniform approximation of a compactly supported continuous vector field by its mollified
convolution. -/
lemma trkA2_R_uniform_approx {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {g : Pos → Pos} (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ y : Pos, ‖trkA2_R φ b g y - g y‖ ≤ ε := by
  intro ε hε
  have huc : UniformContinuous g := hgs.uniformContinuous_of_continuous hgc
  rcases Metric.uniformContinuous_iff.mp huc ε hε with ⟨η, hηpos, hη⟩
  set b : ℝ := min 1 (η / 2) with hbdef
  have hbpos : 0 < b := lt_min one_pos (by positivity)
  have hble1 : b ≤ 1 := min_le_left _ _
  have hbη : b / 2 < η := by
    have hb_le : b ≤ η / 2 := min_le_right _ _
    linarith
  refine ⟨b, hbpos, hble1, fun y => ?_⟩
  have hphi_nn : ∀ t : Pos, 0 ≤ trkA2_phiA φ b t := trkA2_phiA_nonneg hφ hbpos.le
  have hphi_mass : ∫ t : Pos, trkA2_phiA φ b t = 1 := trkA2_phiA_integral hφ hbpos
  have hphi_cs : HasCompactSupport (trkA2_phiA φ b) := trkA2_phiA_hasCompactSupport hφ hbpos
  have hphi_cont : Continuous (trkA2_phiA φ b) := (trkA2_phiA_contDiff hφ b).continuous
  have hgshift_cont : Continuous (fun t : Pos => g (y - t)) :=
    hgc.comp (continuous_const.sub continuous_id)
  have hdiff_cont : Continuous (fun t : Pos => g (y - t) - g y) :=
    hgshift_cont.sub continuous_const
  have hint1 : Integrable (fun t : Pos => trkA2_phiA φ b t • g (y - t)) :=
    trkA2_integrable_smul_compact_generic (f := trkA2_phiA φ b)
      (g := fun t : Pos => g (y - t)) hphi_cont hphi_cs hgshift_cont
  have hint2 : Integrable (fun t : Pos => trkA2_phiA φ b t • g y) :=
    trkA2_integrable_smul_compact_generic (f := trkA2_phiA φ b)
      (g := fun _ : Pos => g y) hphi_cont hphi_cs continuous_const
  have hint_diff : Integrable (fun t : Pos =>
      trkA2_phiA φ b t • (g (y - t) - g y)) :=
    trkA2_integrable_smul_compact_generic (f := trkA2_phiA φ b)
      (g := fun t : Pos => g (y - t) - g y) hphi_cont hphi_cs hdiff_cont
  have hdiff_eq : trkA2_R φ b g y - g y =
      ∫ t : Pos, trkA2_phiA φ b t • (g (y - t) - g y) := by
    have h1 : trkA2_R φ b g y =
        ∫ t : Pos, trkA2_phiA φ b t • g (y - t) := trkA2_R_apply_swap b g y
    have h2 : g y = ∫ t : Pos, trkA2_phiA φ b t • g y := by
      rw [integral_smul_const, hphi_mass, one_smul]
    calc trkA2_R φ b g y - g y
        = (∫ t : Pos, trkA2_phiA φ b t • g (y - t)) - g y := by rw [h1]
      _ = (∫ t : Pos, trkA2_phiA φ b t • g (y - t)) -
            (∫ t : Pos, trkA2_phiA φ b t • g y) :=
          congrArg (fun z : Pos =>
            (∫ t : Pos, trkA2_phiA φ b t • g (y - t)) - z) h2
      _ = ∫ t : Pos, ((trkA2_phiA φ b t • g (y - t)) -
            (trkA2_phiA φ b t • g y)) := (integral_sub hint1 hint2).symm
      _ = ∫ t : Pos, trkA2_phiA φ b t • (g (y - t) - g y) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
            dsimp only
            rw [smul_sub]
  rw [hdiff_eq]
  have hpoint : ∀ t : Pos,
      ‖trkA2_phiA φ b t • (g (y - t) - g y)‖ ≤ trkA2_phiA φ b t * ε := by
    intro t
    by_cases ht : trkA2_phiA φ b t = 0
    · simp [ht]
    · have htle : ‖t‖ ≤ b / 2 := by
        have hmem := trkA2_phiA_support_subset hφ hbpos (Function.mem_support.mpr ht)
        simpa [mem_closedBall, dist_zero_right] using hmem
      have hdist : dist (y - t) y < η := by
        rw [dist_eq_norm, show (y - t) - y = -t by abel, norm_neg]
        linarith
      have hgd := hη hdist
      have hgd' : ‖g (y - t) - g y‖ < ε := by
        rwa [dist_eq_norm] at hgd
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hphi_nn t)]
      exact mul_le_mul_of_nonneg_left hgd'.le (hphi_nn t)
  have hint_rhs : Integrable (fun t : Pos => trkA2_phiA φ b t * ε) :=
    (trkA2_phiA_integrable hφ hbpos).mul_const ε
  calc ‖∫ t : Pos, trkA2_phiA φ b t • (g (y - t) - g y)‖
      ≤ ∫ t : Pos, ‖trkA2_phiA φ b t • (g (y - t) - g y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : Pos, trkA2_phiA φ b t * ε :=
        integral_mono hint_diff.norm hint_rhs hpoint
    _ = (∫ t : Pos, trkA2_phiA φ b t) * ε := by rw [integral_mul_const]
    _ = ε := by rw [hphi_mass, one_mul]

/-- A compactly supported vector field has a nonnegative support radius. -/
lemma trkA2_exists_support_radius_vec {g : Pos → Pos} (hgs : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : Pos, g z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Pos)).mp
    hgs.isCompact.isBounded
  refine ⟨max R0 0, le_max_right _ _, fun z hz => ?_⟩
  have hmem : z ∈ tsupport g := subset_closure hz
  have hzle : ‖z‖ ≤ R0 := by
    have h := hR0 hmem
    simpa [mem_closedBall, dist_zero_right] using h
  exact hzle.trans (le_max_left _ _)

/-- `L²` approximation of a compactly supported continuous vector field by its mollified
convolution. -/
lemma trkA2_R_approx_integral {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {g : Pos → Pos} (hgc : Continuous g) (hgs : HasCompactSupport g) :
    ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      (∫ y : Pos, ‖trkA2_R φ b g y - g y‖ ^ 2) ≤ δ := by
  intro δ hδ
  obtain ⟨Rg, hRg0, hRg⟩ := trkA2_exists_support_radius_vec hgs
  let K : Set Pos := closedBall (0 : Pos) (Rg + 1)
  have hKcompact : IsCompact K := isCompact_closedBall _ _
  let V : ℝ := (volume : Measure Pos).real K
  have hV0 : 0 ≤ V := MeasureTheory.measureReal_nonneg
  let ε : ℝ := Real.sqrt (δ / (V + 1))
  have hdenom : 0 < V + 1 := by linarith
  have hεpos : 0 < ε := Real.sqrt_pos.mpr (div_pos hδ hdenom)
  obtain ⟨b, hbpos, hble1, hbunif⟩ :=
    trkA2_R_uniform_approx hφ hgc hgs ε hεpos
  refine ⟨b, hbpos, hble1, ?_⟩
  have hgb_cont : Continuous (trkA2_R φ b g) :=
    trkA2_R_continuous_of_continuous hφ hgc hgs
  have hgb_cs : HasCompactSupport (trkA2_R φ b g) :=
    trkA2_R_hasCompactSupport hφ hbpos hgs
  have hgb_support : ∀ y : Pos, trkA2_R φ b g y ≠ 0 → ‖y‖ ≤ Rg + 1 := by
    intro y hy
    by_contra hle
    have hynorm : Rg + 1 < ‖y‖ := lt_of_not_ge hle
    have hzero_int : (∫ t : Pos, trkA2_phiA φ b t • g (y - t)) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases ht : trkA2_phiA φ b t = 0
      · simp [ht]
      · have htle : ‖t‖ ≤ b / 2 := by
          have hmem := trkA2_phiA_support_subset hφ hbpos (Function.mem_support.mpr ht)
          simpa [mem_closedBall, dist_zero_right] using hmem
        have hg_zero : g (y - t) = 0 := by
          by_contra hgne
          have hyz : ‖y - t‖ ≤ Rg := hRg (y - t) hgne
          have htri : ‖y‖ ≤ ‖y - t‖ + ‖t‖ := by
            calc ‖y‖ = ‖(y - t) + t‖ := by rw [sub_add_cancel]
              _ ≤ ‖y - t‖ + ‖t‖ := norm_add_le _ _
          linarith
        simp [hg_zero]
    have hgb_zero : trkA2_R φ b g y = 0 := by
      rw [trkA2_R_apply_swap]
      exact hzero_int
    exact hy hgb_zero
  have hdiff_zero : ∀ y : Pos, y ∉ K →
      ‖trkA2_R φ b g y - g y‖ ^ 2 = 0 := by
    intro y hy
    have hyn : ¬ ‖y‖ ≤ Rg + 1 := by
      simpa [K, mem_closedBall, dist_zero_right] using hy
    have hg_zero : g y = 0 := by
      by_contra hgne
      have hyz : ‖y‖ ≤ Rg := hRg y hgne
      exact hyn (by linarith)
    have hgb_zero : trkA2_R φ b g y = 0 := by
      by_contra hne
      exact hyn (hgb_support y hne)
    simp [hg_zero, hgb_zero]
  have hdiff_cont : Continuous (fun y : Pos =>
      trkA2_R φ b g y - g y) := hgb_cont.sub hgc
  have hdiff_cs : HasCompactSupport (fun y : Pos =>
      trkA2_R φ b g y - g y) := hgb_cs.sub hgs
  have hdiff_sq_int : Integrable (fun y : Pos =>
      ‖trkA2_R φ b g y - g y‖ ^ 2) :=
    trkA2_integrable_norm_sq_of_cont_compact hdiff_cont hdiff_cs
  have hconst_int : IntegrableOn (fun _ : Pos => ε ^ 2) K (volume : Measure Pos) :=
    integrableOn_const hKcompact.measure_lt_top.ne (by finiteness)
  have hmono : (∫ y : Pos in K, ‖trkA2_R φ b g y - g y‖ ^ 2) ≤
      ∫ y : Pos in K, ε ^ 2 := by
    refine setIntegral_mono_on hdiff_sq_int.integrableOn hconst_int
      measurableSet_closedBall fun y hy => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hbunif y) 2
  have hrewrite : (∫ y : Pos, ‖trkA2_R φ b g y - g y‖ ^ 2) =
      ∫ y : Pos in K, ‖trkA2_R φ b g y - g y‖ ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hdiff_zero).symm
  have hconst_eval : (∫ y : Pos in K, ε ^ 2) = V * ε ^ 2 := by
    rw [setIntegral_const]
    simp [smul_eq_mul, V]
  have hεsq : ε ^ 2 = δ / (V + 1) := by
    dsimp only [ε]
    rw [Real.sq_sqrt (div_nonneg hδ.le hdenom.le)]
  calc ∫ y : Pos, ‖trkA2_R φ b g y - g y‖ ^ 2
      = ∫ y : Pos in K, ‖trkA2_R φ b g y - g y‖ ^ 2 := hrewrite
    _ ≤ ∫ y : Pos in K, ε ^ 2 := hmono
    _ = V * ε ^ 2 := hconst_eval
    _ = V * (δ / (V + 1)) := by rw [hεsq]
    _ = (V / (V + 1)) * δ := by ring
    _ ≤ 1 * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ.le
        rw [div_le_one hdenom]
        linarith
    _ = δ := one_mul δ

/-- Every measurable `L²` vector field can be approximated in `L²` by a `C¹` compactly
supported vector field. -/
lemma trkA2_exists_smooth_close {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos)) :
    ∀ δ : ℝ, 0 < δ → ∃ h : Pos → Pos, ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
      Integrable (fun z : Pos => ‖Q z - h z‖ ^ 2) (volume : Measure Pos) ∧
      (∫ z : Pos, ‖Q z - h z‖ ^ 2) ≤ δ := by
  intro δ hδ
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by norm_num
  have hQ_mem : MemLp Q (ENNReal.ofReal 2) (volume : Measure Pos) := by
    rw [htwo, memLp_two_iff_integrable_sq_norm hQm.aestronglyMeasurable]
    exact hQ2
  obtain ⟨g, hgs, hQg_int, hgc, hg_mem⟩ :=
    hQ_mem.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) (by norm_num)
      (show (0 : ℝ) < δ / 4 by linarith)
  have hQg_sq_int : Integrable (fun z : Pos => ‖Q z - g z‖ ^ 2) (volume : Measure Pos) := by
    have hmem_sub : MemLp (Q - g) (ENNReal.ofReal 2) (volume : Measure Pos) :=
      hQ_mem.sub hg_mem
    have hmem_two : MemLp (Q - g) 2 (volume : Measure Pos) := by
      rwa [htwo] at hmem_sub
    have h := (memLp_two_iff_integrable_sq_norm hmem_two.aestronglyMeasurable).mp hmem_two
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    rfl
  have hQg_sq_le : (∫ z : Pos, ‖Q z - g z‖ ^ 2) ≤ δ / 4 := by
    have h := hQg_int
    simp_rw [Real.rpow_two] at h
    exact h
  obtain ⟨b, hbpos, hble1, hgh_le⟩ :=
    trkA2_R_approx_integral hφ hgc hgs (δ / 4) (by linarith)
  let h : Pos → Pos := trkA2_R φ b g
  have hh_cont : Continuous h := trkA2_R_continuous_of_continuous hφ hgc hgs
  have hh_cd : ContDiff ℝ 1 h :=
    (trkA2_R_contDiff hφ hbpos hgc).of_le (by simp)
  have hh_cs : HasCompactSupport h := trkA2_R_hasCompactSupport hφ hbpos hgs
  have hgh_sq_int : Integrable (fun z : Pos => ‖g z - h z‖ ^ 2) (volume : Measure Pos) := by
    have hsub_cont : Continuous (fun z : Pos => h z - g z) := hh_cont.sub hgc
    have hsub_cs : HasCompactSupport (fun z : Pos => h z - g z) := hh_cs.sub hgs
    have h := trkA2_integrable_norm_sq_of_cont_compact hsub_cont hsub_cs
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [norm_sub_rev]
  have hgh_sq_le : (∫ z : Pos, ‖g z - h z‖ ^ 2) ≤ δ / 4 := by
    simpa [norm_sub_rev] using hgh_le
  have hmajor_int : Integrable (fun z : Pos =>
      2 * ‖Q z - g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2) (volume : Measure Pos) :=
    (hQg_sq_int.const_mul 2).add (hgh_sq_int.const_mul 2)
  have hpoint : ∀ z : Pos, ‖Q z - h z‖ ^ 2 ≤
      2 * ‖Q z - g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2 := by
    intro z
    have htri : ‖Q z - h z‖ ≤ ‖Q z - g z‖ + ‖g z - h z‖ := by
      have hEq : Q z - h z = (Q z - g z) + (g z - h z) := by abel
      rw [hEq]
      exact norm_add_le _ _
    have hnn1 : 0 ≤ ‖Q z - g z‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖g z - h z‖ := norm_nonneg _
    have hsq : (‖Q z - g z‖ + ‖g z - h z‖) ^ 2 ≤
        2 * ‖Q z - g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖Q z - g z‖ - ‖g z - h z‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hQh_meas : AEStronglyMeasurable (fun z : Pos => ‖Q z - h z‖ ^ 2)
      (volume : Measure Pos) :=
    (hQm.aestronglyMeasurable.sub hh_cont.aestronglyMeasurable).norm.pow 2
  have hQh_sq_int : Integrable (fun z : Pos => ‖Q z - h z‖ ^ 2) (volume : Measure Pos) := by
    refine hmajor_int.mono' hQh_meas (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint z
  refine ⟨h, hh_cd, hh_cs, hQh_sq_int, ?_⟩
  calc (∫ z : Pos, ‖Q z - h z‖ ^ 2)
      ≤ ∫ z : Pos, (2 * ‖Q z - g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2) :=
        integral_mono hQh_sq_int hmajor_int hpoint
    _ = (2 * ∫ z : Pos, ‖Q z - g z‖ ^ 2) +
          2 * ∫ z : Pos, ‖g z - h z‖ ^ 2 := by
        rw [integral_add (hQg_sq_int.const_mul 2) (hgh_sq_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (δ / 4) + 2 * (δ / 4) := by
        have h1 : 2 * (∫ z : Pos, ‖Q z - g z‖ ^ 2) ≤ 2 * (δ / 4) :=
          mul_le_mul_of_nonneg_left hQg_sq_le (by norm_num)
        have h2 : 2 * (∫ z : Pos, ‖g z - h z‖ ^ 2) ≤ 2 * (δ / 4) :=
          mul_le_mul_of_nonneg_left hgh_sq_le (by norm_num)
        linarith
    _ = δ := by ring

end VPFPChaos.Tracking.A2
