module

public import VPFPChaos.Tracking.A3.KernelTools
public import VPFPChaos.Tracking.A2.PotentialCalculus
public import VPFPChaos.Tracking.A2.L2DerivW
public import VPFPChaos.Tracking.A2.L2Norm
public import VPFPChaos.Tracking.A2.PotentialEstimate
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A3 support: mollified fields, their pairing with test fields, and the potential `w`

For a measure `η` and a mollifier `φ`, we define the mollified field
`trkA3_fieldA φ a η x = ∫ y, K_a(x - y) ∂η(y)`.  We prove that pairing this field with
a smooth compactly supported test field `Q` gives `∫ y, trkA2_w φ a Q y ∂η(y)`,
using Fubini and integration by parts.  We also record the `C¹` regularity and
gradient norm of `trkA2_w φ a Q`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Pointwise Topology

open VPFPChaos.Tracking.A2
open VPFPChaos.Tracking.Interface

/-- Integrability of a finite sum of integrable functions. -/
private lemma trkA3_integrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Pos → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (volume : Measure Pos)) :
    Integrable (fun x : Pos => ∑ i ∈ s, f i x) (volume : Measure Pos) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro hf
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  · intro a t ha ih hf
    have h1 : Integrable (f a) (volume : Measure Pos) :=
      hf a (Finset.mem_insert_self a t)
    have h2 : Integrable (fun x : Pos => ∑ i ∈ t, f i x) (volume : Measure Pos) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    convert hadd using 1
    funext x
    rw [Finset.sum_insert ha]
    rfl

/-- The mollified Coulomb field `K_a * η` of a finite measure `η`. -/
noncomputable def trkA3_fieldA (φ : Pos → ℝ) (a : ℝ) (η : Measure Pos) (x : Pos) : Pos :=
  ∫ y : Pos, trkA2_K φ a (x - y) ∂η

/-- The mollified Coulomb field is integrable at every point when `η` is finite. -/
lemma trkA3_fieldA_integrable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (η : Measure Pos) [IsFiniteMeasure η] (x : Pos) :
    Integrable (fun y : Pos => trkA2_K φ a (x - y)) η := by
  obtain ⟨C, hC0, hC⟩ := trkA2_K_bound hφ ha
  have hcont : Continuous (fun y : Pos => trkA2_K φ a (x - y)) :=
    (trkA2_K_contDiff hφ ha).continuous.comp (continuous_const.sub continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun y => hC _

/-- The mollified Coulomb field is continuous. -/
lemma trkA3_fieldA_continuous {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (η : Measure Pos) [IsFiniteMeasure η] :
    Continuous (fun x : Pos => trkA3_fieldA φ a η x) := by
  obtain ⟨C, hC0, hC⟩ := trkA2_K_bound hφ ha
  have hKcont : Continuous (fun p : Pos × Pos => trkA2_K φ a (p.1 - p.2)) :=
    (trkA2_K_contDiff hφ ha).continuous.comp (continuous_fst.sub continuous_snd)
  refine continuous_of_dominated (F := fun x y => trkA2_K φ a (x - y))
    (bound := fun _ : Pos => C) ?_ ?_ (integrable_const C) ?_
  · intro x
    exact (hKcont.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · intro x
    exact Filter.Eventually.of_forall fun y => hC _
  · exact Filter.Eventually.of_forall fun y =>
      (trkA2_K_contDiff hφ ha).continuous.comp (continuous_id.sub continuous_const)

/-- `∫ x, ⟪K_a(x - y), Q x⟫ = w_a(y)`: integration by parts for smooth compact `Q`. -/
lemma trkA3_inner_K_a_eq_w {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) (y : Pos) :
    (∫ x : Pos, inner ℝ (trkA2_K φ a (x - y)) (Q x) ∂(volume : Measure Pos)) =
      trkA2_w φ a Q y := by
  let g : Pos → ℝ := fun x => trkA2_newton φ a (x - y)
  have hg_cd : ContDiff ℝ 1 g :=
    ((trkA2_newton_contDiff hφ a).of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hg_diff : ∀ x : Pos, DifferentiableAt ℝ g x :=
    fun x => hg_cd.differentiable one_ne_zero x
  have hg_deriv : ∀ x : Pos, fderiv ℝ g x = -(innerSL ℝ (trkA2_K φ a (x - y))) := by
    intro x
    have h1 : HasFDerivAt (fun x : Pos => x - y) (ContinuousLinearMap.id ℝ Pos) x := by
      simpa using (hasFDerivAt_id x).sub_const y
    have h2 : HasFDerivAt (trkA2_newton φ a) (fderiv ℝ (trkA2_newton φ a) (x - y)) (x - y) :=
      ((trkA2_newton_contDiff hφ a).differentiable (by simp) (x - y)).hasFDerivAt
    have hcomp := (h2.comp x h1).fderiv
    have hcomp' : fderiv ℝ g x = fderiv ℝ (trkA2_newton φ a) (x - y) := by
      change fderiv ℝ (trkA2_newton φ a ∘ fun x : Pos => x - y) x = _
      simpa using hcomp
    rw [hcomp', trkA2_fderiv_newton hφ ha (x - y)]
  have hinner_eq : ∀ x : Pos,
      inner ℝ (trkA2_K φ a (x - y)) (Q x) = - fderiv ℝ g x (Q x) := by
    intro x
    rw [hg_deriv x]
    simp only [neg_apply, innerSL_apply_apply, neg_neg]
  let e : Fin 3 → Pos := fun i => EuclideanSpace.basisFun (Fin 3) ℝ i
  let qi : Fin 3 → Pos → ℝ := fun i x => Q x i
  have hcoord_ibp : ∀ i : Fin 3,
      (∫ x : Pos, (fderiv ℝ g x (e i)) * qi i x ∂(volume : Measure Pos)) =
        - ∫ x : Pos, g x * (fderiv ℝ (qi i) x (e i)) ∂(volume : Measure Pos) := by
    intro i
    have hq_cd : ContDiff ℝ 1 (qi i) := trkA2_coord_contDiff hQ i
    have hq_cs : HasCompactSupport (qi i) := trkA2_coord_hasCompactSupport hQs i
    have hq_diff : ∀ x, DifferentiableAt ℝ (qi i) x := fun x => hq_cd.differentiable one_ne_zero x
    have h_g'_q : Integrable (fun x : Pos => (fderiv ℝ g x) (e i) * qi i x) := by
      have hcont : Continuous (fun x : Pos => (fderiv ℝ g x) (e i) * qi i x) := by
        have h1 : Continuous (fun x : Pos => (fderiv ℝ g x) (e i)) :=
          (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact h1.mul hq_cd.continuous
      refine hcont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hq_cs.isCompact ?_
      intro x hx
      by_contra hnot
      have hqx : qi i x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [hqx])
    have h_g_q' : Integrable (fun x : Pos => g x * (fderiv ℝ (qi i) x) (e i)) := by
      have hq'_cont : Continuous (fun x : Pos => (fderiv ℝ (qi i) x) (e i)) :=
        (hq_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hq'_cs : HasCompactSupport (fun x : Pos => (fderiv ℝ (qi i) x) (e i)) := by
        have h1 : HasCompactSupport (fun x : Pos => fderiv ℝ (qi i) x) :=
          hq_cs.fderiv (𝕜 := ℝ)
        exact h1.comp_left (g := fun L : Pos →L[ℝ] ℝ => L (e i)) (by simp)
      have h := trkA2_integrable_mul_compact hq'_cont hq'_cs hg_cd.continuous
      exact h.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have h_g_q : Integrable (fun x : Pos => g x * qi i x) := by
      have h := trkA2_integrable_mul_compact hq_cd.continuous hq_cs hg_cd.continuous
      exact h.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Pos)) (f := qi i) (g := g) (v := e i)
      (by
        refine h_g_q'.congr (Filter.Eventually.of_forall fun x => ?_)
        ring)
      (by
        refine h_g'_q.congr (Filter.Eventually.of_forall fun x => ?_)
        ring)
      (by
        refine h_g_q.congr (Filter.Eventually.of_forall fun x => ?_)
        ring)
      (fun x hx => hq_diff x) (fun x hx => hg_diff x)
    have h1 : (∫ x : Pos, (fderiv ℝ g x (e i)) * qi i x ∂(volume : Measure Pos)) =
        ∫ x : Pos, qi i x * (fderiv ℝ g x (e i)) ∂(volume : Measure Pos) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    have h2 : (∫ x : Pos, g x * (fderiv ℝ (qi i) x (e i)) ∂(volume : Measure Pos)) =
        ∫ x : Pos, (fderiv ℝ (qi i) x (e i)) * g x ∂(volume : Measure Pos) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    rw [h1, hibp, h2]
  have hbasis_fderiv : ∀ x : Pos,
      fderiv ℝ g x (Q x) = ∑ i : Fin 3, (fderiv ℝ g x (e i)) * qi i x := by
    intro x
    conv_lhs => rw [← trkA2_basis_sum (Q x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [qi, e]
    ring
  have htermp : ∀ x : Pos,
      inner ℝ (trkA2_K φ a (x - y)) (Q x) =
        - ∑ i : Fin 3, (fderiv ℝ g x (e i)) * qi i x := by
    intro x
    rw [hinner_eq x, hbasis_fderiv x]
  have hterm_int : ∀ i : Fin 3,
      Integrable (fun x : Pos => (fderiv ℝ g x (e i)) * qi i x) := by
    intro i
    have hcont : Continuous (fun x : Pos => (fderiv ℝ g x (e i)) * qi i x) := by
      have h1 : Continuous (fun x : Pos => (fderiv ℝ g x) (e i)) :=
        (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact h1.mul (trkA2_coord_contDiff hQ i).continuous
    have hq_cs : HasCompactSupport (qi i) := trkA2_coord_hasCompactSupport hQs i
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hq_cs.isCompact ?_
    intro x hx
    by_contra hnot
    have hqx : qi i x = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hx (by simp [hqx])
  have hsum_int : Integrable (fun x : Pos =>
      ∑ i : Fin 3, (fderiv ℝ g x (e i)) * qi i x) := by
    have h := trkA3_integrable_finset_sum Finset.univ (fun i _ => hterm_int i)
    simpa using h
  have hdiv_eq : (fun x : Pos => ∑ i : Fin 3, g x * (fderiv ℝ (qi i) x) (e i)) =
      fun x : Pos => g x * trkA2_div Q x := by
    funext x
    simp only [trkA2_div, qi, e]
    rw [Finset.mul_sum]
  have hdiv_int : ∀ i : Fin 3,
      Integrable (fun x : Pos => g x * (fderiv ℝ (qi i) x) (e i)) := by
    intro i
    have hq_cd : ContDiff ℝ 1 (qi i) := trkA2_coord_contDiff hQ i
    have hq_cs : HasCompactSupport (qi i) := trkA2_coord_hasCompactSupport hQs i
    have hq'_cont : Continuous (fun x : Pos => (fderiv ℝ (qi i) x) (e i)) :=
      (hq_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hq'_cs : HasCompactSupport (fun x : Pos => (fderiv ℝ (qi i) x) (e i)) := by
      have h1 : HasCompactSupport (fun x : Pos => fderiv ℝ (qi i) x) :=
        hq_cs.fderiv (𝕜 := ℝ)
      exact h1.comp_left (g := fun L : Pos→L[ℝ]ℝ => L (e i)) (by simp)
    have h := trkA2_integrable_mul_compact hq'_cont hq'_cs hg_cd.continuous
    exact h.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hsum_div_int : Integrable (fun x : Pos =>
      ∑ i : Fin 3, g x * (fderiv ℝ (qi i) x) (e i)) := by
    have h := trkA3_integrable_finset_sum Finset.univ (fun i _ => hdiv_int i)
    simpa using h
  have hlimit : (∫ x : Pos, inner ℝ (trkA2_K φ a (x - y)) (Q x) ∂(volume : Measure Pos)) =
      - ∑ i : Fin 3,
        ∫ x : Pos, (fderiv ℝ g x (e i)) * qi i x ∂(volume : Measure Pos) := by
    calc (∫ x : Pos, inner ℝ (trkA2_K φ a (x - y)) (Q x) ∂(volume : Measure Pos))
        = ∫ x : Pos, -∑ i : Fin 3, (fderiv ℝ g x (e i)) * qi i x
            ∂(volume : Measure Pos) := by
          exact integral_congr_ae (Filter.Eventually.of_forall fun x => htermp x)
      _ = - ∫ x : Pos, ∑ i : Fin 3, (fderiv ℝ g x (e i)) * qi i x
            ∂(volume : Measure Pos) := integral_neg _
      _ = - ∑ i : Fin 3,
            ∫ x : Pos, (fderiv ℝ g x (e i)) * qi i x ∂(volume : Measure Pos) := by
          rw [integral_finsetSum _ (fun i _ => hterm_int i)]
  have hfinal : (∑ i : Fin 3,
      ∫ x : Pos, (fderiv ℝ g x (e i)) * qi i x ∂(volume : Measure Pos)) =
      - ∫ x : Pos, g x * trkA2_div Q x ∂(volume : Measure Pos) := by
    calc (∑ i : Fin 3,
        ∫ x : Pos, (fderiv ℝ g x (e i)) * qi i x ∂(volume : Measure Pos))
        = ∑ i : Fin 3, (- ∫ x : Pos, g x * (fderiv ℝ (qi i) x) (e i)
            ∂(volume : Measure Pos)) := by
          refine Finset.sum_congr rfl fun i _ => hcoord_ibp i
      _ = - ∑ i : Fin 3, ∫ x : Pos, g x * (fderiv ℝ (qi i) x) (e i)
            ∂(volume : Measure Pos) := by rw [Finset.sum_neg_distrib]
      _ = - ∫ x : Pos, ∑ i : Fin 3, g x * (fderiv ℝ (qi i) x) (e i)
            ∂(volume : Measure Pos) := by
          rw [integral_finsetSum _ (fun i _ => hdiv_int i)]
      _ = - ∫ x : Pos, g x * trkA2_div Q x ∂(volume : Measure Pos) := by
          rw [← hdiv_eq]
  have heven : ∀ x : Pos, g x = trkA2_newton φ a (y - x) := by
    intro x
    dsimp [g]
    rw [← trkA2_newton_neg hφ a (y - x)]
    congr 1
    abel
  calc (∫ x : Pos, inner ℝ (trkA2_K φ a (x - y)) (Q x) ∂(volume : Measure Pos))
      = - ∑ i : Fin 3,
          ∫ x : Pos, (fderiv ℝ g x (e i)) * qi i x ∂(volume : Measure Pos) := hlimit
    _ = - (- ∫ x : Pos, g x * trkA2_div Q x ∂(volume : Measure Pos)) := by rw [hfinal]
    _ = ∫ x : Pos, g x * trkA2_div Q x ∂(volume : Measure Pos) := neg_neg _
    _ = ∫ x : Pos, trkA2_div Q x * trkA2_newton φ a (y - x) ∂(volume : Measure Pos) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [heven x]
        ring
    _ = trkA2_w φ a Q y := (trkA2_w_apply φ a Q y).symm

/-- Fubini pairing: `∫ x, ⟪K_a * η, Q⟫ = ∫ y, w_a(y) ∂η`. -/
lemma trkA3_fieldA_inner_eq_w {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (η : Measure Pos) [IsProbabilityMeasure η] :
    (∫ x : Pos, inner ℝ (trkA3_fieldA φ a η x) (Q x) ∂(volume : Measure Pos)) =
      ∫ y : Pos, trkA2_w φ a Q y ∂η := by
  obtain ⟨CK, hCK0, hCK⟩ := trkA2_K_bound hφ ha
  have hKcont : Continuous (trkA2_K φ a) := (trkA2_K_contDiff hφ ha).continuous
  have hQcont : Continuous Q := hQ.continuous
  -- joint integrability on `η.prod volume`
  let f : Pos → Pos → ℝ := fun y x => inner ℝ (trkA2_K φ a (x - y)) (Q x)
  have hf_cont : Continuous (Function.uncurry f) := by
    have h1 : Continuous (fun p : Pos × Pos => trkA2_K φ a (p.2 - p.1)) :=
      hKcont.comp (continuous_snd.sub continuous_fst)
    have h2 : Continuous (fun p : Pos × Pos => Q p.2) := hQcont.comp continuous_snd
    exact h1.inner h2
  have hQnorm_int : Integrable (fun x : Pos => ‖Q x‖) (volume : Measure Pos) := by
    have hcs : HasCompactSupport (fun x : Pos => ‖Q x‖) :=
      hQs.comp_left (g := norm) (by simp)
    exact hQcont.norm.integrable_of_hasCompactSupport hcs
  have hbound_int : Integrable (fun p : Pos × Pos => CK * ‖Q p.2‖) (η.prod volume) :=
    (hQnorm_int.comp_snd η).const_mul CK
  have hjoint : Integrable (Function.uncurry f) (η.prod volume) := by
    refine Integrable.mono' hbound_int hf_cont.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by
      dsimp [f, Function.uncurry]
      calc ‖inner ℝ (trkA2_K φ a (p.2 - p.1)) (Q p.2)‖
          ≤ ‖trkA2_K φ a (p.2 - p.1)‖ * ‖Q p.2‖ := norm_inner_le_norm _ _
        _ ≤ CK * ‖Q p.2‖ := mul_le_mul_of_nonneg_right (hCK _) (norm_nonneg _)
  -- rewrite the left integral as an iterated integral over `y` against `η`
  have hLHS : (∫ x : Pos, inner ℝ (trkA3_fieldA φ a η x) (Q x) ∂(volume : Measure Pos)) =
      ∫ x : Pos, ∫ y : Pos, f y x ∂η ∂(volume : Measure Pos) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hInt : Integrable (fun y : Pos => trkA2_K φ a (x - y)) η :=
      trkA3_fieldA_integrable hφ ha η x
    have hcomm := (innerSL ℝ (Q x)).integral_comp_comm hInt
    have hfun : (fun y : Pos => trkA2_K φ a (x - y)) =
        (fun y : Pos => trkA2_K φ a (x - y)) := rfl
    calc inner ℝ (trkA3_fieldA φ a η x) (Q x)
        = innerSL ℝ (Q x) (trkA3_fieldA φ a η x) := by
          rw [innerSL_apply_apply, real_inner_comm]
      _ = innerSL ℝ (Q x) (∫ y : Pos, trkA2_K φ a (x - y) ∂η) := rfl
      _ = ∫ y : Pos, innerSL ℝ (Q x) (trkA2_K φ a (x - y)) ∂η := hcomm.symm
      _ = ∫ y : Pos, f y x ∂η := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [f, innerSL_apply_apply, real_inner_comm]
  rw [hLHS]
  rw [← integral_integral_swap (μ := η) (ν := volume) (f := f) hjoint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact trkA3_inner_K_a_eq_w hφ ha hQ hQs y

/-- `w_a = g_a * div Q` is `C¹`. -/
lemma trkA3_w_contDiff_one {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    ContDiff ℝ 1 (trkA2_w φ a Q) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun y => - innerSL ℝ (trkA2_DKQ φ a Q y), ?_, ?_⟩
  · have hcont := trkA2_DKQ_continuous hφ ha hQ hQs
    have hclm : Continuous (fun v : Pos => - innerSL ℝ (E := Pos) v) := by
      have h1 : Continuous (innerSL ℝ (E := Pos)) := (innerSL ℝ (E := Pos)).continuous
      simpa using h1.neg
    exact hclm.comp hcont
  · intro y
    exact trkA2_w_hasFDerivAt hφ ha hQ hQs y

/-- The gradient norm of `w_a` is the norm of `DK_a * Q`. -/
lemma trkA3_w_fderiv_norm {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) (y : Pos) :
    ‖fderiv ℝ (trkA2_w φ a Q) y‖ = ‖trkA2_DKQ φ a Q y‖ := by
  rw [(trkA2_w_hasFDerivAt hφ ha hQ hQs y).fderiv]
  simp [innerSL_apply_norm]

end VPFPChaos.Tracking.A3
