module

public import RieszChaos.ProofsB.S5.Regularity.S5SpatialDensity
public import RieszChaos.ProofsB.S5.Base.S5RegularityReduction
public import RieszChaos.ProofsB.RieszFlowPotential
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import RieszChaos.ProofsB.StrongProfile.Jet.FlowJet
public import RieszChaos.Proofs.VlasovFrame
public import RieszChaos.Proofs.RegKernelFlow
public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB

lemma norm_rieszKernel_le {α : ℝ} (hα : 0 < α) (x : Pos) :
    ‖rieszKernel α x‖ ≤ ‖x‖ ^ (-α) := by
  by_cases hx : x = 0
  · subst x
    rw [rieszKernel_zero]
    have hne : (-α) ≠ 0 := by linarith
    simp [Real.zero_rpow hne]
  · exact le_of_eq (norm_rieszKernel α hx)

lemma integrable_one_add_norm_sq_pow_neg_four_compose (x₀ : Pos) :
    Integrable (fun z : Pos => (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ))) (volume : Measure Pos) := by
  have hrad : Integrable (fun w : Pos => (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  have hmp := Measure.measurePreserving_sub_left (volume : Measure Pos) x₀
  have h := (hmp.integrable_comp (g := fun w : Pos => (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ)))
    hrad.aestronglyMeasurable).mpr hrad
  simpa [Function.comp_def] using h

lemma integrable_kernel_decay {α : ℝ} (hα : IsRieszExponent α) (x₀ : Pos) :
    Integrable (fun z : Pos =>
      (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) (volume : Measure Pos) := by
  classical
  let g : Pos → ℝ := fun z => (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖
  let g₁ : Pos → ℝ := fun z => ‖z‖ ^ (-α)
  let g₂ : Pos → ℝ := fun z => (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ))
  let m : Pos → ℝ := (Metric.ball (0 : Pos) 1).piecewise g₁ g₂
  have hnear : IntegrableOn g₁ (Metric.ball (0 : Pos) 1) (volume : Measure Pos) := by
    simpa using CoulombCutoff.integrableOn_rpow_norm_ball (s := α) hα.lt_three
      (by norm_num : (0 : ℝ) < 1)
  have hfar : IntegrableOn g₂ (Metric.ball (0 : Pos) 1)ᶜ (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_pow_neg_four_compose x₀).integrableOn
  have hm : Integrable m (volume : Measure Pos) :=
    Integrable.piecewise measurableSet_ball.nullMeasurableSet hnear hfar
  have hmeas : AEStronglyMeasurable g (volume : Measure Pos) := by
    have hc1 : Continuous (fun z : Pos => (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ))) := by
      have hbase : Continuous (fun z : Pos => 1 + ‖x₀ - z‖ ^ 2) := by fun_prop
      exact hbase.rpow_const (fun z => Or.inl (by positivity))
    have hK : Measurable (fun z : Pos => ‖rieszKernel α z‖) :=
      measurable_norm.comp (measurable_rieszKernel α)
    exact (hc1.measurable.mul hK).aestronglyMeasurable
  have hdom : ∀ z : Pos, ‖g z‖ ≤ m z := by
    intro z
    have hfac_nonneg : 0 ≤ (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) := by positivity
    have hgnorm : ‖g z‖ = (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖ := by
      dsimp [g]
      rw [abs_of_nonneg (mul_nonneg hfac_nonneg (norm_nonneg _))]
    rw [hgnorm]
    by_cases hz : z ∈ Metric.ball (0 : Pos) 1
    · have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hfac_le : (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ 1 + ‖x₀ - z‖ ^ 2 := by nlinarith [sq_nonneg ‖x₀ - z‖]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      have hK := norm_rieszKernel_le hα.pos z
      calc (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖
          ≤ 1 * ‖z‖ ^ (-α) := by
            exact mul_le_mul hfac_le hK (norm_nonneg _) (by norm_num)
        _ = g₁ z := by simp [g₁]
        _ = m z := by simp [m, hz]
    · have hz' : ¬ ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz1 : (1 : ℝ) ≤ ‖z‖ := not_lt.mp hz'
      have hK := norm_rieszKernel_le hα.pos z
      have hKle : ‖rieszKernel α z‖ ≤ 1 := by
        calc ‖rieszKernel α z‖ ≤ ‖z‖ ^ (-α) := hK
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith [hα.pos])
      calc (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖
          ≤ (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hKle hfac_nonneg
        _ = g₂ z := by simp [g₂]
        _ = m z := by simp [m, hz]
  exact hm.mono' hmeas (Filter.Eventually.of_forall hdom)

lemma integral_kernel_decay_le {α : ℝ} (hα : IsRieszExponent α) (x₀ : Pos) :
    ∫ z : Pos, (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖ ≤
      (∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-α)) +
        ∫ w : Pos, (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ)) := by
  classical
  let g : Pos → ℝ := fun z => (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖
  let g₁ : Pos → ℝ := fun z => ‖z‖ ^ (-α)
  let g₂ : Pos → ℝ := fun z => (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ))
  have hg : Integrable g (volume : Measure Pos) := integrable_kernel_decay hα x₀
  have hg₂ : Integrable g₂ (volume : Measure Pos) :=
    integrable_one_add_norm_sq_pow_neg_four_compose x₀
  have hnearInt : IntegrableOn g (Metric.ball (0 : Pos) 1) (volume : Measure Pos) := hg.integrableOn
  have hnearMaj : IntegrableOn g₁ (Metric.ball (0 : Pos) 1) (volume : Measure Pos) := by
    simpa using CoulombCutoff.integrableOn_rpow_norm_ball (s := α) hα.lt_three
      (by norm_num : (0 : ℝ) < 1)
  have hnearLe : ∫ z in Metric.ball (0 : Pos) 1, g z ≤
      ∫ z in Metric.ball (0 : Pos) 1, g₁ z := by
    refine integral_mono_ae hnearInt hnearMaj ?_
    refine (ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall fun z hz => ?_)
    have hfac_le : (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖x₀ - z‖ ^ 2 := by nlinarith [sq_nonneg ‖x₀ - z‖]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hK := norm_rieszKernel_le hα.pos z
    have hfac_nonneg : 0 ≤ (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) := by positivity
    calc g z = (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖ := rfl
      _ ≤ 1 * ‖z‖ ^ (-α) := mul_le_mul hfac_le hK (norm_nonneg _) (by norm_num)
      _ = g₁ z := by simp [g₁]
  have hfarInt : IntegrableOn g (Metric.ball (0 : Pos) 1)ᶜ (volume : Measure Pos) :=
    hg.integrableOn
  have hfarMaj : IntegrableOn g₂ (Metric.ball (0 : Pos) 1)ᶜ (volume : Measure Pos) :=
    hg₂.integrableOn
  have hfarLe : ∫ z in (Metric.ball (0 : Pos) 1)ᶜ, g z ≤
      ∫ z in (Metric.ball (0 : Pos) 1)ᶜ, g₂ z := by
    refine integral_mono_ae hfarInt hfarMaj ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).mpr (Filter.Eventually.of_forall fun z hz => ?_)
    have hz1 : (1 : ℝ) ≤ ‖z‖ := by
      have : ¬ ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact not_lt.mp this
    have hK := norm_rieszKernel_le hα.pos z
    have hKle : ‖rieszKernel α z‖ ≤ 1 := by
      calc ‖rieszKernel α z‖ ≤ ‖z‖ ^ (-α) := hK
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (by linarith [hα.pos])
    have hfac_nonneg : 0 ≤ (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) := by positivity
    calc g z = (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖ := rfl
      _ ≤ (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hKle hfac_nonneg
      _ = g₂ z := by simp [g₂]
  have hsplit := integral_add_compl (s := Metric.ball (0 : Pos) 1) measurableSet_ball hg
  have hle : ∫ z, g z ≤ (∫ z in Metric.ball (0 : Pos) 1, g₁ z) +
      ∫ z in (Metric.ball (0 : Pos) 1)ᶜ, g₂ z := by
    rw [← hsplit]
    exact add_le_add hnearLe hfarLe
  have hfarAll : ∫ z in (Metric.ball (0 : Pos) 1)ᶜ, g₂ z ≤ ∫ z : Pos, g₂ z :=
    setIntegral_le_integral hg₂ (Filter.Eventually.of_forall fun z => by positivity)
  have htrans : ∫ z : Pos, g₂ z = ∫ w : Pos, (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ)) := by
    have := integral_sub_left_eq_self (fun w : Pos => (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ)))
      (volume : Measure Pos) x₀
    simpa [g₂, Function.comp_def] using this
  calc ∫ z : Pos, g z
      ≤ (∫ z in Metric.ball (0 : Pos) 1, g₁ z) +
          ∫ z in (Metric.ball (0 : Pos) 1)ᶜ, g₂ z := hle
    _ ≤ (∫ z in Metric.ball (0 : Pos) 1, g₁ z) + ∫ z : Pos, g₂ z :=
        add_le_add le_rfl hfarAll
    _ = (∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-α)) +
          ∫ w : Pos, (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ)) := by rw [htrans]

-- convolution identity
lemma rieszField_eq_conv {α : ℝ} {f : ℝ → Phase → ℝ} (t : ℝ) (x : Pos) :
    rieszField α f t x =
      ∫ z : Pos, spatialDensity f t (x - z) • rieszKernel α z := by
  let F : Pos → Pos := fun z => spatialDensity f t (x - z) • rieszKernel α z
  have h := integral_sub_left_eq_self F (volume : Measure Pos) x
  have hfun : (fun y : Pos => F (x - y)) =
      fun y : Pos => spatialDensity f t y • rieszKernel α (x - y) := by
    funext y
    simp [F, sub_sub_cancel]
  rw [hfun] at h
  simpa [rieszField, F] using h


noncomputable def rieszFieldIter (α : ℝ) (ρ : Pos → ℝ) (m : ℕ) (x : Pos) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => Pos) Pos :=
  ∫ z : Pos, (iteratedFDeriv ℝ m ρ (x - z)).smulRight (rieszKernel α z)

lemma hasFTaylorSeries_smul_const {n : WithTop ℕ∞} {α : ℝ} {ρ : Pos → ℝ}
    (hρ : ContDiff ℝ n ρ) (z : Pos) :
    HasFTaylorSeriesUpToOn n (fun x : Pos => ρ (x - z) • rieszKernel α z)
      (fun x i => (iteratedFDeriv ℝ i ρ (x - z)).smulRight (rieszKernel α z)) Set.univ := by
  have hρ' : HasFTaylorSeriesUpToOn n ρ (ftaylorSeries ℝ ρ) Set.univ :=
    (hρ.ftaylorSeries).hasFTaylorSeriesUpToOn Set.univ
  let A : Pos →ᴬ[ℝ] Pos :=
    { toFun := fun x : Pos => x - z
      linear := LinearMap.id
      map_vadd' := fun p y => by simp [vadd_eq_add, add_sub_assoc]
      cont := continuous_id.sub continuous_const }
  have hcomp := hρ'.comp_continuousAffineMap A
  have hlin : A.contLinear = ContinuousLinearMap.id ℝ Pos := by
    ext v
    simp [A]
  have hcomp' : HasFTaylorSeriesUpToOn n (fun x : Pos => ρ (x - z))
      (fun x i => iteratedFDeriv ℝ i ρ (x - z)) Set.univ := by
    refine hcomp.congr_series ?_
    intro i hi x _
    change (iteratedFDeriv ℝ i ρ (A x)).compContinuousLinearMap (fun _ => A.contLinear) =
      iteratedFDeriv ℝ i ρ (x - z)
    rw [hlin]
    ext m
    simp [A]
  let Lv : ℝ →L[ℝ] Pos := (ContinuousLinearMap.id ℝ ℝ).smulRight (rieszKernel α z)
  have hpost := hcomp'.continuousLinearMap_comp Lv
  have hfun : (Lv ∘ fun x : Pos => ρ (x - z)) =
      fun x : Pos => ρ (x - z) • rieszKernel α z := by
    funext x
    simp [Lv, ContinuousLinearMap.smulRight_apply]
  rw [hfun] at hpost
  refine hpost.congr_series ?_
  intro i hi x _
  ext m
  simp [Lv, ContinuousLinearMap.smulRight_apply, ContinuousMultilinearMap.smulRight_apply]

lemma hasFTaylorSeries_rieszField_ball
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) (x₀ : Pos) :
    HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (fun x : Pos => rieszField α f t x)
      (fun x i => rieszFieldIter α (spatialDensity f t) i x) (Metric.ball x₀ 1) := by
  have hbase : BaseProfile α T f := hf.toBaseProfile
  have hρ : ContDiff ℝ (N : WithTop ℕ∞) (spatialDensity f t) :=
    contDiff_spatialDensity hf ht N
  -- bound on the iterated derivative of the density in x
  have hρbound : ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (i : ℕ) (x : Pos), ‖iteratedFDeriv ℝ i (spatialDensity f t) x‖ ≤
        C i * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by
    choose B hB0 hB using fun i => exists_spatialDensityIter_bound hf i
    refine ⟨B, hB0, fun i x => ?_⟩
    rw [iteratedFDeriv_spatialDensity hf ht i x]
    exact hB i t ht x
  choose C hC0 hC using hρbound
  let bd : ℕ → Pos → ℝ := fun i z =>
    (C i * 81) * ((1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖)
  have hbdint : ∀ i : ℕ, Integrable (bd i) (volume : Measure Pos) := fun i =>
    ((integrable_kernel_decay hα x₀).const_mul (C i * 81))
  have hKmeas : Measurable (fun z : Pos => rieszKernel α z) := measurable_rieszKernel α
  have hFT : HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (fun x : Pos => ∫ z : Pos, spatialDensity f t (x - z) • rieszKernel α z)
      (fun x i => ∫ z : Pos,
        (iteratedFDeriv ℝ i (spatialDensity f t) (x - z)).smulRight (rieszKernel α z))
      (Metric.ball x₀ 1) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := (volume : Measure Pos)) (s := Metric.ball x₀ 1) Metric.isOpen_ball
      (bound := bd) ?_ ?_ ?_ ?_
    · intro x hx i hi
      have hiN : i ≤ N := by exact_mod_cast hi
      have hcont1 : Continuous (fun z : Pos =>
          iteratedFDeriv ℝ i (spatialDensity f t) (x - z)) :=
        (hρ.continuous_iteratedFDeriv (m := i) hi).comp
          (continuous_const.sub continuous_id)
      let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin i => Pos) Pos
      have hprod : AEStronglyMeasurable (fun z : Pos =>
          (iteratedFDeriv ℝ i (spatialDensity f t) (x - z), rieszKernel α z))
          (volume : Measure Pos) :=
        hcont1.aestronglyMeasurable.prodMk hKmeas.aestronglyMeasurable
      have hmeas2 : AEStronglyMeasurable (fun z : Pos =>
          (iteratedFDeriv ℝ i (spatialDensity f t) (x - z)).smulRight (rieszKernel α z))
          (volume : Measure Pos) := by
        have h := L.continuous₂.comp_aestronglyMeasurable hprod
        simpa [L, Function.uncurry, ContinuousMultilinearMap.smulRightL_apply] using h
      exact hmeas2
    · refine Filter.Eventually.of_forall fun z x hx i hi => ?_
      have hdist : ‖x₀ - z‖ ≤ ‖x - z‖ + 1 := by
        have hx1 : ‖x - x₀‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hx1' : ‖x₀ - x‖ < 1 := by rwa [norm_sub_rev]
        calc ‖x₀ - z‖ = ‖(x₀ - x) + (x - z)‖ := by congr 1; abel
          _ ≤ ‖x₀ - x‖ + ‖x - z‖ := norm_add_le _ _
          _ ≤ ‖x - z‖ + 1 := by linarith
      have hfac : (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) ≤
          81 * (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) := by
        set a := ‖x - z‖
        set b := ‖x₀ - z‖
        have ha : 0 ≤ a := norm_nonneg _
        have hb : 0 ≤ b := norm_nonneg _
        have hle : 1 + b ^ 2 ≤ 3 * (1 + a ^ 2) := by nlinarith [sq_nonneg (a - 1), sq_nonneg a]
        have hposB : 0 < 1 + b ^ 2 := by positivity
        have hposA : 0 < 1 + a ^ 2 := by positivity
        have h1 : (3 * (1 + a ^ 2)) ^ (-(4 : ℝ)) ≤ (1 + b ^ 2) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hposB hle (by norm_num)
        have h2 : (3 * (1 + a ^ 2)) ^ (-(4 : ℝ)) =
            3 ^ (-(4 : ℝ)) * (1 + a ^ 2) ^ (-(4 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hposA.le]
        have h3 : (3 : ℝ) ^ (-(4 : ℝ)) = (1 / 81 : ℝ) := by
          rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
        rw [h2, h3] at h1
        have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 81 by norm_num)
        calc (1 + a ^ 2) ^ (-(4 : ℝ))
            = 81 * ((1 / 81 : ℝ) * (1 + a ^ 2) ^ (-(4 : ℝ))) := by field_simp
          _ ≤ 81 * (1 + b ^ 2) ^ (-(4 : ℝ)) := this
      have hnorm := ContinuousMultilinearMap.norm_smulRight
        (iteratedFDeriv ℝ i (spatialDensity f t) (x - z)) (rieszKernel α z)
      calc ‖(iteratedFDeriv ℝ i (spatialDensity f t) (x - z)).smulRight
              (rieszKernel α z)‖
          = ‖iteratedFDeriv ℝ i (spatialDensity f t) (x - z)‖ * ‖rieszKernel α z‖ := hnorm
        _ ≤ (C i * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel α z‖ := by
            exact mul_le_mul_of_nonneg_right (hC i (x - z)) (norm_nonneg _)
        _ ≤ (C i * (81 * (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)))) * ‖rieszKernel α z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hfac (hC0 i)
        _ = bd i z := by dsimp [bd]; ring
    · intro i hi
      exact hbdint i
    · refine Filter.Eventually.of_forall fun z => ?_
      exact (hasFTaylorSeries_smul_const (α := α) (hρ := hρ) z).mono (Set.subset_univ _)
  have hfun : (fun x : Pos => ∫ z : Pos,
      spatialDensity f t (x - z) • rieszKernel α z) =
      fun x : Pos => rieszField α f t x := by
    funext x
    exact (rieszField_eq_conv t x).symm
  rw [hfun] at hFT
  exact hFT


lemma contDiff_rieszField
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) :
    ContDiff ℝ (N : WithTop ℕ∞) (fun x : Pos => rieszField α f t x) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  have h := (hasFTaylorSeries_rieszField_ball hα hf ht N x₀).contDiffOn
  exact h.contDiffAt (Metric.ball_mem_nhds x₀ zero_lt_one)

lemma iteratedFDeriv_rieszField
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (m : ℕ) (x : Pos) :
    iteratedFDeriv ℝ m (fun y : Pos => rieszField α f t y) x =
      rieszFieldIter α (spatialDensity f t) m x := by
  have h := hasFTaylorSeries_rieszField_ball hα hf ht m x
  have hx : x ∈ Metric.ball x 1 := Metric.mem_ball_self zero_lt_one
  have hcoef := h.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (le_rfl : (m : WithTop ℕ∞) ≤ (m : WithTop ℕ∞))
    Metric.isOpen_ball.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen m Metric.isOpen_ball hx] at hcoef
  exact hcoef.symm

lemma exists_rieszFieldIter_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖iteratedFDeriv ℝ m (fun y : Pos => rieszField α f t y) x‖ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := exists_spatialDensityIter_bound hf m
  let Iα : ℝ := ∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-α)
  let I₄ : ℝ := ∫ w : Pos, (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ))
  have hIα0 : 0 ≤ Iα := by
    refine integral_nonneg ?_
    intro z
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hI40 : 0 ≤ I₄ := integral_nonneg fun w => by positivity
  let K : ℝ := C * (Iα + I₄)
  have hK0 : 0 ≤ K := mul_nonneg hC0 (add_nonneg hIα0 hI40)
  refine ⟨K, hK0, fun t ht x => ?_⟩
  rw [iteratedFDeriv_rieszField hα hf ht m x]
  have hρcd : ContDiff ℝ (m : WithTop ℕ∞) (spatialDensity f t) :=
    contDiff_spatialDensity hf ht m
  have hcont1 : Continuous (fun z : Pos => iteratedFDeriv ℝ m (spatialDensity f t) (x - z)) :=
    (hρcd.continuous_iteratedFDeriv le_rfl).comp (continuous_const.sub continuous_id)
  have hKmeas : Measurable (fun z : Pos => rieszKernel α z) := measurable_rieszKernel α
  have hmeas : AEStronglyMeasurable (fun z : Pos =>
      (iteratedFDeriv ℝ m (spatialDensity f t) (x - z)).smulRight (rieszKernel α z))
      (volume : Measure Pos) := by
    let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => Pos) Pos
    have hprod : AEStronglyMeasurable (fun z : Pos =>
        (iteratedFDeriv ℝ m (spatialDensity f t) (x - z), rieszKernel α z))
        (volume : Measure Pos) :=
      hcont1.aestronglyMeasurable.prodMk hKmeas.aestronglyMeasurable
    have h := L.continuous₂.comp_aestronglyMeasurable hprod
    simpa [L, Function.uncurry, ContinuousMultilinearMap.smulRightL_apply] using h
  have hint : Integrable (fun z : Pos =>
      (iteratedFDeriv ℝ m (spatialDensity f t) (x - z)).smulRight (rieszKernel α z))
      (volume : Measure Pos) := by
    refine ((integrable_kernel_decay hα x).const_mul C).mono' hmeas ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [ContinuousMultilinearMap.norm_smulRight]
    have hb : ‖iteratedFDeriv ℝ m (spatialDensity f t) (x - z)‖ ≤
        C * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) := by
      rw [iteratedFDeriv_spatialDensity hf ht m (x - z)]
      exact hC t ht (x - z)
    calc ‖iteratedFDeriv ℝ m (spatialDensity f t) (x - z)‖ * ‖rieszKernel α z‖
        ≤ (C * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel α z‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = C * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := by ring
  have hmain : ‖rieszFieldIter α (spatialDensity f t) m x‖ ≤
      ∫ z : Pos, C * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := by
    unfold rieszFieldIter
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hint.norm ((integrable_kernel_decay hα x).const_mul C) ?_
    intro z
    dsimp only
    rw [ContinuousMultilinearMap.norm_smulRight]
    have hb : ‖iteratedFDeriv ℝ m (spatialDensity f t) (x - z)‖ ≤
        C * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) := by
      rw [iteratedFDeriv_spatialDensity hf ht m (x - z)]
      exact hC t ht (x - z)
    calc ‖iteratedFDeriv ℝ m (spatialDensity f t) (x - z)‖ * ‖rieszKernel α z‖
        ≤ (C * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel α z‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = C * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := by ring
  calc ‖rieszFieldIter α (spatialDensity f t) m x‖
      ≤ ∫ z : Pos, C * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := hmain
    _ = C * ∫ z : Pos, (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖ :=
        integral_const_mul _ _
    _ ≤ C * (Iα + I₄) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        have h := integral_kernel_decay_le hα x
        simpa [Iα, I₄] using h
    _ = K := rfl


/-! ## Joint continuity of derivatives from uniform Hölder bounds -/

end RieszChaos
