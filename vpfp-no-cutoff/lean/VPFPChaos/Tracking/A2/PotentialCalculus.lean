module

public import VPFPChaos.Tracking.A2.ConvolutionTools
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# A2: convolution potentials for the `L²` second Riesz estimate

We introduce the three auxiliary convolutions used in the integration-by-parts proof
of the uniform `L²` second Riesz estimate:
* `R = φ_a * Q`,
* `v = φ_a * div Q`,
* `w = g_a * div Q`,
and prove their basic properties, decay and integrability.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The convolution `φ_a * Q` (vector-valued). -/
noncomputable def trkA2_R (φ : Pos → ℝ) (a : ℝ) (Q : Pos → Pos) : Pos → Pos :=
  MeasureTheory.convolution (trkA2_phiA φ a) Q
    (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure Pos)

/-- The scalar convolution `φ_a * div Q`. -/
noncomputable def trkA2_phiDivQ (φ : Pos → ℝ) (a : ℝ) (Q : Pos → Pos) : Pos → ℝ :=
  MeasureTheory.convolution (trkA2_phiA φ a) (trkA2_div Q)
    (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure Pos)

/-- The scalar convolution `g_a * div Q`. -/
noncomputable def trkA2_w (φ : Pos → ℝ) (a : ℝ) (Q : Pos → Pos) : Pos → ℝ :=
  MeasureTheory.convolution (trkA2_div Q) (trkA2_newton φ a)
    (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure Pos)

lemma trkA2_R_apply (φ : Pos → ℝ) (a : ℝ) (Q : Pos → Pos) (y : Pos) :
    trkA2_R φ a Q y = ∫ z : Pos, trkA2_phiA φ a (y - z) • Q z := by
  unfold trkA2_R
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub_left_eq_self (μ := (volume : Measure Pos))
    (fun z : Pos => trkA2_phiA φ a z • Q (y - z)) y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [sub_sub_cancel]

lemma trkA2_phiDivQ_apply (φ : Pos → ℝ) (a : ℝ) (Q : Pos → Pos) (y : Pos) :
    trkA2_phiDivQ φ a Q y =
      ∫ z : Pos, trkA2_div Q z * trkA2_phiA φ a (y - z) := by
  unfold trkA2_phiDivQ
  rw [MeasureTheory.convolution_mul]
  rw [← integral_sub_left_eq_self (μ := (volume : Measure Pos))
    (fun z : Pos => trkA2_phiA φ a z * trkA2_div Q (y - z)) y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [sub_sub_cancel]
  ring

lemma trkA2_w_apply (φ : Pos → ℝ) (a : ℝ) (Q : Pos → Pos) (y : Pos) :
    trkA2_w φ a Q y =
      ∫ z : Pos, trkA2_div Q z * trkA2_newton φ a (y - z) := by
  unfold trkA2_w
  rw [MeasureTheory.convolution_mul]

/-- A product of a compactly supported continuous function and a continuous function is
integrable. -/
lemma trkA2_integrable_mul_compact {f g : Pos → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (hgc : Continuous g) :
    Integrable (fun z : Pos => f z * g z) := by
  have hcont : Continuous (fun z : Pos => f z * g z) := hfc.mul hgc
  refine trkA2_integrable_of_continuous_compactSupport hcont ?_
  refine HasCompactSupport.of_support_subset_isCompact hfs.isCompact ?_
  intro z hz
  by_contra hcon
  have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hcon
  exact hz (by simp [hfz])

/-- A product of a compactly supported continuous function and a continuous function is
integrable (vector-valued second factor). -/
lemma trkA2_integrable_mul_compact_vec {f : Pos → ℝ} {g : Pos → Pos}
    (hfc : Continuous f) (hfs : HasCompactSupport f) (hgc : Continuous g) :
    Integrable (fun z : Pos => f z • g z) := by
  have hcont : Continuous (fun z : Pos => f z • g z) := hfc.smul hgc
  refine trkA2_integrable_of_continuous_compactSupport hcont ?_
  refine HasCompactSupport.of_support_subset_isCompact hfs.isCompact ?_
  intro z hz
  by_contra hcon
  have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hcon
  exact hz (by simp [hfz])

/-- The divergence of a compactly supported `C¹` vector field has integral zero. -/
lemma trkA2_integral_div_zero {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q)
    (hQs : HasCompactSupport Q) :
    ∫ z : Pos, trkA2_div Q z = 0 := by
  have hcoord0 : ∀ j : Fin 3,
      ∫ z : Pos, fderiv ℝ (fun w : Pos => Q w j) z
        (EuclideanSpace.basisFun (Fin 3) ℝ j) = 0 := by
    intro j
    let qj : Pos → ℝ := fun w => Q w j
    have hqj_cd : ContDiff ℝ 1 qj := trkA2_coord_contDiff hQ j
    have hqj_cont : Continuous qj := hqj_cd.continuous
    have hqj_cs : HasCompactSupport qj := trkA2_coord_hasCompactSupport hQs j
    have hqj_diff : ∀ z : Pos, DifferentiableAt ℝ qj z :=
      fun z => hqj_cd.differentiable one_ne_zero z
    have hderiv_cont : Continuous (fun z : Pos => fderiv ℝ qj z
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
      (hqj_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hderiv_cs : HasCompactSupport (fun z : Pos => fderiv ℝ qj z
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
      (hqj_cs.fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : Pos →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 3) ℝ j)) (by simp)
    have hderiv_int : Integrable (fun z : Pos => fderiv ℝ qj z
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
      hderiv_cont.integrable_of_hasCompactSupport hderiv_cs
    have hqj_int : Integrable qj := hqj_cont.integrable_of_hasCompactSupport hqj_cs
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Pos)) (f := qj) (g := fun _ : Pos => (1 : ℝ))
      (v := EuclideanSpace.basisFun (Fin 3) ℝ j)
      (by simpa using hderiv_int)
      (by
        have : Integrable (fun z : Pos => qj z * (0 : ℝ)) := by simp
        simpa [fderiv_const] using this)
      (by simpa using hqj_int)
      (fun x _ => hqj_diff x)
      (fun x _ => differentiableAt_const (1 : ℝ))
    have hzero : (∫ z : Pos, fderiv ℝ qj z (EuclideanSpace.basisFun (Fin 3) ℝ j)) = 0 := by
      simpa [fderiv_const] using hibp.symm
    exact hzero
  unfold trkA2_div
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun j _ => hcoord0 j
  · intro j _
    have hcont : Continuous (fun z : Pos => fderiv ℝ (fun w : Pos => Q w j) z
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
      (trkA2_coord_contDiff hQ j).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
    have hcs : HasCompactSupport (fun z : Pos => fderiv ℝ (fun w : Pos => Q w j) z
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
      have h1 : HasCompactSupport (fun z : Pos => fderiv ℝ (fun w : Pos => Q w j) z) :=
        (trkA2_coord_hasCompactSupport hQs j).fderiv (𝕜 := ℝ)
      exact h1.comp_left
        (g := fun L : Pos →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 3) ℝ j)) (by simp)
    exact hcont.integrable_of_hasCompactSupport hcs

/-- A continuous function on `ℝ³` decaying like `|x|⁻²` at infinity has square-integrable
norm. -/
lemma trkA2_integrable_sq_of_decay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Pos → F} (hf : Continuous f) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hdecay : ∀ y : Pos, R ≤ ‖y‖ → ‖f y‖ ≤ C * ‖y‖ ^ (-(2 : ℝ))) :
    Integrable (fun y : Pos => ‖f y‖ ^ 2) (volume : Measure Pos) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Pos) R).exists_bound_of_continuousOn
    hf.norm.continuousOn
  set M0 : ℝ := max (max M C) 0 with hM0def
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hM_le : ∀ y ∈ closedBall (0 : Pos) R, ‖f y‖ ≤ M0 := by
    intro y hy
    have h1 : ‖f y‖ ≤ M := by
      have h := hM y hy
      simpa using h
    have hle : M ≤ max (max M C) 0 := le_trans (le_max_left M C) (le_max_left _ 0)
    rw [hM0def]
    exact h1.trans hle
  have hC_le : C ≤ M0 := le_trans (le_max_right M C) (le_max_left _ 0)
  let k : ℝ → ℝ := fun r => if r ≤ R then M0 ^ 2 else C ^ 2 * r ^ (-(4 : ℝ))
  have hk_decay : ∀ y : Pos, ‖f y‖ ^ 2 ≤ k ‖y‖ := by
    intro y
    by_cases hy : ‖y‖ ≤ R
    · have hmem : y ∈ closedBall (0 : Pos) R := by simpa [mem_closedBall, dist_zero_right] using hy
      have hle := hM_le y hmem
      have hle0 : 0 ≤ ‖f y‖ := norm_nonneg _
      have hsq : ‖f y‖ ^ 2 ≤ M0 ^ 2 := by
        have := pow_le_pow_left₀ hle0 hle 2
        simpa using this
      simpa [k, hy] using hsq
    · have hyR : R ≤ ‖y‖ := le_of_lt (lt_of_not_ge hy)
      have hpos : 0 < ‖y‖ := lt_of_lt_of_le hR hyR
      have hdec := hdecay y hyR
      have hsq : ‖f y‖ ^ 2 ≤ (C * ‖y‖ ^ (-(2 : ℝ))) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hdec 2
      have hrw : (C * ‖y‖ ^ (-(2 : ℝ))) ^ 2 = C ^ 2 * ‖y‖ ^ (-(4 : ℝ)) := by
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num
      have hkval : k ‖y‖ = C ^ 2 * ‖y‖ ^ (-(4 : ℝ)) := by
        simp [k, hy]
      rw [hkval]
      exact hsq.trans_eq hrw
  have hk_int : Integrable (fun y : Pos => k ‖y‖) (volume : Measure Pos) := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure Pos))]
    have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
    have hfun : (fun r : ℝ => r ^ (Module.finrank ℝ Pos - 1) • k r) =
        fun r : ℝ => r ^ 2 * k r := by
      funext r
      rw [hfin]
      norm_num [smul_eq_mul]
    rw [hfun]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := by
      ext r
      simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hr
        by_cases h : r ≤ R
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · exact lt_trans hR hr
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun r : ℝ => r ^ 2 * k r) (Icc 0 R) := by
        have heq : ∀ r ∈ Icc (0 : ℝ) R, r ^ 2 * k r = r ^ 2 * M0 ^ 2 := by
          intro r hr
          simp [k, hr.2]
        refine (Continuous.continuousOn ?_).congr heq
        exact (continuous_pow 2).mul continuous_const
      exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    · have hbase : IntegrableOn (fun r : ℝ => C ^ 2 * r ^ (-(2 : ℝ))) (Ioi R) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(2 : ℝ)) < -1) hR).const_mul (C ^ 2)
      refine hbase.congr_fun ?_ measurableSet_Ioi
      intro r hr
      have hnot : ¬ r ≤ R := not_le.mpr hr
      simp only [k, hnot, ite_false]
      have h2 : r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_natCast r 2).symm
      calc C ^ 2 * r ^ (-(2 : ℝ))
          = C ^ 2 * (r ^ 2 * r ^ (-(4 : ℝ))) := by
              congr 1
              rw [h2, ← Real.rpow_add (lt_trans hR hr)]
              norm_num
        _ = r ^ 2 * (C ^ 2 * r ^ (-(4 : ℝ))) := by ring
  refine Integrable.mono' hk_int (hf.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall ?_)
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
  exact hk_decay y

end VPFPChaos.Tracking.A2
