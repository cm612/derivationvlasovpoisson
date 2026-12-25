module

public import RieszChaos.ProofsB.GaussianEmpiricalLaws
public import RieszChaos.ProofsB.GaussianCovariance
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Mean and covariance of the empirical vectors

Coordinate moments and zero means of the two one-particle laws
`μ_X = f_0 # (φ_a)_a` and `μ_Y = f_0 # ((U_τ^* φ_a))_a`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

section EuclideanHelpers

variable {l : ℕ}

/-- The L² norm is at most the L¹ norm in finite dimension. -/
lemma euc_norm_le_sum_abs_coord (x : Euc l) :
    ‖x‖ ≤ ∑ a : Fin l, |x.ofLp a| := by
  have hsum_nn : 0 ≤ ∑ a : Fin l, |x.ofLp a| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : ‖x‖ ^ 2 ≤ (∑ a : Fin l, |x.ofLp a|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun a : Fin l => |x.ofLp a|) (fun _ _ => abs_nonneg _)
    simpa [sq_abs] using h
  have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x‖ - ∑ a : Fin l, |x.ofLp a|)]

/-- Standard coordinate vectors of `Euc l`. -/
def eucSingle (a : Fin l) : Euc l :=
  WithLp.toLp 2 (Pi.single a (1 : ℝ) : Fin l → ℝ)

lemma euc_eq_sum_smul_single (x : Euc l) :
    x = ∑ a : Fin l, x.ofLp a • eucSingle a := by
  apply WithLp.ofLp_injective
  funext b
  rw [WithLp.ofLp_sum]
  simp only [WithLp.ofLp_smul, eucSingle, WithLp.ofLp_toLp, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ hib; simp [Ne.symm hib]
  · intro hb; simp at hb

lemma integrable_euc_of_coord {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → Euc l} (h : ∀ a : Fin l, Integrable (fun x => (f x).ofLp a) μ) :
    Integrable f μ := by
  classical
  have hfun : f = fun x => ∑ a : Fin l, (f x).ofLp a • eucSingle a := by
    funext x
    exact euc_eq_sum_smul_single (f x)
  rw [hfun]
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin l)) ?base ?step
  · simpa using integrable_zero (E := Euc l) (μ := μ)
  · intro a s ha ih
    have hsplit : (fun x => ∑ b ∈ insert a s, (f x).ofLp b • eucSingle b) =
        fun x => (f x).ofLp a • eucSingle a +
          ∑ b ∈ s, (f x).ofLp b • eucSingle b := by
      funext x
      rw [Finset.sum_insert ha]
    rw [hsplit]
    exact ((h a).smul_const (eucSingle a)).add ih

lemma integral_euc_coord {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → Euc l} (hf : Integrable f μ) (a : Fin l) :
    (∫ x, f x ∂μ).ofLp a = ∫ x, (f x).ofLp a ∂μ := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) a).integral_comp_comm hf
  simpa using h.symm

end EuclideanHelpers

section XMoments

variable {T : ℝ} {f : ℝ → Phase → ℝ}
  [hfin : IsFiniteMeasure (vlasovMeasure f 0)]
  {l : ℕ} {τ : ℝ}

/-- Boundedness of the test vector along a smooth bounded test family. -/
lemma integrable_testVec (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Integrable (testVec φ) (vlasovMeasure f 0) := by
  classical
  choose C hC0 hCb using fun a => (hφ a).smoothBounded.bounded
  let Csum : ℝ := ∑ a : Fin l, C a
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun a _ => hC0 a
  have hbound : ∀ z : Phase, ‖testVec φ z‖ ≤ Csum := by
    intro z
    refine (euc_norm_le_sum_abs_coord _).trans ?_
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := hCb a z
    simpa [testVec] using h1
  refine Integrable.mono' (integrable_const Csum)
    (continuous_testVec φ hφ).aestronglyMeasurable ?_
  filter_upwards with z
  simpa [Real.norm_eq_abs, abs_of_nonneg hCsum_nn] using hbound z

/-- The mean of the one-particle vector law `testVec φ # f_0` vanishes. -/
lemma integral_testVec_eq_zero (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    ∫ z : Phase, testVec φ z ∂(vlasovMeasure f 0) = 0 := by
  apply WithLp.ofLp_injective
  funext a
  rw [integral_euc_coord (integrable_testVec φ hφ) a]
  have hcoord : (fun z : Phase => (testVec φ z).ofLp a) = φ a := rfl
  rw [hcoord, (hφ a).mean_zero]
  rfl

/-- Coordinate second moments of `testVec φ # f_0` are those of an
orthonormal family. -/
lemma map_testVec_coord_second (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    (a b : Fin l) :
    ∫ z : Euc l, z.ofLp a * z.ofLp b
        ∂((vlasovMeasure f 0).map (testVec φ)) =
      if a = b then (1 : ℝ) else 0 := by
  have hint_ae : AEStronglyMeasurable (fun z : Euc l => z.ofLp a * z.ofLp b)
      (Measure.map (testVec φ) (vlasovMeasure f 0)) := by
    have hc : Continuous (fun z : Euc l => z.ofLp a * z.ofLp b) := by fun_prop
    exact hc.aestronglyMeasurable
  rw [integral_map (measurable_testVec φ hφ).aemeasurable hint_ae]
  have hfun : (fun z : Phase => (testVec φ z).ofLp a *
      (testVec φ z).ofLp b) = fun z => φ a z * φ b z := rfl
  rw [hfun]
  have horth_ite : ⟪(centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
        Lp ℝ 2 (vlasovMeasure f 0)),
      (centredTestClass (vlasovMeasure f 0) (φ b) (hφ b) :
        Lp ℝ 2 (vlasovMeasure f 0))⟫_ℝ = if a = b then (1 : ℝ) else 0 := by
    have h := orthonormal_iff_ite.mp horth a b
    simpa [centredTestClass] using h
  change measuredIntegralInner (vlasovMeasure f 0) (φ a) (φ b) =
    if a = b then (1 : ℝ) else 0
  rw [← smoothBoundedLp_inner (vlasovMeasure f 0) (φ a) (φ b)
    (hφ a).smoothBounded (hφ b).smoothBounded]
  simpa [centredTestClass] using horth_ite

end XMoments

section YMoments

variable {T : ℝ} {f : ℝ → Phase → ℝ}
  (D : LinearisedPropagatorData 2 T f) [hfin : IsFiniteMeasure (vlasovMeasure f 0)]
  {l : ℕ} {τ : ℝ}

lemma inner_const_smoothBoundedLp (φ : Phase → ℝ)
    (hφ : IsCentredTest (vlasovMeasure f 0) φ) :
    ⟪Lp.const 2 (vlasovMeasure f 0) (1 : ℝ),
        smoothBoundedLp (vlasovMeasure f 0) φ hφ.smoothBounded⟫_ℝ =
      ∫ z : Phase, φ z ∂(vlasovMeasure f 0) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (p := 2) (μ := vlasovMeasure f 0) (c := (1 : ℝ)),
    hφ.smoothBounded.memLp (μ := vlasovMeasure f 0) |>.coeFn_toLp] with z hz1 hzφ
  have hzφ' : (smoothBoundedLp (vlasovMeasure f 0) φ hφ.smoothBounded : Phase → ℝ) z =
      φ z := hzφ
  rw [hz1, hzφ']
  simp [Function.const]

lemma integrable_yVec (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Integrable (yVec D (τ := τ) φ hφ) (vlasovMeasure f 0) := by
  refine integrable_euc_of_coord fun a => ?_
  have hmem : MemLp
      (((ContinuousLinearMap.adjoint (D.Ufam τ 0))
          (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
            Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ)
      2 (vlasovMeasure f 0) :=
    Lp.memLp _
  exact hmem.integrable (by simp)

lemma integral_yVec_coord_eq_zero (hT : 0 < T) (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) (a : Fin l) :
    ∫ z : Phase, (yVec D (τ := τ) φ hφ z).ofLp a ∂(vlasovMeasure f 0) = 0 := by
  let f' : Lp ℝ 2 (vlasovMeasure f 0) :=
    smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded
  let g : Lp ℝ 2 (vlasovMeasure f 0) :=
    (ContinuousLinearMap.adjoint (D.Ufam τ 0)) f'
  have hfun : (fun z : Phase => (yVec D (τ := τ) φ hφ z).ofLp a) =
      fun z : Phase => (g : Phase → ℝ) z := rfl
  rw [hfun]
  have hinner : (∫ z : Phase, (g : Phase → ℝ) z ∂(vlasovMeasure f 0)) =
      ⟪Lp.const 2 (vlasovMeasure f 0) (1 : ℝ), g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const (p := 2) (μ := vlasovMeasure f 0) (c := (1 : ℝ))] with z hz
    rw [hz]
    simp
  rw [hinner]
  have hadj : ⟪Lp.const 2 (vlasovMeasure f 0) (1 : ℝ), g⟫_ℝ =
      ⟪D.Ufam τ 0 (Lp.const 2 (vlasovMeasure f 0) (1 : ℝ)), f'⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right]
  rw [hadj]
  have hfix := Ufam_fixes_constants_gauss D hT hτ (1 : ℝ)
  rw [show D.Ufam τ 0 (Lp.const 2 (vlasovMeasure f 0) (1 : ℝ)) =
      Lp.const 2 (vlasovMeasure f 0) (1 : ℝ) from hfix]
  have hconst := inner_const_smoothBoundedLp (f := f) (φ a) (hφ a)
  rw [show f' = smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded from rfl]
  rw [hconst, (hφ a).mean_zero]

/-- Mean zero of the one-particle vector law `yVec # f_0`. -/
lemma integral_yVec_eq_zero (hT : 0 < T) (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    ∫ z : Phase, yVec D (τ := τ) φ hφ z ∂(vlasovMeasure f 0) = 0 := by
  apply WithLp.ofLp_injective
  funext a
  rw [integral_euc_coord (integrable_yVec D (τ := τ) φ hφ) a]
  exact integral_yVec_coord_eq_zero D hT hτ φ hφ a

/-- Coordinate second moments of `yVec # f_0` are those of `1 + B`. -/
lemma map_yVec_coord_second (hT : 0 < T) (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    (a b : Fin l) :
    ∫ z : Euc l, z.ofLp a * z.ofLp b
        ∂((vlasovMeasure f 0).map (yVec D (τ := τ) φ hφ)) =
      (if a = b then (1 : ℝ) else 0) + gaussPLTubeCovMatrix D τ φ hφ a b := by
  have hy_meas := measurable_yVec D (τ := τ) φ hφ
  have hint_ae : AEStronglyMeasurable (fun z : Euc l => z.ofLp a * z.ofLp b)
      (Measure.map (yVec D (τ := τ) φ hφ) (vlasovMeasure f 0)) := by
    have hc : Continuous (fun z : Euc l => z.ofLp a * z.ofLp b) := by fun_prop
    exact hc.aestronglyMeasurable
  rw [integral_map hy_meas.aemeasurable hint_ae]
  have hfun : (fun z : Phase => (yVec D (τ := τ) φ hφ z).ofLp a *
      (yVec D (τ := τ) φ hφ z).ofLp b) =
      fun z : Phase =>
        ((((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
              Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) *
        ((((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (φ b) (hφ b).smoothBounded) :
              Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) := rfl
  rw [hfun]
  let fa : Lp ℝ 2 (vlasovMeasure f 0) :=
    smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded
  let fb : Lp ℝ 2 (vlasovMeasure f 0) :=
    smoothBoundedLp (vlasovMeasure f 0) (φ b) (hφ b).smoothBounded
  have hinner : (∫ z : Phase,
      ((((ContinuousLinearMap.adjoint (D.Ufam τ 0)) fa :
          Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) *
      ((((ContinuousLinearMap.adjoint (D.Ufam τ 0)) fb :
          Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) ∂(vlasovMeasure f 0)) =
      ⟪(ContinuousLinearMap.adjoint (D.Ufam τ 0)) fa,
        (ContinuousLinearMap.adjoint (D.Ufam τ 0)) fb⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards with z
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner]
  -- adjoint: ⟪U† fa, U† fb⟫ = ⟪fa, U (U† fb)⟫
  have hadj : ⟪(ContinuousLinearMap.adjoint (D.Ufam τ 0)) fa,
      (ContinuousLinearMap.adjoint (D.Ufam τ 0)) fb⟫_ℝ =
      ⟪fa, (D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0))) fb⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [hadj]
  -- rewrite in terms of the tube covariance matrix entry
  have horth_ite : ⟪fa, fb⟫_ℝ = if a = b then (1 : ℝ) else 0 := by
    have h := orthonormal_iff_ite.mp horth a b
    simpa [fa, fb, centredTestClass] using h
  have hB := gaussPLTubeCovMatrix_apply D τ φ hφ a b
  have hsplit : ⟪fa, (D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0))) fb⟫_ℝ =
      ⟪fa, fb⟫_ℝ +
        ⟪fa, (D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1) fb⟫_ℝ := by
    have hsub : (D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1) fb =
        (D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0))) fb - fb := rfl
    rw [hsub, inner_sub_right]
    ring
  rw [hsplit, horth_ite]
  have hB' : ⟪fa, (D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1) fb⟫_ℝ =
      gaussPLTubeCovMatrix D τ φ hφ a b := by
    simpa [fa, fb] using hB.symm
  rw [hB']

end YMoments


end

end RieszChaos
