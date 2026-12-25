module

public import RieszChaos.ProofsB.QuadraticTaylorV3
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Real Complex
open scoped InnerProductSpace RealInnerProductSpace NNReal Topology

namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}

lemma iteratedDeriv_cos_mul_one (t x : ℝ) :
    iteratedDeriv 1 (fun y : ℝ => Real.cos (t * y)) x = -t * Real.sin (t * x) := by
  rw [iteratedDeriv_one]
  have h := (Real.hasDerivAt_cos (t * x)).comp x ((hasDerivAt_id x).const_mul t)
  simpa [Function.comp_def, mul_comm] using h.deriv

lemma iteratedDeriv_cos_mul_two (t x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => Real.cos (t * y)) x = -(t ^ 2) * Real.cos (t * x) := by
  have h1 : iteratedDeriv 1 (fun y : ℝ => Real.cos (t * y)) =
      fun y => -t * Real.sin (t * y) := by
    funext y; exact iteratedDeriv_cos_mul_one t y
  rw [show iteratedDeriv 2 (fun y : ℝ => Real.cos (t * y)) =
      deriv (iteratedDeriv 1 (fun y : ℝ => Real.cos (t * y))) from
    iteratedDeriv_succ (n := 1) (f := fun y : ℝ => Real.cos (t * y))]
  rw [h1]
  have h := (Real.hasDerivAt_sin (t * x)).comp x ((hasDerivAt_id x).const_mul t)
  have h2 := h.const_mul (-t)
  have hder := h2.deriv
  simp only [Function.comp_def, mul_one] at hder
  rw [hder]
  ring

lemma iteratedDeriv_cos_mul_three (t x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ => Real.cos (t * y)) x = t ^ 3 * Real.sin (t * x) := by
  have h2 : iteratedDeriv 2 (fun y : ℝ => Real.cos (t * y)) =
      fun y => -(t ^ 2) * Real.cos (t * y) := by
    funext y; exact iteratedDeriv_cos_mul_two t y
  rw [show iteratedDeriv 3 (fun y : ℝ => Real.cos (t * y)) =
      deriv (iteratedDeriv 2 (fun y : ℝ => Real.cos (t * y))) from
    iteratedDeriv_succ (n := 2) (f := fun y : ℝ => Real.cos (t * y))]
  rw [h2]
  have h := (Real.hasDerivAt_cos (t * x)).comp x ((hasDerivAt_id x).const_mul t)
  have h2' := h.const_mul (-(t ^ 2))
  have hder := h2'.deriv
  simp only [Function.comp_def, mul_one] at hder
  rw [hder]
  ring

lemma cos_mul_contDiff (t : ℝ) : ContDiff ℝ 3 (fun y : ℝ => Real.cos (t * y)) := by
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

lemma abs_iteratedDeriv_two_cos_mul_le (t x : ℝ) :
    |iteratedDeriv 2 (fun y : ℝ => Real.cos (t * y)) x| ≤ t ^ 2 := by
  rw [iteratedDeriv_cos_mul_two]
  rw [abs_mul, abs_neg, abs_pow]
  have hcos : |Real.cos (t * x)| ≤ 1 := Real.abs_cos_le_one _
  calc |t| ^ 2 * |Real.cos (t * x)| ≤ |t| ^ 2 * 1 := by gcongr
    _ = t ^ 2 := by rw [sq_abs, mul_one]

lemma abs_iteratedDeriv_three_cos_mul_le (t x : ℝ) :
    |iteratedDeriv 3 (fun y : ℝ => Real.cos (t * y)) x| ≤ |t| ^ 3 := by
  rw [iteratedDeriv_cos_mul_three]
  rw [abs_mul, abs_pow]
  have hsin : |Real.sin (t * x)| ≤ 1 := Real.abs_sin_le_one _
  calc |t| ^ 3 * |Real.sin (t * x)| ≤ |t| ^ 3 * 1 := by gcongr
    _ = |t| ^ 3 := by ring

lemma iteratedDeriv_sin_mul_one (t x : ℝ) :
    iteratedDeriv 1 (fun y : ℝ => Real.sin (t * y)) x = t * Real.cos (t * x) := by
  rw [iteratedDeriv_one]
  have h := (Real.hasDerivAt_sin (t * x)).comp x ((hasDerivAt_id x).const_mul t)
  have hder := h.deriv
  simp only [Function.comp_def, mul_one] at hder
  rw [hder]
  ring

lemma iteratedDeriv_sin_mul_two (t x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => Real.sin (t * y)) x = -(t ^ 2) * Real.sin (t * x) := by
  have h1 : iteratedDeriv 1 (fun y : ℝ => Real.sin (t * y)) =
      fun y => t * Real.cos (t * y) := by
    funext y; exact iteratedDeriv_sin_mul_one t y
  rw [show iteratedDeriv 2 (fun y : ℝ => Real.sin (t * y)) =
      deriv (iteratedDeriv 1 (fun y : ℝ => Real.sin (t * y))) from
    iteratedDeriv_succ (n := 1) (f := fun y : ℝ => Real.sin (t * y))]
  rw [h1]
  have h := (Real.hasDerivAt_cos (t * x)).comp x ((hasDerivAt_id x).const_mul t)
  have h2 := h.const_mul t
  have hder := h2.deriv
  simp only [Function.comp_def, mul_one] at hder
  rw [hder]
  ring

lemma iteratedDeriv_sin_mul_three (t x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ => Real.sin (t * y)) x = -(t ^ 3) * Real.cos (t * x) := by
  have h2 : iteratedDeriv 2 (fun y : ℝ => Real.sin (t * y)) =
      fun y => -(t ^ 2) * Real.sin (t * y) := by
    funext y; exact iteratedDeriv_sin_mul_two t y
  rw [show iteratedDeriv 3 (fun y : ℝ => Real.sin (t * y)) =
      deriv (iteratedDeriv 2 (fun y : ℝ => Real.sin (t * y))) from
    iteratedDeriv_succ (n := 2) (f := fun y : ℝ => Real.sin (t * y))]
  rw [h2]
  have h := (Real.hasDerivAt_sin (t * x)).comp x ((hasDerivAt_id x).const_mul t)
  have h2' := h.const_mul (-(t ^ 2))
  have hder := h2'.deriv
  simp only [Function.comp_def, mul_one] at hder
  rw [hder]
  ring

lemma sin_mul_contDiff (t : ℝ) : ContDiff ℝ 3 (fun y : ℝ => Real.sin (t * y)) := by
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

lemma abs_iteratedDeriv_two_sin_mul_le (t x : ℝ) :
    |iteratedDeriv 2 (fun y : ℝ => Real.sin (t * y)) x| ≤ t ^ 2 := by
  rw [iteratedDeriv_sin_mul_two]
  rw [abs_mul, abs_neg, abs_pow]
  have hsin : |Real.sin (t * x)| ≤ 1 := Real.abs_sin_le_one _
  calc |t| ^ 2 * |Real.sin (t * x)| ≤ |t| ^ 2 * 1 := by gcongr
    _ = t ^ 2 := by rw [sq_abs, mul_one]

lemma abs_iteratedDeriv_three_sin_mul_le (t x : ℝ) :
    |iteratedDeriv 3 (fun y : ℝ => Real.sin (t * y)) x| ≤ |t| ^ 3 := by
  rw [iteratedDeriv_sin_mul_three]
  rw [abs_mul, abs_neg, abs_pow]
  have hcos : |Real.cos (t * x)| ≤ 1 := Real.abs_cos_le_one _
  calc |t| ^ 3 * |Real.cos (t * x)| ≤ |t| ^ 3 * 1 := by gcongr
    _ = |t| ^ 3 := by ring

end
end RieszChaos.PathLossMixture


namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}

lemma measurable_coord (a : Fin l) : Measurable (fun z : Euc l => z a) := by
  simpa using (EuclideanSpace.proj a).continuous.measurable

lemma integrable_coord_mul_of_norm2 {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) (a b : Fin l) :
    Integrable (fun z : Euc l => z a * z b) μ := by
  have hmeas : AEStronglyMeasurable (fun z : Euc l => z a * z b) μ :=
    ((measurable_coord a).mul (measurable_coord b)).aestronglyMeasurable
  refine Integrable.mono' h2 hmeas ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  have ha : |z a| ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z a
    simpa [Real.norm_eq_abs] using this
  have hb : |z b| ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z b
    simpa [Real.norm_eq_abs] using this
  calc |z a| * |z b| ≤ ‖z‖ * ‖z‖ := mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    _ = ‖z‖ ^ 2 := by ring

lemma integrable_coord_of_norm2 {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) (a : Fin l) :
    Integrable (fun z : Euc l => z a) μ := by
  have hmeas : AEStronglyMeasurable (fun z : Euc l => z a) μ :=
    (measurable_coord a).aestronglyMeasurable
  have hbd : Integrable (fun z : Euc l => 1 + ‖z‖ ^ 2) μ :=
    (integrable_const 1).add h2
  refine Integrable.mono' hbd hmeas ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  have ha : |z a| ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z a
    simpa [Real.norm_eq_abs] using this
  have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  exact ha.trans h1

lemma center_eq_zero_of_coord_means {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (hmean : ∀ a : Fin l, ∫ z : Euc l, z a ∂μ = 0) :
    ∫ z : Euc l, z ∂μ = 0 := by
  have hint : Integrable (fun z : Euc l => z) μ := by
    have hbd : Integrable (fun z : Euc l => 1 + ‖z‖ ^ 2) μ :=
      (integrable_const 1).add h2
    refine Integrable.mono' hbd aestronglyMeasurable_id ?_
    filter_upwards with z
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  apply PiLp.ext
  intro a
  have hcomm := (EuclideanSpace.proj a).integral_comp_comm hint
  have hcoord : (fun z : Euc l => (EuclideanSpace.proj a) z) = fun z : Euc l => z a := by
    funext z; rfl
  rw [hcoord, hmean a] at hcomm
  have hproj : (EuclideanSpace.proj a) (∫ z : Euc l, z ∂μ) = 0 := by
    exact hcomm.symm
  simpa using hproj

lemma integral_inner_eq_of_coord_means {μZ μG : Measure (Euc l)}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (h2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (h2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (hmean : ∀ a : Fin l, ∫ z : Euc l, z a ∂μZ = ∫ z : Euc l, z a ∂μG)
    (v : Euc l) :
    ∫ z : Euc l, ⟪v, z⟫_ℝ ∂μZ = ∫ z : Euc l, ⟪v, z⟫_ℝ ∂μG := by
  have hinner : ∀ z : Euc l, ⟪v, z⟫_ℝ = ∑ a : Fin l, v a * z a := by
    intro z
    rw [PiLp.inner_apply]
    simp [mul_comm]
  simp_rw [hinner]
  have hintZ : ∀ a ∈ (Finset.univ : Finset (Fin l)),
      Integrable (fun z : Euc l => v a * z a) μZ := fun a _ =>
    (integrable_coord_of_norm2 h2Z a).const_mul (v a)
  have hintG : ∀ a ∈ (Finset.univ : Finset (Fin l)),
      Integrable (fun z : Euc l => v a * z a) μG := fun a _ =>
    (integrable_coord_of_norm2 h2G a).const_mul (v a)
  rw [integral_finsetSum _ hintZ, integral_finsetSum _ hintG]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul, integral_const_mul, hmean a]

lemma integral_inner_sq_eq_of_second {μZ μG : Measure (Euc l)}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (h2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (h2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (hsecond : ∀ a b : Fin l,
      ∫ z : Euc l, z a * z b ∂μZ = ∫ z : Euc l, z a * z b ∂μG)
    (v : Euc l) :
    ∫ z : Euc l, (⟪v, z⟫_ℝ) ^ 2 ∂μZ = ∫ z : Euc l, (⟪v, z⟫_ℝ) ^ 2 ∂μG := by
  have hinner : ∀ z : Euc l, ⟪v, z⟫_ℝ = ∑ a : Fin l, v a * z a := by
    intro z
    rw [PiLp.inner_apply]
    simp [mul_comm]
  have hsq : ∀ z : Euc l, (⟪v, z⟫_ℝ) ^ 2 =
      ∑ a : Fin l, ∑ b : Fin l, (v a * v b) * (z a * z b) := by
    intro z
    rw [hinner z, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  have htermZ : ∀ a b : Fin l, Integrable (fun z : Euc l =>
      (v a * v b) * (z a * z b)) μZ := fun a b =>
    (integrable_coord_mul_of_norm2 h2Z a b).const_mul _
  have htermG : ∀ a b : Fin l, Integrable (fun z : Euc l =>
      (v a * v b) * (z a * z b)) μG := fun a b =>
    (integrable_coord_mul_of_norm2 h2G a b).const_mul _
  have hsumZ : ∀ a : Fin l, Integrable (fun z : Euc l =>
      ∑ b : Fin l, (v a * v b) * (z a * z b)) μZ := fun a =>
    integrable_finsetSum (Finset.univ) (fun b _ => htermZ a b)
  have hsumG : ∀ a : Fin l, Integrable (fun z : Euc l =>
      ∑ b : Fin l, (v a * v b) * (z a * z b)) μG := fun a =>
    integrable_finsetSum (Finset.univ) (fun b _ => htermG a b)
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun a _ => hsumZ a),
    integral_finsetSum _ (fun a _ => hsumG a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => htermZ a b),
    integral_finsetSum _ (fun b _ => htermG a b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_const_mul, integral_const_mul, hsecond a b]

lemma integral_matQuad_eq_of_second {μZ μG : Measure (Euc l)}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (h2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (h2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (hsecond : ∀ a b : Fin l,
      ∫ z : Euc l, z a * z b ∂μZ = ∫ z : Euc l, z a * z b ∂μG)
    (C : Matrix (Fin l) (Fin l) ℝ) :
    ∫ z : Euc l, matQuad C z ∂μZ = ∫ z : Euc l, matQuad C z ∂μG := by
  have hquad : ∀ z : Euc l, matQuad C z =
      ∑ a : Fin l, ∑ b : Fin l, C a b * (z a * z b) := by
    intro z
    rw [matQuad_eq_dot]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  have htermZ : ∀ a b : Fin l, Integrable (fun z : Euc l =>
      (C a b) * (z a * z b)) μZ := fun a b =>
    (integrable_coord_mul_of_norm2 h2Z a b).const_mul _
  have htermG : ∀ a b : Fin l, Integrable (fun z : Euc l =>
      (C a b) * (z a * z b)) μG := fun a b =>
    (integrable_coord_mul_of_norm2 h2G a b).const_mul _
  have hsumZ : ∀ a : Fin l, Integrable (fun z : Euc l =>
      ∑ b : Fin l, (C a b) * (z a * z b)) μZ := fun a =>
    integrable_finsetSum (Finset.univ) (fun b _ => htermZ a b)
  have hsumG : ∀ a : Fin l, Integrable (fun z : Euc l =>
      ∑ b : Fin l, (C a b) * (z a * z b)) μG := fun a =>
    integrable_finsetSum (Finset.univ) (fun b _ => htermG a b)
  calc ∫ z : Euc l, matQuad C z ∂μZ
      = ∑ a : Fin l, ∑ b : Fin l, C a b * ∫ z : Euc l, z a * z b ∂μZ := by
        simp_rw [hquad]
        rw [integral_finsetSum _ (fun a _ => hsumZ a)]
        apply Finset.sum_congr rfl; intro a _
        rw [integral_finsetSum _ (fun b _ => htermZ a b)]
        apply Finset.sum_congr rfl; intro b _
        rw [integral_const_mul]
    _ = ∑ a : Fin l, ∑ b : Fin l, C a b * ∫ z : Euc l, z a * z b ∂μG := by
        rw [show (∑ a : Fin l, ∑ b : Fin l, C a b * ∫ z : Euc l, z a * z b ∂μZ) =
            (∑ a : Fin l, ∑ b : Fin l, C a b * ∫ z : Euc l, z a * z b ∂μG) from by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [hsecond a b]]
    _ = ∫ z : Euc l, matQuad C z ∂μG := by
        simp_rw [hquad]
        rw [integral_finsetSum _ (fun a _ => hsumG a)]
        apply Finset.sum_congr rfl; intro a _
        rw [integral_finsetSum _ (fun b _ => htermG a b)]
        apply Finset.sum_congr rfl; intro b _
        rw [integral_const_mul]

end
end RieszChaos.PathLossMixture
