module

public import CoulombCutoff.Infra.Probability.Bernstein
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-! # A one-coordinate Laplace bound from a replacement envelope -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory ProbabilityTheory Set

private theorem arr_weighted_centered_moment {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (F G : α → ℝ) (hF : Measurable F)
    {M B : ℝ} (hm : ∀ x, |F x| ≤ M) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ B)
    (hg : Integrable (fun x => G x ^ 2) μ)
    (hrep : ∀ x y, F x - F y ≤ G x + G y) :
    let Y := fun x => F x - ∫ y, F y ∂μ
    (∀ x, |Y x| ≤ 2*B) ∧ (∫ x, Y x ^ 2 ∂μ) ≤ 4 * ∫ x, G x ^ 2 ∂μ := by
  intro Y
  have hFi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hm x)
  have hR (x y) : |F x - F y| ≤ G x + G y := by
    rw [abs_le]
    constructor
    · linarith [hrep y x]
    · exact hrep x y
  have hRcap (x y) : |F x - F y| ≤ 2*B :=
    (hR x y).trans (by linarith [(hG x).2,(hG y).2])
  have hI (x : α) : Integrable (fun y => F x-F y) μ := (integrable_const _).sub hFi
  have hYeq (x : α) : Y x = ∫ y, F x - F y ∂μ := by
    rw [integral_sub (integrable_const _) hFi, integral_const, probReal_univ, one_smul]
  have hYcap (x : α) : |Y x| ≤ 2*B := by
    rw [hYeq]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => F x - F y)
        (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hRcap x y))
  have hYm : Measurable Y := hF.sub measurable_const
  have hYsq : Integrable (fun x => Y x ^ 2) μ :=
    (MemLp.of_bound (p := 2) hYm.aestronglyMeasurable (2*B)
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hYcap x)).integrable_sq
  let A := ∫ x, G x ^ 2 ∂μ
  have hvar (x : α) : Y x ^ 2 ≤ 2 * G x ^ 2 + 2*A := by
    have hi : Integrable (fun y => (F x-F y)^2) μ :=
      (MemLp.of_bound (p := 2) (measurable_const.sub hF).aestronglyMeasurable (2*B)
        (Filter.Eventually.of_forall fun y => by
          change ‖F x - F y‖ ≤ 2*B
          simpa only [Real.norm_eq_abs] using hRcap x y)).integrable_sq
    have hcov : ConvexOn ℝ (univ : Set ℝ) (fun r : ℝ => r^2) :=
      (show Even (2:ℕ) by decide).convexOn_pow
    have hjensen := hcov.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun y => mem_univ (F x-F y)) (hI x) hi
    rw [← hYeq] at hjensen
    calc
      _ ≤ ∫ y, (F x-F y)^2 ∂μ := hjensen
      _ ≤ ∫ y, 2*G x^2 + 2*G y^2 ∂μ := by
        refine integral_mono hi ((integrable_const _).add (hg.const_mul 2)) fun y => ?_
        have h := pow_le_pow_left₀ (abs_nonneg _) (hR x y) 2
        rw [sq_abs] at h
        nlinarith [sq_nonneg (G x-G y)]
      _ = _ := by
        rw [integral_add (integrable_const _) (hg.const_mul 2), integral_const,
          probReal_univ, one_smul, integral_const_mul]
  refine ⟨hYcap, ?_⟩
  calc
    _ ≤ ∫ x, 2*G x^2 + 2*A ∂μ :=
      integral_mono hYsq ((hg.const_mul 2).add (integrable_const _)) hvar
    _ = _ := by
      rw [integral_add (hg.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      dsimp [A]
      ring

theorem arr_weighted_laplace {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (F G : α → ℝ) (hF : Measurable F)
    {M B V lam : ℝ} (hm : ∀ x, |F x| ≤ M) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ B)
    (hg : Integrable (fun x => G x ^ 2) μ) (hv : (∫ x, G x ^ 2 ∂μ) ≤ V)
    (hrep : ∀ x y, F x - F y ≤ G x + G y) (hl : 0 ≤ lam) (hb : 2*lam*B ≤ 1) :
    (∫ x, Real.exp (lam * F x) ∂μ) ≤
      Real.exp (lam * (∫ x, F x ∂μ) + 8*lam^2*V) := by
  let m := ∫ x, F x ∂μ
  let Y := fun x => F x - m
  have hFi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hm x)
  have hYmean : (∫ x, Y x ∂μ) = 0 := by
    dsimp [Y]
    rw [integral_sub hFi (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self m
  obtain ⟨hYcap,hYvar⟩ := arr_weighted_centered_moment μ F G hF hm hG hg hrep
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure μ
  have hB : 0 ≤ B := (hG z).1.trans (hG z).2
  have hden : 0 < 2*(1-lam*(2*B)/3) := by nlinarith
  have hcoef : lam^2 / (2*(1-lam*(2*B)/3)) ≤ 2*lam^2 := by
    rw [div_le_iff₀ hden]
    have hh : 1 ≤ 2*(2*(1-lam*(2*B)/3)) := by nlinarith
    calc
      _ = lam^2*1 := (mul_one _).symm
      _ ≤ lam^2*(2*(2*(1-lam*(2*B)/3))) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by ring
  have hbound := CoulombCutoff.bernstein_mgf_le_of_centred μ Y (2*B) (by positivity)
    (hF.sub measurable_const) hYmean (Filter.Eventually.of_forall hYcap) lam hl (by nlinarith)
  change (∫ x, Real.exp (lam*Y x) ∂μ) ≤ _ at hbound
  have hmgf : (∫ x, Real.exp (lam*Y x) ∂μ) ≤ Real.exp (8*lam^2*V) := by
    refine hbound.trans (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ (2*lam^2) * ∫ x, Y x^2 ∂μ :=
        mul_le_mul_of_nonneg_right hcoef (integral_nonneg fun _ => sq_nonneg _)
      _ ≤ (2*lam^2)*(4*V) := mul_le_mul_of_nonneg_left
        (hYvar.trans (mul_le_mul_of_nonneg_left hv (by norm_num))) (by positivity)
      _ = _ := by ring
  have he (x : α) : Real.exp (lam*F x) = Real.exp (lam*m) * Real.exp (lam*Y x) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [Y]
    ring
  simp_rw [he]
  rw [integral_const_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)

end ChaosF.Proofs
