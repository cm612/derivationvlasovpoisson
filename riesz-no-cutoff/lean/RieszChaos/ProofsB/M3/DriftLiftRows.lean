module

public import RieszChaos.ProofsB.M3.DriftRows
public import RieszChaos.Estimates.MidScaleShell

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

private theorem mthree_drift_integral_sq_le {μ : Measure Phase} {F B : Phase → ℝ} {q : ℝ}
    (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) (hpoint : ∀ y, F y ≤ B y)
    (hrow : (∫⁻ y, ENNReal.ofReal (B y ^ 2) ∂μ) ≤ ENNReal.ofReal (q ^ 2)) :
    (∫ y, F y ^ 2 ∂μ) ≤ q ^ 2 := by
  have hFm : Measurable (fun y => F y ^ 2) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => sq_nonneg (F y)))
    hFm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg q) ((lintegral_mono fun y =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hF0 y) (hpoint y) 2)).trans hrow)

theorem mthree_drift_rows_lift {μ : Measure Phase} {E G D : Phase → Phase → ℝ}
    (hGm : Measurable (Function.uncurry G)) (hDm : Measurable (Function.uncurry D))
    (hG0 : ∀ i j, 0 ≤ G i j) (hD0 : ∀ i j, 0 ≤ D i j)
    {a : MidScales} {N : ℕ} {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hN : 1 ≤ N)
    (hr : 0 < a.r N) (hh : 0 < a.h N) :
    let r := a.r N
    let h := a.h N
    let d := a.d
    (∀ i j, G i j ≤ E i j) → (∀ i j, D i j ≤ (2 * (h / r)) * E i j) →
    (∀ i,
      (∫⁻ j, ENNReal.ofReal (E i j ^ 2) ∂μ) ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * (-1 + d))) ∧
      (∫⁻ j, ENNReal.ofReal (((2 * (h / r)) * E i j) ^ 2) ∂μ) ≤
        ENNReal.ofReal (C ^ 2 * (h / r) ^ 2 * h * r ^ (2 * (-1 + d))) ∧
      (∫⁻ j, ENNReal.ofReal ((2 * (h / r)) * E j i) ∂μ) ≤ ENNReal.ofReal (C * (h / r) * h * r ^ d)) →
    (∀ i, ∫ j, G i j ^ 2 ∂μ ≤ (C * (N : ℝ) ^ η * midG a N / h) ^ 2) ∧
    (∀ i, ∫ j, D i j ^ 2 ∂μ ≤ (C * (N : ℝ) ^ η * midM2 a N / h) ^ 2) ∧
    (∀ j, ∫⁻ i, ENNReal.ofReal (D i j) ∂μ ≤ ENNReal.ofReal (C * (N : ℝ) ^ η * midM1 a N / h)) := by
  dsimp only
  intro hG hD hrows
  let h := a.h N
  let r := a.r N
  let S := h ^ ((1 : ℝ) / 2) * r ^ (-1 + a.d)
  let P := (N : ℝ) ^ η
  have hP : 1 ≤ P := Real.one_le_rpow (by exact_mod_cast hN) hη
  have hCP : C ≤ C * P := le_mul_of_one_le_right hC hP
  have hhS : (h ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = h := by
    rw [← Real.rpow_natCast (h ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hh.le]
    norm_num
    rfl
  have hrS : (r ^ (-1 + a.d)) ^ (2 : ℕ) = r ^ (2 * (-1 + a.d)) := by
    rw [← Real.rpow_natCast (r ^ (-1 + a.d)), ← Real.rpow_mul hr.le]
    push_cast
    congr 1
    ring
  have hS2 : S ^ 2 = h * r ^ (2 * (-1 + a.d)) := by
    dsimp [S]
    rw [mul_pow, hhS, hrS]
  have hGscale : midG a N / h = S := by
    unfold midG
    change h ^ ((3 : ℝ) / 2) * r ^ (-1 + a.d) / h = S
    rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add_one hh.ne']
    dsimp [S, h, r]
    field_simp
  have hM2scale : midM2 a N / h = (h / r) * S := by
    unfold midM2
    rw [mul_div_assoc, hGscale]
  have hM1scale : midM1 a N / h = (h / r) * h * r ^ a.d := by
    unfold midM1 midD
    change h / r * (h ^ 2 * r ^ a.d) / h = _
    field_simp
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨fun i => ?_, fun i => ?_, fun j => ?_⟩
  · apply mthree_drift_integral_sq_le
      (hGm.comp (measurable_const.prodMk measurable_id)) (hG0 i) (hG i)
    refine (hrows i).1.trans (ENNReal.ofReal_le_ofReal ?_)
    change C ^ 2 * h * r ^ (2 * (-1 + a.d)) ≤ (C * P * midG a N / h) ^ 2
    rw [mul_div_assoc, hGscale, mul_assoc, ← hS2, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hC hS) (mul_le_mul_of_nonneg_right hCP hS) 2
  · apply mthree_drift_integral_sq_le
      (hDm.comp (measurable_const.prodMk measurable_id)) (hD0 i) (hD i)
    refine (hrows i).2.1.trans (ENNReal.ofReal_le_ofReal ?_)
    change C ^ 2 * (h / r) ^ 2 * h * r ^ (2 * (-1 + a.d)) ≤ (C * P * midM2 a N / h) ^ 2
    rw [mul_div_assoc, hM2scale, mul_assoc, ← hS2, ← mul_pow, ← mul_pow, mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCP (by positivity)) 2
  · refine (lintegral_mono (fun i => ENNReal.ofReal_le_ofReal (hD i j))).trans ?_
    refine (hrows j).2.2.trans (ENNReal.ofReal_le_ofReal ?_)
    change C * (h / r) * h * r ^ a.d ≤ C * P * midM1 a N / h
    rw [mul_div_assoc, hM1scale]
    calc
      _ = C * ((h / r) * h * r ^ a.d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCP (by positivity)

end RieszChaos.ProofsB
