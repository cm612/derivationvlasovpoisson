module

public import RieszChaos.ProofsB.M3.MomentLift

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

structure mthree_moment_jets (μ : Measure Phase) (α : ℝ) (g H M : Phase → Phase → ℝ)
    (a : MidScales) (N : ℕ) (Q : ℝ) : Prop where
  grad_mass : ∀ i, (∫⁻ j, ENNReal.ofReal (g i j) ∂μ) ≤ ENNReal.ofReal (Q * midD a N)
  grad_square : ∀ i, (∫ j, g i j ^ 2 ∂μ) ≤ (Q * midG a N) ^ 2
  grad_weighted : ∀ i (ζ : Pos),
    (∫⁻ j, ENNReal.ofReal (g i j * ‖rieszKernel α (position j - ζ)‖) ∂μ) ≤
      ENNReal.ofReal (Q * (a.r N) ^ a.d)
  hess_mass : ∀ i, (∫⁻ j, ENNReal.ofReal (H i j) ∂μ) ≤ ENNReal.ofReal (Q * midM1 a N)
  hess_column : ∀ j, (∫⁻ i, ENNReal.ofReal (H i j) ∂μ) ≤ ENNReal.ofReal (Q * midM1 a N)
  hess_square : ∀ i, (∫ j, H i j ^ 2 ∂μ) ≤ (Q * midM2 a N) ^ 2
  hess_weighted : ∀ i (ζ : Pos),
    (∫⁻ j, ENNReal.ofReal (‖rieszKernel α (position j - ζ)‖ * H i j) ∂μ) ≤
      ENNReal.ofReal (Q * a.h N * (a.r N) ^ (-1 + a.d))
  third_mass : ∀ i, (∫⁻ j, ENNReal.ofReal (M i j) ∂μ) ≤
    ENNReal.ofReal (Q * (a.h N / a.r N) * midM1 a N)
  third_column : ∀ j, (∫ i, M i j ∂μ) ≤ Q * (a.h N / a.r N) * midM1 a N
  third_square : ∀ i, (∫ j, M i j ^ 2 ∂μ) ≤ (Q * (a.h N / a.r N) * midM2 a N) ^ 2

set_option maxHeartbeats 400000 in
theorem mthree_moment_transfer {μ : Measure Phase} {α Q : ℝ} {a : MidScales} {N : ℕ}
    {E g H M : Phase → Phase → ℝ} (hrows : mthree_moment_bounds μ α E a N Q)
    (hQ : 0 ≤ Q) (hr : 0 < a.r N) (hh : 0 ≤ a.h N)
    (hgm : Measurable (Function.uncurry g)) (hHm : Measurable (Function.uncurry H))
    (hMm : Measurable (Function.uncurry M)) (hg0 : ∀ i j, 0 ≤ g i j)
    (hH0 : ∀ i j, 0 ≤ H i j) (hM0 : ∀ i j, 0 ≤ M i j)
    (hg : ∀ i j, g i j ≤ E i j)
    (hH : ∀ i j, H i j ≤ (2 * (a.h N / a.r N)) * E i j)
    (hM : ∀ i j, M i j ≤ (2 * (a.h N / a.r N)) ^ 2 * E i j) :
    mthree_moment_jets μ α g H M a N (4 * Q) := by
  let t := a.h N / a.r N
  have ht : 0 ≤ t := div_nonneg hh hr.le
  have hD : 0 ≤ midD a N := by unfold midD; positivity
  have hQD := mul_nonneg hQ hD
  obtain ⟨hg1, _, _, hg2, hgW⟩ := mthree_moment_lift hrows hgm hg0
    (t := 1) zero_le_one hQD (by simpa using hg)
  obtain ⟨hH1, hHc, _, hH2, hHW⟩ := mthree_moment_lift hrows hHm hH0
    (t := 2 * t) (by positivity) hQD hH
  obtain ⟨hM1, _, hMc, hM2, _⟩ := mthree_moment_lift hrows hMm hM0
    (t := (2 * t) ^ 2) (sq_nonneg _) hQD hM
  have hG : 0 ≤ midG a N := by unfold midG; positivity
  have hone {x : ℝ} (hx : 0 ≤ x) : 1 * (Q * x) ≤ 4 * Q * x := by
    rw [one_mul]
    nlinarith [mul_nonneg hQ hx]
  have htwo {x : ℝ} (hx : 0 ≤ x) : (2 * t) * (Q * x) ≤ 4 * Q * (t * x) := by
    nlinarith [mul_nonneg ht (mul_nonneg hQ hx)]
  have hthird {x : ℝ} : (2 * t) ^ 2 * (Q * x) = 4 * Q * t * (t * x) := by ring
  have htwoscale : t * (a.r N) ^ a.d = a.h N * (a.r N) ^ (-1 + a.d) := by
    dsimp [t]
    rw [Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_one, div_eq_mul_inv, mul_assoc]
  refine ⟨fun i => (hg1 i).trans (ENNReal.ofReal_le_ofReal (hone hD)),
    fun i => (hg2 i).trans (pow_le_pow_left₀ (by positivity) (hone hG) 2),
    fun i ζ => (hgW i ζ).trans (ENNReal.ofReal_le_ofReal (hone (by positivity))),
    fun i => (hH1 i).trans (ENNReal.ofReal_le_ofReal (htwo hD)),
    fun j => (hHc j).trans (ENNReal.ofReal_le_ofReal (htwo hD)),
    fun i => (hH2 i).trans (pow_le_pow_left₀ (by positivity) (htwo hG) 2), ?_, ?_, ?_, ?_⟩
  · intro i ζ
    simp_rw [mul_comm (‖rieszKernel α (position _ - ζ)‖)]
    refine (hHW i ζ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc (4 * Q)]
    simpa only [← htwoscale] using htwo (x := (a.r N) ^ a.d) (by positivity)
  · intro i
    simpa only [hthird, midM1, t] using hM1 i
  · intro j
    simpa only [hthird, midM1, t] using hMc j
  · intro i
    simpa only [hthird, midM2, t] using hM2 i

end RieszChaos.ProofsB
