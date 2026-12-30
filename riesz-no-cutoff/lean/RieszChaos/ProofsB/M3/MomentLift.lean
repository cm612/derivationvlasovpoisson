module

public import RieszChaos.ProofsB.M3.MomentBounds

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Real and extended nonnegative row estimates for a dominated function. -/
theorem mthree_moment_lift {μ : Measure Phase} {α t Q : ℝ} {a : MidScales} {N : ℕ}
    {E F : Phase → Phase → ℝ} (hrows : mthree_moment_bounds μ α E a N Q)
    (hm : Measurable (Function.uncurry F)) (hF : ∀ i j, 0 ≤ F i j)
    (ht : 0 ≤ t) (hQD : 0 ≤ Q * midD a N) (hle : ∀ i j, F i j ≤ t * E i j) :
    (∀ i, (∫⁻ j, ENNReal.ofReal (F i j) ∂μ) ≤ ENNReal.ofReal (t * (Q * midD a N))) ∧
    (∀ j, (∫⁻ i, ENNReal.ofReal (F i j) ∂μ) ≤ ENNReal.ofReal (t * (Q * midD a N))) ∧
    (∀ j, (∫ i, F i j ∂μ) ≤ t * (Q * midD a N)) ∧
    (∀ i, (∫ j, F i j ^ 2 ∂μ) ≤ (t * (Q * midG a N)) ^ 2) ∧
    (∀ i (ζ : Pos), (∫⁻ j, ENNReal.ofReal (F i j * ‖rieszKernel α (position j - ζ)‖) ∂μ) ≤
      ENNReal.ofReal (t * (Q * (a.r N) ^ a.d))) := by
  have hscale {X Y : Phase → ℝ} {m A : ℝ} (hm0 : 0 ≤ m)
      (hXY : ∀ x, X x ≤ m * Y x)
      (hY : (∫⁻ x, ENNReal.ofReal (Y x) ∂μ) ≤ ENNReal.ofReal A) :
      (∫⁻ x, ENNReal.ofReal (X x) ∂μ) ≤ ENNReal.ofReal (m * A) := by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hXY x)).trans ?_
    simp_rw [ENNReal.ofReal_mul hm0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hY _
  have hcolumn (j : Phase) :
      (∫⁻ i, ENNReal.ofReal (F i j) ∂μ) ≤ ENNReal.ofReal (t * (Q * midD a N)) :=
    hscale ht (fun i => hle i j) (hrows.mass_column j)
  refine ⟨fun i => hscale ht (hle i) (hrows.mass_row i), hcolumn, ?_, ?_, ?_⟩
  · intro j
    have hmj : Measurable (fun i => F i j) := hm.comp (measurable_id.prodMk measurable_const)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun i => hF i j) hmj.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ht hQD) (hcolumn j)
  · intro i
    have hmi : Measurable (fun j => F i j ^ 2) :=
      (hm.comp (measurable_const.prodMk measurable_id)).pow_const _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun j => sq_nonneg (F i j))
      hmi.aestronglyMeasurable]
    apply ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
    rw [mul_pow]
    refine hscale (sq_nonneg t) (fun j => ?_) (hrows.square_row i)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hF i j) (hle i j) 2
  · intro i ζ
    refine hscale ht (fun j => ?_) (hrows.weighted_row i ζ)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle i j) (norm_nonneg _)

end RieszChaos.ProofsB
