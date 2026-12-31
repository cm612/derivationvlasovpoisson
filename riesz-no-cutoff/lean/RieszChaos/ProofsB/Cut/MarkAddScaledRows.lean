module

public import RieszChaos.ProofsB.Cut.MarkAddNorm
public import RieszChaos.Estimates.MidScaleBasic

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- The three numerical conditions in both the spatial and the drift
bundles, written for the appropriate primitive and its jet. -/
structure cut_mark_add_scaled_rows (μ : Measure Phase) (a : MidScales) (N : ℕ)
    (Q : ℝ) (g H : Phase → Phase → ℝ) : Prop where
  grad_square : ∀ i, (∫ j, g i j^2 ∂μ) ≤ (Q*midG a N/(a.h N))^2
  hess_square : ∀ i, (∫ j, H i j^2 ∂μ) ≤ (Q*midM2 a N/(a.h N))^2
  hess_column : ∀ j, (∫⁻ i, ENNReal.ofReal (H i j) ∂μ) ≤
    ENNReal.ofReal (Q*midM1 a N/(a.h N))

/-- The spatial or drift row estimates are stable under an additive jet
with suprema no greater than its two row scales and its column scale. -/
theorem cut_mark_add_scaled_rows_stable
    {μ : Measure Phase} [IsProbabilityMeasure μ] {a : MidScales} {N : ℕ}
    {Q C bg bH : ℝ} (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hbg : 0 ≤ bg) (hbH : 0 ≤ bH)
    (hr : 0 < a.r N) (hh : 0 < a.h N)
    {g H ĝ Ĥ : Phase → Phase → ℝ}
    (hg : ∀ i j, 0 ≤ g i j) (hH : ∀ i j, 0 ≤ H i j)
    (hĝ : ∀ i j, 0 ≤ ĝ i j) (hĤ : ∀ i j, 0 ≤ Ĥ i j)
    (hIg : ∀ i, Integrable (fun j => g i j^2) μ)
    (hIH : ∀ i, Integrable (fun j => H i j^2) μ)
    (hgdom : ∀ i j, ĝ i j ≤ g i j+bg) (hHdom : ∀ i j, Ĥ i j ≤ H i j+bH)
    (hG : bg ≤ C*midG a N/(a.h N)) (hM₂ : bH ≤ C*midM2 a N/(a.h N))
    (hM₁ : bH ≤ C*midM1 a N/(a.h N))
    (H₀ : cut_mark_add_scaled_rows μ a N Q g H) :
    cut_mark_add_scaled_rows μ a N (2*(Q+C)) ĝ Ĥ := by
  have hsq {S b : ℝ} (hb : b ≤ C*S/(a.h N)) :
      2*(Q*S/(a.h N)+b) ≤ (2*(Q+C))*S/(a.h N) := by
    have e : (2*(Q+C))*S/(a.h N) =
        2*(Q*S/(a.h N)+C*S/(a.h N)) := by ring
    rw [e]
    linarith only [hb]
  have hG0 : 0 ≤ midG a N := by unfold midG; positivity
  have hM20 : 0 ≤ midM2 a N := by unfold midM2 midG; positivity
  have hM10 : 0 ≤ midM1 a N := by unfold midM1 midD; positivity
  refine ⟨?_,?_,?_⟩
  · intro i
    exact (cut_mark_add_square (hĝ i) (hg i)
      (div_nonneg (mul_nonneg hQ hG0) hh.le) hbg (hIg i) (hgdom i)
      (H₀.grad_square i)).trans (pow_le_pow_left₀ (by positivity) (hsq hG) 2)
  · intro i
    exact (cut_mark_add_square (hĤ i) (hH i)
      (div_nonneg (mul_nonneg hQ hM20) hh.le) hbH (hIH i) (hHdom i)
      (H₀.hess_square i)).trans (pow_le_pow_left₀ (by positivity) (hsq hM₂) 2)
  · intro j
    refine (cut_mark_add_lintegral (fun i => hH i j)
      (div_nonneg (mul_nonneg hQ hM10) hh.le) hbH (fun i => hHdom i j)
      (H₀.hess_column j)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h₀ : 0 ≤ Q*midM1 a N/(a.h N)+bH := by positivity
    exact (le_mul_of_one_le_left h₀ (by norm_num : (1:ℝ) ≤ 2)).trans (hsq hM₁)

end RieszChaos.ProofsB
