module

public import RieszChaos.ProofsB.InfoGram.ScoreIntegralEvolution
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A pointwise score integral gives the L² Bochner integral -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped RealInnerProductSpace

private theorem infoGram_L2_inner_eq (μ : Measure Phase) (ψ X : Lp ℝ 2 μ) :
    inner ℝ ψ X = ∫ p,(ψ:Phase→ℝ) p*(X:Phase→ℝ) p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p=>by simp [RCLike.inner_apply,mul_comm]

/-- Identify the pointwise time integral with the L² integral by
testing against arbitrary L² vectors and applying Fubini. No
pointwise evaluation of an L² equivalence class is assumed continuous. -/
theorem infoGram_pointwise_bochner_bridge (μ : Measure Phase) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] (P : ℝ→Lp ℝ 2 μ) (K : ℝ→Phase→ℝ)
    (hP : Integrable P ν)
    (hK : ∀ᵐ s ∂ν,(P s : Phase→ℝ)=ᵐ[μ] K s)
    (Y : Lp ℝ 2 μ) (hY : (Y : Phase→ℝ)=ᵐ[μ] fun p=>∫ s,K s p ∂ν)
    (hi : ∀ ψ : Lp ℝ 2 μ, Integrable (fun p : Phase×ℝ=>
      (ψ : Phase→ℝ) p.1*K p.2 p.1) (μ.prod ν)) :
    Y=∫ s,P s ∂ν := by
  apply ext_inner_left ℝ
  intro ψ
  let F (p : Phase) (s : ℝ) := (ψ : Phase→ℝ) p*K s p
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := hi ψ
  change inner ℝ ψ Y = (innerSL ℝ ψ) (∫ s,P s ∂ν)
  rw [← (innerSL ℝ ψ).integral_comp_comm hP]
  change inner ℝ ψ Y = ∫ s,inner ℝ ψ (P s) ∂ν
  calc
    _ = ∫ p,∫ s,F p s ∂ν ∂μ := by
      rw [infoGram_L2_inner_eq]
      apply integral_congr_ae
      filter_upwards [hY] with p hp
      rw [hp,← integral_const_mul]
    _ = ∫ s,∫ p,F p s ∂μ ∂ν := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hK] with s hs
      rw [infoGram_L2_inner_eq]
      apply integral_congr_ae
      filter_upwards [hs] with p hp
      exact congrArg (fun b=> (ψ : Phase→ℝ) p*b) hp.symm

end RieszChaos.ProofsB
