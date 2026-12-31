module

public import RieszChaos.ProofsB.Cut.TreeRepSquare
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

/-- Expand the shell choices simultaneously for the repeated seeds of all
components. The remaining forest factors stay in the integrand. -/
theorem cut_tree_multi_shell {Ω σ κ : Type*} [MeasurableSpace Ω]
    [Fintype σ] [Fintype κ] (μ : Measure Ω)
    (P : σ → Ω → ℝ≥0∞) (K : σ → κ → Ω → ℝ≥0∞)
    (W : Ω → ℝ≥0∞) (hW : Measurable W)
    (hK : ∀ b k, Measurable (K b k)) (C : ℝ≥0∞)
    (hdom : ∀ᵐ z ∂μ, ∀ b, P b z ≤ C * ∑ k, K b k z)
    (B : ℝ≥0∞)
    (hb : ∀ x : σ → κ, (∫⁻ z, (∏ b, K b (x b) z) * W z ∂μ) ≤ B) :
    (∫⁻ z, (∏ b, P b z) * W z ∂μ) ≤
      (C * (Fintype.card κ:ℝ≥0∞))^Fintype.card σ * B := by
  classical
  let L := fun (x : σ → κ) z => (∏ b, K b (x b) z) * W z
  have hl (x : σ → κ) : Measurable (L x) :=
    (Finset.measurable_fun_prod _ (fun b _ => hK b (x b))).mul hW
  calc
    _ ≤ ∫⁻ z, C^Fintype.card σ * ∑ x : σ → κ, L x z ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hdom] with z hz
      refine (mul_le_mul' (Finset.prod_le_prod (fun b _ => hz b)) le_rfl).trans_eq ?_
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.prod_sum,mul_assoc,Finset.sum_mul]
    _ = C^Fintype.card σ * ∑ x : σ → κ, ∫⁻ z, L x z ∂μ := by
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun x _ => hl x)),
        lintegral_finsetSum _ (fun x _ => hl x)]
    _ ≤ C^Fintype.card σ * ∑ _x : σ → κ, B := mul_le_mul' le_rfl (Finset.sum_le_sum fun x _ => hb x)
    _ = _ := by simp [mul_pow,mul_assoc]

end RieszChaos.ProofsB
