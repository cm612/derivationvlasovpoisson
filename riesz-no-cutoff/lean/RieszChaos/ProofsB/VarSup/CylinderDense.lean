module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import RieszChaos.Setting.Linearised
public import RieszChaos.Infra.CentredL2

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff InnerProductSpace

namespace RieszChaos.ProofsB

/-- Smooth centered functions with bounded values and first derivatives
approximate every centered real (L^2) class for the initial law. -/
theorem varSup_cylinder_dense {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (x : Lp ℝ 2 (vlasovMeasure f 0))
    (hx : (∫ z, x z ∂vlasovMeasure f 0) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Phase → ℝ, ContDiff ℝ 1 g ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z, |g z| ≤ C ∧ ‖fderiv ℝ g z‖ ≤ C) ∧
      (∫ z, g z ∂vlasovMeasure f 0) = 0 ∧
      ∃ hg : MemLp g 2 (vlasovMeasure f 0), ‖hg.toLp g - x‖ < ε := by
  let μ := vlasovMeasure f 0
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨v, hv₀, hvs, hvnear⟩ := (Lp.memLp x).exist_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num) hε₃
  have hvi : MemLp v 2 μ := hvs.continuous.memLp_of_hasCompactSupport hv₀
  let y := hvi.toLp v
  have hnear : ‖y - x‖ ≤ ε / 3 := by
    have heq : eLpNorm (⇑(x - y)) 2 μ = eLpNorm (⇑x - v) 2 μ := by
      apply eLpNorm_congr_ae
      exact (Lp.coeFn_sub x y).trans (EventuallyEq.rfl.sub hvi.coeFn_toLp)
    rw [norm_sub_rev, Lp.norm_def, heq, ← ENNReal.toReal_ofReal hε₃.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvnear
  let a := ∫ z, v z ∂μ
  let g (z : Phase) := v z - a
  have ha : integralCLM₂ μ (y - x) = a := by
    rw [map_sub, integralCLM₂_apply, integralCLM₂_apply, hx, sub_zero]
    exact integral_congr_ae hvi.coeFn_toLp
  have hconst (c : ℝ) : ‖Lp.const 2 μ c‖ = ‖c‖ := by
    rw [Lp.norm_const' (μ := μ) (p := 2) (c := c) (by norm_num) (by norm_num), probReal_univ, Real.one_rpow, mul_one]
  have haBound : ‖a‖ ≤ ‖y - x‖ := by
    rw [← ha, integralCLM₂, innerSL_apply_apply]
    calc
      _ ≤ ‖Lp.const 2 μ (1 : ℝ)‖ * ‖y - x‖ := norm_inner_le_norm (𝕜 := ℝ) _ _
      _ = _ := by rw [hconst, norm_one, one_mul]
  have hv₁ : ContDiff ℝ 1 v := hvs.of_le (by simp)
  have hcont : ContDiff ℝ 1 g := hv₁.sub contDiff_const
  have hg : MemLp g 2 μ := hvi.sub (memLp_const a)
  refine ⟨g, hcont, ?_, ?_, hg, ?_⟩
  · obtain ⟨Cv, hCv⟩ := hv₀.exists_bound_of_continuous hvs.continuous
    obtain ⟨Cd, hCd⟩ := (hv₀.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (hv₁.continuous_fderiv (by simp))
    let C := max (Cv + ‖a‖) Cd
    have hC : 0 ≤ C := (norm_nonneg _).trans ((hCd 0).trans (le_max_right _ _))
    refine ⟨C, hC, fun z => ⟨?_, ?_⟩⟩
    · rw [← Real.norm_eq_abs]
      calc
        ‖g z‖ ≤ ‖v z‖ + ‖a‖ := norm_sub_le (v z) a
        _ ≤ Cv + ‖a‖ := add_le_add (hCv z) le_rfl
        _ ≤ C := le_max_left _ _
    · change ‖fderiv ℝ (fun q => v q - a) z‖ ≤ C
      rw [fderiv_sub_const]
      exact (hCd z).trans (le_max_right _ _)
  · change (∫ z, v z - a ∂μ) = 0
    rw [integral_sub (hvi.integrable (by norm_num)) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  · change ‖(hvi.sub (memLp_const a)).toLp (v - fun _ => a) - x‖ < ε
    rw [MemLp.toLp_sub hvi (memLp_const a), MemLp.toLp_const]
    change ‖y - Lp.const 2 μ a - x‖ < ε
    rw [sub_right_comm y]
    have hdist := norm_sub_le (y - x) (Lp.const 2 μ a)
    rw [hconst] at hdist
    linarith

end RieszChaos.ProofsB
