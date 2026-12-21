module

public import CoulombCutoff.Infra.Fluct.Sobolev
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# A Dirac mass lies in `H^{-r}(ℝ⁶)` only for `r > 3`

Realises the remark after Theorem 4 (rev3 L329: "The condition `r > 3` is necessary even for a
single Dirac mass"; node B.1.11, R3.1.5, claim without proof in the paper).

Lean form: `H^{-r}(ℝ⁶)` is the Fourier-side space `HNeg r = L²(ℂ; (1+|ξ|²)^{-r} dξ)` (B.I7.1). The
Fourier transform of `δ_{z₀}` is the character `ξ ↦ e^{-i⟨ξ, z₀⟩}` (`phaseChar ξ z₀`, of modulus
one), so `δ_{z₀} ∈ H^{-r}` iff `∫ (1+|ξ|²)^{-r} dξ < ∞` iff `r > 3` (`dirac_memLp_hneg_iff`):
`dirac_notMem_hneg_of_le_three` is the printed necessity, `dirac_mem_hneg_of_three_lt` the
sufficiency (which is why `fluctElement` is not a junk value for `r > 3`).

Differs from the paper: stated on the Fourier side, where `H^{-r}` is defined in this formalisation;
dimension `6` of the phase space is built into `Phase`.

Main declarations: `dirac_notMem_hneg_of_le_three`, `dirac_mem_hneg_of_three_lt`,
`dirac_memLp_hneg_iff`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- The Fourier character has unit modulus. -/
private theorem dirac_char_norm (ξ z : Phase) : ‖phaseChar ξ z‖ = 1 := by
  simp [phaseChar, Complex.norm_exp, Complex.mul_re]

/-- Square-integrability of the character is exactly finiteness of the weight. -/
private theorem dirac_char_memLp_iff_finite (r : ℝ) (z : Phase) :
    MemLp (fun ξ : Phase => phaseChar ξ z) 2 (hNegWeight r) ↔
      hNegWeight r Set.univ < ∞ := by
  have hc : Continuous (fun ξ : Phase => phaseChar ξ z) := by
    unfold phaseChar
    fun_prop
  have hnorm : ∀ᵐ ξ ∂hNegWeight r, ‖phaseChar ξ z‖ = ‖(1 : ℝ)‖ :=
    Filter.Eventually.of_forall fun ξ => by rw [dirac_char_norm, norm_one]
  rw [memLp_congr_norm hc.aestronglyMeasurable aestronglyMeasurable_const hnorm,
    memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  simp

private theorem dirac_weight_continuous (r : ℝ) :
    Continuous (fun ξ : Phase => (1 + phaseNormSq ξ) ^ (-r)) := by
  apply Continuous.rpow_const
  · unfold phaseNormSq
    fun_prop
  · intro ξ
    exact Or.inl (by unfold phaseNormSq; positivity)

private theorem dirac_weight_finite_iff (r : ℝ) :
    hNegWeight r Set.univ < ∞ ↔
      Integrable (fun ξ : Phase => (1 + phaseNormSq ξ) ^ (-r)) volume := by
  have hnn : 0 ≤ᵐ[volume] (fun ξ : Phase => (1 + phaseNormSq ξ) ^ (-r)) :=
    Filter.Eventually.of_forall fun ξ => by unfold phaseNormSq; positivity
  rw [hNegWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← hasFiniteIntegral_iff_ofReal hnn]
  exact ⟨fun h => ⟨(dirac_weight_continuous r).aestronglyMeasurable, h⟩, fun h => h.hasFiniteIntegral⟩

private theorem dirac_finrank_phase : Module.finrank ℝ Phase = 6 := by
  simp [Phase, Pos, Module.finrank_prod, finrank_euclideanSpace]

/-- At the critical exponent, polar coordinates give the divergent integral of `t⁻¹`. -/
private theorem dirac_not_integrable_radial_tail :
    ¬ Integrable (fun ξ : Phase => (max 1 ‖ξ‖) ^ (-(6 : ℤ))) volume := by
  intro hi
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have hh := (integrable_fun_norm_addHaar (volume : Measure Phase)
    (f := fun t : ℝ => max 1 t ^ (-(6 : ℤ)))).1 hi
  rw [dirac_finrank_phase] at hh
  have hh' := hh.mono_set (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 from Set.Ioi_subset_Ioi (by norm_num))
  have hi' : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ))) (Set.Ioi 1) := by
    refine hh'.congr_fun ?_ measurableSet_Ioi
    intro t ht
    have h₁ : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans h₁
    change t ^ (6 - 1 : ℕ) • (max 1 t) ^ (-(6 : ℤ)) = t ^ (-(1 : ℝ))
    rw [max_eq_right h₁.le, Real.rpow_neg ht0.le, Real.rpow_one]
    norm_num [smul_eq_mul, zpow_neg]
    field_simp
  have h := (integrableOn_Ioi_rpow_iff (show (0 : ℝ) < 1 by norm_num)).1 hi'
  linarith

/-- The Sobolev weight at or below the critical exponent dominates a radial tail. -/
private theorem dirac_radial_tail_le (r : ℝ) (hr : r ≤ 3) (ξ : Phase) :
    (max 1 ‖ξ‖) ^ (-(6 : ℤ)) ≤ 27 * (1 + phaseNormSq ξ) ^ (-r) := by
  let R : ℝ := max 1 ‖ξ‖
  let S : ℝ := 1 + phaseNormSq ξ
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hS : 1 ≤ S := by
    dsimp [S, phaseNormSq]
    nlinarith [sq_nonneg ‖ξ.1‖, sq_nonneg ‖ξ.2‖]
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have h1 : ‖ξ.1‖ ≤ R := (norm_fst_le ξ).trans (le_max_right _ _)
  have h2 : ‖ξ.2‖ ≤ R := (norm_snd_le ξ).trans (le_max_right _ _)
  have hSq : S ≤ 3 * R ^ 2 := by
    have h3 := pow_le_pow_left₀ (norm_nonneg ξ.1) h1 2
    have h4 := pow_le_pow_left₀ (norm_nonneg ξ.2) h2 2
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 ‖ξ‖) 2
    change 1 + (‖ξ.1‖ ^ 2 + ‖ξ.2‖ ^ 2) ≤ 3 * R ^ 2
    change (1 : ℝ) ^ 2 ≤ R ^ 2 at h5
    linarith
  have hCube := pow_le_pow_left₀ hS0.le hSq 3
  calc
    R ^ (-(6 : ℤ)) ≤ 27 * S ^ (-(3 : ℝ)) := by
      rw [zpow_neg, Real.rpow_neg hS0.le]
      have hp : S ^ (3 : ℝ) = S ^ (3 : ℕ) := by
        exact Real.rpow_natCast S 3
      rw [hp]
      norm_num
      rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    _ ≤ 27 * S ^ (-r) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS (by linarith)) (by norm_num)

/-- **`r > 3` is necessary for a Dirac mass** (rev3 L329, R3.1.5; B.1.11): for `r ≤ 3` the Fourier
transform of `δ_{z₀}` is not in `L²((1+|ξ|²)^{-r} dξ)`. -/
theorem dirac_notMem_hneg_of_le_three {r : ℝ} (hr : r ≤ 3) (z₀ : Phase) :
    ¬ MemLp (fun ξ : Phase => phaseChar ξ z₀) 2 (hNegWeight r) := by
  rw [dirac_char_memLp_iff_finite, dirac_weight_finite_iff]
  intro hi
  apply dirac_not_integrable_radial_tail
  refine (hi.const_mul 27).mono_nonneg ?_ ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact Filter.Eventually.of_forall fun ξ => by positivity
  · exact Filter.Eventually.of_forall (dirac_radial_tail_le r hr)

/-- For `r > 3` the Fourier transform of `δ_{z₀}` is in `L²((1+|ξ|²)^{-r} dξ)` (B.1.11). -/
theorem dirac_mem_hneg_of_three_lt {r : ℝ} (hr : 3 < r) (z₀ : Phase) :
    MemLp (fun ξ : Phase => phaseChar ξ z₀) 2 (hNegWeight r) := by
  rw [dirac_char_memLp_iff_finite, dirac_weight_finite_iff]
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have hint : Integrable (fun ξ : Phase => (1 + ‖ξ‖ ^ 2) ^ (-r)) volume := by
    have heq : -(2 * r) / 2 = -r := by ring
    simpa only [heq] using
      (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Phase)) (r := 2 * r)
        (by rw [dirac_finrank_phase]; norm_num; linarith))
  refine hint.mono_nonneg ?_ ?_ ?_
  · exact (dirac_weight_continuous r).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by unfold phaseNormSq; positivity
  · refine Filter.Eventually.of_forall fun ξ => ?_
    have h : ‖ξ‖ ^ 2 ≤ phaseNormSq ξ := by
      unfold phaseNormSq
      rw [Prod.norm_def]
      rcases le_total ‖ξ.1‖ ‖ξ.2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖ξ.1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖ξ.2‖]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- `δ_{z₀} ∈ H^{-r}(ℝ⁶)` iff `r > 3` (B.1.11). -/
theorem dirac_memLp_hneg_iff {r : ℝ} (z₀ : Phase) :
    MemLp (fun ξ : Phase => phaseChar ξ z₀) 2 (hNegWeight r) ↔ 3 < r := by
  constructor
  · intro hm
    by_contra! h
    exact dirac_notMem_hneg_of_le_three h z₀ hm
  · exact fun hr => dirac_mem_hneg_of_three_lt hr z₀

end CoulombCutoff
