module

public import VPFPChaos.Tracking.A1.Angular
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Block A1: radial profile and geometric helpers

This file introduces the radial profile `trkA1_prof` of a radial function on `ℝ³`, proves
the geometric identity expressing `‖r e₁ - y‖` in terms of the chord length `trkA1_u`, and
records the elementary conversion between an integral over `Ioi 0` and an interval integral.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open scoped NNReal ENNReal

/-- The radial profile of `ρ` evaluated at `R`, namely `ρ (R e₁)`. -/
noncomputable def trkA1_prof (ρ : Pos → ℝ) (R : ℝ) : ℝ :=
  ρ (R • trkA1_e1)

/-- A radial function equals its profile evaluated at the norm. -/
lemma trkA1_prof_radial {ρ : Pos → ℝ} (hrad : ∃ f : ℝ → ℝ, ∀ y : Pos, ρ y = f ‖y‖)
    (y : Pos) : ρ y = trkA1_prof ρ ‖y‖ := by
  obtain ⟨f, hf⟩ := hrad
  rw [hf y]
  unfold trkA1_prof
  rw [hf (‖y‖ • trkA1_e1)]
  have hn : ‖‖y‖ • trkA1_e1‖ = ‖y‖ := by
    rw [norm_smul, trkA1_e1_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
  rw [hn]

/-- The profile of a continuous radial function is continuous. -/
lemma trkA1_prof_continuous {ρ : Pos → ℝ} (hρ : Continuous ρ) :
    Continuous (trkA1_prof ρ) :=
  hρ.comp (continuous_id.smul continuous_const)

/-- The profile of a nonnegative function is nonnegative. -/
lemma trkA1_prof_nonneg {ρ : Pos → ℝ} (hρ : ∀ y, 0 ≤ ρ y) (R : ℝ) :
    0 ≤ trkA1_prof ρ R :=
  hρ _

/-- The profile vanishes beyond the support radius. -/
lemma trkA1_prof_eq_zero_of_lt {ρ : Pos → ℝ} {A : ℝ}
    (hsupp : ∀ y : Pos, ρ y ≠ 0 → ‖y‖ ≤ A) {R : ℝ} (hR : A < R) :
    trkA1_prof ρ R = 0 := by
  by_contra hne
  have hle : |R| ≤ A := by
    have := hsupp (R • trkA1_e1) hne
    rwa [norm_smul, trkA1_e1_norm, mul_one, Real.norm_eq_abs] at this
  have hA0 : 0 ≤ A := le_trans (abs_nonneg R) hle
  have hRpos : 0 < R := lt_of_le_of_lt hA0 hR
  rw [abs_of_pos hRpos] at hle
  linarith

/-- The inner product with the first basis vector is the first coordinate. -/
lemma trkA1_inner_e1 (y : Pos) : inner ℝ trkA1_e1 y = y 0 := by
  simpa [trkA1_e1] using EuclideanSpace.inner_single_left (0 : Fin 3) (1 : ℝ) y

/-- Norm identity expressing the chord length `‖r e₁ - y‖` through `trkA1_u`. -/
lemma trkA1_norm_sub_smul_e1 (r : ℝ) (y : Pos) :
    ‖r • trkA1_e1 - y‖ = Real.sqrt (trkA1_u r ‖y‖ (y 0 / ‖y‖)) := by
  have hsq : ‖r • trkA1_e1 - y‖ ^ 2 = trkA1_u r ‖y‖ (y 0 / ‖y‖) := by
    unfold trkA1_u
    rw [norm_sub_sq_real]
    have h1 : ‖r • trkA1_e1‖ ^ 2 = r ^ 2 := by
      rw [norm_smul, trkA1_e1_norm, mul_one, Real.norm_eq_abs, sq_abs]
    rw [h1]
    have h2 : inner ℝ (r • trkA1_e1) y = r * (y 0) := by
      rw [inner_smul_left, trkA1_inner_e1]
      simp
    rw [h2]
    have hmul : ‖y‖ * (y 0 / ‖y‖) = y 0 := by
      by_cases hR : ‖y‖ = 0
      · have hy0 : y = 0 := norm_eq_zero.mp hR
        simp [hy0]
      · exact mul_div_cancel₀ _ hR
    have h3 : 2 * r * ‖y‖ * (y 0 / ‖y‖) = 2 * r * y 0 := by
      rw [mul_assoc (2 * r) ‖y‖ (y 0 / ‖y‖), hmul]
    rw [h3]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- An integral over `Ioi 0` of a function vanishing beyond `A` equals an interval integral. -/
lemma trkA1_integral_Ioi_eq_interval {F : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hzero : ∀ R : ℝ, A < R → F R = 0) :
    ∫ R in Ioi (0 : ℝ), F R = ∫ R in (0 : ℝ)..A, F R := by
  have hmeas : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  let G : ℝ → ℝ := (Ioi (0 : ℝ)).indicator F
  have hGzero : ∀ R : ℝ, R ∉ Ioc (0 : ℝ) A → G R = 0 := by
    intro R hR
    by_cases hpos : 0 < R
    · have hgt : A < R := by
        have : R ≤ 0 ∨ A < R := by
          by_contra h; push_neg at h; exact hR ⟨hpos, h.2⟩
        exact this.resolve_left (not_le.mpr hpos)
      have hmem : R ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr hpos
      simp [G, Set.indicator_of_mem hmem, hzero R hgt]
    · have hnot : R ∉ Ioi (0 : ℝ) := by simpa using hpos
      simp [G, Set.indicator_of_notMem hnot]
  have h1 : ∫ R in Ioi (0 : ℝ), F R = ∫ R, G R := by
    rw [← integral_indicator hmeas]
  have h2 : ∫ R, G R = ∫ R in Ioc (0 : ℝ) A, G R :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hGzero).symm
  have h3 : ∫ R in Ioc (0 : ℝ) A, G R = ∫ R in Ioc (0 : ℝ) A, F R := by
    refine setIntegral_congr_fun measurableSet_Ioc fun R hR => ?_
    have hmem : R ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr hR.1
    simp only [G, Set.indicator_of_mem hmem]
  rw [h1, h2, h3, intervalIntegral.integral_of_le hA]

/-- A set integral of `ofReal` over `Ioo (-1) 1` equals the `ofReal` of the interval integral. -/
lemma trkA1_lintegral_Ioo_ofReal_eq {F : ℝ → ℝ}
    (hFint : IntegrableOn F (Ioo (-1 : ℝ) 1)) (hFnn : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ F t) :
    ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (F t) =
      ENNReal.ofReal (∫ t in (-1 : ℝ)..1, F t) := by
  have h1 : ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (F t) =
      ∫⁻ t, ENNReal.ofReal (F t) ∂(volume.restrict (Ioo (-1 : ℝ) 1)) := rfl
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hFint
    (ae_restrict_of_forall_mem measurableSet_Ioo hFnn)]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (integral_Ioc_eq_integral_Ioo).symm

/-- A set lintegral of `ofReal` over `Ioi 0` of a function supported in `[0, A]` equals
the `ofReal` of its interval integral over `(0, A)`. -/
lemma trkA1_lintegral_Ioi_ofReal_eq {G : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hGcont : ContinuousOn G (Icc (0 : ℝ) A))
    (hGzero : ∀ R : ℝ, A < R → G R = 0)
    (hGnn : ∀ R : ℝ, 0 < R → 0 ≤ G R) :
    ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (G R) =
      ENNReal.ofReal (∫ R in (0 : ℝ)..A, G R) := by
  have hIntIcc : IntegrableOn G (Icc (0 : ℝ) A) := hGcont.integrableOn_Icc
  have hIntIoi : IntegrableOn G (Ioi (0 : ℝ)) := by
    refine hIntIcc.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
    intro R hR
    have hRpos : 0 < R := hR.1
    have hnot : R ∉ Icc (0 : ℝ) A := hR.2
    have hgt : A < R := by
      by_contra hle
      exact hnot ⟨hRpos.le, le_of_not_gt hle⟩
    exact hGzero R hgt
  rw [← ofReal_integral_eq_lintegral_ofReal hIntIoi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun R hR => hGnn R hR)]
  congr 1
  exact trkA1_integral_Ioi_eq_interval hA hGzero


end VPFPChaos.Tracking.A1
