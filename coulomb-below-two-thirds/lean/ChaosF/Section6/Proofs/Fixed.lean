module

public import ChaosF.Section6.PredDefs

/-! # Fixed cutoffs of Section 6: existence of `Prof` (`S6.exists_prof`)

The profile `P` is built from `Real.smoothTransition`; the radial bumps are normalised `smoothTransition (1 - |x|²/ρ²)`.
Helper names carry the prefix `fx`.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open ChaosF.S6

/-- Unnormalised radial bump of radius `ρ` on the position space. -/
noncomputable def fxBump (ρ : ℝ) (x : CoulombCutoff.Pos) : ℝ := Real.smoothTransition (1 - ‖x‖ ^ 2 / ρ ^ 2)

/-- Normalised radial bump of radius `ρ`. -/
noncomputable def fxPsi (ρ : ℝ) (x : CoulombCutoff.Pos) : ℝ := (∫ y, fxBump ρ y)⁻¹ * fxBump ρ x

lemma fx_contDiff (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fxBump ρ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : CoulombCutoff.Pos => 1 - ‖x‖ ^ 2 / ρ ^ 2) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)
  exact Real.smoothTransition.contDiff.comp h1

lemma fx_nonneg (ρ : ℝ) (x : CoulombCutoff.Pos) : 0 ≤ fxBump ρ x :=
  Real.smoothTransition.nonneg _

lemma fx_radial (ρ : ℝ) (x y : CoulombCutoff.Pos) (h : ‖x‖ = ‖y‖) : fxBump ρ x = fxBump ρ y := by
  simp only [fxBump, h]

lemma fx_support (ρ : ℝ) (hρ : 0 < ρ) (x : CoulombCutoff.Pos) (hx : ρ < ‖x‖) : fxBump ρ x = 0 := by
  unfold fxBump
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : ρ ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have : 1 ≤ ‖x‖ ^ 2 / ρ ^ 2 := by
    rw [one_le_div (by positivity)]
    exact hsq.le
  linarith

lemma fx_one (ρ : ℝ) (hρ : 0 < ρ) : fxBump ρ 0 = 1 := by
  unfold fxBump
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
  exact Real.smoothTransition.one

lemma fx_integral_pos (ρ : ℝ) (hρ : 0 < ρ) : 0 < ∫ y, fxBump ρ y := by
  have hc : HasCompactSupport (fxBump ρ) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : CoulombCutoff.Pos) ρ)
    intro x hx
    apply fx_support ρ hρ x
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (fx_contDiff ρ).continuous hc
    (fun x => fx_nonneg ρ x) (by rw [fx_one ρ hρ]; norm_num) (x := 0)

lemma fx_isBump (ρ : ℝ) (hρ : 0 < ρ) : ChaosF.S6.IsBump ρ (fxPsi ρ) where
  smooth := contDiff_const.mul (fx_contDiff ρ)
  radial := fun x y h => by simp only [fxPsi, fx_radial ρ x y h]
  nonneg := fun x => mul_nonneg (inv_nonneg.2 (integral_nonneg fun y => fx_nonneg ρ y)) (fx_nonneg ρ x)
  support := fun x hx => by simp only [fxPsi, fx_support ρ hρ x hx, mul_zero]
  one := by
    unfold fxPsi
    rw [integral_const_mul, inv_mul_cancel₀ (fx_integral_pos ρ hρ).ne']

/-- The fixed cutoffs of Section 6. -/
noncomputable def fxProf : ChaosF.S6.Prof where
  φ := fun r => Real.smoothTransition (2 - r)
  χ := fun r => Real.smoothTransition (2 - r)
  ω := fun r => Real.smoothTransition (r - 1)
  ωm := fun r => Real.smoothTransition ((19 - 5 * r) / 3)
  ψm := fxPsi (1 / 10)
  φm := fun r => max 0 (min 1 (2 - |r|))
  ψ := fxPsi 1

/-- The fixed cutoffs exist (`S6.exists_prof`). -/
theorem exists_prof_proof : ∃ P : Prof, P.Ok := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => Real.smoothTransition (2 - r)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hω : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => Real.smoothTransition (r - 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hωm : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => Real.smoothTransition ((19 - 5 * r) / 3)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const 3)
  have hφm_lip : LipschitzWith 1 (fun r : ℝ => max 0 (min 1 (2 - |r|))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, max_comm 0, max_comm 0]
    calc |max (min 1 (2 - |x|)) 0 - max (min 1 (2 - |y|)) 0| ≤ |min 1 (2 - |x|) - min 1 (2 - |y|)| :=
          abs_max_sub_max_le_abs _ _ _
      _ ≤ max |(1:ℝ) - 1| |(2 - |x|) - (2 - |y|)| :=
          abs_min_sub_min_le_max _ _ _ _
      _ = |(2 - |x|) - (2 - |y|)| := by simp
      _ = |(|y| - |x|)| := by ring_nf
      _ ≤ |y - x| := abs_abs_sub_abs_le_abs_sub y x
      _ = |x - y| := abs_sub_comm _ _
  refine ⟨fxProf, ?_⟩
  refine
    { φ := { smooth := hφ
             range := fun r => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
             inner := fun r hr => Real.smoothTransition.one_of_one_le (by linarith)
             outer := fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith) }
      χ := { smooth := hφ
             range := fun r => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
             inner := fun r hr => Real.smoothTransition.one_of_one_le (by linarith)
             outer := fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith) }
      χ_pos := fun r hr => Real.smoothTransition.pos_of_pos (by linarith)
      ω := ⟨hω, fun r => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
            fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith),
            fun r hr => Real.smoothTransition.one_of_one_le (by linarith)⟩
      ωm := ⟨hωm, fun r => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
             fun r hr => Real.smoothTransition.one_of_one_le (by norm_num at hr ⊢; linarith),
             fun r hr => Real.smoothTransition.zero_of_nonpos (by norm_num at hr ⊢; linarith)⟩
      ψm := fx_isBump (1 / 10) (by norm_num)
      φm := ⟨⟨1, hφm_lip⟩, fun r => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
             fun r hr => by
               have h1 : (1 : ℝ) ≤ 2 - |r| := by linarith
               show max 0 (min 1 (2 - |r|)) = 1
               rw [min_eq_left h1]; norm_num,
             fun r hr => by
               have h1 : 2 - |r| ≤ 0 := by linarith
               show max 0 (min 1 (2 - |r|)) = 0
               rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]⟩
      ψ := fx_isBump 1 one_pos }

end ChaosF.Proofs
