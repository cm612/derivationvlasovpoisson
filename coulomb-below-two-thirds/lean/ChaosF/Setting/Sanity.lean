module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Part F: sanity lemmas of the setting (proved)

`K_eps(0) = 0`, `K_eps = K` outside `B_eps` (L87: "In particular `K_eps = K` outside `B_eps`"), `K_eps` odd, the numerals
`0.100315` and `10^-6`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set

theorem coreForce_zero (ζ : ℝ → ℝ) (ε : ℝ) : coreForce ζ ε 0 = 0 := by simp [coreForce]

/-- `K_eps = K` outside `B_eps`, when `zeta = 0` on `[1,∞)`. -/
theorem coreForce_eq_kernel {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : ε ≤ ‖x‖) :
    coreForce ζ ε x = CoulombCutoff.coulombKernel 1 x := by
  have hx0 : x ≠ 0 := by
    intro h; subst h; simp at hx; linarith
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h1 : 1 ≤ ‖x‖ / ε := by rw [le_div_iff₀ hε]; linarith
  have hz : ζ (‖x‖ / ε) = 0 := hζ.zero_of_ge _ h1
  unfold coreForce coreProfile CoulombCutoff.coulombKernel
  rw [if_neg hx0, hz, smul_smul]
  congr 1
  rw [zero_mul, zero_add, sub_zero, one_mul, one_mul,
    show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hε.le, Real.rpow_neg (by positivity),
    Real.div_rpow hn.le hε.le, Real.rpow_two, Real.rpow_two]
  field_simp

/-- `K_eps` is odd. -/
theorem coreForce_neg (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : coreForce ζ ε (-x) = -coreForce ζ ε x := by
  by_cases hx : x = 0
  · subst hx; simp [coreForce]
  · unfold coreForce
    rw [if_neg (neg_ne_zero.mpr hx), if_neg hx, norm_neg, smul_neg, smul_neg]

/-- The class `Cutoff` is not empty: `zeta(r) = smoothTransition(4 - 4r)`. -/
theorem exists_cutoff : ∃ ζ : ℝ → ℝ, Cutoff ζ := by
  refine ⟨fun r => Real.smoothTransition (4 - 4 * r), ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn
  · intro a _ b _ hab
    exact Real.smoothTransition.monotone (by linarith)
  · intro r _
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro r _ hr
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro r hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The exponent window is not empty and `1 - 100315 eta = 0.899685`. -/
theorem betaRange_nonempty : ∃ β, BetaRange β := ⟨7 / 10, le_refl _, by norm_num⟩

end ChaosF
