module

public import RieszChaos.ProofsB.InfoGram.EncounterModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Uniform contrast on opposite oscillatory velocity slices -/

@[expose] public section
namespace RieszChaos
open scoped InnerProductSpace RealInnerProductSpace

/-- On the opposite cosine slices, the reference difference divided by
frequency has a uniform transverse component. If the two current velocity
coordinates move by at most d, the normalized score difference moves by
at most twice the normalized error plus twice Ld. -/
theorem infoGram_oscillatory_score (L d E x y x' y' : ℝ) (e₁ e A B : Pos)
    (hL : 0 ≤ L) (he₁ : ‖e₁‖ = 1) (hat : 3/4 ≤ ⟪e₁,e⟫_ℝ)
    (hplus : 3/4 ≤ Real.cos (L*x)) (hminus : Real.cos (L*y) ≤ -3/4)
    (hx : |x'-x| ≤ d) (hy : |y'-y| ≤ d)
    (hA : ‖A-Real.cos (L*x') • e₁‖ ≤ E) (hB : ‖B-Real.cos (L*y') • e₁‖ ≤ E) :
    let A₀ := (Real.cos (L*x)-Real.cos (L*y)) • e₁
    1 ≤ ⟪A₀,e⟫_ℝ ∧ ‖A₀‖ ≤ 2 ∧ ‖(A-B)-A₀‖ ≤ 2*E+2*L*d := by
  dsimp only
  set c := Real.cos (L*x)-Real.cos (L*y)
  have hc₀ : 3/2 ≤ c := by dsimp [c]; linarith
  have hc₂ : c ≤ 2 := by dsimp [c]; linarith [Real.cos_le_one (L*x), Real.neg_one_le_cos (L*y)]
  refine ⟨?_,?_,?_⟩
  · rw [real_inner_smul_left]
    have h := mul_le_mul hc₀ hat (by norm_num : (0:ℝ) ≤ 3/4) (by positivity : 0 ≤ c)
    linarith
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ c),he₁,mul_one]
    exact hc₂
  have help (a b : ℝ) (hab : |a-b| ≤ d) :
      ‖(Real.cos (L*a)-Real.cos (L*b)) • e₁‖ ≤ L*d := by
    rw [norm_smul,Real.norm_eq_abs,he₁,mul_one]
    calc
      _ ≤ |L*a-L*b| := Real.abs_cos_sub_cos_le _ _
      _ = L*|a-b| := by rw [← mul_sub,abs_mul,abs_of_nonneg hL]
      _ ≤ _ := mul_le_mul_of_nonneg_left hab hL
  have hleft : ‖A - Real.cos (L*x) • e₁‖ ≤ E+L*d := by
    rw [show A - Real.cos (L*x) • e₁ =
      (A - Real.cos (L*x') • e₁) + (Real.cos (L*x')-Real.cos (L*x)) • e₁ by
        rw [sub_smul]; abel]
    exact (norm_add_le _ _).trans (add_le_add hA (help x' x hx))
  have hright : ‖B - Real.cos (L*y) • e₁‖ ≤ E+L*d := by
    rw [show B - Real.cos (L*y) • e₁ =
      (B - Real.cos (L*y') • e₁) + (Real.cos (L*y')-Real.cos (L*y)) • e₁ by
        rw [sub_smul]; abel]
    exact (norm_add_le _ _).trans (add_le_add hB (help y' y hy))
  rw [show (A-B)-c • e₁ = (A - Real.cos (L*x) • e₁) - (B - Real.cos (L*y) • e₁) by
    dsimp [c]; rw [sub_smul]; abel]
  exact (norm_sub_le _ _).trans (by linarith)

end RieszChaos
