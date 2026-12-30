module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
namespace RieszChaos.ProofsB

/-- Weight of the moving density in the logarithm of a mixture. -/
noncomputable def w1MixWeight (a b x : ℝ) : ℝ :=
  a*Real.exp x/(a*Real.exp x+b)

theorem w1_mix_denom_pos {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 0<a+b) (x : ℝ) :
    0<a*Real.exp x+b := by
  by_cases ha' : a=0
  · rw [ha'] at h ⊢
    simpa using h
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha')) (Real.exp_pos _)) hb

theorem w1_mix_weight_unit {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 0<a+b) (x : ℝ) :
    w1MixWeight a b x∈Set.Icc 0 1 := by
  have hp := w1_mix_denom_pos ha hb h x
  exact ⟨div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hp.le,
    (div_le_one hp).2 (le_add_of_nonneg_right hb)⟩

/-- First logarithmic derivative of a positive two-term mixture.
The additive part b may depend on phase but not on the varied parameter. -/
theorem w1_mix_log_deriv {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 0<a+b) (x : ℝ) :
    HasDerivAt (fun y=>Real.log (a*Real.exp y+b)) (w1MixWeight a b x) x := by
  exact (((Real.hasDerivAt_exp x).const_mul a).add_const b).log (ne_of_gt (w1_mix_denom_pos ha hb h x))

/-- Logistic derivative of the mixture coefficient. -/
theorem w1_mix_weight_deriv {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 0<a+b) (x : ℝ) :
    HasDerivAt (w1MixWeight a b) (w1MixWeight a b x*(1-w1MixWeight a b x)) x := by
  have hd := (Real.hasDerivAt_exp x).const_mul a
  have hp := w1_mix_denom_pos ha hb h x
  have H := hd.div (hd.add_const b) (ne_of_gt hp)
  have he : w1MixWeight a b x*(1-w1MixWeight a b x)=
      (a*Real.exp x*(a*Real.exp x+b)-a*Real.exp x*(a*Real.exp x))/(a*Real.exp x+b)^2 := by
    unfold w1MixWeight
    field_simp [hp.ne'] <;> ring
  rw [he]
  exact H

/-- The mixed third-order coefficient has the same uniform bound
as the first two: no inverse of the moving density appears. -/
theorem w1_mix_coeff_bounds {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 0<a+b) (x : ℝ) :
    |w1MixWeight a b x|≤1 ∧
    |w1MixWeight a b x*(1-w1MixWeight a b x)|≤1 ∧
    |w1MixWeight a b x*(1-w1MixWeight a b x)*(1-2*w1MixWeight a b x)|≤1 := by
  obtain ⟨h₀,h₁⟩ := w1_mix_weight_unit ha hb h x
  let w := w1MixWeight a b x
  have h₀' : 0≤w := h₀
  have h₁' : w≤1 := h₁
  have ha₁ : |w|≤1 := by rwa [abs_of_nonneg h₀']
  have ha₂ : |1-w|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have ha₃ : |1-2*w|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  change |w|≤1 ∧ |w*(1-w)|≤1 ∧ |w*(1-w)*(1-2*w)|≤1
  refine ⟨ha₁,?_,?_⟩
  · rw [abs_mul]; exact mul_le_one₀ ha₁ (abs_nonneg _) ha₂
  · rw [abs_mul,abs_mul]
    exact mul_le_one₀ (mul_le_one₀ ha₁ (abs_nonneg _) ha₂) (abs_nonneg _) ha₃

end RieszChaos.ProofsB
