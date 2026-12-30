module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.VarSup.RapidMoment

/-! # Weights for item (3): Japanese bracket facts and integrability (prefix `sdsa_`)

`sdsa_jb_sq`, `sdsa_one_le_jb`: `⟨z⟩² = 1 + |z|²`.  `sdsa_inv_jb14_le`: the decay weight `⟨z⟩^{-14}` is dominated
by `⟨z⟩^{-8}` on phase space and by `(1+|v|²)^{-7}` for `z = (x,v)`.  `sdsa_integrable_vel`: the latter is integrable
in the velocity variable. -/

@[expose] public section

open MeasureTheory Set Filter

namespace RieszChaos.ProofsB

open RieszChaos

theorem sdsa_one_le_jb (z : Phase) : 1 ≤ japaneseBracket z := by
  unfold japaneseBracket
  have h1 : (1 : ℝ) ≤ 1 + phaseNormSq z := by
    unfold phaseNormSq
    have := sq_nonneg ‖z.1‖
    have := sq_nonneg ‖z.2‖
    linarith
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + phaseNormSq z) := Real.sqrt_le_sqrt h1

theorem sdsa_jb_sq (z : Phase) : japaneseBracket z ^ 2 = 1 + phaseNormSq z := by
  unfold japaneseBracket
  rw [Real.sq_sqrt]
  unfold phaseNormSq
  have := sq_nonneg ‖z.1‖
  have := sq_nonneg ‖z.2‖
  linarith

theorem sdsa_inv_jb14_le_8 (z : Phase) :
    (japaneseBracket z ^ 14)⁻¹ ≤ (japaneseBracket z ^ 8)⁻¹ := by
  apply inv_anti₀ (by have := sdsa_one_le_jb z; positivity)
  exact pow_le_pow_right₀ (sdsa_one_le_jb z) (by norm_num)

theorem sdsa_inv_jb14_le_vel (x v : Pos) :
    (japaneseBracket ((x, v) : Phase) ^ 14)⁻¹ ≤ ((1 + ‖v‖ ^ 2) ^ 7)⁻¹ := by
  have hjb : japaneseBracket ((x, v) : Phase) ^ 14 = (1 + phaseNormSq ((x, v) : Phase)) ^ 7 := by
    rw [show (14 : ℕ) = 2 * 7 by norm_num, pow_mul, sdsa_jb_sq]
  rw [hjb]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  unfold phaseNormSq
  simp only
  have := sq_nonneg ‖x‖
  linarith

theorem sdsa_integrable_vel : Integrable (fun v : Pos => ((1 + ‖v‖ ^ 2) ^ 7)⁻¹) (volume : Measure Pos) := by
  have hfin : (Module.finrank ℝ Pos : ℝ) < 14 := by
    simp [Pos]
    norm_num
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Pos)) hfin
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  have hpos : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by positivity
  rw [show (-14 / 2 : ℝ) = -((7 : ℕ) : ℝ) by norm_num]
  dsimp only
  rw [Real.rpow_neg hpos, Real.rpow_natCast]

end RieszChaos.ProofsB
