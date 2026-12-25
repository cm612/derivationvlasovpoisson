module
public import RieszChaos.ProofsB.InfoData.PerturbPhaseLadder

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped RealInnerProductSpace ContDiff

/-- The linear covector in the derivative of the phase bracket. -/
noncomputable def w1BracketCovector (z : Phase) : Phase→L[ℝ] ℝ :=
  (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos) +
  (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos)

theorem w1BracketCovector_sub (z w : Phase) :
    w1BracketCovector z-w1BracketCovector w=w1BracketCovector (z-w) := by
  apply ContinuousLinearMap.ext
  intro x
  simp [w1BracketCovector,inner_sub_left]
  <;> ring

theorem w1BracketCovector_norm (z : Phase) : ‖w1BracketCovector z‖≤2*‖z‖ := by
  have h1 := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ z.1) (ContinuousLinearMap.fst ℝ Pos Pos)
  have h2 := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ z.2) (ContinuousLinearMap.snd ℝ Pos Pos)
  rw [innerSL_apply_norm] at h1 h2
  have h1' := h1.trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Pos Pos))
  have h2' := h2.trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ Pos Pos))
  unfold w1BracketCovector
  have h := norm_add_le ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))
    ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))
  rw [Prod.norm_def]
  linarith [le_max_left ‖z.1‖ ‖z.2‖,le_max_right ‖z.1‖ ‖z.2‖]

theorem w1_jb_fderiv_formula (z : Phase) :
    fderiv ℝ japaneseBracket z=(japaneseBracket z)⁻¹ • w1BracketCovector z := by
  let P := ContinuousLinearMap.fst ℝ Pos Pos
  let Q := ContinuousLinearMap.snd ℝ Pos Pos
  have h₁ := (P.hasFDerivAt (x:=z)).norm_sq
  have h₂ := (Q.hasFDerivAt (x:=z)).norm_sq
  let D := (2 • innerSL ℝ z.1).comp P+(2 • innerSL ℝ z.2).comp Q
  have hD : HasFDerivAt (fun w : Phase=>1+phaseNormSq w) D z := by
    unfold phaseNormSq D
    exact (h₁.add h₂).const_add 1
  have h0 : 1+phaseNormSq z≠0 := ne_of_gt (by linarith [phaseNormSq_nonneg z])
  have h := hD.sqrt h0
  change fderiv ℝ (fun w=>Real.sqrt (1+phaseNormSq w)) z=_
  rw [h.fderiv]
  change (1/(2*japaneseBracket z)) • D = _
  apply ContinuousLinearMap.ext
  intro x
  simp [D,P,Q,w1BracketCovector]
  field_simp [(japaneseBracket_pos z).ne']
  <;> ring

/-- Uniform Hessian bound via a globally Lipschitz first covector.
The bracket is unbounded, but neither of its positive-order jets
through order two grows at infinity. -/
theorem w1_jb_fderiv_lipschitz (z w : Phase) :
    ‖fderiv ℝ japaneseBracket z-fderiv ℝ japaneseBracket w‖≤6*‖z-w‖ := by
  let J := japaneseBracket
  have hz : 1≤J z := (le_max_left _ _).trans (w1_jb_norm_comparison z).1
  have hw : 1≤J w := (le_max_left _ _).trans (w1_jb_norm_comparison w).1
  have hzpos := japaneseBracket_pos z
  have hwpos := japaneseBracket_pos w
  have hJ : |J z-J w|≤2*‖z-w‖ := by
    rw [←Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>w1_jb_smooth.differentiable (by simp) x)
      (fun x _=>w1_jb_fderiv_bound x) (mem_univ _) (mem_univ _)
  have hv : ‖w1BracketCovector w‖≤2*J w := (w1BracketCovector_norm w).trans
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (w1_jb_norm_comparison w).1) (by norm_num))
  rw [w1_jb_fderiv_formula,w1_jb_fderiv_formula]
  change ‖(J z)⁻¹ • w1BracketCovector z-(J w)⁻¹ • w1BracketCovector w‖≤_
  have he : (J z)⁻¹ • w1BracketCovector z-(J w)⁻¹ • w1BracketCovector w =
      (J z)⁻¹ • (w1BracketCovector z-w1BracketCovector w)+
        ((J z)⁻¹-(J w)⁻¹) • w1BracketCovector w := by
    apply ContinuousLinearMap.ext
    intro x
    simp
    <;> ring
  rw [he,w1BracketCovector_sub]
  have h₁ : ‖(J z)⁻¹ • w1BracketCovector (z-w)‖≤2*‖z-w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hzpos)]
    exact (mul_le_mul_of_nonneg_left (w1BracketCovector_norm _) (inv_nonneg.mpr hzpos.le)).trans
      (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hz))
  have he' : |(J z)⁻¹-(J w)⁻¹|=|J z-J w|/(J z*J w) := by
    rw [show (J z)⁻¹-(J w)⁻¹=(J w-J z)/(J z*J w) by field_simp [hzpos.ne',hwpos.ne'] <;> ring,
      abs_div,abs_sub_comm (J w),abs_of_pos (mul_pos hzpos hwpos)]
  have h₂ : ‖((J z)⁻¹-(J w)⁻¹) • w1BracketCovector w‖≤4*‖z-w‖ := by
    rw [norm_smul,Real.norm_eq_abs,he']
    calc
      _ ≤ (|J z-J w|/(J z*J w))*(2*J w) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 2*|J z-J w|/J z := by field_simp [hzpos.ne',hwpos.ne']
      _ ≤ 2*|J z-J w| := div_le_self (by positivity) hz
      _ ≤ _ := by linarith
  exact (norm_add_le _ _).trans (by linarith)

end RieszChaos.ProofsB
