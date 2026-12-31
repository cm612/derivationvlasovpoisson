module
public import RieszChaos.ProofsB.Cut.SymRegParam
public import RieszChaos.ProofsB.Cut.PathH0tCutoff
public import RieszChaos.ProofsB.M3.SymProject

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped InnerProductSpace

noncomputable def cut_sym_pre_kernel (D : CutTrial) (R : ℕ → ℝ) (N : ℕ) (r : ℝ)
    (t : ℝ) (q : Phase × Phase) : ℝ :=
  mthree_raw_symbol_shell 2 D.χ r
    (mthree_truncated_symbol D.χ (R N) (D.a 0) (micClamp D.T t)) q.1 q.2

set_option maxHeartbeats 600000 in
theorem cut_sym_pre_reg (D : CutTrial) (R : ℕ → ℝ)
    (h : cut_sym_data D R) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    let S := cut_sym_pre_kernel D R N r
    CutParam S ∧ ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∀ t q, ‖S t q‖ ≤ B ∧ ‖fderiv ℝ (S t) q‖ ≤ C := by
  intro S
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  let A := fun t => mthree_truncated_symbol D.χ (R N) (D.a 0) (micClamp D.T t)
  let K := shellRieszKernel 2 D.χ r
  have hA := cut_sym_truncated_param D R h N
  have hK : ContDiff ℝ 1 K := (mthree_kernel_smooth D.hχ hr).of_le (by norm_cast)
  let L₁ := ContinuousLinearMap.fst ℝ Phase Phase
  let L₂ := ContinuousLinearMap.snd ℝ Phase Phase
  let L : (Phase×Phase) →L[ℝ] Pos :=
    (ContinuousLinearMap.fst ℝ Pos Pos).comp L₁ -
    (ContinuousLinearMap.fst ℝ Pos Pos).comp L₂
  have h₁ : CutParam (fun (_ : ℝ) (q : Phase×Phase) => L₁ q) :=
    cut_param_smooth (L₁.contDiff.comp contDiff_snd)
  have h₂ : CutParam (fun (_ : ℝ) (q : Phase×Phase) => L₂ q) :=
    cut_param_smooth (L₂.contDiff.comp contDiff_snd)
  let U (t : ℝ) (q : Phase×Phase) := A t (L₁ q)-A t (L₂ q)
  let V (q : Phase×Phase) := K (L q)
  have hU : CutParam U := cut_param_sub (cut_param_comp h₁ hA) (cut_param_comp h₂ hA)
  have hV : ContDiff ℝ 1 V := hK.comp L.contDiff
  have hVp : CutParam (fun (_ : ℝ) q => V q) := cut_param_smooth (hV.comp contDiff_snd)
  have hS : CutParam S := cut_param_inner hU hVp
  obtain ⟨C,hC,HC⟩ := cut_sym_truncated_bound D R h N
  obtain ⟨B,hB,HB⟩ := cut_path_constant_outside_jet K hK (r:=2*r) (y:=0) (fun x hx => by
    have h₁ : 2 ≤ ‖x‖/r := (le_div_iff₀ hr).2 (by linarith)
    have h₂ : 2 ≤ 2*‖x‖/r := (le_div_iff₀ hr).2 (by linarith)
    simp [K,shellRieszKernel,hr,D.hχ.eq_zero _ h₁,D.hχ.eq_zero _ h₂])
  refine ⟨hS,2*C*B, (C*‖L₁‖+C*‖L₂‖)*B+(2*C)*(B*‖L‖),by positivity,by positivity,?_⟩
  intro t q
  have hU0 : ‖U t q‖ ≤ 2*C := (norm_sub_le _ _).trans (by linarith [(HC t (L₁ q)).1,(HC t (L₂ q)).1])
  have hU1 : ‖fderiv ℝ (U t) q‖ ≤ C*‖L₁‖+C*‖L₂‖ := by
    have hD1 := (hA.diff t (L₁ q)).hasFDerivAt.comp q L₁.hasFDerivAt
    have hD2 := (hA.diff t (L₂ q)).hasFDerivAt.comp q L₂.hasFDerivAt
    have he := (hD1.sub hD2).fderiv
    change fderiv ℝ (U t) q = _ at he
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (HC t (L₁ q)).2 (norm_nonneg _)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (HC t (L₂ q)).2 (norm_nonneg _))))
  have hV1 : ‖fderiv ℝ V q‖ ≤ B*‖L‖ := by
    have he := ((hK.differentiable one_ne_zero (L q)).hasFDerivAt.comp q L.hasFDerivAt).fderiv
    change fderiv ℝ V q = _ at he
    rw [he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (HB (L q)).2 (norm_nonneg _))
  have hV0 : ‖V q‖ ≤ B := (HB (L q)).1
  have he : S t = (fun y => ⟪U t y,V y⟫_ℝ) := rfl
  rw [he]
  refine ⟨(norm_inner_le_norm _ _).trans (mul_le_mul hU0 hV0 (norm_nonneg _) (by positivity)),?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y=>?_ )
  rw [fderiv_inner_apply ℝ (hU.diff t q) (hV.differentiable one_ne_zero q)]
  have hy1 : ‖fderiv ℝ (U t) q y‖ ≤ (C*‖L₁‖+C*‖L₂‖)*‖y‖ :=
    ((fderiv ℝ (U t) q).le_opNorm y).trans (mul_le_mul_of_nonneg_right hU1 (norm_nonneg _))
  have hy2 : ‖fderiv ℝ V q y‖ ≤ B*‖L‖*‖y‖ :=
    ((fderiv ℝ V q).le_opNorm y).trans (mul_le_mul_of_nonneg_right hV1 (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
  first
  | exact (add_le_add (mul_le_mul hU0 hy2 (norm_nonneg _) (by positivity))
      (mul_le_mul hy1 hV0 (norm_nonneg _) (by positivity))).trans_eq (by ring)
  | exact (add_le_add (mul_le_mul hy1 hV0 (norm_nonneg _) (by positivity))
      (mul_le_mul hU0 hy2 (norm_nonneg _) (by positivity))).trans_eq (by ring)

end RieszChaos.ProofsB
