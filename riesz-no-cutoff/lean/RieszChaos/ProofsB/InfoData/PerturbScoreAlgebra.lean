module
public import RieszChaos.ProofsB.InfoData.PerturbGlobalField
public import RieszChaos.ProofsB.InfoData.PerturbFlowJet
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open scoped RealInnerProductSpace

/-- Exact three-term comparison of a transported score covector:
initial remainder, inverse-flow jet error, and changed oscillatory phase. -/
theorem w1_score_covector_transport {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V→L[ℝ] ℝ) (Q : E→L[ℝ] ℝ) (I : V→L[ℝ] E)
    (J : E→L[ℝ] E) (D : E→L[ℝ] ℝ) (a b R U Δ : ℝ)
    (hP : ‖P‖≤1) (hQ : ‖Q‖≤1) (hI : ‖I‖≤1) (hQI : Q.comp I=P)
    (hR : ‖D-a•Q‖≤R) (hU : ‖J‖≤U)
    (hΔ : ‖J-ContinuousLinearMap.id ℝ E‖≤Δ) :
    ‖D.comp (J.comp I)-b•P‖≤R*U+|a| *Δ+|a-b| := by
  have he : D.comp (J.comp I)-b•P =
      (D-a•Q).comp (J.comp I)+
      a•(Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I))+(a-b)•P := by
    rw [←hQI]
    ext v
    simp [ContinuousLinearMap.comp_apply,map_sub]
    ring
  have hR0 := (norm_nonneg _).trans hR
  have hU0 := (norm_nonneg _).trans hU
  have hΔ0 := (norm_nonneg _).trans hΔ
  have hJI : ‖J.comp I‖≤U := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hU hI (norm_nonneg _) hU0).trans_eq (mul_one _))
  have hA : ‖(D-a•Q).comp (J.comp I)‖≤R*U :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hR hJI (norm_nonneg _) hR0)
  have hJI' : ‖(J-ContinuousLinearMap.id ℝ E).comp I‖≤Δ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hΔ hI (norm_nonneg _) hΔ0).trans_eq (mul_one _))
  have hQJI : ‖Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I)‖≤Δ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hQ hJI' (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have hB : ‖a•(Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I))‖≤|a| *Δ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hQJI (abs_nonneg _)
  have hC : ‖(a-b)•P‖≤|a-b| := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hP
  rw [he]
  have h₁ := norm_add_le ((D-a•Q).comp (J.comp I))
    (a•(Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I)))
  have h₂ := norm_add_le ((D-a•Q).comp (J.comp I)+a•(Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I)))
    ((a-b)•P)
  linarith only [hA,hB,hC,h₁,h₂]

/-- The derivative of a velocity slice is the restriction of the
full phase covector. The score is exactly its Riesz vector. -/
theorem w1_velocity_score_dual {f : ℝ→Phase→ℝ} {t : ℝ} {z : Phase}
    {D : Phase→L[ℝ] ℝ} (hpos : 0<f t z)
    (hD : HasFDerivAt (fun w=>Real.log (f t w)) D z) :
    innerSL ℝ (velocityScore f t z) = D.comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  unfold velocityScore
  rw [if_neg hpos.ne']
  have hd := hD.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  ext v
  rw [ContinuousLinearMap.comp_apply,innerSL_apply_apply,inner_gradient_left]
  exact congrArg (fun A : Pos→L[ℝ] ℝ=>A v) hd.fderiv

theorem w1_velocity_coord_dual (a : ℝ) :
    innerSL ℝ (a•EuclideanSpace.single (0:Fin 3) (1:ℝ)) =
      a•EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3) := by
  ext v
  simp [innerSL_apply_apply,real_inner_smul_left,EuclideanSpace.inner_single_left]

end RieszChaos.ProofsB
