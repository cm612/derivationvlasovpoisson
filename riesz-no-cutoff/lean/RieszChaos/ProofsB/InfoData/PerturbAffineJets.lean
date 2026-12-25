module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Finset ContinuousMultilinearMap
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The j-linear tensor of a linear parameter functional. -/
noncomputable def w1LinPower (Q : V→L[ℝ] ℝ) (j : ℕ) :
    V [×j]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap (fun _=>Q)

theorem w1LinPower_apply (Q : V→L[ℝ] ℝ) (j : ℕ) (v : Fin j→V) :
    w1LinPower Q j v=∏ i,Q (v i) := by
  simp [w1LinPower,ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem w1LinPower_norm (Q : V→L[ℝ] ℝ) (j : ℕ) :
    ‖w1LinPower Q j‖≤‖Q‖^j := by
  apply le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
  simp [ContinuousMultilinearMap.norm_mkPiAlgebra]

/-- Exact smooth jets of an exponential of an affine functional. -/
noncomputable def w1ExpAffineJet (b : ℝ) (Q : V→L[ℝ] ℝ) (x : V) :
    FormalMultilinearSeries ℝ V ℝ :=
  fun j=>Real.exp (b+Q x) • w1LinPower Q j

theorem w1_expAffine_taylor (b : ℝ) (Q : V→L[ℝ] ℝ) :
    HasFTaylorSeriesUpToOn  (⊤ : ℕ∞) (fun x=>Real.exp (b+Q x))
      (w1ExpAffineJet b Q) Set.univ := by
  constructor
  · intro x hx
    simp [w1ExpAffineJet,ContinuousMultilinearMap.curry0_apply,w1LinPower_apply]
  · intro j hj x hx
    have he := ((Q.hasFDerivAt (x:=x)).const_add b).exp
    have hd := he.smul_const (w1LinPower Q j)
    have heq : (w1ExpAffineJet b Q x j.succ).curryLeft =
        (Real.exp (b+Q x) • Q).smulRight (w1LinPower Q j) := by
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousMultilinearMap.ext
      intro w
      simp [w1ExpAffineJet,w1LinPower_apply,ContinuousMultilinearMap.curryLeft_apply,Fin.prod_univ_succ,
        ContinuousLinearMap.smulRight_apply,smul_eq_mul]
      ring
    rw [heq]
    exact hd.hasFDerivWithinAt
  · intro j hj
    exact ((Real.continuous_exp.comp (continuous_const.add Q.continuous)).smul continuous_const).continuousOn

theorem w1_expAffine_jet_norm (b : ℝ) (Q : V→L[ℝ] ℝ) (x : V) (j : ℕ) :
    ‖w1ExpAffineJet b Q x j‖≤Real.exp (b+Q x)*‖Q‖^j := by
  unfold w1ExpAffineJet
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (w1LinPower_norm Q j) (Real.exp_pos _).le

end RieszChaos.ProofsB
