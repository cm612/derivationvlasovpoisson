module

public import ThermalChaos.Setting.Geometry
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Algebra.Module.ZLattice.Summable

/-! Fourier characters of the lifted three-dimensional unit torus.

Provenance (Part E copy): from Part C `VPFPChaos/Infra/Torus/FourierModes.lean` (read-only source); namespace `VPFPChaos.Torus` changed to `ThermalChaos.Torus`, Part C imports replaced by the Part E prelude and geometry. Declarations: Frequency, frequencyVec, phaseCLM, mode, phaseCLM_apply, mode_contDiff, mode_norm, phaseCLM_norm_le, iteratedFDeriv_mode, norm_iteratedFDeriv_mode_le, eigenvalue, phaseCLM_basis, laplacian_mode, torusPoint, mode_eq_mFourier.
-/

@[expose] public section

namespace ThermalChaos.Torus

open CoulombCutoff InnerProductSpace MeasureTheory Set
open scoped Topology ENNReal

/-- Integer Fourier frequencies for the three-dimensional unit torus. -/
abbrev Frequency := Fin 3 → ℤ

noncomputable def frequencyVec (n : Frequency) : Pos := WithLp.toLp 2 (fun i => (n i : ℝ))

/-- The complex argument of the exponential character is real-linear. -/
noncomputable def phaseCLM (n : Frequency) : Pos →L[ℝ] ℂ :=
  (2*(Real.pi:ℂ)*Complex.I) • (RCLike.ofRealCLM.comp (innerSL ℝ (frequencyVec n)))

noncomputable def mode (n : Frequency) (x : Pos) : ℂ := Complex.exp (phaseCLM n x)

theorem phaseCLM_apply (n : Frequency) (x : Pos) :
    phaseCLM n x = 2*(Real.pi:ℂ)*Complex.I*(inner ℝ (frequencyVec n) x : ℂ) := by
  rfl

theorem mode_contDiff (n : Frequency) {k : ℕ∞} : ContDiff ℝ k (mode n) :=
  (phaseCLM n).contDiff.cexp

theorem mode_norm (n : Frequency) (x : Pos) : ‖mode n x‖ = 1 := by
  rw [mode,Complex.norm_exp,phaseCLM_apply]
  simp [Complex.mul_re,Complex.mul_im]

theorem phaseCLM_norm_le (n : Frequency) : ‖phaseCLM n‖ ≤ (2*Real.pi)*‖frequencyVec n‖ := by
  apply (phaseCLM n).opNorm_le_bound (by positivity)
  intro x
  rw [phaseCLM_apply,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Complex.norm_real,show ‖(2:ℂ)‖ = 2 by norm_num,
    Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,Real.norm_eq_abs]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (frequencyVec n) x) (show 0 ≤ (2:ℝ)*Real.pi by positivity)

theorem iteratedFDeriv_mode (n : Frequency) (k : ℕ) (x : Pos) (v : Fin k → Pos) :
    iteratedFDeriv ℝ k (mode n) x v = mode n x * ∏ j, phaseCLM n (v j) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (mode n)) x :=
      (mode_contDiff n (k := (k+1:ℕ))).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k) x
    rw [hd.iteratedFDeriv_succ_apply_left']
    have he : (fun y => iteratedFDeriv ℝ k (mode n) y (Fin.tail v)) =
        fun y => mode n y * (∏ j, phaseCLM n (Fin.tail v j)) := by
      funext y
      exact ih y _
    rw [he]
    have h := (phaseCLM n).hasFDerivAt (x := x) |>.cexp
    have h' := h.mul_const (∏ j, phaseCLM n (Fin.tail v j))
    change HasFDerivAt (fun y => mode n y * (∏ j, phaseCLM n (Fin.tail v j))) _ x at h'
    rw [h'.fderiv,Fin.prod_univ_succ]
    change (∏ j, phaseCLM n (Fin.tail v j)) * (mode n x * phaseCLM n (v 0)) =
      mode n x * (phaseCLM n (v 0) * ∏ j, phaseCLM n (v (Fin.succ j)))
    simp only [Fin.tail]
    ring

theorem norm_iteratedFDeriv_mode_le (n : Frequency) (k : ℕ) (x : Pos) :
    ‖iteratedFDeriv ℝ k (mode n) x‖ ≤ ((2*Real.pi)*‖frequencyVec n‖)^k := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [iteratedFDeriv_mode,norm_mul,mode_norm,one_mul,norm_prod]
  calc
    _ ≤ ∏ j, ((2*Real.pi)*‖frequencyVec n‖)*‖v j‖ := by
      apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      intro i _
      exact ((phaseCLM n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (phaseCLM_norm_le n) (norm_nonneg _))
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- The eigenvalue of minus the Laplacian on an integer character. -/
noncomputable def eigenvalue (n : Frequency) : ℝ := (2*Real.pi)^2 * ‖frequencyVec n‖^2

private theorem phaseCLM_basis (n : Frequency) (j : Fin 3) :
    phaseCLM n (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      2*(Real.pi:ℂ)*Complex.I*(n j:ℂ) := by
  rw [phaseCLM_apply,EuclideanSpace.inner_basisFun_real]
  rfl

theorem laplacian_mode (n : Frequency) (x : Pos) :
    Laplacian.laplacian (mode n) x = -(eigenvalue n:ℂ)*mode n x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_mode,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,phaseCLM_basis,eigenvalue,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,sq_abs,frequencyVec]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination ((mode n x)*(2*(Real.pi:ℂ))^2*(n i:ℂ)^2) * Complex.I_sq

/-- The lifted point in the product of additive circles. -/
def torusPoint (x : Pos) : UnitAddTorus (Fin 3) := fun j => (x j : AddCircle (1:ℝ))

theorem mode_eq_mFourier (n : Frequency) (x : Pos) :
    mode n x = UnitAddTorus.mFourier n (torusPoint x) := by
  rw [mode,phaseCLM_apply,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,torusPoint,AddCircle.fourier_coe_apply,
    Complex.ofReal_one,div_one,dotProduct,star_trivial,frequencyVec]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end ThermalChaos.Torus
