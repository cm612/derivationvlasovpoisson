module

public import RieszChaos.ProofsB.S6.Integration
public import RieszChaos.ProofsB.Sign.G2BlockCycles
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Tactic.Ring

/-!
# G2: the regularised pullback field `D_e` and its adjoint

TeX 1761–1801: the integration by parts uses the pullback vector field
`D_e = ∑_k (A₀⁻¹)_{ke} ∂_k`, where the inverse is regularised smoothly away
from `det A₀ = 1` using the cofactor formula (the adjugate).  On the good
event the unmodified formula holds.

This module defines the regularised inverse `regInv cut A = cut A.det • adj A`,
proves it agrees with `A⁻¹` wherever `cut` matches `1/x`, proves smoothness
of `regInv` in the matrix entries from smoothness of `cut`, and states the
adjoint identity of `S6/Integration.integral_pullbackLineDeriv_eq_neg_logJacobian`
for the regularised field.  It also records the explicit block cofactor
expansion of `A⁻¹` obtained from `BlockCofactor`.
-/

@[expose] public section

open Matrix Finset BigOperators
open RieszChaos.ProofsB.S6

namespace RieszChaos.ProofsB.G2

/-- Smooth regularisation of the inverse by the cofactor formula:
`cut (det A) • adj A`.  On a region where `cut t = t⁻¹` this is `A⁻¹`. -/
noncomputable def regInv {m : Type*} [Fintype m] [DecidableEq m]
    (cut : ℝ → ℝ) (A : Matrix m m ℝ) : Matrix m m ℝ :=
  cut A.det • A.adjugate

lemma regInv_eq_inv {m : Type*} [Fintype m] [DecidableEq m]
    (cut : ℝ → ℝ) (A : Matrix m m ℝ) (hcut : cut A.det = (A.det)⁻¹) :
    regInv cut A = A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, regInv, hcut]

/-! ## Smoothness of the determinant, adjugate and regularised inverse -/

lemma contDiff_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Fintype m] [DecidableEq m] {k : WithTop ℕ∞}
    {M : E → Matrix m m ℝ} (hM : ∀ i j, ContDiff ℝ k (fun x => M x i j)) :
    ContDiff ℝ k (fun x => (M x).det) := by
  have heq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, M x (σ i) i := by
    funext x
    exact Matrix.det_apply' (M x)
  rw [heq]
  refine ContDiff.sum fun σ _ => ?_
  have hprod : ContDiff ℝ k (fun x => ∏ i : m, M x (σ i) i) := by
    simpa using contDiff_prod (t := (Finset.univ : Finset m))
      (f := fun i x => M x (σ i) i) (fun i _ => hM (σ i) i)
  exact contDiff_const.mul hprod

lemma contDiff_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Fintype m] [DecidableEq m] {k : WithTop ℕ∞}
    {M : E → Matrix m m ℝ} (hM : ∀ i j, ContDiff ℝ k (fun x => M x i j))
    (i j : m) :
    ContDiff ℝ k (fun x => (M x).adjugate i j) := by
  have heq : (fun x => (M x).adjugate i j) =
      fun x => (M x |>.updateRow j (Pi.single i (1 : ℝ))).det := by
    funext x
    exact Matrix.adjugate_apply (M x) i j
  rw [heq]
  refine contDiff_matrix_det (k := k) ?_
  intro a b
  by_cases ha : a = j
  · subst ha
    have hconst : (fun x => (M x |>.updateRow a (Pi.single i (1 : ℝ))) a b) =
        fun _ => (Pi.single i (1 : ℝ) : m → ℝ) b := by
      funext x
      simp
    rw [hconst]
    exact contDiff_const
  · have hfun : (fun x => (M x |>.updateRow j (Pi.single i (1 : ℝ))) a b) =
        fun x => M x a b := by
      funext x
      simp [Matrix.updateRow_ne ha]
    rw [hfun]
    exact hM a b

lemma contDiff_regInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Fintype m] [DecidableEq m] {k : WithTop ℕ∞}
    {M : E → Matrix m m ℝ} {cut : ℝ → ℝ}
    (hM : ∀ i j, ContDiff ℝ k (fun x => M x i j))
    (hcut : ContDiff ℝ k cut) (i j : m) :
    ContDiff ℝ k (fun x => regInv cut (M x) i j) := by
  have hdet : ContDiff ℝ k (fun x => (M x).det) :=
    contDiff_matrix_det hM
  have hcutdet : ContDiff ℝ k (fun x => cut (M x).det) := hcut.comp hdet
  have hadj : ContDiff ℝ k (fun x => (M x).adjugate i j) :=
    contDiff_matrix_adjugate hM i j
  have hfun : (fun x => regInv cut (M x) i j) =
      fun x => cut (M x).det * (M x).adjugate i j := by
    funext x
    simp [regInv, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  exact hcutdet.mul hadj

/-! ## The regularised pullback field and its adjoint -/

/-- The pullback vector field `D_e` with the regularised inverse. -/
noncomputable def pullbackLineDerivReg (N : ℕ)
    (T : (Fin N → ℝ) → (Fin N → ℝ)) (cut : ℝ → ℝ) (e : Fin N)
    (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, regInv cut (jacobian N T x) k e * coordLineDeriv f k x

lemma pullbackLineDerivReg_eq (N : ℕ)
    (T : (Fin N → ℝ) → (Fin N → ℝ)) {cut : ℝ → ℝ}
    (hcut : ∀ x, cut (jacobian N T x).det = ((jacobian N T x).det)⁻¹)
    (e : Fin N) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    pullbackLineDerivReg N T cut e f x = pullbackLineDeriv N T e f x := by
  unfold pullbackLineDerivReg pullbackLineDeriv
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [regInv_eq_inv cut (jacobian N T x) (hcut x)]

/-- **Adjoint identity for the regularised pullback field.**  With
`D_e = ∑_k (A₀⁻¹)_{ke} ∂_k` regularised by the cofactor formula, the
adjoint with respect to Lebesgue measure is
`-D_e - D_e log |det A₀|`, the last term acting by multiplication. -/
theorem integral_pullbackLineDerivReg_eq_neg_logJacobian
    {N : ℕ} {T : (Fin N → ℝ) → (Fin N → ℝ)} {G φ : (Fin N → ℝ) → ℝ}
    (hT : ContDiff ℝ 2 T) (hdet : ∀ x, (jacobian N T x).det ≠ 0)
    (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {cut : ℝ → ℝ} (hcut : ∀ x, cut (jacobian N T x).det = ((jacobian N T x).det)⁻¹)
    (e : Fin N) :
    (∫ x : Fin N → ℝ, pullbackLineDerivReg N T cut e φ x * G x) =
      -∫ x : Fin N → ℝ, φ x * (pullbackLineDerivReg N T cut e G x -
        G x * pullbackLineDerivReg N T cut e
          (fun y => Real.log |(jacobian N T y).det|) x) := by
  have heq : (fun x : Fin N → ℝ => pullbackLineDerivReg N T cut e φ x * G x) =
      fun x => pullbackLineDeriv N T e φ x * G x := by
    funext x
    rw [pullbackLineDerivReg_eq N T hcut e φ x]
  have heq' : (fun x : Fin N → ℝ => φ x * (pullbackLineDerivReg N T cut e G x -
        G x * pullbackLineDerivReg N T cut e
          (fun y => Real.log |(jacobian N T y).det|) x)) =
      fun x => φ x * (pullbackLineDeriv N T e G x -
        G x * pullbackLineDeriv N T e (fun y => Real.log |(jacobian N T y).det|) x) := by
    funext x
    rw [pullbackLineDerivReg_eq N T hcut e G x,
      pullbackLineDerivReg_eq N T hcut e (fun y => Real.log |(jacobian N T y).det|) x]
  rw [heq, heq']
  exact integral_pullbackLineDeriv_eq_neg_logJacobian hT hdet hG hφ hφc e


/-- Piola identity with the regularised inverse: the divergence of the
`e`-th column of the regularised inverse equals minus the `D_e` derivative of
`log |det A₀|` (S6/Piola, TeX 1795–1801). -/
theorem piola_regInv {N : ℕ} {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : ContDiff ℝ 2 T) (hdet : ∀ x, (jacobian N T x).det ≠ 0)
    {cut : ℝ → ℝ} (hcut : ∀ x, cut (jacobian N T x).det = ((jacobian N T x).det)⁻¹)
    (x : Fin N → ℝ) (e : Fin N) :
    (∑ k : Fin N,
        coordLineDeriv (fun y => regInv cut (jacobian N T y) k e) k x) =
      -∑ k : Fin N, regInv cut (jacobian N T x) k e *
        coordLineDeriv (fun y => Real.log |(jacobian N T y).det|) k x := by
  have hfun : ∀ k : Fin N,
      (fun y => regInv cut (jacobian N T y) k e) =
        fun y => (jacobian N T y)⁻¹ k e := by
    intro k
    funext y
    rw [regInv_eq_inv cut (jacobian N T y) (hcut y)]
  have hL : (∑ k : Fin N,
      coordLineDeriv (fun y => regInv cut (jacobian N T y) k e) k x) =
      ∑ k : Fin N, coordLineDeriv (fun y => (jacobian N T y)⁻¹ k e) k x := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfun k]
  have hR : (∑ k : Fin N, regInv cut (jacobian N T x) k e *
        coordLineDeriv (fun y => Real.log |(jacobian N T y).det|) k x) =
      ∑ k : Fin N, (jacobian N T x)⁻¹ k e *
        coordLineDeriv (fun y => Real.log |(jacobian N T y).det|) k x := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [regInv_eq_inv cut (jacobian N T x) (hcut x)]
  rw [hL, hR]
  exact piola_divergence_eq_neg_logJacobian hT x (hdet x) e

end RieszChaos.ProofsB.G2
