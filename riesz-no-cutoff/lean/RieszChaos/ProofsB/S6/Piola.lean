module

public import RieszChaos.ProofsB.S6.Core
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Jacobian matrix calculus and the Piola/log-Jacobian identity

For a map `T : (Fin n → ℝ) → (Fin n → ℝ)` this file defines its Jacobian
matrix in the standard coordinate basis, the pullback vector field given by
columns of the inverse Jacobian, and proves:

* symmetry of first partial derivatives of Jacobian entries for `C²` maps;
* the cofactor formula for the derivative of the inverse matrix along a
  curve;
* the Piola identity
  `div (A⁻¹ e) = - D_e log |det A|`,
  which is the log-Jacobian term in the integration-by-parts argument of
  `lem:sign` (TeX 1761–1801).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Matrix

namespace RieszChaos.ProofsB.S6

/-- The `k`-th vector of the standard basis of `Fin n → ℝ`. -/
noncomputable def coordBasis (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  Pi.single k (1 : ℝ)

/-- The Jacobian matrix of `T` at `x` in the standard basis:
entry `(a,b)` is `∂_b T_a(x)`. -/
noncomputable def jacobian (n : ℕ) (T : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => fderiv ℝ T x (coordBasis n b) a

/-- Derivative along the coordinate line `t ↦ x + t e_k`. -/
noncomputable def coordLineDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (x + t • coordBasis n k)) 0

noncomputable def jacEntryDerivCLM (n : ℕ)
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (a b : Fin n) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  let app : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.apply (𝕜 := ℝ) (E' := (Fin n → ℝ)) (Fₗ' := (Fin n → ℝ))
  let ev : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj a).comp (app (coordBasis n b))
  ev.comp (fderiv ℝ (fderiv ℝ T) x)

private lemma hasFDerivAt_jacobian_entry {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (x : Fin n → ℝ) (a b : Fin n) :
    HasFDerivAt (fun y => jacobian n T y a b)
      (jacEntryDerivCLM n T x a b) x := by
  let app : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.apply (𝕜 := ℝ) (E' := (Fin n → ℝ)) (Fₗ' := (Fin n → ℝ))
  let ev : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj a).comp (app (coordBasis n b))
  have hfd : DifferentiableAt ℝ (fderiv ℝ T) x :=
    (hT.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp := ev.hasFDerivAt.comp x hfd.hasFDerivAt
  have hfun : (fun y => jacobian n T y a b) = (ev ∘ fderiv ℝ T) := by
    funext y
    simp [jacobian, ev, app, ContinuousLinearMap.comp_apply]
  rw [hfun]
  exact hcomp

noncomputable def jacobianPart (n : ℕ)
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun a b => jacEntryDerivCLM n T x a b (coordBasis n k)

lemma hasDerivAt_jacobian_entry_line {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (x : Fin n → ℝ) (k a b : Fin n) :
    HasDerivAt (fun t : ℝ => jacobian n T (x + t • coordBasis n k) a b)
      (jacobianPart n T x k a b) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • coordBasis n k) (coordBasis n k) 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const (coordBasis n k) |>.const_add x
  have hpoint : HasFDerivAt (fun y => jacobian n T y a b)
      (jacEntryDerivCLM n T x a b) (x + (0 : ℝ) • coordBasis n k) := by
    simpa using (hasFDerivAt_jacobian_entry (T := T) hT x a b)
  have hcomp := hpoint.comp_hasDerivAt (0 : ℝ) hline
  simpa [jacobianPart, Function.comp_def] using hcomp

lemma jacobianPart_eq_line {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (x : Fin n → ℝ) (k a b : Fin n) :
    jacobianPart n T x k a b =
      coordLineDeriv (fun y => jacobian n T y a b) k x := by
  rw [coordLineDeriv]
  exact (hasDerivAt_jacobian_entry_line (T := T) hT x k a b).deriv.symm

/-- Symmetry of mixed first partial derivatives of the Jacobian entries of a
`C²` map. -/
theorem jacobian_entry_partial_symm {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (x : Fin n → ℝ) (k a b : Fin n) :
    coordLineDeriv (fun y => jacobian n T y a b) k x =
      coordLineDeriv (fun y => jacobian n T y a k) b x := by
  have hsymm : IsSymmSndFDerivAt ℝ T x :=
    hT.contDiffAt.isSymmSndFDerivAt (by simp)
  have h1 := (hasFDerivAt_jacobian_entry (T := T) hT x a b).fderiv
  have h2 := (hasFDerivAt_jacobian_entry (T := T) hT x a k).fderiv
  have hline : ∀ (v : Fin n → ℝ),
      HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    intro v
    simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const v |>.const_add x
  have hd1 : HasDerivAt (fun t : ℝ => jacobian n T (x + t • coordBasis n k) a b)
      (jacEntryDerivCLM n T x a b (coordBasis n k)) 0 := by
    have hpoint : HasFDerivAt (fun y => jacobian n T y a b)
        (jacEntryDerivCLM n T x a b) (x + (0 : ℝ) • coordBasis n k) := by
      simpa using (hasFDerivAt_jacobian_entry (T := T) hT x a b)
    simpa [Function.comp_def] using hpoint.comp_hasDerivAt (0 : ℝ) (hline (coordBasis n k))
  have hd2 : HasDerivAt (fun t : ℝ => jacobian n T (x + t • coordBasis n b) a k)
      (jacEntryDerivCLM n T x a k (coordBasis n b)) 0 := by
    have hpoint : HasFDerivAt (fun y => jacobian n T y a k)
        (jacEntryDerivCLM n T x a k) (x + (0 : ℝ) • coordBasis n b) := by
      simpa using (hasFDerivAt_jacobian_entry (T := T) hT x a k)
    simpa [Function.comp_def] using hpoint.comp_hasDerivAt (0 : ℝ) (hline (coordBasis n b))
  rw [coordLineDeriv, coordLineDeriv, hd1.deriv, hd2.deriv]
  have hsym := congrArg (fun z : Fin n → ℝ => z a)
    (hsymm (coordBasis n k) (coordBasis n b))
  simpa [jacEntryDerivCLM, ContinuousLinearMap.comp_apply] using hsym

private lemma hasDerivAt_log_abs {u : ℝ → ℝ} {u' t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (h0 : u t₀ ≠ 0) :
    HasDerivAt (fun t => Real.log |u t|) (u' / u t₀) t₀ := by
  simpa [Real.log_abs] using hu.log h0

private lemma hasDerivAt_adjugate_entry_exists {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀)
    (k e : ι) :
    ∃ d : ℝ, HasDerivAt (fun t => (M t).adjugate k e) d t₀ := by
  classical
  let C : ℝ → Matrix ι ι ℝ := fun t => (M t).updateRow e (Pi.single k 1)
  let C' : Matrix ι ι ℝ := fun r c => if r = e then 0 else M' r c
  have hfun : (fun t => (M t).adjugate k e) = fun t => (C t).det := by
    funext t
    exact Matrix.adjugate_apply (M t) k e
  have hcenter : ∀ r c, HasDerivAt (fun t => C t r c) (C' r c) t₀ := by
    intro r c
    by_cases hre : r = e
    · subst hre
      have hconst : (fun t => C t r c) = fun _ => ((Pi.single k (1 : ℝ) : ι → ℝ) c) := by
        funext t
        simp [C, Matrix.updateRow_self]
      rw [hconst]
      simpa [C'] using hasDerivAt_const (x := t₀) (((Pi.single k (1 : ℝ) : ι → ℝ) c))
    · have hconst : (fun t => C t r c) = fun t => M t r c := by
        funext t
        simp [C, Matrix.updateRow_ne hre]
      have hC' : C' r c = M' r c := by simp [C', hre]
      rw [hconst, hC']
      exact hM r c
  rw [hfun]
  exact ⟨_, hasDerivAt_det_entries hcenter⟩

private lemma hasDerivAt_inv_entry_exists {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀)
    (hdet : (M t₀).det ≠ 0) (k e : ι) :
    ∃ d : ℝ, HasDerivAt (fun t => (M t)⁻¹ k e) d t₀ := by
  classical
  obtain ⟨dadj, hadj⟩ := hasDerivAt_adjugate_entry_exists hM k e
  have hdetLine : HasDerivAt (fun t => (M t).det)
      (∑ j : ι, ∑ i : ι, (M t₀).adjugate j i * M' i j) t₀ :=
    hasDerivAt_det_entries hM
  have hinv : HasDerivAt (fun t => ((M t).det)⁻¹)
      (-(∑ j : ι, ∑ i : ι, (M t₀).adjugate j i * M' i j) / (M t₀).det ^ 2) t₀ :=
    hdetLine.inv hdet
  have hprod := hinv.mul hadj
  have hfun : (fun t => (M t)⁻¹ k e) =
      fun t => ((M t).det)⁻¹ * (M t).adjugate k e := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hfun]
  exact ⟨_, hprod⟩

/-- Cofactor formula for the derivative of an inverse matrix entry along a
differentiable matrix-valued curve. -/
lemma hasDerivAt_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀)
    (hdet : (M t₀).det ≠ 0) (k e : ι) :
    HasDerivAt (fun t => (M t)⁻¹ k e)
      (-∑ a : ι, ∑ b : ι, (M t₀)⁻¹ k a * M' a b * (M t₀)⁻¹ b e) t₀ := by
  classical
  let N0 : Matrix ι ι ℝ := (M t₀)⁻¹
  let N' : Matrix ι ι ℝ :=
    fun i j => deriv (fun t => (M t)⁻¹ i j) t₀
  have hN : ∀ i j, HasDerivAt (fun t => (M t)⁻¹ i j) (N' i j) t₀ := by
    intro i j
    obtain ⟨d, hd⟩ := hasDerivAt_inv_entry_exists hM hdet i j
    have hval : N' i j = d := hd.deriv
    rw [hval]
    exact hd
  have hdetLine : HasDerivAt (fun t => (M t).det)
      (∑ j : ι, ∑ i : ι, (M t₀).adjugate j i * M' i j) t₀ :=
    hasDerivAt_det_entries hM
  have hdet_ev : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 :=
    hdetLine.continuousAt.eventually_ne hdet
  have hmul_ev : ∀ᶠ t in 𝓝 t₀, M t * (M t)⁻¹ = 1 := by
    filter_upwards [hdet_ev] with t ht
    exact Matrix.mul_nonsing_inv (M t) (isUnit_iff_ne_zero.mpr ht)
  have hentry : ∀ p q : ι,
      ∑ r : ι, (M' p r * N0 r q + M t₀ p r * N' r q) = 0 := by
    intro p q
    have hL : HasDerivAt (fun t => ∑ r : ι, M t p r * (M t)⁻¹ r q)
        (∑ r : ι, (M' p r * N0 r q + M t₀ p r * N' r q)) t₀ := by
      simpa [N0] using HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun r t => M t p r * (M t)⁻¹ r q)
        (A' := fun r => M' p r * N0 r q + M t₀ p r * N' r q)
        (fun r _ => (hM p r).mul (hN r q))
    have heq_const : (fun t => ∑ r : ι, M t p r * (M t)⁻¹ r q)
        =ᶠ[𝓝 t₀] fun _ => ((1 : Matrix ι ι ℝ) p q) := by
      filter_upwards [hmul_ev] with t ht
      have := congrArg (fun A : Matrix ι ι ℝ => A p q) ht
      simpa [Matrix.mul_apply] using this
    have h0 : HasDerivAt (fun t => ∑ r : ι, M t p r * (M t)⁻¹ r q) 0 t₀ :=
      (hasDerivAt_const (x := t₀) ((1 : Matrix ι ι ℝ) p q)).congr_of_eventuallyEq heq_const
    exact hL.unique h0
  have hmatrix : M' * N0 + M t₀ * N' = 0 := by
    ext p q
    have h := hentry p q
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using h
  have hmul0 : N0 * (M t₀)⁻¹ * 0 = 0 := mul_zero _
  have hleft : N0 * M t₀ = 1 :=
    Matrix.nonsing_inv_mul (M t₀) (isUnit_iff_ne_zero.mpr hdet)
  have hzero : N0 * (M' * N0 + M t₀ * N') = 0 := by rw [hmatrix, Matrix.mul_zero]
  have hadd : N0 * M' * N0 + N' = 0 := by
    have h1 : N0 * (M' * N0 + M t₀ * N') =
        N0 * M' * N0 + (N0 * M t₀) * N' := by
      rw [Matrix.mul_add, Matrix.mul_assoc]
      congr 1
      rw [Matrix.mul_assoc]
    rw [hleft, Matrix.one_mul] at h1
    simpa [h1] using hzero
  have hN'eq : N' = -(N0 * M' * N0) := by
    rw [eq_neg_iff_add_eq_zero]
    rw [add_comm]
    exact hadd
  have hNentry : N' k e =
      -∑ a : ι, ∑ b : ι, (M t₀)⁻¹ k a * M' a b * (M t₀)⁻¹ b e := by
    rw [hN'eq, Matrix.neg_apply]
    congr 1
    simp only [N0, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hk := hN k e
  rw [hNentry] at hk
  exact hk

/-- The Piola identity for columns of the inverse Jacobian. -/
theorem piola_divergence_eq_neg_logJacobian {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (x : Fin n → ℝ) (hdet : (jacobian n T x).det ≠ 0) (e : Fin n) :
    (∑ k : Fin n,
        coordLineDeriv (fun y => (jacobian n T y)⁻¹ k e) k x) =
      -∑ k : Fin n,
        (jacobian n T x)⁻¹ k e *
          coordLineDeriv (fun y => Real.log |(jacobian n T y).det|) k x := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := jacobian n T x
  let Mk : Fin n → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun k t => jacobian n T (x + t • coordBasis n k)
  let DA : Fin n → Matrix (Fin n) (Fin n) ℝ := fun k => jacobianPart n T x k
  have hM0 : ∀ k : Fin n, Mk k 0 = A := by
    intro k
    simp [Mk, A]
  have hMline : ∀ (k : Fin n) (a b : Fin n),
      HasDerivAt (fun t : ℝ => Mk k t a b) (DA k a b) 0 := by
    intro k a b
    simpa [Mk, DA] using hasDerivAt_jacobian_entry_line (T := T) hT x k a b
  have hDA_line : ∀ (k a b : Fin n),
      DA k a b = coordLineDeriv (fun y => jacobian n T y a b) k x := by
    intro k a b
    exact jacobianPart_eq_line hT x k a b
  have hDA_symm : ∀ (k a b : Fin n), DA k a b = DA b a k := by
    intro k a b
    rw [hDA_line k a b, hDA_line b a k]
    exact jacobian_entry_partial_symm hT x k a b
  have hInvFormula : ∀ k : Fin n,
      coordLineDeriv (fun y => (jacobian n T y)⁻¹ k e) k x =
        -∑ a : Fin n, ∑ b : Fin n,
          A⁻¹ k a * DA k a b * A⁻¹ b e := by
    intro k
    have hdet0 : (Mk k 0).det ≠ 0 := by
      rw [hM0 k]
      exact hdet
    have h := hasDerivAt_inv_entry (M := Mk k) (M' := DA k) (hMline k) hdet0 k e
    have h0 : Mk k 0 = A := hM0 k
    simpa [coordLineDeriv, Mk, h0] using h.deriv
  have hLogFormula : ∀ k : Fin n,
      coordLineDeriv (fun y => Real.log |(jacobian n T y).det|) k x =
        ∑ j : Fin n, ∑ i : Fin n, A⁻¹ j i * DA k i j := by
    intro k
    have hdet0 : (Mk k 0).det ≠ 0 := by
      rw [hM0 k]
      exact hdet
    have hDetLine : HasDerivAt (fun t => (Mk k t).det)
        (∑ j : Fin n, ∑ i : Fin n, A.adjugate j i * DA k i j) 0 := by
      have h := hasDerivAt_det_entries (M := Mk k) (M' := DA k) (hMline k)
      simpa [hM0 k, A] using h
    have hLogLine := hasDerivAt_log_abs hDetLine hdet0
    have hcoord : coordLineDeriv (fun y => Real.log |(jacobian n T y).det|) k x =
        (∑ j : Fin n, ∑ i : Fin n, A.adjugate j i * DA k i j) / A.det := by
      rw [coordLineDeriv, hLogLine.deriv]
      simp [Mk, A]
    rw [hcoord, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hInvEntry : A⁻¹ j i = A.adjugate j i * A.det⁻¹ := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, mul_comm]
    calc (A.adjugate j i * DA k i j) * A.det⁻¹
        = (A.adjugate j i * A.det⁻¹) * DA k i j := by ring
      _ = A⁻¹ j i * DA k i j := by rw [← hInvEntry]
  have hLeft : (∑ k : Fin n,
      coordLineDeriv (fun y => (jacobian n T y)⁻¹ k e) k x) =
      -∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        A⁻¹ k a * DA k a b * A⁻¹ b e := by
    calc (∑ k : Fin n,
          coordLineDeriv (fun y => (jacobian n T y)⁻¹ k e) k x)
        = ∑ k : Fin n, -∑ a : Fin n, ∑ b : Fin n,
            A⁻¹ k a * DA k a b * A⁻¹ b e :=
            Finset.sum_congr rfl fun k _ => hInvFormula k
      _ = -∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            A⁻¹ k a * DA k a b * A⁻¹ b e := by
            simp
  have hRight : (-∑ k : Fin n,
        (jacobian n T x)⁻¹ k e *
          coordLineDeriv (fun y => Real.log |(jacobian n T y).det|) k x) =
      -∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        A⁻¹ k e * (A⁻¹ j i * DA k i j) := by
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (jacobian n T x)⁻¹ k e = A⁻¹ k e from by rfl]
    rw [hLogFormula k]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hSum :
      (∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        A⁻¹ k a * DA k a b * A⁻¹ b e) =
      ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        A⁻¹ k e * (A⁻¹ j i * DA k i j) := by
    calc (∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          A⁻¹ k a * DA k a b * A⁻¹ b e)
        = ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            A⁻¹ k a * DA b a k * A⁻¹ b e := by
            refine Finset.sum_congr rfl fun k _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hDA_symm k a b]
      _ = ∑ k : Fin n, ∑ b : Fin n, ∑ a : Fin n,
            A⁻¹ k a * DA b a k * A⁻¹ b e := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ b : Fin n, ∑ k : Fin n, ∑ a : Fin n,
            A⁻¹ k a * DA b a k * A⁻¹ b e := by
            rw [Finset.sum_comm]
      _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            A⁻¹ k e * (A⁻¹ j i * DA k i j) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
  calc (∑ k : Fin n,
        coordLineDeriv (fun y => (jacobian n T y)⁻¹ k e) k x)
      = -∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          A⁻¹ k a * DA k a b * A⁻¹ b e := hLeft
    _ = -∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
          A⁻¹ k e * (A⁻¹ j i * DA k i j) := by rw [hSum]
    _ = -∑ k : Fin n,
        (jacobian n T x)⁻¹ k e *
          coordLineDeriv (fun y => Real.log |(jacobian n T y).det|) k x := hRight.symm

end RieszChaos.ProofsB.S6
