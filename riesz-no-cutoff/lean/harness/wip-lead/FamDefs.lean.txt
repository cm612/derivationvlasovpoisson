module

public import RieszChaos.Infra.Schatten
public import RieszChaos.Infra.TraceLog
public import RieszChaos.ProofsB.SchattenReduction
public import RieszChaos.ProofsB.SchattenDuhamel

/-! # Abstract linearised evolution on a Hilbert space

Common interface for the covariance and the scalar `m(A)` of the leading term
of the exact Coulomb identity.  `K` bounds the Hilbert-Schmidt part and `w` the
Schatten-4 size of the remainder of the generator; `M` is uniform. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace InnerProduct

namespace RieszChaos.ProofsB

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Evolution `U_s = 1 - ∫_0^s T_r U_r dr` on `[0,τ]` with uniform Schatten-4
bounds and a splitting of the generator. -/
structure LeadFamily (T U : ℝ → H →L[ℝ] H) (τ M K w : ℝ) : Prop where
  tau_pos : 0 < τ
  tau_le : τ ≤ M
  one_le : 1 ≤ M
  K_nonneg : 0 ≤ K
  w_nonneg : 0 ≤ w
  T_cont : ContinuousOn T (Icc 0 τ)
  U_cont : ∀ x : H, ContinuousOn (fun s : ℝ => U s x) (Icc 0 τ)
  U_eq : ∀ s ∈ Icc (0 : ℝ) τ, ∀ x : H, U s x = x - ∫ r in (0 : ℝ)..s, T r (U r x)
  U_bd : ∀ s ∈ Icc (0 : ℝ) τ, ‖U s‖ ≤ M
  U_lower : ∀ s ∈ Icc (0 : ℝ) τ, ∀ x : H, ‖x‖ ≤ M * ‖U s x‖
  T_four : ∀ s ∈ Icc (0 : ℝ) τ, ∃ h : IsSchatten4 (T s), schatten4Norm (T s) h ≤ M
  T_four_adj : ∀ s ∈ Icc (0 : ℝ) τ,
    ∃ h : IsSchatten4 (ContinuousLinearMap.adjoint (T s)),
      schatten4Norm (ContinuousLinearMap.adjoint (T s)) h ≤ M
  X_four : ∀ s ∈ Icc (0 : ℝ) τ, ∃ h : IsSchatten4 (U s - 1), schatten4Norm (U s - 1) h ≤ M * s
  X_four_adj : ∀ s ∈ Icc (0 : ℝ) τ,
    ∃ h : IsSchatten4 (ContinuousLinearMap.adjoint (U s - 1)),
      schatten4Norm (ContinuousLinearMap.adjoint (U s - 1)) h ≤ M * s
  split : ∀ s ∈ Icc (0 : ℝ) τ, ∃ P R : H →L[ℝ] H, T s = P + R ∧
    (∃ h : IsHilbertSchmidt P, hsNorm P h ≤ K) ∧
    (∃ h : IsSchatten4 R, schatten4Norm R h ≤ w)

/-- `A_t = U_t^* U_t - 1`. -/
noncomputable def famA (U : ℝ → H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  ContinuousLinearMap.adjoint (U t) ∘L U t - 1

/-- `K_t = ∫_0^t T_r dr`. -/
noncomputable def famK (T : ℝ → H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  ∫ r in (0 : ℝ)..t, T r

/-- `J_t = K_t + K_t^*`. -/
noncomputable def famJ (T : ℝ → H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  famK T t + ContinuousLinearMap.adjoint (famK T t)

/-- `A_t + J_t = (X + K) + (X + K)^* + X^* X`, `X = U_t - 1`. -/
theorem famA_add_famJ (T U : ℝ → H →L[ℝ] H) (t : ℝ) :
    famA U t + famJ T t =
      ((U t - 1) + famK T t) + ContinuousLinearMap.adjoint ((U t - 1) + famK T t) +
        ContinuousLinearMap.adjoint (U t - 1) ∘L (U t - 1) := by
  have h1 : ContinuousLinearMap.adjoint (U t - 1) =
      ContinuousLinearMap.adjoint (U t) - 1 := by ext x; simp
  have h2 : ContinuousLinearMap.adjoint ((U t - 1) + famK T t) =
      (ContinuousLinearMap.adjoint (U t) - 1) +
        ContinuousLinearMap.adjoint (famK T t) := by ext x; simp [h1]
  unfold famA famJ
  rw [h2, h1]
  refine ContinuousLinearMap.ext fun x => ?_
  simp
  abel

end RieszChaos.ProofsB
