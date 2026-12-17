module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Log-determinant bounds (generic linear algebra for `eq:det`, rev3 L1029-1032)

Generic finite-dimensional lemmas behind `s3Det_logdet_blockMap_le`.

* `logDet_hasDerivAt_det_one_add_smul`: `d/dh det(1 + h X)|_{h=0} = tr X`.
* `logDet_hasDerivAt_det_one_sub_smul` (Jacobi's formula):
  `d/dx det(1 - x B) = -det(1 - s B) tr((1 - s B)⁻¹ B)` at `x = s`.
* `logDet_le_of_resolvent`: if `1 - s B` is injective for `s ∈ [0, 1]` and
  `|tr((1 - s B)⁻¹ B B)| ≤ C` there, then `det(1 - B) > 0` and `|log det(1 - B) + tr B| ≤ C`
  (mean value theorem for `g(s) = log det(1 - s B) + s tr B`, `g'(s) = -s tr((1 - s B)⁻¹ B B)`).
* Scalar `ℓ²` bounds for nonnegative matrices with small row and column sums (Schur test):
  `logDet_schur_sq`, `logDet_col_sq_le`, `logDet_sum_mul_le`.
* `logDet_abs_trace_le`: `|tr T| ≤ n ‖T‖` on `EuclideanSpace ℝ (Fin n)`.

Differs from the paper: the paper expands `log det(1 - A) = -∑ tr(A^j)/j`; here the bound is
obtained from the mean value theorem along `s ↦ 1 - s A` (Jacobi's formula), with the same
constant budget (`|·| ≤ 4 ∑ |A_{ik}|²`).

Main declarations: `logDet_le_of_resolvent`, `logDet_sum_mul_le`, `logDet_abs_trace_le`.
-/

@[expose] public section

namespace CoulombCutoff

open Polynomial

section Calculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Second-order expansion `det(1 + h M) = 1 + h tr M + h² q(h)` with `q` a polynomial. -/
theorem logDet_det_one_add_smul (M : E →ₗ[ℝ] E) : ∃ q : ℝ[X], ∀ h : ℝ,
    LinearMap.det (1 + h • M) = 1 + LinearMap.trace ℝ E M * h + q.eval h * h ^ 2 := by
  classical
  let b := Module.finBasis ℝ E
  refine ⟨(Matrix.det (1 + (X : ℝ[X]) • (LinearMap.toMatrix b b M).map C)).divX.divX,
    fun h => ?_⟩
  rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_one,
    Matrix.det_one_add_smul, LinearMap.trace_eq_matrix_trace ℝ b]

/-- `d/dh det(1 + h M)|_{h = 0} = tr M`. -/
theorem logDet_hasDerivAt_det_one_add_smul (M : E →ₗ[ℝ] E) :
    HasDerivAt (fun h : ℝ => LinearMap.det (1 + h • M)) (LinearMap.trace ℝ E M) 0 := by
  obtain ⟨q, hq⟩ := logDet_det_one_add_smul M
  simp_rw [hq]
  have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul (LinearMap.trace ℝ E M))).add
    ((q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ)))
  convert h1 using 1
  · funext h; simp
  · simp

/-- **Jacobi's formula** along a line: if `(1 - s B) Y = B` with `1 - s B` invertible, then
`x ↦ det(1 - x B)` has derivative `-det(1 - s B) tr Y` at `s`. -/
theorem logDet_hasDerivAt_det_one_sub_smul (B Y : E →ₗ[ℝ] E) (s : ℝ)
    (hY : (1 - s • B) * Y = B) :
    HasDerivAt (fun x : ℝ => LinearMap.det (1 - x • B))
      (-(LinearMap.det (1 - s • B) * LinearMap.trace ℝ E Y)) s := by
  have hfac : ∀ x : ℝ, 1 - x • B = (1 - s • B) * (1 + (x - s) • (-Y)) := by
    intro x
    rw [mul_add, mul_one, mul_smul_comm, mul_neg, hY]
    module
  have h0 : HasDerivAt (fun x : ℝ => LinearMap.det (1 + (x - s) • (-Y)))
      (LinearMap.trace ℝ E (-Y)) s := by
    have := logDet_hasDerivAt_det_one_add_smul (-Y)
    exact HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact this)
  have h1 := h0.const_mul (LinearMap.det (1 - s • B))
  have hfun : (fun x : ℝ => LinearMap.det (1 - x • B)) =
      fun x : ℝ => LinearMap.det (1 - s • B) * LinearMap.det (1 + (x - s) • (-Y)) := by
    funext x; rw [hfac x, map_mul]
  rw [hfun]
  convert h1 using 1
  rw [map_neg]; ring

/-- **Log-determinant bound from the resolvent.** If `1 - s B` is injective for `s ∈ [0, 1]` and
`|tr(Y B)| ≤ C` whenever `(1 - s B) Y = B` (`Y = (1 - s B)⁻¹ B`), `s ∈ [0, 1]`, then
`det(1 - B) > 0` and `|log det(1 - B) + tr B| ≤ C`.
Proof: `f(s) = det(1 - s B)` is continuous and nonvanishing on `[0, 1]` with `f(0) = 1`, so
positive (intermediate value theorem); `g(s) = log f(s) + s tr B` has `g(0) = 0` and, by Jacobi's
formula, `g'(s) = -tr Y + tr B = -s tr(Y B)` (`Y - B = s Y B`), so `|g(1)| ≤ C` by the mean value
theorem. -/
theorem logDet_le_of_resolvent (B : E →ₗ[ℝ] E) (C : ℝ)
    (hinj : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ w : E, s • B w = w → w = 0)
    (htr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ Y : E →ₗ[ℝ] E, (1 - s • B) * Y = B →
      |LinearMap.trace ℝ E (Y * B)| ≤ C) :
    0 < LinearMap.det (1 - B) ∧
      |Real.log (LinearMap.det (1 - B)) + LinearMap.trace ℝ E B| ≤ C := by
  have hunit : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsUnit (1 - s • B) := by
    intro s hs
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    refine hinj s hs w ?_
    have : w - s • B w = 0 := by simpa using hw
    exact (sub_eq_zero.mp this).symm
  have hres : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ Y : E →ₗ[ℝ] E, (1 - s • B) * Y = B := by
    intro s hs
    obtain ⟨u, hu⟩ := hunit s hs
    exact ⟨↑u⁻¹ * B, by rw [← mul_assoc, ← hu, Units.mul_inv, one_mul]⟩
  have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, LinearMap.det (1 - s • B) ≠ 0 :=
    fun s hs => ((hunit s hs).map LinearMap.det).ne_zero
  have hcont : ContinuousOn (fun x : ℝ => LinearMap.det (1 - x • B)) (Set.Icc 0 1) := by
    intro s hs
    obtain ⟨Y, hY⟩ := hres s hs
    exact (logDet_hasDerivAt_det_one_sub_smul B Y s hY).continuousAt.continuousWithinAt
  have hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < LinearMap.det (1 - s • B) := by
    intro s hs
    by_contra hle
    rw [not_lt] at hle
    have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hs.2
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hs.1 (hcont.mono hsub)
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hle, by simp⟩)
    exact hne c (hsub hc) hfc
  let g : ℝ → ℝ := fun x => Real.log (LinearMap.det (1 - x • B)) + x * LinearMap.trace ℝ E B
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ d, HasDerivAt g d s ∧ |d| ≤ C := by
    intro s hs
    obtain ⟨Y, hY⟩ := hres s hs
    have h1 := ((logDet_hasDerivAt_det_one_sub_smul B Y s hY).log (hne s hs)).add
      (hasDerivAt_mul_const (x := s) (LinearMap.trace ℝ E B))
    refine ⟨_, h1, ?_⟩
    have hYB : Y - B = s • (Y * B) := by
      apply (hunit s hs).mul_left_cancel
      rw [mul_sub, hY, mul_smul_comm, ← mul_assoc, hY, sub_mul, one_mul, smul_mul_assoc]
      abel
    have htrYB := congrArg (LinearMap.trace ℝ E) hYB
    rw [map_sub, map_smul, smul_eq_mul] at htrYB
    have hval : -(LinearMap.det (1 - s • B) * LinearMap.trace ℝ E Y) /
        LinearMap.det (1 - s • B) + LinearMap.trace ℝ E B =
          -(s * LinearMap.trace ℝ E (Y * B)) := by
      rw [neg_div, mul_div_cancel_left₀ _ (hne s hs)]
      linarith
    rw [hval, abs_neg, abs_mul]
    have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (htr s hs Y hY)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := deriv g)
    (fun s hs => by
      obtain ⟨d, hd, -⟩ := hg s hs
      exact hd.differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun s hs => by
      obtain ⟨d, hd, hdC⟩ := hg s hs
      rw [hd.deriv, Real.norm_eq_abs]; exact hdC)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have h1 := hpos 1 (Set.right_mem_Icc.2 zero_le_one)
  simp only [g, one_smul, one_mul, zero_smul, sub_zero, map_one, Real.log_one,
    zero_mul, add_zero, Real.norm_eq_abs, norm_one, mul_one] at hmvt h1
  exact ⟨h1, hmvt⟩

end Calculus

section Scalar

variable {ι : Type*} [Fintype ι]

/-- **Schur test** in `ℓ²`: for a nonnegative matrix with row and column sums at most `1/4`,
`∑_i (∑_k a_{ik} u_k)² ≤ (1/16) ∑_k u_k²`. Proof: weighted Cauchy-Schwarz
`(∑_k a_{ik} u_k)² ≤ (∑_k a_{ik}) (∑_k a_{ik} u_k²)`, then the row and column sum bounds. -/
theorem logDet_schur_sq (a : ι → ι → ℝ) (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i, ∑ k, a i k ≤ 1 / 4) (hcol : ∀ k, ∑ i, a i k ≤ 1 / 4) (u : ι → ℝ) :
    ∑ i, (∑ k, a i k * u k) ^ 2 ≤ 1 / 16 * ∑ k, u k ^ 2 := by
  have h1 : ∀ i, (∑ k, a i k * u k) ^ 2 ≤ 1 / 4 * ∑ k, a i k * u k ^ 2 := by
    intro i
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun k => a i k * u k) (f := fun k => a i k) (g := fun k => a i k * u k ^ 2)
      (fun k _ => ha i k) (fun k _ => mul_nonneg (ha i k) (sq_nonneg _))
      (fun k _ => le_of_eq (by ring))
    have hnn : 0 ≤ ∑ k, a i k * u k ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (ha i k) (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right (hrow i) hnn)
  calc ∑ i, (∑ k, a i k * u k) ^ 2 ≤ ∑ i, 1 / 4 * ∑ k, a i k * u k ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = 1 / 4 * ∑ k, u k ^ 2 * ∑ i, a i k := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1 / 4 * ∑ k, u k ^ 2 * (1 / 4) := by
        gcongr with k
        exact hcol k
    _ = 1 / 16 * ∑ k, u k ^ 2 := by
        rw [← Finset.sum_mul]; ring

/-- Column bound: if `0 ≤ u_i ≤ v_i + s ∑_j a_{ij} u_j` with `s ≤ 1` and `a` as in the Schur
test, then `∑ u_i² ≤ (16/9) ∑ v_i²` (i.e. `‖u‖ ≤ (4/3) ‖v‖`). Proof: with `P = ∑ u²`,
`Q = ∑ v²`, `X = ∑ u v`, `Z = ∑_i u_i (a u)_i`: `P ≤ X + Z`, `Z ≤ P/4` (Cauchy-Schwarz and Schur),
`X² ≤ P Q`. -/
theorem logDet_col_sq_le (a : ι → ι → ℝ) (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i, ∑ k, a i k ≤ 1 / 4) (hcol : ∀ k, ∑ i, a i k ≤ 1 / 4) (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) {s : ℝ} (hs1 : s ≤ 1)
    (h : ∀ i, u i ≤ v i + s * ∑ j, a i j * u j) :
    ∑ i, u i ^ 2 ≤ 16 / 9 * ∑ i, v i ^ 2 := by
  set w : ι → ℝ := fun i => ∑ j, a i j * u j with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (hu j)
  set P := ∑ i, u i ^ 2
  set Q := ∑ i, v i ^ 2
  set X := ∑ i, u i * v i
  set Z := ∑ i, u i * w i
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hw0 i)
  have hPXZ : P ≤ X + s * Z := by
    have : ∀ i, u i ^ 2 ≤ u i * v i + s * (u i * w i) := by
      intro i
      have := mul_le_mul_of_nonneg_left (h i) (hu i)
      nlinarith
    calc P ≤ ∑ i, (u i * v i + s * (u i * w i)) := Finset.sum_le_sum fun i _ => this i
      _ = X + s * Z := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hW : ∑ i, w i ^ 2 ≤ 1 / 16 * P := logDet_schur_sq a ha hrow hcol u
  have hZ2 : Z ^ 2 ≤ P * ∑ i, w i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hX2 : X ^ 2 ≤ P * Q := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hZ : Z ≤ P / 4 := by
    have : Z ^ 2 ≤ (P / 4) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hZ0 (by positivity) two_ne_zero).mp this
  have hsZ : s * Z ≤ Z := mul_le_of_le_one_left hZ0 hs1
  have hX : 3 / 4 * P ≤ X := by linarith
  have hX9 : (3 / 4 * P) ^ 2 ≤ P * Q := le_trans (pow_le_pow_left₀ (by positivity) hX 2) hX2
  rcases hP0.eq_or_lt with hP | hP
  · rw [← hP]; positivity
  · nlinarith

/-- Trace pairing bound: if `0 ≤ y_{ik} ≤ a_{ik} + s ∑_j a_{ij} y_{jk}` (`s ≤ 1`, `a` as in
the Schur test), then `∑_{i,k} y_{ik} a_{ki} ≤ (4/3) ∑_{i,k} a_{ik}²`. Proof: column bound
`∑_i y_{ik}² ≤ (16/9) ∑_i a_{ik}²` and `y a' ≤ (3/8) y² + (2/3) a'²`. -/
theorem logDet_sum_mul_le (a y : ι → ι → ℝ) (ha : ∀ i k, 0 ≤ a i k)
    (hrow : ∀ i, ∑ k, a i k ≤ 1 / 4) (hcol : ∀ k, ∑ i, a i k ≤ 1 / 4)
    (hy : ∀ i k, 0 ≤ y i k) {s : ℝ} (hs1 : s ≤ 1)
    (h : ∀ i k, y i k ≤ a i k + s * ∑ j, a i j * y j k) :
    ∑ i, ∑ k, y i k * a k i ≤ 4 / 3 * ∑ i, ∑ k, a i k ^ 2 := by
  have hcolk : ∀ k, ∑ i, y i k ^ 2 ≤ 16 / 9 * ∑ i, a i k ^ 2 := fun k =>
    logDet_col_sq_le a ha hrow hcol (fun i => y i k) (fun i => a i k) (fun i => hy i k) hs1
      (fun i => h i k)
  calc ∑ i, ∑ k, y i k * a k i ≤ ∑ i, ∑ k, (3 / 8 * y i k ^ 2 + 2 / 3 * a k i ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
          nlinarith [sq_nonneg (y i k - 4 / 3 * a k i)]
    _ = 3 / 8 * ∑ k, ∑ i, y i k ^ 2 + 2 / 3 * ∑ k, ∑ i, a k i ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i k => y i k ^ 2), Finset.sum_comm (f := fun i k => a k i ^ 2)]
    _ ≤ 3 / 8 * ∑ k, 16 / 9 * ∑ i, a i k ^ 2 + 2 / 3 * ∑ k, ∑ i, a k i ^ 2 := by
        gcongr with k
        exact hcolk k
    _ = 4 / 3 * ∑ i, ∑ k, a i k ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm (f := fun k i => a i k ^ 2)]
        ring

end Scalar

/-- `|tr T| ≤ n ‖T‖` for an operator on `EuclideanSpace ℝ (Fin n)` (sum of the diagonal entries
`⟪e_c, T e_c⟫` in the standard orthonormal basis). -/
theorem logDet_abs_trace_le {n : ℕ} (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    |LinearMap.trace ℝ _ (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| ≤
      n * ‖T‖ := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  calc |∑ c, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ c)
          ((T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.basisFun (Fin n) ℝ c))|
        ≤ ∑ c : Fin n, ‖T‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [OrthonormalBasis.norm_eq_one, one_mul]
          refine (T.le_opNorm _).trans ?_
          rw [OrthonormalBasis.norm_eq_one, mul_one]
    _ = n * ‖T‖ := by simp

end CoulombCutoff
