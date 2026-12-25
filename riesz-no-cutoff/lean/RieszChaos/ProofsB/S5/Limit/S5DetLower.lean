module

public import RieszChaos.ProofsB.S5.S5InverseToolkit
public import RieszChaos.ProofsB.S5.Limit.S5LimitCore
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped Matrix

namespace RieszChaos

private lemma abs_mul_le_mul' {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) (ha : 0 ≤ a) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ha

private lemma abs_six_add_le (a b c d f g : ℝ) :
    |a + b + c + d + f + g| ≤ |a| + |b| + |c| + |d| + |f| + |g| := by
  have h1 := abs_add_le (a + b + c + d + f) g
  have h2 := abs_add_le (a + b + c + d) f
  have h3 := abs_add_le (a + b + c) d
  have h4 := abs_add_le (a + b) c
  have h5 := abs_add_le a b
  linarith

lemma abs_det_sub_one_le_of_entries_fin3 {A : Matrix (Fin 3) (Fin 3) ℝ} {e : ℝ}
    (he0 : 0 ≤ e)
    (h : ∀ i j : Fin 3, |A i j - (if i = j then (1 : ℝ) else 0)| ≤ e) :
    |A.det - 1| ≤ 3 * e + 6 * e ^ 2 + 6 * e ^ 3 := by
  have hdiag : ∀ i : Fin 3, |A i i - 1| ≤ e := by
    intro i; simpa using h i i
  have hoff : ∀ i j : Fin 3, i ≠ j → |A i j| ≤ e := by
    intro i j hij; simpa [hij] using h i j
  have hdiag_le : ∀ i : Fin 3, |A i i| ≤ 1 + e := by
    intro i
    have h1 : |A i i| = |(A i i - 1) + 1| := by congr 1; ring
    rw [h1]
    have h2 := abs_add_le (A i i - 1) (1 : ℝ)
    rw [abs_one] at h2
    linarith [hdiag i]
  have h00 := hdiag_le 0
  have h11 := hdiag_le 1
  have h22 := hdiag_le 2
  have h01 : |A 0 1| ≤ e := hoff 0 1 (by decide)
  have h02 : |A 0 2| ≤ e := hoff 0 2 (by decide)
  have h10 : |A 1 0| ≤ e := hoff 1 0 (by decide)
  have h12 : |A 1 2| ≤ e := hoff 1 2 (by decide)
  have h20 : |A 2 0| ≤ e := hoff 2 0 (by decide)
  have h21 : |A 2 1| ≤ e := hoff 2 1 (by decide)
  have he1 : 0 ≤ 1 + e := by linarith
  have h000 : |A 0 0 * A 1 1 * A 2 2 - 1| ≤ 3 * e + 3 * e ^ 2 + e ^ 3 := by
    have hrew : A 0 0 * A 1 1 * A 2 2 - 1 =
        (A 0 0 - 1) * A 1 1 * A 2 2 + (A 1 1 - 1) * A 2 2 + (A 2 2 - 1) := by ring
    rw [hrew]
    have h1 : |(A 0 0 - 1) * A 1 1 * A 2 2| ≤ e * (1 + e) * (1 + e) := by
      have ha := abs_mul_le_mul' (hdiag 0) h11 he0
      exact abs_mul_le_mul' ha h22 (mul_nonneg he0 he1)
    have h2 : |(A 1 1 - 1) * A 2 2| ≤ e * (1 + e) := abs_mul_le_mul' (hdiag 1) h22 he0
    have h3 : |A 2 2 - 1| ≤ e := hdiag 2
    have h12' := abs_add_le ((A 0 0 - 1) * A 1 1 * A 2 2) ((A 1 1 - 1) * A 2 2)
    have h123 := abs_add_le ((A 0 0 - 1) * A 1 1 * A 2 2 + (A 1 1 - 1) * A 2 2) (A 2 2 - 1)
    linarith
  have h012 : |A 0 1 * A 1 2 * A 2 0| ≤ e ^ 3 := by
    have ha := abs_mul_le_mul' h01 h12 he0
    have hb := abs_mul_le_mul' ha h20 (mul_nonneg he0 he0)
    calc |A 0 1 * A 1 2 * A 2 0| ≤ e * e * e := hb
      _ = e ^ 3 := by ring
  have h021 : |A 0 2 * A 1 0 * A 2 1| ≤ e ^ 3 := by
    have ha := abs_mul_le_mul' h02 h10 he0
    have hb := abs_mul_le_mul' ha h21 (mul_nonneg he0 he0)
    calc |A 0 2 * A 1 0 * A 2 1| ≤ e * e * e := hb
      _ = e ^ 3 := by ring
  have h002 : |A 0 0 * A 1 2 * A 2 1| ≤ (1 + e) * e * e := by
    have ha := abs_mul_le_mul' h00 h12 he1
    exact abs_mul_le_mul' ha h21 (mul_nonneg he1 he0)
  have h010 : |A 0 1 * A 1 0 * A 2 2| ≤ e * e * (1 + e) := by
    have ha := abs_mul_le_mul' h01 h10 he0
    exact abs_mul_le_mul' ha h22 (mul_nonneg he0 he0)
  have h020 : |A 0 2 * A 1 1 * A 2 0| ≤ e * (1 + e) * e := by
    have ha := abs_mul_le_mul' h02 h11 he0
    exact abs_mul_le_mul' ha h20 (mul_nonneg he0 he1)
  set E : ℝ := (A 0 0 * A 1 1 * A 2 2 - 1) + -(A 0 0 * A 1 2 * A 2 1) +
      -(A 0 1 * A 1 0 * A 2 2) + (A 0 1 * A 1 2 * A 2 0) +
      (A 0 2 * A 1 0 * A 2 1) + -(A 0 2 * A 1 1 * A 2 0)
  have hgoal : A.det - 1 = E := by
    rw [Matrix.det_fin_three]
    simp only [E]
    ring
  rw [hgoal]
  have hE := abs_six_add_le (A 0 0 * A 1 1 * A 2 2 - 1) (-(A 0 0 * A 1 2 * A 2 1))
    (-(A 0 1 * A 1 0 * A 2 2)) (A 0 1 * A 1 2 * A 2 0) (A 0 2 * A 1 0 * A 2 1)
    (-(A 0 2 * A 1 1 * A 2 0))
  simp only [abs_neg] at hE
  have hsum : |E| ≤ (3 * e + 3 * e ^ 2 + e ^ 3) + (1 + e) * e * e +
      e * e * (1 + e) + e ^ 3 + e ^ 3 + e * (1 + e) * e := by
    linarith [hE, h000, h002, h010, h012, h021, h020]
  have hpoly : (3 * e + 3 * e ^ 2 + e ^ 3) + (1 + e) * e * e +
      e * e * (1 + e) + e ^ 3 + e ^ 3 + e * (1 + e) * e =
      3 * e + 6 * e ^ 2 + 6 * e ^ 3 := by ring
  linarith

lemma posBasis_repr_apply' (i : Fin 3) (z : Pos) :
    posBasis.repr z i = z.ofLp i := by
  rw [posBasis, OrthonormalBasis.coe_toBasis_repr_apply]
  exact EuclideanSpace.basisFun_repr (Fin 3) ℝ z i

lemma abs_toMatrix_posBasis_le_norm (A : Pos →L[ℝ] Pos) (i j : Fin 3) :
    |(LinearMap.toMatrix posBasis posBasis A.toLinearMap) i j| ≤ ‖A‖ := by
  rw [LinearMap.toMatrix_apply, posBasis_repr_apply', ← Real.norm_eq_abs]
  have h1 : ‖(A (posBasis j)).ofLp i‖ ≤ ‖A (posBasis j)‖ :=
    PiLp.norm_apply_le (p := 2) (β := fun _ : Fin 3 => ℝ) (A (posBasis j)) i
  have h2 : ‖A (posBasis j)‖ ≤ ‖A‖ * ‖posBasis j‖ := ContinuousLinearMap.le_opNorm A _
  have h3 : ‖posBasis j‖ ≤ 1 := by
    rw [posBasis_apply]; exact norm_sureBasis_le_one j
  calc ‖(A (posBasis j)).ofLp i‖ ≤ ‖A (posBasis j)‖ := h1
    _ ≤ ‖A‖ * ‖posBasis j‖ := h2
    _ ≤ ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

lemma abs_toMatrix_posBasis_sub_id_le_norm (T : Pos →L[ℝ] Pos) (i j : Fin 3) :
    |(LinearMap.toMatrix posBasis posBasis T.toLinearMap) i j -
        (if i = j then (1 : ℝ) else 0)| ≤ ‖T - 1‖ := by
  have hL : (T - 1).toLinearMap = T.toLinearMap - (1 : Pos →ₗ[ℝ] Pos) := rfl
  have hmat : (LinearMap.toMatrix posBasis posBasis) (T - 1).toLinearMap =
      (LinearMap.toMatrix posBasis posBasis) T.toLinearMap -
        (LinearMap.toMatrix posBasis posBasis) (1 : Pos →ₗ[ℝ] Pos) := by
    rw [hL]
    exact map_sub (LinearMap.toMatrix posBasis posBasis) _ _
  have h1 : (LinearMap.toMatrix posBasis posBasis (T - 1).toLinearMap) i j =
      (LinearMap.toMatrix posBasis posBasis T.toLinearMap) i j -
        (if i = j then (1 : ℝ) else 0) := by
    rw [hmat, LinearMap.toMatrix_one, Matrix.sub_apply, Matrix.one_apply]
  rw [← h1]
  exact abs_toMatrix_posBasis_le_norm (T - 1) i j

lemma det_pos_eq_matrix_det (T : Pos →L[ℝ] Pos) :
    T.det = (LinearMap.toMatrix posBasis posBasis T.toLinearMap).det := by
  simp [ContinuousLinearMap.det]

theorem det_ge_half_of_norm_sub_id_le_twenty (T : Pos →L[ℝ] Pos)
    (hT : ‖T - 1‖ ≤ (1 / 20 : ℝ)) :
    (1 / 2 : ℝ) ≤ |T.det| := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix posBasis posBasis T.toLinearMap
  have he0 : (0 : ℝ) ≤ 1 / 20 := by norm_num
  have hentry : ∀ i j : Fin 3, |A i j - (if i = j then (1 : ℝ) else 0)| ≤ (1 / 20 : ℝ) :=
    fun i j => le_trans (abs_toMatrix_posBasis_sub_id_le_norm T i j) hT
  have hdet := abs_det_sub_one_le_of_entries_fin3 he0 hentry
  have hdetT : T.det = A.det := det_pos_eq_matrix_det T
  rw [hdetT]
  have hC : 3 * (1 / 20 : ℝ) + 6 * (1 / 20 : ℝ) ^ 2 + 6 * (1 / 20 : ℝ) ^ 3 ≤ 1 / 2 := by
    norm_num
  have hrev : (1 : ℝ) - |A.det - 1| ≤ |A.det| := by
    have h := norm_sub_norm_le (1 : ℝ) (-(A.det - 1))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at h
    have hval : (1 : ℝ) - (-(A.det - 1)) = A.det := by ring
    rw [hval, abs_one] at h
    exact h
  linarith

theorem det_ge_cube_half_of_norm_sub_smul_id_le_twenty (u : ℝ) (hu : 0 < u)
    (T : Pos →L[ℝ] Pos)
    (hT : ‖T - u • (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ) * u) :
    u ^ 3 / 2 ≤ |T.det| := by
  let S : Pos →L[ℝ] Pos := (u⁻¹ : ℝ) • T
  have hA : ‖S - 1‖ ≤ (1 / 20 : ℝ) := by
    have h := RieszChaos.ProofsB.S5InverseToolkit.norm_scaledA_eq (E := Pos) u hu T
    have hmul := mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hu.le)
    have hcancel : u⁻¹ * ((1 / 20 : ℝ) * u) = (1 / 20 : ℝ) := by field_simp
    rw [hcancel] at hmul
    simpa [S, h] using hmul
  have hS := det_ge_half_of_norm_sub_id_le_twenty S hA
  have hfree : Module.Free ℝ Pos := Module.Free.of_basis posBasis
  have hfin : Module.finrank ℝ Pos = 3 := by
    simp [Pos]
  have hdetT : T.det = u ^ 3 * S.det := by
    have hTeq : T = u • S := by
      apply ContinuousLinearMap.ext
      intro x
      change T x = u • ((u⁻¹ : ℝ) • T x)
      rw [smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
    rw [hTeq]
    change LinearMap.det ((u • S : Pos →L[ℝ] Pos) : Pos →ₗ[ℝ] Pos) = _
    rw [show ((u • S : Pos →L[ℝ] Pos) : Pos →ₗ[ℝ] Pos) = u • (S : Pos →ₗ[ℝ] Pos) from rfl]
    rw [LinearMap.det_smul, hfin]
  rw [hdetT, abs_mul, abs_of_pos (pow_pos hu 3)]
  have hu3 : 0 < u ^ 3 := pow_pos hu 3
  nlinarith [hS, hu3]

end RieszChaos
