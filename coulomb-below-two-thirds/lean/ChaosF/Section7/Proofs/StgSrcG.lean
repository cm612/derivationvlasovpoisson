module

public import ChaosF.Section7.Proofs.StgSrcD
public import ChaosF.Section7.Proofs.StgBudget

/-! # Source clause, part G: the arithmetic of one class (prefix `sts_`)

`sts_class_budget` (U5, algebraic part): with `Y = c L⁴ τ q/(r U)`, `D ≤ K (1 + N²τ²Y²z'²)`, `z ≤ z' ≤ 2z`, the bound of
`sts_four_class` multiplied by `q/z` is at most
`C c² L¹⁶ (N τ⁴ z h) + C (K+1) (p q/z + 4 p N τ² Y² z)`, using `min(1,U³) ≤ U` and `q = 1/N`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set

/-- **U5, algebraic part** (`sts_class_budget`). -/
theorem sts_class_budget (N : ℕ) (hN : 1 ≤ N) (C c K z z' r U h Y D : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hz : 0 < z) (hzz : z ≤ z') (hz'z : z' ≤ 2 * z) (hr : 0 < r) (hU : 0 < U) (hh : 0 ≤ h)
    (hY : Y = c * logScale N ^ 4 * scTau N * charge N / (r * U)) (hD0 : 0 ≤ D)
    (hD : D ≤ K * (1 + (N : ℝ) ^ 2 * scTau N ^ 2 * Y ^ 2 * z' ^ 2)) (hR : 0 < scRf N) :
    charge N / z * (C * logScale N ^ 8 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
        (scTau N * Y ^ 2) * (h * r ^ 2 * (U * min 1 (U ^ 3))))) + C * likelihoodScale N * (D + 1)) ≤
      C * c ^ 2 * logScale N ^ 16 * (N * scTau N ^ 4 * z * h) +
        C * (K + 1) * (likelihoodScale N * (charge N / z) + 4 * (likelihoodScale N * (N * scTau N ^ 2 * Y ^ 2 * z))) := by
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq0 : 0 ≤ charge N := by rw [hq]; positivity
  have hcube : charge N ^ 3 * (N : ℝ) ^ 4 = N := by
    rw [hq]; field_simp
  -- the first term: `q/z` times the bulk term is at most `c² L¹⁶ N τ⁴ z h`
  have hmU : min 1 (U ^ 3) / U ≤ 1 := by
    rw [div_le_one hU]
    rcases le_total U 1 with h1 | h1
    · exact (min_le_right _ _).trans (pow_le_of_le_one hU.le h1 (by norm_num))
    · exact (min_le_left _ _).trans h1
  have key1 : charge N / z * (C * logScale N ^ 8 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
        (scTau N * Y ^ 2) * (h * r ^ 2 * (U * min 1 (U ^ 3)))))) =
      C * c ^ 2 * logScale N ^ 16 * (charge N ^ 3 * (N : ℝ) ^ 4) * z * scTau N ^ 4 * h * (min 1 (U ^ 3) / U) := by
    have hR0 : scRf N ≠ 0 := hR.ne'
    rw [hY]
    field_simp
  have hnn : 0 ≤ C * c ^ 2 * logScale N ^ 16 * (charge N ^ 3 * (N : ℝ) ^ 4) * z * scTau N ^ 4 * h := by
    have hq3 : 0 ≤ charge N ^ 3 * (N : ℝ) ^ 4 := by positivity
    have hτ4 : 0 ≤ scTau N ^ 4 := by positivity
    have hCc : 0 ≤ C * c ^ 2 := mul_nonneg hC (sq_nonneg c)
    have hL16 : 0 ≤ logScale N ^ 16 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCc hL16) hq3) hz.le) hτ4) hh
  have hfirst : charge N / z * (C * logScale N ^ 8 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
        (scTau N * Y ^ 2) * (h * r ^ 2 * (U * min 1 (U ^ 3)))))) ≤
      C * c ^ 2 * logScale N ^ 16 * (N * scTau N ^ 4 * z * h) := by
    rw [key1]
    calc C * c ^ 2 * logScale N ^ 16 * (charge N ^ 3 * (N : ℝ) ^ 4) * z * scTau N ^ 4 * h * (min 1 (U ^ 3) / U)
        ≤ C * c ^ 2 * logScale N ^ 16 * (charge N ^ 3 * (N : ℝ) ^ 4) * z * scTau N ^ 4 * h * 1 :=
          mul_le_mul_of_nonneg_left hmU hnn
      _ = C * c ^ 2 * logScale N ^ 16 * (N * scTau N ^ 4 * z * h) := by rw [mul_one, hcube]; ring
  -- the second term: `q/z` times the degree term
  have hz'2 : z' ^ 2 ≤ 4 * z ^ 2 := by nlinarith
  set A : ℝ := (N : ℝ) ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2 with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hD1 : D + 1 ≤ (K + 1) * (1 + 4 * A) := by
    have hnn2 : 0 ≤ (N : ℝ) ^ 2 * scTau N ^ 2 * Y ^ 2 := by positivity
    have h4 : (N : ℝ) ^ 2 * scTau N ^ 2 * Y ^ 2 * z' ^ 2 ≤ 4 * A := by
      rw [hA]; nlinarith
    have h1 : D ≤ K * (1 + 4 * A) := hD.trans (by nlinarith)
    nlinarith
  have hpc : 0 ≤ charge N / z := div_nonneg hq0 hz.le
  have hsecond : charge N / z * (C * likelihoodScale N * (D + 1)) ≤
      C * (K + 1) * (likelihoodScale N * (charge N / z) + 4 * (likelihoodScale N * (N * scTau N ^ 2 * Y ^ 2 * z))) := by
    have hCp : 0 ≤ C * likelihoodScale N := mul_nonneg hC (le_of_lt (lt_of_lt_of_le zero_lt_one (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta]))))
    calc charge N / z * (C * likelihoodScale N * (D + 1))
        ≤ charge N / z * (C * likelihoodScale N * ((K + 1) * (1 + 4 * A))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD1 hCp) hpc
      _ = C * (K + 1) * (likelihoodScale N * (charge N / z) + 4 * (likelihoodScale N * (N * scTau N ^ 2 * Y ^ 2 * z))) := by
          rw [hA, hq]
          field_simp
  linarith [hfirst, hsecond]

end ChaosF.Proofs
