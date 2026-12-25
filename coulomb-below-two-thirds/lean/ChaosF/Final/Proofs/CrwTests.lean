module

public import ChaosF.Final.Proofs.CrwDefs

/-! # Part F, `main_core_work`, K7 (prefix `crw`): the tests (deterministic).

`crw_tests`: the first display of `corework:bound` implies the second one with the constant `2C`. The proof uses
`|A_u(z) - A_u(z')| <= 2 min(1, dist z z')` (from `||A||_inf <= a`, `Lip(A) <= L`, `a + L <= 1`),
`dist <= r + |w|` on the phase space (the product metric is the maximum), and `|n_ij| <= 1`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

/-- The pair estimate of the test: `|A z - A z'| <= 2 min(1, |x - x'| + |v - v'|)` for a test with `a + L <= 1`. -/
theorem crw_pair_bound {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (haL : a + L ≤ 1) {A : Phase → Pos}
    (hA : ∀ z, ‖A z‖ ≤ a) (hAL : ∀ z z', ‖A z - A z'‖ ≤ L * dist z z') (z z' : Phase) :
    ‖A z - A z'‖ ≤ 2 * min 1 (‖z.1 - z'.1‖ + ‖z.2 - z'.2‖) := by
  have h1 : ‖A z - A z'‖ ≤ 2 := by
    calc ‖A z - A z'‖ ≤ ‖A z‖ + ‖A z'‖ := norm_sub_le _ _
      _ ≤ a + a := add_le_add (hA z) (hA z')
      _ ≤ 2 := by linarith
  have hdist : dist z z' ≤ ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hy : 0 ≤ ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖ := by positivity
  have hL1 : L ≤ 1 := by linarith
  have h2 : ‖A z - A z'‖ ≤ ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖ :=
    (hAL z z').trans ((mul_le_mul_of_nonneg_left hdist hL).trans
      (by nlinarith [norm_nonneg (z.1 - z'.1), norm_nonneg (z.2 - z'.2)]))
  rcases le_total (‖z.1 - z'.1‖ + ‖z.2 - z'.2‖) 1 with hy1 | hy1
  · rw [min_eq_right hy1]
    linarith
  · rw [min_eq_left hy1]
    linarith

/-- A unit vector shortened by its norm: `||x||^{-1} x` has norm at most one. -/
theorem crw_normal_norm_le (x : Pos) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- Summands dominated in absolute value give a dominated pair sum. -/
theorem crw_coreSum_abs_le {N : ℕ} (β : ℝ) (Z : Config N) (s t : Fin N → Fin N → ℝ)
    (h : ∀ i j, |s i j| ≤ t i j) : |crwCoreSum β Z s| ≤ crwCoreSum β Z t := by
  unfold crwCoreSum
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => h _ _)

/-- Pair sums of nonnegative summands are nonnegative. -/
theorem crw_coreSum_nonneg {N : ℕ} (β : ℝ) (Z : Config N) (t : Fin N → Fin N → ℝ)
    (h : ∀ i j, 0 ≤ t i j) : 0 ≤ crwCoreSum β Z t := by
  unfold crwCoreSum
  exact Finset.sum_nonneg fun ij _ => h _ _

/-- Pair sums commute with a constant factor. -/
theorem crw_coreSum_const_mul {N : ℕ} (β : ℝ) (Z : Config N) (c : ℝ) (s : Fin N → Fin N → ℝ) :
    crwCoreSum β Z (fun i j => c * s i j) = c * crwCoreSum β Z s := by
  unfold crwCoreSum
  rw [Finset.mul_sum]

/-- The work integrand is nonnegative. -/
theorem crw_work_nonneg (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (Z : ℝ → Config N) (u : ℝ) :
    0 ≤ crwWork ζ β Z u := by
  unfold crwWork
  apply crw_coreSum_nonneg
  intro i j
  refine mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) ?_
  exact le_min zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- K7 (`crw_tests`): the first display implies the second one with the constant `2C`. -/
theorem crw_tests (ζ : ℝ → ℝ) (β : ℝ) (C te : ℝ) (hC : 0 ≤ C) {N : ℕ} (hN : 1 ≤ N) (Z : ℝ → Config N)
    (h : CrwFirst ζ β C te Z) : CrwSecond ζ β (2 * C) te Z := by
  intro A hA hAc t ht
  obtain ⟨ht0, htT⟩ := ht
  have hε : 0 ≤ coreRadius β N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hN)
  -- pointwise: the integrand is dominated by twice the work integrand
  have hpt : ∀ u, ‖crwCoreSum β (Z u) (fun i j =>
      crwPairForce ζ β (Z u) i j * inner ℝ (crwPairNormal (Z u) i j) (A u (Z u i) - A u (Z u j)))‖ ≤
      2 * crwWork ζ β Z u := by
    intro u
    obtain ⟨a, L, ha, hL, haL, hAa, hAL⟩ := hAc u
    have hsum := crw_coreSum_abs_le β (Z u)
      (fun i j => crwPairForce ζ β (Z u) i j * inner ℝ (crwPairNormal (Z u) i j) (A u (Z u i) - A u (Z u j)))
      (fun i j => 2 * (crwPairForce ζ β (Z u) i j * crwPairWeight (Z u) i j)) (by
        intro i j
        have hF : 0 ≤ crwPairForce ζ β (Z u) i j := by unfold crwPairForce; positivity
        have hd := crw_pair_bound ha hL haL hAa hAL (Z u i) (Z u j)
        have hn := crw_normal_norm_le ((Z u i).1 - (Z u j).1)
        have hinner : |inner ℝ (crwPairNormal (Z u) i j) (A u (Z u i) - A u (Z u j))| ≤
            ‖A u (Z u i) - A u (Z u j)‖ := by
          calc |inner ℝ (crwPairNormal (Z u) i j) (A u (Z u i) - A u (Z u j))|
              ≤ ‖crwPairNormal (Z u) i j‖ * ‖A u (Z u i) - A u (Z u j)‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * ‖A u (Z u i) - A u (Z u j)‖ :=
                mul_le_mul_of_nonneg_right hn (norm_nonneg _)
            _ = ‖A u (Z u i) - A u (Z u j)‖ := one_mul _
        rw [abs_mul, abs_of_nonneg hF]
        have hw : crwPairWeight (Z u) i j = min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖) := rfl
        rw [hw]
        calc crwPairForce ζ β (Z u) i j * |inner ℝ (crwPairNormal (Z u) i j) (A u (Z u i) - A u (Z u j))|
            ≤ crwPairForce ζ β (Z u) i j * (2 * min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖)) :=
              mul_le_mul_of_nonneg_left (hinner.trans hd) hF
          _ = 2 * (crwPairForce ζ β (Z u) i j * min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖)) := by
              ring)
    have hc : crwCoreSum β (Z u) (fun i j => 2 * (crwPairForce ζ β (Z u) i j * crwPairWeight (Z u) i j)) =
        2 * crwWork ζ β Z u :=
      crw_coreSum_const_mul β (Z u) 2 (fun i j => crwPairForce ζ β (Z u) i j * crwPairWeight (Z u) i j)
    rw [Real.norm_eq_abs]
    exact hsum.trans_eq hc
  unfold CrwFirst at h
  generalize hX : (∫⁻ t in Icc 0 te, ENNReal.ofReal (crwWork ζ β Z t)) = X at h
  have hXfin : X ≠ ⊤ := by
    intro hXt
    have hlt : ENNReal.ofReal ((N : ℝ)⁻¹) * X < ⊤ := lt_of_le_of_lt h ENNReal.ofReal_lt_top
    rw [hXt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hNpos).ne'] at hlt
    exact lt_irrefl _ hlt
  set g : ℝ → ℝ := fun u => crwCoreSum β (Z u) (fun i j =>
      crwPairForce ζ β (Z u) i j * inner ℝ (crwPairNormal (Z u) i j) (A u (Z u i) - A u (Z u j))) with hg
  have hI : ‖∫ u in (0 : ℝ)..t, g u‖ ≤ 2 * X.toReal := by
    rw [intervalIntegral.integral_of_le ht0]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have hle : ∫⁻ u in Ioc 0 t, ENNReal.ofReal ‖g u‖ ≤ ∫⁻ u in Icc 0 te, ENNReal.ofReal (2 * crwWork ζ β Z u) := by
      calc ∫⁻ u in Ioc 0 t, ENNReal.ofReal ‖g u‖ ≤ ∫⁻ u in Icc 0 te, ENNReal.ofReal ‖g u‖ :=
            lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl htT))
        _ ≤ ∫⁻ u in Icc 0 te, ENNReal.ofReal (2 * crwWork ζ β Z u) :=
            lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hpt u)
    have hmul : ∫⁻ u in Icc 0 te, ENNReal.ofReal (2 * crwWork ζ β Z u) = ENNReal.ofReal 2 * X := by
      rw [← hX]
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hfin2 : ENNReal.ofReal 2 * X ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXfin
    have h4 := ENNReal.toReal_mono hfin2 (hle.trans hmul.le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at h4
    exact h4
  have hXR : (N : ℝ)⁻¹ * X.toReal ≤ C * coreRadius β N := by
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 (Nat.cast_nonneg _)),
      ENNReal.toReal_ofReal (mul_nonneg hC hε)] at h3
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  calc (N : ℝ)⁻¹ * |∫ u in (0 : ℝ)..t, g u| ≤ (N : ℝ)⁻¹ * (2 * X.toReal) :=
        mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hI) (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = 2 * ((N : ℝ)⁻¹ * X.toReal) := by ring
    _ ≤ 2 * (C * coreRadius β N) := mul_le_mul_of_nonneg_left hXR (by norm_num)
    _ = 2 * C * coreRadius β N := by ring

end ChaosF.Proofs
