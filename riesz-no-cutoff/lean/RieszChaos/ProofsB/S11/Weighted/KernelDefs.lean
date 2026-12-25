module

public import RieszChaos.ProofsB.S7.S7Main

/-!
# S11 kernel definitions: truncated relative kernels on the predicted fibre

This file defines, for the predicted relative position
`Y^* = X_i(u) - X_j(u)` on the fibre of particle `j`,

* `fiberRel`: the norm `|Y^*|`;
* `fiberRelGood`: its extension by zero outside the good event `G`;
* `fiberK l`: the truncated relative kernel
  `(a + |Y^*|)^{-l+d} 1_{|Y^*| <= 2 R_*}` of TeX 1676;
* `fiberKSum`: `u k_3 + k_2`.

Together with `fiberK_nonneg` and `fiberK_le_const` we record the elementary
scale inequalities for the two rows of `eq:scales` and the measurability of
the fibre kernels under the explicit S5 fibre input `S5FiberInput`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

/-! ## Basic scale facts for the two rows -/

lemma signA_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signA row N :=
  lengthScale_pos (row.a : ℝ) hN

lemma signRstar_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signRstar row N :=
  lengthScale_pos (row.Rstar : ℝ) hN

lemma signRstar_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 ≤ signRstar row N :=
  (signRstar_pos row hN).le

lemma signA_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 ≤ signA row N :=
  (signA_pos row hN).le

lemma predictionRow_d_nonneg {row : ScalesRow} (hrow : IsSignScaleRow row) :
    0 ≤ (row.d : ℝ) := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionRow_d_lt_one {row : ScalesRow} (hrow : IsSignScaleRow row) :
    (row.d : ℝ) < 1 := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionRow_d_lt_half {row : ScalesRow} (hrow : IsSignScaleRow row) :
    (row.d : ℝ) < 1 / 2 := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionRow_a_ge_Rstar {row : ScalesRow} (hrow : IsSignScaleRow row) :
    (row.Rstar : ℝ) ≤ (row.a : ℝ) := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- `a <= R_*` for both rows of `eq:scales` and `N >= 1`. -/
lemma signA_le_signRstar {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signA row N ≤ signRstar row N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrat := predictionRow_a_ge_Rstar hrow
  simp only [signA, signRstar, lengthScale]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

lemma signRstar_le_one {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signRstar row N ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (row.Rstar : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  simp only [signRstar, lengthScale]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

lemma signA_le_one {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signA row N ≤ 1 :=
  (signA_le_signRstar hrow hN).trans (signRstar_le_one hrow hN)

lemma signRstar_le_signH {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signRstar row N ≤ signH row N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrat : (row.h : ℝ) ≤ (row.Rstar : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  simp only [signRstar, signH, lengthScale]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

lemma signA_le_signH {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    signA row N ≤ signH row N :=
  (signA_le_signRstar hrow hN).trans (signRstar_le_signH hrow hN)

/-! ## The fibre relative position and the truncated kernels -/

/-- The predicted relative position norm `|Y^*| = |X_i(u) - X_j(u)|` on the
fibre of particle `j` (TeX 1480 and 1676). -/
noncomputable def fiberRel (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ :=
  ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖

lemma fiberRel_nonneg (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) :
    0 ≤ fiberRel α χ row flow n s N i j u Z z := norm_nonneg _

/-- `|Y^*|`, extended by zero outside the good event `G` (on the fibre). -/
noncomputable def fiberRelGood (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ := by
  classical
  exact if fiberGood α T f χ row flow n s N i j Z z then
    fiberRel α χ row flow n s N i j u Z z
  else 0

lemma fiberRelGood_eq_of_mem {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : fiberGood α T f χ row flow n s N i j Z z) :
    fiberRelGood α χ row flow n s N i j u Z z =
      fiberRel α χ row flow n s N i j u Z z := by
  classical
  simp [fiberRelGood, hz]

lemma fiberRelGood_eq_zero_of_not_mem {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : ¬ fiberGood α T f χ row flow n s N i j Z z) :
    fiberRelGood α χ row flow n s N i j u Z z = 0 := by
  classical
  simp [fiberRelGood, hz]

lemma fiberRelGood_nonneg (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) :
    0 ≤ fiberRelGood α χ row flow n s N i j u Z z := by
  classical
  unfold fiberRelGood
  split_ifs
  · exact fiberRel_nonneg α χ row flow n s N i j u Z z
  · exact le_rfl

lemma continuousOn_fiberRel (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z) :
    ContinuousOn (fiberRel α χ row flow n s N i j u Z)
      {z : Phase | fiberGood α T f χ row flow n s N i j Z z} := by
  unfold fiberRel
  exact ((hS5.continuous_X.mono hS5.good_subset_S).sub
    continuous_const.continuousOn).norm

lemma measurable_fiberRelGood (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z) :
    Measurable (fiberRelGood α χ row flow n s N i j u Z) := by
  classical
  have hpiece : fiberRelGood α χ row flow n s N i j u Z =
      ({z : Phase | fiberGood α T f χ row flow n s N i j Z z}).piecewise
        (fiberRel α χ row flow n s N i j u Z) (fun _ => (0 : ℝ)) := by
    funext z
    by_cases hz : fiberGood α T f χ row flow n s N i j Z z <;>
      simp [fiberRelGood, hz]
  rw [hpiece]
  exact (continuousOn_fiberRel α χ row flow n s N i j u Z hS5).measurable_piecewise
    continuous_const.continuousOn hS5.measurable_good

/-- The truncated relative kernel `k_l = (a + |Y^*|)^{-l+d} 1_{|Y^*| <= 2 R_*}`. -/
noncomputable def fiberK (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ :=
  if fiberRelGood α χ row flow n s N i j u Z z ≤ 2 * signRstar row N then
    (signA row N + fiberRelGood α χ row flow n s N i j u Z z) ^ (-l + (row.d : ℝ))
  else 0

/-- The combination `u k_3 + k_2` of TeX 1683. -/
noncomputable def fiberKSum (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ :=
  u * fiberK 3 α χ row flow n s N i j u Z z +
    fiberK 2 α χ row flow n s N i j u Z z

lemma fiberK_nonneg (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) (hN : 1 ≤ N) :
    0 ≤ fiberK l α χ row flow n s N i j u Z z := by
  unfold fiberK
  split_ifs
  · refine Real.rpow_nonneg ?_ _
    linarith [fiberRelGood_nonneg α χ row flow n s N i j u Z z, signA_pos row hN]
  · exact le_rfl

lemma fiberK_le_const (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) (hN : 1 ≤ N)
    (hl : (row.d : ℝ) < l) :
    fiberK l α χ row flow n s N i j u Z z ≤
      (signA row N) ^ (-l + (row.d : ℝ)) := by
  unfold fiberK
  split_ifs with h
  · have hapos : 0 < signA row N := signA_pos row hN
    have hrel : 0 ≤ fiberRelGood α χ row flow n s N i j u Z z :=
      fiberRelGood_nonneg α χ row flow n s N i j u Z z
    have hbase : signA row N ≤ signA row N + fiberRelGood α χ row flow n s N i j u Z z := by
      linarith
    have hexp : -l + (row.d : ℝ) ≤ 0 := by linarith
    exact Real.rpow_le_rpow_of_nonpos hapos hbase hexp
  · have hapos : 0 < signA row N := signA_pos row hN
    exact (Real.rpow_pos_of_pos hapos _).le

/-- Measurability of `fiberK l`. -/
lemma measurable_fiberK (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z) (hN : 1 ≤ N) :
    Measurable (fiberK l α χ row flow n s N i j u Z) := by
  classical
  have hY : Measurable (fiberRelGood α χ row flow n s N i j u Z) :=
    measurable_fiberRelGood α χ row flow n s N i j u Z hS5
  have hset : MeasurableSet
      {z : Phase | fiberRelGood α χ row flow n s N i j u Z z ≤ 2 * signRstar row N} :=
    measurableSet_le hY measurable_const
  have hpow_meas : Measurable (fun z : Phase =>
      (signA row N + fiberRelGood α χ row flow n s N i j u Z z) ^ (-l + (row.d : ℝ))) := by
    have hbase : Measurable (fun z : Phase =>
        signA row N + fiberRelGood α χ row flow n s N i j u Z z) :=
      measurable_const.add hY
    have hEq : (fun z : Phase =>
        (signA row N + fiberRelGood α χ row flow n s N i j u Z z) ^ (-l + (row.d : ℝ))) =
        fun z : Phase => Real.exp (Real.log (signA row N + fiberRelGood α χ row flow n s N i j u Z z) *
          (-l + (row.d : ℝ))) := by
      funext z
      rw [Real.rpow_def_of_pos]
      have hpos : (0 : ℝ) < signA row N := signA_pos row hN
      linarith [fiberRelGood_nonneg α χ row flow n s N i j u Z z]
    rw [hEq]
    exact Real.continuous_exp.measurable.comp
      ((Real.measurable_log.comp hbase).mul measurable_const)
  unfold fiberK
  exact Measurable.ite hset hpow_meas measurable_const

end RieszChaos.ProofsB.S11
