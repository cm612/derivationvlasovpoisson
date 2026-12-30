module

public import RieszChaos.ProofsB.S5.Tested.DerivSplit

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB.S10

lemma row_d_nonneg' {row : ScalesRow} (hrow : IsSignScaleRow row) : 0 ≤ (row.d : ℝ) := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma row_d_lt_one' {row : ScalesRow} (hrow : IsSignScaleRow row) : (row.d : ℝ) < 1 := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma one_le_predictionP_of_row' {row : ScalesRow} (hrow : IsSignScaleRow row) :
    1 ≤ predictionP row := by
  unfold predictionP
  have h : 0 < 1 - (row.d : ℝ) := sub_pos.mpr (row_d_lt_one' hrow)
  rw [one_le_div h]
  linarith [row_d_nonneg' hrow]

lemma predictionRadius_ratio_eq' (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W₁ W₂ : Pos) :
    predictionRadius row N lval W₁ / predictionRadius row N lval W₂ =
      (predictionRho row N lval W₂ / predictionRho row N lval W₁) ^ (predictionP row) := by
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρ1 : 0 < predictionRho row N lval W₁ := predictionRho_pos row N lval W₁ hθ
  have hρ2 : 0 < predictionRho row N lval W₂ := predictionRho_pos row N lval W₂ hθ
  unfold predictionRadius
  rw [Real.rpow_neg hρ1.le, Real.rpow_neg hρ2.le]
  field_simp [hl.ne', hρ1.ne', hρ2.ne']
  rw [Real.div_rpow hρ2.le hρ1.le]
  have hρ1p : predictionRho row N lval W₁ ^ predictionP row ≠ 0 :=
    (Real.rpow_pos_of_pos hρ1 _).ne'
  field_simp [hρ1p]

/-- If the actual velocity radius is at most `5/4` of the independent one,
then the actual `ρ_l` is at least half the independent one. -/
lemma predictionRho_ge_half_of_radius_le
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W W' : Pos)
    (hBpos' : 0 < predictionRadius row N lval W')
    (hle : predictionRadius row N lval W ≤
      (5 / 4 : ℝ) * predictionRadius row N lval W') :
    predictionRho row N lval W' / 2 ≤ predictionRho row N lval W := by
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρ : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθ
  have hρ' : 0 < predictionRho row N lval W' := predictionRho_pos row N lval W' hθ
  by_contra hlt
  push Not at hlt
  have hq2 : 2 < predictionRho row N lval W' / predictionRho row N lval W := by
    rw [lt_div_iff₀ hρ]
    nlinarith
  have hq1 : 1 ≤ predictionRho row N lval W' / predictionRho row N lval W := by linarith
  have hp := one_le_predictionP_of_row' hrow
  have hpow := Real.rpow_le_rpow_of_exponent_le hq1 hp
  rw [Real.rpow_one] at hpow
  have hratio := predictionRadius_ratio_eq' row hN hl W W'
  have hle' : predictionRadius row N lval W / predictionRadius row N lval W' ≤ 5 / 4 := by
    rw [div_le_iff₀ hBpos']
    exact hle
  nlinarith [hq2, hpow, hratio, hle']

/-- Reciprocal denominator comparison on the transition support. -/
lemma predictionTransitionCoef_le
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (W W' : Pos)
    (hBhi : predictionRadius row N lval W ≤
      (5 / 4 : ℝ) * predictionRadius row N lval W')
    (hBlo : (3 / 4 : ℝ) * predictionRadius row N lval W' ≤
      predictionRadius row N lval W) :
    1 / (predictionRho row N lval W *
        predictionRadius row N lval W ^ (2 - (row.d : ℝ))) ≤
      4 / (predictionRho row N lval W' *
        predictionRadius row N lval W' ^ (2 - (row.d : ℝ))) := by
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρ : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθ
  have hρ' : 0 < predictionRho row N lval W' := predictionRho_pos row N lval W' hθ
  have hB : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hB' : 0 < predictionRadius row N lval W' := predictionRadius_pos row hN hl W'
  have hρhalf : predictionRho row N lval W' / 2 ≤ predictionRho row N lval W :=
    predictionRho_ge_half_of_radius_le row hrow hN hl W W' hB' hBhi
  have hepos : 0 < 2 - (row.d : ℝ) := by linarith
  have hele2 : 2 - (row.d : ℝ) ≤ 2 := by linarith [row_d_nonneg' hrow]
  have hBpow : (9 / 16 : ℝ) * predictionRadius row N lval W' ^ (2 - (row.d : ℝ)) ≤
      predictionRadius row N lval W ^ (2 - (row.d : ℝ)) := by
    have hcpos : (0 : ℝ) < 3 / 4 := by norm_num
    have hle_pow := Real.rpow_le_rpow (mul_nonneg hcpos.le hB'.le) hBlo hepos.le
    have hmul : ((3 / 4 : ℝ) * predictionRadius row N lval W') ^ (2 - (row.d : ℝ)) =
        (3 / 4 : ℝ) ^ (2 - (row.d : ℝ)) *
          predictionRadius row N lval W' ^ (2 - (row.d : ℝ)) := by
      rw [Real.mul_rpow hcpos.le hB'.le]
    have hcge : (9 / 16 : ℝ) ≤ (3 / 4 : ℝ) ^ (2 - (row.d : ℝ)) := by
      have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4)
        (by norm_num : (3 / 4 : ℝ) ≤ 1) hele2
      norm_num at h ⊢
      exact h
    have hBpow_nn : 0 ≤ predictionRadius row N lval W' ^ (2 - (row.d : ℝ)) :=
      Real.rpow_nonneg hB'.le _
    have hc_mul : (9 / 16 : ℝ) * predictionRadius row N lval W' ^ (2 - (row.d : ℝ)) ≤
        (3 / 4 : ℝ) ^ (2 - (row.d : ℝ)) *
          predictionRadius row N lval W' ^ (2 - (row.d : ℝ)) :=
      mul_le_mul_of_nonneg_right hcge hBpow_nn
    calc (9 / 16 : ℝ) * predictionRadius row N lval W' ^ (2 - (row.d : ℝ))
        ≤ (3 / 4 : ℝ) ^ (2 - (row.d : ℝ)) *
            predictionRadius row N lval W' ^ (2 - (row.d : ℝ)) := hc_mul
      _ = ((3 / 4 : ℝ) * predictionRadius row N lval W') ^ (2 - (row.d : ℝ)) := hmul.symm
      _ ≤ predictionRadius row N lval W ^ (2 - (row.d : ℝ)) := hle_pow
  have hdena : 0 < predictionRho row N lval W *
      predictionRadius row N lval W ^ (2 - (row.d : ℝ)) :=
    mul_pos hρ (Real.rpow_pos_of_pos hB _)
  have hdeni : 0 < predictionRho row N lval W' *
      predictionRadius row N lval W' ^ (2 - (row.d : ℝ)) :=
    mul_pos hρ' (Real.rpow_pos_of_pos hB' _)
  have hden_ge : (9 / 32 : ℝ) * (predictionRho row N lval W' *
        predictionRadius row N lval W' ^ (2 - (row.d : ℝ))) ≤
      predictionRho row N lval W *
        predictionRadius row N lval W ^ (2 - (row.d : ℝ)) := by
    have h1 : (predictionRho row N lval W' / 2) *
        ((9 / 16 : ℝ) * predictionRadius row N lval W' ^ (2 - (row.d : ℝ))) ≤
        predictionRho row N lval W *
          predictionRadius row N lval W ^ (2 - (row.d : ℝ)) := by
      have hc0 : 0 ≤ (9 / 16 : ℝ) * predictionRadius row N lval W' ^ (2 - (row.d : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hB'.le _)
      have hstep := mul_le_mul hρhalf hBpow hc0 hρ.le
      simpa [mul_assoc] using hstep
    nlinarith [h1]
  calc 1 / (predictionRho row N lval W *
        predictionRadius row N lval W ^ (2 - (row.d : ℝ)))
      ≤ 1 / ((9 / 32 : ℝ) * (predictionRho row N lval W' *
          predictionRadius row N lval W' ^ (2 - (row.d : ℝ)))) := by
        exact one_div_le_one_div_of_le (mul_pos (by norm_num) hdeni) hden_ge
    _ = (32 / 9 : ℝ) * (1 / (predictionRho row N lval W' *
          predictionRadius row N lval W' ^ (2 - (row.d : ℝ)))) := by
        field_simp [hdeni.ne']
    _ ≤ 4 * (1 / (predictionRho row N lval W' *
          predictionRadius row N lval W' ^ (2 - (row.d : ℝ)))) := by
        have h0 : 0 ≤ 1 / (predictionRho row N lval W' *
            predictionRadius row N lval W' ^ (2 - (row.d : ℝ))) := by
          positivity
        nlinarith
    _ = 4 / (predictionRho row N lval W' *
          predictionRadius row N lval W' ^ (2 - (row.d : ℝ))) := by ring

/-- Integral comparison: under the local scaled-neighbourhood bounds, the
time-integrated derivative coefficient of the actual relative path is bounded
by a constant multiple of the independent `predictionJKernel`. -/
theorem predictionCoeff_integral_le_JKernel
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (_hlh : lval ≤ signH row N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N)
    (Y W Yi Wi : ℝ → Pos)
    (hYi : ∀ r : ℝ, Yi r =
      position (independentRel Φ s r (Z i) (Z k)))
    (hWi : ∀ r : ℝ, Wi r =
      velocity (independentRel Φ s r (Z i) (Z k)))
    {KM : ℝ} (hKM : 0 ≤ KM)
    (hMcomp : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionM row N lval (Y r) (W r) ≤
        KM * predictionM row N lval (Yi r) (Wi r))
    (hBhi : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionRadius row N lval (W r) ≤
        (5 / 4 : ℝ) * predictionRadius row N lval (Wi r))
    (hBlo : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      (3 / 4 : ℝ) * predictionRadius row N lval (Wi r) ≤
        predictionRadius row N lval (W r))
    (hYclose : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖Y r - Yi r‖ ≤ predictionRadius row N lval (Wi r) / 4)
    (hIntA : IntervalIntegrable (fun r : ℝ =>
      r * predictionM row N lval (Y r) (W r) +
        (if ‖Y r‖ ≤ 2 * predictionRadius row N lval (W r) then (1 : ℝ) else 0) /
          (predictionRho row N lval (W r) *
            predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ)))) volume (0 : ℝ) (signH row N))
    (hIntI : IntervalIntegrable (fun r : ℝ =>
      r * predictionM row N lval (Yi r) (Wi r) +
        (if ‖Yi r‖ ≤ 3 * predictionRadius row N lval (Wi r) then (1 : ℝ) else 0) /
          (predictionRho row N lval (Wi r) *
            predictionRadius row N lval (Wi r) ^ (2 - (row.d : ℝ)))) volume (0 : ℝ) (signH row N))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    (∫ r in (0 : ℝ)..u,
      (r * predictionM row N lval (Y r) (W r) +
        (if ‖Y r‖ ≤ 2 * predictionRadius row N lval (W r) then (1 : ℝ) else 0) /
          (predictionRho row N lval (W r) *
            predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ))))) ≤
      max KM 4 * predictionJKernel row N lval Φ s (Z i) (Z k) := by
  let H : ℝ := signH row N
  let B : Pos → ℝ := fun W => predictionRadius row N lval W
  let R : Pos → ℝ := fun W => predictionRho row N lval W
  have hHpos : 0 < H := signH_pos'' row hN
  have hBpos : ∀ W : Pos, 0 < B W := fun W => predictionRadius_pos row hN hl W
  have hRpos : ∀ W : Pos, 0 < R W := fun W =>
    predictionRho_pos row N lval W (predictionTheta_pos row hN hl)
  have hMnn : ∀ A C : Pos, 0 ≤ predictionM row N lval A C :=
    fun A C => predictionM_nonneg row hN hl A C
  let coeffA : ℝ → ℝ := fun r =>
    r * predictionM row N lval (Y r) (W r) +
      (if ‖Y r‖ ≤ 2 * B (W r) then (1 : ℝ) else 0) /
        (R (W r) * B (W r) ^ (2 - (row.d : ℝ)))
  let coeffI : ℝ → ℝ := fun r =>
    r * predictionM row N lval (Yi r) (Wi r) +
      (if ‖Yi r‖ ≤ 3 * B (Wi r) then (1 : ℝ) else 0) /
        (R (Wi r) * B (Wi r) ^ (2 - (row.d : ℝ)))
  have hcoeffI_eq : (∫ r in (0 : ℝ)..H, coeffI r) =
      predictionJKernel row N lval Φ s (Z i) (Z k) := by
    unfold predictionJKernel
    refine intervalIntegral.integral_congr ?_
    intro r _
    simp only [coeffI, B, R, hYi r, hWi r]
  have hAint : IntervalIntegrable coeffA volume (0 : ℝ) H := by
    simpa [coeffA, B, R, H] using hIntA
  have hIint : IntervalIntegrable coeffI volume (0 : ℝ) H := by
    simpa [coeffI, B, R, H] using hIntI
  have hpoint : ∀ r ∈ Set.Icc (0 : ℝ) H, coeffA r ≤ max KM 4 * coeffI r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hMle := hMcomp r (by simpa [H] using hr)
    have hBhi_r := hBhi r (by simpa [H] using hr)
    have hBlo_r := hBlo r (by simpa [H] using hr)
    have hYcl := hYclose r (by simpa [H] using hr)
    have hden := predictionTransitionCoef_le row hrow hd hN hl (W r) (Wi r) hBhi_r hBlo_r
    have hMnonneg : 0 ≤ predictionM row N lval (Y r) (W r) := hMnn _ _
    have hM'i_nn : 0 ≤ predictionM row N lval (Yi r) (Wi r) := hMnn _ _
    have hterm1 : r * predictionM row N lval (Y r) (W r) ≤
        KM * (r * predictionM row N lval (Yi r) (Wi r)) := by
      calc r * predictionM row N lval (Y r) (W r)
          ≤ r * (KM * predictionM row N lval (Yi r) (Wi r)) :=
            mul_le_mul_of_nonneg_left hMle hr0
        _ = KM * (r * predictionM row N lval (Yi r) (Wi r)) := by ring
    let Ia : ℝ := if ‖Y r‖ ≤ 2 * B (W r) then (1 : ℝ) else 0
    let Ii : ℝ := if ‖Yi r‖ ≤ 3 * B (Wi r) then (1 : ℝ) else 0
    have hIa0 : 0 ≤ Ia := by dsimp [Ia]; split_ifs <;> norm_num
    have hIi0 : 0 ≤ Ii := by dsimp [Ii]; split_ifs <;> norm_num
    have hsupp : Ia ≤ Ii := by
      dsimp [Ia, Ii]
      by_cases hcond : ‖Y r‖ ≤ 2 * B (W r)
      · have hcondI : ‖Yi r‖ ≤ 3 * B (Wi r) := by
          have htri : ‖Yi r‖ ≤ ‖Y r‖ + ‖Y r - Yi r‖ := by
            calc ‖Yi r‖ = ‖Y r + (Yi r - Y r)‖ := by congr 1; abel
              _ ≤ ‖Y r‖ + ‖Yi r - Y r‖ := norm_add_le _ _
              _ = ‖Y r‖ + ‖Y r - Yi r‖ := by rw [norm_sub_rev]
          have hBw := hBpos (Wi r)
          nlinarith [htri, hcond, hYcl, hBhi_r]
        simp [hcond, hcondI]
      · simp [hcond]
        split_ifs <;> norm_num
    have hterm2 : Ia / (R (W r) * B (W r) ^ (2 - (row.d : ℝ))) ≤
        4 * (Ii / (R (Wi r) * B (Wi r) ^ (2 - (row.d : ℝ)))) := by
      have hden0 : 0 ≤ R (W r) * B (W r) ^ (2 - (row.d : ℝ)) :=
        mul_nonneg (hRpos _).le (Real.rpow_nonneg (hBpos _).le _)
      have hstep1 : Ia / (R (W r) * B (W r) ^ (2 - (row.d : ℝ))) ≤
          Ii / (R (W r) * B (W r) ^ (2 - (row.d : ℝ))) :=
        div_le_div_of_nonneg_right hsupp hden0
      have hstep2 : Ii / (R (W r) * B (W r) ^ (2 - (row.d : ℝ))) ≤
          Ii * (4 / (R (Wi r) * B (Wi r) ^ (2 - (row.d : ℝ)))) := by
        calc Ii / (R (W r) * B (W r) ^ (2 - (row.d : ℝ)))
            = Ii * (1 / (R (W r) * B (W r) ^ (2 - (row.d : ℝ)))) := by ring
          _ ≤ Ii * (4 / (R (Wi r) * B (Wi r) ^ (2 - (row.d : ℝ)))) :=
              mul_le_mul_of_nonneg_left hden hIi0
      have hstep3 : Ii * (4 / (R (Wi r) * B (Wi r) ^ (2 - (row.d : ℝ)))) =
          4 * (Ii / (R (Wi r) * B (Wi r) ^ (2 - (row.d : ℝ)))) := by ring
      exact hstep1.trans (hstep2.trans_eq hstep3)
    have hKM_le : KM ≤ max KM 4 := le_max_left _ _
    have h4_le : 4 ≤ max KM 4 := le_max_right _ _
    have hfirst : r * predictionM row N lval (Y r) (W r) ≤
        max KM 4 * (r * predictionM row N lval (Yi r) (Wi r)) := by
      have h0 : 0 ≤ r * predictionM row N lval (Yi r) (Wi r) :=
        mul_nonneg hr0 hM'i_nn
      exact hterm1.trans (mul_le_mul_of_nonneg_right hKM_le h0)
    have hsecond : Ia / (R (W r) * B (W r) ^ (2 - (row.d : ℝ))) ≤
        max KM 4 * (Ii / (R (Wi r) * B (Wi r) ^ (2 - (row.d : ℝ)))) := by
      have h0 : 0 ≤ Ii / (R (Wi r) * B (Wi r) ^ (2 - (row.d : ℝ))) := by
        apply div_nonneg hIi0
        exact mul_nonneg (hRpos _).le (Real.rpow_nonneg (hBpos _).le _)
      exact hterm2.trans (mul_le_mul_of_nonneg_right h4_le h0)
    change r * predictionM row N lval (Y r) (W r) + Ia /
        (R (W r) * B (W r) ^ (2 - (row.d : ℝ))) ≤
      max KM 4 * (r * predictionM row N lval (Yi r) (Wi r) + Ii /
        (R (Wi r) * B (Wi r) ^ (2 - (row.d : ℝ))))
    rw [mul_add]
    exact add_le_add hfirst hsecond
  have hKnn : 0 ≤ max KM 4 := le_trans hKM (le_max_left _ _)
  have hmono : (∫ r in (0 : ℝ)..u, coeffA r) ≤ ∫ r in (0 : ℝ)..u, max KM 4 * coeffI r := by
    have huIcc : u ∈ Set.Icc (0 : ℝ) H := by simpa [H] using hu
    have hAint_u : IntervalIntegrable coeffA volume (0 : ℝ) u :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huIcc.1).mpr
        (hAint.1.mono_set (Set.Ioc_subset_Ioc_right huIcc.2))
    have hIint_u : IntervalIntegrable coeffI volume (0 : ℝ) u :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huIcc.1).mpr
        (hIint.1.mono_set (Set.Ioc_subset_Ioc_right huIcc.2))
    refine intervalIntegral.integral_mono_on huIcc.1 hAint_u (hIint_u.const_mul _) ?_
    intro r hr
    exact hpoint r ⟨hr.1, le_trans hr.2 huIcc.2⟩
  have hscaled : (∫ r in (0 : ℝ)..u, max KM 4 * coeffI r) =
      max KM 4 * (∫ r in (0 : ℝ)..u, coeffI r) :=
    intervalIntegral.integral_const_mul _ _
  have hnonnegI : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) H)), 0 ≤ coeffI r := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro r hr
    simp only [coeffI]
    apply add_nonneg
    · exact mul_nonneg hr.1.le (hMnn _ _)
    · apply div_nonneg
      · split_ifs <;> norm_num
      · exact mul_nonneg (hRpos _).le (Real.rpow_nonneg (hBpos _).le _)
  have huIcc : u ∈ Set.Icc (0 : ℝ) H := by simpa [H] using hu
  have hI_le_H : (∫ r in (0 : ℝ)..u, coeffI r) ≤ ∫ r in (0 : ℝ)..H, coeffI r := by
    refine intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) huIcc.1 huIcc.2
      hnonnegI hIint
  calc (∫ r in (0 : ℝ)..u, coeffA r)
      ≤ ∫ r in (0 : ℝ)..u, max KM 4 * coeffI r := hmono
    _ = max KM 4 * (∫ r in (0 : ℝ)..u, coeffI r) := hscaled
    _ ≤ max KM 4 * (∫ r in (0 : ℝ)..H, coeffI r) :=
        mul_le_mul_of_nonneg_left hI_le_H hKnn
    _ = max KM 4 * predictionJKernel row N lval Φ s (Z i) (Z k) := by
        rw [hcoeffI_eq]

end RieszChaos
