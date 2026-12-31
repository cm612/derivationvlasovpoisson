module

public import RieszChaos.ProofsB.ZeroSub.Zsp11DiffA

/-!
# zsp_11: the pointwise bound `|Q - Q~| ≤ K W h` (main form)
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

theorem zsp11_D_bound {μ : Measure RieszChaos.Phase} [IsProbabilityMeasure μ]
    {G : RieszChaos.Phase → ℝ} {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {N : ℕ}
    {W A Cs Ca : ℝ}
    (hN : 2 ≤ N) (hW : 0 ≤ W) (hA : 1 ≤ A) (hGA : ∀ z, G z ≤ A) (hGpos : ∀ z, 0 < G z)
    (hG : Continuous G)
    (hQ : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2))
    (hQi : ∀ z, Integrable (fun u => Q z u) μ) (hcent : ∀ z, ∫ z', Q z z' ∂μ = 0)
    (hQb : ∀ z z', |Q z z'| ≤ W * G z ^ (-(1 / 512 : ℝ)) * G z' ^ (-(1 / 512 : ℝ)))
    (hai : Integrable (fun u => G u ^ (-(1 / 512 : ℝ))) μ)
    (hCa : ∫ u, G u ^ (-(1 / 512 : ℝ)) ∂μ ≤ Ca)
    (hsi : Integrable (fun u => if G u < 2 / (N : ℝ) ^ 8 then G u ^ (-(1 / 512 : ℝ)) else 0) μ)
    (hS : ∫ u, (if G u < 2 / (N : ℝ) ^ 8 then G u ^ (-(1 / 512 : ℝ)) else 0) ∂μ
      ≤ Cs * ((N : ℝ) ^ 2)⁻¹)
    (hCs : 0 ≤ Cs) (hCa0 : 0 ≤ Ca) (z z' : RieszChaos.Phase) :
    |Q z z' - zsp11_Qt μ (fun u => zsp11_h ((N : ℝ) ^ 8 * G u)) Q z z'| ≤
      zsp11_K A Cs Ca * W *
        (((if G z < 2 / (N : ℝ) ^ 8 then 1 else 0) + (if G z' < 2 / (N : ℝ) ^ 8 then 1 else 0)
          + ((N : ℝ) ^ 2)⁻¹) * G z ^ (-(1 / 64 : ℝ)) * G z' ^ (-(1 / 64 : ℝ))) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 8 := by positivity
  have hA0 : 0 < A := by linarith
  have hQc : ∀ z, Continuous (fun u => Q z u) := fun z =>
    hQ.continuous.comp (continuous_const.prodMk continuous_id)
  set b : ℝ := 2 / (N : ℝ) ^ 8 with hb
  set φ : RieszChaos.Phase → ℝ := fun u => zsp11_h ((N : ℝ) ^ 8 * G u) with hφ
  have hφc : Continuous φ := zsp11_h_contDiff.continuous.comp (continuous_const.mul hG)
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => zsp11_h_nonneg _
  have hφ1 : ∀ u, φ u ≤ 1 := fun u => zsp11_h_le_one _
  have hφb : ∀ u, b ≤ G u → φ u = 1 := by
    intro u hu
    have h2 : 2 ≤ G u * (N : ℝ) ^ 8 := (div_le_iff₀ hNpos).1 hu
    show zsp11_h ((N : ℝ) ^ 8 * G u) = 1
    apply zsp11_h_eq_one
    linarith [mul_comm (G u) ((N : ℝ) ^ 8)]
  have hS_nonneg : 0 ≤ ∫ u, (if G u < b then G u ^ (-(1 / 512 : ℝ)) else 0) ∂μ :=
    zsp11_S_nonneg hGpos b
  set S : ℝ := ∫ u, (if G u < b then G u ^ (-(1 / 512 : ℝ)) else 0) ∂μ with hSdef
  have hs_nonneg : ∀ x, 0 ≤ (if G x < b then (1 : ℝ) else 0) := fun x => by
    split_ifs <;> norm_num
  -- the centred integral `I`
  have hIb : ∀ z, |zsp11_I μ φ Q z| ≤ W * G z ^ (-(1 / 512 : ℝ)) * S := by
    intro z
    have hint : zsp11_I μ φ Q z = ∫ u, (φ u * Q z u - Q z u) ∂μ := by
      unfold zsp11_I
      rw [integral_sub (zsp11_integrable_mul_cont hφc hφ0 hφ1 (hQi z) (hQc z)) (hQi z),
        hcent z, sub_zero]
    have hg : Integrable (fun u => W * G z ^ (-(1 / 512 : ℝ)) *
        (if G u < b then G u ^ (-(1 / 512 : ℝ)) else 0)) μ := hsi.const_mul _
    have hpt : ∀ u, ‖φ u * Q z u - Q z u‖ ≤
        W * G z ^ (-(1 / 512 : ℝ)) * (if G u < b then G u ^ (-(1 / 512 : ℝ)) else 0) := by
      intro u
      by_cases hu : G u < b
      · rw [if_pos hu, Real.norm_eq_abs,
          show φ u * Q z u - Q z u = -((1 - φ u) * Q z u) by ring, abs_neg, abs_mul,
          abs_of_nonneg (by linarith [hφ1 u] : (0 : ℝ) ≤ 1 - φ u)]
        calc (1 - φ u) * |Q z u| ≤ 1 * |Q z u| :=
              mul_le_mul_of_nonneg_right (by linarith [hφ0 u]) (abs_nonneg _)
          _ = |Q z u| := one_mul _
          _ ≤ W * G z ^ (-(1 / 512 : ℝ)) * G u ^ (-(1 / 512 : ℝ)) := hQb z u
      · rw [if_neg hu, mul_zero, show φ u * Q z u - Q z u = 0 by
          rw [hφb u (not_lt.1 hu)]; ring, norm_zero]
    have hm := norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul, Real.norm_eq_abs] at hm
    rw [hint]
    exact hm
  have hcb : ∀ z, |zsp11_c μ φ Q z| ≤ W * G z ^ (-(1 / 512 : ℝ)) * S := by
    intro z
    unfold zsp11_c
    rw [abs_mul, abs_of_nonneg (hφ0 z)]
    calc φ z * |zsp11_I μ φ Q z| ≤ 1 * |zsp11_I μ φ Q z| :=
          mul_le_mul_of_nonneg_right (hφ1 z) (abs_nonneg _)
      _ = |zsp11_I μ φ Q z| := one_mul _
      _ ≤ _ := hIb z
  have hc0 : |zsp11_c0 μ φ Q| ≤ W * S * Ca := by
    unfold zsp11_c0
    have hm := norm_integral_le_of_norm_le (hai.const_mul (W * S))
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]
        exact (hcb u).trans (le_of_eq (by ring)))
    rw [integral_const_mul, Real.norm_eq_abs] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hCa (mul_nonneg hW hS_nonneg))
  have hD : Q z z' - zsp11_Qt μ φ Q z z' = (1 - φ z * φ z') * Q z z' + zsp11_c μ φ Q z
      + zsp11_c μ φ Q z' - zsp11_c0 μ φ Q := by
    unfold zsp11_Qt; ring
  rw [hD]
  -- first term
  have hT0 : |(1 - φ z * φ z') * Q z z'| ≤
      ((if G z < b then 1 else 0) + (if G z' < b then 1 else 0)) *
        (W * G z ^ (-(1 / 512 : ℝ)) * G z' ^ (-(1 / 512 : ℝ))) := by
    rw [abs_mul]
    exact mul_le_mul (zsp11_one_sub_prod hφ0 hφ1 hφb z z') (hQb z z') (abs_nonneg _)
      (add_nonneg (hs_nonneg z) (hs_nonneg z'))
  have hsum := abs_add_three ((1 - φ z * φ z') * Q z z') (zsp11_c μ φ Q z)
    (zsp11_c μ φ Q z')
  have htri : |(1 - φ z * φ z') * Q z z' + zsp11_c μ φ Q z + zsp11_c μ φ Q z'
      - zsp11_c0 μ φ Q| ≤ |(1 - φ z * φ z') * Q z z' + zsp11_c μ φ Q z + zsp11_c μ φ Q z'|
        + |zsp11_c0 μ φ Q| := abs_sub _ _
  -- algebra on the constants
  set a1 := G z ^ (-(1 / 512 : ℝ)) with ha1
  set a2 := G z' ^ (-(1 / 512 : ℝ)) with ha2
  set g1 := G z ^ (-(1 / 64 : ℝ)) with hg1
  set g2 := G z' ^ (-(1 / 64 : ℝ)) with hg2
  set K1 := A ^ (7 / 512 : ℝ) with hK1
  set Ah := A ^ (1 / 64 : ℝ) with hAh
  set Ah2 := A ^ (1 / 32 : ℝ) with hAh2
  set ε := ((N : ℝ) ^ 2)⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hpw1 : a1 ≤ K1 * g1 := zsp11_pw_le (hGpos z) (hGA z)
  have hpw2 : a2 ≤ K1 * g2 := zsp11_pw_le (hGpos z') (hGA z')
  have hone1 : 1 ≤ Ah * g1 := zsp11_one_le_pw hA (hGpos z) (hGA z)
  have hone2 : 1 ≤ Ah * g2 := zsp11_one_le_pw hA (hGpos z') (hGA z')
  have ha1_0 : 0 ≤ a1 := Real.rpow_nonneg (hGpos z).le _
  have ha2_0 : 0 ≤ a2 := Real.rpow_nonneg (hGpos z').le _
  have hg1_0 : 0 ≤ g1 := Real.rpow_nonneg (hGpos z).le _
  have hg2_0 : 0 ≤ g2 := Real.rpow_nonneg (hGpos z').le _
  have hK1_0 : 0 ≤ K1 := Real.rpow_nonneg hA0.le _
  have hAh_0 : 0 ≤ Ah := Real.rpow_nonneg hA0.le _
  have hAh2_eq : Ah2 = Ah * Ah := by
    rw [hAh2, hAh, ← Real.rpow_add hA0]; norm_num
  have hone12 : 1 ≤ Ah2 * (g1 * g2) := by
    rw [hAh2_eq]
    have := mul_le_mul hone1 hone2 zero_le_one (mul_nonneg hAh_0 hg1_0)
    nlinarith [this]
  have hS' : S ≤ Cs * ε := hS
  have hS0 : 0 ≤ S := hS_nonneg
  -- the four pieces
  have hP1 : ((if G z < b then (1 : ℝ) else 0) + (if G z' < b then (1 : ℝ) else 0)) *
      (W * a1 * a2) ≤ K1 ^ 2 * W * ((if G z < b then (1 : ℝ) else 0)
        + (if G z' < b then (1 : ℝ) else 0)) * (g1 * g2) := by
    have haa : a1 * a2 ≤ K1 ^ 2 * (g1 * g2) := by
      calc a1 * a2 ≤ (K1 * g1) * (K1 * g2) := mul_le_mul hpw1 hpw2 ha2_0 (mul_nonneg hK1_0 hg1_0)
        _ = K1 ^ 2 * (g1 * g2) := by ring
    have hsn := add_nonneg (hs_nonneg z) (hs_nonneg z')
    calc _ = ((if G z < b then (1 : ℝ) else 0) + (if G z' < b then (1 : ℝ) else 0)) *
          (W * (a1 * a2)) := by ring
      _ ≤ ((if G z < b then (1 : ℝ) else 0) + (if G z' < b then (1 : ℝ) else 0)) *
          (W * (K1 ^ 2 * (g1 * g2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haa hW) hsn
      _ = _ := by ring
  have hP2 : W * a1 * S ≤ W * K1 * Cs * Ah * ε * (g1 * g2) := by
    have h1 : a1 * S ≤ (K1 * g1) * (Cs * ε) :=
      mul_le_mul hpw1 (hS'.trans le_rfl) hS0 (mul_nonneg hK1_0 hg1_0)
    have h2 : (K1 * g1) * (Cs * ε) ≤ K1 * Cs * ε * (Ah * g2 * g1) := by
      have hg1le : g1 ≤ Ah * g2 * g1 := by nlinarith [hone2, hg1_0]
      have hcoef : 0 ≤ K1 * Cs * ε := by positivity
      calc (K1 * g1) * (Cs * ε) = K1 * Cs * ε * g1 := by ring
        _ ≤ K1 * Cs * ε * (Ah * g2 * g1) := mul_le_mul_of_nonneg_left hg1le hcoef
    calc W * a1 * S = W * (a1 * S) := by ring
      _ ≤ W * ((K1 * g1) * (Cs * ε)) := mul_le_mul_of_nonneg_left h1 hW
      _ ≤ W * (K1 * Cs * ε * (Ah * g2 * g1)) := mul_le_mul_of_nonneg_left h2 hW
      _ = W * K1 * Cs * Ah * ε * (g1 * g2) := by ring
  have hP3 : W * a2 * S ≤ W * K1 * Cs * Ah * ε * (g1 * g2) := by
    have h1 : a2 * S ≤ (K1 * g2) * (Cs * ε) :=
      mul_le_mul hpw2 (hS'.trans le_rfl) hS0 (mul_nonneg hK1_0 hg2_0)
    have h2 : (K1 * g2) * (Cs * ε) ≤ K1 * Cs * ε * (Ah * g1 * g2) := by
      have hg2le : g2 ≤ Ah * g1 * g2 := by nlinarith [hone1, hg2_0]
      have hcoef : 0 ≤ K1 * Cs * ε := by positivity
      calc (K1 * g2) * (Cs * ε) = K1 * Cs * ε * g2 := by ring
        _ ≤ K1 * Cs * ε * (Ah * g1 * g2) := mul_le_mul_of_nonneg_left hg2le hcoef
    calc W * a2 * S = W * (a2 * S) := by ring
      _ ≤ W * ((K1 * g2) * (Cs * ε)) := mul_le_mul_of_nonneg_left h1 hW
      _ ≤ W * (K1 * Cs * ε * (Ah * g1 * g2)) := mul_le_mul_of_nonneg_left h2 hW
      _ = W * K1 * Cs * Ah * ε * (g1 * g2) := by ring
  have hP4 : W * S * Ca ≤ W * Cs * Ca * Ah2 * ε * (g1 * g2) := by
    have h1 : S ≤ Cs * ε := hS'
    have hcoef : 0 ≤ W * Cs * Ca * ε := by positivity
    calc W * S * Ca ≤ W * (Cs * ε) * Ca := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hW) hCa0
      _ = W * Cs * Ca * ε := by ring
      _ ≤ W * Cs * Ca * ε * (Ah2 * (g1 * g2)) := le_mul_of_one_le_right hcoef hone12
      _ = W * Cs * Ca * Ah2 * ε * (g1 * g2) := by ring
  -- assemble
  have hc1 := hcb z
  have hc2 := hcb z'
  have hcz : |zsp11_c μ φ Q z| ≤ W * a1 * S := hc1
  have hcz' : |zsp11_c μ φ Q z'| ≤ W * a2 * S := hc2
  have hT0' : |(1 - φ z * φ z') * Q z z'| ≤ ((if G z < b then (1 : ℝ) else 0)
      + (if G z' < b then (1 : ℝ) else 0)) * (W * a1 * a2) := by
    refine hT0.trans (le_of_eq ?_); simp only [ha1, ha2]
  have htri3 : |(1 - φ z * φ z') * Q z z' + zsp11_c μ φ Q z + zsp11_c μ φ Q z'| ≤
      |(1 - φ z * φ z') * Q z z'| + |zsp11_c μ φ Q z| + |zsp11_c μ φ Q z'| := by
    have := abs_add_three ((1 - φ z * φ z') * Q z z') (zsp11_c μ φ Q z) (zsp11_c μ φ Q z')
    linarith
  have hfinal : |(1 - φ z * φ z') * Q z z' + zsp11_c μ φ Q z + zsp11_c μ φ Q z' -
      zsp11_c0 μ φ Q| ≤ K1 ^ 2 * W * ((if G z < b then (1 : ℝ) else 0)
        + (if G z' < b then (1 : ℝ) else 0)) * (g1 * g2)
        + (W * K1 * Cs * Ah * ε * (g1 * g2) + W * K1 * Cs * Ah * ε * (g1 * g2))
        + W * Cs * Ca * Ah2 * ε * (g1 * g2) := by
    have := htri
    linarith [hT0', htri3, hcz, hcz', hc0, hP1, hP2, hP3, hP4]
  -- compare with the target
  have hK : zsp11_K A Cs Ca = K1 ^ 2 + 2 * K1 * Cs * Ah + Cs * Ca * Ah2 := rfl
  rw [hK]
  have hS'nonneg : 0 ≤ (if G z < b then (1 : ℝ) else 0) + (if G z' < b then (1 : ℝ) else 0) :=
    add_nonneg (hs_nonneg z) (hs_nonneg z')
  have hAh2_0 : 0 ≤ Ah2 := Real.rpow_nonneg hA0.le _
  have hcoef : 0 ≤ 2 * K1 * Cs * Ah + Cs * Ca * Ah2 :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK1_0) hCs) hAh_0)
      (mul_nonneg (mul_nonneg hCs hCa0) hAh2_0)
  have hdiff_nn : 0 ≤ (2 * K1 * Cs * Ah + Cs * Ca * Ah2) * W *
      ((if G z < b then (1 : ℝ) else 0) + (if G z' < b then (1 : ℝ) else 0)) * (g1 * g2)
      + K1 ^ 2 * W * ε * (g1 * g2) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcoef hW) hS'nonneg)
        (mul_nonneg hg1_0 hg2_0))
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg K1) hW) hε0) (mul_nonneg hg1_0 hg2_0))
  calc _ ≤ K1 ^ 2 * W * ((if G z < b then (1 : ℝ) else 0) + (if G z' < b then (1 : ℝ) else 0))
          * (g1 * g2) + (W * K1 * Cs * Ah * ε * (g1 * g2) + W * K1 * Cs * Ah * ε * (g1 * g2))
          + W * Cs * Ca * Ah2 * ε * (g1 * g2) := hfinal
    _ ≤ _ := by
      have hid : (K1 ^ 2 + 2 * K1 * Cs * Ah + Cs * Ca * Ah2) * W *
          (((if G z < b then (1 : ℝ) else 0) + (if G z' < b then (1 : ℝ) else 0) + ε) * g1 * g2)
          = (K1 ^ 2 * W * ((if G z < b then (1 : ℝ) else 0)
              + (if G z' < b then (1 : ℝ) else 0)) * (g1 * g2)
            + (W * K1 * Cs * Ah * ε * (g1 * g2) + W * K1 * Cs * Ah * ε * (g1 * g2))
            + W * Cs * Ca * Ah2 * ε * (g1 * g2))
          + ((2 * K1 * Cs * Ah + Cs * Ca * Ah2) * W *
            ((if G z < b then (1 : ℝ) else 0) + (if G z' < b then (1 : ℝ) else 0)) * (g1 * g2)
            + K1 ^ 2 * W * ε * (g1 * g2)) := by ring
      rw [hid]
      exact le_add_of_nonneg_right hdiff_nn

end RieszChaos.ProofsB
