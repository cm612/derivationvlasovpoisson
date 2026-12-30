module

public import RieszChaos.ProofsB.SoftReverse.SdtTime2

/-! # Cross two-interval time integrals (prefix `sdt_`): `sdt_cross`

For `0 ≤ t ≤ u ≤ T` (both intervals start at `0`), with `μ = vlasovMeasure g 0`,
`X_r = sdyX Φ r z z'`, `ℓ = log (1/d)`:
(a) `∫ (∫_0^t E_2)(∫_0^u E_2) ≤ C' t (1+ℓ)`,
(b) `∫ (∫_0^t d E_3)(∫_0^u E_2) ≤ C' t`,
(c) `∫ (∫_0^t E_2)(∫_0^u d E_3) ≤ C' t`,
(d) `∫ (∫_0^t d E_3)(∫_0^u d E_3) ≤ C' t`. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- Generic cross bound on `[0,t] × [0,u]`, `t,u ≤ 1`: the kernel integral over the product is
bounded by `t` times `2 Kc ∫_0^1 (d+w)^{-α}` (the inner `v`-integral is over a subset of `[0,1]`). -/
lemma sdt_cross_gen {μ : Measure Phase} [IsProbabilityMeasure μ] (G1 G2 : ℝ → Phase → ℝ)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (ht1 : t ≤ 1) (hu1 : u ≤ 1)
    (hG1 : Continuous (fun q : ℝ × Phase => G1 (max 0 (min t q.1)) q.2))
    (hG2 : Continuous (fun q : ℝ × Phase => G2 (max 0 (min u q.1)) q.2))
    {B1 B2 : ℝ} (hB1 : ∀ r z, |G1 r z| ≤ B1) (hB2 : ∀ r z, |G2 r z| ≤ B2)
    {d Kc α : ℝ} (hd : 0 < d) (hKc : 0 ≤ Kc) (hα : 0 ≤ α)
    (hpair : ∀ r ∈ Icc (0:ℝ) t, ∀ v ∈ Icc (0:ℝ) u,
      ∫ z, G1 r z * G2 v z ∂μ ≤ Kc * (d + |r - v|) ^ (-α)) :
    ∫ z, (∫ r in (0:ℝ)..t, G1 r z) * (∫ v in (0:ℝ)..u, G2 v z) ∂μ ≤
      t * (2 * Kc * ∫ w in (0:ℝ)..1, (d + w) ^ (-α)) := by
  have h1 := sdt_timeGen (μ := μ) G1 G2 (s := 0) (t := t) (s' := 0) (t' := u)
    ht hu hG1 hG2 hB1 hB2 hd hKc hα hpair
  refine h1.trans ?_
  have h2 := sdt_kprod (c := Kc) (α := α) hd hKc hα (a1 := 0) (b1 := t) (a2 := 0) (b2 := u)
    le_rfl ht1 ht le_rfl hu1 hu
  calc _ ≤ (t - 0) * (2 * Kc * ∫ w in (0:ℝ)..1, (d + w) ^ (-α)) := h2
    _ = _ := by ring

/-- Pointwise `E_2(x) (d E_3(y)) ≤ (d q) (E_2(x) E_{5/2}(y))`, `q = d^{-1/2}`. -/
lemma sdt_mixed_le2 {d : ℝ} (hd : 0 < d) (x y : Pos) :
    sdyE 2 d x * (d * sdyE 3 d y) ≤
      (d * d ^ (-(1/2:ℝ))) * (sdyE 2 d x * sdyE (5/2) d y) := by
  have hy := sdt_E3_le hd y
  have nx := (sdt_sdyE_le 2 (by norm_num) hd x).1
  calc sdyE 2 d x * (d * sdyE 3 d y)
      ≤ sdyE 2 d x * (d * (d ^ (-(1/2:ℝ)) * sdyE (5/2) d y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hd.le) nx
    _ = _ := by ring

/-- (a): `∫ (∫_0^t E_2)(∫_0^u E_2) ≤ C' t (1+ℓ)`. -/
theorem sdt_cross_a (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t u : ℝ, 0 ≤ t → t ≤ T → 0 ≤ u → u ≤ T → ∀ z : Phase,
      ∫ z', (∫ r in (0:ℝ)..t, sdyE 2 d (sdyX Φ r z z')) *
          (∫ v in (0:ℝ)..u, sdyE 2 d (sdyX Φ v z z')) ∂(vlasovMeasure g 0)
        ≤ C' * t * (1 + Real.log (1 / d)) := by
  obtain ⟨Cp, hCp0, hCp⟩ := sdt_pair 2 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C
  refine ⟨2 * Cp, by linarith, ?_⟩
  intro d T χ g Φ hD t u ht htT hu huT z
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have ht1 : t ≤ 1 := htT.trans (sdt_T_le_one hD)
  have hu1 : u ≤ 1 := huT.trans (sdt_T_le_one hD)
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hG1 := sdt_clamp_cont (s := 0) (t := t) hD.frame 2 hd z le_rfl ht htT
  have hG2 := sdt_clamp_cont (s := 0) (t := u) hD.frame 2 hd z le_rfl hu huT
  have hB : ∀ r w, |sdyE 2 d (sdyX Φ r z w)| ≤ d ^ (-(2:ℝ)) := fun r w =>
    sdt_E_abs (by norm_num) hd _
  have hpairK : ∀ r ∈ Icc (0:ℝ) t, ∀ v ∈ Icc (0:ℝ) u,
      ∫ w, sdyE 2 d (sdyX Φ r z w) * sdyE 2 d (sdyX Φ v z w) ∂(vlasovMeasure g 0)
        ≤ Cp * (d + |r - v|) ^ (-(1:ℝ)) := by
    intro r hr v hv
    have h := (hCp d T χ g Φ hD r ⟨hr.1, hr.2.trans htT⟩ v ⟨hv.1, hv.2.trans huT⟩ z).2
    have e : -((2:ℝ) + 2 - 3) = -(1:ℝ) := by norm_num
    rw [e, abs_sub_comm] at h
    exact h
  have hgen := sdt_cross_gen (μ := vlasovMeasure g 0) (fun r w => sdyE 2 d (sdyX Φ r z w))
    (fun v w => sdyE 2 d (sdyX Φ v z w)) ht hu ht1 hu1 hG1 hG2 hB hB hd
    (Kc := Cp) (α := 1) hCp0 (by norm_num) hpairK
  refine hgen.trans ?_
  have hI := sdt_kint_one hd hd1
  have hl : Real.log 2 - Real.log d ≤ 1 + Real.log (1 / d) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_two_lt_d9]
  calc t * (2 * Cp * ∫ w in (0:ℝ)..1, (d + w) ^ (-(1:ℝ)))
      ≤ t * (2 * Cp * (1 + Real.log (1 / d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hI.trans hl) (by linarith)) ht
    _ = 2 * Cp * t * (1 + Real.log (1 / d)) := by ring

/-- (c): `∫ (∫_0^t E_2)(∫_0^u d E_3) ≤ C' t`. -/
theorem sdt_cross_c (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t u : ℝ, 0 ≤ t → t ≤ T → 0 ≤ u → u ≤ T → ∀ z : Phase,
      ∫ z', (∫ r in (0:ℝ)..t, sdyE 2 d (sdyX Φ r z z')) *
          (∫ v in (0:ℝ)..u, d * sdyE 3 d (sdyX Φ v z z')) ∂(vlasovMeasure g 0)
        ≤ C' * t := by
  obtain ⟨Cp, hCp0, hCp⟩ := sdt_pair 2 (5/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C
  refine ⟨4 * Cp, by linarith, ?_⟩
  intro d T χ g Φ hD t u ht htT hu huT z
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have ht1 : t ≤ 1 := htT.trans (sdt_T_le_one hD)
  have hu1 : u ≤ 1 := huT.trans (sdt_T_le_one hD)
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hG1 := sdt_clamp_cont (s := 0) (t := t) hD.frame 2 hd z le_rfl ht htT
  have hG2 : Continuous (fun q : ℝ × Phase => d * sdyE 3 d (sdyX Φ (max 0 (min u q.1)) z q.2)) :=
    (sdt_clamp_cont (s := 0) (t := u) hD.frame 3 hd z le_rfl hu huT).const_mul d
  have hB1 : ∀ r w, |sdyE 2 d (sdyX Φ r z w)| ≤ d ^ (-(2:ℝ)) := fun r w =>
    sdt_E_abs (by norm_num) hd _
  have hB2 : ∀ r w, |d * sdyE 3 d (sdyX Φ r z w)| ≤ d * d ^ (-(3:ℝ)) := fun r w => by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (sdt_E_abs (by norm_num) hd _) hd.le
  have hq0 : 0 ≤ d ^ (-(1/2:ℝ)) := Real.rpow_nonneg hd.le _
  have hqq : d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ)) = d⁻¹ := sdt_q_sq hd
  have hexp : -((2:ℝ) + 5/2 - 3) = -(3/2:ℝ) := by norm_num
  have hpairK : ∀ r ∈ Icc (0:ℝ) t, ∀ v ∈ Icc (0:ℝ) u,
      ∫ w, sdyE 2 d (sdyX Φ r z w) * (d * sdyE 3 d (sdyX Φ v z w)) ∂(vlasovMeasure g 0)
        ≤ (d * d ^ (-(1/2:ℝ)) * Cp) * (d + |r - v|) ^ (-(3/2:ℝ)) := by
    intro r hr v hv
    have h := hCp d T χ g Φ hD r ⟨hr.1, hr.2.trans htT⟩ v ⟨hv.1, hv.2.trans huT⟩ z
    have hle := sdt_int_le_const_mul (μ := vlasovMeasure g 0)
      (f := fun w => sdyE 2 d (sdyX Φ r z w) * (d * sdyE 3 d (sdyX Φ v z w)))
      (g := fun w => sdyE 2 d (sdyX Φ r z w) * sdyE (5/2) d (sdyX Φ v z w))
      (c := d * d ^ (-(1/2:ℝ)))
      (fun w => mul_nonneg (sdt_sdyE_le 2 (by norm_num) hd _).1
        (mul_nonneg hd.le (sdt_sdyE_le 3 (by norm_num) hd _).1)) h.1
      (fun w => sdt_mixed_le2 hd _ _)
    have h2 := h.2
    rw [hexp, abs_sub_comm] at h2
    calc _ ≤ _ := hle
      _ ≤ (d * d ^ (-(1/2:ℝ))) * (Cp * (d + |r - v|) ^ (-(3/2:ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hd.le hq0)
      _ = _ := by ring
  have hKc : 0 ≤ d * d ^ (-(1/2:ℝ)) * Cp := by positivity
  have hgen := sdt_cross_gen (μ := vlasovMeasure g 0) (fun r w => sdyE 2 d (sdyX Φ r z w))
    (fun v w => d * sdyE 3 d (sdyX Φ v z w)) ht hu ht1 hu1 hG1 hG2 hB1 hB2 hd
    (Kc := d * d ^ (-(1/2:ℝ)) * Cp) (α := 3/2) hKc (by norm_num) hpairK
  refine hgen.trans ?_
  have h2 := sdt_kint_three hd
  calc t * (2 * (d * d ^ (-(1/2:ℝ)) * Cp) * ∫ w in (0:ℝ)..1, (d + w) ^ (-(3/2:ℝ)))
      ≤ t * (2 * (d * d ^ (-(1/2:ℝ)) * Cp) * (2 * d ^ (-(1/2:ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2 (by positivity)) ht
    _ = 4 * Cp * t * (d * (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ)))) := by ring
    _ = 4 * Cp * t := by
        rw [hqq, mul_inv_cancel₀ hd.ne']
        ring

/-- (d): `∫ (∫_0^t d E_3)(∫_0^u d E_3) ≤ C' t`. -/
theorem sdt_cross_d (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t u : ℝ, 0 ≤ t → t ≤ T → 0 ≤ u → u ≤ T → ∀ z : Phase,
      ∫ z', (∫ r in (0:ℝ)..t, d * sdyE 3 d (sdyX Φ r z z')) *
          (∫ v in (0:ℝ)..u, d * sdyE 3 d (sdyX Φ v z z')) ∂(vlasovMeasure g 0)
        ≤ C' * t := by
  obtain ⟨Cp, hCp0, hCp⟩ := sdt_pair (5/2) (5/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C
  refine ⟨2 * Cp, by linarith, ?_⟩
  intro d T χ g Φ hD t u ht htT hu huT z
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have ht1 : t ≤ 1 := htT.trans (sdt_T_le_one hD)
  have hu1 : u ≤ 1 := huT.trans (sdt_T_le_one hD)
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hG1 : Continuous (fun q : ℝ × Phase => d * sdyE 3 d (sdyX Φ (max 0 (min t q.1)) z q.2)) :=
    (sdt_clamp_cont (s := 0) (t := t) hD.frame 3 hd z le_rfl ht htT).const_mul d
  have hG2 : Continuous (fun q : ℝ × Phase => d * sdyE 3 d (sdyX Φ (max 0 (min u q.1)) z q.2)) :=
    (sdt_clamp_cont (s := 0) (t := u) hD.frame 3 hd z le_rfl hu huT).const_mul d
  have hB : ∀ r w, |d * sdyE 3 d (sdyX Φ r z w)| ≤ d * d ^ (-(3:ℝ)) := fun r w => by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (sdt_E_abs (by norm_num) hd _) hd.le
  have hq0 : 0 ≤ d ^ (-(1/2:ℝ)) := Real.rpow_nonneg hd.le _
  have hqq : d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ)) = d⁻¹ := sdt_q_sq hd
  have hexp : -((5/2:ℝ) + 5/2 - 3) = -(2:ℝ) := by norm_num
  have hpairK : ∀ r ∈ Icc (0:ℝ) t, ∀ v ∈ Icc (0:ℝ) u,
      ∫ w, d * sdyE 3 d (sdyX Φ r z w) * (d * sdyE 3 d (sdyX Φ v z w)) ∂(vlasovMeasure g 0)
        ≤ ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) * (d + |r - v|) ^ (-(2:ℝ)) := by
    intro r hr v hv
    have h := hCp d T χ g Φ hD r ⟨hr.1, hr.2.trans htT⟩ v ⟨hv.1, hv.2.trans huT⟩ z
    have hle := sdt_int_le_const_mul (μ := vlasovMeasure g 0)
      (f := fun w => d * sdyE 3 d (sdyX Φ r z w) * (d * sdyE 3 d (sdyX Φ v z w)))
      (g := fun w => sdyE (5/2) d (sdyX Φ r z w) * sdyE (5/2) d (sdyX Φ v z w))
      (c := (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))))
      (fun w => mul_nonneg
        (mul_nonneg hd.le (sdt_sdyE_le 3 (by norm_num) hd _).1)
        (mul_nonneg hd.le (sdt_sdyE_le 3 (by norm_num) hd _).1)) h.1
      (fun w => sdt_time33_le hd _ _)
    have h2 := h.2
    rw [hexp, abs_sub_comm] at h2
    calc _ ≤ _ := hle
      _ ≤ ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ)))) * (Cp * (d + |r - v|) ^ (-(2:ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hd.le hq0) (mul_nonneg hd.le hq0))
      _ = _ := by ring
  have hgen := sdt_cross_gen (μ := vlasovMeasure g 0) (fun r w => d * sdyE 3 d (sdyX Φ r z w))
    (fun v w => d * sdyE 3 d (sdyX Φ v z w)) ht hu ht1 hu1 hG1 hG2 hB hB hd
    (Kc := (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) (α := 2)
    (by positivity) (by norm_num) hpairK
  refine hgen.trans ?_
  have hI := sdt_kint_two hd
  have hK : (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * (1 / d) = 1 := by
    rw [show (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * (1 / d)
        = (d * d) * (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * (1 / d) by ring, hqq]
    field_simp
  calc t * (2 * ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) *
        ∫ w in (0:ℝ)..1, (d + w) ^ (-(2:ℝ)))
      ≤ t * (2 * ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) * (1 / d)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hI (by positivity)) ht
    _ = t * (2 * Cp) * ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * (1 / d)) := by ring
    _ = 2 * Cp * t := by
        rw [hK]
        ring

/-- The four cross bounds (a)-(d) with one constant `C'` for `0 ≤ t ≤ u ≤ T`. -/
theorem sdt_cross (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ T → ∀ z : Phase,
      (∫ z', (∫ r in (0:ℝ)..t, sdyE 2 d (sdyX Φ r z z')) *
          (∫ v in (0:ℝ)..u, sdyE 2 d (sdyX Φ v z z')) ∂(vlasovMeasure g 0)
        ≤ C' * t * (1 + Real.log (1 / d))) ∧
      (∫ z', (∫ r in (0:ℝ)..t, d * sdyE 3 d (sdyX Φ r z z')) *
          (∫ v in (0:ℝ)..u, sdyE 2 d (sdyX Φ v z z')) ∂(vlasovMeasure g 0) ≤ C' * t) ∧
      (∫ z', (∫ r in (0:ℝ)..t, sdyE 2 d (sdyX Φ r z z')) *
          (∫ v in (0:ℝ)..u, d * sdyE 3 d (sdyX Φ v z z')) ∂(vlasovMeasure g 0) ≤ C' * t) ∧
      (∫ z', (∫ r in (0:ℝ)..t, d * sdyE 3 d (sdyX Φ r z z')) *
          (∫ v in (0:ℝ)..u, d * sdyE 3 d (sdyX Φ v z z')) ∂(vlasovMeasure g 0) ≤ C' * t) := by
  obtain ⟨Ca, hCa0, hCa⟩ := sdt_cross_a C
  obtain ⟨Cb, hCb0, hCb⟩ := sdt_time_mixed C
  obtain ⟨Cc, hCc0, hCc⟩ := sdt_cross_c C
  obtain ⟨Cd, hCd0, hCd⟩ := sdt_cross_d C
  refine ⟨Ca + Cb + Cc + Cd, by linarith, ?_⟩
  intro d T χ g Φ hD t u ht htu huT z
  have htT : t ≤ T := htu.trans huT
  have hu : 0 ≤ u := ht.trans htu
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hL : 0 ≤ 1 + Real.log (1 / d) := by
    have : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).2 hd1)
    linarith
  have hX : 0 ≤ t * (1 + Real.log (1 / d)) := mul_nonneg ht hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hA := hCa d T χ g Φ hD t u ht htT hu huT z
    have e : (Ca + Cb + Cc + Cd) * t * (1 + Real.log (1 / d)) - Ca * t * (1 + Real.log (1 / d))
        = Cb * (t * (1 + Real.log (1 / d))) + Cc * (t * (1 + Real.log (1 / d)))
          + Cd * (t * (1 + Real.log (1 / d))) := by ring
    nlinarith [mul_nonneg hCb0 hX, mul_nonneg hCc0 hX, mul_nonneg hCd0 hX]
  · have hB := hCb d T χ g Φ hD 0 t 0 u le_rfl ht htT le_rfl hu huT z
    simp only [sub_zero] at hB
    exact hB.trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  · have hC := hCc d T χ g Φ hD t u ht htT hu huT z
    exact hC.trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  · have hD' := hCd d T χ g Φ hD t u ht htT hu huT z
    exact hD'.trans (mul_le_mul_of_nonneg_right (by linarith) ht)

end RieszChaos.ProofsB
