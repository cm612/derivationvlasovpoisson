module

public import RieszChaos.ProofsB.SoftReverse.SdtTime

/-! # Time integrals (prefix `sdt_`): generic clamped wrapper and `sdt_time2` -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

lemma sdt_T_le_one {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) : T ≤ 1 := by
  have h1 := hD.C_one
  have h2 := hD.T_small
  have h3 := hD.T_pos
  nlinarith

lemma sdt_E_abs {a : ℝ} (ha : 0 ≤ a) {d : ℝ} (hd : 0 < d) (x : Pos) :
    |sdyE a d x| ≤ d ^ (-a) := by
  obtain ⟨h0, h1⟩ := sdt_sdyE_le a ha hd x
  rw [abs_of_nonneg h0]
  exact h1

lemma sdt_q_sq {d : ℝ} (hd : 0 < d) : d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ)) = d⁻¹ := by
  rw [← Real.rpow_add hd, ← Real.rpow_neg_one]
  norm_num

/-- Generic time-integral bound: clamp the time arguments to `[s,t]`, then apply `sdt_timeFub`. -/
lemma sdt_timeGen {μ : Measure Phase} [IsProbabilityMeasure μ] (G1 G2 : ℝ → Phase → ℝ)
    {s t s' t' : ℝ} (hst : s ≤ t) (hst' : s' ≤ t')
    (hG1 : Continuous (fun q : ℝ × Phase => G1 (max s (min t q.1)) q.2))
    (hG2 : Continuous (fun q : ℝ × Phase => G2 (max s' (min t' q.1)) q.2))
    {B1 B2 : ℝ} (hB1 : ∀ u z, |G1 u z| ≤ B1) (hB2 : ∀ u z, |G2 u z| ≤ B2)
    {d Kc α : ℝ} (hd : 0 < d) (hKc : 0 ≤ Kc) (hα : 0 ≤ α)
    (hpair : ∀ u ∈ Icc s t, ∀ v ∈ Icc s' t', ∫ z, G1 u z * G2 v z ∂μ ≤ Kc * (d + |u - v|) ^ (-α)) :
    ∫ z, (∫ u in s..t, G1 u z) * (∫ v in s'..t', G2 v z) ∂μ ≤
      ∫ p : ℝ × ℝ, Kc * (d + |p.1 - p.2|) ^ (-α)
        ∂((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s' t'))) := by
  have e1 : ∀ z, ∫ u in s..t, G1 u z = ∫ u in s..t, G1 (max s (min t u)) z :=
    fun z => (sdt_clamp_integral G1 hst z).symm
  have e2 : ∀ z, ∫ v in s'..t', G2 v z = ∫ v in s'..t', G2 (max s' (min t' v)) z :=
    fun z => (sdt_clamp_integral G2 hst' z).symm
  simp only [e1, e2]
  refine sdt_timeFub (F1 := fun u z => G1 (max s (min t u)) z)
    (F2 := fun v z => G2 (max s' (min t' v)) z) hG1 hG2 (fun u z => hB1 _ z)
    (fun v z => hB2 _ z) hst hst' hd hKc hα ?_
  intro u hu v hv
  have cu : max s (min t u) = u := by rw [min_eq_right hu.2, max_eq_right hu.1]
  have cv : max s' (min t' v) = v := by rw [min_eq_right hv.2, max_eq_right hv.1]
  simp only [cu, cv]
  exact hpair u hu v hv

theorem sdt_time2 (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
      (∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
          ≤ C' * (t - s) * (1 + Real.log (1 / d))) ∧
      (∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
          ≤ C' * (t - s) ^ 2 / d) := by
  obtain ⟨Cp, hCp0, hCp⟩ := sdt_pair 2 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C
  refine ⟨2 * Cp, by linarith, ?_⟩
  intro d T χ g Φ hD s t hs hst htT z
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hT1 := sdt_T_le_one hD
  have ht1 : t ≤ 1 := htT.trans hT1
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) :=
    hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hG := sdt_clamp_cont hD.frame 2 hd z hs hst htT
  have hpairK : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      ∫ w, sdyE 2 d (sdyX Φ u z w) * sdyE 2 d (sdyX Φ v z w) ∂(vlasovMeasure g 0)
        ≤ Cp * (d + |u - v|) ^ (-(1:ℝ)) := by
    intro u hu v hv
    have h := (hCp d T χ g Φ hD u ⟨hs.trans hu.1, hu.2.trans htT⟩ v
      ⟨hs.trans hv.1, hv.2.trans htT⟩ z).2
    have e : -((2:ℝ) + 2 - 3) = -(1:ℝ) := by norm_num
    rw [e, abs_sub_comm] at h
    exact h
  have hpairK0 : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      ∫ w, sdyE 2 d (sdyX Φ u z w) * sdyE 2 d (sdyX Φ v z w) ∂(vlasovMeasure g 0)
        ≤ (Cp / d) * (d + |u - v|) ^ (-(0:ℝ)) := by
    intro u hu v hv
    have h := hpairK u hu v hv
    have hinv : (d + |u - v|) ^ (-(1:ℝ)) ≤ d ^ (-(1:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hd (by linarith [abs_nonneg (u - v)]) (by norm_num)
    rw [neg_zero, Real.rpow_zero, mul_one]
    calc _ ≤ Cp * (d + |u - v|) ^ (-(1:ℝ)) := h
      _ ≤ Cp * d ^ (-(1:ℝ)) := mul_le_mul_of_nonneg_left hinv hCp0
      _ = Cp / d := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hgen := sdt_timeGen (μ := vlasovMeasure g 0) (fun u w => sdyE 2 d (sdyX Φ u z w))
    (fun u w => sdyE 2 d (sdyX Φ u z w)) hst hst hG hG (B1 := d ^ (-(2:ℝ)))
    (B2 := d ^ (-(2:ℝ))) (fun u w => sdt_E_abs (by norm_num) hd _)
    (fun u w => sdt_E_abs (by norm_num) hd _) hd hCp0 (by norm_num) hpairK
  have hgen0 := sdt_timeGen (μ := vlasovMeasure g 0) (fun u w => sdyE 2 d (sdyX Φ u z w))
    (fun u w => sdyE 2 d (sdyX Φ u z w)) hst hst hG hG (B1 := d ^ (-(2:ℝ)))
    (B2 := d ^ (-(2:ℝ))) (fun u w => sdt_E_abs (by norm_num) hd _)
    (fun u w => sdt_E_abs (by norm_num) hd _) hd (div_nonneg hCp0 hd.le) (le_refl (0:ℝ)) hpairK0
  constructor
  · have key : ∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
        ≤ ∫ p : ℝ × ℝ, Cp * (d + |p.1 - p.2|) ^ (-(1:ℝ))
          ∂((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) := by
      simpa only [sq] using hgen
    have kp := sdt_kprod (c := Cp) (α := 1) hd hCp0 (by norm_num) (a1 := s) (b1 := t)
      (a2 := s) (b2 := t) hs ht1 hst hs ht1 hst
    have hI := sdt_kint_one hd hd1
    have hl : Real.log 2 - Real.log d ≤ 1 + Real.log (1 / d) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_two_lt_d9]
    have hts : 0 ≤ t - s := by linarith
    calc _ ≤ ∫ p : ℝ × ℝ, Cp * (d + |p.1 - p.2|) ^ (-(1:ℝ))
          ∂((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) := key
      _ ≤ (t - s) * (2 * Cp * ∫ w in (0:ℝ)..1, (d + w) ^ (-(1:ℝ))) := kp
      _ ≤ (t - s) * (2 * Cp * (1 + Real.log (1 / d))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hI.trans hl) (by linarith)) hts
      _ = 2 * Cp * (t - s) * (1 + Real.log (1 / d)) := by ring
  · have hc : ∫ p : ℝ × ℝ, (Cp / d) * (d + |p.1 - p.2|) ^ (-(0:ℝ))
        ∂((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) =
          (t - s) * (t - s) * (Cp / d) := by
      simp only [neg_zero, Real.rpow_zero, mul_one]
      exact sdt_prod_const hst hst
    have key0 : ∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
        ≤ (t - s) * (t - s) * (Cp / d) := by
      rw [← hc]
      simpa only [sq] using hgen0
    calc _ ≤ (t - s) * (t - s) * (Cp / d) := key0
      _ = Cp * (t - s) ^ 2 / d := by ring
      _ ≤ 2 * Cp * (t - s) ^ 2 / d := by
          apply div_le_div_of_nonneg_right _ hd.le
          nlinarith [sq_nonneg (t - s), mul_nonneg hCp0 (sq_nonneg (t - s))]

/-- Pointwise `E_3(x) E_3(y) ≤ q² E_{5/2}(x) E_{5/2}(y)`, `q = d^{-1/2}`. -/
lemma sdt_E3_prod_le {d : ℝ} (hd : 0 < d) (x y : Pos) :
    sdyE 3 d x * sdyE 3 d y ≤
      (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * (sdyE (5/2) d x * sdyE (5/2) d y) := by
  have hq : 0 ≤ d ^ (-(1/2:ℝ)) := Real.rpow_nonneg hd.le _
  have hx := sdt_E3_le hd x
  have hy := sdt_E3_le hd y
  have ny := (sdt_sdyE_le 3 (by norm_num) hd y).1
  have nx5 := (sdt_sdyE_le (5/2) (by norm_num) hd x).1
  calc sdyE 3 d x * sdyE 3 d y
      ≤ (d ^ (-(1/2:ℝ)) * sdyE (5/2) d x) * (d ^ (-(1/2:ℝ)) * sdyE (5/2) d y) :=
        mul_le_mul hx hy ny (mul_nonneg hq nx5)
    _ = _ := by ring

/-- Pointwise `(d E_3(x)) E_2(y) ≤ (d q) (E_{5/2}(x) E_2(y))`. -/
lemma sdt_mixed_le {d : ℝ} (hd : 0 < d) (x y : Pos) :
    d * sdyE 3 d x * sdyE 2 d y ≤
      (d * d ^ (-(1/2:ℝ))) * (sdyE (5/2) d x * sdyE 2 d y) := by
  have hx := sdt_E3_le hd x
  have ny := (sdt_sdyE_le 2 (by norm_num) hd y).1
  calc d * sdyE 3 d x * sdyE 2 d y
      ≤ (d * (d ^ (-(1/2:ℝ)) * sdyE (5/2) d x)) * sdyE 2 d y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hd.le) ny
    _ = _ := by ring

/-- Pointwise `(d E_3(x)) (d E_3(y)) ≤ (dq)² E_{5/2}(x) E_{5/2}(y)`. -/
lemma sdt_time33_le {d : ℝ} (hd : 0 < d) (x y : Pos) :
    (d * sdyE 3 d x) * (d * sdyE 3 d y) ≤
      (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * (sdyE (5/2) d x * sdyE (5/2) d y) := by
  have hq : 0 ≤ d ^ (-(1/2:ℝ)) := Real.rpow_nonneg hd.le _
  have hx := sdt_E3_le hd x
  have hy := sdt_E3_le hd y
  have ny := (sdt_sdyE_le 3 (by norm_num) hd y).1
  have nx5 := (sdt_sdyE_le (5/2) (by norm_num) hd x).1
  have hd3 : 0 ≤ d * sdyE 3 d y := mul_nonneg hd.le ny
  calc (d * sdyE 3 d x) * (d * sdyE 3 d y)
      ≤ (d * (d ^ (-(1/2:ℝ)) * sdyE (5/2) d x)) * (d * (d ^ (-(1/2:ℝ)) * sdyE (5/2) d y)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx hd.le) (mul_le_mul_of_nonneg_left hy hd.le)
          hd3 (mul_nonneg hd.le (mul_nonneg hq nx5))
    _ = _ := by ring

/-- Integrated comparison: `f ≤ c g` pointwise with `g` integrable gives `∫ f ≤ c ∫ g`. -/
lemma sdt_int_le_const_mul {μ : Measure Phase} {f g : Phase → ℝ} {c : ℝ}
    (hf0 : ∀ w, 0 ≤ f w) (hg : Integrable g μ) (h : ∀ w, f w ≤ c * g w) :
    ∫ w, f w ∂μ ≤ c * ∫ w, g w ∂μ := by
  calc ∫ w, f w ∂μ ≤ ∫ w, c * g w ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ hf0) (hg.const_mul c) (ae_of_all _ h)
    _ = c * ∫ w, g w ∂μ := integral_const_mul c g

theorem sdt_time3 (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
      (∫ z', (∫ u in s..t, sdyE 3 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
          ≤ C' * (t - s) / d ^ 2) ∧
      (∫ z', (∫ u in s..t, sdyE 3 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
          ≤ C' * (t - s) ^ 2 / d ^ 3) := by
  obtain ⟨Cp, hCp0, hCp⟩ := sdt_pair (5/2) (5/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C
  refine ⟨2 * Cp, by linarith, ?_⟩
  intro d T χ g Φ hD s t hs hst htT z
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hT1 := sdt_T_le_one hD
  have ht1 : t ≤ 1 := htT.trans hT1
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hG := sdt_clamp_cont hD.frame 3 hd z hs hst htT
  have hq0 : 0 ≤ d ^ (-(1/2:ℝ)) := Real.rpow_nonneg hd.le _
  have hqq : d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ)) = d⁻¹ := sdt_q_sq hd
  have hexp : -((5/2:ℝ) + 5/2 - 3) = -(2:ℝ) := by norm_num
  have hts : 0 ≤ t - s := by linarith
  have hpairK : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      ∫ w, sdyE 3 d (sdyX Φ u z w) * sdyE 3 d (sdyX Φ v z w) ∂(vlasovMeasure g 0)
        ≤ (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp * (d + |u - v|) ^ (-(2:ℝ)) := by
    intro u hu v hv
    have h := hCp d T χ g Φ hD u ⟨hs.trans hu.1, hu.2.trans htT⟩ v
      ⟨hs.trans hv.1, hv.2.trans htT⟩ z
    have hle := sdt_int_le_const_mul (μ := vlasovMeasure g 0)
      (f := fun w => sdyE 3 d (sdyX Φ u z w) * sdyE 3 d (sdyX Φ v z w))
      (g := fun w => sdyE (5/2) d (sdyX Φ u z w) * sdyE (5/2) d (sdyX Φ v z w))
      (c := d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ)))
      (fun w => mul_nonneg (sdt_sdyE_le 3 (by norm_num) hd _).1
        (sdt_sdyE_le 3 (by norm_num) hd _).1) h.1
      (fun w => sdt_E3_prod_le hd _ _)
    have h2 := h.2
    rw [hexp, abs_sub_comm] at h2
    calc _ ≤ _ := hle
      _ ≤ (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * (Cp * (d + |u - v|) ^ (-(2:ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hq0 hq0)
      _ = _ := by ring
  have hB : ∀ u z', |sdyE 3 d (sdyX Φ u z z')| ≤ d ^ (-(3:ℝ)) := fun u z' =>
    sdt_E_abs (by norm_num) hd _
  constructor
  · have hgen := sdt_timeGen (μ := vlasovMeasure g 0) (fun u w => sdyE 3 d (sdyX Φ u z w))
      (fun u w => sdyE 3 d (sdyX Φ u z w)) hst hst hG hG hB hB hd
      (by positivity : (0:ℝ) ≤ (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp) (by norm_num) hpairK
    have kp := sdt_kprod (c := (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp) (α := 2) hd
      (by positivity) (by norm_num) (a1 := s) (b1 := t) (a2 := s) (b2 := t) hs ht1 hst hs ht1 hst
    have hI := sdt_kint_two hd
    have key : ∫ z', (∫ u in s..t, sdyE 3 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
        ≤ ∫ p : ℝ × ℝ, (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp * (d + |p.1 - p.2|) ^ (-(2:ℝ))
          ∂((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) := by
      simpa only [sq] using hgen
    calc _ ≤ _ := key
      _ ≤ (t - s) * (2 * ((d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp) * (1 / d)) :=
          kp.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hI (by positivity)) hts)
      _ = 2 * Cp * (t - s) / d ^ 2 := by
          rw [hqq]
          field_simp
  · have hkp : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
        ∫ w, sdyE 3 d (sdyX Φ u z w) * sdyE 3 d (sdyX Φ v z w) ∂(vlasovMeasure g 0)
          ≤ ((d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp * d ^ (-(2:ℝ))) * (d + |u - v|) ^ (-(0:ℝ)) := by
      intro u hu v hv
      have h := hpairK u hu v hv
      have hinv : (d + |u - v|) ^ (-(2:ℝ)) ≤ d ^ (-(2:ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hd (by linarith [abs_nonneg (u - v)]) (by norm_num)
      rw [neg_zero, Real.rpow_zero, mul_one]
      calc _ ≤ (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp * (d + |u - v|) ^ (-(2:ℝ)) := h
        _ ≤ (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp * d ^ (-(2:ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
    have hgen0 := sdt_timeGen (μ := vlasovMeasure g 0) (fun u w => sdyE 3 d (sdyX Φ u z w))
      (fun u w => sdyE 3 d (sdyX Φ u z w)) hst hst hG hG hB hB hd
      (by positivity : (0:ℝ) ≤ (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp * d ^ (-(2:ℝ)))
      (le_refl (0:ℝ)) hkp
    have hdp : d ^ (-(2:ℝ)) = (d ^ 2)⁻¹ := by
      rw [show (-(2:ℝ)) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hd.le, Real.rpow_natCast]
    have hc : ∫ p : ℝ × ℝ, ((d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp * d ^ (-(2:ℝ)))
          * (d + |p.1 - p.2|) ^ (-(0:ℝ))
        ∂((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) =
          (t - s) * (t - s) * ((d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp * d ^ (-(2:ℝ))) := by
      simp only [neg_zero, Real.rpow_zero, mul_one]
      exact sdt_prod_const hst hst
    have key0 : ∫ z', (∫ u in s..t, sdyE 3 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
        ≤ (t - s) * (t - s) * ((d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * Cp * d ^ (-(2:ℝ))) := by
      rw [← hc]
      simpa only [sq] using hgen0
    calc _ ≤ _ := key0
      _ = Cp * (t - s) ^ 2 / d ^ 3 := by
          rw [hqq, hdp]
          field_simp
      _ ≤ 2 * Cp * (t - s) ^ 2 / d ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg (t - s), mul_nonneg hCp0 (sq_nonneg (t - s))]

theorem sdt_time_mixed (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ s t s' t' : ℝ, 0 ≤ s → s ≤ t → t ≤ T → 0 ≤ s' → s' ≤ t' → t' ≤ T → ∀ z : Phase,
      ∫ z', (∫ u in s..t, d * sdyE 3 d (sdyX Φ u z z')) *
          (∫ v in s'..t', sdyE 2 d (sdyX Φ v z z')) ∂(vlasovMeasure g 0) ≤ C' * (t - s) := by
  obtain ⟨Cp, hCp0, hCp⟩ := sdt_pair (5/2) 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C
  refine ⟨4 * Cp, by linarith, ?_⟩
  intro d T χ g Φ hD s t s' t' hs hst htT hs' hst' ht'T z
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hT1 := sdt_T_le_one hD
  have ht1 : t ≤ 1 := htT.trans hT1
  have ht1' : t' ≤ 1 := ht'T.trans hT1
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hG1 : Continuous (fun q : ℝ × Phase => d * sdyE 3 d (sdyX Φ (max s (min t q.1)) z q.2)) :=
    (sdt_clamp_cont hD.frame 3 hd z hs hst htT).const_mul d
  have hG2 := sdt_clamp_cont hD.frame 2 hd z hs' hst' ht'T
  have hq0 : 0 ≤ d ^ (-(1/2:ℝ)) := Real.rpow_nonneg hd.le _
  have hqq : d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ)) = d⁻¹ := sdt_q_sq hd
  have hexp : -((5/2:ℝ) + 2 - 3) = -(3/2:ℝ) := by norm_num
  have hts : 0 ≤ t - s := by linarith
  have hpairK : ∀ u ∈ Icc s t, ∀ v ∈ Icc s' t',
      ∫ w, d * sdyE 3 d (sdyX Φ u z w) * sdyE 2 d (sdyX Φ v z w) ∂(vlasovMeasure g 0)
        ≤ (d * d ^ (-(1/2:ℝ)) * Cp) * (d + |u - v|) ^ (-(3/2:ℝ)) := by
    intro u hu v hv
    have h := hCp d T χ g Φ hD u ⟨hs.trans hu.1, hu.2.trans htT⟩ v
      ⟨hs'.trans hv.1, hv.2.trans ht'T⟩ z
    have hle := sdt_int_le_const_mul (μ := vlasovMeasure g 0)
      (f := fun w => d * sdyE 3 d (sdyX Φ u z w) * sdyE 2 d (sdyX Φ v z w))
      (g := fun w => sdyE (5/2) d (sdyX Φ u z w) * sdyE 2 d (sdyX Φ v z w))
      (c := d * d ^ (-(1/2:ℝ)))
      (fun w => mul_nonneg (mul_nonneg hd.le (sdt_sdyE_le 3 (by norm_num) hd _).1)
        (sdt_sdyE_le 2 (by norm_num) hd _).1) h.1
      (fun w => sdt_mixed_le hd _ _)
    have h2 := h.2
    rw [hexp, abs_sub_comm] at h2
    calc _ ≤ _ := hle
      _ ≤ (d * d ^ (-(1/2:ℝ))) * (Cp * (d + |u - v|) ^ (-(3/2:ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hd.le hq0)
      _ = _ := by ring
  have hB1 : ∀ u z', |d * sdyE 3 d (sdyX Φ u z z')| ≤ d * d ^ (-(3:ℝ)) := fun u z' => by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (sdt_E_abs (by norm_num) hd _) hd.le
  have hB2 : ∀ u z', |sdyE 2 d (sdyX Φ u z z')| ≤ d ^ (-(2:ℝ)) := fun u z' =>
    sdt_E_abs (by norm_num) hd _
  have hgen := sdt_timeGen (μ := vlasovMeasure g 0)
    (fun u w => d * sdyE 3 d (sdyX Φ u z w)) (fun u w => sdyE 2 d (sdyX Φ u z w))
    hst hst' hG1 hG2 hB1 hB2 hd
    (by positivity : (0:ℝ) ≤ d * d ^ (-(1/2:ℝ)) * Cp) (by norm_num) hpairK
  have kp := sdt_kprod (c := d * d ^ (-(1/2:ℝ)) * Cp) (α := 3/2) hd
    (by positivity) (by norm_num) (a1 := s) (b1 := t) (a2 := s') (b2 := t') hs ht1 hst hs' ht1' hst'
  have hI := sdt_kint_three hd
  calc _ ≤ _ := hgen
    _ ≤ (t - s) * (2 * (d * d ^ (-(1/2:ℝ)) * Cp) * (2 * d ^ (-(1/2:ℝ)))) :=
        kp.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hI (by positivity)) hts)
    _ = 4 * Cp * (t - s) * (d * (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ)))) := by ring
    _ = 4 * Cp * (t - s) := by
        rw [hqq, mul_inv_cancel₀ hd.ne']
        ring

theorem sdt_time33 (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
      ∫ z', (∫ u in s..t, d * sdyE 3 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0) ≤ C' * (t - s) := by
  obtain ⟨Cp, hCp0, hCp⟩ := sdt_pair (5/2) (5/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C
  refine ⟨2 * Cp, by linarith, ?_⟩
  intro d T χ g Φ hD s t hs hst htT z
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hT1 := sdt_T_le_one hD
  have ht1 : t ≤ 1 := htT.trans hT1
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hG1 : Continuous (fun q : ℝ × Phase => d * sdyE 3 d (sdyX Φ (max s (min t q.1)) z q.2)) :=
    (sdt_clamp_cont hD.frame 3 hd z hs hst htT).const_mul d
  have hq0 : 0 ≤ d ^ (-(1/2:ℝ)) := Real.rpow_nonneg hd.le _
  have hqq : d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ)) = d⁻¹ := sdt_q_sq hd
  have hexp : -((5/2:ℝ) + 5/2 - 3) = -(2:ℝ) := by norm_num
  have hts : 0 ≤ t - s := by linarith
  have hpairK : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t,
      ∫ w, d * sdyE 3 d (sdyX Φ u z w) * (d * sdyE 3 d (sdyX Φ v z w)) ∂(vlasovMeasure g 0)
        ≤ ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) * (d + |u - v|) ^ (-(2:ℝ)) := by
    intro u hu v hv
    have h := hCp d T χ g Φ hD u ⟨hs.trans hu.1, hu.2.trans htT⟩ v
      ⟨hs.trans hv.1, hv.2.trans htT⟩ z
    have hle := sdt_int_le_const_mul (μ := vlasovMeasure g 0)
      (f := fun w => d * sdyE 3 d (sdyX Φ u z w) * (d * sdyE 3 d (sdyX Φ v z w)))
      (g := fun w => sdyE (5/2) d (sdyX Φ u z w) * sdyE (5/2) d (sdyX Φ v z w))
      (c := (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))))
      (fun w => mul_nonneg
        (mul_nonneg hd.le (sdt_sdyE_le 3 (by norm_num) hd _).1)
        (mul_nonneg hd.le (sdt_sdyE_le 3 (by norm_num) hd _).1)) h.1
      (fun w => sdt_time33_le hd _ _)
    have h2 := h.2
    rw [hexp, abs_sub_comm] at h2
    calc _ ≤ _ := hle
      _ ≤ ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ)))) * (Cp * (d + |u - v|) ^ (-(2:ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hd.le hq0) (mul_nonneg hd.le hq0))
      _ = _ := by ring
  have hB : ∀ u z', |d * sdyE 3 d (sdyX Φ u z z')| ≤ d * d ^ (-(3:ℝ)) := fun u z' => by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (sdt_E_abs (by norm_num) hd _) hd.le
  have hgen := sdt_timeGen (μ := vlasovMeasure g 0)
    (fun u w => d * sdyE 3 d (sdyX Φ u z w)) (fun u w => d * sdyE 3 d (sdyX Φ u z w))
    hst hst hG1 hG1 hB hB hd
    (by positivity : (0:ℝ) ≤ (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) (by norm_num) hpairK
  have kp := sdt_kprod (c := (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) (α := 2) hd
    (by positivity) (by norm_num) (a1 := s) (b1 := t) (a2 := s) (b2 := t) hs ht1 hst hs ht1 hst
  have hI := sdt_kint_two hd
  have hK : (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * (1 / d) = 1 := by
    rw [show (d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * (1 / d)
        = (d * d) * (d ^ (-(1/2:ℝ)) * d ^ (-(1/2:ℝ))) * (1 / d) by ring, hqq]
    field_simp
  have key : ∫ z', (∫ u in s..t, d * sdyE 3 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
      ≤ ∫ p : ℝ × ℝ, ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) * (d + |p.1 - p.2|) ^ (-(2:ℝ))
        ∂((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) := by
    simpa only [sq] using hgen
  calc _ ≤ _ := key
    _ ≤ (t - s) * (2 * ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) * (1 / d)) :=
        kp.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hI (by positivity)) hts)
    _ = 2 * Cp * (t - s) := by
        have : (t - s) * (2 * ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * Cp) * (1 / d))
            = (t - s) * (2 * Cp) * ((d * d ^ (-(1/2:ℝ))) * (d * d ^ (-(1/2:ℝ))) * (1 / d)) := by ring
        rw [this, hK]
        ring

end RieszChaos.ProofsB
