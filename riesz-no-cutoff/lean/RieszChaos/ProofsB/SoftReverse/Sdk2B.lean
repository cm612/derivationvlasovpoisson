module

public import RieszChaos.ProofsB.SoftReverse.Sdk2Ana
public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.ProofsB.SoftReverse.SdkRow3

/-! # The time integral of the symmetrised kernel `sdyB` (prefix `sdk_`, helpers `sdk2_`)

`|∫_s^t b_u(z,z') du| ≤ C'/d` and `≤ C' |t-s|/d²`, with `C'` depending only on `C`.
Proof: at the closest approach `p` of the relative position on `[s,t]` either `δ ≤ 2‖X_p‖`
(then the integrand is bounded by `C·2/d` pointwise and `|t-s| ≤ 1`), or the relative velocity
dominates and `‖X_u‖ ≥ (3/8) δ |u-p|` by Taylor, which gives a tail integral `≤ 2/(bd)`. -/

@[expose] public section

open MeasureTheory Set
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- Continuity of the time integrand `min(1, dist) E₂` on `[0,T]`. -/
lemma sdk2_cont_tail {b d p : ℝ} (hb : 0 ≤ b) (hd : 0 < d) :
    Continuous (fun u : ℝ => 1 / (b * |u - p| + d) ^ 2) := by
  have hpos : ∀ u : ℝ, 0 < b * |u - p| + d := fun u => by
    have := mul_nonneg hb (abs_nonneg (u - p)); linarith
  exact Continuous.div continuous_const (by fun_prop) (fun u => pow_ne_zero 2 (hpos u).ne')

/-- Interval integrability of the time integrand `min(1, dist) E₂`. -/
lemma sdk2_int {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s t : ℝ} (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T)
    (hst : s ≤ t) (z z' : Phase) :
    IntervalIntegrable (fun u => min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z'))
      volume s t := by
  have h0 : (0:ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hsub : Icc s t ⊆ softTimeInterval T := Icc_subset_Icc hs.1 ht.2
  have hcontΦ : ∀ w : Phase, ContinuousOn (fun u => Φ u 0 w) (softTimeInterval T) :=
    fun w => hD.frame.sun_continuousOn_time h0 w
  have hX : ContinuousOn (fun u => sdyX Φ u z z') (softTimeInterval T) :=
    (continuous_fst.comp_continuousOn (hcontΦ z)).sub (continuous_fst.comp_continuousOn (hcontΦ z'))
  have hE : ContinuousOn (fun u => sdyE 2 d (sdyX Φ u z z')) (softTimeInterval T) :=
    (sdk_E_continuous 2 hD.d_pos).comp_continuousOn hX
  have hm : ContinuousOn (fun u => min 1 (dist (Φ u 0 z) (Φ u 0 z'))) (softTimeInterval T) :=
    (continuous_const.min continuous_id).comp_continuousOn
      (continuous_dist.comp_continuousOn ((hcontΦ z).prodMk (hcontΦ z')))
  have hG := hm.mul hE
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hst]
  exact hG.mono hsub

/-- Closest-approach bound: the time integral of `min(1,dist) E₂` over `[s,t]` is `≤ 22 C/d`. -/
lemma sdk2_key {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s t : ℝ} (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T)
    (hst : s ≤ t) (z z' : Phase) :
    ∫ u in s..t, min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z') ≤ 22 * C / d := by
  have hd := hD.d_pos
  have hC1 := hD.C_one
  have hT4 := hD.T_small
  have hT0 := hD.T_pos
  have hTle : T ≤ 1 := by nlinarith
  have h0 : (0:ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT0.le⟩
  have hsub : Icc s t ⊆ softTimeInterval T := Icc_subset_Icc hs.1 ht.2
  have hcontΦ : ∀ w : Phase, ContinuousOn (fun u => Φ u 0 w) (softTimeInterval T) :=
    fun w => hD.frame.sun_continuousOn_time h0 w
  have hX : ContinuousOn (fun u => sdyX Φ u z z') (softTimeInterval T) :=
    (continuous_fst.comp_continuousOn (hcontΦ z)).sub (continuous_fst.comp_continuousOn (hcontΦ z'))
  have hXc : ContinuousOn (fun u => ‖sdyX Φ u z z'‖) (Icc s t) := hX.norm.mono hsub
  obtain ⟨p, hp, hpmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst) hXc
  have hp' : p ∈ softTimeInterval T := hsub hp
  have hmin : ∀ u ∈ Icc s t, ‖sdyX Φ p z z'‖ ≤ ‖sdyX Φ u z z'‖ := fun u hu =>
    isMinOn_iff.mp hpmin u hu
  have e1 : ∀ u ∈ softTimeInterval T, Φ u 0 z = Φ u p (Φ p 0 z) := fun u hu =>
    (hD.frame.composition u hu p hp' 0 h0 z).symm
  have e2 : ∀ u ∈ softTimeInterval T, Φ u 0 z' = Φ u p (Φ p 0 z') := fun u hu =>
    (hD.frame.composition u hu p hp' 0 h0 z').symm
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = dist (Φ p 0 z) (Φ p 0 z') := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖sdyX Φ p z z'‖ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ‖velocity (Φ p 0 z) - velocity (Φ p 0 z')‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact dist_nonneg
  have hdist : δ = max a v := by
    rw [hδ, ha, hv, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    rfl
  have hM0 : 0 ≤ min 1 (C * δ) := le_min zero_le_one (mul_nonneg (by linarith) hδ0)
  have hMle : ∀ u ∈ Icc s t, min 1 (dist (Φ u 0 z) (Φ u 0 z')) ≤ min 1 (C * δ) := by
    intro u hu
    apply min_le_min_left
    have hu' := hsub hu
    rw [e1 u hu', e2 u hu', hδ]
    exact hD.flow_lip u hu' p hp' _ _
  have hE2nn : ∀ u, 0 ≤ sdyE 2 d (sdyX Φ u z z') := fun u => sdk_E_nonneg hd _
  have hmaxpos : ∀ x : Pos, 0 < max ‖x‖ d := fun x => lt_of_lt_of_le hd (le_max_right _ _)
  have hint := sdk2_int hD hs ht hst z z'
  rcases le_or_gt δ (2 * a) with hcase | hcase
  · -- case 1: `δ ≤ 2 ‖X_p‖`
    have hE2p : ∀ u ∈ Icc s t, sdyE 2 d (sdyX Φ u z z') ≤ sdyE 2 d (sdyX Φ p z z') := by
      intro u hu
      rw [sdk2_E2_eq _ hd, sdk2_E2_eq _ hd]
      exact one_div_le_one_div_of_le (pow_pos (hmaxpos _) 2)
        (pow_le_pow_left₀ (hmaxpos _).le (max_le_max (hmin u hu) le_rfl) 2)
    have hpt : ∀ u ∈ Icc s t, min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z') ≤
        min 1 (C * δ) * sdyE 2 d (sdyX Φ p z z') := fun u hu =>
      (mul_le_mul (hMle u hu) (hE2p u hu) (hE2nn u) hM0)
    have hconst : IntervalIntegrable (fun _ : ℝ => min 1 (C * δ) * sdyE 2 d (sdyX Φ p z z'))
        volume s t := intervalIntegrable_const
    have hI1 := intervalIntegral.integral_mono_on hst hint hconst (fun u hu => hpt u hu)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI1
    have hEp0 : 0 ≤ sdyE 2 d (sdyX Φ p z z') := hE2nn p
    have hMc : min 1 (C * δ) ≤ C * min 1 δ := sdk2_min_mul C δ hC1 hδ0
    have hH : min 1 δ * sdyE 2 d (sdyX Φ p z z') ≤ 2 / d := by
      rw [sdk2_E2_eq _ hd, ← ha]
      exact sdk2_H1 δ a d hd ha0 hδ0 hcase
    have hbd : min 1 (C * δ) * sdyE 2 d (sdyX Φ p z z') ≤ 2 * C / d := by
      calc min 1 (C * δ) * sdyE 2 d (sdyX Φ p z z')
          ≤ (C * min 1 δ) * sdyE 2 d (sdyX Φ p z z') :=
            mul_le_mul_of_nonneg_right hMc hEp0
        _ = C * (min 1 δ * sdyE 2 d (sdyX Φ p z z')) := by ring
        _ ≤ C * (2 / d) := mul_le_mul_of_nonneg_left hH (by linarith)
        _ = 2 * C / d := by ring
    have hX0 : 0 ≤ min 1 (C * δ) * sdyE 2 d (sdyX Φ p z z') := mul_nonneg hM0 hEp0
    have hts : t - s ≤ 1 := by linarith [hs.1, ht.2]
    have h22 : 2 * C / d ≤ 22 * C / d := div_le_div_of_nonneg_right (by linarith) hd.le
    calc ∫ u in s..t, min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z')
        ≤ (t - s) * (min 1 (C * δ) * sdyE 2 d (sdyX Φ p z z')) := hI1
      _ ≤ 1 * (min 1 (C * δ) * sdyE 2 d (sdyX Φ p z z')) :=
          mul_le_mul_of_nonneg_right hts hX0
      _ ≤ 2 * C / d := by linarith
      _ ≤ 22 * C / d := h22
  · -- case 2: `2 ‖X_p‖ < δ`, so the relative velocity at `p` has norm `δ`
    have hδpos : 0 < δ := by linarith
    have hvδ : v = δ := by
      have h1 : v ≤ δ := by rw [hdist]; exact le_max_right _ _
      have h2 : δ ≤ v := by
        by_contra hlt
        push_neg at hlt
        have := max_lt (show a < δ by linarith) hlt
        linarith [hdist]
      linarith
    -- the Taylor expansion of the relative position from the time `p`
    have hlow : ∀ u ∈ Icc s t, 3 / 8 * δ * |u - p| ≤ ‖sdyX Φ u z z'‖ := by
      intro u hu
      have hu' := hsub hu
      have hT := hD.taylor u hu' p hp' (Φ p 0 z) (Φ p 0 z')
      rw [← e1 u hu', ← e2 u hu', ← hδ] at hT
      have hT' : ‖sdyX Φ u z z' - sdyX Φ p z z' - (u - p) • (velocity (Φ p 0 z) - velocity (Φ p 0 z'))‖
          ≤ C * |u - p| ^ 2 * δ := hT
      have hτ : |u - p| ≤ T := abs_sub_le_iff.2 ⟨by linarith [hu'.2, hp'.1], by linarith [hp'.2, hu'.1]⟩
      have hCτ : C * |u - p| ≤ 1 / 4 := by
        calc C * |u - p| ≤ C * T := mul_le_mul_of_nonneg_left hτ (by linarith)
          _ ≤ 1 / 4 := by linarith
      have hsmall : C * |u - p| ^ 2 * δ ≤ 1 / 4 * (|u - p| * δ) := by
        have h4 : C * |u - p| ^ 2 * δ = (C * |u - p|) * (|u - p| * δ) := by ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right hCτ (mul_nonneg (abs_nonneg _) hδ0)
      have hnv : ‖(u - p) • (velocity (Φ p 0 z) - velocity (Φ p 0 z'))‖ = |u - p| * δ := by
        rw [norm_smul, Real.norm_eq_abs, ← hvδ, hv]
      have htri : ‖(u - p) • (velocity (Φ p 0 z) - velocity (Φ p 0 z'))‖ ≤
          ‖sdyX Φ u z z'‖ + ‖sdyX Φ p z z'‖ +
            ‖sdyX Φ u z z' - sdyX Φ p z z' - (u - p) • (velocity (Φ p 0 z) - velocity (Φ p 0 z'))‖ := by
        have heq : (u - p) • (velocity (Φ p 0 z) - velocity (Φ p 0 z')) =
            (sdyX Φ u z z' - sdyX Φ p z z') -
              (sdyX Φ u z z' - sdyX Φ p z z' - (u - p) • (velocity (Φ p 0 z) - velocity (Φ p 0 z'))) := by
          abel
        have h1 : ‖(u - p) • (velocity (Φ p 0 z) - velocity (Φ p 0 z'))‖ =
            ‖(sdyX Φ u z z' - sdyX Φ p z z') -
              (sdyX Φ u z z' - sdyX Φ p z z' - (u - p) • (velocity (Φ p 0 z) - velocity (Φ p 0 z')))‖ :=
          congrArg (fun x => ‖x‖) heq
        have h2 := norm_sub_le (sdyX Φ u z z' - sdyX Φ p z z')
          (sdyX Φ u z z' - sdyX Φ p z z' - (u - p) • (velocity (Φ p 0 z) - velocity (Φ p 0 z')))
        have h3 := norm_sub_le (sdyX Φ u z z') (sdyX Φ p z z')
        linarith
      have hamin : ‖sdyX Φ p z z'‖ ≤ ‖sdyX Φ u z z'‖ := hmin u hu
      rw [hnv] at htri
      rw [← ha] at htri
      linarith
    -- the tail estimate
    have hb : 0 < 3 / 8 * δ := by positivity
    have hE2u : ∀ u ∈ Icc s t, sdyE 2 d (sdyX Φ u z z') ≤ 4 * (1 / (3 / 8 * δ * |u - p| + d) ^ 2) := by
      intro u hu
      rw [sdk2_E2_eq _ hd]
      have hQ : 0 < 3 / 8 * δ * |u - p| + d := by
        have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3 / 8) hδ0) (abs_nonneg (u - p))
        linarith
      have hmax : (3 / 8 * δ * |u - p| + d) / 2 ≤ max ‖sdyX Φ u z z'‖ d := by
        linarith [hlow u hu, le_max_left ‖sdyX Φ u z z'‖ d, le_max_right ‖sdyX Φ u z z'‖ d]
      have hpos2 : 0 < (3 / 8 * δ * |u - p| + d) / 2 := by linarith
      calc 1 / (max ‖sdyX Φ u z z'‖ d) ^ 2 ≤ 1 / ((3 / 8 * δ * |u - p| + d) / 2) ^ 2 :=
            one_div_le_one_div_of_le (pow_pos hpos2 2) (pow_le_pow_left₀ hpos2.le hmax 2)
        _ = 4 * (1 / (3 / 8 * δ * |u - p| + d) ^ 2) := by field_simp; norm_num
    have hpt : ∀ u ∈ Icc s t, min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z') ≤
        min 1 (C * δ) * (4 * (1 / (3 / 8 * δ * |u - p| + d) ^ 2)) := fun u hu =>
      mul_le_mul (hMle u hu) (hE2u u hu) (hE2nn u) hM0
    have hsp : s ≤ p := hp.1
    have hpt' : p ≤ t := hp.2
    have hcont : Continuous (fun u : ℝ => min 1 (C * δ) * (4 * (1 / (3 / 8 * δ * |u - p| + d) ^ 2))) :=
      continuous_const.mul (continuous_const.mul (sdk2_cont_tail hb.le hd))
    have hI2 := intervalIntegral.integral_mono_on hst hint
      (hcont.intervalIntegrable _ _) (fun u hu => hpt u hu)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI2
    have htail := sdk2_tail hb hd hsp hpt'
    have hM1 : min 1 (C * δ) ≤ C * δ := min_le_right _ _
    have hfin : min 1 (C * δ) * (4 * (2 / (3 / 8 * δ * d))) ≤ 22 * C / d := by
      calc min 1 (C * δ) * (4 * (2 / (3 / 8 * δ * d)))
          ≤ (C * δ) * (4 * (2 / (3 / 8 * δ * d))) :=
            mul_le_mul_of_nonneg_right hM1 (by positivity)
        _ = 64 / 3 * C / d := by
            field_simp
            ring
        _ ≤ 22 * C / d := div_le_div_of_nonneg_right (by linarith) hd.le
    have hstep : min 1 (C * δ) * (4 * ∫ u in s..t, 1 / (3 / 8 * δ * |u - p| + d) ^ 2) ≤
        min 1 (C * δ) * (4 * (2 / (3 / 8 * δ * d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by norm_num)) hM0
    linarith

/-- The main estimate for `s ≤ t`: `|∫_s^t sdyB| ≤ 23 C K/d` and `≤ (2K/d²)|t-s|`. -/
lemma sdk2_B_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s t : ℝ} (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T)
    (hst : s ≤ t) {K : ℝ} (hK : 0 ≤ K)
    (hBK : ∀ u ∈ softTimeInterval T, ∀ z z' : Phase, |sdyB χ d g Φ u z z'| ≤
      K * (min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z') + 1)) (z z' : Phase) :
    |∫ u in s..t, sdyB χ d g Φ u z z'| ≤ 23 * C * K / d ∧
      |∫ u in s..t, sdyB χ d g Φ u z z'| ≤ K * (2 * (1 / d ^ 2)) * |t - s| := by
  have hd := hD.d_pos
  have hC1 := hD.C_one
  have hT0 := hD.T_pos
  have hT4 := hD.T_small
  have hTle : T ≤ 1 := by nlinarith
  have hsub : Icc s t ⊆ softTimeInterval T := Icc_subset_Icc hs.1 ht.2
  have hIoc : ∀ u ∈ Ioc s t, u ∈ softTimeInterval T := fun u hu => hsub ⟨hu.1.le, hu.2⟩
  have hint := sdk2_int hD hs ht hst z z'
  have hone : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume s t := intervalIntegrable_const
  have hKint' : IntervalIntegrable (fun u => K * (min 1 (dist (Φ u 0 z) (Φ u 0 z')) *
      sdyE 2 d (sdyX Φ u z z') + 1)) volume s t := by
    have : IntervalIntegrable (fun u => min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z') + 1)
        volume s t := hint.add hone
    exact this.const_mul K
  have hKey := sdk2_key hD hs ht hst z z'
  constructor
  · have hbd := intervalIntegral.norm_integral_le_of_norm_le (f := fun u => sdyB χ d g Φ u z z') hst
      (ae_of_all _ (fun u hu => by
        have := hBK u (hIoc u hu) z z'
        simpa [Real.norm_eq_abs] using this))
      hKint'
    rw [Real.norm_eq_abs] at hbd
    have hsplit : ∫ u in s..t, K * (min 1 (dist (Φ u 0 z) (Φ u 0 z')) *
        sdyE 2 d (sdyX Φ u z z') + 1) =
        K * (∫ u in s..t, min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z')) +
          K * (t - s) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint hone,
        intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_add]
    have hCd : t - s ≤ C / d := by
      have h1 : t - s ≤ 1 := by linarith [hs.1, ht.2]
      have h2 : 1 ≤ C / d := (one_le_div hd).2 (by linarith [hD.d_le])
      linarith
    have h23 : 23 * C * K / d = K * (22 * C / d) + K * (C / d) := by ring
    have hA := mul_le_mul_of_nonneg_left hKey hK
    have hB' := mul_le_mul_of_nonneg_left hCd hK
    linarith [hbd, hsplit, hA, hB', h23]
  · have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (C := K * (2 * (1 / d ^ 2))) (f := fun u => sdyB χ d g Φ u z z') (by
        intro u hu
        rw [Set.uIoc_of_le hst] at hu
        have hu' := hIoc u hu
        rw [Real.norm_eq_abs]
        refine (hBK u hu' z z').trans ?_
        have hE := sdk_E_le hd (sdyX Φ u z z')
        have hmin1 : min 1 (dist (Φ u 0 z) (Φ u 0 z')) ≤ 1 := min_le_left _ _
        have hE0 : 0 ≤ sdyE 2 d (sdyX Φ u z z') := sdk_E_nonneg hd _
        have hm0 : 0 ≤ min 1 (dist (Φ u 0 z) (Φ u 0 z')) := le_min zero_le_one dist_nonneg
        have hmE : min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z') ≤ 1 / d ^ 2 := by
          calc min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z')
              ≤ 1 * sdyE 2 d (sdyX Φ u z z') := mul_le_mul_of_nonneg_right hmin1 hE0
            _ ≤ 1 / d ^ 2 := by linarith
        have h1d : 1 ≤ 1 / d ^ 2 := (one_le_div (pow_pos hd 2)).2 (by nlinarith [hD.d_le])
        have : K * (min 1 (dist (Φ u 0 z) (Φ u 0 z')) * sdyE 2 d (sdyX Φ u z z') + 1) ≤
            K * (2 * (1 / d ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hK
        exact this)
    rw [Real.norm_eq_abs] at hbd
    exact hbd

end RieszChaos.ProofsB
