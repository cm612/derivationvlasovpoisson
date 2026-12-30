module

public import RieszChaos.ProofsB.SoftReverse.Sds1T
public import RieszChaos.ProofsB.SoftReverse.Sds1Ana
public import RieszChaos.ProofsB.SoftReverse.Sds1Bd

/-! # Sup-in-time L² bound for `sdeErr` (prefix `sds1_`, step F5)

Main assembly of the dyadic argument. The two analytic inputs that are not proved in this file
are explicit hypotheses:
* `hInc`: the L² increment bound for `sdeErr (P s t') - sdeErr (P s t)` (sdg item 5);
* `hDt`: continuity in the time variable of the derivatives `sdeD1 (P s t) a b`.
Everything else (continuity, measurability, boundedness, the dyadic summation and the
constant bookkeeping) is proved. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- Sup-in-time L² bound for `sdeErr`, conditional on `hInc` and `hDt` (F5). -/
theorem sds1_sup_L2_of_inc
    (hInc : ∀ C C₁ : ℝ, ∃ G : ℝ, 0 ≤ G ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (hD : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s t t' : ℝ, s ∈ softTimeInterval T → s ≤ t → t ≤ t' → t' ∈ softTimeInterval T →
      ∫⁻ ξ : Config N,
          ENNReal.ofReal ((sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t') ξ
            - sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) ξ) ^ 2)
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
        ≤ ENNReal.ofReal ((G * (1 + Real.log (1 / d)) ^ 3
            * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ)))
            * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ (3 / 2 : ℝ))) ^ 2))
    (hDt : ∀ (C C₁ d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (hD : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
      ∀ s ∈ softTimeInterval T, ∀ a b : Phase,
        ContinuousOn (fun t => sdeD1 (O.P s t) a b) (Icc s T)) :
    ∀ C C₁ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (hD : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s : ℝ, s ∈ softTimeInterval T →
      ∫⁻ ξ : Config N,
          (sSup (Set.range fun t : Set.Icc s T =>
            ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t.1) ξ|)) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
        ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4
            * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(3 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(3 : ℝ)))) ^ 2) := by
  intro C C₁
  obtain ⟨G, hG0, hGb⟩ := hInc C C₁
  obtain ⟨C0, hC0, hC0b⟩ := sqrt_mul_one_add_abs_log_le (T := 1) one_pos
  refine ⟨10 * G * (C0 + 1), mul_nonneg (mul_nonneg (by norm_num) hG0) (by linarith), ?_⟩
  intro d T χ g Φ hD O N hN s hs
  have hd : 0 < d := hD.d_pos
  have hd1 : d ≤ 1 := hD.d_le
  have hT1 : T ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hD.C_one hD.T_pos.le
    have h2 := hD.T_small
    linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsT : s ≤ T := hs.2
  have hs0 : 0 ≤ s := hs.1
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  obtain ⟨B, hB⟩ := sds1_W_bdd hD hs
  obtain ⟨B0, hB0, hWB⟩ : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ a b : Phase, |sdyW χ d g Φ s a b| ≤ B0 :=
    ⟨max B 0, le_max_right _ _, fun a b => (hB a b).trans (le_max_left _ _)⟩
  obtain ⟨Cp, hCp0, hPb⟩ : ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ t ∈ softTimeInterval T, ∀ a b : Phase, |O.P s t a b| ≤ Cp :=
    ⟨max (C₁ / d) 0, le_max_right _ _,
      fun t ht a b => (O.P_sup s hs t ht a b).trans (le_max_left _ _)⟩
  have hWc : Continuous (fun p : Phase × Phase => sdyW χ d g Φ s p.1 p.2) := sds1_W_cont hD hs
  -- continuity in time on `[s, T]`
  have hcont : ∀ ξ : Config N, ContinuousOn
      (fun t => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) ξ) (Icc s T) :=
    fun ξ => (sds1_sdeErr_contOn_t (N := N) (T := T) (s := s) (B := B0) (Cp := Cp)
      (χ := χ) (d := d) (g := g) (Φ := Φ) (μ := vlasovMeasure g 0)
      (W := sdyW χ d g Φ) (P := O.P) hs hB0 hCp0 hWc hWB O.P_cont hPb
      (hDt C C₁ d T χ g Φ hD O s hs) ξ)
  -- the value at `t = s` vanishes
  have hzero : ∀ ξ : Config N,
      sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s s) ξ = 0 := by
    intro ξ
    have hz : O.P s s = fun _ _ => (0 : ℝ) :=
      funext fun a => funext fun b => O.P_diag s hs a b
    rw [hz]
    exact sds1_sdeErr_zero ξ
  -- measurability in the configuration
  have hmeas : ∀ t ∈ Icc s T, AEMeasurable
      (fun ξ : Config N => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) ξ)
      (Measure.pi fun _ : Fin N => vlasovMeasure g 0) := by
    intro t ht
    have ht' : t ∈ softTimeInterval T := ⟨hs0.trans ht.1, ht.2⟩
    rcases hs.2.eq_or_lt with hsT' | hslt
    · have htT : t = s := le_antisymm (by linarith [ht.2]) ht.1
      have hz : O.P s t = fun _ _ => (0 : ℝ) := by
        rw [htT]
        exact funext fun a => funext fun b => O.P_diag s hs a b
      have hf : (fun ξ : Config N =>
          sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) ξ) = fun _ => 0 := by
        funext ξ
        rw [hz]
        exact sds1_sdeErr_zero ξ
      rw [hf]
      exact aemeasurable_const
    · exact (sds1_sdeErr_cont_xi (N := N) (C := C) (d := d) (T := T) (χ := χ) (g := g)
        (Φ := Φ) (μ := vlasovMeasure g 0) (W := sdyW χ d g Φ) (B := B0) (Q := O.P s t)
        hD ⟨hs0, hslt⟩ hWc hWB (O.P_C1 s hs t ht') (fun a b => O.P_sup s hs t ht' a b)).aemeasurable
  -- constants
  have hℓ0 : 0 ≤ 1 + Real.log (1 / d) := by
    linarith [Real.log_nonneg (one_le_one_div hd hd1)]
  have hM0 : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2)
      + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ)) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hN0 _) (Real.rpow_nonneg hd.le _))
      (mul_nonneg (inv_nonneg.2 hN0) (Real.rpow_nonneg hd.le _))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = G * (1 + Real.log (1 / d)) ^ 3
      * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ))) / d :=
    ⟨_, rfl⟩
  obtain ⟨D, hD'⟩ : ∃ D : ℝ, D = 10 * ((C0 + 1) * (1 + Real.log (1 / d))) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact div_nonneg (mul_nonneg (mul_nonneg hG0 (pow_nonneg hℓ0 3)) hM0) hd.le
  -- increments
  have hinc : ∀ t t' : ℝ, s ≤ t → t ≤ t' → t' ≤ T →
      ∫⁻ ξ : Config N,
          ENNReal.ofReal ((sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t') ξ
            - sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) ξ) ^ 2)
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
        ≤ ENNReal.ofReal ((A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2) := by
    intro t t' hst htt' ht'T
    have hb := hGb d T χ g Φ hD O N hN s t t' hs hst htt'
      ⟨hs0.trans (hst.trans htt'), ht'T⟩
    have hmin : G * (1 + Real.log (1 / d)) ^ 3
        * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(2 : ℝ)))
        * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ (3 / 2 : ℝ))
        = A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d) := by
      rw [hA, sds1_min_id hd]
      ring
    rw [hmin] at hb
    exact hb
  -- dyadic summation
  have hDsum : ∀ K : ℕ, (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k)
      * min (Real.sqrt (dyadLen (T - s) k)) (dyadLen (T - s) k / Real.sqrt d)) ≤ D := by
    intro K
    have hL0 : 0 ≤ T - s := by linarith
    have hL1 : T - s ≤ 1 := by linarith
    have hlog := sds1_log_bound hC0 hd hd1 hL0 hL1 (hC0b (T - s) hL0 hL1)
    rw [hD']
    refine (dyadic_weighted_sum_le_nonneg hL0 hd K).trans ?_
    have h10 := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 10 by norm_num)
    calc 10 * Real.sqrt (T - s) * (1 + |Real.log ((T - s) / d)|)
        = 10 * (Real.sqrt (T - s) * (1 + |Real.log ((T - s) / d)|)) := by ring
      _ ≤ 10 * ((C0 + 1) * (1 + Real.log (1 / d))) := h10
  have hmain := dyadic_terminalSup_l2_le_clamped (μ := Measure.pi fun _ : Fin N => vlasovMeasure g 0)
    (E := fun ξ t => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) ξ)
    hsT hd hA0 hzero hcont hmeas hinc hDsum
  have hAD : A * D = 10 * G * (C0 + 1) * (1 + Real.log (1 / d)) ^ 4
      * ((N : ℝ) ^ (-(1 : ℝ) / 2) * d ^ (-(3 : ℝ) / 2) + (N : ℝ)⁻¹ * d ^ (-(3 : ℝ))) := by
    rw [hA, hD', ← sds1_Mn_div hN0 hd]
    ring
  rw [hAD] at hmain
  exact hmain

end RieszChaos.ProofsB
