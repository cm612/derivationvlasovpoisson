module
public import RieszChaos.ProofsB.S3.MixGoodFieldLip

public import RieszChaos.ProofsB.S2.S2CapMCore

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- Deterministic `eq:caps`, `M^l` bound:
`∫_0^h M^l_{ik} du ≲ l^{-2+d}`, uniformly in the initial marks and in the
starting time `s`. -/
theorem mix_caps_M
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hflat : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ s ∈ profileTimeInterval T,
      ∀ (hs : s + signH row N ∈ profileTimeInterval T),
      ∀ zi zk : Phase,
        ∫ u in (0 : ℝ)..(signH row N),
            predictionM row N lval
              (position (Φ (s + u) s zi) - position (Φ (s + u) s zk))
              (velocity (Φ (s + u) s zi) - velocity (Φ (s + u) s zk))
          ∂(volume : Measure ℝ)
          ≤ C * lval ^ (-2 + (row.d : ℝ)) := by
  obtain ⟨L, hL0, hL⟩ := mix_s2_field_lipschitz hα hflat hframe
  refine ⟨100000, by norm_num, ?_⟩
  filter_upwards [s2_eventually_small_h hrow hL0, eventually_ge_atTop 2] with N hsmall hN
  obtain ⟨hLh, hLh2⟩ := hsmall
  intro lval hlval s hs hs' zi zk
  have hN1 : 1 ≤ N := by omega
  have hdrow := s2_row_d_nonneg_and_lt_half hrow
  have hd0 : 0 ≤ (row.d : ℝ) := hdrow.1
  have hd5 : (row.d : ℝ) < 1 / 2 := hdrow.2
  have hhpos : 0 < signH row N := s2_signH_pos row hN1
  have hh : 0 ≤ signH row N := hhpos.le
  have hh1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hhp : 0 < signH row N := hhpos
  let Y : ℝ → Pos := fun u => s2RelPos Φ s zi zk u
  let W : ℝ → Pos := fun u => s2RelVel Φ s zi zk u
  let Afun : ℝ → Pos := fun u =>
    rieszField α f (s + u) (position (Φ (s + u) s zi)) -
      rieszField α f (s + u) (position (Φ (s + u) s zk))
  have hder := s2_rel_hasDerivWithin (f := f) hframe hh hs hs' zi zk
  have hX : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      HasDerivWithinAt Y (W u) (Set.Icc 0 (signH row N)) u := hder.1
  have hV : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      HasDerivWithinAt W (Afun u) (Set.Icc 0 (signH row N)) u := hder.2
  have hA : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖Afun u‖ ≤ L * ‖Y u‖ := by
    intro u hu
    have hsu : s + u ∈ profileTimeInterval T := by
      constructor
      · linarith [hs.1, hu.1]
      · linarith [hs'.2, hu.2]
    have hx := hL (s + u) hsu (position (Φ (s + u) s zi))
      (position (Φ (s + u) s zk))
    simpa [Afun, Y, s2RelPos] using hx
  have hYcont : ContinuousOn Y (Set.Icc (0 : ℝ) (signH row N)) :=
    fun u hu => (hX u hu).continuousWithinAt
  have hWcont : ContinuousOn W (Set.Icc (0 : ℝ) (signH row N)) :=
    fun u hu => (hV u hu).continuousWithinAt
  -- convert the interval integral to a set integral over `[0,h]`
  have hIcc_fin : (volume : Measure ℝ) (Set.Icc (0 : ℝ) (signH row N)) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hpred_cont : ContinuousOn
      (fun u : ℝ => predictionM row N lval (Y u) (W u))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    have hBcont : Continuous (fun W' : Pos => predictionRadius row N lval W') :=
      (contDiff_predictionRadius row N lval hθ0).continuous
    have hBc : ContinuousOn (fun u => predictionRadius row N lval (W u))
        (Set.Icc (0 : ℝ) (signH row N)) := hBcont.comp_continuousOn hWcont
    have hYc : ContinuousOn (fun u => ‖Y u‖) (Set.Icc (0 : ℝ) (signH row N)) :=
      hYcont.norm
    have hbase : ContinuousOn (fun u => predictionRadius row N lval (W u) + ‖Y u‖)
        (Set.Icc (0 : ℝ) (signH row N)) := hBc.add hYc
    have hrpow : ContinuousOn
        (fun u => (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-3 + (row.d : ℝ)))
        (Set.Icc (0 : ℝ) (signH row N)) := by
      refine ContinuousOn.rpow_const hbase ?_
      intro u hu
      left
      have h1 : lval ≤ predictionRadius row N lval (W u) :=
        s2_predictionRadius_ge_lval hrow hlpos (W u) hθ0 hθ1
      have h2 : 0 ≤ ‖Y u‖ := norm_nonneg _
      linarith
    exact continuousOn_const.add hrpow
  have hpred_bound : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖predictionM row N lval (Y u) (W u)‖ ≤ 1 + lval ^ (-3 + (row.d : ℝ)) := by
    intro u hu
    have hnonneg : 0 ≤ predictionM row N lval (Y u) (W u) := by
      unfold predictionM
      have h1 : lval ≤ predictionRadius row N lval (W u) :=
        s2_predictionRadius_ge_lval hrow hlpos (W u) hθ0 hθ1
      have h2 : 0 ≤ ‖Y u‖ := norm_nonneg _
      have hpos : 0 < predictionRadius row N lval (W u) + ‖Y u‖ := by linarith
      exact add_nonneg zero_le_one (Real.rpow_nonneg hpos.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    unfold predictionM
    have hbase : lval ≤ predictionRadius row N lval (W u) + ‖Y u‖ := by
      have h1 := s2_predictionRadius_ge_lval hrow hlpos (W u) hθ0 hθ1
      have h2 : 0 ≤ ‖Y u‖ := norm_nonneg _
      linarith
    have hle : (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-3 + (row.d : ℝ))
        ≤ lval ^ (-3 + (row.d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlpos hbase
        (by linarith : -3 + (row.d : ℝ) ≤ 0)
    linarith
  have hf_int : IntegrableOn (fun u : ℝ => predictionM row N lval (Y u) (W u))
      (Set.Icc (0 : ℝ) (signH row N)) (volume : Measure ℝ) := by
    refine MeasureTheory.IntegrableOn.of_bound hIcc_fin
      (hpred_cont.aestronglyMeasurable measurableSet_Icc)
      (1 + lval ^ (-3 + (row.d : ℝ))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hpred_bound u hu
  rw [intervalIntegral.integral_of_le hh]
  rw [← integral_Icc_eq_integral_Ioc]
  change (∫ u in Set.Icc (0 : ℝ) (signH row N), predictionM row N lval (Y u) (W u)
      ∂(volume : Measure ℝ)) ≤ _
  by_cases hcase : ∃ u0 ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖Y u0‖ ≤ ‖W u0‖ ∧ predictionTheta row N lval ≤ ‖W u0‖
  · -- first case: comparable velocity throughout
    obtain ⟨u0, hu0, halign, hUθ⟩ := hcase
    have hspeed_bounds := s2_case1_speed_bounds
      (X := Y) (V := W) (A := Afun) (h := signH row N) (L := L)
      hhpos hh1 hL0 hLh hLh2 hX hV hA hu0 halign
    have hspeed := hspeed_bounds.1
    have hWle := hspeed_bounds.2.1
    have hYle := hspeed_bounds.2.2
    set U : ℝ := ‖W u0‖ with hUdef
    have hUpos : 0 < U := lt_of_lt_of_le hθ0 hUθ
    set B0 : ℝ := predictionRadius row N lval (W u0) with hB0def
    have hB0pos : 0 < B0 := s2_predictionRadius_pos row hN1 hlpos (W u0)
    set Bmin : ℝ := B0 / 16 with hBmindef
    have hBminpos : 0 < Bmin := by positivity
    let e0 : ℝ := -3 + (row.d : ℝ)
    have he0neg : e0 < 0 := by dsimp only [e0]; linarith
    have he0lt : e0 < -1 := by dsimp only [e0]; linarith
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        predictionM row N lval (Y u) (W u) ≤
          1 + (Bmin + ‖Y u‖) ^ e0 := by
      intro u hu
      have hBcomp : predictionRadius row N lval (W u0) / 16 ≤
          predictionRadius row N lval (W u) := by
        have hUnorm : ‖W u0‖ = U := rfl
        have hWnorm : ‖W u‖ = ‖W u‖ := rfl
        have hr1 : U / 2 ≤ ‖W u‖ := by
          have := hspeed u hu; linarith
        exact s2_radius_comparable hrow hN1 hlpos hlh hUnorm hWnorm hUθ
          hr1 (hWle u hu)
      have hBge : Bmin ≤ predictionRadius row N lval (W u) := by
        dsimp only [Bmin, B0]; exact hBcomp
      have hbase_pos : 0 < Bmin + ‖Y u‖ := by
        have : 0 ≤ ‖Y u‖ := norm_nonneg _; linarith
      have hbase_le : Bmin + ‖Y u‖ ≤
          predictionRadius row N lval (W u) + ‖Y u‖ := by linarith
      have hkern : (predictionRadius row N lval (W u) + ‖Y u‖) ^ e0 ≤
          (Bmin + ‖Y u‖) ^ e0 :=
        Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le he0neg.le
      change 1 + (predictionRadius row N lval (W u) + ‖Y u‖) ^ e0 ≤
        1 + (Bmin + ‖Y u‖) ^ e0
      linarith
    let major : ℝ → ℝ := fun u => 1 + (Bmin + ‖Y u‖) ^ e0
    have hmajor_cont : ContinuousOn major (Set.Icc (0 : ℝ) (signH row N)) := by
      have hYc : ContinuousOn (fun u => ‖Y u‖) (Set.Icc (0 : ℝ) (signH row N)) :=
        hYcont.norm
      have hbase : ContinuousOn (fun u => Bmin + ‖Y u‖) (Set.Icc (0 : ℝ) (signH row N)) :=
        continuousOn_const.add hYc
      have hrpow : ContinuousOn (fun u => (Bmin + ‖Y u‖) ^ e0)
          (Set.Icc (0 : ℝ) (signH row N)) := by
        refine ContinuousOn.rpow_const hbase ?_
        intro u hu; left
        have : 0 ≤ ‖Y u‖ := norm_nonneg _
        linarith
      exact continuousOn_const.add hrpow
    have hmajor_bound : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        ‖major u‖ ≤ 1 + Bmin ^ e0 := by
      intro u hu
      have hnonneg : 0 ≤ major u := by
        dsimp only [major]
        have hpos : 0 < Bmin + ‖Y u‖ := by
          have : 0 ≤ ‖Y u‖ := norm_nonneg _; linarith
        exact add_nonneg zero_le_one (Real.rpow_nonneg hpos.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      dsimp only [major]
      have hbase : Bmin ≤ Bmin + ‖Y u‖ := by
        have : 0 ≤ ‖Y u‖ := norm_nonneg _; linarith
      have hle : (Bmin + ‖Y u‖) ^ e0 ≤ Bmin ^ e0 :=
        Real.rpow_le_rpow_of_nonpos hBminpos hbase he0neg.le
      linarith
    have hmajor_int : IntegrableOn major (Set.Icc (0 : ℝ) (signH row N))
        (volume : Measure ℝ) := by
      refine MeasureTheory.IntegrableOn.of_bound hIcc_fin
        (hmajor_cont.aestronglyMeasurable measurableSet_Icc) (1 + Bmin ^ e0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hmajor_bound u hu
    have hmono : (∫ u in Set.Icc (0 : ℝ) (signH row N),
          predictionM row N lval (Y u) (W u) ∂(volume : Measure ℝ))
        ≤ ∫ u in Set.Icc (0 : ℝ) (signH row N), major u ∂(volume : Measure ℝ) :=
      setIntegral_mono_on hf_int hmajor_int measurableSet_Icc hpoint
    -- compute the majorant integral
    have hkern_int : IntegrableOn (fun u => (Bmin + ‖Y u‖) ^ e0)
        (Set.Icc (0 : ℝ) (signH row N)) (volume : Measure ℝ) := by
      have hcont : ContinuousOn (fun u => (Bmin + ‖Y u‖) ^ e0)
          (Set.Icc (0 : ℝ) (signH row N)) := by
        refine ContinuousOn.rpow_const ?_ ?_
        · exact continuousOn_const.add hYcont.norm
        · intro u hu; left
          have : 0 ≤ ‖Y u‖ := norm_nonneg _; linarith
      refine MeasureTheory.IntegrableOn.of_bound hIcc_fin
        (hcont.aestronglyMeasurable measurableSet_Icc) (Bmin ^ e0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hbase : Bmin ≤ Bmin + ‖Y u‖ := by
        have : 0 ≤ ‖Y u‖ := norm_nonneg _; linarith
      have hpos : 0 ≤ (Bmin + ‖Y u‖) ^ e0 :=
        Real.rpow_nonneg (by positivity) e0
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      exact Real.rpow_le_rpow_of_nonpos hBminpos hbase he0neg.le
    have hmajor_eq : (∫ u in Set.Icc (0 : ℝ) (signH row N), major u ∂(volume : Measure ℝ))
        = (volume : Measure ℝ).real (Set.Icc (0 : ℝ) (signH row N))
          + ∫ u in Set.Icc (0 : ℝ) (signH row N), (Bmin + ‖Y u‖) ^ e0
              ∂(volume : Measure ℝ) := by
      have hone_int : IntegrableOn (fun _ : ℝ => (1 : ℝ))
          (Set.Icc (0 : ℝ) (signH row N)) (volume : Measure ℝ) :=
        integrableOn_const
      have hsum := integral_add hone_int hkern_int
      simpa [major, Pi.add_apply] using hsum
    have hvol_Icc : (volume : Measure ℝ).real (Set.Icc (0 : ℝ) (signH row N))
        = signH row N := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hlayer := s2_integral_power_add_le (E := Pos) (X := Y) (V := W) (A := Afun)
      (h := signH row N) (L := L) (U := U) (B := Bmin) (e := e0)
      hhpos hh1 hL0 hLh hLh2 hUpos hBminpos he0lt hX hV hA hspeed
    have harith := s2_case1_M_arith hrow hN hlval (Uvec := W u0) (U := U) rfl hUθ
    have hUvec : (W u0 : Pos) = W u0 := rfl
    -- assemble
    calc (∫ u in Set.Icc (0 : ℝ) (signH row N),
          predictionM row N lval (Y u) (W u) ∂(volume : Measure ℝ))
        ≤ ∫ u in Set.Icc (0 : ℝ) (signH row N), major u ∂(volume : Measure ℝ) := hmono
      _ = signH row N + ∫ u in Set.Icc (0 : ℝ) (signH row N),
            (Bmin + ‖Y u‖) ^ e0 ∂(volume : Measure ℝ) := by
          rw [hmajor_eq, hvol_Icc]
      _ ≤ signH row N +
            9 * Bmin ^ (e0 + 1) / (-e0 - 1) / min 1 (U / 2) := by
          linarith [hlayer]
      _ = signH row N +
            9 * (predictionRadius row N lval (W u0) / 16) ^ (-2 + (row.d : ℝ)) /
              (2 - (row.d : ℝ)) / min 1 (U / 2) := by
          dsimp only [Bmin, B0, e0, U]
          ring_nf
      _ ≤ 100000 * lval ^ (-2 + (row.d : ℝ)) := harith
  · -- otherwise case: uniform kernel bound
    have hnot : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        ¬ (‖Y u‖ ≤ ‖W u‖ ∧ predictionTheta row N lval ≤ ‖W u‖) := by
      intro u hu hcon
      exact hcase ⟨u, hu, hcon⟩
    have he0neg : (-3 + (row.d : ℝ)) < 0 := by linarith
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        predictionM row N lval (Y u) (W u) ≤
          1 + (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ)) := by
      intro u hu
      have hkern_bound : (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-3 + (row.d : ℝ))
          ≤ (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ)) := by
        by_cases hYleθ : ‖Y u‖ ≤ predictionTheta row N lval
        · have hWlt : ‖W u‖ < predictionTheta row N lval := by
            by_contra hWge
            push Not at hWge
            exact hnot u hu ⟨hYleθ.trans hWge, hWge⟩
          have hρle : predictionRho row N lval (W u) ≤
              2 * predictionTheta row N lval := by
            have hsq : predictionRho row N lval (W u) ^ 2 ≤
                (2 * predictionTheta row N lval) ^ 2 := by
              rw [s2_predictionRho_sq]
              have hsqW : ‖W u‖ ^ 2 ≤ predictionTheta row N lval ^ 2 := by
                simpa using pow_le_pow_left₀ (norm_nonneg (W u)) hWlt.le 2
              have hden : (1 : ℝ) ≤ 1 + ‖W u‖ ^ 2 := by nlinarith [sq_nonneg ‖W u‖]
              calc (predictionTheta row N lval ^ 2 + ‖W u‖ ^ 2) / (1 + ‖W u‖ ^ 2)
                  ≤ predictionTheta row N lval ^ 2 + ‖W u‖ ^ 2 := by
                    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ‖W u‖ ^ 2)]
                    nlinarith [sq_nonneg ‖W u‖, sq_nonneg (predictionTheta row N lval)]
                _ ≤ 4 * predictionTheta row N lval ^ 2 := by nlinarith
                _ = (2 * predictionTheta row N lval) ^ 2 := by ring
            exact (sq_le_sq₀ (le_of_lt (predictionRho_pos row N lval (W u) hθ0))
              (by positivity)).mp hsq
          have hρpos : 0 < predictionRho row N lval (W u) :=
            predictionRho_pos row N lval (W u) hθ0
          have hp0 : 0 < predictionP row := s2_predictionP_pos hrow
          have hBge1 : lval * (2 * predictionTheta row N lval) ^ (-predictionP row) ≤
              predictionRadius row N lval (W u) := by
            change lval * (2 * predictionTheta row N lval) ^ (-predictionP row) ≤
              lval * predictionRho row N lval (W u) ^ (-predictionP row)
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hρpos hρle
                (by linarith : -predictionP row ≤ 0)) hlpos.le
          have hl_theta : lval * predictionTheta row N lval ^ (-predictionP row) =
              signH row N * predictionTheta row N lval := by
            calc lval * predictionTheta row N lval ^ (-predictionP row)
                = (signH row N * predictionTheta row N lval ^ (1 + predictionP row)) *
                    predictionTheta row N lval ^ (-predictionP row) := by
                    rw [← s2_lval_eq_h_theta_one_add_p hrow hN1 hlpos hlh]
              _ = signH row N * (predictionTheta row N lval ^ (1 + predictionP row) *
                    predictionTheta row N lval ^ (-predictionP row)) := by ring
              _ = signH row N * predictionTheta row N lval := by
                    rw [← Real.rpow_add hθ0]
                    have hzero : (1 + predictionP row) + -predictionP row = 1 := by ring
                    rw [hzero, Real.rpow_one]
          have h2pow : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-predictionP row) := by
            have hp2 : predictionP row ≤ 2 := s2_predictionP_le_two hrow
            have hexp : (-2 : ℝ) ≤ -predictionP row := by linarith
            have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
            have hval : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num [Real.rpow_natCast]
            rwa [hval] at h
          have hBge' : signH row N * predictionTheta row N lval / 4 ≤
              predictionRadius row N lval (W u) := by
            have hpow2 : (2 * predictionTheta row N lval) ^ (-predictionP row) =
                (2 : ℝ) ^ (-predictionP row) *
                  predictionTheta row N lval ^ (-predictionP row) := by
              rw [Real.mul_rpow (by norm_num) hθ0.le]
            have hmul : signH row N * predictionTheta row N lval / 4 =
                (1 / 4 : ℝ) * (lval * predictionTheta row N lval ^ (-predictionP row)) := by
              rw [hl_theta]; ring
            rw [hmul]
            calc (1 / 4 : ℝ) * (lval * predictionTheta row N lval ^ (-predictionP row))
                ≤ (2 : ℝ) ^ (-predictionP row) *
                    (lval * predictionTheta row N lval ^ (-predictionP row)) := by
                    exact mul_le_mul_of_nonneg_right h2pow
                      (mul_nonneg hlpos.le (Real.rpow_nonneg hθ0.le _))
              _ = lval * ((2 : ℝ) ^ (-predictionP row) *
                    predictionTheta row N lval ^ (-predictionP row)) := by ring
              _ ≤ predictionRadius row N lval (W u) := by
                    rw [← hpow2]
                    exact hBge1
          have hbase_le : signH row N * predictionTheta row N lval / 4 ≤
              predictionRadius row N lval (W u) + ‖Y u‖ := by
            have h1 : signH row N * predictionTheta row N lval / 4 ≤
                predictionRadius row N lval (W u) := hBge'
            have h2 : 0 ≤ ‖Y u‖ := norm_nonneg _
            linarith
          have hbase_pos : 0 < signH row N * predictionTheta row N lval / 4 := by positivity
          exact Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le he0neg.le
        · push Not at hYleθ
          have hYpos : 0 < ‖Y u‖ := lt_trans hθ0 hYleθ
          have hk1 : (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-3 + (row.d : ℝ))
              ≤ ‖Y u‖ ^ (-3 + (row.d : ℝ)) := by
            have h1 : ‖Y u‖ ≤ predictionRadius row N lval (W u) + ‖Y u‖ := by
              have : 0 ≤ predictionRadius row N lval (W u) :=
                (s2_predictionRadius_pos row hN1 hlpos (W u)).le
              linarith
            exact Real.rpow_le_rpow_of_nonpos hYpos h1 he0neg.le
          have hk2 : ‖Y u‖ ^ (-3 + (row.d : ℝ)) ≤
              predictionTheta row N lval ^ (-3 + (row.d : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hθ0 hYleθ.le he0neg.le
          have hk3 : predictionTheta row N lval ^ (-3 + (row.d : ℝ)) ≤
              (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ)) := by
            have hpos : 0 < signH row N * predictionTheta row N lval / 4 := by positivity
            have hle : signH row N * predictionTheta row N lval / 4 ≤
                predictionTheta row N lval := by
              have h1 : signH row N * predictionTheta row N lval / 4 ≤
                  1 * predictionTheta row N lval / 4 := by
                gcongr
              linarith
            exact Real.rpow_le_rpow_of_nonpos hpos hle he0neg.le
          exact hk1.trans (hk2.trans hk3)
      change 1 + (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-3 + (row.d : ℝ)) ≤ _
      linarith
    have hconst_int : IntegrableOn
        (fun _ : ℝ => 1 + (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ)))
        (Set.Icc (0 : ℝ) (signH row N)) (volume : Measure ℝ) := integrableOn_const
    have hmono : (∫ u in Set.Icc (0 : ℝ) (signH row N),
          predictionM row N lval (Y u) (W u) ∂(volume : Measure ℝ))
        ≤ ∫ u in Set.Icc (0 : ℝ) (signH row N),
            1 + (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ))
              ∂(volume : Measure ℝ) :=
      setIntegral_mono_on hf_int hconst_int measurableSet_Icc hpoint
    have hconst_eval : (∫ u in Set.Icc (0 : ℝ) (signH row N),
            1 + (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ))
              ∂(volume : Measure ℝ))
        = signH row N *
            (1 + (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ))) := by
      rw [setIntegral_const, smul_eq_mul]
      congr 1
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have harith := s2_case_other_M_arith hrow hN hlval
    calc (∫ u in Set.Icc (0 : ℝ) (signH row N),
          predictionM row N lval (Y u) (W u) ∂(volume : Measure ℝ))
        ≤ ∫ u in Set.Icc (0 : ℝ) (signH row N),
            1 + (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ))
              ∂(volume : Measure ℝ) := hmono
      _ = signH row N *
            (1 + (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ))) :=
          hconst_eval
      _ ≤ 100 * lval ^ (-2 + (row.d : ℝ)) := harith
      _ ≤ 100000 * lval ^ (-2 + (row.d : ℝ)) := by
          have hnonneg : 0 ≤ lval ^ (-2 + (row.d : ℝ)) :=
            Real.rpow_nonneg hlpos.le _
          nlinarith

end RieszChaos.ProofsB
