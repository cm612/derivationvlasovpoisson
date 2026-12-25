module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelShellClosure
public import RieszChaos.ProofsB.S2.S2StatementsProved
public import RieszChaos.ProofsB.S3.GoodBounds
public import RieszChaos.ProofsB.S9.MicJExpect

@[expose] public section
/-!
# Uniform versions of the two proved S9 `eq:J` expectation estimates

The integrated S9 theorems fix `z` (and `ζ`) before the eventual-in-`N`
quantifier. Their proofs use bounds that are uniform in `z, ζ`, so the
constant can be moved inside as well. These uniform statements match the
`∀ z`/`∀ ζ` placement required by `S9JInput`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform-in-`z` form of the first `eq:J` expectation estimate. -/
theorem predictionJExpectation_le_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {C : ℝ} (hC : 0 ≤ C) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
        predictionJExpectation f C row N lval flow.Φ s z ≤
          K * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ) := by
  intro η hη
  obtain ⟨Cη, hCη0, hCηev⟩ :=
    s2_conditional_M_proved (f := f) hbase (chi := standardCutoff) standardCutoff_smooth
      hrow hα hd2 η hη
  refine ⟨65 * C * Cη, by positivity, ?_⟩
  filter_upwards [hCηev, eventually_ge_atTop 1] with N hCηN hN
  intro lval hlval z
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hMbar_nn : 0 ≤ 1 + lval ^ (-3 + (row.d : ℝ)) := by
    have := Real.rpow_nonneg hlpos.le (-3 + (row.d : ℝ))
    positivity
  -- integrability of `H^l_{z·}`
  have hHmeas : Measurable (fun z' : Phase =>
      predictionHPair row N lval flow.Φ s z z') := by
    have hjoint := measurable_predictionM_snd (flow := flow) (s := s)
      (row := row) (N := N) (lval := lval) (z₁ := z)
    have hint := measurable_intervalIntegral_zero
      (f := fun (u : ℝ) (z' : Phase) =>
        predictionM row N lval
          (position (independentRel flow.Φ s u z z'))
          (velocity (independentRel flow.Φ s u z z'))) hjoint
    have hmap : Measurable (fun z' : Phase => (signH row N, z')) := by
      have hc : Measurable (fun _ : Phase => signH row N) := measurable_const
      exact hc.prodMk measurable_id
    have hcomp := hint.comp hmap
    have hmul := hcomp.const_mul (signH row N / (N : ℝ))
    simpa [predictionHPair] using hmul
  have hHbound : ∀ z' : Phase,
      ‖predictionHPair row N lval flow.Φ s z z'‖ ≤
        (signH row N / (N : ℝ)) *
          (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
    intro z'
    rw [Real.norm_eq_abs,
      abs_of_nonneg (predictionHPair_nonneg row hN hlpos flow.Φ s z z')]
    exact predictionHPair_le_Mbar row hrow hN hlpos hlh flow.Φ s z z'
  have hHint : Integrable (fun z' : Phase =>
      predictionHPair row N lval flow.Φ s z z') (vlasovMeasure f s) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable _ (Eventually.of_forall hHbound)
  -- pointwise domination of `J^l_{z·}`
  have hJle : ∀ z' : Phase,
      predictionJAt C row N lval flow.Φ s z z' ≤
        65 * C * predictionHPair row N lval flow.Φ s z z' := by
    intro z'
    have h := predictionJAt_le_predictionHAt flow hframe hrow hN hC hlval s hs z z'
    simpa [predictionHAt, predictionHPair] using h
  have hJnn : ∀ z' : Phase, 0 ≤ predictionJAt C row N lval flow.Φ s z z' := by
    intro z'
    unfold predictionJAt
    refine mul_nonneg (div_nonneg hC (by positivity)) ?_
    refine intervalIntegral.integral_nonneg (signH_pos' row hN).le ?_
    intro u hu
    exact predictionJBracket_nonneg hN hlpos flow.Φ s z z' hu.1 hu.2
  have hJmeas : Measurable (fun z' : Phase =>
      predictionJAt C row N lval flow.Φ s z z') :=
    measurable_predictionJAt_snd (flow := flow) C row hN lval hlpos s z
  have hJInt : Integrable (fun z' : Phase =>
      predictionJAt C row N lval flow.Φ s z z') (vlasovMeasure f s) := by
    refine Integrable.mono' (hHint.const_mul (65 * C)) hJmeas.aestronglyMeasurable ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (hJnn z')]
    exact hJle z'
  have hmono : predictionJExpectation f C row N lval flow.Φ s z ≤
      65 * C * ∫ z' : Phase,
        predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure f s) := by
    unfold predictionJExpectation
    calc ∫ z' : Phase, predictionJAt C row N lval flow.Φ s z z'
          ∂(vlasovMeasure f s)
        ≤ ∫ z' : Phase, 65 * C * predictionHPair row N lval flow.Φ s z z'
          ∂(vlasovMeasure f s) :=
          integral_mono hJInt (hHint.const_mul (65 * C)) hJle
      _ = 65 * C * ∫ z' : Phase,
            predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure f s) := by
          rw [integral_const_mul]
  have hMinput : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z' : Phase,
          predictionM row N lval (position (ξ - z')) (velocity (ξ - z'))
            ∂(vlasovMeasure f t)
        ≤ Cη * (N : ℝ) ^ η :=
    fun t ht ξ => hCηN lval hlval t ht ξ
  have hHbound_integral :=
    integral_predictionHPair_le hbase flow hframe hbase.hT row hrow hN
      hlpos hlh s hs hη.le hCη0 hMinput z
  calc predictionJExpectation f C row N lval flow.Φ s z
      ≤ 65 * C * ∫ z' : Phase,
          predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure f s) := hmono
    _ ≤ 65 * C * ((signH row N / (N : ℝ)) *
          (Cη * (N : ℝ) ^ η * signH row N)) :=
        mul_le_mul_of_nonneg_left hHbound_integral (by positivity)
    _ = 65 * C * Cη * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ) := by ring

/-- Uniform-in-`(z, ζ)` form of the weighted `eq:J` expectation estimate. -/
theorem predictionJWeightedExpectation_le_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    (hS : MicJSpatialShellBound α T f flow)
    (hV : MicJVelocityShellBound α T f flow)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {C : ℝ} (hC : 0 ≤ C) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase, ∀ ζ : Pos,
        predictionJWeightedExpectation f α C row N lval flow.Φ s z ζ ≤
          K * (N : ℝ) ^ η / (N : ℝ) := by
  intro η hη
  obtain ⟨CS, hCS0, hSev⟩ := hS.bound η hη
  obtain ⟨CV, hCV0, hVev⟩ := hV.bound η hη
  refine ⟨C * (CS + CV), by positivity, ?_⟩
  filter_upwards [hSev, hVev, eventually_ge_atTop 1] with N hSN hVN hN
  intro lval hlval z ζ
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
  have hh1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  have hKbound : ∫ z' : Phase, ‖rieszKernel α (position z' - ζ)‖
      ∂(vlasovMeasure f s) ≤ Kr := by
    have h := (hKr s hsprof ζ).2
    simpa [position] using h
  have hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure f s) := (hKr s hsprof ζ).1
  let Kfun : Phase → ℝ := fun z' => ‖rieszKernel α (position z' - ζ)‖
  let Mfun : ℝ → Phase → ℝ := fun u z' =>
    predictionM row N lval
      (position (independentRel flow.Φ s u z z'))
      (velocity (independentRel flow.Φ s u z z'))
  let Cf : ℝ → Phase → ℝ := fun u z' =>
    predictionJCoeff row N lval flow.Φ s z z' u
  let Mbar : ℝ := 1 + lval ^ (-3 + (row.d : ℝ))
  have hMbar_nn : 0 ≤ Mbar := by
    have := Real.rpow_nonneg hlpos.le (-3 + (row.d : ℝ))
    positivity
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hlpos
  have hd1 : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hCcoeff_nn : 0 ≤ 1 / (predictionTheta row N lval *
      lval ^ (2 - (row.d : ℝ))) := by
    have hexp : 0 ≤ 2 - (row.d : ℝ) := by linarith
    have hdenpos : 0 < predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)) :=
      mul_pos hθpos (Real.rpow_pos_of_pos hlpos _)
    positivity
  -- measurability of the joint functions
  have hKmeas : Measurable Kfun :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.sub measurable_const)).norm
  have hMjoint : Measurable (fun p : ℝ × Phase => Mfun p.1 p.2) :=
    measurable_predictionM_snd (flow := flow) (s := s)
      (row := row) (N := N) (lval := lval) (z₁ := z)
  have hBjoint : Measurable (fun p : ℝ × Phase =>
      predictionJBracket row N lval flow.Φ s z p.2 p.1) :=
    measurable_predictionJBracket_snd (flow := flow) (s := s)
      (row := row) (N := N) hN hlpos z
  have hCjoint : Measurable (fun p : ℝ × Phase => Cf p.1 p.2) := by
    simpa [Cf] using measurable_predictionJCoeff_snd (flow := flow) (s := s)
      (row := row) (N := N) hN hlpos z
  have hMKjoint : Measurable (fun p : ℝ × Phase => Mfun p.1 p.2 * Kfun p.2) :=
    hMjoint.mul (hKmeas.comp measurable_snd)
  have hCKjoint : Measurable (fun p : ℝ × Phase => Cf p.1 p.2 * Kfun p.2) :=
    hCjoint.mul (hKmeas.comp measurable_snd)
  -- the two inner integrals over the second mark
  let Afun : ℝ → ℝ := fun u =>
    ∫ z' : Phase, Mfun u z' * Kfun z' ∂(vlasovMeasure f s)
  let Bfun2 : ℝ → ℝ := fun u =>
    ∫ z' : Phase, Cf u z' * Kfun z' ∂(vlasovMeasure f s)
  have hMK_integrable : ∀ u : ℝ,
      Integrable (fun z' : Phase => Mfun u z' * Kfun z') (vlasovMeasure f s) :=
    fun u => predictionM_mul_kernel_integrable hbase flow hframe hα row hrow hN hlpos hlh hs z ζ u
  have hCK_integrable : ∀ u : ℝ,
      Integrable (fun z' : Phase => Cf u z' * Kfun z') (vlasovMeasure f s) :=
    fun u => predictionJCoeff_mul_kernel_integrable hbase flow hframe hα row hrow hN hlpos hlh hs z ζ u
  -- splitting the bracket integral for each offset
  have hsplit : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      (∫ z' : Phase,
        predictionJBracket row N lval flow.Φ s z z' u * Kfun z'
          ∂(vlasovMeasure f s)) = u * Afun u + Bfun2 u := by
    intro u hu
    have hInt1 : Integrable (fun z' : Phase =>
        u * (Mfun u z' * Kfun z')) (vlasovMeasure f s) :=
      (hMK_integrable u).const_mul u
    have hInt2 : Integrable (fun z' : Phase =>
        Cf u z' * Kfun z') (vlasovMeasure f s) := hCK_integrable u
    have hEqFun : (fun z' : Phase =>
        predictionJBracket row N lval flow.Φ s z z' u * Kfun z') =
        fun z' : Phase => u * (Mfun u z' * Kfun z') + Cf u z' * Kfun z' := by
      funext z'
      rw [predictionJBracket_eq_add]
      dsimp only [Mfun, Cf]
      ring
    rw [hEqFun, integral_add hInt1 hInt2, integral_const_mul]
  have hInnerIntegral_meas : Measurable (fun u : ℝ =>
      ∫ z' : Phase,
        predictionJBracket row N lval flow.Φ s z z' u * Kfun z'
          ∂(vlasovMeasure f s)) := by
    have hprod_meas : Measurable (fun p : ℝ × Phase =>
        predictionJBracket row N lval flow.Φ s z p.2 p.1 * Kfun p.2) :=
      hBjoint.mul (hKmeas.comp measurable_snd)
    exact (hprod_meas.stronglyMeasurable.integral_prod_right'
      (ν := vlasovMeasure f s)).measurable
  have hAmeas : Measurable Afun := by
    have hprod_meas : Measurable (fun p : ℝ × Phase => Mfun p.1 p.2 * Kfun p.2) := hMKjoint
    exact (hprod_meas.stronglyMeasurable.integral_prod_right'
      (ν := vlasovMeasure f s)).measurable
  have hBmeas2 : Measurable Bfun2 := by
    exact (hCKjoint.stronglyMeasurable.integral_prod_right'
      (ν := vlasovMeasure f s)).measurable
  have hA_bound : ∀ u : ℝ, Afun u ≤ Mbar * Kr := by
    intro u
    have hMle : ∀ z' : Phase, Mfun u z' ≤ Mbar := by
      intro z'
      exact predictionM_le row hrow hN hlpos hlh _ _
    have hmono := integral_mono (hMK_integrable u)
      (hKint.const_mul Mbar)
      (fun z' => by
        have hMnn : 0 ≤ Mfun u z' := predictionM_nonneg row hN hlpos _ _
        exact mul_le_mul_of_nonneg_right (hMle z') (norm_nonneg _))
    calc Afun u = ∫ z' : Phase, Mfun u z' * Kfun z' ∂(vlasovMeasure f s) := rfl
      _ ≤ ∫ z' : Phase, Mbar * Kfun z' ∂(vlasovMeasure f s) := hmono
      _ = Mbar * ∫ z' : Phase, Kfun z' ∂(vlasovMeasure f s) :=
          integral_const_mul _ _
      _ ≤ Mbar * Kr := mul_le_mul_of_nonneg_left
          (by simpa [Kfun] using hKbound) hMbar_nn
  have hB_bound : ∀ u : ℝ, Bfun2 u ≤
      (1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)))) * Kr := by
    intro u
    have hCle : ∀ z' : Phase, Cf u z' ≤
        1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ))) :=
      fun z' => predictionJCoeff_le row hrow hN hlpos hlh flow.Φ s z z' u
    have hmono := integral_mono (hCK_integrable u)
      (hKint.const_mul (1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)))))
      (fun z' => by
        have hCnn : 0 ≤ Cf u z' := predictionJCoeff_nonneg row hN hlpos flow.Φ s z z' u
        exact mul_le_mul_of_nonneg_right (hCle z') (norm_nonneg _))
    calc Bfun2 u = ∫ z' : Phase, Cf u z' * Kfun z' ∂(vlasovMeasure f s) := rfl
      _ ≤ ∫ z' : Phase,
            (1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)))) *
              Kfun z' ∂(vlasovMeasure f s) := hmono
      _ = (1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)))) *
            ∫ z' : Phase, Kfun z' ∂(vlasovMeasure f s) := integral_const_mul _ _
      _ ≤ (1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)))) * Kr :=
          mul_le_mul_of_nonneg_left (by simpa [Kfun] using hKbound) hCcoeff_nn
  -- interval integrability in `u`
  have hAint : IntervalIntegrable (fun u : ℝ => u * Afun u)
      volume (0 : ℝ) (signH row N) := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c :=
      signH row N * (Mbar * Kr))) ?_ ?_
    · exact (measurable_id.mul hAmeas).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
    · have hae : ∀ᵐ u ∂(volume.restrict (Set.uIoc 0 (signH row N))),
          u ∈ Set.Icc (0 : ℝ) (signH row N) := by
        rw [uIoc_of_le hh0]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact ⟨le_of_lt hu.1, hu.2⟩
      filter_upwards [hae] with u hu
      have hAann : 0 ≤ Afun u := integral_nonneg (fun z' =>
        mul_nonneg (predictionM_nonneg row hN hlpos _ _) (norm_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1 hAann)]
      calc u * Afun u ≤ signH row N * (Mbar * Kr) := by
            have huH : u ≤ signH row N := hu.2
            exact mul_le_mul huH (hA_bound u) hAann hh0
        _ = signH row N * (Mbar * Kr) := rfl
  have hBint : IntervalIntegrable Bfun2 volume (0 : ℝ) (signH row N) := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c :=
      (1 / (predictionTheta row N lval * lval ^ (2 - (row.d : ℝ)))) * Kr)) ?_ ?_
    · exact hBmeas2.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards with u
      have hBnn : 0 ≤ Bfun2 u := integral_nonneg (fun z' =>
        mul_nonneg (predictionJCoeff_nonneg row hN hlpos flow.Φ s z z' u) (norm_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hBnn]
      exact hB_bound u
  -- Fubini and the two shell estimates
  have hOuter : ∫ u in (0 : ℝ)..(signH row N),
        (∫ z' : Phase,
          predictionJBracket row N lval flow.Φ s z z' u * Kfun z'
            ∂(vlasovMeasure f s)) =
      (∫ u in (0 : ℝ)..(signH row N), u * Afun u) +
        ∫ u in (0 : ℝ)..(signH row N), Bfun2 u := by
    have hcongr := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := signH row N)
      (f := fun u : ℝ => ∫ z' : Phase,
        predictionJBracket row N lval flow.Φ s z z' u * Kfun z'
          ∂(vlasovMeasure f s))
      (g := fun u : ℝ => u * Afun u + Bfun2 u)
      (fun u hu => hsplit u (by simpa [uIcc_of_le hh0] using hu))
    rw [hcongr, intervalIntegral.integral_add hAint hBint]
  have hSbound : (∫ u in (0 : ℝ)..(signH row N), u * Afun u) ≤
      CS * (N : ℝ) ^ η := by
    have h := hSN row hrow lval hlval s hs z ζ
    simpa [Afun, Mfun, Kfun, mul_assoc] using h
  have hVbound : (∫ u in (0 : ℝ)..(signH row N), Bfun2 u) ≤
      CV * (N : ℝ) ^ η := by
    have h := hVN row hrow lval hlval s hs z ζ
    simpa [Bfun2, Cf, Kfun, predictionJCoeff] using h
  rw [predictionJWeightedExpectation_eq hbase flow hframe hα row hrow hN hlpos hlh C hs z ζ]
  rw [hOuter]
  have hsum : (∫ u in (0 : ℝ)..(signH row N), u * Afun u) +
        ∫ u in (0 : ℝ)..(signH row N), Bfun2 u ≤
      (CS + CV) * (N : ℝ) ^ η := by
    linarith
  calc (C / (N : ℝ)) *
        ((∫ u in (0 : ℝ)..(signH row N), u * Afun u) +
          ∫ u in (0 : ℝ)..(signH row N), Bfun2 u)
      ≤ (C / (N : ℝ)) * ((CS + CV) * (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hC (by positivity))
    _ = C * (CS + CV) * (N : ℝ) ^ η / (N : ℝ) := by ring

end RieszChaos
