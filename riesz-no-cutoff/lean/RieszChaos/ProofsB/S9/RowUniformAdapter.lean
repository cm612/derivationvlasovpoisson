module

public import RieszChaos.ProofsB.S9.RowAdapter
public import RieszChaos.ProofsB.S9.UniformExpect

/-!
# Uniform-in-time one-row S9 adapter

Uniform versions of the one-row S9 weighted expectation estimate and of the
one-row `S9JInputRow` interface, with the time parameter `s ∈ [0,T]`
quantified inside the eventual-in-`N` statements.  The original fixed-time
statements put `s` (and `hs`) before the existential constant and the
eventual threshold; their proofs already construct `s`-independent
constants, so the uniform forms require only moving `s` inside.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB.S10.RowS9

open RieszChaos RieszChaos.ProofsB

theorem predictionJWeightedExpectation_le_uniform_rowS {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ z : Phase, ∀ ζ : Pos,
        predictionJWeightedExpectation f α C row N lval flow.Φ s z ζ ≤
          K * (N : ℝ) ^ η / (N : ℝ) := by
  intro η hη
  obtain ⟨CS, hCS0, hSev⟩ :=
    micJSpatial_row_bound hbase flow hframe hα hrow hd2 η hη
  obtain ⟨CV, hCV0, hVev⟩ :=
    micJVel_row_bound hbase flow hframe hα hrow hd2 η hη
  refine ⟨C * (CS + CV), by positivity, ?_⟩
  filter_upwards [hSev, hVev, eventually_ge_atTop 1] with N hSN hVN hN
  intro s hs lval hlval z ζ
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
    have h := hSN lval hlval s hs z ζ
    simpa [Afun, Mfun, Kfun, mul_assoc] using h
  have hVbound : (∫ u in (0 : ℝ)..(signH row N), Bfun2 u) ≤
      CV * (N : ℝ) ^ η := by
    have h := hVN lval hlval s hs z ζ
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


/-- First `eq:J` estimate in the uniform `S9JInputRowUniform` normalisation. -/
lemma s9JInputRow_eqJ_first_uniformS
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
          (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z'
              ∂(vlasovMeasure f s)) ≤
            C * (N : ℝ) ^ η * (signH row N) ^ 2 := by
  intro η hη
  obtain ⟨K, hK0, hK⟩ :=
    predictionJExpectation_le_uniformS (row := row) hbase flow hframe hrow hα hd2
      (C := 1) (by norm_num) η hη
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with N hKN hN
  intro s hs lval hlval z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hE : (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z'
        ∂(vlasovMeasure f s)) =
      ∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z'
        ∂(vlasovMeasure f s) :=
    RieszChaos.ProofsB.S10.R1.integral_predictionJKernelOffDiag_eq f s row N lval flow.Φ z
  have hJ : (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z'
        ∂(vlasovMeasure f s)) =
      (N : ℝ) * predictionJExpectation f 1 row N lval flow.Φ s z := by
    unfold predictionJExpectation
    have hcongr : (fun z' : Phase => predictionJKernel row N lval flow.Φ s z z') =
        fun z' : Phase => (N : ℝ) *
          RieszChaos.predictionJAt 1 row N lval flow.Φ s z z' := by
      funext z'
      rw [RieszChaos.ProofsB.S10.R1.predictionJAt_one_eq]
      field_simp [hNne]
    rw [hcongr, integral_const_mul]
  rw [hE, hJ]
  calc (N : ℝ) * predictionJExpectation f 1 row N lval flow.Φ s z
      ≤ (N : ℝ) * (K * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hKN s hs lval hlval z) hNpos.le
    _ = K * (N : ℝ) ^ η * (signH row N) ^ 2 := by
        field_simp [hNne]

/-- Weighted `eq:J` estimate in the uniform `S9JInputRowUniform` normalisation. -/
lemma s9JInputRow_eqJ_weighted_uniformS
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
          ∀ z : Phase, ∀ ζ : Pos,
          (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z' *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) ≤
            C * (N : ℝ) ^ η := by
  intro η hη
  obtain ⟨K, hK0, hK⟩ :=
    predictionJWeightedExpectation_le_uniform_rowS (row := row) hbase flow hframe hα
      hrow hd2 (C := 1) (by norm_num) η hη
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with N hKN hN
  intro s hs lval hlval z ζ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hE : (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) =
      ∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) :=
    RieszChaos.ProofsB.S10.R1.integral_predictionJKernelOffDiag_mul_eq
      f s α row N lval flow.Φ z ζ
  have hW : (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) =
      (N : ℝ) * predictionJWeightedExpectation f α 1 row N lval flow.Φ s z ζ := by
    unfold predictionJWeightedExpectation
    have hcongr : (fun z' : Phase => predictionJKernel row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖) =
        fun z' : Phase => (N : ℝ) *
          (RieszChaos.predictionJAt 1 row N lval flow.Φ s z z' *
            ‖rieszKernel α (position z' - ζ)‖) := by
      funext z'
      rw [RieszChaos.ProofsB.S10.R1.predictionJAt_one_eq]
      field_simp [hNne]
    rw [hcongr, integral_const_mul]
  rw [hE, hW]
  calc (N : ℝ) * predictionJWeightedExpectation f α 1 row N lval flow.Φ s z ζ
      ≤ (N : ℝ) * (K * (N : ℝ) ^ η / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hKN s hs lval hlval z ζ) hNpos.le
    _ = K * (N : ℝ) ^ η := by
        field_simp [hNne]

/-- Uniform-in-time one-row S9 input: the three `eq:J` requirements with the
time parameter `s` quantified inside the eventual-in-`N` statements, so a
single threshold and a single constant serve all `s ∈ [0,T]`. -/
structure S9JInputRowUniform (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) : Prop where
  le_H : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ i k : Fin N, ∀ Z : Config N,
        predictionJ row N lval flow.Φ s i k Z ≤
          K * predictionH row N lval flow.Φ s i k Z
  eqJ_first : ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
        (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z'
            ∂(vlasovMeasure f s)) ≤
          C * (N : ℝ) ^ η * (signH row N) ^ 2
  eqJ_weighted : ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ z : Phase, ∀ ζ : Pos,
        (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z' *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) ≤
          C * (N : ℝ) ^ η

/-- **Uniform one-row S9 adapter**: from the uniform S9 estimates, with a
single threshold for every `s ∈ [0,T]`. -/
theorem s9JInputRowUniform_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    S9JInputRowUniform α T f χ row flow where
  le_H := by
    refine ⟨65, by norm_num, ?_⟩
    intro N hN s hs lval hlval i k Z
    have h := predictionJ_le_predictionHPair (flow := flow) hframe hs row hrow
      hN hlval i k Z
    simpa [predictionH, predictionHPair, predictionMAt] using h
  eqJ_first := s9JInputRow_eqJ_first_uniformS hbase hframe hrow hα hd2
  eqJ_weighted := s9JInputRow_eqJ_weighted_uniformS hbase hframe hrow hα hd2

/-- Uniform Coulomb-row specialisation (`d = 0`). -/
theorem s9JInputRowUniform_proved_coulomb
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    S9JInputRowUniform α T f χ scalesRowCoulomb flow := by
  have hd2 : ((scalesRowCoulomb.d : ℚ) : ℝ) ≤ 2 - α := by
    have h0 : (scalesRowCoulomb.d : ℚ) = 0 := scalesRowCoulomb_d_eq_zero
    rw [h0]
    norm_num
    linarith
  exact s9JInputRowUniform_proved hbase hframe hχ (Or.inr rfl) hα hd2

/-- Frame-free uniform form from an arbitrary independent characteristic
family (the frame property follows from A4). -/
theorem s9JInputRowUniform_proved_of_characteristic
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) :
    S9JInputRowUniform α T f χ row flow :=
  s9JInputRowUniform_proved hbase (isVlasovFrame_of_characteristic hα hbase flow)
    hχ hrow hα hd2

/-- Frame-free uniform Coulomb-row form for `α ≤ 2`. -/
theorem s9JInputRowUniform_proved_coulomb_of_characteristic
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    S9JInputRowUniform α T f χ scalesRowCoulomb flow :=
  s9JInputRowUniform_proved_coulomb hbase
    (isVlasovFrame_of_characteristic hα hbase flow) hχ hα hα2

/-- Extract a fixed-time `S9JInputRow` from the uniform record. -/
lemma S9JInputRow.of_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (h : S9JInputRowUniform α T f χ row flow) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    S9JInputRow α T f χ row flow s where
  le_H := by
    obtain ⟨K, hK0, hK⟩ := h.le_H
    exact ⟨K, hK0, fun N hN lval hlval i k Z => hK N hN s hs lval hlval i k Z⟩
  eqJ_first := by
    intro η hη
    obtain ⟨C, hC0, hC⟩ := h.eqJ_first η hη
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with N hN lval hlval z
    exact hN s hs lval hlval z
  eqJ_weighted := by
    intro η hη
    obtain ⟨C, hC0, hC⟩ := h.eqJ_weighted η hη
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with N hN lval hlval z ζ
    exact hN s hs lval hlval z ζ

end RieszChaos.ProofsB.S10.RowS9
