module

public import RieszChaos.ProofsB.SoftIntervalAssembly
public import RieszChaos.ProofsB.FinalProjection

/-!
# Closing the regularised `eq:U` estimate and the Coulomb projection bound

We discharge `ExactCoulombTruncatedShellHSBound` for the regularised
generator of any `ExactCoulombSetup`, by partitioning arbitrary intervals
into short pieces and applying the short-interval Hilbert–Schmidt bound.
Then `exactCoulomb_projection_bound_of_shell_setup` gives the frozen
projection estimate.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

set_option maxHeartbeats 790000 in
theorem exactCoulomb_truncatedShellHSBound_of_setup
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombTruncatedShellHSBound (σ := σ) (f := f) D.ops.Td T := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hbase : SoftProfileCoulomb T0 f := D.base.limiting
  have hframe : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  obtain ⟨L, hL0, hTaylor⟩ := svb_trajectory_position_taylor hbase hframe
  -- short-time partition step
  set δ : ℝ := 1 / (1 + L) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    positivity
  have hδ_short : ∀ q : ℝ, 0 ≤ q → q ≤ δ → L * q ^ 2 ≤ 1 := by
    intro q hq0 hqδ
    have hL1pos : 0 < 1 + L := by linarith
    have hqmul : q * (1 + L) ≤ 1 := by
      have hqδ' : q ≤ 1 / (1 + L) := by simpa [hδdef, one_div] using hqδ
      have := (le_div_iff₀ hL1pos).mp hqδ' 
      linarith
    have hqmul0 : 0 ≤ q * (1 + L) := mul_nonneg hq0 (by linarith)
    have hsq : (q * (1 + L)) ^ 2 ≤ 1 := by nlinarith
    have hL_le : L ≤ (1 + L) ^ 2 := by nlinarith [hL0]
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    calc L * q ^ 2 ≤ (1 + L) ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right hL_le hq2
      _ = (q * (1 + L)) ^ 2 := by ring
      _ ≤ 1 := hsq
  set n0 : ℕ := Nat.ceil (T0 / δ) with hn0def
  have hT0_le_n0δ : T0 ≤ (n0 : ℝ) * δ := by
    have h := Nat.le_ceil (T0 / δ)
    rw [div_le_iff₀ hδpos] at h
    simpa [hn0def] using h
  -- constants independent of `N`
  obtain ⟨B, hB0, hBscore⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hCρ⟩ := soft_spatialDensity_bound hbase.regularity
  set CE : ℝ := Cρ * m14CutoffCoreIntegral + 1 with hCEdef
  have hCE0 : 0 ≤ CE := by
    have hcore := m14CutoffCoreIntegral_nonneg
    rw [hCEdef]
    nlinarith
  obtain ⟨Cb, hCb0, hCb⟩ := pair_ballSet_bound hbase hframe
  obtain ⟨Cc, hCc0, hCc⟩ := pair_ball_inter_cube_bound hbase hframe
  obtain ⟨Cr, hCr0, hCr⟩ := pair_ball_inter_ratio_bound hbase hframe L hL0 hTaylor
  set K0 : ℝ := B ^ 2 * (1 + T0) * (1 + 2576 * max Cb (max Cc Cr)) with hK0def
  have hK00 : 0 ≤ K0 := by
    rw [hK0def]
    have hCb_le : Cb ≤ max Cb (max Cc Cr) := le_max_left _ _
    have hCv0 : 0 ≤ max Cc Cr := le_trans hCc0 (le_max_left _ _)
    have hmax0 : 0 ≤ max Cb (max Cc Cr) := le_trans hCb0 hCb_le
    positivity
  set Cshort : ℝ := Real.sqrt (2 * K0 * T0 * (1 + T0)) + B * CE * T0 with hCshortdef
  have hCshort0 : 0 ≤ Cshort := by
    rw [hCshortdef]
    positivity
  set Cfinal : ℝ := (n0 : ℝ) * Cshort * Real.sqrt 2 with hCfinaldef
  have hCfinal0 : 0 ≤ Cfinal := by
    rw [hCfinaldef]
    positivity
  -- `ℓ_N → ∞`
  have hℓ_event : ∀ᶠ N : ℕ in atTop, 1 ≤ softLogScale σ N := by
    have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun N : ℕ => σ * Real.log (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hσ0 hlog
    have hℓ_tend : Tendsto (fun N : ℕ => softLogScale σ N) atTop atTop := by
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact (softLogScale_eq_mul_log (σ := σ) (N := N) (by omega)).symm
    exact hℓ_tend.eventually (eventually_ge_atTop 1)
  refine ⟨Cfinal, hCfinal0, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hℓ_event] with N hN2 hℓ1
  have hN : 1 < N := by omega
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hℓpos : 0 < softLogScale σ N := softLogScale_pos hσ0 hN
  -- cross-time bound for this `N`, with coefficient `K0` independent of `N`
  have hCross : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, r ≠ r' →
      L * |r - r'| ^ 2 ≤ 1 →
      ∫ p : Phase × Phase, |regRawPulledBackKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2 *
          regRawPulledBackKernel χ (softCutoffScale σ N) f D.Φ r' p.1 p.2|
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
        K0 / (softCutoffScale σ N + |r - r'|) := by
    intro r hr r' hr' hne hshort
    have h := regRaw_cross_integral_bound (T0 := T0) (f := f) (Φ := D.Φ) (χ := χ)
      hbase hframe hT0 hχ hσ0 hN L hL0 hTaylor B Cb Cc Cr hB0 hBscore
      hCb0 hCc0 hCr0 hCb hCc hCr r hr r' hr' hne hshort
    simpa [K0, hK0def] using h
  have hEbound : ∀ r ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ (softCutoffScale σ N) f r x‖ ≤ CE := by
    intro r hr x
    have h := m14_regField_bound_unif hbase hframe hT0 hCρ0 hCρ hχ hd0 hr x
    simpa [CE, hCEdef] using h
  -- short-interval bound for this `N`
  have hshort_bound : ∀ a b : ℝ, 0 ≤ a → b ≤ T0 → a ≤ b → b - a ≤ δ →
      ∃ h : IsHilbertSchmidt (∫ r in a..b, D.ops.Td N r),
        hsNorm (∫ r in a..b, D.ops.Td N r) h ≤
          Cshort * Real.sqrt (1 + softLogScale σ N) := by
    intro a b ha0 hbT hab hba
    have hlen_short : L * (b - a) ^ 2 ≤ 1 :=
      hδ_short (b - a) (sub_nonneg.mpr hab) hba
    have h := regPulled_timeIntegrated_hs_bound_short_log
      (T0 := T0) (f := f) (Φ := D.Φ) (χ := χ)
      hbase hframe hT0 hχ hσ0 hN L hL0 hTaylor hK00 hCross hB0 hCE0 hBscore hEbound
      (D.ops.Td N) (D.ops.Td_rep N) ha0 hbT hab hlen_short
    simpa [Cshort, hCshortdef] using h
  have hTd_cont : ContinuousOn (D.ops.Td N) (softTimeInterval T0) :=
    m14_regTR_continuousOn (T0 := T0) (f := f) (Φ := D.Φ) (χ := χ)
      hbase hframe hT0 hχ hd0 (D.ops.Td_rep N)
  -- partition any subinterval of `[0,T]` into `n0` short pieces
  have hpart := hsNorm_intervalIntegral_le_of_short
    (E := Lp ℝ 2 (vlasovMeasure f 0)) (T0 := T0)
    (δ := δ) (B := Cshort * Real.sqrt (1 + softLogScale σ N))
    hTd_cont hδpos hshort_bound n0
  intro u hu v hv huv
  have hu0 : 0 ≤ u := hu.1
  have hvT0 : v ≤ T0 := le_trans hv.2 hT
  have hsub_len : v - u ≤ T0 := by
    have hvT : v ≤ T := hv.2
    linarith [hu.1]
  obtain ⟨hHS, hnorm⟩ := hpart u v hu0 hvT0 huv (le_trans hsub_len hT0_le_n0δ)
  refine ⟨hHS, ?_⟩
  have hsqrt_le : Real.sqrt (1 + softLogScale σ N) ≤
      Real.sqrt 2 * Real.sqrt (softLogScale σ N) := by
    calc Real.sqrt (1 + softLogScale σ N)
        ≤ Real.sqrt (2 * softLogScale σ N) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * Real.sqrt (softLogScale σ N) :=
          Real.sqrt_mul (by norm_num) _
  have hnorm' : hsNorm (∫ r in u..v, D.ops.Td N r) hHS ≤
      (n0 : ℝ) * (Cshort * Real.sqrt (1 + softLogScale σ N)) := hnorm
  calc hsNorm (∫ r in u..v, D.ops.Td N r) hHS
      ≤ (n0 : ℝ) * (Cshort * Real.sqrt (1 + softLogScale σ N)) := hnorm'
    _ ≤ (n0 : ℝ) * (Cshort * (Real.sqrt 2 * Real.sqrt (softLogScale σ N))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n0)
        exact mul_le_mul_of_nonneg_left hsqrt_le hCshort0
    _ = Cfinal * Real.sqrt (softLogScale σ N) := by
        rw [hCfinaldef]
        ring

/-- **Frozen exact-Coulomb projection bound**, unconditional on any
`ExactCoulombSetup`.  The statement is the frozen node
`RieszChaos.exactCoulomb_projection_bound` (with the projection kernel
identified in `FinalProjection`). -/
theorem exactCoulomb_projection_bound_of_setup_closed
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f 0)
            (exactCoulombProjectionKernel D N s t)) ≤
          C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
  have hShell := exactCoulomb_truncatedShellHSBound_of_setup D hTpos hT
  exact exactCoulomb_projection_bound_of_shell_setup D hTpos hT hShell

end RieszChaos.ProofsB
