module

public import VPFPChaos.Tracking.X2.DynkinSignedInterval

/-!
# X2: integrating-factor step for the signed killed Dynkin identity

This file converts the shifted positive Dynkin identity of
`DynkinSignedInterval.lean` back to the unshifted cumulative rate `A`, using the
integrating-factor primitive identity.  The conclusion is the difference identity
before the final time-probability Fubini swap.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Difference identity with the unshifted cumulative rate `A`, obtained by
removing the nonnegative shift `Cc` from the shifted killed identity. -/
theorem trkX2_factor_identity
    {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W)
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M K : ℝ} (hS : StoppedSys hk σ ν W (fun _ : Samp U N => ⊤) Z b C M)
    (hσ : 0 ≤ σ) {ψ : (Fin k → Phase) → ℝ} (hψ : IsC3b ψ K)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
    (hCc : 0 ≤ Cc) (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p t, A t p = ∫ u in (0 : ℝ)..(t : ℝ), c u.toNNReal p)
    (hAad : ∀ t, Measurable[VPFPChaos.Dynkin.filt (U := U) (N := N) t] (A t))
    {s t : ℝ≥0} (hst : s ≤ t)
    {G : Samp U N → ℝ} (hG : Measurable[VPFPChaos.Dynkin.filt (U := U) (N := N) s] G)
    {B : ℝ} (hB : ∀ p, |G p| ≤ B)
    (hgenBd : ∀ (p : Samp U N) (r : ℝ≥0),
      |genK σ ψ (Z r p) (b r p)| ≤ (k : ℝ) * K * (M + C + 3 * |σ|))
    (hAbound : ∀ (p : Samp U N) (r : ℝ≥0), |A r p| ≤ Cc * (r : ℝ))
    (hHd_meas : Measurable
      (fun u : ℝ => ∫ p, trkX2_shiftedJ σ ψ Z b c Cc A G u p ∂(Pr (N := N) ν W)))
    (hR_bound : ∀ u ∈ Set.uIoc (s : ℝ) (t : ℝ), ∀ p : Samp U N,
      ‖trkX2_shiftedJ σ ψ Z b c Cc A G u p‖ ≤
        trkX2_shiftedNormBound B k K M C σ Cc (t : ℝ))
    (hFd : ∀ (r : ℝ≥0), s ≤ r → r ≤ t →
      (∫ p, G p * (Real.exp (-(A r p + Cc * (r : ℝ))) * ψ (Z r p))
          ∂(Pr (N := N) ν W))
        - ∫ p, G p * (Real.exp (-(A s p + Cc * (s : ℝ))) * ψ (Z s p))
          ∂(Pr (N := N) ν W)
      = ∫ u in (s : ℝ)..(r : ℝ),
          ∫ p, trkX2_shiftedJ σ ψ Z b c Cc A G u p ∂(Pr (N := N) ν W)) :
    (∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr (N := N) ν W))
      - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr (N := N) ν W)
    = ∫ u in (s : ℝ)..(t : ℝ), ∫ p, G p *
        (Real.exp (-A u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - c u.toNNReal p * ψ (Z u.toNNReal p))) ∂(Pr (N := N) ν W) := by
  let d : ℝ≥0 → Samp U N → ℝ := fun u p => c u p + Cc
  let A' : ℝ≥0 → Samp U N → ℝ := fun r p => A r p + Cc * (r : ℝ)
  let Jd : ℝ → Samp U N → ℝ := fun u p =>
    G p * (Real.exp (-A' u.toNNReal p) *
      (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - d u.toNNReal p * ψ (Z u.toNNReal p)))
  let FdR : ℝ → ℝ := fun u =>
    ∫ p, G p * (Real.exp (-A' u.toNNReal p) * ψ (Z u.toNNReal p)) ∂(Pr (N := N) ν W)
  let HdFun : ℝ → ℝ := fun u => ∫ p, Jd u p ∂(Pr (N := N) ν W)
  let R : ℝ := trkX2_shiftedNormBound B k K M C σ Cc (t : ℝ)
  have hHdFun_meas : Measurable HdFun := by
    simpa only [HdFun, Jd, A', d, trkX2_shiftedJ] using hHd_meas
  have hRbound : ∀ u ∈ Set.uIoc (s : ℝ) (t : ℝ), ∀ p : Samp U N,
      ‖Jd u p‖ ≤ R := by
    intro u hu p
    simpa only [R, Jd, A', d, trkX2_shiftedJ] using hR_bound u hu p
  have hFd_eq_any : ∀ r : ℝ≥0, s ≤ r → r ≤ t →
      FdR (r : ℝ) - FdR (s : ℝ) = ∫ u in (s : ℝ)..(r : ℝ), HdFun u := by
    intro r hsr hrt
    have h := hFd r hsr hrt
    simpa only [FdR, HdFun, Jd, A', d, trkX2_shiftedJ, Real.toNNReal_coe] using h
  haveI := hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (Pr (N := N) ν W) := inferInstance
  have hGamb : Measurable G := hG.mono (VPFPChaos.Dynkin.filt_le s) le_rfl
  have hjointGen : Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2) :=
    measurable_jointGen hS hψ
  have hψcont : Continuous ψ := hψ.contDiff.continuous
  -- Pointwise form of the shifted integrand and of `FdR` for `u ≥ 0`.
  let Fr : ℝ → ℝ := fun u =>
    ∫ p, G p * (Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p)) ∂(Pr (N := N) ν W)
  let H0R : ℝ → ℝ := fun u =>
    ∫ p, G p * (Real.exp (-A u.toNNReal p) *
      (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - c u.toNNReal p * ψ (Z u.toNNReal p))) ∂(Pr (N := N) ν W)
  have hAB : ∀ u : ℝ, 0 ≤ u → ∀ p : Samp U N,
      A' u.toNNReal p = A u.toNNReal p + Cc * u := by
    intro u hu p
    show A u.toNNReal p + Cc * (u.toNNReal : ℝ) = A u.toNNReal p + Cc * u
    rw [Real.coe_toNNReal u hu]
  have hFd_eq_exp : ∀ u : ℝ, 0 ≤ u →
      FdR u = Real.exp (-Cc * u) * Fr u := by
    intro u hu
    dsimp [FdR, Fr]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [hAB u hu p, neg_add, Real.exp_add]
    ring
  have hJd_integral : ∀ u : ℝ, 0 ≤ u →
      (∫ p, Jd u p ∂(Pr (N := N) ν W))
        = Real.exp (-Cc * u) * (H0R u - Cc * Fr u) := by
    intro u hu
    dsimp [Jd, H0R, Fr]
    have hpoint : ∀ p : Samp U N,
        G p * (Real.exp (-A' u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - d u.toNNReal p * ψ (Z u.toNNReal p)))
        = Real.exp (-Cc * u) *
          (G p * (Real.exp (-A u.toNNReal p) *
              (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                - c u.toNNReal p * ψ (Z u.toNNReal p)))
            - Cc * (G p * (Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p)))) := by
      intro p
      rw [hAB u hu p, neg_add, Real.exp_add]
      dsimp [d]
      ring
    calc ∫ p, G p * (Real.exp (-A' u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - d u.toNNReal p * ψ (Z u.toNNReal p))) ∂(Pr (N := N) ν W)
        = ∫ p, Real.exp (-Cc * u) *
          (G p * (Real.exp (-A u.toNNReal p) *
              (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                - c u.toNNReal p * ψ (Z u.toNNReal p)))
            - Cc * (G p * (Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p))))
          ∂(Pr (N := N) ν W) := by
          refine integral_congr_ae (ae_of_all _ fun p => hpoint p)
      _ = Real.exp (-Cc * u) * (H0R u - Cc * Fr u) := by
          rw [integral_const_mul]
          congr 1
          -- Bounds on the two summands at the fixed time `u`.
          have hA_u : ∀ p : Samp U N, |A u.toNNReal p| ≤ Cc * u := by
            intro p
            have h1 := hAbound p u.toNNReal
            have h2 : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu
            simpa [h2] using h1
          have hexp_u : ∀ p : Samp U N,
              |Real.exp (-A u.toNNReal p)| ≤ Real.exp (2 * Cc * u) := by
            intro p
            have h1 := hA_u p
            have habs : |A u.toNNReal p| ≤ 2 * Cc * u := by
              calc |A u.toNNReal p| ≤ Cc * u := h1
                _ ≤ 2 * Cc * u := by
                    have : 0 ≤ Cc * u := mul_nonneg hCc hu
                    linarith
            calc |Real.exp (-A u.toNNReal p)|
                = Real.exp (-A u.toNNReal p) := abs_of_pos (Real.exp_pos _)
              _ ≤ Real.exp |A u.toNNReal p| := Real.exp_le_exp.mpr (neg_le_abs _)
              _ ≤ Real.exp (2 * Cc * u) := Real.exp_le_exp.mpr habs
          have hgen_u : ∀ p : Samp U N,
              |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)|
                ≤ (k : ℝ) * K * (M + C + 3 * |σ|) :=
            fun p => hgenBd p u.toNNReal
          have hc_u : ∀ p : Samp U N,
              |c u.toNNReal p * ψ (Z u.toNNReal p)| ≤ Cc * K := by
            intro p
            rw [abs_mul]
            exact mul_le_mul (hcb _ _) (hψ.bound0 _) (abs_nonneg _) hCc
          have hG_u : ∀ p : Samp U N, |G p| ≤ max B 0 := by
            intro p
            exact (hB p).trans (le_max_left _ _)
          let Cu : ℝ := Real.exp (2 * Cc * u) *
            (max B 0 * ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K))
          have hfun1_bound : ∀ p : Samp U N,
              ‖G p * (Real.exp (-A u.toNNReal p) *
                (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                  - c u.toNNReal p * ψ (Z u.toNNReal p)))‖ ≤ Cu := by
            intro p
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hdiff : |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                - c u.toNNReal p * ψ (Z u.toNNReal p)|
                ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K := by
              calc |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                    - c u.toNNReal p * ψ (Z u.toNNReal p)|
                  ≤ |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)|
                    + |c u.toNNReal p * ψ (Z u.toNNReal p)| := abs_sub _ _
                _ ≤ _ := by
                    have := hgen_u p
                    have := hc_u p
                    linarith
            calc |G p| * (|Real.exp (-A u.toNNReal p)|
                  * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                      - c u.toNNReal p * ψ (Z u.toNNReal p)|)
                ≤ max B 0 * (Real.exp (2 * Cc * u)
                    * ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K)) := by
                  have h1 : |G p| * |Real.exp (-A u.toNNReal p)|
                      ≤ max B 0 * Real.exp (2 * Cc * u) := by
                    exact mul_le_mul (hG_u p) (hexp_u p) (abs_nonneg _)
                      (le_max_right _ _)
                  have h2 : |Real.exp (-A u.toNNReal p)|
                        * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                            - c u.toNNReal p * ψ (Z u.toNNReal p)|
                      ≤ Real.exp (2 * Cc * u)
                        * ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K) :=
                    mul_le_mul (hexp_u p) hdiff (abs_nonneg _) (Real.exp_pos _).le
                  calc |G p| * (|Real.exp (-A u.toNNReal p)|
                        * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                            - c u.toNNReal p * ψ (Z u.toNNReal p)|)
                      = (|G p| * |Real.exp (-A u.toNNReal p)|)
                          * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                              - c u.toNNReal p * ψ (Z u.toNNReal p)| := by ring
                    _ ≤ (max B 0 * Real.exp (2 * Cc * u))
                          * ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K) :=
                        mul_le_mul h1 hdiff (abs_nonneg _)
                          (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
                    _ = _ := by ring
                _ = Cu := by dsimp [Cu]; ring
          have hZmeas : Measurable fun p : Samp U N => Z u.toNNReal p :=
            (hS.adapted u.toNNReal).mono (VPFPChaos.Dynkin.filt_le _) le_rfl
          have hAmeas : Measurable fun p : Samp U N => A u.toNNReal p :=
            (hAad u.toNNReal).mono (VPFPChaos.Dynkin.filt_le _) le_rfl
          have hcmeas : Measurable fun p : Samp U N => c u.toNNReal p := by
            have hp : Measurable fun p : Samp U N => (u.toNNReal, p) :=
              measurable_const.prodMk measurable_id
            exact hcm.comp hp
          have hbmeas : Measurable fun p : Samp U N => b u.toNNReal p := by
            have hp : Measurable fun p : Samp U N => (u.toNNReal, p) :=
              measurable_const.prodMk measurable_id
            exact hS.b_meas.comp hp
          have hgenmeas : Measurable fun p : Samp U N =>
              genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) := by
            have hp : Measurable fun p : Samp U N => (((u.toNNReal : ℝ≥0) : ℝ), p) :=
              measurable_const.prodMk measurable_id
            have hcomp := hjointGen.comp hp
            change Measurable fun p : Samp U N =>
              genK σ ψ (Z (((u.toNNReal : ℝ≥0) : ℝ).toNNReal) p)
                (b (((u.toNNReal : ℝ≥0) : ℝ).toNNReal) p) at hcomp
            simpa only [Real.toNNReal_coe] using hcomp
          have hψmeas : Measurable fun p : Samp U N => ψ (Z u.toNNReal p) :=
            hψcont.measurable.comp hZmeas
          have hf1meas : Measurable fun p : Samp U N =>
              G p * (Real.exp (-A u.toNNReal p) *
                (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                  - c u.toNNReal p * ψ (Z u.toNNReal p))) :=
            hGamb.mul ((Real.measurable_exp.comp hAmeas.neg).mul
              (hgenmeas.sub (hcmeas.mul hψmeas)))
          have hf2meas : Measurable fun p : Samp U N =>
              G p * (Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p)) :=
            hGamb.mul ((Real.measurable_exp.comp hAmeas.neg).mul hψmeas)
          have hint1 : Integrable (fun p : Samp U N =>
              G p * (Real.exp (-A u.toNNReal p) *
                (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                  - c u.toNNReal p * ψ (Z u.toNNReal p))))
              (Pr (N := N) ν W) :=
            Integrable.of_bound hf1meas.aestronglyMeasurable Cu
              (ae_of_all _ fun p => hfun1_bound p)
          have hfun2_bound : ∀ p : Samp U N,
              ‖G p * (Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p))‖
                ≤ Real.exp (2 * Cc * u) * (max B 0 * K) := by
            intro p
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hψb := hψ.bound0 (Z u.toNNReal p)
            calc |G p| * (|Real.exp (-A u.toNNReal p)| * |ψ (Z u.toNNReal p)|)
                ≤ max B 0 * (Real.exp (2 * Cc * u) * K) := by
                  have h1 : |G p| * |Real.exp (-A u.toNNReal p)|
                      ≤ max B 0 * Real.exp (2 * Cc * u) :=
                    mul_le_mul (hG_u p) (hexp_u p) (abs_nonneg _)
                      (le_max_right _ _)
                  have h2 : |Real.exp (-A u.toNNReal p)| * |ψ (Z u.toNNReal p)|
                      ≤ Real.exp (2 * Cc * u) * K :=
                    mul_le_mul (hexp_u p) hψb (abs_nonneg _) (Real.exp_pos _).le
                  calc |G p| * (|Real.exp (-A u.toNNReal p)| * |ψ (Z u.toNNReal p)|)
                      = (|G p| * |Real.exp (-A u.toNNReal p)|)
                          * |ψ (Z u.toNNReal p)| := by ring
                    _ ≤ (max B 0 * Real.exp (2 * Cc * u)) * K :=
                        mul_le_mul h1 hψb (abs_nonneg _)
                          (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
                    _ = max B 0 * (Real.exp (2 * Cc * u) * K) := by ring
                _ = Real.exp (2 * Cc * u) * (max B 0 * K) := by ring
          have hint2 : Integrable (fun p : Samp U N =>
              G p * (Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p)))
              (Pr (N := N) ν W) :=
            Integrable.of_bound hf2meas.aestronglyMeasurable
              (Real.exp (2 * Cc * u) * (max B 0 * K))
              (ae_of_all _ fun p => hfun2_bound p)
          dsimp only [H0R, Fr]
          rw [← integral_const_mul, ← integral_sub hint1 (hint2.const_mul Cc)]
  -- Applying the integrating-factor lemma on `[s, t]`.
  let rlen : ℝ := (t : ℝ) - (s : ℝ)
  have hrlen : 0 ≤ rlen := sub_nonneg.mpr (by exact_mod_cast hst)
  let Ftilde : ℝ → ℝ := fun a => FdR ((s : ℝ) + a)
  let Htilde : ℝ → ℝ := fun a => HdFun ((s : ℝ) + a)
  have hHtilde_meas : Measurable Htilde :=
    hHdFun_meas.comp (measurable_const.add measurable_id)
  have hHtilde_le : (fun a : ℝ => ‖Htilde a‖) ≤ᵐ[volume.restrict (Set.uIoc 0 rlen)]
      (fun _ => R) := by
    filter_upwards [ae_restrict_mem (measurableSet_uIoc (a := (0 : ℝ)) (b := rlen))]
      with a ha
    rw [Set.uIoc_of_le hrlen] at ha
    have hu_mem : (s : ℝ) + a ∈ Set.uIoc (s : ℝ) (t : ℝ) := by
      rw [Set.uIoc_of_le (by exact_mod_cast hst)]
      constructor
      · linarith [ha.1]
      · linarith [ha.2, rlen]
    have hboundp : ∀ p : Samp U N, ‖Jd ((s : ℝ) + a) p‖ ≤ R :=
      fun p => hRbound ((s : ℝ) + a) hu_mem p
    have hprob : IsProbabilityMeasure (Pr (N := N) ν W) := inferInstance
    have h := norm_integral_le_of_norm_le_const
      (μ := Pr (N := N) ν W)
      (f := fun p : Samp U N => Jd ((s : ℝ) + a) p)
      (ae_of_all _ fun p => hboundp p)
    have hreal : (Pr (N := N) ν W).real Set.univ = 1 := by
      simp [Measure.real, measure_univ]
    rw [hreal, mul_one] at h
    exact h
  have hHtilde_int : IntervalIntegrable Htilde volume 0 rlen := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := R))
      (hHtilde_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    exact hHtilde_le
  have hFtilde : ∀ a ∈ Icc (0 : ℝ) rlen,
      Ftilde a = Ftilde 0 + ∫ τ in (0 : ℝ)..a, Htilde τ := by
    intro a ha
    have hs_a0 : 0 ≤ (s : ℝ) + a := add_nonneg s.2 ha.1
    let rNN : ℝ≥0 := ⟨(s : ℝ) + a, hs_a0⟩
    have hsr : s ≤ rNN := by
      change (s : ℝ) ≤ (s : ℝ) + a
      linarith [ha.1]
    have hrt : rNN ≤ t := by
      change (s : ℝ) + a ≤ (t : ℝ)
      linarith [ha.2, rlen]
    have hFda := hFd_eq_any rNN hsr hrt
    have hFd_r : FdR (rNN : ℝ) = Ftilde a := by rfl
    have hrNN_coe : (rNN : ℝ) = (s : ℝ) + a := by rfl
    have hFd_s : FdR (s : ℝ) = Ftilde 0 := by
      dsimp [Ftilde]
      rw [add_zero]
    have hcomp := intervalIntegral.integral_comp_add_right (f := HdFun) (d := (s : ℝ))
      (a := (0 : ℝ)) (b := a)
    have hHtilde_eq : (∫ τ in (0 : ℝ)..a, Htilde τ) =
        ∫ u in (s : ℝ)..((s : ℝ) + a), HdFun u := by
      have hfun : (fun τ : ℝ => Htilde τ) = fun τ : ℝ => HdFun (τ + (s : ℝ)) := by
        funext τ
        dsimp [Htilde]
        rw [add_comm]
      rw [hfun, hcomp]
      simp only [zero_add]
      rw [add_comm a (s : ℝ)]
    calc Ftilde a = FdR (s : ℝ) + (FdR (rNN : ℝ) - FdR (s : ℝ)) := by
          rw [hFd_r]; ring
      _ = FdR (s : ℝ) + ∫ u in (s : ℝ)..(rNN : ℝ), HdFun u := by rw [hFda]
      _ = Ftilde 0 + ∫ u in (s : ℝ)..((s : ℝ) + a), HdFun u := by
          rw [hFd_s, hrNN_coe]
      _ = Ftilde 0 + ∫ τ in (0 : ℝ)..a, Htilde τ := by rw [hHtilde_eq]
  have hprim := trkX2_exp_mul_primitive (r := rlen) (b := Cc) (F0 := Ftilde 0)
    (F := Ftilde) (H := Htilde) hrlen hHtilde_int hFtilde
  -- Simplify the left side of the primitive identity.
  have hFtilde_rlen : Ftilde rlen = FdR (t : ℝ) := by
    dsimp [Ftilde, rlen]
    congr 1
    ring
  have hFtilde_zero : Ftilde 0 = FdR (s : ℝ) := by
    dsimp [Ftilde]
    rw [add_zero]
  have hLHSprim : Real.exp (Cc * rlen) * Ftilde rlen - Ftilde 0 =
      Real.exp (-Cc * (s : ℝ)) * (Fr (t : ℝ) - Fr (s : ℝ)) := by
    rw [hFtilde_rlen, hFtilde_zero, hFd_eq_exp (t : ℝ) t.2, hFd_eq_exp (s : ℝ) s.2]
    rw [show Cc * rlen = Cc * (t : ℝ) - Cc * (s : ℝ) by dsimp [rlen]; ring]
    calc Real.exp (Cc * (t : ℝ) - Cc * (s : ℝ))
          * (Real.exp (-Cc * (t : ℝ)) * Fr (t : ℝ)) - Real.exp (-Cc * (s : ℝ)) * Fr (s : ℝ)
        = (Real.exp (Cc * (t : ℝ) - Cc * (s : ℝ))
            * Real.exp (-Cc * (t : ℝ))) * Fr (t : ℝ)
            - Real.exp (-Cc * (s : ℝ)) * Fr (s : ℝ) := by ring
      _ = Real.exp (-Cc * (s : ℝ)) * Fr (t : ℝ)
            - Real.exp (-Cc * (s : ℝ)) * Fr (s : ℝ) := by
          congr 2
          rw [← Real.exp_add]
          congr 1
          ring
      _ = Real.exp (-Cc * (s : ℝ)) * (Fr (t : ℝ) - Fr (s : ℝ)) := by ring
  -- Simplify the right side of the primitive identity.
  have hRHSprim : (∫ a in (0 : ℝ)..rlen,
        Real.exp (Cc * a) * (Htilde a + Cc * Ftilde a)) =
      Real.exp (-Cc * (s : ℝ)) * ∫ u in (s : ℝ)..(t : ℝ), H0R u := by
    have hcongr : (∫ a in (0 : ℝ)..rlen,
          Real.exp (Cc * a) * (Htilde a + Cc * Ftilde a)) =
        ∫ a in (0 : ℝ)..rlen,
          Real.exp (-Cc * (s : ℝ)) * H0R ((s : ℝ) + a) := by
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [Set.uIcc_of_le hrlen] at ha
      have ha0 : 0 ≤ a := le_trans (by norm_num) ha.1
      have hsa0 : 0 ≤ (s : ℝ) + a := add_nonneg s.2 ha0
      have hHtilde_val : Htilde a = Real.exp (-Cc * ((s : ℝ) + a)) *
          (H0R ((s : ℝ) + a) - Cc * Fr ((s : ℝ) + a)) := by
        dsimp [Htilde, HdFun]
        exact hJd_integral ((s : ℝ) + a) hsa0
      have hFtilde_val : Ftilde a = Real.exp (-Cc * ((s : ℝ) + a)) * Fr ((s : ℝ) + a) := by
        dsimp [Ftilde]
        exact hFd_eq_exp ((s : ℝ) + a) hsa0
      rw [hHtilde_val, hFtilde_val]
      have hexp : Real.exp (Cc * a) * Real.exp (-Cc * ((s : ℝ) + a)) =
          Real.exp (-Cc * (s : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (Cc * a) * (Real.exp (-Cc * ((s : ℝ) + a)) *
              (H0R ((s : ℝ) + a) - Cc * Fr ((s : ℝ) + a))
            + Cc * (Real.exp (-Cc * ((s : ℝ) + a)) * Fr ((s : ℝ) + a)))
          = (Real.exp (Cc * a) * Real.exp (-Cc * ((s : ℝ) + a)))
              * H0R ((s : ℝ) + a) := by ring
        _ = Real.exp (-Cc * (s : ℝ)) * H0R ((s : ℝ) + a) := by rw [hexp]
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right (f := H0R) (d := (s : ℝ))
      (a := (0 : ℝ)) (b := rlen)
    have hfun : (fun a : ℝ => H0R ((s : ℝ) + a)) = fun a : ℝ => H0R (a + (s : ℝ)) := by
      funext a; rw [add_comm]
    rw [hfun, hcomp]
    have hsum : (0 : ℝ) + (s : ℝ) = (s : ℝ) ∧ rlen + (s : ℝ) = (t : ℝ) := by
      constructor
      · ring
      · dsimp [rlen]; ring
    rw [hsum.1, hsum.2]
  have hFr_diff : Fr (t : ℝ) - Fr (s : ℝ) =
      ∫ u in (s : ℝ)..(t : ℝ), H0R u := by
    have h := hprim
    rw [hLHSprim, hRHSprim] at h
    have hpos : 0 < Real.exp (-Cc * (s : ℝ)) := Real.exp_pos _
    exact mul_left_cancel₀ (ne_of_gt hpos) h
  -- Final swap from `H0R` to the statement's expectation of the time integral.
  simpa only [Fr, H0R, Real.toNNReal_coe] using hFr_diff

end VPFPChaos.Tracking.X2
