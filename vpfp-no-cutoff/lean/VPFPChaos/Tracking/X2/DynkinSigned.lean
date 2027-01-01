module

public import VPFPChaos.Tracking.X2.DynkinSignedFactor

/-!
# X2: killed Dynkin formula for signed bounded rates on an unstopped system

The Part C killed Dynkin formula `dynkin_killed` assumes a nonnegative killing rate.
On a system stopped only at `⊤` (no random stopping time, so the cumulative rate is
shifted by a deterministic multiple of `t`), a bounded signed rate can be reduced to
the nonnegative case by adding a constant `Cc`.  The shift is removed with the
integrating-factor identity, whose two halves live in `DynkinSignedInterval.lean` and
`DynkinSignedFactor.lean`; this file performs the final time-probability Fubini swap
and derives the exponential-martingale consequence.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- **Signed killed Dynkin identity on an unstopped system.**
For a `StoppedSys` with stop `⊤` and a bounded measurable signed rate `c` with
cumulative `A = ∫ c`, the exponentially weighted expectation satisfies the same
Dynkin identity as in the nonnegative case. -/
theorem trkX2_dynkin_killed_signed_top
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
    {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W)
      - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W)
    = ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ), Real.exp (-A u.toNNReal p) *
        (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
          - c u.toNNReal p * ψ (Z u.toNNReal p))) ∂(Pr ν W) := by
  haveI := hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (Pr (N := N) ν W) := inferInstance
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  obtain ⟨hgenBd, hAbound, hAcont, hHd_meas, hR_bound, hFd⟩ :=
    trkX2_shifted_dynkin_interval hW hS hσ hψ hCc hcm hcb hAdef hAad hst hG hB
  let Fr : ℝ → ℝ := fun u =>
    ∫ p, G p * (Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p)) ∂(Pr (N := N) ν W)
  let H0R : ℝ → ℝ := fun u =>
    ∫ p, G p * (Real.exp (-A u.toNNReal p) *
      (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - c u.toNNReal p * ψ (Z u.toNNReal p))) ∂(Pr (N := N) ν W)
  let R : ℝ := Real.exp (2 * Cc * (t : ℝ)) *
    (max B 0 * ((k : ℝ) * K * (M + C + 3 * |σ|) + 2 * Cc * K))
  have hFr_diff : Fr (t : ℝ) - Fr (s : ℝ) =
      ∫ u in (s : ℝ)..(t : ℝ), H0R u := by
    have h := trkX2_factor_identity hW hS hσ hψ hCc hcm hcb hAdef hAad hst hG hB
      hgenBd hAbound hHd_meas hR_bound hFd
    simpa only [Fr, H0R, Real.toNNReal_coe] using h
  have hGamb : Measurable G := hG.mono (VPFPChaos.Dynkin.filt_le s) le_rfl
  have hjointGen : Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2) :=
    measurable_jointGen hS hψ
  have hjointZ : Measurable fun q : ℝ × Samp U N => Z q.1.toNNReal q.2 :=
    measurable_jointZ hS
  have hψcont : Continuous ψ := hψ.contDiff.continuous
  have hjointψ : Measurable fun q : ℝ × Samp U N => ψ (Z q.1.toNNReal q.2) :=
    hψcont.measurable.comp hjointZ
  let J0 : ℝ → Samp U N → ℝ := fun u p =>
    G p * (Real.exp (-A u.toNNReal p) *
      (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - c u.toNNReal p * ψ (Z u.toNNReal p)))
  have hExpA : ∀ (p : Samp U N) (r : ℝ≥0), r ≤ t →
      |Real.exp (-A r p)| ≤ Real.exp (2 * Cc * (t : ℝ)) := by
    intro p r hr
    have h1 := hAbound p r
    have habs : |A r p| ≤ 2 * Cc * (t : ℝ) := by
      calc |A r p| ≤ Cc * (r : ℝ) := h1
        _ ≤ Cc * (t : ℝ) := by
            have hc0 : 0 ≤ Cc := hCc
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hc0
        _ ≤ 2 * Cc * (t : ℝ) := by
            have hct : 0 ≤ Cc * (t : ℝ) := mul_nonneg hCc t.2
            linarith
    calc |Real.exp (-A r p)|
        = Real.exp (-A r p) := abs_of_pos (Real.exp_pos _)
      _ ≤ Real.exp |A r p| := Real.exp_le_exp.mpr (neg_le_abs _)
      _ ≤ Real.exp (2 * Cc * (t : ℝ)) := Real.exp_le_exp.mpr habs
  have hR0bound : ∀ u ∈ Set.uIoc (s : ℝ) (t : ℝ), ∀ p : Samp U N,
      ‖J0 u p‖ ≤ R := by
    intro u hu p
    rw [Set.uIoc_of_le (by exact_mod_cast hst)] at hu
    have hu0 : 0 ≤ u := le_trans (by exact_mod_cast s.2) hu.1.le
    have hut : u ≤ (t : ℝ) := hu.2
    have hutNN : u.toNNReal ≤ t := by
      have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu0
      have : (u.toNNReal : ℝ) ≤ (t : ℝ) := by rw [hcoe]; exact hut
      exact NNReal.coe_le_coe.mp this
    have hG : |G p| ≤ max B 0 := (hB p).trans (le_max_left _ _)
    have hgen := hgenBd p u.toNNReal
    have hcψ : |c u.toNNReal p * ψ (Z u.toNNReal p)| ≤ Cc * K := by
      rw [abs_mul]
      exact mul_le_mul (hcb _ _) (hψ.bound0 _) (abs_nonneg _) hCc
    have hdiff : |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - c u.toNNReal p * ψ (Z u.toNNReal p)|
        ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + 2 * Cc * K := by
      have h1 : (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K
          ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + 2 * Cc * K := by
        have : 0 ≤ Cc * K := mul_nonneg hCc hK0
        linarith
      exact (abs_sub _ _).trans (add_le_add hgen hcψ |>.trans (by linarith))
    have hexp := hExpA p u.toNNReal hutNN
    rw [Real.norm_eq_abs]
    dsimp [J0]
    rw [abs_mul, abs_mul]
    have h1 : |G p| * |Real.exp (-A u.toNNReal p)|
        ≤ max B 0 * Real.exp (2 * Cc * (t : ℝ)) :=
      mul_le_mul hG hexp (abs_nonneg _) (le_trans (abs_nonneg _) hG)
    calc |G p| * (|Real.exp (-A u.toNNReal p)|
          * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)|)
        = (|G p| * |Real.exp (-A u.toNNReal p)|)
            * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)| := by ring
      _ ≤ (max B 0 * Real.exp (2 * Cc * (t : ℝ)))
            * ((k : ℝ) * K * (M + C + 3 * |σ|) + 2 * Cc * K) :=
          mul_le_mul h1 hdiff (abs_nonneg _)
            (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
      _ = R := by ring
  have hJ0_int : Integrable (Function.uncurry J0)
      ((volume.restrict (Set.uIoc (s : ℝ) (t : ℝ))).prod (Pr (N := N) ν W)) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.uIoc (s : ℝ) (t : ℝ))) := by
      rw [isFiniteMeasure_restrict, Real.volume_uIoc]
      simp
    have hJ0meas : Measurable fun q : ℝ × Samp U N => J0 q.1 q.2 := by
      have hpair : Measurable fun q : ℝ × Samp U N => (q.1.toNNReal, q.2) :=
        (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
      have hA0 : Measurable fun q : ℝ × Samp U N => A q.1.toNNReal q.2 := by
        have hp : Measurable fun q : ℝ × Samp U N => (q.1.toNNReal, q.2) := hpair
        -- A is adapted; its joint measurability follows from continuity in time.
        have hcont : ∀ p : Samp U N, Continuous fun u : ℝ => A u.toNNReal p :=
          fun p => (hAcont p).comp continuous_real_toNNReal
        have hmeas_t : ∀ t : ℝ, Measurable fun p : Samp U N => A t.toNNReal p :=
          fun t => (hAad t.toNNReal).mono (VPFPChaos.Dynkin.filt_le _) le_rfl
        have hJ := measurable_uncurry_of_continuous_of_measurable
          (u := fun (u : ℝ) (p : Samp U N) => A u.toNNReal p) hcont hmeas_t
        change Measurable (fun q : ℝ × Samp U N => A q.1.toNNReal q.2) at hJ
        exact hJ
      have hc0 : Measurable fun q : ℝ × Samp U N => c q.1.toNNReal q.2 := by
        -- `c` composed with `(q.1.toNNReal, q.2)`
        have hp : Measurable fun q : ℝ × Samp U N => (q.1.toNNReal, q.2) := hpair
        exact hcm.comp hp
      -- The remaining factors are measurable by the same arguments as for `Jd`.
      have hGq : Measurable fun q : ℝ × Samp U N => G q.2 := hGamb.comp measurable_snd
      have hgenq : Measurable fun q : ℝ × Samp U N =>
          genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2) := hjointGen
      have hψq : Measurable fun q : ℝ × Samp U N => ψ (Z q.1.toNNReal q.2) := hjointψ
      exact hGq.mul ((Real.measurable_exp.comp hA0.neg).mul
        (hgenq.sub (hc0.mul hψq)))
    have hae : ∀ᵐ q ∂((volume.restrict (Set.uIoc (s : ℝ) (t : ℝ))).prod
        (Pr (N := N) ν W)), ‖Function.uncurry J0 q‖ ≤ R := by
      have hsec : MeasurableSet {q : ℝ × Samp U N | q.1 ∈ Set.uIoc (s : ℝ) (t : ℝ)} :=
        measurableSet_uIoc.preimage measurable_fst
      have hmem : ∀ᵐ q ∂((volume.restrict (Set.uIoc (s : ℝ) (t : ℝ))).prod
          (Pr (N := N) ν W)), q.1 ∈ Set.uIoc (s : ℝ) (t : ℝ) := by
        refine (Measure.ae_prod_mem_iff_ae_ae_mem hsec).mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
        exact ae_of_all _ fun y => hx
      filter_upwards [hmem] with q hq
      exact hR0bound q.1 hq q.2
    exact Integrable.of_bound hJ0meas.aestronglyMeasurable R hae
  have hRHS_eq : (∫ u in (s : ℝ)..(t : ℝ), H0R u) =
      ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ), Real.exp (-A u.toNNReal p) *
        (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
          - c u.toNNReal p * ψ (Z u.toNNReal p))) ∂(Pr (N := N) ν W) := by
    have hswap0 := intervalIntegral_integral_swap (a := (s : ℝ)) (b := (t : ℝ))
      (μ := Pr (N := N) ν W) (f := J0) hJ0_int
    have hH0R : (fun u : ℝ => H0R u) = fun u : ℝ => ∫ p, J0 u p ∂(Pr (N := N) ν W) := by
      funext u
      rfl
    rw [hH0R, hswap0]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
  have hFr_nn : ∀ r : ℝ≥0, Fr (r : ℝ) =
      ∫ p, G p * (Real.exp (-A r p) * ψ (Z r p)) ∂(Pr (N := N) ν W) := by
    intro r
    dsimp [Fr]
    rw [Real.toNNReal_coe]
  have hLHS_final :
      (∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr (N := N) ν W))
        - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr (N := N) ν W)
        = Fr (t : ℝ) - Fr (s : ℝ) := by
    rw [hFr_nn t, hFr_nn s]
  rw [hLHS_final, hFr_diff, hRHS_eq]


/-- Exponential-martingale consequence: if the signed rate `c` reproduces the generator
of the bounded test function `ψ` along the path, then `exp(-A) ψ` has constant
`G`-weighted expectation in time. -/
theorem trkX2_dynkin_killed_signed_top_eq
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
    (hgen : ∀ (u : ℝ≥0) (p : Samp U N),
      genK σ ψ (Z u p) (b u p) = c u p * ψ (Z u p))
    {s t : ℝ≥0} (hst : s ≤ t)
    {G : Samp U N → ℝ} (hG : Measurable[VPFPChaos.Dynkin.filt (U := U) (N := N) s] G)
    {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W)
      = ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W) := by
  have h := trkX2_dynkin_killed_signed_top hW hS hσ hψ hCc hcm hcb hAdef hAad hst hG hB
  have hzero : (∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ), Real.exp (-A u.toNNReal p) *
        (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
          - c u.toNNReal p * ψ (Z u.toNNReal p))) ∂(Pr ν W)) = 0 := by
    have hfun : (fun p : Samp U N =>
        G p * (∫ u in (s : ℝ)..(t : ℝ), Real.exp (-A u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - c u.toNNReal p * ψ (Z u.toNNReal p)))) = fun _ => 0 := by
      funext p
      have hinner : (∫ u in (s : ℝ)..(t : ℝ), Real.exp (-A u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - c u.toNNReal p * ψ (Z u.toNNReal p))) = 0 := by
        have hz : (fun u : ℝ => Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p))) = fun _ => 0 := by
          funext u
          rw [hgen u.toNNReal p, sub_self, mul_zero]
        rw [hz]
        simp
      rw [hinner, mul_zero]
    rw [hfun]
    simp
  rw [hzero] at h
  exact sub_eq_zero.mp h

end VPFPChaos.Tracking.X2