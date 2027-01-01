module

public import VPFPChaos.Tracking.A4.GaussCubic
public import VPFPChaos.Tracking.A4.A4U2Reduction

/-!
# A4 U2 input: reduction to an endpoint density bound

The averaged-kernel `U₂` input `trkA4_KernelU2Input` asks for a uniform bound on
`∫_W (a + |y - X_t(z,w)|)^{-3} dW(w)` in the regime `a² ≤ ν (t - s)³`.  This file
isolates the endpoint density statement `trkA4_EndpointDensityBound`:
the law of the terminal position of the reference flow has a density bounded by
`C (ν (t-s)³)^{-3/2}`.  Assuming that statement, the general cubic-kernel bound
`trkA4_lintegral_density_cubic_le` gives `trkA4_KernelU2Input` with explicit constant
`C · (4π C + 1) (e + 1)`.  The remaining analytic obligation is the bounded-density
estimate for the endpoint law of the kinetic flow with bounded Lipschitz field.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal RealInnerProductSpace
open VPFPChaos.Tracking.Interface

/-- Endpoint density bound for the reference flow: for every bounded measurable
Lipschitz field `E`, Wiener measure `W` and reference flow `Φ`, the terminal position
`X_t(z,w)` has a density on `Pos` bounded by `C (ν (t-s)³)^{-3/2}`. -/
def trkA4_EndpointDensityBound : Prop :=
  ∀ (T C₀ : ℝ), 0 < T → 0 ≤ C₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
        ∀ (s t : ℝ), 0 ≤ s → s < t → t ≤ T →
        ∀ (z : Phase) (_y : Pos),
          ∃ ρ : Pos → ℝ,
            Measurable ρ ∧
            (∀ x : Pos, 0 ≤ ρ x) ∧
            (∀ x : Pos, ρ x ≤ C * (ν * (t - s) ^ 3) ^ (-(3 / 2 : ℝ))) ∧
            W.map (fun w : C(ℝ≥0, Pos) => (trkA4_end Φ w s t z).1) =
              volume.withDensity (fun x : Pos => ENNReal.ofReal (ρ x))

/-- The endpoint position is a.e. measurable from the A4 flow measurability. -/
lemma trkA4_end_fst_aemeasurable {ν T : ℝ} {E : ℝ → Pos → Pos}
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (z : Phase) :
    AEMeasurable (fun w : C(ℝ≥0, Pos) => (trkA4_end Φ w s t z).1) W := by
  have h1 : AEMeasurable (fun w : C(ℝ≥0, Pos) => (Φ s t z w) t) W :=
    hΦ.aemeasurable s t hs hst htT z
  exact continuous_fst.measurable.comp_aemeasurable h1

/-- Power identity: `(ν h³)^{-3/2} = (√(ν h³))^{-3}`. -/
lemma trkA4_rpow_neg_three_halves_eq {ν h : ℝ} (hν : 0 < ν) (hh : 0 < h) :
    (ν * h ^ 3) ^ (-(3 / 2 : ℝ)) =
      1 / (Real.sqrt (ν * h ^ 3)) ^ 3 := by
  have hbase : 0 ≤ ν * h ^ 3 := by positivity
  have hσ3 : (Real.sqrt (ν * h ^ 3)) ^ 3 = (ν * h ^ 3) ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num,
      Real.rpow_mul hbase, ← Real.sqrt_eq_rpow]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.rpow_neg hbase, ← hσ3]
  norm_num [one_div]

/-- **Exact reduction.** An endpoint density bound for the reference flow implies the
averaged cubic-kernel input `trkA4_KernelU2Input`, hence the frozen second `U` branch. -/
theorem trkA4_kernelU2Input_of_endpointDensityBound
    (hD : trkA4_EndpointDensityBound) : trkA4_KernelU2Input := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  let Cb : ℝ := max C₀ 0
  have hCb0 : 0 ≤ Cb := le_max_right _ _
  obtain ⟨CD, hCDpos, hCD⟩ := hD T Cb hT hCb0
  let K : ℝ := (4 * Real.pi * CD + 1) * (Real.exp 1 + 1)
  have hKpos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hKpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT s hs hst hreg z
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  let a : ℝ := trkA4_a N
  have ha : 0 < a := trkA4_a_pos hN
  have hh : 0 < t - s := sub_pos.mpr hst
  let σ : ℝ := Real.sqrt (ν * (t - s) ^ 3)
  have hσpos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = ν * (t - s) ^ 3 := Real.sq_sqrt (by positivity)
  have ha_le_σ : a ≤ σ := by
    have ha2 : a ^ 2 ≤ σ ^ 2 := by rw [hσ_sq]; exact hreg
    nlinarith [ha.le, hσpos.le]
  -- apply the endpoint density bound with the nonnegative bound `Cb`
  have hE_bdd' : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ Cb :=
    fun r hr x => (hE_bdd r hr x).trans (le_max_left _ _)
  have hE_lip' : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ Cb * ‖x - y‖ := by
    intro r hr x y
    exact (hE_lip r hr x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨ρ, hρm, hρnn, hρb, hlaw⟩ :=
    hCD ν hν hν1 E hE_meas hE_bdd' hE_lip' W hW Φ hΦ s t hs hst htT z y
  -- rewrite the density bound at `σ = √(ν (t-s)³)`
  have hpow_eq := trkA4_rpow_neg_three_halves_eq hν hh
  have hρb' : ∀ x : Pos, ρ x ≤ CD / σ ^ 3 := by
    intro x
    have hx := hρb x
    rw [hpow_eq] at hx
    simpa [σ, one_div, div_eq_mul_inv] using hx
  -- the pushforward measure is a probability, so `∫⁻ ρ = 1`
  have hX_ae : AEMeasurable (fun w : C(ℝ≥0, Pos) =>
      (trkA4_end Φ w s t z).1) W :=
    trkA4_end_fst_aemeasurable hΦ hs hst.le htT z
  have hmass_eq : (∫⁻ x : Pos, ENNReal.ofReal (ρ x) ∂volume) = 1 := by
    have hprob : IsProbabilityMeasure
        (W.map (fun w : C(ℝ≥0, Pos) => (trkA4_end Φ w s t z).1)) := by
      refine ⟨?_⟩
      rw [Measure.map_apply_of_aemeasurable hX_ae MeasurableSet.univ]
      simp [hW.isProbabilityMeasure.measure_univ]
    have huniv := hprob.measure_univ
    rw [hlaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    exact huniv
  have hmass : (∫⁻ x : Pos, ENNReal.ofReal (ρ x) ∂volume) ≤ 1 := by rw [hmass_eq]
  -- the cubic-kernel integral bound for this density
  have hρmeas : Measurable (fun x : Pos => ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρm
  have hdens_bound := trkA4_lintegral_density_cubic_le hσpos a ha y ρ hρm hρnn
    (C₀ := CD) hCDpos.le hρb' hmass
  -- the terminal-position law integral is bounded by the density integral
  let Xfun : C(ℝ≥0, Pos) → Pos := fun w => (trkA4_end Φ w s t z).1
  let fw : C(ℝ≥0, Pos) → ℝ := fun w => (a + ‖y - Xfun w‖) ^ (-(3 : ℝ))
  have hfw_meas : AEMeasurable fw W := by
    have hnorm_cont : Continuous (fun x : Pos => a + ‖y - x‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    have hkcont : Continuous (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) :=
      hnorm_cont.rpow_const (fun x => Or.inl (ne_of_gt (by
        have := norm_nonneg (y - x); linarith)))
    exact hkcont.measurable.comp_aemeasurable hX_ae
  have hfw_int : Integrable fw W := by
    refine Integrable.of_bound hfw_meas.aestronglyMeasurable (a ^ (-(3 : ℝ))) ?_
    filter_upwards with w
    have hb : 0 ≤ a + ‖y - Xfun w‖ := by
      have := norm_nonneg (y - Xfun w); linarith
    have hnn : 0 ≤ (a + ‖y - Xfun w‖) ^ (-(3 : ℝ)) := Real.rpow_nonneg hb _
    have hle : (a + ‖y - Xfun w‖) ^ (-(3 : ℝ)) ≤ a ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith [norm_nonneg (y - Xfun w)]) (by norm_num)
    rw [Real.norm_eq_abs]
    change |(a + ‖y - Xfun w‖) ^ (-(3 : ℝ))| ≤ a ^ (-(3 : ℝ))
    rw [abs_of_nonneg hnn]
    exact hle
  have hfw_nn : ∀ w, 0 ≤ fw w := fun w =>
    Real.rpow_nonneg (by have := norm_nonneg (y - Xfun w); linarith) _
  have hofReal_int : ENNReal.ofReal (∫ w : C(ℝ≥0, Pos), fw w ∂W) =
      ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (fw w) ∂W :=
    ofReal_integral_eq_lintegral_ofReal hfw_int (Filter.Eventually.of_forall hfw_nn)
  have hmap_int : (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (fw w) ∂W) =
      ∫⁻ x : Pos, ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂
        (W.map Xfun) := by
    have hkmeas : Measurable (fun x : Pos => ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)))) := by
      have hnorm_cont : Continuous (fun x : Pos => a + ‖y - x‖) :=
        continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
      have hkcont : Continuous (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) :=
        hnorm_cont.rpow_const (fun x => Or.inl (ne_of_gt (by
          have := norm_nonneg (y - x); linarith)))
      exact ENNReal.measurable_ofReal.comp hkcont.measurable
    rw [lintegral_map' (hkmeas.aemeasurable) hX_ae]
  have hdensity_int : (∫⁻ x : Pos,
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂(W.map Xfun)) =
      ∫⁻ x : Pos,
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x) ∂volume := by
    rw [hlaw, lintegral_withDensity_eq_lintegral_mul _ hρmeas
      (((by fun_prop : Measurable (fun x : Pos =>
        (a + ‖y - x‖) ^ (-(3 : ℝ))))).ennreal_ofReal)]
    apply lintegral_congr
    intro x
    rw [Pi.mul_apply, mul_comm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by have := norm_nonneg (y - x); linarith) _)]
  -- compare the explicit upper bound with the frozen target
  have hlog_le : Real.log (Real.exp 1 + σ / a) ≤
      (Real.exp 1 + 1) * (σ / a) ^ 2 := by
    have hu1 : 1 ≤ σ / a := (one_le_div ha).mpr ha_le_σ
    have hu0 : 0 ≤ σ / a := by positivity
    have hlog1 : Real.log (Real.exp 1 + σ / a) ≤ Real.exp 1 + σ / a :=
      Real.log_le_self (by positivity)
    have h2 : σ / a ≤ (σ / a) ^ 2 := by nlinarith
    have h3 : Real.exp 1 ≤ Real.exp 1 * (σ / a) ^ 2 := by
      have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith [sq_nonneg (σ / a)]
    linarith
  have hreal_bound : ((4 * Real.pi * CD + 1) *
        Real.log (Real.exp 1 + σ / a)) / σ ^ 3 ≤
      K * (a ^ 2)⁻¹ / ((t - s) * Real.sqrt (ν * (t - s))) := by
    have hcoef : 0 < 4 * Real.pi * CD + 1 := by positivity
    have hsqrt_eq : (t - s) * Real.sqrt (ν * (t - s)) = σ := by
      let x : ℝ := (t - s) * Real.sqrt (ν * (t - s))
      have hx_nn : 0 ≤ x := mul_nonneg hh.le (Real.sqrt_nonneg _)
      have hsq : x ^ 2 = σ ^ 2 := by
        dsimp [x]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        dsimp [σ]
        rw [Real.sq_sqrt (by positivity)]
        ring
      have hfac : (x - σ) * (x + σ) = 0 := by nlinarith [hsq]
      have hsum_ne : x + σ ≠ 0 := ne_of_gt (by linarith)
      have hdiff : x - σ = 0 := by
        rcases mul_eq_zero.mp hfac with h | h
        · exact h
        · exact absurd h hsum_ne
      exact sub_eq_zero.mp hdiff
    rw [hsqrt_eq]
    have hstep1 : ((4 * Real.pi * CD + 1) *
          Real.log (Real.exp 1 + σ / a)) / σ ^ 3 ≤
        ((4 * Real.pi * CD + 1) * ((Real.exp 1 + 1) * (σ / a) ^ 2)) / σ ^ 3 := by
      gcongr
    have hstep2 : ((4 * Real.pi * CD + 1) *
          ((Real.exp 1 + 1) * (σ / a) ^ 2)) / σ ^ 3 =
        K * (a ^ 2)⁻¹ / σ := by
      dsimp [K]
      field_simp [ha.ne', hσpos.ne']
    exact hstep1.trans_eq hstep2
  -- chain the inequalities
  have hlintegral_le : (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (fw w) ∂W) ≤
      ENNReal.ofReal (K * (a ^ 2)⁻¹ / ((t - s) * Real.sqrt (ν * (t - s)))) := by
    rw [hmap_int, hdensity_int]
    exact hdens_bound.trans (ENNReal.ofReal_le_ofReal hreal_bound)
  have hresult : (∫ w : C(ℝ≥0, Pos), fw w ∂W) ≤
      K * (a ^ 2)⁻¹ / ((t - s) * Real.sqrt (ν * (t - s))) := by
    have hRnn : 0 ≤ K * (a ^ 2)⁻¹ / ((t - s) * Real.sqrt (ν * (t - s))) := by positivity
    have hof_le : ENNReal.ofReal (∫ w : C(ℝ≥0, Pos), fw w ∂W) ≤
        ENNReal.ofReal (K * (a ^ 2)⁻¹ / ((t - s) * Real.sqrt (ν * (t - s)))) := by
      rw [hofReal_int]
      exact hlintegral_le
    exact (ENNReal.ofReal_le_ofReal_iff hRnn).mp hof_le
  simpa [fw, Xfun, a] using hresult

/-- **Consequence for the frozen interface.** The endpoint density bound implies the
second `U` branch `trkA4_U2Branch` through the production reduction
`trkA4_U2Branch_of_kernelU2Input`. -/
theorem trkA4_U2Branch_of_endpointDensityBound
    (hD : trkA4_EndpointDensityBound) : trkA4_U2Branch :=
  trkA4_U2Branch_of_kernelU2Input (trkA4_kernelU2Input_of_endpointDensityBound hD)

end VPFPChaos.Tracking.A4
