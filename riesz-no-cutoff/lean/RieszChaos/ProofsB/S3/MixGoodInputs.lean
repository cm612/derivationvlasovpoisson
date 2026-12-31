module

public import RieszChaos.ProofsB.S3.MixGoodSetup
public import RieszChaos.ProofsB.S3.MixGoodQClose
public import RieszChaos.ProofsB.S3.MixGoodMMeanCond
public import RieszChaos.ProofsB.S3.MixGoodQTime
public import RieszChaos.ProofsB.S3.MixGoodCapF
public import RieszChaos.ProofsB.S3.MixGoodCapM
public import RieszChaos.ProofsB.S3.GoodS1Uniform
public import RieszChaos.ProofsB.S3.GoodRowDefs

/-!
# One-row S1/S2 inputs under the mixture law

The law `F N` is separated from the generating profile `g`: the S1 pointwise
bound is law-independent; the three conditional means are proved for the
sampling law `F N`; the two deterministic `eq:caps` bounds depend only on the
profile flow and its bounded-Lipschitz field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

/-- The one-row S1/S2 interface with the sampling law `F N` separated from
the profile `g` that generates the flow. -/
structure MixPredictionInputsRow (α T : ℝ) (g : ℝ → Phase → ℝ)
    (F : ℕ → ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (flow : IndependentVlasovFlow α T g) (row : ScalesRow) : Prop where
  q_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ Y W : Pos,
        ‖predictionQ α χ row N lval Y W‖ ≤
          C * (predictionRadius row N lval W + ‖Y‖) ^ (-α)
  q_close : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, ‖predictionQ α χ row N lval
            (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure (F N) t) ≤
        C * lval ^ (1 + (row.d : ℝ))
  M_mean : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, predictionM row N lval (position (ξ - z)) (velocity (ξ - z))
          ∂(vlasovMeasure (F N) t) ≤ C * (N : ℝ) ^ η
  Q_time_sq : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ s ∈ profileTimeInterval T, s + signH row N ∈ profileTimeInterval T →
    ∀ w' : Phase,
      ∫ w : Phase,
        (∫ u in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + u) 0 w) - position (flow.Φ (s + u) 0 w'))
              (velocity (flow.Φ (s + u) 0 w) - velocity (flow.Φ (s + u) 0 w'))‖)^2
        ∂(vlasovMeasure (F N) 0)
      ≤ C * (N : ℝ) ^ η * signH row N
  caps_force : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ s ∈ profileTimeInterval T, s + signH row N ∈ profileTimeInterval T →
    ∀ zi zk : Phase,
      ∫ u in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zk))
            (velocity (flow.Φ (s + u) s zi) - velocity (flow.Φ (s + u) s zk))‖
        ≤ C * lval ^ (-1 + (row.d : ℝ))
  caps_M : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lval : ℝ, IsS2Radius row N lval →
    ∀ s ∈ profileTimeInterval T, s + signH row N ∈ profileTimeInterval T →
    ∀ zi zk : Phase,
      ∫ u in (0 : ℝ)..(signH row N),
          predictionM row N lval
            (position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zk))
            (velocity (flow.Φ (s + u) s zi) - velocity (flow.Φ (s + u) s zk))
        ≤ C * lval ^ (-2 + (row.d : ℝ))

/-- Construct the mixture one-row S1/S2 inputs from the bundled mixture data. -/
theorem mixPredictionInputsRow_of_mixSetup {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ (flow : IndependentVlasovFlow α T g), flow.Φ = Φ →
      MixPredictionInputsRow α T g F χ flow row := by
  intro flow hΦ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q_norm (S1, law-independent)
    obtain ⟨C, hC0, hC⟩ := predictionQ_norm_le_bracket_uniform hS.hα hχ
    refine ⟨C, hC0, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN lval hS2 Y W
    have hl : 0 < lval := by
      rcases hS2 with hEq | hEq
      · rw [hEq]; exact signB_pos row hN
      · rw [hEq]; exact signBPrime_pos row hN
    have hlh : lval ≤ signH row N := by
      rcases hS2 with hEq | hEq
      · rw [hEq]; exact signB_le_signH row hrow hN
      · rw [hEq]; exact signBPrime_le_signH row hrow hN
    exact hC row hrow hN hl hlh Y W
  · -- q_close for the law F N
    obtain ⟨Cf, hCf0, hCf⟩ := mix_F_decay_lemmas hS 8
    let hdecay : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ N : ℕ, 1 ≤ N →
        ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
          F N t (x, v) ≤
            Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
      refine ⟨Cf, hCf0, fun N hN t ht x v => ?_⟩
      have h := hCf N hN t ht (x, v)
      have hnn := mix_F_nonneg_lemmas hS N ht (x, v)
      rw [abs_of_nonneg hnn] at h
      have hxz : 0 < 1 + ‖((x, v) : Phase)‖ := by positivity
      have hxle : 1 + ‖x‖ ≤ 1 + ‖((x, v) : Phase)‖ := by
        have hx : ‖x‖ ≤ ‖((x, v) : Phase)‖ := by
          rw [Prod.norm_def]; exact le_max_left _ _
        linarith
      have hvle : 1 + ‖v‖ ≤ 1 + ‖((x, v) : Phase)‖ := by
        have hv : ‖v‖ ≤ ‖((x, v) : Phase)‖ := by
          rw [Prod.norm_def]; exact le_max_right _ _
        linarith
      have hprod := mix_phase_weight_product (x := x) (v := v)
      calc F N t (x, v)
          ≤ Cf * (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) := by
            have hCpow : Cf * (1 + ‖((x, v) : Phase)‖) ^ (-(8 : ℝ)) =
                Cf * ((1 + ‖((x, v) : Phase)‖) ^ 8)⁻¹ := by
              rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg hxz.le, Real.rpow_natCast]
            rw [hCpow]
            calc F N t (x, v) ≤ Cf / (1 + ‖((x, v) : Phase)‖) ^ 8 := by
                  rw [le_div_iff₀ (pow_pos hxz 8)]
                  simpa [mul_comm] using h
              _ = Cf * ((1 + ‖((x, v) : Phase)‖) ^ 8)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ Cf * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
            gcongr
        _ = Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
    obtain ⟨C, hC0, hC⟩ := mix_Q_close_volume_bound (law := F)
      (fun N hN t ht z => mix_F_nonneg_lemmas hS N ht z)
      (fun N hN t ht => mix_F_measurable_lemmas hS N ht)
      hdecay hχ hrow hS.hα hd
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
    intro lval hlval t ht ξ
    have hEq : (∫ z : Phase, ‖predictionQ α χ row N lval
            (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure (F N) t))
        = ∫ z : Phase, F N t z * ‖predictionQ α χ row N lval
            (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(volume : Measure Phase) := by
      rw [mix_vlasov_integral (f := F N)
        (fun t ht => mix_F_continuous_lemmas hS N ht)
        (fun t ht z => mix_F_nonneg_lemmas hS N ht z) ht
        (fun z : Phase => ‖predictionQ α χ row N lval
          (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖)]
      simp [smul_eq_mul]
    rw [hEq]
    have h := hN lval hlval t ht ξ
    -- rewrite `position (ξ - z)` as `ξ.1 - z.1`
    simpa [position, velocity] using h
  · -- M_mean for the law F N
    intro η hη
    obtain ⟨C, hC0, hC⟩ := mix_M_mean_general
      (α := α) (T := T) (law := F)
      (fun N hN t ht z => mix_F_nonneg_lemmas hS N ht z)
      (fun N hN t ht => mix_F_continuous_lemmas hS N ht)
      (fun N hN t ht => mix_F_integrable_lemmas hS N hN ht)
      (fun N hN t ht => mix_F_mass_one_lemmas hS N hN ht)
      (mix_F_velocity_decay_lemmas hS)
      hχ hrow hS.hα hd η hη
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with N hN lval hlval t ht ξ
    have h := hN lval hlval t ht ξ
    simpa [position, velocity] using h
  · -- Q_time_sq for the law F N
    intro η hη
    obtain ⟨Cvis, hCvis0, u0, hu0pos, hu0le1, hvis⟩ := mix_F_visit_lemmas hS
    have hprob0 : ∀ N : ℕ, 1 ≤ N →
        IsProbabilityMeasure (vlasovMeasure (F N) 0) := by
      intro N hN
      have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
        ⟨le_rfl, by linarith [hS.flat.hT]⟩
      exact hS.probF N hN 0 h0
    obtain ⟨C, hC0, hC⟩ := mix_Q_time_sq_general (hframe := hS.frame) hS.flat.hT
      hprob0 hχ hrow hS.hα hd ⟨Cvis, hCvis0, u0, hu0pos, hu0le1, hvis⟩ η hη
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with N hN lval hlval s hs hsadd w'
    have h := hN lval hlval s hs hsadd w'
    simpa only [hΦ] using h
  · -- caps_force: deterministic, profile field only
    simpa only [hΦ] using
      mix_caps_force hS.flat hS.frame hχ hrow hS.hα hd
  · -- caps_M: deterministic, profile field only
    simpa only [hΦ] using
      mix_caps_M hS.flat hS.frame hχ hrow hS.hα hd

end RieszChaos.ProofsB
