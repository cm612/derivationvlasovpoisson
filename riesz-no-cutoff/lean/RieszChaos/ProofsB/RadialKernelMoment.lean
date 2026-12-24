module

public import RieszChaos.Setting.Prelude
public import RieszChaos.Proofs.Centring
public import RieszChaos.ProofsB.RadialMoment

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.M15

/-- The norm of the `α = 2` Riesz kernel is `‖x‖^{-2}` everywhere (including
the total convention at the origin). -/
lemma norm_rieszKernel_two (x : Pos) :
    ‖RieszChaos.rieszKernel 2 x‖ = ‖x‖ ^ (-(2 : ℝ)) := by
  by_cases hx : x = 0
  · subst hx
    simp [RieszChaos.rieszKernel_zero]
  · exact RieszChaos.norm_rieszKernel 2 hx

/-- `p`-th power of the norm of the Riesz kernel `K_2` is `(‖x‖^{-2})^p`. -/
lemma norm_rieszKernel_two_rpow (p : ℝ) (x : Pos) :
    ‖RieszChaos.rieszKernel 2 x‖ ^ p = (‖x‖ ^ (-(2 : ℝ))) ^ p := by
  rw [norm_rieszKernel_two]

/-- Exact `L^p` moment of the Riesz kernel `K_2` on the unit ball for
`p < 3/2`. -/
lemma integral_norm_rieszKernel_two_rpow_ball {p : ℝ} (hp : p < (3 : ℝ) / 2) :
    (∫ x in Metric.ball (0 : Pos) 1, ‖RieszChaos.rieszKernel 2 x‖ ^ p) =
      4 * Real.pi / (3 - 2 * p) := by
  have hpt : ∀ x : Pos, ‖RieszChaos.rieszKernel 2 x‖ ^ p =
      (‖x‖ ^ (-(2 : ℝ))) ^ p := fun x => norm_rieszKernel_two_rpow p x
  rw [setIntegral_congr_fun measurableSet_ball (fun x _ => hpt x)]
  exact radial_riesz_p_lt32_integral hp

/-- Integrability of `‖K_2‖^p` over the unit ball for `p < 3/2`. -/
lemma integrableOn_norm_rieszKernel_two_rpow_ball {p : ℝ} (hp : p < (3 : ℝ) / 2) :
    IntegrableOn (fun x : Pos => ‖RieszChaos.rieszKernel 2 x‖ ^ p)
      (Metric.ball (0 : Pos) 1) volume := by
  have hpt : (fun x : Pos => ‖RieszChaos.rieszKernel 2 x‖ ^ p) =
      fun x : Pos => (‖x‖ ^ (-(2 : ℝ))) ^ p := by
    funext x
    exact norm_rieszKernel_two_rpow p x
  rw [hpt]
  exact radial_integrable_riesz_ball hp

/-- Exact critical `L^{3/2}` moment of the Riesz kernel `K_2` on the annulus
`N^{-3} ≤ ‖x‖ ≤ 1`. -/
lemma integral_norm_rieszKernel_two_rpow_p32_annulus {N : ℝ} (hN : 2 ≤ N) :
    (∫ x in {x : Pos | N ^ (-(3 : ℝ)) ≤ ‖x‖ ∧ ‖x‖ ≤ 1},
        ‖RieszChaos.rieszKernel 2 x‖ ^ ((3 : ℝ) / 2)) =
      12 * Real.pi * Real.log N := by
  have hpt : ∀ x : Pos, ‖RieszChaos.rieszKernel 2 x‖ ^ ((3 : ℝ) / 2) =
      (‖x‖ ^ (-(2 : ℝ))) ^ ((3 : ℝ) / 2) := fun x =>
    norm_rieszKernel_two_rpow ((3 : ℝ) / 2) x
  have hmeas : MeasurableSet {x : Pos | N ^ (-(3 : ℝ)) ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    have : {x : Pos | N ^ (-(3 : ℝ)) ≤ ‖x‖ ∧ ‖x‖ ≤ 1} =
        (fun x : Pos => ‖x‖) ⁻¹' Set.Icc (N ^ (-(3 : ℝ))) 1 := rfl
    rw [this]
    exact measurableSet_Icc.preimage continuous_norm.measurable
  rw [setIntegral_congr_fun hmeas (fun x _ => hpt x)]
  exact radial_riesz_p32_truncated_integral hN

/-- The `L^{3/2}` norm of `K_2` on the truncated annulus at cutoff `N^{-3}`
is `(12π)^{2/3} (log N)^{2/3}`. -/
lemma lpNorm_norm_rieszKernel_two_p32_annulus {N : ℝ} (hN : 2 ≤ N) :
    ((∫ x in {x : Pos | N ^ (-(3 : ℝ)) ≤ ‖x‖ ∧ ‖x‖ ≤ 1},
        ‖RieszChaos.rieszKernel 2 x‖ ^ ((3 : ℝ) / 2))) ^ (1 / ((3 : ℝ) / 2)) =
      (12 * Real.pi) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  rw [integral_norm_rieszKernel_two_rpow_p32_annulus hN]
  have hlog_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hconst : 0 ≤ (12 : ℝ) * Real.pi := by positivity
  rw [show 1 / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num]
  rw [show (12 * Real.pi * Real.log N) = (12 * Real.pi) * Real.log N by ring]
  rw [Real.mul_rpow hconst hlog_nonneg]


/-- General critical (`p = 3/2`) annular moment of `K_2` at an arbitrary
cutoff `0 < ε < 1`: `∫_{ε ≤ ‖x‖ ≤ 1} ‖K_2(x)‖^{3/2} = 4π log(1/ε)`. -/
lemma integral_norm_rieszKernel_two_rpow_p32_annulus_cutoff {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∫ x in {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1},
        ‖RieszChaos.rieszKernel 2 x‖ ^ ((3 : ℝ) / 2)) =
      4 * Real.pi * Real.log (1 / ε) := by
  have hpt : ∀ x : Pos, ‖RieszChaos.rieszKernel 2 x‖ ^ ((3 : ℝ) / 2) =
      ‖x‖ ^ (-(3 : ℝ)) := by
    intro x
    rw [norm_rieszKernel_two_rpow, ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    norm_num
  have hmeas : MeasurableSet {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    have : {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} =
        (fun x : Pos => ‖x‖) ⁻¹' Set.Icc ε 1 := rfl
    rw [this]
    exact measurableSet_Icc.preimage continuous_norm.measurable
  rw [setIntegral_congr_fun hmeas (fun x _ => hpt x)]
  exact radial_annulus_integral_log hε0 hε1

/-- Spatial-marginal convolution bound for the Riesz kernel norm.
If `ρ` is a nonnegative integrable spatial density with mass `1` and pointwise
bound `ρ ≤ M`, then for `0 < p < 3/2` and every centre `x` the function
`y ↦ ‖K_2(x-y)‖^p ρ(y)` is integrable with integral at most
`4π M/(3-2p) + 1`. -/
lemma convolution_rieszKernel_two_rpow_le {ρ : Pos → ℝ} {M p : ℝ}
    (hρ0 : ∀ x : Pos, 0 ≤ ρ x) (hρM : ∀ x : Pos, ρ x ≤ M)
    (hρint : Integrable ρ volume) (hρmass : (∫ x : Pos, ρ x ∂volume) = 1)
    (hp0 : 0 < p) (hp : p < (3 : ℝ) / 2) :
    ∀ x : Pos,
      Integrable (fun y : Pos => ‖RieszChaos.rieszKernel 2 (x - y)‖ ^ p * ρ y) volume ∧
      (∫ y : Pos, ‖RieszChaos.rieszKernel 2 (x - y)‖ ^ p * ρ y ∂volume) ≤
        4 * Real.pi * M / (3 - 2 * p) + 1 := by
  intro x
  let F : Pos → ℝ := fun y => ‖RieszChaos.rieszKernel 2 (x - y)‖ ^ p
  let B : Set Pos := Metric.ball x 1
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hKmeas : Measurable (fun y : Pos => RieszChaos.rieszKernel 2 (x - y)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp
      (continuous_const.sub continuous_id).measurable
  have hF_aem : AEMeasurable F volume :=
    (hKmeas.norm.aemeasurable).pow_const p
  have hF_asm : AEStronglyMeasurable F volume := hF_aem.aestronglyMeasurable
  have hρ_asm : AEStronglyMeasurable ρ volume := hρint.aestronglyMeasurable
  have hprod_asm : AEStronglyMeasurable (fun y : Pos => F y * ρ y) volume :=
    hF_asm.mul hρ_asm
  have hprod_asm_B : AEStronglyMeasurable (fun y : Pos => F y * ρ y)
      (volume.restrict B) := hprod_asm.mono_measure Measure.restrict_le_self
  have hprod_asm_Bc : AEStronglyMeasurable (fun y : Pos => F y * ρ y)
      (volume.restrict Bᶜ) := hprod_asm.mono_measure Measure.restrict_le_self
  have hF_nonneg : ∀ y : Pos, 0 ≤ F y := fun y =>
    Real.rpow_nonneg (norm_nonneg _) p
  have hprod_nonneg : ∀ y : Pos, 0 ≤ F y * ρ y := fun y =>
    mul_nonneg (hF_nonneg y) (hρ0 y)
  -- shift the ball to the origin
  have hmp : MeasurePreserving (fun y : Pos => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have emb : MeasurableEmbedding (fun y : Pos => x - y) :=
    (Homeomorph.subLeft x).measurableEmbedding
  have hpre : (fun y : Pos => x - y) ⁻¹' (Metric.ball (0 : Pos) 1) = B := by
    ext y
    simp [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hmem : ∀ y : Pos, x - y ∈ Metric.ball (0 : Pos) 1 ↔ y ∈ B := by
    intro y
    have := Set.ext_iff.mp hpre y
    simpa only [Set.mem_preimage] using this
  have hbase_int : IntegrableOn (fun u : Pos => ‖RieszChaos.rieszKernel 2 u‖ ^ p)
      (Metric.ball (0 : Pos) 1) volume :=
    integrableOn_norm_rieszKernel_two_rpow_ball hp
  have hind0 : Integrable (Set.indicator (Metric.ball (0 : Pos) 1)
      (fun u : Pos => ‖RieszChaos.rieszKernel 2 u‖ ^ p)) volume :=
    (integrable_indicator_iff measurableSet_ball).2 hbase_int
  have hcomp_ind := (hmp.integrable_comp_emb emb).2 hind0
  have hind_eq : (Set.indicator (Metric.ball (0 : Pos) 1)
        (fun u : Pos => ‖RieszChaos.rieszKernel 2 u‖ ^ p)) ∘
        (fun y : Pos => x - y) = Set.indicator B F := by
    funext y
    by_cases hy : x - y ∈ Metric.ball (0 : Pos) 1
    · have hyB : y ∈ B := (hmem y).mp hy
      simp only [Function.comp_apply, Set.indicator_of_mem hy, Set.indicator_of_mem hyB, F]
    · have hyB : y ∉ B := fun h => hy ((hmem y).mpr h)
      simp only [Function.comp_apply, Set.indicator_of_notMem hy, Set.indicator_of_notMem hyB]
  rw [hind_eq] at hcomp_ind
  have hF_int_B : IntegrableOn F B volume :=
    (integrable_indicator_iff hBmeas).1 hcomp_ind
  have hF_int_shift : (∫ y in B, F y ∂volume) =
      ∫ u in Metric.ball (0 : Pos) 1, ‖RieszChaos.rieszKernel 2 u‖ ^ p ∂volume := by
    have h := hmp.setIntegral_preimage_emb emb
      (fun u : Pos => ‖RieszChaos.rieszKernel 2 u‖ ^ p) (Metric.ball (0 : Pos) 1)
    rw [hpre] at h
    simpa [F] using h
  have hF_int_ball : (∫ y in B, F y ∂volume) = 4 * Real.pi / (3 - 2 * p) := by
    rw [hF_int_shift]
    exact integral_norm_rieszKernel_two_rpow_ball hp
  -- integrability and bound on the unit ball
  have hmajB : IntegrableOn (fun y : Pos => M * F y) B volume :=
    hF_int_B.const_mul M
  have hprod_int_B : IntegrableOn (fun y : Pos => F y * ρ y) B volume := by
    refine hmajB.mono' hprod_asm_B ?_
    filter_upwards [ae_restrict_mem hBmeas] with y hy
    rw [Real.norm_of_nonneg (hprod_nonneg y)]
    calc F y * ρ y ≤ F y * M := mul_le_mul_of_nonneg_left (hρM y) (hF_nonneg y)
      _ = M * F y := by ring
  have hintB_le : (∫ y in B, F y * ρ y ∂volume) ≤ 4 * Real.pi * M / (3 - 2 * p) := by
    have hle : (∫ y in B, F y * ρ y ∂volume) ≤ ∫ y in B, M * F y ∂volume := by
      refine integral_mono_ae (μ := volume.restrict B) hprod_int_B hmajB ?_
      filter_upwards [ae_restrict_mem hBmeas] with y hy
      calc F y * ρ y ≤ F y * M := mul_le_mul_of_nonneg_left (hρM y) (hF_nonneg y)
        _ = M * F y := by ring
    refine le_trans hle ?_
    rw [integral_const_mul, hF_int_ball]
    ring_nf
    exact le_rfl
  -- bound on the complement
  have hF_le_one_compl : ∀ y ∈ Bᶜ, F y ≤ 1 := by
    intro y hy
    have hdist : 1 ≤ ‖x - y‖ := by
      have hnot : ¬ dist y x < 1 := by
        simpa [B, Metric.mem_ball] using hy
      have hle : 1 ≤ dist y x := le_of_not_gt hnot
      simpa [dist_eq_norm, norm_sub_rev] using hle
    have hKn : ‖RieszChaos.rieszKernel 2 (x - y)‖ ≤ 1 := by
      rw [norm_rieszKernel_two]
      exact Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
    calc F y = ‖RieszChaos.rieszKernel 2 (x - y)‖ ^ p := rfl
      _ ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow (norm_nonneg _) hKn hp0.le
      _ = 1 := Real.one_rpow p
  have hprod_int_Bc : IntegrableOn (fun y : Pos => F y * ρ y) Bᶜ volume := by
    refine hρint.integrableOn.mono' hprod_asm_Bc ?_
    filter_upwards [ae_restrict_mem hBmeas.compl] with y hy
    rw [Real.norm_of_nonneg (hprod_nonneg y)]
    calc F y * ρ y ≤ 1 * ρ y :=
          mul_le_mul_of_nonneg_right (hF_le_one_compl y hy) (hρ0 y)
      _ = ρ y := one_mul _
  have hintBc_le : (∫ y in Bᶜ, F y * ρ y ∂volume) ≤ 1 := by
    have hle : (∫ y in Bᶜ, F y * ρ y ∂volume) ≤ ∫ y in Bᶜ, ρ y ∂volume := by
      refine integral_mono_ae (μ := volume.restrict Bᶜ) hprod_int_Bc hρint.integrableOn ?_
      filter_upwards [ae_restrict_mem hBmeas.compl] with y hy
      calc F y * ρ y ≤ 1 * ρ y :=
            mul_le_mul_of_nonneg_right (hF_le_one_compl y hy) (hρ0 y)
        _ = ρ y := one_mul _
    have hsub : (∫ y in Bᶜ, ρ y ∂volume) ≤ ∫ y : Pos, ρ y ∂volume :=
      setIntegral_le_integral hρint (Filter.Eventually.of_forall hρ0)
    calc (∫ y in Bᶜ, F y * ρ y ∂volume) ≤ ∫ y in Bᶜ, ρ y ∂volume := hle
      _ ≤ ∫ y : Pos, ρ y ∂volume := hsub
      _ = 1 := hρmass
  -- assemble
  have h1 : Integrable (Set.indicator B (fun y : Pos => F y * ρ y)) volume :=
    (integrable_indicator_iff hBmeas).2 hprod_int_B
  have h2 : Integrable (Set.indicator Bᶜ (fun y : Pos => F y * ρ y)) volume :=
    (integrable_indicator_iff hBmeas.compl).2 hprod_int_Bc
  have hsum : Integrable
      (fun y : Pos => Set.indicator B (fun y : Pos => F y * ρ y) y +
        Set.indicator Bᶜ (fun y : Pos => F y * ρ y) y) volume := h1.add h2
  have hEq : (fun y : Pos => Set.indicator B (fun y : Pos => F y * ρ y) y +
        Set.indicator Bᶜ (fun y : Pos => F y * ρ y) y) =
      fun y : Pos => F y * ρ y := by
    funext y
    by_cases hy : y ∈ B <;> simp [Set.indicator, hy]
  have hprod_int : Integrable (fun y : Pos => F y * ρ y) volume := by
    rw [← hEq]
    exact hsum
  refine ⟨?_, ?_⟩
  · simpa [F] using hprod_int
  · have hsplit := integral_add_compl hBmeas hprod_int
    have htot : (∫ y : Pos, F y * ρ y ∂volume) =
        (∫ y in B, F y * ρ y ∂volume) + ∫ y in Bᶜ, F y * ρ y ∂volume :=
      hsplit.symm
    calc
      (∫ y : Pos, ‖RieszChaos.rieszKernel 2 (x - y)‖ ^ p * ρ y ∂volume)
          = ∫ y : Pos, F y * ρ y ∂volume := rfl
      _ = (∫ y in B, F y * ρ y ∂volume) + ∫ y in Bᶜ, F y * ρ y ∂volume := htot
      _ ≤ 4 * Real.pi * M / (3 - 2 * p) + 1 :=
        add_le_add hintB_le hintBc_le

end RieszChaos.M15
