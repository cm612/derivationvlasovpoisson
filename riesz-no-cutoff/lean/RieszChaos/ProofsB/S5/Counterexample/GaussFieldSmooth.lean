module

public import RieszChaos.ProofsB.S5.Counterexample.GaussFieldDerivModulus

/-!
# Continuity and boundedness of the Gaussian field derivative

Derived from the modulus estimate in `GaussFieldDerivModulus`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal

namespace S5Counterexample

open RieszChaos RieszChaos.ProofsB RieszChaos.Geometry

/-- Continuity of `gaussFieldDeriv` from its `O(|h|^{2-α})` modulus. -/
theorem continuous_gaussFieldDeriv {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Continuous (gaussFieldDeriv α) := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussFieldDeriv_sub_bound hα1 hα2
  rw [continuous_iff_continuousAt]
  intro x0
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hpow_cont : Continuous (fun h : Pos => C * ‖h‖ ^ (2 - α)) := by
    have hexp : 0 ≤ 2 - α := by linarith
    exact continuous_const.mul (Real.continuous_rpow_const hexp |>.comp continuous_norm)
  have hpow_zero : C * (0 : ℝ) ^ (2 - α) = 0 := by
    rw [Real.zero_rpow (by linarith : 2 - α ≠ 0), mul_zero]
  have hpow_tend : Tendsto (fun h : Pos => C * ‖h‖ ^ (2 - α)) (𝓝 0) (𝓝 0) := by
    have := hpow_cont.tendsto 0
    simpa [hpow_zero] using this
  have hev : {h : Pos | C * ‖h‖ ^ (2 - α) < ε} ∈ 𝓝 (0 : Pos) :=
    hpow_tend.eventually (Iio_mem_nhds hε)
  rw [Metric.mem_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨min δ (1 / 3), lt_min hδ (by norm_num), fun x hx => ?_⟩
  have hxδ : dist x x0 < δ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx3 : dist x x0 < 1 / 3 := lt_of_lt_of_le hx (min_le_right _ _)
  have hxnorm : ‖x - x0‖ < 1 / 3 := by simpa [dist_eq_norm] using hx3
  by_cases hzero : x - x0 = 0
  · have hxeq : x = x0 := sub_eq_zero.mp hzero
    rw [hxeq, dist_self]
    exact hε
  · have hpos : 0 < ‖x - x0‖ := norm_pos_iff.mpr hzero
    have hbound := hC x0 (x - x0) hpos (le_of_lt hxnorm)
    have hsmall : C * ‖x - x0‖ ^ (2 - α) < ε := by
      apply hball
      simpa [dist_eq_norm] using hxδ
    have hxadd : x0 + (x - x0) = x := by abel
    have hdiff : gaussFieldDeriv α x - gaussFieldDeriv α x0 =
        gaussFieldDeriv α (x0 + (x - x0)) - gaussFieldDeriv α x0 := by rw [hxadd]
    rw [dist_eq_norm]
    calc ‖gaussFieldDeriv α x - gaussFieldDeriv α x0‖
        = ‖gaussFieldDeriv α (x0 + (x - x0)) - gaussFieldDeriv α x0‖ := by rw [hdiff]
      _ ≤ C * ‖x - x0‖ ^ (2 - α) := hbound
      _ < ε := hsmall

/-- Uniform bound on `gaussFieldDeriv`. -/
theorem exists_bound_gaussFieldDeriv {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Pos, ‖gaussFieldDeriv α x‖ ≤ K := by
  let M : ℝ := gaussPos 0
  let K1 : ℝ := M * ((2 + α) * (4 * Real.pi * (1 : ℝ) ^ (2 - α) / (2 - α)))
  refine ⟨K1 + (2 + α), ?_, fun x => ?_⟩
  · have hM0 : 0 ≤ M := (gaussPos_pos 0).le
    have h2 : 0 < 2 - α := by linarith
    dsimp [K1]
    positivity
  · set B : Set Pos := Metric.ball x 1
    let g : Pos → ℝ := fun y => gaussPos y * ‖DKsmooth α (x - y)‖
    have hBmeas : MeasurableSet B := measurableSet_ball
    have hgint : Integrable g volume := integrable_gaussPos_mul_normDK hα1 hα2 x
    have hq1 : 0 < 1 + α := by linarith
    have hq3 : 1 + α < 3 := by linarith
    have hsplit : (∫ y : Pos, g y ∂(volume : Measure Pos)) =
        (∫ y in B, g y ∂(volume : Measure Pos)) +
          (∫ y in Bᶜ, g y ∂(volume : Measure Pos)) :=
      (integral_add_compl (μ := volume) (s := B) (f := g) hBmeas hgint).symm
    have hnear : (∫ y in B, g y ∂(volume : Measure Pos)) ≤ K1 := by
      have hsub : B = Metric.ball x 1 := rfl
      rw [hsub]
      have h1pow : (1 : ℝ) ^ (2 - α) = 1 := Real.one_rpow _
      simpa [g, K1, M, h1pow] using setIntegral_ball_gaussPos_normDK_le hα1 hα2 x one_pos
    have hfar : (∫ y in Bᶜ, g y ∂(volume : Measure Pos)) ≤ 2 + α := by
      have hcomp : IntegrableOn (fun y : Pos =>
          (2 + α) * (gaussPos y * ‖x - y‖ ^ (-(1 + α)))) Bᶜ volume := by
        have hbase : IntegrableOn (fun y : Pos => gaussPos y * ‖x - y‖ ^ (-(1 + α)))
            Bᶜ volume :=
          (integrable_gaussPos_mul_rpow_sub (q := 1 + α) hq1.le hq3 x).integrableOn
        exact hbase.const_mul (2 + α)
      have hmono : (∫ y in Bᶜ, g y ∂(volume : Measure Pos)) ≤
          ∫ y in Bᶜ, (2 + α) * (gaussPos y * ‖x - y‖ ^ (-(1 + α)))
            ∂(volume : Measure Pos) := by
        refine setIntegral_mono_on hgint.integrableOn hcomp (MeasurableSet.compl hBmeas) ?_
        intro y hy
        have hyB : y ∉ B := hy
        have hdist : 1 ≤ ‖x - y‖ := by
          have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hyB
          have hge : 1 ≤ dist y x := le_of_not_gt hnot
          simpa [dist_eq_norm, norm_sub_rev] using hge
        dsimp [g]
        have hle := norm_DKsmooth_le hα1 (x - y)
        calc gaussPos y * ‖DKsmooth α (x - y)‖
            ≤ gaussPos y * ((2 + α) * ‖x - y‖ ^ (-(1 + α))) :=
              mul_le_mul_of_nonneg_left hle (gaussPos_nonneg y)
          _ = (2 + α) * (gaussPos y * ‖x - y‖ ^ (-(1 + α))) := by ring
      have hBc_eq : Bᶜ = {y : Pos | 1 ≤ ‖x - y‖} := by
        ext y
        rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm]
        change 1 ≤ ‖y - x‖ ↔ 1 ≤ ‖x - y‖
        rw [norm_sub_rev y x]
      have htail := setIntegral_gaussPos_mul_rpow_compl_le_one x (q := 1 + α) hq1.le
      calc (∫ y in Bᶜ, g y ∂(volume : Measure Pos))
          ≤ ∫ y in Bᶜ, (2 + α) * (gaussPos y * ‖x - y‖ ^ (-(1 + α)))
              ∂(volume : Measure Pos) := hmono
        _ = (2 + α) * (∫ y in Bᶜ, gaussPos y * ‖x - y‖ ^ (-(1 + α))
              ∂(volume : Measure Pos)) := by rw [integral_const_mul]
        _ = (2 + α) * (∫ y in {y : Pos | 1 ≤ ‖x - y‖},
              gaussPos y * ‖x - y‖ ^ (-(1 + α)) ∂(volume : Measure Pos)) := by
            rw [hBc_eq]
        _ ≤ (2 + α) * 1 := by
            exact mul_le_mul_of_nonneg_left htail (by linarith)
        _ = 2 + α := by ring
    have hnormeq : ‖gaussFieldDeriv α x‖ ≤ ∫ y : Pos, g y ∂(volume : Measure Pos) := by
      calc ‖gaussFieldDeriv α x‖
          = ‖∫ y : Pos, gaussPos y • DKsmooth α (x - y) ∂(volume : Measure Pos)‖ := rfl
        _ ≤ ∫ y : Pos, ‖gaussPos y • DKsmooth α (x - y)‖ ∂(volume : Measure Pos) :=
            norm_integral_le_integral_norm _
        _ = ∫ y : Pos, g y ∂(volume : Measure Pos) := by
            apply integral_congr_ae
            filter_upwards with y
            dsimp [g]
            rw [norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]
    calc ‖gaussFieldDeriv α x‖
        ≤ ∫ y : Pos, g y ∂(volume : Measure Pos) := hnormeq
      _ = (∫ y in B, g y ∂(volume : Measure Pos)) +
            (∫ y in Bᶜ, g y ∂(volume : Measure Pos)) := hsplit
      _ ≤ K1 + (2 + α) := add_le_add hnear hfar

end S5Counterexample
