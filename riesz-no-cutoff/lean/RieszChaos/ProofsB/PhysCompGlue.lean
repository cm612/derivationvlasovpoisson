module

public import RieszChaos.Setting.C2Profile
public import RieszChaos.ProofsB.Schatten4Majorant
public import RieszChaos.ProofsB.ScalarKernelBound
public import RieszChaos.ProofsB.DensityBounds
public import RieszChaos.Proofs.SchurOperator
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Physical composition majorant for the linearised generator

This file closes the analytic input of `hT4` for `1 < α ≤ 2`: it proves the
a.e. `lintegral` composition-kernel majorant

`∫⁻ w, ‖linearisedKernel α f s w z · linearisedKernel α f s w z'‖ₑ ∂μ_s`
`  ≤ ofReal (C (1 + |x_z - x_z'|⁻¹))`

from the weighted Riesz convolution bound (`m10/ScalarKernelBound.lean`) and
the `BaseProfile` density decay (`m7/DensityBounds.lean`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

/-- Pointwise domination of the Riesz kernel norm by the Coulomb norm plus one:
`‖K_α(x)‖ ≤ ‖x‖^{-2} + 1` for `1 < α ≤ 2`. -/
lemma norm_rieszKernel_le_inv_sq_add_one {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (x : Pos) :
    ‖rieszKernel α x‖ ≤ ‖x‖ ^ (-(2 : ℝ)) + 1 := by
  by_cases hx : x = 0
  · subst hx
    simp [rieszKernel_zero]
  · have hα : IsRieszExponent α := ⟨hα1, by linarith⟩
    have hle := pr_norm_riesz_le hα x
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine hle.trans ?_
    by_cases h1 : ‖x‖ ≤ 1
    · have hr1 : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hr).mpr h1
      calc ‖x‖ ^ (-α)
          = (‖x‖ ^ α)⁻¹ := Real.rpow_neg hr.le α
        _ = (‖x‖⁻¹) ^ α := (Real.inv_rpow hr.le α).symm
        _ ≤ (‖x‖⁻¹) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hα2
        _ = (‖x‖ ^ (2 : ℝ))⁻¹ := Real.inv_rpow hr.le 2
        _ = ‖x‖ ^ (-(2 : ℝ)) := (Real.rpow_neg hr.le 2).symm
        _ ≤ ‖x‖ ^ (-(2 : ℝ)) + 1 := le_add_of_nonneg_right zero_le_one
    · have h1' : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge h1)
      have hneg : -α ≤ 0 := by linarith
      calc ‖x‖ ^ (-α)
          ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1' hneg
        _ ≤ ‖x‖ ^ (-(2 : ℝ)) + 1 := by
            have : 0 ≤ ‖x‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg hr.le _
            linarith

/-- The `BaseProfile` spatial density admits the weight-4 majorant
`ρ_s(x) ≤ C (1 + ‖x‖)^{-4}` uniformly on `profileTimeInterval T`. -/
lemma spatialDensity_weight4 {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      spatialDensity f s x ≤ Cw * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := densityPackage_spatialDensity_decay hbase
  refine ⟨4 * C, mul_nonneg (by norm_num) hC0, fun s hs x => ?_⟩
  have hdec := hC s hs x
  have hnn : 0 ≤ spatialDensity f s x := densityPackage_spatialDensity_nonneg hbase hs x
  rw [abs_of_nonneg hnn] at hdec
  refine hdec.trans ?_
  have hkey : (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ)) ≤ 4 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
    have hle : ((1 + ‖x‖) ^ 2) / 2 ≤ 1 + ‖x‖ ^ 2 := by
      have hsq : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
      linarith
    have hxpos : (0 : ℝ) < ((1 + ‖x‖) ^ 2) / 2 := by positivity
    have hmono := Real.rpow_le_rpow_of_nonpos hxpos hle (by norm_num : (-(2 : ℝ)) ≤ 0)
    refine hmono.trans_eq ?_
    have hbase_pos : (0 : ℝ) < 1 + ‖x‖ := by positivity
    have hpow : (((1 + ‖x‖) ^ 2) / 2) ^ (-(2 : ℝ)) =
        4 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : ((2 : ℝ) ^ (-(2 : ℝ))) = 4⁻¹ := by
        rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      have h1 : ((1 + ‖x‖) ^ (2 : ℕ)) ^ (-(2 : ℝ)) = (1 + ‖x‖) ^ (-(4 : ℝ)) := by
        rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul hbase_pos.le]
        norm_num
      rw [h1, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      -- directly
      have h2' : (2 : ℝ) ^ (-(2 : ℝ)) = 4⁻¹ := h2
      rw [h2']
      ring
    rw [hpow]
  calc C * (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ))
      ≤ C * (4 * (1 + ‖x‖) ^ (-(4 : ℝ))) := mul_le_mul_of_nonneg_left hkey hC0
    _ = 4 * C * (1 + ‖x‖) ^ (-(4 : ℝ)) := by ring

/-- Pointwise bound for the physical linearised kernel in terms of the
Coulomb-type factor `‖x_w - x_z‖^{-2} + 1`. -/
lemma abs_linearisedKernel_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : C2Profile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {Cψ CE : ℝ} (hCψ0 : 0 ≤ Cψ) (hCE0 : 0 ≤ CE)
    (hψ : ∀ w : Phase, ‖velocityScore f s w‖ ≤ Cψ)
    (hE : ∀ x : Pos, ‖rieszField α f s x‖ ≤ CE) :
    ∀ w z : Phase,
      |linearisedKernel α f s w z| ≤
        (Cψ * (1 + CE)) * (‖position w - position z‖ ^ (-(2 : ℝ)) + 1) := by
  intro w z
  unfold linearisedKernel linearisedForceKernel
  have hinner := abs_real_inner_le_norm (velocityScore f s w)
    (rieszKernel α (position w - position z) - rieszField α f s (position w))
  have hforce : ‖rieszKernel α (position w - position z) - rieszField α f s (position w)‖ ≤
      (‖position w - position z‖ ^ (-(2 : ℝ)) + 1) + CE := by
    calc ‖rieszKernel α (position w - position z) - rieszField α f s (position w)‖
        ≤ ‖rieszKernel α (position w - position z)‖ + ‖rieszField α f s (position w)‖ :=
          norm_sub_le _ _
      _ ≤ (‖position w - position z‖ ^ (-(2 : ℝ)) + 1) + CE :=
          add_le_add (norm_rieszKernel_le_inv_sq_add_one hα1 hα2 _) (hE (position w))
  have h1 : |⟪velocityScore f s w,
      rieszKernel α (position w - position z) - rieszField α f s (position w)⟫_ℝ| ≤
      Cψ * ((‖position w - position z‖ ^ (-(2 : ℝ)) + 1) + CE) := by
    calc |⟪velocityScore f s w,
        rieszKernel α (position w - position z) - rieszField α f s (position w)⟫_ℝ|
        ≤ ‖velocityScore f s w‖ *
            ‖rieszKernel α (position w - position z) - rieszField α f s (position w)‖ := hinner
      _ ≤ Cψ * ((‖position w - position z‖ ^ (-(2 : ℝ)) + 1) + CE) :=
          mul_le_mul (hψ w) hforce (norm_nonneg _) hCψ0
  have ha : 0 ≤ ‖position w - position z‖ ^ (-(2 : ℝ)) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hge1 : (1 : ℝ) ≤ ‖position w - position z‖ ^ (-(2 : ℝ)) + 1 := by linarith
  refine h1.trans ?_
  have hsum : (‖position w - position z‖ ^ (-(2 : ℝ)) + 1) + CE ≤
      (1 + CE) * (‖position w - position z‖ ^ (-(2 : ℝ)) + 1) := by
    have hCEle : CE ≤ CE * (‖position w - position z‖ ^ (-(2 : ℝ)) + 1) := by
      simpa using mul_le_mul_of_nonneg_left hge1 hCE0
    nlinarith
  calc Cψ * ((‖position w - position z‖ ^ (-(2 : ℝ)) + 1) + CE)
      ≤ Cψ * ((1 + CE) * (‖position w - position z‖ ^ (-(2 : ℝ)) + 1)) :=
        mul_le_mul_of_nonneg_left hsum hCψ0
    _ = Cψ * (1 + CE) * (‖position w - position z‖ ^ (-(2 : ℝ)) + 1) := by ring


/-- For `1 < α ≤ 2` and `r ≥ 0`, `r^{-α} ≤ r^{-2} + 1`. -/
lemma rpow_neg_le_inv_sq_add_one {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) {r : ℝ}
    (hr : 0 ≤ r) : r ^ (-α) ≤ r ^ (-(2 : ℝ)) + 1 := by
  by_cases h0 : r = 0
  · subst h0
    rw [Real.zero_rpow (by linarith : -α ≠ 0)]
    simp
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
  by_cases h1 : r ≤ 1
  · have hr1 : 1 ≤ r⁻¹ := (one_le_inv₀ hrpos).mpr h1
    calc r ^ (-α) = (r ^ α)⁻¹ := Real.rpow_neg hr α
      _ = (r⁻¹) ^ α := (Real.inv_rpow hr α).symm
      _ ≤ (r⁻¹) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hα2
      _ = (r ^ (2 : ℝ))⁻¹ := Real.inv_rpow hr 2
      _ = r ^ (-(2 : ℝ)) := (Real.rpow_neg hr 2).symm
      _ ≤ r ^ (-(2 : ℝ)) + 1 := le_add_of_nonneg_right zero_le_one
  · have h1' : 1 ≤ r := le_of_lt (lt_of_not_ge h1)
    have hneg : -α ≤ 0 := by linarith
    calc r ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1' hneg
      _ ≤ r ^ (-(2 : ℝ)) + 1 := by
          have : 0 ≤ r ^ (-(2 : ℝ)) := Real.rpow_nonneg hr _
          linarith

/-- The radial ball integral `∫_{B_1} |y|^{-2} dy = 4π` in `ℝ³`. -/
lemma swarm_ballRpowIntegral_two : RieszChaos.SwarmM10.ballRpowIntegral 2 = 4 * Real.pi := by
  unfold RieszChaos.SwarmM10.ballRpowIntegral
  rw [integral_indicator measurableSet_ball]
  have h := CoulombCutoff.integral_rpow_norm_ball (s := 2) (r := 1) (by norm_num) (by norm_num)
  convert h using 2 <;> norm_num

/-- Uniform weighted Riesz-potential bound for the `BaseProfile` spatial
density, with an explicit constant depending only on the uniform `L∞` bound. -/
lemma uniform_spatialDensity_potential {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : C2Profile α T f) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ s (hs : s ∈ profileTimeInterval T), ∀ Y : Pos,
      Integrable (fun x : Pos => ‖x - Y‖ ^ (-α) * spatialDensity f s x) volume ∧
      ∫ x : Pos, ‖x - Y‖ ^ (-α) * spatialDensity f s x ≤ J := by
  classical
  obtain ⟨R, hR0, hR⟩ := RieszChaos.ProofsB.exists_spatialDensity_bound hbase
  refine ⟨R * (4 * Real.pi) + 2, by positivity, fun s hs Y => ?_⟩
  let w : Pos → ℝ := spatialDensity f s
  have hw0 : ∀ x : Pos, 0 ≤ w x := fun x => pr_spatialDensity_nonneg hbase hs x
  have hw_int : Integrable w volume := pr_spatialDensity_integrable hbase hs
  have hwR : ∀ x : Pos, w x ≤ R := fun x => by
    have := hR s hs x
    rwa [abs_of_nonneg (hw0 x)] at this
  have hint_ball : Integrable (fun x : Pos =>
      (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) volume :=
    RieszChaos.SwarmM10.integrable_indicator_ball_sub_rpow (by norm_num : (2 : ℝ) < 3) Y
  have hmeas_pot2 : AEStronglyMeasurable
      (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ)) * w x) volume :=
    (((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _).aestronglyMeasurable).mul
      hw_int.aestronglyMeasurable
  have hmaj : Integrable (fun x : Pos =>
      R * ((Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x) volume :=
    (hint_ball.const_mul R).add hw_int
  have hint_pot2 : Integrable (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ)) * w x) volume := by
    refine hmaj.mono' hmeas_pot2 ?_
    filter_upwards with x
    change ‖‖x - Y‖ ^ (-(2 : ℝ)) * w x‖ ≤
      R * ((Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x
    have hnn : 0 ≤ ‖x - Y‖ ^ (-(2 : ℝ)) * w x :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 x)
    rw [Real.norm_of_nonneg hnn]
    by_cases hx : x ∈ Metric.ball Y 1
    · have hind : (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x =
          ‖x - Y‖ ^ (-(2 : ℝ)) := Set.indicator_of_mem hx _
      rw [hind]
      have hle : ‖x - Y‖ ^ (-(2 : ℝ)) * w x ≤ ‖x - Y‖ ^ (-(2 : ℝ)) * R :=
        mul_le_mul_of_nonneg_left (hwR x) (Real.rpow_nonneg (norm_nonneg _) _)
      nlinarith [hle, hw0 x, Real.rpow_nonneg (norm_nonneg (x - Y)) (-(2 : ℝ))]
    · have hind : (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x = 0 :=
        Set.indicator_of_notMem hx _
      rw [hind]
      have hx1 : (1 : ℝ) ≤ ‖x - Y‖ := by
        have hdist : (1 : ℝ) ≤ dist x Y := by
          rw [Metric.mem_ball] at hx
          push_neg at hx
          exact hx
        simpa [dist_eq_norm] using hdist
      have hpow : ‖x - Y‖ ^ (-(2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
      have := mul_le_mul_of_nonneg_right hpow (hw0 x)
      simpa using this
  have hpot2_le : ∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * w x ≤ R * (4 * Real.pi) + 1 := by
    have hmono : ∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * w x ≤
        ∫ x : Pos, R * ((Metric.ball Y 1).indicator
          (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x := by
      refine integral_mono hint_pot2 hmaj ?_
      intro x
      change ‖x - Y‖ ^ (-(2 : ℝ)) * w x ≤
        R * ((Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x
      by_cases hx : x ∈ Metric.ball Y 1
      · have hind : (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x =
            ‖x - Y‖ ^ (-(2 : ℝ)) := Set.indicator_of_mem hx _
        rw [hind]
        have h1 := mul_le_mul_of_nonneg_left (hwR x) (Real.rpow_nonneg (norm_nonneg (x - Y)) (-(2 : ℝ)))
        nlinarith [h1, hw0 x, Real.rpow_nonneg (norm_nonneg (x - Y)) (-(2 : ℝ))]
      · have hind : (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x = 0 :=
          Set.indicator_of_notMem hx _
        rw [hind]
        have hx1 : (1 : ℝ) ≤ ‖x - Y‖ := by
          have hdist : (1 : ℝ) ≤ dist x Y := by
            rw [Metric.mem_ball] at hx; push_neg at hx; exact hx
          simpa [dist_eq_norm] using hdist
        have hpow : ‖x - Y‖ ^ (-(2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
        have := mul_le_mul_of_nonneg_right hpow (hw0 x)
        simpa using this
    have hcalc : (∫ x : Pos, R * ((Metric.ball Y 1).indicator
          (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x) =
        R * (∫ x : Pos, (Metric.ball Y 1).indicator
          (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + ∫ x : Pos, w x := by
      rw [integral_add (hint_ball.const_mul R) hw_int, integral_const_mul]
    have hball : (∫ x : Pos, (Metric.ball Y 1).indicator
        (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) = 4 * Real.pi := by
      rw [RieszChaos.SwarmM10.integral_indicator_ball_sub_radius Y 1]
      rw [RieszChaos.SwarmM10.ball_rpow_integral_eq (α := 2) (r := 1) (by norm_num)]
      rw [swarm_ballRpowIntegral_two]
      norm_num
    have hw1 : (∫ x : Pos, w x) = 1 := pr_spatialDensity_integral hbase hs
    calc ∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * w x
        ≤ ∫ x : Pos, R * ((Metric.ball Y 1).indicator
            (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x := hmono
      _ = R * (4 * Real.pi) + 1 := by rw [hcalc, hball, hw1]
  have hdom : ∀ x : Pos, ‖x - Y‖ ^ (-α) * w x ≤
      (‖x - Y‖ ^ (-(2 : ℝ)) + 1) * w x := by
    intro x
    exact mul_le_mul_of_nonneg_right
      (rpow_neg_le_inv_sq_add_one hα1 hα2 (norm_nonneg _)) (hw0 x)
  have htarget : Integrable (fun x : Pos => ‖x - Y‖ ^ (-α) * w x) volume := by
    have hmaj2 : Integrable (fun x : Pos => (‖x - Y‖ ^ (-(2 : ℝ)) + 1) * w x) volume := by
      have hin : Integrable (fun x : Pos => (‖x - Y‖ ^ (-(2 : ℝ)) + 1) * w x) volume := by
        have := hint_pot2.add hw_int
        refine this.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]; ring
      exact hin
    refine hmaj2.mono' ?_ ?_
    · exact (((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _).aestronglyMeasurable).mul
        hw_int.aestronglyMeasurable
    · filter_upwards with x
      have hnn : 0 ≤ ‖x - Y‖ ^ (-α) * w x :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 x)
      rw [Real.norm_of_nonneg hnn]
      exact hdom x
  refine ⟨htarget, ?_⟩
  have hbound2 : ∫ x : Pos, (‖x - Y‖ ^ (-(2 : ℝ)) + 1) * w x =
      (∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * w x) + ∫ x : Pos, w x := by
    have : (fun x : Pos => (‖x - Y‖ ^ (-(2 : ℝ)) + 1) * w x) =
        fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ)) * w x + w x := by
      funext x; ring
    rw [this]
    have h := integral_add hint_pot2 hw_int
    exact h
  calc ∫ x : Pos, ‖x - Y‖ ^ (-α) * w x
      ≤ ∫ x : Pos, (‖x - Y‖ ^ (-(2 : ℝ)) + 1) * w x := by
        refine integral_mono htarget ?_ hdom
        have := hint_pot2.add hw_int
        refine this.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]; ring
    _ = (∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * w x) + ∫ x : Pos, w x := hbound2
    _ ≤ (R * (4 * Real.pi) + 1) + 1 := by
        rw [pr_spatialDensity_integral hbase hs]
        linarith
    _ = R * (4 * Real.pi) + 2 := by ring

/-- Uniform weighted Coulomb potential bound for the `BaseProfile` spatial
density: `∫ |x - Y|^{-2} ρ_s(x) dx ≤ J` uniformly in `s` and `Y`. -/
lemma uniform_spatialDensity_potential_two {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ s (hs : s ∈ profileTimeInterval T), ∀ Y : Pos,
      Integrable (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ)) * spatialDensity f s x) volume ∧
      ∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * spatialDensity f s x ≤ J := by
  classical
  obtain ⟨R, hR0, hR⟩ := RieszChaos.ProofsB.exists_spatialDensity_bound hbase
  refine ⟨R * (4 * Real.pi) + 1, by positivity, fun s hs Y => ?_⟩
  let w : Pos → ℝ := spatialDensity f s
  have hw0 : ∀ x : Pos, 0 ≤ w x := fun x => pr_spatialDensity_nonneg hbase hs x
  have hw_int : Integrable w volume := pr_spatialDensity_integrable hbase hs
  have hwR : ∀ x : Pos, w x ≤ R := fun x => by
    have := hR s hs x
    rwa [abs_of_nonneg (hw0 x)] at this
  have hint_ball : Integrable (fun x : Pos =>
      (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) volume :=
    RieszChaos.SwarmM10.integrable_indicator_ball_sub_rpow (by norm_num : (2 : ℝ) < 3) Y
  have hmeas_pot2 : AEStronglyMeasurable
      (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ)) * w x) volume :=
    (((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _).aestronglyMeasurable).mul
      hw_int.aestronglyMeasurable
  have hmaj : Integrable (fun x : Pos =>
      R * ((Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x) volume :=
    (hint_ball.const_mul R).add hw_int
  have hint_pot2 : Integrable (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ)) * w x) volume := by
    refine hmaj.mono' hmeas_pot2 ?_
    filter_upwards with x
    change ‖‖x - Y‖ ^ (-(2 : ℝ)) * w x‖ ≤
      R * ((Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x
    have hnn : 0 ≤ ‖x - Y‖ ^ (-(2 : ℝ)) * w x :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 x)
    rw [Real.norm_of_nonneg hnn]
    by_cases hx : x ∈ Metric.ball Y 1
    · have hind : (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x =
          ‖x - Y‖ ^ (-(2 : ℝ)) := Set.indicator_of_mem hx _
      rw [hind]
      have hle : ‖x - Y‖ ^ (-(2 : ℝ)) * w x ≤ ‖x - Y‖ ^ (-(2 : ℝ)) * R :=
        mul_le_mul_of_nonneg_left (hwR x) (Real.rpow_nonneg (norm_nonneg _) _)
      nlinarith [hle, hw0 x, Real.rpow_nonneg (norm_nonneg (x - Y)) (-(2 : ℝ))]
    · have hind : (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x = 0 :=
        Set.indicator_of_notMem hx _
      rw [hind]
      have hx1 : (1 : ℝ) ≤ ‖x - Y‖ := by
        have hdist : (1 : ℝ) ≤ dist x Y := by
          rw [Metric.mem_ball] at hx
          push_neg at hx
          exact hx
        simpa [dist_eq_norm] using hdist
      have hpow : ‖x - Y‖ ^ (-(2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
      have := mul_le_mul_of_nonneg_right hpow (hw0 x)
      simpa using this
  have hpot2_le : ∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * w x ≤ R * (4 * Real.pi) + 1 := by
    have hmono : ∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * w x ≤
        ∫ x : Pos, R * ((Metric.ball Y 1).indicator
          (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x := by
      refine integral_mono hint_pot2 hmaj ?_
      intro x
      change ‖x - Y‖ ^ (-(2 : ℝ)) * w x ≤
        R * ((Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x
      by_cases hx : x ∈ Metric.ball Y 1
      · have hind : (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x =
            ‖x - Y‖ ^ (-(2 : ℝ)) := Set.indicator_of_mem hx _
        rw [hind]
        have h1 := mul_le_mul_of_nonneg_left (hwR x) (Real.rpow_nonneg (norm_nonneg (x - Y)) (-(2 : ℝ)))
        nlinarith [h1, hw0 x, Real.rpow_nonneg (norm_nonneg (x - Y)) (-(2 : ℝ))]
      · have hind : (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x = 0 :=
          Set.indicator_of_notMem hx _
        rw [hind]
        have hx1 : (1 : ℝ) ≤ ‖x - Y‖ := by
          have hdist : (1 : ℝ) ≤ dist x Y := by
            rw [Metric.mem_ball] at hx; push_neg at hx; exact hx
          simpa [dist_eq_norm] using hdist
        have hpow : ‖x - Y‖ ^ (-(2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
        have := mul_le_mul_of_nonneg_right hpow (hw0 x)
        simpa using this
    have hcalc : (∫ x : Pos, R * ((Metric.ball Y 1).indicator
          (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x) =
        R * (∫ x : Pos, (Metric.ball Y 1).indicator
          (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + ∫ x : Pos, w x := by
      rw [integral_add (hint_ball.const_mul R) hw_int, integral_const_mul]
    have hball : (∫ x : Pos, (Metric.ball Y 1).indicator
        (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) = 4 * Real.pi := by
      rw [RieszChaos.SwarmM10.integral_indicator_ball_sub_radius Y 1]
      rw [RieszChaos.SwarmM10.ball_rpow_integral_eq (α := 2) (r := 1) (by norm_num)]
      rw [swarm_ballRpowIntegral_two]
      norm_num
    have hw1 : (∫ x : Pos, w x) = 1 := pr_spatialDensity_integral hbase hs
    calc ∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * w x
        ≤ ∫ x : Pos, R * ((Metric.ball Y 1).indicator
            (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ))) x) + w x := hmono
      _ = R * (4 * Real.pi) + 1 := by rw [hcalc, hball, hw1]
  exact ⟨hint_pot2, hpot2_le⟩

/-- Uniform weighted endpoint majorant integrability and integral bound for
the spatial density: there is one constant `C` such that for every
`s ∈ profileTimeInterval T` and `X ≠ X'`,
`∫ (|x - X|^{-2} + 1) (|x - X'|^{-2} + 1) ρ_s(x) dx ≤ C (1 + |X - X'|^{-1})`,
with the integrand integrable. -/
lemma endpoint_majorant_rho_bound_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s (hs : s ∈ profileTimeInterval T), ∀ X X' : Pos, X ≠ X' →
      Integrable (fun x : Pos => (‖x - X‖ ^ (-(2 : ℝ)) + 1) *
          (‖x - X'‖ ^ (-(2 : ℝ)) + 1) * spatialDensity f s x) volume ∧
      ∫ x : Pos, (‖x - X‖ ^ (-(2 : ℝ)) + 1) * (‖x - X'‖ ^ (-(2 : ℝ)) + 1) *
          spatialDensity f s x ≤ C * (1 + ‖X - X'‖⁻¹) := by
  classical
  obtain ⟨Cw, hCw0, hCw_all⟩ := spatialDensity_weight4 hbase
  obtain ⟨J, hJ0, hJ_all⟩ := uniform_spatialDensity_potential_two hbase
  let C0 : ℝ := 32 * J + RieszChaos.SwarmM10.nearConst 2 Cw
  have hC0nonneg : 0 ≤ C0 := by
    have h1 : 0 ≤ 32 * J := mul_nonneg (by norm_num) hJ0
    have h2 : 0 ≤ RieszChaos.SwarmM10.nearConst 2 Cw :=
      RieszChaos.SwarmM10.nearConst_nonneg hCw0
    dsimp [C0]; linarith
  refine ⟨C0 + 2 * J + 1, by positivity, fun s hs X X' hd => ?_⟩
  let w : Pos → ℝ := spatialDensity f s
  have hw0 : ∀ x : Pos, 0 ≤ w x := fun x => pr_spatialDensity_nonneg hbase hs x
  have hw_meas : AEStronglyMeasurable w volume :=
    (pr_spatialDensity_integrable hbase hs).aestronglyMeasurable
  have hw : ∀ x : Pos, w x ≤ Cw * (1 + ‖x‖) ^ (-(4 : ℝ)) := fun x => hCw_all s hs x
  have hJ : ∀ Y : Pos, Integrable (fun x : Pos => ‖x - Y‖ ^ (-(2 : ℝ)) * w x) volume ∧
      ∫ x : Pos, ‖x - Y‖ ^ (-(2 : ℝ)) * w x ≤ J := fun Y => hJ_all s hs Y
  have hconv : ∫ x : Pos, (‖x - X‖ ^ (-(2 : ℝ)) * ‖x - X'‖ ^ (-(2 : ℝ))) * w x ≤
      C0 * (1 + ‖X - X'‖⁻¹) := by
    have hdpos : 0 < ‖X - X'‖ := by
      apply norm_pos_iff.mpr; exact sub_ne_zero.mpr hd
    have hinv0 : (0 : ℝ) ≤ ‖X - X'‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have hone : (0 : ℝ) ≤ 1 + ‖X - X'‖⁻¹ := by linarith
    by_cases hhalf : (1 / 2 : ℝ) ≤ ‖X - X'‖
    · have hfar := RieszChaos.SwarmM10.weighted_riesz_conv_far (α := (2 : ℝ)) (J := J)
        (by norm_num) le_rfl hw0 hw_meas hd hhalf hJ
      have h2 : 0 ≤ RieszChaos.SwarmM10.nearConst 2 Cw :=
        RieszChaos.SwarmM10.nearConst_nonneg hCw0
      have h32 : (2 : ℝ) ^ ((2 : ℝ) + 3) = 32 := by norm_num
      rw [h32] at hfar
      have hcoef : 32 * J ≤ C0 := by
        dsimp [C0]; linarith
      exact hfar.trans (mul_le_mul_of_nonneg_right hcoef hone)
    · have hle : ‖X - X'‖ ≤ 1 / 2 := le_of_not_ge hhalf
      have hnear := RieszChaos.SwarmM10.weighted_riesz_conv_near (α := (2 : ℝ)) (Cw := Cw)
        (by norm_num) le_rfl hCw0 hw0 hw_meas hw hd hle (fun Y => (hJ Y).1)
      have h1 : 0 ≤ 32 * J := mul_nonneg (by norm_num) hJ0
      have hnc : 0 ≤ RieszChaos.SwarmM10.nearConst 2 Cw :=
        RieszChaos.SwarmM10.nearConst_nonneg hCw0
      have hcoef : RieszChaos.SwarmM10.nearConst 2 Cw ≤ C0 := by
        dsimp [C0]; linarith
      calc ∫ x : Pos, (‖x - X‖ ^ (-(2 : ℝ)) * ‖x - X'‖ ^ (-(2 : ℝ))) * w x
          ≤ RieszChaos.SwarmM10.nearConst 2 Cw * ‖X - X'‖⁻¹ := hnear
        _ ≤ RieszChaos.SwarmM10.nearConst 2 Cw * (1 + ‖X - X'‖⁻¹) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hnc
        _ ≤ C0 * (1 + ‖X - X'‖⁻¹) := mul_le_mul_of_nonneg_right hcoef hone
  let a : Pos → ℝ := fun x => ‖x - X‖ ^ (-(2 : ℝ))
  let b : Pos → ℝ := fun x => ‖x - X'‖ ^ (-(2 : ℝ))
  have ha_int : Integrable (fun x : Pos => a x * w x) volume := (hJ X).1
  have hb_int : Integrable (fun x : Pos => b x * w x) volume := (hJ X').1
  have hw_int : Integrable w volume := pr_spatialDensity_integrable hbase hs
  have hma : Measurable a :=
    (measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _
  have hmb : Measurable b :=
    (measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _
  have hmeas_ab : AEStronglyMeasurable (fun x : Pos => a x * b x * w x) volume :=
    ((hma.mul hmb).aestronglyMeasurable).mul hw_meas
  have hab_int : Integrable (fun x : Pos => a x * b x * w x) volume := by
    have hmaj : Integrable (fun x : Pos =>
        (4 * ‖X - X'‖ ^ (-(2 : ℝ))) * (a x * w x + b x * w x)) volume :=
      (ha_int.add hb_int).const_mul _
    refine hmaj.mono' hmeas_ab ?_
    filter_upwards with x
    change ‖a x * b x * w x‖ ≤ (4 * ‖X - X'‖ ^ (-(2 : ℝ))) * (a x * w x + b x * w x)
    have hpw := RieszChaos.SwarmM10.rpow_conv_pointwise_le (α := 2) (by norm_num) (x := x) hd
    have hmul := mul_le_mul_of_nonneg_right hpw (hw0 x)
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h2] at hmul
    have hnn : 0 ≤ a x * b x * w x :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg (x - X)) (-(2 : ℝ)))
        (Real.rpow_nonneg (norm_nonneg (x - X')) (-(2 : ℝ)))) (hw0 x)
    rw [Real.norm_of_nonneg hnn]
    calc a x * b x * w x
        ≤ (4 * ‖X - X'‖ ^ (-(2 : ℝ)) * (a x + b x)) * w x := hmul
      _ = (4 * ‖X - X'‖ ^ (-(2 : ℝ))) * (a x * w x + b x * w x) := by ring
  have hG_eq : (∫ x : Pos, (a x + 1) * (b x + 1) * w x) =
      (∫ x : Pos, a x * b x * w x) + (∫ x : Pos, a x * w x) +
        (∫ x : Pos, b x * w x) + (∫ x : Pos, w x) := by
    let f1 : Pos → ℝ := fun x => a x * b x * w x
    let f2 : Pos → ℝ := fun x => a x * w x
    let f3 : Pos → ℝ := fun x => b x * w x
    let f4 : Pos → ℝ := w
    have hp : (fun x : Pos => (a x + 1) * (b x + 1) * w x) = f1 + f2 + f3 + f4 := by
      funext x; simp only [f1, f2, f3, f4, Pi.add_apply]; ring
    have i1 : Integrable f1 volume := hab_int
    have i2 : Integrable f2 volume := ha_int
    have i3 : Integrable f3 volume := hb_int
    have i4 : Integrable f4 volume := hw_int
    have i12 : Integrable (f1 + f2) volume := i1.add i2
    have i123 : Integrable (f1 + f2 + f3) volume := i12.add i3
    have e1 : (∫ x : Pos, (f1 + f2 + f3 + f4) x) =
        (∫ x : Pos, (f1 + f2 + f3) x) + (∫ x : Pos, f4 x) := by
      simpa only [Pi.add_apply] using integral_add i123 i4
    have e2 : (∫ x : Pos, (f1 + f2 + f3) x) =
        (∫ x : Pos, (f1 + f2) x) + (∫ x : Pos, f3 x) := by
      simpa only [Pi.add_apply] using integral_add i12 i3
    have e3 : (∫ x : Pos, (f1 + f2) x) =
        (∫ x : Pos, f1 x) + (∫ x : Pos, f2 x) := by
      simpa only [Pi.add_apply] using integral_add i1 i2
    have e4 : (∫ x : Pos, f1 x) = ∫ x : Pos, a x * b x * w x := rfl
    have e5 : (∫ x : Pos, f2 x) = ∫ x : Pos, a x * w x := rfl
    have e6 : (∫ x : Pos, f3 x) = ∫ x : Pos, b x * w x := rfl
    have e7 : (∫ x : Pos, f4 x) = ∫ x : Pos, w x := rfl
    calc (∫ x : Pos, (a x + 1) * (b x + 1) * w x)
        = ∫ x : Pos, (f1 + f2 + f3 + f4) x := by rw [hp]
      _ = (∫ x : Pos, (f1 + f2 + f3) x) + (∫ x : Pos, f4 x) := e1
      _ = ((∫ x : Pos, (f1 + f2) x) + (∫ x : Pos, f3 x)) + (∫ x : Pos, f4 x) := by
          rw [e2]
      _ = ((∫ x : Pos, f1 x) + (∫ x : Pos, f2 x)) + (∫ x : Pos, f3 x) +
            (∫ x : Pos, f4 x) := by rw [e3]
      _ = (∫ x : Pos, a x * b x * w x) + (∫ x : Pos, a x * w x) +
            (∫ x : Pos, b x * w x) + (∫ x : Pos, w x) := by
          rw [e4, e5, e6, e7]
  have hG_int : Integrable (fun x : Pos => (a x + 1) * (b x + 1) * w x) volume := by
    let f1 : Pos → ℝ := fun x => a x * b x * w x
    let f2 : Pos → ℝ := fun x => a x * w x
    let f3 : Pos → ℝ := fun x => b x * w x
    let f4 : Pos → ℝ := w
    have hp : (fun x : Pos => (a x + 1) * (b x + 1) * w x) = f1 + f2 + f3 + f4 := by
      funext x; simp only [f1, f2, f3, f4, Pi.add_apply]; ring
    have i1 : Integrable f1 volume := hab_int
    have i2 : Integrable f2 volume := ha_int
    have i3 : Integrable f3 volume := hb_int
    have i4 : Integrable f4 volume := hw_int
    have hall : Integrable (f1 + f2 + f3 + f4) volume := ((i1.add i2).add i3).add i4
    rw [hp]; exact hall
  refine ⟨hG_int, ?_⟩
  have hinv0 : (0 : ℝ) ≤ ‖X - X'‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have hfactor : ∀ c : ℝ, 0 ≤ c → c ≤ c * (1 + ‖X - X'‖⁻¹) := by
    intro c hc
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * (1 + ‖X - X'‖⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + ‖X - X'‖⁻¹) hc
  have hJX := (hJ X).2
  have hJX' := (hJ X').2
  have hw_int_eq : ∫ x : Pos, w x = 1 := pr_spatialDensity_integral hbase hs
  calc ∫ x : Pos, (‖x - X‖ ^ (-(2 : ℝ)) + 1) * (‖x - X'‖ ^ (-(2 : ℝ)) + 1) *
        spatialDensity f s x
      = (∫ x : Pos, a x * b x * w x) + (∫ x : Pos, a x * w x) +
          (∫ x : Pos, b x * w x) + (∫ x : Pos, w x) := hG_eq
    _ ≤ C0 * (1 + ‖X - X'‖⁻¹) + J * (1 + ‖X - X'‖⁻¹) +
          J * (1 + ‖X - X'‖⁻¹) + 1 * (1 + ‖X - X'‖⁻¹) := by
        refine add_le_add (add_le_add (add_le_add hconv ?_) ?_) ?_
        · exact le_trans hJX (hfactor J hJ0)
        · exact le_trans hJX' (hfactor J hJ0)
        · rw [hw_int_eq, one_mul]; linarith
    _ = (C0 + 2 * J + 1) * (1 + ‖X - X'‖⁻¹) := by ring

/-- Measurability in the first phase variable of the physical linearised
kernel at a fixed second argument. -/
lemma measurable_linearisedKernel_right {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    Measurable (fun w : Phase => linearisedKernel α f s w z) := by
  have hψ : Measurable (fun w : Phase => velocityScore f s w) :=
    (pr_score_continuous hbase hs).measurable
  have hpos : Measurable (fun w : Phase => position w - position z) :=
    measurable_fst.sub measurable_const
  have hK : Measurable (fun w : Phase => rieszKernel α (position w - position z)) :=
    (pr_rieszKernel_measurable α).comp hpos
  have hE : Measurable (fun w : Phase => rieszField α f s (position w)) := by
    have hm := pr_kernel_field_measurable (f := f) hbase hs (pr_rieszKernel_measurable α)
    exact hm.comp measurable_fst
  have hinner : Measurable (fun w : Phase => ⟪velocityScore f s w,
      rieszKernel α (position w - position z) - rieszField α f s (position w)⟫_ℝ) :=
    hψ.inner (hK.sub hE)
  simpa [linearisedKernel, linearisedForceKernel] using hinner

/-- Measurability of the `eNorm` of a product of two linearised kernels. -/
lemma measurable_linearisedKernel_eNorm {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z z' : Phase) :
    Measurable (fun w : Phase =>
      ‖linearisedKernel α f s w z * linearisedKernel α f s w z'‖ₑ) := by
  have hprod : Measurable (fun w : Phase =>
      linearisedKernel α f s w z * linearisedKernel α f s w z') :=
    (measurable_linearisedKernel_right hbase hs z).mul
      (measurable_linearisedKernel_right hbase hs z')
  have heq : (fun w : Phase =>
        ‖linearisedKernel α f s w z * linearisedKernel α f s w z'‖ₑ) =
      fun w : Phase => ENNReal.ofReal
        |linearisedKernel α f s w z * linearisedKernel α f s w z'| := by
    funext w; rw [Real.eNorm_eq_ofReal_abs]
  rw [heq]
  exact (continuous_abs.measurable.comp hprod).ennreal_ofReal

/-- If a nonnegative measurable spatial profile `G` is integrable against the
spatial density `ρ_s`, then `G ∘ position` is integrable against the
phase-space measure `vlasovMeasure f s`, with the expected Fubini identity. -/
lemma integrable_phase_of_spatial_majorant {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {G : Pos → ℝ} (hGm : Measurable G) (hG0 : ∀ x : Pos, 0 ≤ G x)
    (hρG : Integrable (fun x : Pos => G x * spatialDensity f s x) volume) :
    Integrable (fun w : Phase => G (position w) * f s w) volume ∧
      (∫ w : Phase, G (position w) * f s w ∂volume) =
        ∫ x : Pos, G x * spatialDensity f s x ∂volume := by
  classical
  have hfs_meas : Measurable (f s) :=
    (hbase.contDiff_two s hs).continuous.measurable
  have hmeas_prod : AEStronglyMeasurable
      (fun p : Pos × Pos => G p.1 * f s p) (volume.prod volume) :=
    (((hGm.comp measurable_fst).mul hfs_meas).aestronglyMeasurable)
  have hsl : ∀ x : Pos, Integrable (fun v : Pos => G x * f s (x, v)) volume := by
    intro x
    exact (hbase.classical.spatialDensity_integrable s hs x).const_mul (G x)
  have houter_eq : ∀ x : Pos,
      ∫ v : Pos, ‖G x * f s (x, v)‖ ∂volume = G x * spatialDensity f s x := by
    intro x
    have hpoint : (fun v : Pos => ‖G x * f s (x, v)‖) =
        fun v : Pos => G x * f s (x, v) := by
      funext v
      exact Real.norm_of_nonneg
        (mul_nonneg (hG0 x) (le_of_lt (hbase.positive s hs (x, v))))
    rw [hpoint]
    have h := integral_const_mul (μ := volume) (G x) (fun v : Pos => f s (x, v))
    simpa [spatialDensity] using h
  have houter : Integrable (fun x : Pos => ∫ v : Pos, ‖G x * f s (x, v)‖ ∂volume) volume := by
    refine hρG.congr (Filter.Eventually.of_forall fun x => ?_)
    exact (houter_eq x).symm
  have hintProd : Integrable (fun p : Pos × Pos => G p.1 * f s p) (volume.prod volume) :=
    (integrable_prod_iff hmeas_prod).mpr ⟨Filter.Eventually.of_forall hsl, houter⟩
  have hintPhase : Integrable (fun w : Phase => G (position w) * f s w) volume := by
    rw [Measure.volume_eq_prod]
    change Integrable (fun z : Pos × Pos => G z.1 * f s z) (volume.prod volume)
    exact hintProd
  refine ⟨hintPhase, ?_⟩
  have houter_eq' : ∀ x : Pos,
      ∫ v : Pos, G x * f s (x, v) = G x * spatialDensity f s x := by
    intro x
    have h := integral_const_mul (μ := volume) (G x) (fun v : Pos => f s (x, v))
    simpa [spatialDensity] using h
  rw [Measure.volume_eq_prod]
  change (∫ z : Pos × Pos, G z.1 * f s z ∂(volume.prod volume)) =
    ∫ x : Pos, G x * spatialDensity f s x ∂volume
  rw [integral_prod _ hintProd]
  apply integral_congr_ae
  filter_upwards with x
  exact houter_eq' x


/-- **Physical composition majorant.** For `1 < α ≤ 2` and a `BaseProfile`,
there is a profile-level constant `C ≥ 0` such that for every
`s ∈ profileTimeInterval T` and almost every `(z,z')` with respect to
`vlasovMeasure f s × vlasovMeasure f s`,

`∫⁻ w, ‖linearisedKernel α f s w z · linearisedKernel α f s w z'‖ₑ ∂μ_s`
`  ≤ ofReal (C (1 + |x_z - x_z'|⁻¹))`.

This is the analytic input consumed by `hT4_of_physCompOnly`. -/
theorem exists_physCompMajorant {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : C2Profile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s (hs : s ∈ profileTimeInterval T),
      ∀ᵐ p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)),
        ∫⁻ w, ‖linearisedKernel α f s w p.1 * linearisedKernel α f s w p.2‖ₑ
            ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (schatten4PhysMajorant C p.1 p.2) := by
  classical
  obtain ⟨Cψ, hCψ0, hψ_all⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨CE, hCE0, hE_all⟩ := hbase.field_boundedLipschitz.bounded
  obtain ⟨Cint, hCint0, hCint_all⟩ := endpoint_majorant_rho_bound_uniform hbase
  let B : ℝ := Cψ * (1 + CE)
  have hB0 : 0 ≤ B := mul_nonneg hCψ0 (by linarith)
  refine ⟨B ^ 2 * Cint, mul_nonneg (sq_nonneg B) hCint0, fun s hs => ?_⟩
  have hψs : ∀ w : Phase, ‖velocityScore f s w‖ ≤ Cψ := fun w => hψ_all s hs w
  have hEs : ∀ x : Pos, ‖rieszField α f s x‖ ≤ CE := fun x => by
    have h := hE_all s hs (x, (0 : Pos))
    simpa [position] using h
  have hpoint := abs_linearisedKernel_le hα1 hα2 hbase hs hCψ0 hCE0 hψs hEs
  -- the set where `position p.1 = position p.2` is null for `μ_s × μ_s`
  have hdiag : ∀ᵐ p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)),
      position p.1 ≠ position p.2 := by
    have hfibre_meas : ∀ z : Phase,
        MeasurableSet {z' : Phase | position z' = position z} := by
      intro z
      exact measurableSet_eq_fun measurable_fst measurable_const
    have hfibre_zero : ∀ z : Phase,
        (vlasovMeasure f s) {z' : Phase | position z' = position z} = 0 := by
      intro z
      have hvol0 : (volume : Measure Phase) {z' : Phase | position z' = position z} = 0 := by
        have hsub : {z' : Phase | position z' = position z} ⊆
            ({position z} : Set Pos) ×ˢ (Set.univ : Set Pos) := by
          intro z' hz'
          exact ⟨hz', trivial⟩
        have hprod0 : (volume : Measure Phase)
            (({position z} : Set Pos) ×ˢ (Set.univ : Set Pos)) = 0 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          simp
        exact measure_mono_null hsub hprod0
      rw [vlasovMeasure, withDensity_apply _ (hfibre_meas z)]
      rw [Measure.restrict_eq_zero.mpr hvol0]
      simp
    have hset_meas : MeasurableSet {p : Phase × Phase | position p.1 = position p.2} := by
      have h1 : Measurable (fun p : Phase × Phase => position p.1) :=
        measurable_fst.comp measurable_fst
      have h2 : Measurable (fun p : Phase × Phase => position p.2) :=
        measurable_fst.comp measurable_snd
      exact measurableSet_eq_fun h1 h2
    have hset_meas' : MeasurableSet {p : Phase × Phase | position p.1 ≠ position p.2} :=
      hset_meas.compl
    rw [Measure.ae_prod_iff_ae_ae hset_meas']
    filter_upwards with z
    rw [MeasureTheory.ae_iff]
    have hset : {z' : Phase | ¬ position z ≠ position z'} =
        {z' : Phase | position z' = position z} := by
      ext z'; simp [eq_comm]
    rw [hset]
    exact hfibre_zero z
  filter_upwards [hdiag] with p hp
  rcases p with ⟨z, z'⟩
  have hXdiff : position z ≠ position z' := hp
  obtain ⟨hIntG, hBoundG⟩ := hCint_all s hs (position z) (position z') hXdiff
  let G : Pos → ℝ := fun x =>
    (‖x - position z‖ ^ (-(2 : ℝ)) + 1) *
      (‖x - position z'‖ ^ (-(2 : ℝ)) + 1)
  have hGm : Measurable G := by
    have h1 : Measurable (fun x : Pos => ‖x - position z‖ ^ (-(2 : ℝ))) :=
      (measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _
    have h2 : Measurable (fun x : Pos => ‖x - position z'‖ ^ (-(2 : ℝ))) :=
      (measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _
    exact (h1.add measurable_const).mul (h2.add measurable_const)
  have hG0 : ∀ x : Pos, 0 ≤ G x := by
    intro x
    exact mul_nonneg (by positivity) (by positivity)
  have hρG : Integrable (fun x : Pos => G x * spatialDensity f s x) volume := hIntG
  obtain ⟨hIntPhase, hIntEq⟩ :=
    integrable_phase_of_spatial_majorant hbase hs hGm hG0 hρG
  -- convert the `μ_s`-lintegral into a Lebesgue lintegral
  have hconv_int : (∫⁻ w, ‖linearisedKernel α f s w z *
        linearisedKernel α f s w z'‖ₑ ∂(vlasovMeasure f s)) =
      ∫⁻ w : Phase, ENNReal.ofReal
        (‖linearisedKernel α f s w z * linearisedKernel α f s w z'‖ * f s w) ∂volume := by
    have hfE : Measurable (fun w : Phase => ENNReal.ofReal (f s w)) :=
      pr_density_measurable hbase hs
    have hgmeas : Measurable (fun w : Phase =>
        ‖linearisedKernel α f s w z * linearisedKernel α f s w z'‖ₑ) :=
      measurable_linearisedKernel_eNorm hbase hs z z'
    rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hfE hgmeas]
    refine lintegral_congr fun w => ?_
    change ENNReal.ofReal (f s w) *
        ‖linearisedKernel α f s w z * linearisedKernel α f s w z'‖ₑ = _
    rw [Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_mul (le_of_lt (hbase.positive s hs w))]
    congr 1
    rw [Real.norm_eq_abs]
    ring
  -- pointwise bound of the product by `B^2 G`
  have hpt_bound : ∀ w : Phase,
      ‖linearisedKernel α f s w z * linearisedKernel α f s w z'‖ ≤
        B ^ 2 * G (position w) := by
    intro w
    have hzw := hpoint w z
    have hzw' := hpoint w z'
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hprod := mul_le_mul hzw hzw' (abs_nonneg _)
      (mul_nonneg hB0 (by positivity : 0 ≤ ‖position w - position z‖ ^ (-(2 : ℝ)) + 1))
    calc |linearisedKernel α f s w z| * |linearisedKernel α f s w z'|
        ≤ (B * (‖position w - position z‖ ^ (-(2 : ℝ)) + 1)) *
            (B * (‖position w - position z'‖ ^ (-(2 : ℝ)) + 1)) := hprod
      _ = B ^ 2 * G (position w) := by dsimp [G]; ring
  have hstep1 : (∫⁻ w, ‖linearisedKernel α f s w z *
        linearisedKernel α f s w z'‖ₑ ∂(vlasovMeasure f s)) ≤
      ∫⁻ w : Phase, ENNReal.ofReal (B ^ 2 * G (position w) * f s w) ∂volume := by
    rw [hconv_int]
    refine lintegral_mono fun w => ?_
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hpt_bound w) (le_of_lt (hbase.positive s hs w)))
  have hint_maj : Integrable (fun w : Phase => B ^ 2 * G (position w) * f s w) volume := by
    have h := hIntPhase.const_mul (B ^ 2)
    refine h.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.mul_apply]
    ring
  have hnn_maj : 0 ≤ᵐ[volume] (fun w : Phase => B ^ 2 * G (position w) * f s w) :=
    Filter.Eventually.of_forall fun w =>
      mul_nonneg (mul_nonneg (sq_nonneg B) (hG0 (position w)))
        (le_of_lt (hbase.positive s hs w))
  have hmaj_eq : (∫⁻ w : Phase, ENNReal.ofReal (B ^ 2 * G (position w) * f s w) ∂volume) =
      ENNReal.ofReal (B ^ 2 * ∫ x : Pos, G x * spatialDensity f s x ∂volume) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_maj hnn_maj]
    congr 1
    have hrew : (fun w : Phase => B ^ 2 * G (position w) * f s w) =
        fun w : Phase => B ^ 2 * (G (position w) * f s w) := by
      funext w; ring
    rw [hrew, integral_const_mul, hIntEq]
  calc (∫⁻ w, ‖linearisedKernel α f s w z *
        linearisedKernel α f s w z'‖ₑ ∂(vlasovMeasure f s))
      ≤ ∫⁻ w : Phase, ENNReal.ofReal (B ^ 2 * G (position w) * f s w) ∂volume := hstep1
    _ = ENNReal.ofReal (B ^ 2 * ∫ x : Pos, G x * spatialDensity f s x ∂volume) := hmaj_eq
    _ ≤ ENNReal.ofReal (B ^ 2 * Cint * (1 + ‖position z - position z'‖⁻¹)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc B ^ 2 * ∫ x : Pos, G x * spatialDensity f s x ∂volume
            ≤ B ^ 2 * (Cint * (1 + ‖position z - position z'‖⁻¹)) := by
              exact mul_le_mul_of_nonneg_left hBoundG (sq_nonneg B)
          _ = B ^ 2 * Cint * (1 + ‖position z - position z'‖⁻¹) := by ring
    _ = ENNReal.ofReal (schatten4PhysMajorant (B ^ 2 * Cint) z z') := by
        congr 1
        unfold schatten4PhysMajorant
        rw [Real.rpow_neg_one]


end RieszChaos.ProofsB
