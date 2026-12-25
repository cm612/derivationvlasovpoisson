module
public import ChaosF.Section4.Proofs.TrpAsm
public import ChaosF.Section2.Proofs.ExtNorms
public import ChaosF.Section2.Proofs.ExtKernel

/-! # `trp_mean_stmt`, helpers for the mean bounds of the two-mark kernel (prefix `trp_`)

The outward force `outForce` integrated against the mark law at a flowed time `σ` is bounded uniformly
(`trp_out_flow_mean`): the transport of `μ` by the reference flow (`coarse_reference_transport`) and the
position marginal bound (`xt_marg`, `xt_out_norm_psi`). -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- The start of a step lies in the padded window. -/
theorem trp_from_padded {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (back : Bool) : I.from' back ∈ paddedWindow E.T pad := by
  obtain ⟨hfa, -, -, -⟩ := price_step_ends ht back
  exact ⟨by linarith [hE.data.pad_pos, hfa.1], by linarith [hE.data.pad_pos, hfa.2]⟩

/-- The clamped time of a step lies in the padded window. -/
theorem trp_ro_padded {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (back : Bool) (u : ℝ) :
    ro_cl (I.from' back) (I.to' back) u ∈ paddedWindow E.T pad :=
  RepulsiveChaos.stop_padded hE.data.toRepulsive (trp_clamp_mem ht back u).2

/-- The outward force against the mark law at a time `σ` of the window: `∫ ‖K_out(x − X_σ(w))‖ dμ(w) ≤ C`. -/
theorem trp_out_flow_mean {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N)
    (ht : I.InTime E.T) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (σ : ℝ) (hσ : σ ∈ paddedWindow E.T pad) (z : Phase) :
    ∫ z', ‖outForce χ E.ζ ε d ((I.path E back σ z).1 - (I.path E back σ z').1)‖
        ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
  obtain ⟨hYc, hmap⟩ := coarse_reference_transport hE.data hE.flow (trp_from_padded hE I ht back) hσ
  have hYm : Measurable (fun w => I.path E back σ w) := hYc.measurable
  have hgm : Measurable (fun v : Pos => ‖outForce χ E.ζ ε d v‖) := (xt_out_meas hχ hE.cut hε d).norm
  have hgB : ∀ v : Pos, ‖‖outForce χ E.ζ ε d v‖‖ ≤ 16 / d ^ 2 := fun v => by
    rw [norm_norm]; exact (xt_out_le hχ hE.cut hε hd v).2
  have hgp : Measurable fun p : Phase => ‖outForce χ E.ζ ε d ((I.path E back σ z).1 - p.1)‖ :=
    hgm.comp (measurable_const.sub measurable_fst)
  have hpush : ∫ z', ‖outForce χ E.ζ ε d ((I.path E back σ z).1 - (I.path E back σ z').1)‖
      ∂(RepulsiveChaos.markLaw E.f (I.from' back)) =
      ∫ p : Phase, ‖outForce χ E.ζ ε d ((I.path E back σ z).1 - p.1)‖ ∂(RepulsiveChaos.markLaw E.f σ) := by
    rw [← hmap, integral_map (φ := E.φ σ (I.from' back)) hYc.measurable.aemeasurable hgp.aestronglyMeasurable]
    rfl
  rw [hpush]
  have h := xt_marg hE.data hσ (I.path E back σ z).1 hgm hgB
  beta_reduce at h
  rw [h]
  set x := (I.path E back σ z).1 with hx
  have hρnn := fun y : Pos => RepulsiveChaos.spatial_nonneg hE.data.toRepulsive hσ y
  have hρle := fun y : Pos => RepulsiveChaos.spatial_le hE.data.toRepulsive hσ y
  have hρint := RepulsiveChaos.spatial_integrable hE.data.toRepulsive hσ
  have hρ1 := RepulsiveChaos.spatial_integral hE.data.toRepulsive hσ
  have hψint : ∫ y : Pos, (if ‖y‖ ≤ 1 then (‖y‖ ^ 2)⁻¹ else 0) = 3 * RepulsiveChaos.ballVol := by
    rw [RepulsiveChaos.integral_inv_sq_ball zero_le_one]
    ring
  have hint1 : Integrable (fun y : Pos => (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0)) :=
    (RepulsiveChaos.integrable_inv_sq_ball 1).comp_sub_left x
  have hψint' : ∫ y : Pos, (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) = 3 * RepulsiveChaos.ballVol := by
    have hs : ∫ y : Pos, (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) =
        ∫ y : Pos, (if ‖y‖ ≤ 1 then (‖y‖ ^ 2)⁻¹ else 0) :=
      integral_sub_left_eq_self (μ := volume) (fun y : Pos => if ‖y‖ ≤ 1 then (‖y‖ ^ 2)⁻¹ else 0) x
    rw [hs, hψint]
  have hint2 : Integrable (fun y : Pos =>
      RepulsiveChaos.rhoBound Cf cf * (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) +
        CoulombCutoff.spatialDensity E.f σ y) :=
    (hint1.const_mul _).add hρint
  have hval : ∫ y : Pos, (RepulsiveChaos.rhoBound Cf cf *
      (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + CoulombCutoff.spatialDensity E.f σ y) =
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
    rw [integral_add (hint1.const_mul _) hρint, integral_const_mul, hψint', hρ1]
  rw [← hval]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => mul_nonneg (hρnn y) (norm_nonneg _)) hint2
    (Filter.Eventually.of_forall fun y => ?_)
  have hψ0 : 0 ≤ (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) := by
    split_ifs <;> positivity
  calc CoulombCutoff.spatialDensity E.f σ y * ‖outForce χ E.ζ ε d (x - y)‖
      ≤ CoulombCutoff.spatialDensity E.f σ y *
          ((if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + 1) :=
        mul_le_mul_of_nonneg_left (xt_out_norm_psi hχ hE.cut hε hd (x - y)) (hρnn y)
    _ = CoulombCutoff.spatialDensity E.f σ y * (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) +
          CoulombCutoff.spatialDensity E.f σ y := by ring
    _ ≤ RepulsiveChaos.rhoBound Cf cf * (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) +
          CoulombCutoff.spatialDensity E.f σ y := by
        have := mul_le_mul_of_nonneg_right (hρle y) hψ0
        linarith

end ChaosF.Proofs
