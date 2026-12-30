module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CoefClassExterior

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- The near force is bounded by the full soft-core force and
vanishes outside d/2. These facts cover the transition of both
cutoffs. -/
theorem coef_near_force_bound {χ ζ : ℝ→ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (x : Pos) :
    ‖radialForce χ (coreForce ζ ε) (d/4) x‖ ≤ ‖coreForce ζ ε x‖ ∧
    ‖radialForce χ (coreForce ζ ε) (d/4) x‖ ≤ (if ‖x‖ ≤ d then (‖x‖^2)⁻¹ else 0) := by
  have hχr := hχ.range (‖x‖/(d/4))
  have h1 : ‖radialForce χ (coreForce ζ ε) (d/4) x‖ ≤ ‖coreForce ζ ε x‖ := by
    unfold radialForce
    rw [norm_smul,Real.norm_of_nonneg hχr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hχr.2
  refine ⟨h1,?_⟩
  by_cases hx : ‖x‖ ≤ d
  · rw [if_pos hx]
    exact h1.trans (xt_coreForce_norm hζ hε _)
  · rw [if_neg hx]
    have hzero := hχ.outer (‖x‖/(d/4)) (by apply (le_div_iff₀ (by positivity : 0 < d/4)).2; linarith [not_le.mp hx])
    simp [radialForce,hzero]

/-- The spatial near-force absolute mass, uniform in every
fixed receiving position. -/
theorem coef_near_slice {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hε : 0 < E.ε N) {d t : ℝ}
    (hd : 0 < d) (ht : t∈paddedWindow E.T pad) (x : Pos) :
    ∫ z',‖radialForce χ (E.K N) (d/4) (x-z'.1)‖ ∂(RepulsiveChaos.markLaw E.f t)
      ≤ (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf)*d := by
  have hK := pointwise_core_cont hE.cut hε
  let K := radialForce χ (E.K N) (d/4)
  have hKm : Measurable (fun y=>‖K y‖) := ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK).norm.measurable
  have hKb (y : Pos) : ‖‖K y‖‖ ≤ 2/(E.ε N)^2 := by
    rw [norm_norm]
    have hm : 0 < max (E.ε N) ‖y‖ := hε.trans_le (le_max_left _ _)
    exact ((coef_near_force_bound hχ hE.cut hε hd y).1.trans (cap_core_bound hE.cut hε y)).trans
      ((div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<2) (pow_pos hm 2) (pow_pos hε 2)).2
        (pow_le_pow_left₀ hε.le (le_max_left _ _) 2))
  change ∫ z',‖K (x-z'.1)‖ ∂(RepulsiveChaos.markLaw E.f t) ≤ _
  rw [xt_marg hE.data ht x hKm hKb]
  let ψ := fun y : Pos=>if ‖y‖ ≤ d then (‖y‖^2)⁻¹ else 0
  have hψi : Integrable (fun y=>ψ (x-y)) := (RepulsiveChaos.integrable_inv_sq_ball d).comp_sub_left x
  have hρ : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hE.data.C_pos.le
  calc
    _ ≤ ∫ y,RepulsiveChaos.rhoBound Cf cf * ψ (x-y) := integral_mono_of_nonneg
      (ae_of_all _ fun y=>mul_nonneg (dns_spatial_nonneg hE.data.toDensData ht y) (norm_nonneg _))
      (hψi.const_mul _) (ae_of_all _ fun y=>mul_le_mul (dns_spatial_le hE.data.toDensData ht y)
        (coef_near_force_bound hχ hE.cut hε hd (x-y)).2 (norm_nonneg _) hρ)
    _ = RepulsiveChaos.rhoBound Cf cf*(∫ y,ψ y) := by
      rw [integral_const_mul,integral_sub_left_eq_self (μ:=volume) ψ x]
    _ = _ := by unfold ψ; rw [RepulsiveChaos.integral_inv_sq_ball hd.le]; ring

end ChaosF.Proofs
