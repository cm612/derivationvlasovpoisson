module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedNearKernel
public import ChaosF.Section7.Proofs.SignedPairSecond
public import ChaosF.Section7.Proofs.SignedFixedKernelMeas
public import ChaosF.Section7.Proofs.SignedProjectionLoss
public import ChaosF.Section7.Proofs.SignedKernelImpulseBound
public import ChaosF.Section7.Proofs.SignedDensityMoment

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- The raw near source and its radial projection on one fixed receiver.
The conditional source law may be any dominated probability law,
including the coarse mark law restricted to the phase box. -/
theorem signed_near_source_law_uniform (T pad Cf cf : ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) 
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a),
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad)
        (hc : L.I.a+L.I.h ∈ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ (z : Phase) (p : ℝ), 0 < p →
      let B := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) b x
      let X := signedKernelImpulse F L B z
      let Y := fun w => rproj p (X w)
      let M := K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3
      Measurable X ∧ Measurable Y ∧ Integrable (fun w => ‖X w‖^2) μ ∧
      (∀ w, ‖Y w‖ = min p ‖X w‖) ∧
      (∫ w, ‖X w‖^2 ∂μ) ≤ M ∧
      (∫ w, ‖Y w‖^2 ∂μ) ≤ M := by
  obtain ⟨C,u₀,hC,hu₀,hSecond⟩ := signed_kernel_second_uniform T pad Cf cf
  refine ⟨C,u₀,hC,hu₀,?_⟩
  intro F N L χ hχ P Bs h Λ hL b hb he hd μ hProb K hK hμ
  let B := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) b x
  have hB (x : Pos) := (signed_near_kernel hχ h.env.cut he hd hb x).1
  have hvar := hSecond L χ hχ B hB P Bs h
  intro ha hc hd₁ hdh hh₀ hh₁ z p hp
  let X := signedKernelImpulse F L B z
  let Y := fun w => rproj p (X w)
  let ν := RepulsiveChaos.markLaw F.E.f L.I.a
  have hwin : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad := fun t ht =>
    ⟨ha.1.trans_le ht.1,by linarith [hc.2,ht.2,hL.len]⟩
  have hBm : Measurable B := (xt_out_meas hχ h.env.cut he (rr L)).sub (xt_out_meas hχ h.env.cut he b)
  have hXm : Measurable X := signed_fixed_kernel_meas (F:=F) L h.env.flow ha hwin hL.order B hBm z
  have hYm : Measurable Y :=
    ((measurable_const.min (measurable_const.div continuous_norm.measurable)).smul
      (measurable_id : Measurable (id : Phase → Phase))).comp hXm
  have hy (w) : ‖Y w‖ = min p ‖X w‖ := signed_rproj_norm p hp.le (X w)
  haveI : IsProbabilityMeasure ν := (dns_markLaw_facts h.env.data.toDensData L.I.a ha).1
  have hD (w) : ‖X w‖ ≤ 16*charge N*L.I.h/(rr L)^2 := by
    have hpos : 0 < L.I.h := hd.trans_le hdh
    let A := fun _ : ℝ => charge N*(16/(rr L)^2)
    have ha₀ : 0 ≤ charge N := by unfold charge; positivity
    have hdom := signed_kernel_impulse_dominate (F:=F) L B z w hL.order hpos hL.len A
      (intervalIntegrable_const) (fun _ _ => by unfold A; positivity)
      (fun t _ => by
        rw [norm_smul,Real.norm_of_nonneg ha₀]
        exact mul_le_mul_of_nonneg_left ((hB _).trans (xt_out_le hχ h.env.cut he hd _).2) ha₀)
    rw [intervalIntegral.integral_const] at hdom
    refine hdom.trans ?_
    rw [smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hL.len (by positivity)).trans_eq ?_
    ring
  have hν : Integrable (fun w => ‖X w‖^2) ν :=
    Integrable.of_bound
      (hXm.norm.pow_const 2).aestronglyMeasurable ((16*charge N*L.I.h/(rr L)^2)^2)
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hD w) _)
  have hμi : Integrable (fun w => ‖X w‖^2) μ :=
    Integrable.of_bound
      (hXm.norm.pow_const 2).aestronglyMeasurable ((16*charge N*L.I.h/(rr L)^2)^2)
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hD w) _)
  have hμy : Integrable (fun w => ‖Y w‖^2) μ :=
    Integrable.of_bound (hYm.norm.pow_const 2).aestronglyMeasurable (p^2)
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _),hy]
        exact pow_le_pow_left₀ (le_min hp.le (norm_nonneg _)) (min_le_left _ _) _)
  have hBν := hvar Λ hL ha hc he hd hd₁ hdh hh₀ hh₁ z
  have hDom := signed_moment_of_domination μ ν K hK hμ (fun w => ‖X w‖^2) hν (fun _ => sq_nonneg _)
  have hBound : (∫ w, ‖X w‖^2 ∂μ) ≤ K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3 :=
    hDom.trans ((mul_le_mul_of_nonneg_left hBν hK).trans_eq (by ring))
  refine ⟨hXm,hYm,hμi,hy,hBound,(integral_mono hμy hμi (fun w => ?_)).trans hBound⟩
  rw [hy]
  exact pow_le_pow_left₀ (le_min hp.le (norm_nonneg _)) (min_le_right _ _) _

/-- Specialization of the uniform estimate to the given restart. -/
theorem signed_near_source_law {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad)
        (hc : L.I.a+L.I.h ∈ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ (z : Phase) (p : ℝ), 0 < p →
      let B := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) b x
      let X := signedKernelImpulse F L B z
      let Y := fun w => rproj p (X w)
      let M := K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3
      Measurable X ∧ Measurable Y ∧ Integrable (fun w => ‖X w‖^2) μ ∧
      (∀ w, ‖Y w‖ = min p ‖X w‖) ∧
      (∫ w, ‖X w‖^2 ∂μ) ≤ M ∧
      (∫ w, ‖Y w‖^2 ∂μ) ≤ M := by
  obtain ⟨C,u₀,hC,hu₀,hUniform⟩ := signed_near_source_law_uniform T pad Cf cf
  exact ⟨C,u₀,hC,hu₀,hUniform L χ hχ P Bs h hL b hb he hd μ K hK hμ⟩

end ChaosF.S7
