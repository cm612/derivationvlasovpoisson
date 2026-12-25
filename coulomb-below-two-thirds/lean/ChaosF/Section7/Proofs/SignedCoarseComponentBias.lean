module
public import ChaosF.Section7.Proofs.SignedCoarseWeightedBias
public import ChaosF.Section7.Proofs.SignedActualImpulseSplit

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Both components of the exact outer impulse have the same
centering error bound. The linearly weighted position component
uses a global clamp which is the identity on the time step. -/
theorem signed_coarse_component_bias {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (hh : 0 < L.I.h)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (he : 0 < F.E.ε N) (hd : 0 < rr L) (he' : F.E.ε N ≤ rr L/16) (z : Phase)
    (δ : ℝ) (hδ : 0 ≤ δ) (hprob : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w, 0 ≤ F.hatDens N L.I.a w)
    (hr : ∀ w, |F.hatDens N L.I.a w-F.E.f L.I.a w| ≤ δ*F.E.f L.I.a w) :
    let μ := F.hatLaw N L.I.a
    let K := outForce χ F.E.ζ (F.E.ε N) (rr L)
    let B := ((N:ℝ)-1)⁻¹
    let C := charge N*(δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1) +
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rr L+charge N))*L.I.h
    ‖(∫ y, (signedKernelImpulse F L K z y).1 ∂μ)-B • (signedFieldImpulse F L z).1‖ ≤ C ∧
    ‖(∫ y, (signedKernelImpulse F L K z y).2 ∂μ)-B • (signedFieldImpulse F L z).2‖ ≤ C := by
  let μ := F.hatLaw N L.I.a
  let K := outForce χ F.E.ζ (F.E.ε N) (rr L)
  let B := ((N:ℝ)-1)⁻¹
  let E₀ := fun t => ChaosF.E F.E.f t (F.E.φ t L.I.a z).1
  let W := fun t => (L.I.b-t)/L.I.h
  let v := fun t => max 0 (min 1 (W t))
  have hv : Continuous v :=
    continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))
  have hv0 (t) : 0 ≤ v t := le_max_left _ _
  have hvB (t) : ‖v t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hv0 t)]
    exact max_le zero_le_one (min_le_left _ _)
  have hW (t) (ht : t ∈ uIcc L.I.a L.I.b) : v t=W t := by
    rw [uIcc_of_le hL.order] at ht
    have h0 : 0 ≤ W t := div_nonneg (sub_nonneg.mpr ht.2) hh.le
    have h1 : W t ≤ 1 := (div_le_one hh).mpr (by linarith [ht.1,hL.len])
    unfold v
    rw [min_eq_right h1,max_eq_right h0]
  have hC : 0 ≤ charge N*(δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1) +
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rr L+charge N)) := by
    have := RepulsiveChaos.rhoBound_nonneg (cd:=cf) h.env.data.C_pos.le
    have := h.env.data.C_pos
    have : 0 ≤ RepulsiveChaos.ballVol := measureReal_nonneg
    have : 0 ≤ charge N := by unfold charge; positivity
    positivity
  have h1 := signed_coarse_weighted_bias L P Bs T pad Cf cf h hL ha hb χ hχ he (rr L) hd he'
    z δ hδ hprob hm hn hr v hv hvB
  have h2 := signed_coarse_weighted_bias L P Bs T pad Cf cf h hL ha hb χ hχ he (rr L) hd he'
    z δ hδ hprob hm hn hr (fun _ => (1:ℝ)) continuous_const (by simp)
  have heq (y : Phase) : (∫ t in L.I.a..L.I.b, v t • (charge N •
      K ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1))) = (signedKernelImpulse F L K z y).1 := by
    unfold signedKernelImpulse
    refine intervalIntegral.integral_congr fun t ht => ?_
    change v t • _ = W t • _
    rw [hW t ht]
  have heq' : (∫ t in L.I.a..L.I.b, v t • B • E₀ t) = B • (signedFieldImpulse F L z).1 := by
    calc
      _ = ∫ t in L.I.a..L.I.b, B • (W t • E₀ t) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [hW t ht,smul_comm (W t) B]
      _ = _ := by rw [intervalIntegral.integral_smul]; rfl
  constructor
  · change ‖(∫ y, (signedKernelImpulse F L K z y).1 ∂μ)-B • (signedFieldImpulse F L z).1‖ ≤ _
    have h1' : ‖(∫ y, (∫ t in L.I.a..L.I.b, v t • (charge N •
        K ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1))) ∂μ) -
        ∫ t in L.I.a..L.I.b, v t • B • E₀ t‖ ≤ _ := h1
    simp_rw [heq,heq'] at h1'
    exact h1'.trans (mul_le_mul_of_nonneg_left hL.len hC)
  · change ‖(∫ y, (signedKernelImpulse F L K z y).2 ∂μ)-B • (signedFieldImpulse F L z).2‖ ≤ _
    have h2' : ‖(∫ y, (∫ t in L.I.a..L.I.b, (1:ℝ) • (charge N •
        K ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1))) ∂μ) -
        ∫ t in L.I.a..L.I.b, (1:ℝ) • B • E₀ t‖ ≤ _ := h2
    simp only [one_smul] at h2'
    rw [show (∫ t in L.I.a..L.I.b, B • E₀ t) = B • (signedFieldImpulse F L z).2 by
      rw [intervalIntegral.integral_smul]; rfl] at h2'
    exact h2'.trans (mul_le_mul_of_nonneg_left hL.len hC)

end ChaosF.S7
