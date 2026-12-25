module
public import ChaosF.Section7.Proofs.SignedCoarseComponentBias
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- The coordinatewise centering estimates also control the product norm.
The exterior factor is precisely the number of sources other than the receiver. -/
theorem signed_coarse_vector_bias {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (hh : 0 < L.I.h)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (he : 0 < F.E.ε N) (hd : 0 < rr L) (he' : F.E.ε N ≤ rr L/16) (z : Phase)
    (δ : ℝ) (hδ : 0 ≤ δ) (hprob : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w, 0 ≤ F.hatDens N L.I.a w)
    (hr : ∀ w, |F.hatDens N L.I.a w-F.E.f L.I.a w| ≤ δ*F.E.f L.I.a w)
    (hi : Integrable
      (signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) (rr L)) z) (F.hatLaw N L.I.a)) :
    let μ := F.hatLaw N L.I.a
    let K := outForce χ F.E.ζ (F.E.ε N) (rr L)
    let d := (N:ℝ)-1
    let C := charge N*(δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1) +
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rr L+charge N))*L.I.h
    ‖d • (∫ y, signedKernelImpulse F L K z y ∂μ)-(signedFieldImpulse F L z)‖ ≤ d*C := by
  dsimp only
  let μ := F.hatLaw N L.I.a
  let V := signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) (rr L)) z
  let g := signedFieldImpulse F L z
  let d := (N:ℝ)-1
  let C := charge N*(δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1) +
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rr L+charge N))*L.I.h
  obtain ⟨h₁,h₂⟩ := signed_coarse_component_bias L P Bs T pad Cf cf h hL hh ha hb χ hχ he hd he'
    z δ hδ hprob hm hn hr
  have hfst : (∫ y, V y ∂μ).1 = ∫ y, (V y).1 ∂μ :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).integral_comp_comm hi).symm
  have hsnd : (∫ y, V y ∂μ).2 = ∫ y, (V y).2 ∂μ :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).integral_comp_comm hi).symm
  have hv : ‖(∫ y, V y ∂μ)-d⁻¹ • g‖ ≤ C := by
    apply norm_prod_le_iff.mpr
    exact ⟨by change ‖(∫ y, V y ∂μ).1-d⁻¹ • g.1‖ ≤ C; rw [hfst]; exact h₁,
      by change ‖(∫ y, V y ∂μ).2-d⁻¹ • g.2‖ ≤ C; rw [hsnd]; exact h₂⟩
  have hd' : 0 < d := by
    unfold d
    have hN : (2:ℝ) ≤ N := by exact_mod_cast h.two
    linarith
  change ‖d • (∫ y, V y ∂μ)-g‖ ≤ d*C
  have heq : d • ((∫ y, V y ∂μ)-d⁻¹ • g) = d • (∫ y, V y ∂μ)-g := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hd'.ne',one_smul]
  rw [←heq,norm_smul,Real.norm_of_nonneg hd'.le]
  exact mul_le_mul_of_nonneg_left hv hd'.le

end ChaosF.S7
