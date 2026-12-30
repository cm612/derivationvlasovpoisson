module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedKernelImpulseBound
public import ChaosF.Section2.Proofs.ImpNorms

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs S6
open scoped ENNReal

/-- The far field uses only the single-time square estimate: its
two-component row variance is bounded by a constant times `q²h²/d`. -/
theorem signed_far_second {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (hs : L.I.a ∈ paddedWindow F.E.T pad) (hb : L.I.b ∈ paddedWindow F.E.T pad)
    (hh : 0 < L.I.h) (d : ℝ) (hd : 0 < d) (hε : 0 < F.E.ε N) (z : Phase) :
    ∫ z', ‖signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) d) z z'‖^2
      ∂(RepulsiveChaos.markLaw F.E.f L.I.a) ≤
        (charge N)^2 * (RepulsiveChaos.rhoBound Cf cf *
          (3 * RepulsiveChaos.ballVol * (d/4)⁻¹)) * L.I.h^2 := by
  let f := F.E.f
  let φ := F.E.φ
  let a := L.I.a
  let c := L.I.a
  let e := L.I.b
  let ζ := F.E.ζ
  let ε := F.E.ε N
  let q := charge N
  have hf := h.env.data
  have hφ := h.env.flow
  have hζ := h.env.cut
  have hq : 0 ≤ q := by unfold q charge; positivity
  have ha : a ∈ paddedWindow F.E.T pad := hs
  have hc : c ∈ paddedWindow F.E.T pad := hs
  have he : e ∈ paddedWindow F.E.T pad := hb
  have hce : c ≤ e := hL.order
  have hlen : e-c ≤ L.I.h := hL.len
  suffices hmain :
      ∫ z', ‖signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) d) z z'‖^2
        ∂(RepulsiveChaos.markLaw f a) ≤
        q^2 * (RepulsiveChaos.rhoBound Cf cf * (3*RepulsiveChaos.ballVol*(d/4)⁻¹)) * |e-c|^2 by
    refine hmain.trans ?_
    have hconst : 0 ≤ q^2 * (RepulsiveChaos.rhoBound Cf cf *
        (3*RepulsiveChaos.ballVol*(d/4)⁻¹)) := by
      have := RepulsiveChaos.rhoBound_nonneg (cd:=cf) hf.C_pos.le
      have : 0 ≤ RepulsiveChaos.ballVol := measureReal_nonneg
      positivity
    rw [abs_of_nonneg (sub_nonneg.mpr hce)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hce) hlen 2) hconst
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (dns_markLaw_facts hf.toDensData a ha).1
  set μ := RepulsiveChaos.markLaw f a with hμ
  have hS : uIoc c e ⊆ paddedWindow F.E.T pad := im_uIoc_sub hc he
  haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  have hGm : AEMeasurable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1)
      ((volume.restrict (uIoc c e)).prod μ) :=
    (im_aemeas (d := d) (q := q) hχ hζ hε hφ ha hS measurableSet_uIoc μ z).norm
  have hGle : ∀ u z', 0 ≤ im_G χ ζ ε d q φ a z z' u ∧ im_G χ ζ ε d q φ a z z' u ≤ q * (16 / d ^ 2) := by
    intro u z'
    refine ⟨norm_nonneg _, ?_⟩
    unfold im_G
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hq
  have hint : Integrable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1)
      ((volume.restrict (uIoc c e)).prod μ) := by
    refine Integrable.mono' (integrable_const (q * (16 / d ^ 2))) hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hGle p.1 p.2).1]
    exact (hGle p.1 p.2).2
  have hGm2 : AEMeasurable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1 ^ 2)
      ((volume.restrict (uIoc c e)).prod μ) := hGm.pow_const 2
  have hint2 : Integrable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1 ^ 2)
      ((volume.restrict (uIoc c e)).prod μ) := by
    refine Integrable.mono' (integrable_const ((q * (16 / d ^ 2)) ^ 2)) hGm2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := (hGle p.1 p.2)
    exact pow_le_pow_left₀ h.1 h.2 2
  have hae1 : ∀ᵐ z' ∂μ, Integrable (fun u => im_G χ ζ ε d q φ a z z' u) (volume.restrict (uIoc c e)) :=
    hint.prod_left_ae
  have hae2 : ∀ᵐ z' ∂μ, Integrable (fun u => im_G χ ζ ε d q φ a z z' u ^ 2) (volume.restrict (uIoc c e)) :=
    hint2.prod_left_ae
  have hνL : (volume.restrict (uIoc c e)).real univ = |e - c| := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hpt : ∀ᵐ z' ∂μ, ‖signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) d) z z'‖ ^ 2 ≤
      |e - c| * ∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u ^ 2 := by
    filter_upwards [hae1, hae2] with z' h1 h2
    rw [← hνL]
    calc ‖signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) d) z z'‖ ^ 2
        ≤ (∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by
            rw [uIoc_of_le hce] at h1 ⊢
            rw [←intervalIntegral.integral_of_le hce]
            apply signed_kernel_impulse_dominate L (outForce χ F.E.ζ (F.E.ε N) d) z z' hce hh hlen
              (im_G χ ζ ε d q φ a z z')
            · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hce).2 h1
            · exact fun u _ => norm_nonneg _
            · exact fun u _ => le_rfl) 2
      _ ≤ (volume.restrict (uIoc c e)).real univ *
            ∫ u, im_G χ ζ ε d q φ a z z' u ^ 2 ∂(volume.restrict (uIoc c e)) :=
          im_cs_gen (ν := volume.restrict (uIoc c e)) _ h1 h2
  have hR : Integrable (fun z' => ∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u ^ 2) μ :=
    hint2.integral_prod_right
  have hmono : ∫ z', ‖signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) d) z z'‖ ^ 2 ∂μ ≤
      ∫ z', (|e - c| * ∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u ^ 2) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' => sq_nonneg _) (hR.const_mul _) hpt
  have hsw : ∫ z', (∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u ^ 2) ∂μ =
      ∫ u in uIoc c e, ∫ z', im_G χ ζ ε d q φ a z z' u ^ 2 ∂μ :=
    (integral_integral_swap hint2).symm
  have hbd : ∀ u ∈ uIoc c e, ‖∫ z', im_G χ ζ ε d q φ a z z' u ^ 2 ∂μ‖ ≤
      q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) := by
    intro u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun z' => sq_nonneg _)]
    exact im_slice_L2 hχ hζ hf hφ ha (hS hu) hε hd hq z
  have hmass := norm_setIntegral_le_of_norm_le_const (μ := volume) (measure_uIoc_lt_top) hbd
  have hreal : volume.real (uIoc c e) = |e - c| := by
    rw [Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [integral_const_mul, hsw] at hmono
  calc ∫ z', ‖signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) d) z z'‖ ^ 2 ∂μ
      ≤ |e - c| * ∫ u in uIoc c e, ∫ z', im_G χ ζ ε d q φ a z z' u ^ 2 ∂μ := hmono
    _ ≤ |e - c| * ((q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹))) *
          volume.real (uIoc c e)) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (le_trans (le_of_eq (Real.norm_eq_abs _).symm) hmass))
          (abs_nonneg _)
    _ = q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) * |e - c| ^ 2 := by
        rw [hreal]; ring


end ChaosF.S7
