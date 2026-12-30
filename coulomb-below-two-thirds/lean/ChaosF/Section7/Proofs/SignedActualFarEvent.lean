module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedCentredKernelLaw
public import ChaosF.Section7.Proofs.SignedFarSecond
public import ChaosF.Section7.Proofs.SignedDensityMoment
public import ChaosF.Section7.Proofs.SignedKernelImpulseBound
public import ChaosF.Section7.Proofs.SignedFixedKernelMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- Uniform concentration of the actual far part on the original
coarse-law product, before any colour split. -/
theorem signed_actual_far_event {n : ℕ} {F : Pred} (L : Restart (n+1)) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf (n+1)) {Λ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
    (hε : 0 < F.E.ε (n+1)) (hh : 0 < L.I.h) (d : ℝ) (hd : 0 < d)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (t : ℝ) (ht : 0 ≤ t) :
    let Y := signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε (n+1)) d)
    let b := 16*charge (n+1)*L.I.h/d^2
    let V := K*(charge (n+1))^2*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol*(d/4)⁻¹))*L.I.h^2
    ∃ G : Set (Config (n+1)), MeasurableSet G ∧
      (Measure.pi fun _ : Fin (n+1) => μ) Gᶜ ≤
        2*(∑ _i : Fin (n+1), ENNReal.ofReal (6*Real.exp (-t))) ∧
      ∀ Z∈G, ∀ i, ‖∑ j∈Finset.univ.erase i, (Y (Z i) (Z j)-∫ y, Y (Z i) y ∂μ)‖ <
        xt_thr n (4*V) (2*b) t := by
  let B := outForce χ F.E.ζ (F.E.ε (n+1)) d
  let Y := signedKernelImpulse F L B
  let b := 16*charge (n+1)*L.I.h/d^2
  let V := K*(charge (n+1))^2*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol*(d/4)⁻¹))*L.I.h^2
  let μ₀ := RepulsiveChaos.markLaw F.E.f L.I.a
  haveI : IsProbabilityMeasure μ₀ := (dns_markLaw_facts h.env.data.toDensData L.I.a ha).1
  have hI : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad := fun t ht =>
    ⟨ha.1.trans_le ht.1,lt_of_le_of_lt ht.2 hb.2⟩
  have hBm : Measurable B := xt_out_meas hχ h.env.cut hε d
  have hY : Measurable (Function.uncurry Y) := signed_kernel_impulse_meas L h.env.flow ha hI hL.order B hBm
  have hYs (x) := signed_fixed_kernel_meas L h.env.flow ha hI hL.order B hBm x
  have hq : 0 < charge (n+1) := by unfold charge; positivity
  have hb' : 0 < b := by unfold b; positivity
  have hV0 : 0 ≤ V := by
    unfold V
    have := RepulsiveChaos.rhoBound_nonneg (cd:=cf) h.env.data.C_pos.le
    have : 0 ≤ RepulsiveChaos.ballVol := measureReal_nonneg
    positivity
  have hYb (x y) : ‖Y x y‖ ≤ b := by
    let A := fun _ : ℝ => charge (n+1)*(16/d^2)
    have hdom := signed_kernel_impulse_dominate (F:=F) L B x y hL.order hh hL.len
      A intervalIntegrable_const (fun _ _ => by unfold A; positivity)
      (fun u _ => by
        rw [norm_smul,Real.norm_of_nonneg hq.le]
        exact mul_le_mul_of_nonneg_left (xt_out_le hχ h.env.cut hε hd _).2 hq.le)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hdom
    exact hdom.trans ((mul_le_mul_of_nonneg_right hL.len (by positivity)).trans_eq (by unfold b; ring))
  have hV₀ (x) : Integrable (fun z => ‖Y x z‖^2) μ₀ :=
    Integrable.of_bound (((hYs x).norm.pow_const 2).aestronglyMeasurable) (b^2)
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hYb x y) _)
  have hV' (x) : (∫ y, ‖Y x y‖^2 ∂μ) ≤ V := by
    have hbound := signed_far_second L χ hχ P Bs T pad Cf cf h hL ha hb hh d hd hε x
    exact (signed_moment_of_domination μ μ₀ K hK hμ (fun y => ‖Y x y‖^2) (hV₀ x) (fun _ => sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hbound hK).trans_eq (by unfold V; ring))
  exact signed_centred_kernel_law μ Y hY b V hb' hV0 hYb hV' t ht

end ChaosF.S7
