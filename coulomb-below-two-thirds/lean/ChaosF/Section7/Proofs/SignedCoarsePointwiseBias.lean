module
public import ChaosF.Section7.Proofs.SignedWeightedBias
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section7.Proofs.SignedDensityMoment

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- At a fixed time the replacement of the exact mark law by the
smoothed coarse density costs its relative error times a uniform
first moment. No second moment or inverse-cutoff loss enters. -/
theorem signed_coarse_pointwise_bias {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (ha : L.I.a∈paddedWindow F.E.T pad) {t : ℝ} (ht : t∈paddedWindow F.E.T pad)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (he : 0 < F.E.ε N) (d : ℝ) (hd : 0 < d) (hed : F.E.ε N ≤ d/16)
    (z : Phase) (δ : ℝ) (hδ : 0 ≤ δ)
    (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w, 0 ≤ F.hatDens N L.I.a w)
    (hr : ∀ w, |F.hatDens N L.I.a w-F.E.f L.I.a w| ≤ δ*F.E.f L.I.a w) :
    let K := fun y => charge N • outForce χ F.E.ζ (F.E.ε N) d
      ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1)
    ‖(∫ y, K y ∂(F.hatLaw N L.I.a)) -
      ((N:ℝ)-1)⁻¹ • ChaosF.E F.E.f t (F.E.φ t L.I.a z).1‖ ≤
      charge N*(δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1) +
        (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(d+charge N)) := by
  let q := charge N
  let K := fun y => q • outForce χ F.E.ζ (F.E.ε N) d ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1)
  let D := F.E.f L.I.a
  let μ := RepulsiveChaos.markLaw F.E.f L.I.a
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hDm : Measurable D := by
    exact (od_slice_cont h.env.data ha).measurable
  have hD0 (w) : 0 ≤ D w := (h.env.data.positive L.I.a ha w).le
  have hKm : Measurable K :=
    ((xt_out_meas hχ h.env.cut he d).const_smul q).comp
      (measurable_const.sub (im_slice_cont h.env.flow ha ht).measurable.fst)
  have hKb (w) : ‖K w‖ ≤ q*(16/d^2) := by
    unfold K
    rw [norm_smul,Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ h.env.cut he hd _).2 hq
  have hiD := (show Integrable D from (h.env.data.probability L.I.a ha).1)
  have hi : Integrable (fun w => D w • K w) :=
    Integrable.mono' (hiD.norm.mul_const (q*(16/d^2))) (hDm.aestronglyMeasurable.smul hKm.aestronglyMeasurable)
      (ae_of_all _ (fun w => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hKb w) (norm_nonneg _)))
  have hchange := signed_density_mean_change (volume : Measure Phase) (F.hatDens N L.I.a) D
    hm hDm hn hD0 δ hδ hr K hKm.aestronglyMeasurable hi
  have hfirst := im_slice_L1 hχ h.env.cut h.env.data h.env.flow ha ht he hd hq z
  have hbias := ib_pointwise hχ h.env.cut h.env.data h.env.flow ha ht he hed hd N h.two z
  let R := ((N:ℝ)-1)⁻¹ • ChaosF.E F.E.f t (F.E.φ t L.I.a z).1
  let a₀ := ∫ w, K w ∂(F.hatLaw N L.I.a)
  let a₁ := ∫ w, K w ∂μ
  change ‖a₀-R‖ ≤ _
  have hchange' : ‖a₀-a₁‖ ≤ δ * (∫ w, ‖K w‖ ∂μ) := hchange
  have hbias' : ‖a₁-R‖ ≤
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*q*(d+q) := hbias
  have ht' : ‖a₀-R‖ ≤ ‖a₀-a₁‖+‖a₁-R‖ := by
    simpa using norm_add_le (a₀-a₁) (a₁-R)
  exact (ht'.trans (add_le_add (hchange'.trans (mul_le_mul_of_nonneg_left hfirst hδ)) hbias')).trans_eq (by ring)

end ChaosF.S7
