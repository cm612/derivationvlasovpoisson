module

public import ChaosF.Section7.Proofs.SignedIncrMeasurableJets
public import ChaosF.Section7.Proofs.SignedIncrPincJets
public import ChaosF.Section7.Proofs.SignedShiftRegular

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ContDiff

/-- An unconstrained probe of one initial position, retaining all
other offsets and all coarse impulses. -/
noncomputable def signedIncrRawProbe {N : ℕ} (Zh : Config N) (ξ : Fin N → Pos)
    (e : Fin N) (x : Pos) : Config N := shift Zh (Function.update ξ e x)

theorem signed_incr_raw_probe_continuous {N : ℕ} (Zh : Config N)
    (ξ : Fin N → Pos) (e : Fin N) : Continuous (signedIncrRawProbe Zh ξ e) := by
  apply continuous_pi
  intro k
  by_cases h : k=e
  · subst k
    simp only [signedIncrRawProbe,shift,Function.update_self]
    exact ((continuous_const (y := (Zh e).1)).sub
      ((continuous_id : Continuous (fun x : Pos => x)).const_smul (scRf N))).prodMk
        (continuous_const (y := (Zh e).2))
  · simpa only [signedIncrRawProbe,shift,Function.update_of_ne h] using
      (continuous_const (y := ((Zh k).1-scRf N • ξ k,(Zh k).2)))

/-- Clamping only the time parameter leaves the spatial probe
unclipped. This permits the measurable-jet argument on the whole line. -/
noncomputable def signedIncrSuffixClamp {N : ℕ} (L : Restart N) (t : ℝ) : ℝ :=
  max L.I.b (min L.T' t)

theorem signed_incr_suffix_clamp_eq {N : ℕ} (L : Restart N) (t : ℝ)
    (ht : t ∈ Icc L.I.b L.T') : signedIncrSuffixClamp L t=t := by
  unfold signedIncrSuffixClamp
  rw [min_eq_right ht.2,max_eq_right ht.1]

set_option maxHeartbeats 500000 in
/-- The actual position and impulse probe have measurable spatial
jets for the time integration, even if the time derivatives of the
spatial jets are not available. -/
theorem signed_incr_raw_suffix_jet_measurable {F : Pred} {N : ℕ}
    (L : Restart N) (χ : ℝ → ℝ) (Z : Pos → Config N) (hZ : Continuous Z)
    (Zh : Config N) (i k : Fin N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (Y Q : ℝ → Pos → Pos)
    (hY : ∀ t ∈ Icc L.I.b L.T', Y t = fun x => (F.rel L.I.a (Z x) i k t).1)
    (hQ : ∀ t ∈ Icc L.I.b L.T', Q t = fun x => Uhat F L χ Zh (Z x) i t-Uhat F L χ Zh (Z x) k t)
    (hYs : ∀ t ∈ Icc L.I.b L.T', ContDiff ℝ 2 (Y t))
    (hQs : ∀ t ∈ Icc L.I.b L.T', ContDiff ℝ 2 (Q t))
    (m : ℝ → ℝ) (hm : Measurable m) (x : Pos) (j : ℕ) (hj : j ≤ 2)
    (μ : Measure ℝ) (hμ : ∀ᵐ t ∂μ, t ∈ Icc L.I.b L.T') :
    AEStronglyMeasurable (fun t => m t • iteratedFDeriv ℝ j
      (fun y => F.KR (Y t y+Q t y)-F.KR (Y t y)) x) μ := by
  let τ := signedIncrSuffixClamp L
  let J := Icc L.I.b L.T'
  have hτc : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hτ (t : ℝ) : τ t ∈ J := ⟨le_max_left _ _,max_le hL.suffix (min_le_left _ _)⟩
  have ha : L.I.a ∈ Icc 0 F.E.T :=
    ⟨h.ok.start.trans hL.start, hL.order.trans (hL.suffix.trans (hL.stop.trans h.ok.stop))⟩
  have hb : L.I.b ∈ Icc 0 F.E.T :=
    ⟨ha.1.trans hL.order, hL.suffix.trans (hL.stop.trans h.ok.stop)⟩
  have ht (t : ℝ) : τ t ∈ Icc 0 F.E.T :=
    ⟨hb.1.trans (hτ t).1,(hτ t).2.trans (hL.stop.trans h.ok.stop)⟩
  have hy (x : Pos) : Continuous (fun t => Y (τ t) x) := by
    have he (t : ℝ) : Y (τ t) x =
        (predPathExt F L.I.a (Z x) i (τ t)-predPathExt F L.I.a (Z x) k (τ t)).1 := by
      rw [hY _ (hτ t)]
      simp [predPathExt,Pred.rel,Pred.path,predFlowExt_eq F (ht t) ha]
    simp only [he]
    exact (((predPathExt_continuous F h.env i).sub (predPathExt_continuous F h.env k)).fst).comp
      ((continuous_const (y := Z x)).prodMk hτc)
  have hq (x : Pos) : Continuous (fun t => Q (τ t) x) := by
    have he (t : ℝ) : Q (τ t) x = signedUext F L (Z x) (Jhat F L χ Zh) i (τ t)-
        signedUext F L (Z x) (Jhat F L χ Zh) k (τ t) := by
      rw [hQ _ (hτ t)]
      simp [signedUext,Uhat,pinc,predFlowExt_eq F hb ha,predFlowExt_eq F (ht t) hb]
    simp only [he]
    exact ((signedUext_continuous F L h.env i).sub (signedUext_continuous F L h.env k)).comp
      ((continuous_const (y := (Z x,Jhat F L χ Zh))).prodMk hτc)
  let D := fun t y => F.KR (Y (τ t) y+Q (τ t) y)-F.KR (Y (τ t) y)
  have hd (x : Pos) : Measurable (fun t => D t x) :=
    ((h.ok.trunc.smooth.continuous.comp ((hy x).add (hq x))).sub
      (h.ok.trunc.smooth.continuous.comp (hy x))).measurable
  have hc (t : ℝ) : ContDiff ℝ 2 (D t) := by
    have hK : ContDiff ℝ 2 F.KR := h.ok.trunc.smooth.of_le (by norm_num)
    exact (hK.comp ((hYs _ (hτ t)).add (hQs _ (hτ t)))).sub (hK.comp (hYs _ (hτ t)))
  refine (hm.stronglyMeasurable.smul (signed_incr_spatial_jet_measurable D hd hc x j hj)).aestronglyMeasurable.congr ?_
  filter_upwards [hμ] with t htJ
  unfold D
  have he : τ t=t := signed_incr_suffix_clamp_eq L t htJ
  change m t • iteratedFDeriv ℝ j (fun y => F.KR (Y (τ t) y+Q (τ t) y)-F.KR (Y (τ t) y)) x = _
  rw [he]

end ChaosF.S7
