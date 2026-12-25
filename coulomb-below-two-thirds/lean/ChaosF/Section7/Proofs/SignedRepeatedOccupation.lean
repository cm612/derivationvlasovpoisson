module

public import ChaosF.Section7.Proofs.SignedMixedOccupation
public import ChaosF.Section7.Proofs.TwoVisitSide

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- The two occupation weights of a repeated source on opposite sides
of a common endpoint. The two prescribed centres can be different
reference marks. This is the source integral before inserting the
dyadic force amplitudes. -/
theorem signed_repeated_occupation {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b h h' : ℝ} (ha : a ∈ paddedWindow T pad) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hw₁ : ∀ s ∈ Icc (0:ℝ) h, b-s ∈ paddedWindow T pad)
    (hw₂ : ∀ t ∈ Icc (0:ℝ) h', b+t ∈ paddedWindow T pad)
    (hsmall : ∀ s ∈ Icc (0:ℝ) h, ∀ t ∈ Icc (0:ℝ) h', Cf*(s+t)^2 ≤ 1/4)
    (μ : Measure Phase) [SFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f a)
    (x y : Phase) (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    (∫⁻ z,
      (∫⁻ s in Icc (0:ℝ) h, if ‖(φ (visitClock b (-1) h s) a z).1-
        (φ (visitClock b (-1) h s) a x).1‖ ≤ r then (1:ℝ≥0∞) else 0) *
      (∫⁻ t in Icc (0:ℝ) h', if ‖(φ (visitClock b 1 h' t) a z).1-
        (φ (visitClock b 1 h' t) a y).1‖ ≤ R then (1:ℝ≥0∞) else 0) ∂μ) ≤
      ENNReal.ofReal (4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)*
        (min r R)^3*(max r R)^2) := by
  let c := visitClock b (-1) h
  let d := visitClock b 1 h'
  have hcw (s : ℝ) : c s ∈ paddedWindow T pad := by
    unfold c visitClock
    simpa [sub_eq_add_neg] using hw₁ _ (visitClock_mem h s hh)
  have hdw (t : ℝ) : d t ∈ paddedWindow T pad := by
    unfold d visitClock
    simpa using hw₂ _ (visitClock_mem h' t hh')
  have hφc := visit_flow_continuous_on_clock hφ ha c (visitClock_continuous ..) hcw
  have hφd := visit_flow_continuous_on_clock hφ ha d (visitClock_continuous ..) hdw
  let A := fun z s => if ‖(φ (c s) a z).1-(φ (c s) a x).1‖ ≤ r then (1:ℝ≥0∞) else 0
  let B := fun z t => if ‖(φ (d t) a z).1-(φ (d t) a y).1‖ ≤ R then (1:ℝ≥0∞) else 0
  have hcX := (hφc.comp ((continuous_const (y:=x)).prodMk (continuous_snd : Continuous (Prod.snd : Phase × ℝ → ℝ)))).fst
  have hdY := (hφd.comp ((continuous_const (y:=y)).prodMk (continuous_snd : Continuous (Prod.snd : Phase × ℝ → ℝ)))).fst
  have hA : Measurable (Function.uncurry A) :=
    Measurable.ite (measurableSet_le (hφc.fst.sub hcX).norm.measurable measurable_const)
      measurable_const measurable_const
  have hB : Measurable (Function.uncurry B) :=
    Measurable.ite (measurableSet_le (hφd.fst.sub hdY).norm.measurable measurable_const)
      measurable_const measurable_const
  change (∫⁻ z, (∫⁻ s in Icc (0:ℝ) h,A z s)*(∫⁻ t in Icc (0:ℝ) h',B z t) ∂μ) ≤ _
  rw [signed_mixed_occupation μ (volume.restrict (Icc 0 h)) (volume.restrict (Icc 0 h')) A B hA hB]
  refine le_trans ?_ (signed_two_ball_rectangle hf hφ ha hw₁ hw₂ hsmall μ K hK hμ
    (fun s => (φ s a x).1) (fun t => (φ t a y).1) r R hr hR)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hcs : c s=b-s := by
    unfold c
    rw [visitClock_eq b (-1) h hs]
    ring
  have hdt : d t=b+t := by
    unfold d
    rw [visitClock_eq b 1 h' ht]
    ring
  let Q : Set Phase := {z | ‖(φ (c s) a z).1-(φ (c s) a x).1‖ ≤ r ∧
    ‖(φ (d t) a z).1-(φ (d t) a y).1‖ ≤ R}
  have hQa : MeasurableSet Q := by
    have hm₁ := ((hφc.comp (continuous_id.prodMk (continuous_const (y:=s)))).fst.sub
      (continuous_const (y:=(φ (c s) a x).1))).norm.measurable
    have hm₂ := ((hφd.comp (continuous_id.prodMk (continuous_const (y:=t)))).fst.sub
      (continuous_const (y:=(φ (d t) a y).1))).norm.measurable
    exact (measurableSet_le hm₁ measurable_const).inter (measurableSet_le hm₂ measurable_const)
  have he : (fun z => A z s*B z t) = Q.indicator (1:Phase → ℝ≥0∞) := by
    funext z
    unfold A B Q
    split_ifs <;> simp_all
  rw [he,lintegral_indicator_one hQa]
  exact le_of_eq (by simp only [Q,hcs,hdt])

end ChaosF.S7
