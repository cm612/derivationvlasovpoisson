module

public import ChaosF.Section7.Proofs.SignedPhysicalOccupation
public import ChaosF.Section7.Proofs.SignedSuffixDwell
public import ChaosF.Section7.Proofs.SignedReferenceSpeed

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Turn a hit on the real suffix into a forward occupation on the
enlarged suffix. Nothing is added on the left, so its interior is
still disjoint from the time step that supplies the impulse. -/
theorem signed_actual_visit_occupation {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b c δ R U : ℝ} (ha : a ∈ paddedWindow T pad) (hab : a ≤ b) (hbc : b ≤ c)
    (hδ : 0 < δ) (hR : 0 < R) (hU : 0 ≤ U)
    (hUR : 2*(U+Cf*(c+δ-a))*δ ≤ R)
    (hW : Icc a (c+δ) ⊆ paddedWindow T pad) (x z : Phase)
    (hx : ‖x.2‖ ≤ U) (hz : ‖z.2‖ ≤ U)
    (hhit : ∃ t∈Icc b c, ‖(φ t a z).1-(φ t a x).1‖ ≤ R) :
    ENNReal.ofReal δ ≤ signedOcc φ a b (c+δ) x (2*R) z := by
  let X := fun t => (φ t a z).1-(φ t a x).1
  let V := fun t => (φ t a z).2-(φ t a x).2
  let W := 2*(U+Cf*(c+δ-a))
  have hW0 : 0 ≤ W := by
    unfold W
    have := hf.C_pos
    have hlen : 0 ≤ c+δ-a := by linarith
    positivity
  have hwin (t : ℝ) (ht : t∈Icc b (c+δ)) : t∈Icc a (c+δ) := ⟨hab.trans ht.1,ht.2⟩
  have hv (t : ℝ) (ht : t∈Icc b (c+δ)) : ‖V t‖ ≤ W := by
    have hcover : Icc a (a+(c+δ-a)) ⊆ paddedWindow T pad := by
      have he : a+(c+δ-a)=c+δ := by ring
      rwa [he]
    have ht' : t∈Icc a (a+(c+δ-a)) := ⟨(hwin t ht).1,by linarith [ht.2]⟩
    have haux (y : Phase) (hy : ‖y.2‖ ≤ U) : ‖(φ t a y).2‖ ≤ U+Cf*(c+δ-a) :=
      (norm_le_norm_sub_add _ _).trans ((add_le_add (signed_reference_speed hf hφ ha hcover y t ht') hy).trans_eq (add_comm _ _))
    unfold V W
    linarith [(norm_sub_le _ _).trans (add_le_add (haux z hz) (haux x hx))]
  have hd (t : ℝ) (ht : t∈Icc b (c+δ)) : HasDerivAt X (V t) t :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hφ.deriv a ha t (hW (hwin t ht)) z)).sub
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hφ.deriv a ha t (hW (hwin t ht)) x))
  obtain ⟨t,ht,htx⟩ := hhit
  refine (signed_suffix_visit_occupation X V b c δ W R hδ.le hW0 hUR hd hv ht htx).trans_eq ?_
  let g := fun t : ℝ => max b (min t (c+δ))
  have hbg : b ≤ c+δ := by linarith
  have hg (s) : g s ∈ Icc b (c+δ) := ⟨le_max_left _ _,max_le hbg (min_le_right _ _)⟩
  have hge (s) (hs : s∈Icc b (c+δ)) : g s=s :=
    by unfold g; rw [min_eq_left hs.2,max_eq_right hs.1]
  have hgm : Continuous g := continuous_const.max (continuous_id.min continuous_const)
  have hφg := visit_flow_continuous_on_clock hφ ha g hgm (fun s => hW (hwin _ (hg s)))
  have hφg' (w : Phase) : Continuous (fun s => (φ (g s) a w).1) :=
    (hφg.comp (continuous_const.prodMk continuous_id)).fst
  let B := {s | ‖X (g s)‖ ≤ 2*R}
  have hB : MeasurableSet B :=
    measurableSet_le ((hφg' z).sub (hφg' x)).norm.measurable measurable_const
  unfold signedOcc
  calc
    _ = volume.restrict (Icc b (c+δ)) B := by
      rw [Measure.restrict_apply hB,inter_comm B]
      congr 1
      ext s
      simp only [mem_setOf_eq,mem_inter_iff,B]
      constructor <;> rintro ⟨hs,hy⟩ <;> exact ⟨hs,by simpa only [hge s hs] using hy⟩
    _ = ∫⁻ s in Icc b (c+δ), B.indicator 1 s := (lintegral_indicator_one hB).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with s hs
      simp [Set.indicator,B,hge s hs,X]

end ChaosF.S7
