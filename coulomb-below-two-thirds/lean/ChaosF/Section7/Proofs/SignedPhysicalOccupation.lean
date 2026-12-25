module

public import ChaosF.Section7.Proofs.SignedAdjacentOccupation

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Physical-time spatial occupation of one independently sampled
coarse mark, around an arbitrary fixed reference mark. -/
noncomputable def signedOcc (φ : ℝ → ℝ → Phase → Phase) (a b c : ℝ)
    (x : Phase) (r : ℝ) (z : Phase) : ℝ≥0∞ :=
  ∫⁻ t in Icc b c, if ‖(φ t a z).1-(φ t a x).1‖ ≤ r then (1:ℝ≥0∞) else 0

theorem signed_occ_integrand_meas {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b c : ℝ} (ha : a ∈ paddedWindow T pad) (hbc : b ≤ c)
    (hW : Icc b c ⊆ paddedWindow T pad) (x : Phase) (r : ℝ) :
    let C := fun t => max b (min t c)
    Measurable (fun p : Phase × ℝ =>
      if ‖(φ (C p.2) a p.1).1-(φ (C p.2) a x).1‖ ≤ r then (1:ℝ≥0∞) else 0) := by
  let C := fun t : ℝ => max b (min t c)
  have hC (t) : C t ∈ Icc b c := ⟨le_max_left _ _,max_le hbc (min_le_right _ _)⟩
  have hm : Continuous C := continuous_const.max (continuous_id.min continuous_const)
  have hh := visit_flow_continuous_on_clock hφ ha C hm (fun t => hW (hC t))
  have hx := (hh.comp ((continuous_const (y:=x)).prodMk
    (continuous_snd : Continuous (Prod.snd : Phase × ℝ → ℝ)))).fst
  exact Measurable.ite (measurableSet_le (hh.fst.sub hx).norm.measurable measurable_const)
    measurable_const measurable_const

theorem signed_occ_lintegral {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b c : ℝ} (ha : a ∈ paddedWindow T pad) (hbc : b ≤ c)
    (hW : Icc b c ⊆ paddedWindow T pad) (x : Phase) (r : ℝ) (hr : 0 < r)
    (μ : Measure Phase) [SFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f a) :
    Measurable (signedOcc φ a b c x r) ∧
      (∫⁻ z, signedOcc φ a b c x r z ∂μ) ≤
        ENNReal.ofReal (K*coarseMassK Cf cf*r^3)*volume (Icc b c) := by
  let C := fun t : ℝ => max b (min t c)
  have he (t) (ht : t∈Icc b c) : C t=t := by unfold C; rw [min_eq_left ht.2,max_eq_right ht.1]
  let F := fun p : Phase × ℝ =>
    if ‖(φ (C p.2) a p.1).1-(φ (C p.2) a x).1‖ ≤ r then (1:ℝ≥0∞) else 0
  have hF : Measurable F := signed_occ_integrand_meas hφ ha hbc hW x r
  let ν := volume.restrict (Icc b c)
  have hEq (z) : signedOcc φ a b c x r z = ∫⁻ t, F (z,t) ∂ν := by
    unfold signedOcc
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
    simp [F,he t ht]
  constructor
  · rw [funext hEq]
    exact hF.lintegral_prod_right' (ν:=ν)
  · simp_rw [hEq]
    rw [lintegral_lintegral_swap hF.aemeasurable]
    have hc : (∫⁻ _ : ℝ, ENNReal.ofReal (K*coarseMassK Cf cf*r^3) ∂ν) =
        ENNReal.ofReal (K*coarseMassK Cf cf*r^3)*volume (Icc b c) := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    refine (lintegral_mono_ae ?_).trans_eq hc
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
    let B := {z | ‖(φ t a z).1-(φ t a x).1‖ ≤ r}
    have hB : MeasurableSet B :=
      measurableSet_le (((coarse_reference_transport hf hφ ha (hW ht)).1.measurable.fst.sub
        measurable_const).norm) measurable_const
    have hh : (fun z => F (z,t)) = B.indicator 1 := by
      funext z
      simp [F,he t ht,B,Set.indicator]
    rw [hh,lintegral_indicator_one hB]
    have ht' := coarse_one_mass hf hφ ha (hW ht) μ K hK hμ (φ t a x).1 r hr
    simpa only [B,norm_sub_rev] using ht'

end ChaosF.S7
