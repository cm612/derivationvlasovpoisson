module

public import ChaosF.Final.Proofs.ThbP

/-! # Thermal part, B5 (2): the double mean along the reference flow.

**P3** (`thb_P3`): `s |-> int int V(a.1 - b.1) dmarkLaw f s (b) dmarkLaw f s (a)` has derivative
`int <-K(a.1 - b.1), a.2 - b.2> d(markLaw f t ⊗ markLaw f t)`.  The iterated integral is first written as an
integral over the product measure of the reference law, using the transport `markLaw f s = map (phi s t) (markLaw f t)`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology RepulsiveChaos
open scoped ContDiff

/-- **P3**: the derivative of the double mean of the pair potential along the reference flow. -/
theorem thb_P3 {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    (hT : ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    (hmp : ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad, MeasurePreserving (φ s t) volume volume)
    {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    HasDerivAt (fun s => ∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f s) ∂(markLaw f s))
      (∫ p : Phase × Phase, inner ℝ (-(coreForce ζ ε (p.1.1 - p.2.1))) (p.1.2 - p.2.2)
        ∂((markLaw f t).prod (markLaw f t))) t := by
  haveI := thb_markLaw_prob hf.toDensData ht
  have hfl : ChaosF.Thd.FlowData T pad C c f := ChaosF.Thd.FlowData.of_base hf
  have hWt : ∀ s ∈ paddedWindow T pad, uIcc s t ⊆ paddedWindow T pad := fun s hs =>
    ChaosF.Thd.thd_fl_uIcc_sub hs ht
  have hVc : Continuous (thb_V ζ ε) := (thb_V_contDiff hζ hε).continuous
  have hwev : ∀ᶠ s in 𝓝 t, s ∈ paddedWindow T pad := isOpen_Ioo.mem_nhds ht
  obtain ⟨δ0, hδ0, hball0⟩ := Metric.mem_nhds_iff.1 (isOpen_Ioo.mem_nhds ht)
  set δ : ℝ := δ0 with hδdef
  set S : Set ℝ := Metric.ball t δ with hSdef
  have hSnhds : S ∈ 𝓝 t := Metric.ball_mem_nhds t hδ0
  have hSW : ∀ s ∈ S, s ∈ paddedWindow T pad := fun s hs =>
    hball0 (Metric.ball_subset_ball le_rfl hs)
  have hspeed : ∀ s ∈ S, ∀ z : Phase, ‖(φ s t z).2‖ ≤ ‖z.2‖ + C * δ := by
    intro s hs z
    have h := ChaosF.Thd.thd_fl_speed hfl hφ ht z (hWt s (hSW s hs))
    rw [hφ.self t ht z] at h
    have h2 := norm_sub_norm_le (φ s t z).2 z.2
    have hd : ‖s - t‖ ≤ δ := by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (Metric.mem_ball.1 hs).le
    have h3 : C * ‖s - t‖ ≤ C * δ := mul_le_mul_of_nonneg_left hd hfl.C_pos.le
    linarith
  have hfst : ∀ s ∈ S, ∀ z : Phase, HasDerivAt (fun u => (φ u t z).1) (φ s t z).2 s := fun s hs z =>
    ChaosF.Thd.thd_fst_hasDeriv (hφ.deriv t ht s (hSW s hs) z)
  have hFd : ∀ s ∈ S, ∀ p : Phase × Phase, HasDerivAt
      (fun u => thb_V ζ ε ((φ u t p.1).1 - (φ u t p.2).1))
      (inner ℝ (-(coreForce ζ ε ((φ s t p.1).1 - (φ s t p.2).1))) ((φ s t p.1).2 - (φ s t p.2).2)) s := by
    intro s hs p
    have hp : HasDerivAt (fun u => (φ u t p.1).1 - (φ u t p.2).1) ((φ s t p.1).2 - (φ s t p.2).2) s :=
      (hfst s hs p.1).sub (hfst s hs p.2)
    exact (thb_V_hasFDerivAt_all hζ hε _).comp_hasDerivAt s hp
  have hmeasP : ∀ s ∈ paddedWindow T pad, Measurable (fun p : Phase × Phase =>
      thb_V ζ ε ((φ s t p.1).1 - (φ s t p.2).1)) := by
    intro s hs
    have hm := (hmp s hs t ht).measurable
    have hA1 : Measurable (fun p : Phase × Phase => (φ s t p.1)) := hm.comp measurable_fst
    have hA2 : Measurable (fun p : Phase × Phase => (φ s t p.2)) := hm.comp measurable_snd
    exact hVc.measurable.comp ((measurable_fst.comp hA1).sub (measurable_fst.comp hA2))
  have hmeasD : Measurable (fun p : Phase × Phase => inner ℝ
      (-(coreForce ζ ε ((φ t t p.1).1 - (φ t t p.2).1))) ((φ t t p.1).2 - (φ t t p.2).2)) := by
    have hm := (hmp t ht t ht).measurable
    have hA1 : Measurable (fun p : Phase × Phase => (φ t t p.1)) := hm.comp measurable_fst
    have hA2 : Measurable (fun p : Phase × Phase => (φ t t p.2)) := hm.comp measurable_snd
    have h1 : Measurable (fun p : Phase × Phase =>
        -(coreForce ζ ε ((φ t t p.1).1 - (φ t t p.2).1))) :=
      ((thb_coreForce_continuous hζ hε).measurable.comp
        ((measurable_fst.comp hA1).sub (measurable_fst.comp hA2))).neg
    have h2 : Measurable (fun p : Phase × Phase => (φ t t p.1).2 - (φ t t p.2).2) :=
      (measurable_snd.comp hA1).sub (measurable_snd.comp hA2)
    exact h1.inner h2
  -- Step A: the iterated integral equals the integral over the product of the reference law.
  have hA : ∀ s ∈ paddedWindow T pad, ∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f s) ∂(markLaw f s) =
      ∫ p : Phase × Phase, thb_V ζ ε ((φ s t p.1).1 - (φ s t p.2).1) ∂((markLaw f t).prod (markLaw f t)) := by
    intro s hs
    have hm := (hmp s hs t ht).measurable
    have hprod : ((markLaw f t).map (φ s t)).prod ((markLaw f t).map (φ s t)) =
        ((markLaw f t).prod (markLaw f t)).map (Prod.map (φ s t) (φ s t)) :=
      Measure.map_prod_map _ _ hm hm
    have hcontP : Continuous (fun p : Phase × Phase => thb_V ζ ε (p.1.1 - p.2.1)) :=
      hVc.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))
    have hbdP : ∀ p : Phase × Phase, ‖thb_V ζ ε (p.1.1 - p.2.1)‖ ≤ (∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε :=
      fun p => thb_V_bdd hζ hε _
    rw [← hT s hs t ht]
    have hint : Integrable (fun p : Phase × Phase => thb_V ζ ε (p.1.1 - p.2.1))
        (((markLaw f t).map (φ s t)).prod ((markLaw f t).map (φ s t))) :=
      Integrable.mono' (integrable_const _) hcontP.aestronglyMeasurable (Filter.Eventually.of_forall hbdP)
    have hAE : AEMeasurable (Prod.map (φ s t) (φ s t)) ((markLaw f t).prod (markLaw f t)) :=
      (Measurable.prodMap hm hm).aemeasurable
    calc ∫ a, ∫ b, thb_pair ζ ε a b ∂((markLaw f t).map (φ s t)) ∂((markLaw f t).map (φ s t))
        = ∫ p : Phase × Phase, thb_V ζ ε (p.1.1 - p.2.1)
            ∂(((markLaw f t).map (φ s t)).prod ((markLaw f t).map (φ s t))) :=
          (integral_prod (fun p : Phase × Phase => thb_V ζ ε (p.1.1 - p.2.1)) hint).symm
      _ = ∫ p : Phase × Phase, thb_V ζ ε (p.1.1 - p.2.1)
            ∂(((markLaw f t).prod (markLaw f t)).map (Prod.map (φ s t) (φ s t))) := by rw [hprod]
      _ = ∫ p : Phase × Phase, thb_V ζ ε ((φ s t p.1).1 - (φ s t p.2).1)
            ∂((markLaw f t).prod (markLaw f t)) :=
          integral_map hAE (hcontP.aestronglyMeasurable)
  have hcongP : (fun s => ∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f s) ∂(markLaw f s)) =ᶠ[𝓝 t]
      (fun s => ∫ p : Phase × Phase, thb_V ζ ε ((φ s t p.1).1 - (φ s t p.2).1)
        ∂((markLaw f t).prod (markLaw f t))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hA s hs
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (markLaw f t).prod (markLaw f t))
    (F := fun s p => thb_V ζ ε ((φ s t p.1).1 - (φ s t p.2).1))
    (F' := fun s p => inner ℝ (-(coreForce ζ ε ((φ s t p.1).1 - (φ s t p.2).1))) ((φ s t p.1).2 - (φ s t p.2).2))
    (x₀ := t)
    (bound := fun p : Phase × Phase => (2 * (ε⁻¹ * ε⁻¹)) * ((2 * C * δ) + (‖p.1.2‖ + ‖p.2.2‖)))
    (s := S) hSnhds
    (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hmeasP s hs).aestronglyMeasurable)
    (Integrable.mono' (integrable_const ((∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε))
      (hmeasP t ht).aestronglyMeasurable (Filter.Eventually.of_forall fun p => thb_V_bdd hζ hε _))
    hmeasD.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p s hs => by
      have hK : ‖-(coreForce ζ ε ((φ s t p.1).1 - (φ s t p.2).1))‖ ≤ 2 * (ε⁻¹ * ε⁻¹) := by
        rw [norm_neg]; exact thb_coreForce_le hζ hε _
      have hK0 : 0 ≤ 2 * (ε⁻¹ * ε⁻¹) := by positivity
      have h1 : ‖inner ℝ (-(coreForce ζ ε ((φ s t p.1).1 - (φ s t p.2).1))) ((φ s t p.1).2 - (φ s t p.2).2)‖ ≤
          ‖-(coreForce ζ ε ((φ s t p.1).1 - (φ s t p.2).1))‖ * ‖(φ s t p.1).2 - (φ s t p.2).2‖ :=
        norm_inner_le_norm (𝕜 := ℝ) _ _
      have h2 := norm_sub_le (φ s t p.1).2 (φ s t p.2).2
      have h4 := hspeed s hs p.1
      have h5 := hspeed s hs p.2
      refine h1.trans ((mul_le_mul hK (h2.trans (add_le_add h4 h5)) (norm_nonneg _) hK0).trans ?_)
      show _ ≤ (2 * (ε⁻¹ * ε⁻¹)) * ((2 * C * δ) + (‖p.1.2‖ + ‖p.2.2‖))
      apply le_of_eq
      ring)
    (((integrable_const (2 * C * δ)).add
      ((thb_vel_integrable hf.toDensData ht).comp_fst (markLaw f t) |>.add
        ((thb_vel_integrable hf.toDensData ht).comp_snd (markLaw f t)))).const_mul _)
    (Filter.Eventually.of_forall fun p s hs => hFd s hs p)
  refine (hmain.2.congr_of_eventuallyEq hcongP).congr_deriv ?_
  simp only [hφ.self t ht]
