module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ImpBias

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs

/-- Bias of the centred outer source after multiplying by a bounded
continuous weight in time, as needed for the position impulse. -/
theorem signed_weighted_bias {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hεd : ε ≤ d/16)
    (N : ℕ) (hN : 2 ≤ N) (z : Phase)
    (v : ℝ → ℝ) (hv : Continuous v) (hvB : ∀ t, ‖v t‖ ≤ 1) :
    let μ := RepulsiveChaos.markLaw f a
    let K := fun t y => (N:ℝ)⁻¹ • outForce χ ζ ε d ((φ t a z).1-(φ t a y).1)
    let B := fun t => ((N:ℝ)-1)⁻¹ • E f t (φ t a z).1
    ‖(∫ y, (∫ t in c..e, v t • K t y) ∂μ) -
      ∫ t in c..e, v t • B t‖ ≤
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(N:ℝ)⁻¹*
        (d+(N:ℝ)⁻¹)*(e-c) := by
  let μ := RepulsiveChaos.markLaw f a
  let K := fun t y => (N:ℝ)⁻¹ • outForce χ ζ ε d ((φ t a z).1-(φ t a y).1)
  let B := fun t => ((N:ℝ)-1)⁻¹ • E f t (φ t a z).1
  let Q := (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(N:ℝ)⁻¹*
    (d+(N:ℝ)⁻¹)
  let A := fun t => ∫ y, K t y ∂μ
  let k := fun t => max (min c e) (min t (max c e))
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData a ha).1
  have hW := ib_uIcc_sub hc he
  have hI := Set.uIoc_subset_uIcc.trans hW
  have hK : AEMeasurable (fun p : ℝ × Phase => K p.1 p.2)
      ((volume.restrict (uIoc c e)).prod μ) :=
    im_aemeas (q:=(N:ℝ)⁻¹) hχ hζ hε hφ ha hI measurableSet_uIoc μ z
  have hnon : 0 ≤ (N:ℝ)⁻¹ := by positivity
  have hKb (t y) : ‖K t y‖ ≤ (N:ℝ)⁻¹*(16/d^2) := by
    unfold K
    rw [norm_smul,Real.norm_of_nonneg hnon]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hnon
  have hAb (t) : ‖A t‖ ≤ (N:ℝ)⁻¹*(16/d^2) := by
    unfold A
    simpa using norm_integral_le_of_norm_le_const (ae_of_all μ (hKb t))
  have hAi : IntervalIntegrable A volume c e := by
    rw [intervalIntegrable_iff]
    letI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
    exact Integrable.mono' (integrable_const _) hK.aestronglyMeasurable.integral_prod_right'
      (ae_of_all _ hAb)
  have hBk : Continuous (B ∘ k) := by
    change Continuous (fun t => ((N:ℝ)-1)⁻¹ • E f (k t) (φ (k t) a z).1)
    exact (ib_E_cont hf hφ ha hc he z).const_smul ((N:ℝ)-1)⁻¹
  have hV : AEMeasurable (fun p : ℝ × Phase => v p.1 • K p.1 p.2)
      ((volume.restrict (uIoc c e)).prod μ) :=
    (hv.measurable.comp measurable_fst).aemeasurable.smul hK
  have hVb (t y) : ‖v t • K t y‖ ≤ (N:ℝ)⁻¹*(16/d^2) := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hvB t)).trans (hKb t y)
  have hleft : (∫ y, (∫ t in c..e, v t • K t y) ∂μ) = ∫ t in c..e, v t • A t := by
    rw [ib_swap hV hVb]
    simp only [A,integral_smul]
  have hright : (∫ t in c..e, v t • B t) = ∫ t in c..e, v t • (B ∘ k) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [Function.comp_apply,k,ib_clamp_id ht]
  change ‖(∫ y, (∫ t in c..e, v t • K t y) ∂μ) - ∫ t in c..e, v t • B t‖ ≤ Q*(e-c)
  have hBki : IntervalIntegrable (fun t => v t • (B ∘ k) t) volume c e :=
    (hv.smul hBk).intervalIntegrable _ _
  rw [hleft,hright,←intervalIntegral.integral_sub (hAi.continuousOn_smul hv.continuousOn) hBki]
  have hBnd (t) (ht : t∈uIoc c e) : ‖v t • A t-v t • (B ∘ k) t‖ ≤ Q := by
    have hk : k t = t := ib_clamp_id (Set.uIoc_subset_uIcc ht)
    rw [←smul_sub,norm_smul,Function.comp_apply,hk]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hvB t)).trans
      (ib_pointwise hχ hζ hf hφ ha (hI ht) hε hεd hd N hN z)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hce)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hBnd

end ChaosF.S7
