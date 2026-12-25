module
public import ChaosF.Section7.Proofs.SignedCoarsePointwiseBias

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs S6

/-- Time integration of the true coarse-law bias, with any continuous
scalar weight of norm at most one. -/
theorem signed_coarse_weighted_bias {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (ha : L.I.a ∈ paddedWindow F.E.T pad)
    (hb : L.I.b ∈ paddedWindow F.E.T pad)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (hε : 0 < F.E.ε N) (d : ℝ) (hd : 0 < d) (hεd : F.E.ε N ≤ d/16)
    (z : Phase) (δ : ℝ) (hδ : 0 ≤ δ)
    (hprob : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w, 0 ≤ F.hatDens N L.I.a w)
    (hr : ∀ w, |F.hatDens N L.I.a w-F.E.f L.I.a w| ≤ δ*F.E.f L.I.a w)
    (v : ℝ → ℝ) (hv : Continuous v) (hvB : ∀ t, ‖v t‖ ≤ 1) :
    let μ := F.hatLaw N L.I.a
    let K := fun t y => charge N • outForce χ F.E.ζ (F.E.ε N) d
      ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1)
    let B := fun t => ((N:ℝ)-1)⁻¹ • E F.E.f t (F.E.φ t L.I.a z).1
    ‖(∫ y, (∫ t in L.I.a..L.I.b, v t • K t y) ∂μ) -
      ∫ t in L.I.a..L.I.b, v t • B t‖ ≤
      charge N*(δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1) +
        (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(d+charge N))*(L.I.b-L.I.a) := by
  let a := L.I.a
  let c := L.I.a
  let e := L.I.b
  let μ := F.hatLaw N L.I.a
  let K := fun t y => charge N • outForce χ F.E.ζ (F.E.ε N) d
    ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1)
  let B := fun t => ((N:ℝ)-1)⁻¹ • E F.E.f t (F.E.φ t L.I.a z).1
  let Q := charge N*(δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1) +
    (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(d+charge N))
  let A := fun t => ∫ y, K t y ∂μ
  let k := fun t => max (min c e) (min t (max c e))
  haveI : IsProbabilityMeasure μ := hprob
  have hW := ib_uIcc_sub ha hb
  have hI := Set.uIoc_subset_uIcc.trans hW
  have hK : AEMeasurable (fun p : ℝ × Phase => K p.1 p.2)
      ((volume.restrict (uIoc c e)).prod μ) :=
    im_aemeas (q:=charge N) hχ h.env.cut hε h.env.flow ha hI measurableSet_uIoc μ z
  have hnon : 0 ≤ charge N := by unfold charge; positivity
  have hKb (t y) : ‖K t y‖ ≤ charge N*(16/d^2) := by
    unfold K
    rw [norm_smul,Real.norm_of_nonneg hnon]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ h.env.cut hε hd _).2 hnon
  have hAb (t) : ‖A t‖ ≤ charge N*(16/d^2) := by
    unfold A
    simpa using norm_integral_le_of_norm_le_const (ae_of_all μ (hKb t))
  have hAi : IntervalIntegrable A volume c e := by
    rw [intervalIntegrable_iff]
    letI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
    exact Integrable.mono' (integrable_const _) hK.aestronglyMeasurable.integral_prod_right'
      (ae_of_all _ hAb)
  have hBk : Continuous (B ∘ k) := by
    change Continuous (fun t => ((N:ℝ)-1)⁻¹ • E F.E.f (k t) (F.E.φ (k t) a z).1)
    exact (ib_E_cont h.env.data h.env.flow ha ha hb z).const_smul ((N:ℝ)-1)⁻¹
  have hV : AEMeasurable (fun p : ℝ × Phase => v p.1 • K p.1 p.2)
      ((volume.restrict (uIoc c e)).prod μ) :=
    (hv.measurable.comp measurable_fst).aemeasurable.smul hK
  have hVb (t y) : ‖v t • K t y‖ ≤ charge N*(16/d^2) := by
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
      (signed_coarse_pointwise_bias L P Bs T pad Cf cf h ha (hI ht) χ hχ hε d hd hεd z δ hδ hm hn hr)
  have hec : 0 ≤ e-c := sub_nonneg.mpr hL.order
  simpa only [abs_of_nonneg hec] using
    intervalIntegral.norm_integral_le_of_norm_le_const hBnd

end ChaosF.S7
