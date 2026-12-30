module

public import RieszChaos.ProofsB.VariantSub.Posterior
public import RieszChaos.ProofsB.VarSup.Resample
public import RieszChaos.ProofsB.VarSup.Average
public import RieszChaos.ProofsB.InfoGram.PosteriorFixed

/-! # The cutoff-valid posterior bound on one active product block -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped ENNReal Topology

set_option maxHeartbeats 850000 in
theorem fixed_finite_posterior_product_rate {c C : ℝ} (hc : 0<c) (hC : 0<C) :
    ∃ b : ℝ,0<b ∧
    ∀ {ell : ℕ → ℕ} (a : ℕ → ℝ) (ha : ∀ j,0<a j)
    {α ρ : ℕ → ℝ} {χ : ℝ → ℝ}
    (S : ∀ N : ℕ,ℝ → Config N → Config N)
    (x : (∀ j,ParameterSpace (ell j)) → VariantDatumRaw)
    {Cstar : ℝ},0<Cstar →
    ∃ E : ℕ → ℝ,(∀ N,0 ≤ E N) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ (N j m : ℕ) (t G : ℝ),2 ≤ N → 2 ≤ m → 0<t → 
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) → (ell j:ℝ) ≤ C*(m:ℝ)^6 → 
      (N:ℝ)^(-(1:ℝ)/100) ≤ a j → IsVariantRieszParticleFlow (α N) (ρ N) χ (S N)  → 
      ∀ (choice : FixedQChoice),
      let μ := Measure.infinitePi fun j=>uniformParameterMeasure (a j) (ell j)
      (∀ p,variantDatumFlows (x p) N=S N)  → 
      Measurable (fun p=>ENNReal.ofReal (variantDatumAffinity (x p) N choice t))  → 
      (∀ᵐ p ∂μ,
        let D := varSupActive (fun p=>variantDatumProfile (x p) N 0)
          (fun n i s p=>fixedQ i (variantDatumProfile (x p) n) n s) choice j p
        FisherSpectralBounds D (a j) N t c C ∧ PosteriorDerivativeBounds D (a j) N t m Cstar ∧
        PosteriorDensityAssumptions D (a j) N t ∧
        ∀ η ∈ doubledParameterBox (a j) (ell j),G ≤ posteriorFullHSSq D (a j) N t η)  → 
      (∫⁻ p,ENNReal.ofReal (variantDatumAffinity (x p) N choice t) ∂μ) ≤ 
        ENNReal.ofReal ((1+E N)*Real.exp (-(b*G))) := by
  obtain ⟨b,hb,H⟩ := variantSub_posterior c C hc hC
  refine ⟨b,hb,?_⟩
  intro ell a ha α ρ χ S x Cstar hCs
  obtain ⟨E,hE,hEl,hPost⟩ := H Cstar hCs
  refine ⟨E,hE,hEl,?_⟩
  intro N j m t G hN hm ht hmN hell haN hS choice μ hFlow hmAff hData
  let f (p : ∀ j,ParameterSpace (ell j)) := variantDatumProfile (x p) N 0
  let q (n : ℕ) (i : FixedQChoice) (s : ℝ) (p : ∀ j,ParameterSpace (ell j)) :=
    fixedQ i (variantDatumProfile (x p) n) n s
  let F (p : ∀ j,ParameterSpace (ell j)) := ENNReal.ofReal (variantDatumAffinity (x p) N choice t)
  let μj (j : ℕ) := uniformParameterMeasure (a j) (ell j)
  letI (l : ℕ) : IsProbabilityMeasure (μj l) := isProbabilityMeasure_uniformParameterMeasure (ha l)
  haveI : IsProbabilityMeasure μ := by dsimp [μ,μj] at *; infer_instance
  have hFlow' := VariantPosteriorFlow.ofVariant hS
  have hp : (1/2:ℝ) ≤ posteriorP N N := by rw [posteriorP_self_of_pos (by omega)]; norm_num
  have he (p : ∀ j,ParameterSpace (ell j)) (η : ParameterSpace (ell j))
      (h₀ : IsPositiveProbabilityDensity ((varSupActive f q choice j p).f0 η))
      (h₁ : IsPositiveProbabilityDensity ((varSupActive f q choice j p).qt N t η))
      (hm₀ : Measurable ((varSupActive f q choice j p).f0 η))
      (hm₁ : Measurable ((varSupActive f q choice j p).qt N t η)) :
      F (Function.update p j η)  ≤ 
        posteriorPointwiseAffinity (le_refl N) (S N) (varSupActive f q choice j p) t η := by
    let d := x (Function.update p j η)
    let D := varSupActive f q choice j p
    have hF := hFlow'.density hm₀ (fun z=>(h₀.positive z).le) t
    have hQ : posteriorQ D N N t η =
        volume.withDensity (posteriorQDensity D N N t η) := by
      exact posteriorQ_eq_withDensity (D:=D) (N:=N) (k:=N) (t:=t) (η:=η) hm₁
    have hEq : posteriorPointwiseAffinity (le_refl N) (S N) D t η =
        rnAffinity volume (particleLaw (S N) (D.f0 η) t) (posteriorQ D N N t η) := by
      unfold posteriorPointwiseAffinity posteriorF
      rw [marginalLaw_self,hF,hQ]
      letI : SigmaFinite (volume : Measure (Config N)) := sigmaFinite_volume_config N
      apply infoGram_affinity_withDensity
      · refine ENNReal.measurable_ofReal.comp ?_
        unfold jointDensity
        exact Finset.measurable_prod _ fun i _=>hm₀.comp ((measurable_pi_apply i).comp
          (measurable_collisionFreeFlowModification (S N) (-t) (hFlow'.measurable (-t))))
      · exact measurable_posteriorQDensity_fixed hm₁
      · exact ae_of_all _ fun _=>ENNReal.ofReal_ne_top
      · exact ae_of_all _ (fun _=>ENNReal.prod_ne_top (fun _ _=>ENNReal.ofReal_ne_top))
    rw [hEq]
    change ENNReal.ofReal (rnAffinityReal volume
      (particleLaw (variantDatumFlows d N) (variantDatumProfile d N 0) t)
      (fixedReferenceLaw choice (variantDatumProfile d N) N t))  ≤  _
    rw [hFlow]
    exact ENNReal.ofReal_toReal_le
  have hRes := varSup_update μj j
  have hCalc :
      (∫⁻ p,F p ∂μ)=∫⁻ p,∫⁻ η,F (Function.update p j η) ∂μj j ∂μ := by
    calc
      _ = ∫⁻ p : (∀ j,ParameterSpace (ell j)) × ParameterSpace (ell j),
        F (Function.update p.1 j p.2) ∂(μ.prod (μj j)) := by
          have H' := lintegral_map (μ := (Measure.infinitePi μj).prod (μj j)) hmAff hRes.measurable
          rw [hRes.map_eq] at H'
          exact H'
      _ = _ := lintegral_prod _ ((hmAff.comp hRes.measurable).aemeasurable)
  rw [hCalc]
  refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  filter_upwards [hData] with p hp'
  let D := varSupActive f q choice j p
  obtain ⟨hspec,hder,hDen,hGap⟩ := hp'
  have hInf : G ≤ posteriorFullInfExponent D (a j) N t := by
    unfold posteriorFullInfExponent infOverDoubledBox
    apply le_csInf ((show (doubledParameterBox (a j) (ell j)).Nonempty from
      ⟨0,zero_mem_doubledParameterBox (ha j).le⟩).image _)
    rintro _ ⟨η,hη,rfl⟩
    exact hGap η hη
  refine le_trans (b:=posteriorAveragedAffinity (le_refl N) (S N) D (a j) t) ?_ ?_
  · unfold posteriorAveragedAffinity
    apply lintegral_mono_ae
    filter_upwards [ae_mem_parameterBox (ha j)] with η hη
    have hη' := parameterBox_subset_doubledParameterBox (ha j).le hη
    exact he p η (hDen.1 η hη') (hDen.2.1 η hη')
      (density_slice_measurable D.f0 (a j) hDen.2.2.1 η hη')
      (density_slice_measurable (D.qt N t) (a j) hDen.2.2.2.1 η hη')
  · refine ((hPost N m (ell j) N (a j) t D (S N) le_rfl hm hmN hell haN ht hp hspec hder hDen hFlow').2 rfl).trans
      (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ (by linarith [hE N])
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hInf hb.le])

end RieszChaos.ProofsB
