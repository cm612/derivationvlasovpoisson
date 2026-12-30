module

public import RieszChaos.ProofsB.VariantSub.PosteriorProduct
public import RieszChaos.ProofsB.VariantSub.TVFromSparseAverages

/-! # Exact sparse TV conclusion from finite active-block information -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A single smooth ensemble with arbitrarily large finite-block Fisher
separation. For a fixed target separation the block is selected first;
only then are sufficiently large original particle counts taken. -/
structure VariantTVSparseInformation (T : ℝ) (α ρ : ℕ → ℝ) (χ : ℝ → ℝ)
    (c C Cstar : ℝ) where
  ell : ℕ → ℕ
  width : ℕ → ℝ
  width_pos : ∀ j,0<width j
  x : (∀ j,ParameterSpace (ell j)) → VariantDatumRaw
  S : ∀ N : ℕ, ℝ → Config N → Config N
  smooth : ∀ᵐ p ∂(Measure.infinitePi fun j=>uniformParameterMeasure (width j) (ell j)),
    IsSmoothVariantDatum T α ρ χ (x p)
  flow : ∀ N,2 ≤ N → IsVariantRieszParticleFlow (α N) (ρ N) χ (S N)
  common : ∀ N p,variantDatumFlows (x p) N=S N
  affinity_measurable : ∀ N choice,
    Measurable (fun p=>ENNReal.ofReal (variantDatumAffinity (x p) N choice T))
  information : ∀ G : ℝ,∃ j m : ℕ,2 ≤ m ∧ (ell j:ℝ) ≤ C*(m:ℝ)^6 ∧
    ∀ᶠ N : ℕ in atTop,(m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧ (N:ℝ)^(-(1:ℝ)/100) ≤ width j ∧
      ∀ choice : FixedQChoice,
      ∀ᵐ p ∂(Measure.infinitePi fun j=>uniformParameterMeasure (width j) (ell j)),
        let D := varSupActive (fun p=>variantDatumProfile (x p) N 0)
          (fun n i s p=>fixedQ i (variantDatumProfile (x p) n) n s) choice j p
        FisherSpectralBounds D (width j) N T c C ∧
        PosteriorDerivativeBounds D (width j) N T m Cstar ∧ PosteriorDensityAssumptions D (width j) N T ∧
        ∀ η ∈ doubledParameterBox (width j) (ell j),G ≤ posteriorFullHSSq D (width j) N T η

set_option maxHeartbeats 800000 in
theorem variant_tv_from_posterior_information {T : ℝ} {α ρ : ℕ → ℝ} {χ : ℝ → ℝ}
    {c C Cstar : ℝ} (hT : 0<T) (hc : 0<c) (hC : 0<C) (hCs : 0<Cstar)
    (H : VariantTVSparseInformation T α ρ χ c C Cstar) :
    ∃ (x : VariantDatumRaw) (s : ℕ → ℕ),
      IsSmoothVariantDatum T α ρ χ x ∧ StrictMono s ∧ (∀ j,2 ≤ s j) ∧
      ∀ choice : FixedQChoice,Tendsto (fun j=>variantDatumTV x (s j) choice T) atTop (𝓝 1) := by
  let μj (j : ℕ) := uniformParameterMeasure (H.width j) (H.ell j)
  let μ := Measure.infinitePi μj
  letI (j : ℕ) : IsProbabilityMeasure (μj j) := isProbabilityMeasure_uniformParameterMeasure (H.width_pos j)
  haveI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  obtain ⟨b,hb,E,hE,hEl,hPost⟩ := variant_sub_posterior_product (α:=α) (ρ:=ρ) (χ:=χ) H.width H.width_pos H.S H.x hc hC hCs
  have hStep (l : ℕ) : ∀ᶠ N : ℕ in atTop,2 ≤ N ∧ ∀ choice : FixedQChoice,
      (∫⁻ p,ENNReal.ofReal (variantDatumAffinity (H.x p) N choice T) ∂μ)
         ≤  ENNReal.ofReal (((1:ℝ)/2)^l) := by
    let G := ((l:ℝ)+1)*Real.log 2/b
    obtain ⟨j,m,hm,hell,hBlock⟩ := H.information G
    filter_upwards [eventually_ge_atTop 2,hBlock,hEl.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))]
      with N hN hn hEr
    refine ⟨hN,fun choice=>?_⟩
    have h := hPost N j m T G hN hm hT hn.1 hell hn.2.1 (H.flow N hN) choice
      (H.common N) (H.affinity_measurable N choice) (hn.2.2 choice)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _  ≤  2*Real.exp (-(b*G)) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = ((1:ℝ)/2)^l := by
        have hG : b*G=((l:ℝ)+1)*Real.log 2 := by dsimp [G]; field_simp [hb.ne']
        rw [hG,show -(((l:ℝ)+1)*Real.log 2) = (-((l:ℝ)+1))*Real.log 2 by ring,
          mul_comm (-((l:ℝ)+1)) (Real.log 2),Real.exp_mul,Real.exp_log (by norm_num : 0<(2:ℝ)),
          Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_add (by norm_num : 0<(2:ℝ)),
          Real.rpow_natCast,Real.rpow_one,one_div,inv_pow]
        field_simp
  obtain ⟨s,hs,hBudget⟩ := extraction_forall_of_eventually hStep
  obtain ⟨x,hx,hLim⟩ := variant_tv_from_sparse_averages μ H.x hT H.smooth s hs
    (fun j=>(hBudget j).1) (fun j=>H.affinity_measurable (s j)) (fun j=>(hBudget j).2)
  exact ⟨x,s,hx,hs,fun j=>(hBudget j).1,hLim⟩

end RieszChaos.ProofsB
