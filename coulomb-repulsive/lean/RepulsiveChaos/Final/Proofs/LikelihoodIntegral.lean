module
public import RepulsiveChaos.Final.Proofs.LikelihoodPrep

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

theorem likelihood_integral_formula (δ σ T pad C c : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ χ : ℝ → ℝ, RadialCutoff χ → ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ N : ℕ, 1 ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ t ∈ Icc 0 T,
        IntegrableOn (fun u => scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z)) (Icc 0 t) volume →
        IntegrableOn (fun u => scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u
          (particleFlow δ σ u Z)) (Icc 0 t) volume →
        |likelihood δ σ f t Z-((∫ u in Icc 0 t, scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z))+
          ∫ u in Icc 0 t, scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u
            (particleFlow δ σ u Z))| ≤ B0*t := by
  obtain ⟨B0,hB0,hL⟩ := likelihood_identity δ σ T pad C c hδ hδ' hσ hσ'
  refine ⟨B0,hB0,?_⟩
  intro χ hχ f hf N hN Z hZ t ht hn he
  let L := fun u => likelihood δ σ f u Z
  let R := fun u => likelihoodRate δ σ f u (particleFlow δ σ u Z)
  let A := fun u => scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z)
  let D := fun u => scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u (particleFlow δ σ u Z)
  let μ := volume.restrict (Icc 0 t)
  let K := (N:ℝ)*(C*(1+C)*((coreRadius δ N)^2)⁻¹)
  obtain ⟨hzero,hd,hbias,_⟩ := hL f hf N hN
  have hDR (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivAt L (R u) u :=
    hd Z hZ u ⟨hu.1,hu.2.trans ht.2⟩
  have hre : ∀ᵐ u ∂μ, deriv L u = R u := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
    exact (hDR u hu).deriv
  have hrm : AEStronglyMeasurable R μ := (measurable_deriv L).aestronglyMeasurable.congr hre
  have hRnorm : ∀ᵐ u ∂μ, ‖R u‖ ≤ K := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs]
    exact likelihoodRate_norm_le hf hN hδ' hσ hσ' (stop_padded hf ⟨hu.1,hu.2.trans ht.2⟩) (particleFlow δ σ u Z)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  have hRI : Integrable R μ := (integrable_const K).mono' hrm hRnorm
  have hRII : IntervalIntegrable R volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hRI
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hDR u (by rwa [uIcc_of_le ht.1] at hu)) hRII
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc] at hFTC
  change (∫ u,R u ∂μ) = L t - L 0 at hFTC
  have hL0 : L 0 = 0 := hzero Z
  rw [hL0,sub_zero] at hFTC
  have hA : Integrable A μ := hn
  have hD : Integrable D μ := he
  have hbnd : ∀ᵐ u ∂μ, ‖R u-(A u+D u)‖ ≤ B0 := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
    have huT : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    have hb := hbias u huT (particleFlow δ σ u Z)
    rw [scoreSum_core_split χ hχ hf hN hδ hδ' hσ hσ' (stop_padded hf huT)] at hb
    simpa only [Real.norm_eq_abs,R,A,D] using hb
  change |L t-((∫ u,A u ∂μ)+(∫ u,D u ∂μ))| ≤ B0*t
  have hAD : Integrable (fun u => A u+D u) μ := hA.add hD
  rw [← hFTC,← integral_add hA hD,← integral_sub hRI hAD,← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun u => R u-(A u+D u)) hbnd
  have hv : μ.real univ = t := by
    rw [measureReal_def,show μ univ = volume (Icc 0 t) by simp [μ],Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal ht.1]
  rwa [hv] at hb

end RepulsiveChaos.FinalProofs
