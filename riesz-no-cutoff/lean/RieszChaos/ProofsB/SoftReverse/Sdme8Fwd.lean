module

public import RieszChaos.ProofsB.SoftReverse.Sdme3K
public import RieszChaos.ProofsB.SoftReverse.Sdsb2Dev
public import RieszChaos.ProofsB.SoftReverse.Sdsb4NoStop

/-! # `sdsb_small`, `sdsb_dev`, `sdsb_nostop` without measurability hypotheses (prefix `sdme_`)

The only remaining named input is `hSup` (the `L²` sup bound). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- `sdsb_small` with all measurability hypotheses discharged. -/
theorem sdme_small (C C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hSup : ∀ C C₁ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s ∈ softTimeInterval T,
        ∫⁻ ξ, (⨆ t : Icc s T, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
            (O.P s t) ξ|) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
          ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
      (N : ℕ) (S : ℝ → Config N → Config N) (γ : ℝ), IsRegularisedParticleFlow χ d S → 2 ≤ N →
      ∫⁻ Z, (∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z) ∂(initialProductLaw (g 0) N)
        ≤ ENNReal.ofReal (T * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
              + (N : ℝ) ^ (-1 / 2 : ℝ))))) := by
  obtain ⟨K, hK0, hK⟩ := sdsb_small C C₁ hC₁ hSup
  refine ⟨K, hK0, fun d T χ g Φ h O N S γ hS hN => ?_⟩
  exact hK d T χ g Φ h O N S γ hS hN (fun s hs => sdme_levelSet h hS _ hs)
    (fun s hs => sdme_kx h O N hs) (sdme_G h O hS _)

/-- `sdsb_dev` with all measurability hypotheses discharged. -/
theorem sdme_dev (C C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hSup : ∀ C C₁ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s ∈ softTimeInterval T,
        ∫⁻ ξ, (⨆ t : Icc s T, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
            (O.P s t) ξ|) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
          ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
      (N : ℕ) (S : ℝ → Config N → Config N) (γ η : ℝ), IsRegularisedParticleFlow χ d S → 2 ≤ N → 0 < η →
      initialProductLaw (g 0) N
          {Z : Config N | ∃ t ∈ softTimeInterval T,
            (∀ u ∈ Icc 0 t, pathLogRatio S g (g 0) u Z ≤ γ * Real.log N) ∧
            η < |pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
                - RieszChaos.m (A_t_R O.U t)|}
        ≤ ENNReal.ofReal (η⁻¹ * (T * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
              + (N : ℝ) ^ (-1 / 2 : ℝ)))))) := by
  obtain ⟨K, hK0, hK⟩ := sdsb_dev C C₁ hC₁ hSup
  refine ⟨K, hK0, fun d T χ g Φ h O N S γ η hS hN hη => ?_⟩
  exact hK d T χ g Φ h O N S γ η hS hN hη (fun s hs => sdme_levelSet h hS _ hs)
    (fun s hs => sdme_kx h O N hs) (sdme_G h O hS _)

/-- `sdsb_nostop` with all measurability hypotheses discharged. -/
theorem sdme_nostop (σ : ℝ) (hσ0 : 0 < σ) (hσ : σ < 1 / 3) (χ : ℝ → ℝ) (C C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hSup : ∀ C C₁ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s ∈ softTimeInterval T,
        ∫⁻ ξ, (⨆ t : Icc s T, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
            (O.P s t) ξ|) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
          ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2)) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ →
      ∀ (fd : ℕ → ℝ → Phase → ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase)
        (S : (N : ℕ) → ℝ → Config N → Config N)
        (O : ∀ N : ℕ, SdyOps C₁ (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
          (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))),
        (∀ N, 2 ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N)) →
        (∀ N, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
        (∀ N, ∀ Z : Config N, ContinuousOn (fun t => pathLogRatio (S N) (fd N) (fd N 0) t Z)
          (softTimeInterval T)) →
        Tendsto (fun N : ℕ => initialProductLaw (fd N 0) N
          {Z : Config N | ∃ t ∈ softTimeInterval T,
            min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N ≤ pathLogRatio (S N) (fd N) (fd N 0) t Z})
          atTop (𝓝 0) := by
  obtain ⟨T₁, hT₁, h⟩ := sdsb_nostop σ hσ0 hσ χ C C₁ hC₁ hSup
  refine ⟨T₁, hT₁, fun T hT hTT fd Φ S O hD hS hcont => ?_⟩
  exact h T hT hTT fd Φ S O hD hS (fun N hN s hs => sdme_levelSet (hD N hN) (hS N) _ hs)
    (fun N hN s hs => sdme_kx (hD N hN) (O N) N hs)
    (fun N hN => sdme_G (hD N hN) (O N) (hS N) _) hcont

end RieszChaos.ProofsB
