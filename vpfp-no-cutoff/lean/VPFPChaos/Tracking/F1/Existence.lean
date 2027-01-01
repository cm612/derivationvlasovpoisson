module

public import VPFPChaos.Tracking.F1.PosExistence
public import VPFPChaos.Tracking.F1.NuZeroExistence

/-!
# Block F1: global existence without collisions for the `1/N`-scaled subsystem

This combines the positive-`ν` existence (`PosExistence.lean`) and the deterministic
`ν = 0` existence (`NuZeroExistence.lean`) into the first conjunct of `trkF1All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- For `N ≥ 2`, the lower bound `N - N^{1/3} ≤ n` forces `n ≥ 1`. -/
theorem trkF1_n_pos_of_bounds {N n : ℕ} (hN : 2 ≤ N)
    (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ)) : 0 < n := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlt : (N : ℝ) ^ (1 / 3 : ℝ) < (N : ℝ) := by
    have h1 : (1 : ℝ) < (N : ℝ) := by linarith
    calc (N : ℝ) ^ (1 / 3 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hpos : 0 < (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) := sub_pos.mpr hlt
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hpos hnlo
  exact_mod_cast hnpos

/-- **Block F1 existence.** For every `IsData` datum, every `N ≥ 2`, diffusivity
`0 ≤ ν ≤ 1`, and particle number `N - N^{1/3} ≤ n ≤ N`, there is a measurable solution
of `trkF1_IsSolN N ν T` for almost every sample of `sampleLaw n fIn W`. -/
theorem trkF1_existence (T C₀ m κ : ℝ) (hT : 0 < T) (_hm : 3 < m) (_hκ : 0 < κ)
    (N n : ℕ) (hN : 2 ≤ N) (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (_hnhi : (n : ℝ) ≤ (N : ℝ))
    (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∃ Z : Config n × Noise n → ℝ → Config n,
      ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
  have hNpos : 0 < N := by omega
  have hnpos : 0 < n := trkF1_n_pos_of_bounds hN hnlo
  have : IsProbabilityMeasure (initialMeasure fIn) := by
    constructor
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa using hD.mass
  have hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  rcases eq_or_lt_of_le hν0 with hνeq | hνpos
  · -- ν = 0: deterministic existence, noise irrelevant
    subst hνeq
    classical
    let Zp : Config n → ℝ → Config n := fun z0 =>
      if h : z0 ∈ collisionFree Geometry.whole n then
        Classical.choose (trkF1_nuZeroSolN hNpos hnpos hT.le h)
      else fun _ => 0
    have hspec : ∀ z0 (hz : z0 ∈ collisionFree Geometry.whole n),
        trkF1_IsSolN N 0 T z0 (trkS1_zeroNoise n) (Zp z0) := by
      intro z0 hz
      simp only [Zp]
      rw [dite_eq_left hz]
      exact Classical.choose_spec (trkF1_nuZeroSolN hNpos hnpos hT.le hz)
    refine ⟨fun p => Zp p.1, ?_⟩
    filter_upwards [trkF1_ae_collisionFree fIn W n] with p hp
    exact trkF1_isSolN_zero_noise_irrel (hspec p.1 hp)
  · -- ν > 0: Part C repulsion non-explosion
    exact trkF1_exists_pos_of_isData N n hNpos hnpos ν hνpos T hT hD

end VPFPChaos.Tracking.F1
