module

public import RieszChaos.ProofsB.SignCore.SgmInputs
public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.Cut.ForestEnvelope

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The product envelope of the law, for every trial. -/
theorem sgm_envelope_all (D : CutTrial) : sgm_envelope D := by
  have h : ∃ (C : ℝ) (ν : Measure Pos), 0 ≤ C ∧ IsFiniteMeasure ν ∧
      ν ≤ ENNReal.ofReal C • (volume : Measure Pos) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, vlasovMeasure (D.F N) s ≤ volume.prod ν := by
    rcases D.regime with ⟨hF, hf, _⟩ | ⟨hm, _⟩
    · exact cut_forest_ordinary_envelope D hf hF
    · exact cut_mix_forest_envelope D hm
  obtain ⟨C, ν, _, hν, hle, H⟩ := h
  exact ⟨ν, ENNReal.ofReal C, hν, ENNReal.ofReal_ne_top, hle, H⟩

/-- Positivity of the densities of a trial. -/
theorem sgm_pos_all (D : CutTrial) :
    ∀ N s z, 1 ≤ N → s ∈ Icc 0 D.T → 0 < D.F N s z := by
  intro N s z hN hs
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  rcases D.regime with ⟨hF, hf, _⟩ | ⟨hm, _⟩
  · rw [hF N]; exact hf.positive s hs' z
  · obtain ⟨G₀, hG, _, _, _, _, _, _, hFm⟩ := hm.mixture
    rw [hFm N s z hs']
    have hη : (0:ℝ) < min (1/2 : ℝ) ((N : ℝ)^(-2 : ℝ)) :=
      lt_min (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
    have hη1 : min (1/2 : ℝ) ((N : ℝ)^(-2 : ℝ)) ≤ 1/2 := min_le_left _ _
    have hg := hm.nonnegative s hs' z
    have h1 := mul_pos hη (hG (D.flow.Φ 0 s z))
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - min (1/2 : ℝ) ((N : ℝ)^(-2 : ℝ))) hg
    simpa using add_pos_of_nonneg_of_pos h2 h1

end RieszChaos.ProofsB
