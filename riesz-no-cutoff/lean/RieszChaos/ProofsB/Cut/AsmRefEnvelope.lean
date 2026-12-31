module

public import RieszChaos.ProofsB.Cut.AsmRefTailPoint
public import RieszChaos.ProofsB.Cut.ForestSymbolEnvelope
public import RieszChaos.ProofsB.Cut.ForestCases
public import RieszChaos.ProofsB.Cut.MixRadial

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

/-- A fixed polynomial bound of the mixture score, used only for the tail. -/
def cut_asm_ref_mix_score (D : CutTrial) : Prop :=
  ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ z,
    ‖D.a N t z‖ ≤ L*(N:ℝ)

/-- The ordinary exact raw symbol has a polynomial envelope. The mixture
uses the global polynomial bound on its score. -/
theorem cut_asm_ref_envelope
    (hscore : cut_forest_mixture cut_asm_ref_mix_score) :
    ∀ D : CutTrial, cut_asm_ref_raw_envelope D := by
  apply cut_forest_cases
  · intro D hD
    rcases hD with hD | ⟨_,hf,a,ha,he⟩
    · obtain ⟨K,hK,hscore⟩ := hD.1.toBaseProfile.score_boundedLipschitz.bounded
      let E : ℝ := (D.row.a : ℝ)*D.α
      refine ⟨0,2*K,E,by positivity,?_⟩
      filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
      intro s hs n _ i j _ u hu Z
      have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
      have htime : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,
        add_le_add hs.2 (hu.2.trans (signH_le_one D.hrow hn))⟩
      have hb := abs_predictionL_le D.hα D.row D.hrow D.hχ D.flow n s hn i j u hK
        (hscore (s+u) htime) Z
      have heq : cut_raw D n N s i j u Z = predictionL D.row D.χ D.flow n s i j u Z := by
        simp [cut_raw,cutPredictedSymbol,predictionL,hD.2.2 N,flowClamp_eq_of_mem htime]
      rw [heq]
      unfold signA lengthScale at hb
      rw [← Real.rpow_mul hN.le,show -(D.row.a:ℝ) * -D.α = E by unfold E; ring] at hb
      exact hb.trans (by simp only [pow_zero]; nlinarith [mul_nonneg hK (Real.rpow_nonneg hN.le E)])
    · have hA (N : ℕ) : UniformPolynomialSymbolBounds D.T (D.a N) := he N ▸ ha
      obtain ⟨k,A,e,hA₀,H⟩ := cut_forest_symbol_envelope D hf hA ⟨a,he⟩
      exact ⟨k,A,e,hA₀,(eventually_ge_atTop (1:ℕ)).mono H⟩
  · intro D hm ha
    obtain ⟨A,hA,HA⟩ := hscore D hm ha
    have HA' : ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ z,
        ‖D.a N t z‖ ≤ A*(N:ℝ)^(1:ℝ) := by simpa only [Real.rpow_one] using HA
    obtain ⟨C,hC,H⟩ := cut_mix_raw_amplitude_of_bound D hA HA'
    refine ⟨0,C,1+(D.row.a:ℝ)*D.α,hC,?_⟩
    filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hn
    intro s _ n _ i j _ u _ Z
    simpa only [pow_zero] using (H s n i j Z u).trans
      (le_mul_of_one_le_right (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg N) _))
        (show (1:ℝ) ≤ 1+1 by norm_num))

end RieszChaos.ProofsB
