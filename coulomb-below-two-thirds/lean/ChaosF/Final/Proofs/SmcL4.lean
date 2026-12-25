module

public import ChaosF.Final.Proofs.SmcL3
public import ChaosF.Final.Proofs.FinMain

/-! # Part F, `main_smooth_core` by coupling: L4 (`smc_main`, the three claims of `MainConclusion` for `K`).

`fin_main_general` (F6) gives the claims for a general force from the likelihood tail at the level `C₀ p`. The tail for `K` is
contained in the tail for the core (`main_result`, clause 2, through `smc_MainResult`) together with the complement of
`smc_G` (`smc_lik_eq` identifies the likelihoods on `smc_G`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The likelihood tail for `K` is covered by the core tail and the complement of `smc_G`. -/
theorem smc_tail_cover (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β C₁ T pad C₀ c₀ Cm Ct : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) (hN : 1 ≤ N) (K : Pos → Pos) (hK : smc_Core ζ β C₁ N K)
    (hCm : Cm ≤ Ct) (hp : 0 ≤ likelihoodScale N) :
    {Z : Config N | ∃ t ∈ Icc 0 T, Ct * likelihoodScale N < |General.likelihood K f t Z|} ⊆
      likelihoodBad ζ β T Cm f ∪ (smc_G (N := N) ζ β T K)ᶜ := by
  intro Z hZ
  by_cases hG : Z ∈ smc_G (N := N) ζ β T K
  · left
    obtain ⟨t, ht, hlt⟩ := hZ
    refine ⟨t, ht, ?_⟩
    rw [smc_lik_eq ζ hζ β C₁ T pad C₀ c₀ f hf N hN K hK Z hG t ht] at hlt
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCm hp) hlt
  · exact Or.inr hG

/-- L4 (`smc_main`): the three claims of `MainConclusion` for every smooth core `K`. -/
theorem smc_main (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁)
    (hMR : smc_MainResult ζ β T pad C₀ c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N →
      ∀ K : Pos → Pos, smc_Core ζ β C₁ N K → General.MainConclusion K T C c f N := by
  obtain ⟨Cm, cm, hCm, hcm, hM⟩ := hMR
  obtain ⟨CG, cG, hCG, hcG, hG⟩ := smc_G_compl ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc
    ⟨Cm, cm, hCm, hcm, hM⟩
  obtain ⟨C, c, hCc, hcc, hFM⟩ := fin_main_general T pad C₀ c₀ C₁ (2 * (Cm + CG)) (min cm cG) 2 hT hpad hC
    (by linarith) (by positivity) (lt_min hcm hcG)
  refine ⟨C, c, hCc, hcc, fun f hf N hN K hK => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hKf : General.FlowKernel K := smc_flowKernel ζ hζ β C₁ N hN1 K hK
  have hbd := smc_bound ζ β hβ C₁ (by linarith) N hN1 K hK
  refine hFM f hf N hN K hKf hbd (fun _ => ?_)
  have hcov := smc_tail_cover ζ hζ β C₁ T pad C₀ c₀ Cm (2 * (Cm + CG)) f hf N hN1 K hK
    (by linarith) hp
  have hM' := (hM f hf N hN).2.1
  have hG' := hG f hf N hN K hK
  have hmeasK := measure_mono (μ := productLaw f 0 N) hcov
  refine le_trans hmeasK (le_trans (measure_union_le _ _) ?_)
  have hcm' : Real.exp (-cm * likelihoodScale N) ≤ Real.exp (-min cm cG * likelihoodScale N) := by
    apply Real.exp_le_exp.2
    have := min_le_left cm cG
    nlinarith
  have hcG' : Real.exp (-cG * likelihoodScale N) ≤ Real.exp (-min cm cG * likelihoodScale N) := by
    apply Real.exp_le_exp.2
    have := min_le_right cm cG
    nlinarith
  have hE : 0 ≤ Real.exp (-min cm cG * likelihoodScale N) := (Real.exp_pos _).le
  have hA : ENNReal.ofReal (Cm * Real.exp (-cm * likelihoodScale N)) ≤
      ENNReal.ofReal ((Cm + CG) * Real.exp (-min cm cG * likelihoodScale N)) := by
    apply ENNReal.ofReal_le_ofReal
    have h1 : Cm * Real.exp (-cm * likelihoodScale N) ≤ Cm * Real.exp (-min cm cG * likelihoodScale N) :=
      mul_le_mul_of_nonneg_left hcm' hCm.le
    nlinarith
  have hB : ENNReal.ofReal (CG * Real.exp (-cG * likelihoodScale N)) ≤
      ENNReal.ofReal ((Cm + CG) * Real.exp (-min cm cG * likelihoodScale N)) := by
    apply ENNReal.ofReal_le_ofReal
    have h1 : CG * Real.exp (-cG * likelihoodScale N) ≤ CG * Real.exp (-min cm cG * likelihoodScale N) :=
      mul_le_mul_of_nonneg_left hcG' hCG.le
    nlinarith
  calc productLaw f 0 N (likelihoodBad ζ β T Cm f) + productLaw f 0 N (smc_G (N := N) ζ β T K)ᶜ
      ≤ ENNReal.ofReal (Cm * Real.exp (-cm * likelihoodScale N)) +
        ENNReal.ofReal (CG * Real.exp (-cG * likelihoodScale N)) := add_le_add hM' hG'
    _ ≤ ENNReal.ofReal ((Cm + CG) * Real.exp (-min cm cG * likelihoodScale N)) +
        ENNReal.ofReal ((Cm + CG) * Real.exp (-min cm cG * likelihoodScale N)) := add_le_add hA hB
    _ = ENNReal.ofReal (2 * (Cm + CG) * Real.exp (-min cm cG * likelihoodScale N)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ _ := le_rfl

end ChaosF
