module

public import ChaosF.Final.Proofs.SmcFix

/-! # Part F, `smc_int` (L6c): the integrated gap bound for a core `K`, by the coupling with the core.

On the coupling set `smc_G` the time integrals of the `K`-gap and of the core gap agree (`smc_flow_eq`, `smc_pf_eq_newton`).
So the bad event for `K` is contained in `smc_G^c` union the bad event of the core (`flx_Int`), and both have probability
`<= C e^{-cp}` (`smc_G_compl`, and the core input `flx_Int`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology
open ChaosF.Proofs

/-- **smc_int** (L6c): the integrated particle gap of a core `K` exceeds `C N D` with probability `<= C e^{-cp}`. -/
theorem smc_int (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁)
    (hMR : smc_MainResult ζ β T pad C₀ c₀) (hIn : flx_Int ζ β T pad C₀ c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N →
      ∀ K : Pos → Pos, smc_Core ζ β C₁ N K →
      (productLaw f 0 N) {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
          ∫⁻ t in Icc 0 T, smc_gap K f t (General.flow K t Z)} ≤
        ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨CI, cI, hCI, hcI, hI⟩ := hIn
  obtain ⟨Cg, cg, hCg, hcg, hG⟩ := smc_G_compl ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hMR
  refine ⟨CI + Cg, min cI cg, add_pos hCI hCg, lt_min hcI hcg, fun f hf N hN K hK => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hpow : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hNn _
  have hsub : {Z : Config N | ENNReal.ofReal ((CI + Cg) * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
      ∫⁻ t in Icc 0 T, smc_gap K f t (General.flow K t Z)} ⊆
      (smc_G (N := N) ζ β T K)ᶜ ∪ {Z : Config N | ENNReal.ofReal (CI * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
        ∫⁻ t in Icc 0 T, flx_gap ζ β f t (particleFlow ζ β t Z)} := by
    intro Z hZ
    by_cases hG' : Z ∈ smc_G (N := N) ζ β T K
    · right
      have heq : ∫⁻ t in Icc 0 T, smc_gap K f t (General.flow K t Z) =
          ∫⁻ t in Icc 0 T, flx_gap ζ β f t (particleFlow ζ β t Z) := by
        refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
        rw [smc_flow_eq ζ hζ β C₁ T N hN1 K hK Z hG' t ht]
        unfold smc_gap flx_gap
        apply Finset.sum_congr rfl
        intro i _
        rw [smc_pf_eq_newton hK (particleFlow ζ β t Z) (fun i j hij => hG'.1.2 i j hij t ht) i]
      have hle : (CI * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) ≤ (CI + Cg) * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have h0 : 0 ≤ Cg * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
        have key : (CI + Cg) * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) =
            CI * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) + Cg * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
        linarith
      have hZ' : ENNReal.ofReal (CI * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
          ∫⁻ t in Icc 0 T, flx_gap ζ β f t (particleFlow ζ β t Z) := by
        rw [← heq]
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hZ
      exact hZ'
    · exact Or.inl hG'
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg hNn _
  have e1 : Real.exp (-cg * likelihoodScale N) ≤ Real.exp (-(min cI cg) * likelihoodScale N) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right (min_le_right cI cg) hp
    nlinarith
  have e2 : Real.exp (-cI * likelihoodScale N) ≤ Real.exp (-(min cI cg) * likelihoodScale N) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right (min_le_left cI cg) hp
    nlinarith
  have hm1 := hG f hf N hN K hK
  have hm2 := hI f hf N hN
  have h1 : Cg * Real.exp (-cg * likelihoodScale N) ≤ Cg * Real.exp (-(min cI cg) * likelihoodScale N) :=
    mul_le_mul_of_nonneg_left e1 hCg.le
  have h2 : CI * Real.exp (-cI * likelihoodScale N) ≤ CI * Real.exp (-(min cI cg) * likelihoodScale N) :=
    mul_le_mul_of_nonneg_left e2 hCI.le
  calc (productLaw f 0 N) {Z : Config N | ENNReal.ofReal ((CI + Cg) * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
          ∫⁻ t in Icc 0 T, smc_gap K f t (General.flow K t Z)}
      ≤ (productLaw f 0 N) ((smc_G (N := N) ζ β T K)ᶜ ∪ {Z : Config N |
          ENNReal.ofReal (CI * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
            ∫⁻ t in Icc 0 T, flx_gap ζ β f t (particleFlow ζ β t Z)}) := measure_mono hsub
    _ ≤ (productLaw f 0 N) (smc_G (N := N) ζ β T K)ᶜ + (productLaw f 0 N) {Z : Config N |
          ENNReal.ofReal (CI * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
            ∫⁻ t in Icc 0 T, flx_gap ζ β f t (particleFlow ζ β t Z)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cg * Real.exp (-cg * likelihoodScale N)) +
          ENNReal.ofReal (CI * Real.exp (-cI * likelihoodScale N)) := add_le_add hm1 hm2
    _ = ENNReal.ofReal (Cg * Real.exp (-cg * likelihoodScale N) + CI * Real.exp (-cI * likelihoodScale N)) :=
          (ENNReal.ofReal_add (mul_nonneg hCg.le (Real.exp_pos _).le)
            (mul_nonneg hCI.le (Real.exp_pos _).le)).symm
    _ ≤ ENNReal.ofReal ((CI + Cg) * Real.exp (-(min cI cg) * likelihoodScale N)) := by
          apply ENNReal.ofReal_le_ofReal
          calc Cg * Real.exp (-cg * likelihoodScale N) + CI * Real.exp (-cI * likelihoodScale N)
              ≤ Cg * Real.exp (-(min cI cg) * likelihoodScale N) +
                  CI * Real.exp (-(min cI cg) * likelihoodScale N) := add_le_add h1 h2
            _ = (CI + Cg) * Real.exp (-(min cI cg) * likelihoodScale N) := by ring

end ChaosF
