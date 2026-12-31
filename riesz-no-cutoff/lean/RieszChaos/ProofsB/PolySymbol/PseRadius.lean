module

public import RieszChaos.ProofsB.Cut.SymbolRadius
public import RieszChaos.ProofsB.PolySymbol.PseDiagonal

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

/-- One choice of radius works for all jet orders, all shell exponents
and also the full singular kernel, under the changing law. -/
theorem pse_joint_radius (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ R : ℕ → ℝ, (∀ N, 1 ≤ R N) ∧
    (∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ (R N) a t) z‖ ≤ (N:ℝ)^ε) ∧
    (∀ A : ℝ, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      [IsProbabilityMeasure (vlasovMeasure (D.F N) t)] → ∀ q ∈ cut_coul_midpoint_window,
      let r := (expScalesCoulomb q).r N
      let b := mthree_truncated_symbol χ (R N) a
      let L := fun Z : Config N => pairKernelAverage (cut_mid_Q D.T (D.F N) a χ r t) Z -
        pairKernelAverage (cut_mid_Q D.T (D.F N) b χ r t) Z
      Integrable L (productLaw (D.F N) t N) ∧ configL1Norm (D.F N) t L ≤ (N:ℝ)^(-A)) ∧
    (∀ A : ℝ, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      let L := pse_full_error (N := N) (D.F N) a χ (R N) t
      Integrable L (productLaw (D.F N) t N) ∧ configL1Norm (D.F N) t L ≤ (N:ℝ)^(-A)) := by
  classical
  obtain ⟨k,hk,H⟩ := cut_symbol_diagonal (pse_joint_precision D hmix ha hχ)
  let P (N : ℕ) (r : ℝ) := cut_symbol_precision D.T (D.F N) a χ (k N) N r ∧
    ∀ t ∈ profileTimeInterval D.T,
      let L := pse_full_error (N := N) (D.F N) a χ r t
      Integrable L (productLaw (D.F N) t N) ∧ configL1Norm (D.F N) t L ≤ (N:ℝ)^(-(k N:ℝ))
  let R (N : ℕ) := if h : ∃ r, P N r then Classical.choose h else 1
  have hR (N : ℕ) (h : ∃ r, P N r) : P N (R N) := by
    rw [show R N = Classical.choose h from dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨R,fun N => ?_,?_,?_,?_⟩
  · by_cases h : ∃ r, P N r
    · exact (hR N h).1.1
    · simp [R,h]
  · intro n ε hε
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
    filter_upwards [H,hk.eventually (eventually_ge_atTop n),
      ht.eventually (gt_mem_nhds hε),eventually_ge_atTop (1:ℕ)] with N hn hn' he hN
    intro t htime z j hj
    exact ((hR N hn).1.2.1 t htime z j (hj.trans hn')).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (le_of_lt he))
  · intro A
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
    filter_upwards [H,ht.eventually (eventually_ge_atTop A),eventually_ge_atTop (1:ℕ)]
      with N hn hA hN
    intro t htime hprob q hq r b L
    obtain ⟨hi,hb⟩ := (hR N hn).1.2.2 t htime q hq
    exact ⟨hi,hb.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
      (neg_le_neg hA))⟩

  · intro A
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
    filter_upwards [H,ht.eventually (eventually_ge_atTop A),eventually_ge_atTop (1:ℕ)]
      with N hn hA hN
    intro t htime L
    obtain ⟨hi,hb⟩ := (hR N hn).2 t htime
    exact ⟨hi,hb.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
      (neg_le_neg hA))⟩

theorem pse_symbol_radius (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ R : ℕ → ℝ, (∀ N, 1 ≤ R N) ∧
    (∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ (R N) a t) z‖ ≤ (N:ℝ)^ε) ∧
    (∀ A : ℝ, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      [IsProbabilityMeasure (vlasovMeasure (D.F N) t)] → ∀ q ∈ cut_coul_midpoint_window,
      let r := (expScalesCoulomb q).r N
      let b := mthree_truncated_symbol χ (R N) a
      let L := fun Z : Config N => pairKernelAverage (cut_mid_Q D.T (D.F N) a χ r t) Z -
        pairKernelAverage (cut_mid_Q D.T (D.F N) b χ r t) Z
      Integrable L (productLaw (D.F N) t N) ∧ configL1Norm (D.F N) t L ≤ (N:ℝ)^(-A)) := by
  obtain ⟨R,hR,hjets,hshell,_⟩ := pse_joint_radius D hmix ha hχ
  exact ⟨R,hR,hjets,hshell⟩

#print axioms pse_joint_radius
#print axioms pse_symbol_radius

end RieszChaos.ProofsB
