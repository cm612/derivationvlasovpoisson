module

public import RieszChaos.ProofsB.Cut.SymbolDiagonal

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory

/-- One radius sequence suffices for every small-power loss, every finite
derivative order, and every polynomial error target. -/
theorem cut_symbol_radius {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ R : ℕ → ℝ, (∀ N, 1 ≤ R N) ∧
    (∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ (R N) a t) z‖ ≤ (N:ℝ)^ε) ∧
    (∀ A : ℝ, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval T,
      [IsProbabilityMeasure (vlasovMeasure f t)] → ∀ q ∈ cut_coul_midpoint_window,
      let r := (expScalesCoulomb q).r N
      let b := mthree_truncated_symbol χ (R N) a
      let L := fun Z : Config N => pairKernelAverage (cut_mid_Q T f a χ r t) Z -
        pairKernelAverage (cut_mid_Q T f b χ r t) Z
      Integrable L (productLaw f t N) ∧ configL1Norm f t L ≤ (N:ℝ)^(-A)) := by
  classical
  obtain ⟨k,hk,H⟩ := cut_symbol_diagonal (cut_symbol_precision_eventually hf ha hχ)
  let P (N : ℕ) := cut_symbol_precision T f a χ (k N) N
  let R (N : ℕ) := if h : ∃ r, P N r then Classical.choose h else 1
  have hR (N : ℕ) (h : ∃ r, P N r) : P N (R N) := by
    rw [show R N = Classical.choose h from dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨R,fun N => ?_,?_,?_⟩
  · by_cases h : ∃ r, P N r
    · exact (hR N h).1
    · simp [R,h]
  · intro n ε hε
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
    filter_upwards [H,hk.eventually (eventually_ge_atTop n),
      ht.eventually (gt_mem_nhds hε),eventually_ge_atTop (1:ℕ)] with N hn hn' he hN
    intro t htime z j hj
    exact ((hR N hn).2.1 t htime z j (hj.trans hn')).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (le_of_lt he))
  · intro A
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
    filter_upwards [H,ht.eventually (eventually_ge_atTop A),eventually_ge_atTop (1:ℕ)]
      with N hn hA hN
    intro t htime hprob q hq r b L
    obtain ⟨hi,hb⟩ := (hR N hn).2.2 t htime q hq
    exact ⟨hi,hb.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
      (neg_le_neg hA))⟩

end RieszChaos.ProofsB
