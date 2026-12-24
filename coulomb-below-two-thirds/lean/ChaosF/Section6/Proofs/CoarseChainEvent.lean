module
public import ChaosF.Section6.Proofs.CoarseChainTest
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

theorem coarse_chain_event {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N d : ℕ) (hN : 2 ≤ N) (a : ℝ) (ha : 0 < a) (f : Fin d → α → α → ℝ)
    (hf : ∀ j, Measurable (Function.uncurry (f j)))
    (B M : Fin d → ℝ) (hB : ∀ j, 0 ≤ B j) (hM : ∀ j, 0 ≤ M j)
    (hcap : ∀ j x y, 0 ≤ f j x y ∧ f j x y ≤ B j)
    (hmean : ∀ j x, ∫⁻ y, ENNReal.ofReal (f j x y) ∂μ ≤ ENNReal.ofReal (M j)) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
      ∀ Z ∈ G, ∀ K : Fin d → Fin N → Fin N → ℝ,
        (∀ j i k, 0 ≤ K j i k ∧ K j i k ≤ f j (Z i) (Z k)) →
        ∀ L : Fin d → ℝ, (∀ j, 0 ≤ L j) →
          (∀ j i, ∑ k, K j i k ≤ L j) → (∀ j k, ∑ i, K j i k ≤ L j) →
          (∑ t : Fin (d+1) → Fin N, coarseChainDistinct K t) ≤
            2*Real.exp 1*((N:ℝ)^(d+1)*∏ j, M j)+2*(a+1)*likelihoodScale N*(d+1)^2*∏ j, L j := by
  let p := likelihoodScale N
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hp : 1 ≤ p := Real.one_le_rpow hn1 (by norm_num [eta])
  let n := ⌈a*p⌉₊
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos ha (by linarith))).ne'
  have hn' : a*p ≤ (n:ℝ) := Nat.le_ceil _
  have hn'' : (n:ℝ) ≤ (a+1)*p := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ a*p by positivity)
    nlinarith
  obtain ⟨G,hG,hP,hG'⟩ := coarse_chain_test μ N d n hn f hf B M hB hM hcap hmean
  refine ⟨G,hG,hP.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))),?_⟩
  intro Z hZ K hK L hL hr hc
  refine (hG' Z hZ K hK L hL hr hc).trans ?_
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'' (show 0 ≤ (2:ℝ) by norm_num))
    (mul_nonneg (sq_nonneg ((d:ℝ)+1)) (show 0 ≤ ∏ j : Fin d, L j from Finset.prod_nonneg fun j _ => hL j))
  change _ ≤ 2*Real.exp 1*((N:ℝ)^(d+1)*∏ j, M j)+2*(a+1)*p*(d+1)^2*∏ j, L j
  nlinarith
end ChaosF.Proofs
