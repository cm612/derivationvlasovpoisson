module

public import ChaosF.Setting.Law

/-! # Part F: the chaos corollary (L141-152) from the third claim of Theorem `I:result`

`main_chaos_of`: if `MainConclusion ζ β T C c f N` holds for all `N ≥ 2`, then `m = o(N^0.899685)` implies that the total variation
of the `m`-marginals tends to `0` uniformly on `[0,T]`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory InformationTheory Set Filter
open scoped ENNReal Topology

lemma cho_ratio {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    (m : ℝ) * likelihoodScale N / N = (m : ℝ) / (N : ℝ) ^ ((899685 : ℝ) / 1000000) := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : (N : ℝ) ^ ((899685 : ℝ) / 1000000) = N / likelihoodScale N := by
    have he : ((899685 : ℝ) / 1000000) = 1 - 100315 * eta := by unfold eta; norm_num
    rw [he, Real.rpow_sub h0, Real.rpow_one]
    rfl
  rw [h1, div_div_eq_mul_div]

theorem main_chaos_of (ζ : ℝ → ℝ) (β T C c : ℝ) (hC : 0 < C) (f : ℝ → Phase → ℝ)
    (h : ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N) (m : ℕ → ℕ)
    (hm₁ : ∀ N, 2 ≤ N → 1 ≤ m N) (hm : ∀ N, 2 ≤ N → m N ≤ N)
    (hlim : Tendsto (fun N : ℕ => (m N : ℝ) / (N : ℝ) ^ ((899685 : ℝ) / 1000000)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : 2 ≤ N, N₀ ≤ N → ∀ t ∈ Icc 0 T,
      tvDist (marginal (particleLaw (N := N) ζ β f t) (m N) (hm N hN)) (productLaw f t (m N)) / 2 ≤ ε := by
  intro ε hε
  have hpos : (0 : ℝ) < (ε / C) ^ 2 := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨N₀, fun N hN hNN t ht => ((h N hN).2.2.2 (m N) (hm₁ N hN) (hm N hN) t ht).trans ?_⟩
  rw [cho_ratio hN]
  have h1 : Real.sqrt ((m N : ℝ) / (N : ℝ) ^ ((899685 : ℝ) / 1000000)) ≤ ε / C :=
    Real.sqrt_le_iff.2 ⟨by positivity, (hN₀ N hNN).le⟩
  calc C * Real.sqrt _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left h1 hC.le
    _ = ε := by field_simp

end ChaosF.Proofs
