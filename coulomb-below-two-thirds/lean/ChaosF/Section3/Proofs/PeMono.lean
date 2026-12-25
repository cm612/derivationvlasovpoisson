module

public import ChaosF.Section3.Proofs.ConcMono

/-! # Part F, Section 3: monotonicity of the sampling tests for `push_entries` (prefix `pe_`)

The monotonicity of `SampleTests` in `(m, K, c₁, Λ, 𝒦, 𝒵)` is proved in `ConcMono.lean` (`cc_SampleTests_mono`):
a family of tests at the parameters `(m', K', c₁', Λ', 𝒦', 𝒵')` gives the tests at `(m, K, c₁, Λ, 𝒦, 𝒵)`
whenever `m ≤ m'`, `K ≤ K'`, `c₁' ≤ c₁`, `Λ ≤ Λ'`, `𝒦 ⊆ 𝒦'`, `𝒵 ⊆ 𝒵'`.  This file records the
versions used when the tests of `push_entries` are combined with those of `reach_bound` and of
`displaced_recipients`, and the list estimate `ListOK` with a larger exponent `c₁` (the premise
`sc (2 eH) N * N^c₁ ≤ D'` is harder for a larger `c₁`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Monotonicity of the tests in all their parameters (`cc_SampleTests_mono`). -/
theorem pe_sampleTests_mono (D : Block N) (hN : 1 ≤ N) (hk : 0 ≤ D.k) {m m' m₀ : ℕ} {K K' c₁ c₁' Λ Λ' C γ : ℝ}
    {𝒦 𝒦' 𝒵 𝒵' : Finset ℝ} (hm : m ≤ m') (hK : K ≤ K') (hc : c₁' ≤ c₁) (hΛ : Λ ≤ Λ')
    (h𝒦 : ∀ x ∈ 𝒦, x ∈ 𝒦') (h𝒵 : ∀ x ∈ 𝒵, x ∈ 𝒵')
    (h : Entries.SampleTests D m' m₀ K' c₁' Λ' C γ 𝒦' 𝒵') : Entries.SampleTests D m m₀ K c₁ Λ C γ 𝒦 𝒵 :=
  cc_SampleTests_mono D hN hk hm hK hc hΛ h𝒦 h𝒵 h

/-- The list estimate with a larger exponent `c₁` (and the same `K`, `m`) from one with a smaller exponent. -/
theorem pe_listOK_of_sampleTests (D : Block N) (hN : 1 ≤ N) {m m₀ : ℕ} {K c₁ c₁' Λ C γ κ : ℝ}
    {𝒦 𝒵 : Finset ℝ} (h : Entries.SampleTests D m m₀ K c₁ Λ C γ 𝒦 𝒵) (hκ : κ ∈ 𝒦) (hc : c₁ ≤ c₁') :
    ListOK D.φ D.t₀ (D.γ 0) D.O m m₀ K κ c₁' C :=
  cc_ListOK_mono D.φ D.t₀ (D.γ 0) D.O hN (le_refl m) (le_refl K) hc (h.lists κ hκ)

/-- The list estimate with a smaller width `K` (the tests of width `K'` give those of width `K ≤ K'`). -/
theorem pe_listOK_of_width (D : Block N) (hN : 1 ≤ N) {m m₀ : ℕ} {K K' c₁ Λ C γ κ : ℝ}
    {𝒦 𝒵 : Finset ℝ} (h : Entries.SampleTests D m m₀ K' c₁ Λ C γ 𝒦 𝒵) (hκ : κ ∈ 𝒦) (hK : K ≤ K') :
    ListOK D.φ D.t₀ (D.γ 0) D.O m m₀ K κ c₁ C :=
  cc_ListOK_mono D.φ D.t₀ (D.γ 0) D.O hN (le_refl m) hK (le_refl c₁) (h.lists κ hκ)

end ChaosF.Proofs
