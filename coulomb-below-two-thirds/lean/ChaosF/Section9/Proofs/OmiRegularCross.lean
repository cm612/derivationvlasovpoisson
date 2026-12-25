module

public import ChaosF.Section9.Proofs.OmiRegularCount
public import ChaosF.Section3.Proofs.RegCrossField

/-! # Weighted crossing work for a regular label at the short scale -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set MeasureTheory Classical

lemma omi_regular_cross_hyp {N : ℕ} {D : Block N} {H : Entries N}
    {f : ℝ → Phase → ℝ} {C c : ℝ} {m : ℕ} (hr : H.RegularBounds D f C c m)
    {t : ℝ} (ht : t ≤ D.tf) : rb_Hyp D H t := by
  intro u hu j hj hs
  have hv := (hr.velocity' u ⟨hu.1, hu.2.trans ht⟩ j hj hs).2
  linarith only [hv, norm_nonneg ((D.γ u j).2 - (D.bar u j).2)]

theorem omi_regular_cross (T pad Cf cf : ℝ) (m₀ : ℕ) (CR : ℝ) (hCR : 0 < CR)
    (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f → D.tf < pad → D.m₀ = m₀ →
      RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      ∀ H : Entries N, H.IsHistory D → ∀ i : Fin N, i ∉ D.O →
      ∀ t₁ t₂ : ℝ, t₁ ∈ Icc 0 D.tf → t₂ ∈ Icc t₁ D.tf → t₂ ≤ H.entry D i → rb_Hyp D H t₂ →
      (∫ u in t₁..t₂, ∑ j ∈ H.partners D u i, D.F u i j * min 1 (D.r u i j + D.w u i j)) ≤
        C * logScale N ^ 4 * (charge N / D.ε) * (1 + (t₂ - t₁) / sc ehs N) := by
  obtain ⟨Cc, hCc, Nc, hcount⟩ := omi_regular_count T pad Cf cf m₀ CR hCR K hK
  obtain ⟨Nv, hvel⟩ := rs_speed_general T pad Cf cf
  obtain ⟨Np, hpair⟩ := rx_pair_threshold Cf
  let C : ℝ := 32 * Real.pi * 3 * (rxK + 2) * Cc
  have hC : 0 < C := by
    have hk : 0 < rxK + 2 := by linarith only [rxK_nonneg]
    dsimp only [C]
    positivity
  refine ⟨C, hC, Nc+Nv+Np+2, ?_⟩
  intro f hf N hn D hD hpad hm R H hh i hiO t₁ t₂ ht₁ ht₂ hi hrb
  have hN : 2 ≤ N := by omega
  have hp := hpair N (by omega)
  have hR : RefTests D.φ D.t₀ D.β D.k (D.γ 0) D.m₀ K CR D.O := by rw [hm]; exact R
  have hlow (j : Fin N) (hj : ∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) :
      sc eUm N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
    obtain ⟨u, hu, hpj⟩ := hj
    have hmem := (rx_mem_partners D H).1 hpj
    have hu' : u ∈ Icc 0 D.tf := ⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩
    have hj' := (rg_notmem_cur_iff D H j hu'.2).1 hmem.1
    exact hvel f hf N (by omega) D H hD hpad hh hu' i j (hu.2.trans hi) hj'.2.le hmem.2.2.2 hmem.2.1
  exact omi_regular_weight_short hf hN hp D H hh hD hpad hR ht₁.1 ht₂.1 ht₂.2 i hiO hi hlow Cc hCc
    (fun l U hU hU5 => hcount f hf N (by omega) D hD hpad hm R H hh t₂ hrb ht₂.2 i hiO hi l U hU hU5
      t₁ t₂ ht₁.1 ht₂.1 le_rfl)

end ChaosF.Proofs
