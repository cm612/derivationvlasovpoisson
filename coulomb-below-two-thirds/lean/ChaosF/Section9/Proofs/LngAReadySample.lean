module

public import ChaosF.Section9.Proofs.LngAReadyLists
public import ChaosF.Section9.Proofs.LngALaunchTests

/-! # Common parameters and good samples for long-interval readiness -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set
open RepulsiveChaos (productLaw)

theorem lngA_ready_sample (T pad Cf cf a : ℝ) (ha : 0 < a) (m₁ : ℕ)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀) (𝒵₀ : Finset ℝ) (h𝒵 : ∀ x ∈ 𝒵₀, 0 < x)
    (mc_min : ℕ) (Cmin : ℝ) :
    ∃ P : Pm, P.Big m₁ κ₀ 𝒵₀ ∧ mc_min ≤ P.mc ∧ Cmin ≤ P.C ∧ P.CR ≤ P.C ∧
      ∃ N₀ : ℕ, ∀ f, ChaosData T pad Cf cf f → ∀ φ, ReferenceFlow T pad f φ →
      ∀ β, BetaRange β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N),
          (O.card : ℝ) ≤ P.γ / 4 * (P.CR * likelihoodScale N) ∧
          ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.β = β →
            D.k = P.CR * likelihoodScale N → D.γ 0 = Z → D.O = O →
            Closed D O ∧ LaunchTests P D ∧ SourceTests P D ∧ ListTests P D := by
  obtain ⟨m₀, A, _, hlaunch⟩ := lngA_launch_up T pad Cf cf (a+1) (by linarith) m₁
  let κ := min κ₀ (1 / 100000)
  have hκ : 0 < κ := lt_min hκ₀ (by norm_num)
  have hκ' : κ ≤ 1 / 100000 := min_le_right _ _
  obtain ⟨γ, hγ, hγ₄, hlists⟩ := lngA_ready_lists T pad Cf cf (a+1) (by linarith) m₀ m₁ κ hκ
  let CR := max 1 (4 * A / γ)
  have hCR : 1 ≤ CR := le_max_left _ _
  have hbudget : A ≤ γ / 4 * CR := by
    have hh : 4 * A ≤ CR * γ := (div_le_iff₀ hγ).mp (le_max_right _ _)
    linarith [mul_comm CR γ]
  obtain ⟨mc, Claunch, _, Nlaunch, hl⟩ := hlaunch κ CR hκ hκ' hCR
  obtain ⟨Clist, _, Nlist, hs⟩ := hlists CR hCR
  let C := max CR (max Cmin (max Clist Claunch))
  have hCRC : CR ≤ C := le_max_left _ _
  have hCrest : max Cmin (max Clist Claunch) ≤ C := le_max_right _ _
  have hCmin : Cmin ≤ C := (le_max_left _ _).trans hCrest
  have hCtests : max Clist Claunch ≤ C := (le_max_right _ _).trans hCrest
  let P : Pm := ⟨m₀, m₁, max mc_min mc, κ, C, CR, γ, 𝒵₀⟩
  have hbig : P.Big m₁ κ₀ 𝒵₀ :=
    ⟨le_rfl, ⟨hκ, min_le_left _ _⟩, ⟨le_rfl, h𝒵⟩, ⟨zero_lt_one.trans_le (hCR.trans hCRC), hCR, hγ, hγ₄⟩⟩
  refine ⟨P, hbig, le_max_left _ _, hCmin, hCRC, max Nlaunch Nlist, ?_⟩
  intro f hf φ hφ β hβ N hN₀ hN t₀ ht
  let k := CR * likelihoodScale N
  have hscale : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hkl : likelihoodScale N ≤ k := le_mul_of_one_le_left hscale hCR
  obtain ⟨G₁, hG₁, h₁⟩ := hl P rfl rfl rfl (le_max_right _ _) ((le_max_right _ _).trans hCtests)
    f hf φ hφ β hβ N ((le_max_left _ _).trans hN₀) hN t₀ ht k hkl le_rfl
  obtain ⟨G₂, hG₂, h₂⟩ := hs P rfl rfl rfl rfl ((le_max_left _ _).trans hCtests)
    f hf φ hφ N ((le_max_right _ _).trans hN₀) hN t₀ ht k hkl le_rfl
  refine ⟨G₁ ∩ G₂, lngA_inter hN hG₁ hG₂, ?_⟩
  intro Z hZ
  obtain ⟨O, hO, htests⟩ := h₁ Z hZ.1
  refine ⟨O, ?_, ?_⟩
  · rw [← mul_assoc]
    exact hO.trans (mul_le_mul_of_nonneg_right hbudget hscale)
  intro D hDφ hDt hDβ hDk hDZ hDO
  obtain ⟨hclosed, hlaunchsource⟩ := htests D hDφ hDt hDβ hDk hDZ
  have hclosed' : Closed D D.O := by rwa [hDO]
  obtain ⟨hlaunch, hsource⟩ := hlaunchsource (by rw [hDO]) hclosed'
  exact ⟨hclosed, hlaunch, hsource, h₂ Z hZ.2 D hDφ hDt hDk hDZ hlaunch.size⟩

end ChaosF.Proofs
