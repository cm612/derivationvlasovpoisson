module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngALaunchRare
public import ChaosF.Section9.Proofs.LngALaunchCover
public import ChaosF.Section9.Proofs.LngCLaunchCut

/-! # Long launch groups outside a small exceptional set (L10040–10056) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical S3 S9
open RepulsiveChaos (productLaw markLaw)

theorem lngA_launch_size (T pad Cf cf a : ℝ) (ha : 0 < a) (d : ℕ)
    (hd : 2 ≤ (d : ℝ) * (62*eta)) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∃ N₀ : ℕ, ∀ f, BaseData T pad Cf cf f →
      ∀ φ, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ D : Block N, D.γ 0 = Z → ∀ i, i ∉ O → (grp D i).card ≤ d := by
  obtain ⟨C,hC,hb⟩ := lngA_launch_box T pad Cf cf (2*(2*d))
  obtain ⟨B,hB,N₀,h₀⟩ := lngA_launch_rare a (C^d) ha (by positivity) d
  refine ⟨B * ((d : ℝ)+1), by positivity, N₀, ?_⟩
  intro f hf φ hφ N hN₀ hN t₀ ht
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)
  letI : IsProbabilityMeasure (markLaw f t₀) := hν
  have hmass := lngA_launch_mean hN C hC hd (markLaw f t₀) (hb f hf φ hφ N hN t₀ ht)
  obtain ⟨G,hG,hU⟩ := h₀ N hN₀ hN (markLaw f t₀) _ hmass
  refine ⟨G, by rw [hprod N]; exact hG, ?_⟩
  intro Z hZ
  obtain ⟨U,hUc,hu⟩ := hU Z hZ
  obtain ⟨O,hOc,hsize⟩ := lngC_launch_cut Z U (lngA_launch_cover Z U hu)
  refine ⟨O,?_,hsize⟩
  have h : (O.card : ℝ) ≤ U.card * ((d : ℝ)+1) := by exact_mod_cast hOc
  exact h.trans ((mul_le_mul_of_nonneg_right hUc (by positivity)).trans_eq (by ring))

end ChaosF.Proofs
