module

public import ChaosF.Section9.Proofs.LngAColourTest
public import ChaosF.Section9.Proofs.LngCStrongMass
public import ChaosF.Section9.Proofs.LngATuple

/-! # Uniform tube counts for both long-interval encounter classes -/

@[expose] public section

namespace ChaosF.Proofs

open Set S3 S9
open RepulsiveChaos (productLaw)

lemma lngA_colour_both (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ f, ChaosData T pad Cf cf f →
      ∀ φ, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ (20*a+60)*likelihoodScale N ∧
          ∀ (P : Pm) (D : Block N), P.m = m → 4 ≤ P.mc → C₀ ≤ P.C →
            D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z → O ⊆ D.O → Closed D D.O →
            (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) →
            TubeCounts P φ t₀ Z D.O (Sec D) (sc xrho N) ∧
              TubeCounts P φ t₀ Z D.O (Strong D) (sc (xrho + (xD - xf)) N) := by
  have hs : ∀ φ N t₀ z y, (z,y) ∈ lngA_M φ N t₀ → (y,z) ∈ lngA_M φ N t₀ := by
    intro φ N t₀ z y ⟨u, hu, hx, hv⟩
    exact ⟨u, hu, by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
  have hm : ∀ φ N t₀ z y, (z,y) ∈ lngC_SM φ N t₀ → (y,z) ∈ lngC_SM φ N t₀ := by
    intro φ N t₀ z y ⟨u, hu, hx, hv⟩
    exact ⟨u, hu, by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
  obtain ⟨Cs, hCs, Ns, hsec⟩ := lngA_colour_test T pad Cf cf (a+1) (by linarith) m₀ m
    xrho lngA_M hs (lngA_secondary_mass T pad Cf cf m₀)
  obtain ⟨Cm, hCm, Nm, hstrong⟩ := lngA_colour_test T pad Cf cf (a+1) (by linarith) m₀ m
    (xrho + (xD - xf)) lngC_SM hm (lngC_strong_mass T pad Cf cf m₀)
  refine ⟨max Cs Cm, hCs.trans_le (le_max_left _ _), max Ns Nm, ?_⟩
  intro f hf φ hφ N hN₀ hN t₀ ht
  obtain ⟨Gs, hGs, hs⟩ := hsec f hf φ hφ N ((le_max_left _ _).trans hN₀) hN t₀ ht
  obtain ⟨Gm, hGm, hm⟩ := hstrong f hf φ hφ N ((le_max_right _ _).trans hN₀) hN t₀ ht
  refine ⟨Gs ∩ Gm, lngA_inter hN hGs hGm, ?_⟩
  intro Z hZ
  obtain ⟨Os, hOs, hQs⟩ := hs Z hZ.1
  obtain ⟨Om, hOm, hQm⟩ := hm Z hZ.2
  refine ⟨Os ∪ Om, ?_, ?_⟩
  · calc
      ((Os ∪ Om).card : ℝ) ≤ (Os.card : ℝ) + Om.card := by
        exact_mod_cast Finset.card_union_le Os Om
      _ ≤ _ := by convert add_le_add hOs hOm using 1; ring
  intro P D hPm hmc hC hφD htD hZD hO hclosed hsize
  refine ⟨hQs P D hPm hmc ((le_max_left _ _).trans hC) hφD htD hZD
      (Finset.subset_union_left.trans hO) hclosed hsize (Sec D) ?_,
    hQm P D hPm hmc ((le_max_right _ _).trans hC) hφD htD hZD
      (Finset.subset_union_right.trans hO) hclosed hsize (Strong D) ?_⟩
  · rintro i ⟨j, hj, k, hk, hjk, hmeet⟩
    refine ⟨j, hj, k, hk, hjk, ?_⟩
    simpa only [Meets, Block.bar, lngA_M, hφD, htD, hZD, mem_ofPred_eq] using hmeet
  · rintro i ⟨_, j, hj, k, hk, hjk, hmeet⟩
    refine ⟨j, hj, k, hk, hjk, ?_⟩
    simpa only [Meets, Block.bar, lngC_SM, hφD, htD, hZD, mem_ofPred_eq] using hmeet

end ChaosF.Proofs
