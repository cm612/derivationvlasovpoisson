module

public import ChaosF.Section9.Proofs.LngASlow
public import ChaosF.Section9.Proofs.LngAWitness
public import ChaosF.Section9.Proofs.LngCLaunchCentre
public import ChaosF.Section9.Proofs.LngATuple

/-! A common omission set for the slow components, source witnesses, and launch centres. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical S3 S9
open RepulsiveChaos (productLaw)

/-- Combine the three launch source tests at a common confidence and with a common omission set. -/
theorem lngA_sources (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (hd : 80 ≤ m₀) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100000 → ∃ N₀ : ℕ,
      ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → 4 ≤ P.mc → 17 ≤ P.C →
      ∀ f, ChaosData T pad Cf cf f → ∀ φ, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z → O ⊆ D.O → Closed D D.O →
              (∀ i, i ∉ D.O → (grp D i).card ≤ P.m₀) → SourceTests P D := by
  obtain ⟨Cs, hCs, Ns, hslow⟩ := lngA_slow T pad Cf cf (a + 1 + 1) (by linarith)
  obtain ⟨Nc, hcentre⟩ := lngC_launch_centre T pad Cf cf (a + 1 + 1) (by linarith) m
  let Ca := Cs + (2 * (a + 1 + 1) + 2) + 9 * (2 * (a + 1 + 2) + 2)
  refine ⟨Ca, by dsimp [Ca]; linarith, ?_⟩
  intro κ hk hk'
  obtain ⟨Nw, hwitness⟩ := lngA_witness T pad Cf cf (a + 1) (by linarith) m₀ m κ hk hk'
  refine ⟨Ns + Nc + Nw, ?_⟩
  intro P hPm₀ hPm hPκ hmc hPC f hf φ hφ N hn hN t₀ ht
  obtain ⟨Gs, hGs, hgoodS⟩ := hslow f hf φ hφ N (by omega) hN t₀ ht
  obtain ⟨Gc, hGc, hgoodC⟩ := hcentre f hf φ hφ N (by omega) hN t₀ ht
  obtain ⟨Gw, hGw, hgoodW⟩ := hwitness P hPm₀ hPm hPκ f hf φ hφ N (by omega) hN t₀ ht
  refine ⟨(Gs ∩ Gc) ∩ Gw, lngA_inter hN (lngA_inter hN hGs hGc) hGw, ?_⟩
  intro Z hZ
  obtain ⟨Os, hOs, hS⟩ := hgoodS Z hZ.1.1
  obtain ⟨Oc, hOc, hC⟩ := hgoodC Z hZ.1.2
  obtain ⟨Ow, hOw, hW⟩ := hgoodW Z hZ.2
  let O := Os ∪ Oc ∪ Ow
  have hsO : Os ⊆ O := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hcO : Oc ⊆ O := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hwO : Ow ⊆ O := fun _ h => Finset.mem_union_right _ h
  refine ⟨O, ?_, ?_⟩
  · calc
      (O.card : ℝ) ≤ ((Os ∪ Oc).card : ℝ) + Ow.card := by
        exact_mod_cast Finset.card_union_le (Os ∪ Oc) Ow
      _ ≤ ((Os.card : ℝ) + Oc.card) + Ow.card :=
        add_le_add (by exact_mod_cast Finset.card_union_le Os Oc) le_rfl
      _ ≤ (Cs * likelihoodScale N + (2 * (a + 1 + 1) + 2) * likelihoodScale N) +
          9 * ((2 * (a + 1 + 2) + 2) * likelihoodScale N) := add_le_add (add_le_add hOs hOc) hOw
      _ = _ := by dsimp [Ca]; ring
  intro D hDφ hDt hDZ hOD hclosed hgroups
  have hκ : P.κ ≤ 1 / 100000 := hPκ.trans_le hk'
  have hslowD := hS P D (by omega) hκ hDφ hDt hDZ (hsO.trans hOD)
  have hreach : ∀ i, i ∉ D.O →
      ((Finset.univ.filter fun j => (lngA_wgraph D P).Reachable i j).card : ℝ) ≤ P.m₀ := by
    intro i hi
    exact (Nat.cast_le.mpr (lngA_reach_card (lngA_wgraph D P) i _ _).le).trans (hslowD i hi)
  refine ⟨?_, ?_, hC P D hPm hκ hmc hPC hDφ hDt hDZ (hcO.trans hOD)⟩
  · intro i hi
    exact (Nat.cast_le.mpr (lngA_reach_card (lngA_wgraph D P) i _ _).le).trans (hslowD i hi)
  · intro z hz U hU
    refine le_trans ?_ (hW D hDφ hDt hDZ (hwO.trans hOD) hclosed hgroups hreach z hz U hU)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    simpa only [lngA_wpred] using hj

end ChaosF.Proofs
