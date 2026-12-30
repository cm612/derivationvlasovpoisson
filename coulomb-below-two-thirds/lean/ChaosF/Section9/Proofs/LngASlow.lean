module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngCSlowDet
public import ChaosF.Section9.Proofs.LngASlowRare
public import ChaosF.Section9.Proofs.LngAVisitOne

/-! # The slow encounter graph after omissions (L10724–10812) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open MeasureTheory S9 Set Classical
open RepulsiveChaos (productLaw markLaw)

lemma lngA_reach_card {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin N)
    (d d' : DecidablePred (G.Reachable i)) :
    (@Finset.filter (Fin N) (G.Reachable i) d Finset.univ).card =
    (@Finset.filter (Fin N) (G.Reachable i) d' Finset.univ).card := by
  rw [Subsingleton.elim d d']

theorem lngA_slow (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∃ N₀ : ℕ, ∀ f, BaseData T pad Cf cf f →
      ∀ φ, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ (P : Pm) (D : Block N), 80 ≤ P.m₀ → P.κ ≤ 1/100000 →
              D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z → O ⊆ D.O →
    ∀ i, i ∉ D.O → ((Finset.univ.filter fun j =>
      (SimpleGraph.fromRel fun l l' => l ∉ D.O ∧ l' ∉ D.O ∧
        Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l l').Reachable i j).card : ℝ) ≤ P.m₀ := by
  by_cases hpad : 0 < pad
  case neg => exact ⟨1,one_pos,0,fun _ hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨Ca,hCa,N₁,h₁⟩ := lngA_slow_rare a (sp_meet_C Cf) ha (sp_meet_C_pos _) 80 (by norm_num)
  obtain ⟨N₂,h₂⟩ := lngA_one_threshold (Cf := Cf) hpad
  refine ⟨Ca,hCa,N₁+N₂,?_⟩
  intro f hf φ hφ N hN₀ hN t₀ ht
  have hN1 : 1 ≤ N := by omega
  have hsmall := (h₂ N (by omega) hN).1
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)
  let _ : IsProbabilityMeasure (markLaw f t₀) := hν
  have hm : MeasurableSet (lngA_slow_edge φ t₀ N) :=
    lngA_meet_measurable T pad f φ hφ hpad hf.T_pos t₀ ht N (by linarith) _ _
  obtain ⟨G,hG,hU⟩ := h₁ N (by omega) hN (markLaw f t₀) _ hm
    (lngA_slow_mass hf hφ hN1 (by linarith) ht)
  refine ⟨G,by rw [hprod N]; exact hG,?_⟩
  intro Z hZ
  obtain ⟨U,hUc,hu⟩ := hU Z hZ
  refine ⟨U,hUc,?_⟩
  intro P D hd hk hDφ hDt hDZ hUO
  have hh := lngC_slow_det (d := 80) hN1 P D hd hk U hUO (by rw [hDφ,hDt,hDZ]; exact hu)
  intro i hi
  exact le_trans (Nat.cast_le.mpr (lngA_reach_card _ i _ _).le) (hh i hi)

end ChaosF.Proofs
