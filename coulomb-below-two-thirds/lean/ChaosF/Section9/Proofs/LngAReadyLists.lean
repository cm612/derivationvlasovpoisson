module

public import ChaosF.Section9.Proofs.LngAVisits
public import ChaosF.Section9.Proofs.LngAPairs
public import ChaosF.Section9.Proofs.LngAForest
public import ChaosF.Section9.Proofs.LngATuple

/-! # Simultaneous list tests for long-interval readiness -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set
open RepulsiveChaos (productLaw)

lemma lngA_ready_lists (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ)
    (hk : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 4 ∧ ∀ CR : ℝ, 1 ≤ CR →
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm,
        P.m₀ = m₀ → P.m = m → P.κ = κ → P.γ = γ → C₁ ≤ P.C →
        ∀ f, ChaosData T pad Cf cf f → ∀ φ, ReferenceFlow T pad f φ →
        ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
        ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.k = k → D.γ 0 = Z →
            (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → ListTests P D := by
  obtain ⟨γ₀, hγ₀, hforest⟩ := lngA_list_forest T pad Cf cf (a+1) (by linarith) m₀ m κ hk
  obtain ⟨Cv, hCv, Nv, hvisits⟩ := lngA_list_visits T pad Cf cf (a+1+1) (by linarith) m₀ m κ hk
  obtain ⟨Cp, _, Np, hpairs⟩ := lngA_list_pairs T pad Cf cf (a+1+1) (by linarith) m₀ m κ hk
  refine ⟨min 4 γ₀, lt_min (by norm_num) hγ₀, min_le_left _ _, ?_⟩
  intro CR hCR
  obtain ⟨Nf, hf⟩ := hforest CR hCR
  refine ⟨max Cv Cp, hCv.trans_le (le_max_left _ _), Nv + Np + Nf, ?_⟩
  intro P hm₀ hm hκ hγ hC f hfdata φ hφ N hN₀ hN t₀ ht k hkl hku
  obtain ⟨Gv, hGv, hv⟩ := hvisits P hm₀ hm hκ ((le_max_left _ _).trans hC)
    f hfdata φ hφ N (by omega) hN t₀ ht
  obtain ⟨Gp, hGp, hp⟩ := hpairs P hm₀ hm hκ ((le_max_right _ _).trans hC)
    f hfdata φ hφ N (by omega) hN t₀ ht
  let Pf : Pm := {P with γ := γ₀}
  obtain ⟨Gf, hGf, hf'⟩ := hf Pf hm₀ hm hκ rfl f hfdata φ hφ N (by omega) hN t₀ ht k hkl hku
  refine ⟨(Gv ∩ Gp) ∩ Gf, lngA_inter hN (lngA_inter hN hGv hGp) hGf, ?_⟩
  intro Z hZ D hDφ hDt hDk hDZ hsize
  obtain ⟨hone, htwo, hvel⟩ := hv Z hZ.1.1 D hDφ hDt hDZ hsize
  obtain ⟨hpartner, hsource, hcentre⟩ := hp Z hZ.1.2 D hDφ hDt hDZ hsize
  refine ⟨hone, htwo, hvel, hpartner, hsource, hcentre, ?_⟩
  intro lists hl A R Aux n W hbuilt hAl hAu
  have hl' : ForestLists Pf D lists := by
    refine ⟨?_, hl.card, hl.mean⟩
    intro e he
    obtain ⟨hok, hlow, hu⟩ := hl.ok e he
    exact ⟨⟨hok.path, hok.slab, hok.mesh, hok.poly⟩, hlow, hu⟩
  have hb' : IsBuilt Pf D lists A R Aux W :=
    ⟨hbuilt.union, hbuilt.disjoint, hbuilt.tree, hbuilt.aux, hbuilt.parent⟩
  have hk₀ : 0 ≤ D.k := by
    rw [hDk]
    exact (by unfold likelihoodScale; positivity : 0 ≤ likelihoodScale N).trans hkl
  have hγle : P.γ ≤ Pf.γ := by rw [hγ]; exact min_le_right _ _
  exact (mul_le_mul_of_nonneg_right hγle hk₀).trans_lt
    (hf' Z hZ.2 D hDφ hDt hDk hDZ lists hl' A R Aux n W hb' hAl hAu)

end ChaosF.Proofs
