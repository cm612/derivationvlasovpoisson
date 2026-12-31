module

public import RieszChaos.ProofsB.Cut.MixJetDensity
public import RieszChaos.ProofsB.Cut.MixJetGrowth

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set
open scoped ContDiff

theorem cut_mix_log_jet_growth (D : CutTrial)
    (hM : CutMixture D.α D.T D.g D.flow.Φ D.F) (m : ℕ) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ (m : ℕ∞ω) (Real.log ∘ D.F N t) ∧
      (∀ z, 0 < D.F N t z) ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ z,
        ‖iteratedFDeriv ℝ i (Real.log ∘ D.F N t) z‖ ≤ C*(N:ℝ)^ε := by
  apply cut_mix_log_growth_from_density D m hm _ hε
  intro β hβ
  let lam := min (β/4) (1/4)
  have hlam : 0 < lam := lt_min (by positivity) (by norm_num)
  have hlam' : lam < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have he : 4*lam ≤ β := by linarith [min_le_left (β/4) (1/4:ℝ)]
  obtain ⟨A,hA,H⟩ := cut_mix_density_jet D hM m hlam hlam'
  refine ⟨A,hA,?_⟩
  intro N hN t ht
  obtain ⟨hf,hpos,hJ⟩ := H N hN t ht
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := Real.rpow_le_rpow_of_exponent_le hn he
  exact ⟨hf,hpos,fun i hi him z => (hJ i hi him z).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by linarith)) (hpos z).le)⟩

theorem cut_mix_small_translation (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖w‖ ≤ R*(N:ℝ)^(-δ) → D.F N t (z+w) ≤ 2*D.F N t z := by
  apply cut_mix_small_translation_from_growth D _ hδ hR
  intro ε hε
  obtain ⟨A,hA,H⟩ := cut_mix_log_jet_growth D hm 1 le_rfl hε
  exact ⟨A,hA,fun N hN t ht =>
    let ⟨hd,hpos,hJ⟩ := H N hN t ht
    ⟨hd.differentiable (by simp),hpos,hJ 1 le_rfl le_rfl⟩⟩

end RieszChaos.ProofsB
