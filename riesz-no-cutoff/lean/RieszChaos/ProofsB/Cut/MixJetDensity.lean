module

public import RieszChaos.ProofsB.Cut.MixFlat
public import RieszChaos.ProofsB.Cut.MixJetProfile

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter
open scoped ContDiff

/-- The same finite derivative jet has a density-weighted bound uniform in N
and a global relative bound with arbitrarily small power growth. -/
theorem cut_mix_density_jet (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (m : ℕ)
    {lam : ℝ} (hlam : 0 < lam) (hlam' : lam < 1/2) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ (m : ℕ∞ω) (D.F N t) ∧ (∀ z, 0 < D.F N t z) ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ z,
        ‖iteratedFDeriv ℝ i (D.F N t) z‖ ≤ A * D.F N t z ^ (1-lam) ∧
        ‖iteratedFDeriv ℝ i (D.F N t) z‖ ≤ (A*(N:ℝ)^(4*lam)) * D.F N t z := by
  let hf := cut_mix_flat D hm
  obtain ⟨G,hG,hF⟩ := cut_mix_canonical D hm
  apply cut_mix_density_jet_of_profile D hm m (zlgG D.hα hf G)
    (zlgG_pos D.hα hf hG) (fun _ ht => zlgG_contDiff D.hα hf hG ht) hF _ hlam hlam'
  exact fun n hn lam h₁ h₂ => zlg_deriv D.hα hf hG hn h₁ h₂

end RieszChaos.ProofsB
