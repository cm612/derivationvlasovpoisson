module

public import RieszChaos.ProofsB.M3.StrongScore
public import RieszChaos.ProofsB.M3.ResidualData
public import RieszChaos.ProofsB.M3.Observed
public import RieszChaos.Setting.LinearisedNodes

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The midpoint construction for the score, retaining the explicit correction,
joint regularity and its representation by a function of the local history. -/
theorem mthree_mid_strong {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hf : StrongProfile α T f)
    (K : Set ℝ) (sc : ℝ → MidScales) (scData : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsVlasovFrame α T f Φ ∧ ∃ N₀ : ℕ,
      let P := fun z N => mthree_correction (N := N) N₀ scData.delta α T f Φ χ (sc z)
      mthree_result α T f K sc χ S P ∧
      (∀ z ∈ K, ∀ N, ContDiffOn ℝ 1 (Function.uncurry (P z N))
        (profileTimeInterval T ×ˢ (univ : Set (Config N)))) ∧
      ∀ z ∈ K, ∀ N, EqOn (mthree_observed (N := N) N₀ scData.delta α T χ (sc z) f)
        (P z N) (profileTimeInterval T) := by
  have hα : IsRieszExponent α := ⟨hα1, by linarith⟩
  obtain ⟨Φ, hΦ⟩ := exists_vlasovFrame hf.toBaseProfile hα
  have hM3 := mthree_residual_data scData hα hα2 hd hf hΦ hχ
  obtain ⟨N₀,hN,hres,hreg,_⟩ :=
    mthree_mid_strong_score scData hα hα2 hd hf hΦ hχ S hS hM3
  exact ⟨Φ,hΦ,N₀,hres,hreg,fun z hz N =>
    mthree_observed_eq hf.toBaseProfile hΦ (fun hn => hN N hn z hz)⟩

end RieszChaos.ProofsB
