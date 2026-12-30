module

public import ChaosF.Section9.Proofs.LngBLongPot

/-! # Long fixed-set score for the velocity field of the environment

The velocity field `E.s` has the potential `E.h` (`Env.Good.pot`), so this is `lngB_long_score_pot`. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngB_long_score (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (Ce : ℝ) (hCe : 0 < Ce) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = E.ζ → D.β = E.β → D.φ = E.φ → Ready P D T pad Cf cf E.f → ∀ H : Entries N, IsHistory D H → ((before D H H.len).card : ℝ) ≤ D.k →
        extB D H D.tf + extU D H H.len D.tf ≤ Ce * (D.k * sc xT N) → |setWork E D (before D H H.len)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sc xT N) := by
  by_cases hpad : 0 < pad
  · obtain ⟨m,κ,hκ,h⟩ := lngB_long_score_pot ζ hζ T pad Cf cf hpad Ce hCe
    refine ⟨m,κ,hκ,fun P hP => ?_⟩
    obtain ⟨c,hc,N₀,H⟩ := h P hP
    exact ⟨c,hc,N₀,fun E hE hz hT => H E hE hz hT E.h hE.pot⟩
  · exact ⟨0,1,one_pos,fun P _ => ⟨1,one_pos,0,fun E hE => absurd hE.data.pad_pos hpad⟩⟩

end ChaosF.Proofs
