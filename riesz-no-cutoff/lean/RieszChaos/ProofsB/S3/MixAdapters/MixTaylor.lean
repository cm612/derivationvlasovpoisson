module

public import RieszChaos.ProofsB.S3.MixGoodLawDefs
public import RieszChaos.ProofsB.ShellVisits

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Short-time Taylor estimate of the characteristic flow of a flat profile
(the flat-profile analogue of `trajectory_position_taylor`). -/
lemma flat_trajectory_position_taylor {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ := by
  obtain ⟨L, hL0, hL⟩ := flat_field_lipschitz_profile hα hflat
  refine ⟨L, hL0, fun r hr r' hr' hLr x v₁ v₂ => ?_⟩
  rcases le_total r r' with hrr | hrr
  · have habs : |r' - r| = r' - r := abs_of_nonneg (sub_nonneg.mpr hrr)
    have h := RieszChaos.ProofsB.trajectory_position_taylor_forward_aux hframe L hL0 hL
      hr hr' hrr x v₁ v₂ (by simpa [habs] using hLr)
    simpa [habs] using h
  · have habs : |r' - r| = r - r' := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrr)]; ring
    have h := RieszChaos.ProofsB.trajectory_position_taylor_backward_aux hframe L hL0 hL
      hr hr' hrr x v₁ v₂ (by simpa [habs] using hLr)
    simpa [habs] using h

end RieszChaos.ProofsB.MixAdapters
