module

public import ChaosF.Section9.Proofs.LngCPartImpulse
public import ChaosF.Section9.Proofs.LngBRegular
public import ChaosF.Section9.Proofs.LngAPartMotion

/-! Tracking and velocity controls for the partner impulse argument. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

structure lngC_PartRegular {N : ℕ} (D : Block N) (H : Entries N) : Prop where
  motion : lngC_PartMotion D H
  speed : ∀ u∈Icc 0 D.tf, ∀ i j, i∉D.O → j∉D.O →
    u ≤ entry D H i → u ≤ entry D H j → D.w u i j ≤ sc lngC_part_δ N
  level : ∀ u∈Icc 0 D.tf, ∀ i, u ≤ entry D H i → ¬Sec D i → ∀ x ∈ Icc xe xD,
    u ≤ att D H (sc x N) i → ∀ a : ℝ, a ≤ -x → lngC_PartTrack D i u a
  full : ∀ u∈Icc 0 D.tf, ∀ i, u ≤ entry D H i →
    lngC_PartTrack D i u (if Sec D i then -xf else -xD)
  mild : ∀ u∈Icc 0 D.tf, ∀ i, u ≤ entry D H i → Sec D i → ¬ Strong D i →
    lngC_PartTrack D i u (-xDm)

theorem lngC_part_regular (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0<κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ →
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
        ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
          ∀ H : Entries N, IsHistory D H → lngC_PartRegular D H := by
  obtain ⟨m₁, κ₀, hκ₀, hregular⟩ := lngB_regular (lngB_strong sv_projected_virial) ζ hζ T pad Cf cf
  refine ⟨m₁, κ₀, hκ₀, ?_⟩
  intro P hP
  by_cases hp : 0 < pad
  · obtain ⟨C, _, N₁, h₁⟩ := hregular P hP
    obtain ⟨N₂, h₂⟩ := lp_absorb (max C 2) lngC_part_δ lngC_part_δ_pos
    obtain ⟨N₃, h₃⟩ := lngA_part_motion P pad Cf hp
    refine ⟨max N₁ (max N₂ N₃), ?_⟩
    intro f N hN₀ hN D hD hR H hH
    have hreg := h₁ f N (by omega) hN D hD hR H hH
    have hC : max C 2 ≤ sc lngC_part_δ N := h₂ N (by omega)
    have hg (u : ℝ) (hu : u ∈ Icc 0 D.tf) (i : Fin N) (he : u ≤ entry D H i) :
        ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ guard D i := (hreg u hu i he).1
    obtain ⟨hm, hv⟩ := h₃ N (by omega) hN D hR H hg
    have hsub {u w : ℝ} (hu : u ∈ Icc 0 D.tf) (hw : w ∈ Icc 0 u) : w ∈ Icc 0 D.tf :=
      ⟨hw.1, hw.2.trans hu.2⟩
    have habs {c x : ℝ} (hc : c ≤ max C 2) : c * sc x N ≤ sc (x+lngC_part_δ) N := by
      refine (mul_le_mul_of_nonneg_right (hc.trans hC) (dps_sc_pos hN _).le).trans_eq ?_
      rw [lngC_part_mul hN, add_comm]
    refine ⟨hm, hv, ?_, ?_, ?_⟩
    · intro u hu i he hsec x hx hat a ha w hw
      have h := (hreg w (hsub hu hw) i (hw.2.trans he)).2.2.2 hsec x hx (hw.2.trans hat)
      exact (h.1.trans (habs (le_max_left _ _))).trans
        (dps_sc_mono (by omega) (by linarith))
    · intro u hu i he w hw
      have h := hg w (hsub hu hw) i (hw.2.trans he)
      by_cases hsec : Sec D i
      · rw [S9.guard, if_pos hsec] at h
        rw [if_pos hsec]
        exact h.trans (dps_sc_mono (by omega) (by linarith [lngC_part_δ_pos]))
      · rw [S9.guard, if_neg hsec] at h
        rw [if_neg hsec]
        exact h.trans ((habs (le_max_right _ _)).trans (by rw [neg_neg]))
    · intro u hu i he hsec hstrong w hw
      have h := ((hreg w (hsub hu hw) i (hw.2.trans he)).2.2.1 hsec hstrong).1
      exact h.trans (dps_sc_mono (by omega) (by linarith [lngC_part_δ_pos]))
  · refine ⟨0, ?_⟩
    intro f N _ _ D _ hR
    exact (hp hR.data.pad_pos).elim

end ChaosF.Proofs
