module

public import ChaosF.Section9.Proofs.LngCPartNum

/-! # Reference accuracy up to one partner encounter -/

@[expose] public section

namespace ChaosF.Proofs
open S3 (Block sc ref)
open S9 Set

variable {N : ℕ}

def lngC_PartTrack (D : Block N) (i : Fin N) (u a : ℝ) : Prop :=
  ∀ v ∈ Icc 0 u, ‖(D.γ v i).2 - (D.bar v i).2‖ ≤ sc (-a+lngC_part_δ) N

def lngC_PartTouch (D : Block N) (a b x : ℝ) (i j : Fin N) (u : ℝ) : Prop :=
  u ∈ Icc 0 D.tf ∧ lngC_PartTrack D i u a ∧ lngC_PartTrack D j u b ∧
  D.r u i j ≤ sc xb N ∧ D.w u i j ≤ sc (-x+2*lngC_part_δ) N

structure lngC_PartFlow (D : Block N) : Prop where
  mark : ∀ i s a, s ∈ Icc 0 D.tf → lngC_part_δ ≤ a → lngC_PartTrack D i s a →
    ∀ t ∈ Icc 0 s, ∃ z : Phase, ‖z‖ ≤ (N:ℝ)^4 ∧ ∀ u ∈ Icc s D.tf,
      ref D.φ (D.t₀+t) (u-t) z = D.φ (D.t₀+u) (D.t₀+s) (D.γ s i)
  restart : ∀ i u a, u ∈ Icc 0 D.tf → lngC_PartTrack D i u a →
    ∀ s ∈ Icc 0 u, let z := D.φ (D.t₀+u) (D.t₀+s) (D.γ s i)
    ‖(D.γ u i).1-z.1‖ ≤ (u-s)*sc (-a+2*lngC_part_δ) N ∧
    ‖(D.γ u i).2-z.2‖ ≤ sc (-a+2*lngC_part_δ) N

theorem lngC_part_track_mono {D : Block N} {i : Fin N} {u a v : ℝ}
    (hu : lngC_PartTrack D i u a) (hv : v ≤ u) : lngC_PartTrack D i v a :=
  fun w hw => hu w ⟨hw.1,hw.2.trans hv⟩

end ChaosF.Proofs
