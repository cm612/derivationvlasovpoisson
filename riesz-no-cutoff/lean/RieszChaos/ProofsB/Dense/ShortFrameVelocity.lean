module

public import RieszChaos.ProofsB.SoftVlasovFrameCore

/-! # Uniform motion of the physical velocity on the short interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Exact velocity drift over the observation interval from the uniform
Coulomb field bound, without time extension or a velocity cutoff. -/
theorem dense_short_frame_velocity_move {T B : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (H : SoftVlasovFrameFields T f Φ)
    (hB : ∀ s∈softTimeInterval T,∀ x : Pos, ‖rieszField 2 f s x‖≤B)
    {s t : ℝ} (hs : s∈softTimeInterval T) (ht : t∈softTimeInterval T) (z : Phase) :
    ‖(Φ t s z).2-z.2‖≤B*|t-s| := by
  let V (r : ℝ) := (Φ r s z).2
  have hd (r : ℝ) (hr : r∈softTimeInterval T) :
      HasDerivWithinAt V (rieszField 2 f r (Φ r s z).1) (softTimeInterval T) r :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r (H.deriv r hr s hs z)
  have hm := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun r hr=>hB r hr (Φ r s z).1) hs ht
  change ‖(Φ t s z).2-(Φ s s z).2‖≤B*‖t-s‖ at hm
  simpa only [H.identity s hs,Real.norm_eq_abs] using hm

end RieszChaos.ProofsB
