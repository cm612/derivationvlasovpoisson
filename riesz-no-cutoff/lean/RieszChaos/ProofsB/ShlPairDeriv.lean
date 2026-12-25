module

public import RieszChaos.ProofsB.ShlCharDeriv

/-!
# Derivatives and continuity of the position/velocity paths along the two characteristics

For `t ↦ Φ (s + (u0 ± t)) s z`, the position and velocity components have the ODE derivatives
within `Ici t` (forward, `+`) and within `Ici t` (backward, `-`), which feed the Grönwall
estimates in `ShlGronwall.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

theorem shl_fst_deriv {S : Set ℝ} {P : ℝ → Phase} {V : Phase} {x : ℝ}
    (h : HasDerivWithinAt P V S x) : HasDerivWithinAt (fun w => (P w).1) V.1 S x :=
  ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt x h)

theorem shl_snd_deriv {S : Set ℝ} {P : ℝ → Phase} {V : Phase} {x : ℝ}
    (h : HasDerivWithinAt P V S x) : HasDerivWithinAt (fun w => (P w).2) V.2 S x :=
  ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt x h)

/-- Forward path `t ↦ Φ (s + (u0 + t)) s z`: position and velocity derivatives within `Ici t`. -/
theorem shl_path_Ici {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Phase)
    {u0 t : ℝ} (h0 : 0 ≤ s + (u0 + t)) (h1 : s + (u0 + t) < T + 1) :
    HasDerivWithinAt (fun w : ℝ => position (Φ (s + (u0 + w)) s z))
        (velocity (Φ (s + (u0 + t)) s z)) (Ici t) t ∧
    HasDerivWithinAt (fun w : ℝ => velocity (Φ (s + (u0 + w)) s z))
        (rieszField α f (s + (u0 + t)) (position (Φ (s + (u0 + t)) s z))) (Ici t) t := by
  have hP := shl_char_Ici hframe hs z (v := u0 + t) h0 h1
  have hA : HasDerivWithinAt (fun w : ℝ => u0 + w) 1 (Ici t) t :=
    ((hasDerivAt_id t).const_add u0).hasDerivWithinAt
  have hcomp := HasDerivWithinAt.scomp (x := t) hP hA (fun w (hw : w ∈ Ici t) => by
    exact Set.mem_Ici.2 (by linarith [Set.mem_Ici.1 hw]))
  rw [one_smul] at hcomp
  exact ⟨shl_fst_deriv hcomp, shl_snd_deriv hcomp⟩

/-- Backward path `t ↦ Φ (s + (u0 - t)) s z`: derivatives within `Ici t` (signs reversed). -/
theorem shl_path_Iic {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Phase)
    {u0 t : ℝ} (h0 : 0 < s + (u0 - t)) (h1 : s + (u0 - t) < T + 1) :
    HasDerivWithinAt (fun w : ℝ => position (Φ (s + (u0 - w)) s z))
        (-velocity (Φ (s + (u0 - t)) s z)) (Ici t) t ∧
    HasDerivWithinAt (fun w : ℝ => velocity (Φ (s + (u0 - w)) s z))
        (-rieszField α f (s + (u0 - t)) (position (Φ (s + (u0 - t)) s z))) (Ici t) t := by
  have hP := shl_char_Iic hframe hs z (v := u0 - t) h0 h1
  have hA : HasDerivWithinAt (fun w : ℝ => u0 - w) (-1) (Ici t) t :=
    ((hasDerivAt_id t).const_sub u0).hasDerivWithinAt
  have hcomp := HasDerivWithinAt.scomp (x := t) hP hA (fun w (hw : w ∈ Ici t) => by
    exact Set.mem_Iic.2 (by linarith [Set.mem_Ici.1 hw]))
  rw [neg_one_smul] at hcomp
  exact ⟨shl_fst_deriv hcomp, shl_snd_deriv hcomp⟩

end RieszChaos.ProofsB
