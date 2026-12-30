module

public import RieszChaos.Setting.Linearised

@[expose] public section

open Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 100000 in
/-- A uniform force bound controls velocity drift and the deviation from the free
trajectory based at time `σ`. -/
theorem varSup_encounter_flow {α t E : ℝ} {f : ℝ → Phase → ℝ} {X : ℝ → Phase → Phase}
    (hX : ∀ z, ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun s => X s z)
      (vlasovField α f u (X u z)) (Icc 0 t) u)
    (hE : 0 ≤ E) (hb : ∀ s ∈ Icc 0 t, ∀ x : Pos, ‖rieszField α f s x‖ ≤ E)
    {s σ : ℝ} (hs : s ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) (z : Phase) :
    ‖(X s z).2 - (X σ z).2‖ ≤ E * t ∧
      ‖(X s z).1 - ((X σ z).1 + (s - σ) • (X σ z).2)‖ ≤ E * t * |s - σ| := by
  have hVelDeriv : ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun r => (X r z).2)
      (rieszField α f u (position (X u z))) (Icc 0 t) u := by
    intro u hu
    exact (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt u (hX z u hu)
  have hVel : ∀ u ∈ Icc 0 t, ‖(X u z).2 - (X σ z).2‖ ≤ E * t := by
    intro u hu
    have hDist : ‖u - σ‖ ≤ t := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hu.1, hσ.2], by linarith [hu.2, hσ.1]⟩
    exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hVelDeriv
      (fun r hr => hb r hr _) (convex_Icc _ _) hσ hu).trans
        (mul_le_mul_of_nonneg_left hDist hE)
  have hPosDeriv : ∀ u ∈ Icc 0 t, HasDerivWithinAt
      (fun r => (X r z).1 - (r - σ) • (X σ z).2)
      ((X u z).2 - (X σ z).2) (Icc 0 t) u := by
    intro u hu
    have hPos : HasDerivWithinAt (fun r => (X r z).1) (X u z).2 (Icc 0 t) u :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt u (hX z u hu)
    have hDrift : HasDerivWithinAt (fun r : ℝ => (r - σ) • (X σ z).2)
        (X σ z).2 (Icc 0 t) u := by
      simpa only [id_eq, one_smul] using
        (((hasDerivWithinAt_id u (Icc 0 t)).sub_const σ).smul_const (X σ z).2)
    exact hPos.fun_sub hDrift
  refine ⟨hVel s hs, ?_⟩
  have hPos := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hPosDeriv hVel
    (convex_Icc _ _) hσ hs
  simpa only [sub_self, zero_smul, sub_zero, sub_sub, add_comm, Real.norm_eq_abs] using hPos

end RieszChaos.ProofsB
