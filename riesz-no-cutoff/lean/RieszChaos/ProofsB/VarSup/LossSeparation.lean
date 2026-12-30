module

public import RieszChaos.ProofsB.VarSup.EncounterFlow

@[expose] public section

open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- An orthogonal sum bounds half the sum of the component lengths. -/
lemma varSup_loss_affine_norm (r τ : ℝ) (e w : Pos) (hr : 0 ≤ r)
    (he : ‖e‖ = 1) (horth : ⟪e, w⟫_ℝ = 0) :
    (r + |τ| * ‖w‖) / 2 ≤ ‖r • e + τ • w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real]
  simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, horth, he,
    Real.norm_eq_abs, abs_of_nonneg hr, mul_one, mul_zero, add_zero]
  nlinarith [sq_nonneg (r - |τ| * ‖w‖), sq_nonneg r, sq_nonneg (|τ| * ‖w‖)]

/-- A transverse pair with sufficiently large initial velocity gap stays separated
throughout the profile interval restricted to `[0,T]`. -/
theorem varSup_loss_separation {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, ∀ σ ∈ Icc 0 T, ∀ x v v' e : Pos, ‖e‖ = 1 → ⟪e, v-v'⟫_ℝ = 0 →
      M < ‖v-v'‖ → ∀ r : ℝ, 0 < r → ∀ s ∈ Icc 0 T,
        (r + |s-σ|) / 2 ≤
          ‖position (Φ s σ (x,v)) - position (Φ s σ (x-r • e,v'))‖ := by
  obtain ⟨E, hE, hfield⟩ := hbase.field_boundedLipschitz.bounded
  have hsub : Icc 0 T ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
  have hbound : ∀ u ∈ Icc 0 T, ∀ y : Pos, ‖rieszField α f u y‖ ≤ E :=
    fun u hu y => hfield u (hsub hu) (y, 0)
  refine ⟨4 * E * T + 1, ?_⟩
  intro σ hσ x v v' e he horth hgap r hr s hs
  have hderiv (z : Phase) (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (fun q => Φ q σ z) (vlasovField α f u (Φ u σ z)) (Icc 0 T) u :=
    (hframe.characteristics.deriv u (hsub hu) σ (hsub hσ) z).mono hsub
  have herror (y w : Pos) :
      ‖position (Φ s σ (y, w)) - (y + (s - σ) • w)‖ ≤ E * T * |s - σ| := by
    have h := (varSup_encounter_flow hderiv hE hbound hs hσ (y, w)).2
    rw [hframe.characteristics.identity σ (hsub hσ) (y, w)] at h
    exact h
  let Y := position (Φ s σ (x, v)) - position (Φ s σ (x - r • e, v'))
  let A := r • e + (s - σ) • (v - v')
  have hdiff : ‖Y - A‖ ≤ 2 * E * T * |s - σ| := by
    have hsplit : Y - A =
        (position (Φ s σ (x, v)) - (x + (s - σ) • v)) -
          (position (Φ s σ (x - r • e, v')) - (x - r • e + (s - σ) • v')) := by
      dsimp only [Y, A]
      simp only [smul_sub]
      abel
    rw [hsplit]
    have htri := norm_sub_le (position (Φ s σ (x, v)) - (x + (s - σ) • v))
      (position (Φ s σ (x - r • e, v')) - (x - r • e + (s - σ) • v'))
    linarith [herror x v, herror (x - r • e) v']
  have hnorm : (r + |s - σ| * ‖v - v'‖) / 2 ≤ ‖A‖ :=
    varSup_loss_affine_norm r (s - σ) e (v - v') hr.le he horth
  have htri : ‖A‖ ≤ ‖Y‖ + ‖Y - A‖ := by
    calc
      ‖A‖ = ‖Y - (Y - A)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖Y‖ + ‖Y - A‖ := norm_sub_le _ _
  have hspeed := mul_le_mul_of_nonneg_left hgap.le (abs_nonneg (s - σ))
  change (r + |s - σ|) / 2 ≤ ‖Y‖
  linarith

end RieszChaos.ProofsB
