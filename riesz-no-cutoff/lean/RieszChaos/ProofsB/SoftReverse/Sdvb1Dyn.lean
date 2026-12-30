module

public import RieszChaos.ProofsB.SoftReverse.SfcMain
public import RieszChaos.ProofsB.Lead.LimJ

/-!
# V5 `sdvb_dynamics`: the dynamics input from named sub-inputs (prefix `sdvb_`)

`SdvFwdStmt` is the forward input of `sdsb_forward` (B6), `SdvInputStmt` is the
total-variation input `sdvb_input` (V4) with its own constant horizon `T₂`.
Both are explicit hypotheses here (as stated in `orch/sdvb_task.txt`); the
theorem `sdvb_dynamics` assembles them into `SfcDynamics` by choosing
`T := min (min T0 1) (min (limT T0 B) (min T₁ T₂))`.
-/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- Forward input (`sdsb_forward`, B6) for every horizon `T ≤ T₁`. -/
def SdvFwdStmt : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds), 0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ → T ≤ T0 → T ≤ 1 →
      T ≤ RieszChaos.LimJ.limT T0 B →
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
        (h : SoftSetup σ T0 χ B f fd) (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
          SofForwardInput h T S

/-- Total-variation input (`sdvb_input`, V4): a horizon `T₂` depending only on `σ, T0, χ, B`. -/
def SdvInputStmt : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds), 0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
    ∃ T₂ : ℝ, 0 < T₂ ∧ ∀ T : ℝ, 0 < T → T ≤ T₂ → T ≤ T0 →
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
        (h : SoftSetup σ T0 χ B f fd) (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
          RvsSoftInput (1 / 20000) σ (softBeta f) T (f 0) fd S

/-- **V5 `sdvb_dynamics`.** `SfcDynamics` from the forward input and the TV input. -/
theorem sdvb_dynamics (hF : SdvFwdStmt) (hI : SdvInputStmt) : SfcDynamics := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨T₁, hT₁, hF'⟩ := hF σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨T₂, hT₂, hI'⟩ := hI σ T0 χ B hσ0 hσ hT0 hχ
  have hL : 0 < RieszChaos.LimJ.limT T0 B := RieszChaos.LimJ.limT_pos B hT0
  refine ⟨min (min T0 1) (min (RieszChaos.LimJ.limT T0 B) (min T₁ T₂)), ?_, ?_, ?_, ?_⟩
  · exact lt_min (lt_min hT0 one_pos) (lt_min hL (lt_min hT₁ hT₂))
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · intro f fd h S hS
    set T := min (min T0 1) (min (RieszChaos.LimJ.limT T0 B) (min T₁ T₂)) with hTdef
    have hT : 0 < T := lt_min (lt_min hT0 one_pos) (lt_min hL (lt_min hT₁ hT₂))
    have hTT0 : T ≤ T0 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hT1 : T ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hTL : T ≤ RieszChaos.LimJ.limT T0 B :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hTT₁ : T ≤ T₁ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hTT₂ : T ≤ T₂ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    exact ⟨hF' T hT hTT₁ hTT0 hT1 hTL f fd h S hS, hI' T hT hTT₂ hTT0 f fd h S hS⟩

end RieszChaos.ProofsB
