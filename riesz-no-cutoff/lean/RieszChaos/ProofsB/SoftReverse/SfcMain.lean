module

public import RieszChaos.Soft.Conclusion
public import RieszChaos.ProofsB.SoftReverse.SofInput
public import RieszChaos.ProofsB.SoftReverse.RvsSoftInput
public import RieszChaos.ProofsB.SoftReverse.SfcBeta
public import RieszChaos.ProofsB.SoftReverse.SfcProb

/-!
# Assembly of `theorem_soft` from its three ingredients (SfcMain)

The two process/TV halves and the dynamics input are carried as Props
`SfcProcessStmt`, `SfcTVStmt`, `SfcDynamics`; `sfc_theorem_soft` assembles
them with the bounds of `SfcBeta` and the probability facts of `SfcProb`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

/-- The process-limit half of `theorem_soft` for every fixed horizon. -/
def SfcProcessStmt : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds) (f : ℝ → Phase → ℝ)
    (fd : ℕ → ℝ → Phase → ℝ) (h : SoftSetup σ T0 χ B f fd) (T : ℝ),
    0 < T → T ≤ T0 →
    ∀ (S : (N : ℕ) → ℝ → Config N → Config N)
      (hS : ∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)),
      SofForwardInput h T S →
      ∀ M : ℝ, 0 < M →
        ∀ L : SoftGaussianLimit (softBeta f) (softKappa f) T M,
          SoftProcessLimitConclusion h T M S hS L

/-- The uniform total-variation half (sequence form via `rvs_soft_tv_of_seq`). -/
def SfcTVStmt : Prop :=
  ∀ {σ T : ℝ} {β : ℝ → ℝ} {fin : Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    {S : (N : ℕ) → ℝ → Config N → Config N},
    0 < σ → σ < 1 / 3 → 0 < T → T ≤ 1 →
    (∃ B : ℝ, ∀ t ∈ softTimeInterval T, β t ≤ B) →
    (∃ c : ℝ, 0 < c ∧ ∀ t ∈ softTimeInterval T, c * t ≤ β t) →
    (∀ N : ℕ, ∀ t ∈ softTimeInterval T, IsProbabilityMeasure (particleLaw (S N) fin t)) →
    (∀ N : ℕ, ∀ t ∈ softTimeInterval T,
      IsProbabilityMeasure (oneParticleMeasure (fd N t))) →
    RvsSoftInput (1 / 20000) σ β T fin fd S →
    SoftUniformTVFormula σ β T fin fd S

/-- The forward dynamics input: a common time `T` with the forward and
reverse-kernel inputs for every profile pair and regularised flow family. -/
def SfcDynamics : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds), 0 < σ → σ < 1 / 3 → 0 < T0 →
    SmoothCutoff χ →
    ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧ T ≤ 1 ∧
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
        (h : SoftSetup σ T0 χ B f fd) (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
          SofForwardInput h T S ∧ RvsSoftInput (1 / 20000) σ (softBeta f) T (f 0) fd S

/-- **`theorem_soft` from its ingredients.**  Same statement as `theorem_soft`. -/
theorem sfc_theorem_soft (h1 : SfcProcessStmt) (h2 : SfcTVStmt) (hdyn : SfcDynamics) :
    ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds),
      0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
        ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
          ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
            (h : SoftSetup σ T0 χ B f fd),
            SoftTheoremConclusion h T := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨T, hT, hTT0, hT1, hdyn'⟩ := hdyn σ T0 χ B hσ0 hσ hT0 hχ
  refine ⟨T, hT, hTT0, fun f fd h => ?_⟩
  have hsub : softTimeInterval T ⊆ softTimeInterval T0 := Icc_subset_Icc le_rfl hTT0
  obtain ⟨c, hc, hcβ⟩ := sfc_beta_lower h
  obtain ⟨M0, hM0⟩ := sfc_beta_bdd h
  refine ⟨fun M hM S hS L => ?_, fun S hS => ?_⟩
  · exact h1 σ T0 χ B f fd h T hT hTT0 S hS (hdyn' f fd h S hS).1 M hM L
  · obtain ⟨-, hR⟩ := hdyn' f fd h S hS
    exact h2 hσ0 hσ hT hT1 ⟨M0, fun t ht => hM0 t (hsub ht)⟩
      ⟨c, hc, fun t ht => hcβ t (hsub ht)⟩
      (fun N t ht => sfc_prob_particle h S t N)
      (fun N t ht => sfc_prob_one h (hsub ht) N) hR

end RieszChaos.ProofsB
