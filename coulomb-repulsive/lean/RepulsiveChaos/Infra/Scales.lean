module

public import RepulsiveChaos.Infra.Scales.Proofs

@[expose] public section
namespace RepulsiveChaos

/-- Explicit eventual power gain, not an adjustable asymptotic hypothesis. -/
def PowerSmall (f g : ℕ → ℝ) : Prop :=
  ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    0 ≤ f N ∧ 0 ≤ g N ∧ f N ≤ C * (N : ℝ) ^ (-γ) * g N

/-- S3: absorb every fixed log power into a positive polynomial gain. -/
theorem log_power_small (k : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → logScale N ^ k ≤ C * (N : ℝ) ^ γ := by
  exact log_power_small_proof k γ hγ

/-- S3: all inequalities I:par1–2, with the direction of large ratios reversed. -/
theorem primary_scale_gaps (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    PowerSmall (fun N => likelihoodScale δ N ^ 2 * spacingD N) (fun _ => 1) ∧
    PowerSmall (fun N => scatterS δ N ^ 2 + avgTau δ N * radiusR δ N) spacingD ∧
    PowerSmall (radiusR δ) (fun N => likelihoodScale δ N * spacingD N) ∧
    PowerSmall (fun _ => 1) (fun N => likelihoodScale δ N * avgTau δ N) ∧
    PowerSmall (fun N => likelihoodScale δ N * scatterS δ N ^ 2) (avgTau δ) ∧
    PowerSmall (fun N => avgTau δ N * spacingD N) (fun N => radiusR δ N ^ 2) ∧
    PowerSmall (fun N => coreM δ N * avgTau δ N ^ 3 + avgTau δ N ^ 4)
      (fun N => likelihoodScale δ N * spacingD N) ∧
    PowerSmall (fun N => coreM δ N * avgTau δ N + avgTau δ N ^ 2 +
      avgTau δ N ^ 3 / coreRadius δ N) (likelihoodScale δ) := by
  exact primary_scale_gaps_proof δ hδ hδ'

/-- S3: secondary scales used for the independent block/velocity estimates. -/
theorem block_scale_gaps (δ σ Cstar : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hC : 0 < Cstar) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((Nat.ceil (Cstar * likelihoodScale δ N)) : ℝ) * localLambda δ N ≤
        (N : ℝ) ^ (-δ) ∧
      localTime δ N ≤ (N : ℝ) ^ (5/12 : ℝ) ∧
      (Nat.ceil (Cstar * likelihoodScale δ N) : ℝ) ≤ localTime δ N ∧
      (N : ℝ) ^ (σ/2) ≤ (N : ℝ) ^ (δ/4) := by
  exact block_scale_gaps_proof δ σ Cstar hδ hδ' hσ hσ' hC

/-- S3: auxiliary strict power gaps exercised by the exterior, restart and block proofs.
See the rational exponent ledger in AUDIT-TEX.md. -/
theorem secondary_scale_gaps (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    PowerSmall (fun N => Real.sqrt (likelihoodScale δ N * charge N * avgTau δ N ^ 3 /
      radiusR δ N ^ 2)) (fun N => likelihoodScale δ N * coreRadius δ N) ∧
    PowerSmall (fun N => likelihoodScale δ N * charge N)
      (fun N => avgTau δ N * radiusR δ N ^ 2) ∧
    PowerSmall (fun N => charge N * avgTau δ N)
      (fun N => radiusR δ N ^ 2 * coreRadius δ N) ∧
    PowerSmall (fun N => (N : ℝ) * likelihoodScale δ N * avgTau δ N ^ 4)
      (fun N => coreM δ N ^ 2) ∧
    PowerSmall (fun N => likelihoodScale δ N * avgTau δ N ^ 2) (coreM δ) ∧
    PowerSmall (fun N => spacingD N ^ 2)
      (fun N => likelihoodScale δ N * coreRadius δ N) ∧
    PowerSmall (fun N => spacingD N / likelihoodScale δ N)
      (fun N => charge N ^ 2 * spacingD N ^ 3 / coreRadius δ N ^ 5) ∧
    PowerSmall (fun N => likelihoodScale δ N ^ 2 * scatterS δ N ^ 2) (fun _ => 1) ∧
    PowerSmall (fun N => avgTau δ N * spacingD N / radiusR δ N)
      (fun N => likelihoodScale δ N * spacingD N) ∧
    PowerSmall (fun N => bumpW δ N ^ 2) blockH ∧
    PowerSmall blockH (bumpW δ) ∧ PowerSmall (scatterS δ) (bumpW δ) ∧
    PowerSmall (fun N => scatterS δ N ^ 2) (fun N => bumpW δ N * blockH N) := by
  exact secondary_scale_gaps_proof δ hδ hδ'

end RepulsiveChaos
