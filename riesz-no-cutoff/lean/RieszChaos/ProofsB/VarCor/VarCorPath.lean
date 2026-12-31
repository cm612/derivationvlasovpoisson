module

public import RieszChaos.Loss.PathLoss
public import RieszChaos.ProofsB.VarCor.VarCorSeq

/-! # Necessary conditions of `theo:pathloss` (TeX 2316-2319) -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- The constants of the path-loss theorem for the given reference law, with the liminf bounds
for all flows; the Gaussian case does not depend on the mixture density `W`. -/
lemma vcor_path_const {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (W : Phase → ℝ) (ref : PathLossReference)
    (href : ref = .gaussian ∨ ∃ M, 0 < M ∧ IsReferenceMixtureDensity W M) :
    ∃ a γ : ℝ, 0 < a ∧ 0 < γ ∧ ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
        PathLossLiminfTV f W ref S a γ ∧ PathLossLiminfPathMax f W ref S a := by
  cases ref with
  | gaussian =>
    obtain ⟨a, c, C, γ, tStar, ha, -, -, hγ, -, -, h⟩ := theorem_pathloss_gaussian hbase
    refine ⟨a, γ, ha, hγ, fun S hS => ?_⟩
    obtain ⟨-, hTV, hPM⟩ := h S hS
    exact ⟨hTV, hPM⟩
  | mixture =>
    obtain ⟨M, hM, hW⟩ : ∃ M, 0 < M ∧ IsReferenceMixtureDensity W M :=
      href.resolve_left (by intro h; cases h)
    obtain ⟨a, c, C, γ, tStar, ha, -, -, hγ, -, -, h⟩ := theorem_pathloss_mixture hbase M hM
    refine ⟨a, γ, ha, hγ, fun S hS => ?_⟩
    obtain ⟨-, hTV, hPM⟩ := h W hW S hS
    exact ⟨hTV, hPM⟩

end RieszChaos.ProofsB

namespace RieszChaos

/-- TeX 2316-2317: the path maximum tends to zero in probability only if `t_N log N → 0`. -/
theorem pathloss_maximum_necessary {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (W : Phase → ℝ) (ref : PathLossReference)
    (href : ref = .gaussian ∨ ∃ M, 0 < M ∧ IsReferenceMixtureDensity W M)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N))
    (tSeq : ℕ → ℝ) (ht : ∀ N, 0 < tSeq N) (ht0 : Tendsto tSeq atTop (𝓝 0))
    (hmax : ∀ u : ℝ, 0 < u → Tendsto (fun N : ℕ => (initialProductLaw (f 0) N).real
      {Z0 : Config N | u < pathLogMaximum (S N) f W ref (tSeq N) Z0}) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => tSeq N * Real.log N) atTop (𝓝 0) := by
  obtain ⟨a, γ, ha, -, hconst⟩ := ProofsB.vcor_path_const hbase W ref href
  by_contra hx
  refine ProofsB.vcor_contra (Fu := fun u N s => (initialProductLaw (f 0) N).real
    {Z0 : Config N | u < pathLogMaximum (S N) f W ref s Z0}) ht ht0 hx
    (fun _ _ _ => measureReal_nonneg) (fun u hu => hmax u hu) ?_
  intro s hs0 hst lam hlam hlimS
  obtain ⟨-, hPM⟩ := hconst S hS
  obtain ⟨u, hu, hpos⟩ := ProofsB.vcor_pm_pos ha hlam
  exact ⟨u, hu, _, hpos, hPM s lam hlam hs0 hst hlimS u hu.le⟩

/-- TeX 2317-2319: the same necessary condition for the convergence of the full laws in total
variation, provided `V_N(t_N) = o_P(log N)`. -/
theorem pathloss_tv_necessary {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (W : Phase → ℝ) (ref : PathLossReference)
    (href : ref = .gaussian ∨ ∃ M, 0 < M ∧ IsReferenceMixtureDensity W M)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N))
    (tSeq : ℕ → ℝ) (ht : ∀ N, 0 < tSeq N) (ht0 : Tendsto tSeq atTop (𝓝 0))
    (hV : ∀ γ : ℝ, 0 < γ → Tendsto (fun N : ℕ => (initialProductLaw (f 0) N).real
      {Z0 : Config N | γ * Real.log N < pathVN (S N) f W ref (tSeq N) Z0}) atTop (𝓝 0))
    (hTV : Tendsto (fun N : ℕ => tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
      (referenceLaw f W N ref (tSeq N))) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => tSeq N * Real.log N) atTop (𝓝 0) := by
  obtain ⟨a, γ, ha, hγ, hconst⟩ := ProofsB.vcor_path_const hbase W ref href
  by_contra hx
  refine ProofsB.vcor_contra (Fu := fun _ N s => tvDistPaper (particleLaw (S N) (f 0) s)
    (referenceLaw f W N ref s) + (initialProductLaw (f 0) N).real
      {Z0 : Config N | γ * Real.log N < pathVN (S N) f W ref s Z0}) ht ht0 hx
    (fun _ _ _ => add_nonneg (tvDistPaper_nonneg _ _) measureReal_nonneg) ?_ ?_
  · intro _ _
    have h := hTV.add (hV γ hγ)
    simpa using h
  intro s hs0 hst lam hlam hlimS
  obtain ⟨hTVlib, -⟩ := hconst S hS
  exact ⟨1, one_pos, _, ProofsB.vcor_tv_lam_pos ha hlam, hTVlib s lam hlam hs0 hst hlimS⟩

end RieszChaos
