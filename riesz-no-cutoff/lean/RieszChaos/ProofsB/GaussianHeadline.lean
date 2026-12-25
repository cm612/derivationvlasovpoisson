module

public import RieszChaos.ProofsB.GaussianLiminfFinite

/-!
# Closing term for `RieszChaos.theorem_pathloss_gaussian`

This file assembles the Gaussian path-loss headline from the finite-horizon
bound and the two `liminf` assertions.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

set_option maxHeartbeats 700000 in
/-- The Gaussian headline of Theorem 12 (`theo:pathloss`), with exactly the
statement of the frozen `RieszChaos.theorem_pathloss_gaussian`. -/
theorem theorem_pathloss_gaussian_closed
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) :
    ∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar ∧
          PathLossLiminfTV f (fun _ => 0) .gaussian S a γ ∧
          PathLossLiminfPathMax f (fun _ => 0) .gaussian S a := by
  classical
  have hα : IsRieszExponent 2 := by
    unfold IsRieszExponent
    norm_num
  obtain ⟨D⟩ := Proofs.exists_linearisedPropagatorData_proof hα hbase.toC2
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hprobv : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  letI : IsProbabilityMeasure (vlasovMeasure f 0) := hprobv
  obtain ⟨Gd⟩ := exists_gaussianTubeData hbase D
  let hback0 : GaussianBackwardTestAdjoint D.Φ D :=
    ProofsB.gaussianBackwardTestAdjoint_of_profile hbase D
  let a : ℝ := gaussLimA Gd.c
  have hapos : 0 < a := by
    dsimp [a, gaussLimA]
    exact Real.sqrt_pos.mpr (by have := Gd.hc; positivity)
  let γ : ℝ := 1 / 1000
  have hγpos : 0 < γ := by dsimp [γ]; norm_num
  obtain ⟨c, C, tStar, hc, hC, htStar, htStarT, hfin⟩ :=
    pathLossFiniteBound_gaussian_exists hbase
  refine ⟨a, c, C, γ, tStar, hapos, hc, hC, hγpos, htStar, htStarT, ?_⟩
  intro S hS
  refine ⟨hfin S hS, ?_, ?_⟩
  · -- `PathLossLiminfTV`
    intro tSeq lam hlam_pos htpos htend hlamTend
    change pathLossTVLower a lam ≤ Filter.liminf (fun N : ℕ =>
      tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
          (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)) +
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            γ * Real.log (N : ℝ) <
              pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop
    rcases (zero_lt_withTop_iff lam).mp hlam_pos with rfl | ⟨L, hL, rfl⟩
    · -- `lam = ⊤`
      have htopTend : Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop atTop :=
        (tendsto_withTop_top_iff).mp hlamTend
      have hbound : ∀ L : ℝ, 0 < L →
          pathLossTVLower a (L : WithTop ℝ) ≤ Filter.liminf (fun N : ℕ =>
            tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
                (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)) +
              (initialProductLaw (f 0) N).real
                {Z0 : Config N |
                  γ * Real.log (N : ℝ) <
                    pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop := by
        intro L hL
        have hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ) := by
          filter_upwards [htopTend.eventually (eventually_ge_atTop L)] with N hN
          linarith
        have h := gaussian_liminfTV_finite (T := T) (f := f) hbase D Gd hback0 hS
          htpos htend hL hLt
        simpa [a, γ] using h
      have hlim : Tendsto (fun L : ℝ => pathLossTVLower a (L : WithTop ℝ)) atTop (𝓝 1) :=
        tendsto_pathLossTVLower_atTop hapos
      have h1 : (1 : ℝ) ≤ Filter.liminf (fun N : ℕ =>
          tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
              (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)) +
            (initialProductLaw (f 0) N).real
              {Z0 : Config N |
                γ * Real.log (N : ℝ) <
                  pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop :=
        le_of_tendsto hlim (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
          exact hbound L hL)
      simpa [pathLossTVLower_top] using h1
    · -- `lam = L` finite
      have hLtend : Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop (𝓝 L) :=
        (tendsto_withTop_coe_iff).mp hlamTend
      have hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ) := by
        filter_upwards [hLtend.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))] with N hN
        exact le_of_lt hN
      have h := gaussian_liminfTV_finite (T := T) (f := f) hbase D Gd hback0 hS
        htpos htend hL hLt
      simpa [a, γ] using h
  · -- `PathLossLiminfPathMax`
    intro tSeq lam hlam_pos htpos htend hlamTend u hu
    change pathLossPathMaxLower a u lam ≤ Filter.liminf (fun N : ℕ =>
      (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          u < pathLogMaximum (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop
    rcases (zero_lt_withTop_iff lam).mp hlam_pos with rfl | ⟨L, hL, rfl⟩
    · -- `lam = ⊤`
      have htopTend : Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop atTop :=
        (tendsto_withTop_top_iff).mp hlamTend
      have hbound : ∀ L : ℝ, 0 < L →
          pathLossPathMaxLower a u (L : WithTop ℝ) ≤ Filter.liminf (fun N : ℕ =>
            (initialProductLaw (f 0) N).real
              {Z0 : Config N |
                u < pathLogMaximum (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop := by
        intro L hL
        have hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ) := by
          filter_upwards [htopTend.eventually (eventually_ge_atTop L)] with N hN
          linarith
        have h := gaussian_liminfPathMax_finite (T := T) (f := f) hbase D Gd hback0 hS
          htpos htend hL hLt hu
        simpa [a] using h
      have hlim : Tendsto (fun L : ℝ => pathLossPathMaxLower a u (L : WithTop ℝ)) atTop (𝓝 1) :=
        tendsto_pathLossPathMaxLower_atTop hapos hu
      have h1 : (1 : ℝ) ≤ Filter.liminf (fun N : ℕ =>
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              u < pathLogMaximum (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop :=
        le_of_tendsto hlim (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
          exact hbound L hL)
      simpa [pathLossPathMaxLower_top] using h1
    · -- `lam = L` finite
      have hLtend : Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop (𝓝 L) :=
        (tendsto_withTop_coe_iff).mp hlamTend
      have hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ) := by
        filter_upwards [hLtend.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))] with N hN
        exact le_of_lt hN
      have h := gaussian_liminfPathMax_finite (T := T) (f := f) hbase D Gd hback0 hS
        htpos htend hL hLt hu
      simpa [a] using h

end

end RieszChaos
