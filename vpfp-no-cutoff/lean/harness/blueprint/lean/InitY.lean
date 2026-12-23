import VPFPChaos.Hierarchy.InitMarg
import VPFPChaos.Setting.Limit
open VPFPChaos VPFPChaos.Hierarchy CoulombCutoff MeasureTheory
open scoped NNReal ENNReal
namespace VPFPChaos.Hierarchy

/-- Interpolation: a measure with density `≤ S` satisfies `∫ g^p w ≤ S^{p-1} ∫ w dμ`. -/
theorem Ynorm_le_of_le_smul (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) {μ : Measure (Fin k → Phase)}
    {S : ℝ≥0∞} (hS : S ≠ ⊤) (hμ : μ ≤ S • (volume : Measure (Fin k → Phase))) :
    Ynorm I N hk l0 κ t μ ≤ S ^ 255 * ∫⁻ z, ENNReal.ofReal (wk I N hk l0 κ t z) ∂μ := by sorry

/-- The first `k` factors of a product of `N` equal probability measures. -/
theorem pi_map_castLE (μ1 : Measure Phase) [IsProbabilityMeasure μ1] {k N : ℕ} (hk : k ≤ N) :
    (Measure.pi fun _ : Fin N => μ1).map (fun z (i : Fin k) => z (Fin.castLE hk i)) = Measure.pi fun _ : Fin k => μ1 := by sorry

/-- `initMarg` forgets the retained set and the ball: it is dominated by the law of the transformed first `k` particles. -/
theorem initMarg_le (I : Interaction) (N : ℕ) [NeZero N] (A0 : ℝ) {k : ℕ} [NeZero k] (hk : k ≤ N) (μ1 : Measure Phase) [IsProbabilityMeasure μ1] (ρ0 : ℝ) :
    initMarg I N A0 hk (Measure.pi fun _ : Fin N => μ1) ρ0
      ≤ ((Measure.pi fun _ : Fin k => μ1).prod (unifBall.prod unifBall)).map (fun q => thetaInit I k q.1 q.2.1 q.2.2) := by sorry

/-- Uniform density bound of the transformed law: `≤ |B_1|^{-2} Λ^{k-1}` on `ℝ³`, `≤ Λ^k` on the torus. -/
theorem theta_law_le (I : Interaction) (Λ : ℝ) (hΛ : 0 ≤ Λ) : ∃ S : ℝ, 1 ≤ S ∧ ∀ (k : ℕ) [NeZero k] (μ1 : Measure Phase) [IsProbabilityMeasure μ1],
    μ1 ≤ ENNReal.ofReal Λ • volume →
    ((Measure.pi fun _ : Fin k => μ1).prod (unifBall.prod unifBall)).map (fun q => thetaInit I k q.1 q.2.1 q.2.2)
      ≤ ENNReal.ofReal (S ^ k) • volume := by sorry

/-- The pair energy on the retained set, both geometries. -/
theorem pair_g_sum (I : Interaction) (A0 : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (z : Config N), ¬ Disc I.geom N A0 z →
    ∀ {k : ℕ} (hk : k ≤ N),
      |(2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
        (if i < j then I.g ((z (Fin.castLE hk i)).1 - (z (Fin.castLE hk j)).1) else 0)| ≤ C * k := by sorry

/-- Exponential moment of the weight at time `0`. -/
theorem initMarg_weight (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) (A0 : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (fIn : Phase → ℝ), IsInitialDensity I.geom α Mα Λ fIn → ∀ (l0 κ : ℝ), 0 < l0 → 4 * l0 < α → 2 * I.c * l0 ≤ 1 →
      ∀ (ρ0 : ℝ) (N : ℕ) [NeZero N] {k : ℕ} (hk0 : 0 < k) (hk : k ≤ N),
        ∫⁻ z, ENNReal.ofReal (wk I N hk0 l0 κ 0 z) ∂(initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0)
          ≤ ENNReal.ofReal (C ^ k) := by sorry

theorem initial_Y_bound (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) (A0 : ℝ) : ∃ Cin : ℝ, 1 ≤ Cin ∧
    ∀ (fIn : Phase → ℝ), IsInitialDensity I.geom α Mα Λ fIn → ∀ (l0 κ : ℝ), 0 < l0 → 4 * l0 < α → 2 * I.c * l0 ≤ 1 →
      ∀ (ρ0 : ℝ) (N : ℕ) [NeZero N] {k : ℕ} (hk0 : 0 < k) (hk : k ≤ N),
        Ynorm I N hk0 l0 κ 0 (initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0)
          ≤ ENNReal.ofReal (Cin ^ k) := by sorry
end VPFPChaos.Hierarchy
