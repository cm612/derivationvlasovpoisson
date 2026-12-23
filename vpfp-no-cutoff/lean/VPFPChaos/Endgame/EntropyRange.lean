module

public import VPFPChaos.Endgame.EntropyCase

/-! # The range `k = o(N^{1/3})` (companion note, L187-190)

The proof of the entropy case (`particle_limit_tv`), with the path bound `PathBoundPart` in place of the i.i.d. bound: the rate along
`2 k_N` is `C (q_N + √(2k_N / N^{1/3})) → 0`. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set InformationTheory Asymptotics
open VPFPChaos
open scoped NNReal ENNReal

/-- The failure rate tends to `0` (both signs). -/
theorem tendsto_failureRate (I : Interaction) : Tendsto (fun N : ℕ => failureRate I N) atTop (𝓝 0) := by
  have h5 : Tendsto (fun N : ℕ => 5 / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ h5
  · filter_upwards [eventually_ge_atTop 3] with N hN using failureRate_nonneg I hN
  · filter_upwards [eventually_ge_atTop 3] with N hN using failureRate_le I hN

/-- The rate of the path bound along `2 k_N` tends to `0` when `k_N = o(N^{1/3})`. -/
theorem path_rate_tendsto (I : Interaction) (C : ℝ) (k : ℕ → ℕ)
    (hko : (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ))) :
    Tendsto (fun N : ℕ => C * (failureRate I N + Real.sqrt (((2 * k N : ℕ) : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ))))
      atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := C)).mul
    ((tendsto_failureRate I).add (tendsto_sqrt_two_mul_div (1 / 3 : ℝ) k hko))

section statements
variable (I : Interaction) (α Mα Λ : ℝ)

/-- The statement of `entropy_range_part`. -/
def EntropyRangeStatement : Prop :=
    ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      EntropyRangePart I T fIn

/-- **The range `k = o(N^{1/3})`**, from the path bound: the same `T_0`. -/
theorem entropy_range_part_of (h : PathBoundStatement I α Mα Λ) : EntropyRangeStatement I α Mα Λ := by
  obtain ⟨T0, hT0, hh⟩ := h
  refine ⟨T0, hT0, fun T hT hTT fIn hfIn => ?_⟩
  obtain ⟨C, hC, hall⟩ := hh T hT hTT
  have hP := hall fIn hfIn
  have := initialMeasure_isProb hfIn
  intro f E hsol W hW μ hprob hsym hent k hk hko
  have htv : ∀ᶠ N in atTop, ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
      tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W) ≤
      C * (failureRate I N + Real.sqrt ((k : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ))) :=
    eventually_atTop.2 ⟨3, fun N hN k hk hk1 => hP f E hsol W hW N hN k hk hk1⟩
  exact particle_limit_tv I T fIn (canonicalField I f) W hW (1 / 3 : ℝ) (by norm_num)
    (fun N k => C * (failureRate I N + Real.sqrt ((k : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)))) htv
    (fun k hko => path_rate_tendsto I C k hko) μ hprob hsym hent k hk hko

end statements

end VPFPChaos.Endgame
