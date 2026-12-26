module

public import RieszChaos.ProofsB.S5.Uniform.UniformAssembly
public import RieszChaos.ProofsB.S5.Assembly.S5FiberAssembly
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open Filter
open RieszChaos.ProofsB.M2RadiusOne

set_option maxHeartbeats 400000 in
/-- **Counterexample to naive quantifier conversion.**  Even for arbitrary
scalings `h_N → 0` and any sequence `δ_N → 0`, the fixed-offset statement
(`∀ u > 0`, eventually in `N`, `h_N δ_N ≤ u/20`) does not imply the uniform
all-offset statement `∀ᶠ N, ∀ u ∈ (0, h_N], h_N δ_N ≤ u/20`.  The threshold in
`N` therefore cannot be pulled outside the quantifier over `u`. -/
theorem not_uniform_of_fixed_offset_eventual :
    ∃ (h δ : ℕ → ℝ),
      Tendsto h atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ u : ℝ, 0 < u → ∀ᶠ N : ℕ in atTop,
        (u ≤ h N → h N * δ N ≤ u / 20)) ∧
      ¬ ∀ᶠ N : ℕ in atTop,
        ∀ u ∈ Set.Ioc (0 : ℝ) (h N), h N * δ N ≤ u / 20 := by
  refine ⟨fun N => (N : ℝ)⁻¹, fun N => (N : ℝ)⁻¹, ?_, ?_, ?_, ?_⟩
  · simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  · simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro u hu
    have hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h
    filter_upwards [hlim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < u / 20))]
      with N hN _
    exact hN
  · intro huniform
    rw [Filter.eventually_atTop] at huniform
    obtain ⟨N₀, hN₀⟩ := huniform
    let N : ℕ := max N₀ 20
    have hN20 : 20 ≤ N := le_max_right _ _
    have hNN₀ : N₀ ≤ N := le_max_left _ _
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN10 : (10 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show 10 ≤ N by omega)
    let u : ℝ := 10 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹)
    have hu_pos : 0 < u := by
      dsimp [u]; positivity
    have hu_le : u ≤ (N : ℝ)⁻¹ := by
      dsimp [u]
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      have h1 : 10 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) = 10 / (N : ℝ) ^ 2 := by ring
      rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
      have h2 : (N : ℝ)⁻¹ * (N : ℝ) ^ 2 = (N : ℝ) := by field_simp [hNne]
      rw [h2]
      exact hN10
    have hbad := hN₀ N hNN₀ u ⟨hu_pos, hu_le⟩
    -- hbad : N⁻¹ * N⁻¹ ≤ u / 20, contradicting u = 10 N⁻²
    have hval : (N : ℝ)⁻¹ * (N : ℝ)⁻¹ = 1 / (N : ℝ) ^ 2 := by ring
    have huval : u / 20 = 1 / (2 * (N : ℝ) ^ 2) := by
      dsimp [u]; field_simp; ring
    rw [hval, huval] at hbad
    have hsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have : (1 : ℝ) / (N : ℝ) ^ 2 ≤ 1 / (2 * (N : ℝ) ^ 2) := hbad
    rw [div_le_div_iff₀ hsq (by positivity : (0 : ℝ) < 2 * (N : ℝ) ^ 2)] at this
    nlinarith

end RieszChaos.ProofsB.S5Uniform

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos.ProofsB.M2RadiusOne

/-- Sufficient form of the missing uniform early-time majorant estimate, in
terms of the explicit independent-path majorant `predictionMAt`.  The
existing radius-one row-sum hypothesis `good_rowSum_ball_one` is exactly the
case `u = signH row N` with `R N = 2 * predictionTarget row N 0`. -/
def UniformEarlyRowMajorant
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) : Prop :=
  ∃ R : ℕ → ℝ,
    Tendsto R atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          (signH row N / (N : ℝ)) *
            ∑ k ∈ predictionIndexSet i j,
              ∫ r in (0 : ℝ)..u,
                predictionMAt row N (signB row N) flow.Φ s r
                  (unscalePhase (signBPrime row N) (signH row N)
                    (scalePhase (signBPrime row N) (signH row N) z'))
                  (unscalePhase (signBPrime row N) (signH row N)
                    (scalePhase (signBPrime row N) (signH row N) (Z k)))
          ≤ (u / signH row N) * R N

end RieszChaos.ProofsB.S5Uniform
