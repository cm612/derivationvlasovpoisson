module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Block L (m7): a discrete layer-cake telescoping bound for nested events

For nonnegative `s k` increasing in `k` and nested sets `F k`, a function `S` dominating
`ofReal (s k)` on `F k` satisfies
`S^{3/2} ≥ ofReal(s 0^{3/2}) 1_{F 0} + ∑_{k<K} ofReal(s(k+1)^{3/2}-s k^{3/2}) 1_{F(k+1)}`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The finite sum of real-power differences telescopes. -/
lemma trkM7_telescope_real {s : ℕ → ℝ} (K : ℕ) :
    s 0 ^ (3 / 2 : ℝ) + ∑ k ∈ Finset.range K,
      (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) = s K ^ (3 / 2 : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      ring

/-- Pointwise telescoping bound for nested sets. -/
lemma trkM7_telescope_pointwise {Ω : Type*} {S : Ω → ℝ≥0∞} {s : ℕ → ℝ}
    {F : ℕ → Set Ω} (hs0 : ∀ k, 0 ≤ s k) (hmono : ∀ k, s k ≤ s (k + 1))
    {K : ℕ} (hnest : ∀ k < K, F (k + 1) ⊆ F k) (ω : Ω)
    (hdom : ∀ k ≤ K, ω ∈ F k → ENNReal.ofReal (s k) ≤ S ω) :
    ENNReal.ofReal (s 0 ^ (3 / 2 : ℝ)) * (F 0).indicator (fun _ => (1 : ℝ≥0∞)) ω +
      ∑ k ∈ Finset.range K,
        ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) *
          (F (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ S ω ^ (3 / 2 : ℝ) := by
  induction K generalizing ω with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      by_cases hmem : ω ∈ F 0
      · have h1 : ENNReal.ofReal (s 0 ^ (3 / 2 : ℝ)) =
            (ENNReal.ofReal (s 0)) ^ (3 / 2 : ℝ) :=
          (ENNReal.ofReal_rpow_of_nonneg (hs0 0) (by norm_num)).symm
        rw [Set.indicator_of_mem hmem, mul_one, h1]
        exact ENNReal.rpow_le_rpow (hdom 0 le_rfl hmem) (by norm_num)
      · simp [Set.indicator, hmem]
  | succ K ih =>
      by_cases hmem : ω ∈ F (K + 1)
      · -- all previous indicators are one
        have H : ∀ d, d ≤ K + 1 → ω ∈ F (K + 1 - d) := by
          intro d
          induction d with
          | zero =>
              intro _
              simpa using hmem
          | succ d ihd =>
              intro hd
              have hstep : F (K + 1 - (d + 1) + 1) ⊆ F (K + 1 - (d + 1)) :=
                hnest (K + 1 - (d + 1)) (by omega)
              have hprev : ω ∈ F (K + 1 - (d + 1) + 1) := by
                have heq : K + 1 - (d + 1) + 1 = K + 1 - d := by omega
                rw [heq]
                exact ihd (by omega)
              exact hstep hprev
        have hall : ∀ k ≤ K + 1, ω ∈ F k := by
          intro k hk
          have h := H (K + 1 - k) (by omega)
          have heq : K + 1 - (K + 1 - k) = k := by omega
          rwa [heq] at h
        have hKmem : ω ∈ F K := hall K (by omega)
        -- rewrite the new term and the sum
        rw [Finset.sum_range_succ]
        have hsum_eq : ∑ k ∈ Finset.range K,
            ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) *
              (F (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω
            = ∑ k ∈ Finset.range K,
              ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkK : k + 1 ≤ K := by
            have := Finset.mem_range.mp hk
            omega
          rw [Set.indicator_of_mem (hall (k + 1) (by omega)), mul_one]
        rw [hsum_eq, Set.indicator_of_mem (hall 0 (by omega)), mul_one,
          Set.indicator_of_mem hmem, mul_one]
        have hnn : ∀ k ∈ Finset.range (K + 1),
            0 ≤ s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ) := by
          intro k hk
          exact sub_nonneg.mpr (Real.rpow_le_rpow (hs0 k) (hmono k)
            (by norm_num : (0 : ℝ) ≤ 3 / 2))
        have hEnn : ENNReal.ofReal (s 0 ^ (3 / 2 : ℝ)) +
            ∑ k ∈ Finset.range (K + 1),
              ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ))
            = ENNReal.ofReal (s (K + 1) ^ (3 / 2 : ℝ)) := by
          have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (K + 1),
              (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) :=
            Finset.sum_nonneg hnn
          rw [← ENNReal.ofReal_sum_of_nonneg hnn,
            ← ENNReal.ofReal_add (Real.rpow_nonneg (hs0 0) _) hsum_nonneg]
          congr 1
          exact trkM7_telescope_real (K + 1)
        rw [← Finset.sum_range_succ, hEnn]
        have h1 : ENNReal.ofReal (s (K + 1) ^ (3 / 2 : ℝ)) =
            (ENNReal.ofReal (s (K + 1))) ^ (3 / 2 : ℝ) :=
          (ENNReal.ofReal_rpow_of_nonneg (hs0 (K + 1)) (by norm_num)).symm
        rw [h1]
        exact ENNReal.rpow_le_rpow (hdom (K + 1) le_rfl hmem) (by norm_num)
      · -- new term vanishes; invoke IH on K
        rw [Finset.sum_range_succ, Set.indicator_of_notMem hmem, mul_zero, add_zero]
        refine ih (fun k hk => hnest k (by omega)) ω ?_
        intro k hk hkω
        exact hdom k (by omega) hkω

/-- Integrated telescoping bound for nested measurable sets. -/
lemma trkM7_telescope_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ≥0∞} {s : ℕ → ℝ} {F : ℕ → Set Ω} {K : ℕ}
    (hs0 : ∀ k, 0 ≤ s k) (hmono : ∀ k, s k ≤ s (k + 1))
    (hF_meas : ∀ k ≤ K, MeasurableSet (F k))
    (hnest : ∀ k < K, F (k + 1) ⊆ F k)
    (hS : ∀ᵐ ω ∂P, ∀ k ≤ K, ω ∈ F k → ENNReal.ofReal (s k) ≤ S ω) :
    ENNReal.ofReal (s 0 ^ (3 / 2 : ℝ)) * P (F 0) +
      ∑ k ∈ Finset.range K,
        ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) * P (F (k + 1))
      ≤ ∫⁻ ω, S ω ^ (3 / 2 : ℝ) ∂P := by
  let g0 : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (s 0 ^ (3 / 2 : ℝ)) * (F 0).indicator (fun _ => (1 : ℝ≥0∞)) ω
  let gk : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) *
      (F (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω
  have hpt : ∀ᵐ ω ∂P, g0 ω + ∑ k ∈ Finset.range K, gk k ω ≤ S ω ^ (3 / 2 : ℝ) := by
    filter_upwards [hS] with ω hω
    exact trkM7_telescope_pointwise hs0 hmono hnest ω hω
  have hg0_meas : Measurable g0 := by
    have hF0 : MeasurableSet (F 0) := hF_meas 0 (Nat.zero_le K)
    exact measurable_const.mul (Measurable.indicator measurable_const hF0)
  have hgk_meas : ∀ k ∈ Finset.range K, Measurable (gk k) := by
    intro k hk
    have hkK : k + 1 ≤ K := by
      have := Finset.mem_range.mp hk
      omega
    exact measurable_const.mul (Measurable.indicator measurable_const (hF_meas (k + 1) hkK))
  have hI0 : ∫⁻ ω, g0 ω ∂P = ENNReal.ofReal (s 0 ^ (3 / 2 : ℝ)) * P (F 0) := by
    have hF0 : MeasurableSet (F 0) := hF_meas 0 (Nat.zero_le K)
    calc ∫⁻ ω, g0 ω ∂P
        = ENNReal.ofReal (s 0 ^ (3 / 2 : ℝ)) *
            ∫⁻ ω, (F 0).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (s 0 ^ (3 / 2 : ℝ)) * P (F 0) := by
          rw [lintegral_indicator hF0, setLIntegral_const, one_mul]
  have hIk : ∀ k ∈ Finset.range K,
      ∫⁻ ω, gk k ω ∂P =
        ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) * P (F (k + 1)) := by
    intro k hk
    have hkK : k + 1 ≤ K := by
      have := Finset.mem_range.mp hk
      omega
    have hFk : MeasurableSet (F (k + 1)) := hF_meas (k + 1) hkK
    calc ∫⁻ ω, gk k ω ∂P
        = ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) *
            ∫⁻ ω, (F (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) * P (F (k + 1)) := by
          rw [lintegral_indicator hFk, setLIntegral_const, one_mul]
  have hInt : ∫⁻ ω, (g0 ω + ∑ k ∈ Finset.range K, gk k ω) ∂P =
      ENNReal.ofReal (s 0 ^ (3 / 2 : ℝ)) * P (F 0) +
        ∑ k ∈ Finset.range K,
          ENNReal.ofReal (s (k + 1) ^ (3 / 2 : ℝ) - s k ^ (3 / 2 : ℝ)) * P (F (k + 1)) := by
    have hsum_meas : Measurable (fun ω => ∑ k ∈ Finset.range K, gk k ω) :=
      Finset.measurable_sum _ fun k hk => hgk_meas k hk
    rw [lintegral_add_left' hg0_meas.aemeasurable, hI0]
    congr 1
    rw [lintegral_finsetSum _ fun k hk => hgk_meas k hk]
    exact Finset.sum_congr rfl fun k hk => hIk k hk
  have hmono_int : ∫⁻ ω, (g0 ω + ∑ k ∈ Finset.range K, gk k ω) ∂P ≤
      ∫⁻ ω, S ω ^ (3 / 2 : ℝ) ∂P := lintegral_mono_ae hpt
  rw [hInt] at hmono_int
  exact hmono_int

end VPFPChaos.Tracking.M7
