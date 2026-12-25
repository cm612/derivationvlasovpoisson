module

public import RieszChaos.Estimates.MidScaleRelationsB

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos
/-- A compact shell-exponent family with all fixed-scale hypotheses and the
stronger uniform-threshold `≪` relations. -/
structure ShellMidScaleData (K : Set ℝ) (sc : ℝ → MidScales)
    extends UniformMidScaleRelations K sc where
  compact : IsCompact K
  d_nonneg : ∀ z ∈ K, 0 ≤ (sc z).d
  d_lt_half : ∀ z ∈ K, (sc z).d < 1 / 2
  r_power : ∀ z ∈ K, IsPowerScale (sc z).r
  h_power : ∀ z ∈ K, IsPowerScale (sc z).h
  c_power : ∀ z ∈ K, IsPowerScale (sc z).c
  B_power : ∀ z ∈ K, IsPowerScale (sc z).B
  L_power : ∀ z ∈ K, IsPowerScale (sc z).L
  e_power : ∀ z ∈ K, IsPowerScale (sc z).e
  nu_power : ∀ z ∈ K, IsPowerScale (sc z).nu
  positive_lengths : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
    0 < (sc z).r N ∧ 0 < (sc z).h N ∧ 0 < (sc z).c N ∧
      0 < (sc z).B N ∧ 0 < (sc z).L N ∧ 0 < (sc z).e N ∧ 0 < (sc z).nu N
  r_le_h : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, (sc z).r N ≤ (sc z).h N
  H_ge_one : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, 1 ≤ (sc z).H N
  /-- A uniform polynomial lower bound for every length, used when summing
  dyadic shells independently of `z`. -/
  uniform_power_lower : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
    (N : ℝ) ^ (-C) ≤ (sc z).r N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).h N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).c N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).B N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).L N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).e N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).nu N


end RieszChaos
