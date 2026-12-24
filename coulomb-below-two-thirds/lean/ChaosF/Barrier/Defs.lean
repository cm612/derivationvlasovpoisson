module

public import ChaosF.Setting.General

/-! # Section 13: definitions of the barrier proof (B1, B3, B4, B5)

Statements of the plan `harness/blueprint/lean/BarrierProofs.lean`, copied verbatim.  This file does not import `ChaosF.Final.Barrier`
(the frozen file will import the `ChaosF.Barrier.*` files).  `barrierForce`, `LikelihoodTail` and `TimesToZero` are defined there and are
therefore NOT available in this file.
-/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ## B1. The configurations -/

/-- The launch of the exterior labels `X` (a finset): speeds, hole around `x₀`, spacing, the two sums (L13242-13250). -/
structure ExteriorStart {N : ℕ} (X : Finset (Fin N)) (n : ℝ) (x₀ : Pos) (R Rh w C₁ : ℝ) (Z : Config N) : Prop where
  speed : ∀ i ∈ X, ‖(Z i).2‖ ≤ w
  hole : ∀ i ∈ X, 4 * Rh ≤ ‖(Z i).1 - x₀‖
  spacing : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 4 * R ≤ ‖(Z i).1 - (Z j).1‖
  sum_one : ∑ i ∈ X, (‖(Z i).1 - x₀‖ ^ 2)⁻¹ ≤ C₁ * n
  sum_two : ∑ i ∈ X, ∑ j ∈ X.erase i, (‖(Z i).1 - (Z j).1‖ ^ 2)⁻¹ ≤ C₁ * n ^ 2

/-- The launch of the `2k` designated labels: `P` near `x₀ + (3ℓ/2)e`, `M` near `x₀ - (3ℓ/2)e`, speeds at most one (L13224-13228). -/
structure ClusterStart {N : ℕ} (P M : Finset (Fin N)) (x₀ e : Pos) (ℓ δ : ℝ) (Z : Config N) : Prop where
  plus : ∀ i ∈ P, ‖(Z i).1 - (x₀ + (3 * ℓ / 2) • e)‖ ≤ δ * ℓ ∧ ‖(Z i).2‖ ≤ 1
  minus : ∀ i ∈ M, ‖(Z i).1 - (x₀ - (3 * ℓ / 2) • e)‖ ≤ δ * ℓ ∧ ‖(Z i).2‖ ≤ 1

/-! ## B3. The single-label terms (L13189-13205, thermal L13392-13403) -/

/-- `L_i = log f_0(z_0) - log f_t(z)`. -/
noncomputable def labelLog (f : ℝ → Phase → ℝ) (t : ℝ) (z₀ z : Phase) : ℝ := Real.log (f 0 z₀) - Real.log (f t z)

/-- The two bounds with exponent `θ`: along any path `(X,V)` with acceleration `F` and speeds `≤ W`,
`|L(t)| ≤ C (1+W)^{θ-1} (t + ∫_0^t |F|)`; from launches with `|x_0| ≤ 8`, `|v_0| ≤ 1`: `L ≥ c|v|^θ - C`. -/
structure LabelBounds (θ : ℕ) (T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  upper : ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ → Phase) (F : ℝ → Pos) (W t : ℝ), 0 ≤ t → t ≤ T → Continuous F → 0 ≤ W →
    (∀ u ∈ Icc 0 t, HasDerivAt z ((z u).2, F u) u ∧ ‖(z u).2‖ ≤ W) →
    |labelLog f t (z 0) (z t)| ≤ C * (1 + W) ^ (θ - 1) * (t + ∫ u in (0 : ℝ)..t, ‖F u‖)
  lower : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z₀ z : Phase, ‖z₀.1‖ ≤ 8 → ‖z₀.2‖ ≤ 1 →
    c * ‖z.2‖ ^ θ - C ≤ labelLog f t z₀ z

/-! ## B4. Probabilities (L13244-13262, L13344-13352) -/

/-- What is used of `f_0`: continuous, positive, a probability density, exponential upper bound. -/
structure LaunchDensity (g : Phase → ℝ) : Prop where
  cont : Continuous g
  pos : ∀ z, 0 < g z
  integrable : Integrable g volume
  mass : ∫ z, g z = 1
  decay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : Phase, g z ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))

noncomputable def launchLaw (g : Phase → ℝ) : Measure Phase := volume.withDensity fun z => ENNReal.ofReal (g z)

/-- The pair event for labels `i ≠ j`: `|x_i| ≤ 1`, `r ≤ |x_i - x_j| ≤ 2r`, speeds `≤ 1`, the others exterior around `x_i`. -/
def PairStart {N : ℕ} (i j : Fin N) (r R Rh w C₁ : ℝ) (Z : Config N) : Prop :=
  ‖(Z i).1‖ ≤ 1 ∧ ‖(Z i).2‖ ≤ 1 ∧ ‖(Z j).2‖ ≤ 1 ∧ r ≤ ‖(Z i).1 - (Z j).1‖ ∧ ‖(Z i).1 - (Z j).1‖ ≤ 2 * r ∧
    ExteriorStart ({i, j} : Finset (Fin N))ᶜ N (Z i).1 R Rh w C₁ Z

/-! ## B5. The two tails for general sequences -/

/-- The number of designated labels `m = 2⌈B μ⌉`. -/
noncomputable def halfSize (B : ℝ) (μ : ℕ → ℝ) (N : ℕ) : ℕ := ⌈B * μ N⌉₊

/-- `t_N = c₀ ε/S`, `S = √(m q/ε)`. -/
noncomputable def clusterTime (c₀ B : ℝ) (μ ε : ℕ → ℝ) (N : ℕ) : ℝ :=
  c₀ * ε N / Real.sqrt (2 * halfSize B μ N / N / ε N)

/-- The scales of the cluster construction.  `R_* = N^{-1/3}`, `w = (log N)²`. -/
structure ClusterScales (θ : ℕ) (p ε μ R : ℕ → ℝ) : Prop where
  p_pos : ∀ N, 0 < p N
  eps_pos : ∀ N, 1 ≤ N → 0 < ε N
  mu_one : ∀ N, 1 ≤ N → 1 ≤ μ N
  R_pos : ∀ N, 1 ≤ N → 0 < R N
  R_le : ∀ N : ℕ, 1 ≤ N → R N ≤ (N : ℝ) ^ (-(1 / 3 : ℝ))
  gain : ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 1 ≤ N → κ * p N ≤ μ N * Real.sqrt (μ N / (N * ε N)) ^ θ
  speed : Tendsto (fun N : ℕ => μ N / (N * ε N)) atTop atTop
  mu_small : Tendsto (fun N : ℕ => μ N / N) atTop (𝓝 0)
  eps_small : Tendsto (fun N : ℕ => ε N * (N : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0)
  R_small : Tendsto (fun N : ℕ => N * R N ^ 3) atTop (𝓝 0)
  cost : Tendsto (fun N : ℕ => N * (ε N / Real.sqrt (μ N / (N * ε N))) * (Real.log N ^ 2) ^ (θ - 1) / p N) atTop (𝓝 0)
  drift : Tendsto (fun N : ℕ => ε N / Real.sqrt (μ N / (N * ε N)) * Real.log N ^ 2 / R N) atTop (𝓝 0)
  accel_far : Tendsto (fun N : ℕ => (ε N / Real.sqrt (μ N / (N * ε N))) ^ 2 * (N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 3) atTop (𝓝 0)
  accel_near : Tendsto (fun N : ℕ => (ε N / Real.sqrt (μ N / (N * ε N))) ^ 2 * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)) / R N) atTop (𝓝 0)
  exterior_speed : Tendsto (fun N : ℕ => ε N / Real.sqrt (μ N / (N * ε N)) *
    ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R N ^ 2 + μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)))) atTop (𝓝 0)

end ChaosF.BarrierProofs
