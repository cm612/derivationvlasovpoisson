import ChaosF.Final.Barrier

/-! # Plan of the proof of Section 13 (package P12).  NOT part of the library: every lemma below is to be proved in `ChaosF/Barrier/*.lean`,
namespace `ChaosF.BarrierProofs`, with literally the same statement (repairs allowed, with a "Correction" in the docstring and a line of report).

One dynamical lemma covers the two constructions of the paper: `2k` particles near the two ends of a segment of length `3ℓ`;
`ℓ = ε` for the cluster (case `β ≤ 1+2a`), `k = 1`, `3ℓ =` the separation, for the pair.  An exponent `θ ∈ {1,2}` covers the bounded score
(`θ = 1`: gain `c|V| - C`) and the Maxwellian one (`θ = 2`: gain `c|V|² - C`).  -/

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

/-! ## B2. Dynamics (L13263-13300, L13325-13342) -/

open Classical in
/-- Packing: points of `X` with mutual distance `≥ R` have `∑_j |x_i - x_j|^{-2} ≤ C n^{1/3} R^{-2}`, `card X ≤ n` (split at distance
`n^{1/3}R`; inside, dyadic shells and the volume bound for disjoint balls; outside, trivially). -/
theorem packing_sum : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (X : Finset ι) (x : ι → Pos) (R : ℝ), 0 < R →
    (∀ i ∈ X, ∀ j ∈ X, i ≠ j → R ≤ ‖x i - x j‖) → ∀ i ∈ X, ∀ n : ℝ, 1 ≤ n → (X.card : ℝ) ≤ n →
      ∑ j ∈ X.filter (· ≠ i) , (‖x i - x j‖ ^ 2)⁻¹ ≤ C * n ^ (1 / 3 : ℝ) / R ^ 2 := by
  sorry

/-- The bootstrap.  `K = barrierForce σ ζ ε`, `0 ≤ ε ≤ ℓ`, and either `k = 1` (no particle in the same cluster) or `ℓ = ε` (then
`|K(x)| ≤ ε^{-2} (4δ)^{1-σ}` inside one cluster).  Work up to the first time at which a designated label has moved `δℓ` or an exterior
one `R`. -/
theorem cluster_dynamics (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) :
    ∃ δ c₀ c C : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ 0 < c₀ ∧ 0 < c ∧ 0 < C ∧ ∀ C₁ : ℝ, 1 ≤ C₁ → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ (N k : ℕ) (P M X : Finset (Fin N)) (x₀ e : Pos) (ε ℓ R Rh w τ : ℝ),
        1 ≤ k → P.card = k → M.card = k → Disjoint P M → X = (P ∪ M)ᶜ → ‖e‖ = 1 →
        0 ≤ ε → ε ≤ ℓ → 0 < ℓ → (k = 1 ∨ ℓ = ε) → ℓ ≤ Rh → 0 < R → R ≤ Rh → Rh ≤ 1 → 1 ≤ w → 0 ≤ τ → τ ≤ 1 →
        τ ^ 2 * (2 * k / N) ≤ c₀ ^ 2 * ℓ ^ 3 → τ ≤ κ * ℓ → τ * w ≤ κ * R →
        τ ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * k / N / Rh ^ 2) ≤ κ * R →
        ∀ (Z : Config N) (γ : ℝ → Config N), General.IsEntire (barrierForce σ ζ ε) Z γ →
          ClusterStart P M x₀ e ℓ δ Z → ExteriorStart X N x₀ R Rh w C₁ Z →
          (∀ i ∈ P ∪ M, c * (2 * k / N) * τ / ℓ ^ 2 - 2 ≤ ‖(γ τ i).2‖) ∧
          (∑ i ∈ X, ∫ u in (0 : ℝ)..τ, ‖CoulombCutoff.particleForce (barrierForce σ ζ ε) (γ u) i‖ ≤ C * C₁ * (N + 2 * k) * τ) ∧
          ∀ i ∈ X, ∀ u ∈ Icc 0 τ,
            ‖(γ u i).2‖ ≤ w + C * τ * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * k / N / Rh ^ 2) := by
  sorry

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

/-- `d/du log f_u(z_u) = (F - E)·∇_v log f`, bounded score and field; exponential upper bound and positivity on compact sets. -/
theorem labelBounds_chaos {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) : LabelBounds 1 T f := by
  sorry

/-- The same with `∇_v log f = -γ v + O(1)`; `log f_t(x,v) ≤ C - c|v|²` by integration from `v = 0`. -/
theorem labelBounds_thermal {γ T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hγ : 0 < γ) (hf : ThermalData γ T pad C₀ c₀ f) :
    LabelBounds 2 T f := by
  sorry

/-- `Λ_t(Z) = ∑_i L_i` on the good set (`flow (-t) (flow t Z) = Z` by `flow_general`; positivity of `f`). -/
theorem likelihood_eq_sum (K : Pos → Pos) (hK : General.FlowKernel K) (N : ℕ) (hN : 1 ≤ N) (f : ℝ → Phase → ℝ) (t : ℝ)
    (h0 : ∀ z, 0 < f 0 z) (ht : ∀ z, 0 < f t z) (Z : Config N) (hZ : Z ∈ General.goodInitial K) :
    General.likelihood K f t Z = ∑ i, labelLog f t (Z i) (General.flow K t Z i) := by
  sorry

/-! ## B4. Probabilities (L13244-13262, L13344-13352) -/

/-- What is used of `f_0`: continuous, positive, a probability density, exponential upper bound. -/
structure LaunchDensity (g : Phase → ℝ) : Prop where
  cont : Continuous g
  pos : ∀ z, 0 < g z
  integrable : Integrable g volume
  mass : ∫ z, g z = 1
  decay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : Phase, g z ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))

noncomputable def launchLaw (g : Phase → ℝ) : Measure Phase := volume.withDensity fun z => ENNReal.ofReal (g z)

/-- The exterior event, for `n ≤ N` labels, uniformly in the centre.  Without conditional laws: let `G_n` be the event (speed, hole, spacing).
Integrating the last label, `P(G_{n+1}) ≥ (1-η) P(G_n)`; hence `P(G_n) ≥ (1-η)^n ≥ e^{-2nη}`.  Integrating out label `i` (resp. `i, j`),
`E[1_{G_n} |x_i-x₀|^{-2}] ≤ C P(G_{n-1}) ≤ 2C P(G_n)`, resp. `4C P(G_n)` for the pairs; Markov with `C₁` large keeps half of `P(G_n)`. -/
theorem exterior_probability (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ C₁ C c : ℝ, 1 ≤ C₁ ∧ 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (N : ℝ) (x₀ : Pos) (R Rh w : ℝ), (n : ℝ) ≤ N → 0 < R → R ≤ Rh → 0 ≤ w →
      C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)) ≤ 1 / 2 →
      MeasurableSet {Y : Config n | ExteriorStart Finset.univ N x₀ R Rh w C₁ Y} ∧
      ENNReal.ofReal (1 / 2 * Real.exp (-(2 * n * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)))))) ≤
        (Measure.pi fun _ : Fin n => launchLaw g) {Y : Config n | ExteriorStart Finset.univ N x₀ R Rh w C₁ Y} := by
  sorry

/-- One designated mark in a small ball. -/
theorem ball_probability (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ c : ℝ, 0 < c ∧ ∀ (y : Pos) (ρ : ℝ), ‖y‖ ≤ 6 → 0 < ρ → ρ ≤ 1 →
      ENNReal.ofReal (c * ρ ^ 3) ≤ launchLaw g {z | ‖z.1 - y‖ ≤ ρ ∧ ‖z.2‖ ≤ 1} := by
  sorry

/-- The cluster event with `x₀ = 0`: the first `k` labels in `P`, the next `k` in `M`, the others exterior (product structure over
`Fin N ≃ Fin (2k) ⊕ Fin (N-2k)`). -/
theorem cluster_event_probability (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ C₁ C c : ℝ, 1 ≤ C₁ ∧ 0 < C ∧ 0 < c ∧ ∀ (N k : ℕ) (e : Pos) (ℓ δ R Rh w : ℝ), 2 * k ≤ N → ‖e‖ = 1 → 0 < ℓ → ℓ ≤ 1 → 0 < δ → δ ≤ 1 →
      0 < R → R ≤ Rh → 0 ≤ w → C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w)) ≤ 1 / 2 →
      ∃ P M : Finset (Fin N), P.card = k ∧ M.card = k ∧ Disjoint P M ∧
        MeasurableSet {Z : Config N | ClusterStart P M 0 e ℓ δ Z ∧ ExteriorStart (P ∪ M)ᶜ N 0 R Rh w C₁ Z} ∧
        ENNReal.ofReal ((c * (δ * ℓ) ^ 3) ^ (2 * k) *
            (1 / 2 * Real.exp (-(2 * N * (C * (Rh ^ 3 + N * R ^ 3 + Real.exp (-c * w))))))) ≤
          (Measure.pi fun _ : Fin N => launchLaw g) {Z | ClusterStart P M 0 e ℓ δ Z ∧ ExteriorStart (P ∪ M)ᶜ N 0 R Rh w C₁ Z} := by
  sorry

/-- The pair event for labels `i ≠ j`: `|x_i| ≤ 1`, `r ≤ |x_i - x_j| ≤ 2r`, speeds `≤ 1`, the others exterior around `x_i`. -/
def PairStart {N : ℕ} (i j : Fin N) (r R Rh w C₁ : ℝ) (Z : Config N) : Prop :=
  ‖(Z i).1‖ ≤ 1 ∧ ‖(Z i).2‖ ≤ 1 ∧ ‖(Z j).2‖ ≤ 1 ∧ r ≤ ‖(Z i).1 - (Z j).1‖ ∧ ‖(Z i).1 - (Z j).1‖ ≤ 2 * r ∧
    ExteriorStart ({i, j} : Finset (Fin N))ᶜ N (Z i).1 R Rh w C₁ Z

/-- `P(⋃_{i<j} PairStart) ≥ c N² r³` when `N² R³ ≤ 1` and `Rh³ N ≤ 1`: the events are disjoint for `r < R` and `r < Rh`. -/
theorem pair_event_probability (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ C₁ c w₀ : ℝ, 1 ≤ C₁ ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (r R Rh w : ℝ), N₀ ≤ N → 2 ≤ N → 0 < r → r < R → R ≤ Rh →
      N ^ 2 * R ^ 3 ≤ 1 → N * Rh ^ 3 ≤ 1 → w₀ * Real.log N ≤ w →
      MeasurableSet {Z : Config N | ∃ i j, i < j ∧ PairStart i j r R Rh w C₁ Z} ∧
      ENNReal.ofReal (c * N ^ 2 * r ^ 3) ≤
        (Measure.pi fun _ : Fin N => launchLaw g) {Z | ∃ i j, i < j ∧ PairStart i j r R Rh w C₁ Z} := by
  sorry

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

theorem cluster_tail (θ : ℕ) (hθ : θ = 1 ∨ θ = 2) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T : ℝ) (hT : 0 < T)
    (f : ℝ → Phase → ℝ) (hf : LaunchDensity (f 0)) (hpos : ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z) (hL : LabelBounds θ T f)
    (p ε μ R : ℕ → ℝ) (hs : ClusterScales θ p ε μ R) (A : ℝ) (hA : 0 < A) :
    ∃ (c₀ B C : ℝ) (N₀ : ℕ), 0 < c₀ ∧ 1 ≤ B ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (barrierForce σ ζ (ε N)) f (clusterTime c₀ B μ ε N) (A * p N)
        (Real.exp (-(C * (1 + μ N * (Real.log N + |Real.log (ε N)|) + N ^ 2 * R N ^ 3)))) := by
  sorry

/-- The pair: `r = c₂/(N P)`, `t = c₀ r^{3/2} √N`, `p = √P^θ` (`P = p²` for `θ = 1`, `P = p` for `θ = 2`). -/
theorem pair_tail (θ : ℕ) (hθ : θ = 1 ∨ θ = 2) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T : ℝ) (hT : 0 < T)
    (f : ℝ → Phase → ℝ) (hf : LaunchDensity (f 0)) (hpos : ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z) (hL : LabelBounds θ T f)
    (P ε : ℕ → ℝ) (hP : ∀ N, 0 < P N) (hPlim : Tendsto P atTop atTop) (hε : ∀ N, 0 ≤ ε N)
    (hεlim : Tendsto (fun N : ℕ => ε N * N * P N) atTop (𝓝 0))
    (hcost : Tendsto (fun N : ℕ => (Real.log N ^ 2) ^ (θ - 1) / P N) atTop (𝓝 0)) (A : ℝ) (hA : 0 < A) :
    ∃ (c₀ c₂ c : ℝ) (N₀ : ℕ), 0 < c₀ ∧ 0 < c₂ ∧ 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (barrierForce σ ζ (ε N)) f (c₀ * (c₂ / (N * P N)) ^ (3 / 2 : ℝ) * Real.sqrt N) (A * Real.sqrt (P N) ^ θ)
        (c * (N : ℝ)⁻¹ * P N ^ (-3 : ℤ)) := by
  sorry

/-! ## B6. Conclusions: the six frozen theorems, only arithmetic of exponents

* `tail_barrier`, `β ≤ 1+2a`: `μ = N^b`, `b = (2a+1-β)/3`, `R = N^{-γs}`, `γs ≤ 2/3`, `1/3 < γs < d`, `2 - 3γs ≤ b`, `d = (4β+a-1)/3`
  (`3(2-3d-b) = 8-11β-5a < 0`); `β > 1+2a`: `pair_tail`, `P = p²`.  Times: strictly decreasing for `N ≥ 1` because `ε^{3/2} N^{1/2}` is and `⌈Bμ⌉` is not decreasing.
* `tail_barrier_pair`: `pair_tail`, `P = p²`.  * `tail_barrier_at_q`: `μ = p^{2/3} + 1`, `R = N^{-2/3}`.
* `gaussian_barrier`: `b = (a+1-β)/2`, `d = (5β+a-1)/4`; pair with `P = p`.  * `gaussian_barrier_at_q`: `μ = √p + 1`, `R = N^{-2/3}`. -/

end ChaosF.BarrierProofs
