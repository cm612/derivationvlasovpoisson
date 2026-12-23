module

public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.CutoffKernel
public import CoulombCutoff.Long.S1Intro.VacuumAux

/-!
# Sharpness of the trajectory estimate: the pieces of the proof (rev3 §6.2, L2144-2180; B.6.7)

`trajectory_cluster_events` is glued from four statements. With `ε = cutoffScale β N`,
`η = etaScale β N`, `u = ε³η³`, `t_k = ε/(η√k)`, `x = (k-1)/(10√k)`:

* `sharpCluster`: the cluster event of the paper for a `k`-set `S`, with root `p` and displaced
  particle `q` (`p, q ∈ S`, `p ≠ q`);
* `SharpClusterLower`: its probability is at least `c u^{k-1}`;
* `SharpClusterPair`: the intersection of the clusters of `S ≠ S'` costs `u^{2k-2}` if `S, S'` are
  disjoint and `u^{2k-j-1}` if they share `j ≥ 1` indices;
* `SharpDeterministic`: on the cluster, if all particles stay within `x η` of their characteristics,
  the error `sharpRem` of the force of the particles outside `S` is at least `(k-1) η/(25√k)`;
* `SharpRemMean`: the conditional expectation of `sharpRem`, given the marks in `S`, is at most
  `C τ (η + √ε + k/N)`.

Glue: `E_S` is the intersection of the cluster with the event `{ℰ_N > x η}` itself. The inclusion is
trivial, the overlaps are bounded by those of the clusters. The probability is at least half that of
the cluster, by Markov's inequality conditionally on the marks in `S` (`t_k ≤ η`, since
`ε ≤ η²` for `β ≥ 1/2`).

Differences from the paper: the event `E_S` (the paper intersects with a conditional good event);
`ε/(ε + r)³ ≤ √ε r^{-5/2}` replaces the bound `O(ε|log ε|)` by `O(√ε)`, which is enough.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The cluster event (rev3 L2144-2149): the root mark `p` lies in the ball of radius `r` about `z₀`;
relative to it the marks `i ∈ S`, `i ≠ p`, are within `δ ε` in position of `0` (of `2 ε e` for
`i = q`) and within `δ η` in velocity of `0`. -/
def sharpCluster (z₀ : Phase) (r δ ε η : ℝ) (e : Pos) {N : ℕ} (S : Finset (Fin N)) (p q : Fin N) :
    Set (Config N) :=
  {Z | Z p ∈ Metric.closedBall z₀ r ∧ ∀ i ∈ S, i ≠ p →
    ‖(Z i).1 - (Z p).1 - (if i = q then (2 * ε) • e else 0)‖ ≤ δ * ε ∧
      ‖(Z i).2 - (Z p).2‖ ≤ δ * η}

/-- The error at time `t` of the force on particle `q` by the particles outside `S`, along the
characteristics, and the cost of the return to the actual positions (rev3 L2163-2174). -/
noncomputable def sharpIntegrand (ω : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (Kε : Pos → Pos) (CK ε : ℝ) {N : ℕ} (S : Finset (Fin N)) (q : Fin N) (Z : Config N)
    (t : ℝ) : ℝ :=
  ‖(N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z q)).1 - (φ t 0 (Z j)).1) -
      selfField ω f t (φ t 0 (Z q)).1‖ +
    CK * ((N : ℝ)⁻¹ * ∑ j ∈ Sᶜ, ε / (ε + ‖(φ t 0 (Z q)).1 - (φ t 0 (Z j)).1‖) ^ 3)

/-- `∫_0^τ` of `sharpIntegrand` (as a lower integral, no junk value). -/
noncomputable def sharpRem (ω : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (Kε : Pos → Pos) (CK ε τ : ℝ) {N : ℕ} (S : Finset (Fin N)) (q : Fin N) (Z : Config N) :
    ENNReal :=
  ∫⁻ t in Set.Icc (0 : ℝ) τ, ENNReal.ofReal (sharpIntegrand ω f φ Kε CK ε S q Z t)

/-- Probability of the cluster event (rev3 L2149): at least `c (ε³η³)^{k-1}`. -/
def SharpClusterLower : Prop :=
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ k : ℕ, 2 ≤ k →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ z₀ : Phase, ∃ r c h₀ : ℝ, 0 < r ∧ 0 < c ∧ 0 < h₀ ∧
    ∀ N : ℕ, ∀ S : Finset (Fin N), S.card = k → ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    ∀ ε η : ℝ, 0 < ε → ε ≤ h₀ → 0 < η → η ≤ h₀ → ∀ e : Pos, ‖e‖ = 1 →
      ENNReal.ofReal (c * (ε ^ 3 * η ^ 3) ^ (k - 1)) ≤
        initialLaw fin N (sharpCluster z₀ r δ ε η e S p q)

/-- Overlaps of two cluster events (rev3 L2176-2180). -/
def SharpClusterPair : Prop :=
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ k : ℕ, 2 ≤ k →
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, ∀ S S' : Finset (Fin N), S.card = k → S'.card = k → S ≠ S' →
    ∀ p ∈ S, ∀ q ∈ S, ∀ p' ∈ S', ∀ q' ∈ S', ∀ z₀ : Phase, ∀ r δ ε η : ℝ, 0 ≤ δ → δ ≤ 1 →
    0 < ε → 0 < η → ∀ e : Pos, ‖e‖ = 1 →
      (initialLaw fin N
        (sharpCluster z₀ r δ ε η e S p q ∩ sharpCluster z₀ r δ ε η e S' p' q')).toReal ≤
      C * (if S ∩ S' = ∅ then (ε ^ 3 * η ^ 3) ^ (2 * k - 2)
        else (ε ^ 3 * η ^ 3) ^ (2 * k - (S ∩ S').card - 1))

/-- The deterministic part (rev3 L2150-2174): on the cluster with `δ = 1/200`, if every particle
stays within `(k-1)/(10√k) η` of its characteristic on `[0, T]`, the remaining force error on `q` up
to `t_k = ε/(η√k)` is at least `(k-1)/(25√k) η`. -/
def SharpDeterministic : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ C₀ : ℝ,
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ k : ℕ, 2 ≤ k →
  ∃ CK : ℝ, 0 ≤ CK ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ S : Finset (Fin N), S.card = k → ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    ∀ z₀ : Phase, ∀ r : ℝ, ∀ e : Pos, ‖e‖ = 1 →
    ∀ Z₀ ∈ sharpCluster z₀ r (1 / 200) (cutoffScale β N) (etaScale β N) e S p q,
      (∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤
        ((k : ℝ) - 1) / (10 * Real.sqrt k) * etaScale β N) →
      ENNReal.ofReal (((k : ℝ) - 1) / (25 * Real.sqrt k) * etaScale β N) ≤
        sharpRem ω f φ Kε CK (cutoffScale β N)
          (cutoffScale β N / (etaScale β N * Real.sqrt k)) S q Z₀

/-- The conditional mean of the remaining force error, given the marks in `S` (rev3 L2163-2174), and
its measurability. -/
def SharpRemMean : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ C₀ : ℝ,
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ CK : ℝ, 0 ≤ CK →
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ S : Finset (Fin N), ∀ q ∈ S, ∀ τ ∈ Set.Icc (0 : ℝ) T,
      Measurable (sharpRem ω f φ Kε CK (cutoffScale β N) τ S q) ∧
      ∀ Z : Config N,
        ∫⁻ Z', sharpRem ω f φ Kε CK (cutoffScale β N) τ S q (S.piecewise Z Z')
            ∂(initialLaw fin N) ≤
          ENNReal.ofReal (C * τ * (etaScale β N + Real.sqrt (cutoffScale β N) + S.card / N))

end CoulombCutoff
