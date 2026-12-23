module

public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.CutoffKernel
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Long.S6Visits.SharpnessGlue
public import CoulombCutoff.Long.S6Visits.SharpnessMean
public import CoulombCutoff.Long.S6Visits.SharpnessDet

/-!
# Sharpness of the trajectory estimate (rev3 §6.2, `eq:lower`)

Realises `eq:lower` of rev3 §6.2 (L2135-2184; node B.6.7, R3.6.7): for every fixed integer `k ≥ 2` and
`N` large,
`ℙ(ℰ_N > (k-1)/(10 √k) · η) ≥ c_k N^k (ε³ η³)^{k-1}`, `ℰ_N = max_i sup_{t ≤ T} d(Z_i(t), Z̄_i(t))`,
and its consequence "the prefactor in `eq:max` must grow at least as `√D` for large `D`"
(L2141-2142). The exponent `1 - (1 + 3β)(k-1)/2` printed at L2140 equals the exponent of
`N^k (ε³η³)^{k-1}` (Q24; arithmetic checked).

Lean form: the event `ℰ_N > x η` is `{Z₀ | ∃ i, ∃ t ∈ [0,T], x η < d(Z_i(t), Z̄_i(t))}` (a strict
supremum exceeds `x` iff some term does; no junk value of an unbounded supremum). `Z̄_i(t) =
φ_{t,0}(Z_i(0))`. The probability is `initialLaw` (an outer measure; the set is open in `Z₀` by
continuity of `Φ` and `φ`, hence measurable, so the lower bound is the printed one).
* `trajectory_lower_bound`: the printed bound, for every `K_ε` of the class `eq:core`, every flow
  and every characteristic family, `N ≥ N₀`;
* `trajectory_constant_lower_bound`: if for some solution the estimate `ℙ(ℰ_N > C η) ≤ C' N^{-D}`
  holds for all `K_ε`, `Φ` and all large `N`, with `D > (1 + 3β)(k-1)/2 - 1` for some `k ≥ 2`, then
  `C ≥ (k-1)/(10√k)`; choosing `k ≈ 2D/(1+3β)` gives `C ≳ √D`.

Reading of the printed statement: the lower bound needs no dispersion hypothesis (the argument
only uses the reference characteristics on the short time `t_k = ε/(η√k)`), so `β ∈ [1/2, 14/25]`
and no `DispersionHyp`; the constant `c_k` and the threshold `N₀` depend on `ω, T, β, k, C₀` and
the datum and are chosen before the solution (a sign `ω = -1` changes the direction of the force
but not the estimate, Q24). `f_in` is bounded below on a ball (it has integral one and is continuous).

Proof status: `trajectory_lower_bound` is proved from the leaf `trajectory_cluster_events` (the
cluster events `E_S` of the paper: probability `≥ c u^{k-1}` and total overlap
`≤ C (N^{2k} u^{2k-2} + ∑_{1 ≤ j < k} N^{2k-j} u^{2k-j-1})`) by Bonferroni
(`visitSharp_bonferroni`), `N² u ≤ N^{-1/4}` (`visitSharp_N2u_le`) and
`binom(N, k) ≥ (N/2)^k/k!`, which uses `trajectory_cluster_events`.
`trajectory_constant_lower_bound` is proved from `trajectory_lower_bound` by contraposition. It assumes
`4 ≤ C₀`, which was added by the orchestrator (DEVLOG). For `C₀` below the universal constant of
the class `eq:core` there is no cutoff kernel at all, so the hypothesis would be vacuous; with
`4 ≤ C₀` the class contains `maxCutoffKernel` (`maxCutoffKernel_isCutoffKernel`).

Main declarations: `trajectory_lower_bound`, `trajectory_constant_lower_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Bonferroni's inequality `ℙ(⋃ E_i) ≥ ∑ ℙ(E_i) - ∑_{i ≠ j} ℙ(E_i ∩ E_j)` for finitely many
measurable events (auxiliary to B.6.7; from `1_{⋃} ≥ c - c(c-1)` for the count `c` of events holding). -/
theorem visitSharp_bonferroni {X ι : Type*} [MeasurableSpace X] [DecidableEq ι] (μ : Measure X)
    [IsProbabilityMeasure μ] (s : Finset ι) (E : ι → Set X) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    ∑ i ∈ s, μ.real (E i) - ∑ i ∈ s, ∑ j ∈ s.erase i, μ.real (E i ∩ E j) ≤
      μ.real (⋃ i ∈ s, E i) := by
  classical
  have hU : MeasurableSet (⋃ i ∈ s, E i) :=
    Finset.measurableSet_biUnion s hE
  have hpt : ∀ x : X, ∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) x -
      ∑ i ∈ s, ∑ j ∈ s.erase i, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) x ≤
      (⋃ i ∈ s, E i).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    set a : ι → ℝ := fun i => (E i).indicator (fun _ => (1 : ℝ)) x with ha
    have ha01 : ∀ i, a i = 0 ∨ a i = 1 := by
      intro i; simp only [ha, Set.indicator]; split_ifs <;> simp
    have hprod : ∀ i j, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) x = a i * a j := by
      intro i j
      simp only [ha, Set.indicator, Set.mem_inter_iff]
      by_cases h1 : x ∈ E i <;> by_cases h2 : x ∈ E j <;> simp [h1, h2]
    simp only [hprod]
    have hsq : ∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j = (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i := by
      have h1 : ∀ i ∈ s, ∑ j ∈ s.erase i, a i * a j = a i * (∑ j ∈ s, a j) - a i * a i := by
        intro i hi
        rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hi, mul_sub]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
      have : ∀ i, a i * a i = a i := fun i => by rcases ha01 i with h | h <;> simp [h]
      simp [this]
    rw [hsq]
    set c := ∑ i ∈ s, a i with hc
    by_cases hx : x ∈ ⋃ i ∈ s, E i
    · rw [Set.indicator_of_mem hx]; nlinarith [sq_nonneg (c - 1)]
    · rw [Set.indicator_of_notMem hx]
      have : c = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [ha, Set.indicator]
        rw [if_neg]
        intro hxi; exact hx (Set.mem_biUnion hi hxi)
      rw [this]; simp
  have hint : ∀ t : Set X, MeasurableSet t → Integrable (t.indicator (fun _ => (1 : ℝ))) μ :=
    fun t ht => Integrable.indicator (MeasureTheory.integrable_const (1 : ℝ)) ht
  have e1 : ∫ x, ∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) x ∂μ = ∑ i ∈ s, μ.real (E i) := by
    rw [integral_finsetSum _ (fun i hi => hint _ (hE i hi))]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact integral_indicator_one (hE i hi)
  have e2 : ∫ x, ∑ i ∈ s, ∑ j ∈ s.erase i, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) x ∂μ =
      ∑ i ∈ s, ∑ j ∈ s.erase i, μ.real (E i ∩ E j) := by
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj =>
      hint _ ((hE i hi).inter (hE j (Finset.mem_of_mem_erase hj)))))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ (fun j hj =>
      hint _ ((hE i hi).inter (hE j (Finset.mem_of_mem_erase hj))))]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact integral_indicator_one ((hE i hi).inter (hE j (Finset.mem_of_mem_erase hj)))
  have e3 : ∫ x, (⋃ i ∈ s, E i).indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real (⋃ i ∈ s, E i) :=
    integral_indicator_one hU
  rw [← e1, ← e2, ← e3, ← integral_sub]
  · exact integral_mono (by
      exact (integrable_finsetSum _ (fun i hi => hint _ (hE i hi))).sub
        (integrable_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj =>
          hint _ ((hE i hi).inter (hE j (Finset.mem_of_mem_erase hj))))))) (hint _ hU) hpt
  · exact integrable_finsetSum _ (fun i hi => hint _ (hE i hi))
  · exact integrable_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj =>
      hint _ ((hE i hi).inter (hE j (Finset.mem_of_mem_erase hj)))))

/-- `N ε³ η³ ≤ 1/N` for `β ≥ 1/3`, `N ≥ 1`: `N u = N^{-(1 + 3β)/2 - 1/2 ...} ≤ N^{-1}` (auxiliary to B.6.7;
the paper's "`N² u ≪ 1`"). -/
theorem visitSharp_Nu_le {β : ℝ} (hβ : 1 / 2 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ≤ (N : ℝ)⁻¹ := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have e1 : cutoffScale β N ^ 3 = (N : ℝ) ^ (-3 * β) := by
    unfold cutoffScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; push_cast; congr 1; ring
  have e2 : etaScale β N ^ 3 = (N : ℝ) ^ (-(3 * (1 - β) / 2)) := by
    unfold etaScale cutoffScale
    have : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) := by
      rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hn0.le _),
      ← Real.rpow_mul hn0.le]
    push_cast; congr 1; ring
  have e3 : (N : ℝ) * ((N : ℝ) ^ (-3 * β) * (N : ℝ) ^ (-(3 * (1 - β) / 2))) =
      (N : ℝ) ^ (1 + (-3 * β + -(3 * (1 - β) / 2))) := by
    rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one]
  rw [e1, e2, e3, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

/-- `N² ε³ η³ ≤ N^{-1/4}` for `β ≥ 1/2`, `N ≥ 1` (auxiliary to B.6.7; the paper's `N² u ≪ 1`,
rev3 L2180): the exponent is `(1 - 3β)/2`. -/
theorem visitSharp_N2u_le {β : ℝ} (hβ : 1 / 2 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have e1 : cutoffScale β N ^ 3 = (N : ℝ) ^ (-3 * β) := by
    unfold cutoffScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; push_cast; congr 1; ring
  have e2 : etaScale β N ^ 3 = (N : ℝ) ^ (-(3 * (1 - β) / 2)) := by
    unfold etaScale cutoffScale
    have : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) := by
      rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hn0.le _),
      ← Real.rpow_mul hn0.le]
    push_cast; congr 1; ring
  rw [e1, e2, ← Real.rpow_add hn0, ← Real.rpow_natCast, ← Real.rpow_add hn0]
  refine Real.rpow_le_rpow_of_exponent_le hn ?_
  push_cast; linarith

/-- **Leaf of `trajectory_lower_bound`: the cluster events** (rev3 L2144-2180, R3.6.7; B.6.7): for
each `k`-set `S` of labels there is a measurable event `E_S ⊆ {ℰ_N > (k-1)/(10√k) η}` of probability
`≥ c u^{k-1}`, `u = ε³η³`, and the total pairwise overlap
`∑_{S ≠ S'} ℙ(E_S ∩ E_{S'}) ≤ C (N^{2k} u^{2k-2} + ∑_{1 ≤ j < k} N^{2k-j} u^{2k-j-1})`: the first term
is the cost of disjoint `S, S'` (two independent clusters), the others that of `j` common indices.

Informal proof (the paper's): `E_S` = "the first mark of `S` (in index order) lies in a ball where `f_in` is
bounded below on a slightly larger ball; relative to it, in units `ε` in space and `η` in velocity,
the next `k-2` marks lie within `δ` of `(0, 0)` and the last within `δ` of `(2 e₁, 0)`", intersected
with the conditional good event that the other particles' accumulated force error is `≤ (k-1)η/(25√k)`
up to `t_k = ε/(η√k)`. The marks have probability `≍ u^{k-1}` (product of `f_in` times volumes).
If `ℰ_N ≤ (k-1)η/(10√k)` failed to be exceeded, every position stays within `ε/10` of its reference
up to `t_k`, so the group of `k-1` particles sits at distance `≈ 2ε` from the last one and exerts
`≥ (7/4)(9/4)^{-3}(k-1)M` of acceleration along `ω e₁`; integrating over `t_k` (`M t_k = η/√k`) and
the bias `O(ε + k/N)`, variance `O(η²)` and `(C/N) ∑ ε/(ε + |X̄_i - X̄_j|)³` bounds of the remaining
force (Markov, conditional expectation `O(ε|log ε|)`, `t_k ≤ η`) contradict the small error; so the
event forces `ℰ_N > (k-1)η/(10√k)`. Overlaps: for sets sharing `j` indices all marks lie close to a
common one, costing `C_k N^{2k-j} u^{2k-j-1}`. Needs `N ≥ N₀`. Risk: H (a long dynamical and
probabilistic argument; no new idea). -/
theorem trajectory_cluster_events :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ C₀ : ℝ,
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ k : ℕ, 2 ≤ k →
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∃ E : Finset (Fin N) → Set (Config N),
        (∀ S : Finset (Fin N), S.card = k → MeasurableSet (E S) ∧
          E S ⊆ {Z₀ | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
            ((k : ℝ) - 1) / (10 * Real.sqrt k) * etaScale β N <
              phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))}) ∧
        (∀ S : Finset (Fin N), S.card = k →
          ENNReal.ofReal (c₁ * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ (k - 1)) ≤
            initialLaw fin N (E S)) ∧
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          ∑ S' ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin N))).erase S,
            (initialLaw fin N (E S ∩ E S')).toReal ≤
          C₂ * ((N : ℝ) ^ (2 * k) * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ (2 * k - 2) +
            ∑ j ∈ Finset.Ico 1 k, (N : ℝ) ^ (2 * k - j) *
              (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ (2 * k - j - 1)) :=
  sharp_glue sharp_cluster_lower sharp_cluster_pair sharp_deterministic sharp_rem_mean

/-- **`eq:lower`** (rev3 L2137-2140, R3.6.7; B.6.7): `ℙ(ℰ_N > (k-1)/(10√k) η) ≥ c_k N^k (ε³η³)^{k-1}`
for `N ≥ N₀`. -/
theorem trajectory_lower_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ C₀ : ℝ,
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ k : ℕ, 2 ≤ k →
    ∃ ck : ℝ, 0 < ck ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ENNReal.ofReal (ck * (N : ℝ) ^ k * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ ((k : ℝ) - 1)) ≤
        initialLaw fin N {Z₀ | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
          ((k : ℝ) - 1) / (10 * Real.sqrt k) * etaScale β N <
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} := by
  intro ω hω T hT β hβ C₀ W n fin hD k hk
  obtain ⟨c₁, C₂, hc₁, N₀', H⟩ := trajectory_cluster_events ω hω T hT β hβ C₀ W n fin hD k hk
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  set P : ℝ := 2 ^ (k + 1) * (k.factorial : ℝ) with hP
  have hP0 : 0 < P := by positivity
  refine ⟨c₁ / P, by positivity,
    max (max N₀' (2 * k)) (⌈(P * (|C₂| * k) / c₁) ^ 4⌉₊ + 1), ?_⟩
  intro f hf hf0 φ hφ N hN Kε hK Φ hΦ
  have hN₀' : N₀' ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2k : 2 * k ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNc : ⌈(P * (|C₂| * k) / c₁) ^ 4⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0 : (0 : ℝ) < N := by linarith
  obtain ⟨E, hE1, hE2, hE3⟩ := H f hf hf0 φ hφ N hN₀' Kε hK Φ hΦ
  haveI := initialLaw_isProb_of_isLongDatum hD N
  set μ := initialLaw fin N with hμ
  set u : ℝ := cutoffScale β N ^ 3 * etaScale β N ^ 3 with hu
  have hε0 : 0 < cutoffScale β N := Real.rpow_pos_of_pos hn0 _
  have hη0 : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hn0 hε0) _
  have hu0 : 0 < u := by positivity
  have hNu : (N : ℝ) * u ≤ (N : ℝ)⁻¹ := visitSharp_Nu_le hβ.1 hN1
  have hNinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnr
  set q : ℝ := (N : ℝ) ^ (-(1 / 4 : ℝ)) with hq
  have hN2u : (N : ℝ) ^ 2 * u ≤ q := visitSharp_N2u_le hβ.1 hN1
  have hq0 : 0 < q := Real.rpow_pos_of_pos hn0 _
  clear_value u
  have hk1 : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  have hrpow : u ^ ((k : ℝ) - 1) = u ^ (k - 1) := by
    rw [hk1, Real.rpow_natCast]
  rw [hrpow]
  set T' : Set (Config N) := {Z₀ | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
      ((k : ℝ) - 1) / (10 * Real.sqrt k) * etaScale β N < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))}
    with hT'
  set s := Finset.powersetCard k (Finset.univ : Finset (Fin N)) with hs
  have hcard : (s.card : ℝ) = (N.choose k : ℝ) := by
    rw [hs, Finset.card_powersetCard]; simp
  have hmem : ∀ S ∈ s, S.card = k := fun S hS => (Finset.mem_powersetCard.mp hS).2
  have hsub : (⋃ S ∈ s, E S) ⊆ T' := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨S, hS, hxS⟩ := hx
    exact (hE1 S (hmem S hS)).2 hxS
  have hB := visitSharp_bonferroni μ s E (fun S hS => (hE1 S (hmem S hS)).1)
  have hfin : ∀ A : Set (Config N), μ A ≠ ⊤ := fun A => measure_ne_top _ _
  have hmono : μ.real (⋃ S ∈ s, E S) ≤ μ.real T' := measureReal_mono hsub
  have hlow : ∀ S ∈ s, c₁ * u ^ (k - 1) ≤ μ.real (E S) := by
    intro S hS
    have := hE2 S (hmem S hS)
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin _)).mp this
  have hsum1 : (s.card : ℝ) * (c₁ * u ^ (k - 1)) ≤ ∑ S ∈ s, μ.real (E S) := by
    have := Finset.card_nsmul_le_sum s (fun S => μ.real (E S)) (c₁ * u ^ (k - 1)) hlow
    simpa using this
  -- the overlap term
  have hNu1 : (N : ℝ) * u ≤ 1 := hNu.trans hNinv
  have hNu0 : 0 ≤ (N : ℝ) * u := by positivity
  have hterm : ∀ j ∈ Finset.Ico 1 k, (N : ℝ) ^ (2 * k - j) * u ^ (2 * k - j - 1) ≤
      (N : ℝ) ^ k * u ^ (k - 1) * q := by
    intro j hj
    have hj' : j < k := (Finset.mem_Ico.mp hj).2
    have e1 : (N : ℝ) ^ (2 * k - j) * u ^ (2 * k - j - 1) =
        (N : ℝ) ^ k * u ^ (k - 1) * ((N : ℝ) * u) ^ (k - j) := by
      rw [show 2 * k - j - 1 = (k - 1) + (k - j) by omega,
        show 2 * k - j = k + (k - j) by omega, mul_pow, pow_add, pow_add]
      ring
    rw [e1]
    have h1 : ((N : ℝ) * u) ^ (k - j) ≤ (N : ℝ) * u := pow_le_of_le_one hNu0 hNu1 (by omega)
    have h2 : (N : ℝ) * u ≤ (N : ℝ) ^ 2 * u := by
      have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      gcongr
    exact mul_le_mul_of_nonneg_left (h1.trans (h2.trans hN2u)) (by positivity)
  have hterm0 : (N : ℝ) ^ (2 * k) * u ^ (2 * k - 2) ≤ (N : ℝ) ^ k * u ^ (k - 1) * q := by
    have e1 : (N : ℝ) ^ (2 * k) * u ^ (2 * k - 2) =
        (N : ℝ) ^ k * u ^ (k - 1) * ((N : ℝ) ^ 2 * u * ((N : ℝ) * u) ^ (k - 2)) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [show 2 * (m + 2) - 2 = (m + 1) + (m + 1) by omega, show m + 2 - 1 = m + 1 by omega,
        show m + 2 - 2 = m by omega]
      ring
    rw [e1]
    have h1 : ((N : ℝ) * u) ^ (k - 2) ≤ 1 := pow_le_one₀ hNu0 hNu1
    have h2 : (N : ℝ) ^ 2 * u * ((N : ℝ) * u) ^ (k - 2) ≤ (N : ℝ) ^ 2 * u * 1 := by gcongr
    exact mul_le_mul_of_nonneg_left (h2.trans (by rw [mul_one]; exact hN2u)) (by positivity)
  have hover : C₂ * ((N : ℝ) ^ (2 * k) * u ^ (2 * k - 2) +
      ∑ j ∈ Finset.Ico 1 k, (N : ℝ) ^ (2 * k - j) * u ^ (2 * k - j - 1)) ≤
      |C₂| * k * ((N : ℝ) ^ k * u ^ (k - 1) * q) := by
    have h1 : ∑ j ∈ Finset.Ico 1 k, (N : ℝ) ^ (2 * k - j) * u ^ (2 * k - j - 1) ≤
        ((k : ℝ) - 1) * ((N : ℝ) ^ k * u ^ (k - 1) * q) := by
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hk1]
    calc _ ≤ |C₂| * ((N : ℝ) ^ (2 * k) * u ^ (2 * k - 2) +
          ∑ j ∈ Finset.Ico 1 k, (N : ℝ) ^ (2 * k - j) * u ^ (2 * k - j - 1)) := by
          gcongr; exact le_abs_self _
      _ ≤ |C₂| * ((N : ℝ) ^ k * u ^ (k - 1) * q +
          ((k : ℝ) - 1) * ((N : ℝ) ^ k * u ^ (k - 1) * q)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm0 h1) (abs_nonneg _)
      _ = _ := by ring
  -- the choose bound
  have hch : ((N : ℝ) ^ k) / (2 ^ k * (k.factorial : ℝ)) ≤ (N.choose k : ℝ) := by
    have h1 := Nat.pow_le_choose (α := ℝ) k N
    refine le_trans ?_ h1
    have h2 : (N : ℝ) / 2 ≤ ((N + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * k : ℝ) ≤ N := by exact_mod_cast hN2k
      push_cast; linarith
    have h3 : ((N : ℝ) / 2) ^ k ≤ (((N + 1 - k : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) h2 k
    calc (N : ℝ) ^ k / (2 ^ k * (k.factorial : ℝ)) = ((N : ℝ) / 2) ^ k / (k.factorial : ℝ) := by
          rw [div_pow]; field_simp
      _ ≤ _ := by gcongr
  have hNge : (P * (|C₂| * k) / c₁) ^ 4 ≤ N := by
    have := Nat.le_ceil ((P * (|C₂| * k) / c₁) ^ 4)
    have h2 : ((⌈(P * (|C₂| * k) / c₁) ^ 4⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNc
    push_cast at h2
    linarith
  have hNge' : P * (|C₂| * k) * q ≤ c₁ := by
    have h0 : 0 ≤ P * (|C₂| * k) / c₁ := by positivity
    have h1 : P * (|C₂| * k) / c₁ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hNge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul h0,
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
    have h2 : (N : ℝ) ^ (1 / 4 : ℝ) * q = 1 := by
      rw [hq, ← Real.rpow_add hn0]; norm_num
    have h3 := mul_le_mul_of_nonneg_right h1 hq0.le
    rw [h2, div_mul_eq_mul_div, div_le_one hc₁] at h3
    exact h3
  have hck : c₁ / P * (N : ℝ) ^ k * u ^ (k - 1) ≤ μ.real T' := by
    have hpos : 0 ≤ (N : ℝ) ^ k * u ^ (k - 1) := by positivity
    have e3 : (s.card : ℝ) * (c₁ * u ^ (k - 1)) ≥
        c₁ * ((N : ℝ) ^ k * u ^ (k - 1)) / (2 ^ k * (k.factorial : ℝ)) := by
      rw [hcard]
      have := mul_le_mul_of_nonneg_right hch (by positivity : 0 ≤ c₁ * u ^ (k - 1))
      calc _ = (N : ℝ) ^ k / (2 ^ k * (k.factorial : ℝ)) * (c₁ * u ^ (k - 1)) := by ring
        _ ≤ _ := this
    have hovr : ∑ S ∈ s, ∑ S' ∈ s.erase S, μ.real (E S ∩ E S') ≤
        |C₂| * k * ((N : ℝ) ^ k * u ^ (k - 1) * q) := hE3.trans hover
    have hc : |C₂| * k * q ≤ c₁ / P := by
      rw [le_div_iff₀ hP0]
      linarith
    have e4 : c₁ * ((N : ℝ) ^ k * u ^ (k - 1)) / (2 ^ k * (k.factorial : ℝ)) =
        2 * (c₁ / P) * ((N : ℝ) ^ k * u ^ (k - 1)) := by
      rw [hP]; field_simp; ring
    have hmul : |C₂| * k * ((N : ℝ) ^ k * u ^ (k - 1) * q) ≤
        c₁ / P * ((N : ℝ) ^ k * u ^ (k - 1)) := by
      calc _ = (|C₂| * k * q) * ((N : ℝ) ^ k * u ^ (k - 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hpos
    linarith [hB, hmono, hsum1, hovr, e3, e4, hmul]
  exact (ENNReal.ofReal_le_iff_le_toReal (hfin _)).mpr hck

/-- The kernel `maxCutoffKernel` lies in the class `eq:core` with the constant `4`: the proof of
`maxCutoffKernel_isCutoffKernel`, with its constant made explicit (the existential there does not
say which constant it is, so it cannot give a kernel for a prescribed `C₀ ≥ 4`). -/
theorem sharp_maxCutoffKernel_four (ω ε : ℝ) (hω : ω ∈ ({1, -1} : Set ℝ)) (hε : 0 < ε) :
    IsCutoffKernel ω ε 4 (maxCutoffKernel ω ε) := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [maxCutoffKernel]
  · intro x hx
    simp [maxCutoffKernel, coulombKernel, max_eq_left hx]
  · intro x y
    set a := max ‖x‖ ε with ha
    set b := max ‖y‖ ε with hb
    have hεa : ε ≤ a := le_max_right _ _
    have hεb : ε ≤ b := le_max_right _ _
    have ha0 : 0 < a := hε.trans_le hεa
    have hyb : ‖y‖ ≤ b := le_max_left _ _
    have hab : |a - b| ≤ ‖x - y‖ := by
      have := abs_max_sub_max_le_max ‖x‖ ε ‖y‖ ε
      simp only [sub_self, abs_zero] at this
      refine this.trans ?_
      simp only [max_le_iff]
      exact ⟨abs_norm_sub_norm_le x y, norm_nonneg _⟩
    have hA : (a ^ 3)⁻¹ ≤ (ε ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hεa 3)
    have heq : maxCutoffKernel ω ε x - maxCutoffKernel ω ε y
        = ω • ((a ^ 3)⁻¹ • (x - y) + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • y) := by
      simp only [maxCutoffKernel, ← ha, ← hb, smul_sub, sub_smul, smul_add, smul_smul]
      module
    rw [heq, norm_smul, Real.norm_eq_abs, hω1, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (a ^ 3)⁻¹)]
    have h1 := abs_inv_cube_sub_mul_le hε hεa hεb
    have h2 : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * ‖y‖ ≤ 3 * (ε ^ 3)⁻¹ * |a - b| :=
      (mul_le_mul_of_nonneg_left hyb (abs_nonneg _)).trans h1
    have h3 : (a ^ 3)⁻¹ * ‖x - y‖ ≤ (ε ^ 3)⁻¹ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    have h4 : 3 * (ε ^ 3)⁻¹ * |a - b| ≤ 3 * (ε ^ 3)⁻¹ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    nlinarith

/-- The rescaled cutoff of `trajectory_lower_bound`: `ε³η³ = N^{-3(1+β)/2}` (rev3 L2140 exponent
bookkeeping). -/
lemma sharp_u_eq {β : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    cutoffScale β N ^ 3 * etaScale β N ^ 3 = (N : ℝ) ^ (-(3 * (1 + β) / 2)) := by
  have hn0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hA : (N : ℝ) * cutoffScale β N = (N : ℝ) ^ (1 - β) := by
    unfold cutoffScale
    rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
  have hη : etaScale β N = (N : ℝ) ^ (-(1 - β) / 2) := by
    unfold etaScale
    rw [hA, ← Real.rpow_mul hn0.le]
    congr 1
    ring
  have hε : cutoffScale β N = (N : ℝ) ^ (-β) := rfl
  rw [hη, hε, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
    ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
  congr 1
  push_cast
  ring

/-- The lower-bound power of `trajectory_lower_bound`: `N^k (ε³η³)^{k-1} = N^{1-(1+3β)(k-1)/2}`. -/
lemma sharp_lower_power {β : ℝ} {N k : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ k * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ ((k : ℝ) - 1) =
      (N : ℝ) ^ (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2) := by
  have hn0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rw [sharp_u_eq hN, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast, ← Real.rpow_add hn0]
  congr 1
  ring

/-- **The constant in `eq:max` grows like `√D`** (rev3 L2140-2142, R3.6.7; B.6.7), for `C₀ ≥ 4` (so
that the class `eq:core` contains `maxCutoffKernel`; see the module docstring). Informally: a constant `C`
for which `ℙ(ℰ_N > C η) ≤ C' N^{-D}` for all large `N` (and all kernels and flows) satisfies
`C ≥ (k-1)/(10√k)` whenever `D > (1 + 3β)(k-1)/2 - 1`. -/
theorem trajectory_constant_lower_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ C₀ : ℝ,
    4 ≤ C₀ → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
    ∀ k : ℕ, 2 ≤ k →
    ∀ D : ℝ, (1 + 3 * β) * ((k : ℝ) - 1) / 2 - 1 < D →
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ C C' : ℝ, ∀ N₁ : ℕ,
      (∀ N : ℕ, N₁ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
        ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
          initialLaw fin N {Z₀ | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
            C * etaScale β N < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} ≤
            ENNReal.ofReal (C' * (N : ℝ) ^ (-D))) →
      ((k : ℝ) - 1) / (10 * Real.sqrt k) ≤ C := by
  intro ω hω T hT β hβ C₀ hC₀ W n fin hD k hk D hDk f hf hf0 φ hφ C C' N₁ H
  obtain ⟨ck, hck, N₀, HL⟩ := trajectory_lower_bound ω hω T hT β hβ C₀ W n fin hD k hk
  by_contra hneg
  have hCx : C < ((k : ℝ) - 1) / (10 * Real.sqrt k) := not_le.1 hneg
  have hg : 0 < D + (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2) := by linarith
  -- the exponent of `N` in the bound is `1 - (1 + 3β)(k-1)/2`, and `D` beats it
  have hevent : ∀ᶠ N : ℕ in Filter.atTop,
      C' * (N : ℝ) ^ (-(D + (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2))) < ck := by
    have ht : Filter.Tendsto
        (fun N : ℕ => (N : ℝ) ^ (-(D + (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2))))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hg).comp tendsto_natCast_atTop_atTop
    have ht2 := ht.const_mul C'
    rw [mul_zero] at ht2
    exact ht2.eventually (gt_mem_nhds hck)
  obtain ⟨N, hNm, hNlt⟩ := ((Filter.eventually_ge_atTop (max (max N₁ N₀) 1)).and hevent).exists
  have h1 : 1 ≤ N := (le_max_right _ _).trans hNm
  have h2 : N₁ ≤ N := (le_max_left N₁ N₀).trans ((le_max_left _ _).trans hNm)
  have h3 : N₀ ≤ N := (le_max_right N₁ N₀).trans ((le_max_left _ _).trans hNm)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hεp : 0 < cutoffScale β N := by
    unfold cutoffScale
    exact Real.rpow_pos_of_pos hNpos _
  have hηp : 0 < etaScale β N := by
    unfold etaScale
    exact Real.rpow_pos_of_pos (mul_pos hNpos hεp) _
  -- the kernel of `maxCutoffKernel` with constant `C₀ ≥ 4`, and a particle flow for it
  have hK : IsCutoffKernel ω (cutoffScale β N) C₀ (maxCutoffKernel ω (cutoffScale β N)) := by
    have h4 := sharp_maxCutoffKernel_four ω (cutoffScale β N) hω hεp
    refine ⟨h4.odd, h4.eq_outside, fun x y => (h4.lipschitz x y).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀ (inv_nonneg.2 (pow_nonneg hεp.le 3))) (norm_nonneg _)
  obtain ⟨Φ, hΦ⟩ := exists_particleFlow (N := N) hεp (by linarith) hK
  -- the event for `xη` is contained in the event for `Cη`
  have hmono : initialLaw fin N {Z₀ | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
      ((k : ℝ) - 1) / (10 * Real.sqrt k) * etaScale β N < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} ≤
      initialLaw fin N {Z₀ | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
        C * etaScale β N < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} := by
    apply measure_mono
    intro Z hZ
    simp only [Set.mem_setOf_eq] at hZ ⊢
    obtain ⟨i, t, ht, hd⟩ := hZ
    exact ⟨i, t, ht, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCx.le hηp.le) hd⟩
  have hL := HL f hf hf0 φ hφ N h3 _ hK Φ hΦ
  have hH := H N h2 _ hK Φ hΦ
  have hchain := hL.trans (hmono.trans hH)
  have heq : ck * (N : ℝ) ^ k * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ ((k : ℝ) - 1) =
      ck * (N : ℝ) ^ (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2) := by
    rw [mul_assoc, sharp_lower_power h1]
  rw [heq] at hchain
  have hNe : 0 < (N : ℝ) ^ (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos hNpos _
  have hle : ck * (N : ℝ) ^ (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2) ≤ C' * (N : ℝ) ^ (-D) := by
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hchain with h | h
    · exact h
    · exact absurd h (not_le.2 (mul_pos hck hNe))
  have hsplit : (N : ℝ) ^ (-D) = (N : ℝ) ^ (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2) *
      (N : ℝ) ^ (-(D + (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2))) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have h5 : ck * (N : ℝ) ^ (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2) ≤
      C' * (N : ℝ) ^ (-(D + (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2))) *
        (N : ℝ) ^ (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2) := by
    calc ck * (N : ℝ) ^ (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2)
        ≤ C' * (N : ℝ) ^ (-D) := hle
      _ = C' * (N : ℝ) ^ (-(D + (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2))) *
          (N : ℝ) ^ (1 - (1 + 3 * β) * ((k : ℝ) - 1) / 2) := by
        rw [hsplit]
        ring
  exact absurd (le_of_mul_le_mul_right h5 hNe) (not_le.2 hNlt)


end CoulombCutoff
