module

public import VPFPChaos.Infra.Wiener.Interp
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Dyadic interpolation of a real function and its limit

For `G : ℝ → ℝ` and a level `n : ℕ` the grid values are `G (j / 2^n)` at the integers `j`,
and `approx G n` is the piecewise linear interpolant of these values, rescaled to the
variable `t` (so that `approx G n` interpolates `G` at the dyadic points of level `n`).

`GoodPath G` is the summability hypothesis on the dyadic increments `inc G n i`
(`|inc G n i| ≤ 1/(n+1)^2` for `i < m 2^n`, eventually in `n`, for every `m`). Under it:

* the approximants converge locally uniformly on `[0, ∞)` to a limit `Yb G`;
* `Yb G` is continuous on each `[0, m]`;
* `Yb G` agrees with `G` at every dyadic point.
-/

@[expose] public section

namespace VPFPChaos.Wiener

open Filter Topology Set

/-- Values of `G` on the grid of mesh `2^(-n)`. -/
noncomputable def gridVal (G : ℝ → ℝ) (n : ℕ) (j : ℤ) : ℝ := G ((j : ℝ) / 2 ^ n)

/-- The dyadic increment of `G` at level `n` and index `i`. -/
noncomputable def inc (G : ℝ → ℝ) (n : ℕ) (i : ℤ) : ℝ := gridVal G n (i + 1) - gridVal G n i

/-- The piecewise linear interpolant of `G` on the level-`n` dyadic grid. -/
noncomputable def approx (G : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := piLin (gridVal G n) (t * 2 ^ n)

/-- The bound on the dyadic increments at level `n`. -/
noncomputable def cR (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

/-- Dyadic increments of `G` are eventually of size `cR n`, on every bounded range. -/
def GoodPath (G : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∀ᶠ n in atTop, ∀ i : ℤ, 0 ≤ i → (i : ℝ) < (m : ℝ) * 2 ^ n → |inc G n i| ≤ cR n

lemma gridVal_double (G : ℝ → ℝ) (n : ℕ) (j : ℤ) :
    gridVal G (n + 1) (2 * j) = gridVal G n j := by
  unfold gridVal
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

lemma approx_cont (G : ℝ → ℝ) (n : ℕ) : Continuous (approx G n) := by
  unfold approx
  exact (continuous_piLin _).comp (continuous_id.mul continuous_const)

/-- Level comparison for the approximants: between levels `n` and `n+1` the interpolants differ,
on `[0, ∞)`, by at most the two finer increments of the cell. -/
lemma approx_diff_le (G : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    |approx G (n + 1) t - approx G n t| ≤
      |inc G (n + 1) (2 * ⌊t * 2 ^ n⌋)| + |inc G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 1)| := by
  have hA := abs_piLin_double_sub_le (gridVal G (n + 1)) (t * 2 ^ n)
  have e1 : approx G (n + 1) t = piLin (gridVal G (n + 1)) (2 * (t * 2 ^ n)) := by
    unfold approx
    congr 1
    rw [pow_succ]
    ring
  have e2 : approx G n t = gridVal G n ⌊t * 2 ^ n⌋ +
      (t * 2 ^ n - ⌊t * 2 ^ n⌋) * (gridVal G n (⌊t * 2 ^ n⌋ + 1) - gridVal G n ⌊t * 2 ^ n⌋) := rfl
  have hw0 : gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋) = gridVal G n ⌊t * 2 ^ n⌋ :=
    gridVal_double G n _
  have f2 : gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 2) = gridVal G n (⌊t * 2 ^ n⌋ + 1) := by
    rw [show 2 * ⌊t * 2 ^ n⌋ + 2 = 2 * (⌊t * 2 ^ n⌋ + 1) by ring, gridVal_double]
  have hdiff : approx G (n + 1) t - approx G n t =
      piLin (gridVal G (n + 1)) (2 * (t * 2 ^ n)) - (gridVal G n ⌊t * 2 ^ n⌋ +
        (t * 2 ^ n - ⌊t * 2 ^ n⌋) * (gridVal G n (⌊t * 2 ^ n⌋ + 1) - gridVal G n ⌊t * 2 ^ n⌋)) := by
    rw [e1, e2]
  have hi0 : inc G (n + 1) (2 * ⌊t * 2 ^ n⌋) =
      gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 1) - gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋) := rfl
  have hi1 : inc G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 1) =
      gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 2) - gridVal G (n + 1) (2 * ⌊t * 2 ^ n⌋ + 1) := by
    unfold inc
    rw [show 2 * ⌊t * 2 ^ n⌋ + 1 + 1 = 2 * ⌊t * 2 ^ n⌋ + 2 by ring]
  rw [hdiff, hi0, hi1, ← hw0, ← f2]
  exact hA

/-- The uniform step bound on `[0, m]`, from `GoodPath`. -/
lemma approx_step_bound (G : ℝ → ℝ) (hG : GoodPath G) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) m, |approx G (n + 1) t - approx G n t| ≤ 2 * cR (n + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hG (m + 1))
  refine ⟨N, fun n hn t ht => ?_⟩
  have h := hN (n + 1) (by omega)
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hx0 : 0 ≤ t * 2 ^ n := mul_nonneg ht.1 hp.le
  have hxm : t * 2 ^ n ≤ (m : ℝ) * 2 ^ n := mul_le_mul_of_nonneg_right ht.2 hp.le
  have hj0 : 0 ≤ ⌊t * 2 ^ n⌋ := Int.floor_nonneg.mpr hx0
  have hjx : ((⌊t * 2 ^ n⌋ : ℤ) : ℝ) ≤ t * 2 ^ n := Int.floor_le _
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have h1 := h (2 * ⌊t * 2 ^ n⌋) (by omega) (by
    rw [hcast, pow_succ]; push_cast; nlinarith)
  have h2 := h (2 * ⌊t * 2 ^ n⌋ + 1) (by omega) (by
    rw [hcast, pow_succ]; push_cast; nlinarith)
  have := approx_diff_le G n t
  linarith

/-- Summability of the step bounds `2 cR (n+1)`. -/
lemma summable_cR_succ : Summable (fun n : ℕ => 2 * cR (n + 1)) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  have h2 := (summable_nat_add_iff 2).mpr h1
  have h3 : (fun n : ℕ => 2 * cR (n + 1)) = fun n : ℕ => 2 * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
    funext n
    unfold cR
    push_cast
    ring_nf
  rw [h3]
  exact h2.mul_left 2

/-- Tail sums of the step bounds control the distance of the approximants. -/
lemma dist_approx_tail_le (G : ℝ → ℝ) (_hG : GoodPath G) (m : ℕ) (N : ℕ)
    (hN : ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) m, |approx G (n + 1) t - approx G n t| ≤ 2 * cR (n + 1))
    (M : ℕ) (hM : N ≤ M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) m) (n : ℕ) (hn : M ≤ n) :
    |approx G n t - approx G M t| ≤
      ∑' i : ℕ, 2 * cR (i + M + 1) := by
  have hsum : Summable (fun i : ℕ => 2 * cR (i + M + 1)) := by
    have := (summable_nat_add_iff M).mpr summable_cR_succ
    simpa [add_assoc] using this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have key : ∀ k : ℕ, |approx G (M + k) t - approx G M t| ≤
      ∑ i ∈ Finset.range k, 2 * cR (i + M + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hN (M + k) (by omega) t ht
      rw [Finset.sum_range_succ]
      have e : M + (k + 1) = M + k + 1 := by ring
      rw [e]
      have htri : |approx G (M + k + 1) t - approx G M t| ≤
          |approx G (M + k + 1) t - approx G (M + k) t| + |approx G (M + k) t - approx G M t| := by
        have := abs_add_le (approx G (M + k + 1) t - approx G (M + k) t)
          (approx G (M + k) t - approx G M t)
        simpa using this
      have hs' : 2 * cR (M + k + 1) = 2 * cR (k + M + 1) := by ring_nf
      rw [hs'] at hs
      linarith
  have hk := key k
  have hle : ∑ i ∈ Finset.range k, 2 * cR (i + M + 1) ≤ ∑' i : ℕ, 2 * cR (i + M + 1) :=
    hsum.sum_le_tsum _ (fun i _ => by
      unfold cR
      positivity)
  linarith

/-- The approximants form a uniformly Cauchy family on `[0, m]`. -/
lemma uniformCauchySeqOn_approx (G : ℝ → ℝ) (hG : GoodPath G) (m : ℕ) :
    UniformCauchySeqOn (fun (n : ℕ) (t : ℝ) => approx G n t) atTop (Icc (0 : ℝ) m) := by
  obtain ⟨N, hN⟩ := approx_step_bound G hG m
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hT : Tendsto (fun M : ℕ => ∑' i : ℕ, 2 * cR (i + M + 1)) atTop (𝓝 0) := by
    have := tendsto_sum_nat_add (fun i : ℕ => 2 * cR (i + 1))
    simpa [add_assoc] using this
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp ((tendsto_order.1 hT).2 (ε / 2) (half_pos hε))
  refine ⟨max N M1, fun a ha b hb t ht => ?_⟩
  have hNa : N ≤ max N M1 := le_max_left _ _
  have hM1' : ∑' i : ℕ, 2 * cR (i + max N M1 + 1) < ε / 2 := hM1 _ (le_max_right _ _)
  have d1 := dist_approx_tail_le G hG m N hN (max N M1) hNa t ht a (by omega)
  have d2 := dist_approx_tail_le G hG m N hN (max N M1) hNa t ht b (by omega)
  rw [Real.dist_eq]
  have : approx G a t - approx G b t = (approx G a t - approx G (max N M1) t) -
      (approx G b t - approx G (max N M1) t) := by ring
  rw [this]
  have := abs_sub (approx G a t - approx G (max N M1) t) (approx G b t - approx G (max N M1) t)
  rw [abs_sub_comm (approx G b t) (approx G (max N M1) t)] at *
  linarith

/-- The limit of the approximants at `t`, defined as `limUnder`. -/
noncomputable def Yb (G : ℝ → ℝ) (t : ℝ) : ℝ := limUnder atTop (fun n => approx G n t)

lemma tendsto_approx_Yb (G : ℝ → ℝ) (hG : GoodPath G) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => approx G n t) atTop (𝓝 (Yb G t)) := by
  have hc : CauchySeq (fun n => approx G n t) :=
    (uniformCauchySeqOn_approx G hG ⌈t⌉₊).cauchySeq
      (show t ∈ Icc (0 : ℝ) ⌈t⌉₊ from ⟨ht, Nat.le_ceil t⟩)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- `Yb G` is continuous on every bounded interval `[0, m]`. -/
lemma continuousOn_Yb (G : ℝ → ℝ) (hG : GoodPath G) (m : ℕ) : ContinuousOn (Yb G) (Icc 0 m) := by
  have hU := uniformCauchySeqOn_approx G hG m
  have hT := hU.tendstoUniformlyOn_of_tendsto (f := Yb G)
    (fun t ht => tendsto_approx_Yb G hG t ht.1)
  exact hT.continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
    (approx_cont G n).continuousOn))

/-- Dyadic values of an approximant are eventually the values of `G`. -/
lemma approx_dyadic (G : ℝ → ℝ) (p k : ℕ) (i : ℤ) :
    approx G (p + k) ((i : ℝ) / 2 ^ p) = G ((i : ℝ) / 2 ^ p) := by
  have h1 : ((i : ℝ) / 2 ^ p) * 2 ^ (p + k) = (((i * 2 ^ k : ℤ)) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
  unfold approx
  rw [h1, piLin_int]
  unfold gridVal
  congr 1
  push_cast
  rw [pow_add]
  field_simp

/-- The limit `Yb G` agrees with `G` at dyadic points. -/
lemma Yb_dyadic (G : ℝ → ℝ) (p : ℕ) (i : ℤ) :
    Yb G ((i : ℝ) / 2 ^ p) = G ((i : ℝ) / 2 ^ p) := by
  have hc : Tendsto (fun n => approx G n ((i : ℝ) / 2 ^ p)) atTop (𝓝 (G ((i : ℝ) / 2 ^ p))) := by
    refine tendsto_const_nhds.congr' ?_
    refine eventually_atTop.2 ⟨p, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (approx_dyadic G p k i).symm
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, hc⟩) hc

end VPFPChaos.Wiener
