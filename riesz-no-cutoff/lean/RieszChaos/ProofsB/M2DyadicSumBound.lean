module

public import RieszChaos.ProofsB.M2DyadicMeshAssembly
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB

section DyadicSumBound

lemma sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma dyad_weight_le_coarse {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (k : ℕ)
    (hk : (2 : ℝ) ^ k ≤ L / d) :
    Real.sqrt (2 * (2 : ℝ) ^ k) *
      min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) ≤
      Real.sqrt 2 * Real.sqrt L := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hlen : 0 < dyadLen L k := dyadLen_pos hL k
  have hd0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hlen_ge_d : d ≤ dyadLen L k := by
    unfold dyadLen
    rw [le_div_iff₀ hpow]
    rw [le_div_iff₀ hd] at hk
    linarith
  have hmin : min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) =
      Real.sqrt (dyadLen L k) := by
    apply min_eq_left
    rw [le_div_iff₀ hd0]
    have h2 : Real.sqrt (dyadLen L k) * Real.sqrt d =
        Real.sqrt (dyadLen L k * d) := (Real.sqrt_mul hlen.le d).symm
    rw [h2]
    have h3 : dyadLen L k * d ≤ dyadLen L k * dyadLen L k := by
      have := mul_le_mul_of_nonneg_left hlen_ge_d hlen.le
      linarith
    calc Real.sqrt (dyadLen L k * d) ≤ Real.sqrt (dyadLen L k * dyadLen L k) :=
          Real.sqrt_le_sqrt h3
      _ = dyadLen L k := Real.sqrt_mul_self hlen.le
  rw [hmin]
  have heq : Real.sqrt (2 * (2 : ℝ) ^ k) * Real.sqrt (dyadLen L k) =
      Real.sqrt 2 * Real.sqrt L := by
    calc Real.sqrt (2 * (2 : ℝ) ^ k) * Real.sqrt (dyadLen L k)
        = Real.sqrt ((2 * (2 : ℝ) ^ k) * dyadLen L k) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (2 * L) := by
          congr 1
          unfold dyadLen
          field_simp
      _ = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
  rw [heq]

private lemma dyad_weight_le_fine {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (k : ℕ)
    (hk : L / d ≤ (2 : ℝ) ^ k) :
    Real.sqrt (2 * (2 : ℝ) ^ k) *
      min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) ≤
      Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) / Real.sqrt ((2 : ℝ) ^ k)) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hlen : 0 < dyadLen L k := dyadLen_pos hL k
  have hd0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hlen_le_d : dyadLen L k ≤ d := by
    unfold dyadLen
    rw [div_le_iff₀ hpow]
    rw [div_le_iff₀ hd] at hk
    linarith
  have hmin : min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) =
      dyadLen L k / Real.sqrt d := by
    apply min_eq_right
    rw [div_le_iff₀ hd0]
    calc dyadLen L k = Real.sqrt (dyadLen L k * dyadLen L k) :=
          (Real.sqrt_mul_self hlen.le).symm
      _ ≤ Real.sqrt (dyadLen L k * d) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (dyadLen L k) * Real.sqrt d := Real.sqrt_mul hlen.le d
  rw [hmin]
  have hLHS : Real.sqrt (2 * (2 : ℝ) ^ k) * (dyadLen L k / Real.sqrt d) =
      Real.sqrt (2 * L ^ 2 / ((2 : ℝ) ^ k * d)) := by
    have hdiv : dyadLen L k / Real.sqrt d = Real.sqrt (dyadLen L k ^ 2 / d) := by
      rw [Real.sqrt_div (by positivity) d, Real.sqrt_sq hlen.le]
    rw [hdiv, ← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * (2:ℝ)^k)]
    congr 1
    unfold dyadLen
    field_simp
  have hRHS : Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) / Real.sqrt ((2 : ℝ) ^ k)) =
      Real.sqrt (2 * L ^ 2 / ((2 : ℝ) ^ k * d)) := by
    have h1 : Real.sqrt 2 * Real.sqrt L = Real.sqrt (2 * L) :=
      (Real.sqrt_mul (by norm_num) L).symm
    have h2 : Real.sqrt (L / d) / Real.sqrt ((2 : ℝ) ^ k) =
        Real.sqrt ((L / d) / (2 : ℝ) ^ k) :=
      (Real.sqrt_div (div_nonneg hL.le hd.le) ((2 : ℝ) ^ k)).symm
    rw [h1, h2, ← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * L)]
    congr 1
    field_simp
  rw [hLHS, hRHS]

/-- The dyadic weighted sum is bounded by `C √L (1 + |log (L/d)|)`, uniformly
in the truncation level `K`. -/
theorem dyadic_weighted_sum_le {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (K : ℕ) :
    (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
      min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ≤
    10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by
  have hqpos : 0 < L / d := div_pos hL hd
  -- the two constants
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  set r : ℝ := 1 / Real.sqrt 2 with hrdef
  have hrpos : 0 < r := by rw [hrdef]; positivity
  have hone_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hrlt : r < 1 := by
    rw [hrdef, div_lt_one hsqrt2pos]
    linarith
  have hr_le : r ≤ 4 / 5 := by
    rw [hrdef, div_le_iff₀ hsqrt2pos]
    have h5 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hr_geom : ∀ n : ℕ, (∑ k ∈ Finset.range n, r ^ k) ≤ 1 / (1 - r) := by
    intro n
    rw [geom_sum_eq (ne_of_lt hrlt)]
    have hpos : 0 < 1 - r := by linarith
    have hnum : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
      rw [show r - 1 = -(1 - r) by ring, div_neg, ← neg_div]
      congr 1
      ring
    rw [hnum]
    apply div_le_div_of_nonneg_right _ hpos.le
    have : 0 ≤ r ^ n := pow_nonneg hrpos.le n
    linarith
  have hden : 1 / (1 - r) ≤ 5 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - r)]
    linarith
  -- `C = 10` works
  rcases le_total (L / d) 1 with hqle | hqge
  · -- `L/d ≤ 1`: all scales are fine
    have hterm : ∀ k : ℕ,
        Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) ≤
        Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) * r ^ k) := by
      intro k
      have hk : L / d ≤ (2 : ℝ) ^ k := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
      have hfine := dyad_weight_le_fine hL hd k hk
      have heq : Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) / Real.sqrt ((2 : ℝ) ^ k)) =
          Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) * r ^ k) := by
        congr 1
        rw [hrdef, one_div_pow, ← sqrt_two_pow k, div_eq_mul_inv, one_div]
      exact hfine.trans (le_of_eq heq)
    calc (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d))
        ≤ ∑ k ∈ Finset.range K, Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) * r ^ k) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = Real.sqrt 2 * Real.sqrt L * Real.sqrt (L / d) *
            (∑ k ∈ Finset.range K, r ^ k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; ring
      _ ≤ Real.sqrt 2 * Real.sqrt L * Real.sqrt (L / d) * (1 / (1 - r)) := by
          apply mul_le_mul_of_nonneg_left (hr_geom K)
          positivity
      _ ≤ Real.sqrt 2 * Real.sqrt L * 1 * 5 := by
          have hqsqrt : Real.sqrt (L / d) ≤ 1 := by
            rw [Real.sqrt_le_iff]
            constructor <;> norm_num
            linarith
          have h1 : Real.sqrt 2 * Real.sqrt L * Real.sqrt (L / d) ≤
              Real.sqrt 2 * Real.sqrt L * 1 :=
            mul_le_mul_of_nonneg_left hqsqrt (by positivity)
          have h2 : Real.sqrt 2 * Real.sqrt L * Real.sqrt (L / d) * (1 / (1 - r)) ≤
              Real.sqrt 2 * Real.sqrt L * 1 * 5 := by
            apply mul_le_mul h1 hden (by positivity) (by positivity)
          exact h2
      _ ≤ 10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by
          have hL0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
          have hlog1 : 1 ≤ 1 + |Real.log (L / d)| := by
            have := abs_nonneg (Real.log (L / d)); linarith
          have hX : Real.sqrt L ≤ Real.sqrt L * (1 + |Real.log (L / d)|) := by
            have := mul_le_mul_of_nonneg_left hlog1 hL0
            simpa using this
          calc Real.sqrt 2 * Real.sqrt L * 1 * 5 = (5 * Real.sqrt 2) * Real.sqrt L := by ring
            _ ≤ 10 * Real.sqrt L := by
                have h52 : 5 * Real.sqrt 2 ≤ 10 := by linarith [hsqrt2_lt.le]
                have := mul_le_mul_of_nonneg_right h52 hL0
                linarith
            _ ≤ 10 * (Real.sqrt L * (1 + |Real.log (L / d)|)) := by
                have := mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ) ≤ 10)
                linarith
            _ = 10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by ring
  · -- `1 ≤ L/d`: split at `J`
    have hex : ∃ k : ℕ, L / d < (2 : ℝ) ^ k := by
      have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
        (eventually_gt_atTop (L / d))
      exact ht.exists
    set J : ℕ := Nat.find hex with hJdef
    have hJspec : L / d < (2 : ℝ) ^ J := Nat.find_spec hex
    have hJmin : ∀ m < J, (2 : ℝ) ^ m ≤ L / d := by
      intro m hm
      have hnot := Nat.find_min hex hm
      linarith
    have hJbound : (J : ℝ) ≤ 1 + 2 * |Real.log (L / d)| := by
      have hlogq : 0 ≤ Real.log (L / d) := Real.log_nonneg hqge
      have habs : |Real.log (L / d)| = Real.log (L / d) := abs_of_nonneg hlogq
      rw [habs]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hlog2pos : 0 < Real.log 2 := by linarith
      by_cases hJ0 : J = 0
      · have : (0 : ℝ) ≤ Real.log (L / d) := hlogq
        have hJc : (J : ℝ) = 0 := by simp [hJ0]
        linarith
      · have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr hJ0
        have hm := hJmin (J - 1) (by omega)
        have h1 : (2 : ℝ) ^ (J - 1) ≤ L / d := hm
        have h2 : Real.log ((2 : ℝ) ^ (J - 1)) ≤ Real.log (L / d) :=
          Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2
        have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
          have hJeq : (J - 1) + 1 = J := by omega
          have h1 : (((J - 1) + 1 : ℕ) : ℝ) = ((J - 1 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          have h2 : (((J - 1) + 1 : ℕ) : ℝ) = (J : ℝ) := by rw [hJeq]
          linarith
        rw [hcast] at h2
        have h3 : (J : ℝ) - 1 ≤ Real.log (L / d) / Real.log 2 := by
          rw [le_div_iff₀ hlog2pos]
          nlinarith
        have h4 : Real.log (L / d) / Real.log 2 ≤ 2 * Real.log (L / d) := by
          rw [div_le_iff₀ hlog2pos]
          nlinarith [hlogq]
        linarith
    -- per-term bounds
    have hcoarse : ∀ k < J,
        Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) ≤
        Real.sqrt 2 * Real.sqrt L := fun k hk => dyad_weight_le_coarse hL hd k (hJmin k hk)
    have hfineJ : ∀ k, J ≤ k →
        Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) ≤
        Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) * r ^ k) := by
      intro k hk
      have hk' : L / d ≤ (2 : ℝ) ^ k := le_trans hJspec.le (pow_le_pow_right₀ (by norm_num) hk)
      have heq : Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) / Real.sqrt ((2 : ℝ) ^ k)) =
          Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) * r ^ k) := by
        congr 1
        rw [hrdef, one_div_pow, ← sqrt_two_pow k, div_eq_mul_inv, one_div]
      exact (dyad_weight_le_fine hL hd k hk').trans (le_of_eq heq)
    have htail_bound : Real.sqrt (L / d) * r ^ J ≤ 1 := by
      have h1 : Real.sqrt (L / d) < Real.sqrt ((2 : ℝ) ^ J) :=
        Real.sqrt_lt_sqrt (div_nonneg hL.le hd.le) hJspec
      rw [sqrt_two_pow J] at h1
      have h2 : Real.sqrt (L / d) / (Real.sqrt 2) ^ J < 1 := by
        rw [div_lt_one (pow_pos hsqrt2pos J)]
        exact h1
      have h3 : r ^ J = 1 / (Real.sqrt 2) ^ J := by
        rw [hrdef, one_div_pow]
      calc Real.sqrt (L / d) * r ^ J
          = Real.sqrt (L / d) / (Real.sqrt 2) ^ J := by
            rw [h3]; ring
        _ ≤ 1 := h2.le
    -- now split the sum at J
    rcases le_total K J with hKJ | hJK
    · -- all terms coarse
      calc (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
            min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d))
          ≤ ∑ _k ∈ Finset.range K, (Real.sqrt 2 * Real.sqrt L) :=
            Finset.sum_le_sum fun k hk => hcoarse k (lt_of_lt_of_le (Finset.mem_range.mp hk) hKJ)
        _ = (K : ℝ) * (Real.sqrt 2 * Real.sqrt L) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (J : ℝ) * (Real.sqrt 2 * Real.sqrt L) := by
            have hKL : (K : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hKJ
            exact mul_le_mul_of_nonneg_right hKL (by positivity)
        _ ≤ 10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by
            have hlog1 : 1 ≤ 1 + |Real.log (L / d)| := by
              have := abs_nonneg (Real.log (L / d)); linarith
            have hL0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
            have hX : Real.sqrt L ≤ Real.sqrt L * (1 + |Real.log (L / d)|) := by
              have := mul_le_mul_of_nonneg_left hlog1 hL0
              simpa using this
            have hJb := hJbound
            have hstep : (J : ℝ) * (Real.sqrt 2 * Real.sqrt L) ≤
                (3 / 2) * (Real.sqrt L * (1 + |Real.log (L / d)|)) * 2 := by
              have hJ' : (J : ℝ) ≤ 2 * (1 + |Real.log (L / d)|) := by linarith
              calc (J : ℝ) * (Real.sqrt 2 * Real.sqrt L)
                  ≤ (J : ℝ) * ((3 / 2) * Real.sqrt L) := by
                    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg J)
                    exact mul_le_mul_of_nonneg_right hsqrt2_lt.le hL0
                _ = (3 / 2) * ((J : ℝ) * Real.sqrt L) := by ring
                _ ≤ (3 / 2) * ((2 * (1 + |Real.log (L / d)|)) * Real.sqrt L) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    exact mul_le_mul_of_nonneg_right hJ' hL0
                _ = (3 / 2) * (Real.sqrt L * (1 + |Real.log (L / d)|)) * 2 := by ring
            calc (J : ℝ) * (Real.sqrt 2 * Real.sqrt L)
                ≤ (3 / 2) * (Real.sqrt L * (1 + |Real.log (L / d)|)) * 2 := hstep
              _ = 3 * (Real.sqrt L * (1 + |Real.log (L / d)|)) := by ring
              _ ≤ 10 * (Real.sqrt L * (1 + |Real.log (L / d)|)) := by
                  have hX0 : 0 ≤ Real.sqrt L * (1 + |Real.log (L / d)|) :=
                    mul_nonneg hL0 (by linarith)
                  nlinarith
              _ = 10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by ring
    · -- split at J
      have hKsplit : K = J + (K - J) := by omega
      rw [hKsplit, Finset.sum_range_add]
      have hfirst : (∑ k ∈ Finset.range J, Real.sqrt (2 * (2 : ℝ) ^ k) *
            min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ≤
          (J : ℝ) * (Real.sqrt 2 * Real.sqrt L) := by
        calc (∑ k ∈ Finset.range J, Real.sqrt (2 * (2 : ℝ) ^ k) *
              min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d))
            ≤ ∑ _k ∈ Finset.range J, (Real.sqrt 2 * Real.sqrt L) :=
              Finset.sum_le_sum fun k hk => hcoarse k (Finset.mem_range.mp hk)
          _ = (J : ℝ) * (Real.sqrt 2 * Real.sqrt L) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsecond : (∑ k ∈ Finset.range (K - J), Real.sqrt (2 * (2 : ℝ) ^ (J + k)) *
            min (Real.sqrt (dyadLen L (J + k))) (dyadLen L (J + k) / Real.sqrt d)) ≤
          Real.sqrt 2 * Real.sqrt L * (1 / (1 - r)) := by
        calc (∑ k ∈ Finset.range (K - J), Real.sqrt (2 * (2 : ℝ) ^ (J + k)) *
              min (Real.sqrt (dyadLen L (J + k))) (dyadLen L (J + k) / Real.sqrt d))
            ≤ ∑ k ∈ Finset.range (K - J),
                Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) * r ^ (J + k)) := by
              apply Finset.sum_le_sum
              intro k _
              exact hfineJ (J + k) (by omega)
          _ = Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) * r ^ J) *
                (∑ k ∈ Finset.range (K - J), r ^ k) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              rw [pow_add]
              ring
          _ ≤ Real.sqrt 2 * Real.sqrt L * (1 / (1 - r)) := by
              have hbase : Real.sqrt 2 * Real.sqrt L * (Real.sqrt (L / d) * r ^ J) *
                    (∑ k ∈ Finset.range (K - J), r ^ k) =
                  Real.sqrt 2 * Real.sqrt L * ((Real.sqrt (L / d) * r ^ J) *
                    (∑ k ∈ Finset.range (K - J), r ^ k)) := by ring
              rw [hbase]
              calc Real.sqrt 2 * Real.sqrt L * ((Real.sqrt (L / d) * r ^ J) *
                    (∑ k ∈ Finset.range (K - J), r ^ k))
                  ≤ Real.sqrt 2 * Real.sqrt L * (1 * (1 / (1 - r))) := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    exact mul_le_mul htail_bound (hr_geom (K - J))
                      (Finset.sum_nonneg fun k _ => pow_nonneg hrpos.le k) (by norm_num)
                _ = Real.sqrt 2 * Real.sqrt L * (1 / (1 - r)) := by ring
      have hsum := add_le_add hfirst hsecond
      have hfinal : (J : ℝ) * (Real.sqrt 2 * Real.sqrt L) +
          Real.sqrt 2 * Real.sqrt L * (1 / (1 - r)) ≤
          10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by
        have hlog1 : 1 ≤ 1 + |Real.log (L / d)| := by
          have := abs_nonneg (Real.log (L / d)); linarith
        have hL0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
        have hX0 : 0 ≤ Real.sqrt L * (1 + |Real.log (L / d)|) := mul_nonneg hL0 (by linarith)
        have hsumJ : (J : ℝ) + 1 / (1 - r) ≤ 6 * (1 + |Real.log (L / d)|) := by
          have := hJbound; have hd5 := hden
          have := abs_nonneg (Real.log (L / d))
          linarith
        have hcomb : (J : ℝ) * (Real.sqrt 2 * Real.sqrt L) +
            Real.sqrt 2 * Real.sqrt L * (1 / (1 - r)) =
            Real.sqrt 2 * Real.sqrt L * ((J : ℝ) + 1 / (1 - r)) := by ring
        rw [hcomb]
        calc Real.sqrt 2 * Real.sqrt L * ((J : ℝ) + 1 / (1 - r))
            ≤ Real.sqrt 2 * Real.sqrt L * (6 * (1 + |Real.log (L / d)|)) :=
              mul_le_mul_of_nonneg_left hsumJ (by positivity)
          _ = 6 * ((Real.sqrt 2 * Real.sqrt L) * (1 + |Real.log (L / d)|)) := by ring
          _ ≤ 6 * (((3 / 2) * Real.sqrt L) * (1 + |Real.log (L / d)|)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact mul_le_mul_of_nonneg_right hsqrt2_lt.le hL0
          _ = 9 * (Real.sqrt L * (1 + |Real.log (L / d)|)) := by ring
          _ ≤ 10 * (Real.sqrt L * (1 + |Real.log (L / d)|)) := by
              nlinarith
          _ = 10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by ring
      exact le_trans hsum hfinal

lemma dyadic_weighted_sum_le_nonneg {L d : ℝ} (hL : 0 ≤ L) (hd : 0 < d) (K : ℕ) :
    (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
      min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ≤
    10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by
  rcases hL.eq_or_lt with rfl | hLpos
  · calc (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen 0 k)) (dyadLen 0 k / Real.sqrt d))
        = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          unfold dyadLen
          simp
    _ ≤ 10 * Real.sqrt 0 * (1 + |Real.log (0 / d)|) := by
          rw [Real.sqrt_zero, mul_zero, zero_mul]
  · exact dyadic_weighted_sum_le hLpos hd K

end DyadicSumBound

end RieszChaos.ProofsB
