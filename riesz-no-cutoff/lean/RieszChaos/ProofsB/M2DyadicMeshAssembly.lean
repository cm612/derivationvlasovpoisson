module

public import RieszChaos.ProofsB.M2L2Minkowski
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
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


/-! ## Dyadic mesh on `[s, s + L]` -/


/-- The dyadic mesh length `h_k = L / 2^k`. -/
noncomputable def dyadLen (L : ℝ) (k : ℕ) : ℝ := L / (2 : ℝ) ^ k

lemma dyadLen_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < dyadLen L k := by
  unfold dyadLen
  positivity

lemma dyadLen_nonneg {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : 0 ≤ dyadLen L k := by
  unfold dyadLen
  positivity

lemma dyadLen_zero (L : ℝ) : dyadLen L 0 = L := by
  simp [dyadLen]

lemma dyadLen_succ (L : ℝ) (k : ℕ) : dyadLen L (k + 1) = dyadLen L k / 2 := by
  unfold dyadLen
  rw [pow_succ]
  field_simp

lemma dyadLen_two_mul (L : ℝ) (k : ℕ) :
    dyadLen L k = 2 * dyadLen L (k + 1) := by
  rw [dyadLen_succ]; ring

/-- The left endpoint index of the dyadic mesh point below `t` at level `k`
(forced to index `0` at level `0`). -/
noncomputable def dyadIdx (L s t : ℝ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else min (2 ^ k) ⌊(t - s) / dyadLen L k⌋₊

/-- The dyadic mesh point below `t` at level `k`. -/
noncomputable def dyadApprox (L s : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  s + (dyadIdx L s t k : ℝ) * dyadLen L k

lemma dyadIdx_zero (L s t : ℝ) : dyadIdx L s t 0 = 0 := by
  simp [dyadIdx]

lemma dyadApprox_zero (L s t : ℝ) : dyadApprox L s 0 t = s := by
  simp [dyadApprox, dyadIdx]

lemma dyadIdx_le_pow (L s t : ℝ) (k : ℕ) : dyadIdx L s t k ≤ 2 ^ k := by
  unfold dyadIdx
  split_ifs with hk
  · subst hk; norm_num
  · exact min_le_left _ _

lemma dyadApprox_ge {L : ℝ} (hL : 0 ≤ L) (s t : ℝ) (k : ℕ) :
    s ≤ dyadApprox L s k t := by
  unfold dyadApprox
  have h : 0 ≤ (dyadIdx L s t k : ℝ) * dyadLen L k := by
    apply mul_nonneg (Nat.cast_nonneg _) (dyadLen_nonneg hL k)
  linarith

lemma dyadApprox_le_top {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (ht : t ≤ s + L) (k : ℕ) :
    dyadApprox L s k t ≤ s + L := by
  unfold dyadApprox
  have hlen : 0 < dyadLen L k := dyadLen_pos hL k
  have hidx : (dyadIdx L s t k : ℝ) ≤ (2 : ℝ) ^ k := by
    have h := dyadIdx_le_pow L s t k
    calc (dyadIdx L s t k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h
      _ = (2 : ℝ) ^ k := by push_cast; ring
  have hmul : (dyadIdx L s t k : ℝ) * dyadLen L k ≤ (2 : ℝ) ^ k * dyadLen L k :=
    mul_le_mul_of_nonneg_right hidx hlen.le
  have heq : (2 : ℝ) ^ k * dyadLen L k = L := by
    unfold dyadLen
    field_simp
  linarith

lemma dyadApprox_le {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (ht : t ≤ s + L) (k : ℕ) :
    dyadApprox L s k t ≤ t := by
  unfold dyadApprox
  have hlen : 0 < dyadLen L k := dyadLen_pos hL k
  by_cases hk : k = 0
  · subst hk
    rw [dyadIdx_zero]; simp [hst]
  · have hidx_le : (dyadIdx L s t k : ℝ) ≤ (t - s) / dyadLen L k := by
      unfold dyadIdx
      rw [ite_eq_right hk]
      have hnonneg : 0 ≤ (t - s) / dyadLen L k := div_nonneg (by linarith) hlen.le
      have hxle : (t - s) / dyadLen L k ≤ (2 : ℝ) ^ k := by
        rw [div_le_iff₀ hlen]
        have := ht
        have h2 : dyadLen L k * (2 : ℝ) ^ k = L := by
          unfold dyadLen; field_simp
        nlinarith [h2]
      by_cases hcase : (2 : ℝ) ^ k ≤ (t - s) / dyadLen L k
      · have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
        have hfloor : ⌊(t - s) / dyadLen L k⌋₊ = 2 ^ k := by
          have hlt : (t - s) / dyadLen L k = (2 : ℝ) ^ k := le_antisymm hxle hcase
          rw [hlt, ← hcast, Nat.floor_natCast]
        rw [hfloor, min_self, hcast]
        exact hcase
      · have hfloor : ⌊(t - s) / dyadLen L k⌋₊ < 2 ^ k := by
          rw [Nat.floor_lt hnonneg]
          push_cast
          exact lt_of_not_ge hcase
        rw [min_eq_right (le_of_lt hfloor)]
        exact Nat.floor_le hnonneg
    have hmul := mul_le_mul_of_nonneg_right hidx_le hlen.le
    have hdiv : ((t - s) / dyadLen L k) * dyadLen L k = t - s := by
      field_simp
    linarith

lemma dyadApprox_sub_lt {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (ht : t ≤ s + L)
    {k : ℕ} (hk : 1 ≤ k) :
    t - dyadApprox L s k t < dyadLen L k := by
  unfold dyadApprox
  have hlen : 0 < dyadLen L k := dyadLen_pos hL k
  have hk0 : k ≠ 0 := by omega
  have hnonneg : 0 ≤ (t - s) / dyadLen L k := div_nonneg (by linarith) hlen.le
  have hxle : (t - s) / dyadLen L k ≤ (2 : ℝ) ^ k := by
    rw [div_le_iff₀ hlen]
    have h2 : dyadLen L k * (2 : ℝ) ^ k = L := by unfold dyadLen; field_simp
    nlinarith [h2, ht]
  unfold dyadIdx
  rw [ite_eq_right hk0]
  by_cases hcase : (2 : ℝ) ^ k ≤ (t - s) / dyadLen L k
  · have hx : (t - s) / dyadLen L k = (2 : ℝ) ^ k := le_antisymm hxle hcase
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
    have hfloor : ⌊(t - s) / dyadLen L k⌋₊ = 2 ^ k := by
      rw [hx, ← hcast, Nat.floor_natCast]
    rw [hfloor, min_self]
    have hlen2 : dyadLen L k * (2 : ℝ) ^ k = L := by unfold dyadLen; field_simp
    have ht_eq : t = s + L := by
      have hmul : ((t - s) / dyadLen L k) * dyadLen L k = t - s := by
        field_simp
      rw [hx] at hmul
      have : (2 : ℝ) ^ k * dyadLen L k = L := by rw [mul_comm]; exact hlen2
      linarith
    rw [hcast, ht_eq]
    have hsum : s + (2 : ℝ) ^ k * dyadLen L k = s + L := by
      rw [mul_comm]; rw [hlen2]
    rw [hsum]
    linarith
  · have hfloor_lt : ⌊(t - s) / dyadLen L k⌋₊ < 2 ^ k := by
      rw [Nat.floor_lt hnonneg]
      push_cast
      exact lt_of_not_ge hcase
    rw [min_eq_right (le_of_lt hfloor_lt)]
    have hlt := Nat.lt_floor_add_one ((t - s) / dyadLen L k)
    have hlt' : (t - s) / dyadLen L k < (⌊(t - s) / dyadLen L k⌋₊ : ℝ) + 1 := hlt
    have hmul : (t - s) < ((⌊(t - s) / dyadLen L k⌋₊ : ℝ) + 1) * dyadLen L k := by
      have := mul_lt_mul_of_pos_right hlt' hlen
      rwa [div_mul_cancel₀ _ hlen.ne'] at this
    have hmul2 : ((⌊(t - s) / dyadLen L k⌋₊ : ℝ) + 1) * dyadLen L k =
        (⌊(t - s) / dyadLen L k⌋₊ : ℝ) * dyadLen L k + dyadLen L k := by ring
    linarith



lemma dyadIdx_double_le {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (k : ℕ) :
    2 * dyadIdx L s t k ≤ dyadIdx L s t (k + 1) := by
  by_cases hk : k = 0
  · subst hk
    simp [dyadIdx_zero]
  · unfold dyadIdx
    rw [ite_eq_right hk, ite_eq_right (by omega : k + 1 ≠ 0)]
    have hlen : 0 < dyadLen L k := dyadLen_pos hL k
    have hx0 : 0 ≤ (t - s) / dyadLen L k := div_nonneg (by linarith) hlen.le
    have hrel : (t - s) / dyadLen L (k + 1) = 2 * ((t - s) / dyadLen L k) := by
      rw [dyadLen_succ]
      field_simp
    have hfloor2 : 2 * ⌊(t - s) / dyadLen L k⌋₊ ≤
        ⌊(t - s) / dyadLen L (k + 1)⌋₊ := by
      rw [hrel]
      apply Nat.le_floor
      have hf : (⌊(t - s) / dyadLen L k⌋₊ : ℝ) ≤ (t - s) / dyadLen L k :=
        Nat.floor_le hx0
      push_cast
      linarith
    by_cases hfA : ⌊(t - s) / dyadLen L k⌋₊ ≤ 2 ^ k
    · rw [min_eq_right hfA]
      exact le_min (by omega) hfloor2
    · rw [min_eq_left (le_of_not_ge hfA)]
      have hf_ge : 2 ^ k + 1 ≤ ⌊(t - s) / dyadLen L k⌋₊ := by omega
      have hx_ge : ((2 ^ k + 1 : ℕ) : ℝ) ≤ (t - s) / dyadLen L k :=
        le_trans (by exact_mod_cast hf_ge) (Nat.floor_le hx0)
      have hfloor2_ge : 2 * 2 ^ k ≤ ⌊(t - s) / dyadLen L (k + 1)⌋₊ := by
        rw [hrel]
        apply Nat.le_floor
        push_cast at hx_ge ⊢
        nlinarith
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      rw [hpow]
      exact le_min le_rfl hfloor2_ge

lemma dyadIdx_succ_le_two_mul_add_two {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (k : ℕ) :
    dyadIdx L s t (k + 1) ≤ 2 * dyadIdx L s t k + 2 := by
  by_cases hk : k = 0
  · subst hk
    have h := dyadIdx_le_pow L s t 1
    rw [dyadIdx_zero]
    simpa using h
  · unfold dyadIdx
    rw [ite_eq_right hk, ite_eq_right (by omega : k + 1 ≠ 0)]
    have hlen : 0 < dyadLen L k := dyadLen_pos hL k
    have hx0 : 0 ≤ (t - s) / dyadLen L k := div_nonneg (by linarith) hlen.le
    have hrel : (t - s) / dyadLen L (k + 1) = 2 * ((t - s) / dyadLen L k) := by
      rw [dyadLen_succ]
      field_simp
    have hlt := Nat.lt_floor_add_one ((t - s) / dyadLen L k)
    have hlt2 : 2 * ((t - s) / dyadLen L k) <
        2 * ((⌊(t - s) / dyadLen L k⌋₊ : ℝ) + 1) := by nlinarith
    have hfloor2_lt : ⌊(t - s) / dyadLen L (k + 1)⌋₊ <
        2 * ⌊(t - s) / dyadLen L k⌋₊ + 2 := by
      rw [hrel]
      rw [Nat.floor_lt (by positivity)]
      push_cast
      nlinarith
    have hmin : min (2 ^ (k + 1)) ⌊(t - s) / dyadLen L (k + 1)⌋₊ ≤
        2 * ⌊(t - s) / dyadLen L k⌋₊ + 1 := by
      refine le_trans (min_le_right _ _) ?_
      omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    by_cases hfA : ⌊(t - s) / dyadLen L k⌋₊ ≤ 2 ^ k
    · rw [min_eq_right hfA]; omega
    · rw [min_eq_left (le_of_not_ge hfA)]
      have h := min_le_left (2 ^ (k + 1)) ⌊(t - s) / dyadLen L (k + 1)⌋₊
      rw [hpow] at h
      omega

lemma dyadApprox_succ_step {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (k : ℕ) :
    dyadApprox L s (k + 1) t =
      dyadApprox L s k t +
        ((dyadIdx L s t (k + 1) - 2 * dyadIdx L s t k : ℕ) : ℝ) * dyadLen L (k + 1) := by
  have hle := dyadIdx_double_le hL hst k
  have hcast : ((dyadIdx L s t (k + 1) - 2 * dyadIdx L s t k : ℕ) : ℝ) =
      (dyadIdx L s t (k + 1) : ℝ) - 2 * (dyadIdx L s t k : ℝ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hcast]
  unfold dyadApprox
  rw [dyadLen_two_mul L k]
  ring

lemma dyadApprox_mono {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (k : ℕ) :
    dyadApprox L s k t ≤ dyadApprox L s (k + 1) t := by
  rw [dyadApprox_succ_step hL hst k]
  have hlen : 0 ≤ dyadLen L (k + 1) := (dyadLen_pos hL (k + 1)).le
  have hm : 0 ≤ ((dyadIdx L s t (k + 1) - 2 * dyadIdx L s t k : ℕ) : ℝ) := Nat.cast_nonneg _
  have := mul_nonneg hm hlen
  linarith

lemma dyadLen_tendsto_zero (L : ℝ) :
    Tendsto (fun k : ℕ => dyadLen L k) atTop (𝓝 0) := by
  have hgeom : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have h := hgeom.const_mul L
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards with k
  unfold dyadLen
  rw [div_eq_mul_inv]
  congr 1
  simp

lemma dyadApprox_tendsto {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (ht : t ≤ s + L) :
    Tendsto (fun k : ℕ => dyadApprox L s k t) atTop (𝓝 t) := by
  have hlen := dyadLen_tendsto_zero L
  have hzero : Tendsto (fun k : ℕ => t - dyadApprox L s k t) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have := dyadApprox_le hL hst ht k
      linarith
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact (dyadApprox_sub_lt hL hst ht hk).le
    · exact hlen
  have h : Tendsto (fun k : ℕ => t - (t - dyadApprox L s k t)) atTop (𝓝 (t - 0)) :=
    (tendsto_const_nhds (x := t)).sub hzero
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards with k
  ring



lemma dyadApprox_eq_top {L s : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    dyadApprox L s k (s + L) = s + L := by
  unfold dyadApprox
  have hk0 : k ≠ 0 := by omega
  have hlen : 0 < dyadLen L k := dyadLen_pos hL k
  unfold dyadIdx
  rw [ite_eq_right hk0]
  have hval : ((s + L) - s) / dyadLen L k = (2 : ℝ) ^ k := by
    unfold dyadLen
    field_simp
    ring
  rw [hval]
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
  rw [← hcast, Nat.floor_natCast, min_self, hcast]
  have hlen2 : dyadLen L k * (2 : ℝ) ^ k = L := by unfold dyadLen; field_simp
  rw [mul_comm, hlen2]

lemma dyadIdx_eq_top_imp {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (ht : t ≤ s + L)
    {k : ℕ} (hk : 1 ≤ k) (hidx : dyadIdx L s t k = 2 ^ k) : t = s + L := by
  have hk0 : k ≠ 0 := by omega
  have hlen : 0 < dyadLen L k := dyadLen_pos hL k
  have hnonneg : 0 ≤ (t - s) / dyadLen L k := div_nonneg (by linarith) hlen.le
  unfold dyadIdx at hidx
  rw [ite_eq_right hk0] at hidx
  have hfloor_ge : (2 ^ k : ℕ) ≤ ⌊(t - s) / dyadLen L k⌋₊ := by
    by_contra hlt
    push Not at hlt
    have : min (2 ^ k) ⌊(t - s) / dyadLen L k⌋₊ = ⌊(t - s) / dyadLen L k⌋₊ :=
      min_eq_right (le_of_lt hlt)
    rw [this] at hidx
    omega
  have hge : (2 : ℝ) ^ k ≤ (t - s) / dyadLen L k := by
    have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊(t - s) / dyadLen L k⌋₊ : ℝ) := by
      exact_mod_cast hfloor_ge
    have h2 := Nat.floor_le hnonneg
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
    linarith
  have hle : (t - s) / dyadLen L k ≤ (2 : ℝ) ^ k := by
    rw [div_le_iff₀ hlen]
    have h2 : dyadLen L k * (2 : ℝ) ^ k = L := by unfold dyadLen; field_simp
    nlinarith [h2, ht]
  have heq : (t - s) / dyadLen L k = (2 : ℝ) ^ k := le_antisymm hle hge
  have hmul : ((t - s) / dyadLen L k) * dyadLen L k = t - s := by field_simp
  rw [heq] at hmul
  have h2 : dyadLen L k * (2 : ℝ) ^ k = L := by unfold dyadLen; field_simp
  have : (2 : ℝ) ^ k * dyadLen L k = L := by rw [mul_comm, h2]
  linarith

/-- The local dyadic oscillation at level `k`: the square root of the sum of
squared increments of `E` over the two subintervals of every level-`k` cell. -/
noncomputable def dyadOsc {X : Type*} (E : X → ℝ → ℝ) (L s : ℝ) (k : ℕ) (x : X) : ℝ :=
  Real.sqrt (∑ j : Fin (2 ^ k),
    ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
        E x (s + (j : ℝ) * dyadLen L k)) ^ 2 +
      (E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
        E x (s + (j : ℝ) * dyadLen L k)) ^ 2))

lemma dyadOsc_nonneg {X : Type*} (E : X → ℝ → ℝ) (L s : ℝ) (k : ℕ) (x : X) :
    0 ≤ dyadOsc E L s k x := Real.sqrt_nonneg _

lemma dyadOsc_sq {X : Type*} (E : X → ℝ → ℝ) (L s : ℝ) (k : ℕ) (x : X) :
    (dyadOsc E L s k x) ^ 2 =
      ∑ j : Fin (2 ^ k),
        ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2 +
          (E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2) := by
  unfold dyadOsc
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg fun j _ => by positivity

lemma dyadOsc_abs_le {X : Type*} (E : X → ℝ → ℝ) (L s : ℝ) (k : ℕ) (x : X)
    (j : Fin (2 ^ k)) :
    |E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
        E x (s + (j : ℝ) * dyadLen L k)| ≤ dyadOsc E L s k x ∧
      |E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
        E x (s + (j : ℝ) * dyadLen L k)| ≤ dyadOsc E L s k x := by
  constructor
  · have hle : (E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
        E x (s + (j : ℝ) * dyadLen L k)) ^ 2 ≤
        ∑ i : Fin (2 ^ k),
          ((E x (s + (i : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
              E x (s + (i : ℝ) * dyadLen L k)) ^ 2 +
            (E x (s + (i : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
              E x (s + (i : ℝ) * dyadLen L k)) ^ 2) := by
      have hsum := Finset.single_le_sum
        (f := fun i : Fin (2 ^ k) =>
          (E x (s + (i : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
              E x (s + (i : ℝ) * dyadLen L k)) ^ 2 +
            (E x (s + (i : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
              E x (s + (i : ℝ) * dyadLen L k)) ^ 2)
        (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
      exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hsum
    have := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq_eq_abs] at this
    exact this
  · have hle : (E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
        E x (s + (j : ℝ) * dyadLen L k)) ^ 2 ≤
        ∑ i : Fin (2 ^ k),
          ((E x (s + (i : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
              E x (s + (i : ℝ) * dyadLen L k)) ^ 2 +
            (E x (s + (i : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
              E x (s + (i : ℝ) * dyadLen L k)) ^ 2) := by
      have hsum := Finset.single_le_sum
        (f := fun i : Fin (2 ^ k) =>
          (E x (s + (i : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
              E x (s + (i : ℝ) * dyadLen L k)) ^ 2 +
            (E x (s + (i : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
              E x (s + (i : ℝ) * dyadLen L k)) ^ 2)
        (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
      have hle' : (E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k)) ^ 2 ≤
          (E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
              E x (s + (j : ℝ) * dyadLen L k)) ^ 2 +
            (E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
              E x (s + (j : ℝ) * dyadLen L k)) ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      exact le_trans hle' hsum
    have := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq_eq_abs] at this
    exact this
/-- Pointwise increment bound by the local oscillation. -/
lemma dyadApprox_increment_le_osc {X : Type*} (E : X → ℝ → ℝ)
    {L s t : ℝ} (hL : 0 < L) (hst : s ≤ t) (ht : t ≤ s + L) (k : ℕ) (x : X) :
    |E x (dyadApprox L s (k + 1) t) - E x (dyadApprox L s k t)| ≤
      dyadOsc E L s k x := by
  set j := dyadIdx L s t k with hjdef
  set mm := dyadIdx L s t (k + 1) - 2 * dyadIdx L s t k with hmdef
  have hstep := dyadApprox_succ_step hL hst k
  have hmm_le : mm ≤ 2 := by
    have h1 := dyadIdx_succ_le_two_mul_add_two hL hst k
    have h2 := dyadIdx_double_le hL hst k
    omega
  have happrox_k : dyadApprox L s k t = s + (j : ℝ) * dyadLen L k := by
    rfl
  by_cases hj : j < 2 ^ k
  · let jf : Fin (2 ^ k) := ⟨j, hj⟩
    have hosc := dyadOsc_abs_le E L s k x jf
    have hstep' : dyadApprox L s (k + 1) t =
        s + (j : ℝ) * dyadLen L k + (mm : ℝ) * dyadLen L (k + 1) := by
      rw [hstep, happrox_k]
    have hmm_cases : mm = 0 ∨ mm = 1 ∨ mm = 2 := by omega
    rcases hmm_cases with h0 | h1 | h2
    · rw [hstep', happrox_k, h0, Nat.cast_zero, zero_mul, add_zero, sub_self, abs_zero]
      exact dyadOsc_nonneg E L s k x
    · rw [hstep', happrox_k, h1, show ((1 : ℕ) : ℝ) = 1 by norm_num, one_mul]
      exact hosc.1
    · rw [hstep', happrox_k, h2, show ((2 : ℕ) : ℝ) = 2 by norm_num]
      exact hosc.2
  · have hjtop : j = 2 ^ k := by
      have := dyadIdx_le_pow L s t k; omega
    have hk1 : 1 ≤ k := by
      by_contra hklt
      have hkz : k = 0 := by omega
      subst hkz
      simp [hjdef, dyadIdx_zero] at hjtop
    have ht_eq : t = s + L := dyadIdx_eq_top_imp hL hst ht hk1 hjtop
    rw [ht_eq, dyadApprox_eq_top hL hk1, dyadApprox_eq_top hL (by omega : 1 ≤ k + 1)]
    rw [sub_self, abs_zero]
    exact dyadOsc_nonneg E L s k x


lemma lintegral_finset_sum' {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : AEMeasurable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, AEMeasurable (f i) μ :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum_meas : AEMeasurable (fun x => ∑ i ∈ s, f i x) μ :=
        Finset.aemeasurable_fun_sum s hfs
      have hpoint : (fun x => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x := by
        funext x; rw [Finset.sum_insert ha]
      rw [hpoint, lintegral_add_left' hfa, ih hfs, Finset.sum_insert ha]

lemma aemeasurable_dyadOsc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : X → ℝ → ℝ} (hE : ∀ t, AEMeasurable (fun x => E x t) μ) (L s : ℝ) (k : ℕ) :
    AEMeasurable (dyadOsc E L s k) μ := by
  unfold dyadOsc
  refine Real.continuous_sqrt.measurable.comp_aemeasurable ?_
  refine Finset.aemeasurable_fun_sum Finset.univ ?_
  intro j _
  have hsq : ∀ {f : X → ℝ}, AEMeasurable f μ → AEMeasurable (fun x => (f x) ^ 2) μ := by
    intro f hf
    have hm := hf.mul hf
    have hfun : (fun x => (f x) ^ 2) = f * f := by funext x; simp [pow_two]
    rw [hfun]
    exact hm
  have h1 : AEMeasurable (fun x => E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
      E x (s + (j : ℝ) * dyadLen L k)) μ := by
    have hm := (hE (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1))).sub
      (hE (s + (j : ℝ) * dyadLen L k))
    have hfun : ((fun x => E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1))) -
        fun x => E x (s + (j : ℝ) * dyadLen L k)) =
        fun x => E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k) := by funext x; rfl
    rw [hfun] at hm
    exact hm
  have h2 : AEMeasurable (fun x => E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
      E x (s + (j : ℝ) * dyadLen L k)) μ := by
    have hm := (hE (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1))).sub
      (hE (s + (j : ℝ) * dyadLen L k))
    have hfun : ((fun x => E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1))) -
        fun x => E x (s + (j : ℝ) * dyadLen L k)) =
        fun x => E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k) := by funext x; rfl
    rw [hfun] at hm
    exact hm
  have hsum := (hsq h1).add (hsq h2)
  have hfun2 : ((fun x => (E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k)) ^ 2) +
        fun x => (E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k)) ^ 2) =
      fun x => (E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k)) ^ 2 +
        (E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k)) ^ 2 := by funext x; rfl
  rw [hfun2] at hsum
  exact hsum

lemma lintegral_dyadOsc_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (E : X → ℝ → ℝ) (hE : ∀ t, AEMeasurable (fun x => E x t) μ)
    {L s A d : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hd : 0 < d)
    (hinc : ∀ t t', s ≤ t → t ≤ t' → t' ≤ s + L →
      ∫⁻ x, ENNReal.ofReal ((E x t' - E x t) ^ 2) ∂μ ≤
        ENNReal.ofReal ((A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2))
    (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((dyadOsc E L s k x) ^ 2) ∂μ ≤
      ENNReal.ofReal ((A * Real.sqrt (2 * (2 : ℝ) ^ k) *
        min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ^ 2) := by
  have hlen : 0 < dyadLen L k := dyadLen_pos hL k
  have hlen' : 0 < dyadLen L (k + 1) := dyadLen_pos hL (k + 1)
  have hsqrt_d : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  set g : ℝ → ℝ := fun u => min (Real.sqrt u) (u / Real.sqrt d) with hgdef
  set B : ℝ := A * g (dyadLen L k) with hBdef
  have hg_len_nonneg : 0 ≤ g (dyadLen L k) :=
    le_min (Real.sqrt_nonneg _) (div_nonneg hlen.le hsqrt_d)
  have hB_nonneg : 0 ≤ B := mul_nonneg hA hg_len_nonneg
  -- single increment bound at scale `dyadLen L k`
  have hsingle : ∀ t t', s ≤ t → t ≤ t' → t' ≤ s + L → t' - t ≤ dyadLen L k →
      ∫⁻ x, ENNReal.ofReal ((E x t' - E x t) ^ 2) ∂μ ≤ ENNReal.ofReal (B ^ 2) := by
    intro t t' h1 h2 h3 hdt
    have h := hinc t t' h1 h2 h3
    have hdt0 : 0 ≤ t' - t := by linarith
    have hgmono : g (t' - t) ≤ g (dyadLen L k) := by
      apply min_le_min
      · exact Real.sqrt_le_sqrt hdt
      · exact div_le_div_of_nonneg_right hdt hsqrt_d
    have hg0 : 0 ≤ g (t' - t) :=
      le_min (Real.sqrt_nonneg _) (div_nonneg hdt0 hsqrt_d)
    have hAg : A * g (t' - t) ≤ B := by
      rw [hBdef]
      exact mul_le_mul_of_nonneg_left hgmono hA
    have hAg0 : 0 ≤ A * g (t' - t) := mul_nonneg hA hg0
    refine h.trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ hAg0 hAg 2
  -- the two increments for each cell
  have hcell : ∀ j : Fin (2 ^ k),
      ∫⁻ x, ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k)) ^ 2) ∂μ ≤ ENNReal.ofReal (B ^ 2) ∧
      ∫⁻ x, ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k)) ^ 2) ∂μ ≤ ENNReal.ofReal (B ^ 2) := by
    intro j
    have hjle : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
      have hlt : (j : ℕ) < 2 ^ k := j.2
      have hcast : ((j : ℕ) : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hlt
      have h2 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
      linarith
    have hjle0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hlen2 : (2 : ℝ) ^ k * dyadLen L k = L := by unfold dyadLen; field_simp
    have hlen_top : s + (2 : ℝ) ^ k * dyadLen L k = s + L := by rw [hlen2]
    have hbase_ge : s ≤ s + (j : ℝ) * dyadLen L k := by
      have : 0 ≤ (j : ℝ) * dyadLen L k := mul_nonneg hjle0 hlen.le
      linarith
    have hbase_le : s + (j : ℝ) * dyadLen L k ≤ s + L := by
      have h1 : (j : ℝ) * dyadLen L k ≤ (2 : ℝ) ^ k * dyadLen L k :=
        mul_le_mul_of_nonneg_right (by linarith) hlen.le
      linarith
    constructor
    · refine hsingle _ _ hbase_ge (by linarith [hlen'.le]) ?_ ?_
      · calc s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)
            ≤ s + (j : ℝ) * dyadLen L k + dyadLen L k := by
              have hs := dyadLen_succ L k
              linarith
          _ = s + ((j : ℝ) + 1) * dyadLen L k := by ring
          _ ≤ s + (2 : ℝ) ^ k * dyadLen L k := by
              have hm := mul_le_mul_of_nonneg_right hjle hlen.le
              linarith [hm]
          _ = s + L := hlen_top
      · calc s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1) -
              (s + (j : ℝ) * dyadLen L k)
            = dyadLen L (k + 1) := by ring
          _ ≤ dyadLen L k := by
              have hs := dyadLen_succ L k
              linarith
    · refine hsingle _ _ hbase_ge (by linarith [hlen'.le]) ?_ ?_
      · have h2 : dyadLen L k = 2 * dyadLen L (k + 1) := dyadLen_two_mul L k
        have hcalc : s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1) =
            s + ((j : ℝ) + 1) * dyadLen L k := by
          rw [← h2]; ring
        rw [hcalc]
        have hm := mul_le_mul_of_nonneg_right hjle hlen.le
        calc s + ((j : ℝ) + 1) * dyadLen L k ≤ s + (2 : ℝ) ^ k * dyadLen L k := by
              linarith [hm]
          _ = s + L := hlen_top
      · have hsub : s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1) -
            (s + (j : ℝ) * dyadLen L k) = 2 * dyadLen L (k + 1) := by ring
        rw [hsub, dyadLen_two_mul L k]
  -- sum of the term integrals
  have hterms : ∀ j : Fin (2 ^ k),
      AEMeasurable (fun x => ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k)) ^ 2)) μ ∧
      AEMeasurable (fun x => ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
          E x (s + (j : ℝ) * dyadLen L k)) ^ 2)) μ := by
    intro j
    have hsqm : ∀ {f : X → ℝ}, AEMeasurable f μ → AEMeasurable (fun x => (f x) ^ 2) μ := by
      intro f hf
      have hm := hf.mul hf
      have hfun : (fun x => (f x) ^ 2) = f * f := by funext x; simp [pow_two]
      rw [hfun]
      exact hm
    constructor
    · apply ENNReal.measurable_ofReal.comp_aemeasurable
      apply hsqm
      have hm := (hE (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1))).sub
        (hE (s + (j : ℝ) * dyadLen L k))
      have hfun : ((fun x => E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1))) -
          fun x => E x (s + (j : ℝ) * dyadLen L k)) =
          fun x => E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k) := by funext x; rfl
      rw [hfun] at hm
      exact hm
    · apply ENNReal.measurable_ofReal.comp_aemeasurable
      apply hsqm
      have hm := (hE (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1))).sub
        (hE (s + (j : ℝ) * dyadLen L k))
      have hfun : ((fun x => E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1))) -
          fun x => E x (s + (j : ℝ) * dyadLen L k)) =
          fun x => E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k) := by funext x; rfl
      rw [hfun] at hm
      exact hm
  -- evaluate the lintegral
  have hstep : ∫⁻ x, ENNReal.ofReal ((dyadOsc E L s k x) ^ 2) ∂μ =
      ∑ j : Fin (2 ^ k),
        ((∫⁻ x, ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2) ∂μ) +
         (∫⁻ x, ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2) ∂μ)) := by
    simp_rw [dyadOsc_sq]
    -- rewrite ofReal of the sum
    have hfun1 : (fun x => ENNReal.ofReal ((∑ j : Fin (2 ^ k),
        ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2 +
          (E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2)))) =
        (fun x => ∑ j : Fin (2 ^ k),
          (ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
              E x (s + (j : ℝ) * dyadLen L k)) ^ 2) +
           ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
              E x (s + (j : ℝ) * dyadLen L k)) ^ 2))) := by
      funext x
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
      apply Finset.sum_congr rfl
      intro j _
      rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    rw [hfun1]
    have hmeas_sum : ∀ (f : Fin (2 ^ k) → X → ℝ≥0∞),
        (∀ j, AEMeasurable (f j) μ) →
        AEMeasurable (fun x => ∑ j : Fin (2 ^ k), f j x) μ := by
      intro f hf
      exact Finset.aemeasurable_fun_sum Finset.univ (fun j _ => hf j)
    have hsum_split : (fun x => ∑ j : Fin (2 ^ k),
        (ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2) +
         ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2))) =
        (fun x => ∑ j : Fin (2 ^ k),
          (ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
              E x (s + (j : ℝ) * dyadLen L k)) ^ 2)) +
          ∑ j : Fin (2 ^ k),
            (ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
              E x (s + (j : ℝ) * dyadLen L k)) ^ 2))) := by
      funext x; rw [Finset.sum_add_distrib]
    rw [hsum_split]
    rw [lintegral_add_left' (hmeas_sum (fun j x => ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2)) (fun j => (hterms j).1))]
    rw [lintegral_finset_sum' Finset.univ _ (fun j _ => (hterms j).1)]
    rw [lintegral_finset_sum' Finset.univ _ (fun j _ => (hterms j).2)]
    rw [Finset.sum_add_distrib]
  rw [hstep]
  calc ∑ j : Fin (2 ^ k),
        ((∫⁻ x, ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2) ∂μ) +
         (∫⁻ x, ENNReal.ofReal ((E x (s + (j : ℝ) * dyadLen L k + 2 * dyadLen L (k + 1)) -
            E x (s + (j : ℝ) * dyadLen L k)) ^ 2) ∂μ))
      ≤ ∑ _j : Fin (2 ^ k), (ENNReal.ofReal (B ^ 2) + ENNReal.ofReal (B ^ 2)) := by
        apply Finset.sum_le_sum
        intro j _
        exact add_le_add (hcell j).1 (hcell j).2
    _ = ∑ _j : Fin (2 ^ k), (2 * ENNReal.ofReal (B ^ 2)) := by
        apply Finset.sum_congr rfl; intro j _; ring
    _ = (2 : ℝ≥0∞) ^ k * (2 * ENNReal.ofReal (B ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_cast
    _ = ENNReal.ofReal ((A * Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ^ 2) := by
        have h2B : (2 : ℝ≥0∞) * ENNReal.ofReal (B ^ 2) =
            ENNReal.ofReal (2 * B ^ 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        rw [h2B]
        have hpowcast : ((2 : ℝ≥0∞) ^ k) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
        rw [hpowcast]
        rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (2 : ℝ) ^ k)]
        congr 1
        rw [hBdef, hgdef]
        have hsq : Real.sqrt (2 * (2 : ℝ) ^ k) ^ 2 = 2 * (2 : ℝ) ^ k := by
          rw [Real.sq_sqrt]; positivity
        have hsqB : (A * min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ^ 2 =
            A ^ 2 * min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) ^ 2 := by
          ring
        calc (2 : ℝ) ^ k * (2 * (A * min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ^ 2)
            = (2 * (2 : ℝ) ^ k) * (A * min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ^ 2 := by ring
          _ = Real.sqrt (2 * (2 : ℝ) ^ k) ^ 2 *
                (A * min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ^ 2 := by
                rw [hsq]
          _ = (A * Real.sqrt (2 * (2 : ℝ) ^ k) *
                min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ^ 2 := by
                ring


lemma dyad_telescope_bound {X : Type*} (E : X → ℝ → ℝ) {L s : ℝ} (hL : 0 < L)
    (hzero : ∀ x, E x s = 0)
    (hcont : ∀ x, ContinuousOn (fun t => E x t) (Set.Icc s (s + L))) :
    ∀ (x : X) (t : ℝ), t ∈ Set.Icc s (s + L) →
      ENNReal.ofReal |E x t| ≤ ⨆ K : ℕ,
        ENNReal.ofReal (∑ k ∈ Finset.range K, dyadOsc E L s k x) := by
  intro x t ht
  set a : ℕ → ℝ := fun k => dyadApprox L s k t with ha
  have hst : s ≤ t := ht.1
  have htT : t ≤ s + L := ht.2
  have hat : Tendsto a atTop (𝓝 t) := dyadApprox_tendsto hL hst htT
  have hamem : ∀ᶠ k : ℕ in atTop, a k ∈ Set.Icc s (s + L) := by
    filter_upwards with k
    exact ⟨dyadApprox_ge hL.le s t k, dyadApprox_le_top hL hst htT k⟩
  have hatw : Tendsto a atTop (𝓝[Set.Icc s (s + L)] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hat, hamem⟩
  have hcont_at : ContinuousWithinAt (fun u => E x u) (Set.Icc s (s + L)) t :=
    (hcont x).continuousWithinAt ht
  have hcomp : Tendsto (fun k => E x (a k)) atTop (𝓝 (E x t)) :=
    hcont_at.tendsto.comp hatw
  have hcomp_abs : Tendsto (fun k => |E x (a k)|) atTop (𝓝 |E x t|) :=
    hcomp.abs
  have hcomp_enn : Tendsto (fun k => ENNReal.ofReal |E x (a k)|) atTop
      (𝓝 (ENNReal.ofReal |E x t|)) := ENNReal.tendsto_ofReal hcomp_abs
  refine le_of_tendsto hcomp_enn ?_
  filter_upwards with k
  have htele : E x (a k) = ∑ j ∈ Finset.range k, (E x (a (j + 1)) - E x (a j)) := by
    have h := Finset.sum_range_sub (fun j => E x (a j)) k
    rw [h]
    have ha0 : a 0 = s := by simp [ha, dyadApprox_zero]
    rw [ha0, hzero x, sub_zero]
  have habs : |E x (a k)| ≤ ∑ j ∈ Finset.range k, dyadOsc E L s j x := by
    rw [htele]
    calc |∑ j ∈ Finset.range k, (E x (a (j + 1)) - E x (a j))|
        ≤ ∑ j ∈ Finset.range k, |E x (a (j + 1)) - E x (a j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, dyadOsc E L s j x := by
          apply Finset.sum_le_sum
          intro j _
          exact dyadApprox_increment_le_osc E hL hst htT j x
  have h1 : ENNReal.ofReal |E x (a k)| ≤
      ENNReal.ofReal (∑ j ∈ Finset.range k, dyadOsc E L s j x) :=
    ENNReal.ofReal_le_ofReal habs
  exact h1.trans (le_iSup (fun K : ℕ =>
    ENNReal.ofReal (∑ j ∈ Finset.range K, dyadOsc E L s j x)) k)

lemma dyadic_terminalSup_l2_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (E : X → ℝ → ℝ) {s T d A D : ℝ} (hsT : s ≤ T) (hd : 0 < d) (hA : 0 ≤ A)
    (hzero : ∀ x, E x s = 0)
    (hcont : ∀ x, ContinuousOn (fun t => E x t) (Set.Icc s T))
    (hmeas : ∀ t, AEMeasurable (fun x => E x t) μ)
    (hinc : ∀ t t', s ≤ t → t ≤ t' → t' ≤ T →
      ∫⁻ x, ENNReal.ofReal ((E x t' - E x t) ^ 2) ∂μ ≤
        ENNReal.ofReal ((A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2))
    (hD : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
        min (Real.sqrt (dyadLen (T - s) k)) (dyadLen (T - s) k / Real.sqrt d)) ≤ D) :
    (∫⁻ x, (sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|)) ^ 2 ∂μ) ≤
      ENNReal.ofReal ((A * D) ^ 2) := by
  rcases lt_or_eq_of_le hsT with hlt | heq
  · set L := T - s with hLdef
    have hL : 0 < L := sub_pos.mpr hlt
    have hTs : s + L = T := by rw [hLdef]; ring
    have hcontL : ∀ x, ContinuousOn (fun t => E x t) (Set.Icc s (s + L)) := by
      intro x
      simpa [hTs] using hcont x
    set S : ℕ → X → ℝ := fun K x => ∑ k ∈ Finset.range K, dyadOsc E L s k x with hSdef
    have hpoint : ∀ x, sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|) ≤
        ⨆ K : ℕ, ENNReal.ofReal (S K x) := by
      intro x
      apply sSup_le
      rintro _ ⟨t, rfl⟩
      have ht' : t.1 ∈ Set.Icc s (s + L) := by
        constructor
        · exact t.2.1
        · have hT : t.1 ≤ T := t.2.2
          exact hT.trans (le_of_eq hTs.symm)
      exact dyad_telescope_bound E hL hzero hcontL x t.1 ht'
    have hsquare : ∀ x, (sSup (Set.range fun t : Set.Icc s T =>
          ENNReal.ofReal |E x t.1|)) ^ 2 ≤
        ⨆ K : ℕ, (ENNReal.ofReal (S K x)) ^ 2 := by
      intro x
      calc (sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|)) ^ 2
          ≤ (⨆ K : ℕ, ENNReal.ofReal (S K x)) ^ 2 :=
            pow_le_pow_left₀ bot_le (hpoint x) 2
        _ = ⨆ K : ℕ, (ENNReal.ofReal (S K x)) ^ 2 := ENNReal.iSup_pow _ 2
    have hS_meas : ∀ K : ℕ, AEMeasurable (fun x => S K x) μ := by
      intro K
      refine Finset.aemeasurable_fun_sum (Finset.range K) ?_
      intro k _
      exact aemeasurable_dyadOsc hmeas L s k
    have hg_meas : ∀ K : ℕ, AEMeasurable (fun x => (ENNReal.ofReal (S K x)) ^ 2) μ := by
      intro K
      have h1 : AEMeasurable (fun x => ENNReal.ofReal (S K x)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable (hS_meas K)
      have hm := h1.mul h1
      have hfun : ((fun x => ENNReal.ofReal (S K x)) * fun x => ENNReal.ofReal (S K x)) =
          fun x => ENNReal.ofReal (S K x) * ENNReal.ofReal (S K x) := by
        funext x; rfl
      rw [hfun] at hm
      have hfun2 : (fun x => (ENNReal.ofReal (S K x)) ^ 2) =
          fun x => ENNReal.ofReal (S K x) * ENNReal.ofReal (S K x) := by
        funext x; ring
      rw [hfun2]
      exact hm
    have hg_mono : ∀ᵐ x ∂μ, Monotone (fun K : ℕ => (ENNReal.ofReal (S K x)) ^ 2) := by
      refine Filter.Eventually.of_forall fun x K L' hKL => ?_
      apply pow_le_pow_left₀ bot_le
      apply ENNReal.ofReal_le_ofReal
      have hsub : Finset.range K ⊆ Finset.range L' := Finset.range_mono hKL
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => dyadOsc_nonneg E L s k x)
    have hKD : ∀ K : ℕ, (∑ k ∈ Finset.range K,
        Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) ≤ D := by
      intro K
      have := hD K
      simpa [L] using this
    have hweight_nonneg : ∀ k : ℕ, 0 ≤ Real.sqrt (2 * (2 : ℝ) ^ k) *
        min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) := by
      intro k
      apply mul_nonneg (Real.sqrt_nonneg _)
      exact le_min (Real.sqrt_nonneg _) (div_nonneg (dyadLen_pos hL k).le (Real.sqrt_nonneg d))
    have hKbound : ∀ K : ℕ,
        ∫⁻ x, (ENNReal.ofReal (S K x)) ^ 2 ∂μ ≤ ENNReal.ofReal ((A * D) ^ 2) := by
      intro K
      let f : Fin K → X → ℝ := fun i x => dyadOsc E L s i.1 x
      let B : Fin K → ℝ := fun i => A * Real.sqrt (2 * (2 : ℝ) ^ i.1) *
        min (Real.sqrt (dyadLen L i.1)) (dyadLen L i.1 / Real.sqrt d)
      have hf0 : ∀ (i : Fin K) (x : X), 0 ≤ f i x := by
        intro i x; exact dyadOsc_nonneg E L s i.1 x
      have hfm : ∀ i, AEMeasurable (f i) μ := fun i => aemeasurable_dyadOsc hmeas L s i.1
      have hB : ∀ i, 0 ≤ B i := by
        intro i
        have h1 : 0 ≤ A * Real.sqrt (2 * (2 : ℝ) ^ i.1) :=
          mul_nonneg hA (Real.sqrt_nonneg _)
        exact mul_nonneg h1
          (le_min (Real.sqrt_nonneg _)
            (div_nonneg (dyadLen_pos hL i.1).le (Real.sqrt_nonneg d)))
      have hincL : ∀ t t', s ≤ t → t ≤ t' → t' ≤ s + L →
          ∫⁻ x, ENNReal.ofReal ((E x t' - E x t) ^ 2) ∂μ ≤
            ENNReal.ofReal ((A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2) := by
        intro t t' h1 h2 h3
        exact hinc t t' h1 h2 (hTs ▸ h3)
      have hF : ∀ i, ∫⁻ x, ENNReal.ofReal (f i x ^ 2) ∂μ ≤
          ENNReal.ofReal (B i ^ 2) := by
        intro i
        exact lintegral_dyadOsc_sq_le E hmeas hL hA hd hincL i.1
      have hmain := lintegral_sum_sq_le f hf0 hfm B hB hF
      have hSeq : ∀ x, S K x = ∑ i : Fin K, f i x := by
        intro x
        rw [hSdef]
        exact (Fin.sum_univ_eq_sum_range (fun k => dyadOsc E L s k x) K).symm
      have hrewrite : (fun x => (ENNReal.ofReal (S K x)) ^ 2) =
          fun x => ENNReal.ofReal ((∑ i : Fin K, f i x) ^ 2) := by
        funext x
        rw [hSeq x]
        have hnn : 0 ≤ ∑ i : Fin K, f i x := Finset.sum_nonneg fun i _ => hf0 i x
        rw [ENNReal.ofReal_pow hnn 2]
      calc ∫⁻ x, (ENNReal.ofReal (S K x)) ^ 2 ∂μ
          = ∫⁻ x, ENNReal.ofReal ((∑ i : Fin K, f i x) ^ 2) ∂μ := by rw [hrewrite]
        _ ≤ ENNReal.ofReal ((∑ i : Fin K, B i) ^ 2) := hmain
        _ ≤ ENNReal.ofReal ((A * D) ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have hsumB : ∑ i : Fin K, B i = A * (∑ k ∈ Finset.range K,
                Real.sqrt (2 * (2 : ℝ) ^ k) *
                  min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d)) := by
              rw [← Fin.sum_univ_eq_sum_range]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              simp [B, mul_assoc]
            have hSD : (∑ i : Fin K, B i) ≤ A * D := by
              rw [hsumB]
              exact mul_le_mul_of_nonneg_left (hKD K) hA
            have hSD0 : 0 ≤ ∑ i : Fin K, B i := Finset.sum_nonneg fun i _ => hB i
            have hAD0 : 0 ≤ A * D := by
              have hs0 : 0 ≤ ∑ k ∈ Finset.range K,
                  Real.sqrt (2 * (2 : ℝ) ^ k) *
                    min (Real.sqrt (dyadLen L k)) (dyadLen L k / Real.sqrt d) :=
                Finset.sum_nonneg fun k _ => hweight_nonneg k
              have hD0 : 0 ≤ D := le_trans hs0 (hKD K)
              exact mul_nonneg hA hD0
            exact pow_le_pow_left₀ hSD0 hSD 2
    calc ∫⁻ x, (sSup (Set.range fun t : Set.Icc s T =>
            ENNReal.ofReal |E x t.1|)) ^ 2 ∂μ
        ≤ ∫⁻ x, ⨆ K : ℕ, (ENNReal.ofReal (S K x)) ^ 2 ∂μ :=
          lintegral_mono hsquare
      _ = ⨆ K : ℕ, ∫⁻ x, (ENNReal.ofReal (S K x)) ^ 2 ∂μ :=
          lintegral_iSup' hg_meas hg_mono
      _ ≤ ENNReal.ofReal ((A * D) ^ 2) := iSup_le hKbound
  · -- degenerate interval `s = T`
    have hIcc : Set.Icc s T = {s} := by
      have h := Set.Icc_self s
      rw [heq]
      simpa using h
    have hfun : (fun x => (sSup (Set.range fun t : Set.Icc s T =>
        ENNReal.ofReal |E x t.1|)) ^ 2) = fun _ => 0 := by
      funext x
      have hset : Set.range (fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|) =
          {ENNReal.ofReal |E x s|} := by
        ext y
        constructor
        · rintro ⟨t, rfl⟩
          have ht : t.1 = s := by
            apply le_antisymm ?_ t.2.1
            calc t.1 ≤ T := t.2.2
              _ = s := heq.symm
          simp [ht]
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          refine ⟨⟨s, ?_⟩, rfl⟩
          exact ⟨le_rfl, heq.le⟩
      rw [hset, sSup_singleton]
      have hz : E x s = 0 := hzero x
      simp [hz]
    rw [hfun]
    simp


end RieszChaos.ProofsB
