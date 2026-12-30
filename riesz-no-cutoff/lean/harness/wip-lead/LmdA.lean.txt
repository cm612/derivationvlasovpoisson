module

public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
open Filter Topology Finset

namespace RieszChaos.ProofsB

/-- Dyadic grid point `j T / 2^k` at level `k`. -/
noncomputable def lmdGp (T : ℝ) (k j : ℕ) : ℝ := (j : ℝ) * T / 2 ^ k

/-- Index of the dyadic cell (level `k`) containing `t`. -/
noncomputable def lmdIdx (T : ℝ) (k : ℕ) (t : ℝ) : ℕ := ⌊t * 2 ^ k / T⌋₊

lemma lmd_floor_bounds {T : ℝ} (hT : 0 < T) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    (lmdIdx T k t : ℝ) ≤ t * 2 ^ k / T ∧ t * 2 ^ k / T < lmdIdx T k t + 1 :=
  ⟨Nat.floor_le (div_nonneg (mul_nonneg ht0 (pow_nonneg (by norm_num) k)) hT.le),
    Nat.lt_floor_add_one _⟩

lemma lmd_idx_le {T : ℝ} (hT : 0 < T) (k : ℕ) {t : ℝ} (htT : t ≤ T) :
    lmdIdx T k t ≤ 2 ^ k := by
  unfold lmdIdx
  apply Nat.floor_le_of_le
  push_cast
  rw [div_le_iff₀ hT]
  have := pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k
  nlinarith

lemma lmd_gp_bounds {T : ℝ} (hT : 0 < T) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    lmdGp T k (lmdIdx T k t) ≤ t ∧ t < lmdGp T k (lmdIdx T k t) + T / 2 ^ k := by
  obtain ⟨h1, h2⟩ := lmd_floor_bounds hT k ht0
  have hc : 0 < T / 2 ^ k := div_pos hT (pow_pos (by norm_num) k)
  have e1 : lmdGp T k (lmdIdx T k t) = (lmdIdx T k t : ℝ) * (T / 2 ^ k) := by
    unfold lmdGp; ring
  have e2 : t = t * 2 ^ k / T * (T / 2 ^ k) := by
    field_simp
  rw [e1]
  constructor
  · calc (lmdIdx T k t : ℝ) * (T / 2 ^ k) ≤ t * 2 ^ k / T * (T / 2 ^ k) :=
          mul_le_mul_of_nonneg_right h1 hc.le
      _ = t := e2.symm
  · calc t = t * 2 ^ k / T * (T / 2 ^ k) := e2
      _ < (lmdIdx T k t + 1) * (T / 2 ^ k) := mul_lt_mul_of_pos_right h2 hc
      _ = (lmdIdx T k t : ℝ) * (T / 2 ^ k) + T / 2 ^ k := by ring

lemma lmd_nest {T : ℝ} (hT : 0 < T) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    lmdIdx T (k + 1) t = 2 * lmdIdx T k t ∨ lmdIdx T (k + 1) t = 2 * lmdIdx T k t + 1 := by
  have hx : t * 2 ^ (k + 1) / T = 2 * (t * 2 ^ k / T) := by ring
  have hy0 : 0 ≤ t * 2 ^ k / T := div_nonneg (mul_nonneg ht0 (pow_nonneg (by norm_num) k)) hT.le
  unfold lmdIdx
  rw [hx]
  have a1 : 2 * ⌊t * 2 ^ k / T⌋₊ ≤ ⌊2 * (t * 2 ^ k / T)⌋₊ :=
    Nat.le_floor (by push_cast; linarith [Nat.floor_le hy0])
  have a2 : ⌊2 * (t * 2 ^ k / T)⌋₊ < 2 * ⌊t * 2 ^ k / T⌋₊ + 2 :=
    (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith [Nat.lt_floor_add_one (t * 2 ^ k / T)])
  omega

lemma lmd_gp_double (T : ℝ) (k i : ℕ) : lmdGp T (k + 1) (2 * i) = lmdGp T k i := by
  unfold lmdGp
  push_cast
  rw [pow_succ]
  field_simp

/-- Telescoping along the dyadic chain, plus continuity, gives the chain bound at one point. -/
theorem lmd_chain_point {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ} (hT : 0 < T) {a : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) {m0 : ℕ} {S : ℝ}
    (hS : ∀ M, m0 ≤ M → ∑ k ∈ Finset.Ico (m0 + 1) (M + 1), a k ≤ S)
    (hgood : ∀ k, m0 ≤ k → ∀ j, j < 2 ^ k →
      |F (lmdGp T k (j + 1)) - F (lmdGp T k j)| ≤ a k)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    |F t - F (lmdGp T m0 (lmdIdx T m0 t))| ≤ S := by
  -- the dyadic approximation at level M
  have adj : ∀ k, m0 ≤ k →
      |F (lmdGp T (k + 1) (lmdIdx T (k + 1) t)) - F (lmdGp T k (lmdIdx T k t))| ≤ a (k + 1) := by
    intro k hk
    have hle := lmd_idx_le hT (k + 1) htT
    rcases lmd_nest hT k ht0 with h | h
    · rw [h, lmd_gp_double, sub_self, abs_zero]
      exact ha0 _
    · have hj : 2 * lmdIdx T k t < 2 ^ (k + 1) := by omega
      have e3 : lmdGp T (k + 1) (lmdIdx T (k + 1) t) =
          lmdGp T (k + 1) (2 * lmdIdx T k t + 1) := by rw [h]
      have e2 : lmdGp T k (lmdIdx T k t) = lmdGp T (k + 1) (2 * lmdIdx T k t) :=
        (lmd_gp_double T k _).symm
      rw [e3, e2]
      exact hgood (k + 1) (by omega) _ hj
  -- telescoping
  have tele : ∀ M, m0 ≤ M →
      |F (lmdGp T M (lmdIdx T M t)) - F (lmdGp T m0 (lmdIdx T m0 t))|
        ≤ ∑ k ∈ Finset.Ico (m0 + 1) (M + 1), a k := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      have h1 := adj M hM
      rw [Finset.sum_Ico_succ_top (by omega : m0 + 1 ≤ M + 1)]
      have e : F (lmdGp T (M + 1) (lmdIdx T (M + 1) t)) - F (lmdGp T m0 (lmdIdx T m0 t)) =
          (F (lmdGp T (M + 1) (lmdIdx T (M + 1) t)) - F (lmdGp T M (lmdIdx T M t))) +
          (F (lmdGp T M (lmdIdx T M t)) - F (lmdGp T m0 (lmdIdx T m0 t))) := by ring
      rw [e]
      exact ((abs_add_le _ _).trans (add_le_add h1 ih)).trans_eq (add_comm _ _)
  -- the dyadic approximations converge to t
  have hq_lim : Tendsto (fun M => lmdGp T M (lmdIdx T M t)) atTop (𝓝 t) := by
    have hbd : ∀ M : ℕ, |lmdGp T M (lmdIdx T M t) - t| ≤ T * (1 / 2 : ℝ) ^ M := by
      intro M
      obtain ⟨g1, g2⟩ := lmd_gp_bounds hT M ht0
      rw [abs_le]
      have hp : T * (1 / 2 : ℝ) ^ M = T / 2 ^ M := by rw [one_div_pow]; ring
      rw [hp]
      constructor
      · have : 0 ≤ T / 2 ^ M := div_nonneg hT.le (pow_nonneg (by norm_num) M)
        linarith
      · linarith
    have h0 : Tendsto (fun M : ℕ => T * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
    have hz : Tendsto (fun M => |lmdGp T M (lmdIdx T M t) - t|) atTop (𝓝 0) :=
      squeeze_zero (fun M => abs_nonneg _) hbd h0
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [Real.dist_eq] using hz
  have hlim : Tendsto (fun M => |F (lmdGp T M (lmdIdx T M t)) - F (lmdGp T m0 (lmdIdx T m0 t))|)
      atTop (𝓝 |F t - F (lmdGp T m0 (lmdIdx T m0 t))|) :=
    (((hF.tendsto t).comp hq_lim).sub tendsto_const_nhds).abs
  exact le_of_tendsto hlim (Filter.eventually_atTop.2
    ⟨m0, fun M hM => (tele M hM).trans (hS M hM)⟩)

/-- Two nearby times, closer than the level-`m0` mesh, have increments controlled by the
chain bound at the two endpoints and one adjacent increment at level `m0`. -/
theorem lmd_chain_pair {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ} (hT : 0 < T) {a : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) {m0 : ℕ} {S : ℝ}
    (hS : ∀ M, m0 ≤ M → ∑ k ∈ Finset.Ico (m0 + 1) (M + 1), a k ≤ S)
    (hgood : ∀ k, m0 ≤ k → ∀ j, j < 2 ^ k →
      |F (lmdGp T k (j + 1)) - F (lmdGp T k j)| ≤ a k)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (hdist : t - s < T / 2 ^ m0) :
    |F t - F s| ≤ a m0 + 2 * S := by
  have hsT : s ≤ T := hst.trans htT
  have hA_t := lmd_chain_point hF hT ha0 hS hgood (hs0.trans hst) htT
  have hA_s := lmd_chain_point hF hT ha0 hS hgood hs0 hsT
  have hmid : |F (lmdGp T m0 (lmdIdx T m0 t)) - F (lmdGp T m0 (lmdIdx T m0 s))| ≤ a m0 := by
    have ht0 : 0 ≤ t := hs0.trans hst
    have hxs : 0 ≤ s * 2 ^ m0 / T := div_nonneg (mul_nonneg hs0 (pow_nonneg (by norm_num) _)) hT.le
    have hxt : t * 2 ^ m0 / T < s * 2 ^ m0 / T + 1 := by
      have : (t - s) * 2 ^ m0 / T < 1 := by
        rw [div_lt_one hT]
        have hp := pow_pos (by norm_num : (0:ℝ) < 2) m0
        have : t - s < T / 2 ^ m0 := hdist
        rw [lt_div_iff₀ hp] at this
        linarith
      have e : t * 2 ^ m0 / T = s * 2 ^ m0 / T + (t - s) * 2 ^ m0 / T := by ring
      linarith
    have hit : lmdIdx T m0 s ≤ lmdIdx T m0 t := by
      unfold lmdIdx
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hst (pow_nonneg (by norm_num) _)) hT.le)
    have hit' : lmdIdx T m0 t ≤ lmdIdx T m0 s + 1 := by
      unfold lmdIdx
      calc ⌊t * 2 ^ m0 / T⌋₊ ≤ ⌊s * 2 ^ m0 / T + 1⌋₊ := Nat.floor_le_floor hxt.le
        _ = ⌊s * 2 ^ m0 / T⌋₊ + 1 := Nat.floor_add_one hxs
    have hle : lmdIdx T m0 t ≤ 2 ^ m0 := lmd_idx_le hT m0 htT
    rcases Nat.lt_or_ge (lmdIdx T m0 t) (lmdIdx T m0 s + 1) with h | h
    · have e : lmdIdx T m0 t = lmdIdx T m0 s := by omega
      rw [e, sub_self, abs_zero]
      exact ha0 _
    · have e : lmdIdx T m0 t = lmdIdx T m0 s + 1 := by omega
      have hj : lmdIdx T m0 s < 2 ^ m0 := by omega
      have := hgood m0 le_rfl (lmdIdx T m0 s) hj
      rw [e]
      exact this
  have hsw := hA_s
  rw [abs_sub_comm] at hsw
  calc |F t - F s| ≤ |F t - F (lmdGp T m0 (lmdIdx T m0 t))|
        + |F (lmdGp T m0 (lmdIdx T m0 t)) - F (lmdGp T m0 (lmdIdx T m0 s))|
        + |F (lmdGp T m0 (lmdIdx T m0 s)) - F s| := by
        have := abs_sub_le (F t) (F (lmdGp T m0 (lmdIdx T m0 t))) (F s)
        have h2 := abs_sub_le (F (lmdGp T m0 (lmdIdx T m0 t))) (F (lmdGp T m0 (lmdIdx T m0 s)))
          (F s)
        have h3 : |F t - F s| ≤ |F t - F (lmdGp T m0 (lmdIdx T m0 t))| +
            |F (lmdGp T m0 (lmdIdx T m0 t)) - F s| := by
          have := abs_sub_le (F t) (F (lmdGp T m0 (lmdIdx T m0 t))) (F s)
          linarith [abs_sub_comm (F (lmdGp T m0 (lmdIdx T m0 t))) (F s)]
        have h4 : |F (lmdGp T m0 (lmdIdx T m0 t)) - F s| ≤
            |F (lmdGp T m0 (lmdIdx T m0 t)) - F (lmdGp T m0 (lmdIdx T m0 s))| +
            |F (lmdGp T m0 (lmdIdx T m0 s)) - F s| := abs_sub_le _ _ _
        linarith
    _ ≤ S + a m0 + S := by linarith
    _ = a m0 + 2 * S := by ring

end RieszChaos.ProofsB
