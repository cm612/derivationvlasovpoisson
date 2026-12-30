module

public import RieszChaos.ProofsB.Lead.LmdB

@[expose] public section
open MeasureTheory Set Filter Topology Finset
open scoped ENNReal NNReal
namespace RieszChaos.ProofsB

lemma lmd_geom_inv (m0 : ℕ) : ∀ M, m0 ≤ M →
    (∑ k ∈ Finset.Ico (m0 + 1) (M + 1), (9 / 10 : ℝ) ^ k) * (1 - 9 / 10) + (9 / 10 : ℝ) ^ (M + 1)
      = (9 / 10 : ℝ) ^ (m0 + 1) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ico_succ_top (by omega : m0 + 1 ≤ M + 1)]
    linear_combination ih

lemma lmd_geom_le (m0 M : ℕ) (hM : m0 ≤ M) :
    ∑ k ∈ Finset.Ico (m0 + 1) (M + 1), (9 / 10 : ℝ) ^ k ≤ 9 * (9 / 10 : ℝ) ^ m0 := by
  have h := lmd_geom_inv m0 M hM
  have hp : (0:ℝ) ≤ (9 / 10 : ℝ) ^ (M + 1) := by positivity
  have h' : (9 / 10 : ℝ) ^ (m0 + 1) = (9 / 10 : ℝ) ^ m0 * (9 / 10) := pow_succ _ _
  linarith

lemma lmd_level_identity (L T ε : ℝ) (k : ℕ) (he : 0 < ε) :
    (2:ℝ) ^ k * (L * (T / 2 ^ k) ^ 2 / (ε * (9 / 10 : ℝ) ^ k) ^ 4)
      = L * T ^ 2 / ε ^ 4 * ((1 / 2 : ℝ) * (10 / 9) ^ 4) ^ k := by
  have hBC : ((9 / 10 : ℝ) ^ 4) ^ k * ((10 / 9 : ℝ) ^ 4) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hC : ((10 / 9 : ℝ) ^ 4) ^ k ≠ 0 := by positivity
  have hB : (((10 / 9 : ℝ) ^ 4) ^ k)⁻¹ = ((9 / 10 : ℝ) ^ 4) ^ k :=
    inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hBC)
  have e1 : ((1 / 2 : ℝ) * (10 / 9) ^ 4) ^ k = ((10 / 9 : ℝ) ^ 4) ^ k / (2:ℝ) ^ k := by
    rw [mul_pow, div_pow, one_pow]; ring
  have e2 : (ε * (9 / 10 : ℝ) ^ k) ^ 4 = ε ^ 4 * ((9 / 10 : ℝ) ^ 4) ^ k := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 4]
  rw [e1, e2, div_pow, ← hB]
  have hA : (2:ℝ) ^ k ≠ 0 := by positivity
  have hε4 : ε ^ 4 ≠ 0 := by positivity
  field_simp

/-- Main theorem: uniform fourth-moment modulus of continuity (L9). -/
theorem lead_modulus_fourth {T : ℝ} (hT : 0 < T)
    {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Config n → Set.Icc (0 : ℝ) T → ℝ) (hc : ∀ n z, Continuous (X n z))
    {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ (n : ℕ) (s t : Set.Icc (0 : ℝ) T), Integrable (fun z : Config n => (X n z t - X n z s)^4) (μ n) ∧
      (∫ z : Config n, (X n z t - X n z s)^4 ∂μ n) ≤ L * dist s t ^ 2)
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n, μ n {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ε < |X n z t - X n z s|} ≤ δ := by
  by_cases hδ : δ = ⊤
  · exact ⟨T, hT, fun n => by rw [hδ]; exact le_top⟩
  have hT0 : 0 ≤ T := hT.le
  have hδ₀ : 0 < δ.toReal := ENNReal.toReal_pos hd.ne' hδ
  have hK00 : 0 ≤ L * T ^ 2 / ε ^ 4 := div_nonneg (mul_nonneg hL (sq_nonneg _)) (by positivity)
  have hq0 : (0:ℝ) ≤ (1 / 2) * (10 / 9) ^ 4 := by norm_num
  have hq1 : (1 / 2 : ℝ) * (10 / 9) ^ 4 < 1 := by norm_num
  have hev : ∀ᶠ m : ℕ in atTop, (9 / 10 : ℝ) ^ m < 1 / 19 ∧
      (L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ m * (1 - (1 / 2) * (10 / 9) ^ 4)⁻¹
        < δ.toReal := by
    have h1 : ∀ᶠ m : ℕ in atTop, (9 / 10 : ℝ) ^ m < 1 / 19 :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
        (gt_mem_nhds (by norm_num))
    have h2 : Tendsto (fun m : ℕ => (L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ m *
        (1 - (1 / 2) * (10 / 9) ^ 4)⁻¹) atTop (𝓝 0) := by
      have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (L * T ^ 2 / ε ^ 4)
      have := hq.mul_const ((1 - (1 / 2) * (10 / 9) ^ 4)⁻¹)
      simpa using this
    exact h1.and (h2.eventually (gt_mem_nhds hδ₀))
  obtain ⟨m0, hm1, hm2⟩ := hev.exists
  refine ⟨T / 2 ^ m0, div_pos hT (pow_pos two_pos m0), fun n => ?_⟩
  -- the level thresholds
  let a : ℕ → ℝ := fun k => ε * (9 / 10 : ℝ) ^ k
  have ha : ∀ k, 0 < a k := fun k => mul_pos he (pow_pos (by norm_num) k)
  have ha0 : ∀ k, 0 ≤ a k := fun k => (ha k).le
  -- fourth moments on dyadic pairs
  have hmom : ∀ k j, j < 2 ^ k →
      Integrable (fun z => (lmdZ hT0 (X n z) (lmdGp T k (j + 1)) - lmdZ hT0 (X n z) (lmdGp T k j)) ^ 4)
        (μ n) ∧
      ∫ z, (lmdZ hT0 (X n z) (lmdGp T k (j + 1)) - lmdZ hT0 (X n z) (lmdGp T k j)) ^ 4 ∂(μ n)
        ≤ L * (T / 2 ^ k) ^ 2 := by
    intro k j hj
    have hj1 : j + 1 ≤ 2 ^ k := hj
    have hfun : (fun z => (lmdZ hT0 (X n z) (lmdGp T k (j + 1)) - lmdZ hT0 (X n z) (lmdGp T k j)) ^ 4)
        = (fun z => (X n z ⟨lmdGp T k (j + 1), lmd_gp_mem hT0 hj1⟩ -
            X n z ⟨lmdGp T k j, lmd_gp_mem hT0 hj.le⟩) ^ 4) := by
      funext z
      rw [lmdZ_grid hT0 _ hj1, lmdZ_grid hT0 _ hj.le]
    rw [hfun]
    obtain ⟨hint, hle⟩ := hb n ⟨lmdGp T k j, lmd_gp_mem hT0 hj.le⟩
      ⟨lmdGp T k (j + 1), lmd_gp_mem hT0 hj1⟩
    refine ⟨hint, hle.trans (le_of_eq ?_)⟩
    have hd : dist (⟨lmdGp T k j, lmd_gp_mem hT0 hj.le⟩ : Set.Icc (0:ℝ) T)
        ⟨lmdGp T k (j + 1), lmd_gp_mem hT0 hj1⟩ = T / 2 ^ k := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have e : lmdGp T k (j + 1) - lmdGp T k j = T / 2 ^ k := by
        unfold lmdGp; push_cast; ring
      rw [show lmdGp T k j - lmdGp T k (j + 1) = -(T / 2 ^ k) by linarith [e], abs_neg,
        abs_of_nonneg (div_nonneg hT0 (pow_nonneg (by norm_num) k))]
    rw [hd]
  -- level bound
  have hbound : ∀ k, μ n (lmdLevel hT0 (X n) a k) ≤ ENNReal.ofReal
      ((L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ k) := by
    intro k
    refine (lmdLevel_meas hT0 (X n) a k (ha k) (fun j hj => hmom k j hj)).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp only [a]
    exact lmd_level_identity L T ε k he
  -- inclusion of the bad set into the union of levels m0, m0+1, ...
  have hsub : {z | ∃ s t, s ≤ t ∧ dist s t < T / 2 ^ m0 ∧ ε < |X n z t - X n z s|} ⊆
      ⋃ i, lmdLevel hT0 (X n) a (m0 + i) := by
    intro z hz
    obtain ⟨s, t, hst, hdist, hlt⟩ := hz
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists] at hcon
    have hgood : ∀ k, m0 ≤ k → ∀ j, j < 2 ^ k →
        |lmdZ hT0 (X n z) (lmdGp T k (j + 1)) - lmdZ hT0 (X n z) (lmdGp T k j)| ≤ a k := by
      intro k hk j hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
      by_contra hne
      push_neg at hne
      exact hcon i (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hne⟩)
    have hsum : ∀ M, m0 ≤ M → ∑ k ∈ Finset.Ico (m0 + 1) (M + 1), a k ≤ 9 * ε * (9 / 10 : ℝ) ^ m0 := by
      intro M hM
      have e : ∑ k ∈ Finset.Ico (m0 + 1) (M + 1), a k = ε * ∑ k ∈ Finset.Ico (m0 + 1) (M + 1), (9 / 10 : ℝ) ^ k := by
        rw [Finset.mul_sum]
      rw [e]
      calc ε * ∑ k ∈ Finset.Ico (m0 + 1) (M + 1), (9 / 10 : ℝ) ^ k
          ≤ ε * (9 * (9 / 10 : ℝ) ^ m0) := mul_le_mul_of_nonneg_left (lmd_geom_le m0 M hM) he.le
        _ = 9 * ε * (9 / 10 : ℝ) ^ m0 := by ring
    have hst' : (s : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mpr hst
    have hdist' : (t : ℝ) - (s : ℝ) < T / 2 ^ m0 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at hdist
      exact hdist
    have hbd := lmd_chain_pair (lmdZ_cont hT0 (X n z) (hc n z)) hT ha0 hsum hgood
      s.2.1 hst' t.2.2 hdist'
    rw [lmdZ_self hT0 (X n z) t, lmdZ_self hT0 (X n z) s] at hbd
    have hfin : |X n z t - X n z s| ≤ a m0 + 2 * (9 * ε * (9 / 10 : ℝ) ^ m0) := hbd
    have hsmall : 19 * ε * (9 / 10 : ℝ) ^ m0 ≤ ε := by
      have := mul_lt_mul_of_pos_left hm1 he
      linarith
    have hval : a m0 + 2 * (9 * ε * (9 / 10 : ℝ) ^ m0) = 19 * ε * (9 / 10 : ℝ) ^ m0 := by
      simp only [a]; ring
    linarith
  -- sum over levels
  have hq_summable : Summable (fun i : ℕ => (L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ (m0 + i)) := by
    have hfeq : (fun i : ℕ => (L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ (m0 + i)) =
        fun i : ℕ => ((L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ m0) *
          ((1 / 2) * (10 / 9) ^ 4) ^ i := by
      funext i; rw [pow_add]; ring
    rw [hfeq]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hsum_eq : ∑' i : ℕ, (L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ (m0 + i) =
      (L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ m0 * (1 - (1 / 2) * (10 / 9) ^ 4)⁻¹ := by
    have hfeq : (fun i : ℕ => (L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ (m0 + i)) =
        fun i : ℕ => ((L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ m0) *
          ((1 / 2) * (10 / 9) ^ 4) ^ i := by
      funext i; rw [pow_add]; ring
    rw [hfeq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  calc μ n {z | ∃ s t, s ≤ t ∧ dist s t < T / 2 ^ m0 ∧ ε < |X n z t - X n z s|}
      ≤ μ n (⋃ i, lmdLevel hT0 (X n) a (m0 + i)) := measure_mono hsub
    _ ≤ ∑' i, μ n (lmdLevel hT0 (X n) a (m0 + i)) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal ((L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ (m0 + i)) :=
        ENNReal.tsum_le_tsum (fun i => hbound (m0 + i))
    _ = ENNReal.ofReal (∑' i : ℕ, (L * T ^ 2 / ε ^ 4) * ((1 / 2) * (10 / 9) ^ 4) ^ (m0 + i)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg hK00 (pow_nonneg hq0 _))
          hq_summable).symm
    _ ≤ ENNReal.ofReal δ.toReal := by
        rw [hsum_eq]; exact ENNReal.ofReal_le_ofReal hm2.le
    _ = δ := ENNReal.ofReal_toReal hδ

end RieszChaos.ProofsB
