module

public import VPFPChaos.Tracking.A3.Maximal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A3 support: Riesz potential controlled by the maximal function

For a measurable nonnegative function `g` and `a : ℝ³`, `R > 0`,
`∫_{|z-a| ≤ R} g(z) |z-a|⁻² dz ≤ C R M g(a)`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

/-- Integral over a closed ball bounded by its volume times the maximal function. -/
lemma trkA3_integral_closedBall_le_M {g : Pos → ℝ≥0∞} (hg : Measurable g)
    (a : Pos) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z in closedBall a r, g z) ≤
      ENNReal.ofReal ((2 * r) ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3) *
        trkA3_M g a := by
  have hsub : closedBall a r ⊆ ball a (2 * r) := by
    intro z hz
    simp only [mem_closedBall, dist_eq_norm] at hz
    simp only [mem_ball, dist_eq_norm]
    linarith
  have h2r : 0 < 2 * r := by linarith
  have hint_le : (∫⁻ z in closedBall a r, g z) ≤ ∫⁻ z in ball a (2 * r), g z :=
    lintegral_mono_set hsub
  have hvol_eq : (∫⁻ z in ball a (2 * r), g z) =
      volume (ball a (2 * r)) * trkA3_avg g a (2 * r) := by
    rw [← trkA3_avg_mul_volume (f := g) a h2r]
    exact mul_comm _ _
  have havg_le := trkA3_avg_le_M hg a h2r
  have hvol_le : volume (ball a (2 * r)) * trkA3_avg g a (2 * r) ≤
      volume (ball a (2 * r)) * trkA3_M g a :=
    mul_le_mul_of_nonneg_left havg_le bot_le
  have hvol_formula : volume (ball a (2 * r)) =
      ENNReal.ofReal ((2 * r) ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [EuclideanSpace.volume_ball_fin_three a (2 * r)]
    rw [show (ENNReal.ofReal (2 * r)) ^ 3 = ENNReal.ofReal ((2 * r) ^ 3) from
      (ENNReal.ofReal_pow (by positivity) 3).symm]
  calc (∫⁻ z in closedBall a r, g z)
      ≤ ∫⁻ z in ball a (2 * r), g z := hint_le
    _ = volume (ball a (2 * r)) * trkA3_avg g a (2 * r) := hvol_eq
    _ ≤ volume (ball a (2 * r)) * trkA3_M g a := hvol_le
    _ = ENNReal.ofReal ((2 * r) ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3) *
          trkA3_M g a := by rw [hvol_formula]


/-- Half-power `2^{-k}`, written as `(1/2)^k`. -/
abbrev trkA3_halfPow (k : ℕ) : ℝ := ((1 : ℝ) / 2) ^ k

/-- `trkA3_halfPow k` is positive. -/
lemma trkA3_halfPow_pos (k : ℕ) : 0 < trkA3_halfPow k := by
  dsimp [trkA3_halfPow]
  positivity

/-- Recursion `trkA3_halfPow (k+1) = trkA3_halfPow k / 2`. -/
lemma trkA3_halfPow_succ (k : ℕ) : trkA3_halfPow (k + 1) = trkA3_halfPow k / 2 := by
  dsimp [trkA3_halfPow]
  rw [pow_succ]
  ring

/-- Integral bound on one dyadic shell. -/
lemma trkA3_riesz_shell {g : Pos → ℝ≥0∞} (hg : Measurable g) (a : Pos) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (∫⁻ z in {z : Pos | R * trkA3_halfPow (k + 1) < ‖z - a‖ ∧
        ‖z - a‖ ≤ R * trkA3_halfPow k},
      ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) * g z)
      ≤ ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R * trkA3_halfPow k) *
          trkA3_M g a := by
  classical
  let hi : ℝ := R * trkA3_halfPow k
  let lo : ℝ := R * trkA3_halfPow (k + 1)
  have hhi : 0 < hi := mul_pos hR (trkA3_halfPow_pos k)
  have hlo : 0 < lo := mul_pos hR (trkA3_halfPow_pos (k + 1))
  have hlo_eq : lo = hi / 2 := by
    dsimp [lo, hi]
    rw [trkA3_halfPow_succ]
    ring
  let S : Set Pos := {z : Pos | lo < ‖z - a‖ ∧ ‖z - a‖ ≤ hi}
  have hSmeas : MeasurableSet S := by
    have hcont : Continuous (fun z : Pos => ‖z - a‖) := by fun_prop
    exact (measurableSet_Ioc.preimage hcont.measurable)
  let c : ℝ := Real.pi * 4 / 3
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hstep1 : (∫⁻ z in S, ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) * g z)
      ≤ ∫⁻ z in S, ENNReal.ofReal (lo ^ (-(2 : ℝ))) * g z := by
    refine setLIntegral_mono (measurable_const.mul hg) fun z hz => ?_
    have hzlo : lo ≤ ‖z - a‖ := le_of_lt hz.1
    have hpow : ‖z - a‖ ^ (-(2 : ℝ)) ≤ lo ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlo hzlo (by norm_num : (-(2 : ℝ)) ≤ 0)
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) bot_le
  have hstep2 : (∫⁻ z in S, ENNReal.ofReal (lo ^ (-(2 : ℝ))) * g z)
      = ENNReal.ofReal (lo ^ (-(2 : ℝ))) * ∫⁻ z in S, g z := by
    rw [lintegral_const_mul (μ := (volume : Measure Pos).restrict S)
      _ hg]
  have hSsub : S ⊆ closedBall a hi := by
    intro z hz
    simp only [mem_closedBall, dist_eq_norm]
    exact hz.2
  have hstep3 : (∫⁻ z in S, g z) ≤ ∫⁻ z in closedBall a hi, g z :=
    lintegral_mono_set hSsub
  have hstep4 : (∫⁻ z in closedBall a hi, g z) ≤
      ENNReal.ofReal ((2 * hi) ^ 3) * ENNReal.ofReal c * trkA3_M g a := by
    have := trkA3_integral_closedBall_le_M hg a hhi
    simpa [c] using this
  have hbound : (∫⁻ z in S, ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) * g z)
      ≤ ENNReal.ofReal (lo ^ (-(2 : ℝ))) *
          (ENNReal.ofReal ((2 * hi) ^ 3) * ENNReal.ofReal c * trkA3_M g a) := by
    calc (∫⁻ z in S, ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) * g z)
        ≤ ∫⁻ z in S, ENNReal.ofReal (lo ^ (-(2 : ℝ))) * g z := hstep1
      _ = ENNReal.ofReal (lo ^ (-(2 : ℝ))) * ∫⁻ z in S, g z := hstep2
      _ ≤ ENNReal.ofReal (lo ^ (-(2 : ℝ))) * ∫⁻ z in closedBall a hi, g z :=
          mul_le_mul_of_nonneg_left hstep3 bot_le
      _ ≤ ENNReal.ofReal (lo ^ (-(2 : ℝ))) *
            (ENNReal.ofReal ((2 * hi) ^ 3) * ENNReal.ofReal c * trkA3_M g a) :=
          mul_le_mul_of_nonneg_left hstep4 bot_le
  refine hbound.trans_eq ?_
  have hlo_pow : lo ^ (-(2 : ℝ)) = (hi / 2) ^ (-(2 : ℝ)) := by rw [hlo_eq]
  have hreal : (lo ^ (-(2 : ℝ))) * ((2 * hi) ^ 3 * c) =
      32 * c * R * trkA3_halfPow k := by
    rw [hlo_pow]
    have hhi_ne : hi ≠ 0 := ne_of_gt hhi
    rw [show (hi / 2) ^ (-(2 : ℝ)) = (hi / 2) ^ (-2 : ℤ) by norm_num,
      zpow_neg, zpow_ofNat]
    field_simp [hhi_ne]
    dsimp [hi]
    ring
  -- assemble the constant
  calc ENNReal.ofReal (lo ^ (-(2 : ℝ))) *
        (ENNReal.ofReal ((2 * hi) ^ 3) * ENNReal.ofReal c * trkA3_M g a)
      = (ENNReal.ofReal (lo ^ (-(2 : ℝ))) *
          ENNReal.ofReal ((2 * hi) ^ 3) * ENNReal.ofReal c) * trkA3_M g a := by ring
    _ = ENNReal.ofReal ((lo ^ (-(2 : ℝ))) * ((2 * hi) ^ 3 * c)) * trkA3_M g a := by
        congr 1
        rw [← ENNReal.ofReal_mul (by
          have : 0 ≤ lo ^ (-(2 : ℝ)) := Real.rpow_nonneg hlo.le _
          positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ENNReal.ofReal (32 * c * R * trkA3_halfPow k) * trkA3_M g a := by rw [hreal]
    _ = ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R * trkA3_halfPow k) *
          trkA3_M g a := rfl

/-- Riesz potential bound: the `L¹` Riesz potential of `g` over a ball is controlled by
`R` times the maximal function of `g` at the centre. -/
theorem trkA3_riesz_max_bound {g : Pos → ℝ≥0∞} (hg : Measurable g)
    (a : Pos) {R : ℝ} (hR : 0 < R) :
    (∫⁻ z in closedBall a R, ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) * g z)
      ≤ ENNReal.ofReal (64 * (Real.pi * 4 / 3) * R) * trkA3_M g a := by
  classical
  let F : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z - a‖ ^ (-(2 : ℝ))) * g z
  let S : ℕ → Set Pos := fun k =>
    {z : Pos | R * trkA3_halfPow (k + 1) < ‖z - a‖ ∧ ‖z - a‖ ≤ R * trkA3_halfPow k}
  have hSmeas : ∀ k, MeasurableSet (S k) := by
    intro k
    have hcont : Continuous (fun z : Pos => ‖z - a‖) := by fun_prop
    exact (measurableSet_Ioc.preimage hcont.measurable)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := by
    intro k l hkl
    rw [Function.onFun, Set.disjoint_left]
    intro z hzk hzl
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have hmono : trkA3_halfPow l ≤ trkA3_halfPow (k + 1) := by
        dsimp [trkA3_halfPow]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.succ_le_of_lt hlt)
      have hleR : R * trkA3_halfPow l ≤ R * trkA3_halfPow (k + 1) :=
        mul_le_mul_of_nonneg_left hmono hR.le
      linarith [hzk.1, hzl.2]
    · have hmono : trkA3_halfPow k ≤ trkA3_halfPow (l + 1) := by
        dsimp [trkA3_halfPow]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.succ_le_of_lt hgt)
      have hleR : R * trkA3_halfPow k ≤ R * trkA3_halfPow (l + 1) :=
        mul_le_mul_of_nonneg_left hmono hR.le
      linarith [hzl.1, hzk.2]
  -- the shells cover the punctured closed ball
  have hcover : ∀ z : Pos, z ∈ closedBall a R → z ≠ a → ∃ k, z ∈ S k := by
    intro z hz hzne
    have hzle : ‖z - a‖ ≤ R := by
      simpa [mem_closedBall, dist_eq_norm] using hz
    have hzpos : 0 < ‖z - a‖ := by
      have hdistpos : 0 < dist z a := dist_pos.mpr hzne
      simpa [dist_eq_norm] using hdistpos
    let x : ℝ := ‖z - a‖ / R
    have hxpos : 0 < x := div_pos hzpos hR
    have hxle : x ≤ 1 := div_le_one_of_le₀ hzle hR.le
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hxpos hxle
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k, ?_⟩
    have hxR : R * x = ‖z - a‖ := by
      dsimp [x]
      field_simp [hR.ne']
    constructor
    · have h1 : R * trkA3_halfPow (k + 1) < R * x := by
        have := mul_lt_mul_of_pos_left hk1 hR
        simpa [trkA3_halfPow, mul_comm] using this
      rwa [hxR] at h1
    · have h2 : R * x ≤ R * trkA3_halfPow k := by
        have := mul_le_mul_of_nonneg_left hk2 hR.le
        simpa [trkA3_halfPow, mul_comm] using this
      rwa [hxR] at h2
  have hU_sub : (⋃ k, S k) ⊆ closedBall a R := by
    intro z hz
    rw [mem_iUnion] at hz
    obtain ⟨k, hk⟩ := hz
    simp only [mem_closedBall, dist_eq_norm]
    have hpow1 : trkA3_halfPow k ≤ 1 := by
      dsimp [trkA3_halfPow]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc ‖z - a‖ ≤ R * trkA3_halfPow k := hk.2
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left hpow1 hR.le
      _ = R := mul_one R
  have hae_sets : (⋃ k, S k) =ᵐ[(volume : Measure Pos)] closedBall a R := by
    have hae_ne : ∀ᵐ z ∂(volume : Measure Pos), z ≠ a := by
      rw [ae_iff]
      simpa using (measure_singleton a : (volume : Measure Pos) {a} = 0)
    filter_upwards [hae_ne] with z hzne
    exact ⟨fun hz => hU_sub hz, fun hz => mem_iUnion.mpr (hcover z hz hzne)⟩
  have hpart : (∫⁻ z in closedBall a R, F z) = ∑' k : ℕ, ∫⁻ z in S k, F z := by
    rw [setLIntegral_congr hae_sets.symm]
    exact lintegral_iUnion hSmeas hSdisj F
  have hsum_bound : (∑' k : ℕ, ∫⁻ z in S k, F z) ≤
      ∑' k : ℕ, ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R * trkA3_halfPow k) *
        trkA3_M g a := by
    exact ENNReal.tsum_le_tsum fun k => trkA3_riesz_shell hg a hR k
  have hgeo : (∑' k : ℕ, ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R * trkA3_halfPow k) *
        trkA3_M g a)
      = ENNReal.ofReal (64 * (Real.pi * 4 / 3) * R) * trkA3_M g a := by
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R * trkA3_halfPow k) * trkA3_M g a =
          ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R) *
            (ENNReal.ofReal (trkA3_halfPow k) * trkA3_M g a) := by
      intro k
      rw [← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (by positivity)]
    have hsummable : Summable (fun k : ℕ => trkA3_halfPow k) := by
      simpa [trkA3_halfPow] using summable_geometric_two
    have hBsum : (∑' k : ℕ, ENNReal.ofReal (trkA3_halfPow k)) = 2 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (trkA3_halfPow_pos k).le) hsummable]
      have hreal : (∑' k : ℕ, trkA3_halfPow k) = 2 := by
        simpa [trkA3_halfPow] using tsum_geometric_two
      rw [hreal]
      norm_num
    have hA2 : ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R) * 2 =
        ENNReal.ofReal (64 * (Real.pi * 4 / 3) * R) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    calc (∑' k : ℕ, ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R * trkA3_halfPow k) *
          trkA3_M g a)
        = ∑' k : ℕ, ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R) *
            (ENNReal.ofReal (trkA3_halfPow k) * trkA3_M g a) := by
          exact tsum_congr hterm
      _ = ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R) *
            ∑' k : ℕ, (ENNReal.ofReal (trkA3_halfPow k) * trkA3_M g a) := by
          rw [ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R) *
            ((∑' k : ℕ, ENNReal.ofReal (trkA3_halfPow k)) * trkA3_M g a) := by
          rw [ENNReal.tsum_mul_right]
      _ = ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R) *
            (2 * trkA3_M g a) := by rw [hBsum]
      _ = (ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R) * 2) * trkA3_M g a := by ring
      _ = ENNReal.ofReal (64 * (Real.pi * 4 / 3) * R) * trkA3_M g a := by rw [hA2]
  calc (∫⁻ z in closedBall a R, F z)
      = ∑' k : ℕ, ∫⁻ z in S k, F z := hpart
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (32 * (Real.pi * 4 / 3) * R * trkA3_halfPow k) *
          trkA3_M g a := hsum_bound
    _ = ENNReal.ofReal (64 * (Real.pi * 4 / 3) * R) * trkA3_M g a := hgeo

end VPFPChaos.Tracking.A3
