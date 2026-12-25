module

public import RieszChaos.ProofsB.S11.Weighted.Dyadic

/-!
# S11 spatial dyadic shell sums

Pointwise dyadic shell decomposition of `|K(x_j - ζ)|` (`shl_shell_pointwise`)
and the summation of the two-parameter `eq:twopred` bound
`min(r^3, min(c^3, r^3 c^3 / u^3))` over the spatial shells.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

/-! ## Abbreviations for the spatial shell sum -/

/-- One spatial shell contribution in the summation of the `eq:twopred`
minimum over dyadic shells of radius `2^{-k}`. -/
noncomputable def spatialSummand (d r u : ℝ) (k : ℕ) : ℝ :=
  ((1 / 2 : ℝ) ^ (k + 1)) ^ (-(2 - d)) *
    min (r ^ 3) (min (((1 / 2 : ℝ) ^ k) ^ 3)
      (r ^ 3 * ((1 / 2 : ℝ) ^ k) ^ 3 / u ^ 3))

/-- The dyadic constant multiplying the spatial shell sum for a given `d`. -/
noncomputable def spatialShellConstant (d : ℝ) : ℝ :=
  let β : ℝ := 2 - d
  let R : ℝ := (1 / 2 : ℝ) ^ (-β)
  R * (R / (R - 1) + 1 / (1 - (1 / 2 : ℝ) ^ (1 + d)))

/-! ## Coefficient and ratio identities -/

/-- `(2^{-(k+1)})^{-β} = 2^{-β} * (2^{-β})^k`. -/
lemma dyadic_coeff_eq (β : ℝ) (k : ℕ) :
    (((1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) =
      ((1 / 2 : ℝ) ^ (-β)) * (((1 / 2 : ℝ) ^ (-β)) ^ k) := by
  have hq0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hqpos : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : ((1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
    (Real.rpow_natCast (1 / 2 : ℝ) (k + 1)).symm
  rw [h1, ← Real.rpow_mul hq0 ((k + 1 : ℕ) : ℝ) (-β)]
  have hexp : ((k + 1 : ℕ) : ℝ) * (-β) = (-β) + (-β) * (k : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_add hqpos (-β) ((-β) * (k : ℝ))]
  rw [Real.rpow_mul_natCast hq0 (-β) k]

lemma dyadic_ratio_eq_two_rpow (β : ℝ) :
    ((1 / 2 : ℝ) ^ (-β)) = (2 : ℝ) ^ β := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2) (-β)]
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) β]
  exact inv_inv _

lemma dyadic_ratio_gt_one {β : ℝ} (hβ : 0 < β) : 1 < (1 / 2 : ℝ) ^ (-β) := by
  rw [dyadic_ratio_eq_two_rpow]
  exact Real.one_lt_rpow (by norm_num) hβ

lemma dyadic_ratio_mul_cube (β : ℝ) :
    ((1 / 2 : ℝ) ^ (-β)) * ((1 / 2 : ℝ) ^ 3) = (1 / 2 : ℝ) ^ (3 - β) := by
  have hqpos : (0 : ℝ) < 1 / 2 := by norm_num
  have h3 : ((1 / 2 : ℝ) ^ 3) = (1 / 2 : ℝ) ^ (3 : ℝ) :=
    (Real.rpow_natCast (1 / 2 : ℝ) 3).symm
  rw [h3, ← Real.rpow_add hqpos (-β) (3 : ℝ)]
  congr 1
  ring

/-- `((1/2)^γ)^K ≤ x^γ` when `(1/2)^K ≤ x` and `γ > 0`. -/
lemma half_rpow_pow_le {γ x : ℝ} (hγ : 0 < γ) (_hx : 0 < x) {K : ℕ}
    (hK : (1 / 2 : ℝ) ^ K ≤ x) :
    ((1 / 2 : ℝ) ^ γ) ^ K ≤ x ^ γ := by
  have hq0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hleft : ((1 / 2 : ℝ) ^ γ) ^ K = ((1 / 2 : ℝ) ^ K) ^ γ := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ γ) K,
      ← Real.rpow_mul hq0 γ (K : ℝ),
      ← Real.rpow_natCast (1 / 2 : ℝ) K,
      ← Real.rpow_mul hq0 (K : ℝ) γ]
    congr 1
    ring
  rw [hleft]
  exact Real.rpow_le_rpow (by positivity) hK hγ.le

/-- If `K` is the first index with `2^{-K} ≤ u` (and `u < 1`), then
`(2^{-β})^K ≤ 2^{-β} * u^{-β}`. -/
lemma dyadic_ratio_pow_le_of_first {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hu1 : u < 1)
    {K : ℕ} (hK : (1 / 2 : ℝ) ^ K ≤ u)
    (hKmin : ∀ m < K, u < (1 / 2 : ℝ) ^ m) :
    ((1 / 2 : ℝ) ^ (-β)) ^ K ≤ ((1 / 2 : ℝ) ^ (-β)) * u ^ (-β) := by
  have hKpos : 1 ≤ K := by
    by_contra h
    have h0 : K = 0 := by omega
    subst h0
    simp at hK
    linarith
  have hprev : u < (1 / 2 : ℝ) ^ (K - 1) := hKmin (K - 1) (by omega)
  have hpow : (2 : ℝ) ^ (K - 1) < u⁻¹ := by
    have hq : (1 / 2 : ℝ) ^ (K - 1) = ((2 : ℝ) ^ (K - 1))⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [hq] at hprev
    have hpos : 0 < (2 : ℝ) ^ (K - 1) := by positivity
    exact (lt_inv_comm₀ hpos hu).mpr hprev
  have htwoK : (2 : ℝ) ^ K < 2 / u := by
    have hKsplit : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [hKsplit, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left hpow (by norm_num)
  have hRaise : ((2 : ℝ) ^ K) ^ β < (2 / u) ^ β :=
    Real.rpow_lt_rpow (by positivity) htwoK hβ
  have hleft : ((2 : ℝ) ^ K) ^ β = ((1 / 2 : ℝ) ^ (-β)) ^ K := by
    rw [dyadic_ratio_eq_two_rpow β]
    rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (K : ℝ) β]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ β) K,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) β (K : ℝ)]
    congr 1
    ring
  have hright : (2 / u) ^ β = (2 : ℝ) ^ β * u ^ (-β) := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hu.le, div_eq_mul_inv,
      ← Real.rpow_neg hu.le β]
  rw [hleft, hright] at hRaise
  have hR2 := dyadic_ratio_eq_two_rpow β
  simpa only [hR2] using hRaise.le

/-! ## Pointwise simplification of the three-way minimum -/

lemma spatial_min_of_le_u {r c u : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hu : 0 < u)
    (hru : r ≤ u) :
    min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)) =
      r ^ 3 * min (1 : ℝ) (c ^ 3 / u ^ 3) := by
  have hu3 : 0 < u ^ 3 := by positivity
  have hle : r ^ 3 * c ^ 3 / u ^ 3 ≤ c ^ 3 := by
    rw [div_le_iff₀ hu3]
    have hru3 : r ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hr hru 3
    nlinarith [pow_nonneg hc 3]
  rw [min_eq_right hle]
  have hC : r ^ 3 * c ^ 3 / u ^ 3 = r ^ 3 * (c ^ 3 / u ^ 3) := by ring
  rw [hC, mul_min_of_nonneg (1 : ℝ) (c ^ 3 / u ^ 3) (pow_nonneg hr 3)]
  simp

lemma spatial_min_of_ge_u {r c u : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hu : 0 < u)
    (hur : u ≤ r) :
    min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)) = min (r ^ 3) (c ^ 3) := by
  have hu3 : 0 < u ^ 3 := by positivity
  have hle : c ^ 3 ≤ r ^ 3 * c ^ 3 / u ^ 3 := by
    rw [le_div_iff₀ hu3]
    have hur3 : u ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hu.le hur 3
    nlinarith [pow_nonneg hc 3]
  rw [min_eq_left hle]

/-! ## The spatial shell sums -/

lemma spatialSummand_nonneg {d r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) (k : ℕ) :
    0 ≤ spatialSummand d r u k := by
  unfold spatialSummand
  refine mul_nonneg (Real.rpow_nonneg (by positivity) _) ?_
  have h1 : 0 ≤ ((1 / 2 : ℝ) ^ k) ^ 3 := by positivity
  exact le_min (pow_nonneg hr 3) (le_min h1 (div_nonneg (mul_nonneg (pow_nonneg hr 3) h1) (by positivity)))

lemma summable_spatialSummand {d r u : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hr : 0 < r) (hu : 0 < u) :
    Summable (fun k : ℕ => spatialSummand d r u k) := by
  set β : ℝ := 2 - d with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have h3β : 3 - β = 1 + d := by rw [hβdef]; ring
  have hγ : 0 < 1 + d := by linarith
  have hgeom : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ (1 + d)) ^ k) :=
    summable_geometric_of_lt_one (half_rpow_nonneg (1 + d)) (half_rpow_lt_one hγ)
  refine Summable.of_nonneg_of_le
    (f := fun k : ℕ => ((1 / 2 : ℝ) ^ (-β) * (r ^ 3 / u ^ 3)) *
      ((1 / 2 : ℝ) ^ (1 + d)) ^ k)
    (fun k => spatialSummand_nonneg hr.le hu k) (fun k => ?_) (hgeom.mul_left _)
  have hmin_le : min (r ^ 3) (min (((1 / 2 : ℝ) ^ k) ^ 3)
      (r ^ 3 * ((1 / 2 : ℝ) ^ k) ^ 3 / u ^ 3)) ≤
      r ^ 3 * (((1 / 2 : ℝ) ^ k) ^ 3) / u ^ 3 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hcoeff := dyadic_coeff_eq β k
  have hq3k : (((1 / 2 : ℝ) ^ k) ^ 3) = ((1 / 2 : ℝ) ^ 3) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
  have hRq : (1 / 2 : ℝ) ^ (-β) * (1 / 2 : ℝ) ^ 3 = (1 / 2 : ℝ) ^ (1 + d) := by
    rw [← h3β]; exact dyadic_ratio_mul_cube β
  have hβeq : -(2 - d) = -β := by rw [hβdef]
  calc spatialSummand d r u k
      = ((1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
          min (r ^ 3) (min (((1 / 2 : ℝ) ^ k) ^ 3)
            (r ^ 3 * ((1 / 2 : ℝ) ^ k) ^ 3 / u ^ 3)) := by
        unfold spatialSummand; rw [hβeq]
    _ ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
          (r ^ 3 * (((1 / 2 : ℝ) ^ k) ^ 3) / u ^ 3) :=
        mul_le_mul_of_nonneg_left hmin_le (Real.rpow_nonneg (by positivity) _)
    _ = ((1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
          (r ^ 3 * (((1 / 2 : ℝ) ^ 3) ^ k) / u ^ 3) := by rw [hq3k]
    _ = ((1 / 2 : ℝ) ^ (-β) * (r ^ 3 / u ^ 3)) *
          (((1 / 2 : ℝ) ^ (-β)) * (1 / 2 : ℝ) ^ 3) ^ k := by
        rw [hcoeff, mul_pow]; field_simp
    _ = ((1 / 2 : ℝ) ^ (-β) * (r ^ 3 / u ^ 3)) *
          ((1 / 2 : ℝ) ^ (1 + d)) ^ k := by rw [hRq]


end RieszChaos.ProofsB.S11
