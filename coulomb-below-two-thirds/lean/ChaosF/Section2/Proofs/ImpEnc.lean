module

public import ChaosF.Section2.Proofs.ImpNorms

/-! # Part F, Section 2: the encounter bound for the time-integrated kernel (file ImpEnc)

Helper prefix `ie_`.  The `L²` row of `im_UI` with the `V = |c - e|²/d` bound of `ImpNorms` is too weak when `h ≫ d`.
Here the time-integrated row is bounded by `O(l · polylog)` through the two-time estimate (`two_time_mass`, `I:twotime`).
This file starts with the pure dyadic domination of the kernel norm. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The relative distance `R_u(z,z') = ‖φ(u,a)z.1 - φ(u,a)z'.1‖` of two characteristics issued at `a`. -/
noncomputable def im_R (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  ‖(φ u a z).1 - (φ u a z').1‖

/-- The dyadic majorant of `‖outForce w‖`: `1` plus `4^(k+1)` for each scale `(1/2)^k ≥ ‖w‖`, `k < K`. -/
lemma ie_dom {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {K : ℕ} (hK : 4 / d ≤ 2 ^ K) (w : Pos) :
    ‖outForce χ ζ ε d w‖ ≤ 1 + ∑ k ∈ Finset.range K, (if ‖w‖ ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) := by
  have hnn : 0 ≤ ∑ k ∈ Finset.range K, (if ‖w‖ ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) :=
    Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  by_cases hw0 : ‖w‖ ≤ d / 4
  · rw [xt_out_zero hχ hd hw0, norm_zero]
    linarith
  have hpos : d / 4 < ‖w‖ := lt_of_not_ge hw0
  have hwpos : 0 < ‖w‖ := lt_trans (by positivity) hpos
  have hb := (xt_out_le hχ hζ hε hd w).1
  by_cases h1 : 1 < ‖w‖
  · have hsq : 1 ≤ ‖w‖ ^ 2 := by nlinarith
    have : (‖w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
    linarith
  · push_neg at h1
    have hx : (1 : ℝ) ≤ 1 / ‖w‖ := by rw [le_div_iff₀ hwpos]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
    have hnK : n < K := by
      have h4 : 1 / ‖w‖ < 4 / d := by
        rw [div_lt_div_iff₀ hwpos hd]
        nlinarith
      have h2 : (2 : ℝ) ^ n < 2 ^ K := lt_of_le_of_lt hn1 (lt_of_lt_of_le h4 hK)
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    have hRn : ‖w‖ ≤ (1 / 2 : ℝ) ^ n := by
      have : ‖w‖ ≤ 1 / (2 : ℝ) ^ n := by
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ hwpos).1 hn1
        linarith
      simpa [one_div_pow] using this
    have hterm : (if ‖w‖ ≤ (1 / 2 : ℝ) ^ n then (4 : ℝ) ^ (n + 1) else 0) = (4 : ℝ) ^ (n + 1) :=
      if_pos hRn
    have hsum : (4 : ℝ) ^ (n + 1) ≤ ∑ k ∈ Finset.range K, (if ‖w‖ ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) := by
      rw [← hterm]
      exact Finset.single_le_sum (f := fun k => if ‖w‖ ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0)
        (fun k _ => by split_ifs <;> norm_num) (Finset.mem_range.2 hnK)
    have hsq : (‖w‖ ^ 2)⁻¹ ≤ (4 : ℝ) ^ (n + 1) := by
      have h3 : 1 / ‖w‖ < 2 ^ (n + 1) := hn2
      have h4 : (1 / ‖w‖) ^ 2 < ((2 : ℝ) ^ (n + 1)) ^ 2 :=
        pow_lt_pow_left₀ h3 (by positivity) (by norm_num)
      have h5 : ((2 : ℝ) ^ (n + 1)) ^ 2 = (4 : ℝ) ^ (n + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, one_pow, h5] at h4
      rw [inv_eq_one_div]
      exact h4.le
    linarith

/-- The mixed minimum `min(y³, r³, y³r³/s³)` is at most `y²r²/s` (geometric mean of the three terms). -/
lemma ie_min_le {y r s : ℝ} (hy : 0 < y) (hr : 0 < r) (hs : 0 < s) :
    min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / s ^ 3) ≤ y ^ 2 * r ^ 2 / s := by
  set m := min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / s ^ 3) with hm
  have hm0 : 0 ≤ m := le_min (le_min (by positivity) (by positivity)) (by positivity)
  have h1 : m ≤ y ^ 3 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : m ≤ r ^ 3 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : m ≤ y ^ 3 * r ^ 3 / s ^ 3 := min_le_right _ _
  have hcube : m ^ 3 ≤ (y ^ 2 * r ^ 2 / s) ^ 3 := by
    have : m * m * m ≤ y ^ 3 * r ^ 3 * (y ^ 3 * r ^ 3 / s ^ 3) :=
      mul_le_mul (mul_le_mul h1 h2 hm0 (by positivity)) h3 hm0 (by positivity)
    calc m ^ 3 = m * m * m := by ring
      _ ≤ y ^ 3 * r ^ 3 * (y ^ 3 * r ^ 3 / s ^ 3) := this
      _ = (y ^ 2 * r ^ 2 / s) ^ 3 := by field_simp
  exact (pow_le_pow_iff_left₀ hm0 (by positivity) (by norm_num)).1 hcube

/-- Transport of the two-time estimate to the marks at `a`: the flow `φ(u,a)` maps `markLaw a` to `markLaw u`, and
`φ(v,u)∘φ(u,a) = φ(v,a)`.  Here `H2` is the two-time estimate for the marks at time `t` (`I:twotime`). -/
lemma ie_pair_transport {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ}
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) {y r : ℝ} (hy : 0 < y) (hr : 0 < r) (z : Phase) :
    RepulsiveChaos.markLaw f a {z' | im_R φ a z z' u ≤ y ∧ im_R φ a z z' v ≤ r} ≤
      ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (v - u) ^ 3)) := by
  set W : Set Phase := {w' | ‖(φ u a z).1 - w'.1‖ ≤ y ∧ ‖(φ v u (φ u a z)).1 - (φ v u w').1‖ ≤ r} with hW
  have hWbound := H2 u v (φ u a z) y r hu hv (by linarith) hvu hy hr
  have hcont1 : Continuous (φ u a) := im_slice_cont hφ ha hu
  have hcont2 : Continuous (φ v u) := im_slice_cont hφ hu hv
  have hc1 : Continuous (fun w' : Phase => ‖(φ u a z).1 - w'.1‖) :=
    (continuous_const.sub continuous_fst).norm
  have hc2 : Continuous (fun w' : Phase => ‖(φ v u (φ u a z)).1 - (φ v u w').1‖) :=
    (continuous_const.sub (continuous_fst.comp hcont2)).norm
  have hWm : MeasurableSet W :=
    (measurableSet_le hc1.measurable measurable_const).inter
      (measurableSet_le hc2.measurable measurable_const)
  have hcomp : ∀ w : Phase, φ v u (φ u a w) = φ v a w := fun w => hφ.comp v hv u hu a ha w
  have hpre : φ u a ⁻¹' W = {z' | im_R φ a z z' u ≤ y ∧ im_R φ a z z' v ≤ r} := by
    ext z'
    simp only [hW, Set.mem_preimage, Set.mem_setOf_eq, im_R, hcomp z, hcomp z']
  have hmap := im_map hf hφ (s := u) (t := a) hu ha
  calc RepulsiveChaos.markLaw f a {z' | im_R φ a z z' u ≤ y ∧ im_R φ a z z' v ≤ r}
      = RepulsiveChaos.markLaw f a (φ u a ⁻¹' W) := by rw [hpre]
    _ = ((RepulsiveChaos.markLaw f a).map (φ u a)) W := (Measure.map_apply hcont1.measurable hWm).symm
    _ = RepulsiveChaos.markLaw f u W := by rw [hmap]
    _ ≤ _ := hWbound

/-- The relative distance is continuous in the second mark. -/
lemma ie_R_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a u : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (z : Phase) :
    Continuous (fun z' : Phase => im_R φ a z z' u) := by
  unfold im_R
  exact (continuous_const.sub (continuous_fst.comp (im_slice_cont hφ ha hu))).norm

/-- The real-valued pair estimate: `E[1{R_u ≤ y} 1{R_v ≤ r}] ≤ B · min(y³, r³, y³r³/(v-u)³)`. -/
lemma ie_pair_real {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) {y r : ℝ} (hy : 0 < y) (hr : 0 < r) (z : Phase) :
    ∫ z', (if im_R φ a z z' u ≤ y then (1 : ℝ) else 0) * (if im_R φ a z z' v ≤ r then (1 : ℝ) else 0)
        ∂(RepulsiveChaos.markLaw f a) ≤
      B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (v - u) ^ 3) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have hset : MeasurableSet {z' : Phase | im_R φ a z z' u ≤ y ∧ im_R φ a z z' v ≤ r} :=
    (measurableSet_le (ie_R_cont hφ ha hu z).measurable measurable_const).inter
      (measurableSet_le (ie_R_cont hφ ha hv z).measurable measurable_const)
  have hfun : (fun z' : Phase => (if im_R φ a z z' u ≤ y then (1 : ℝ) else 0) *
      (if im_R φ a z z' v ≤ r then (1 : ℝ) else 0)) =
      {z' : Phase | im_R φ a z z' u ≤ y ∧ im_R φ a z z' v ≤ r}.indicator 1 := by
    funext z'
    by_cases h1 : im_R φ a z z' u ≤ y <;> by_cases h2 : im_R φ a z z' v ≤ r <;>
      simp [Set.indicator, h1, h2]
  rw [hfun, integral_indicator_one hset]
  have hs : 0 < v - u := by linarith
  have h0 : 0 ≤ B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (v - u) ^ 3) :=
    mul_nonneg hB (le_min (le_min (by positivity) (by positivity))
      (div_nonneg (by positivity) (pow_nonneg hs.le 3)))
  exact ENNReal.toReal_le_of_le_ofReal h0
    (ie_pair_transport hf hφ H2 ha hu hv huv hvu hy hr z)

/-- The dyadic weight: `4^(k+1) ((1/2)^k)² = 4`. -/
lemma ie_weight (k : ℕ) : (4 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k) ^ 2 = 4 := by
  have h : ((1 : ℝ) / 2) ^ k = (2 ^ k)⁻¹ := by rw [one_div, inv_pow]
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [h, pow_succ, h4]
  field_simp

/-- Two dyadic weights against the minimum: `4^k 4^j min(y_k³, y_j³) ≤ 2^k + 2^j` with `y_k = (1/2)^k`. -/
lemma ie_min_dyadic (x z : ℝ) (hx : 1 ≤ x) (hz : 1 ≤ z) :
    min (1 / x ^ 3) (1 / z ^ 3) * (x ^ 2 * z ^ 2) ≤ x + z := by
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := by linarith
  rcases le_total x z with h | h
  · have hm : min (1 / x ^ 3) (1 / z ^ 3) ≤ 1 / z ^ 3 := min_le_right _ _
    calc min (1 / x ^ 3) (1 / z ^ 3) * (x ^ 2 * z ^ 2) ≤ 1 / z ^ 3 * (x ^ 2 * z ^ 2) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = x ^ 2 / z := by field_simp
      _ ≤ x := by rw [div_le_iff₀ hz0]; nlinarith
      _ ≤ x + z := by linarith
  · have hm : min (1 / x ^ 3) (1 / z ^ 3) ≤ 1 / x ^ 3 := min_le_left _ _
    calc min (1 / x ^ 3) (1 / z ^ 3) * (x ^ 2 * z ^ 2) ≤ 1 / x ^ 3 * (x ^ 2 * z ^ 2) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = z ^ 2 / x := by field_simp
      _ ≤ z := by rw [div_le_iff₀ hx0]; nlinarith
      _ ≤ x + z := by linarith

/-- The dyadic real inequality in the form used for the pair terms, with `x = 2^k`, `z = 2^j`. -/
lemma ie_b_real (k j : ℕ) :
    (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1) * min (((1 / 2 : ℝ) ^ k) ^ 3) (((1 / 2 : ℝ) ^ j) ^ 3) ≤
      16 * ((2 : ℝ) ^ k + (2 : ℝ) ^ j) := by
  have hx : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hz : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have key := ie_min_dyadic _ _ hx hz
  have h4 : ∀ n : ℕ, (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hy : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ^ 3 = 1 / ((2 : ℝ) ^ n) ^ 3 := fun n => by
    rw [one_div_pow, one_div, inv_pow, one_div]
  have e : (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1) =
      16 * (((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ j) ^ 2) := by
    rw [pow_succ, pow_succ, h4 k, h4 j]; ring
  rw [e, hy k, hy j]
  calc 16 * (((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ j) ^ 2) * min (1 / ((2 : ℝ) ^ k) ^ 3) (1 / ((2 : ℝ) ^ j) ^ 3)
      = 16 * (min (1 / ((2 : ℝ) ^ k) ^ 3) (1 / ((2 : ℝ) ^ j) ^ 3) * (((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ j) ^ 2)) := by
        ring
    _ ≤ 16 * ((2 : ℝ) ^ k + (2 : ℝ) ^ j) := by linarith [key]

/-- A pair term of the double sum, bounded by the `y²r²/s` form of the two-time estimate. -/
lemma ie_term_a {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) (z : Phase) (k j : ℕ) :
    ∫ z', (if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) *
        (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0) ∂(RepulsiveChaos.markLaw f a) ≤
      16 * B / (v - u) := by
  have hs : 0 < v - u := by linarith
  have hyk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hyj : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hrw : ∀ z' : Phase, (if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) *
      (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0) =
      ((if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (1 : ℝ) else 0) *
        (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (1 : ℝ) else 0)) * ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) := by
    intro z'; split_ifs <;> ring
  simp_rw [hrw]
  rw [integral_mul_const]
  have hpair := ie_pair_real hf hφ hB H2 ha hu hv huv hvu hyk hyj z
  have hc : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1) := by positivity
  have hmin := ie_min_le hyk hyj hs
  calc (∫ z', (if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (1 : ℝ) else 0) *
        (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (1 : ℝ) else 0) ∂(RepulsiveChaos.markLaw f a)) *
        ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1))
      ≤ (B * min (min (((1 / 2 : ℝ) ^ k) ^ 3) (((1 / 2 : ℝ) ^ j) ^ 3))
          (((1 / 2 : ℝ) ^ k) ^ 3 * ((1 / 2 : ℝ) ^ j) ^ 3 / (v - u) ^ 3)) *
          ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_right hpair hc
    _ ≤ (B * (((1 / 2 : ℝ) ^ k) ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2 / (v - u))) *
          ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) := by
        apply mul_le_mul_of_nonneg_right _ hc
        exact mul_le_mul_of_nonneg_left hmin hB
    _ = 16 * B / (v - u) := by
        have e1 := ie_weight k
        have e2 := ie_weight j
        have hprod : ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) *
            (((1 / 2 : ℝ) ^ k) ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2) = 16 := by
          calc ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) * (((1 / 2 : ℝ) ^ k) ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2)
              = ((4 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k) ^ 2) * ((4 : ℝ) ^ (j + 1) * ((1 / 2 : ℝ) ^ j) ^ 2) := by
                ring
            _ = 16 := by rw [e1, e2]; norm_num
        calc (B * (((1 / 2 : ℝ) ^ k) ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2 / (v - u))) *
              ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1))
            = (B / (v - u)) * (((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) *
                (((1 / 2 : ℝ) ^ k) ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2)) := by ring
          _ = (B / (v - u)) * 16 := by rw [hprod]
          _ = 16 * B / (v - u) := by ring

/-- The dyadic minorant of the kernel for the encounter bound: `Σ_{k<K} 4^(k+1) 1{R ≤ (1/2)^k}`. -/
noncomputable def im_A (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0)

/-- The product term `(k, j)` of `A_u A_v`. -/
noncomputable def im_term (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (z : Phase) (u v : ℝ) (k j : ℕ) (z' : Phase) : ℝ :=
  (if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) *
    (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0)

/-- Expansion of the expectation of `A_u A_v` into the double sum of the terms, with a termwise bound. -/
lemma ie_EA_gen {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    (μ : Measure Phase) [IsProbabilityMeasure μ] {a u v : ℝ} (ha : a ∈ paddedWindow T pad)
    (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad) (z : Phase) (K : ℕ) (g : ℕ → ℕ → ℝ)
    (hg : ∀ k j, ∫ z', im_term φ a z u v k j z' ∂μ ≤ g k j)
    (hμ : ∀ k j, Integrable (im_term φ a z u v k j) μ) :
    ∫ z', im_A K φ a z z' u * im_A K φ a z z' v ∂μ ≤ ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K, g k j := by
  have hexp : ∀ z', im_A K φ a z z' u * im_A K φ a z z' v =
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K, im_term φ a z u v k j z' := by
    intro z'
    unfold im_A im_term
    rw [Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ => hμ k j))]
  apply Finset.sum_le_sum
  intro k _
  rw [integral_finsetSum _ (fun j _ => hμ k j)]
  exact Finset.sum_le_sum fun j _ => hg k j

/-- Each product term is integrable for a probability measure (bounded and measurable). -/
lemma ie_term_int {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    (μ : Measure Phase) [IsProbabilityMeasure μ] {a u v : ℝ} (ha : a ∈ paddedWindow T pad)
    (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad) (z : Phase) (k j : ℕ) :
    Integrable (im_term φ a z u v k j) μ := by
  have hmu : Measurable (fun z' : Phase => (if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0)) :=
    Measurable.ite (measurableSet_le (ie_R_cont hφ ha hu z).measurable measurable_const) measurable_const
      measurable_const
  have hmv : Measurable (fun z' : Phase => (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0)) :=
    Measurable.ite (measurableSet_le (ie_R_cont hφ ha hv z).measurable measurable_const) measurable_const
      measurable_const
  have hm : Measurable (im_term φ a z u v k j) := hmu.mul hmv
  refine Integrable.mono' (integrable_const ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1))) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z' => ?_)
  unfold im_term
  have h1 : 0 ≤ (if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) := by
    split_ifs <;> positivity
  have h2 : 0 ≤ (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0) := by
    split_ifs <;> positivity
  have h1' : (if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) ≤ (4 : ℝ) ^ (k + 1) := by
    split_ifs <;> first | exact le_rfl | positivity
  have h2' : (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0) ≤ (4 : ℝ) ^ (j + 1) := by
    split_ifs <;> first | exact le_rfl | positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
  exact mul_le_mul h1' h2' h2 (by positivity)

/-- The dyadic termwise bound `16 B (2^k + 2^j)`. -/
lemma ie_term_b {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) (z : Phase) (k j : ℕ) :
    ∫ z', im_term φ a z u v k j z' ∂(RepulsiveChaos.markLaw f a) ≤ 16 * B * ((2 : ℝ) ^ k + (2 : ℝ) ^ j) := by
  have hs : 0 < v - u := by linarith
  have hyk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hyj : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hrw : ∀ z' : Phase, im_term φ a z u v k j z' =
      ((if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (1 : ℝ) else 0) *
        (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (1 : ℝ) else 0)) * ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) := by
    intro z'; unfold im_term; split_ifs <;> ring
  simp_rw [hrw]
  rw [integral_mul_const]
  have hpair := ie_pair_real hf hφ hB H2 ha hu hv huv hvu hyk hyj z
  have hc : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1) := by positivity
  have hmin : min (min (((1 / 2 : ℝ) ^ k) ^ 3) (((1 / 2 : ℝ) ^ j) ^ 3))
      (((1 / 2 : ℝ) ^ k) ^ 3 * ((1 / 2 : ℝ) ^ j) ^ 3 / (v - u) ^ 3) ≤ min (((1 / 2 : ℝ) ^ k) ^ 3) (((1 / 2 : ℝ) ^ j) ^ 3) :=
    min_le_left _ _
  calc (∫ z', (if im_R φ a z z' u ≤ (1 / 2 : ℝ) ^ k then (1 : ℝ) else 0) *
        (if im_R φ a z z' v ≤ (1 / 2 : ℝ) ^ j then (1 : ℝ) else 0) ∂(RepulsiveChaos.markLaw f a)) *
        ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1))
      ≤ (B * min (min (((1 / 2 : ℝ) ^ k) ^ 3) (((1 / 2 : ℝ) ^ j) ^ 3))
          (((1 / 2 : ℝ) ^ k) ^ 3 * ((1 / 2 : ℝ) ^ j) ^ 3 / (v - u) ^ 3)) *
          ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_right hpair hc
    _ ≤ (B * min (((1 / 2 : ℝ) ^ k) ^ 3) (((1 / 2 : ℝ) ^ j) ^ 3)) *
          ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hB) hc
    _ = B * ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1) * min (((1 / 2 : ℝ) ^ k) ^ 3) (((1 / 2 : ℝ) ^ j) ^ 3)) := by
        ring
    _ ≤ B * (16 * ((2 : ℝ) ^ k + (2 : ℝ) ^ j)) := mul_le_mul_of_nonneg_left (ie_b_real k j) hB
    _ = 16 * B * ((2 : ℝ) ^ k + (2 : ℝ) ^ j) := by ring

/-- The sum of the termwise bounds of `(a)`: `K² · 16 B / (v - u)`. -/
lemma ie_EA_a {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) (z : Phase) (K : ℕ) :
    ∫ z', im_A K φ a z z' u * im_A K φ a z z' v ∂(RepulsiveChaos.markLaw f a) ≤
      (K : ℝ) ^ 2 * (16 * B / (v - u)) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have h := ie_EA_gen hφ (RepulsiveChaos.markLaw f a) ha hu hv z K (fun _ _ => 16 * B / (v - u))
    (fun k j => ie_term_a hf hφ hB H2 ha hu hv huv hvu z k j)
    (fun k j => ie_term_int hφ _ ha hu hv z k j)
  refine h.trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_range]
  ring

/-- The sum of the dyadic termwise bounds: `≤ 32 B K² 2^K`. -/
lemma ie_EA_b {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) (z : Phase) (K : ℕ) :
    ∫ z', im_A K φ a z z' u * im_A K φ a z z' v ∂(RepulsiveChaos.markLaw f a) ≤
      32 * B * (K : ℝ) ^ 2 * (2 : ℝ) ^ K := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have h := ie_EA_gen hφ (RepulsiveChaos.markLaw f a) ha hu hv z K
    (fun k j => 16 * B * ((2 : ℝ) ^ k + (2 : ℝ) ^ j))
    (fun k j => ie_term_b hf hφ hB H2 ha hu hv huv hvu z k j)
    (fun k j => ie_term_int hφ _ ha hu hv z k j)
  refine h.trans ?_
  have hb : ∀ k ∈ Finset.range K, ∀ j ∈ Finset.range K,
      16 * B * ((2 : ℝ) ^ k + (2 : ℝ) ^ j) ≤ 32 * B * (2 : ℝ) ^ K := by
    intro k hk j hj
    have hk' : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hk).le
    have hj' : (2 : ℝ) ^ j ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hj).le
    nlinarith
  calc ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K, 16 * B * ((2 : ℝ) ^ k + (2 : ℝ) ^ j)
      ≤ ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K, 32 * B * (2 : ℝ) ^ K :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => hb k hk j hj
    _ = 32 * B * (K : ℝ) ^ 2 * (2 : ℝ) ^ K := by
        simp [Finset.sum_const, Finset.card_range]
        ring

end ChaosF.Proofs
