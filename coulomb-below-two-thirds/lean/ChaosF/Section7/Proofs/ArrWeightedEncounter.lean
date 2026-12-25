module

public import ChaosF.Section2.Proofs.ImpEncSum
public import ChaosF.Section7.Proofs.ArrWeightedTwoBall

/-! # Dyadic encounter estimates for prescribed receiver paths -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

noncomputable def arr_weighted_R (φ : ℝ → ℝ → Phase → Phase) (a : ℝ)
    (x : ℝ → Pos) (z' : Phase) (u : ℝ) : ℝ :=
  ‖x u - (φ u a z').1‖

private lemma arr_weighted_R_cont {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a u : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad)
    (x : ℝ → Pos) : Continuous (fun z' : Phase => arr_weighted_R φ a x z' u) :=
  (continuous_const.sub (continuous_fst.comp (im_slice_cont hφ ha hu))).norm

/-- The real-valued pair estimate: `E[1{R_u ≤ y} 1{R_v ≤ r}] ≤ B · min(y³, r³, y³r³/(v-u)³)`. -/
lemma arr_weighted_pair_real {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) {y r : ℝ} (hy : 0 < y) (hr : 0 < r) (x : ℝ → Pos) :
    ∫ z', (if arr_weighted_R φ a x z' u ≤ y then (1 : ℝ) else 0) * (if arr_weighted_R φ a x z' v ≤ r then (1 : ℝ) else 0)
        ∂(RepulsiveChaos.markLaw f a) ≤
      B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (v - u) ^ 3) := by
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have hset : MeasurableSet {z' : Phase | arr_weighted_R φ a x z' u ≤ y ∧ arr_weighted_R φ a x z' v ≤ r} :=
    (measurableSet_le (arr_weighted_R_cont hφ ha hu x).measurable measurable_const).inter
      (measurableSet_le (arr_weighted_R_cont hφ ha hv x).measurable measurable_const)
  have hfun : (fun z' : Phase => (if arr_weighted_R φ a x z' u ≤ y then (1 : ℝ) else 0) *
      (if arr_weighted_R φ a x z' v ≤ r then (1 : ℝ) else 0)) =
      {z' : Phase | arr_weighted_R φ a x z' u ≤ y ∧ arr_weighted_R φ a x z' v ≤ r}.indicator 1 := by
    funext z'
    by_cases h1 : arr_weighted_R φ a x z' u ≤ y <;> by_cases h2 : arr_weighted_R φ a x z' v ≤ r <;>
      simp [Set.indicator, h1, h2]
  rw [hfun, integral_indicator_one hset]
  have hs : 0 < v - u := by linarith
  have h0 : 0 ≤ B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (v - u) ^ 3) :=
    mul_nonneg hB (le_min (le_min (by positivity) (by positivity))
      (div_nonneg (by positivity) (pow_nonneg hs.le 3)))
  exact ENNReal.toReal_le_of_le_ofReal h0
    (H2 a u v ha hu hv hs hvu (x u) (x v) y r hy hr)


/-- A pair term of the double sum, bounded by the `y²r²/s` form of the two-time estimate. -/
lemma arr_weighted_term_a {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) (x : ℝ → Pos) (k j : ℕ) :
    ∫ z', (if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) *
        (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0) ∂(RepulsiveChaos.markLaw f a) ≤
      16 * B / (v - u) := by
  have hs : 0 < v - u := by linarith
  have hyk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hyj : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hrw : ∀ z' : Phase, (if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) *
      (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0) =
      ((if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (1 : ℝ) else 0) *
        (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (1 : ℝ) else 0)) * ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) := by
    intro z'; split_ifs <;> ring
  simp_rw [hrw]
  rw [integral_mul_const]
  have hpair := arr_weighted_pair_real hf hφ hB H2 ha hu hv huv hvu hyk hyj x
  have hc : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1) := by positivity
  have hmin := ie_min_le hyk hyj hs
  calc (∫ z', (if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (1 : ℝ) else 0) *
        (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (1 : ℝ) else 0) ∂(RepulsiveChaos.markLaw f a)) *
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
noncomputable def arr_weighted_A (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (x : ℝ → Pos) (z' : Phase) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0)

/-- The product term `(k, j)` of `A_u A_v`. -/
noncomputable def arr_weighted_term (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (x : ℝ → Pos) (u v : ℝ) (k j : ℕ) (z' : Phase) : ℝ :=
  (if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) *
    (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0)

/-- Expansion of the expectation of `A_u A_v` into the double sum of the terms, with a termwise bound. -/
lemma arr_weighted_EA_gen {φ : ℝ → ℝ → Phase → Phase}
    (μ : Measure Phase) {a u v : ℝ} (x : ℝ → Pos) (K : ℕ) (g : ℕ → ℕ → ℝ)
    (hg : ∀ k j, ∫ z', arr_weighted_term φ a x u v k j z' ∂μ ≤ g k j)
    (hμ : ∀ k j, Integrable (arr_weighted_term φ a x u v k j) μ) :
    ∫ z', arr_weighted_A K φ a x z' u * arr_weighted_A K φ a x z' v ∂μ ≤ ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K, g k j := by
  have hexp : ∀ z', arr_weighted_A K φ a x z' u * arr_weighted_A K φ a x z' v =
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K, arr_weighted_term φ a x u v k j z' := by
    intro z'
    unfold arr_weighted_A arr_weighted_term
    rw [Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ => hμ k j))]
  apply Finset.sum_le_sum
  intro k _
  rw [integral_finsetSum _ (fun j _ => hμ k j)]
  exact Finset.sum_le_sum fun j _ => hg k j

/-- Each product term is integrable for a probability measure (bounded and measurable). -/
lemma arr_weighted_term_int {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    (μ : Measure Phase) [IsProbabilityMeasure μ] {a u v : ℝ} (ha : a ∈ paddedWindow T pad)
    (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad) (x : ℝ → Pos) (k j : ℕ) :
    Integrable (arr_weighted_term φ a x u v k j) μ := by
  have hmu : Measurable (fun z' : Phase => (if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0)) :=
    Measurable.ite (measurableSet_le (arr_weighted_R_cont hφ ha hu x).measurable measurable_const) measurable_const
      measurable_const
  have hmv : Measurable (fun z' : Phase => (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0)) :=
    Measurable.ite (measurableSet_le (arr_weighted_R_cont hφ ha hv x).measurable measurable_const) measurable_const
      measurable_const
  have hm : Measurable (arr_weighted_term φ a x u v k j) := hmu.mul hmv
  refine Integrable.mono' (integrable_const ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1))) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z' => ?_)
  unfold arr_weighted_term
  have h1 : 0 ≤ (if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) := by
    split_ifs <;> positivity
  have h2 : 0 ≤ (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0) := by
    split_ifs <;> positivity
  have h1' : (if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (4 : ℝ) ^ (k + 1) else 0) ≤ (4 : ℝ) ^ (k + 1) := by
    split_ifs <;> first | exact le_rfl | positivity
  have h2' : (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (4 : ℝ) ^ (j + 1) else 0) ≤ (4 : ℝ) ^ (j + 1) := by
    split_ifs <;> first | exact le_rfl | positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
  exact mul_le_mul h1' h2' h2 (by positivity)

/-- The dyadic termwise bound `16 B (2^k + 2^j)`. -/
lemma arr_weighted_term_b {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) (x : ℝ → Pos) (k j : ℕ) :
    ∫ z', arr_weighted_term φ a x u v k j z' ∂(RepulsiveChaos.markLaw f a) ≤ 16 * B * ((2 : ℝ) ^ k + (2 : ℝ) ^ j) := by
  have hs : 0 < v - u := by linarith
  have hyk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hyj : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hrw : ∀ z' : Phase, arr_weighted_term φ a x u v k j z' =
      ((if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (1 : ℝ) else 0) *
        (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (1 : ℝ) else 0)) * ((4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1)) := by
    intro z'; unfold arr_weighted_term; split_ifs <;> ring
  simp_rw [hrw]
  rw [integral_mul_const]
  have hpair := arr_weighted_pair_real hf hφ hB H2 ha hu hv huv hvu hyk hyj x
  have hc : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (j + 1) := by positivity
  have hmin : min (min (((1 / 2 : ℝ) ^ k) ^ 3) (((1 / 2 : ℝ) ^ j) ^ 3))
      (((1 / 2 : ℝ) ^ k) ^ 3 * ((1 / 2 : ℝ) ^ j) ^ 3 / (v - u) ^ 3) ≤ min (((1 / 2 : ℝ) ^ k) ^ 3) (((1 / 2 : ℝ) ^ j) ^ 3) :=
    min_le_left _ _
  calc (∫ z', (if arr_weighted_R φ a x z' u ≤ (1 / 2 : ℝ) ^ k then (1 : ℝ) else 0) *
        (if arr_weighted_R φ a x z' v ≤ (1 / 2 : ℝ) ^ j then (1 : ℝ) else 0) ∂(RepulsiveChaos.markLaw f a)) *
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
lemma arr_weighted_EA_a {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) (x : ℝ → Pos) (K : ℕ) :
    ∫ z', arr_weighted_A K φ a x z' u * arr_weighted_A K φ a x z' v ∂(RepulsiveChaos.markLaw f a) ≤
      (K : ℝ) ^ 2 * (16 * B / (v - u)) := by
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have h := arr_weighted_EA_gen (φ := φ) (a := a) (u := u) (v := v) (RepulsiveChaos.markLaw f a) x K (fun _ _ => 16 * B / (v - u))
    (fun k j => arr_weighted_term_a hf hφ hB H2 ha hu hv huv hvu x k j)
    (fun k j => arr_weighted_term_int hφ _ ha hu hv x k j)
  refine h.trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_range]
  ring

/-- The sum of the dyadic termwise bounds: `≤ 32 B K² 2^K`. -/
lemma arr_weighted_EA_b {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) (x : ℝ → Pos) (K : ℕ) :
    ∫ z', arr_weighted_A K φ a x z' u * arr_weighted_A K φ a x z' v ∂(RepulsiveChaos.markLaw f a) ≤
      32 * B * (K : ℝ) ^ 2 * (2 : ℝ) ^ K := by
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have h := arr_weighted_EA_gen (φ := φ) (a := a) (u := u) (v := v) (RepulsiveChaos.markLaw f a) x K
    (fun k j => 16 * B * ((2 : ℝ) ^ k + (2 : ℝ) ^ j))
    (fun k j => arr_weighted_term_b hf hφ hB H2 ha hu hv huv hvu x k j)
    (fun k j => arr_weighted_term_int hφ _ ha hu hv x k j)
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


/-- The encounter bound for an ordered pair `u < v`, in the kernel form `1{v-u<d} 256 B K²/d + 16 B K² 1{d ≤ v-u}/(v-u)`. -/
lemma arr_weighted_pair_lt {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) {d : ℝ} (_hd : 0 < d) {K : ℕ} (hK2 : (2 : ℝ) ^ K ≤ 8 / d) (x : ℝ → Pos) :
    ∫ z', arr_weighted_A K φ a x z' u * arr_weighted_A K φ a x z' v ∂(RepulsiveChaos.markLaw f a) ≤
      (if v - u < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
        16 * B * (K : ℝ) ^ 2 * (if d ≤ v - u then (v - u)⁻¹ else 0) := by
  by_cases hs : v - u < d
  · rw [ite_eq_left hs, ite_eq_right (not_le.2 hs), mul_zero, add_zero]
    have h := arr_weighted_EA_b hf hφ hB H2 ha hu hv huv hvu x K
    have hK : 32 * B * (K : ℝ) ^ 2 * (2 : ℝ) ^ K ≤ 32 * B * (K : ℝ) ^ 2 * (8 / d) :=
      mul_le_mul_of_nonneg_left hK2 (by positivity)
    have heq : 32 * B * (K : ℝ) ^ 2 * (8 / d) = 256 * B * (K : ℝ) ^ 2 / d := by ring
    linarith
  · rw [ite_eq_right hs, ite_eq_left (not_lt.1 hs), zero_add]
    have h := arr_weighted_EA_a hf hφ hB H2 ha hu hv huv hvu x K
    have heq : (K : ℝ) ^ 2 * (16 * B / (v - u)) = 16 * B * (K : ℝ) ^ 2 * (v - u)⁻¹ := by ring
    linarith

/-- The pair bound for any two distinct times of `(c,e]` (both orders). -/
lemma arr_weighted_pair_gb {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (hne : u ≠ v) (huv : |u - v| ≤ u₀) {d : ℝ} (hd : 0 < d) {K : ℕ} (hK2 : (2 : ℝ) ^ K ≤ 8 / d) (x : ℝ → Pos) :
    ∫ z', arr_weighted_A K φ a x z' u * arr_weighted_A K φ a x z' v ∂(RepulsiveChaos.markLaw f a) ≤
      (if |u - v| < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
        16 * B * (K : ℝ) ^ 2 * (if d ≤ |u - v| then |u - v|⁻¹ else 0) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm u v, abs_of_pos (sub_pos.2 h)]
    rw [abs_sub_comm u v, abs_of_pos (sub_pos.2 h)] at huv
    exact arr_weighted_pair_lt hf hφ hB H2 ha hu hv h huv hd hK2 x
  · have hsw : ∫ z', arr_weighted_A K φ a x z' u * arr_weighted_A K φ a x z' v ∂(RepulsiveChaos.markLaw f a) =
        ∫ z', arr_weighted_A K φ a x z' v * arr_weighted_A K φ a x z' u ∂(RepulsiveChaos.markLaw f a) :=
      integral_congr_ae (ae_of_all _ fun z' => mul_comm _ _)
    rw [hsw, abs_of_pos (sub_pos.2 h)]
    rw [abs_of_pos (sub_pos.2 h)] at huv
    exact arr_weighted_pair_lt hf hφ hB H2 ha hv hu h huv hd hK2 x

end ChaosF.Proofs
