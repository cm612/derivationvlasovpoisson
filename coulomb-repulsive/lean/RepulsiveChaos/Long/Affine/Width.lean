module
public import RepulsiveChaos.Long.Affine.Defs

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical
open Finset

/-- (AB3) subadditivity of `x ↦ x^{2/3}`. -/
theorem sum_rpow_two_thirds_le {ι : Type*} (S : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, x i) ^ (2 / 3 : ℝ) ≤ ∑ i ∈ S, x i ^ (2 / 3 : ℝ) :=
  Real.rpow_sum_le_sum_rpow S hx (by norm_num) (by norm_num)

/-- (WP3) incidence count: each label's incidence count is at most `M`. -/
theorem incidence_sum_le {n : ℕ} {ι : Type*} (Q : Finset ι) (labels : Finset (Fin n)) (anc comp : ι → Fin n)
    (hanc : ∀ q ∈ Q, anc q ∈ labels) (hcomp : ∀ q ∈ Q, comp q ∈ labels) (hne : ∀ q ∈ Q, anc q ≠ comp q)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (M : ℝ)
    (hM : ∀ i ∈ labels, ((Q.filter (fun q => anc q = i ∨ comp q = i)).card : ℝ) ≤ M) :
    ∑ q ∈ Q, (f (anc q) + f (comp q)) ≤ M * ∑ i ∈ labels, f i := by
  have hsplit : ∑ q ∈ Q, (f (anc q) + f (comp q)) =
      ∑ i ∈ labels, f i * ((Q.filter (fun q => anc q = i ∨ comp q = i)).card : ℝ) := by
    have h1 : ∀ i ∈ labels, f i * ((Q.filter (fun q => anc q = i ∨ comp q = i)).card : ℝ) =
        ∑ q ∈ Q, (if anc q = i ∨ comp q = i then f i else 0) := by
      intro i _
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hpt : ∑ i ∈ labels, (if anc q = i ∨ comp q = i then f i else 0) =
        ∑ i ∈ labels, ((if anc q = i then f i else 0) + (if comp q = i then f i else 0)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases ha : anc q = i
      · have hc : comp q ≠ i := fun h => hne q hq (ha.trans h.symm)
        simp [ha, hc]
      · by_cases hc : comp q = i
        · simp [ha, hc]
        · simp [ha, hc]
    rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq labels (anc q) (fun i => f i),
      Finset.sum_ite_eq labels (comp q) (fun i => f i), if_pos (hanc q hq), if_pos (hcomp q hq)]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  calc f i * ((Q.filter (fun q => anc q = i ∨ comp q = i)).card : ℝ)
      ≤ f i * M := mul_le_mul_of_nonneg_left (hM i hi) (hf i)
    _ = M * f i := mul_comm _ _

/-- (WP7) Algebra of the cube: from `K D_q ≤ Λ (A/m) W⁻_q W⁺_q`, `∑(W⁻+W⁺) ≤ Λ U m A` and `ell U² m ≤ Λ`, the cube root of `ell K (∑ D)²` is at most `4Λ³ A`. -/
theorem cube_root_combination (Λ ell U m A K : ℝ) (hΛ : 1 ≤ Λ) (hell : 0 < ell) (hU : 0 < U) (hm : 1 ≤ m)
    (hA : 0 ≤ A) (hK : 0 ≤ K) {ι : Type*} (Q : Finset ι) (D Wm Wp : ι → ℝ) (hD0 : ∀ q ∈ Q, 0 ≤ D q)
    (hD1 : ∀ q ∈ Q, D q ≤ 1) (hW : ∀ q ∈ Q, 0 ≤ Wm q ∧ 0 ≤ Wp q)
    (hq : ∀ q ∈ Q, K * D q ≤ Λ * (A / m) * (Wm q * Wp q))
    (hsum : ∑ q ∈ Q, (Wm q + Wp q) ≤ Λ * U * m * A) (hcount : ell * U ^ 2 * m ≤ Λ) :
    (ell * K * (∑ q ∈ Q, D q) ^ 2) ^ (1 / 3 : ℝ) ≤ (4 * Λ ^ 3) * A := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hm0 : 0 < m := by linarith
  have hRHS : 0 ≤ (4 * Λ ^ 3) * A := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΛ0 3)) hA
  rcases hK.eq_or_lt with hK0 | hKpos
  · rw [← hK0, mul_zero, zero_mul, Real.zero_rpow (by norm_num)]
    exact hRHS
  have hc0 : 0 ≤ Λ * (A / m) := mul_nonneg hΛ0 (div_nonneg hA hm0.le)
  have hu2 : Real.sqrt ((Λ * (A / m)) / K) ^ 2 = (Λ * (A / m)) / K :=
    Real.sq_sqrt (div_nonneg hc0 hKpos.le)
  have hu0 : 0 ≤ Real.sqrt ((Λ * (A / m)) / K) := Real.sqrt_nonneg _
  have hDt : ∀ q ∈ Q, D q ≤ Real.sqrt ((Λ * (A / m)) / K) * ((Wm q + Wp q) / 2) := by
    intro q hq'
    obtain ⟨hw1, hw2⟩ := hW q hq'
    have ht0 : 0 ≤ (Wm q + Wp q) / 2 := by linarith
    have hAM : Wm q * Wp q ≤ ((Wm q + Wp q) / 2) ^ 2 := by nlinarith [sq_nonneg (Wm q - Wp q)]
    have h1 : K * D q ≤ (Λ * (A / m)) * ((Wm q + Wp q) / 2) ^ 2 :=
      le_trans (hq q hq') (mul_le_mul_of_nonneg_left hAM hc0)
    have h2 : D q ≤ Real.sqrt ((Λ * (A / m)) / K) ^ 2 * ((Wm q + Wp q) / 2) ^ 2 := by
      rw [hu2, div_mul_eq_mul_div, le_div_iff₀ hKpos]
      nlinarith [h1]
    by_cases hut : Real.sqrt ((Λ * (A / m)) / K) * ((Wm q + Wp q) / 2) ≤ 1
    · have hp := mul_nonneg hu0 ht0
      nlinarith [h2, hut, hp]
    · push_neg at hut
      linarith [hD1 q hq']
  have hS : ∑ q ∈ Q, D q ≤ Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2) := by
    calc ∑ q ∈ Q, D q ≤ ∑ q ∈ Q, Real.sqrt ((Λ * (A / m)) / K) * ((Wm q + Wp q) / 2) :=
          Finset.sum_le_sum hDt
      _ = Real.sqrt ((Λ * (A / m)) / K) * ((∑ q ∈ Q, (Wm q + Wp q)) / 2) := by
          rw [Finset.sum_div, Finset.mul_sum]
      _ ≤ Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by norm_num)) hu0
  have hS0 : 0 ≤ ∑ q ∈ Q, D q := Finset.sum_nonneg (fun q hq' => hD0 q hq')
  have hS2 : (∑ q ∈ Q, D q) ^ 2 ≤ (Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2)) ^ 2 :=
    pow_le_pow_left₀ hS0 hS 2
  have hX : ell * K * (∑ q ∈ Q, D q) ^ 2 ≤
      ell * K * (Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left hS2 (mul_nonneg hell.le hK)
  have hKu : K * Real.sqrt ((Λ * (A / m)) / K) ^ 2 = Λ * (A / m) := by
    rw [hu2]; field_simp
  have hX2 : ell * K * (Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2)) ^ 2 =
      ell * (Λ * (A / m)) * (Λ * U * m * A) ^ 2 / 4 := by
    rw [show ell * K * (Real.sqrt ((Λ * (A / m)) / K) * ((Λ * U * m * A) / 2)) ^ 2 =
      ell * (K * Real.sqrt ((Λ * (A / m)) / K) ^ 2) * (Λ * U * m * A) ^ 2 / 4 by ring, hKu]
  have hfin : ell * (Λ * (A / m)) * (Λ * U * m * A) ^ 2 / 4 ≤ Λ ^ 4 * A ^ 3 / 4 := by
    have e : ell * (Λ * (A / m)) * (Λ * U * m * A) ^ 2 / 4 =
        (ell * U ^ 2 * m) * (Λ ^ 3 * A ^ 3) / 4 := by
      field_simp
    rw [e]
    have h3 : (ell * U ^ 2 * m) * (Λ ^ 3 * A ^ 3) ≤ Λ * (Λ ^ 3 * A ^ 3) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg (pow_nonneg hΛ0 3) (pow_nonneg hA 3))
    have h4 : Λ * (Λ ^ 3 * A ^ 3) = Λ ^ 4 * A ^ 3 := by ring
    have h5 := le_of_le_of_eq h3 h4
    exact div_le_div_of_nonneg_right h5 (by norm_num)
  have hX3 : ell * K * (∑ q ∈ Q, D q) ^ 2 ≤ Λ ^ 4 * A ^ 3 / 4 := by
    linarith [hX, hX2, hfin]
  have hpos : 0 ≤ ell * K * (∑ q ∈ Q, D q) ^ 2 := mul_nonneg (mul_nonneg hell.le hK) (sq_nonneg _)
  have hZ0 : 0 ≤ 4 * Λ ^ 3 * A := by linarith [hRHS]
  have hΛ4 : Λ ^ 4 ≤ Λ ^ 9 := pow_le_pow_right₀ hΛ (by norm_num)
  have hZ3 : Λ ^ 4 * A ^ 3 / 4 ≤ (4 * Λ ^ 3 * A) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hΛ4 (pow_nonneg hA 3)]
  have hcube : ((4 * Λ ^ 3 * A) ^ 3) ^ (1 / 3 : ℝ) = 4 * Λ ^ 3 * A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0]
    norm_num
  calc (ell * K * (∑ q ∈ Q, D q) ^ 2) ^ (1 / 3 : ℝ)
      ≤ (Λ ^ 4 * A ^ 3 / 4) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hpos hX3 (by norm_num)
    _ ≤ (((4 * Λ ^ 3 * A) ^ 3)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (div_nonneg (mul_nonneg (pow_nonneg hΛ0 4) (pow_nonneg hA 3)) (by norm_num)) hZ3
          (by norm_num)
    _ = 4 * Λ ^ 3 * A := hcube
    _ = (4 * Λ ^ 3) * A := by ring

end RepulsiveChaos
