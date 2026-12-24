module

public import ChaosF.Barrier.Defs
public import RepulsiveChaos.Step.Rest.Packing

/-! # Section 13, B2: the packing sum (`packing_sum`, L13263-13300)

Proof.  Balls of radius `R/2` around points at mutual distance `≥ R` are disjoint, so `bd_count`
(from `RepulsiveChaos.StepRest.ball_packing_multiplicity`) bounds `#{j : |x_i - x_j| < r} ≤ (2r/R+1)^3`.
Dyadic shells `[2^m R, 2^{m+1} R)` up to `2^{k+1} R > n^{1/3} R` give `bd_head`; the points beyond
contribute at most `n (n^{1/3} R)^{-2}` (`packing_sum`).
-/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Classical
open scoped ENNReal Topology

/-- `#{j ∈ X : |x_i - x_j| < r} ≤ (2r/R + 1)^3` for points of `X` with mutual distances `≥ R`. -/
theorem bd_count {ι : Type*} {X : Finset ι} {x : ι → Pos} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → R ≤ ‖x i - x j‖) {i : ι} (hi : i ∈ X) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter (fun j => ‖x i - x j‖ < r)).card : ℝ) ≤ (2 * r / R + 1) ^ 3 := by
  have hR0 : R ≠ 0 := hR.ne'
  set S := X.filter (fun j => ‖x i - x j‖ < r) with hSdef
  have hSX : ∀ j ∈ S, j ∈ X := fun j hj => (Finset.mem_filter.mp hj).1
  have hS : ∀ j ∈ S, ‖x j - x i‖ ≤ r := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    rw [norm_sub_rev]
    exact h.le
  have hcl : ∀ i' ∈ S, ((S.filter (fun j => ‖x j - x i'‖ < 2 * (R / 2))).card : ℝ) ≤ 1 := by
    intro i' hi'
    have hsub : S.filter (fun j => ‖x j - x i'‖ < 2 * (R / 2)) ⊆ {i'} := by
      intro j hj
      obtain ⟨hjS, hjlt⟩ := Finset.mem_filter.mp hj
      have h2 : 2 * (R / 2) = R := by ring
      rw [h2] at hjlt
      by_contra hne
      have hne' : j ≠ i' := by
        intro h
        apply hne
        rw [h]
        exact Finset.mem_singleton_self i'
      have hsep' := hsep j (hSX j hjS) i' (hSX i' hi') hne'
      linarith
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    exact_mod_cast hc
  have key := RepulsiveChaos.StepRest.ball_packing_multiplicity S x (x i) r (R / 2) 1 hr (half_pos hR) zero_le_one hS hcl
  have hratio : (r + R / 2) / (R / 2) = 2 * r / R + 1 := by
    field_simp
  rw [hratio, one_mul] at key
  exact key

/-- `∑_{m<k} 2^m ≤ 2^k`. -/
theorem bd_geom (k : ℕ) : ∑ m ∈ Finset.range k, (2 : ℝ) ^ m ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Pointwise dyadic bound: for `R ≤ d < 2^{k+1} R`, `d^{-2}` is at most the shell term of its shell. -/
theorem bd_point {R d : ℝ} (hR : 0 < R) (k : ℕ) (hd1 : R ≤ d) (hd2 : d < 2 ^ (k + 1) * R) :
    (d ^ 2)⁻¹ ≤ ∑ m ∈ Finset.range (k + 1), if d < 2 ^ (m + 1) * R then ((2 ^ m * R) ^ 2)⁻¹ else 0 := by
  have ha1 : 1 ≤ d / R := by rw [le_div_iff₀ hR]; linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near ha1 (by norm_num : (1 : ℝ) < 2)
  have h1 : d / R < 2 ^ (k + 1) := (div_lt_iff₀ hR).mpr hd2
  have hmk : m < k + 1 := by
    have hlt : (2 : ℝ) ^ m < 2 ^ (k + 1) := lt_of_le_of_lt hm1 h1
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  have hdm1 : 2 ^ m * R ≤ d := (le_div_iff₀ hR).mp hm1
  have hdm2 : d < 2 ^ (m + 1) * R := (div_lt_iff₀ hR).mp hm2
  have hpos : 0 < (2 ^ m * R) ^ 2 := by positivity
  calc (d ^ 2)⁻¹ ≤ ((2 ^ m * R) ^ 2)⁻¹ := inv_anti₀ hpos (pow_le_pow_left₀ (by positivity) hdm1 2)
    _ = (if d < 2 ^ (m + 1) * R then ((2 ^ m * R) ^ 2)⁻¹ else 0) := by simp only [if_pos hdm2]
    _ ≤ _ := by
      apply Finset.single_le_sum (f := fun m => if d < 2 ^ (m + 1) * R then ((2 ^ m * R) ^ 2)⁻¹ else 0)
      · intro j _
        split_ifs <;> positivity
      · exact Finset.mem_range.mpr hmk

/-- One shell: `card · ((tR)^2)⁻¹ ≤ 512 t / R^2` when `card ≤ 512 t^3`, `t > 0`. -/
theorem bd_shell {R t c : ℝ} (hR : 0 < R) (ht : 0 < t) (hc : c ≤ 512 * t ^ 3) :
    c * ((t * R) ^ 2)⁻¹ ≤ 512 * t / R ^ 2 := by
  have hR0 : R ≠ 0 := hR.ne'
  have ht0 : t ≠ 0 := ht.ne'
  calc c * ((t * R) ^ 2)⁻¹ ≤ (512 * t ^ 3) * ((t * R) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 512 * t / R ^ 2 := by
        field_simp

/-- The points of `X` with `i`-distance below `2^{k+1} R` (the head of the sum). -/
theorem bd_head {ι : Type*} {X : Finset ι} {x : ι → Pos} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → R ≤ ‖x i - x j‖) {i : ι} (hi : i ∈ X) (k : ℕ) :
    ∑ j ∈ (X.filter (· ≠ i)).filter (fun j => ‖x i - x j‖ < 2 ^ (k + 1) * R), (‖x i - x j‖ ^ 2)⁻¹ ≤
      512 * 2 ^ (k + 1) / R ^ 2 := by
  have hA : ∑ j ∈ (X.filter (· ≠ i)).filter (fun j => ‖x i - x j‖ < 2 ^ (k + 1) * R), (‖x i - x j‖ ^ 2)⁻¹ ≤
      ∑ j ∈ (X.filter (· ≠ i)).filter (fun j => ‖x i - x j‖ < 2 ^ (k + 1) * R), ∑ m ∈ Finset.range (k + 1),
        (if ‖x i - x j‖ < 2 ^ (m + 1) * R then ((2 ^ m * R) ^ 2)⁻¹ else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjX, hji⟩ := Finset.mem_filter.mp hj1
    exact bd_point hR k (hsep i hi j hjX (Ne.symm hji)) hj2
  have hB : ∀ m ∈ Finset.range (k + 1),
      ∑ j ∈ (X.filter (· ≠ i)).filter (fun j => ‖x i - x j‖ < 2 ^ (k + 1) * R),
        (if ‖x i - x j‖ < 2 ^ (m + 1) * R then ((2 ^ m * R) ^ 2)⁻¹ else 0) ≤ 512 * 2 ^ m / R ^ 2 := by
    intro m _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : ((X.filter (· ≠ i)).filter (fun j => ‖x i - x j‖ < 2 ^ (k + 1) * R)).filter
        (fun j => ‖x i - x j‖ < 2 ^ (m + 1) * R) ⊆ X.filter (fun j => ‖x i - x j‖ < 2 ^ (m + 1) * R) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj1).1).1, hj2⟩
    have hcard : ((((X.filter (· ≠ i)).filter (fun j => ‖x i - x j‖ < 2 ^ (k + 1) * R)).filter
        (fun j => ‖x i - x j‖ < 2 ^ (m + 1) * R)).card : ℝ) ≤
        ((X.filter (fun j => ‖x i - x j‖ < 2 ^ (m + 1) * R)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hbc := bd_count hR hsep hi (r := 2 ^ (m + 1) * R) (by positivity)
    have ht : 2 * (2 ^ (m + 1) * R) / R + 1 = 4 * (2 : ℝ) ^ m + 1 := by
      field_simp
      ring
    have ht1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hcube : (4 * (2 : ℝ) ^ m + 1) ^ 3 ≤ 512 * ((2 : ℝ) ^ m) ^ 3 := by
      have h8 : 4 * (2 : ℝ) ^ m + 1 ≤ 8 * 2 ^ m := by linarith
      calc (4 * (2 : ℝ) ^ m + 1) ^ 3 ≤ (8 * 2 ^ m) ^ 3 := pow_le_pow_left₀ (by positivity) h8 3
        _ = 512 * ((2 : ℝ) ^ m) ^ 3 := by ring
    rw [ht] at hbc
    exact bd_shell hR (by positivity) (hcard.trans (hbc.trans' le_rfl) |>.trans hcube)
  calc ∑ j ∈ (X.filter (· ≠ i)).filter (fun j => ‖x i - x j‖ < 2 ^ (k + 1) * R), (‖x i - x j‖ ^ 2)⁻¹
      ≤ _ := hA
    _ = ∑ m ∈ Finset.range (k + 1), ∑ j ∈ (X.filter (· ≠ i)).filter (fun j => ‖x i - x j‖ < 2 ^ (k + 1) * R),
        (if ‖x i - x j‖ < 2 ^ (m + 1) * R then ((2 ^ m * R) ^ 2)⁻¹ else 0) := Finset.sum_comm
    _ ≤ ∑ m ∈ Finset.range (k + 1), 512 * 2 ^ m / R ^ 2 := Finset.sum_le_sum hB
    _ = 512 / R ^ 2 * ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
    _ ≤ 512 / R ^ 2 * 2 ^ (k + 1) := mul_le_mul_of_nonneg_left (bd_geom (k + 1)) (by positivity)
    _ = 512 * 2 ^ (k + 1) / R ^ 2 := by ring

/-- Packing sum with the explicit constant `1025` (B2, plan statement). -/
theorem packing_sum_c : ∀ (ι : Type) (X : Finset ι) (x : ι → Pos) (R : ℝ), 0 < R →
    (∀ i ∈ X, ∀ j ∈ X, i ≠ j → R ≤ ‖x i - x j‖) → ∀ i ∈ X, ∀ n : ℝ, 1 ≤ n → (X.card : ℝ) ≤ n →
      ∑ j ∈ X.filter (· ≠ i) , (‖x i - x j‖ ^ 2)⁻¹ ≤ 1025 * n ^ (1 / 3 : ℝ) / R ^ 2 := by
  intro ι X x R hR hsep i hi n hn hcard
  have hn0 : 0 < n := by linarith
  have hR0 : R ≠ 0 := hR.ne'
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = n ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← hs_def]
  have hs1 : 1 ≤ s := by rw [hs_def]; exact Real.one_le_rpow hn (by norm_num)
  have hs3 : s ^ 3 = n := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hs1 (by norm_num : (1 : ℝ) < 2)
  have hDs : s * R < 2 ^ (k + 1) * R := mul_lt_mul_of_pos_right hk2 hR
  have hsplit := Finset.sum_filter_add_sum_filter_not (X.filter (· ≠ i))
    (fun j => ‖x i - x j‖ < 2 ^ (k + 1) * R) (fun j => (‖x i - x j‖ ^ 2)⁻¹)
  rw [← hsplit]
  have htail : ∑ j ∈ (X.filter (· ≠ i)).filter (fun j => ¬ ‖x i - x j‖ < 2 ^ (k + 1) * R),
      (‖x i - x j‖ ^ 2)⁻¹ ≤ s / R ^ 2 := by
    have hcardT : ((((X.filter (· ≠ i)).filter (fun j => ¬ ‖x i - x j‖ < 2 ^ (k + 1) * R)).card : ℕ) : ℝ) ≤ n := by
      have h1 : ((X.filter (· ≠ i)).filter (fun j => ¬ ‖x i - x j‖ < 2 ^ (k + 1) * R)).card ≤ X.card :=
        (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
      exact le_trans (by exact_mod_cast h1) hcard
    have hterm : ∀ j ∈ (X.filter (· ≠ i)).filter (fun j => ¬ ‖x i - x j‖ < 2 ^ (k + 1) * R),
        (‖x i - x j‖ ^ 2)⁻¹ ≤ ((s * R) ^ 2)⁻¹ := by
      intro j hj
      have hj2 : 2 ^ (k + 1) * R ≤ ‖x i - x j‖ := not_lt.mp (Finset.mem_filter.mp hj).2
      have hd : s * R ≤ ‖x i - x j‖ := le_trans hDs.le hj2
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hd 2)
    calc _ ≤ ∑ j ∈ (X.filter (· ≠ i)).filter (fun j => ¬ ‖x i - x j‖ < 2 ^ (k + 1) * R),
          ((s * R) ^ 2)⁻¹ := Finset.sum_le_sum hterm
      _ = ((((X.filter (· ≠ i)).filter (fun j => ¬ ‖x i - x j‖ < 2 ^ (k + 1) * R)).card : ℕ) : ℝ) *
          ((s * R) ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * ((s * R) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hcardT (by positivity)
      _ = s / R ^ 2 := by
          rw [← hs3]
          field_simp
  have hhead := bd_head hR hsep hi k
  have h512 : 512 * 2 ^ (k + 1) / R ^ 2 ≤ 1024 * s / R ^ 2 := by
    have e : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have e : 1025 * s / R ^ 2 = 1024 * s / R ^ 2 + s / R ^ 2 := by ring
  linarith

/-- Packing sum (B2, plan statement). -/
theorem packing_sum : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) (X : Finset ι) (x : ι → Pos) (R : ℝ), 0 < R →
    (∀ i ∈ X, ∀ j ∈ X, i ≠ j → R ≤ ‖x i - x j‖) → ∀ i ∈ X, ∀ n : ℝ, 1 ≤ n → (X.card : ℝ) ≤ n →
      ∑ j ∈ X.filter (· ≠ i) , (‖x i - x j‖ ^ 2)⁻¹ ≤ C * n ^ (1 / 3 : ℝ) / R ^ 2 :=
  ⟨1025, by norm_num, packing_sum_c⟩
