module

public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Geometric sum bounds on the dyadic grid (prefix `sdt_`)

Upward and downward geometric bounds in `ℝ≥0∞`, and the crux bound
`∑ₗ a_l^e min(1,(a_l/H)^3) ≤ K H^e` for the grid `a_l = 2^l d`, `e < 0 < e+3`. -/

@[expose] public section

open Set Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

lemma sdt_one_sub_inv_ofReal (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1) :
    (1 - ENNReal.ofReal t)⁻¹ = ENNReal.ofReal (1 - t)⁻¹ := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ht0,
    ENNReal.ofReal_inv_of_pos (by linarith)]

lemma sdt_alg_geom (K t : ℝ≥0∞) (ht : t ≤ 1) (hK : K = 1 + K * t) : K * t + t ≤ K := by
  calc K * t + t ≤ K * t + 1 := add_le_add le_rfl ht
    _ = K := by rw [add_comm]; exact hK.symm

/-- Finite upward geometric sums: if `x l ≤ t x (l+1)` then `∑_{l<n} x l ≤ (1-t)⁻¹ x n`. -/
lemma sdt_tri_up {t : ℝ≥0∞} (ht : t < 1) (x : ℕ → ℝ≥0∞) (hx : ∀ l, x l ≤ t * x (l + 1))
    (n : ℕ) : ∑ l ∈ range n, x l ≤ (1 - t)⁻¹ * x n := by
  have ht1 : t ≤ 1 := ht.le
  have hne : (1 - t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hpos : (1 - t) ≠ 0 := (tsub_pos_of_lt ht).ne'
  have hK : (1 - t)⁻¹ * (1 - t) = 1 := ENNReal.inv_mul_cancel hpos hne
  have hK2 : (1 - t)⁻¹ = 1 + (1 - t)⁻¹ * t := by
    calc (1 - t)⁻¹ = (1 - t)⁻¹ * ((1 - t) + t) := by rw [tsub_add_cancel_of_le ht1, mul_one]
      _ = (1 - t)⁻¹ * (1 - t) + (1 - t)⁻¹ * t := mul_add _ _ _
      _ = 1 + (1 - t)⁻¹ * t := by rw [hK]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc ∑ l ∈ range n, x l + x n ≤ (1 - t)⁻¹ * x n + x n := add_le_add ih le_rfl
      _ ≤ (1 - t)⁻¹ * (t * x (n + 1)) + t * x (n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx n) (by positivity)) (hx n)
      _ = ((1 - t)⁻¹ * t + t) * x (n + 1) := by ring
      _ ≤ (1 - t)⁻¹ * x (n + 1) := mul_le_mul_of_nonneg_right (sdt_alg_geom _ _ ht1 hK2) (by positivity)

/-- Downward geometric sums: if `y (m+1) ≤ t y m` then `∑' m, y m ≤ (1-t)⁻¹ y 0`. -/
lemma sdt_tri_down {t : ℝ≥0∞} (y : ℕ → ℝ≥0∞) (hy : ∀ m, y (m + 1) ≤ t * y m) :
    ∑' m, y m ≤ (1 - t)⁻¹ * y 0 := by
  have hpow : ∀ m, y m ≤ t ^ m * y 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc y (m + 1) ≤ t * y m := hy m
        _ ≤ t * (t ^ m * y 0) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = t ^ (m + 1) * y 0 := by ring
  calc ∑' m, y m ≤ ∑' m, t ^ m * y 0 := ENNReal.tsum_le_tsum hpow
    _ = (∑' m, t ^ m) * y 0 := ENNReal.tsum_mul_right
    _ = (1 - t)⁻¹ * y 0 := by rw [ENNReal.tsum_geometric]

/-- Tails of a geometric series: if `B (n+1) = r B n` with `r < 1` then the sum of the terms with `L < l`
is at most `(1-r)⁻¹ B (L+1)`. -/
lemma sdt_tail_bound {r : ℝ≥0∞} (hr : r < 1) (B : ℕ → ℝ≥0∞) (hB : ∀ n, B (n + 1) = r * B n)
    (L : ℕ) : ∑' l, (if L < l then B l else 0) ≤ (1 - r)⁻¹ * B (L + 1) := by
  have hne : (1 - r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hpos : (1 - r) ≠ 0 := (tsub_pos_of_lt hr).ne'
  have hK : (1 - r)⁻¹ * (1 - r) = 1 := ENNReal.inv_mul_cancel hpos hne
  have hK2 : (1 - r)⁻¹ = 1 + (1 - r)⁻¹ * r := by
    calc (1 - r)⁻¹ = (1 - r)⁻¹ * ((1 - r) + r) := by rw [tsub_add_cancel_of_le hr.le, mul_one]
      _ = (1 - r)⁻¹ * (1 - r) + (1 - r)⁻¹ * r := mul_add _ _ _
      _ = 1 + (1 - r)⁻¹ * r := by rw [hK]
  have hzero : ∑ l ∈ range (L + 1), (if L < l then B l else 0) = 0 :=
    Finset.sum_eq_zero (fun l hl => if_neg (by simp only [Finset.mem_range] at hl; omega))
  have key : ∀ m : ℕ, ∑ l ∈ range (L + 1 + m), (if L < l then B l else 0)
      + (1 - r)⁻¹ * B (L + 1 + m) ≤ (1 - r)⁻¹ * B (L + 1) := by
    intro m
    induction m with
    | zero =>
      have h0 : ∑ l ∈ range (L + 1 + 0), (if L < l then B l else 0) = 0 := by
        rw [Nat.add_zero]; exact hzero
      rw [h0, zero_add, Nat.add_zero]
    | succ m ih =>
      rw [show L + 1 + (m + 1) = (L + 1 + m) + 1 by omega, Finset.sum_range_succ,
        if_pos (by omega : L < L + 1 + m), hB (L + 1 + m)]
      have hb : B (L + 1 + m) + (1 - r)⁻¹ * (r * B (L + 1 + m))
          = (1 - r)⁻¹ * B (L + 1 + m) := by
        calc B (L + 1 + m) + (1 - r)⁻¹ * (r * B (L + 1 + m))
            = (1 + (1 - r)⁻¹ * r) * B (L + 1 + m) := by ring
          _ = (1 - r)⁻¹ * B (L + 1 + m) := by rw [← hK2]
      refine le_trans ?_ ih
      rw [add_assoc]
      exact add_le_add le_rfl hb.le
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  calc ∑ l ∈ range n, (if L < l then B l else 0)
      ≤ ∑ l ∈ range (L + 1 + n), (if L < l then B l else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ ≤ _ := le_trans le_self_add (key n)

/-- The dyadic grid `a_l = 2^l d`. -/
noncomputable def sdtG (d : ℝ) (l : ℕ) : ℝ := 2 ^ l * d

lemma sdtG_succ (d : ℝ) (l : ℕ) : sdtG d (l + 1) = 2 * sdtG d l := by
  unfold sdtG; rw [pow_succ]; ring

lemma sdtG_pos {d : ℝ} (hd : 0 < d) (l : ℕ) : 0 < sdtG d l := by
  unfold sdtG; positivity

/-- The crux bound: the sum over the grid of `a^e min(1,(a/H)^3)` is `≲ H^e`, uniformly in `d ≤ H`. -/
lemma sdt_crux (e : ℝ) (he : e < 0) (he3 : 0 < e + 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d H : ℝ, 0 < d → d ≤ H →
      ∑' l : ℕ, ENNReal.ofReal ((sdtG d l) ^ e * min 1 ((sdtG d l / H) ^ 3))
        ≤ ENNReal.ofReal (K * H ^ e) := by
  have hu_eq : (2:ℝ) ^ (e + 3) = (2:ℝ) ^ e * 8 := by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (2:ℝ) ^ e * 8 := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = (2:ℝ) ^ e := ⟨_, rfl⟩
  have hu_eq' : (2:ℝ) ^ (e + 3) = u := by rw [hu_eq, hu_def]
  have hu1 : 1 < u := by
    rw [← hu_eq']; exact Real.one_lt_rpow (by norm_num) he3
  have hr0 : 0 < r := by rw [hr_def]; positivity
  have hr1 : r < 1 := by rw [hr_def]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have hu0 : 0 < u := by linarith
  have huinv : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu1
  have h1u : 0 < 1 - u⁻¹ := by linarith
  have h1r : 0 < 1 - r := by linarith
  refine ⟨(1 - u⁻¹)⁻¹ * u + (1 - r)⁻¹, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (inv_nonneg.mpr h1u.le) hu0.le) (inv_nonneg.mpr h1r.le)
  intro d H hd hdH
  have hH : 0 < H := lt_of_lt_of_le hd hdH
  -- the top index of the grid below `H`
  obtain ⟨L, hL1, hL2⟩ := exists_nat_pow_near (x := H / d) (y := (2:ℝ))
    ((one_le_div hd).mpr hdH) (by norm_num)
  have hLH : sdtG d L ≤ H := by
    have h := (le_div_iff₀ hd).mp hL1
    unfold sdtG; linarith
  have hLH' : H < sdtG d (L + 1) := by
    have h := (div_lt_iff₀ hd).mp hL2
    unfold sdtG; exact h
  have hLH'' : sdtG d (L + 1) ≤ 2 * H := by rw [sdtG_succ]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ l, A l = (sdtG d l) ^ e * (sdtG d l) ^ 3 / H ^ 3 :=
    ⟨_, fun l => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ l, B l = (sdtG d l) ^ e := ⟨_, fun l => rfl⟩
  have hAsucc : ∀ l, A (l + 1) = u * A l := by
    intro l
    rw [hA, hA, sdtG_succ, Real.mul_rpow (by norm_num) (sdtG_pos hd l).le, hu_def]
    ring
  have hBsucc : ∀ l, B (l + 1) = r * B l := by
    intro l
    rw [hB, hB, sdtG_succ, Real.mul_rpow (by norm_num) (sdtG_pos hd l).le, hr_def]
  have h3 : ∀ x : ℝ, x ^ (3:ℝ) = x ^ (3:ℕ) := fun x => by exact_mod_cast Real.rpow_natCast x 3
  have hA_top : A (L + 1) ≤ u * H ^ e := by
    have ha : 0 < sdtG d (L + 1) := sdtG_pos hd _
    have e1 : sdtG d (L + 1) ^ e * sdtG d (L + 1) ^ 3 = sdtG d (L + 1) ^ (e + 3) := by
      rw [Real.rpow_add ha, h3]
    have e2 : sdtG d (L + 1) ^ (e + 3) ≤ (2 * H) ^ (e + 3) :=
      Real.rpow_le_rpow ha.le hLH'' (by linarith)
    have e3 : (2 * H) ^ (e + 3) = u * (H ^ e * H ^ 3) := by
      rw [Real.mul_rpow (by norm_num) hH.le, hu_eq', Real.rpow_add hH, h3]
    rw [hA]
    calc sdtG d (L + 1) ^ e * sdtG d (L + 1) ^ 3 / H ^ 3
        = sdtG d (L + 1) ^ (e + 3) / H ^ 3 := by rw [e1]
      _ ≤ (2 * H) ^ (e + 3) / H ^ 3 := div_le_div_of_nonneg_right e2 (by positivity)
      _ = u * H ^ e := by rw [e3]; field_simp
  have hB_top : B (L + 1) ≤ H ^ e := by
    rw [hB]
    exact Real.rpow_le_rpow_of_nonpos hH hLH'.le he.le
  -- pointwise domination by the two pieces
  have hpt : ∀ l : ℕ, ENNReal.ofReal ((sdtG d l) ^ e * min 1 ((sdtG d l / H) ^ 3)) ≤
      (if l ≤ L then ENNReal.ofReal (A l) else 0) + (if L < l then ENNReal.ofReal (B l) else 0) := by
    intro l
    have ha : 0 < sdtG d l := sdtG_pos hd l
    have hpow : 0 ≤ (sdtG d l) ^ e := Real.rpow_nonneg ha.le _
    by_cases hl : l ≤ L
    · rw [if_pos hl, if_neg (not_lt.mpr hl), add_zero, hA]
      apply ENNReal.ofReal_le_ofReal
      calc (sdtG d l) ^ e * min 1 ((sdtG d l / H) ^ 3)
          ≤ (sdtG d l) ^ e * ((sdtG d l / H) ^ 3) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hpow
        _ = (sdtG d l) ^ e * (sdtG d l) ^ 3 / H ^ 3 := by rw [div_pow]; ring
    · rw [if_neg hl, if_pos (not_le.mp hl), zero_add, hB]
      apply ENNReal.ofReal_le_ofReal
      calc (sdtG d l) ^ e * min 1 ((sdtG d l / H) ^ 3) ≤ (sdtG d l) ^ e * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hpow
        _ = (sdtG d l) ^ e := mul_one _
  -- the piece below `L`
  have hsumA : ∑' l, (if l ≤ L then ENNReal.ofReal (A l) else 0)
      ≤ ENNReal.ofReal ((1 - u⁻¹)⁻¹ * (u * H ^ e)) := by
    have hfin : ∑' l, (if l ≤ L then ENNReal.ofReal (A l) else 0)
        = ∑ l ∈ range (L + 1), ENNReal.ofReal (A l) := by
      rw [tsum_eq_sum (s := range (L + 1))]
      · apply Finset.sum_congr rfl
        intro l hl
        rw [if_pos (by simp only [Finset.mem_range] at hl; omega)]
      · intro b hb
        rw [if_neg (by simp only [Finset.mem_range] at hb; omega)]
    have hx : ∀ l, ENNReal.ofReal (A l) ≤ ENNReal.ofReal u⁻¹ * ENNReal.ofReal (A (l + 1)) := by
      intro l
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hu0.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [hAsucc, ← mul_assoc, inv_mul_cancel₀ hu0.ne', one_mul]
    have ht : ENNReal.ofReal u⁻¹ < 1 := ENNReal.ofReal_lt_one.mpr huinv
    calc ∑' l, (if l ≤ L then ENNReal.ofReal (A l) else 0)
        = ∑ l ∈ range (L + 1), ENNReal.ofReal (A l) := hfin
      _ ≤ (1 - ENNReal.ofReal u⁻¹)⁻¹ * ENNReal.ofReal (A (L + 1)) :=
          sdt_tri_up ht (fun l => ENNReal.ofReal (A l)) hx (L + 1)
      _ ≤ (1 - ENNReal.ofReal u⁻¹)⁻¹ * ENNReal.ofReal (u * H ^ e) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hA_top) (by positivity)
      _ = ENNReal.ofReal (1 - u⁻¹)⁻¹ * ENNReal.ofReal (u * H ^ e) := by
          rw [sdt_one_sub_inv_ofReal _ (inv_nonneg.mpr hu0.le) huinv]
      _ = ENNReal.ofReal ((1 - u⁻¹)⁻¹ * (u * H ^ e)) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr h1u.le)]
  -- the piece above `L`: a tail of a downward geometric series
  have hsumB : ∑' l, (if L < l then ENNReal.ofReal (B l) else 0)
      ≤ ENNReal.ofReal ((1 - r)⁻¹ * H ^ e) := by
    have hB' : ∀ n, ENNReal.ofReal (B (n + 1)) = ENNReal.ofReal r * ENNReal.ofReal (B n) := by
      intro n
      rw [← ENNReal.ofReal_mul hr0.le, hBsucc]
    have hr' : ENNReal.ofReal r < 1 := ENNReal.ofReal_lt_one.mpr hr1
    have htail := sdt_tail_bound hr' (fun n => ENNReal.ofReal (B n)) hB' L
    calc ∑' l, (if L < l then ENNReal.ofReal (B l) else 0)
        ≤ (1 - ENNReal.ofReal r)⁻¹ * ENNReal.ofReal (B (L + 1)) := htail
      _ ≤ (1 - ENNReal.ofReal r)⁻¹ * ENNReal.ofReal (H ^ e) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hB_top) (by positivity)
      _ = ENNReal.ofReal (1 - r)⁻¹ * ENNReal.ofReal (H ^ e) := by
          rw [sdt_one_sub_inv_ofReal _ hr0.le hr1]
      _ = ENNReal.ofReal ((1 - r)⁻¹ * H ^ e) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr h1r.le)]
  calc ∑' l, ENNReal.ofReal ((sdtG d l) ^ e * min 1 ((sdtG d l / H) ^ 3))
      ≤ ∑' l, ((if l ≤ L then ENNReal.ofReal (A l) else 0)
          + (if L < l then ENNReal.ofReal (B l) else 0)) := ENNReal.tsum_le_tsum hpt
    _ = (∑' l, (if l ≤ L then ENNReal.ofReal (A l) else 0))
          + ∑' l, (if L < l then ENNReal.ofReal (B l) else 0) := ENNReal.tsum_add
    _ ≤ ENNReal.ofReal ((1 - u⁻¹)⁻¹ * (u * H ^ e)) + ENNReal.ofReal ((1 - r)⁻¹ * H ^ e) :=
        add_le_add hsumA hsumB
    _ = ENNReal.ofReal (((1 - u⁻¹)⁻¹ * u + (1 - r)⁻¹) * H ^ e) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr h1u.le) (mul_nonneg hu0.le
          (Real.rpow_nonneg hH.le _))) (mul_nonneg (inv_nonneg.mpr h1r.le)
          (Real.rpow_nonneg hH.le _))]
        congr 1
        ring

end RieszChaos.ProofsB
