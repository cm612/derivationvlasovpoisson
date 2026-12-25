module

public import ChaosF.Section3.Proofs.LnSC

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {ι : Type*} [DecidableEq ι]

lemma la_T_inner_nonneg {ε : ℝ} (hε : 0 < ε) (x : Pos) : 0 ≤ inner ℝ (la_T ε x) x := by
  rw [la_T_inner_self]
  have := la_g_ge_one hε (norm_nonneg x)
  positivity

lemma la_T_zero' (ε : ℝ) : la_T ε (0 : Pos) = 0 := by
  unfold la_T
  simp

lemma la_T_neg' (ε : ℝ) (x : Pos) : la_T ε (-x) = -la_T ε x := by
  unfold la_T
  rw [norm_neg, smul_neg]

lemma la_p_nonneg_all {ζ : ℝ → ℝ} {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (P S R : Pos) :
    0 ≤ la_p ζ q ε P S R := by
  by_cases hPS : P = S
  · subst hPS
    simp [la_p]
  have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq (P - S)
  have hn : 0 ≤ ‖P - S‖ := norm_nonneg _
  by_cases hPR : P = R
  · subst hPR
    unfold la_p
    rw [sub_self, la_T_zero', show S - P = -(P - S) by abel, la_T_neg', zero_sub, neg_neg]
    apply mul_nonneg hF
    apply div_nonneg _ hn
    exact la_T_inner_nonneg hε _
  by_cases hSR : S = R
  · subst hSR
    unfold la_p
    rw [sub_self, la_T_zero']
    apply mul_nonneg hF
    apply div_nonneg _ hn
    have := la_T_inner_nonneg hε (P - S)
    simpa using this
  exact la_p_nonneg hq hε hPS hPR hSR

lemma relSize_comm (H : ℝ) (z z' : Phase) : relSize H z z' = relSize H z' z := by
  unfold relSize
  rw [norm_sub_rev z.2 z'.2, norm_sub_rev z.1 z'.1]

lemma exp4_le : Real.exp 4 ≤ 60 := by
  have h1 : Real.exp 1 ≤ 2.72 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  have := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
  norm_num at this ⊢
  linarith

/-- Weighted count: `Σ_p N_p Z_p ≤ n₁ Σ Z + |A| Σ_{p∉W} Z`. -/
lemma wsplit {ι : Type*} [DecidableEq ι] (A W : Finset ι) (n₁ : ℕ) (N : ι → ℕ) (Z : ι → ℝ)
    (hN : ∀ p ∈ A, N p ≤ A.card) (hW : ∀ p ∈ A, p ∈ W → N p ≤ n₁) (hZ : ∀ p ∈ A, 0 ≤ Z p) :
    ∑ p ∈ A, (N p : ℝ) * Z p
      ≤ (n₁ : ℝ) * ∑ p ∈ A, Z p + (A.card : ℝ) * ∑ p ∈ A, (if p ∉ W then Z p else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hn1 : 0 ≤ (n₁ : ℝ) * Z p := mul_nonneg (Nat.cast_nonneg _) (hZ p hp)
  by_cases hpW : p ∈ W
  · rw [if_neg (fun h => h hpW), mul_zero, add_zero]
    have h1 : (N p : ℝ) ≤ n₁ := by exact_mod_cast hW p hp hpW
    exact mul_le_mul_of_nonneg_right h1 (hZ p hp)
  · rw [if_pos hpW]
    have h1 : (N p : ℝ) ≤ A.card := by exact_mod_cast hN p hp
    have h2 : (N p : ℝ) * Z p ≤ (A.card : ℝ) * Z p := mul_le_mul_of_nonneg_right h1 (hZ p hp)
    linarith

/-- The first w-part: `Σ_{i,l,j} [I3 ∧ u_il ≤ V] c_j c_l w_ij²/(ε+r_ij) ≤ e⁴ (n₁K + |A| T)`. -/
lemma W1_bd {H V a t ε : ℝ} (hH : 0 < H) (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) (hε : 0 < ε)
    (c : Phase) (z : ι → Phase) (A W : Finset ι) (n₁ : ℕ)
    (hW : ∀ i ∈ A, i ∈ W → (A.filter (fun l => relSize H (z i) (z l) ≤ V)).card ≤ n₁) :
    ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l)
          * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0)
      ≤ Real.exp 4 * ((n₁ : ℝ) * la_KS H V a c t ε z A
          + (A.card : ℝ) * la_TS H V a c t ε z W A) := by
  have hX : ∀ i j, 0 ≤ ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖) := fun i j =>
    div_nonneg (by positivity) (by positivity)
  let Y : ι → ι → ℝ := fun i j => if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0
  have hYij : ∀ i j, Y i j = if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0 := fun i j => rfl
  have hY : ∀ i j, 0 ≤ Y i j := by
    intro i j
    rw [hYij]
    split_ifs
    · exact mul_nonneg (mul_nonneg (la_cw_nonneg H V a c t _) (la_cw_nonneg H V a c t _)) (hX i j)
    · exact le_refl _
  have hZ : ∀ i ∈ A, 0 ≤ ∑ j ∈ A, Y i j := fun i _ => Finset.sum_nonneg (fun j _ => hY i j)
  have step : ∀ i ∈ A, ∀ j ∈ A, ∑ l ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l)
          * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0)
      ≤ Real.exp 4 * (((A.filter (fun l => relSize H (z i) (z l) ≤ V)).card : ℝ) * Y i j) := by
    intro i _ j _
    by_cases hij : i ≠ j
    · have hp : ∀ l ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
          then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0)
          ≤ (if relSize H (z i) (z l) ≤ V then Real.exp 4 * Y i j else 0) := by
        intro l _
        by_cases hu : relSize H (z i) (z l) ≤ V
        · rw [if_pos hu]
          by_cases h3 : (i ≠ j ∧ i ≠ l ∧ j ≠ l)
          · rw [if_pos ⟨h3, hu⟩, hYij, if_pos hij]
            have hr := la_cw_ratio (c := c) (t := t) (a := a) hH hV hκ hu
            have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
              (la_cw_nonneg H V a c t (z j))) (hX i j)
            nlinarith [k1]
          · rw [if_neg (fun h => h3 h.1)]
            exact mul_nonneg (Real.exp_pos 4).le (hY i j)
        · rw [if_neg (fun h => hu h.2), if_neg hu]
      have hR : ∑ l ∈ A, (if relSize H (z i) (z l) ≤ V then Real.exp 4 * Y i j else 0)
          = Real.exp 4 * (((A.filter (fun l => relSize H (z i) (z l) ≤ V)).card : ℝ) * Y i j) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      exact (Finset.sum_le_sum hp).trans (le_of_eq hR)
    · have h0 : ∀ l, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
          then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0) = 0 :=
        fun l => if_neg (fun h => hij h.1.1)
      have hy : Y i j = 0 := by rw [hYij, if_neg hij]
      simp [h0, hy]
  have hsplit := wsplit A W n₁ (fun p => (A.filter (fun l => relSize H (z p) (z l) ≤ V)).card)
    (fun p => ∑ j ∈ A, Y p j) (fun p _ => Finset.card_filter_le _ _)
    (fun p hp hpW => hW p hp hpW) hZ
  have hKeq : la_KS H V a c t ε z A = ∑ i ∈ A, ∑ j ∈ A, Y i j := rfl
  have hTSeq : la_TS H V a c t ε z W A = ∑ i ∈ A, (if i ∉ W then ∑ j ∈ A, Y i j else 0) := rfl
  rw [hKeq, hTSeq]
  calc _ = ∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l)
          * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ ≤ ∑ i ∈ A, ∑ j ∈ A, Real.exp 4 * (((A.filter (fun l => relSize H (z i) (z l) ≤ V)).card : ℝ)
          * Y i j) :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => step i hi j hj))
    _ = Real.exp 4 * ∑ i ∈ A, ((A.filter (fun l => relSize H (z i) (z l) ≤ V)).card : ℝ)
          * ∑ j ∈ A, Y i j := by
        simp only [← Finset.mul_sum]
    _ ≤ Real.exp 4 * ((n₁ : ℝ) * ∑ i ∈ A, ∑ j ∈ A, Y i j
          + (A.card : ℝ) * ∑ i ∈ A, (if i ∉ W then ∑ j ∈ A, Y i j else 0)) :=
        mul_le_mul_of_nonneg_left hsplit (Real.exp_pos 4).le

/-- The second w-part: `Σ_{i,l,j} [I3 ∧ u_il ≤ V] c_j c_l w_lj²/(ε+r_lj) ≤ n₁K + |A| T`. -/
lemma W2_bd {H V a t ε : ℝ} (hH : 0 < H) (hV : 0 < V) (hε : 0 < ε)
    (c : Phase) (z : ι → Phase) (A W : Finset ι) (n₁ : ℕ)
    (hW : ∀ i ∈ A, i ∈ W → (A.filter (fun l => relSize H (z i) (z l) ≤ V)).card ≤ n₁) :
    ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l)
          * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0)
      ≤ (n₁ : ℝ) * la_KS H V a c t ε z A + (A.card : ℝ) * la_TS H V a c t ε z W A := by
  have hX : ∀ i j, 0 ≤ ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖) := fun i j =>
    div_nonneg (by positivity) (by positivity)
  let Y : ι → ι → ℝ := fun i j => if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0
  have hYij : ∀ i j, Y i j = if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0 := fun i j => rfl
  have hY : ∀ i j, 0 ≤ Y i j := by
    intro i j
    rw [hYij]
    split_ifs
    · exact mul_nonneg (mul_nonneg (la_cw_nonneg H V a c t _) (la_cw_nonneg H V a c t _)) (hX i j)
    · exact le_refl _
  have hZ : ∀ i ∈ A, 0 ≤ ∑ j ∈ A, Y i j := fun i _ => Finset.sum_nonneg (fun j _ => hY i j)
  have step2 : ∀ l ∈ A, ∀ j ∈ A, ∑ i ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l)
          * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0)
      ≤ (if l ≠ j then ((A.filter (fun i => relSize H (z l) (z i) ≤ V)).card : ℝ)
          * (la_cw H V a c t (z l) * la_cw H V a c t (z j)
            * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖))) else 0) := by
    intro l _ j _
    by_cases hlj : l ≠ j
    · have hp : ∀ i ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
          then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0)
          ≤ (if relSize H (z l) (z i) ≤ V then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0) := by
        intro i _
        by_cases hu : relSize H (z l) (z i) ≤ V
        · rw [if_pos hu]
          split_ifs
          · exact le_refl _
          · exact mul_nonneg (mul_nonneg (la_cw_nonneg H V a c t _) (la_cw_nonneg H V a c t _))
              (hX l j)
        · rw [if_neg hu]
          split_ifs with h1
          · exact absurd ((relSize_comm H (z l) (z i)).trans_le h1.2) hu
          · exact le_refl _
      have hR : ∑ i ∈ A, (if relSize H (z l) (z i) ≤ V then la_cw H V a c t (z j)
            * la_cw H V a c t (z l) * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0)
          = ((A.filter (fun i => relSize H (z l) (z i) ≤ V)).card : ℝ)
            * (la_cw H V a c t (z l) * la_cw H V a c t (z j)
              * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖))) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [if_pos hlj]
      exact (Finset.sum_le_sum hp).trans (le_of_eq hR)
    · rw [if_neg hlj]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      intro h
      exact h.1.2.2 (not_not.mp hlj).symm
  have reo : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l)
          * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0)
      = ∑ l ∈ A, ∑ j ∈ A, ∑ i ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l)
          * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_comm)
  have hsplit := wsplit A W n₁ (fun p => (A.filter (fun l => relSize H (z p) (z l) ≤ V)).card)
    (fun p => ∑ j ∈ A, Y p j) (fun p _ => Finset.card_filter_le _ _)
    (fun p hp hpW => hW p hp hpW) hZ
  have hKeq : la_KS H V a c t ε z A = ∑ i ∈ A, ∑ j ∈ A, Y i j := rfl
  have hTSeq : la_TS H V a c t ε z W A = ∑ i ∈ A, (if i ∉ W then ∑ j ∈ A, Y i j else 0) := rfl
  rw [reo]
  rw [hKeq, hTSeq]
  calc _ ≤ ∑ l ∈ A, ∑ j ∈ A, (if l ≠ j then ((A.filter (fun i => relSize H (z l) (z i) ≤ V)).card : ℝ)
          * (la_cw H V a c t (z l) * la_cw H V a c t (z j)
            * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖))) else 0) :=
        Finset.sum_le_sum (fun l hl => Finset.sum_le_sum (fun j hj => step2 l hl j hj))
    _ = ∑ l ∈ A, ((A.filter (fun i => relSize H (z l) (z i) ≤ V)).card : ℝ) * ∑ j ∈ A, Y l j := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hYij]
        split_ifs <;> ring
    _ ≤ _ := hsplit

lemma la_KS_nonneg {H V a t ε : ℝ} (hε : 0 < ε) (c : Phase) (z : ι → Phase) (A : Finset ι) :
    0 ≤ la_KS H V a c t ε z A := by
  unfold la_KS
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  split_ifs
  · exact mul_nonneg (mul_nonneg (la_cw_nonneg H V a c t _) (la_cw_nonneg H V a c t _))
      (div_nonneg (by positivity) (add_nonneg hε.le (norm_nonneg _)))
  · exact le_refl _

lemma la_TS_nonneg {H V a t ε : ℝ} (hε : 0 < ε) (c : Phase) (z : ι → Phase) (W A : Finset ι) :
    0 ≤ la_TS H V a c t ε z W A := by
  have hterm : ∀ i j, 0 ≤ (if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0) := by
    intro i j
    split_ifs
    · exact mul_nonneg (mul_nonneg (la_cw_nonneg H V a c t _) (la_cw_nonneg H V a c t _))
        (div_nonneg (by positivity) (add_nonneg hε.le (norm_nonneg _)))
    · exact le_refl _
  unfold la_TS
  refine Finset.sum_nonneg (fun i _ => ?_)
  by_cases hiW : i ∉ W
  · rw [if_pos hiW]
    exact Finset.sum_nonneg (fun j _ => hterm i j)
  · rw [if_neg hiW]

lemma la_PrS_nonneg {ζ : ℝ → ℝ} {q ε H V a t : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (c : Phase)
    (z : ι → Phase) (A : Finset ι) : 0 ≤ la_PrS ζ q ε H V a c t z A := by
  unfold la_PrS
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => Finset.sum_nonneg
    (fun j _ => ?_)))
  split_ifs
  · exact mul_nonneg (mul_nonneg (la_cw_nonneg H V a c t _) (la_cw_nonneg H V a c t _))
      (la_p_nonneg_all hq hε _ _ _)
  · exact le_refl _

/-- The pointwise mixed bound, from `la_mix_w`. -/
lemma mix_pt {ζ : ℝ → ℝ} {q ε H V a t Λ : ℝ} (hζ : Cutoff ζ) (hq : 0 ≤ q) (hε : 0 < ε)
    (hΛ : 1 ≤ Λ) (hV : 0 < V) (c : Phase) (z : ι → Phase) (i l j : ι)
    (hpos : i ≠ j ∧ i ≠ l ∧ j ≠ l → (z i).1 ≠ (z l).1 ∧ (z l).1 ≠ (z j).1 ∧ (z i).1 ≠ (z j).1
      ∧ la_g ε ‖(z i).1 - (z l).1‖ ≤ Λ ∧ la_g ε ‖(z i).1 - (z j).1‖ ≤ Λ
      ∧ la_g ε ‖(z l).1 - (z j).1‖ ≤ Λ) :
    (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V then la_cw H V a c t (z j)
        * la_cw H V a c t (z l) * (la_F ζ q ε ((z i).1 - (z l).1)
          * ‖la_T ε ((z i).1 - (z j).1) - la_T ε ((z l).1 - (z j).1)‖
          * (‖(z i).2 - (z j).2‖ + ‖(z l).2 - (z j).2‖)) * (2 / V) else 0)
      ≤ 4 / 1000 * (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
          then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (la_p ζ q ε (z i).1 (z l).1 (z j).1 + la_p ζ q ε (z l).1 (z j).1 (z i).1
              + la_p ζ q ε (z i).1 (z j).1 (z l).1) else 0)
        + 2 * (2304000 * Λ ^ 2 * (q / ε) / V ^ 2) * (if (i ≠ j ∧ i ≠ l ∧ j ≠ l)
          ∧ relSize H (z i) (z l) ≤ V then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0)
        + 2 * (2304000 * Λ ^ 2 * (q / ε) / V ^ 2) * (if (i ≠ j ∧ i ≠ l ∧ j ≠ l)
          ∧ relSize H (z i) (z l) ≤ V then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0) := by
  by_cases h : (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
  · obtain ⟨hil, hlj, hij, g1, g2, g3⟩ := hpos h.1
    simp only [if_pos h]
    have hm := la_mix_w hζ hq hε hΛ hV hil hlj hij g1 g2 g3 (norm_nonneg ((z i).2 - (z j).2))
      (norm_nonneg ((z l).2 - (z j).2)) (la_cw_nonneg H V a c t (z j))
      (la_cw_nonneg H V a c t (z l))
    linarith [hm]
  · simp [h]

/-- The mixed sum of `d5`: `≤ ¼ Pr + ¼ K + 10⁹ Λ²(q/ε)V⁻² |A| T`. -/
lemma d5_mix {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε H V a t Λ : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hH : 0 < H) (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) (hΛ : 1 ≤ Λ) (c : Phase)
    (z : ι → Phase) (A W : Finset ι) {n₁ : ℕ}
    (hinj : ∀ i ∈ A, ∀ j ∈ A, (z i).1 = (z j).1 → i = j)
    (hg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(z i).1 - (z j).1‖ ≤ Λ)
    (hW : ∀ i ∈ A, i ∈ W → (A.filter (fun l => relSize H (z i) (z l) ≤ V)).card ≤ n₁)
    (hn : 10 ^ 9 * Λ ^ 2 * (q / ε) / V ^ 2 * (n₁ : ℝ) ≤ 1 / 4) :
    ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l) * (la_F ζ q ε ((z i).1 - (z l).1)
          * ‖la_T ε ((z i).1 - (z j).1) - la_T ε ((z l).1 - (z j).1)‖
          * (‖(z i).2 - (z j).2‖ + ‖(z l).2 - (z j).2‖)) * (2 / V) else 0)
      ≤ 1 / 4 * la_PrS ζ q ε H V a c t z A + 1 / 4 * la_KS H V a c t ε z A
        + 10 ^ 9 * Λ ^ 2 * (q / ε) / V ^ 2 * (A.card : ℝ) * la_TS H V a c t ε z W A := by
  have hq0 : 0 ≤ q := hq.le
  obtain ⟨P1, hP1⟩ : ∃ P1 : ℝ, P1 = Λ ^ 2 * (q / ε) / V ^ 2 := ⟨_, rfl⟩
  have hP1nn : 0 ≤ P1 := by
    rw [hP1]; exact div_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hq0 hε.le)) (sq_nonneg _)
  have eE : 2 * (2304000 * Λ ^ 2 * (q / ε) / V ^ 2) = 4608000 * P1 := by rw [hP1]; ring
  have eT : 10 ^ 9 * Λ ^ 2 * (q / ε) / V ^ 2 = 10 ^ 9 * P1 := by rw [hP1]; ring
  rw [eT] at hn ⊢
  have hE2 : 0 ≤ 4608000 * P1 := by positivity
  -- pointwise split
  have hmix : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l) * (la_F ζ q ε ((z i).1 - (z l).1)
          * ‖la_T ε ((z i).1 - (z j).1) - la_T ε ((z l).1 - (z j).1)‖
          * (‖(z i).2 - (z j).2‖ + ‖(z l).2 - (z j).2‖)) * (2 / V) else 0)
      ≤ 4 / 1000 * ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
          then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (la_p ζ q ε (z i).1 (z l).1 (z j).1 + la_p ζ q ε (z l).1 (z j).1 (z i).1
              + la_p ζ q ε (z i).1 (z j).1 (z l).1) else 0)
        + 4608000 * P1 * ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l)
          ∧ relSize H (z i) (z l) ≤ V then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0)
        + 4608000 * P1 * ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l)
          ∧ relSize H (z i) (z l) ≤ V then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0) := by
    calc _ ≤ ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (4 / 1000 * (if (i ≠ j ∧ i ≠ l ∧ j ≠ l)
          ∧ relSize H (z i) (z l) ≤ V then la_cw H V a c t (z j) * la_cw H V a c t (z l)
            * (la_p ζ q ε (z i).1 (z l).1 (z j).1 + la_p ζ q ε (z l).1 (z j).1 (z i).1
              + la_p ζ q ε (z i).1 (z j).1 (z l).1) else 0)
          + 4608000 * P1 * (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
            then la_cw H V a c t (z j) * la_cw H V a c t (z l)
              * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0)
          + 4608000 * P1 * (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
            then la_cw H V a c t (z j) * la_cw H V a c t (z l)
              * (‖(z l).2 - (z j).2‖ ^ 2 / (ε + ‖(z l).1 - (z j).1‖)) else 0)) :=
          Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun l hl => Finset.sum_le_sum
            (fun j hj => by
              have hp := mix_pt (H := H) (a := a) (t := t) hζ hq0 hε hΛ hV c z i l j (fun hI => by
                refine ⟨fun e => hI.2.1 (hinj i hi l hl e), fun e => hI.2.2 (hinj l hl j hj e).symm,
                  fun e => hI.1 (hinj i hi j hj e), hg i hi l hl hI.2.1, hg i hi j hj hI.1,
                  hg l hl j hj (Ne.symm hI.2.2)⟩)
              rw [eE] at hp
              linarith [hp])))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hA1 : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ relSize H (z i) (z l) ≤ V
        then la_cw H V a c t (z j) * la_cw H V a c t (z l)
          * (la_p ζ q ε (z i).1 (z l).1 (z j).1 + la_p ζ q ε (z l).1 (z j).1 (z i).1
            + la_p ζ q ε (z i).1 (z j).1 (z l).1) else 0)
      ≤ (2 + Real.exp 4) * la_PrS ζ q ε H V a c t z A :=
    sb_theta A (fun x => la_cw H V a c t (z x)) (fun x y w => la_p ζ q ε (z x).1 (z y).1 (z w).1)
      (fun x y => relSize H (z x) (z y)) V (Real.exp 4) (fun x => la_cw_nonneg H V a c t (z x))
      (fun x y w => la_p_symm ζ q ε (z x).1 (z y).1 (z w).1)
      (fun x y w => la_p_nonneg_all hq0 hε _ _ _)
      (fun x y hu => la_cw_ratio hH hV hκ hu) (Real.exp_pos 4).le
  have hA2 := W1_bd (H := H) (V := V) (a := a) (t := t) (ε := ε) (c := c) (z := z) (A := A) (W := W) (n₁ := n₁) hH hV hκ hε hW
  have hA3 := W2_bd (H := H) (V := V) (a := a) (t := t) (ε := ε) (c := c) (z := z) (A := A) (W := W) (n₁ := n₁) hH hV hε hW
  have hK0 := la_KS_nonneg (H := H) (V := V) (a := a) (t := t) (ε := ε) hε c z A
  have hT0 := la_TS_nonneg (H := H) (V := V) (a := a) (t := t) (ε := ε) hε c z W A
  have hPr0 := la_PrS_nonneg (ζ := ζ) (H := H) (V := V) (a := a) (t := t) (ε := ε) hq0 hε c z A
  have hATS : 0 ≤ (A.card : ℝ) * la_TS H V a c t ε z W A := mul_nonneg (Nat.cast_nonneg _) hT0
  have hX1 : P1 * (n₁ : ℝ) ≤ 1 / (4 * 10 ^ 9) := by linarith [hn]
  have hX0 : 0 ≤ P1 * (n₁ : ℝ) := mul_nonneg hP1nn (Nat.cast_nonneg _)
  have h61 : Real.exp 4 + 1 ≤ 61 := by linarith [exp4_le]
  have hq1 : 4608000 * P1 * (Real.exp 4 + 1) * ((n₁ : ℝ) * la_KS H V a c t ε z A)
      ≤ 1 / 4 * la_KS H V a c t ε z A := by
    have hm : (Real.exp 4 + 1) * (P1 * (n₁ : ℝ)) ≤ 61 * (1 / (4 * 10 ^ 9)) :=
      mul_le_mul h61 hX1 hX0 (by norm_num)
    have e : 4608000 * P1 * (Real.exp 4 + 1) * ((n₁ : ℝ) * la_KS H V a c t ε z A)
        = 4608000 * ((Real.exp 4 + 1) * (P1 * (n₁ : ℝ))) * la_KS H V a c t ε z A := by ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
      (by norm_num : (0 : ℝ) ≤ 4608000)) hK0
    linarith [h2]
  have hq2 : 4608000 * P1 * (Real.exp 4 + 1) * ((A.card : ℝ) * la_TS H V a c t ε z W A)
      ≤ 10 ^ 9 * P1 * (A.card : ℝ) * la_TS H V a c t ε z W A := by
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h61 hP1nn) hATS
    have h4 := mul_nonneg hP1nn hATS
    linarith [h3, h4]
  have hA1' := mul_le_mul_of_nonneg_left hA1 (by norm_num : (0 : ℝ) ≤ 4 / 1000)
  have hA2' := mul_le_mul_of_nonneg_left hA2 hE2
  have hA3' := mul_le_mul_of_nonneg_left hA3 hE2
  have h62 : 2 + Real.exp 4 ≤ 62 := by linarith [exp4_le]
  have hPr1 := mul_le_mul_of_nonneg_right h62 hPr0
  linarith [hmix, hA1', hA2', hA3', hq1, hq2, hPr1]

end ChaosF.Proofs
