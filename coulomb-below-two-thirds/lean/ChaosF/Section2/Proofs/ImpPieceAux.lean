module

public import ChaosF.Section2.Proofs.ImpUnif
public import ChaosF.Section2.Proofs.ImpFar
public import ChaosF.Section2.Proofs.ImpRow
public import ChaosF.Section2.Proofs.ImpBias
public import ChaosF.Section2.Proofs.ExtFinal

/-! # Part F, Section 2: auxiliary lemmas for the interval piece (file ImpPieceAux)

Helper prefix `iv_`.  For one interval `c < e` (inside `[0,T]`, length at most `h`), one set `Sf` of sources, the two row
families (the outer rows `outRow` with the cuts `d` and `r`, and the terminal rows `outRowTerminal` with the cuts `d` and `r`)
satisfy the bounds `iv_piece` on the intersection of four events, each of failure at most `8 exp(-A p)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The cut radius `r = scD N * p^(1/3)`. -/
noncomputable def iv_r (N : ℕ) : ℝ := ChaosF.scD N * likelihoodScale N ^ (1 / 3 : ℝ)

/-- The terminal threshold `ℓ = L² h`. -/
noncomputable def iv_ell (N : ℕ) (δh : ℝ) : ℝ := logScale N ^ 2 * (N : ℝ) ^ (-δh)

lemma iv_mem {T pad x : ℝ} (hpad : 0 < pad) (hx : x ∈ Icc (0 : ℝ) T) : x ∈ paddedWindow T pad :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma iv_charge (N : ℕ) : charge N = (N : ℝ)⁻¹ := rfl

lemma iv_r_cube {N : ℕ} (hN : 1 ≤ N) : iv_r N ^ 3 = likelihoodScale N * charge N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : (0 : ℝ) < likelihoodScale N := Real.rpow_pos_of_pos hN0 _
  have h1 : (ChaosF.scD N) ^ 3 = charge N := by
    unfold ChaosF.scD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
      show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rfl
  have h2 : (likelihoodScale N ^ (1 / 3 : ℝ)) ^ 3 = likelihoodScale N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le,
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  unfold iv_r
  rw [mul_pow, h1, h2, mul_comm]

/-- `N d² h ≤ 1` in the exponents `d = N^(-δd)`, `h = N^(-δh)` with `1 ≤ δh + 2 δd`. -/
lemma iv_Ndh {δd δh : ℝ} {N : ℕ} (hN : 1 ≤ N) (h : 1 ≤ δh + 2 * δd) :
    (N : ℝ) * ((N : ℝ) ^ (-δd)) ^ 2 * (N : ℝ) ^ (-δh) ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have e1 : ((N : ℝ) ^ (-δd)) ^ 2 = (N : ℝ) ^ (-(2 * δd)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have e : (N : ℝ) * ((N : ℝ) ^ (-δd)) ^ 2 * (N : ℝ) ^ (-δh) = (N : ℝ) ^ ((1 : ℝ) + (-(2 * δd) + -δh)) := by
    rw [e1, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
    ring
  rw [e]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN)
  linarith

/-- Logarithmic bounds: `1/2 ≤ L` and `(1 + |log d|)³ ≤ 27 L³` for `d = N^(-δd)`, `0 ≤ δd ≤ 1`. -/
lemma iv_logs {N : ℕ} (hN : 2 ≤ N) {δd : ℝ} (h0 : 0 ≤ δd) (h1 : δd ≤ 1) :
    1 / 2 ≤ logScale N ∧ (1 + |Real.log ((N : ℝ) ^ (-δd))|) ^ 3 ≤ 27 * logScale N ^ 3 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hL : logScale N = Real.log 2 + Real.log N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) (by linarith)]
  have hlogd : Real.log ((N : ℝ) ^ (-δd)) = -δd * Real.log N := by
    rw [Real.log_rpow (by linarith)]
  have habs : |Real.log ((N : ℝ) ^ (-δd))| = δd * Real.log N := by
    rw [hlogd, abs_of_nonpos (by nlinarith)]
    ring
  rw [habs]
  have hLge : Real.log N ≤ logScale N := by rw [hL]; linarith
  have hL0 : 1 / 2 ≤ logScale N := by rw [hL]; linarith
  refine ⟨hL0, ?_⟩
  have hA : 0 ≤ 1 + δd * Real.log N := by nlinarith
  have hB : 1 + δd * Real.log N ≤ 3 * logScale N := by nlinarith
  calc (1 + δd * Real.log N) ^ 3 ≤ (3 * logScale N) ^ 3 := pow_le_pow_left₀ hA hB 3
    _ = 27 * logScale N ^ 3 := by ring

/-- The bias of one source multiplied by the cardinality of `S.erase i`. -/
lemma iv_card_bound {N : ℕ} (S : Finset (Fin N)) (i : Fin N) (D : Pos) :
    ‖(S.erase i).card • D‖ ≤ (N : ℝ) * ‖D‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := Finset.card_le_univ (S.erase i)
  have h' : (S.erase i).card ≤ N := by simpa using h
  exact_mod_cast h'


/-- The second family's restriction set is symmetric. -/
lemma iv_sym_ir {φ : ℝ → ℝ → Phase → Phase} (a b ℓ : ℝ) :
    ∀ p : Phase × Phase, p ∈ ir_Sℓ (φ := φ) a b ℓ ↔ p.swap ∈ ir_Sℓ (φ := φ) a b ℓ := by
  intro p
  simp only [ir_Sℓ, Set.mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]
  rw [norm_sub_rev]

/-- Four events of failure `8x` each give `32x`. -/
lemma iv_union4 {X : Type*} [MeasurableSpace X] (μ : Measure X) (A B C D : Set X) :
    μ (A ∩ B ∩ C ∩ D)ᶜ ≤ μ Aᶜ + μ Bᶜ + μ Cᶜ + μ Dᶜ := by
  have hsub : (A ∩ B ∩ C ∩ D)ᶜ ⊆ ((Aᶜ ∪ Bᶜ) ∪ Cᶜ) ∪ Dᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_inter_iff, mem_union, not_and_or] at hx ⊢
    tauto
  calc μ (A ∩ B ∩ C ∩ D)ᶜ ≤ μ (((Aᶜ ∪ Bᶜ) ∪ Cᶜ) ∪ Dᶜ) := measure_mono hsub
    _ ≤ μ ((Aᶜ ∪ Bᶜ) ∪ Cᶜ) + μ Dᶜ := measure_union_le _ _
    _ ≤ (μ (Aᶜ ∪ Bᶜ) + μ Cᶜ) + μ Dᶜ := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ((μ Aᶜ + μ Bᶜ) + μ Cᶜ) + μ Dᶜ := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl

lemma iv_ofReal4 {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (8 * x) + ENNReal.ofReal (8 * x) + ENNReal.ofReal (8 * x) + ENNReal.ofReal (8 * x) =
      ENNReal.ofReal (32 * x) := by
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

/-- `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²`. -/
lemma iv_sq_add (x y : Pos) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- The norm of a sum with one term bounded by `b`, the other by `c`, and the square of the sum. -/
lemma iv_sq_sum {N : ℕ} (x y : Fin N → Pos) (s : ℝ) (hs : ∑ i, ‖x i‖ ^ 2 ≤ s) :
    ∑ i, ‖x i + y i‖ ^ 2 ≤ 2 * s + 2 * ∑ i, ‖y i‖ ^ 2 := by
  calc ∑ i, ‖x i + y i‖ ^ 2 ≤ ∑ i, (2 * ‖x i‖ ^ 2 + 2 * ‖y i‖ ^ 2) :=
        Finset.sum_le_sum (fun i _ => iv_sq_add (x i) (y i))
    _ = 2 * ∑ i, ‖x i‖ ^ 2 + 2 * ∑ i, ‖y i‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * s + 2 * ∑ i, ‖y i‖ ^ 2 := by linarith

/-- The bias `D_i` of the first family (the difference of the conditional mean and the actual drift). -/
noncomputable def iv_bias (χ ζ : ℝ → ℝ) (ε d : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ)
    (N : ℕ) (z : Phase) : Pos :=
  (∫ w, im_UI χ ζ ε d (charge N) φ a c e z w ∂(RepulsiveChaos.markLaw f a)) -
    ∫ u in c..e, ((N : ℝ) - 1)⁻¹ • E f u (φ u a z).1

/-- Rearranging a far-cut bound: `x w r ≤ Λ r w` when `x ≤ Λ`. -/
lemma iv_cut (x Λ w r : ℝ) (hx : x ≤ Λ) (hr : 0 ≤ r) (hw : 0 ≤ w) : x * w * r ≤ Λ * r * w := by
  calc x * w * r ≤ Λ * w * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hw) hr
    _ = Λ * r * w := by ring

/-- A pointwise equality transfers a bound on the sum of squares. -/
lemma iv_sumsq_congr {N : ℕ} {Y I : Fin N → Pos} {w : ℝ} (h : ∀ i, Y i = I i)
    (hI : ∑ i, ‖I i‖ ^ 2 ≤ w) : ∑ i, ‖Y i‖ ^ 2 ≤ w := by
  calc ∑ i, ‖Y i‖ ^ 2 = ∑ i, ‖I i‖ ^ 2 := Finset.sum_congr rfl (fun i _ => by rw [h i])
    _ ≤ w := hI

/-- Squares of a sum `Y i = I i + E i` with `‖E i‖² ≤ w`. -/
lemma iv_sq_total {N : ℕ} (Y I E : Fin N → Pos) (w : ℝ) (hY : ∀ i, Y i = I i + E i)
    (hE : ∀ i, ‖E i‖ ^ 2 ≤ w) :
    ∑ i, ‖Y i‖ ^ 2 ≤ 2 * ∑ i, ‖I i‖ ^ 2 + 2 * (N : ℝ) * w := by
  calc ∑ i, ‖Y i‖ ^ 2 ≤ ∑ i, (2 * ‖I i‖ ^ 2 + 2 * w) := Finset.sum_le_sum (fun i _ => by
        rw [hY i]; linarith [iv_sq_add (I i) (E i), hE i])
    _ = 2 * ∑ i, ‖I i‖ ^ 2 + 2 * (N : ℝ) * w := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The bias part of one row: `‖card • D‖ ≤ N B` when `‖D‖ ≤ B`. -/
lemma iv_bias_part {N : ℕ} (S : Finset (Fin N)) (i : Fin N) (D : Pos) (B : ℝ) (hB : ‖D‖ ≤ B) :
    ‖(S.erase i).card • D‖ ≤ (N : ℝ) * B :=
  (iv_card_bound S i D).trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))

end ChaosF.Proofs
