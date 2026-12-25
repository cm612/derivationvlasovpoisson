module

public import ChaosF.Section4.Proofs.PrcInnerA
public import ChaosF.Section4.Proofs.PrcInnerB

/-! # Part F, Section 4: dyadic cells of the prices, basic lemmas (`S:prices`)

The definitions `PrcPairAt`, `PrcTripleAt`, `PrcCellScales`, `PrcAdm` used by `PrcCell`, and the
elementary facts on the cell grid: the indices of the cells lie in `range (prcGrid N)`, and two values in
one cell differ by a factor `2`.  The removal lemma `prc_cell_removal` is the abstract counting step. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF
open Finset

/-- The pair covering at one step, for given constants (the body of `PrcPairCover`). -/
def PrcPairAt {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (C : ℝ) (m : ℕ) : Prop :=
  ∀ r u : ℝ, E.ε N ≤ r → r ≤ 1 / 2 → r / I.h ≤ u → u ≤ 2 * logScale N ^ 2 →
    ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) + likelihoodScale N) ∧
      ∀ i j : Fin N, i ≠ j → ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 →
        I.pr E back (Z i) (Z j) ≤ r → I.pu E back (Z i) (Z j) ≤ u → i ∈ O ∨ j ∈ O

/-- The triple covering at one step, for given constants (the body of `PrcTripleCover`). -/
def PrcTripleAt {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (C : ℝ) (m : ℕ) : Prop :=
  ∀ r u r' u' : ℝ, E.ε N ≤ r → r ≤ 1 / 2 → r / I.h ≤ u → u ≤ 2 * logScale N ^ 2 →
    E.ε N ≤ r' → r' ≤ 1 / 2 → r' / I.h ≤ u' → u' ≤ 2 * logScale N ^ 2 →
    ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m *
        ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) + likelihoodScale N) ∧
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 →
        ‖(Z k).2‖ ≤ logScale N ^ 2 →
        I.pr E back (Z i) (Z j) ≤ r → I.pu E back (Z i) (Z j) ≤ u →
        I.pr E back (Z i) (Z k) ≤ r' → I.pu E back (Z i) (Z k) ≤ u' → i ∈ O ∨ j ∈ O ∨ k ∈ O

/-- The elementary facts on the scales of a step used by the cells. -/
structure PrcCellScales {N : ℕ} (E : Env) (I : Step N) : Prop where
  two_le : 2 ≤ N
  h_pos : 0 < I.h
  h_small : 2 * logScale N ^ 2 * I.h ≤ 1 / 2
  eps_lower : (N : ℝ)⁻¹ ≤ E.ε N
  order : I.a ≤ I.b

/-- The values `(r,u)` which a pair of slow labels at distance `≤ d` can take. -/
def PrcAdm {N : ℕ} (E : Env) (I : Step N) (d r u : ℝ) : Prop :=
  E.ε N ≤ r ∧ r ≤ d ∧ r / I.h ≤ u ∧ u ≤ 2 * logScale N ^ 2

/-- `pr ≥ ε` when the step is nondegenerate (copied from `PrcInner`). -/
lemma prc_cell_pr_ge_eps {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) (hab : I.a ≤ I.b) :
    E.ε N ≤ I.pr E back z z' := by
  unfold Step.pr
  apply le_csInf (Set.Nonempty.image _ (Set.nonempty_Icc.2 hab))
  rintro _ ⟨u, _, rfl⟩
  exact le_max_left _ _

/-- `pr/h ≤ pu` and `pr ≤ h pu`. -/
lemma prc_cell_pr_le_pu {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) (hh : 0 < I.h) :
    I.pr E back z z' ≤ I.h * I.pu E back z z' := by
  have h1 : I.pr E back z z' / I.h ≤ I.pu E back z z' := by
    unfold Step.pu; exact le_max_right _ _
  have h2 := (div_le_iff₀ hh).1 h1
  linarith

/-- `pu ≤ 2L²` for slow labels with `pr ≤ h`. -/
lemma prc_cell_pu_le {N : ℕ} (E : Env) (I : Step N) (back : Bool) (z z' : Phase) (hL : 1 ≤ logScale N)
    (hh : 0 < I.h) (hpr : I.pr E back z z' ≤ I.h) (hz : ‖z.2‖ ≤ logScale N ^ 2)
    (hz' : ‖z'.2‖ ≤ logScale N ^ 2) : I.pu E back z z' ≤ 2 * logScale N ^ 2 := by
  have hL2 : 1 ≤ logScale N ^ 2 := by nlinarith
  unfold Step.pu
  apply max_le
  · calc ‖z.2 - z'.2‖ ≤ ‖z.2‖ + ‖z'.2‖ := norm_sub_le _ _
      _ ≤ 2 * logScale N ^ 2 := by linarith
  · have : I.pr E back z z' / I.h ≤ 1 := (div_le_one hh).2 hpr
    linarith

/-- Two values of `x ≥ b` in one cell differ by a factor at most `2`. -/
lemma prc_cell_bounds {b x y : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y)
    (h : prcIdx b x = prcIdx b y) : x ≤ 2 * y ∧ y ≤ 2 * x := by
  obtain ⟨hx1, hx2⟩ := prc_idx_spec hb hx
  obtain ⟨hy1, hy2⟩ := prc_idx_spec hb hy
  rw [← h] at hy1 hy2
  constructor <;> linarith

/-- The grid size `n = ⌈2L⌉₊ + 1`. -/
noncomputable def prcGrid (N : ℕ) : ℕ := ⌈2 * logScale N⌉₊ + 1

lemma prc_grid_pow {N : ℕ} (hN : 2 ≤ N) : 2 * (N : ℝ) ≤ 2 ^ prcGrid N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < 2 * N := by linarith
  have hL : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hl2 := Real.log_two_gt_d9
  have h1 : 2 * (N : ℝ) ≤ (2 : ℝ) ^ (2 * logScale N) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * (N : ℝ) = Real.exp (Real.log (2 * N)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (Real.log 2 * (2 * logScale N)) := by
        apply Real.exp_le_exp.2
        unfold logScale RepulsiveChaos.logScale
        nlinarith
  have h2 : 2 * logScale N ≤ (prcGrid N : ℝ) := by
    unfold prcGrid
    push_cast
    linarith [Nat.le_ceil (2 * logScale N)]
  have h3 : (2 : ℝ) ^ (2 * logScale N) ≤ (2 : ℝ) ^ (prcGrid N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  rw [Real.rpow_natCast] at h3
  linarith

lemma prc_grid_le {N : ℕ} (hL : 1 ≤ logScale N) : (prcGrid N : ℝ) ≤ 4 * logScale N := by
  unfold prcGrid
  have h0 : 0 ≤ 2 * logScale N := by linarith
  have := Nat.ceil_lt_add_one h0
  push_cast
  linarith

/-- The indices of the cells of pairs with `ε ≤ pr ≤ h`, `pr/h ≤ pu ≤ 2L²` lie below the grid size. -/
lemma prc_cell_idx {N : ℕ} {E : Env} {I : Step N} (hs : PrcCellScales E I) {pr pu : ℝ}
    (hpr : E.ε N ≤ pr) (hpr' : pr ≤ I.h) (hu : pr / I.h ≤ pu) (hu' : pu ≤ 2 * logScale N ^ 2) :
    prcIdx (E.ε N) pr < prcGrid N ∧ prcIdx (E.ε N / I.h) pu < prcGrid N := by
  have hN := hs.two_le
  have hL := prc_logScale_ge_one hN
  have hpow := prc_grid_pow hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hε : (N : ℝ)⁻¹ ≤ E.ε N := hs.eps_lower
  have hεpos : 0 < E.ε N := lt_of_lt_of_le (inv_pos.2 hNpos) hε
  have hh := hs.h_pos
  have hsm := hs.h_small
  have hL2 : 1 ≤ logScale N ^ 2 := by nlinarith
  have hh1 : I.h ≤ 1 / 2 := by nlinarith
  have hNinv : (N : ℝ)⁻¹ * (2 * N) = 2 := by field_simp
  constructor
  · apply prc_idx_lt hεpos hpr (M := 1) (by linarith)
    have : (N : ℝ)⁻¹ * (2 * N) ≤ (N : ℝ)⁻¹ * 2 ^ prcGrid N :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : (N : ℝ)⁻¹ * 2 ^ prcGrid N ≤ E.ε N * 2 ^ prcGrid N :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    linarith
  · have hle : E.ε N / I.h ≤ pu := by
      have : E.ε N / I.h ≤ pr / I.h := by gcongr
      linarith
    apply prc_idx_lt (div_pos hεpos hh) hle (M := 2 * logScale N ^ 2) hu'
    have key1 : (N : ℝ)⁻¹ / I.h * (2 * N) ≤ (N : ℝ)⁻¹ / I.h * 2 ^ prcGrid N :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have key2 : (N : ℝ)⁻¹ / I.h * 2 ^ prcGrid N ≤ E.ε N / I.h * 2 ^ prcGrid N := by
      have : (N : ℝ)⁻¹ / I.h ≤ E.ε N / I.h := by gcongr
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have key3 : (N : ℝ)⁻¹ / I.h * (2 * N) = 2 / I.h := by field_simp
    have key4 : 2 * (2 * logScale N ^ 2) ≤ 2 / I.h := by
      rw [le_div_iff₀ hh]
      nlinarith
    linarith

/-- The cells `(a,b)` with `a, b < n`, for `n = prcGrid N`, form a finite set of size `n²`. -/
lemma prc_grid_card (N : ℕ) : ((range (prcGrid N)) ×ˢ (range (prcGrid N))).card = prcGrid N * prcGrid N := by
  rw [card_product, card_range]

/-- The representative `(r₀,u₀)` of a cell determines `U = min(2u₀)(2L²)` and `R = min(2r₀)(hU)`, which are
admissible for `PrcPairAt`. -/
lemma prc_cell_RU {N : ℕ} {E : Env} {I : Step N} (hs : PrcCellScales E I) {r₀ u₀ U R : ℝ}
    (hr₀ : E.ε N ≤ r₀) (hr₀h : r₀ ≤ I.h) (hu₀ : r₀ / I.h ≤ u₀)
    (hU : U = min (2 * u₀) (2 * logScale N ^ 2)) (hR : R = min (2 * r₀) (I.h * U)) :
    E.ε N ≤ R ∧ R ≤ 1 / 2 ∧ R / I.h ≤ U ∧ U ≤ 2 * logScale N ^ 2 := by
  have hL := prc_logScale_ge_one hs.two_le
  have hh := hs.h_pos
  have hsm := hs.h_small
  have hεpos : 0 < E.ε N := lt_of_lt_of_le (inv_pos.2 (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hs.two_le
    linarith)) hs.eps_lower
  have hr0' : r₀ ≤ u₀ * I.h := (div_le_iff₀ hh).1 hu₀
  have hU2 : U ≤ 2 * logScale N ^ 2 := by rw [hU]; exact min_le_right _ _
  have hRU : R ≤ I.h * U := by rw [hR]; exact min_le_right _ _
  have hR2 : R ≤ 2 * r₀ := by rw [hR]; exact min_le_left _ _
  have hRhalf : R ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hU2 hh.le]
  refine ⟨?_, hRhalf, ?_, hU2⟩
  · rw [hR]
    apply le_min
    · linarith
    · rw [hU, mul_min_of_nonneg _ _ hh.le]
      apply le_min
      · nlinarith
      · have hL2 : 1 ≤ logScale N ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hL2 hh.le]
  · rw [div_le_iff₀ hh]
    linarith [mul_comm I.h U]

/-- **The abstract removal step.**  Each bad tuple is covered by one set of a cell, and the cells of
bad tuples lie in `𝒞`; the union of the covering sets (one per cell) covers all bad good tuples. -/
theorem prc_cell_removal {α κ ι : Type*} [DecidableEq ι] (Bad Good : α → Prop) (cell : α → κ)
    (Meets : α → Finset ι → Prop) (𝒞 : Finset κ) (B : ℝ) (hB : 0 ≤ B)
    (hmono : ∀ (t : α) (O D : Finset ι), O ⊆ D → Meets t O → Meets t D)
    (hcell : ∀ t, Bad t → cell t ∈ 𝒞)
    (hO : ∀ t, Bad t → ∃ O : Finset ι, (O.card : ℝ) ≤ B ∧ ∀ t', cell t' = cell t → Good t' → Meets t' O) :
    ∃ D : Finset ι, (D.card : ℝ) ≤ (𝒞.card : ℝ) * B ∧ ∀ t, Good t → Bad t → Meets t D := by
  classical
  let F : κ → Finset ι := fun c =>
    if h : ∃ t, Bad t ∧ cell t = c then (hO (Classical.choose h) (Classical.choose_spec h).1).choose else ∅
  have hF : ∀ c, ((F c).card : ℝ) ≤ B := by
    intro c
    by_cases h : ∃ t, Bad t ∧ cell t = c
    · simp only [F, dif_pos h]
      exact (Classical.choose_spec (hO (Classical.choose h) (Classical.choose_spec h).1)).1
    · simp only [F, dif_neg h, Finset.card_empty, Nat.cast_zero]
      exact hB
  have hFcov : ∀ t, Bad t → ∀ t', cell t' = cell t → Good t' → Meets t' (F (cell t)) := by
    intro t ht t' ht' hG
    have h : ∃ s, Bad s ∧ cell s = cell t := ⟨t, ht, rfl⟩
    have hF' : F (cell t) = (hO (Classical.choose h) (Classical.choose_spec h).1).choose := by
      simp only [F, dif_pos h]
    rw [hF']
    have hs := (Classical.choose_spec (hO (Classical.choose h) (Classical.choose_spec h).1)).2
    apply hs t' _ hG
    rw [ht', (Classical.choose_spec h).2]
  refine ⟨𝒞.biUnion F, ?_, ?_⟩
  · calc ((𝒞.biUnion F).card : ℝ) ≤ ((∑ a ∈ 𝒞, (F a).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ a ∈ 𝒞, ((F a).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _a ∈ 𝒞, B := sum_le_sum fun a _ => hF a
      _ = (𝒞.card : ℝ) * B := by simp [sum_const, nsmul_eq_mul]
  · intro t hG ht
    have hc := hcell t ht
    exact hmono t _ _ (subset_biUnion_of_mem F hc) (hFcov t ht t rfl hG)

end ChaosF.Proofs
