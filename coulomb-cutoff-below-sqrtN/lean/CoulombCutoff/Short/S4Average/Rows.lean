module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Short.S4Average.CapsLip
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Row bounds: `eq:rows`

Realises `eq:rows` (rev4 (4.4), L548-558; node A.S4.5; R4.4.5): with `‖·‖_{row,q}` the row
`L^q(μ)` norm,
`N ‖ |P^l| + l|B^l| + |g^l| ‖_{row,1} ≲ l τ` and `N² ‖ |P^l| + l|B^l| ‖²_{row,2} ≲ l`.
Lean form: written out pointwise, `≲` being `C (log N)^κ` with `C, κ, N₀` depending only on the
data bounds; for `l ∈ {m, τ}` and `t ∈ [0,T]`.  "A row norm is taken in either variable uniformly in
the other" (rev4 L384): both the row (integrate `z'`, fixed `z`) and the column (integrate `z`,
fixed `z'`) are stated.  `g^l` is the gradient of the *centred* `P^l` (`AvgCtx.gP`).
Differs from the paper: row norms are expanded (no `‖·‖_{row,q}` for `q = 1, 2` of the kernels of
`Infra/Probability/Norms.lean`, which is for `L²` rows only).

Route: `K^τ = ∑_k S_k` (dyadic shells of `eq:caps`); per shell the uncentred parts have row/column
`L¹` norms `≲ l r_k / N` (`P`, `B`) and `≲ (l r_k + l²)/N` (`g`) (spatial integration, via
`shell_L1_PB`, `shell_L1_g`, sorry); the centring costs are pointwise `≲ l r_k / N` (`caps_bound`)
and sum to `≲ l τ / N`; the squared bound is (sup of `caps_bound`) × (`L¹` bound) per shell and
Cauchy--Schwarz over the `≲ log N` shells (`rows_core`).  Hence `κ = 2`.

Main declaration: `rows_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory


/-- Integral of a function dominated by a sum of integrable terms plus a constant (probability
measure). -/
theorem integral_le_sum_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ} {T : ℕ → α → ℝ} (S : Finset ℕ)
    (hT : ∀ k ∈ S, Integrable (T k) μ) (cst : ℝ) (hF0 : ∀ x, 0 ≤ F x)
    (hF : ∀ x, F x ≤ ∑ k ∈ S, T k x + cst) :
    ∫ x, F x ∂μ ≤ ∑ k ∈ S, ∫ x, T k x ∂μ + cst := by
  have hi : Integrable (fun x => ∑ k ∈ S, T k x + cst) μ :=
    (integrable_finsetSum S hT).add (integrable_const cst)
  calc ∫ x, F x ∂μ ≤ ∫ x, (∑ k ∈ S, T k x + cst) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hF0) hi (Filter.Eventually.of_forall hF)
    _ = _ := by
        rw [integral_add (integrable_finsetSum S hT) (integrable_const cst),
          integral_finsetSum S hT]
        simp

/-- The number of shells is `≲ log N`. -/
theorem shellCount_add_one_le {N : ℕ} (hN : 3 ≤ N) : (shellCount N : ℝ) + 1 ≤ 5 * Real.log N := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hε := shortCutoff_pos hN1
  have hτ := tauScale_pos hN1
  have hτ1 := tauScale_le_one hN1
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hε' : 1 / shortCutoff N ≤ N := by
    unfold shortCutoff
    rw [one_div, ← Real.rpow_neg hNpos.le, neg_neg]
    calc (N : ℝ) ^ (51 / 100 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
      _ = N := Real.rpow_one _
  have hratio : 2 * tauScale N / shortCutoff N ≤ 2 * N := by
    calc 2 * tauScale N / shortCutoff N = 2 * (tauScale N * (1 / shortCutoff N)) := by ring
      _ ≤ 2 * (1 * N) := by gcongr
      _ = 2 * N := by ring
  set L := Real.logb 2 (2 * tauScale N / shortCutoff N) with hL
  have hLle : L ≤ 1 + Real.log N / Real.log 2 := by
    have h1 : L ≤ Real.logb 2 (2 * N) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio
    have h2 : Real.logb 2 (2 * N) = 1 + Real.log N / Real.log 2 := by
      rw [Real.logb, Real.log_mul (by norm_num) hNpos.ne', add_div, div_self hlog2pos.ne']
    linarith
  have hdiv : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
    rw [div_le_iff₀ hlog2pos]; nlinarith
  have hcnt : (shellCount N : ℝ) ≤ max L 0 + 1 := by
    by_cases h0 : 0 ≤ L
    · have := Nat.ceil_lt_add_one h0
      have h' : (shellCount N : ℝ) < L + 1 := this
      rw [max_eq_left h0]; exact h'.le
    · have : shellCount N = 0 := by
        unfold shellCount; rw [← hL]; exact Nat.ceil_eq_zero.2 (not_le.1 h0).le
      rw [this]; have := le_max_right L 0; push_cast; linarith
  have hmax : max L 0 ≤ 1 + 2 * Real.log N := by
    refine max_le (by linarith) (by linarith)
  linarith

/-- The shell radii sum to at most `8 τ` (geometric series). -/
theorem shellScale_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (shellCount N + 1), shellScale N k ≤ 8 * tauScale N := by
  have hε := shortCutoff_pos hN
  have h4 := shellScale_le_four_tau hN (le_refl (shellCount N))
  have e : ∑ k ∈ Finset.range (shellCount N + 1), shellScale N k =
      shortCutoff N * ((2 ^ (shellCount N + 1) - 1) / (2 - 1)) := by
    rw [← geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold shellScale; ring
  rw [e]
  have : shortCutoff N * 2 ^ (shellCount N + 1) = 2 * shellScale N (shellCount N) := by
    unfold shellScale; ring
  nlinarith [mul_pos hε (show (0:ℝ) < 1 by norm_num)]

/-- Direction-agnostic core of `rows_bound`. -/
theorem rows_core {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (K : ℕ) (N l τ L C₄ C₇ C₈ : ℝ) (r : ℕ → ℝ)
    (a gu b gc : ℕ → α → ℝ) (Q G : α → ℝ)
    (hN : 0 < N) (hl : 0 < l) (hlτ : l ≤ τ) (hτ1 : τ ≤ 1) (hK : (K : ℝ) ≤ 5 * L) (hL : 1 ≤ L)
    (hr0 : ∀ k ∈ Finset.range K, 0 < r k) (hr4 : ∀ k ∈ Finset.range K, r k ≤ 4 * τ)
    (hrs : ∑ k ∈ Finset.range K, r k ≤ 8 * τ)
    (hC₄ : 0 ≤ C₄) (hC₇ : 0 ≤ C₇) (hC₈ : 0 ≤ C₈)
    (ha0 : ∀ k x, 0 ≤ a k x) (hai : ∀ k ∈ Finset.range K, Integrable (a k) μ)
    (ha7 : ∀ k ∈ Finset.range K, N * ∫ x, a k x ∂μ ≤ C₇ * (l * r k))
    (hasup : ∀ k ∈ Finset.range K, ∀ x, a k x ≤ C₄ / (N * r k))
    (hgu0 : ∀ k x, 0 ≤ gu k x) (hgui : ∀ k ∈ Finset.range K, Integrable (gu k) μ)
    (hgu8 : ∀ k ∈ Finset.range K, N * ∫ x, gu k x ∂μ ≤ C₈ * (l * r k + l ^ 2))
    (hb0 : ∀ k x, 0 ≤ b k x) (hb : ∀ k ∈ Finset.range K, ∀ x, b k x ≤ C₄ * l * r k / N)
    (hgc0 : ∀ k x, 0 ≤ gc k x) (hgc : ∀ k ∈ Finset.range K, ∀ x, gc k x ≤ C₄ * l * r k / N)
    (hQ0 : ∀ x, 0 ≤ Q x) (hQ : ∀ x, Q x ≤ ∑ k ∈ Finset.range K, (a k x + b k x))
    (hG0 : ∀ x, 0 ≤ G x) (hG : ∀ x, G x ≤ ∑ k ∈ Finset.range K, (gu k x + gc k x)) :
    N * ∫ x, (Q x + G x) ∂μ ≤ (16 * (C₄ + C₇ + C₈)) * L * (l * τ) ∧
      N ^ 2 * ∫ x, (Q x) ^ 2 ∂μ ≤ (50 * (C₄ * C₇ + 16 * C₄ ^ 2)) * L ^ 2 * l := by
  have hτ0 : 0 < τ := hl.trans_le hlτ
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  constructor
  · -- first estimate
    set cst : ℝ := ∑ k ∈ Finset.range K, 2 * C₄ * l * r k / N with hcst
    have hcst' : cst ≤ 16 * C₄ * l * τ / N := by
      rw [hcst, ← Finset.sum_div, div_le_div_iff_of_pos_right hN]
      have : ∑ k ∈ Finset.range K, 2 * C₄ * l * r k = 2 * C₄ * l * ∑ k ∈ Finset.range K, r k := by
        rw [Finset.mul_sum]
      rw [this]
      have : 0 ≤ 2 * C₄ * l := by positivity
      nlinarith
    have hF := integral_le_sum_add (μ := μ) (F := fun x => Q x + G x)
      (T := fun k x => a k x + gu k x) (Finset.range K)
      (fun k hk => (hai k hk).add (hgui k hk)) cst (fun x => add_nonneg (hQ0 x) (hG0 x))
      (fun x => by
        have h1 := hQ x
        have h2 := hG x
        have h3 : ∑ k ∈ Finset.range K, (a k x + b k x) + ∑ k ∈ Finset.range K, (gu k x + gc k x) ≤
            ∑ k ∈ Finset.range K, (a k x + gu k x) + cst := by
          rw [hcst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k hk => ?_
          have := hb k hk x
          have := hgc k hk x
          have e : 2 * C₄ * l * r k / N = C₄ * l * r k / N + C₄ * l * r k / N := by ring
          linarith
        linarith)
    have hsum : ∑ k ∈ Finset.range K, ∫ x, (a k x + gu k x) ∂μ =
        ∑ k ∈ Finset.range K, ((∫ x, a k x ∂μ) + ∫ x, gu k x ∂μ) :=
      Finset.sum_congr rfl fun k hk => integral_add (hai k hk) (hgui k hk)
    rw [hsum] at hF
    have hbound : N * ∫ x, (Q x + G x) ∂μ ≤
        ∑ k ∈ Finset.range K, (C₇ * (l * r k) + C₈ * (l * r k + l ^ 2)) + 16 * C₄ * l * τ := by
      calc N * ∫ x, (Q x + G x) ∂μ ≤
          N * (∑ k ∈ Finset.range K, ((∫ x, a k x ∂μ) + ∫ x, gu k x ∂μ) + cst) :=
            mul_le_mul_of_nonneg_left hF hN.le
        _ = ∑ k ∈ Finset.range K, (N * ∫ x, a k x ∂μ + N * ∫ x, gu k x ∂μ) + N * cst := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := by
            refine add_le_add (Finset.sum_le_sum fun k hk => add_le_add (ha7 k hk) (hgu8 k hk)) ?_
            calc N * cst ≤ N * (16 * C₄ * l * τ / N) := mul_le_mul_of_nonneg_left hcst' hN.le
              _ = 16 * C₄ * l * τ := by field_simp
    refine hbound.trans ?_
    have e1 : ∑ k ∈ Finset.range K, (C₇ * (l * r k) + C₈ * (l * r k + l ^ 2)) =
        (C₇ + C₈) * l * ∑ k ∈ Finset.range K, r k + K * (C₈ * l ^ 2) := by
      have : (K : ℝ) * (C₈ * l ^ 2) = ∑ _k ∈ Finset.range K, C₈ * l ^ 2 := by simp
      rw [Finset.mul_sum, this, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    have h1 : (C₇ + C₈) * l * ∑ k ∈ Finset.range K, r k ≤ (C₇ + C₈) * l * (8 * τ) :=
      mul_le_mul_of_nonneg_left hrs (by positivity)
    have h2 : (K : ℝ) * (C₈ * l ^ 2) ≤ 5 * L * (C₈ * (l * τ)) := by
      have : C₈ * l ^ 2 ≤ C₈ * (l * τ) := by
        apply mul_le_mul_of_nonneg_left _ hC₈; nlinarith
      calc (K : ℝ) * (C₈ * l ^ 2) ≤ (5 * L) * (C₈ * l ^ 2) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith)
    have h3 : 0 ≤ C₇ * (l * τ) := by positivity
    have h4 : 0 ≤ C₈ * (l * τ) := by positivity
    have h5 : 0 ≤ C₄ * (l * τ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hL h3, mul_le_mul_of_nonneg_left hL h4,
      mul_le_mul_of_nonneg_left hL h5]
  · have hKsq : (K : ℝ) ^ 2 ≤ 25 * L ^ 2 := by nlinarith
    have hl1 : l ≤ 1 := hlτ.trans hτ1
    set cst : ℝ := 2 * K * ∑ k ∈ Finset.range K, (C₄ * l * r k / N) ^ 2 with hcst
    have hcst' : N ^ 2 * cst ≤ 2 * K * (K * (16 * C₄ ^ 2 * l)) := by
      have hβ : ∀ k ∈ Finset.range K, N ^ 2 * (C₄ * l * r k / N) ^ 2 ≤ 16 * C₄ ^ 2 * l := by
        intro k hk
        have h0 := hr0 k hk
        have h4 := hr4 k hk
        have : N ^ 2 * (C₄ * l * r k / N) ^ 2 = (C₄ * l * r k) ^ 2 := by field_simp
        rw [this]
        have h5 : C₄ * l * r k ≤ C₄ * l * (4 * τ) := by gcongr
        have h6 : (C₄ * l * r k) ^ 2 ≤ (C₄ * l * (4 * τ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h5 2
        have h7 : (C₄ * l * (4 * τ)) ^ 2 = 16 * C₄ ^ 2 * (l * (l * τ ^ 2)) := by ring
        have h8 : l * τ ^ 2 ≤ 1 := by nlinarith
        have h9 : l * (l * τ ^ 2) ≤ l := by nlinarith
        nlinarith [sq_nonneg C₄]
      calc N ^ 2 * cst = 2 * K * ∑ k ∈ Finset.range K, N ^ 2 * (C₄ * l * r k / N) ^ 2 := by
            rw [hcst, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ 2 * K * ∑ k ∈ Finset.range K, (16 * C₄ ^ 2 * l) := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hβ) (by positivity)
        _ = _ := by simp
    have hT : ∀ k ∈ Finset.range K, Integrable (fun x => 2 * K * (a k x) ^ 2) μ := by
      intro k hk
      have hr := hr0 k hk
      refine Integrable.const_mul ?_ _
      refine Integrable.mono' ((hai k hk).const_mul (C₄ / (N * r k)))
        ((hai k hk).1.mul (hai k hk).1 |>.congr (Filter.Eventually.of_forall fun x => by simp [sq]) |>.congr (Filter.Eventually.of_forall fun x => rfl))
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := hasup k hk x
      have := ha0 k x
      nlinarith
    have hF := integral_le_sum_add (μ := μ) (F := fun x => (Q x) ^ 2)
      (T := fun k x => 2 * K * (a k x) ^ 2) (Finset.range K) hT cst (fun x => sq_nonneg _)
      (fun x => by
        have h1 : Q x ≤ ∑ k ∈ Finset.range K, (a k x + C₄ * l * r k / N) :=
          (hQ x).trans (Finset.sum_le_sum fun k hk => add_le_add le_rfl (hb k hk x))
        have h2 : (Q x) ^ 2 ≤ (∑ k ∈ Finset.range K, (a k x + C₄ * l * r k / N)) ^ 2 :=
          pow_le_pow_left₀ (hQ0 x) h1 2
        have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range K)
          (f := fun k => a k x + C₄ * l * r k / N)
        simp only [Finset.card_range] at h3
        refine h2.trans (h3.trans ?_)
        rw [hcst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        nlinarith [sq_nonneg (a k x - C₄ * l * r k / N), hK0])
    have hint : ∀ k ∈ Finset.range K, N ^ 2 * ∫ x, 2 * K * (a k x) ^ 2 ∂μ ≤ 2 * K * (C₄ * C₇ * l) := by
      intro k hk
      have hr := hr0 k hk
      have h1 : ∫ x, (a k x) ^ 2 ∂μ ≤ C₄ / (N * r k) * ∫ x, a k x ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
          ((hai k hk).const_mul _) (Filter.Eventually.of_forall fun x => ?_)
        have := hasup k hk x
        have := ha0 k x
        nlinarith
      rw [integral_const_mul]
      calc N ^ 2 * (2 * K * ∫ x, (a k x) ^ 2 ∂μ) ≤
          N ^ 2 * (2 * K * (C₄ / (N * r k) * ∫ x, a k x ∂μ)) := by gcongr
        _ = 2 * K * (C₄ / r k * (N * ∫ x, a k x ∂μ)) := by field_simp
        _ ≤ 2 * K * (C₄ / r k * (C₇ * (l * r k))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha7 k hk) (by positivity)) (by positivity)
        _ = _ := by field_simp
    calc N ^ 2 * ∫ x, (Q x) ^ 2 ∂μ ≤
        N ^ 2 * (∑ k ∈ Finset.range K, ∫ x, 2 * K * (a k x) ^ 2 ∂μ + cst) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = ∑ k ∈ Finset.range K, N ^ 2 * ∫ x, 2 * K * (a k x) ^ 2 ∂μ + N ^ 2 * cst := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range K, (2 * K * (C₄ * C₇ * l)) + 2 * K * (K * (16 * C₄ ^ 2 * l)) :=
          add_le_add (Finset.sum_le_sum hint) hcst'
      _ = 2 * K ^ 2 * l * (C₄ * C₇ + 16 * C₄ ^ 2) := by simp; ring
      _ ≤ 2 * (25 * L ^ 2) * l * (C₄ * C₇ + 16 * C₄ ^ 2) := by gcongr
      _ = _ := by ring

/-- Centring cost of shell `k` for `P`, `B`: `|P - P_unc| + l |B - B_unc|`. -/
noncomputable def rowB (c : AvgCtx) (N k : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
    l * |c.primBQ (c.shellKernel N k) N l t z z' - c.primBUncQ (c.shellKernel N k) N l t z z'|

/-- Linearity of the primitives in the kernel and the shell decomposition `K^τ = ∑_k S_k`
(`shellKernel_sum`): `|P^l| + l|B^l| ≤ ∑_k (rowA + rowB)` and `‖g^l‖ ≤ ∑_k (rowG + CG l r_k/N)`.
(i) `P^l = ∑_k P^l_{S_k}` (`AvgCtx.primPB_eq_sum`, linearity of `UQ` through `UQ_add`, sorry in
`Defs`), triangle inequality and `unc_le_rowA`; (ii) the function `v ↦ P^l(z.1, v, z')` is
`∑_k (rowG_k + CG l r_k/N)`-Lipschitz near `z.2` (sum of the explicit Lipschitz bounds
`caps_g_lip_explicit` and `caps_centre_grad_lip`; `K_ε` has a kink, so the shell primitives need not
be differentiable and `gradient` is not additive: no derivative is used), then
`norm_gradient_le_of_lip`. -/
theorem shell_decomp :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ CA CG : ℝ, 0 ≤ CG ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z z' : Phase,
      |c.primP N l t z z'| + l * |c.primB N l t z z'| ≤
        ∑ k ∈ Finset.range (shellCount N + 1), (rowA c Ψ CA N k l t z z' + rowB c N k l t z z') ∧
      ‖c.gP N l t z z'‖ ≤
        ∑ k ∈ Finset.range (shellCount N + 1),
          (rowG c Ψ N k l t z z' + CG * l * shellScale N k / N) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨CG, hCG0, N₁, hCG⟩ := caps_centre_grad_lip χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨CA, N₃, hCA⟩ := caps_P χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₂, hlip⟩ := caps_g_lip_explicit χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨CA, CG, hCG0, max (max (max N₁ N₂) N₃) 1, ?_⟩
  intro N hN c hc t ht l hl z z'
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hN3' : N₃ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hl1 : l ≤ 1 := by
    rcases hl with rfl | rfl
    · exact (mScale_le_tauScale hN1).trans (tauScale_le_one hN1)
    · exact tauScale_le_one hN1
  have hsum := AvgCtx.primPB_eq_sum hχ hω hc hN1 ht hl0 hl1
  constructor
  · rw [(hsum z z').1, (hsum z z').2]
    have h1 : |∑ k ∈ Finset.range (shellCount N + 1), c.primPQ (c.shellKernel N k) N l t z z'| ≤
        ∑ k ∈ Finset.range (shellCount N + 1),
          (|c.primPUncQ (c.shellKernel N k) N l t z z'| +
            |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
        have := abs_add_le (c.primPUncQ (c.shellKernel N k) N l t z z')
          (c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z')
        simpa using this)
    have h2 : |∑ k ∈ Finset.range (shellCount N + 1), c.primBQ (c.shellKernel N k) N l t z z'| ≤
        ∑ k ∈ Finset.range (shellCount N + 1),
          (|c.primBUncQ (c.shellKernel N k) N l t z z'| +
            |c.primBQ (c.shellKernel N k) N l t z z' - c.primBUncQ (c.shellKernel N k) N l t z z'|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
        have := abs_add_le (c.primBUncQ (c.shellKernel N k) N l t z z')
          (c.primBQ (c.shellKernel N k) N l t z z' - c.primBUncQ (c.shellKernel N k) N l t z z')
        simpa using this)
    have h3 : ∑ k ∈ Finset.range (shellCount N + 1), (rowA c Ψ CA N k l t z z' + rowB c N k l t z z') ≥
        ∑ k ∈ Finset.range (shellCount N + 1),
          ((|c.primPUncQ (c.shellKernel N k) N l t z z'| +
            l * |c.primBUncQ (c.shellKernel N k) N l t z z'|) +
          (|c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
            l * |c.primBQ (c.shellKernel N k) N l t z z' -
              c.primBUncQ (c.shellKernel N k) N l t z z'|)) :=
      Finset.sum_le_sum fun k hk => add_le_add
        (unc_le_rowA hχ hω hc hN1 ht hl0 hl1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) z z'
          (hCA N hN3' c hc t ht l hl k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) z z'))
        (le_refl _)
    refine le_trans ?_ h3
    have e : ∑ k ∈ Finset.range (shellCount N + 1),
          ((|c.primPUncQ (c.shellKernel N k) N l t z z'| +
            l * |c.primBUncQ (c.shellKernel N k) N l t z z'|) +
          (|c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
            l * |c.primBQ (c.shellKernel N k) N l t z z' -
              c.primBUncQ (c.shellKernel N k) N l t z z'|)) =
        (∑ k ∈ Finset.range (shellCount N + 1),
          (|c.primPUncQ (c.shellKernel N k) N l t z z'| +
            |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'|)) +
        l * ∑ k ∈ Finset.range (shellCount N + 1),
          (|c.primBUncQ (c.shellKernel N k) N l t z z'| +
            |c.primBQ (c.shellKernel N k) N l t z z' - c.primBUncQ (c.shellKernel N k) N l t z z'|) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 hl0.le
    linarith
  · have hLip : ∀ k ∈ Finset.range (shellCount N + 1), ∀ᶠ v in nhds z.2,
        ‖c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
            c.primPUncQ (c.shellKernel N k) N l t (z.1, z.2) z'‖ ≤
          rowG c Ψ N k l t z z' * ‖v - z.2‖ := by
      intro k hk
      have := hlip N hN2' c hc t ht l hl k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) z z'
      filter_upwards [this] with v hv
      unfold rowG
      rw [hc.1]
      exact hv
    have hev := (Filter.eventually_all_finset (Finset.range (shellCount N + 1))).2 hLip
    have hL : 0 ≤ ∑ k ∈ Finset.range (shellCount N + 1),
        (rowG c Ψ N k l t z z' + CG * l * shellScale N k / N) := by
      refine Finset.sum_nonneg fun k hk => add_nonneg ?_ ?_
      · unfold rowG visitTime
        have := (lipConst_spec hχ).1
        have := shellScale_pos hN1 k
        rw [hc.1]
        positivity
      · have := shellScale_pos hN1 k
        positivity
    unfold AvgCtx.gP gradV
    refine norm_gradient_le_of_lip hL ?_
    filter_upwards [hev] with v hv
    rw [Prod.mk.eta, (hsum (z.1, v) z').1, (hsum z z').1, ← Finset.sum_sub_distrib]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := hv k hk
    have h2 := hCG N hN1' c hc t ht l hl k hk' z z' v
    have e : c.primPQ (c.shellKernel N k) N l t (z.1, v) z' - c.primPQ (c.shellKernel N k) N l t z z' =
        (c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N l t z z') +
        ((c.primPQ (c.shellKernel N k) N l t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z') -
        (c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z')) := by
      ring
    rw [e]
    rw [Prod.mk.eta] at h1
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add h1 h2

/-- Spatial integration of the uncentred `P`, `B` of one shell: `N ∫ (|P_unc| + l|B_unc|) dμ_t
≲ l r_k`, rows and columns, with integrability.  Hint: `|h^{S_k}_{t+s}(z_s, z'_s)| ≤ 2|Ψ| ‖S_k(x_s
- x'_s)‖ ≤ 8|Ψ| r⁻² 1_{|x_s - x'_s| ≤ 2r}`; Tonelli in `s`; for each `s` the map `z' ↦ z'_s` pushes
`μ_t` to `μ_{t+s}` (`Infra/VP/Transport`), whose spatial density is `≤ C₀` (`VPBounds`), so the
`z'`-mass of the ball is `≲ r³`; total `l · r⁻² r³ = l r`.  Columns: same with `z ↔ z'`. -/
theorem shell_L1_PB :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ CA : ℝ,
    ∃ C₇ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N →
      (∀ z, Integrable (fun z' => rowA c Ψ CA N k l t z z') (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z', rowA c Ψ CA N k l t z z' ∂(vlasovMeasure c.f t) ≤ C₇ * (l * shellScale N k)) ∧
      (∀ z', Integrable (fun z => rowA c Ψ CA N k l t z z') (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z, rowA c Ψ CA N k l t z z' ∂(vlasovMeasure c.f t) ≤ C₇ * (l * shellScale N k)) := by
  sorry

/-- Spatial integration of the uncentred gradient of one shell: `N ∫ ‖∇_v P_unc‖ dμ_t ≲ l r_k + l²`,
rows and columns, with integrability.  Hint: `caps_g_lip` gives `‖∇_v P_unc‖ ≤ N⁻¹ (8|Ψ| r⁻² +
2 L_Q l W r⁻³) V` with `V = |{s ∈ (0,l] : |R_s| ≤ 3r}|` (in the proof of `caps_g_lip`, not in its
statement: re-derive with this explicit `V`); `∫ V dμ(z') = ∫_0^l μ_t{z' : |x_s - x'_s| ≤ 3r} ds
≲ l r³` as in `shell_L1_PB`; total `N⁻¹ (l r + l²)`. -/
theorem shell_L1_g :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₈ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N →
      (∀ z, Integrable (fun z' => rowG c Ψ N k l t z z') (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z', rowG c Ψ N k l t z z' ∂(vlasovMeasure c.f t) ≤
          C₈ * (l * shellScale N k + l ^ 2)) ∧
      (∀ z', Integrable (fun z => rowG c Ψ N k l t z z') (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z, rowG c Ψ N k l t z z' ∂(vlasovMeasure c.f t) ≤
          C₈ * (l * shellScale N k + l ^ 2)) := by
  sorry

/-- **`eq:rows`** (A.S4.5; R4.4.5). -/
theorem rows_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₅ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
      (∀ z, (N : ℝ) * ∫ z', (|c.primP N l t z z'| + l * |c.primB N l t z z'| +
          ‖c.gP N l t z z'‖) ∂(vlasovMeasure c.f t) ≤ C₅ * Real.log N ^ κ * (l * tauScale N)) ∧
      (∀ z', (N : ℝ) * ∫ z, (|c.primP N l t z z'| + l * |c.primB N l t z z'| +
          ‖c.gP N l t z z'‖) ∂(vlasovMeasure c.f t) ≤ C₅ * Real.log N ^ κ * (l * tauScale N)) ∧
      (∀ z, (N : ℝ) ^ 2 * ∫ z', (|c.primP N l t z z'| + l * |c.primB N l t z z'|) ^ 2
          ∂(vlasovMeasure c.f t) ≤ C₅ * Real.log N ^ κ * l) ∧
      (∀ z', (N : ℝ) ^ 2 * ∫ z, (|c.primP N l t z z'| + l * |c.primB N l t z z'|) ^ 2
          ∂(vlasovMeasure c.f t) ≤ C₅ * Real.log N ^ κ * l) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₄, N₄, h4⟩ := caps_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨CA, CG, hCG0, N₅, h5⟩ := shell_decomp χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₇, N₇, h7⟩ := shell_L1_PB χ hχ ω hω T hT c' hc' C Ψ CA
  obtain ⟨C₈, N₈, h8⟩ := shell_L1_g χ hχ ω hω T hT c' hc' C Ψ
  set M₄ := |C₄| + CG + |CA| with hM₄
  have hC₄M : |C₄| ≤ M₄ := by rw [hM₄]; linarith [abs_nonneg CA]
  have hCAM : |CA| ≤ M₄ := by rw [hM₄]; linarith [abs_nonneg C₄]
  have hCGM : CG ≤ M₄ := by rw [hM₄]; linarith [abs_nonneg C₄, abs_nonneg CA]
  set M₇ := |C₇| with hM₇
  set M₈ := |C₈| with hM₈
  refine ⟨max (16 * (M₄ + M₇ + M₈)) (50 * (M₄ * M₇ + 16 * M₄ ^ 2)), 2,
    max 3 (max N₄ (max N₅ (max N₇ N₈))), ?_⟩
  intro N hN c hc t ht l hl
  simp only [max_le_iff] at hN
  obtain ⟨hN3, hN4, hN5, hN7, hN8⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure c.f t) :=
    vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hlτ : l ≤ tauScale N := by
    rcases hl with rfl | rfl
    · exact mScale_le_tauScale hN1
    · exact le_rfl
  have hτ1 := tauScale_le_one hN1
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hK : ((shellCount N + 1 : ℕ) : ℝ) ≤ 5 * Real.log N := by
    have := shellCount_add_one_le hN3
    push_cast; exact this
  have hrs := shellScale_sum_le hN1
  have hpt := h5 N hN5 c hc t ht l hl
  have hcaps := h4 N hN4 c hc t ht l hl
  have hP7 := h7 N hN7 c hc t ht l hl
  have hG8 := h8 N hN8 c hc t ht l hl
  have hC₅ : 16 * (M₄ + M₇ + M₈) * Real.log N ≤
      max (16 * (M₄ + M₇ + M₈)) (50 * (M₄ * M₇ + 16 * M₄ ^ 2)) * Real.log N ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have := le_max_left (16 * (M₄ + M₇ + M₈)) (50 * (M₄ * M₇ + 16 * M₄ ^ 2))
    have h0 : 0 ≤ 16 * (M₄ + M₇ + M₈) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this (show (0:ℝ) ≤ Real.log N by linarith),
      mul_le_mul_of_nonneg_left hlog1 (show 0 ≤ max (16 * (M₄ + M₇ + M₈))
        (50 * (M₄ * M₇ + 16 * M₄ ^ 2)) * Real.log N by
          have := le_max_left (16 * (M₄ + M₇ + M₈)) (50 * (M₄ * M₇ + 16 * M₄ ^ 2))
          positivity)]
  have hC₅' : 50 * (M₄ * M₇ + 16 * M₄ ^ 2) * Real.log N ^ 2 ≤
      max (16 * (M₄ + M₇ + M₈)) (50 * (M₄ * M₇ + 16 * M₄ ^ 2)) * Real.log N ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- generic row/column step
  have gen : ∀ pr : Phase → Phase × Phase,
      (∀ k ∈ Finset.range (shellCount N + 1),
        Integrable (fun x => rowA c Ψ CA N k l t (pr x).1 (pr x).2) (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ x, rowA c Ψ CA N k l t (pr x).1 (pr x).2 ∂(vlasovMeasure c.f t) ≤
          M₇ * (l * shellScale N k)) →
      (∀ k ∈ Finset.range (shellCount N + 1),
        Integrable (fun x => rowG c Ψ N k l t (pr x).1 (pr x).2) (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ x, rowG c Ψ N k l t (pr x).1 (pr x).2 ∂(vlasovMeasure c.f t) ≤
          M₈ * (l * shellScale N k + l ^ 2)) →
      (N : ℝ) * ∫ x, ((|c.primP N l t (pr x).1 (pr x).2| + l * |c.primB N l t (pr x).1 (pr x).2|) +
          ‖c.gP N l t (pr x).1 (pr x).2‖) ∂(vlasovMeasure c.f t) ≤
        max (16 * (M₄ + M₇ + M₈)) (50 * (M₄ * M₇ + 16 * M₄ ^ 2)) * Real.log N ^ (2 : ℝ) *
          (l * tauScale N) ∧
      (N : ℝ) ^ 2 * ∫ x, (|c.primP N l t (pr x).1 (pr x).2| +
          l * |c.primB N l t (pr x).1 (pr x).2|) ^ 2 ∂(vlasovMeasure c.f t) ≤
        max (16 * (M₄ + M₇ + M₈)) (50 * (M₄ * M₇ + 16 * M₄ ^ 2)) * Real.log N ^ (2 : ℝ) * l := by
    intro pr hA hG
    have core := rows_core (vlasovMeasure c.f t) (shellCount N + 1) N l (tauScale N) (Real.log N)
      M₄ M₇ M₈ (fun k => shellScale N k)
      (fun k x => rowA c Ψ CA N k l t (pr x).1 (pr x).2) (fun k x => rowG c Ψ N k l t (pr x).1 (pr x).2)
      (fun k x => rowB c N k l t (pr x).1 (pr x).2) (fun k x => CG * l * shellScale N k / N)
      (fun x => |c.primP N l t (pr x).1 (pr x).2| + l * |c.primB N l t (pr x).1 (pr x).2|)
      (fun x => ‖c.gP N l t (pr x).1 (pr x).2‖)
      hNpos hl0 hlτ hτ1 hK hlog1
      (fun k _ => shellScale_pos hN1 k)
      (fun k hk => shellScale_le_four_tau hN1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
      hrs (by positivity) (abs_nonneg _) (abs_nonneg _)
      (fun k x => rowA_nonneg c Ψ CA hN1 k l t _ _)
      (fun k hk => (hA k hk).1) (fun k hk => (hA k hk).2)
      (fun k hk x => by
        have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hr := shellScale_pos hN1 k
        have hu := one_le_angleBr ((pr x).1.2 - (pr x).2.2)
        refine (min_le_right _ _).trans ?_
        have hNr : 0 < (N : ℝ) * shellScale N k := by positivity
        calc |CA| / (N * shellScale N k * angleBr ((pr x).1.2 - (pr x).2.2))
            ≤ |CA| / (N * shellScale N k) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hNr (by nlinarith)
          _ ≤ M₄ / (N * shellScale N k) := div_le_div_of_nonneg_right hCAM hNr.le)
      (fun k x => rowG_nonneg c Ψ hN1 k l hl0.le t _ _) (fun k hk => (hG k hk).1) (fun k hk => (hG k hk).2)
      (fun k x => by unfold rowB; positivity)
      (fun k hk x => by
        have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        refine (hcaps k hk' (pr x).1 (pr x).2).2.2.2.1.trans ?_
        have : 0 ≤ l * shellScale N k / N := by have := shellScale_pos hN1 k; positivity
        calc C₄ * l * shellScale N k / N = C₄ * (l * shellScale N k / N) := by ring
          _ ≤ M₄ * (l * shellScale N k / N) :=
              mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC₄M) this
          _ = _ := by ring)
      (fun k x => by have := shellScale_pos hN1 k; have := hCG0; positivity)
      (fun k hk x => by
        have : 0 ≤ l * shellScale N k / N := by have := shellScale_pos hN1 k; positivity
        show CG * l * shellScale N k / N ≤ M₄ * l * shellScale N k / N
        have : CG * l * shellScale N k / N = CG * (l * shellScale N k / N) := by ring
        have h2 : M₄ * l * shellScale N k / N = M₄ * (l * shellScale N k / N) := by ring
        rw [this, h2]
        exact mul_le_mul_of_nonneg_right hCGM (by assumption))
      (fun x => by positivity)
      (fun x => (hpt (pr x).1 (pr x).2).1)
      (fun x => norm_nonneg _)
      (fun x => (hpt (pr x).1 (pr x).2).2)
    refine ⟨core.1.trans ?_, core.2.trans ?_⟩
    · have := mul_le_mul_of_nonneg_right hC₅ (show 0 ≤ l * tauScale N from mul_nonneg hl0.le (tauScale_pos hN1).le)
      exact this
    · exact mul_le_mul_of_nonneg_right hC₅' hl0.le
  have hlin : ∀ (C : ℝ) (k : ℕ), C * (l * shellScale N k) ≤ |C| * (l * shellScale N k) := by
    intro C k
    exact mul_le_mul_of_nonneg_right (le_abs_self C)
      (by have := shellScale_pos hN1 k; positivity)
  have hlin' : ∀ (C : ℝ) (k : ℕ), C * (l * shellScale N k + l ^ 2) ≤
      |C| * (l * shellScale N k + l ^ 2) := by
    intro C k
    exact mul_le_mul_of_nonneg_right (le_abs_self C)
      (by have := shellScale_pos hN1 k; positivity)
  refine ⟨fun z => (gen (fun w => (z, w)) (fun k hk => ?_) (fun k hk => ?_)).1,
    fun z' => (gen (fun w => (w, z')) (fun k hk => ?_) (fun k hk => ?_)).1,
    fun z => (gen (fun w => (z, w)) (fun k hk => ?_) (fun k hk => ?_)).2,
    fun z' => (gen (fun w => (w, z')) (fun k hk => ?_) (fun k hk => ?_)).2⟩
  · have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨((hP7 k hk').1 z).1, ((hP7 k hk').1 z).2.trans (hlin _ _)⟩
  · have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨((hG8 k hk').1 z).1, ((hG8 k hk').1 z).2.trans (hlin' _ _)⟩
  · have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨((hP7 k hk').2 z').1, ((hP7 k hk').2 z').2.trans (hlin _ _)⟩
  · have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨((hG8 k hk').2 z').1, ((hG8 k hk').2 z').2.trans (hlin' _ _)⟩
  · have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨((hP7 k hk').1 z).1, ((hP7 k hk').1 z).2.trans (hlin _ _)⟩
  · have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨((hG8 k hk').1 z).1, ((hG8 k hk').1 z).2.trans (hlin' _ _)⟩
  · have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨((hP7 k hk').2 z').1, ((hP7 k hk').2 z').2.trans (hlin _ _)⟩
  · have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨((hG8 k hk').2 z').1, ((hG8 k hk').2 z').2.trans (hlin' _ _)⟩

end CoulombCutoff
