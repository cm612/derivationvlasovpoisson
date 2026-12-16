module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Short.S4Average.CapsLip
public import CoulombCutoff.Short.S4Average.Hdef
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

/-- Uncentred part of `P^l_k + l B^l_k` (shell `k`): `|P_unc| + l |B_unc|`. -/
noncomputable def rowA (c : AvgCtx) (N k : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  |c.primPUncQ (c.shellKernel N k) N l t z z'| + l * |c.primBUncQ (c.shellKernel N k) N l t z z'|

/-- Centring cost of shell `k` for the gradient: the explicit Lipschitz constant
`C₄ l r_k / N` of `v ↦ P_k - P_unc,k` (`caps_centre_grad_lip`). -/
noncomputable def rowGc (c' C Ψ : ℝ) (N k : ℕ) (l : ℝ) : ℝ :=
  centreConst c' C Ψ * l * shellScale N k / N

/-- Centring cost of shell `k` for `P`, `B`: `|P - P_unc| + l |B - B_unc|`. -/
noncomputable def rowB (c : AvgCtx) (N k : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
    l * |c.primBQ (c.shellKernel N k) N l t z z' - c.primBUncQ (c.shellKernel N k) N l t z z'|

/-- Linearity of the primitives in the kernel and the shell decomposition `K^τ = ∑_k S_k`
(`shellKernel_sum`): `|P^l| + l|B^l| ≤ ∑_k (rowA + rowB)` and `‖g^l‖ ≤ ∑_k (rowG + rowGc)`.
(i) `P^l = ∑_k P^l_{S_k}` (`AvgCtx.primPB_eq_sum`, linearity of `UQ` through `UQ_add`, sorry in
`Defs`), triangle inequality and `unc_le_rowA`; (ii) the function `v ↦ P^l(z.1, v, z')` is
`∑_k (rowG_k + rowGc_k)`-Lipschitz near `z.2` (sum of the explicit Lipschitz bounds
`caps_g_lip_explicit` and `caps_centre_grad_lip`; `K_ε` has a kink, so the shell primitives need not
be differentiable and `gradient` is not additive: no derivative is used), then
`norm_gradient_le_of_lip`. -/
theorem shell_decomp :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z z' : Phase,
      |c.primP N l t z z'| + l * |c.primB N l t z z'| ≤
        ∑ k ∈ Finset.range (shellCount N + 1), (rowA c N k l t z z' + rowB c N k l t z z') ∧
      ‖c.gP N l t z z'‖ ≤
        ∑ k ∈ Finset.range (shellCount N + 1),
          (rowG c Ψ N k l t z z' + rowGc c' C Ψ N k l) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₁, hCG⟩ := caps_centre_grad_lip χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₂, hlip⟩ := caps_g_lip_explicit χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨max (max N₁ N₂) 1, ?_⟩
  intro N hN c hc t ht l hl z z'
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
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
    have h3 : ∑ k ∈ Finset.range (shellCount N + 1), (rowA c N k l t z z' + rowB c N k l t z z') ≥
        ∑ k ∈ Finset.range (shellCount N + 1),
          ((|c.primPUncQ (c.shellKernel N k) N l t z z'| +
            l * |c.primBUncQ (c.shellKernel N k) N l t z z'|) +
          (|c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
            l * |c.primBQ (c.shellKernel N k) N l t z z' -
              c.primBUncQ (c.shellKernel N k) N l t z z'|)) :=
      Finset.sum_le_sum fun k hk => add_le_add
        (le_refl _) (le_refl _)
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
        (rowG c Ψ N k l t z z' + rowGc c' C Ψ N k l) := by
      refine Finset.sum_nonneg fun k hk => add_nonneg (rowG_nonneg c Ψ hN1 k l hl0.le t z z') ?_
      · have := shellScale_pos hN1 k
        have := (centreLip_spec (C := C) hc').1
        unfold rowGc centreConst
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
    unfold rowGc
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


/-- `⟨·⟩` is continuous. -/
theorem angleBr_continuous : Continuous angleBr := by
  unfold angleBr; fun_prop

/-- Mass of a ball in `x` under `μ_σ`: `∫ 1_{|x - a| ≤ ρ} dμ_σ ≤ M ρ³`. -/
theorem ball_mass_le {c' C : ℝ} (hc' : 0 < c') :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C →
      ∀ (a : Pos) (ρ : ℝ), 0 ≤ ρ →
        ∫ w, (Metric.closedBall a ρ).indicator (fun _ => (1 : ℝ)) w.1 ∂(vlasovMeasure f σ) ≤
          Mb * ρ ^ 3 := by
  refine ⟨|C| * (∫ v : Pos, Real.exp (-(c' * ‖v‖))) * (volume.real (Metric.ball (0 : Pos) 1)),
    ?_, ?_⟩
  · have := integral_nonneg (μ := (volume : Measure Pos)) fun v : Pos => (Real.exp_pos (-(c' * ‖v‖))).le
    positivity
  intro ω f σ h a ρ hρ
  have hg0 : ∀ y, 0 ≤ (Metric.closedBall a ρ).indicator (fun _ => (1 : ℝ)) y :=
    fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have hg : Integrable ((Metric.closedBall a ρ).indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  have key := integral_fst_le_of_vpBounds hc' h hg0 hg
  refine key.trans (le_of_eq ?_)
  rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet]
  simp only [smul_eq_mul, mul_one]
  rw [Measure.real, Measure.addHaar_closedBall _ _ hρ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  simp only [Measure.real]
  ring


/-- **Transport**: the characteristic `φ_{t+s,t}` pushes `μ_t` to `μ_{t+s}`
(`map_characteristic_eq_of_lipschitzOn` of `Infra/VP/Transport`, with the Lipschitz bound of the
field on `[-1, T+1]` from `eq:bounds`). -/
theorem AvgCtx.map_pathAt {c : AvgCtx} {T c' C Ψ : ℝ} (hω : c.ω = 1 ∨ c.ω = -1)
    (adm : c.Admissible T c' C Ψ) {t s : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) (hts : t + s ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    (vlasovMeasure c.f t).map (c.pathAt t s) = vlasovMeasure c.f (t + s) := by
  have hLip : ∀ σ ∈ Set.Icc (-1:ℝ) (T+1),
      LipschitzWith (Real.toNNReal C) (selfField c.ω c.f σ) := by
    intro σ hσ
    have hb := adm.bounds σ hσ
    refine lipschitzWith_of_nnNorm_fderiv_le (hb.fieldContDiff.differentiable (by norm_num))
      fun x => ?_
    rw [← NNReal.coe_le_coe]
    simpa using Or.inl (hb.fderiv_field_le x)
  exact map_characteristic_eq_of_lipschitzOn hω adm.sol hLip adm.char hts ht

/-- Joint continuity of the path in `(s, z)` (`IsVlasovCharacteristic.continuous`, sorry in
`Infra/VP/Characteristics`). -/
theorem AvgCtx.continuous_pathAt_joint {c : AvgCtx} {T c' C Ψ : ℝ} {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) (t : ℝ) :
    Continuous (fun p : ℝ × Phase => c.pathAt t p.1 p.2) := by
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hcω]; simpa using hω
  have := IsVlasovCharacteristic.continuous hω' adm.sol adm.char
  exact this.comp (by fun_prop : Continuous fun p : ℝ × Phase => (t + p.1, t, p.2))

/-- Mass of the `x`-ball pulled back by the path, `μ_t {z' : |x_s(z') - a| ≤ ρ} ≤ M ρ³`. -/
theorem path_ball_mass {c' C : ℝ} (hc' : 0 < c') :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ (c : AvgCtx) (T Ψ ω : ℝ), ω ∈ ({1, -1} : Set ℝ) → c.ω = ω →
      c.Admissible T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ (a : Pos) (ρ : ℝ), 0 ≤ ρ →
        vlasovMeasure c.f t {w | ‖(c.pathAt t s w).1 - a‖ ≤ ρ} ≤ ENNReal.ofReal (Mb * ρ ^ 3) := by
  obtain ⟨Mb, hMb0, hMb⟩ := ball_mass_le (C := C) hc'
  refine ⟨Mb, hMb0, ?_⟩
  intro c T Ψ ω hω hcω adm t ht s hs a ρ hρ
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hts : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hprob := vlasovMeasure_isProbability (adm.bounds _ htm)
  have hpc : Continuous (c.pathAt t s) :=
    (AvgCtx.continuous_pathAt_joint hω hcω adm t).comp
      (Continuous.prodMk continuous_const continuous_id)
  have hmap := AvgCtx.map_pathAt (by rw [hcω]; simpa using hω) adm htm hts
  set B : Set Pos := Metric.closedBall a ρ with hB
  have hset : {w : Phase | ‖(c.pathAt t s w).1 - a‖ ≤ ρ} = c.pathAt t s ⁻¹' {w : Phase | w.1 ∈ B} := by
    ext w; simp [hB, dist_eq_norm]
  have hBm : MeasurableSet {w : Phase | w.1 ∈ B} :=
    (Metric.isClosed_closedBall.measurableSet).preimage measurable_fst
  rw [hset, ← Measure.map_apply hpc.measurable hBm, hmap]
  have h1 := hMb c.ω c.f (t + s) (adm.bounds _ hts) a ρ hρ
  have hind : (fun w : Phase => B.indicator (fun _ => (1 : ℝ)) w.1) =
      {w : Phase | w.1 ∈ B}.indicator (fun _ => (1 : ℝ)) := by
    ext w; simp [Set.indicator]
  rw [hind, integral_indicator_const _ hBm] at h1
  simp only [smul_eq_mul, mul_one, Measure.real] at h1
  have := vlasovMeasure_isProbability (adm.bounds _ hts)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h1

/-- Generic visit time against a moving centre `a(s)`: measurable in the varying phase point `w`,
bounded by `l`, with `∫ V dμ_t ≤ l M ρ³`. -/
theorem visit_generic {c' C : ℝ} (hc' : 0 < c') :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ (c : AvgCtx) (T Ψ ω : ℝ), ω ∈ ({1, -1} : Set ℝ) → c.ω = ω →
      c.Admissible T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, 0 < l → l ≤ 1 →
      ∀ (a : ℝ → Pos), Continuous a → ∀ ρ : ℝ, 0 ≤ ρ →
        Measurable (fun w : Phase => (volume ({s : ℝ | ‖(c.pathAt t s w).1 - a s‖ ≤ ρ} ∩
            Set.Ioc 0 l)).toReal) ∧
        Integrable (fun w : Phase => (volume ({s : ℝ | ‖(c.pathAt t s w).1 - a s‖ ≤ ρ} ∩
            Set.Ioc 0 l)).toReal) (vlasovMeasure c.f t) ∧
        ∫ w, (volume ({s : ℝ | ‖(c.pathAt t s w).1 - a s‖ ≤ ρ} ∩ Set.Ioc 0 l)).toReal
            ∂(vlasovMeasure c.f t) ≤ l * (Mb * ρ ^ 3) := by
  obtain ⟨Mb, hMb0, hMb⟩ := path_ball_mass (C := C) hc'
  refine ⟨Mb, hMb0, ?_⟩
  intro c T Ψ ω hω hcω adm t ht l hl0 hl1 a ha ρ hρ
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (adm.bounds _ htm)
  set μ := vlasovMeasure c.f t with hμ
  have hcont : Continuous fun p : Phase × ℝ => ‖(c.pathAt t p.2 p.1).1 - a p.2‖ :=
    (continuous_fst.comp ((AvgCtx.continuous_pathAt_joint hω hcω adm t).comp
      (continuous_snd.prodMk continuous_fst))).sub (ha.comp continuous_snd) |>.norm
  set E : Set (Phase × ℝ) := {p | ‖(c.pathAt t p.2 p.1).1 - a p.2‖ ≤ ρ ∧ p.2 ∈ Set.Ioc 0 l} with hE
  have hEm : MeasurableSet E :=
    (isClosed_le hcont continuous_const).measurableSet.inter
      (measurableSet_Ioc.preimage measurable_snd)
  have hslice : ∀ w : Phase, Prod.mk w ⁻¹' E =
      {s : ℝ | ‖(c.pathAt t s w).1 - a s‖ ≤ ρ} ∩ Set.Ioc 0 l := fun w => by
    ext s; simp [hE]
  have hmeas : Measurable fun w : Phase => volume (Prod.mk w ⁻¹' E) :=
    measurable_measure_prodMk_left hEm
  have hV : ∀ w : Phase, volume (Prod.mk w ⁻¹' E) ≤ ENNReal.ofReal l := fun w => by
    rw [hslice]
    exact (measure_mono Set.inter_subset_right).trans (by rw [Real.volume_Ioc, sub_zero])
  have hVm : Measurable (fun w : Phase => (volume ({s : ℝ | ‖(c.pathAt t s w).1 - a s‖ ≤ ρ} ∩
            Set.Ioc 0 l)).toReal) := by
    have := hmeas.ennreal_toReal
    simpa only [hslice] using this
  refine ⟨hVm, ?_, ?_⟩
  · refine Integrable.of_bound hVm.aestronglyMeasurable l (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simp only [← hslice]
    exact ENNReal.toReal_le_of_le_ofReal hl0.le (hV w)
  · simp only [← hslice]
    have hnn : 0 ≤ᵐ[μ] fun w : Phase => (volume (Prod.mk w ⁻¹' E)).toReal :=
      Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.ennreal_toReal.aestronglyMeasurable]
    have e1 : ∫⁻ w, ENNReal.ofReal (volume (Prod.mk w ⁻¹' E)).toReal ∂μ =
        ∫⁻ w, volume (Prod.mk w ⁻¹' E) ∂μ :=
      lintegral_congr fun w => ENNReal.ofReal_toReal ((hV w).trans_lt ENNReal.ofReal_lt_top).ne
    rw [e1, ← Measure.prod_apply hEm, Measure.prod_apply_symm hEm]
    have e2 : ∀ s : ℝ, μ ((fun w => (w, s)) ⁻¹' E) ≤
        (Set.Ioc (0 : ℝ) l).indicator (fun _ => ENNReal.ofReal (Mb * ρ ^ 3)) s := by
      intro s
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) l
      · rw [Set.indicator_of_mem hs]
        have := hMb c T Ψ ω hω hcω adm t ht s ⟨hs.1.le, hs.2.trans hl1⟩ (a s) ρ hρ
        refine le_trans (measure_mono ?_) this
        intro w hw
        exact hw.1
      · rw [Set.indicator_of_notMem hs]
        have : (fun w => (w, s)) ⁻¹' E = ∅ := by
          ext w
          simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ h; exact hs h
        rw [this]; simp
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ s, μ ((fun w => (w, s)) ⁻¹' E) ≤
        ∫⁻ s, (Set.Ioc (0 : ℝ) l).indicator (fun _ => ENNReal.ofReal (Mb * ρ ^ 3)) s :=
          lintegral_mono e2
      _ = ENNReal.ofReal (Mb * ρ ^ 3) * volume (Set.Ioc (0 : ℝ) l) := by
          rw [lintegral_indicator_const measurableSet_Ioc]
      _ = ENNReal.ofReal (l * (Mb * ρ ^ 3)) := by
          rw [Real.volume_Ioc, sub_zero, mul_comm,
            ENNReal.ofReal_mul hl0.le]

/-- Visit time of a shell: measurability, integrability and `L¹` bound, rows and columns
(`visit_generic`, with `ρ = 3 r_k`). -/
theorem visitTime_L1 {c' C : ℝ} (hc' : 0 < c') :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ (c : AvgCtx) (T Ψ ω : ℝ), ω ∈ ({1, -1} : Set ℝ) → c.ω = ω →
      c.Admissible T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, 0 < l → l ≤ 1 →
      ∀ (N k : ℕ), 
      (∀ z : Phase, Measurable (fun z' => visitTime c N k l t z z') ∧
        Integrable (fun z' => visitTime c N k l t z z') (vlasovMeasure c.f t) ∧
        ∫ z', visitTime c N k l t z z' ∂(vlasovMeasure c.f t) ≤
          l * (Mb * (3 * shellScale N k) ^ 3)) ∧
      (∀ z' : Phase, Measurable (fun z => visitTime c N k l t z z') ∧
        Integrable (fun z => visitTime c N k l t z z') (vlasovMeasure c.f t) ∧
        ∫ z, visitTime c N k l t z z' ∂(vlasovMeasure c.f t) ≤
          l * (Mb * (3 * shellScale N k) ^ 3)) := by
  obtain ⟨Mb, hMb0, hMb⟩ := visit_generic (C := C) hc'
  refine ⟨Mb, hMb0, ?_⟩
  intro c T Ψ ω hω hcω adm t ht l hl0 hl1 N k
  have hρ : 0 ≤ 3 * shellScale N k := by
    have : 0 ≤ shortCutoff N := (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    unfold shellScale; positivity
  constructor
  · intro z
    have := hMb c T Ψ ω hω hcω adm t ht l hl0 hl1 (fun s => (c.pathAt t s z).1)
      ((continuous_fst.comp (AvgCtx.continuous_pathAt adm t z))) (3 * shellScale N k) hρ
    have e : ∀ z' : Phase, visitTime c N k l t z z' =
        (volume ({s : ℝ | ‖(c.pathAt t s z').1 - (c.pathAt t s z).1‖ ≤ 3 * shellScale N k} ∩
          Set.Ioc 0 l)).toReal := by
      intro z'
      unfold visitTime AvgCtx.relPos
      congr 3
      ext s; simp only [Set.mem_ofPred_eq, norm_sub_rev]
    simp only [e]
    exact this
  · intro z'
    have := hMb c T Ψ ω hω hcω adm t ht l hl0 hl1 (fun s => (c.pathAt t s z').1)
      ((continuous_fst.comp (AvgCtx.continuous_pathAt adm t z'))) (3 * shellScale N k) hρ
    exact this

/-- Domination: `0 ≤ F ≤ κ V`, `V` integrable, `F` a.e.-measurable. -/
theorem integrable_integral_le_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V F : α → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hV : Integrable V μ) (hFm : AEStronglyMeasurable F μ)
    (hF0 : ∀ x, 0 ≤ F x) (hF : ∀ x, F x ≤ κ * V x) :
    Integrable F μ ∧ ∫ x, F x ∂μ ≤ κ * ∫ x, V x ∂μ := by
  have hKV : Integrable (fun x => κ * V x) μ := hV.const_mul κ
  refine ⟨Integrable.mono' hKV hFm (Filter.Eventually.of_forall fun x => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]; exact hF x
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall hF0) hKV
      (Filter.Eventually.of_forall hF)


/-- Spatial integration of the majorant `rowAMaj` of the uncentred `P`, `B` of one shell:
`N ∫ rowAMaj dμ_t ≲ l r_k`, rows and columns, with integrability.  Route: `rowAMaj ≤ N⁻¹ (16|Ψ|/r²) V`
with `V` the visit time (`unc_le_rowA`); `∫ V dμ_t ≤ l M (3r)³` (`visitTime_L1`: Tonelli in `s`, and for
each `s` the pushforward of `μ_t` under the path is `μ_{t+s}` (`AvgCtx.map_pathAt`), whose
`x`-marginal has density `≤ C₀`, so the mass of a `3r`-ball is `≲ r³`); total `l r⁻² r³ = l r`. -/
theorem shell_L1_PB :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ CA : ℝ,
    ∃ C₇ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N →
      (∀ z, Integrable (fun z' => rowAMaj c Ψ CA N k l t z z') (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z', rowAMaj c Ψ CA N k l t z z' ∂(vlasovMeasure c.f t) ≤ C₇ * (l * shellScale N k)) ∧
      (∀ z', Integrable (fun z => rowAMaj c Ψ CA N k l t z z') (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z, rowAMaj c Ψ CA N k l t z z' ∂(vlasovMeasure c.f t) ≤ C₇ * (l * shellScale N k)) := by
  intro χ hχ ω hω T hT c' hc' C Ψ CA
  obtain ⟨Mb, hMb0, hMb⟩ := visitTime_L1 (C := C) hc'
  refine ⟨432 * |Ψ| * Mb, 1, ?_⟩
  intro N hN c hc t ht l hl k hk
  have hN1 : 1 ≤ N := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hl1 : l ≤ 1 := by
    rcases hl with rfl | rfl
    · exact (mScale_le_tauScale hN1).trans (tauScale_le_one hN1)
    · exact tauScale_le_one hN1
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hV := hMb c T Ψ ω hω hc2 adm t ht l hl0 hl1 N k
  have hr0 : 0 < shellScale N k := shellScale_pos hN1 k
  set r := shellScale N k with hr
  set κ : ℝ := (N : ℝ)⁻¹ * (16 * |Ψ| / r ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hfin : ∀ x : ℝ, N * (κ * (l * (Mb * (3 * r) ^ 3))) = 432 * |Ψ| * Mb * (l * r) := by
    intro _; rw [hκ]; field_simp; ring
  have hmeas : ∀ (V : Phase → ℝ) (F : Phase → ℝ), Measurable V → Measurable F →
      (∀ x, 0 ≤ F x) → (∀ x, F x ≤ κ * V x) → Integrable V (vlasovMeasure c.f t) →
      ∫ x, V x ∂(vlasovMeasure c.f t) ≤ l * (Mb * (3 * r) ^ 3) →
      Integrable F (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ x, F x ∂(vlasovMeasure c.f t) ≤ 432 * |Ψ| * Mb * (l * r) := by
    intro V F hVm hFm hF0 hF hVi hVint
    obtain ⟨h1, h2⟩ := integrable_integral_le_const_mul hκ0 hVi hFm.aestronglyMeasurable hF0 hF
    refine ⟨h1, ?_⟩
    calc (N : ℝ) * ∫ x, F x ∂(vlasovMeasure c.f t) ≤ N * (κ * ∫ x, V x ∂(vlasovMeasure c.f t)) :=
          mul_le_mul_of_nonneg_left h2 hNpos.le
      _ ≤ N * (κ * (l * (Mb * (3 * r) ^ 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVint hκ0) hNpos.le
      _ = _ := hfin 0
  have hang := one_le_angleBr
  have hdom : ∀ z z' : Phase, rowAMaj c Ψ CA N k l t z z' ≤ κ * visitTime c N k l t z z' := fun z z' =>
    min_le_left _ _
  have hnn : ∀ z z' : Phase, 0 ≤ rowAMaj c Ψ CA N k l t z z' := fun z z' =>
    rowAMaj_nonneg c Ψ CA hN1 k l t z z'
  constructor
  · intro z
    obtain ⟨hVm, hVi, hVint⟩ := hV.1 z
    refine hmeas _ _ hVm ?_ (hnn z) (hdom z) hVi hVint
    unfold rowAMaj
    refine (hVm.const_mul κ).min ?_
    refine Measurable.div measurable_const (measurable_const.mul ?_)
    exact (angleBr_continuous.comp (by fun_prop)).measurable
  · intro z'
    obtain ⟨hVm, hVi, hVint⟩ := hV.2 z'
    refine hmeas _ _ hVm ?_ (fun z => hnn z z') (fun z => hdom z z') hVi hVint
    unfold rowAMaj
    refine (hVm.const_mul κ).min ?_
    refine Measurable.div measurable_const (measurable_const.mul ?_)
    exact (angleBr_continuous.comp (by fun_prop)).measurable


/-- Spatial integration of the Lipschitz constant `rowG` of the uncentred gradient of one shell:
`N ∫ rowG dμ_t ≲ l r_k + l²`, rows and columns, with integrability (`rowG = N⁻¹ (8|Ψ|/r² +
4 L_Q l |Ψ|/r³) V`, and `∫ V dμ_t ≲ l r³` as in `shell_L1_PB`). -/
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
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Mb, hMb0, hMb⟩ := visitTime_L1 (C := C) hc'
  have hLQ0 := lipConst_nonneg χ
  refine ⟨216 * |Ψ| * Mb + 108 * lipConst χ * |Ψ| * Mb, 1, ?_⟩
  intro N hN c hc t ht l hl k hk
  have hN1 : 1 ≤ N := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hl1 : l ≤ 1 := by
    rcases hl with rfl | rfl
    · exact (mScale_le_tauScale hN1).trans (tauScale_le_one hN1)
    · exact tauScale_le_one hN1
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hV := hMb c T Ψ ω hω hc2 adm t ht l hl0 hl1 N k
  have hr0 : 0 < shellScale N k := shellScale_pos hN1 k
  set r := shellScale N k with hr
  set LQ := lipConst χ with hLQ
  set κ : ℝ := (N : ℝ)⁻¹ * (8 * |Ψ| / r ^ 2 + 2 * LQ * l * (2 * |Ψ|) / r ^ 3) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hfin : N * (κ * (l * (Mb * (3 * r) ^ 3))) =
      216 * |Ψ| * Mb * (l * r) + 108 * LQ * |Ψ| * Mb * l ^ 2 := by
    rw [hκ]; field_simp; ring
  have hfin' : 216 * |Ψ| * Mb * (l * r) + 108 * LQ * |Ψ| * Mb * l ^ 2 ≤
      (216 * |Ψ| * Mb + 108 * LQ * |Ψ| * Mb) * (l * r + l ^ 2) := by
    have h1 : 0 ≤ 216 * |Ψ| * Mb * l ^ 2 := by positivity
    have h2 : 0 ≤ 108 * LQ * |Ψ| * Mb * (l * r) := by positivity
    nlinarith
  have hmeas : ∀ (V F : Phase → ℝ), Measurable V → Measurable F →
      (∀ x, 0 ≤ F x) → (∀ x, F x ≤ κ * V x) → Integrable V (vlasovMeasure c.f t) →
      ∫ x, V x ∂(vlasovMeasure c.f t) ≤ l * (Mb * (3 * r) ^ 3) →
      Integrable F (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ x, F x ∂(vlasovMeasure c.f t) ≤
          (216 * |Ψ| * Mb + 108 * LQ * |Ψ| * Mb) * (l * r + l ^ 2) := by
    intro V F hVm hFm hF0 hF hVi hVint
    obtain ⟨h1, h2⟩ := integrable_integral_le_const_mul hκ0 hVi hFm.aestronglyMeasurable hF0 hF
    refine ⟨h1, ?_⟩
    calc (N : ℝ) * ∫ x, F x ∂(vlasovMeasure c.f t) ≤ N * (κ * ∫ x, V x ∂(vlasovMeasure c.f t)) :=
          mul_le_mul_of_nonneg_left h2 hNpos.le
      _ ≤ N * (κ * (l * (Mb * (3 * r) ^ 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVint hκ0) hNpos.le
      _ ≤ _ := hfin.le.trans hfin'
  have hdom : ∀ z z' : Phase, rowG c Ψ N k l t z z' ≤ κ * visitTime c N k l t z z' := fun z z' => by
    unfold rowG
    rw [hc1, ← mul_assoc]
  have hnn : ∀ z z' : Phase, 0 ≤ rowG c Ψ N k l t z z' := fun z z' =>
    rowG_nonneg c Ψ hN1 k l hl0.le t z z'
  constructor
  · intro z
    obtain ⟨hVm, hVi, hVint⟩ := hV.1 z
    refine hmeas _ _ hVm ?_ (hnn z) (hdom z) hVi hVint
    unfold rowG
    exact (hVm.const_mul _).const_mul _
  · intro z'
    obtain ⟨hVm, hVi, hVint⟩ := hV.2 z'
    refine hmeas _ _ hVm ?_ (fun z => hnn z z') (fun z => hdom z z') hVi hVint
    unfold rowG
    exact (hVm.const_mul _).const_mul _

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
  obtain ⟨N₅, h5⟩ := shell_decomp χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨CA, N₆, hCA⟩ := caps_P χ hχ ω hω T hT c' hc' C Ψ
  set CG := centreConst c' C Ψ with hCGdef
  have hCG0 : 0 ≤ CG := by
    rw [hCGdef]; unfold centreConst; have := (centreLip_spec (C := C) hc').1; positivity
  obtain ⟨C₇, N₇, h7⟩ := shell_L1_PB χ hχ ω hω T hT c' hc' C Ψ CA
  obtain ⟨C₈, N₈, h8⟩ := shell_L1_g χ hχ ω hω T hT c' hc' C Ψ
  set M₄ := |C₄| + CG + |CA| with hM₄
  have hC₄M : |C₄| ≤ M₄ := by rw [hM₄]; linarith [abs_nonneg CA]
  have hCAM : |CA| ≤ M₄ := by rw [hM₄]; linarith [abs_nonneg C₄]
  have hCGM : CG ≤ M₄ := by rw [hM₄]; linarith [abs_nonneg C₄, abs_nonneg CA]
  set M₇ := |C₇| with hM₇
  set M₈ := |C₈| with hM₈
  refine ⟨max (16 * (M₄ + M₇ + M₈)) (50 * (M₄ * M₇ + 16 * M₄ ^ 2)), 2,
    max 3 (max N₄ (max N₅ (max N₇ (max N₈ N₆)))), ?_⟩
  intro N hN c hc t ht l hl
  simp only [max_le_iff] at hN
  obtain ⟨hN3, hN4, hN5, hN7, hN8, hN6⟩ := hN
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
        Integrable (fun x => rowAMaj c Ψ CA N k l t (pr x).1 (pr x).2) (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ x, rowAMaj c Ψ CA N k l t (pr x).1 (pr x).2 ∂(vlasovMeasure c.f t) ≤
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
      (fun k x => rowAMaj c Ψ CA N k l t (pr x).1 (pr x).2) (fun k x => rowG c Ψ N k l t (pr x).1 (pr x).2)
      (fun k x => rowB c N k l t (pr x).1 (pr x).2) (fun k x => CG * l * shellScale N k / N)
      (fun x => |c.primP N l t (pr x).1 (pr x).2| + l * |c.primB N l t (pr x).1 (pr x).2|)
      (fun x => ‖c.gP N l t (pr x).1 (pr x).2‖)
      hNpos hl0 hlτ hτ1 hK hlog1
      (fun k _ => shellScale_pos hN1 k)
      (fun k hk => shellScale_le_four_tau hN1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
      hrs (by positivity) (abs_nonneg _) (abs_nonneg _)
      (fun k x => rowAMaj_nonneg c Ψ CA hN1 k l t _ _)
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
      (fun x => ((hpt (pr x).1 (pr x).2).1).trans (Finset.sum_le_sum fun k hk =>
        add_le_add (unc_le_rowAMaj hχ hω hc hN1 ht hl0 (hlτ.trans hτ1)
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (pr x).1 (pr x).2
          (hCA N hN6 c hc t ht l hl k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) _ _)) le_rfl))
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
