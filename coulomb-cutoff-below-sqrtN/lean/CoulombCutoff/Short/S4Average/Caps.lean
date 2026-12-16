module

public import CoulombCutoff.Short.S4Average.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import CoulombCutoff.Short.S4Average.Visits
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Dyadic shells and pointwise caps: `eq:caps`

Realises `eq:caps` (rev4 (4.3), L534-546; node A.S4.4; R4.4.4): decompose `K^τ` smoothly into
dyadic shells `ε ≤ r ≤ 2τ` "including the innermost ball".  On each shell the uncentred terms
satisfy `|P^l| + l|B^l| ≲ 1/(N r ⟨u⟩)` and `|g^l| ≲ l/(N r²)`, the last gaining `1/⟨u⟩` for
`l = τ`; the terms subtracted in centring cost `O(l r/N)` each.
Lean form: shell radii `r_k = 2^k ε`, `k ≤ shellCount N` (`r_K ≥ 2τ`); the shell kernel is
`(χ(|x|/r_k) - χ(|x|/r_{k-1})) K^τ(x)` (`k = 0`: `χ(|x|/ε) K^τ`), so that the shells sum to `K^τ`
(`shellKernel_sum`).  Bounds for `l ∈ {m, τ}`, with an absolute constant `C₄` (no logs) uniform in
the shell.  The uncentred primitives are `primPUncQ`, `primBUncQ`; the gradient bound is for the
uncentred `g`; the centring cost is the pointwise bound on `P - P_unc`, `l (B - B_unc)`.
Differs from the paper: the paper's shell partition is unspecified ("smoothly"); this one is
explicit.  The centring cost for the *gradient*, `‖∇_v(P^l - P^l_unc)‖ ≲ l r_k/N` per shell, is the last
clause (REVIEW_FINDINGS F24'; the paper does not state it), and `gP_crude_bound` is the crude
sup bound `‖g^l‖ ≤ N^κ` of the full `g^l`.

Main declarations: `shellScale`, `shellCount`, `AvgCtx.shellKernel`, `shellKernel_sum`,
`caps_bound`, `gP_crude_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Shell radius `r_k = 2^k ε` (A.S4.4). -/
noncomputable def shellScale (N k : ℕ) : ℝ := 2 ^ k * shortCutoff N

/-- Index of the last shell: `⌈log₂(2τ/ε)⌉` (A.S4.4). -/
noncomputable def shellCount (N : ℕ) : ℕ := ⌈Real.logb 2 (2 * tauScale N / shortCutoff N)⌉₊

/-- The `k`-th shell of `K^τ` (A.S4.4). -/
noncomputable def AvgCtx.shellKernel (c : AvgCtx) (N k : ℕ) (x : Pos) : Pos :=
  (if k = 0 then c.χ (‖x‖ / shellScale N 0)
    else c.χ (‖x‖ / shellScale N k) - c.χ (‖x‖ / shellScale N (k - 1))) • c.Ktau N x

/-- The shells sum to `K^τ` (telescoping; `χ = 1` on `[0,1]`, `K^τ` supported in `|x| ≤ 2τ`). -/
theorem shellKernel_sum {c : AvgCtx} (hχ : IsCutoffProfile c.χ) {N : ℕ} (hN : 1 ≤ N) (x : Pos) :
    ∑ k ∈ Finset.range (shellCount N + 1), c.shellKernel N k x = c.Ktau N x := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < shortCutoff N := Real.rpow_pos_of_pos hNpos _
  have hτ : 0 < tauScale N := Real.rpow_pos_of_pos hNpos _
  -- telescoping
  have key : ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), c.shellKernel N k x =
      c.χ (‖x‖ / shellScale N K) • c.Ktau N x := by
    intro K
    induction K with
    | zero => simp [AvgCtx.shellKernel]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [AvgCtx.shellKernel, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [← add_smul]; congr 1; ring
  rw [key]
  by_cases hx : ‖x‖ ≤ 2 * tauScale N
  · have h2 : 2 * tauScale N / shortCutoff N ≤ shellScale N (shellCount N) / shortCutoff N := by
      unfold shellScale
      rw [mul_div_cancel_right₀ _ hε.ne']
      have hpos : 0 < 2 * tauScale N / shortCutoff N := by positivity
      have := Nat.le_ceil (Real.logb 2 (2 * tauScale N / shortCutoff N))
      have h3 : (2 : ℝ) ^ (Real.logb 2 (2 * tauScale N / shortCutoff N)) ≤
          (2 : ℝ) ^ ((shellCount N : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      rw [Real.rpow_logb (by norm_num) (by norm_num) hpos] at h3
      simpa [mul_div_assoc] using h3
    have hle : ‖x‖ / shellScale N (shellCount N) ≤ 1 := by
      have : 2 * tauScale N ≤ shellScale N (shellCount N) := by
        rw [div_le_div_iff_of_pos_right hε] at h2; exact h2
      rw [div_le_one (by unfold shellScale; positivity)]; linarith
    rw [hχ.eq_one _ hle, one_smul]
  · push_neg at hx
    have : c.Ktau N x = 0 := by
      unfold AvgCtx.Ktau
      rw [hχ.eq_zero _ ((le_div_iff₀ hτ).2 (by linarith)), zero_smul]
    rw [this, smul_zero]

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem profile_nonneg {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (s : ℝ) : 0 ≤ χ s := by
  by_cases h : s ≤ 2
  · have := hχ.antitone h; rw [hχ.eq_zero 2 le_rfl] at this; exact this
  · rw [hχ.eq_zero s (by linarith)]

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem profile_le_one {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (s : ℝ) : χ s ≤ 1 := by
  by_cases h : 1 ≤ s
  · have := hχ.antitone h; rw [hχ.eq_one 1 le_rfl] at this; exact this
  · rw [hχ.eq_one s (by linarith)]

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem shellScale_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 0 < shellScale N k := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold shellScale
  have : 0 < shortCutoff N := Real.rpow_pos_of_pos hNpos _
  positivity

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem shellScale_succ (N k : ℕ) : shellScale N (k + 1) = 2 * shellScale N k := by
  unfold shellScale; rw [pow_succ]; ring

/-- Pointwise bound of the shell kernel: `|Q_k(x)| ≤ 4 r_k⁻²`, and `Q_k(x) = 0` for `|x| > 2 r_k`. -/
theorem shellKernel_le {c : AvgCtx} {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (hc : c.χ = χ)
    {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (x : Pos) :
    (‖x‖ ≤ 2 * shellScale N k → ‖c.shellKernel N k x‖ ≤ 4 / shellScale N k ^ 2) ∧
    (2 * shellScale N k < ‖x‖ → c.shellKernel N k x = 0) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < shortCutoff N := Real.rpow_pos_of_pos hNpos _
  have hr := shellScale_pos hN k
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  subst hc hcω
  have hKnorm : ‖maxCutoffKernel c.ω (shortCutoff N) x‖ = ‖x‖ / (max ‖x‖ (shortCutoff N)) ^ 3 := by
    unfold maxCutoffKernel
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul, abs_of_pos (by positivity)]
    ring
  have hKle : ∀ a, 0 < a → a ≤ max ‖x‖ (shortCutoff N) →
      ‖maxCutoffKernel c.ω (shortCutoff N) x‖ ≤ 1 / a ^ 2 := by
    intro a ha hax
    rw [hKnorm]
    have hm : 0 < max ‖x‖ (shortCutoff N) := lt_of_lt_of_le hε (le_max_right _ _)
    calc ‖x‖ / (max ‖x‖ (shortCutoff N)) ^ 3 ≤ (max ‖x‖ (shortCutoff N)) /
          (max ‖x‖ (shortCutoff N)) ^ 3 :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = 1 / (max ‖x‖ (shortCutoff N)) ^ 2 := by field_simp
      _ ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le hax 2)
  have hKt : ‖c.Ktau N x‖ ≤ ‖maxCutoffKernel c.ω (shortCutoff N) x‖ := by
    unfold AvgCtx.Ktau
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (profile_nonneg hχ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (profile_le_one hχ _)
  constructor
  · intro hx
    unfold AvgCtx.shellKernel
    split_ifs with hk
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (profile_nonneg hχ _)]
      have h1 : ‖c.Ktau N x‖ ≤ 1 / shellScale N k ^ 2 := by
        refine hKt.trans (hKle _ hr ?_)
        subst hk
        simp only [shellScale, pow_zero, one_mul]
        exact le_max_right _ _
      calc c.χ (‖x‖ / shellScale N 0) * ‖c.Ktau N x‖ ≤ 1 * ‖c.Ktau N x‖ :=
            mul_le_mul_of_nonneg_right (profile_le_one hχ _) (norm_nonneg _)
        _ ≤ 4 / shellScale N k ^ 2 := by
          rw [one_mul]; refine h1.trans ?_
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      by_cases hsmall : ‖x‖ ≤ shellScale N j
      · have e : ‖x‖ / shellScale N j ≤ 1 := by
          rw [div_le_one (shellScale_pos hN j)]; exact hsmall
        have e2 : ‖x‖ / shellScale N (j + 1) ≤ 1 := by
          rw [div_le_one (shellScale_pos hN _)]
          have := shellScale_succ N j
          have := shellScale_pos hN j
          linarith
        rw [hχ.eq_one _ e, hχ.eq_one _ e2]; simp
        positivity
      · push_neg at hsmall
        have hcoef : |c.χ (‖x‖ / shellScale N (j + 1)) - c.χ (‖x‖ / shellScale N j)| ≤ 1 := by
          rw [abs_le]
          have := profile_nonneg hχ (‖x‖ / shellScale N (j + 1))
          have := profile_nonneg hχ (‖x‖ / shellScale N j)
          have := profile_le_one hχ (‖x‖ / shellScale N (j + 1))
          have := profile_le_one hχ (‖x‖ / shellScale N j)
          constructor <;> linarith
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖c.Ktau N x‖ ≤ 1 / (shellScale N j) ^ 2 := by
          refine hKt.trans (hKle _ (shellScale_pos hN j) ?_)
          exact hsmall.le.trans (le_max_left _ _)
        have h2 : 1 / (shellScale N j) ^ 2 = 4 / shellScale N (j + 1) ^ 2 := by
          rw [shellScale_succ]; field_simp; ring
        calc _ ≤ 1 * ‖c.Ktau N x‖ := mul_le_mul hcoef le_rfl (norm_nonneg _) (by norm_num)
          _ ≤ _ := by rw [one_mul]; exact h1.trans (h2.le)
  · intro hx
    unfold AvgCtx.shellKernel
    split_ifs with hk
    · have : c.χ (‖x‖ / shellScale N k) = 0 := by
        apply hχ.eq_zero; rw [le_div_iff₀ hr]; linarith
      subst hk
      rw [this, zero_smul]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have h1 : c.χ (‖x‖ / shellScale N (j + 1)) = 0 := by
        apply hχ.eq_zero; rw [le_div_iff₀ hr]; linarith
      have h2 : c.χ (‖x‖ / shellScale N j) = 0 := by
        apply hχ.eq_zero; rw [le_div_iff₀ (shellScale_pos hN j)]
        have := shellScale_succ N j
        linarith
      rw [h1, h2]; simp

/-- An integral over `[0,l]` of a function bounded by `M` on the set `S` and `0` off it. -/
theorem norm_intervalIntegral_le_indicator {l M : ℝ} (hl : 0 < l) (S : Set ℝ)
    (hS : MeasurableSet S) (F : ℝ → ℝ)
    (hF : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖F s‖ ≤ S.indicator (fun _ => M) s) :
    ‖∫ s in (0 : ℝ)..l, F s‖ ≤ M * (volume (S ∩ Set.Ioc 0 l)).toReal := by
  have hint : IntervalIntegrable (S.indicator fun _ => M) volume 0 l := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le]
    exact (integrable_const M).indicator hS
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hl.le
    (ae_of_all _ fun s hs => hF s ⟨hs.1.le, hs.2⟩) hint
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_of_le hl.le, integral_indicator_const _ hS]
  simp [Measure.real, Measure.restrict_apply hS, mul_comm]

/-- Continuity of the path in time. -/
theorem AvgCtx.continuous_pathAt {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ)
    (t : ℝ) (z : Phase) : Continuous fun s => c.pathAt t s z := by
  rw [continuous_iff_continuousAt]
  intro s
  have := HasDerivAt.comp_const_add t s (adm.char.deriv t z (t + s))
  exact (by simpa [AvgCtx.pathAt] using this : HasDerivAt (fun s => c.pathAt t s z) _ s).continuousAt

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem angleBr_le {u : Pos} : angleBr u ≤ 1 + ‖u‖ := by
  unfold angleBr
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg u]

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem one_le_angleBr (u : Pos) : 1 ≤ angleBr u := by
  unfold angleBr
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg ‖u‖]

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem angleBr_le_two_mul {u : Pos} (h : 1 ≤ ‖u‖) : angleBr u ≤ 2 * ‖u‖ :=
  angleBr_le.trans (by linarith)

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem angleBr_le_two {u : Pos} (h : ‖u‖ ≤ 1) : angleBr u ≤ 2 :=
  angleBr_le.trans (by linarith)

/-- Final arithmetic of `caps_P`. -/
theorem caps_P_arith {Λ A r u v W U : ℝ} (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (hr : 0 < r) (hr4 : r ≤ 4)
    (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hv2 : r ≤ u → v ≤ A * r / u) (hW0 : 0 ≤ W)
    (hW1 : W ≤ 2 * Λ) (hW2 : W ≤ Λ * (A + 2) * (r + u)) (hU0 : 1 ≤ U) (hU1 : U ≤ 1 + u)
    (hU2 : 1 ≤ u → U ≤ 2 * u) (hU3 : u ≤ 1 → U ≤ 2) :
    4 * W * v * U ≤ 40 * Λ * (A + 2) ^ 2 * r := by
  have hAA : 0 ≤ Λ * (A + 2) := by positivity
  rcases lt_or_ge u r with h | h
  · have h1 : W ≤ 2 * Λ * (A + 2) * r := by nlinarith
    have h2 : U ≤ 5 := by linarith
    calc 4 * W * v * U ≤ 4 * (2 * Λ * (A + 2) * r) * 1 * 5 := by
          gcongr
      _ = 40 * Λ * (A + 2) * r := by ring
      _ ≤ 40 * Λ * (A + 2) ^ 2 * r := by
          have : A + 2 ≤ (A + 2) ^ 2 := by nlinarith
          have : 0 ≤ Λ * r := by positivity
          nlinarith
  · have hu0 : 0 < u := hr.trans_le h
    have hv3 := hv2 h
    have hvv : v * u ≤ A * r := by
      rw [le_div_iff₀ hu0] at hv3; exact hv3
    rcases le_total u 1 with h1 | h1
    · have hWu : W ≤ 2 * Λ * (A + 2) * u := by nlinarith
      have hU := hU3 h1
      calc 4 * W * v * U ≤ 4 * (2 * Λ * (A + 2) * u) * v * 2 := by gcongr
        _ = 16 * Λ * (A + 2) * (v * u) := by ring
        _ ≤ 16 * Λ * (A + 2) * (A * r) := by gcongr
        _ ≤ 40 * Λ * (A + 2) ^ 2 * r := by
          have : A ≤ A + 2 := by linarith
          have : 0 ≤ Λ * (A + 2) * r := by positivity
          nlinarith
    · have hU := hU2 h1
      calc 4 * W * v * U ≤ 4 * (2 * Λ) * v * (2 * u) := by gcongr
        _ = 16 * Λ * (v * u) := by ring
        _ ≤ 16 * Λ * (A * r) := by gcongr
        _ ≤ 40 * Λ * (A + 2) ^ 2 * r := by
          have : A ≤ (A + 2) ^ 2 := by nlinarith
          have : 0 ≤ Λ * r := by positivity
          nlinarith

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem tauScale_le_one {N : ℕ} (hN : 1 ≤ N) : tauScale N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem shortCutoff_le_one {N : ℕ} (hN : 1 ≤ N) : shortCutoff N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem mScale_le_tauScale {N : ℕ} (hN : 1 ≤ N) : mScale N ≤ tauScale N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem mScale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < mScale N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem tauScale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < tauScale N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem shortCutoff_pos {N : ℕ} (hN : 1 ≤ N) : 0 < shortCutoff N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- Auxiliary estimate for `eq:caps` (A.S4.4). -/
theorem shellScale_le_four {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ shellCount N) :
    shellScale N k ≤ 4 := by
  have hε := shortCutoff_pos hN
  have hτ := tauScale_pos hN
  have hτ1 := tauScale_le_one hN
  have hε1 := shortCutoff_le_one hN
  set L := Real.logb 2 (2 * tauScale N / shortCutoff N) with hL
  by_cases h0 : 0 ≤ L
  · have hlt : (shellCount N : ℝ) < L + 1 := Nat.ceil_lt_add_one h0
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ (shellCount N) := pow_le_pow_right₀ (by norm_num) hk
    have h2 : (2 : ℝ) ^ ((shellCount N : ℕ) : ℝ) < (2 : ℝ) ^ (L + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), hL,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h2
    unfold shellScale
    have h3 : (2 : ℝ) ^ (shellCount N) * shortCutoff N ≤ 4 * tauScale N := by
      have : (2 : ℝ) ^ (shellCount N) * shortCutoff N ≤ (2 * tauScale N / shortCutoff N * 2 ^ (1 : ℝ)) *
        shortCutoff N := mul_le_mul_of_nonneg_right h2.le hε.le
      refine this.trans (le_of_eq ?_)
      rw [Real.rpow_one]; field_simp; ring
    calc (2 : ℝ) ^ k * shortCutoff N ≤ 2 ^ (shellCount N) * shortCutoff N :=
          mul_le_mul_of_nonneg_right h1 hε.le
      _ ≤ 4 * tauScale N := h3
      _ ≤ 4 := by linarith
  · push_neg at h0
    have : shellCount N = 0 := Nat.ceil_eq_zero.2 h0.le
    have hk0 : k = 0 := by omega
    subst hk0
    unfold shellScale
    simp only [pow_zero, one_mul]; linarith

/-- Lipschitz bound of `ψ_t` from `bound_fderiv`. -/
theorem psi_lipschitz {T Ψ : ℝ} {ψ : ℝ → Phase → Pos} (h : IsBoundedC1Family T Ψ ψ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) (a b : Phase) : ‖ψ t a - ψ t b‖ ≤ |Ψ| * ‖a - b‖ := by
  have hd : Differentiable ℝ (ψ t) := (h.contDiff t ht).differentiable (by norm_num)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ t) (s := Set.univ)
    (C := |Ψ|) (fun x _ => hd x) (fun x _ => (h.bound_fderiv t ht x).trans (le_abs_self Ψ))
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  exact this

/-- Clause 1 of `eq:caps`: `|P^l_unc| + l |B^l_unc| ≲ 1/(N r ⟨u⟩)`.  Proved: shell kernel `≤ 4 r⁻²`
supported in `|x| ≤ 2r`; visits via `visit_projection` (`Cv = 2`); `|u| ≤ r`: duration `≤ l ≤ 1`;
`|u| ≥ r`: duration `≲ r/|u|`; `ψ` Lipschitz/bounded. -/
theorem caps_P :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      |c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ / (N * shellScale N k * angleBr (z.2 - z'.2)) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₃, N₃, hv⟩ := visit_projection χ hχ ω hω T hT c' hc' C Ψ 2 (by norm_num)
  set A := |C₃| with hA
  set Λ := |Ψ| with hΛ
  have hA0 : 0 ≤ A := abs_nonneg _
  have hΛ0 : 0 ≤ Λ := abs_nonneg _
  refine ⟨80 * Λ * (A + 2) ^ 2, max N₃ 1, ?_⟩
  intro N hN c hc t ht l hl k hk z z'
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hlτ : l ≤ tauScale N := by
    rcases hl with rfl | rfl
    · exact mScale_le_tauScale hN1
    · exact le_rfl
  have hl1 : l ≤ 1 := hlτ.trans (tauScale_le_one hN1)
  set r := shellScale N k with hr
  have hr0 : 0 < r := shellScale_pos hN1 k
  have hr4 : r ≤ 4 := shellScale_le_four hN1 hk
  set u := ‖z.2 - z'.2‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  set U := angleBr (z.2 - z'.2) with hU
  have hU0 : 1 ≤ U := one_le_angleBr _
  have hRcont : Continuous fun s => c.relPos t s z z' := by
    have h1 := AvgCtx.continuous_pathAt adm t z
    have h2 := AvgCtx.continuous_pathAt adm t z'
    exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)
  set S : Set ℝ := {s | ‖c.relPos t s z z'‖ ≤ 2 * r} with hS
  have hSm : MeasurableSet S := (isClosed_le hRcont.norm continuous_const).measurableSet
  set h : ℝ → ℝ := fun s => hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s z) (c.pathAt t s z')
    with hh
  -- key bound
  have key : ∀ F : ℝ → ℝ, (∀ s ∈ Set.Icc (0 : ℝ) l, ‖F s‖ ≤ ‖h s‖) →
      ‖∫ s in (0 : ℝ)..l, F s‖ ≤ 40 * Λ * (A + 2) ^ 2 / (r * U) := by
    intro F hF
    have hCpos : 0 ≤ 40 * Λ * (A + 2) ^ 2 / (r * U) := by positivity
    by_cases hex : ∃ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ 2 * r
    · obtain ⟨s₀, hs₀, hvis⟩ := hex
      obtain ⟨h1, h2, h3⟩ := hv N hN3 c ⟨hc1, hc2, adm⟩ t ht l hl0 hlτ r hr0 z z'
        ⟨s₀, hs₀, hvis⟩
      set W := min (2 * Λ) (Λ * (A + 2) * (r + u)) with hW
      have hW0 : 0 ≤ W := le_min (by positivity) (by positivity)
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖F s‖ ≤ S.indicator (fun _ => 4 * W / r ^ 2) s := by
        intro s hs
        by_cases hsS : s ∈ S
        · rw [Set.indicator_of_mem hsS]
          refine (hF s hs).trans ?_
          have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
            ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
          have hQ4 := (shellKernel_le hχ hc1 hω hc2 hN1 k (c.relPos t s z z')).1
            (by simpa using (show ‖c.relPos t s z z'‖ ≤ 2 * r from hsS))
          have hψ1 : ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ 2 * Λ := by
            have a1 := adm.psi.bound _ hmem (c.pathAt t s z)
            have a2 := adm.psi.bound _ hmem (c.pathAt t s z')
            have := norm_sub_le (c.ψ (t + s) (c.pathAt t s z)) (c.ψ (t + s) (c.pathAt t s z'))
            have : Ψ ≤ Λ := le_abs_self _
            linarith
          have hψ2 : ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤
              Λ * (A + 2) * (r + u) := by
            refine (psi_lipschitz adm.psi hmem _ _).trans ?_
            have hz : ‖c.pathAt t s z - c.pathAt t s z'‖ ≤ (A + 2) * (r + u) := by
              rw [Prod.norm_def]
              have e1 : ‖(c.pathAt t s z - c.pathAt t s z').1‖ ≤ 2 * r := hsS
              have e2 : ‖(c.pathAt t s z - c.pathAt t s z').2‖ ≤ u + A * (r + u) := by
                have g1 := h2 s hs
                have : (c.pathAt t s z - c.pathAt t s z').2 = c.relVel t s z z' := rfl
                rw [this]
                have g2 : ‖c.relVel t s z z'‖ ≤ ‖c.relVel t s z z' - (z.2 - z'.2)‖ + u := by
                  have := norm_le_norm_add_norm_sub' (c.relVel t s z z') (z.2 - z'.2)
                  linarith
                have g3 : C₃ * l * (r + l * u) ≤ A * (r + u) := by
                  have : C₃ ≤ A := le_abs_self _
                  have hlu : l * (r + l * u) ≤ r + u := by
                    have : 0 ≤ l * u := by positivity
                    nlinarith
                  calc C₃ * l * (r + l * u) = C₃ * (l * (r + l * u)) := by ring
                    _ ≤ A * (l * (r + l * u)) :=
                        mul_le_mul_of_nonneg_right this (by positivity)
                    _ ≤ A * (r + u) := mul_le_mul_of_nonneg_left hlu hA0
                linarith
              refine max_le ?_ ?_ <;> nlinarith
            show Λ * _ ≤ _
            calc Λ * ‖c.pathAt t s z - c.pathAt t s z'‖ ≤ Λ * ((A + 2) * (r + u)) :=
                  mul_le_mul_of_nonneg_left hz hΛ0
              _ = _ := by ring
          have hψ : ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ W :=
            le_min hψ1 hψ2
          have hhs : ‖h s‖ ≤ ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ *
              ‖c.shellKernel N k (c.relPos t s z z')‖ := norm_inner_le_norm _ _
          calc ‖h s‖ ≤ _ := hhs
            _ ≤ W * (4 / r ^ 2) := mul_le_mul hψ hQ4 (norm_nonneg _) hW0
            _ = 4 * W / r ^ 2 := by ring
        · rw [Set.indicator_of_notMem hsS]
          refine (hF s hs).trans ?_
          have hQ0 := (shellKernel_le hχ hc1 hω hc2 hN1 k (c.relPos t s z z')).2
            (by simpa [hS] using hsS)
          have : h s = 0 := by
            show inner ℝ _ (c.shellKernel N k (c.relPos t s z z')) = 0
            rw [hQ0, inner_zero_right]
          rw [this]; simp
      have hmain := norm_intervalIntegral_le_indicator hl0 S hSm F hpt
      -- measure bound
      have hsub : S ∩ Set.Ioc 0 l ⊆
          {s : ℝ | s ∈ Set.Icc (0 : ℝ) l ∧ ‖c.relPos t s z z'‖ ≤ 2 * r} :=
        fun s hs => ⟨⟨hs.2.1.le, hs.2.2⟩, hs.1⟩
      have hv1 : (volume (S ∩ Set.Ioc 0 l)).toReal ≤ 1 := by
        have : volume (S ∩ Set.Ioc 0 l) ≤ ENNReal.ofReal 1 :=
          (measure_mono Set.inter_subset_right).trans
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal (by linarith))
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) this
      have hv2 : r ≤ u → (volume (S ∩ Set.Ioc 0 l)).toReal ≤ A * r / u := by
        intro hru
        have hu1 : 0 < u := hr0.trans_le hru
        have hle : C₃ * r / u ≤ A * r / u :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hr0.le) hu1.le
        have := ((measure_mono hsub).trans (h3 hru)).trans (ENNReal.ofReal_le_ofReal hle)
        exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (mul_nonneg hA0 hr0.le) hu0) this
      have hv0 : 0 ≤ (volume (S ∩ Set.Ioc 0 l)).toReal := ENNReal.toReal_nonneg
      have harith := caps_P_arith hΛ0 hA0 hr0 hr4 hu0 hv0 hv1 hv2 hW0 (min_le_left _ _)
        (min_le_right _ _) hU0 angleBr_le (fun h => angleBr_le_two_mul h) (fun h => angleBr_le_two h)
      refine hmain.trans ?_
      rw [show 4 * W / r ^ 2 * (volume (S ∩ Set.Ioc 0 l)).toReal =
          4 * W * (volume (S ∩ Set.Ioc 0 l)).toReal / r ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hr0 hr0, harith, hr0]
    · push_neg at hex
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖F s‖ ≤ S.indicator (fun _ => (0 : ℝ)) s := by
        intro s hs
        have hsS : s ∉ S := fun hh => absurd hh (not_le.2 (hex s hs))
        rw [Set.indicator_of_notMem hsS]
        refine (hF s hs).trans ?_
        have hQ0 := (shellKernel_le hχ hc1 hω hc2 hN1 k (c.relPos t s z z')).2 (hex s hs)
        have : h s = 0 := by
          show inner ℝ _ (c.shellKernel N k (c.relPos t s z z')) = 0
          rw [hQ0, inner_zero_right]
        rw [this]; simp
      have := norm_intervalIntegral_le_indicator hl0 S hSm F hpt
      have h0 : ‖∫ s in (0 : ℝ)..l, F s‖ ≤ 0 := by simpa using this
      exact h0.trans hCpos
  have k1 := key (fun s => (1 - s / l) * h s) (by
    intro s hs
    rw [norm_mul]
    have : ‖(1 - s / l)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1 hl0.le
      constructor <;> linarith
    calc ‖(1 - s / l)‖ * ‖h s‖ ≤ 1 * ‖h s‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖h s‖ := one_mul _)
  have k2 := key h (fun s _ => le_rfl)
  have e1 : c.primPUncQ (c.shellKernel N k) N l t z z' =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, (1 - s / l) * h s := rfl
  have e2 : c.primBUncQ (c.shellKernel N k) N l t z z' =
      ((N : ℝ) * l)⁻¹ * ∫ s in (0 : ℝ)..l, h s := rfl
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hNpos),
    abs_of_pos (inv_pos.2 (mul_pos hNpos hl0))]
  have : l * ((↑N * l)⁻¹ * |∫ s in (0 : ℝ)..l, h s|) = (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, h s| := by
    field_simp
  rw [this]
  rw [Real.norm_eq_abs] at k1 k2
  have hfin : (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, (1 - s / l) * h s| +
      (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, h s| ≤ (N : ℝ)⁻¹ * (2 * (40 * Λ * (A + 2) ^ 2 / (r * U))) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hNpos.le)
  refine hfin.trans (le_of_eq ?_)
  field_simp
  ring

/-- Clause 2 of `eq:caps`: `|g^l_unc| ≲ l/(N r²)`.  Remaining (route changed): do NOT use the chain
rule (`K_ε` has a kink at `|x| = ε`, so `K_shell` is not `C¹` there).  Plan: `‖gradient F‖ ≤ L` if `F`
is `L`-Lipschitz near the point (`norm_fderiv_le_of_lipschitz`; junk value `0` otherwise); show
`v ↦ P_unc(z_v, z')` is `C l/(N r²)`-Lipschitz by (a) Gronwall (as in `visit_core`)
`‖x_s(v) - x_s(v')‖ ≤ 2 s ‖v - v'‖`, `‖v_s(v) - v_s(v')‖ ≤ 2 ‖v - v'‖` for `L s² ≤ 1/4`,
(b) `K_shell` is `C r⁻³`-Lipschitz (`maxCutoffKernel_isCutoffKernel` and the `χ` factors),
(c) `visit_projection` for both `v, v'` to bound the visit sets, as in `caps_P` (shared lemmas
`shellKernel_le`, `norm_intervalIntegral_le_indicator`, `psi_lipschitz`, `caps_P_arith` are above).
`dvFlow_approx` is not applicable: it needs `G` jointly `C¹` with `‖∇_x G‖ ≤ L` for all `t`, whereas
`IsClassicalVPSolution` gives only continuity of `∇_x E` and `VPBounds` holds only on `[-1, T+1]`. -/
theorem caps_g :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2) := by
  sorry

/-- Clause 3 of `eq:caps`: for `l = τ`, `|g^τ_unc| ≲ τ/(N r² ⟨u⟩)`.  Remaining: as clause 2, with the
visit duration `≲ r/|u|` for `|u| ≥ r` gaining `1/⟨u⟩` (the arithmetic of `caps_P_arith`). -/
theorem caps_g_tau :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      (l = tauScale N → ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2 * angleBr (z.2 - z'.2))) := by
  sorry

/-- Clause 4 of `eq:caps`: centring cost `|P - P_unc| + l|B - B_unc| ≲ l r/N`.  Remaining: (i) bound
`|Π₁h(z')|, |Π₂h(z)|, |∫Π₂h dμ| ≤ C r` using `|ψ| ≤ Ψ`, `|Q_k| ≤ 4 r⁻²·1_{|x|≤2r}` (`shellKernel_le`),
`ρ_t ≤ C ∫ e^{-c'|v|}` (`VPBounds.decay`), `vol B_{2r} ≲ r³`, via
`integral_withDensity_eq_integral_toReal_smul` and Fubini on `Pos × Pos`; (ii) integrability in `s` of
`s ↦ UQ(…)(z_s, z'_s)` (strong measurability of the parametric integrals from joint continuity of `f`,
`ψ` and of the path, `StronglyMeasurable.integral_prod_right`), needed for `∫ a - ∫ b = ∫ (a - b)`;
(iii) the `norm_intervalIntegral_le_indicator`-type bound with constant `3 C r`. -/
theorem caps_centre :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBQ (c.shellKernel N k) N l t z z' -
            c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ * l * shellScale N k / N := by
  sorry

/-- Clause 5 of `eq:caps` (REVIEW_FINDINGS F24'): `‖∇_v(P - P_unc)‖ ≲ l r/N`.  Remaining: as clause 2
(Lipschitz route, no chain rule) for `v ↦ P - P_unc`: the centring terms are
`∫ K_shell(x_s(v) - y) A(y) dy` with `A` Lipschitz (`∇ log f`, `∇ψ` bounds); rewrite as
`∫ K_shell(w) (A(x_s(v) - w) - A(x_s(v') - w)) dw`, bounded by
`Lip(A) ‖x_s(v) - x_s(v')‖ ∫|K_shell| ≲ s ‖v - v'‖ r` (no derivative of `K_shell` needed). -/
theorem caps_centre_grad :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      ‖gradV (fun y y' => c.primPQ (c.shellKernel N k) N l t y y' -
          c.primPUncQ (c.shellKernel N k) N l t y y') z z'‖ ≤
        C₄ * l * shellScale N k / N := by
  sorry

/-- **`eq:caps`** (A.S4.4; R4.4.4). -/
theorem caps_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      |c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ / (N * shellScale N k * angleBr (z.2 - z'.2)) ∧
      ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2) ∧
      (l = tauScale N → ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2 * angleBr (z.2 - z'.2))) ∧
      |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBQ (c.shellKernel N k) N l t z z' -
            c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ * l * shellScale N k / N ∧
      ‖gradV (fun y y' => c.primPQ (c.shellKernel N k) N l t y y' -
          c.primPUncQ (c.shellKernel N k) N l t y y') z z'‖ ≤
        C₄ * l * shellScale N k / N := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C1, N1, h1⟩ := caps_P χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C2, N2, h2⟩ := caps_g χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C3, N3, h3⟩ := caps_g_tau χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C4, N4, h4⟩ := caps_centre χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C5, N5, h5⟩ := caps_centre_grad χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨max C1 (max C2 (max C3 (max C4 C5))), max 1 (max N1 (max N2 (max N3 (max N4 N5)))),
    ?_⟩
  intro N hN c hc t ht l hl k hk z z'
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hNa, hNb, hNc, hNd, hNe⟩ := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlpos : 0 < l := by
    rcases hl with rfl | rfl
    · exact Real.rpow_pos_of_pos hNpos _
    · exact Real.rpow_pos_of_pos hNpos _
  have hr : 0 < shellScale N k := by
    unfold shellScale
    have : 0 < shortCutoff N := Real.rpow_pos_of_pos hNpos _
    positivity
  have hu : 0 < angleBr (z.2 - z'.2) := by unfold angleBr; positivity
  have m1 : C1 ≤ max C1 (max C2 (max C3 (max C4 C5))) := le_max_left _ _
  have m2 : C2 ≤ max C1 (max C2 (max C3 (max C4 C5))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have m3 : C3 ≤ max C1 (max C2 (max C3 (max C4 C5))) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have m4 : C4 ≤ max C1 (max C2 (max C3 (max C4 C5))) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have m5 : C5 ≤ max C1 (max C2 (max C3 (max C4 C5))) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  set Cm := max C1 (max C2 (max C3 (max C4 C5)))
  have g1 := h1 N hNa c hc t ht l hl k hk z z'
  have g2 := h2 N hNb c hc t ht l hl k hk z z'
  have g3 := h3 N hNc c hc t ht l hl k hk z z'
  have g4 := h4 N hNd c hc t ht l hl k hk z z'
  have g5 := h5 N hNe c hc t ht l hl k hk z z'
  have hN0 : (0 : ℝ) ≤ N := hNpos.le
  refine ⟨g1.trans ?_, g2.trans ?_, fun hl' => (g3 hl').trans ?_, g4.trans ?_, g5.trans ?_⟩
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · gcongr

/-- **Crude sup bound on the full `g^l`** (REVIEW_FINDINGS F24'): `‖g^l_{zz'}‖ ≤ N^κ` for
`l ∈ {m, τ}`, used for the deterministic bounds on the bad colourings.
Remaining (sorry): `‖∇_v F‖ ≤ Lip(F)` (`gradient` is `0` if not differentiable), so it suffices that
`v ↦ P^l(z_v, z')` is `N^κ`-Lipschitz: `K^τ` is `ε⁻³`-Lipschitz and bounded by `ε⁻²`, hence `U^{K^τ}`
is Lipschitz in the first phase variable (`ψ` Lipschitz by `bound_fderiv`, `μ` a probability measure),
and the characteristic is `e^{C'}`-Lipschitz in the initial point (`timedepFlow_lipschitz_in_initial`
with the field Lipschitz constant from `VPBounds`), `l ≤ τ ≤ 1`. -/
theorem gP_crude_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z z' : Phase,
      ‖c.gP N l t z z'‖ ≤ (N : ℝ) ^ κ := by
  sorry

end CoulombCutoff
