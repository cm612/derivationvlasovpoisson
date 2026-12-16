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

Gradient bounds (clauses 2, 3, 5 and `gP_crude_bound`) go through `norm_gradient_le_of_lip`
(`‖∇F(v₀)‖ ≤ L` if `F` is `L`-Lipschitz at `v₀`), never the chain rule through the kink of `K_ε`.

Main declarations: `shellScale`, `shellCount`, `AvgCtx.shellKernel`, `shellKernel_sum`,
`caps_g_lip`, `caps_bound`, `gP_crude_bound`.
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

/-! ### Clauses 2-3 (`caps_g`, `caps_g_tau`): the Lipschitz route

`‖∇_v F‖ ≤ L` as soon as `‖F v - F v₀‖ ≤ L ‖v - v₀‖` near `v₀` (`norm_gradient_le_of_lip`; the
gradient is `0` where `F` is not differentiable), so no chain rule through the kink of `K_ε` is
needed.  `caps_g_lip` is the analytic core; `caps_g_arith`, `caps_g_tau_arith` the arithmetic. -/

/-- `‖∇F(x₀)‖ ≤ L` when `‖F x - F x₀‖ ≤ L ‖x - x₀‖` near `x₀` (`norm_fderiv_le_of_lip'`; the
gradient is the Riesz image of `fderiv`, an isometry). -/
theorem norm_gradient_le_of_lip {f : Pos → ℝ} {x₀ : Pos} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ᶠ x in nhds x₀, ‖f x - f x₀‖ ≤ L * ‖x - x₀‖) : ‖gradient f x₀‖ ≤ L := by
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lip' ℝ hL hlip

/-- Derivatives of the two components of the path `s ↦ z_s = φ_{t+s,t}(w)`. -/
theorem AvgCtx.pathAt_hasDerivAt {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ)
    (t : ℝ) (w : Phase) (s : ℝ) :
    HasDerivAt (fun s => (c.pathAt t s w).1) (c.pathAt t s w).2 s ∧
      HasDerivAt (fun s => (c.pathAt t s w).2)
        (selfField c.ω c.f (t + s) (c.pathAt t s w).1) s := by
  have h0 : HasDerivAt (fun s => c.pathAt t s w)
      ((c.pathAt t s w).2, selfField c.ω c.f (t + s) (c.pathAt t s w).1) s := by
    have := HasDerivAt.comp_const_add t s (adm.char.deriv t w (t + s))
    simpa [AvgCtx.pathAt] using this
  have h1 : HasDerivAt (Prod.fst ∘ fun s => c.pathAt t s w) (c.pathAt t s w).2 s :=
    HasFDerivAt.comp_hasDerivAt s (hasFDerivAt_fst (𝕜 := ℝ)) h0
  have h2 : HasDerivAt (Prod.snd ∘ fun s => c.pathAt t s w)
      (selfField c.ω c.f (t + s) (c.pathAt t s w).1) s :=
    HasFDerivAt.comp_hasDerivAt s (hasFDerivAt_snd (𝕜 := ℝ)) h0
  exact ⟨h1, h2⟩

/-- Lipschitz dependence of the path on the initial velocity (Gronwall through `visit_core`, the
field being `|C|`-Lipschitz by `VPBounds`): for `|C| l² ≤ 1/4` and `s ∈ [0,l]`,
`‖x_s(v) - x_s(w')‖ ≤ 2 l ‖v - w'‖` and `‖v_s(v) - v_s(w')‖ ≤ 2 ‖v - w'‖`. -/
theorem AvgCtx.pathAt_sub_le_of_vel {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hLl : |C| * l ^ 2 ≤ 1 / 4) (x v w' : Pos) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) l) :
    ‖(c.pathAt t s (x, v)).1 - (c.pathAt t s (x, w')).1‖ ≤ 2 * l * ‖v - w'‖ ∧
      ‖(c.pathAt t s (x, v)).2 - (c.pathAt t s (x, w')).2‖ ≤ 2 * ‖v - w'‖ := by
  have hRd : ∀ s, HasDerivAt (fun s => (c.pathAt t s (x, v)).1 - (c.pathAt t s (x, w')).1)
      ((c.pathAt t s (x, v)).2 - (c.pathAt t s (x, w')).2) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt adm t _ s).1.sub (AvgCtx.pathAt_hasDerivAt adm t _ s).1
  have hWd : ∀ s, HasDerivAt (fun s => (c.pathAt t s (x, v)).2 - (c.pathAt t s (x, w')).2)
      (selfField c.ω c.f (t + s) (c.pathAt t s (x, v)).1 -
        selfField c.ω c.f (t + s) (c.pathAt t s (x, w')).1) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt adm t _ s).2.sub (AvgCtx.pathAt_hasDerivAt adm t _ s).2
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖selfField c.ω c.f (t + s) (c.pathAt t s (x, v)).1 -
        selfField c.ω c.f (t + s) (c.pathAt t s (x, w')).1‖ ≤
      |C| * ‖(c.pathAt t s (x, v)).1 - (c.pathAt t s (x, w')).1‖ := by
    intro s hs
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    exact field_lipschitz_of_vpBounds (adm.bounds _ hmem) _ _
  obtain ⟨m, hm1, hm2, hm3, -⟩ := visit_core _ _ _ |C| l (abs_nonneg _) hl0 hLl hRd hWd hD
  have h0 : ∀ w : Phase, c.pathAt t 0 w = w := fun w => by simp [AvgCtx.pathAt, adm.char.self]
  simp only [h0, sub_self, norm_zero, zero_add] at hm2 hm3
  have hd0 : 0 ≤ ‖v - w'‖ := norm_nonneg _
  have hC0 : 0 ≤ |C| := abs_nonneg _
  refine ⟨(hm1 s hs).trans (by linarith), ?_⟩
  have g1 := hm3 s hs
  have g2 := norm_le_norm_add_norm_sub' ((c.pathAt t s (x, v)).2 - (c.pathAt t s (x, w')).2) (v - w')
  have g3 : |C| * l * m ≤ |C| * l * (2 * (l * ‖v - w'‖)) :=
    mul_le_mul_of_nonneg_left hm2 (mul_nonneg hC0 hl0)
  have g4 : |C| * l * (2 * (l * ‖v - w'‖)) ≤ ‖v - w'‖ := by
    have : |C| * l * (2 * (l * ‖v - w'‖)) = 2 * (|C| * l ^ 2) * ‖v - w'‖ := by ring
    rw [this]; nlinarith
  linarith

/-- `‖Q_k(x)‖ ≤ 4 r_k⁻²` everywhere (from `shellKernel_le`). -/
theorem shellKernel_norm_le {c : AvgCtx} {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (hc : c.χ = χ)
    {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (x : Pos) : ‖c.shellKernel N k x‖ ≤ 4 / shellScale N k ^ 2 := by
  have h := shellKernel_le hχ hc hω hcω hN k x
  by_cases hx : ‖x‖ ≤ 2 * shellScale N k
  · exact h.1 hx
  · rw [h.2 (not_le.1 hx), norm_zero]; have := shellScale_pos hN k; positivity

/-- `r_k ≤ 4 τ` for `k ≤ shellCount N` (as in `shellScale_le_four`). -/
theorem shellScale_le_four_tau {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ shellCount N) :
    shellScale N k ≤ 4 * tauScale N := by
  have hε := shortCutoff_pos hN
  have hτ := tauScale_pos hN
  have hτ1 := tauScale_le_one hN
  have hε1 := shortCutoff_le_one hN
  have hετ : shortCutoff N ≤ tauScale N :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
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
      have : (2 : ℝ) ^ (shellCount N) * shortCutoff N ≤
          (2 * tauScale N / shortCutoff N * 2 ^ (1 : ℝ)) * shortCutoff N :=
        mul_le_mul_of_nonneg_right h2.le hε.le
      refine this.trans (le_of_eq ?_)
      rw [Real.rpow_one]; field_simp; ring
    calc (2 : ℝ) ^ k * shortCutoff N ≤ 2 ^ (shellCount N) * shortCutoff N :=
          mul_le_mul_of_nonneg_right h1 hε.le
      _ ≤ 4 * tauScale N := h3
  · push_neg at h0
    have : shellCount N = 0 := Nat.ceil_eq_zero.2 h0.le
    have hk0 : k = 0 := by omega
    subst hk0
    have h4 : 2 * tauScale N / shortCutoff N < 1 := by
      by_contra hcon
      push_neg at hcon
      exact absurd (Real.logb_nonneg (by norm_num) hcon) (not_le.2 h0)
    rw [div_lt_one hε] at h4
    linarith

/-- `χ` is Lipschitz: `χ'` is continuous with support in `[1,2]`. -/
theorem profile_lipschitz {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a b, |χ a - χ b| ≤ M * |a - b| := by
  have hd : Differentiable ℝ χ := hχ.contDiff.differentiable (by norm_num)
  have hcont : Continuous (deriv χ) := hχ.contDiff.continuous_deriv (by norm_num)
  have hzero : ∀ x ∉ Set.Icc (1 : ℝ) 2, deriv χ x = 0 := by
    intro x hx
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · have : χ =ᶠ[nhds x] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds hx] with y hy using hχ.eq_one y (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have : χ =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using hχ.eq_zero y (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  have hcs : HasCompactSupport (deriv χ) := HasCompactSupport.intro isCompact_Icc hzero
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max M 0, le_max_right _ _, fun a b => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := χ) (s := Set.univ) (C := max M 0)
    (fun x _ => hd x) (fun x _ => (hM x).trans (le_max_left _ _)) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- `x ↦ χ(|x|/ρ)` is `M/ρ`-Lipschitz. -/
theorem radial_profile_lip {χ : ℝ → ℝ} {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (h : ∀ a b, |χ a - χ b| ≤ M * |a - b|) (x y : Pos) :
    |χ (‖x‖ / ρ) - χ (‖y‖ / ρ)| ≤ M / ρ * ‖x - y‖ := by
  refine (h _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hρ, mul_div_assoc', div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hM) hρ.le

/-- Product rule for Lipschitz bounds, scalar times vector. -/
theorem smul_lip_bound {φ : Pos → ℝ} {K : Pos → Pos} {A B D : ℝ} (hφ : ∀ x, |φ x| ≤ 1)
    (hφl : ∀ x y, |φ x - φ y| ≤ A * ‖x - y‖) (hK : ∀ x, ‖K x‖ ≤ B)
    (hKl : ∀ x y, ‖K x - K y‖ ≤ D * ‖x - y‖) (x y : Pos) :
    ‖φ x • K x - φ y • K y‖ ≤ (A * B + D) * ‖x - y‖ := by
  have e : φ x • K x - φ y • K y = (φ x - φ y) • K x + φ y • (K x - K y) := by
    rw [sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |φ x - φ y| * ‖K x‖ ≤ A * ‖x - y‖ * B :=
    mul_le_mul (hφl x y) (hK x) (norm_nonneg _) ((abs_nonneg _).trans (hφl x y))
  have h2 : |φ y| * ‖K x - K y‖ ≤ 1 * (D * ‖x - y‖) :=
    mul_le_mul (hφ y) (hKl x y) (norm_nonneg _) zero_le_one
  nlinarith

/-- `‖K_ρ(x)‖ ≤ ρ⁻²`. -/
theorem maxCutoffKernel_norm_le {ω ρ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hρ : 0 < ρ) (x : Pos) :
    ‖maxCutoffKernel ω ρ x‖ ≤ 1 / ρ ^ 2 := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  have hm : 0 < max ‖x‖ ρ := lt_of_lt_of_le hρ (le_max_right _ _)
  unfold maxCutoffKernel
  rw [norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul, abs_of_pos (by positivity)]
  calc (max ‖x‖ ρ ^ 3)⁻¹ * ‖x‖ ≤ (max ‖x‖ ρ ^ 3)⁻¹ * max ‖x‖ ρ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    _ = 1 / (max ‖x‖ ρ) ^ 2 := by field_simp
    _ ≤ 1 / ρ ^ 2 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hρ.le (le_max_right _ _) 2)

/-- Product rule for Lipschitz bounds of two functions bounded by `1`. -/
theorem mul_lip_bound {a b : Pos → ℝ} {A B : ℝ} (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (hal : ∀ x y, |a x - a y| ≤ A * ‖x - y‖) (hbl : ∀ x y, |b x - b y| ≤ B * ‖x - y‖)
    (x y : Pos) : |a x * b x - a y * b y| ≤ (A + B) * ‖x - y‖ := by
  have e : a x * b x - a y * b y = (a x - a y) * b x + a y * (b x - b y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |a x - a y| * |b x| ≤ A * ‖x - y‖ * 1 :=
    mul_le_mul (hal x y) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (hal x y))
  have h2 : |a y| * |b x - b y| ≤ 1 * (B * ‖x - y‖) :=
    mul_le_mul (ha y) (hbl x y) (abs_nonneg _) zero_le_one
  nlinarith

/-- Lipschitz bound of `φ • K_ρ` with `|φ| ≤ 1`, `φ` `7M/r`-Lipschitz, `ρ ≥ r/2`. -/
theorem shell_lip_of_repr {Q : Pos → Pos} {φ : Pos → ℝ} {ω ρ r M C₀ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hr : 0 < r) (hρ : r / 2 ≤ ρ)
    (hrep : ∀ x, Q x = φ x • maxCutoffKernel ω ρ x) (hφ : ∀ x, |φ x| ≤ 1)
    (hφl : ∀ x y, |φ x - φ y| ≤ 7 * M / r * ‖x - y‖)
    (hKl : ∀ x y, ‖maxCutoffKernel ω ρ x - maxCutoffKernel ω ρ y‖ ≤ C₀ * (ρ ^ 3)⁻¹ * ‖x - y‖)
    (x y : Pos) : ‖Q x - Q y‖ ≤ (28 * M + 8 * |C₀|) / r ^ 3 * ‖x - y‖ := by
  have hρ0 : 0 < ρ := by linarith
  rw [hrep, hrep]
  have hKb : ∀ x, ‖maxCutoffKernel ω ρ x‖ ≤ 4 / r ^ 2 := fun x =>
    (maxCutoffKernel_norm_le hω hρ0 x).trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  refine (smul_lip_bound hφ hφl hKb hKl x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hinv : (ρ ^ 3)⁻¹ ≤ 8 / r ^ 3 := by
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hρ 3)).trans (le_of_eq ?_)
    field_simp; ring
  have h1 : C₀ * (ρ ^ 3)⁻¹ ≤ |C₀| * (8 / r ^ 3) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hinv (abs_nonneg _))
  have h2 : 7 * M / r * (4 / r ^ 2) = 28 * M / r ^ 3 := by field_simp; ring
  rw [h2]
  calc 28 * M / r ^ 3 + C₀ * (ρ ^ 3)⁻¹ ≤ 28 * M / r ^ 3 + |C₀| * (8 / r ^ 3) := by linarith
    _ = _ := by ring

/-- The shell kernel is `L_Q r_k⁻³`-Lipschitz, `L_Q` depending only on `χ`.
Proof: `Q_k = φ_k • maxCutoffKernel ω ρ_k` with `ρ_0 = ε`, `ρ_k = r_{k-1}` (`k ≥ 1`; where
`φ_k ≠ 0`, `|x| ≥ r_{k-1} ≥ ε`, so `K_ε(x) = K_{ρ_k}(x)`), `φ_k(x) = (χ(|x|/r_k) - χ(|x|/r_{k-1}))
χ(|x|/τ)` (`φ_0 = χ(|x|/ε) χ(|x|/τ)`); `‖φ_k‖ ≤ 1`, `φ_k` is `3M/r_{k-1}`-Lipschitz with
`M = sup|χ'|` (`profile_lipschitz`, `r_k ≤ 4τ`); `K_ρ` is `4ρ⁻³`-Lipschitz
(`maxCutoffKernel_isCutoffKernel`) and bounded by `ρ⁻²`; product rule for Lipschitz bounds. -/
theorem shellKernel_lipschitz {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) :
    ∃ LQ : ℝ, 0 ≤ LQ ∧ ∀ c : AvgCtx, c.χ = χ → ∀ ω ∈ ({1, -1} : Set ℝ), c.ω = ω →
      ∀ N : ℕ, 1 ≤ N → ∀ k : ℕ, k ≤ shellCount N → ∀ x y : Pos,
        ‖c.shellKernel N k x - c.shellKernel N k y‖ ≤ LQ / shellScale N k ^ 3 * ‖x - y‖ := by
  obtain ⟨M, hM0, hM⟩ := profile_lipschitz hχ
  obtain ⟨C₀, hC₀⟩ := maxCutoffKernel_isCutoffKernel
  refine ⟨28 * M + 8 * |C₀|, by positivity, ?_⟩
  intro c hc ω hω hcω N hN k hk
  subst hc hcω
  have hε := shortCutoff_pos hN
  have hτ := tauScale_pos hN
  have hr := shellScale_pos hN k
  have hrτ := shellScale_le_four_tau hN hk
  have h01 : ∀ s, |c.χ s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (profile_nonneg hχ _)]; exact profile_le_one hχ _
  have hbl : ∀ x y, |c.χ (‖x‖ / tauScale N) - c.χ (‖y‖ / tauScale N)| ≤
      4 * M / shellScale N k * ‖x - y‖ := fun x y =>
    (radial_profile_lip hM0 hτ hM x y).trans (mul_le_mul_of_nonneg_right
      (by rw [div_le_div_iff₀ hτ hr]; nlinarith) (norm_nonneg _))
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hr0 : shellScale N 0 = shortCutoff N := by simp [shellScale]
    refine shell_lip_of_repr (φ := fun x => c.χ (‖x‖ / shellScale N 0) * c.χ (‖x‖ / tauScale N))
      hω hr (by rw [hr0]; linarith) (fun x => ?_) (fun x => ?_) (fun x y => ?_)
      (hC₀ c.ω hω _ hε).lipschitz
    · simp only [AvgCtx.shellKernel, AvgCtx.Ktau, ↓reduceIte, smul_smul]
    · rw [abs_mul]; exact (mul_le_mul (h01 _) (h01 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · refine (mul_lip_bound (fun x => h01 _) (fun x => h01 _)
        (radial_profile_lip hM0 hr hM) hbl x y).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hr.le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    have hsj := shellScale_succ N j
    have hrj := shellScale_pos hN j
    have hεj : shortCutoff N ≤ shellScale N j := by
      unfold shellScale
      exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
    refine shell_lip_of_repr (ρ := shellScale N j)
      (φ := fun x => (c.χ (‖x‖ / shellScale N (j + 1)) - c.χ (‖x‖ / shellScale N j)) *
        c.χ (‖x‖ / tauScale N))
      hω hr (by rw [Nat.succ_eq_add_one, hsj]; linarith) (fun x => ?_) (fun x => ?_)
      (fun x y => ?_) (hC₀ c.ω hω _ hrj).lipschitz
    · simp only [AvgCtx.shellKernel, AvgCtx.Ktau, Nat.succ_ne_zero, ↓reduceIte,
        Nat.succ_eq_add_one, Nat.add_sub_cancel, smul_smul]
      by_cases hx : ‖x‖ ≤ shellScale N j
      · have e1 : c.χ (‖x‖ / shellScale N j) = 1 :=
          hχ.eq_one _ ((div_le_one hrj).2 hx)
        have e2 : c.χ (‖x‖ / shellScale N (j + 1)) = 1 :=
          hχ.eq_one _ ((div_le_one (shellScale_pos hN _)).2 (by linarith))
        rw [e1, e2]; simp
      · push_neg at hx
        congr 1
        unfold maxCutoffKernel
        rw [max_eq_left (by linarith), max_eq_left hx.le]
    · rw [abs_mul]
      refine (mul_le_mul ?_ (h01 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [abs_le]
      have := profile_nonneg hχ (‖x‖ / shellScale N (j + 1))
      have := profile_nonneg hχ (‖x‖ / shellScale N j)
      have := profile_le_one hχ (‖x‖ / shellScale N (j + 1))
      have := profile_le_one hχ (‖x‖ / shellScale N j)
      constructor <;> linarith
    · have ha : ∀ x : Pos, |c.χ (‖x‖ / shellScale N (j + 1)) - c.χ (‖x‖ / shellScale N j)| ≤ 1 := by
        intro x
        rw [abs_le]
        have := profile_nonneg hχ (‖x‖ / shellScale N (j + 1))
        have := profile_nonneg hχ (‖x‖ / shellScale N j)
        have := profile_le_one hχ (‖x‖ / shellScale N (j + 1))
        have := profile_le_one hχ (‖x‖ / shellScale N j)
        constructor <;> linarith
      have hal : ∀ x y : Pos, |(c.χ (‖x‖ / shellScale N (j + 1)) - c.χ (‖x‖ / shellScale N j)) -
          (c.χ (‖y‖ / shellScale N (j + 1)) - c.χ (‖y‖ / shellScale N j))| ≤
          3 * M / shellScale N (j + 1) * ‖x - y‖ := by
        intro x y
        have g1 := radial_profile_lip hM0 (shellScale_pos hN (j + 1)) hM x y
        have g2 := radial_profile_lip hM0 hrj hM x y
        have e : M / shellScale N j = 2 * M / shellScale N (j + 1) := by
          rw [hsj]; field_simp
        rw [e] at g2
        have : 3 * M / shellScale N (j + 1) * ‖x - y‖ =
            M / shellScale N (j + 1) * ‖x - y‖ + 2 * M / shellScale N (j + 1) * ‖x - y‖ := by ring
        rw [this]
        refine le_trans (le_of_eq (by ring_nf)) ((abs_sub _ _).trans (add_le_add g1 g2))
      refine (mul_lip_bound ha (fun x => h01 _) hal hbl x y).trans
        (mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _))
      simp only [Nat.succ_eq_add_one]; ring

/-- Continuity in `s` of `ψ_{t+s}(w_s)` on `[0, l]` (joint continuity of `ψ` on `[-1,T+1] × Phase`). -/
theorem AvgCtx.continuousOn_psi_path {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl1 : l ≤ 1) (w : Phase) :
    ContinuousOn (fun s => c.ψ (t + s) (c.pathAt t s w)) (Set.Icc 0 l) := by
  have h1 : Continuous fun s => (t + s, c.pathAt t s w) :=
    (continuous_const.add continuous_id).prodMk (AvgCtx.continuous_pathAt adm t w)
  refine (adm.psi.continuousOn.comp h1.continuousOn ?_ :)
  intro s hs
  exact ⟨⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩, Set.mem_univ _⟩

/-- Interval integrability of `s ↦ (1 - s/l) h^Q_{t+s}(z_s, z'_s)` on `[0,l]` for continuous `Q`. -/
theorem AvgCtx.intervalIntegrable_hQ_path {c : AvgCtx} {T c' C Ψ : ℝ}
    (adm : c.Admissible T c' C Ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) (z z' : Phase) :
    IntervalIntegrable
      (fun s => (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z')) volume 0 l := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hl0]
  have hp1 := AvgCtx.continuousOn_psi_path adm ht hl1 z
  have hp2 := AvgCtx.continuousOn_psi_path adm ht hl1 z'
  have hR : Continuous fun s => (c.pathAt t s z).1 - (c.pathAt t s z').1 :=
    (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z)).sub
      (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z'))
  refine ContinuousOn.mul (by fun_prop) ?_
  exact (hp1.sub hp2).inner (hQc.comp hR).continuousOn

/-- Splitting `h(a, b) - h(a', b)` (first variable moved) into a `ψ` part and a `Q` part. -/
theorem hQ_sub_first (ψ : Phase → Pos) (Q : Pos → Pos) (a a' b : Phase) :
    hQ ψ Q a b - hQ ψ Q a' b = inner ℝ (ψ a - ψ a') (Q (a.1 - b.1)) +
      inner ℝ (ψ a' - ψ b) (Q (a.1 - b.1) - Q (a'.1 - b.1)) := by
  simp only [hQ, inner_sub_left, inner_sub_right]; ring

/-- On a visit the two values of `ψ` differ by `≤ min(2Λ, Λ(A+2)(r+|u|))`, `Λ = |Ψ|`, given
`‖a - b‖ ≤ (A+2)(r+|u|)` componentwise. -/
theorem psi_visit_le {T Ψ : ℝ} {ψ : ℝ → Phase → Pos} (h : IsBoundedC1Family T Ψ ψ) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (-1 : ℝ) (T + 1)) {a b : Phase} {r u A : ℝ}
    (h1 : ‖a.1 - b.1‖ ≤ (A + 2) * (r + u)) (h2 : ‖a.2 - b.2‖ ≤ (A + 2) * (r + u)) :
    ‖ψ σ a - ψ σ b‖ ≤ min (2 * |Ψ|) (|Ψ| * (A + 2) * (r + u)) := by
  refine le_min ?_ ?_
  · have a1 := h.bound σ hσ a
    have a2 := h.bound σ hσ b
    have := norm_sub_le (ψ σ a) (ψ σ b)
    have : Ψ ≤ |Ψ| := le_abs_self _
    linarith
  · refine (psi_lipschitz h hσ a b).trans ?_
    have : ‖a - b‖ ≤ (A + 2) * (r + u) := by
      rw [Prod.norm_def]; exact max_le h1 h2
    calc |Ψ| * ‖a - b‖ ≤ |Ψ| * ((A + 2) * (r + u)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring

/-- **Core of clauses 2-3**: local Lipschitz bound of `v ↦ P^l_unc((x, v), z')` at `v₀ = z.2`.
For `‖v - v₀‖ < r/2`: `|P_unc(v) - P_unc(v₀)| ≤ N⁻¹ (8Λ/r² + 2 L_Q l W/r³) V ‖v - v₀‖`, where
`V = |{s ∈ (0,l] : |R_s| ≤ 3r}|` (`≤ l`, and `≤ A r/|u|` if `|u| ≥ r` by `visit_projection` with
`Cv = 3`) and `W = min(2Λ, Λ(A+2)(r+|u|))` bounds `|ψ(z_s) - ψ(z'_s)|` on visits.  Proof: split
`h(z_s(v)) - h(z_s(v₀))` by `hQ_sub_first`; the `ψ` part is `≤ Λ·2‖v-v₀‖·4/r²`
(`pathAt_sub_le_of_vel`, `psi_lipschitz`, `shellKernel_norm_le`), the kernel part is
`≤ W·(L_Q/r³)·2l‖v-v₀‖` (`shellKernel_lipschitz`); both vanish off `|R_s(v₀)| ≤ 3r` since
`|R_s(v) - R_s(v₀)| ≤ 2l‖v-v₀‖ ≤ r`. -/
theorem caps_g_lip :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ A LQ : ℝ, 0 ≤ A ∧ 0 ≤ LQ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx,
    c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      ∃ V W : ℝ, 0 ≤ V ∧ V ≤ l ∧
        (shellScale N k ≤ ‖z.2 - z'.2‖ → V ≤ A * shellScale N k / ‖z.2 - z'.2‖) ∧
        0 ≤ W ∧ W ≤ 2 * |Ψ| ∧ W ≤ |Ψ| * (A + 2) * (shellScale N k + ‖z.2 - z'.2‖) ∧
        ∀ᶠ v in nhds z.2,
          ‖c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
              c.primPUncQ (c.shellKernel N k) N l t (z.1, z.2) z'‖ ≤
            (N : ℝ)⁻¹ * ((8 * |Ψ| / shellScale N k ^ 2 +
              2 * LQ * l * W / shellScale N k ^ 3) * V) * ‖v - z.2‖ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₃, N₃, hv⟩ := visit_projection χ hχ ω hω T hT c' hc' C Ψ 3 (by norm_num)
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernel_lipschitz hχ
  obtain ⟨N₄, hN₄⟩ := tauScale_eventually_le (1 / (4 * (|C| + 1))) (by positivity)
  refine ⟨|C₃| + 1, LQ, by positivity, hLQ0, max (max N₃ N₄) 1, ?_⟩
  intro N hN c hc t ht l hl k hk z z'
  have hA0 : 0 ≤ |C₃| + 1 := by positivity
  have hΛ0 : 0 ≤ |Ψ| := abs_nonneg _
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc0 := hc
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
  have hLl : |C| * l ^ 2 ≤ 1 / 4 := by
    have h1 : l ≤ 1 / (4 * (|C| + 1)) := hlτ.trans (hN₄ N hN4)
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 ≤ |C| := abs_nonneg _
    have : l ^ 2 ≤ l := by nlinarith
    nlinarith
  set r := shellScale N k with hr
  have hr0 : 0 < r := shellScale_pos hN1 k
  set u := ‖z.2 - z'.2‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have hQb : ∀ x, ‖c.shellKernel N k x‖ ≤ 4 / r ^ 2 := shellKernel_norm_le hχ hc1 hω hc2 hN1 k
  have hQl : ∀ x y, ‖c.shellKernel N k x - c.shellKernel N k y‖ ≤ LQ / r ^ 3 * ‖x - y‖ :=
    hLQ c hc1 ω hω hc2 N hN1 k hk
  have hQc : Continuous (c.shellKernel N k) :=
    (LipschitzWith.of_dist_le' (K := LQ / r ^ 3) (fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact hQl x y)).continuous
  have hRcont : Continuous fun s => c.relPos t s z z' :=
    (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z)).sub
      (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z'))
  set S : Set ℝ := {s | ‖c.relPos t s z z'‖ ≤ 3 * r} with hS
  have hSm : MeasurableSet S := (isClosed_le hRcont.norm continuous_const).measurableSet
  set V := (volume (S ∩ Set.Ioc 0 l)).toReal with hV
  set W := min (2 * |Ψ|) (|Ψ| * (|C₃| + 1 + 2) * (r + u)) with hW
  have hW0 : 0 ≤ W := le_min (by positivity) (by positivity)
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hV1 : V ≤ l := by
    have : volume (S ∩ Set.Ioc 0 l) ≤ ENNReal.ofReal l :=
      (measure_mono Set.inter_subset_right).trans (by rw [Real.volume_Ioc, sub_zero])
    exact ENNReal.toReal_le_of_le_ofReal hl0.le this
  have hV2 : r ≤ u → V ≤ (|C₃| + 1) * r / u := by
    intro hru
    have hu1 : 0 < u := hr0.trans_le hru
    by_cases hex : ∃ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ 3 * r
    · obtain ⟨-, -, h3⟩ := hv N hN3 c hc0 t ht l hl0 hlτ r hr0 z z' hex
      have hsub : S ∩ Set.Ioc 0 l ⊆
          {s : ℝ | s ∈ Set.Icc (0 : ℝ) l ∧ ‖c.relPos t s z z'‖ ≤ 3 * r} :=
        fun s hs => ⟨⟨hs.2.1.le, hs.2.2⟩, hs.1⟩
      have hle : C₃ * r / u ≤ (|C₃| + 1) * r / u := by
        apply div_le_div_of_nonneg_right _ hu1.le
        have : C₃ ≤ |C₃| + 1 := (le_abs_self _).trans (by linarith)
        exact mul_le_mul_of_nonneg_right this hr0.le
      have := ((measure_mono hsub).trans (h3 hru)).trans (ENNReal.ofReal_le_ofReal hle)
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
    · push_neg at hex
      have : S ∩ Set.Ioc 0 l = ∅ := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hsS hs
        exact absurd hsS (not_le.2 (hex s ⟨hs.1.le, hs.2⟩))
      rw [hV, this, measure_empty, ENNReal.toReal_zero]; positivity
  -- `ψ` on visits
  have hψW : ∀ s ∈ Set.Icc (0 : ℝ) l, s ∈ S →
      ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ W := by
    intro s hs hsS
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    obtain ⟨-, h2, -⟩ := hv N hN3 c hc0 t ht l hl0 hlτ r hr0 z z' ⟨s, hs, hsS⟩
    have e3 : (|C₃| + 1 + 2) * (r + u) = |C₃| * (r + u) + 3 * (r + u) := by ring
    have hCr : 0 ≤ |C₃| * (r + u) := by positivity
    refine psi_visit_le adm.psi hmem ?_ ?_
    · have : ‖c.relPos t s z z'‖ ≤ 3 * r := hsS
      show ‖c.relPos t s z z'‖ ≤ _
      linarith
    · have g1 := h2 s hs
      have g2 : ‖c.relVel t s z z'‖ ≤ ‖c.relVel t s z z' - (z.2 - z'.2)‖ + u := by
        have := norm_le_norm_add_norm_sub' (c.relVel t s z z') (z.2 - z'.2)
        linarith
      have g3 : C₃ * l * (r + l * u) ≤ |C₃| * (r + u) := by
        have hlu : l * (r + l * u) ≤ r + u := by
          have : 0 ≤ l * u := by positivity
          nlinarith
        calc C₃ * l * (r + l * u) = C₃ * (l * (r + l * u)) := by ring
          _ ≤ |C₃| * (l * (r + l * u)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C₃| * (r + u) := mul_le_mul_of_nonneg_left hlu (abs_nonneg _)
      show ‖c.relVel t s z z'‖ ≤ _
      linarith
  refine ⟨V, W, hV0, hV1, hV2, hW0, min_le_left _ _, min_le_right _ _, ?_⟩
  -- the local Lipschitz bound
  have hball : Metric.ball z.2 (r / 2) ∈ nhds z.2 := Metric.ball_mem_nhds _ (by positivity)
  refine Filter.eventually_of_mem hball (fun v hv => ?_)
  have hvd : ‖v - z.2‖ ≤ r / 2 := by rw [Metric.mem_ball, dist_eq_norm] at hv; exact hv.le
  have hd0 : 0 ≤ ‖v - z.2‖ := norm_nonneg _
  rw [Prod.mk.eta]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Phase → ℝ, ∀ s w, G s w =
      hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s w) (c.pathAt t s z') := ⟨_, fun _ _ => rfl⟩
  have hpd : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1‖ ≤ 2 * l * ‖v - z.2‖ ∧
      ‖(c.pathAt t s (z.1, v)).2 - (c.pathAt t s z).2‖ ≤ 2 * ‖v - z.2‖ := by
    intro s hs
    have := AvgCtx.pathAt_sub_le_of_vel adm ht hl0.le hl1 hLl z.1 v z.2 hs
    rwa [Prod.mk.eta] at this
  set M := 8 * |Ψ| / r ^ 2 + 2 * LQ * l * W / r ^ 3 with hM
  have hM0 : 0 ≤ M := add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hLQ0) hl0.le) hW0) (by positivity))
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖(1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z‖ ≤ S.indicator (fun _ => M * ‖v - z.2‖) s := by
    intro s hs
    obtain ⟨hp1, hp2⟩ := hpd s hs
    have h2l : 2 * l * ‖v - z.2‖ ≤ r := by nlinarith
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1 hl0.le
      constructor <;> linarith
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hG, hG]
    by_cases hsS : s ∈ S
    · rw [Set.indicator_of_mem hsS]
      have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
        ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      have t1 : ‖c.ψ (t + s) (c.pathAt t s (z.1, v)) - c.ψ (t + s) (c.pathAt t s z)‖ ≤
          |Ψ| * (2 * ‖v - z.2‖) := by
        refine (psi_lipschitz adm.psi hmem _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
        rw [Prod.norm_def]
        refine max_le ?_ hp2
        have : 2 * l * ‖v - z.2‖ ≤ 2 * ‖v - z.2‖ := by nlinarith
        exact hp1.trans this
      have t2 := hψW s hs hsS
      have t3 := hQb ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)
      have t4 := hQl ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)
        ((c.pathAt t s z).1 - (c.pathAt t s z').1)
      have hRR : (c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1 -
          ((c.pathAt t s z).1 - (c.pathAt t s z').1) =
          (c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1 := by abel
      rw [hRR] at t4
      have t5 : LQ / r ^ 3 * ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1‖ ≤
          LQ / r ^ 3 * (2 * l * ‖v - z.2‖) :=
        mul_le_mul_of_nonneg_left hp1 (div_nonneg hLQ0 (by positivity))
      have hbound : |hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s (z.1, v)) (c.pathAt t s z') -
          hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s z) (c.pathAt t s z')| ≤
          M * ‖v - z.2‖ := by
        rw [hQ_sub_first]
        refine (abs_add_le _ _).trans ?_
        have e1 := abs_real_inner_le_norm
          (c.ψ (t + s) (c.pathAt t s (z.1, v)) - c.ψ (t + s) (c.pathAt t s z))
          (c.shellKernel N k ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1))
        have e2 := abs_real_inner_le_norm
          (c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z'))
          (c.shellKernel N k ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1) -
            c.shellKernel N k ((c.pathAt t s z).1 - (c.pathAt t s z').1))
        have f1 := mul_le_mul t1 t3 (norm_nonneg _) (by positivity)
        have f2 := mul_le_mul t2 (t4.trans t5) (norm_nonneg _) hW0
        have : |Ψ| * (2 * ‖v - z.2‖) * (4 / r ^ 2) + W * (LQ / r ^ 3 * (2 * l * ‖v - z.2‖)) =
            M * ‖v - z.2‖ := by rw [hM]; ring
        linarith
      calc |1 - s / l| * |_| ≤ 1 * (M * ‖v - z.2‖) :=
            mul_le_mul hcoef hbound (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [Set.indicator_of_notMem hsS]
      have hfar : 3 * r < ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖ := not_le.1 hsS
      have hfar' : 2 * r < ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1‖ := by
        have h1 := norm_sub_norm_le ((c.pathAt t s z).1 - (c.pathAt t s z').1)
          ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)
        have e : ‖(c.pathAt t s z).1 - (c.pathAt t s z').1 -
            ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)‖ =
            ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1‖ := by
          rw [← norm_neg]; congr 1; abel
        linarith
      have q1 := (shellKernel_le hχ hc1 hω hc2 hN1 k _).2 hfar'
      have q2 := (shellKernel_le hχ hc1 hω hc2 hN1 k _).2
        (by linarith : 2 * r < ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖)
      simp only [hQ, q1, q2, inner_zero_right, sub_self, abs_zero, mul_zero, le_refl]
  have hint1 : IntervalIntegrable (fun s => (1 - s / l) * G s (z.1, v)) volume 0 l := by
    simp only [hG]; exact AvgCtx.intervalIntegrable_hQ_path adm ht hl0.le hl1 hQc _ z'
  have hint2 : IntervalIntegrable (fun s => (1 - s / l) * G s z) volume 0 l := by
    simp only [hG]; exact AvgCtx.intervalIntegrable_hQ_path adm ht hl0.le hl1 hQc _ z'
  have hmain := norm_intervalIntegral_le_indicator hl0 S hSm _ hpt
  have e : c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
      c.primPUncQ (c.shellKernel N k) N l t z z' =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, ((1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z) := by
    rw [intervalIntegral.integral_sub hint1 hint2]
    simp only [AvgCtx.primPUncQ, hG]
    ring
  rw [e, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
  calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, ((1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z)‖ ≤
        (N : ℝ)⁻¹ * (M * ‖v - z.2‖ * V) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

/-- Arithmetic of `caps_g`: with `W V ≤ 10 Λ (A+2)² r` (`caps_P_arith` with `U = 1`) and `V ≤ l`. -/
theorem caps_g_arith {Λ A LQ r u l V W N : ℝ} (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (hLQ : 0 ≤ LQ)
    (hr : 0 < r) (hr4 : r ≤ 4) (hu : 0 ≤ u) (hl : 0 < l) (hl1 : l ≤ 1) (hN : 0 < N)
    (hV0 : 0 ≤ V) (hV1 : V ≤ l) (hV2 : r ≤ u → V ≤ A * r / u) (hW0 : 0 ≤ W) (hW1 : W ≤ 2 * Λ)
    (hW2 : W ≤ Λ * (A + 2) * (r + u)) :
    N⁻¹ * ((8 * Λ / r ^ 2 + 2 * LQ * l * W / r ^ 3) * V) ≤
      (8 * Λ + 20 * LQ * Λ * (A + 2) ^ 2) * l / (N * r ^ 2) := by
  have h1 := caps_P_arith hΛ hA hr hr4 hu hV0 (hV1.trans hl1) hV2 hW0 hW1 hW2 le_rfl
    (by linarith) (fun h => by linarith) (fun _ => le_of_lt one_lt_two)
  have h2 : W * V ≤ 10 * Λ * (A + 2) ^ 2 * r := by linarith
  have key : (8 * Λ / r ^ 2 + 2 * LQ * l * W / r ^ 3) * V =
      (8 * Λ * V * r + 2 * LQ * l * (W * V)) / r ^ 3 := by field_simp
  rw [key]
  calc N⁻¹ * ((8 * Λ * V * r + 2 * LQ * l * (W * V)) / r ^ 3) ≤
        N⁻¹ * ((8 * Λ * l * r + 2 * LQ * l * (10 * Λ * (A + 2) ^ 2 * r)) / r ^ 3) := by
        gcongr
    _ = (8 * Λ + 20 * LQ * Λ * (A + 2) ^ 2) * l / (N * r ^ 2) := by field_simp; ring

/-- Arithmetic of `caps_g_tau`: `V ⟨u⟩ ≤ (8A+5) τ` (cases `|u| < r`; `r ≤ |u| ≤ 1`; `|u| ≥ 1`
with `V ≤ A r/|u|`, `r ≤ 4τ`). -/
theorem caps_g_tau_VU {A r u τ V U : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hr4 : r ≤ 4) (hrτ : r ≤ 4 * τ)
    (_hu : 0 ≤ u) (hV0 : 0 ≤ V) (hV1 : V ≤ τ) (hV2 : r ≤ u → V ≤ A * r / u) (hU1 : U ≤ 1 + u)
    (hU2 : 1 ≤ u → U ≤ 2 * u) (hU3 : u ≤ 1 → U ≤ 2) (hU0 : 1 ≤ U) :
    V * U ≤ (8 * A + 5) * τ := by
  have hτ : 0 ≤ τ := hV0.trans hV1
  rcases lt_or_ge u r with h | h
  · have : U ≤ 5 := by linarith
    calc V * U ≤ τ * 5 := mul_le_mul hV1 this (by linarith) hτ
      _ ≤ (8 * A + 5) * τ := by nlinarith
  · rcases le_total u 1 with h1 | h1
    · calc V * U ≤ τ * 2 := mul_le_mul hV1 (hU3 h1) (by linarith) hτ
        _ ≤ (8 * A + 5) * τ := by nlinarith
    · have hu0 : 0 < u := by linarith
      have hv := hV2 h
      have hvu : V * u ≤ A * r := by rw [le_div_iff₀ hu0] at hv; exact hv
      calc V * U ≤ V * (2 * u) := mul_le_mul_of_nonneg_left (hU2 h1) hV0
        _ = 2 * (V * u) := by ring
        _ ≤ 2 * (A * r) := by linarith
        _ ≤ (8 * A + 5) * τ := by nlinarith

/-- Arithmetic of `caps_g_tau`: `caps_P_arith` (with `U = ⟨u⟩`) and `caps_g_tau_VU`. -/
theorem caps_g_tau_arith {Λ A LQ r u τ V W N U : ℝ} (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (hLQ : 0 ≤ LQ)
    (hr : 0 < r) (hr4 : r ≤ 4) (hrτ : r ≤ 4 * τ) (hu : 0 ≤ u) (hτ1 : τ ≤ 1) (hN : 0 < N)
    (hV0 : 0 ≤ V) (hV1 : V ≤ τ) (hV2 : r ≤ u → V ≤ A * r / u) (hW0 : 0 ≤ W) (hW1 : W ≤ 2 * Λ)
    (hW2 : W ≤ Λ * (A + 2) * (r + u)) (hU0 : 1 ≤ U) (hU1 : U ≤ 1 + u)
    (hU2 : 1 ≤ u → U ≤ 2 * u) (hU3 : u ≤ 1 → U ≤ 2) :
    N⁻¹ * ((8 * Λ / r ^ 2 + 2 * LQ * τ * W / r ^ 3) * V) ≤
      (8 * Λ * (8 * A + 5) + 20 * LQ * Λ * (A + 2) ^ 2) * τ / (N * r ^ 2 * U) := by
  have h1 := caps_P_arith hΛ hA hr hr4 hu hV0 (hV1.trans hτ1) hV2 hW0 hW1 hW2 hU0 hU1 hU2 hU3
  have h2 : W * V * U ≤ 10 * Λ * (A + 2) ^ 2 * r := by linarith
  have h3 := caps_g_tau_VU hA hr hr4 hrτ hu hV0 hV1 hV2 hU1 hU2 hU3 hU0
  have hU : 0 < U := by linarith
  have key : (8 * Λ / r ^ 2 + 2 * LQ * τ * W / r ^ 3) * V =
      (8 * Λ * (V * U) * r + 2 * LQ * τ * (W * V * U)) / (r ^ 3 * U) := by field_simp
  rw [key]
  calc N⁻¹ * ((8 * Λ * (V * U) * r + 2 * LQ * τ * (W * V * U)) / (r ^ 3 * U)) ≤
        N⁻¹ * ((8 * Λ * ((8 * A + 5) * τ) * r + 2 * LQ * τ * (10 * Λ * (A + 2) ^ 2 * r)) /
          (r ^ 3 * U)) := by
        have hτ0 : 0 ≤ τ := hV0.trans hV1
        gcongr
    _ = (8 * Λ * (8 * A + 5) + 20 * LQ * Λ * (A + 2) ^ 2) * τ / (N * r ^ 2 * U) := by
        field_simp; ring

/-- Clause 2 of `eq:caps`: `|g^l_unc| ≲ l/(N r²)`.  Proof: `norm_gradient_le_of_lip` (no chain
rule: `K_ε` has a kink at `|x| = ε`) with the local Lipschitz bound `caps_g_lip` and the arithmetic
`caps_g_arith` (`W V ≲ r`, `V ≤ l`). -/
theorem caps_g :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨A, LQ, hA0, hLQ0, N₀, h⟩ := caps_g_lip χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨8 * |Ψ| + 20 * LQ * |Ψ| * (A + 2) ^ 2, max N₀ 1, ?_⟩
  intro N hN c hc t ht l hl k hk z z'
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨V, W, hV0, hV1, hV2, hW0, hW1, hW2, hev⟩ := h N hN0 c hc t ht l hl k hk z z'
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hl1 : l ≤ 1 := by
    rcases hl with rfl | rfl
    · exact (mScale_le_tauScale hN1).trans (tauScale_le_one hN1)
    · exact tauScale_le_one hN1
  have harith := caps_g_arith (abs_nonneg Ψ) hA0 hLQ0 (shellScale_pos hN1 k)
    (shellScale_le_four hN1 hk) (norm_nonneg (z.2 - z'.2)) hl0 hl1 hNpos hV0 hV1 hV2 hW0 hW1 hW2
  have hC0 : 0 ≤ 8 * |Ψ| + 20 * LQ * |Ψ| * (A + 2) ^ 2 :=
    add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLQ0) (abs_nonneg _)) (sq_nonneg _))
  have hC : 0 ≤ (8 * |Ψ| + 20 * LQ * |Ψ| * (A + 2) ^ 2) * l / (N * shellScale N k ^ 2) :=
    div_nonneg (mul_nonneg hC0 hl0.le) (by positivity)
  unfold gradV
  refine norm_gradient_le_of_lip hC ?_
  filter_upwards [hev] with v hv
  exact hv.trans (mul_le_mul_of_nonneg_right harith (norm_nonneg _))

/-- Clause 3 of `eq:caps`: for `l = τ`, `|g^τ_unc| ≲ τ/(N r² ⟨u⟩)`.  Proof: as `caps_g`, with
`caps_g_tau_arith` (`W V ⟨u⟩ ≲ r` from `caps_P_arith`, `V ⟨u⟩ ≲ τ` from `r ≤ 4τ`). -/
theorem caps_g_tau :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      (l = tauScale N → ‖gradV (c.primPUncQ (c.shellKernel N k) N l t) z z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2 * angleBr (z.2 - z'.2))) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨A, LQ, hA0, hLQ0, N₀, h⟩ := caps_g_lip χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨8 * |Ψ| * (8 * A + 5) + 20 * LQ * |Ψ| * (A + 2) ^ 2, max N₀ 1, ?_⟩
  intro N hN c hc t ht l hl k hk z z' hlτ
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨V, W, hV0, hV1, hV2, hW0, hW1, hW2, hev⟩ := h N hN0 c hc t ht l hl k hk z z'
  subst hlτ
  have harith := caps_g_tau_arith (abs_nonneg Ψ) hA0 hLQ0 (shellScale_pos hN1 k)
    (shellScale_le_four hN1 hk) (shellScale_le_four_tau hN1 hk) (norm_nonneg (z.2 - z'.2))
    (tauScale_le_one hN1) hNpos hV0 hV1 hV2 hW0 hW1 hW2 (one_le_angleBr _) angleBr_le
    (fun h => angleBr_le_two_mul h) (fun h => angleBr_le_two h)
  have hC0 : 0 ≤ 8 * |Ψ| * (8 * A + 5) + 20 * LQ * |Ψ| * (A + 2) ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLQ0) (abs_nonneg _)) (sq_nonneg _))
  have hU := one_le_angleBr (z.2 - z'.2)
  have hC : 0 ≤ (8 * |Ψ| * (8 * A + 5) + 20 * LQ * |Ψ| * (A + 2) ^ 2) * tauScale N /
      (N * shellScale N k ^ 2 * angleBr (z.2 - z'.2)) :=
    div_nonneg (mul_nonneg hC0 (tauScale_pos hN1).le)
      (mul_nonneg (by positivity) (by linarith))
  unfold gradV
  refine norm_gradient_le_of_lip hC ?_
  filter_upwards [hev] with v hv
  exact hv.trans (mul_le_mul_of_nonneg_right harith (norm_nonneg _))

/-- Interval integrability of `s ↦ h^Q_{t+s}(z_s, z'_s)` on `[0,l]` for continuous `Q`. -/
theorem AvgCtx.intervalIntegrable_hQ_path' {c : AvgCtx} {T c' C Ψ : ℝ}
    (adm : c.Admissible T c' C Ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) (z z' : Phase) :
    IntervalIntegrable (fun s => hQ (c.ψ (t + s)) Q (c.pathAt t s z) (c.pathAt t s z')) volume 0 l := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hl0]
  have hp1 := AvgCtx.continuousOn_psi_path adm ht hl1 z
  have hp2 := AvgCtx.continuousOn_psi_path adm ht hl1 z'
  have hR : Continuous fun s => (c.pathAt t s z).1 - (c.pathAt t s z').1 :=
    (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z)).sub
      (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z'))
  exact (hp1.sub hp2).inner (hQc.comp hR).continuousOn

/-- The shell kernel is continuous (from `shellKernel_lipschitz`). -/
theorem shellKernel_continuous {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {c : AvgCtx} (hc : c.χ = χ)
    {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) {N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    (hk : k ≤ shellCount N) : Continuous (c.shellKernel N k) := by
  obtain ⟨LQ, -, hLQ⟩ := shellKernel_lipschitz hχ
  exact (LipschitzWith.of_dist_le' (K := LQ / shellScale N k ^ 3) (fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact hLQ c hc ω hω hcω N hN k hk x y)).continuous

/-! ### Clauses 4-5 (`caps_centre`, `caps_centre_grad`): the centring terms

`U - h = -Π₁h(z') - Π₂h(z) + ∫Π₂h dμ`; each term integrates `ψ`-differences against
`Q_k(x - y) dμ(y, w)`, of size `≲ ∫|Q_k(x - y)| ρ(y) dy ≲ r⁻² ‖ρ‖_∞ r³ = r` (`shell_mass_le`).
Only `Π₂h(z_s)` depends on the first velocity (`UQ_sub_hQ_sub_first`), and it is `≲ r`-Lipschitz
(`projSecond_shell_lip`). -/

/-- `μ_σ = f_σ dz` is a probability measure under `VPBounds`.
Hint: `f_σ` is integrable since `∫ f_σ = 1 ≠ 0` (`integral_undef`); then
`μ univ = ∫⁻ ofReal f = ofReal (∫ f) = 1` (`withDensity_apply`,
`ofReal_integral_eq_lintegral_ofReal`, `f > 0`). -/
theorem vlasovMeasure_isProbability {ω : ℝ} {f : ℝ → Phase → ℝ} {σ c' C : ℝ}
    (h : VPBounds ω f σ c' C) : IsProbabilityMeasure (vlasovMeasure f σ) := by
  sorry

/-- Mass of a shell under `μ_σ`: `∫ ‖Q(x - y)‖ dμ_σ(y, w) ≤ C_m r` for `|Q| ≤ 4 r⁻²` supported in
`B_{2r}`, `C_m` depending on `c', C`.  Hint: bound the integrand by
`4 r⁻² 1_{closedBall x (2r)}(y)`, pass to lintegrals with density `f_σ(y,w) ≤ |C| e^{-c'|w|}`
(`decay`), Tonelli on `Pos × Pos` (`lintegral_prod`, `volume = volume.prod volume`),
`∫⁻ e^{-c'|w|} dw < ∞` on `ℝ³` (e.g. `e^{-c'|w|} ≤ ∏ᵢ e^{-c'|wᵢ|/√3}` and `integral_exp_neg_abs`-type
1D bounds, or polar coordinates), `volume (closedBall x (2r)) = ofReal ((2r)³) · vol B₁`
(`Measure.addHaar_closedBall`). -/
theorem shell_mass_le {c' C : ℝ} (hc' : 0 < c') :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C →
      ∀ (Q : Pos → Pos) (r : ℝ), 0 < r → Continuous Q → (∀ x, ‖Q x‖ ≤ 4 / r ^ 2) →
      (∀ x, 2 * r < ‖x‖ → Q x = 0) →
      ∀ x : Pos, ∫ w, ‖Q (x - w.1)‖ ∂(vlasovMeasure f σ) ≤ Cm * r := by
  sorry

/-- The centring terms at one time: `|U^Q_σ(a,b) - h^Q_σ(a,b)| ≤ C_c |Λ| r`.
Hint: `U - h = -Π₁h(b) - Π₂h(a) + ∫ Π₂h dμ` (unfold `UQ`, `projFirst`, `projSecond`);
`|Π₂h(a)| ≤ ∫ |h(a,w)| dμ ≤ 2|Λ| ∫ ‖Q(a.1 - w.1)‖ dμ ≤ 2|Λ| C_m r`
(`norm_integral_le_integral_norm`, `abs_real_inner_le_norm`, `integral_mono_of_nonneg`,
`shell_mass_le`); `Π₁h(b)` likewise with `x ↦ Q(-x)` (`‖Q(w.1 - b.1)‖ = ‖Q(-(b.1 - w.1))‖`);
`|∫Π₂h dμ| ≤ 2|Λ| C_m r` as `μ` is a probability (`vlasovMeasure_isProbability`); `C_c = 6 C_m`. -/
theorem centring_le {c' C : ℝ} (hc' : 0 < c') :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C →
      ∀ (ψ : Phase → Pos) (Λ : ℝ), Continuous ψ → (∀ z, ‖ψ z‖ ≤ Λ) →
      ∀ (Q : Pos → Pos) (r : ℝ), 0 < r → Continuous Q → (∀ x, ‖Q x‖ ≤ 4 / r ^ 2) →
      (∀ x, 2 * r < ‖x‖ → Q x = 0) → ∀ a b : Phase,
        |UQ (vlasovMeasure f σ) ψ Q a b - hQ ψ Q a b| ≤ Cc * |Λ| * r := by
  sorry

/-- Interval integrability of `s ↦ U^Q_{t+s}(z_s, z'_s)` on `[0,l]` for continuous bounded `Q`.
Hint: it is bounded by `4 |Ψ| B` (`μ_{t+s}` a probability, `vlasovMeasure_isProbability`), so it
suffices that it is a.e.-strongly measurable on `Ioc 0 l`.  `h` is continuous
(`intervalIntegrable_hQ_path'`); each of `Π₁h(z'_s)`, `Π₂h(z_s)`, `∫Π₂h dμ_{t+s}` is
`s ↦ ∫ G(s, w) f(t+s, w) dw` (`integral_withDensity_eq_integral_toReal_smul`) with `G` jointly
continuous once `s` is clamped to `[0,l]` (`Set.projIcc`; `ψ` is jointly continuous on
`[-1,T+1] × Phase`, `f` is `C¹`, the path is continuous), hence strongly measurable in `s`
(`StronglyMeasurable.integral_prod_right`; twice for the double integral). -/
theorem AvgCtx.intervalIntegrable_Ukernel_path {c : AvgCtx} {T c' C Ψ : ℝ}
    (adm : c.Admissible T c' C Ψ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) {Q : Pos → Pos} (hQc : Continuous Q) (hQb : ∃ B, ∀ x, ‖Q x‖ ≤ B)
    (z z' : Phase) :
    IntervalIntegrable (fun s => c.Ukernel Q (t + s) (c.pathAt t s z) (c.pathAt t s z'))
      volume 0 l := by
  sorry

/-- `(U - h)(a, b) - (U - h)(a', b) = -(Π₂h(a) - Π₂h(a'))`: only `Π₂h` depends on the first
variable. -/
theorem UQ_sub_hQ_sub_first (μ : Measure Phase) (ψ : Phase → Pos) (Q : Pos → Pos)
    (a a' b : Phase) :
    (UQ μ ψ Q a b - hQ ψ Q a b) - (UQ μ ψ Q a' b - hQ ψ Q a' b) =
      -(projSecond μ (hQ ψ Q) a - projSecond μ (hQ ψ Q) a') := by
  simp only [UQ]; ring

/-- `x`-Lipschitz bound of the density: `|f_σ(x,w) - f_σ(y,w)| ≤ C² e^{-c'|w|} ‖x - y‖`.
Hint: `f = exp(log f)` (`f > 0`, `logContDiff`), so `∂_x f = f ∂_x log f` with
`‖∂_x log f‖ ≤ ‖fderiv log f‖ ≤ C` (`grad_log_le`) and `f ≤ C e^{-c'|w|}` on the segment
(`decay`, `w` fixed); mean value inequality `Convex.norm_image_sub_le_of_norm_fderiv_le` for
`x ↦ f_σ(x,w)` (`C ≥ 0` from `pos`, `decay`). -/
theorem density_lip_x {ω : ℝ} {f : ℝ → Phase → ℝ} {σ c' C : ℝ} (h : VPBounds ω f σ c' C)
    (x y w : Pos) : |f σ (x, w) - f σ (y, w)| ≤ C ^ 2 * Real.exp (-(c' * ‖w‖)) * ‖x - y‖ := by
  sorry

/-- Translation part of the Lipschitz bound of `Π₂h`: for `‖p‖ ≤ Λ`,
`|∫ ⟨p - ψ(w), Q(x - w.1) - Q(x' - w.1)⟩ dμ_σ(w)| ≤ C_x |Λ| r ‖x - x'‖` (no derivative of `Q`).
Hint: with density `f_σ` and Fubini on `Pos × Pos`, substitute `y = x - w.1` resp. `y = x' - w.1`
(translation/reflection invariance of `volume` on `Pos`): the integral is
`∫ ⟨Q(y), A(x - y) - A(x' - y)⟩ dy` with `A(y) = ∫ (p - ψ(y,w)) f_σ(y,w) dw`; `A` is
`(|Λ| |C| + 2|Λ| C²) I`-Lipschitz (`ψ` Lipschitz from the `fderiv` bound, `density_lip_x`,
`f ≤ |C| e^{-c'|w|}`, `I = ∫ e^{-c'|w|} dw`); `∫ ‖Q‖ ≤ 4 r⁻² vol B_{2r} ≲ r`. -/
theorem projSecond_x_part_le {c' C : ℝ} (hc' : 0 < c') :
    ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C →
      ∀ (ψ : Phase → Pos) (Λ : ℝ), ContDiff ℝ 1 ψ → (∀ z, ‖ψ z‖ ≤ Λ) →
      (∀ z, ‖fderiv ℝ ψ z‖ ≤ Λ) → ∀ p : Pos, ‖p‖ ≤ Λ →
      ∀ (Q : Pos → Pos) (r : ℝ), 0 < r → Continuous Q → (∀ x, ‖Q x‖ ≤ 4 / r ^ 2) →
      (∀ x, 2 * r < ‖x‖ → Q x = 0) → ∀ x x' : Pos,
        |∫ w, inner ℝ (p - ψ w) (Q (x - w.1) - Q (x' - w.1)) ∂(vlasovMeasure f σ)| ≤
          Cx * |Λ| * r * ‖x - x'‖ := by
  sorry

/-- `Π₂h_σ` is `C_g |Λ| r`-Lipschitz in its phase-space argument.
Hint: `Π₂h(a) - Π₂h(a') = ∫ ⟨ψa - ψa', Q(a.1 - w.1)⟩ dμ + ∫ ⟨ψa' - ψw, Q(a.1 - w.1) - Q(a'.1 - w.1)⟩ dμ`
(`hQ_sub_first` under the integral, `integral_sub`; integrands continuous and bounded, `μ` finite by
`vlasovMeasure_isProbability`); the first is `≤ |Λ| ‖a - a'‖ C_m r` (`ψ` Lipschitz as in
`psi_lipschitz`, `shell_mass_le`), the second `≤ C_x |Λ| r ‖a.1 - a'.1‖`
(`projSecond_x_part_le` with `p = ψ a'`); `C_g = C_m + C_x`. -/
theorem projSecond_shell_lip {c' C : ℝ} (hc' : 0 < c') :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C →
      ∀ (ψ : Phase → Pos) (Λ : ℝ), ContDiff ℝ 1 ψ → (∀ z, ‖ψ z‖ ≤ Λ) →
      (∀ z, ‖fderiv ℝ ψ z‖ ≤ Λ) →
      ∀ (Q : Pos → Pos) (r : ℝ), 0 < r → Continuous Q → (∀ x, ‖Q x‖ ≤ 4 / r ^ 2) →
      (∀ x, 2 * r < ‖x‖ → Q x = 0) → ∀ a a' : Phase,
        |projSecond (vlasovMeasure f σ) (hQ ψ Q) a - projSecond (vlasovMeasure f σ) (hQ ψ Q) a'| ≤
          Cg * |Λ| * r * ‖a - a'‖ := by
  sorry

/-- Clause 4 of `eq:caps`: centring cost `|P - P_unc| + l|B - B_unc| ≲ l r/N`.  Proof: both
differences are time integrals of `U - h` (`intervalIntegrable_Ukernel_path`,
`intervalIntegrable_hQ_path'`), bounded pointwise by `C_c |Ψ| r` (`centring_le`). -/
theorem caps_centre :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| +
          l * |c.primBQ (c.shellKernel N k) N l t z z' -
            c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        C₄ * l * shellScale N k / N := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cc, hCc0, hCc⟩ := centring_le (C := C) hc'
  refine ⟨2 * Cc * |Ψ|, 1, ?_⟩
  intro N hN c hc t ht l hl k hk z z'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN
    · exact tauScale_pos hN
  have hl1 : l ≤ 1 := by
    rcases hl with rfl | rfl
    · exact (mScale_le_tauScale hN).trans (tauScale_le_one hN)
    · exact tauScale_le_one hN
  set r := shellScale N k with hr
  have hr0 : 0 < r := shellScale_pos hN k
  have hQb := shellKernel_norm_le hχ hc1 hω hc2 hN k
  have hQc := shellKernel_continuous hχ hc1 hω hc2 hN hk
  have hQ0 : ∀ x, 2 * r < ‖x‖ → c.shellKernel N k x = 0 := fun x hx =>
    (shellKernel_le hχ hc1 hω hc2 hN k x).2 hx
  obtain ⟨Uf, hUf⟩ : ∃ Uf : ℝ → ℝ, Uf = fun s =>
      c.Ukernel (c.shellKernel N k) (t + s) (c.pathAt t s z) (c.pathAt t s z') := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s =>
      hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s z) (c.pathAt t s z') := ⟨_, rfl⟩
  have hw : ContinuousOn (fun s : ℝ => 1 - s / l) (Set.uIcc 0 l) := by fun_prop
  have iU : IntervalIntegrable Uf volume 0 l := by
    rw [hUf]; exact AvgCtx.intervalIntegrable_Ukernel_path adm ht hl0.le hl1 hQc ⟨_, hQb⟩ z z'
  have iG : IntervalIntegrable G volume 0 l := by
    rw [hG]; exact AvgCtx.intervalIntegrable_hQ_path' adm ht hl0.le hl1 hQc z z'
  have iU' : IntervalIntegrable (fun s => (1 - s / l) * Uf s) volume 0 l := iU.continuousOn_mul hw
  have iG' : IntervalIntegrable (fun s => (1 - s / l) * G s) volume 0 l := iG.continuousOn_mul hw
  have hUG : ∀ s ∈ Set.uIoc (0 : ℝ) l, ‖Uf s - G s‖ ≤ Cc * |Ψ| * r := by
    intro s hs
    rw [Set.uIoc_of_le hl0.le] at hs
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    rw [hUf, hG, Real.norm_eq_abs]
    exact hCc c.ω c.f (t + s) (adm.bounds _ hmem) (c.ψ (t + s)) Ψ
      (adm.psi.contDiff _ hmem).continuous (adm.psi.bound _ hmem) (c.shellKernel N k) r hr0 hQc
      hQb hQ0 (c.pathAt t s z) (c.pathAt t s z')
  have hP : ∀ s ∈ Set.uIoc (0 : ℝ) l, ‖(1 - s / l) * Uf s - (1 - s / l) * G s‖ ≤ Cc * |Ψ| * r := by
    intro s hs
    have h1 := hUG s hs
    rw [Set.uIoc_of_le hl0.le] at hs
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1.le hl0.le
      constructor <;> linarith
    rw [← mul_sub, norm_mul, Real.norm_eq_abs]
    calc |1 - s / l| * ‖Uf s - G s‖ ≤ 1 * (Cc * |Ψ| * r) :=
          mul_le_mul hcoef h1 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have bP := intervalIntegral.norm_integral_le_of_norm_le_const hP
  have bB := intervalIntegral.norm_integral_le_of_norm_le_const hUG
  rw [sub_zero, abs_of_pos hl0, Real.norm_eq_abs] at bP bB
  have eP : c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z' =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, ((1 - s / l) * Uf s - (1 - s / l) * G s) := by
    rw [intervalIntegral.integral_sub iU' iG', hUf, hG]
    simp only [AvgCtx.primPQ, AvgCtx.primPUncQ]
    ring
  have eB : c.primBQ (c.shellKernel N k) N l t z z' - c.primBUncQ (c.shellKernel N k) N l t z z' =
      ((N : ℝ) * l)⁻¹ * ∫ s in (0 : ℝ)..l, (Uf s - G s) := by
    rw [intervalIntegral.integral_sub iU iG, hUf, hG]
    simp only [AvgCtx.primBQ, AvgCtx.primBUncQ]
    ring
  rw [eP, eB, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hNpos),
    abs_of_pos (inv_pos.2 (mul_pos hNpos hl0))]
  have e2 : l * (((N : ℝ) * l)⁻¹ * |∫ s in (0 : ℝ)..l, (Uf s - G s)|) =
      (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, (Uf s - G s)| := by
    field_simp
  rw [e2, ← mul_add]
  calc (N : ℝ)⁻¹ * (|∫ s in (0 : ℝ)..l, ((1 - s / l) * Uf s - (1 - s / l) * G s)| +
        |∫ s in (0 : ℝ)..l, (Uf s - G s)|) ≤
        (N : ℝ)⁻¹ * (Cc * |Ψ| * r * l + Cc * |Ψ| * r * l) := by gcongr
    _ = 2 * Cc * |Ψ| * l * r / N := by field_simp; ring

/-- Clause 5 of `eq:caps` (REVIEW_FINDINGS F24'): `‖∇_v(P - P_unc)‖ ≲ l r/N`.  Proof: Lipschitz
route (`norm_gradient_le_of_lip`); in `(P - P_unc)(z_v) - (P - P_unc)(z)` only `Π₂h(z_s)` changes
(`UQ_sub_hQ_sub_first`), and `Π₂h` is `C_g |Ψ| r`-Lipschitz (`projSecond_shell_lip`, no derivative
of `K_shell`), with `‖z_s(v) - z_s(v₀)‖ ≤ 2‖v - v₀‖` (`pathAt_sub_le_of_vel`). -/
theorem caps_centre_grad :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      ‖gradV (fun y y' => c.primPQ (c.shellKernel N k) N l t y y' -
          c.primPUncQ (c.shellKernel N k) N l t y y') z z'‖ ≤
        C₄ * l * shellScale N k / N := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cg, hCg0, hCg⟩ := projSecond_shell_lip (C := C) hc'
  obtain ⟨N₄, hN₄⟩ := tauScale_eventually_le (1 / (4 * (|C| + 1))) (by positivity)
  refine ⟨2 * Cg * |Ψ|, max N₄ 1, ?_⟩
  intro N hN c hc t ht l hl k hk z z'
  have hN4 : N₄ ≤ N := (le_max_left _ _).trans hN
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
  have hLl : |C| * l ^ 2 ≤ 1 / 4 := by
    have h1 : l ≤ 1 / (4 * (|C| + 1)) := hlτ.trans (hN₄ N hN4)
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 ≤ |C| := abs_nonneg _
    have : l ^ 2 ≤ l := by nlinarith
    nlinarith
  set r := shellScale N k with hr
  have hr0 : 0 < r := shellScale_pos hN1 k
  have hQb := shellKernel_norm_le hχ hc1 hω hc2 hN1 k
  have hQc := shellKernel_continuous hχ hc1 hω hc2 hN1 hk
  have hQ0 : ∀ x, 2 * r < ‖x‖ → c.shellKernel N k x = 0 := fun x hx =>
    (shellKernel_le hχ hc1 hω hc2 hN1 k x).2 hx
  have hK0 : 0 ≤ Cg * |Ψ| * r := mul_nonneg (mul_nonneg hCg0 (abs_nonneg _)) hr0.le
  have hC : 0 ≤ 2 * Cg * |Ψ| * l * r / N := by
    have : 2 * Cg * |Ψ| * l * r = 2 * (Cg * |Ψ| * r) * l := by ring
    rw [this]; positivity
  unfold gradV
  refine norm_gradient_le_of_lip hC (Filter.Eventually.of_forall (fun v => ?_))
  beta_reduce
  rw [Prod.mk.eta]
  obtain ⟨Uf, hUf⟩ : ∃ Uf : ℝ → Phase → ℝ, ∀ s w, Uf s w =
      c.Ukernel (c.shellKernel N k) (t + s) (c.pathAt t s w) (c.pathAt t s z') :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Phase → ℝ, ∀ s w, G s w =
      hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s w) (c.pathAt t s z') :=
    ⟨_, fun _ _ => rfl⟩
  have hw : ContinuousOn (fun s : ℝ => 1 - s / l) (Set.uIcc 0 l) := by fun_prop
  have iU : ∀ w, IntervalIntegrable (fun s => (1 - s / l) * Uf s w) volume 0 l := fun w => by
    simp only [hUf]
    exact (AvgCtx.intervalIntegrable_Ukernel_path adm ht hl0.le hl1 hQc ⟨_, hQb⟩ w
      z').continuousOn_mul hw
  have iG : ∀ w, IntervalIntegrable (fun s => (1 - s / l) * G s w) volume 0 l := fun w => by
    simp only [hG]; exact AvgCtx.intervalIntegrable_hQ_path adm ht hl0.le hl1 hQc w z'
  have e : (c.primPQ (c.shellKernel N k) N l t (z.1, v) z' -
        c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z') -
      (c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z') =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, (((1 - s / l) * Uf s (z.1, v) - (1 - s / l) * G s (z.1, v)) -
        ((1 - s / l) * Uf s z - (1 - s / l) * G s z)) := by
    rw [intervalIntegral.integral_sub ((iU _).sub (iG _)) ((iU _).sub (iG _)),
      intervalIntegral.integral_sub (iU _) (iG _), intervalIntegral.integral_sub (iU _) (iG _)]
    simp only [AvgCtx.primPQ, AvgCtx.primPUncQ, hUf, hG]
    ring
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) l,
      ‖((1 - s / l) * Uf s (z.1, v) - (1 - s / l) * G s (z.1, v)) -
        ((1 - s / l) * Uf s z - (1 - s / l) * G s z)‖ ≤ Cg * |Ψ| * r * (2 * ‖v - z.2‖) := by
    intro s hs
    rw [Set.uIoc_of_le hl0.le] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1.le hl0.le
      constructor <;> linarith
    have ealg : ((1 - s / l) * Uf s (z.1, v) - (1 - s / l) * G s (z.1, v)) -
        ((1 - s / l) * Uf s z - (1 - s / l) * G s z) =
        (1 - s / l) * -(projSecond (vlasovMeasure c.f (t + s))
          (hQ (c.ψ (t + s)) (c.shellKernel N k)) (c.pathAt t s (z.1, v)) -
          projSecond (vlasovMeasure c.f (t + s))
          (hQ (c.ψ (t + s)) (c.shellKernel N k)) (c.pathAt t s z)) := by
      simp only [hUf, hG, AvgCtx.Ukernel]
      rw [← UQ_sub_hQ_sub_first]
      ring
    rw [ealg, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlip := hCg c.ω c.f (t + s) (adm.bounds _ hmem) (c.ψ (t + s)) Ψ
      (adm.psi.contDiff _ hmem) (adm.psi.bound _ hmem) (adm.psi.bound_fderiv _ hmem)
      (c.shellKernel N k) r hr0 hQc hQb hQ0 (c.pathAt t s (z.1, v)) (c.pathAt t s z)
    have hpd := AvgCtx.pathAt_sub_le_of_vel adm ht hl0.le hl1 hLl z.1 v z.2 hs'
    rw [Prod.mk.eta] at hpd
    have hzz : ‖c.pathAt t s (z.1, v) - c.pathAt t s z‖ ≤ 2 * ‖v - z.2‖ := by
      rw [Prod.norm_def]
      refine max_le (hpd.1.trans ?_) hpd.2
      nlinarith [norm_nonneg (v - z.2)]
    calc |1 - s / l| * |_| ≤ 1 * (Cg * |Ψ| * r * (2 * ‖v - z.2‖)) :=
          mul_le_mul hcoef (hlip.trans (mul_le_mul_of_nonneg_left hzz hK0)) (abs_nonneg _)
            zero_le_one
      _ = _ := one_mul _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hl0] at hb
  rw [e, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
  calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, (((1 - s / l) * Uf s (z.1, v) -
        (1 - s / l) * G s (z.1, v)) - ((1 - s / l) * Uf s z - (1 - s / l) * G s z))‖ ≤
        (N : ℝ)⁻¹ * (Cg * |Ψ| * r * (2 * ‖v - z.2‖) * l) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * Cg * |Ψ| * l * r / N * ‖v - z.2‖ := by field_simp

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

/-! ### `gP_crude_bound`: the crude Lipschitz bound of the full `P^l` -/

/-- `K^τ` is bounded by `ε⁻²` and `L_K ε⁻³`-Lipschitz, `L_K` depending only on `χ`.
Hint: `K^τ = χ(|x|/τ) • K_ε`; `‖K_ε(x)‖ = |x|/max(|x|,ε)³ ≤ ε⁻²` (as `hKle` in `shellKernel_le`),
`K_ε` is `4ε⁻³`-Lipschitz (`maxCutoffKernel_isCutoffKernel`), `χ(|·|/τ)` is `M/τ ≤ M/ε`-Lipschitz
(`χ` is `C²` with `χ' = 0` off `[1,2]`, so `M = sup|χ'| < ∞`; `ε ≤ τ`) with values in `[0,1]`
(`profile_nonneg`, `profile_le_one`); product rule for Lipschitz bounds, `L_K = M + 4`. -/
theorem Ktau_bound_lipschitz {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) :
    ∃ LK : ℝ, 0 ≤ LK ∧ ∀ c : AvgCtx, c.χ = χ → ∀ ω ∈ ({1, -1} : Set ℝ), c.ω = ω →
      ∀ N : ℕ, 1 ≤ N → (∀ x, ‖c.Ktau N x‖ ≤ 1 / shortCutoff N ^ 2) ∧
        ∀ x y, ‖c.Ktau N x - c.Ktau N y‖ ≤ LK / shortCutoff N ^ 3 * ‖x - y‖ := by
  sorry

/-- `U^Q` is Lipschitz in its first argument: for a probability `μ`, `ψ` continuous, bounded by `Λ`
and `Λ`-Lipschitz, `Q` continuous, bounded by `B` and `L`-Lipschitz,
`|U(a,b) - U(a',b)| ≤ 2(Λ B + 2 Λ L) ‖a - a'‖`.
Hint: unfold `UQ`; `Π₁h(b)` and `∫Π₂h` do not depend on `a`;
`|h(a,w) - h(a',w)| ≤ (ΛB + 2ΛL)‖a - a'‖` (`hQ_sub_first`, `‖a.1 - a'.1‖ ≤ ‖a - a'‖`), and
`|Π₂h(a) - Π₂h(a')| ≤ ∫ |h(a,w) - h(a',w)| dμ` (`integral_sub`: integrands continuous and bounded,
`μ` finite; `norm_integral_le_of_norm_le_const`). -/
theorem UQ_lip_first (μ : Measure Phase) [IsProbabilityMeasure μ] {ψ : Phase → Pos}
    {Q : Pos → Pos} {Λ B L : ℝ} (hψc : Continuous ψ) (hψb : ∀ z, ‖ψ z‖ ≤ Λ)
    (hψl : ∀ a b, ‖ψ a - ψ b‖ ≤ Λ * ‖a - b‖) (hQc : Continuous Q) (hQb : ∀ x, ‖Q x‖ ≤ B)
    (hQl : ∀ x y, ‖Q x - Q y‖ ≤ L * ‖x - y‖) (a a' b : Phase) :
    |UQ μ ψ Q a b - UQ μ ψ Q a' b| ≤ 2 * (Λ * B + 2 * Λ * L) * ‖a - a'‖ := by
  sorry

/-- Arithmetic of `gP_crude_bound`: `N⁻¹ K (ε⁻² + L ε⁻³) ≤ N²` for `N ≥ N₀`.
Hint: `ε ≤ 1` so `ε⁻² ≤ ε⁻³`, and `ε⁻³ = N^{153/100} ≤ N^{2}` (`Real.rpow_natCast`,
`Real.rpow_neg`, `Real.rpow_le_rpow_of_exponent_le`); the left side is `≤ K (1 + L) N^{53/100}
≤ K (1 + L) N ≤ N²` once `N ≥ max 1 (K (1 + L))` (`exists_nat_ge`). -/
theorem crude_arith {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ)⁻¹ * (K * (1 / shortCutoff N ^ 2 + L / shortCutoff N ^ 3)) ≤ (N : ℝ) ^ (2 : ℝ) := by
  sorry

/-- **Crude sup bound on the full `g^l`** (REVIEW_FINDINGS F24'): `‖g^l_{zz'}‖ ≤ N^κ` for
`l ∈ {m, τ}`, used for the deterministic bounds on the bad colourings.  Proof (`κ = 2`):
`norm_gradient_le_of_lip`; `U^{K^τ}` is `2|Ψ|(ε⁻² + 2 L_K ε⁻³)`-Lipschitz in its first argument
(`UQ_lip_first`, `Ktau_bound_lipschitz`), the path is `2`-Lipschitz in `v` (`pathAt_sub_le_of_vel`),
`l ≤ 1`, and `crude_arith`. -/
theorem gP_crude_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z z' : Phase,
      ‖c.gP N l t z z'‖ ≤ (N : ℝ) ^ κ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨LK, hLK0, hLK⟩ := Ktau_bound_lipschitz hχ
  obtain ⟨N₅, hN₅⟩ := crude_arith (K := 4 * |Ψ|) (L := 2 * LK) (by positivity) (by linarith)
  obtain ⟨N₄, hN₄⟩ := tauScale_eventually_le (1 / (4 * (|C| + 1))) (by positivity)
  refine ⟨2, max (max N₄ N₅) 1, ?_⟩
  intro N hN c hc t ht l hl z z'
  have hN4 : N₄ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN5 : N₅ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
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
  have hLl : |C| * l ^ 2 ≤ 1 / 4 := by
    have h1 : l ≤ 1 / (4 * (|C| + 1)) := hlτ.trans (hN₄ N hN4)
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 ≤ |C| := abs_nonneg _
    have : l ^ 2 ≤ l := by nlinarith
    nlinarith
  have hε := shortCutoff_pos hN1
  obtain ⟨hKb, hKl⟩ := hLK c hc1 ω hω hc2 N hN1
  have hKc : Continuous (c.Ktau N) :=
    (LipschitzWith.of_dist_le' (K := LK / shortCutoff N ^ 3) (fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact hKl x y)).continuous
  set K := 2 * (|Ψ| * (1 / shortCutoff N ^ 2) + 2 * |Ψ| * (LK / shortCutoff N ^ 3)) with hK
  have hK0 : 0 ≤ K := mul_nonneg zero_le_two (add_nonneg (by positivity)
    (mul_nonneg (by positivity) (div_nonneg hLK0 (by positivity))))
  have hK2 : (N : ℝ)⁻¹ * (K * 2) ≤ (N : ℝ) ^ (2 : ℝ) := by
    have : K * 2 = 4 * |Ψ| * (1 / shortCutoff N ^ 2 + 2 * LK / shortCutoff N ^ 3) := by
      rw [hK]; ring
    rw [this]; exact hN₅ N hN5
  unfold AvgCtx.gP gradV
  refine norm_gradient_le_of_lip (by positivity) (Filter.Eventually.of_forall (fun v => ?_))
  beta_reduce
  rw [Prod.mk.eta]
  obtain ⟨Uf, hUf⟩ : ∃ Uf : ℝ → Phase → ℝ, ∀ s w, Uf s w =
      c.Ukernel (c.Ktau N) (t + s) (c.pathAt t s w) (c.pathAt t s z') := ⟨_, fun _ _ => rfl⟩
  have hw : ContinuousOn (fun s : ℝ => 1 - s / l) (Set.uIcc 0 l) := by fun_prop
  have iU : ∀ w, IntervalIntegrable (fun s => (1 - s / l) * Uf s w) volume 0 l := fun w => by
    simp only [hUf]
    exact (AvgCtx.intervalIntegrable_Ukernel_path adm ht hl0.le hl1 hKc ⟨_, hKb⟩ w
      z').continuousOn_mul hw
  have e : c.primP N l t (z.1, v) z' - c.primP N l t z z' =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, ((1 - s / l) * Uf s (z.1, v) - (1 - s / l) * Uf s z) := by
    rw [intervalIntegral.integral_sub (iU _) (iU _)]
    simp only [AvgCtx.primP, AvgCtx.primPQ, hUf]
    ring
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) l,
      ‖(1 - s / l) * Uf s (z.1, v) - (1 - s / l) * Uf s z‖ ≤ K * (2 * ‖v - z.2‖) := by
    intro s hs
    rw [Set.uIoc_of_le hl0.le] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1.le hl0.le
      constructor <;> linarith
    have := vlasovMeasure_isProbability (adm.bounds _ hmem)
    have hpsib : ∀ w, ‖c.ψ (t + s) w‖ ≤ |Ψ| := fun w =>
      (adm.psi.bound _ hmem w).trans (le_abs_self _)
    have hlip := UQ_lip_first (vlasovMeasure c.f (t + s)) (adm.psi.contDiff _ hmem).continuous
      hpsib (psi_lipschitz adm.psi hmem) hKc hKb hKl (c.pathAt t s (z.1, v)) (c.pathAt t s z)
      (c.pathAt t s z')
    have hpd := AvgCtx.pathAt_sub_le_of_vel adm ht hl0.le hl1 hLl z.1 v z.2 hs'
    rw [Prod.mk.eta] at hpd
    have hzz : ‖c.pathAt t s (z.1, v) - c.pathAt t s z‖ ≤ 2 * ‖v - z.2‖ := by
      rw [Prod.norm_def]
      refine max_le (hpd.1.trans ?_) hpd.2
      nlinarith [norm_nonneg (v - z.2)]
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hUf, hUf]
    calc |1 - s / l| * |_| ≤ 1 * (K * (2 * ‖v - z.2‖)) :=
          mul_le_mul hcoef (hlip.trans (mul_le_mul_of_nonneg_left hzz hK0)) (abs_nonneg _)
            zero_le_one
      _ = _ := one_mul _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hl0] at hb
  rw [e, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
  have hd0 : 0 ≤ ‖v - z.2‖ := norm_nonneg _
  calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, ((1 - s / l) * Uf s (z.1, v) - (1 - s / l) * Uf s z)‖ ≤
        (N : ℝ)⁻¹ * (K * (2 * ‖v - z.2‖) * l) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (N : ℝ)⁻¹ * (K * (2 * ‖v - z.2‖) * 1) := by gcongr
    _ = (N : ℝ)⁻¹ * (K * 2) * ‖v - z.2‖ := by ring
    _ ≤ (N : ℝ) ^ (2 : ℝ) * ‖v - z.2‖ := mul_le_mul_of_nonneg_right hK2 hd0

end CoulombCutoff
