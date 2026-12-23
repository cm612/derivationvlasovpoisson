module

public import CoulombCutoff.Long.S4Pair.Defs
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Long.S4Pair.CapCentreAux
public import CoulombCutoff.Long.S4Pair.CapCentreDiff

/-!
# rev3 §4.2: pointwise caps on a dyadic shell (`eq:cap`, node B.4.3)

Realises `eq:cap` (rev3 L1126-1141; the analogue of rev4 `caps_P`, A.S4.4, with `g_t`): decompose
`K^τ` smoothly into dyadic shells `ε ≤ r ≤ 2τ` including a last (innermost) ball.  On one shell the
two-body terms vanish without a visit to `|R_s| ≤ Cr` and satisfy
`|P^l| + l|B^l| ≼ 1/(N r ⟨u⟩)`, `|h^l| + l⁻¹|g^l| ≼ 1/(N r²)`, "for `r ≤ 2l` the last estimate
gains a factor `⟨u⟩⁻¹`" (L1138-1139; used in the short average, L1467), and the one-body terms
cost `≼ l r/N` each, for `l ∈ {τ, m}`.

Lean form: shell radii `r_k = 2^k ε` (`ε = N^{-β}`), `k ≤ shellCountLong`, shell kernel
`(χ(|x|/r_k) - χ(|x|/r_{k-1})) K^τ(x)` (`k = 0`: `χ(|x|/ε) K^τ`; the shells sum to `K^τ`,
`shellKernelLong_sum`).  The uncentred primitives are the rev4 `primPUncQ`, `primBUncQ` with
`ψ = ψ_t = ∇_v log g_t`; the one-body (centring) terms are the differences with the centred
`primPQ`, `primBQ`.  Gradients of the shell primitives are `gradV`, `gradX`.  The bounds are
deterministic in `(z, z')` (as rev4), with a constant `C` and loss `L^σ` (`≼`).
Differs from the paper: the shell partition ("smoothly") is the explicit one above; the paper
does not state the gradient clause for the centring terms; the visit radius is `2 r_k` (support);
the constants are explicit, the `L^σ` loss comes from the score bound `|ψ_t| ≲ N^{σ/42}`.

Proof: `cap_bound_long` is the conjunction of `cap_vanish_long`, `cap_P_long`, `cap_grad_long`
(local Lipschitz bounds, `capGrad_gen`), `cap_centre_long` (`capCentre_gen`) and
`cap_centre_grad_long` (`capCentreDiff_gen`, `cap_gradient_sub_norm_le`).  Remaining leaves:
`cap_centre_differentiable_long` (differentiability of the centring part, i.e. of the
characteristics in the initial point; needed because the clause is a difference of gradients) and
`capAux_projSecond_lip` (`CapCentreAux.lean`).

Main declarations: `shellScaleLong`, `shellCountLong`, `shellKernelLong`, `shellKernelLong_sum`,
`CapStatement`, `cap_bound_long`.
-/

@[expose] public section

namespace CoulombCutoff

/-- Shell radius `r_k = 2^k ε` (rev3 L1126). -/
noncomputable def shellScaleLong (β : ℝ) (N k : ℕ) : ℝ := 2 ^ k * cutoffScale β N

/-- Index of the last shell, `⌈log₂(2τ/ε)⌉`. -/
noncomputable def shellCountLong (β κ : ℝ) (N : ℕ) : ℕ :=
  ⌈Real.logb 2 (2 * tauLong β κ N / cutoffScale β N)⌉₊

/-- The `k`-th shell of `K^τ` (L1126-1127). -/
noncomputable def PairEnv.shellKernelLong (e : PairEnv) (N k : ℕ) (x : Pos) : Pos :=
  (if k = 0 then e.χ (‖x‖ / shellScaleLong e.β N 0)
    else e.χ (‖x‖ / shellScaleLong e.β N k) - e.χ (‖x‖ / shellScaleLong e.β N (k - 1))) •
    e.Ktau N x

/-- The shells sum to `K^τ` (telescoping). -/
theorem shellKernelLong_sum (e : PairEnv) (hχ : IsCutoffProfile e.χ) {N : ℕ} (hN : 1 ≤ N) (x : Pos) :
    ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1), e.shellKernelLong N k x = e.Ktau N x := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < cutoffScale e.β N := Real.rpow_pos_of_pos hNpos _
  have hτ : 0 < tauLong e.β e.κ N := capAux_tauLong_pos e.β e.κ hN
  -- telescoping
  have key : ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), e.shellKernelLong N k x =
      e.χ (‖x‖ / shellScaleLong e.β N K) • e.Ktau N x := by
    intro K
    induction K with
    | zero => simp [PairEnv.shellKernelLong]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [PairEnv.shellKernelLong, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [← add_smul]; congr 1; ring
  rw [key]
  by_cases hx : ‖x‖ ≤ 2 * tauLong e.β e.κ N
  · have hpos : 0 < 2 * tauLong e.β e.κ N / cutoffScale e.β N := by positivity
    have h2 : 2 * tauLong e.β e.κ N ≤ shellScaleLong e.β N (shellCountLong e.β e.κ N) := by
      have := Nat.le_ceil (Real.logb 2 (2 * tauLong e.β e.κ N / cutoffScale e.β N))
      have h3 : (2 : ℝ) ^ (Real.logb 2 (2 * tauLong e.β e.κ N / cutoffScale e.β N)) ≤
          (2 : ℝ) ^ ((shellCountLong e.β e.κ N : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at h3
      unfold shellScaleLong
      rw [div_le_iff₀ hε] at h3
      exact h3
    have hle : ‖x‖ / shellScaleLong e.β N (shellCountLong e.β e.κ N) ≤ 1 := by
      rw [div_le_one (by unfold shellScaleLong; positivity)]; linarith
    rw [hχ.eq_one _ hle, one_smul]
  · push Not at hx
    have : e.Ktau N x = 0 := by
      unfold PairEnv.Ktau PairEnv.Kcut kernelCut
      rw [hχ.eq_zero _ ((le_div_iff₀ hτ).2 (by linarith)), zero_smul]
    rw [this, smul_zero]


/-! ### The shells -/

/-- `r_k > 0`. -/
theorem shellScaleLong_pos (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 0 < shellScaleLong β N k := by
  have := capAux_cutoffScale_pos β hN
  unfold shellScaleLong; positivity

/-- `r_{k+1} = 2 r_k`. -/
theorem shellScaleLong_succ (β : ℝ) (N k : ℕ) :
    shellScaleLong β N (k + 1) = 2 * shellScaleLong β N k := by
  unfold shellScaleLong; rw [pow_succ]; ring

/-- `r_k ≤ 4 τ` for `k ≤ shellCountLong` (`ε ≤ m ≤ τ`). -/
theorem shellScaleLong_le_four_tau {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    (hk : k ≤ shellCountLong β κ N) : shellScaleLong β N k ≤ 4 * tauLong β κ N := by
  have hε := capAux_cutoffScale_pos β hN
  have hτ := capAux_tauLong_pos β κ hN
  have hετ : cutoffScale β N ≤ tauLong β κ N :=
    (cutoffScale_le_mLong hβ hκ hN).trans (mLong_le_tauLong hβ hκ.1 hN)
  set L := Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) with hL
  by_cases h0 : 0 ≤ L
  · have hlt : (shellCountLong β κ N : ℝ) < L + 1 := Nat.ceil_lt_add_one h0
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ (shellCountLong β κ N) := pow_le_pow_right₀ (by norm_num) hk
    have h2 : (2 : ℝ) ^ ((shellCountLong β κ N : ℕ) : ℝ) < (2 : ℝ) ^ (L + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), hL,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h2
    unfold shellScaleLong
    have h3 : (2 : ℝ) ^ (shellCountLong β κ N) * cutoffScale β N ≤ 4 * tauLong β κ N := by
      have : (2 : ℝ) ^ (shellCountLong β κ N) * cutoffScale β N ≤
          (2 * tauLong β κ N / cutoffScale β N * 2 ^ (1 : ℝ)) * cutoffScale β N :=
        mul_le_mul_of_nonneg_right h2.le hε.le
      refine this.trans (le_of_eq ?_)
      rw [Real.rpow_one]; field_simp; ring
    calc (2 : ℝ) ^ k * cutoffScale β N ≤ 2 ^ (shellCountLong β κ N) * cutoffScale β N :=
          mul_le_mul_of_nonneg_right h1 hε.le
      _ ≤ 4 * tauLong β κ N := h3
  · push Not at h0
    have : shellCountLong β κ N = 0 := Nat.ceil_eq_zero.2 h0.le
    have hk0 : k = 0 := by omega
    subst hk0
    have h4 : 2 * tauLong β κ N / cutoffScale β N < 1 := by
      by_contra hcon
      push Not at hcon
      exact absurd (Real.logb_nonneg (by norm_num) hcon) (not_le.2 h0)
    rw [div_lt_one hε] at h4
    linarith

/-- `|K_ε(x)| ≤ (|C₀| + 1)/max(|x|, ε)²` for a kernel of the class `eq:core` (`K_ε = K` outside
`B_ε`; inside, oddness and the Lipschitz bound `C₀ ε⁻³`). -/
theorem cap_cutoffKernel_norm_le {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hε : 0 < ε) (hK : IsCutoffKernel ω ε C₀ Kε) (x : Pos) :
    ‖Kε x‖ ≤ (|C₀| + 1) / max ‖x‖ ε ^ 2 := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  have hC : 0 ≤ |C₀| := abs_nonneg _
  by_cases hx : ε ≤ ‖x‖
  · rw [hK.eq_outside x hx, max_eq_left hx]
    have hx0 : 0 < ‖x‖ := hε.trans_le hx
    unfold coulombKernel
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul, abs_of_pos (by positivity)]
    calc (‖x‖ ^ 3)⁻¹ * ‖x‖ = 1 / ‖x‖ ^ 2 := by field_simp
      _ ≤ (|C₀| + 1) / ‖x‖ ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · push Not at hx
    rw [max_eq_right hx.le]
    have h1 := hK.lipschitz x (-x)
    rw [hK.odd x, sub_neg_eq_add, sub_neg_eq_add] at h1
    have e1 : ‖Kε x + Kε x‖ = 2 * ‖Kε x‖ := by rw [← two_smul ℝ, norm_smul]; norm_num
    have e2 : ‖x + x‖ = 2 * ‖x‖ := by rw [← two_smul ℝ, norm_smul]; norm_num
    rw [e1, e2] at h1
    have h2 : ‖Kε x‖ ≤ C₀ * (ε ^ 3)⁻¹ * ‖x‖ := by linarith
    calc ‖Kε x‖ ≤ C₀ * (ε ^ 3)⁻¹ * ‖x‖ := h2
      _ ≤ |C₀| * (ε ^ 3)⁻¹ * ε := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hx.le
            (norm_nonneg _) (by positivity)
      _ = |C₀| / ε ^ 2 := by field_simp
      _ ≤ (|C₀| + 1) / ε ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Pointwise bound of the shell kernel: `|Q_k(x)| ≤ 4 (|C₀| + 1) r_k⁻²` and `Q_k(x) = 0` for
`|x| > 2 r_k` (rev4 `shellKernel_le`). -/
theorem shellKernelLong_le (e : PairEnv) (hχ : IsCutoffProfile e.χ) {C₀ : ℝ}
    (hω : e.ω ∈ ({1, -1} : Set ℝ)) {N : ℕ} (hN : 1 ≤ N)
    (hK : IsCutoffKernel e.ω (cutoffScale e.β N) C₀ e.Kε) (k : ℕ) (x : Pos) :
    (‖x‖ ≤ 2 * shellScaleLong e.β N k →
      ‖e.shellKernelLong N k x‖ ≤ 4 * (|C₀| + 1) / shellScaleLong e.β N k ^ 2) ∧
    (2 * shellScaleLong e.β N k < ‖x‖ → e.shellKernelLong N k x = 0) := by
  have hε : 0 < cutoffScale e.β N := capAux_cutoffScale_pos e.β hN
  have hr := shellScaleLong_pos e.β hN k
  set CK := |C₀| + 1 with hCK
  have hCK0 : 0 < CK := by positivity
  have hKle : ∀ a, 0 < a → a ≤ max ‖x‖ (cutoffScale e.β N) → ‖e.Kε x‖ ≤ CK / a ^ 2 := by
    intro a ha hax
    refine (cap_cutoffKernel_norm_le hω hε hK x).trans ?_
    exact div_le_div_of_nonneg_left hCK0.le (by positivity) (pow_le_pow_left₀ ha.le hax 2)
  have hKt : ‖e.Ktau N x‖ ≤ ‖e.Kε x‖ := by
    unfold PairEnv.Ktau PairEnv.Kcut kernelCut
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (profile_nonneg hχ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (profile_le_one hχ _)
  constructor
  · intro hx
    unfold PairEnv.shellKernelLong
    split_ifs with hk
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (profile_nonneg hχ _)]
      have h1 : ‖e.Ktau N x‖ ≤ CK / shellScaleLong e.β N k ^ 2 := by
        refine hKt.trans (hKle _ hr ?_)
        subst hk
        simp only [shellScaleLong, pow_zero, one_mul]
        exact le_max_right _ _
      calc e.χ (‖x‖ / shellScaleLong e.β N 0) * ‖e.Ktau N x‖ ≤ 1 * ‖e.Ktau N x‖ :=
            mul_le_mul_of_nonneg_right (profile_le_one hχ _) (norm_nonneg _)
        _ ≤ 4 * CK / shellScaleLong e.β N k ^ 2 := by
          rw [one_mul]; refine h1.trans ?_
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      by_cases hsmall : ‖x‖ ≤ shellScaleLong e.β N j
      · have e1 : ‖x‖ / shellScaleLong e.β N j ≤ 1 := by
          rw [div_le_one (shellScaleLong_pos e.β hN j)]; exact hsmall
        have e2 : ‖x‖ / shellScaleLong e.β N (j + 1) ≤ 1 := by
          rw [div_le_one (shellScaleLong_pos e.β hN _)]
          have := shellScaleLong_succ e.β N j
          have := shellScaleLong_pos e.β hN j
          linarith
        rw [hχ.eq_one _ e1, hχ.eq_one _ e2]; simp
        positivity
      · push Not at hsmall
        have hcoef : |e.χ (‖x‖ / shellScaleLong e.β N (j + 1)) -
            e.χ (‖x‖ / shellScaleLong e.β N j)| ≤ 1 := by
          rw [abs_le]
          have := profile_nonneg hχ (‖x‖ / shellScaleLong e.β N (j + 1))
          have := profile_nonneg hχ (‖x‖ / shellScaleLong e.β N j)
          have := profile_le_one hχ (‖x‖ / shellScaleLong e.β N (j + 1))
          have := profile_le_one hχ (‖x‖ / shellScaleLong e.β N j)
          constructor <;> linarith
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖e.Ktau N x‖ ≤ CK / (shellScaleLong e.β N j) ^ 2 := by
          refine hKt.trans (hKle _ (shellScaleLong_pos e.β hN j) ?_)
          exact hsmall.le.trans (le_max_left _ _)
        have h2 : CK / (shellScaleLong e.β N j) ^ 2 = 4 * CK / shellScaleLong e.β N (j + 1) ^ 2 := by
          rw [shellScaleLong_succ]
          have := shellScaleLong_pos e.β hN j
          field_simp; ring
        calc _ ≤ 1 * ‖e.Ktau N x‖ := mul_le_mul hcoef le_rfl (norm_nonneg _) (by norm_num)
          _ ≤ _ := by rw [one_mul]; exact h1.trans h2.le
  · intro hx
    unfold PairEnv.shellKernelLong
    split_ifs with hk
    · have : e.χ (‖x‖ / shellScaleLong e.β N k) = 0 := by
        apply hχ.eq_zero; rw [le_div_iff₀ hr]; linarith
      subst hk
      rw [this, zero_smul]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have h1 : e.χ (‖x‖ / shellScaleLong e.β N (j + 1)) = 0 := by
        apply hχ.eq_zero; rw [le_div_iff₀ hr]; linarith
      have h2 : e.χ (‖x‖ / shellScaleLong e.β N j) = 0 := by
        apply hχ.eq_zero; rw [le_div_iff₀ (shellScaleLong_pos e.β hN j)]
        have := shellScaleLong_succ e.β N j
        linarith
      rw [h1, h2]; simp

/-- A map with `‖Q x - Q y‖ ≤ D ‖x - y‖`, `D ≥ 0`, is continuous. -/
theorem cap_continuous_of_lip {Q : Pos → Pos} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x y, ‖Q x - Q y‖ ≤ D * ‖x - y‖) : Continuous Q :=
  (LipschitzWith.of_dist_le_mul (K := D.toNNReal) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hD]; exact h x y).continuous

/-- The shell kernel is `L_Q r_k⁻³`-Lipschitz, `L_Q` depending only on `χ` and `C₀`, for
`r_k ≤ 4τ` (rev4 `shellKernel_lipschitz`).  Shell `0`: `Q_0 = χ(|x|/ε) χ(|x|/τ) K_ε` with
`|K_ε| ≤ (|C₀| + 1) ε⁻²` (`cap_cutoffKernel_norm_le`) and `K_ε` `C₀ ε⁻³`-Lipschitz; shells `k ≥ 1`:
`Q_k = φ_k K_{r_{k-1}}` (`K_ε = K = K_{r_{k-1}}` where `φ_k ≠ 0`), `shell_lip_of_repr`. -/
theorem shellKernelLong_lipschitz {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (C₀ : ℝ) :
    ∃ LQ : ℝ, 0 ≤ LQ ∧ ∀ e : PairEnv, e.χ = χ → e.ω ∈ ({1, -1} : Set ℝ) → ∀ N : ℕ, 1 ≤ N →
      IsCutoffKernel e.ω (cutoffScale e.β N) C₀ e.Kε → ∀ k : ℕ,
      shellScaleLong e.β N k ≤ 4 * tauLong e.β e.κ N → ∀ x y : Pos,
        ‖e.shellKernelLong N k x - e.shellKernelLong N k y‖ ≤
          LQ / shellScaleLong e.β N k ^ 3 * ‖x - y‖ := by
  obtain ⟨M, hM0, hM⟩ := profile_lipschitz hχ
  obtain ⟨C₁, hC₁⟩ := maxCutoffKernel_isCutoffKernel
  refine ⟨5 * M * (|C₀| + 1) + |C₀| + (28 * M + 8 * |C₁|), by positivity, ?_⟩
  intro e hc hω N hN hK k hrτ
  subst hc
  have hε := capAux_cutoffScale_pos e.β hN
  have hτ := capAux_tauLong_pos e.β e.κ hN
  have hr := shellScaleLong_pos e.β hN k
  have hA0 : 0 ≤ 5 * M * (|C₀| + 1) + |C₀| := by positivity
  have hB0 : 0 ≤ 28 * M + 8 * |C₁| := by positivity
  have h01 : ∀ s, |e.χ s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (profile_nonneg hχ _)]; exact profile_le_one hχ _
  have hbl : ∀ x y, |e.χ (‖x‖ / tauLong e.β e.κ N) - e.χ (‖y‖ / tauLong e.β e.κ N)| ≤
      4 * M / shellScaleLong e.β N k * ‖x - y‖ := fun x y =>
    (radial_profile_lip hM0 hτ hM x y).trans (mul_le_mul_of_nonneg_right
      (by rw [div_le_div_iff₀ hτ hr]; nlinarith) (norm_nonneg _))
  intro x y
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hr0 : shellScaleLong e.β N 0 = cutoffScale e.β N := by simp [shellScaleLong]
    have hrep : ∀ x, e.shellKernelLong N 0 x =
        (e.χ (‖x‖ / shellScaleLong e.β N 0) * e.χ (‖x‖ / tauLong e.β e.κ N)) • e.Kε x := by
      intro x
      simp only [PairEnv.shellKernelLong, PairEnv.Ktau, PairEnv.Kcut, kernelCut, ↓reduceIte,
        smul_smul]
    rw [hrep, hrep]
    have hφ : ∀ x : Pos, |e.χ (‖x‖ / shellScaleLong e.β N 0) * e.χ (‖x‖ / tauLong e.β e.κ N)| ≤
        1 := fun x => by
      rw [abs_mul]; exact (mul_le_mul (h01 _) (h01 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hφl : ∀ x y : Pos, |e.χ (‖x‖ / shellScaleLong e.β N 0) * e.χ (‖x‖ / tauLong e.β e.κ N) -
        e.χ (‖y‖ / shellScaleLong e.β N 0) * e.χ (‖y‖ / tauLong e.β e.κ N)| ≤
        5 * M / shellScaleLong e.β N 0 * ‖x - y‖ := fun x y => by
      refine (mul_lip_bound (fun x => h01 _) (fun x => h01 _)
        (radial_profile_lip hM0 hr hM) hbl x y).trans
        (mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _))
      rw [← add_div]; ring
    have hKb : ∀ x, ‖e.Kε x‖ ≤ (|C₀| + 1) / shellScaleLong e.β N 0 ^ 2 := fun x => by
      refine (cap_cutoffKernel_norm_le hω hε hK x).trans ?_
      rw [hr0]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hε.le (le_max_right _ _) 2)
    have hKl : ∀ x y, ‖e.Kε x - e.Kε y‖ ≤ |C₀| / shellScaleLong e.β N 0 ^ 3 * ‖x - y‖ :=
      fun x y => (hK.lipschitz x y).trans (mul_le_mul_of_nonneg_right (by
        rw [hr0, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (norm_nonneg _))
    refine (smul_lip_bound hφ hφl hKb hKl x y).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have e1 : 5 * M / shellScaleLong e.β N 0 * ((|C₀| + 1) / shellScaleLong e.β N 0 ^ 2) +
        |C₀| / shellScaleLong e.β N 0 ^ 3 =
        (5 * M * (|C₀| + 1) + |C₀|) / shellScaleLong e.β N 0 ^ 3 := by
      field_simp
    rw [e1]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    have hsj := shellScaleLong_succ e.β N j
    have hrj := shellScaleLong_pos e.β hN j
    have hεj : cutoffScale e.β N ≤ shellScaleLong e.β N j := by
      unfold shellScaleLong
      exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
    have ha : ∀ x : Pos, |e.χ (‖x‖ / shellScaleLong e.β N (j + 1)) -
        e.χ (‖x‖ / shellScaleLong e.β N j)| ≤ 1 := by
      intro x
      rw [abs_le]
      have := profile_nonneg hχ (‖x‖ / shellScaleLong e.β N (j + 1))
      have := profile_nonneg hχ (‖x‖ / shellScaleLong e.β N j)
      have := profile_le_one hχ (‖x‖ / shellScaleLong e.β N (j + 1))
      have := profile_le_one hχ (‖x‖ / shellScaleLong e.β N j)
      constructor <;> linarith
    have hal : ∀ x y : Pos, |(e.χ (‖x‖ / shellScaleLong e.β N (j + 1)) -
        e.χ (‖x‖ / shellScaleLong e.β N j)) - (e.χ (‖y‖ / shellScaleLong e.β N (j + 1)) -
        e.χ (‖y‖ / shellScaleLong e.β N j))| ≤ 3 * M / shellScaleLong e.β N (j + 1) * ‖x - y‖ := by
      intro x y
      have g1 := radial_profile_lip hM0 (shellScaleLong_pos e.β hN (j + 1)) hM x y
      have g2 := radial_profile_lip hM0 hrj hM x y
      have e2 : M / shellScaleLong e.β N j = 2 * M / shellScaleLong e.β N (j + 1) := by
        rw [hsj]; field_simp
      rw [e2] at g2
      have : 3 * M / shellScaleLong e.β N (j + 1) * ‖x - y‖ =
          M / shellScaleLong e.β N (j + 1) * ‖x - y‖ +
            2 * M / shellScaleLong e.β N (j + 1) * ‖x - y‖ := by ring
      rw [this]
      refine le_trans (le_of_eq (by ring_nf)) ((abs_sub _ _).trans (add_le_add g1 g2))
    have key := shell_lip_of_repr (Q := e.shellKernelLong N (j + 1)) (ρ := shellScaleLong e.β N j)
      (φ := fun x => (e.χ (‖x‖ / shellScaleLong e.β N (j + 1)) -
        e.χ (‖x‖ / shellScaleLong e.β N j)) * e.χ (‖x‖ / tauLong e.β e.κ N)) (M := M)
      hω hr (by rw [Nat.succ_eq_add_one, hsj]; linarith) (fun x => ?_) (fun x => ?_)
      (fun x y => ?_) (hC₁ e.ω hω _ hrj).lipschitz x y
    · refine key.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · simp only [PairEnv.shellKernelLong, PairEnv.Ktau, PairEnv.Kcut, kernelCut,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_smul]
      by_cases hx : ‖x‖ ≤ shellScaleLong e.β N j
      · have e1 : e.χ (‖x‖ / shellScaleLong e.β N j) = 1 :=
          hχ.eq_one _ ((div_le_one hrj).2 hx)
        have e2 : e.χ (‖x‖ / shellScaleLong e.β N (j + 1)) = 1 :=
          hχ.eq_one _ ((div_le_one (shellScaleLong_pos e.β hN _)).2 (by linarith))
        rw [e1, e2]; simp
      · push Not at hx
        congr 1
        rw [hK.eq_outside x (hεj.trans hx.le), (hC₁ e.ω hω _ hrj).eq_outside x hx.le]
    · rw [abs_mul]
      exact (mul_le_mul (ha x) (h01 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · refine (mul_lip_bound ha (fun x => h01 _) hal hbl x y).trans
        (mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _))
      simp only [Nat.succ_eq_add_one]; ring

/-- Continuity in `s` of `ψ_{t+s}(w_s)` on `[0, l]` from the joint continuity of `ψ` on
`(-1, T+1) × Phase` (`t ∈ [0, T]`, `l < 1`). -/
theorem cap_continuousOn_psi_path {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {T t l : ℝ} (hψ : ∀ τ ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      ContinuousAt (fun q : ℝ × Phase => c.ψ q.1 q.2) (τ, z))
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hl1 : l < 1) (w : Phase) :
    ContinuousOn (fun s => c.ψ (t + s) (c.pathAt t s w)) (Set.Icc 0 l) := by
  have h1 : Continuous fun s => (t + s, c.pathAt t s w) :=
    (continuous_const.add continuous_id).prodMk (capAux_continuous_path hchar t w)
  intro s hs
  have hm : t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  exact ((hψ _ hm _).comp (f := fun s => (t + s, c.pathAt t s w)) h1.continuousAt).continuousWithinAt

/-- **`eq:cap`** (rev3 L1126-1141; B.4.3); see the module docstring. -/
def CapStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mLong β κ N ∨ l = tauLong β κ N) →
    ∀ k : ℕ, k ≤ shellCountLong β κ N → ∀ z z' : Phase,
      let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
      let Q := e.shellKernelLong N k
      let c₀ := e.ctx
      -- two-body terms vanish without a visit to `|R_s| ≤ 2 r_k`
      ((∀ s ∈ Set.Icc (0 : ℝ) l, 2 * shellScaleLong β N k < ‖c₀.relPos t s z z'‖) →
        c₀.primPUncQ Q N l t z z' = 0 ∧ c₀.primBUncQ Q N l t z z' = 0) ∧
      -- `|P^l| + l|B^l| ≼ 1/(N r ⟨u⟩)`
      (|c₀.primPUncQ Q N l t z z'| + l * |c₀.primBUncQ Q N l t z z'| ≤
        C * lScale N ^ σ / (N * shellScaleLong β N k * angleBr (z.2 - z'.2))) ∧
      -- `|h^l| + l⁻¹ |g^l| ≼ 1/(N r²)`
      (‖gradX (c₀.primPUncQ Q N l t) z z'‖ + l⁻¹ * ‖gradV (c₀.primPUncQ Q N l t) z z'‖ ≤
        C * lScale N ^ σ / (N * shellScaleLong β N k ^ 2)) ∧
      -- for `r ≤ 2l` the last estimate gains `⟨u⟩⁻¹`: `|h^l| + l⁻¹ |g^l| ≼ 1/(N r² ⟨u⟩)`
      (shellScaleLong β N k ≤ 2 * l →
        ‖gradX (c₀.primPUncQ Q N l t) z z'‖ + l⁻¹ * ‖gradV (c₀.primPUncQ Q N l t) z z'‖ ≤
          C * lScale N ^ σ / (N * shellScaleLong β N k ^ 2 * angleBr (z.2 - z'.2))) ∧
      -- one-body terms cost `≼ l r/N` each in `P^l, l B^l, h^l, g^l`
      (|c₀.primPQ Q N l t z z' - c₀.primPUncQ Q N l t z z'| +
          l * |c₀.primBQ Q N l t z z' - c₀.primBUncQ Q N l t z z'| ≤
        C * lScale N ^ σ * l * shellScaleLong β N k / N) ∧
      (‖gradX (c₀.primPQ Q N l t) z z' - gradX (c₀.primPUncQ Q N l t) z z'‖ +
          ‖gradV (c₀.primPQ Q N l t) z z' - gradV (c₀.primPUncQ Q N l t) z z'‖ ≤
        C * lScale N ^ σ * l * shellScaleLong β N k / N)

/-! ### The clauses of `eq:cap` -/

/-- The quantifier shell of `CapStatement`, for one clause `est N σ C e t l k z z'` (datum, `σ > 0`,
then `C, N₀`, then the solution, `t ∈ [0, T]`, `l ∈ {m, τ}`, `k ≤ shellCountLong`, `z, z'`). -/
def CapShell (est : (N : ℕ) → ℝ → ℝ → PairEnv → ℝ → ℝ → ℕ → Phase → Phase → Prop) : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mLong β κ N ∨ l = tauLong β κ N) →
    ∀ k : ℕ, k ≤ shellCountLong β κ N → ∀ z z' : Phase,
      est N σ C ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t l k z z'

/-- **`eq:cap`, vanishing clause** (rev3 L1129-1130): without a visit to `|R_s| ≤ 2 r_k` the
uncentred (two-body) primitives of shell `k` vanish (the shell kernel is supported in `B_{2 r_k}`). -/
theorem cap_vanish_long : CapShell fun N _ _ e t l k z z' =>
    (∀ s ∈ Set.Icc (0 : ℝ) l, 2 * shellScaleLong e.β N k < ‖e.ctx.relPos t s z z'‖) →
      e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z' = 0 ∧
        e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z' = 0 := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ _
  refine ⟨0, 2, fun f φ N Kε ob hS hN t _ l hl k _ z z' hfar => ?_⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := le_trans (by norm_num) hS.two_le
  have hl0 := (capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl).1
  have hzero : ∀ s ∈ Set.uIcc (0 : ℝ) l,
      hQ (e.ctx.ψ (t + s)) (e.shellKernelLong N k) (e.ctx.pathAt t s z) (e.ctx.pathAt t s z') =
        0 := by
    intro s hs
    rw [Set.uIcc_of_le hl0.le] at hs
    have h0 := (shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
      (e.ctx.relPos t s z z')).2 (hfar s hs)
    show inner ℝ _ (e.shellKernelLong N k (e.ctx.relPos t s z z')) = 0
    rw [h0, inner_zero_right]
  constructor
  · unfold AvgCtx.primPUncQ
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => by
      simp only [hzero s hs, mul_zero])]
    simp
  · unfold AvgCtx.primBUncQ
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => hzero s hs)]
    simp

/-- **`eq:cap`, first estimate** (rev3 L1131-1137; rev4 `caps_P`):
`|P^l_unc| + l |B^l_unc| ≼ 1/(N r_k ⟨u⟩)` on shell `k`. -/
theorem cap_P_long : CapShell fun N σ C e t l k z z' =>
    |e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z'| +
        l * |e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z'| ≤
      C * lScale N ^ σ / (N * shellScaleLong e.β N k * angleBr (z.2 - z'.2)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1 / (64 * (L + 1))) (by positivity)
  refine ⟨20 * (4 * (|C₀| + 1)) * |Cs (σ / 42)| * (16 * (L + 1) + 2) ^ 2, max N₄ 2, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  obtain ⟨hsh, -, -, -, -, -, hsc, hdiff, -⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hτδ := hN₄ N ((le_max_left _ _).trans hN)
  have hk' : (L + 1) * 2 * l ≤ 1 / 32 := by
    have h1 : l ≤ 1 / (64 * (L + 1)) := hlτ.trans hτδ
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  have hl1 : l ≤ 1 / 64 := by nlinarith
  have hsmem : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hsmem' : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hb := fun s hs => capAux_score_bounds (hsc (σ / 42) (by positivity) (t + s) (hsmem s hs))
  have hψb : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ w, ‖e.vctx.ψ (t + s) w‖ ≤ |Cs (σ / 42)| * lScale N ^ σ :=
    fun s hs w => (hb s hs w).1
  have hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖e.vctx.ψ (t + s) a - e.vctx.ψ (t + s) b‖ ≤
      |Cs (σ / 42)| * lScale N ^ σ * ‖a - b‖ := fun s hs a b =>
    capAux_score_lip (fun w => hdiff _ (hsmem' s hs) w) (fun w => (hb s hs w).2) a b
  have hQ := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hr4 : shellScaleLong β N k ≤ 4 := by
    have := shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk
    have := capAux_tauLong_le_one hD.β_mem.1 hD.κ_mem.1 hN1
    linarith
  have key := capsP_gen (c := e.vctx) hsh.vctx.char hN1 hL0 hl0 hk'
    (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y)
    (mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)) hψb hψl
    (shellScaleLong_pos β hN1 k) hr4 (by positivity) (fun x hx => (hQ x).1 hx)
    (fun x hx => (hQ x).2 hx) z z'
  refine key.trans (le_of_eq ?_)
  ring

/-- **`eq:cap`, gradient estimates** (rev3 L1131-1139): `|h^l_unc| + l⁻¹ |g^l_unc| ≼ 1/(N r_k²)`
on shell `k`, gaining `⟨u⟩⁻¹` for `r_k ≤ 2l`. -/
theorem cap_grad_long : CapShell fun N σ C e t l k z z' =>
    (‖gradX (e.ctx.primPUncQ (e.shellKernelLong N k) N l t) z z'‖ +
        l⁻¹ * ‖gradV (e.ctx.primPUncQ (e.shellKernelLong N k) N l t) z z'‖ ≤
      C * lScale N ^ σ / (N * shellScaleLong e.β N k ^ 2)) ∧
    (shellScaleLong e.β N k ≤ 2 * l →
      ‖gradX (e.ctx.primPUncQ (e.shellKernelLong N k) N l t) z z'‖ +
          l⁻¹ * ‖gradV (e.ctx.primPUncQ (e.shellKernelLong N k) N l t) z z'‖ ≤
        C * lScale N ^ σ / (N * shellScaleLong e.β N k ^ 2 * angleBr (z.2 - z'.2))) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1 / (96 * (L + 1))) (by positivity)
  refine ⟨16 * (24 * (L + 1) + 2) ^ 2 * (4 * (|C₀| + 1) + LQ) * |Cs (σ / 42)|, max N₄ 2, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  obtain ⟨hsh, -, -, -, -, -, hsc, hdiff, -⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hτδ := hN₄ N ((le_max_left _ _).trans hN)
  have hk' : (L + 1) * 3 * l ≤ 1 / 32 := by
    have h1 : l ≤ 1 / (96 * (L + 1)) := hlτ.trans hτδ
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  have hl1 : l < 1 := by nlinarith
  have hsmem : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hsmem' : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hb := fun s hs => capAux_score_bounds (hsc (σ / 42) (by positivity) (t + s) (hsmem s hs))
  have hψb : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ w, ‖e.vctx.ψ (t + s) w‖ ≤ |Cs (σ / 42)| * lScale N ^ σ :=
    fun s hs w => (hb s hs w).1
  have hψl : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, ‖e.vctx.ψ (t + s) a - e.vctx.ψ (t + s) b‖ ≤
      |Cs (σ / 42)| * lScale N ^ σ * ‖a - b‖ := fun s hs a b =>
    capAux_score_lip (fun w => hdiff _ (hsmem' s hs) w) (fun w => (hb s hs w).2) a b
  have hψc := cap_continuousOn_psi_path (c := e.vctx) hsh.vctx.char
    (fun τ hτ z => (hdiff τ hτ z).continuousAt) ht hl1
  have hr0 := shellScaleLong_pos β hN1 k
  have hr4τ := shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk
  have hr1 : shellScaleLong β N k ≤ 1 := by
    have h1 : 4 * tauLong β κ N ≤ 4 * (1 / (96 * (L + 1))) := by linarith
    have h2 : 4 * (1 / (96 * (L + 1))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    linarith
  have hQ := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQl := hLQ e rfl hD.ω_mem N hN1 hS.kernel k hr4τ
  have hQb : ∀ x, ‖e.shellKernelLong N k x‖ ≤ 4 * (|C₀| + 1) / shellScaleLong β N k ^ 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * shellScaleLong β N k
    · exact (hQ x).1 hx
    · rw [(hQ x).2 (not_le.1 hx), norm_zero]; positivity
  have hQc := cap_continuous_of_lip (by positivity) hQl
  have key := capGrad_gen (c := e.vctx) hsh.vctx.char hN1 hL0 hl0 hk'
    (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y)
    (mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)) hψb hψl hψc hr0 hr1 hQc
    (by positivity) hQb (fun x hx => (hQ x).2 hx) hLQ0 hQl z z'
  refine ⟨key.1.trans (le_of_eq ?_), fun h => (key.2 h).trans (le_of_eq ?_)⟩ <;> ring

/-- **`eq:cap`, one-body terms** (rev3 L1140-1141; rev4 `caps_centre`): the centring terms of
shell `k` cost `≼ l r_k/N` in `P^l` and `l B^l`. -/
theorem cap_centre_long : CapShell fun N σ C e t l k z z' =>
    |e.ctx.primPQ (e.shellKernelLong N k) N l t z z' -
        e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z'| +
      l * |e.ctx.primBQ (e.shellKernelLong N k) N l t z z' -
        e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z'| ≤
      C * lScale N ^ σ * l * shellScaleLong e.β N k / N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨Cm, hCm0, hCm⟩ := capAux_shell_mass hD.datum.n_gt (K := K)
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  refine ⟨12 * |Cs (σ / 42)| * Cm * (4 * (|C₀| + 1)), max N₄ 2, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  obtain ⟨hsh, hgK, -, -, hgpos, hprob, hsc, hdiff, hgc⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hl1 : l < 1 := by linarith [hN₄ N ((le_max_left _ _).trans hN)]
  set Λ := |Cs (σ / 42)| * lScale N ^ σ with hΛ
  have hψb : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖e.ctx.ψ τ z‖ ≤ Λ := fun τ hτ z =>
    (capAux_score_bounds (hsc (σ / 42) (by positivity) τ hτ) z).1
  set r := shellScaleLong β N k with hr
  have hr0 : 0 < r := shellScaleLong_pos β hN1 k
  set AQ := 4 * (|C₀| + 1) with hAQ
  have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQb : ∀ x, ‖e.shellKernelLong N k x‖ ≤ AQ / r ^ 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * r
    · exact (hQk x).1 hx
    · rw [(hQk x).2 (not_le.1 hx), norm_zero]; positivity
  have hQ0 : ∀ x, 2 * r < ‖x‖ → e.shellKernelLong N k x = 0 := fun x hx => (hQk x).2 hx
  have hQc := cap_continuous_of_lip (by positivity)
    (hLQ e rfl hD.ω_mem N hN1 hS.kernel k (shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk))
  have hm : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x,
      ∫ w, ‖e.shellKernelLong N k (x - w.1)‖ ∂(vlasovMeasure e.g τ) ≤ Cm * AQ * r :=
    fun τ hτ x => hCm e.g τ (hgK τ hτ) (hprob τ hτ) _ AQ r hr0 (by positivity) hQc hQb hQ0 x
  have hm' : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x,
      ∫ w, ‖e.shellKernelLong N k (w.1 - x)‖ ∂(vlasovMeasure e.g τ) ≤ Cm * AQ * r := by
    intro τ hτ x
    have := hCm e.g τ (hgK τ hτ) (hprob τ hτ) (fun y => e.shellKernelLong N k (-y)) AQ r hr0
      (by positivity) (hQc.comp continuous_neg) (fun y => hQb _)
      (fun y hy => hQ0 _ (by rwa [norm_neg])) x
    simpa [neg_sub] using this
  have hpc : ∀ w, Continuous fun s => e.ctx.pathAt t s w := fun w =>
    capAux_continuous_path (c := e.vctx) hsh.vctx.char t w
  have hψc : ∀ w, ContinuousOn (fun s => e.ctx.ψ (t + s) (e.ctx.pathAt t s w)) (Set.Icc 0 l) :=
    fun w => cap_continuousOn_psi_path (c := e.vctx) hsh.vctx.char
      (fun τ hτ z => (hdiff τ hτ z).continuousAt) ht hl1 w
  have iU := capAux_intervalIntegrable_Ukernel (c := e.ctx) hpc hgc
    (fun τ hτ z => (hgpos τ hτ z).le) hprob (fun τ hτ z => (hdiff τ hτ z).continuousAt) hψb ht
    hl0.le hl1 hQc hQb z z'
  have iG : IntervalIntegrable (fun s => hQ (e.ctx.ψ (t + s)) (e.shellKernelLong N k)
      (e.ctx.pathAt t s z) (e.ctx.pathAt t s z')) MeasureTheory.volume 0 l := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hl0.le]
    have hR : Continuous fun s => (e.ctx.pathAt t s z).1 - (e.ctx.pathAt t s z').1 :=
      (continuous_fst.comp (hpc z)).sub (continuous_fst.comp (hpc z'))
    exact ((hψc z).sub (hψc z')).inner (hQc.comp hR).continuousOn
  have hUG : ∀ s ∈ Set.uIoc (0 : ℝ) l,
      |e.ctx.Ukernel (e.shellKernelLong N k) (t + s) (e.ctx.pathAt t s z) (e.ctx.pathAt t s z') -
        hQ (e.ctx.ψ (t + s)) (e.shellKernelLong N k) (e.ctx.pathAt t s z)
          (e.ctx.pathAt t s z')| ≤ 6 * Λ * (Cm * AQ * r) := by
    intro s hs
    rw [Set.uIoc_of_le hl0.le] at hs
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have := hprob _ hmem
    exact capAux_centring (vlasovMeasure e.g (t + s)) (hψb _ hmem) hQc hQb (hm _ hmem)
      (hm' _ hmem) _ _
  refine (capCentre_gen hN1 hl0 iU iG hUG).trans (le_of_eq ?_)
  ring

/-- **Differentiability of the centring part** (leaf; `cap_centre_prim_diff`): `x ↦ (P^l - P^l_unc)((x, v), z')` and
`v ↦ (P^l - P^l_unc)((x, v), z')` are differentiable (shell `k`).  Informal proof: only `Π₂h` depends
on the first variable (`UQ_sub_hQ_sub_first`), so
`(P^l - P^l_unc)(z, z') = -N⁻¹ ∫_0^l (1 - s/l) Π₂h_{t+s}(z_s) ds + (terms independent of z)`;
`Π₂h_τ(a) = ⟨ψ_τ(a), (Q ⋆ ρ_τ)(a.1)⟩ - (Q ⋆ j_τ)(a.1)` with `ρ_τ = ∫ g_τ dv`, `j_τ = ∫ ψ_τ g_τ dv`
is `C¹` (`ψ_τ` is `C¹`, `g_τ` is `C²` with `|∇g_τ| ≲ ⟨v⟩^{-n}`, `Q` bounded with compact support);
`z ↦ z_s = φ_{t+s,t}(z)` is `C¹` (the field `E_f` is `C¹`, differentiable dependence of the
characteristics on the initial point); differentiate
under `∫ ds` (bounded derivatives).  Needed because the clause below is a difference of gradients:
`gradient` is `0` at points of non-differentiability, so without this leaf the difference could be
`∇P^l_unc` alone (`K_ε` is only Lipschitz). -/
theorem cap_centre_differentiable_long : CapShell fun N _ _ e t l k z z' =>
    DifferentiableAt ℝ (fun x : Pos =>
      e.ctx.primPQ (e.shellKernelLong N k) N l t (x, z.2) z' -
        e.ctx.primPUncQ (e.shellKernelLong N k) N l t (x, z.2) z') z.1 ∧
    DifferentiableAt ℝ (fun v : Pos =>
      e.ctx.primPQ (e.shellKernelLong N k) N l t (z.1, v) z' -
        e.ctx.primPUncQ (e.shellKernelLong N k) N l t (z.1, v) z') z.2 := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  refine ⟨0, max N₄ 2, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  obtain ⟨hsh, hgK, -, -, hgpos, hprob, hsc, hdiff, hgc⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN; omega
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hl1 : l < 1 := by linarith [hN₄ N ((le_max_left _ _).trans hN)]
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = |Cs (σ / 42)| * lScale N ^ σ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛdef]; exact mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)
  -- shell kernel: bound and Lipschitz constant
  have hr0 : 0 < shellScaleLong β N k := shellScaleLong_pos β hN1 k
  have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQb : ∀ x, ‖e.shellKernelLong N k x‖ ≤ 4 * (|C₀| + 1) / shellScaleLong β N k ^ 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * shellScaleLong β N k
    · exact (hQk x).1 hx
    · rw [(hQk x).2 (not_le.1 hx), norm_zero]; positivity
  have hQL' : LipschitzWith (Real.toNNReal (LQ / shellScaleLong β N k ^ 3))
      (e.shellKernelLong N k) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hLQ0 (by positivity))]
    exact hLQ e rfl hD.ω_mem N hN1 hS.kernel k
      (shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk) x y
  -- inputs from the environment and the flow
  have hω0 : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  have hψb : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖e.ctx.ψ τ z‖ ≤ Λ := fun τ hτ z => by
    rw [hΛdef]; exact (capAux_score_bounds (hsc (σ / 42) (by positivity) τ hτ) z).1
  have hψL : ∀ τ ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ a b : Phase,
      ‖e.ctx.ψ τ a - e.ctx.ψ τ b‖ ≤ Λ * ‖a - b‖ := fun τ hτ a b => by
    rw [hΛdef]
    exact capAux_score_lip (fun w => hdiff τ hτ w)
      (fun w => (capAux_score_bounds (hsc (σ / 42) (by positivity) τ
        (Set.Ioo_subset_Icc_self hτ)) w).2) a b
  have hφc : Continuous (fun p : ℝ × Phase => φ (t + p.1) t p.2) :=
    (IsVlasovCharacteristic.continuous hω0 hS.sol hS.char).comp
      ((continuous_const.add continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  have hφd : ∀ s ∈ Set.Icc (0 : ℝ) l, Differentiable ℝ (φ (t + s) t) := fun s _ a => by
    have hC := IsVlasovCharacteristic.contDiff_one_initial hω0 hS.sol hS.char (t + s)
    have hC' : ContDiff ℝ 1 (fun a : Phase => φ (t + s) t a) :=
      hC.comp (contDiff_const.prodMk contDiff_id)
    exact (hC'.differentiable (by norm_num) a)
  obtain ⟨Kφ, hKφ⟩ := cap_flow_lipschitz hω0 hS.sol hS.char hD.T_pos hL0
    (fun σ' hσ' x y => hsh.lip σ' hσ' x y)
  have hmemT (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) l) : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2, hl1]⟩
  have htT : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hφlip : ∀ s ∈ Set.Icc (0 : ℝ) l, LipschitzWith Kφ (φ (t + s) t) := fun s hs =>
    hKφ _ (hmemT s hs) _ htT
  -- transport of the reference density along the characteristics
  have hmap : ∀ s ∈ Set.Icc (0 : ℝ) l, (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t).map
      (φ (t + s) t) = vlasovMeasure (referenceDensity ϕ Cg W fin φ N) (t + s) := by
    intro s hs
    have hLip : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), LipschitzWith (Real.toNNReal L) (selfField ω f τ) :=
      fun τ hτ => LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]
        exact hsh.lip τ hτ x y
    have hg : ∀ s' ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t' ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
        referenceDensity ϕ Cg W fin φ N s' z =
          referenceDensity ϕ Cg W fin φ N t' (φ t' s' z) := by
      intro s' _ t' _ z
      unfold referenceDensity
      rw [IsVlasovCharacteristic.comp hω0 hS.sol hS.char 0 t' s' z]
    exact cap_map_density hω0 hS.sol hLip hS.char hg (hmemT s hs) htT
  -- the generic centre lemma for the score context
  have key : DifferentiableAt ℝ (fun a => e.ctx.primPQ (e.shellKernelLong N k) N l t a z' -
      e.ctx.primPUncQ (e.shellKernelLong N k) N l t a z') z :=
    cap_centre_prim_diff e.ctx ht hl0 hl1 hQb hQL' hΛ0 hgc
      (fun τ hτ z => (hgpos τ hτ z).le) hprob
      (fun τ hτ z => hdiff τ hτ z) hψb hψL hφc hφd hφlip hmap z z'
  exact ⟨key.comp z.1 (differentiableAt_id.prodMk (differentiableAt_const z.2)),
    key.comp z.2 ((differentiableAt_const z.1).prodMk differentiableAt_id)⟩

/-- **`eq:cap`, one-body terms of the gradients** (rev3 L1140-1141; rev4 `caps_centre_grad`): the
centring terms of shell `k` cost `≼ l r_k/N` in `h^l` and `g^l`.  Lipschitz route: the centring part
moves by `≤ C_p Λ A_Q r_k |w_s - z_s| l/N` (`capCentreDiff_gen`, `capAux_projSecond_lip`), the paths
by `|w_s - z_s| ≤ 2 |w - z|` (`pathAt_sub_le_gen`); `cap_gradient_sub_norm_le` with the leaf
`cap_centre_differentiable_long`. -/
theorem cap_centre_grad_long : CapShell fun N σ C e t l k z z' =>
    ‖gradX (e.ctx.primPQ (e.shellKernelLong N k) N l t) z z' -
        gradX (e.ctx.primPUncQ (e.shellKernelLong N k) N l t) z z'‖ +
      ‖gradV (e.ctx.primPQ (e.shellKernelLong N k) N l t) z z' -
        gradV (e.ctx.primPUncQ (e.shellKernelLong N k) N l t) z z'‖ ≤
      C * lScale N ^ σ * l * shellScaleLong e.β N k / N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, hL0, hK0, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨Cp, hCp0, hCp⟩ := capAux_projSecond_lip hD.datum.n_gt (K := K)
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨_, Nd, hdf⟩ := cap_centre_differentiable_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1
    (δ := 1 / (96 * (L + 1))) (by positivity)
  refine ⟨4 * Cp * |Cs (σ / 42)| * (4 * (|C₀| + 1)), max (max N₄ 2) Nd, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  obtain ⟨hsh, hgK, hgfd, hgC2, hgpos, hprob, hsc, hdiff, hgc⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN' : max N₄ 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by have := (le_max_right _ _).trans hN'; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hdx, hdv⟩ := hdf f φ N Kε ob hS ((le_max_right _ _).trans hN) t ht l hl k hk z z'
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hk' : (L + 1) * 3 * l ≤ 1 / 32 := by
    have h1 : l ≤ 1 / (96 * (L + 1)) := hlτ.trans (hN₄ N ((le_max_left _ _).trans hN'))
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  have hl1 : l < 1 := by nlinarith
  have hLl : L * l ≤ 1 / 2 := by nlinarith
  have hLl2 : L * l ^ 2 ≤ 1 / 4 := by
    have : L * l ^ 2 = (L * l) * l := by ring
    rw [this]
    have : 0 ≤ L * l := by positivity
    nlinarith
  have hsmem : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hsmem' : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  set Λ := |Cs (σ / 42)| * lScale N ^ σ with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg (abs_nonneg _) (capAux_lScale_rpow_nonneg N σ)
  have hψb : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖e.ctx.ψ τ z‖ ≤ Λ := fun τ hτ z =>
    (capAux_score_bounds (hsc (σ / 42) (by positivity) τ hτ) z).1
  set r := shellScaleLong β N k with hr
  have hr0 : 0 < r := shellScaleLong_pos β hN1 k
  set AQ := 4 * (|C₀| + 1) with hAQ
  have hAQ0 : 0 ≤ AQ := by positivity
  have hQk := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k
  have hQb : ∀ x, ‖e.shellKernelLong N k x‖ ≤ AQ / r ^ 2 := by
    intro x
    by_cases hx : ‖x‖ ≤ 2 * r
    · exact (hQk x).1 hx
    · rw [(hQk x).2 (not_le.1 hx), norm_zero]; positivity
  have hQ0 : ∀ x, 2 * r < ‖x‖ → e.shellKernelLong N k x = 0 := fun x hx => (hQk x).2 hx
  have hQc := cap_continuous_of_lip (by positivity)
    (hLQ e rfl hD.ω_mem N hN1 hS.kernel k (shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 hk))
  have hpc : ∀ w, Continuous fun s => e.ctx.pathAt t s w := fun w =>
    capAux_continuous_path (c := e.vctx) hsh.vctx.char t w
  have hψc : ∀ w, ContinuousOn (fun s => e.ctx.ψ (t + s) (e.ctx.pathAt t s w)) (Set.Icc 0 l) :=
    fun w => cap_continuousOn_psi_path (c := e.vctx) hsh.vctx.char
      (fun τ hτ z => (hdiff τ hτ z).continuousAt) ht hl1 w
  have iU : ∀ w, IntervalIntegrable (fun s => e.ctx.Ukernel (e.shellKernelLong N k) (t + s)
      (e.ctx.pathAt t s w) (e.ctx.pathAt t s z')) MeasureTheory.volume 0 l := fun w =>
    capAux_intervalIntegrable_Ukernel (c := e.ctx) hpc hgc
      (fun τ hτ z => (hgpos τ hτ z).le) hprob (fun τ hτ z => (hdiff τ hτ z).continuousAt) hψb ht
      hl0.le hl1 hQc hQb w z'
  have iG : ∀ w, IntervalIntegrable (fun s => hQ (e.ctx.ψ (t + s)) (e.shellKernelLong N k)
      (e.ctx.pathAt t s w) (e.ctx.pathAt t s z')) MeasureTheory.volume 0 l := by
    intro w
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hl0.le]
    have hR : Continuous fun s => (e.ctx.pathAt t s w).1 - (e.ctx.pathAt t s z').1 :=
      (continuous_fst.comp (hpc w)).sub (continuous_fst.comp (hpc z'))
    exact ((hψc w).sub (hψc z')).inner (hQc.comp hR).continuousOn
  -- the centring part moves by `≤ C_p Λ A_Q r ρ l/N` when the paths stay `ρ`-close
  have hLipD : ∀ (w : Phase) (ρ : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.pathAt t s w - e.ctx.pathAt t s z‖ ≤ ρ) →
      |(e.ctx.primPQ (e.shellKernelLong N k) N l t w z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t w z') -
        (e.ctx.primPQ (e.shellKernelLong N k) N l t z z' -
          e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z')| ≤
        Cp * Λ * AQ * r * ρ * l / N := by
    intro w ρ hp
    refine capCentreDiff_gen hN1 hl0 (iU w) (iG w) (iU z) (iG z) (fun s hs => ?_)
    rw [Set.uIoc_of_le hl0.le] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hmem := hsmem s hs'
    have hd' : Differentiable ℝ (e.ctx.ψ (t + s)) := fun w =>
      (hdiff _ (hsmem' s hs') w).comp w ((differentiableAt_const _).prodMk differentiableAt_id)
    have hb := capAux_score_bounds (hsc (σ / 42) (by positivity) (t + s) hmem)
    have hψl : ∀ a b, ‖e.ctx.ψ (t + s) a - e.ctx.ψ (t + s) b‖ ≤ Λ * ‖a - b‖ := fun a b =>
      capAux_score_lip (fun w => hdiff _ (hsmem' s hs') w) (fun w => (hb w).2) a b
    have := hCp e.g (t + s) (hgK _ hmem) (hgfd _ hmem)
      ((hgC2 _ hmem).differentiable (by norm_num)) (fun w => (hgpos _ hmem w).le) (hprob _ hmem)
      (e.ctx.ψ (t + s)) Λ hd'.continuous (hψb _ hmem) hψl (e.shellKernelLong N k) AQ r hr0
      hAQ0 hQc hQb hQ0 (e.ctx.pathAt t s w) (e.ctx.pathAt t s z)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (hp s hs') (by positivity)
  have hM : 0 ≤ 2 * Cp * Λ * AQ * r * l / N := by positivity
  -- the `x`-direction
  have gX : ‖gradX (e.ctx.primPQ (e.shellKernelLong N k) N l t) z z' -
      gradX (e.ctx.primPUncQ (e.shellKernelLong N k) N l t) z z'‖ ≤
        2 * Cp * Λ * AQ * r * l / N := by
    unfold gradX
    refine cap_gradient_sub_norm_le hM hdx (Filter.Eventually.of_forall fun x => ?_)
    have hp : ∀ s ∈ Set.Icc (0 : ℝ) l,
        ‖e.ctx.pathAt t s (x, z.2) - e.ctx.pathAt t s z‖ ≤ 2 * ‖x - z.1‖ := by
      intro s hs
      obtain ⟨h1, h2⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hl0.le hLl hLl2
        (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) (x, z.2) z hs
      simp only [sub_self, norm_zero, mul_zero, add_zero, zero_add] at h1 h2
      have h2' : ‖(e.ctx.pathAt t s (x, z.2)).2 - (e.ctx.pathAt t s z).2‖ ≤ ‖x - z.1‖ := h2
      rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
      exact ⟨h1, by linarith [norm_nonneg (x - z.1)]⟩
    rw [Real.norm_eq_abs]
    refine (hLipD (x, z.2) _ hp).trans (le_of_eq ?_)
    ring
  -- the `v`-direction
  have gV : ‖gradV (e.ctx.primPQ (e.shellKernelLong N k) N l t) z z' -
      gradV (e.ctx.primPUncQ (e.shellKernelLong N k) N l t) z z'‖ ≤
        2 * Cp * Λ * AQ * r * l / N := by
    unfold gradV
    refine cap_gradient_sub_norm_le hM hdv (Filter.Eventually.of_forall fun v => ?_)
    have hp : ∀ s ∈ Set.Icc (0 : ℝ) l,
        ‖e.ctx.pathAt t s (z.1, v) - e.ctx.pathAt t s z‖ ≤ 2 * ‖v - z.2‖ := by
      intro s hs
      obtain ⟨h1, h2⟩ := pathAt_sub_le_gen (c := e.vctx) hsh.vctx.char hL0 hl0.le hLl hLl2
        (fun s hs x y => hsh.vctx.lip _ (hsmem s hs) x y) (z.1, v) z hs
      simp only [sub_self, norm_zero, zero_add] at h1 h2
      have hld : l * ‖v - z.2‖ ≤ ‖v - z.2‖ := mul_le_of_le_one_left (norm_nonneg _) hl1.le
      have h1' : ‖(e.ctx.pathAt t s (z.1, v)).1 - (e.ctx.pathAt t s z).1‖ ≤ 2 * (l * ‖v - z.2‖) :=
        h1
      have h2' : ‖(e.ctx.pathAt t s (z.1, v)).2 - (e.ctx.pathAt t s z).2‖ ≤
          ‖v - z.2‖ + l * ‖v - z.2‖ := h2
      rw [norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs]
    refine (hLipD (z.1, v) _ hp).trans (le_of_eq ?_)
    ring
  refine (add_le_add gX gV).trans (le_of_eq ?_)
  rw [hΛ]
  ring

/-- Monotonicity in the constant: `X ≤ C a/b`, `C ≤ C'`, `a, b ≥ 0` give `X ≤ C' a/b`. -/
theorem cap_mono_div {X C C' a b : ℝ} (h : X ≤ C * a / b) (hC : C ≤ C') (ha : 0 ≤ a)
    (hb : 0 ≤ b) : X ≤ C' * a / b :=
  h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC ha) hb)

/-- rev3 `eq:cap` (L1126-1141; B.4.3). Route: rev4 `caps_P` (A.S4.4) with `g_t`; the conjunction of
the clauses `cap_vanish_long`, `cap_P_long`, `cap_grad_long`, `cap_centre_long`,
`cap_centre_grad_long` with the maximal constant. -/
theorem cap_bound_long : CapStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_, N₁, h₁⟩ := cap_vanish_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₂, N₂, h₂⟩ := cap_P_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₃, N₃, h₃⟩ := cap_grad_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₅, N₅, h₅⟩ := cap_centre_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₆, N₆, h₆⟩ := cap_centre_grad_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨max (max C₂ C₃) (max C₅ C₆), max (max N₁ N₂) (max (max N₃ N₅) (max N₆ 1)), ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k hk z z'
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, ⟨hN₃, hN₅⟩, hN₆, hN1⟩ := hN
  have hL := capAux_lScale_rpow_nonneg N σ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hr := shellScaleLong_pos β hN1 k
  have hl0 := (capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl).1
  have hU := one_le_angleBr (z.2 - z'.2)
  have hC2 : C₂ ≤ max (max C₂ C₃) (max C₅ C₆) := (le_max_left _ _).trans (le_max_left _ _)
  have hC3 : C₃ ≤ max (max C₂ C₃) (max C₅ C₆) := (le_max_right _ _).trans (le_max_left _ _)
  have hC5 : C₅ ≤ max (max C₂ C₃) (max C₅ C₆) := (le_max_left _ _).trans (le_max_right _ _)
  have hC6 : C₆ ≤ max (max C₂ C₃) (max C₅ C₆) := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨h3a, h3b⟩ := h₃ f φ N Kε ob hS hN₃ t ht l hl k hk z z'
  refine ⟨h₁ f φ N Kε ob hS hN₁ t ht l hl k hk z z',
    cap_mono_div (h₂ f φ N Kε ob hS hN₂ t ht l hl k hk z z') hC2 hL (by positivity),
    cap_mono_div h3a hC3 hL (by positivity),
    fun hrl => cap_mono_div (h3b hrl) hC3 hL (by positivity), ?_, ?_⟩
  · have := h₅ f φ N Kε ob hS hN₅ t ht l hl k hk z z'
    refine this.trans (div_le_div_of_nonneg_right ?_ hNpos.le)
    gcongr
  · have := h₆ f φ N Kε ob hS hN₆ t ht l hl k hk z z'
    refine this.trans (div_le_div_of_nonneg_right ?_ hNpos.le)
    gcongr

end CoulombCutoff
