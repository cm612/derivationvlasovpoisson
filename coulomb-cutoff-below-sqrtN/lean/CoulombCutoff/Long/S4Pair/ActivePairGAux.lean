module

public import CoulombCutoff.Long.S4Pair.BadPairs
public import CoulombCutoff.Long.S4Pair.Cap
public import CoulombCutoff.Long.S3Shift.Bj
public import CoulombCutoff.Long.S3Shift.TwoAux
public import CoulombCutoff.Long.S3Shift.ShiftImageAux
public import CoulombCutoff.Short.S4Average.ActiveAux

/-!
# rev3 §4.3: shell sums for the `g^τ, h^τ` bounds of `eq:active` (node B.4.8), helper file

Helper of `active_pair_g`, `active_pair_h` (rev3 L1219-1224; = rev4 `gP_tau_le_Hvisit`).

Route: write `K^τ = ∑_{k ≤ K} K_{(k)}` over the dyadic shells (`shellKernelLong_sum`), bound the
gradient of each shell primitive through `eq:cap`, and a shell with a visit through `eq:visit`.
The first step is the leaf `shell_grad_long` (the sum of the shell majorants controls the gradient
of the total): the gradients `gradV`, `gradX` are `0` where the function is not differentiable, so
the additivity `∇(∑ F_k) = ∑ ∇F_k` fails in general, and the proof goes, as in rev4
(`caps_g_lip`, `caps_g_lip_explicit`, `caps_centre_grad_lip`, `AvgCtx.primPB_eq_sum`,
`norm_gradient_le_of_lip`), through the Lipschitz form of the shell bounds.  The gradient form of
`cap_bound_long` alone does not suffice for this step.  Everything after the leaf (the visit
arithmetic, the number of shells, `∑ r_k ≲ τ`) is proved here.

Differs from the paper: the shell radii in the leaf are truncated at `2τ` (`ρ_k = min(r_k, 2τ)`;
`K^τ` is supported in `|x| ≤ 2τ`, so the last shell, `r_K ∈ [2τ, 4τ)`, is treated as a shell of
radius `2τ`), and the visit radius of shell `k` is `2 ρ_k`.

Main declarations: `ShellGradStatement`, `shell_grad_long`, `PairEnv.shell_bound`,
`PairEnv.Hvis_symm`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped Classical

/-- Truncated shell radius `ρ_k = min(r_k, 2τ)`. -/
noncomputable def rhoShell (β κ : ℝ) (N k : ℕ) : ℝ :=
  min (shellScaleLong β N k) (2 * tauLong β κ N)

/-- **Shell majorant of `‖g^τ‖` and `‖h^τ‖`** (leaf; rev3 L1219-1224, see the module docstring):
the gradients of `P^τ` are bounded by the sum over the shells `k ≤ K` of the visit term
`C L^σ a/(N ρ_k² ⟨u⟩)` (present only if `|R_s| ≤ 2ρ_k` for some `s ∈ [0, τ]`; `a = τ` for `g`,
`a = 1` for `h`) and the centring term `C L^σ τ ρ_k/N`. -/
def ShellGradStatement : Prop :=
  PairDet fun N σ C e t =>
    0 ≤ C ∧ ∀ z z' : Phase,
      ‖e.gP N (tauLong e.β e.κ N) t z z'‖ ≤
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          ((if ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
              ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k then
            C * lScale N ^ σ * tauLong e.β e.κ N /
              (N * rhoShell e.β e.κ N k ^ 2 * angleBr (z.2 - z'.2)) else 0) +
          C * lScale N ^ σ * tauLong e.β e.κ N * rhoShell e.β e.κ N k / N) ∧
      ‖e.hP N (tauLong e.β e.κ N) t z z'‖ ≤
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          ((if ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
              ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k then
            C * lScale N ^ σ /
              (N * rhoShell e.β e.κ N k ^ 2 * angleBr (z.2 - z'.2)) else 0) +
          C * lScale N ^ σ * tauLong e.β e.κ N * rhoShell e.β e.κ N k / N)

/-- Leaf: `eq:cap` summed over the shells (rev3 L1219-1224; B.4.8), through the Lipschitz form of
the shell bounds (rev4 `caps_g_lip`, `caps_g_lip_explicit`, `caps_centre_grad_lip`,
`primPB_eq_sum`, `norm_gradient_le_of_lip`).  Informal proof: `P^τ = ∑_k P_k`
(`shellKernelLong_sum`, linearity of `Q ↦ U^Q`); on shell `k` the uncentred primitive is locally
constant in `v` (position) without a visit, and otherwise has gradient `≼ τ/(N r² ⟨u⟩)` (`h`:
`1/(N r² ⟨u⟩)`) by `eq:cap` (for the last shell, whose radius exceeds `2τ`, as the shell of radius
`2τ`); the centring costs `≼ τ r_k/N`.  Risk: M-H (port of the rev4 Lipschitz caps to the
environment `e.ctx`, needing its `Admissible` bounds from `referenceDensity_bounds`). -/
theorem shell_grad_long : ShellGradStatement := by
  sorry

/-! ### Scale facts -/

theorem pg_lScale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < lScale N :=
  lt_of_lt_of_le one_pos (lScale_one_le hN)

theorem pg_cutoff_pos (β : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < cutoffScale β N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem pg_tau_pos (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < tauLong β κ N :=
  Real.rpow_pos_of_pos (pg_lScale_pos hN) _

/-- `τ ≤ 1`. -/
theorem pg_tau_le_one {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ) {N : ℕ}
    (hN : 1 ≤ N) : tauLong β κ N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (lScale_one_le hN)
    (by linarith [gammaExp_pos hβ.1 hκ])

/-- `ε ≤ τ`. -/
theorem pg_cutoff_le_tau {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    cutoffScale β N ≤ tauLong β κ N :=
  (cutoffScale_le_mLong hβ hκ hN).trans (mLong_le_tauLong hβ hκ.1 hN)

/-- `N ε² ≤ 1` (`β ≥ 1/2`). -/
theorem pg_N_eps_sq_le_one {β : ℝ} (hβ : 1 / 2 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * cutoffScale β N ^ 2 ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε2 : cutoffScale β N ^ 2 ≤ (N : ℝ)⁻¹ := by
    unfold cutoffScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by push_cast; linarith)
  calc (N : ℝ) * cutoffScale β N ^ 2 ≤ N * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hε2 hNpos.le
    _ = 1 := mul_inv_cancel₀ hNpos.ne'

/-- `N τ r_0² = 1`. -/
theorem pg_N_tau_r0_sq (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * tauLong β κ N * r0Long β κ N ^ 2 = 1 := by
  have h0 : 0 < (N : ℝ) * tauLong β κ N := mul_pos (by exact_mod_cast hN) (pg_tau_pos β κ hN)
  unfold r0Long
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  norm_num
  exact Real.rpow_neg_one _ ▸ mul_inv_cancel₀ h0.ne'

/-- `ε ≤ r_0`. -/
theorem pg_cutoff_le_r0 {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ) {N : ℕ}
    (hN : 1 ≤ N) : cutoffScale β N ≤ r0Long β κ N := by
  have hε := pg_cutoff_pos β hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hτ := pg_tau_pos β κ hN
  have hr0 : 0 < r0Long β κ N := Real.rpow_pos_of_pos (mul_pos hNpos hτ) _
  have h1 := pg_N_tau_r0_sq β κ hN
  have h2 := pg_N_eps_sq_le_one hβ.1 hN
  have h3 := pg_tau_le_one hβ hκ hN
  refine le_of_sq_le_sq ?_ hr0.le
  -- `ε² ≤ r_0²` from `N τ ε² ≤ 1 = N τ r_0²`
  have : (N : ℝ) * tauLong β κ N * cutoffScale β N ^ 2 ≤ (N : ℝ) * tauLong β κ N * r0Long β κ N ^ 2 := by
    rw [h1]
    calc (N : ℝ) * tauLong β κ N * cutoffScale β N ^ 2 =
          tauLong β κ N * ((N : ℝ) * cutoffScale β N ^ 2) := by ring
      _ ≤ 1 * 1 := mul_le_mul h3 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  exact le_of_mul_le_mul_left this (mul_pos hNpos hτ)

/-- `1 ≤ M`. -/
theorem pg_one_le_MLong {β : ℝ} (hβ : 1 / 2 ≤ β) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ MLong β N := by
  unfold MLong
  have hpos : 0 < (N : ℝ) * cutoffScale β N ^ 2 := by
    have := pg_cutoff_pos β hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [one_le_inv₀ hpos]
  exact pg_N_eps_sq_le_one hβ hN

/-! ### The shells -/

/-- `ρ_k ≥ ε`. -/
theorem pg_cutoff_le_rho {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    cutoffScale β N ≤ rhoShell β κ N k := by
  unfold rhoShell shellScaleLong
  refine le_min ?_ ?_
  · have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have := pg_cutoff_pos β hN
    nlinarith
  · linarith [pg_cutoff_le_tau hβ hκ hN, pg_tau_pos β κ hN]

/-- `ρ_k ≤ 2τ`. -/
theorem pg_rho_le {β κ : ℝ} (N k : ℕ) : rhoShell β κ N k ≤ 2 * tauLong β κ N := min_le_right _ _

/-- `2^K ε < 4τ`. -/
theorem pg_shell_last_lt {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    shellScaleLong β N (shellCountLong β κ N) < 4 * tauLong β κ N := by
  have hε := pg_cutoff_pos β hN
  have hτ := pg_tau_pos β κ hN
  have hy : 1 ≤ 2 * tauLong β κ N / cutoffScale β N := by
    rw [le_div_iff₀ hε]; linarith [pg_cutoff_le_tau hβ hκ hN]
  have hx0 : 0 ≤ Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) :=
    Real.logb_nonneg (by norm_num) hy
  have hlt := Nat.ceil_lt_add_one hx0
  unfold shellScaleLong shellCountLong
  set x := Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) with hx
  have h1 : (2 : ℝ) ^ (⌈x⌉₊ : ℕ) < 2 ^ (x + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  have h2 : (2 : ℝ) ^ (x + 1) = 2 * (2 * tauLong β κ N / cutoffScale β N) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hx,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    ring
  rw [h2] at h1
  calc (2 : ℝ) ^ ⌈x⌉₊ * cutoffScale β N <
        2 * (2 * tauLong β κ N / cutoffScale β N) * cutoffScale β N :=
        mul_lt_mul_of_pos_right h1 hε
    _ = 4 * tauLong β κ N := by field_simp; ring

/-- `∑_{k ≤ K} ρ_k ≤ 8 τ`. -/
theorem pg_sum_rho_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (shellCountLong β κ N + 1), rhoShell β κ N k ≤ 8 * tauLong β κ N := by
  have hlast := pg_shell_last_lt hβ hκ hN
  set K := shellCountLong β κ N
  have hε := pg_cutoff_pos β hN
  have h1 : ∑ k ∈ Finset.range (K + 1), rhoShell β κ N k ≤
      ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k * cutoffScale β N :=
    Finset.sum_le_sum fun k _ => min_le_left _ _
  have h2 : ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k * cutoffScale β N =
      ((2 : ℝ) ^ (K + 1) - 1) * cutoffScale β N := by
    rw [← Finset.sum_mul, geom_sum_eq (by norm_num)]
    norm_num
  have h3 : ((2 : ℝ) ^ (K + 1) - 1) * cutoffScale β N ≤ 2 * ((2 : ℝ) ^ K * cutoffScale β N) := by
    rw [pow_succ]; nlinarith
  unfold shellScaleLong at hlast
  linarith

/-- The number of shells: `K + 1 ≤ 5 log N` (`N ≥ 3`). -/
theorem pg_shellCount_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 3 ≤ N) :
    (((shellCountLong β κ N + 1 : ℕ)) : ℝ) ≤ 5 * Real.log N := by
  have hN1 : 1 ≤ N := by omega
  have hε := pg_cutoff_pos β hN1
  have hτ := pg_tau_pos β κ hN1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNp]
    have := Real.exp_one_lt_d9
    linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hy : 1 ≤ 2 * tauLong β κ N / cutoffScale β N := by
    rw [le_div_iff₀ hε]; linarith [pg_cutoff_le_tau hβ hκ hN1]
  have hx0 : 0 ≤ Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) :=
    Real.logb_nonneg (by norm_num) hy
  have hlt := Nat.ceil_lt_add_one hx0
  unfold shellCountLong
  set x := Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) with hx
  have hyle : 2 * tauLong β κ N / cutoffScale β N ≤ 2 * N := by
    rw [div_le_iff₀ hε]
    have hτ1 := pg_tau_le_one hβ hκ.1 hN1
    have hNe : (N : ℝ) * cutoffScale β N ≥ 1 := by
      have h3 : (N : ℝ) ^ (-1 : ℝ) ≤ cutoffScale β N := by
        unfold cutoffScale
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith [hβ.2])
      rw [Real.rpow_neg_one] at h3
      calc (1 : ℝ) = N * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hNp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hNp.le
    nlinarith
  have hxle : x ≤ (Real.log 2 + Real.log N) / Real.log 2 := by
    rw [hx, Real.logb]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    calc Real.log (2 * tauLong β κ N / cutoffScale β N) ≤ Real.log (2 * N) :=
          Real.log_le_log (by positivity) hyle
      _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hNp.ne'
  have hx2 : x ≤ 1 + 2 * Real.log N := by
    refine hxle.trans ?_
    rw [add_div, div_self (by linarith)]
    have : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  push_cast
  linarith

/-- `log N ≤ C L^σ` (`N ≥ 3`). -/
theorem pg_log_le_lScale {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → Real.log N ≤ C * lScale N ^ σ := by
  obtain ⟨C, hC, H⟩ := log_sq_le_lScale hσ
  refine ⟨C, hC, fun N hN => ?_⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNp]
    have := Real.exp_one_lt_d9
    linarith
  refine le_trans ?_ (H N (by omega))
  nlinarith

/-! ### The visit step -/

/-- `H` is symmetric. -/
theorem PairEnv.Hvis_symm (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) :
    e.Hvis N t z z' = e.Hvis N t z' z := by
  have : e.Iint N t z z' = e.Iint N t z' z := by
    unfold PairEnv.Iint
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [e.ctx.norm_relPos_swap t s z z']
  unfold PairEnv.Hvis
  rw [this]

/-- `H ≥ 0` (copy of `PairEnv.Hvis_nonneg`, which is downstream). -/
theorem PairEnv.Hvis_nonneg_aux (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) :
    0 ≤ e.Hvis N t z z' := by
  by_cases hN : 1 ≤ N
  · have hτ := pg_tau_pos e.β e.κ hN
    have hI : 0 ≤ e.Iint N t z z' := by
      unfold PairEnv.Iint
      refine intervalIntegral.integral_nonneg ?_ fun s _ => ?_
      · have : 0 ≤ Real.log N ^ 2 := sq_nonneg _
        nlinarith
      · positivity
    unfold PairEnv.Hvis
    positivity
  · have : N = 0 := by omega
    subst this
    have hI : 0 ≤ e.Iint 0 t z z' := by
      unfold PairEnv.Iint
      simp [tauLong, lScale]
    unfold PairEnv.Hvis
    positivity

/-- Arithmetic of one shell with a visit: visit bound `min(1, r_0²/(2ρ)²)/u ≤ C_v H` gives
`c a/(N ρ² u) ≤ 4 c max(C_v,1) a M H`. -/
theorem pg_visit_term_le {c a ε r0 ρ N u H Cv : ℝ} {V : Prop} [Decidable V] (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hN : 0 < N) (hε : 0 < ε) (hεr0 : ε ≤ r0) (hερ : ε ≤ ρ) (hu : 1 ≤ u)
    (hH : 0 ≤ H) (hvis : V → min 1 (r0 ^ 2 / (2 * ρ) ^ 2) / u ≤ Cv * H) :
    (if V then c * a / (N * ρ ^ 2 * u) else 0) ≤ 4 * c * max Cv 1 * a * (N * ε ^ 2)⁻¹ * H := by
  have hρ : 0 < ρ := lt_of_lt_of_le hε hερ
  have hC' : 0 < max Cv 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  split_ifs with hV
  · have h1 := hvis hV
    have hH' : (1 / max Cv 1) * min 1 (r0 ^ 2 / (2 * ρ) ^ 2) / u ≤ H := by
      have h2 : Cv * H ≤ max Cv 1 * H := mul_le_mul_of_nonneg_right (le_max_left _ _) hH
      have h3 : min 1 (r0 ^ 2 / (2 * ρ) ^ 2) / u ≤ max Cv 1 * H := h1.trans h2
      rw [div_mul_eq_mul_div, one_mul, div_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by linarith)] at h3
      nlinarith
    have := visit_shell_arith (C := 4 * c) (c₈ := 1 / max Cv 1) (τ := a) (N := N) (ε := ε)
      (r₀ := r0) (ρ := 2 * ρ) (r := 2 * ρ) (U := u) (H := H) (by positivity)
      (by positivity) ha hN hε hεr0 (by linarith) le_rfl hu hH'
    calc c * a / (N * ρ ^ 2 * u) = 4 * c * a / (N * (2 * ρ) ^ 2 * u) := by
          field_simp; ring
      _ ≤ 4 * c / (1 / max Cv 1) * a * (N * ε ^ 2)⁻¹ * H := this
      _ = _ := by field_simp
  · have : 0 ≤ 4 * c * max Cv 1 * a * (N * ε ^ 2)⁻¹ * H := by positivity
    exact this

/-- Closing arithmetic: `(K+1) ≤ 5 C_l L^{σ/2}` and `c = C_c L^{σ/2}` give a bound with `L^σ`. -/
theorem pg_orient {Y cnt Lh Ls Cl Cc Cp τ Mv H Nn a : ℝ}
    (hY : Y ≤ cnt * (4 * (Cc * Lh) * Cp * a * Mv * H) + 8 * (Cc * Lh) * τ ^ 2 / Nn)
    (hcnt : cnt ≤ 5 * (Cl * Lh)) (hCc : 0 ≤ Cc) (hCp : 0 ≤ Cp) (hLh : 0 ≤ Lh) (hLs : Lh ≤ Ls)
    (hLL : Lh * Lh = Ls) (hCl : 0 ≤ Cl) (ha : 0 ≤ a) (hM : 0 ≤ Mv) (hH : 0 ≤ H) (hN : 0 < Nn) :
    Y ≤ Ls * ((20 * Cl * Cc * Cp) * (a * Mv * H) + 8 * Cc * τ ^ 2 / Nn) := by
  have h0 : 0 ≤ 4 * (Cc * Lh) * Cp * a * Mv * H := by positivity
  have h1 : cnt * (4 * (Cc * Lh) * Cp * a * Mv * H) ≤
      5 * (Cl * Lh) * (4 * (Cc * Lh) * Cp * a * Mv * H) :=
    mul_le_mul_of_nonneg_right hcnt h0
  have h2 : 5 * (Cl * Lh) * (4 * (Cc * Lh) * Cp * a * Mv * H) =
      Ls * ((20 * Cl * Cc * Cp) * (a * Mv * H)) := by rw [← hLL]; ring
  have h3 : 8 * (Cc * Lh) * τ ^ 2 / Nn ≤ Ls * (8 * Cc * τ ^ 2 / Nn) := by
    have : 8 * (Cc * Lh) * τ ^ 2 / Nn = Lh * (8 * Cc * τ ^ 2 / Nn) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hLs (by positivity)
  nlinarith

/-- **Shell sum with visits** (deterministic part of `active_pair_g/h`): a bound by the shell
majorants of `ShellGradStatement` (`a = τ` or `1`) is `≤ (K+1) 4 c C' a M H + 8 c τ²/N`. -/
theorem PairEnv.shell_bound (e : PairEnv)
    (hβ : e.β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : e.κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ}
    (hN : 1 ≤ N) (t : ℝ) (z z' : Phase) {c a Cv Y : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hCv : ∀ r : ℝ, cutoffScale e.β N ≤ r → r ≤ 4 * tauLong e.β e.κ N →
      (∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N), ‖e.ctx.relPos t s z z'‖ ≤ r) →
        min 1 (r0Long e.β e.κ N ^ 2 / r ^ 2) / angleBr (z.2 - z'.2) ≤ Cv * e.Hvis N t z z')
    (hY : Y ≤ ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
      ((if ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k then
        c * a / (N * rhoShell e.β e.κ N k ^ 2 * angleBr (z.2 - z'.2)) else 0) +
        c * tauLong e.β e.κ N * rhoShell e.β e.κ N k / N)) :
    Y ≤ ((shellCountLong e.β e.κ N + 1 : ℕ) : ℝ) *
        (4 * c * max Cv 1 * a * MLong e.β N * e.Hvis N t z z') + 8 * c * tauLong e.β e.κ N ^ 2 / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε := pg_cutoff_pos e.β hN
  have hτ := pg_tau_pos e.β e.κ hN
  have hH0 := e.Hvis_nonneg_aux N t z z'
  rw [Finset.sum_add_distrib] at hY
  have t1 : ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
      (if ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k then
        c * a / (N * rhoShell e.β e.κ N k ^ 2 * angleBr (z.2 - z'.2)) else 0) ≤
      ((shellCountLong e.β e.κ N + 1 : ℕ) : ℝ) *
        (4 * c * max Cv 1 * a * MLong e.β N * e.Hvis N t z z') := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    refine pg_visit_term_le (Cv := Cv) (V := ∃ s ∈ Set.Icc (0 : ℝ) (tauLong e.β e.κ N),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * rhoShell e.β e.κ N k) hc ha hNpos hε
      (pg_cutoff_le_r0 hβ hκ.1 hN) (pg_cutoff_le_rho hβ hκ hN k) (one_le_angleBr _) hH0 ?_ |>.trans
      (le_of_eq (by simp only [MLong]))
    intro hV
    have := hCv (2 * rhoShell e.β e.κ N k)
      (by linarith [pg_cutoff_le_rho hβ hκ hN k]) (by linarith [pg_rho_le (β := e.β) (κ := e.κ) N k]) hV
    exact this
  have t2 : ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
      c * tauLong e.β e.κ N * rhoShell e.β e.κ N k / N ≤ 8 * c * tauLong e.β e.κ N ^ 2 / N := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    calc c * tauLong e.β e.κ N * ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1), rhoShell e.β e.κ N k
        ≤ c * tauLong e.β e.κ N * (8 * tauLong e.β e.κ N) :=
          mul_le_mul_of_nonneg_left (pg_sum_rho_le hβ hκ hN) (by positivity)
      _ = 8 * c * tauLong e.β e.κ N ^ 2 := by ring
  linarith

end CoulombCutoff
