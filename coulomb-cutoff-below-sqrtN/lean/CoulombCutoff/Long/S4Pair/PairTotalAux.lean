module

public import CoulombCutoff.Long.S4Pair.Rowg
public import CoulombCutoff.Short.S4Average.Pairs
public import CoulombCutoff.Long.S3Shift.ShiftImageAux

/-!
# rev3 §4.2: totals over pairs, decomposition (`eq:pairtotal`, node B.4.5)

Decomposition of `pairtotal_bound` (rev3 L1153-1167) into the kernel data of `eq:glz` and a
proved probabilistic and arithmetic part, generalising rev4 `pairs_bound` (A.S4.6, `Pairs.lean`).

Route (rev3 L1153-1167): apply `eq:glz` (`glz_tail`, A.I6.5, Markov at order `q = 2Ap`) to
`N P^τ/τ`, `N B^τ` and `U^{K_ε - K^τ}`; the four norm bounds of each kernel are the sub-leaves
`pairtotal_data_PB` (squared row norms `≼ 1/τ`, operator norms `≼ τ`, suprema `≼ 1/(τ ε)`) and
`pairtotal_data_U` (squared row norm `≼ 1/τ`, supremum `≼ 1/τ²`, operator norm `≤ C_U` *uniformly*,
"only the last operator norm enters the constant in front of `Ap`").  Proved here:
* `glz_ratio_le`, `glz_tail_exp`: generic (any probability measure, any kernel with `GLZBounds`)
  form of the tail bound `≤ e^{-q}` under four polynomial conditions on the data (reusable);
* `aZero_bounds`, `pairtotal_scales`, `eventually_mul_lScale_rpow_le`: scale identities and the
  eventual inequalities in `L = N^{1/42}` (`1 ≪ pτ = L^κ`, `p/(Nτε) ≪ 1`, `p/(Nτ²) ≪ 1`);
* `pairtotal_bound_of_data` (in `PairTotal`): `eq:pairtotal` from the two data statements,
  with `c₁ = κ/4`, the
  kernel losses taken at `L^{κ/4}`, `C = 8 e C_g (C_U + 1)` (independent of `A` and `σ`), `C_A = 1`.

* `pairtotal_data_PB` (proved): structure (`pairtotal_PB_struct`, centring by Fubini and transport
  along the flow, `pairtotal_weighted_centred`, `PairEnv.pairtotal_prim_centred`), suprema
  (`pairtotal_PB_sup`, a copy of the downstream `rabs_sup_bound`), row norms
  (`pairtotal_PB_rows`, from `rowg_bound`);
* `pairtotal_data_U` (proved): row `L²` norm (`pairtotal_U_row_sq`, kernel moments
  over annuli), supremum (`UQ_abs_le`), and the operator norm split into "centring is a
  contraction" (`pairtotal_opNorm_UQ_le`, proved) and the uniform operator norm of
  `h^{K_ε-K^τ}` (`pairtotal_hQ_opNorm`, by weighted Schur).

Differs from the paper: the data of `U^{K_ε-K^τ}` is allowed a loss `L^σ` in the row norm and the
supremum (not in the operator norm); the paper's `≲` there is stronger.  The density bounds are the
polynomial ones `g_t ≤ K⟨v⟩^{-n}` of `capEnv_facts`, and `|ψ_t| ≤ C_σ N^σ` is absorbed in `L^σ`.

Main declarations: `glz_ratio_le`, `glz_tail_exp`, `PairTotalDataPBStatement`, `pairtotal_data_PB`,
`PairTotalDataUStatement`, `pairtotal_data_U`, `pairtotal_condsPB`, `pairtotal_condsU`,
`three_exp_neg_two_mul_le` (`pairtotal_bound_of_data` is in `PairTotal`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### Generic tail bound from `GLZBounds` -/

/-- The ratio of `glz_tail` is at most `e^{-1}` under four polynomial conditions on the data
(each term is at most `e^{-1}/4`). -/
theorem glz_ratio_le {Cg q a b c d n u : ℝ} (hCg : 0 < Cg) (hq : 0 ≤ q) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hc : 0 ≤ c) (_hd : 0 ≤ d) (hn : 0 < n) (hu : 0 < u)
    (h1 : 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q * a ^ 2 ≤ u ^ 2)
    (h2 : 4 * Real.exp 1 * Cg * q * b ≤ u)
    (h3 : 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q ^ 3 * c ^ 2 ≤ n * u ^ 2)
    (h4 : 4 * Real.exp 1 * Cg * q ^ 2 * d ≤ n * u) :
    Cg * (Real.sqrt q * a + q * b + q ^ (3 / 2 : ℝ) / Real.sqrt n * c + q ^ 2 / n * d) / u ≤
      Real.exp (-1) := by
  set E := Real.exp 1 with hE
  have hE0 : 0 < E := Real.exp_pos 1
  have hinv : Real.exp (-1) = E⁻¹ := Real.exp_neg 1
  set s := Real.sqrt q with hs
  set r := Real.sqrt n with hr
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr0 : 0 < r := Real.sqrt_pos.2 hn
  have hss : s ^ 2 = q := Real.sq_sqrt hq
  have hrr : r ^ 2 = n := Real.sq_sqrt hn.le
  have h32 : q ^ (3 / 2 : ℝ) = q * s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hq (by norm_num), Real.rpow_one,
      hs, Real.sqrt_eq_rpow]
  have t1 : 4 * E * (Cg * (s * a)) ≤ u := by
    have h0 : 0 ≤ 4 * E * (Cg * (s * a)) := by positivity
    refine (pow_le_pow_iff_left₀ h0 hu.le (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    have e1 : (4 * E * (Cg * (s * a))) ^ 2 = 16 * E ^ 2 * Cg ^ 2 * s ^ 2 * a ^ 2 := by ring
    rw [e1, hss]
    exact h1
  have t3 : 4 * E * (Cg * (q * s * c)) ≤ r * u := by
    have h0 : 0 ≤ 4 * E * (Cg * (q * s * c)) := by positivity
    refine (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    have e1 : (4 * E * (Cg * (q * s * c))) ^ 2 = 16 * E ^ 2 * Cg ^ 2 * q ^ 2 * s ^ 2 * c ^ 2 := by
      ring
    have e2 : (r * u) ^ 2 = r ^ 2 * u ^ 2 := by ring
    rw [e1, e2, hss, hrr]
    have : 16 * E ^ 2 * Cg ^ 2 * q ^ 2 * q * c ^ 2 = 16 * E ^ 2 * Cg ^ 2 * q ^ 3 * c ^ 2 := by ring
    rw [this]
    exact h3
  rw [h32, hinv, div_le_iff₀ hu]
  have key : Cg * (s * a + q * b + q * s / r * c + q ^ 2 / n * d) =
      Cg * (s * a) + Cg * q * b + Cg * (q * s * c) / r + Cg * q ^ 2 * d / n := by
    field_simp
  rw [key]
  have h4E : 0 < 4 * E := by positivity
  have k1 : Cg * (s * a) ≤ u / (4 * E) := by
    rw [le_div_iff₀ h4E]; linarith
  have k2 : Cg * q * b ≤ u / (4 * E) := by
    rw [le_div_iff₀ h4E]; linarith
  have k3 : Cg * (q * s * c) / r ≤ u / (4 * E) := by
    rw [div_le_div_iff₀ hr0 h4E]; linarith
  have k4 : Cg * q ^ 2 * d / n ≤ u / (4 * E) := by
    rw [div_le_div_iff₀ hn h4E]; linarith
  have e4 : u / (4 * E) * 4 = E⁻¹ * u := by field_simp
  linarith

/-- **Generic tail bound of `eq:glz`** (A.I6.5 and Markov at order `q`): for a kernel with
`GLZBounds` data `(a, b, c, d)` and the four polynomial conditions of `glz_ratio_le`, the
undecoupled U-statistic exceeds `u` with probability at most `e^{-q}`.  The constant `C_g` is
universal. -/
theorem glz_tail_exp : ∃ Cg : ℝ, 0 < Cg ∧ ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
    (H : Phase → Phase → ℝ) {a b c d : ℝ}, GLZBounds μ H a b c d →
    ∀ N : ℕ, 1 ≤ N → ∀ q : ℝ, 2 ≤ q → ∀ u : ℝ, 0 < u →
    16 * Real.exp 1 ^ 2 * Cg ^ 2 * q * a ^ 2 ≤ u ^ 2 →
    4 * Real.exp 1 * Cg * q * b ≤ u →
    16 * Real.exp 1 ^ 2 * Cg ^ 2 * q ^ 3 * c ^ 2 ≤ N * u ^ 2 →
    4 * Real.exp 1 * Cg * q ^ 2 * d ≤ N * u →
    Measure.pi (fun _ : Fin N => μ)
        {Z | u ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j)|} ≤
      ENNReal.ofReal (Real.exp (-q)) := by
  obtain ⟨Cg, hCg, hglz⟩ := glz_tail
  refine ⟨Cg, hCg, fun μ _ H a b c d hH N hN q hq u hu h1 h2 h3 h4 => ?_⟩
  obtain ⟨hm, hs, hc, ha, hb, hc0, hd, n1, n2, n3, n4⟩ := hH
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hq0 : 0 ≤ q := by linarith
  refine (hglz μ H hm hs hc ha hb hc0 hd n1 n2 n3 n4 N hN q hq u hu).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hr := glz_ratio_le hCg hq0 ha hb hc0 hd hNpos hu h1 h2 h3 h4
  have hq32 : 0 ≤ q ^ (3 / 2 : ℝ) := Real.rpow_nonneg hq0 _
  have h0 : 0 ≤ Cg * (Real.sqrt q * a + q * b + q ^ (3 / 2 : ℝ) / Real.sqrt N * c +
      q ^ 2 / N * d) / u := by positivity
  exact rpow_le_exp_neg h0 hr hq0

/-! ### Scales -/

/-- `a_0 ∈ [42/11, 53/10]` for `β ∈ [1/2, 14/25]` (rev3 L602-606: `y ∈ [0, 2.52]`). -/
theorem aZero_bounds {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    42 / 11 ≤ aZero β ∧ aZero β ≤ 53 / 10 := by
  obtain ⟨h1, h2⟩ := hβ
  unfold aZero aStar yExp
  exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩

/-- Scale identities in `L = N^{1/42}` (rev3 L598-607): `p τ = (L^{κ/4})⁴`, `p/τ = L^{a+γ}`,
`N = L^{42}`, `ε = L^{-42β}`. -/
theorem pairtotal_scales (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    pLong β κ N * tauLong β κ N = (lScale N ^ (κ / 4)) ^ 4 ∧
    pLong β κ N / tauLong β κ N = lScale N ^ (aExp β κ + gammaExp β κ) ∧
    (N : ℝ) = lScale N ^ (42 : ℝ) ∧
    cutoffScale β N = lScale N ^ (-(42 * β)) := by
  have hL : 0 < lScale N := lt_of_lt_of_le one_pos (lScale_one_le hN)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pLong tauLong
    rw [← Real.rpow_add hL, ← Real.rpow_mul_natCast hL.le]
    congr 1
    unfold aExp gammaExp
    push_cast
    ring
  · unfold pLong tauLong
    rw [Real.rpow_neg hL.le, div_inv_eq_mul, ← Real.rpow_add hL]
  · unfold lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  · unfold cutoffScale lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    ring

/-- `K L^x ≤ L^y` eventually, for `x < y`. -/
theorem eventually_mul_lScale_rpow_le (K : ℝ) {x y : ℝ} (hxy : x < y) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * lScale N ^ x ≤ lScale N ^ y := by
  obtain ⟨N₀, h⟩ := eventually_le_lScale_rpow K (sub_pos.2 hxy)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hL : 0 < lScale N := lt_of_lt_of_le one_pos (lScale_one_le hN1)
  have h1 := h N (le_trans (le_max_left _ _) hN)
  calc K * lScale N ^ x ≤ lScale N ^ (y - x) * lScale N ^ x :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL.le _)
    _ = lScale N ^ y := by rw [← Real.rpow_add hL]; ring_nf

/-! ### Sup bound of the primitives -/

/-- `∑_{k ≤ K} r_k⁻¹ ≤ 2/ε` (`r_k = 2^k ε`; copy of `rabs_shell_inv_sum_le`, which is downstream). -/
theorem pairtotal_shell_inv_sum_le (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (shellScaleLong β N k)⁻¹ ≤ 2 * (cutoffScale β N)⁻¹ := by
  have hε := capAux_cutoffScale_pos β hN
  have e : ∀ k, (shellScaleLong β N k)⁻¹ = (cutoffScale β N)⁻¹ * (1 / 2 : ℝ) ^ k := fun k => by
    unfold shellScaleLong
    rw [mul_inv, one_div, inv_pow]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum]
  calc (cutoffScale β N)⁻¹ * ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k
      ≤ (cutoffScale β N)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = _ := by ring

/-- **Sup bound of the primitives** (copy of `rabs_sup_bound`, which is downstream of this module):
`|P^l| + l |B^l| ≤ C L^σ (1/(N ε) + l τ/N)` for `l ∈ {m, τ}`
(rev3 `eq:cap` summed over the shells: `rowg_shell_facts`, `∑_k r_k⁻¹ ≤ 2/ε`, `∑_k r_k ≤ 8τ`). -/
theorem pairtotal_sup_aux : PairDet fun N σ C e t => 0 ≤ C ∧
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ z z' : Phase,
      |e.primP N l t z z'| + l * |e.primB N l t z z'| ≤
        C * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale e.β N)⁻¹ + l * tauLong e.β e.κ N / N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := rowg_shell_facts ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨8 * |C₁|, max N₁ 1, ?_⟩
  intro f φ N Kε ob hS hN t ht
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hC₁, hsh⟩ := h₁ f φ N Kε ob hS hN₁ t ht
  refine ⟨by positivity, fun l hl z z' => ?_⟩
  obtain ⟨hl0, hlτ, hτ1⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  obtain ⟨hP, hB, hks⟩ := hsh l hl z z'
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := capAux_cutoffScale_pos β hN1
  have hLσ := capAux_lScale_rpow_nonneg N σ
  set Λ : ℝ := C₁ * lScale N ^ σ with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg hC₁ hLσ
  have hterm : ∀ k ∈ Finset.range (shellCountLong β κ N + 1),
      |e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| +
          l * |e.ctx.primBQ (e.shellKernelLong N k) N l t z z'| ≤
        Λ * (N : ℝ)⁻¹ * (shellScaleLong β N k)⁻¹ + Λ * l * shellScaleLong β N k / N := by
    intro k hk
    have hk' : k ≤ shellCountLong β κ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := (hks k hk').1
    have hr := shellScaleLong_pos β hN1 k
    refine h.trans (add_le_add ((min_le_right _ _).trans (le_of_eq ?_)) le_rfl)
    rw [hΛ]
    show C₁ * lScale N ^ σ / ((N : ℝ) * shellScaleLong β N k) =
      C₁ * lScale N ^ σ * (N : ℝ)⁻¹ * (shellScaleLong β N k)⁻¹
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hsum1 := pairtotal_shell_inv_sum_le β hN1 (shellCountLong β κ N)
  have hsum2 := shellScaleLong_sum_le hD.β_mem hD.κ_mem hN1
  calc |e.primP N l t z z'| + l * |e.primB N l t z z'|
      ≤ ∑ k ∈ Finset.range (shellCountLong β κ N + 1),
          (|e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| +
            l * |e.ctx.primBQ (e.shellKernelLong N k) N l t z z'|) := by
        rw [hP, hB, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (Finset.abs_sum_le_sum_abs _ _)
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hl0.le)
    _ ≤ ∑ k ∈ Finset.range (shellCountLong β κ N + 1),
          (Λ * (N : ℝ)⁻¹ * (shellScaleLong β N k)⁻¹ + Λ * l * shellScaleLong β N k / N) :=
        Finset.sum_le_sum hterm
    _ = Λ * (N : ℝ)⁻¹ * ∑ k ∈ Finset.range (shellCountLong β κ N + 1), (shellScaleLong β N k)⁻¹ +
          Λ * l * (∑ k ∈ Finset.range (shellCountLong β κ N + 1), shellScaleLong β N k) / N := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ Λ * (N : ℝ)⁻¹ * (2 * (cutoffScale β N)⁻¹) + Λ * l * (8 * tauLong β κ N) / N := by
        gcongr
    _ ≤ 8 * |C₁| * lScale N ^ σ *
          ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + l * tauLong β κ N / N) := by
        rw [abs_of_nonneg hC₁, hΛ]
        have h1 : 0 ≤ C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹) :=
          mul_nonneg (mul_nonneg hC₁ hLσ) (by positivity)
        have h2 : 0 ≤ C₁ * lScale N ^ σ * (l * tauLong β κ N / N) :=
          mul_nonneg (mul_nonneg hC₁ hLσ) (by have := capAux_tauLong_pos β κ hN1; positivity)
        have e1 : C₁ * lScale N ^ σ * (N : ℝ)⁻¹ * (2 * (cutoffScale β N)⁻¹) =
            2 * (C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹)) := by ring
        have e2 : C₁ * lScale N ^ σ * l * (8 * tauLong β κ N) / N =
            8 * (C₁ * lScale N ^ σ * (l * tauLong β κ N / N)) := by ring
        have e3 : 8 * C₁ * lScale N ^ σ *
            ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + l * tauLong β κ N / N) =
            8 * (C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹)) +
              8 * (C₁ * lScale N ^ σ * (l * tauLong β κ N / N)) := by ring
        rw [e1, e2, e3]
        linarith



/-! ### Decomposition of the kernel data of `N P^τ/τ`, `N B^τ` -/

/-- Left multiplication is monotone in `ℝ≥0∞`. -/
theorem pairtotal_ennreal_mul_le_mul_left {a b c : ENNReal} (h : b ≤ c) : a * b ≤ a * c := by
  gcongr

/-- `N ∫ u ≤ B` from `N ‖F‖_{L¹} ≤ B` for integrable `0 ≤ u ≤ |F|`. -/
theorem pairtotal_mul_integral_le {μ : Measure Phase} {u F : Phase → ℝ}
    (hu : Integrable u μ) (hu0 : ∀ x, 0 ≤ u x) (hF : AEStronglyMeasurable F μ)
    (huF : ∀ x, u x ≤ |F x|) {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B)
    (h : ENNReal.ofReal N * eLpNorm F 1 μ ≤ ENNReal.ofReal B) : N * ∫ x, u x ∂μ ≤ B := by
  have h1 : ENNReal.ofReal (∫ x, u x ∂μ) ≤ eLpNorm F 1 μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hu (Filter.Eventually.of_forall hu0),
      eLpNorm_one_eq_lintegral_eNorm hF]
    refine lintegral_mono fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (huF x)
  have h2 : ENNReal.ofReal (N * ∫ x, u x ∂μ) ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_mul hN]
    exact (pairtotal_ennreal_mul_le_mul_left h1).trans h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h2

/-- `N² ∫ u² ≤ B` from `N² ‖F‖²_{L²} ≤ B` for `|u| ≤ |F|`, `u²` integrable. -/
theorem pairtotal_mul_integral_sq_le {μ : Measure Phase} {u F : Phase → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ) (hF : AEStronglyMeasurable F μ)
    (huF : ∀ x, |u x| ≤ |F x|) {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B)
    (h : ENNReal.ofReal N ^ 2 * eLpNorm F 2 μ ^ 2 ≤ ENNReal.ofReal B) :
    N ^ 2 * ∫ x, u x ^ 2 ∂μ ≤ B := by
  have h1 : ENNReal.ofReal (∫ x, u x ^ 2 ∂μ) ≤ eLpNorm F 2 μ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hu (Filter.Eventually.of_forall fun x => sq_nonneg _),
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hF]
    unfold eLpNorm'
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    refine lintegral_mono fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (u x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (huF x) 2
  have h2 : ENNReal.ofReal (N ^ 2 * ∫ x, u x ^ 2 ∂μ) ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hN]
    exact (pairtotal_ennreal_mul_le_mul_left h1).trans h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h2

/-- A row of a kernel is dominated by its row norm. -/
theorem pairtotal_eLpNorm_row_le (q : ENNReal) (μ : Measure Phase) (F : Phase → Phase → ℝ)
    (z : Phase) : eLpNorm (fun z' => F z z') q μ ≤ rowNormQ q μ F :=
  (le_iSup (fun z => eLpNorm (fun z' => F z z') q μ) z).trans (le_max_left _ _)

/-- A column of a kernel is dominated by its row norm. -/
theorem pairtotal_eLpNorm_col_le (q : ENNReal) (μ : Measure Phase) (F : Phase → Phase → ℝ)
    (z' : Phase) : eLpNorm (fun z => F z z') q μ ≤ rowNormQ q μ F :=
  (le_iSup (fun z' => eLpNorm (fun z => F z z') q μ) z').trans (le_max_right _ _)

/-- `K^τ` of the environment is odd (`K_ε` odd). -/
theorem PairEnv.pairtotal_Ktau_neg (e : PairEnv) {ε C₀ : ℝ} (hK : IsCutoffKernel e.ω ε C₀ e.Kε)
    (N : ℕ) (x : Pos) : e.Ktau N (-x) = -e.Ktau N x := by
  unfold PairEnv.Ktau PairEnv.Kcut kernelCut
  rw [norm_neg, hK.odd x, smul_neg]

/-- **Weighted flow integrals of a centred kernel are centred** (port of rev4 `weighted_centred`
for a jointly continuous representative): if `μ_{t+s}` is the push-forward of `μ_t` by the flow
(`AvgCtx.map_pathAt_ref`), `U_{t+s}(a, ·)` is `μ_{t+s}`-centred and bounded for `s ∈ [0, l]`, then
`∫ (∫_0^l w(s) U_{t+s}(z_s, z'_s) ds) dμ_t(z') = 0` (Fubini on `μ_t × [0, l]`, with the time
clamped to `[0, l]` so that the integrand is bounded and continuous). -/
theorem pairtotal_weighted_centred {c : AvgCtx} {T L : ℝ} (h : ShiftHyp c T L)
    (g : ℝ → Phase → ℝ) (g0 : Phase → ℝ) (hg : ∀ τ z, g τ z = g0 (c.φ 0 τ z)) {t l : ℝ}
    (hl : 0 < l) (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1))
    (htl : ∀ s ∈ Set.Icc 0 l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1))
    [IsProbabilityMeasure (vlasovMeasure g t)]
    (U : ℝ → Phase → Phase → ℝ) (hUc : Continuous fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2)
    {M : ℝ} (hUb : ∀ s ∈ Set.Icc 0 l, ∀ a b, |U (t + s) a b| ≤ M)
    (hU0 : ∀ s ∈ Set.Icc 0 l, ∀ a, ∫ b, U (t + s) a b ∂(vlasovMeasure g (t + s)) = 0)
    {w : ℝ → ℝ} (hw : Continuous w) (z : Phase) :
    ∫ z', (∫ s in (0 : ℝ)..l, w s * U (t + s) (c.pathAt t s z) (c.pathAt t s z'))
      ∂(vlasovMeasure g t) = 0 := by
  set μ := vlasovMeasure g t with hμ
  set ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) l) with hν
  have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; simp⟩
  have hcont : Continuous (fun q : ℝ × ℝ × Phase => c.φ q.1 q.2.1 q.2.2) :=
    IsVlasovCharacteristic.continuous h.hω h.sol h.char
  have hcl : Continuous fun p : Phase × ℝ => t + clampT l p.2 :=
    continuous_const.add ((continuous_clampT l).comp continuous_snd)
  have hpath : Continuous (fun p : Phase × ℝ => c.pathAt t (clampT l p.2) p.1) := by
    unfold AvgCtx.pathAt
    exact hcont.comp (hcl.prodMk (continuous_const.prodMk continuous_fst))
  have hpathz : Continuous (fun p : Phase × ℝ => c.pathAt t (clampT l p.2) z) := by
    unfold AvgCtx.pathAt
    exact hcont.comp (hcl.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨F, hF⟩ : ∃ F : Phase → ℝ → ℝ, F = fun z' s => w (clampT l s) *
      U (t + clampT l s) (c.pathAt t (clampT l s) z) (c.pathAt t (clampT l s) z') := ⟨_, rfl⟩
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : Phase × ℝ => w (clampT l p.2) :=
      hw.comp ((continuous_clampT l).comp continuous_snd)
    have h2 : Continuous fun p : Phase × ℝ => U (t + clampT l p.2)
        (c.pathAt t (clampT l p.2) z) (c.pathAt t (clampT l p.2) p.1) :=
      hUc.comp (hcl.prodMk (hpathz.prodMk hpath))
    refine (h1.mul h2).congr fun q => ?_
    subst hF
    rfl
  obtain ⟨Kw, hKw⟩ : ∃ Kw : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) l, ‖w s‖ ≤ Kw :=
    (isCompact_Icc (a := (0 : ℝ)) (b := l)).exists_bound_of_continuousOn hw.continuousOn
  have hbd : ∀ q : Phase × ℝ, ‖Function.uncurry F q‖ ≤ Kw * M := by
    intro q
    have hm := clampT_mem hl.le q.2
    have h1 := hKw _ hm
    have h2 := hUb _ hm (c.pathAt t (clampT l q.2) z) (c.pathAt t (clampT l q.2) q.1)
    rw [Real.norm_eq_abs] at h1
    simp only [Function.uncurry, hF, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hint : Integrable (Function.uncurry F) (μ.prod ν) :=
    Integrable.of_bound hFc.aestronglyMeasurable (Kw * M) (Filter.Eventually.of_forall hbd)
  have heq : ∀ z', (∫ s in (0 : ℝ)..l, w s * U (t + s) (c.pathAt t s z) (c.pathAt t s z')) =
      ∫ s, F z' s ∂ν := by
    intro z'
    rw [intervalIntegral.integral_of_le hl.le, hν]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [hF, clampT_of_mem (⟨hs.1.le, hs.2⟩ : s ∈ Set.Icc 0 l)]
  simp_rw [heq]
  rw [integral_integral_swap hint]
  have hz : ∀ s ∈ Set.Ioc (0 : ℝ) l, ∫ z', F z' s ∂μ = 0 := by
    intro s hs
    have hsI : s ∈ Set.Icc 0 l := ⟨hs.1.le, hs.2⟩
    have hpc : Continuous (c.pathAt t s) := by
      unfold AvgCtx.pathAt
      exact hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hUs : Continuous (U (t + s) (c.pathAt t s z)) :=
      hUc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have e := integral_map (μ := μ) (φ := c.pathAt t s) hpc.aemeasurable
      (f := fun b => U (t + s) (c.pathAt t s z) b) hUs.aestronglyMeasurable
    simp only [hF, clampT_of_mem hsI]
    rw [integral_const_mul, ← e, hμ, AvgCtx.map_pathAt_ref h g g0 hg ht (htl s hsI),
      hU0 s hsI, mul_zero]
  rw [hν, setIntegral_congr_fun measurableSet_Ioc hz, integral_zero]

/-- **Centring of the primitives of an environment** (rev4 `weighted_centred` for `P^l`, `B^l`):
`∫ P^l(z, z') dμ_t(z') = ∫ B^l(z, z') dμ_t(z') = 0`, given a jointly continuous representative
`U` of the kernel `U_{t+s}` on `s ∈ [0, l]`, the transport hypotheses of `AvgCtx.map_pathAt_ref`
and bounds on `ψ_{t+s}`, `K^τ` (`UQ_abs_le`, `UQ_integral_second`). -/
theorem PairEnv.pairtotal_prim_centred (e : PairEnv) {T L : ℝ} (h : ShiftHyp e.sctx T L)
    (g0 : Phase → ℝ) (hg : ∀ τ z, e.g τ z = g0 (e.φ 0 τ z)) (N : ℕ) {t l : ℝ} (hl : 0 < l)
    (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1))
    (htl : ∀ s ∈ Set.Icc 0 l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1))
    (hprob : ∀ s ∈ Set.Icc 0 l, IsProbabilityMeasure (vlasovMeasure e.g (t + s)))
    {Λ B : ℝ} (hψ : ∀ s ∈ Set.Icc 0 l,
      Measurable (e.ψ (t + s)) ∧ ∀ z, ‖e.ψ (t + s) z‖ ≤ Λ)
    (hQm : Measurable (e.Ktau N)) (hQb : ∀ x, ‖e.Ktau N x‖ ≤ B)
    (U : ℝ → Phase → Phase → ℝ) (hUc : Continuous fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2)
    (hU : ∀ s ∈ Set.Icc 0 l, ∀ a b, e.ctx.Ukernel (e.Ktau N) (t + s) a b = U (t + s) a b)
    (z : Phase) :
    ∫ z', e.primP N l t z z' ∂(e.mu t) = 0 ∧ ∫ z', e.primB N l t z z' ∂(e.mu t) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 l := ⟨le_refl _, hl.le⟩
  have : IsProbabilityMeasure (vlasovMeasure e.g t) := by
    have := hprob 0 h0
    rw [add_zero] at this
    exact this
  have hUb : ∀ s ∈ Set.Icc 0 l, ∀ a b, |U (t + s) a b| ≤ 8 * Λ * B := by
    intro s hs a b
    have := hprob s hs
    rw [← hU s hs a b]
    exact UQ_abs_le (vlasovMeasure e.g (t + s)) (hψ s hs).2 hQb a b
  have hU0 : ∀ s ∈ Set.Icc 0 l, ∀ a, ∫ b, U (t + s) a b ∂(vlasovMeasure e.g (t + s)) = 0 := by
    intro s hs a
    have := hprob s hs
    simp_rw [← hU s hs a]
    exact UQ_integral_second _ _ _ (hψ s hs).1 (hψ s hs).2 hQm hQb a
  have hc1 := pairtotal_weighted_centred h.vctx e.g g0 hg hl ht htl U hUc hUb hU0
    (w := fun s => 1 - s / l) (by fun_prop) z
  have hc2 := pairtotal_weighted_centred h.vctx e.g g0 hg hl ht htl U hUc hUb hU0
    (w := fun _ => 1) continuous_const z
  beta_reduce at hc1 hc2
  have hrwP : ∀ z', ∫ s in (0 : ℝ)..l, (1 - s / l) * e.ctx.Ukernel (e.Ktau N) (t + s)
      (e.ctx.pathAt t s z) (e.ctx.pathAt t s z') = ∫ s in (0 : ℝ)..l, (1 - s / l) *
      U (t + s) (e.vctx.pathAt t s z) (e.vctx.pathAt t s z') := by
    intro z'
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl.le] at hs
    rw [hU s hs]
    rfl
  have hrwB : ∀ z', ∫ s in (0 : ℝ)..l, e.ctx.Ukernel (e.Ktau N) (t + s)
      (e.ctx.pathAt t s z) (e.ctx.pathAt t s z') = ∫ s in (0 : ℝ)..l, 1 *
      U (t + s) (e.vctx.pathAt t s z) (e.vctx.pathAt t s z') := by
    intro z'
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl.le] at hs
    rw [hU s hs, one_mul]
    rfl
  constructor
  · show ∫ z', (N : ℝ)⁻¹ * (∫ s in (0 : ℝ)..l, (1 - s / l) * e.ctx.Ukernel (e.Ktau N) (t + s)
      (e.ctx.pathAt t s z) (e.ctx.pathAt t s z')) ∂(vlasovMeasure e.g t) = 0
    rw [integral_const_mul]
    simp_rw [hrwP]
    rw [hc1, mul_zero]
  · show ∫ z', ((N : ℝ) * l)⁻¹ * (∫ s in (0 : ℝ)..l, e.ctx.Ukernel (e.Ktau N) (t + s)
      (e.ctx.pathAt t s z) (e.ctx.pathAt t s z')) ∂(vlasovMeasure e.g t) = 0
    rw [integral_const_mul]
    simp_rw [hrwB]
    rw [hc2, mul_zero]

/-- `K^r = χ(|·|/r) K_ε` is continuous and bounded by `(|C₀|+1)/ε²` (`0 ≤ χ ≤ 1`,
`cap_cutoffKernel_norm_le`, `K_ε` Lipschitz). -/
theorem pairtotal_kernelCut_facts {ω ε C₀ r : ℝ} {χ : ℝ → ℝ} {Kε : Pos → Pos}
    (hχ : IsCutoffProfile χ) (hω : ω ∈ ({1, -1} : Set ℝ)) (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) :
    Continuous (kernelCut χ Kε r) ∧ ∀ x, ‖kernelCut χ Kε r x‖ ≤ (|C₀| + 1) / ε ^ 2 := by
  have hKc : Continuous Kε := by
    have : LipschitzWith (Real.toNNReal (C₀ * (ε ^ 3)⁻¹)) Kε :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
        exact (hK.lipschitz x y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact this.continuous
  refine ⟨?_, fun x => ?_⟩
  · unfold kernelCut
    exact (hχ.contDiff.continuous.comp (continuous_norm.div_const _)).smul hKc
  · have hm := hχ.mem_Icc_fixedCore (‖x‖ / r)
    unfold kernelCut
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm.1]
    have h1 := cap_cutoffKernel_norm_le hω hε hK x
    have h2 : (|C₀| + 1) / max ‖x‖ ε ^ 2 ≤ (|C₀| + 1) / ε ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hε.le (le_max_right _ _) 2)
    calc χ (‖x‖ / r) * ‖Kε x‖ ≤ 1 * ‖Kε x‖ := mul_le_mul_of_nonneg_right hm.2 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1.trans h2

/-- Continuity of the observable `ψ_σ` from the joint differentiability of `(σ, z) ↦ ψ_σ(z)`. -/
theorem pairtotal_score_continuous {ψ : ℝ → Phase → Pos} {σ : ℝ}
    (h : ∀ z, DifferentiableAt ℝ (fun q : ℝ × Phase => ψ q.1 q.2) (σ, z)) :
    Continuous (ψ σ) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact ContinuousAt.comp (g := fun q : ℝ × Phase => ψ q.1 q.2)
    (f := fun z : Phase => (σ, z)) (h z).continuousAt
    (continuous_const.prodMk continuous_id).continuousAt

/-- **Centring of `P^τ`, `B^τ`** (`PairEnv.pairtotal_prim_centred` at `l = τ < 1`).  Informal proof
(rev3 L1119-1120, "both remain centred by transport"; rev4 `weighted_centred`): for fixed `z`,
`∫ P^τ(z, z') dμ_t(z') = N⁻¹ ∫_0^τ (1 - s/τ) ∫ U_{t+s}(z_s, z'_s) dμ_t(z') ds` (Fubini on
`[0, τ] × Phase`: the integrand is jointly continuous by `measAux_Ukernel_rep` and bounded by
`8 Λ B`, `UQ_abs_le`); the path map pushes `μ_t` to `μ_{t+s}` (`AvgCtx.map_pathAt_ref`), so the
inner integral is `∫ U_{t+s}(z_s, w) dμ_{t+s}(w) = 0` (`UQ_integral_second`, `ψ_{t+s}` bounded by
`C_σ N^σ`, `K^τ` bounded); the same for `B^τ` with weight `1`. -/
theorem pairtotal_PB_centred : PairDet fun N _ _ e t =>
    (∀ z, ∫ z', e.primP N (tauLong e.β e.κ N) t z z' ∂(e.mu t) = 0) ∧
    (∀ z, ∫ z', e.primB N (tauLong e.β e.κ N) t z z' ∂(e.mu t) = 0) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  refine ⟨0, N₄, fun f φ N Kε ob hS hN t ht => ?_⟩
  obtain ⟨hsh, -, -, -, -, hprob, hsc, hdiff, -⟩ := henv f φ N Kε ob hS
  have hN1 : 1 ≤ N := le_trans (by norm_num) hS.two_le
  have hτ := capAux_tauLong_pos β κ hN1
  have hτ1 : tauLong β κ N < 1 := lt_of_le_of_lt (hN₄ N hN) (by norm_num)
  have hε := capAux_cutoffScale_pos β hN1
  obtain ⟨U, hUc, hU⟩ := PairEnv.measAux_Ukernel_rep hD hS _ rfl hτ.le hτ1
  have hts : ∀ s ∈ Set.Icc 0 (tauLong β κ N), t + s ∈ Set.Icc (0 : ℝ) (T + tauLong β κ N) :=
    fun s hs => ⟨add_nonneg ht.1 hs.1, add_le_add ht.2 hs.2⟩
  have htl : ∀ s ∈ Set.Icc 0 (tauLong β κ N), t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun s hs => ⟨le_trans (by norm_num) (hts s hs).1,
      (hts s hs).2.trans (add_le_add (le_refl T) hτ1.le)⟩
  have htO : ∀ s ∈ Set.Icc 0 (tauLong β κ N), t + s ∈ Set.Ioo (-1 : ℝ) (T + 1) :=
    fun s hs => ⟨lt_of_lt_of_le (by norm_num) (hts s hs).1,
      lt_of_le_of_lt (hts s hs).2 (add_lt_add_of_le_of_lt (le_refl T) hτ1)⟩
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := by
    have := htl 0 ⟨le_refl _, hτ.le⟩
    rwa [add_zero] at this
  obtain ⟨hQc, hQb⟩ := pairtotal_kernelCut_facts (r := tauLong β κ N) hD.profile hD.ω_mem hε
    hS.kernel
  have H := fun z => PairEnv.pairtotal_prim_centred
    (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv) hsh
    (initialReference ϕ Cg W fin N) (fun _ _ => rfl) N hτ htI htl
    (fun s hs => hprob _ (htl s hs)) (Λ := Cs 1 * (N : ℝ) ^ (1 : ℝ))
    (fun s hs => ⟨(pairtotal_score_continuous (hdiff _ (htO s hs))).measurable,
      fun z => le_trans (le_add_of_nonneg_right (norm_nonneg _))
        (hsc 1 one_pos _ (htl s hs) z)⟩)
    hQc.measurable hQb U hUc (fun s hs a b => hU (t + s) (hts s hs) a b) z
  exact ⟨fun z => (H z).1, fun z => (H z).2⟩

/-- **Structure of `P^τ`, `B^τ`** (rev4 `primPB_struct`): jointly measurable
(`measAux_continuous_primPB_clamp`, `τ < 1`), symmetric (`K^τ` odd, `UQ_symm`) and centred
(`pairtotal_PB_centred`). -/
theorem pairtotal_PB_struct : PairDet fun N _ _ e t =>
    (Measurable (Function.uncurry (e.primP N (tauLong e.β e.κ N) t)) ∧
      (∀ z z', e.primP N (tauLong e.β e.κ N) t z z' = e.primP N (tauLong e.β e.κ N) t z' z) ∧
      (∀ z, ∫ z', e.primP N (tauLong e.β e.κ N) t z z' ∂(e.mu t) = 0)) ∧
    (Measurable (Function.uncurry (e.primB N (tauLong e.β e.κ N) t)) ∧
      (∀ z z', e.primB N (tauLong e.β e.κ N) t z z' = e.primB N (tauLong e.β e.κ N) t z' z) ∧
      (∀ z, ∫ z', e.primB N (tauLong e.β e.κ N) t z z' ∂(e.mu t) = 0)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_, N₁, h₁⟩ := pairtotal_PB_centred ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨N₄, hN₄⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  refine ⟨0, max N₁ N₄, ?_⟩
  intro f φ N Kε ob hS hN t ht
  obtain ⟨hcP, hcB⟩ := h₁ f φ N Kε ob hS ((le_max_left _ _).trans hN) t ht
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hτ0 : 0 ≤ tauLong β κ N := (capAux_tauLong_pos β κ hN1).le
  have hτ1 : tauLong β κ N < 1 := by linarith [hN₄ N ((le_max_right _ _).trans hN)]
  obtain ⟨hPc, hBc⟩ := e.measAux_continuous_primPB_clamp hD hS he hτ0 hτ1
  have hcl : clampT T t = t := clampT_of_mem ht
  have hpair : Continuous fun p : Phase × Phase => ((t, p) : ℝ × Phase × Phase) :=
    continuous_const.prodMk continuous_id
  have hPm : Continuous fun p : Phase × Phase => e.primP N (tauLong β κ N) t p.1 p.2 := by
    have h := hPc.comp hpair
    simp only [Function.comp_def, hcl] at h
    exact h
  have hBm : Continuous fun p : Phase × Phase => e.primB N (tauLong β κ N) t p.1 p.2 := by
    have h := hBc.comp hpair
    simp only [Function.comp_def, hcl] at h
    exact h
  have hodd : ∀ x, e.Ktau N (-x) = -e.Ktau N x := e.pairtotal_Ktau_neg hS.kernel N
  refine ⟨⟨hPm.measurable, fun z z' => ?_, hcP⟩, ⟨hBm.measurable, fun z z' => ?_, hcB⟩⟩
  · unfold PairEnv.primP AvgCtx.primPQ
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [AvgCtx.Ukernel]
    rw [UQ_symm _ _ _ hodd]
  · unfold PairEnv.primB AvgCtx.primBQ
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [AvgCtx.Ukernel]
    rw [UQ_symm _ _ _ hodd]

/-- **Suprema of `P^τ`, `B^τ`** (rev3 L1155: `N (|P^τ| + τ |B^τ|) ≼ 1/ε`): `pairtotal_sup_aux` at
`l = τ` and `τ² ε ≤ 1`. -/
theorem pairtotal_PB_sup : PairDet fun N σ C e t => 0 ≤ C ∧ ∀ z z' : Phase,
    (N : ℝ) * (|e.primP N (tauLong e.β e.κ N) t z z'| +
      tauLong e.β e.κ N * |e.primB N (tauLong e.β e.κ N) t z z'|) ≤
      C * lScale N ^ σ / cutoffScale e.β N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := pairtotal_sup_aux ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨2 * C₁, max N₁ 1, ?_⟩
  intro f φ N Kε ob hS hN t ht
  obtain ⟨hC₁, h⟩ := h₁ f φ N Kε ob hS ((le_max_left _ _).trans hN) t ht
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  refine ⟨by positivity, fun z z' => ?_⟩
  have hb := h (tauLong β κ N) (Or.inr rfl) z z'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := capAux_cutoffScale_pos β hN1
  have hε1 : cutoffScale β N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith [hD.β_mem.1])
  have hτ := capAux_tauLong_pos β κ hN1
  have hτ1 := capAux_tauLong_le_one hD.β_mem.1 hD.κ_mem.1 hN1
  have hL := capAux_lScale_rpow_nonneg N σ
  have key : tauLong β κ N * tauLong β κ N ≤ (cutoffScale β N)⁻¹ := by
    have : tauLong β κ N * tauLong β κ N ≤ 1 := by nlinarith
    exact this.trans ((one_le_inv₀ hε).2 hε1)
  have hX : 0 ≤ C₁ * lScale N ^ σ := mul_nonneg hC₁ hL
  calc (N : ℝ) * (|_| + tauLong β κ N * |_|) ≤
      N * (C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ +
        tauLong β κ N * tauLong β κ N / N)) := mul_le_mul_of_nonneg_left hb hNpos.le
    _ = C₁ * lScale N ^ σ * ((cutoffScale β N)⁻¹ + tauLong β κ N * tauLong β κ N) := by
        field_simp
    _ ≤ C₁ * lScale N ^ σ * ((cutoffScale β N)⁻¹ + (cutoffScale β N)⁻¹) := by gcongr
    _ = 2 * C₁ * lScale N ^ σ / cutoffScale β N := by rw [div_eq_mul_inv]; ring

/-- **Row norms of `P^τ`, `B^τ` as integrals** (rev3 `eq:rowg` at `l = τ`, `rowg_bound`):
`N ∫ |P^τ| ≼ τ²`, `N ∫ τ |B^τ| ≼ τ²` in both orientations and `N² ∫ (P^τ)² ≼ τ`,
`N² ∫ (τ B^τ)² ≼ τ` (rows are integrable: bounded by `pairtotal_PB_sup`, measurable by
`pairtotal_PB_struct`). -/
theorem pairtotal_PB_rows : PairDet fun N σ C e t => 0 ≤ C ∧
    (∀ z, (N : ℝ) * ∫ z', |e.primP N (tauLong e.β e.κ N) t z z'| ∂(e.mu t) ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * tauLong e.β e.κ N)) ∧
    (∀ z', (N : ℝ) * ∫ z, |e.primP N (tauLong e.β e.κ N) t z z'| ∂(e.mu t) ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * tauLong e.β e.κ N)) ∧
    (∀ z, (N : ℝ) * ∫ z', tauLong e.β e.κ N * |e.primB N (tauLong e.β e.κ N) t z z'| ∂(e.mu t) ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * tauLong e.β e.κ N)) ∧
    (∀ z', (N : ℝ) * ∫ z, tauLong e.β e.κ N * |e.primB N (tauLong e.β e.κ N) t z z'| ∂(e.mu t) ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * tauLong e.β e.κ N)) ∧
    (∀ z, (N : ℝ) ^ 2 * ∫ z', e.primP N (tauLong e.β e.κ N) t z z' ^ 2 ∂(e.mu t) ≤
      C * lScale N ^ σ * tauLong e.β e.κ N) ∧
    (∀ z, (N : ℝ) ^ 2 * ∫ z', (tauLong e.β e.κ N * e.primB N (tauLong e.β e.κ N) t z z') ^ 2
      ∂(e.mu t) ≤ C * lScale N ^ σ * tauLong e.β e.κ N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := rowg_bound ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_, N₂, h₂⟩ := pairtotal_PB_struct ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₃, N₃, h₃⟩ := pairtotal_PB_sup ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  refine ⟨|C₁|, max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro f φ N Kε ob hS hN t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN1⟩ := hN
  obtain ⟨-, -, -, -, -, hprobE, -⟩ := henv f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set τ := tauLong β κ N with hτdef
  set μ := e.mu t with hμ
  have : IsProbabilityMeasure μ := hprobE t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hτ : 0 < τ := capAux_tauLong_pos β κ hN1
  have hL := capAux_lScale_rpow_nonneg N σ
  obtain ⟨hR1, -, hR3⟩ := h₁ f φ N Kε ob hS hN₁ t ht τ (Or.inr rfl)
  obtain ⟨⟨hmP, -, -⟩, ⟨hmB, -, -⟩⟩ := h₂ f φ N Kε ob hS hN₂ t ht
  obtain ⟨-, hsup⟩ := h₃ f φ N Kε ob hS hN₃ t ht
  set P := e.primP N τ t with hP
  set B := e.primB N τ t with hB
  set M : ℝ := C₃ * lScale N ^ σ / cutoffScale β N / N with hM
  have hbd : ∀ z z', |P z z'| + τ * |B z z'| ≤ M := fun z z' => by
    rw [hM, le_div_iff₀ hNpos, mul_comm]; exact hsup z z'
  have hbP : ∀ z z', |P z z'| ≤ M := fun z z' => by
    have := hbd z z'; have := mul_nonneg hτ.le (abs_nonneg (B z z')); linarith
  have hbB : ∀ z z', |τ * B z z'| ≤ M := fun z z' => by
    rw [abs_mul, abs_of_pos hτ]
    have := hbd z z'; have := abs_nonneg (P z z'); linarith
  have hint : ∀ (u : Phase → ℝ) (D : ℝ), Measurable u → (∀ x, |u x| ≤ D) → Integrable u μ :=
    fun u D hu hub => Integrable.of_bound hu.aestronglyMeasurable D
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hub x)
  have hB1 : 0 ≤ |C₁| * lScale N ^ σ * (τ * τ) := by positivity
  have hB3 : 0 ≤ |C₁| * lScale N ^ σ * τ := by positivity
  have hc1 : ENNReal.ofReal (C₁ * lScale N ^ σ * (τ * τ)) ≤
      ENNReal.ofReal (|C₁| * lScale N ^ σ * (τ * τ)) :=
    ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _)
  have hc3 : ENNReal.ofReal (C₁ * lScale N ^ σ * τ) ≤ ENNReal.ofReal (|C₁| * lScale N ^ σ * τ) :=
    ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _)
  set F1 : Phase → Phase → ℝ := fun z z' => |P z z'| + τ * |B z z'| + ‖e.gP N τ t z z'‖ with hF1
  set F2 : Phase → Phase → ℝ := fun z z' => |P z z'| + τ * |B z z'| with hF2
  have hF1P : ∀ z z', |P z z'| ≤ F1 z z' := fun z z' => by
    have := mul_nonneg hτ.le (abs_nonneg (B z z')); have := norm_nonneg (e.gP N τ t z z')
    simp only [hF1]; linarith
  have hF1B : ∀ z z', |τ * B z z'| ≤ F1 z z' := fun z z' => by
    have := abs_nonneg (P z z'); have := norm_nonneg (e.gP N τ t z z')
    rw [abs_mul, abs_of_pos hτ]; simp only [hF1]; linarith
  have hF2P : ∀ z z', |P z z'| ≤ F2 z z' := fun z z' => by
    have := mul_nonneg hτ.le (abs_nonneg (B z z')); simp only [hF2]; linarith
  have hF2B : ∀ z z', |τ * B z z'| ≤ F2 z z' := fun z z' => by
    have := abs_nonneg (P z z'); rw [abs_mul, abs_of_pos hτ]; simp only [hF2]; linarith
  have L1 : ∀ (G : Phase → ℝ), Measurable G → (∀ x, |G x| ≤ M) → ∀ H : Phase → ℝ,
      (∀ x, |G x| ≤ H x) →
      ENNReal.ofReal N * eLpNorm H 1 μ ≤ ENNReal.ofReal (C₁ * lScale N ^ σ * (τ * τ)) →
      (N : ℝ) * ∫ x, |G x| ∂μ ≤ |C₁| * lScale N ^ σ * (τ * τ) := by
    intro G hG hGb H hH h
    refine pairtotal_mul_integral_le (hint _ M hG.abs fun x => by rw [abs_abs]; exact hGb x)
      (fun x => abs_nonneg _) hG.aestronglyMeasurable (fun x => le_rfl) hNpos.le hB1 ?_
    refine (pairtotal_ennreal_mul_le_mul_left (eLpNorm_mono_real hG.aestronglyMeasurable fun x => ?_)).trans (h.trans hc1)
    rw [Real.norm_eq_abs]; exact hH x
  have L2 : ∀ (G : Phase → ℝ), Measurable G → (∀ x, |G x| ≤ M) → ∀ H : Phase → ℝ,
      (∀ x, |G x| ≤ H x) →
      ENNReal.ofReal N ^ 2 * eLpNorm H 2 μ ^ 2 ≤ ENNReal.ofReal (C₁ * lScale N ^ σ * τ) →
      (N : ℝ) ^ 2 * ∫ x, G x ^ 2 ∂μ ≤ |C₁| * lScale N ^ σ * τ := by
    intro G hG hGb H hH h
    have hi : Integrable (fun x => G x ^ 2) μ :=
      hint _ (M * M) (hG.pow_const 2) fun x => by
        rw [abs_pow, sq]
        exact mul_le_mul (hGb x) (hGb x) (abs_nonneg _) ((abs_nonneg _).trans (hGb x))
    refine pairtotal_mul_integral_sq_le hi hG.aestronglyMeasurable (fun x => le_rfl) hNpos.le hB3 ?_
    refine (pairtotal_ennreal_mul_le_mul_left
      (pow_le_pow_left₀ (by positivity) (eLpNorm_mono_real hG.aestronglyMeasurable fun x => ?_) 2)).trans (h.trans hc3)
    rw [Real.norm_eq_abs]; exact hH x
  have hrow1 : ∀ z, ENNReal.ofReal N * eLpNorm (fun z' => F1 z z') 1 μ ≤
      ENNReal.ofReal (C₁ * lScale N ^ σ * (τ * τ)) := fun z =>
    (pairtotal_ennreal_mul_le_mul_left (pairtotal_eLpNorm_row_le 1 μ F1 z)).trans hR1
  have hcol1 : ∀ z', ENNReal.ofReal N * eLpNorm (fun z => F1 z z') 1 μ ≤
      ENNReal.ofReal (C₁ * lScale N ^ σ * (τ * τ)) := fun z' =>
    (pairtotal_ennreal_mul_le_mul_left (pairtotal_eLpNorm_col_le 1 μ F1 z')).trans hR1
  have hrow2 : ∀ z, ENNReal.ofReal N ^ 2 * eLpNorm (fun z' => F2 z z') 2 μ ^ 2 ≤
      ENNReal.ofReal (C₁ * lScale N ^ σ * τ) := fun z =>
    (pairtotal_ennreal_mul_le_mul_left
      (pow_le_pow_left₀ (by positivity) (pairtotal_eLpNorm_row_le 2 μ F2 z) 2)).trans hR3
  refine ⟨abs_nonneg _, fun z => ?_, fun z' => ?_, fun z => ?_, fun z' => ?_, fun z => ?_,
    fun z => ?_⟩
  · exact L1 (fun z' => P z z') (meas_row P hmP z) (hbP z) (fun z' => F1 z z') (hF1P z) (hrow1 z)
  · exact L1 (fun z => P z z') (meas_col P hmP z') (fun z => hbP z z') (fun z => F1 z z')
      (fun z => hF1P z z') (hcol1 z')
  · have h := L1 (fun z' => τ * B z z') ((meas_row B hmB z).const_mul τ) (hbB z)
      (fun z' => F1 z z') (hF1B z) (hrow1 z)
    simp only [abs_mul, abs_of_pos hτ] at h
    exact h
  · have h := L1 (fun z => τ * B z z') ((meas_col B hmB z').const_mul τ) (fun z => hbB z z')
      (fun z => F1 z z') (fun z => hF1B z z') (hcol1 z')
    simp only [abs_mul, abs_of_pos hτ] at h
    exact h
  · exact L2 (fun z' => P z z') (meas_row P hmP z) (hbP z) (fun z' => F2 z z') (hF2P z) (hrow2 z)
  · exact L2 (fun z' => τ * B z z') ((meas_row B hmB z).const_mul τ) (hbB z) (fun z' => F2 z z')
      (hF2B z) (hrow2 z)

/-! ### The kernel data (sub-leaves) -/

/-- Kernel data of `eq:glz` for `N P^τ/τ` and `N B^τ` (rev3 L1153-1158): measurable, symmetric,
centred in the second variable for `μ_t = g_t dz`, squared row norms `≼ 1/τ`, operator norms
`≼ τ` (Schur), suprema `≼ 1/(τ ε)`.  `GLZBounds` with `(a, b, c, d) =
(√(C L^σ/τ), C L^σ τ, √(C L^σ/τ), C L^σ/(τ ε))`. -/
def PairTotalDataPBStatement : Prop :=
  PairDet fun N σ C e t =>
    GLZBounds (e.mu t)
        (fun z z' => (N : ℝ) / tauLong e.β e.κ N * e.primP N (tauLong e.β e.κ N) t z z')
        (Real.sqrt (C * lScale N ^ σ / tauLong e.β e.κ N))
        (C * lScale N ^ σ * tauLong e.β e.κ N)
        (Real.sqrt (C * lScale N ^ σ / tauLong e.β e.κ N))
        (C * lScale N ^ σ / (tauLong e.β e.κ N * cutoffScale e.β N)) ∧
      GLZBounds (e.mu t)
        (fun z z' => (N : ℝ) * e.primB N (tauLong e.β e.κ N) t z z')
        (Real.sqrt (C * lScale N ^ σ / tauLong e.β e.κ N))
        (C * lScale N ^ σ * tauLong e.β e.κ N)
        (Real.sqrt (C * lScale N ^ σ / tauLong e.β e.κ N))
        (C * lScale N ^ σ / (tauLong e.β e.κ N * cutoffScale e.β N))

/-- Kernel data of `P^τ`, `B^τ` (proved: `pairtotal_PB_struct`, `pairtotal_PB_sup`,
`pairtotal_PB_rows`, `glz_scaled`). Proof (rev3 L1153-1158, = rev4
`pairs_data_PB`): measurability from continuity of `(z, z') ↦ P^τ, B^τ` (parametric interval
integrals of the continuous `U_{t+s}(z_s, z'_s)`, `φ` continuous); symmetry since `K^τ` is odd
(`hQ_symm`, `UQ_symm`); centring by transport (`g_{t+s} ∘ φ_{t+s,t} = g_t`, `φ` volume
preserving, `UQ_integral_second`).  `N ‖|P^τ| + τ|B^τ|‖²_{row,2} ≼ τ` (`eq:rowg`, `rowg_bound`)
gives the squared row norms `≼ 1/τ` of `N P^τ/τ` and `N B^τ`; `N ‖|P^τ| + τ|B^τ|‖_{row,1} ≼ τ²`
(`eq:rowg`, both orientations) gives by Schur (`glz_norms_of_bounds`) operator norms `≼ τ`;
summing `eq:cap` (`cap_bound_long`) over the `O(log N)` shells gives `N(|P^τ| + τ|B^τ|) ≼ 1/ε`
(as `primPB_sup`), so suprema `≼ 1/(τ ε)`. -/
theorem pairtotal_data_PB : PairTotalDataPBStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_, N₁, h₁⟩ := pairtotal_PB_struct ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₂, N₂, h₂⟩ := pairtotal_PB_sup ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₃, N₃, h₃⟩ := pairtotal_PB_rows ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  refine ⟨max C₂ C₃, max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro f φ N Kε ob hS hN t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN1⟩ := hN
  obtain ⟨-, -, -, -, -, hprobE, -⟩ := henv f φ N Kε ob hS
  have : IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) :=
    hprobE t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨⟨hmP, hsP, hcP⟩, ⟨hmB, hsB, hcB⟩⟩ := h₁ f φ N Kε ob hS hN₁ t ht
  obtain ⟨hC₂, hsup⟩ := h₂ f φ N Kε ob hS hN₂ t ht
  obtain ⟨hC₃, r1, r2, r3, r4, r5, r6⟩ := h₃ f φ N Kε ob hS hN₃ t ht
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set τ := tauLong β κ N with hτdef
  set ε := cutoffScale β N with hεdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hτ : 0 < τ := capAux_tauLong_pos β κ hN1
  have hε : 0 < ε := capAux_cutoffScale_pos β hN1
  have hL := capAux_lScale_rpow_nonneg N σ
  have hX0 : 0 ≤ max C₂ C₃ * lScale N ^ σ := mul_nonneg (le_max_of_le_left hC₂) hL
  have hX3 : C₃ * lScale N ^ σ ≤ max C₂ C₃ * lScale N ^ σ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hL
  have hX2 : C₂ * lScale N ^ σ ≤ max C₂ C₃ * lScale N ^ σ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hL
  set X := max C₂ C₃ * lScale N ^ σ with hX
  have : IsProbabilityMeasure (e.mu t) := this
  set P := e.primP N τ t with hP
  set B := e.primB N τ t with hB
  have hA0 : 0 ≤ X * τ := by positivity
  have hR0 : 0 ≤ X / τ := by positivity
  have hS0 : 0 ≤ X / (τ * ε) := by positivity
  have k1 : ∀ Y : ℝ, (N : ℝ) * Y ≤ C₃ * lScale N ^ σ * (τ * τ) → (N : ℝ) * Y / τ ≤ X * τ :=
    fun Y h => by
      rw [div_le_iff₀ hτ]
      calc (N : ℝ) * Y ≤ C₃ * lScale N ^ σ * (τ * τ) := h
        _ ≤ X * (τ * τ) := mul_le_mul_of_nonneg_right hX3 (by positivity)
        _ = X * τ * τ := by ring
  have k2 : ∀ Y : ℝ, (N : ℝ) ^ 2 * Y ≤ C₃ * lScale N ^ σ * τ → (N : ℝ) ^ 2 * Y / τ ^ 2 ≤ X / τ :=
    fun Y h => by
      rw [div_le_div_iff₀ (by positivity) hτ]
      calc (N : ℝ) ^ 2 * Y * τ ≤ C₃ * lScale N ^ σ * τ * τ := mul_le_mul_of_nonneg_right h hτ.le
        _ ≤ X * τ * τ := by gcongr
        _ = X * τ ^ 2 := by ring
  have k3 : ∀ Y : ℝ, (N : ℝ) * Y ≤ C₂ * lScale N ^ σ / ε → (N : ℝ) * Y / τ ≤ X / (τ * ε) :=
    fun Y h => by
      rw [div_le_div_iff₀ hτ (by positivity)]
      have h' : (N : ℝ) * Y * ε ≤ C₂ * lScale N ^ σ := by rwa [le_div_iff₀ hε] at h
      calc (N : ℝ) * Y * (τ * ε) = (N * Y * ε) * τ := by ring
        _ ≤ C₂ * lScale N ^ σ * τ := mul_le_mul_of_nonneg_right h' hτ.le
        _ ≤ X * τ := mul_le_mul_of_nonneg_right hX2 hτ.le
  refine ⟨glz_scaled _ _ hmP hsP hcP ((N : ℝ) / τ) (by positivity) hA0 hR0 hS0 ?_ ?_ ?_ ?_,
    glz_scaled _ _ hmB hsB hcB (N : ℝ) hNpos.le hA0 hR0 hS0 ?_ ?_ ?_ ?_⟩
  · intro z
    have := k1 _ (r1 z)
    calc (N : ℝ) / τ * ∫ z', |P z z'| ∂(e.mu t) = (N : ℝ) * (∫ z', |P z z'| ∂(e.mu t)) / τ := by
          ring
      _ ≤ X * τ := this
  · intro z'
    have := k1 _ (r2 z')
    calc (N : ℝ) / τ * ∫ z, |P z z'| ∂(e.mu t) = (N : ℝ) * (∫ z, |P z z'| ∂(e.mu t)) / τ := by
          ring
      _ ≤ X * τ := this
  · intro z
    have := k2 _ (r5 z)
    calc ((N : ℝ) / τ) ^ 2 * ∫ z', P z z' ^ 2 ∂(e.mu t) =
        (N : ℝ) ^ 2 * (∫ z', P z z' ^ 2 ∂(e.mu t)) / τ ^ 2 := by ring
      _ ≤ X / τ := this
  · intro z z'
    have h := k3 |P z z'| ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hτ.le (abs_nonneg (B z z')))) hNpos.le).trans (hsup z z'))
    calc (N : ℝ) / τ * |P z z'| = (N : ℝ) * |P z z'| / τ := by ring
      _ ≤ X / (τ * ε) := h
  · intro z
    have h := k1 _ (r3 z)
    rw [integral_const_mul] at h
    calc (N : ℝ) * ∫ z', |B z z'| ∂(e.mu t) = (N : ℝ) * (τ * ∫ z', |B z z'| ∂(e.mu t)) / τ := by
          field_simp
      _ ≤ X * τ := h
  · intro z'
    have h := k1 _ (r4 z')
    rw [integral_const_mul] at h
    calc (N : ℝ) * ∫ z, |B z z'| ∂(e.mu t) = (N : ℝ) * (τ * ∫ z, |B z z'| ∂(e.mu t)) / τ := by
          field_simp
      _ ≤ X * τ := h
  · intro z
    have h := k2 _ (r6 z)
    simp_rw [mul_pow] at h
    rw [integral_const_mul] at h
    calc (N : ℝ) ^ 2 * ∫ z', B z z' ^ 2 ∂(e.mu t) =
        (N : ℝ) ^ 2 * (τ ^ 2 * ∫ z', B z z' ^ 2 ∂(e.mu t)) / τ ^ 2 := by field_simp
      _ ≤ X / τ := h
  · intro z z'
    have h := k3 (τ * |B z z'|) ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (abs_nonneg (P z z'))) hNpos.le).trans (hsup z z'))
    calc (N : ℝ) * |B z z'| = (N : ℝ) * (τ * |B z z'|) / τ := by field_simp
      _ ≤ X / (τ * ε) := h

/-- Kernel data of `eq:glz` for `U^{K_ε - K^τ}` (rev3 L1158-1163): operator norm `≤ C_U`
uniformly (constant chosen before the loss `σ`), squared row norm `≼ 1/τ`, supremum `≼ 1/τ²`. -/
def PairTotalDataUStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ CU : ℝ, 0 < CU ∧ ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
      GLZBounds (e.mu t) (e.UDiff N t)
        (Real.sqrt (C * lScale N ^ σ / tauLong β κ N)) CU
        (Real.sqrt (C * lScale N ^ σ / tauLong β κ N))
        (C * lScale N ^ σ / tauLong β κ N ^ 2)

/-! ### Decomposition of the kernel data of `U^{K_ε - K^τ}` -/

/-- `GLZBounds` from a row `L²` bound, a pointwise bound and an operator-norm bound (structural
properties given). -/
theorem pairtotal_glz_of_bounds (μ : Measure Phase) [IsProbabilityMeasure μ]
    (H : Phase → Phase → ℝ) (hm : Measurable (Function.uncurry H)) (hs : ∀ z z', H z z' = H z' z)
    (hc : ∀ z, ∫ z', H z z' ∂μ = 0) {R S b : ℝ} (hS0 : 0 ≤ S) (hb : 0 ≤ b)
    (hrow : ∀ z, ∫ z', H z z' ^ 2 ∂μ ≤ R) (hsup : ∀ z z', |H z z'| ≤ S)
    (hop : opNormL2 μ H ≤ ENNReal.ofReal b) :
    GLZBounds μ H (Real.sqrt R) b (Real.sqrt R) S := by
  have hrm : ∀ z, Measurable (fun z' => H z z') := fun z =>
    hm.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, hs, hc, Real.sqrt_nonneg _, hb, Real.sqrt_nonneg _, hS0, ?_, hop, ?_, ?_⟩
  · unfold HNorm2
    have hmeas2 : Measurable (fun p : Phase × Phase => H p.1 p.2) := hm
    refine eLpNorm_two_le_of_integral_sq_le hmeas2.aestronglyMeasurable (B := S)
      (fun x => hsup x.1 x.2) ?_
    have hint : Integrable (fun p : Phase × Phase => H p.1 p.2 ^ 2) (μ.prod μ) :=
      Integrable.of_bound (hmeas2.pow_const 2).aestronglyMeasurable (S ^ 2)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hsup x.1 x.2) 2)
    rw [integral_prod _ hint]
    calc ∫ z, ∫ z', H z z' ^ 2 ∂μ ∂μ ≤ ∫ _z, R ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
            integral_nonneg fun _ => sq_nonneg _) (integrable_const R)
            (Filter.Eventually.of_forall hrow)
      _ = R := by simp
  · unfold rowNorm
    exact iSup_le fun z => eLpNorm_two_le_of_integral_sq_le (hrm z).aestronglyMeasurable
      (fun x => hsup z x) (hrow z)
  · unfold supNorm
    refine iSup₂_le fun z z' => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hsup z z')

/-- **The environment of `U^{K_ε - K^τ}`** at `t ∈ [0, T]` (`capEnv_facts`,
`cap_cutoffKernel_norm_le`): `μ_t` is a probability, `ψ_t` is continuous with
`|ψ_t| ≤ |C_σ| L^σ`, and `Q = K_ε - K^τ = (1 - χ(|x|/τ)) K_ε` is continuous, odd and bounded by
`(|C₀| + 1)/τ²` (it vanishes on `B_τ`). -/
theorem pairtotal_U_env {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ Cs : ℝ → ℝ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
      PairSolObs ω T β c C₀ fin f φ N Kε ob → ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ∧
        Continuous
          (PairEnv.ψ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t) ∧
        (∀ σ : ℝ, 0 < σ → ∀ z,
          ‖PairEnv.ψ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t z‖ ≤
          |Cs (σ / 42)| * lScale N ^ σ) ∧
        Continuous (fun x => Kε x - kernelCut χ Kε (tauLong β κ N) x) ∧
        (∀ x, Kε (-x) - kernelCut χ Kε (tauLong β κ N) (-x) =
          -(Kε x - kernelCut χ Kε (tauLong β κ N) x)) ∧
        (∀ x, ‖Kε x - kernelCut χ Kε (tauLong β κ N) x‖ ≤ (|C₀| + 1) / tauLong β κ N ^ 2) := by
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  refine ⟨Cs, fun f φ N Kε ob hS t ht => ?_⟩
  obtain ⟨-, -, -, -, -, hprobE, hsc, hdiff, -⟩ := henv f φ N Kε ob hS
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htO : t ∈ Set.Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hτ := capAux_tauLong_pos β κ hN1
  have hε := capAux_cutoffScale_pos β hN1
  have hKc : Continuous Kε := by
    have : LipschitzWith (Real.toNNReal (C₀ * (cutoffScale β N ^ 3)⁻¹)) Kε :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
        exact (hS.kernel.lipschitz x y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact this.continuous
  have hcut : Continuous (kernelCut χ Kε (tauLong β κ N)) := by
    unfold kernelCut
    exact (hD.profile.contDiff.continuous.comp (continuous_norm.div_const _)).smul hKc
  refine ⟨hprobE t htI, ?_, fun σ hσ z =>
    (capAux_score_bounds (hsc (σ / 42) (by positivity) t htI) z).1, hKc.sub hcut,
    fun x => ?_, fun x => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    exact ContinuousAt.comp
      (g := fun q : ℝ × Phase => PairEnv.ψ
        ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ q.1 q.2)
      (f := fun z : Phase => (t, z)) (hdiff t htO z).continuousAt
      (continuous_const.prodMk continuous_id).continuousAt
  · unfold kernelCut
    rw [norm_neg, hS.kernel.odd x, smul_neg]
    abel
  · unfold kernelCut
    have hm := hD.profile.mem_Icc_fixedCore (‖x‖ / tauLong β κ N)
    by_cases hx : ‖x‖ ≤ tauLong β κ N
    · rw [hD.profile.eq_one _ ((div_le_one hτ).2 hx), one_smul, sub_self, norm_zero]
      positivity
    · have hx' : tauLong β κ N < ‖x‖ := lt_of_not_ge hx
      have e1 : Kε x - χ (‖x‖ / tauLong β κ N) • Kε x =
          (1 - χ (‖x‖ / tauLong β κ N)) • Kε x := by
        rw [sub_smul, one_smul]
      rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hm.2])]
      have hK := cap_cutoffKernel_norm_le hD.ω_mem hε hS.kernel x
      have hmax : tauLong β κ N ^ 2 ≤ max ‖x‖ (cutoffScale β N) ^ 2 :=
        pow_le_pow_left₀ hτ.le (hx'.le.trans (le_max_left _ _)) 2
      have h2 : (|C₀| + 1) / max ‖x‖ (cutoffScale β N) ^ 2 ≤ (|C₀| + 1) / tauLong β κ N ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hmax
      calc (1 - χ (‖x‖ / tauLong β κ N)) * ‖Kε x‖ ≤ 1 * ‖Kε x‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hm.1]) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hK.trans h2

/-- Spatial-density comparison (rev4 `integral_fst_le_of_vpBounds`, for `g_τ ≤ K ⟨v⟩^{-n}`): for
`G ≥ 0` integrable on `ℝ³`, `∫ G(x) dμ_τ(x, v) ≤ |K| (∫ ⟨v⟩^{-n} dv) ∫ G` (Tonelli). -/
theorem pairtotal_integral_fst_le {g : ℝ → Phase → ℝ} {τ n K : ℝ} (hn : 3 < n)
    (hgc : Continuous (g τ)) (hg0 : ∀ z, 0 ≤ g τ z) (hgb : ∀ z, g τ z ≤ K * angleBr z.2 ^ (-n))
    {G : Pos → ℝ} (hG0 : ∀ y, 0 ≤ G y) (hG : Integrable G volume) :
    ∫ w, G w.1 ∂(vlasovMeasure g τ) ≤ |K| * (∫ v : Pos, angleBr v ^ (-n)) * ∫ y, G y := by
  have hE : Integrable (fun v : Pos => |K| * angleBr v ^ (-n)) volume :=
    (vpLong_integrable_angleBr_rpow_neg hn).const_mul _
  have hGi : Integrable (fun w : Phase => G w.1 * (|K| * angleBr w.2 ^ (-n))) volume :=
    Integrable.mul_prod (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos)) hG hE
  rw [integral_vlasovMeasure hgc hg0]
  have hle : ∫ w : Phase, g τ w * G w.1 ≤ ∫ w : Phase, G w.1 * (|K| * angleBr w.2 ^ (-n)) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
      mul_nonneg (hg0 w) (hG0 _)) hGi (Filter.Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [mul_comm (g τ w)]
    exact mul_le_mul_of_nonneg_left ((hgb w).trans (mul_le_mul_of_nonneg_right (le_abs_self K)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))) (hG0 _)
  refine hle.trans (le_of_eq ?_)
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos)) G
      (fun v : Pos => |K| * angleBr v ^ (-n)), integral_const_mul]
  ring

/-- Moments of a kernel vanishing on `B_τ` and bounded by `D |x|⁻²` against `μ_τ = g_τ dz`,
`g_τ ≤ K ⟨v⟩^{-n}` (rev4 `kernel_moment_le`). -/
theorem pairtotal_kernel_moment {n : ℝ} (hn : 3 < n) {K : ℝ} :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (g : ℝ → Phase → ℝ) (σ : ℝ), Continuous (g σ) → (∀ z, 0 ≤ g σ z) →
      (∀ z, g σ z ≤ K * angleBr z.2 ^ (-n)) → IsProbabilityMeasure (vlasovMeasure g σ) →
      ∀ (Q : Pos → Pos) (τ D : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ D → Measurable Q →
      (∀ x, ‖x‖ ≤ τ → Q x = 0) → (∀ x, τ < ‖x‖ → ‖Q x‖ ≤ D * (‖x‖ ^ 2)⁻¹) → ∀ (p : ℕ) (a : Pos),
      ∫ w, ‖Q (a - w.1)‖ ^ p ∂(vlasovMeasure g σ) ≤
        D ^ p * (K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ p) + 1) := by
  refine ⟨|K| * ∫ v : Pos, angleBr v ^ (-n), mul_nonneg (abs_nonneg _)
    (integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
  intro g σ hgc hg0 hgb hprob Q τ D hτ hτ1 hD hQm hQ0 hQ1 p a
  have := hprob
  set F : ℝ → ℝ := fun r => ((r ^ 2)⁻¹) ^ p with hF
  have hFm : Measurable F := by
    simp only [hF]; fun_prop
  set G : Pos → ℝ := fun y => (Set.Ioc τ 1).indicator F ‖y‖ with hG
  have hG0 : ∀ y, 0 ≤ G y :=
    fun y => Set.indicator_nonneg (fun r _ => by simp only [hF]; positivity) _
  have hGm : Measurable G := (hFm.indicator measurableSet_Ioc).comp measurable_norm
  have hGb : ∀ y, G y ≤ ((τ ^ 2)⁻¹) ^ p := by
    intro y
    by_cases hy : ‖y‖ ∈ Set.Ioc τ 1
    · simp only [hG, Set.indicator_of_mem hy, hF]
      exact pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ hτ.le hy.1.le 2)) p
    · have : G y = 0 := by simp [hG, hy]
      rw [this]; positivity
  have hGi : Integrable G volume := by
    have hb : ∀ y, ‖G y‖ ≤ (Metric.closedBall (0 : Pos) 1).indicator
        (fun _ => ((τ ^ 2)⁻¹) ^ p) y := by
      intro y
      by_cases hy : ‖y‖ ∈ Set.Ioc τ 1
      · have hy1 : y ∈ Metric.closedBall (0 : Pos) 1 := by
          simpa using hy.2
        rw [Set.indicator_of_mem hy1, Real.norm_eq_abs, abs_of_nonneg (hG0 y)]
        exact hGb y
      · have : G y = 0 := by simp [hG, hy]
        rw [this, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
    refine Integrable.mono' ?_ hGm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
    exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  have hshift : Integrable (fun y => G (a - y)) volume := hGi.comp_sub_left a
  have key := pairtotal_integral_fst_le hn hgc hg0 hgb (G := fun y => G (a - y))
    (fun y => hG0 _) hshift
  rw [integral_sub_left_eq_self G volume a] at key
  have hint : ∫ y, G y = 4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * F r :=
    integral_annulus_norm hτ F
  have hpt : ∀ w : Phase, ‖Q (a - w.1)‖ ^ p ≤ D ^ p * (G (a - w.1) + 1) := by
    intro w
    set y := a - w.1
    have hDp : 0 ≤ D ^ p := pow_nonneg hD p
    by_cases hy1 : ‖y‖ ≤ τ
    · rw [hQ0 y hy1, norm_zero]
      have : 0 ≤ G y := hG0 y
      by_cases hp0 : p = 0
      · subst hp0; simp only [pow_zero, one_mul]; linarith
      · rw [zero_pow hp0]; positivity
    · have hyτ : τ < ‖y‖ := lt_of_not_ge hy1
      have hQb : ‖Q y‖ ^ p ≤ D ^ p * ((‖y‖ ^ 2)⁻¹) ^ p := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hQ1 y hyτ) p
      refine hQb.trans (mul_le_mul_of_nonneg_left ?_ hDp)
      by_cases hy2 : ‖y‖ ≤ 1
      · have : G y = ((‖y‖ ^ 2)⁻¹) ^ p := by
          simp [hG, hF, Set.indicator_of_mem (show ‖y‖ ∈ Set.Ioc τ 1 from ⟨hyτ, hy2⟩)]
        rw [this]; linarith
      · have h1 : 1 < ‖y‖ := lt_of_not_ge hy2
        have : ((‖y‖ ^ 2)⁻¹) ^ p ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          rw [inv_le_one₀ (by positivity)]; nlinarith
        have := hG0 y
        linarith
  have hGi2 : Integrable (fun w : Phase => G (a - w.1)) (vlasovMeasure g σ) := by
    refine Integrable.of_bound (C := ((τ ^ 2)⁻¹) ^ p) ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact (hGm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]; exact hGb _
  have hrhs : Integrable (fun w : Phase => D ^ p * (G (a - w.1) + 1)) (vlasovMeasure g σ) :=
    (hGi2.add (integrable_const _)).const_mul _
  calc ∫ w, ‖Q (a - w.1)‖ ^ p ∂(vlasovMeasure g σ)
      ≤ ∫ w, D ^ p * (G (a - w.1) + 1) ∂(vlasovMeasure g σ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => by positivity) hrhs
          (Filter.Eventually.of_forall hpt)
    _ = D ^ p * (∫ w, G (a - w.1) ∂(vlasovMeasure g σ) + 1) := by
        rw [integral_const_mul, integral_add hGi2 (integrable_const _)]
        simp
    _ ≤ _ := by
        rw [hint] at key
        gcongr

/-- `L¹` and `L²` rows of a kernel vanishing on `B_τ`, bounded by `D |x|⁻²`, against `μ_τ`
(rev4 `kernel_rows_le`). -/
theorem pairtotal_kernel_rows {n : ℝ} (hn : 3 < n) {K : ℝ} :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (g : ℝ → Phase → ℝ) (σ : ℝ), Continuous (g σ) → (∀ z, 0 ≤ g σ z) →
      (∀ z, g σ z ≤ K * angleBr z.2 ^ (-n)) → IsProbabilityMeasure (vlasovMeasure g σ) →
      ∀ (Q : Pos → Pos) (τ D : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ D → Measurable Q →
      (∀ x, ‖x‖ ≤ τ → Q x = 0) → (∀ x, τ < ‖x‖ → ‖Q x‖ ≤ D * (‖x‖ ^ 2)⁻¹) → ∀ (a : Pos),
      ∫ w, ‖Q (a - w.1)‖ ∂(vlasovMeasure g σ) ≤ D * K₁ ∧
      ∫ w, ‖Q (a - w.1)‖ ^ 2 ∂(vlasovMeasure g σ) ≤ D ^ 2 * K₁ / τ := by
  obtain ⟨K₀, hK₀, hK⟩ := pairtotal_kernel_moment hn (K := K)
  refine ⟨K₀ * (4 * Real.pi) + 1, by positivity, ?_⟩
  intro g σ hgc hg0 hgb hprob Q τ D hτ hτ1 hD hQm hQ0 hQ1 a
  have h1 := hK g σ hgc hg0 hgb hprob Q τ D hτ hτ1 hD hQm hQ0 hQ1 1 a
  have h2 := hK g σ hgc hg0 hgb hprob Q τ D hτ hτ1 hD hQm hQ0 hQ1 2 a
  have e1 := annulus_p1 hτ hτ1
  have e2 := annulus_p2 hτ hτ1
  have hp := Real.pi_pos
  have hk : 0 ≤ K₀ * (4 * Real.pi) := by positivity
  refine ⟨?_, ?_⟩
  · have h1' : ∫ w, ‖Q (a - w.1)‖ ∂(vlasovMeasure g σ) =
        ∫ w, ‖Q (a - w.1)‖ ^ 1 ∂(vlasovMeasure g σ) := by simp only [pow_one]
    rw [h1']
    refine h1.trans ?_
    rw [pow_one]
    refine mul_le_mul_of_nonneg_left ?_ hD
    have : K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 1) ≤
        K₀ * (4 * Real.pi) := by
      have e : K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 1) =
          (K₀ * (4 * Real.pi)) * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 1 := by ring
      rw [e]; nlinarith
    linarith
  · refine h2.trans ?_
    have : K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2) ≤
        K₀ * (4 * Real.pi) / τ := by
      have e : K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2) =
          (K₀ * (4 * Real.pi)) * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2 := by ring
      rw [e]
      calc (K₀ * (4 * Real.pi)) * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2
          ≤ (K₀ * (4 * Real.pi)) * (1 / τ) := mul_le_mul_of_nonneg_left e2 hk
        _ = _ := by ring
    have h3 : (1 : ℝ) ≤ 1 / τ := by rw [le_div_iff₀ hτ]; linarith
    have h4 : K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2) + 1 ≤
        (K₀ * (4 * Real.pi) + 1) / τ := by
      rw [add_div]; linarith
    calc D ^ 2 * (K₀ * (4 * Real.pi * ∫ r in Set.Ioc τ 1, r ^ 2 * ((r ^ 2)⁻¹) ^ 2) + 1) ≤
        D ^ 2 * ((K₀ * (4 * Real.pi) + 1) / τ) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring

/-- Row `L²` bound of `U^Q` from the row moments of `Q` (rev4 `UQ_bounds`, third clause): for `Q`
odd, `|ψ| ≤ Λ`, `∫ |Q(a - x')| dμ ≤ M₁`, `∫ |Q(a - x')|² dμ ≤ M₂`:
`∫ U^Q(z, ·)² dμ ≤ 8 Λ² M₂ + 72 Λ² M₁²`. -/
theorem pairtotal_UQ_row_sq (μ : Measure Phase) [IsProbabilityMeasure μ] {ψ : Phase → Pos}
    (_hψm : Measurable ψ) {Λ : ℝ} (hψ : ∀ z, ‖ψ z‖ ≤ Λ) {Q : Pos → Pos} (hQm : Measurable Q)
    {B : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ B) (hQo : ∀ x, Q (-x) = -Q x) {M₁ M₂ : ℝ}
    (hM1 : ∀ a : Pos, ∫ w, ‖Q (a - w.1)‖ ∂μ ≤ M₁) (hM2 : ∀ a : Pos, ∫ w, ‖Q (a - w.1)‖ ^ 2 ∂μ ≤ M₂)
    (z : Phase) :
    ∫ z', UQ μ ψ Q z z' ^ 2 ∂μ ≤ 8 * Λ ^ 2 * M₂ + 72 * Λ ^ 2 * M₁ ^ 2 := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hψ 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hQb 0)
  have hQint : ∀ (a : Pos) (p : ℕ), Integrable (fun w : Phase => ‖Q (a - w.1)‖ ^ p) μ := by
    intro a p
    refine Integrable.of_bound (C := B ^ p) ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact ((hQm.comp (measurable_const.sub measurable_fst)).norm.pow_const p).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hQb _) p
  have hM10 : 0 ≤ M₁ := (integral_nonneg fun w => norm_nonneg _).trans (hM1 0)
  have hh : ∀ z w, |hQ ψ Q z w| ≤ 2 * Λ * ‖Q (z.1 - w.1)‖ := by
    intro z w
    unfold hQ
    refine (abs_real_inner_le_norm _ _).trans ?_
    have : ‖ψ z - ψ w‖ ≤ 2 * Λ := by
      have := norm_sub_le (ψ z) (ψ w); have := hψ z; have := hψ w; linarith
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hP2 : ∀ z, |projSecond μ (hQ ψ Q) z| ≤ 2 * Λ * M₁ := by
    intro z
    unfold projSecond
    have := norm_integral_le_of_norm_le (μ := μ) (f := fun w => hQ ψ Q z w)
      (g := fun w => 2 * Λ * ‖Q (z.1 - w.1)‖)
      (((hQint z.1 1).const_mul (2 * Λ)).congr (Filter.Eventually.of_forall fun w => by simp))
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hh z w)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM1 z.1) (by positivity)
  have hQabs : ∀ a w : Phase, ‖Q (w.1 - a.1)‖ = ‖Q (a.1 - w.1)‖ := by
    intro a w
    rw [show w.1 - a.1 = -(a.1 - w.1) by abel, hQo, norm_neg]
  have hP1 : ∀ z', |projFirst μ (hQ ψ Q) z'| ≤ 2 * Λ * M₁ := by
    intro z'
    unfold projFirst
    have := norm_integral_le_of_norm_le (μ := μ) (f := fun w => hQ ψ Q w z')
      (g := fun w => 2 * Λ * ‖Q (z'.1 - w.1)‖)
      (((hQint z'.1 1).const_mul (2 * Λ)).congr (Filter.Eventually.of_forall fun w => by simp))
      (Filter.Eventually.of_forall fun w => by
        have := hh w z'
        rw [hQabs z' w] at this
        simpa [Real.norm_eq_abs] using this)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM1 z'.1) (by positivity)
  have hC : |∫ w, projSecond μ (hQ ψ Q) w ∂μ| ≤ 2 * Λ * M₁ := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => projSecond μ (hQ ψ Q) w)
      (C := 2 * Λ * M₁)
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hP2 w)
    simpa [Real.norm_eq_abs] using this
  have hpt : ∀ z z', |UQ μ ψ Q z z'| ≤ 2 * Λ * ‖Q (z.1 - z'.1)‖ + 6 * Λ * M₁ := by
    intro z z'
    unfold UQ
    have h1 := hh z z'
    have h2 := hP1 z'
    have h3 := hP2 z
    have h4 := hC
    rw [abs_le] at *
    constructor <;> nlinarith [norm_nonneg (Q (z.1 - z'.1))]
  have hQ2 : Integrable (fun w : Phase => ‖Q (z.1 - w.1)‖ ^ 2) μ := hQint z.1 2
  have hA : Integrable (fun w : Phase => 8 * Λ ^ 2 * ‖Q (z.1 - w.1)‖ ^ 2 +
      72 * Λ ^ 2 * M₁ ^ 2) μ := (hQ2.const_mul (8 * Λ ^ 2)).add (integrable_const _)
  have hpt2 : ∀ w : Phase, UQ μ ψ Q z w ^ 2 ≤
      8 * Λ ^ 2 * ‖Q (z.1 - w.1)‖ ^ 2 + 72 * Λ ^ 2 * M₁ ^ 2 := by
    intro w
    have := hpt z w
    have h0 := abs_nonneg (UQ μ ψ Q z w)
    have hsq : UQ μ ψ Q z w ^ 2 = |UQ μ ψ Q z w| ^ 2 := (sq_abs _).symm
    rw [hsq]
    have h2 : |UQ μ ψ Q z w| ^ 2 ≤ (2 * Λ * ‖Q (z.1 - w.1)‖ + 6 * Λ * M₁) ^ 2 :=
      pow_le_pow_left₀ h0 this 2
    nlinarith [sq_nonneg (2 * Λ * ‖Q (z.1 - w.1)‖ - 6 * Λ * M₁)]
  calc ∫ z', UQ μ ψ Q z z' ^ 2 ∂μ ≤
      ∫ w, (8 * Λ ^ 2 * ‖Q (z.1 - w.1)‖ ^ 2 + 72 * Λ ^ 2 * M₁ ^ 2) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hA
          (Filter.Eventually.of_forall hpt2)
    _ = 8 * Λ ^ 2 * ∫ w, ‖Q (z.1 - w.1)‖ ^ 2 ∂μ + 72 * Λ ^ 2 * M₁ ^ 2 := by
        rw [integral_add (hQ2.const_mul (8 * Λ ^ 2)) (integrable_const _), integral_const_mul]
        simp
    _ ≤ 8 * Λ ^ 2 * M₂ + 72 * Λ ^ 2 * M₁ ^ 2 := by
        gcongr
        exact hM2 z.1

/-- **Shell bounds of `Q = K_ε - K^τ`**: `Q = 0` on `|x| ≤ τ` (`χ = 1` there) and
`|Q(x)| ≤ (|C₀|+1)|x|^{-2}` on `|x| > τ` (`0 ≤ 1 - χ ≤ 1`, `cap_cutoffKernel_norm_le`). -/
theorem pairtotal_Q_shell {ω ε C₀ τ : ℝ} {χ : ℝ → ℝ} {Kε : Pos → Pos} (hχ : IsCutoffProfile χ)
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hε : 0 < ε) (hK : IsCutoffKernel ω ε C₀ Kε) (hτ : 0 < τ) :
    (∀ x : Pos, ‖x‖ ≤ τ → Kε x - kernelCut χ Kε τ x = 0) ∧
    (∀ x : Pos, τ < ‖x‖ → ‖Kε x - kernelCut χ Kε τ x‖ ≤ (|C₀| + 1) * (‖x‖ ^ 2)⁻¹) := by
  have hD0 : 0 ≤ |C₀| + 1 := by positivity
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [kernelCut]
    rw [hχ.eq_one _ ((div_le_one hτ).2 hx), one_smul, sub_self]
  · have hm := hχ.mem_Icc_fixedCore (‖x‖ / τ)
    have e1 : Kε x - kernelCut χ Kε τ x = (1 - χ (‖x‖ / τ)) • Kε x := by
      simp only [kernelCut]; rw [sub_smul, one_smul]
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hm.2])]
    have hK' := cap_cutoffKernel_norm_le hω hε hK x
    have hx0 : 0 < ‖x‖ := hτ.trans hx
    have hmax : ‖x‖ ^ 2 ≤ max ‖x‖ ε ^ 2 := pow_le_pow_left₀ hx0.le (le_max_left _ _) 2
    have h2 : (|C₀| + 1) / max ‖x‖ ε ^ 2 ≤ (|C₀| + 1) * (‖x‖ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hD0 (by positivity) hmax
    calc (1 - χ (‖x‖ / τ)) * ‖Kε x‖ ≤ 1 * ‖Kε x‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hm.1]) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hK'.trans h2

/-- **Row `L²` norm of `U^{K_ε - K^τ}`**:
`∫ U^{K_ε-K^τ}(z, z')² dμ_t(z') ≼ 1/τ`.  Informal proof (rev3 L1158-1160; rev4 `UQ_bounds`,
`kernel_rows_le`): with `Q = K_ε - K^τ`, `|Q(x)| ≤ (|C₀|+1) |x|^{-2} 1_{|x| > τ}`
(`pairtotal_U_env`) and the `x`-marginal of `μ_t` of density `≤ K ∫⟨v⟩^{-n}`
(`capEnv_facts`, `vlasovMeasure_fst_le`): `∫ |Q(a - x')| dμ_t ≲ ∫_{τ<|y|≤1} |y|^{-2} dy + 1 ≲ 1`,
`∫ |Q(a - x')|² dμ_t ≲ ∫_{τ<|y|≤1} |y|^{-4} dy + 1 ≲ 1/τ` (`integral_annulus_norm`, `annulus_p1`,
`annulus_p2`); `|h^Q(z, w)| ≤ 2 Λ |Q(x - y)|` with `Λ = |ψ_t|_∞ ≤ C_σ N^{σ/2}` (`L^σ` absorbs `Λ²`),
so the three projections in `U^Q` are `≤ 2 Λ C` and `|U|² ≤ 8 Λ² |Q|² + 72 Λ² C²`. -/
theorem pairtotal_U_row_sq : PairDet fun N σ C e t =>
    ∀ z, ∫ z', e.UDiff N t z z' ^ 2 ∂(e.mu t) ≤ C * lScale N ^ σ / tauLong e.β e.κ N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨L, K, -, -, Cs', henv⟩ := capEnv_facts hD
  obtain ⟨K₁, hK₁, hrows⟩ := pairtotal_kernel_rows hD.datum.n_gt (K := K)
  obtain ⟨Cs, henvU⟩ := pairtotal_U_env hD
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = |Cs ((σ / 2) / 42)| ^ 2 * (8 * ((|C₀| + 1) ^ 2 * K₁) +
      72 * ((|C₀| + 1) * K₁) ^ 2) := ⟨_, rfl⟩
  refine ⟨Cc, 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  obtain ⟨-, hgb, -, -, hgpos, -, -, -, hgc⟩ := henv f φ N Kε ob hS
  obtain ⟨hprob, hψc, hψb, hQc, hQo, hQb⟩ := henvU f φ N Kε ob hS t ht
  have i1 : IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) := hprob
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨le_trans (by norm_num) ht.1, le_trans ht.2 (le_add_of_nonneg_right zero_le_one)⟩
  have hN1 : 1 ≤ N := le_trans (by norm_num) hS.two_le
  have hτ := capAux_tauLong_pos β κ hN1
  have hτ1 := capAux_tauLong_le_one hD.β_mem.1 hD.κ_mem.1 hN1
  have hε := capAux_cutoffScale_pos β hN1
  have hL := capAux_lScale_rpow_nonneg N σ
  have hD0 : 0 ≤ |C₀| + 1 := by positivity
  have hgct : Continuous (referenceDensity ϕ Cg W fin φ N t) :=
    Continuous.uncurry_left (f := referenceDensity ϕ Cg W fin φ N) t hgc
  obtain ⟨hQ0, hQ1⟩ := pairtotal_Q_shell hD.profile hD.ω_mem hε hS.kernel hτ
  have hrq := hrows (referenceDensity ϕ Cg W fin φ N) t hgct (fun z => (hgpos t htI z).le)
    (hgb t htI) hprob (fun x => Kε x - kernelCut χ Kε (tauLong β κ N) x) (tauLong β κ N)
    (|C₀| + 1) hτ hτ1 hD0 hQc.measurable hQ0 hQ1
  have hψb2 := hψb (σ / 2) (by positivity)
  intro z
  have h := pairtotal_UQ_row_sq _ hψc.measurable hψb2 hQc.measurable hQb hQo
    (fun a => (hrq a).1) (fun a => (hrq a).2) z
  have hsq : (|Cs ((σ / 2) / 42)| * lScale N ^ (σ / 2)) ^ 2 =
      |Cs ((σ / 2) / 42)| ^ 2 * lScale N ^ σ := by
    rw [mul_pow, ← Real.rpow_natCast (lScale N ^ (σ / 2)), ← Real.rpow_mul
      (zero_le_one.trans (lScale_one_le hN1))]
    norm_num
  have hfin : 8 * (|Cs ((σ / 2) / 42)| * lScale N ^ (σ / 2)) ^ 2 *
      ((|C₀| + 1) ^ 2 * K₁ / tauLong β κ N) +
      72 * (|Cs ((σ / 2) / 42)| * lScale N ^ (σ / 2)) ^ 2 * ((|C₀| + 1) * K₁) ^ 2 ≤
      Cc * lScale N ^ σ / tauLong β κ N := by
    rw [hsq, hCc]
    have h72 : 72 * ((|C₀| + 1) * K₁) ^ 2 ≤ 72 * ((|C₀| + 1) * K₁) ^ 2 / tauLong β κ N :=
      le_div_self (by positivity) hτ hτ1
    have hΛL : 0 ≤ |Cs ((σ / 2) / 42)| ^ 2 * lScale N ^ σ := by positivity
    calc 8 * (|Cs ((σ / 2) / 42)| ^ 2 * lScale N ^ σ) * ((|C₀| + 1) ^ 2 * K₁ / tauLong β κ N) +
        72 * (|Cs ((σ / 2) / 42)| ^ 2 * lScale N ^ σ) * ((|C₀| + 1) * K₁) ^ 2 =
        |Cs ((σ / 2) / 42)| ^ 2 * lScale N ^ σ * (8 * ((|C₀| + 1) ^ 2 * K₁ / tauLong β κ N) +
          72 * ((|C₀| + 1) * K₁) ^ 2) := by ring
      _ ≤ |Cs ((σ / 2) / 42)| ^ 2 * lScale N ^ σ * (8 * ((|C₀| + 1) ^ 2 * K₁ / tauLong β κ N) +
          72 * ((|C₀| + 1) * K₁) ^ 2 / tauLong β κ N) := by gcongr
      _ = _ := by ring
  exact h.trans hfin

/-- **Structure, row norm and supremum of `U^{K_ε - K^τ}`** (rev4 `U_facts` without the operator
norm): measurable (`measurable_UQ`), symmetric (`UQ_symm`, `Q` odd), centred
(`UQ_integral_second`), `∫ U² ≼ 1/τ` (`pairtotal_U_row_sq`), `|U| ≤ 8 Λ (|C₀|+1)/τ² ≼ 1/τ²`
(`UQ_abs_le`). -/
theorem pairtotal_U_rows : PairDet fun N σ C e t => 0 ≤ C ∧ IsProbabilityMeasure (e.mu t) ∧
    Measurable (Function.uncurry (e.UDiff N t)) ∧ (∀ z z', e.UDiff N t z z' = e.UDiff N t z' z) ∧
    (∀ z, ∫ z', e.UDiff N t z z' ∂(e.mu t) = 0) ∧
    (∀ z, ∫ z', e.UDiff N t z z' ^ 2 ∂(e.mu t) ≤ C * lScale N ^ σ / tauLong e.β e.κ N) ∧
    (∀ z z', |e.UDiff N t z z'| ≤ C * lScale N ^ σ / tauLong e.β e.κ N ^ 2) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := pairtotal_U_row_sq ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cs, henv⟩ := pairtotal_U_env hD
  refine ⟨max |C₁| (8 * |Cs (σ / 42)| * (|C₀| + 1)), N₁, ?_⟩
  intro f φ N Kε ob hS hN t ht
  obtain ⟨hprob, hψc, hψb, hQc, hQo, hQb⟩ := henv f φ N Kε ob hS t ht
  have i1 : IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) := hprob
  have i2 : IsProbabilityMeasure
      ((⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).mu t) := hprob
  have i3 : IsProbabilityMeasure (vlasovMeasure
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).ctx.f t) := hprob
  have hrow := h₁ f φ N Kε ob hS hN t ht
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hτ := capAux_tauLong_pos β κ hN1
  have hL := capAux_lScale_rpow_nonneg N σ
  have hψb' := hψb σ hσ
  refine ⟨le_max_of_le_left (abs_nonneg _), hprob,
    measurable_UQ _ _ _ hψc.measurable hQc.measurable, fun z z' => UQ_symm _ _ _ hQo z z',
    fun z => UQ_integral_second _ _ _ hψc.measurable hψb' hQc.measurable hQb z,
    fun z => (hrow z).trans ?_, fun z z' => (UQ_abs_le _ hψb' hQb z z').trans ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_max_left _ _)) hL) hτ.le
  · have e1 : 8 * (|Cs (σ / 42)| * lScale N ^ σ) * ((|C₀| + 1) / tauLong β κ N ^ 2) =
        8 * |Cs (σ / 42)| * (|C₀| + 1) * lScale N ^ σ / tauLong β κ N ^ 2 := by ring
    rw [e1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
      (by positivity)

/-- **Centring contracts in `L²` of a probability measure**: `‖F - ∫ F‖₂ ≤ ‖F‖₂`
(`ProbabilityTheory.evariance_def'`: the variance is the second moment minus `(∫ F)²`). -/
theorem pairtotal_eLpNorm_centre_le (μ : Measure Phase) [IsProbabilityMeasure μ] {F : Phase → ℝ}
    (hF : AEStronglyMeasurable F μ) :
    eLpNorm (fun z => F z - ∫ w, F w ∂μ) 2 μ ≤ eLpNorm F 2 μ := by
  have h1 : AEStronglyMeasurable (fun z => F z - ∫ w, F w ∂μ) μ :=
    hF.sub aestronglyMeasurable_const
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top h1,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF]
  gcongr ?_ ^ _
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  calc ∫⁻ x, ‖F x - ∫ w, F w ∂μ‖ₑ ^ 2 ∂μ = ProbabilityTheory.evariance F μ := rfl
    _ ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by rw [ProbabilityTheory.evariance_def' hF]; exact tsub_le_self

/-- **Centring does not increase the operator norm** (rev3 L1162: "centring is orthogonal
projection").  Proof: with `Π g = ∫ g dμ`,
`(U^Q g)(z) = ((1 - Π) h^Q (1 - Π) g)(z)` for `g ∈ L²(μ)` (expand `UQ`, Fubini; `h^Q` bounded);
`1 - Π` is an orthogonal projection on `L²(μ)`, so `‖U^Q g‖₂ ≤ ‖h^Q g̃‖₂` with `g̃ = g - Π g`
measurable and `‖g̃‖₂ ≤ ‖g‖₂ ≤ 1`, whence `‖U^Q g‖₂ ≤ ‖h^Q‖_op`. -/
theorem pairtotal_opNorm_UQ_le (μ : Measure Phase) [IsProbabilityMeasure μ] {ψ : Phase → Pos}
    {Q : Pos → Pos} (hψ : Measurable ψ) {Λ B : ℝ} (hψb : ∀ z, ‖ψ z‖ ≤ Λ) (hQm : Measurable Q)
    (hQb : ∀ x, ‖Q x‖ ≤ B) : opNormL2 μ (UQ μ ψ Q) ≤ opNormL2 μ (hQ ψ Q) := by
  obtain ⟨h, hhdef⟩ : ∃ h : Phase → Phase → ℝ, h = hQ ψ Q := ⟨_, rfl⟩
  have hm : Measurable (fun p : Phase × Phase => h p.1 p.2) := by
    rw [hhdef]; exact measurable_hQ ψ Q hψ hQm
  have hb : ∀ z z', ‖h z z'‖ ≤ (Λ + Λ) * B := fun z z' => by
    rw [Real.norm_eq_abs, hhdef]; exact abs_hQ_le ψ Q hψb hQb z z'
  have hU : ∀ z z', UQ μ ψ Q z z' = h z z' - ∫ w, h w z' ∂μ - ∫ w, h z w ∂μ +
      ∫ w, (∫ w', h w w' ∂μ) ∂μ := fun z z' => by
    rw [hhdef]; rfl
  rw [← hhdef]
  unfold opNormL2
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hg2 => ?_
  have hmem : MemLp g 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hg2.trans_lt (by norm_num))
  have hgi : Integrable g μ := hmem.integrable one_le_two
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = ∫ w, g w ∂μ := ⟨_, rfl⟩
  have hgtm : Measurable (fun z' => g z' - m) := hg.sub measurable_const
  have hgt2 : eLpNorm (fun z' => g z' - m) 2 μ ≤ 1 := by
    rw [hmdef]; exact (pairtotal_eLpNorm_centre_le μ hg.aestronglyMeasurable).trans hg2
  have hrow : ∀ z, Integrable (fun z' => h z z' * g z') μ := fun z =>
    hgi.bdd_mul (hm.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' => hb z z')
  have hhi : Integrable (fun p : Phase × Phase => h p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable ((Λ + Λ) * B)
      (Filter.Eventually.of_forall fun p => hb p.1 p.2)
  have hhg : Integrable (fun p : Phase × Phase => h p.1 p.2 * g p.2) (μ.prod μ) :=
    (hgi.comp_snd μ).bdd_mul hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hb p.1 p.2)
  have hP2i : Integrable (fun z => ∫ w, h z w ∂μ) μ := hhi.integral_prod_left
  have hP1g : Integrable (fun z' => (∫ w, h w z' ∂μ) * g z') μ := by
    refine hhg.integral_prod_right.congr (Filter.Eventually.of_forall fun z' => ?_)
    exact integral_mul_const (g z') _
  have hAi : Integrable (fun z => ∫ z', h z z' * g z' ∂μ) μ := hhg.integral_prod_left
  have hswap : ∫ z, (∫ z', h z z' * g z' ∂μ) ∂μ = ∫ z', (∫ w, h w z' ∂μ) * g z' ∂μ := by
    rw [integral_integral_swap hhg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z' => integral_mul_const (g z') _)
  have hrow0 : ∀ z, Integrable (fun z' => h z z') μ := fun z =>
    Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable ((Λ + Λ) * B)
      (Filter.Eventually.of_forall fun z' => hb z z')
  have hF : ∀ z, ∫ z', h z z' * (g z' - m) ∂μ =
      ∫ z', h z z' * g z' ∂μ - m * ∫ w, h z w ∂μ := by
    intro z
    simp_rw [mul_sub]
    rw [integral_sub (hrow z) ((hrow0 z).mul_const m), integral_mul_const, mul_comm]
  have hFi : Integrable (fun z => ∫ z', h z z' * (g z' - m) ∂μ) μ := by
    simp_rw [hF]
    exact hAi.sub (hP2i.const_mul m)
  have hI : ∀ z, ∫ z', UQ μ ψ Q z z' * g z' ∂μ =
      ∫ z', h z z' * (g z' - m) ∂μ - ∫ w, (∫ z', h w z' * (g z' - m) ∂μ) ∂μ := by
    intro z
    simp_rw [hU, hF]
    rw [integral_sub hAi (hP2i.const_mul m), integral_const_mul, hswap]
    have e1 : ∀ z', (h z z' - ∫ w, h w z' ∂μ - ∫ w, h z w ∂μ + ∫ w, (∫ w', h w w' ∂μ) ∂μ) * g z' =
        h z z' * g z' - (∫ w, h w z' ∂μ) * g z' +
          ((∫ w, (∫ w', h w w' ∂μ) ∂μ) - ∫ w, h z w ∂μ) * g z' := fun z' => by ring
    simp_rw [e1]
    have hsub : Integrable (fun z' => h z z' * g z' - (∫ w, h w z' ∂μ) * g z') μ :=
      (hrow z).sub hP1g
    rw [integral_add hsub (hgi.const_mul _), integral_sub (hrow z) hP1g,
      integral_const_mul, ← hmdef]
    ring
  have hgoal : (fun z => ∫ z', UQ μ ψ Q z z' * g z' ∂μ) = fun z =>
      (fun z => ∫ z', h z z' * (g z' - m) ∂μ) z -
        ∫ w, (fun z => ∫ z', h z z' * (g z' - m) ∂μ) w ∂μ := funext hI
  rw [hgoal]
  exact (pairtotal_eLpNorm_centre_le μ hFi.aestronglyMeasurable).trans
    (le_iSup_of_le (fun z' => g z' - m) (le_iSup_of_le hgtm (le_iSup_of_le hgt2 le_rfl)))

/-- Dividing by a positive weight and absorbing its square into the reference measure preserves the
`L²` norm. -/
private theorem pairtotal_eLpNorm_div_weight {μ : Measure Phase} {w G : Phase → ℝ}
    (hw : Measurable w) (hwp : ∀ z, 0 < w z) (hG : Measurable G) :
    eLpNorm (fun z => G z / w z) 2 (μ.withDensity fun z => ENNReal.ofReal (w z ^ 2)) =
      eLpNorm G 2 μ := by
  have hm := (hw.pow_const 2).ennreal_ofReal
  have hdiv : AEStronglyMeasurable (fun z => G z / w z)
      (μ.withDensity fun z => ENNReal.ofReal (w z ^ 2)) := (hG.div hw).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hdiv,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hG.aestronglyMeasurable]
  congr 1
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [norm_div, Real.norm_of_nonneg (hwp z).le]
  field_simp [(hwp z).ne']

/-- Weighted Schur test in `L²(μ)` by conjugation with a strictly positive weight. -/
private theorem pairtotal_weighted_schur {μ : Measure Phase} [SFinite μ] {H : Phase → Phase → ℝ}
    (hH : Measurable (Function.uncurry H)) {w : Phase → ℝ} (hw : Measurable w) (hwp : ∀ z, 0 < w z)
    (ν : Measure Phase := μ.withDensity fun z => ENNReal.ofReal (w z ^ 2))
    (hν : ν = μ.withDensity fun z => ENNReal.ofReal (w z ^ 2))
    [SFinite ν] (J : Phase → Phase → ℝ := fun x y => H x y / (w x * w y))
    (hJ : J = fun x y => H x y / (w x * w y))
    {A : ℝ} (hA0 : 0 ≤ A) (hAi : ∀ x, Integrable (J x) ν)
    (hBi : ∀ y, Integrable (fun x => J x y) ν)
    (hA : ∀ x, ∫ y, |J x y| ∂ν ≤ A) (hB : ∀ y, ∫ x, |J x y| ∂ν ≤ A) :
    opNormL2 μ H ≤ ENNReal.ofReal A := by
  have hJm : Measurable (Function.uncurry J) := by
    rw [hJ]
    exact hH.div ((hw.comp measurable_fst).mul (hw.comp measurable_snd))
  unfold opNormL2
  refine iSup_le fun G => iSup_le fun hG => iSup_le fun hG2 => ?_
  let T : Phase → ℝ := fun x => ∫ y, H x y * G y ∂μ
  have hT : Measurable T :=
    (StronglyMeasurable.integral_prod_right'
      (hH.mul (hG.comp measurable_snd)).stronglyMeasurable).measurable
  have hSch := eLpNorm_integral_operator_le_of_schur hJm hAi hBi hA hB
    (g := fun y => G y / w y) (hG.div hw)
  have hId : (fun x => ∫ y, J x y * (G y / w y) ∂ν) = fun x => T x / w x := by
    funext x
    rw [hν, integral_withDensity_eq_integral_toReal_smul (hw.pow_const 2).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    dsimp [T]
    rw [div_eq_mul_inv, ← integral_mul_const]
    apply integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    rw [hJ, ENNReal.toReal_ofReal (sq_nonneg _)]
    field_simp [(hwp x).ne', (hwp y).ne']
  have e1 := pairtotal_eLpNorm_div_weight (μ := μ) hw hwp hT
  have e2 := pairtotal_eLpNorm_div_weight (μ := μ) hw hwp hG
  rw [hId, hν, e1, e2, show Real.sqrt (A * A) = A by rw [← pow_two, Real.sqrt_sq hA0]] at hSch
  refine hSch.trans ?_
  calc
    ENNReal.ofReal A * eLpNorm G 2 μ ≤ ENNReal.ofReal A * 1 := by gcongr
    _ = _ := mul_one _

/-- **Weighted bound of the observable** on `[0, T]` (`eq:score`): `g_t (1 + |ψ_t|²) ≤ C W_t`.  For
the score it is part of `referenceDensity_bounds`; for `ψ = ∇_v b` one has `|ψ| ≤ C₀`. -/
theorem pairtotal_weight_psi {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ Cr : ℝ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
      ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z,
        referenceDensity ϕ Cg W fin φ N t z + referenceDensity ϕ Cg W fin φ N t z *
          ‖PairEnv.ψ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t z‖ ^ 2 ≤
            Cr * transportedWeight W φ t z := by
  obtain ⟨Cr, _, _, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  refine ⟨Cr * (1 + C₀ ^ 2), fun f φ N Kε ob hS t ht z => ?_⟩
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, hgpos, -, -, -, -, hgw, -, -⟩ :=
    (hRD f hS.sol hS.init φ hS.char N hS.two_le).2.2 t htI
  have h1 := hgw z
  have h2 := hgpos z
  have h3 := norm_nonneg (fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) z)
  have h4 : 0 ≤ referenceDensity ϕ Cg W fin φ N t z *
      ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ ^ 2 := by positivity
  have hadm := hS.adm
  cases ob with
  | score =>
    have h5 : 0 ≤ C₀ ^ 2 * (Cr * transportedWeight W φ t z) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    change _ + _ * ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ ^ 2 ≤ _
    nlinarith
  | adj b =>
    change _ + _ * ‖vGrad b t z‖ ^ 2 ≤ _
    have h5 := (capAux_vGrad_bounds hadm.2 htI z).1
    have h6 : ‖vGrad b t z‖ ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have h7 : referenceDensity ϕ Cg W fin φ N t z ≤ Cr * transportedWeight W φ t z := by linarith
    calc _ ≤ referenceDensity ϕ Cg W fin φ N t z * (1 + C₀ ^ 2) := by nlinarith
      _ ≤ (Cr * transportedWeight W φ t z) * (1 + C₀ ^ 2) :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by ring

/-- **Uniform operator norm of `h^{K_ε - K^τ}`** (rev3 L1159-1162).
Use weighted Schur instead of the paper's Young inequality. For `w = 1 + |ψ|`, passing from
`μ` to `ν = w² μ` conjugates the kernel to `J(z,z') = h^Q(z,z')/(w(z)w(z'))`.
Then `|J| ≤ 2 |Q(x-x')|`, and `ν ≤ 2 |Cr| W_t dz` by the weighted score bound.
The transported probability density `W_t` has a uniformly bounded spatial marginal, so
`pairtotal_kernel_rows` bounds the Schur rows uniformly. Symmetry gives the columns. -/
theorem pairtotal_hQ_opNorm : ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ,
    ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∃ CU : ℝ, 0 < CU ∧ ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
    ∀ Kε : Pos → Pos, ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob → ∀ t ∈ Set.Icc (0 : ℝ) T,
      opNormL2 (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        (hQ (PairEnv.ψ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t)
          (fun x => Kε x - kernelCut χ Kε (tauLong β κ N) x)) ≤ ENNReal.ofReal CU := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  obtain ⟨Cw, hCw, hWb⟩ := weight_bound ω hD.ω_mem T hD.T_pos W n fin hD.datum
  obtain ⟨_, _, _, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨Cr, hgw⟩ := pairtotal_weight_psi hD
  obtain ⟨K₁, hK₁, hrows⟩ := pairtotal_kernel_rows hD.datum.n_gt (K := Cw * Cw)
  obtain ⟨Cs, henv⟩ := pairtotal_U_env hD
  let D := |C₀| + 1
  let A := 2 * (2 * |Cr| * (D * K₁))
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A + 1, by positivity, fun f φ N Kε ob hS t ht => ?_⟩
  let g := referenceDensity ϕ Cg W fin φ N
  let ψ := PairEnv.ψ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t
  let Wt := transportedWeight W φ
  let μ := vlasovMeasure g t
  let τ := tauLong β κ N
  let Q : Pos → Pos := fun x => Kε x - kernelCut χ Kε τ x
  let H := hQ ψ Q
  let w : Phase → ℝ := fun z => 1 + ‖ψ z‖
  let ν := μ.withDensity fun z => ENNReal.ofReal (w z ^ 2)
  let G : ℝ → Phase → ℝ := fun _ z => w z ^ 2 * g t z
  let J : Phase → Phase → ℝ := fun x y => H x y / (w x * w y)
  change opNormL2 μ H ≤ ENNReal.ofReal (A + 1)
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hprob, hψc, -, hQc, hQodd, hQb⟩ := henv f φ N Kε ob hS t ht
  have : IsProbabilityMeasure μ := hprob
  have hψc : Continuous ψ := hψc
  have hQc : Continuous Q := hQc
  have hQodd : ∀ x, Q (-x) = -Q x := hQodd
  have hQb : ∀ x, ‖Q x‖ ≤ D / τ ^ 2 := hQb
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hτ : 0 < τ := capAux_tauLong_pos β κ hN1
  have hτ1 : τ ≤ 1 := capAux_tauLong_le_one hD.β_mem.1 hD.κ_mem.1 hN1
  have hε := capAux_cutoffScale_pos β hN1
  obtain ⟨hQ0, hQ1⟩ := pairtotal_Q_shell hD.profile hD.ω_mem hε hS.kernel hτ
  obtain ⟨hgc, hgpos, -⟩ := (hRD f hS.sol hS.init φ hS.char N hS.two_le).2.2 t htI
  have hgc : Continuous (g t) := hgc.continuous
  have hgpos (z : Phase) : 0 < g t z := hgpos z
  have hwc : Continuous w := continuous_const.add hψc.norm
  have hw1 (z : Phase) : 1 ≤ w z := le_add_of_nonneg_right (norm_nonneg _)
  have hwp (z : Phase) : 0 < w z := zero_lt_one.trans_le (hw1 z)
  have hGc : Continuous (G t) := (hwc.pow 2).mul hgc
  have hG0 (z : Phase) : 0 ≤ G t z := mul_nonneg (sq_nonneg _) (hgpos z).le
  have hWc : Continuous (Wt t) := hD.datum.W_contDiff.continuous.comp
    ((IsVlasovCharacteristic.continuous_aux hS.sol hS.char).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hW0 (z : Phase) : 0 ≤ Wt t z := (hD.datum.W_pos (φ 0 t z)).le
  have hWi : ∫ z, Wt t z = 1 := by
    change ∫ z, W (φ 0 t z) = 1
    rw [(IsVlasovCharacteristic.measurePreserving_of_classical hω hS.sol hS.char 0 t).integral_comp
      (IsVlasovCharacteristic.measurableEmbedding hω hS.sol hS.char 0 t) W]
    exact hD.datum.W_integral
  have hWt_i : Integrable (Wt t) := by
    by_contra hn
    rw [integral_undef hn] at hWi
    exact zero_ne_one hWi
  have hWprob : IsProbabilityMeasure (vlasovMeasure Wt t) :=
    vlasovMeasure_isProbability_of hW0 hWi
  have hWt_b (z : Phase) : Wt t z ≤ (Cw * Cw) * angleBr z.2 ^ (-n) := by
    obtain ⟨-, h1, h2⟩ := hWb f hS.sol hS.init φ hS.char t htI z.1 z.2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hCw.le).trans (le_of_eq (by ring)))
  have hGr (z : Phase) : G t z ≤ (2 * |Cr|) * Wt t z := by
    have hsq : w z ^ 2 ≤ 2 * (1 + ‖ψ z‖ ^ 2) := by
      change (1 + ‖ψ z‖) ^ 2 ≤ _
      nlinarith [sq_nonneg (‖ψ z‖ - 1)]
    have hh' : g t z + g t z * ‖ψ z‖ ^ 2 ≤ Cr * Wt t z := hgw f φ N Kε ob hS t ht z
    calc
      G t z ≤ (2 * (1 + ‖ψ z‖ ^ 2)) * g t z := mul_le_mul_of_nonneg_right hsq (hgpos z).le
      _ = 2 * (g t z + g t z * ‖ψ z‖ ^ 2) := by ring
      _ ≤ 2 * (Cr * Wt t z) := mul_le_mul_of_nonneg_left hh' (by norm_num)
      _ ≤ (2 * |Cr|) * Wt t z := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (hW0 z)) (by norm_num)
  have hGi : Integrable (G t) := by
    refine (hWt_i.const_mul (2 * |Cr|)).mono' hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
    exact hGr z
  have hνeq : ν = vlasovMeasure G t := by
    change ((volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (g t z))).withDensity
      (fun z => ENNReal.ofReal (w z ^ 2)) = (volume : Measure Phase).withDensity
        (fun z => ENNReal.ofReal (G t z))
    rw [← withDensity_mul _ hgc.measurable.ennreal_ofReal (hwc.measurable.pow_const 2).ennreal_ofReal]
    congr 1
    funext z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hgpos z).le, mul_comm]
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hνeq, vlasovMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall hG0)]
    exact ENNReal.ofReal_lt_top
  have hQi (a : Pos) (m : Measure Phase) [IsFiniteMeasure m] :
      Integrable (fun z => ‖Q (a - z.1)‖) m :=
    Integrable.of_bound (hQc.norm.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
      (D / τ ^ 2) (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hQb _)
  have hQv (a : Pos) : ∫ z, ‖Q (a - z.1)‖ ∂ν ≤ 2 * |Cr| * (D * K₁) := by
    have : IsProbabilityMeasure (vlasovMeasure Wt t) := hWprob
    have hr := (hrows Wt t hWc hW0 hWt_b hWprob Q τ D hτ hτ1 hD0 hQc.measurable hQ0 hQ1 a).1
    calc
      ∫ z, ‖Q (a - z.1)‖ ∂ν ≤ (2 * |Cr|) * ∫ z, ‖Q (a - z.1)‖ ∂(vlasovMeasure Wt t) := by
        rw [hνeq, integral_vlasovMeasure hGc hG0, integral_vlasovMeasure hWc hW0, ← integral_const_mul]
        have hcm : AEStronglyMeasurable (fun z : Phase => ‖Q (a - z.1)‖) volume :=
          (hQc.norm.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
        have hi := (hWt_i.const_mul (2 * |Cr|)).mul_bdd (c := D / τ ^ 2) hcm
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hQb (a - z.1))
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun z => mul_nonneg (hG0 z) (norm_nonneg _)) ?_
          (Filter.Eventually.of_forall fun z => ?_)
        · convert hi using 1
          funext z
          ring
        · dsimp
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hGr z) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  have hHm : Measurable (Function.uncurry H) := measurable_hQ ψ Q hψc.measurable hQc.measurable
  have hJm : Measurable (Function.uncurry J) :=
    hHm.div ((hwc.measurable.comp measurable_fst).mul (hwc.measurable.comp measurable_snd))
  have hJsymm (x y : Phase) : J x y = J y x := by
    change H x y / (w x * w y) = H y x / (w y * w x)
    have hh : H x y = H y x := hQ_symm ψ Q hQodd x y
    rw [hh, mul_comm (w y) (w x)]
  have hJb (x y : Phase) : |J x y| ≤ 2 * ‖Q (x.1 - y.1)‖ := by
    have hx : w x ≤ w x * w y := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw1 y) (hwp x).le
    have hy : w y ≤ w x * w y := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw1 x) (hwp y).le
    have hs : ‖ψ x - ψ y‖ ≤ 2 * (w x * w y) := by
      refine (norm_sub_le _ _).trans ?_
      change _ ≤ 2 * (w x * w y)
      have ex : ‖ψ x‖ ≤ w x := le_add_of_nonneg_left zero_le_one
      have ey : ‖ψ y‖ ≤ w y := le_add_of_nonneg_left zero_le_one
      linarith
    change |H x y / (w x * w y)| ≤ _
    rw [abs_div, abs_of_pos (mul_pos (hwp x) (hwp y)), div_le_iff₀ (mul_pos (hwp x) (hwp y))]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (le_of_eq (by ring)))
  have hJi (x : Phase) : Integrable (J x) ν :=
    ((hQi x.1 ν).const_mul 2).mono' (hJm.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hJb x y)
  have hJrow (x : Phase) : ∫ y, |J x y| ∂ν ≤ A := by
    calc
      ∫ y, |J x y| ∂ν ≤ ∫ y, 2 * ‖Q (x.1 - y.1)‖ ∂ν :=
        integral_mono (hJi x).abs ((hQi x.1 ν).const_mul 2) (hJb x)
      _ ≤ A := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hQv x.1) (by norm_num)
  have hJcol_i (y : Phase) : Integrable (fun x => J x y) ν :=
    (hJi y).congr (Filter.Eventually.of_forall fun x => hJsymm y x)
  have hJcol (y : Phase) : ∫ x, |J x y| ∂ν ≤ A := by
    simpa only [hJsymm _ y] using hJrow y
  exact (pairtotal_weighted_schur hHm hwc.measurable hwp ν rfl J rfl hA0 hJi hJcol_i hJrow hJcol).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Uniform operator norm of `U^{K_ε - K^τ}`** (rev3 L1159-1162): `pairtotal_opNorm_UQ_le` and
`pairtotal_hQ_opNorm`. -/
theorem pairtotal_U_opNorm : ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ,
    ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∃ CU : ℝ, 0 < CU ∧ ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
    ∀ Kε : Pos → Pos, ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob → ∀ t ∈ Set.Icc (0 : ℝ) T,
      opNormL2 (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        (UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
          (PairEnv.ψ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t)
          (fun x => Kε x - kernelCut χ Kε (tauLong β κ N) x)) ≤ ENNReal.ofReal CU := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨CU, hCU, h⟩ := pairtotal_hQ_opNorm ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Cs, henv⟩ := pairtotal_U_env hD
  refine ⟨CU, hCU, fun f φ N Kε ob hS t ht => ?_⟩
  obtain ⟨hprob, hψc, hψb, hQc, -, hQb⟩ := henv f φ N Kε ob hS t ht
  have : IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) := hprob
  exact (pairtotal_opNorm_UQ_le _ hψc.measurable (hψb 1 one_pos) hQc.measurable hQb).trans
    (h f φ N Kε ob hS t ht)

/-- Kernel data of `U^{K_ε-K^τ}` (reduced to the leaf `pairtotal_hQ_opNorm` through
`pairtotal_U_rows`, `pairtotal_U_opNorm`). Proof (rev3 L1158-1163, = rev4 `U_facts`):
`K_ε - K^τ = (1 - χ(|x|/τ)) K_ε` is odd, supported in `|x| ≥ τ` with `|K_ε(x)| ≤ C₀|x|^{-2}`
(`eq:core`), so `|h^{K_ε-K^τ}| ≼ τ^{-2}` and `∫ |K_ε - K^τ|²(x - x') ρ(x') dx' ≼ 1/τ` (`eq:score`
bounds `ψ_t`); centring (`UQ`) is an orthogonal projection, so these pass to `U`.  Operator
norm: integration in velocity against `g_t` or `ψ_t g_t` maps `L²(μ)` to `L¹_x ∩ L²_x` with
bounded norm (`eq:score`), then Young's inequality for `K_ε 1_{|x| ≤ 1}` (in `L¹`) and
boundedness of `K_ε 1_{|x| > 1}`; the constant depends only on the datum. -/
theorem pairtotal_data_U : PairTotalDataUStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨CU, hCU, hU⟩ := pairtotal_U_opNorm ω T β c C₀ κ χ W n fin ϕ Cg hD
  refine ⟨CU, hCU, fun σ hσ => ?_⟩
  obtain ⟨C₁, N₁, h₁⟩ := pairtotal_U_rows ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨C₁, N₁, fun f φ N Kε ob hS hN t ht => ?_⟩
  obtain ⟨hC₁, hprob, hm, hs, hc, hrow, hsup⟩ := h₁ f φ N Kε ob hS hN t ht
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hτ := capAux_tauLong_pos β κ hN1
  have hL := capAux_lScale_rpow_nonneg N σ
  exact pairtotal_glz_of_bounds _ _ hm hs hc (div_nonneg (mul_nonneg hC₁ hL) (pow_nonneg hτ.le 2))
    hCU.le hrow hsup (hU f φ N Kε ob hS t ht)


/-- `3 e^{-2y} ≤ e^{-y}` for `y ≥ 2` (union of three events of probability `e^{-2Ap}`). -/
theorem three_exp_neg_two_mul_le {y : ℝ} (hy : 2 ≤ y) :
    Real.exp (-(2 * y)) + Real.exp (-(2 * y)) + Real.exp (-(2 * y)) ≤ Real.exp (-y) := by
  have e2q : Real.exp (-(2 * y)) = Real.exp (-y) * Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-y) ≤ 1 / 3 := by
    have h7 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h8 : Real.exp 2 ≤ Real.exp y := Real.exp_le_exp.2 hy
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (h7.trans h8)
  rw [e2q]
  have := Real.exp_pos (-y)
  nlinarith

/-! ### The polynomial conditions of `glz_tail_exp` for the three kernels -/

/-- The four conditions of `glz_tail_exp` for `N P^τ/τ`, `N B^τ` at `q = 2Ap`, `u = p/(2x)`,
`x = L^{κ/4}`, from `p τ = x⁴` and four eventual inequalities. -/
theorem pairtotal_condsPB {E Cg A K p τ x ε n : ℝ} (hE : 0 < E) (hCg : 0 < Cg) (hA : 0 < A)
    (_hK : 0 ≤ K) (hp : 0 < p) (hτ : 0 < τ) (hx : 0 < x) (hε : 0 < ε)
    (hτeq : τ = x ^ 4 / p)
    (e1 : 128 * E ^ 2 * Cg ^ 2 * A * K ≤ x)
    (e2 : 16 * E * Cg * A * K * (x ^ 2 * τ) ≤ 1)
    (e3 : 512 * E ^ 2 * Cg ^ 2 * A ^ 3 * K * (p / τ * x ^ 3) ≤ n)
    (e4 : 32 * E * Cg * A ^ 2 * K * (p / τ / ε * x ^ 2) ≤ n) :
    16 * E ^ 2 * Cg ^ 2 * (2 * A * p) * (K * x / τ) ≤ (p / (2 * x)) ^ 2 ∧
    4 * E * Cg * (2 * A * p) * (K * x * τ) ≤ p / (2 * x) ∧
    16 * E ^ 2 * Cg ^ 2 * (2 * A * p) ^ 3 * (K * x / τ) ≤ n * (p / (2 * x)) ^ 2 ∧
    4 * E * Cg * (2 * A * p) ^ 2 * (K * x / (τ * ε)) ≤ n * (p / (2 * x)) := by
  have hw : 0 < p ^ 2 / (4 * x ^ 3) := by positivity
  have hv : 0 < p / (2 * x) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have l1 : 16 * E ^ 2 * Cg ^ 2 * (2 * A * p) * (K * x / τ) =
        (128 * E ^ 2 * Cg ^ 2 * A * K) * (p ^ 2 / (4 * x ^ 3)) := by
      rw [hτeq]; field_simp; ring
    have l2 : (p / (2 * x)) ^ 2 = x * (p ^ 2 / (4 * x ^ 3)) := by field_simp; ring
    rw [l1, l2]
    exact mul_le_mul_of_nonneg_right e1 hw.le
  · have l1 : 4 * E * Cg * (2 * A * p) * (K * x * τ) =
        (16 * E * Cg * A * K * (x ^ 2 * τ)) * (p / (2 * x)) := by field_simp; ring
    rw [l1]
    calc (16 * E * Cg * A * K * (x ^ 2 * τ)) * (p / (2 * x)) ≤ 1 * (p / (2 * x)) :=
          mul_le_mul_of_nonneg_right e2 hv.le
      _ = p / (2 * x) := one_mul _
  · have l1 : 16 * E ^ 2 * Cg ^ 2 * (2 * A * p) ^ 3 * (K * x / τ) =
        (512 * E ^ 2 * Cg ^ 2 * A ^ 3 * K * (p / τ * x ^ 3)) * (p / (2 * x)) ^ 2 := by
      field_simp; ring
    rw [l1]
    exact mul_le_mul_of_nonneg_right e3 (by positivity)
  · have l1 : 4 * E * Cg * (2 * A * p) ^ 2 * (K * x / (τ * ε)) =
        (32 * E * Cg * A ^ 2 * K * (p / τ / ε * x ^ 2)) * (p / (2 * x)) := by
      field_simp; ring
    rw [l1]
    exact mul_le_mul_of_nonneg_right e4 hv.le

/-- The four conditions of `glz_tail_exp` for `U^{K_ε - K^τ}` at `q = 2Ap`, `u = C₆ A p`,
`C₆ = 8 E C_g (C_U + 1)`. -/
theorem pairtotal_condsU {E Cg A CU K p τ x n : ℝ} (hE : 0 < E) (hCg : 0 < Cg) (hA : 1 ≤ A)
    (hCU : 0 < CU) (_hK : 0 ≤ K) (hp : 0 < p) (hτ : 0 < τ) (hx : 0 < x)
    (hτeq : τ = x ^ 4 / p)
    (e5 : K ≤ x ^ 3)
    (e6 : 128 * E ^ 2 * Cg ^ 2 * A * K / (8 * E * Cg * (CU + 1)) ^ 2 * (p / τ * x) ≤ n)
    (e7 : 16 * E * Cg * A * K / (8 * E * Cg * (CU + 1)) * (p / τ / τ * x) ≤ n) :
    16 * E ^ 2 * Cg ^ 2 * (2 * A * p) * (K * x / τ) ≤
        (8 * E * Cg * (CU + 1) * A * p) ^ 2 ∧
    4 * E * Cg * (2 * A * p) * CU ≤ 8 * E * Cg * (CU + 1) * A * p ∧
    16 * E ^ 2 * Cg ^ 2 * (2 * A * p) ^ 3 * (K * x / τ) ≤
        n * (8 * E * Cg * (CU + 1) * A * p) ^ 2 ∧
    4 * E * Cg * (2 * A * p) ^ 2 * (K * x / τ ^ 2) ≤ n * (8 * E * Cg * (CU + 1) * A * p) := by
  have hA0 : 0 < A := by linarith
  have hC6 : 0 < 8 * E * Cg * (CU + 1) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have l1 : 16 * E ^ 2 * Cg ^ 2 * (2 * A * p) * (K * x / τ) =
        (32 * E ^ 2 * Cg ^ 2 * A * p ^ 2) * (K / x ^ 3) := by
      rw [hτeq]; field_simp; ring
    have hKx : K / x ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact e5
    have l2 : (8 * E * Cg * (CU + 1) * A * p) ^ 2 =
        (32 * E ^ 2 * Cg ^ 2 * A * p ^ 2) * (2 * (CU + 1) ^ 2 * A) := by ring
    rw [l1, l2]
    refine mul_le_mul_of_nonneg_left (hKx.trans ?_) (by positivity)
    nlinarith [sq_nonneg CU]
  · nlinarith [mul_pos (mul_pos hE hCg) (mul_pos hA0 hp)]
  · have l1 : 16 * E ^ 2 * Cg ^ 2 * (2 * A * p) ^ 3 * (K * x / τ) =
        (128 * E ^ 2 * Cg ^ 2 * A * K / (8 * E * Cg * (CU + 1)) ^ 2 * (p / τ * x)) *
          (8 * E * Cg * (CU + 1) * A * p) ^ 2 := by
      field_simp; ring
    rw [l1]
    exact mul_le_mul_of_nonneg_right e6 (by positivity)
  · have l1 : 4 * E * Cg * (2 * A * p) ^ 2 * (K * x / τ ^ 2) =
        (16 * E * Cg * A * K / (8 * E * Cg * (CU + 1)) * (p / τ / τ * x)) *
          (8 * E * Cg * (CU + 1) * A * p) := by
      field_simp; ring
    rw [l1]
    exact mul_le_mul_of_nonneg_right e7 (by positivity)

end CoulombCutoff

