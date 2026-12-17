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

Differs from the paper: the data of `U^{K_ε-K^τ}` is allowed a loss `L^σ` in the row norm and the
supremum (not in the operator norm); the paper's `≲` there is stronger.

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

/-- Sub-leaf of `pairtotal_bound` (risk M). Informal proof (rev3 L1153-1158, = rev4
`pairs_data_PB`): measurability from continuity of `(z, z') ↦ P^τ, B^τ` (parametric interval
integrals of the continuous `U_{t+s}(z_s, z'_s)`, `φ` continuous); symmetry since `K^τ` is odd
(`hQ_symm`, `UQ_symm`); centring by transport (`g_{t+s} ∘ φ_{t+s,t} = g_t`, `φ` volume
preserving, `UQ_integral_second`).  `N ‖|P^τ| + τ|B^τ|‖²_{row,2} ≼ τ` (`eq:rowg`, `rowg_bound`)
gives the squared row norms `≼ 1/τ` of `N P^τ/τ` and `N B^τ`; `N ‖|P^τ| + τ|B^τ|‖_{row,1} ≼ τ²`
(`eq:rowg`, both orientations) gives by Schur (`glz_norms_of_bounds`) operator norms `≼ τ`;
summing `eq:cap` (`cap_bound_long`) over the `O(log N)` shells gives `N(|P^τ| + τ|B^τ|) ≼ 1/ε`
(as `primPB_sup`), so suprema `≼ 1/(τ ε)`. -/
theorem pairtotal_data_PB : PairTotalDataPBStatement := by
  sorry

/-- Kernel data of `eq:glz` for `U^{K_ε - K^τ}` (rev3 L1158-1163): operator norm `≤ C_U`
uniformly (constant chosen before the loss `σ`), squared row norm `≼ 1/τ`, supremum `≼ 1/τ²`. -/
def PairTotalDataUStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ CU : ℝ, 0 < CU ∧ ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
      GLZBounds (e.mu t) (e.UDiff N t)
        (Real.sqrt (C * lScale N ^ σ / tauLong β κ N)) CU
        (Real.sqrt (C * lScale N ^ σ / tauLong β κ N))
        (C * lScale N ^ σ / tauLong β κ N ^ 2)

/-- Sub-leaf of `pairtotal_bound` (risk M). Informal proof (rev3 L1158-1163, = rev4 `U_facts`):
`K_ε - K^τ = (1 - χ(|x|/τ)) K_ε` is odd, supported in `|x| ≥ τ` with `|K_ε(x)| ≤ C₀|x|^{-2}`
(`eq:core`), so `|h^{K_ε-K^τ}| ≼ τ^{-2}` and `∫ |K_ε - K^τ|²(x - x') ρ(x') dx' ≼ 1/τ` (`eq:score`
bounds `ψ_t`); centring (`UQ`) is an orthogonal projection, so these pass to `U`.  Operator
norm: integration in velocity against `g_t` or `ψ_t g_t` maps `L²(μ)` to `L¹_x ∩ L²_x` with
bounded norm (`eq:score`), then Young's inequality for `K_ε 1_{|x| ≤ 1}` (in `L¹`) and
boundedness of `K_ε 1_{|x| > 1}`; the constant depends only on the datum. -/
theorem pairtotal_data_U : PairTotalDataUStatement := by
  sorry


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
