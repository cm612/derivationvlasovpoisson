module

public import CoulombCutoff.Long.S4Pair.ActivePairAux
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import CoulombCutoff.Infra.Potential.CutoffError
public import CoulombCutoff.Infra.Probability.BernsteinRow
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Long.S3Shift.TwoAux
public import CoulombCutoff.Long.S2Law.VPLongDatum

/-!
# rev3 §4.1: absolute rows and columns of `Y` (pieces of `Y_rows_long`, node B.4.8)

Pieces of the proof of `Y_rows_long` (rev3 L1102-1103: "absolute row and column sums of `Y` are
`O_A(1)` by Bernstein since `p/(N m²) ≪ 1`").  The route:
* `PairEnv.Yik_norm_le`: `‖Y_{ik}‖ ≤ N⁻¹ |K_ε - K^m|(x_i - x_k) + |E_t(x_i)|/(N - 1)`;
* `yrows_kdiff_le`: `|K_ε - K^m|(y) ≤ min(|y|^{-2}, m^{-2})` (`K_ε = K` off `B_ε`, `ε ≤ m`,
  `0 ≤ χ ≤ 1`, `χ = 1` on `[0, 1]`);
* `yrows_mean_le`: `∫ G(x - x') dμ_t(z') ≤ 4π R + 1` for `0 ≤ G ≤ |·|^{-2}` and a spatial
  density bounded by `R` (Tonelli; near/far split at radius one);
* `yrows_spatial_le`: the spatial density of `g_t` is bounded on `[0, T]` uniformly in
  `f, φ, N` (in `ℝ≥0∞` form, `∫⁻ g_t(x, v) dv ≤ R`; the route of `farAux_density_le`, with
  Peetre's inequality `yrows_angleBr_rpow_le` copied from `S5Paths/FarFieldAux.lean`, which is
  downstream of this module);
* `yrows_bernstein_union`: absolute row Bernstein (`bernstein_row_conditional`, rev3 L804-809)
  with a union bound over the `N` centres;
* exponent arithmetic: `p ≤ N m²` (`yrows_p_le`, i.e. `a + 2e ≤ 42`), `2N ≤ e^p` for large `N`
  (`yrows_two_mul_le_exp`).
The assembly is `Y_rows_long` in `ActiveAux.lean`.

Differs from the paper: the row bound is applied at the parameter `A + 1`, and the union over the
`2N` rows and columns is absorbed by `2N ≤ e^p`.

All pieces are proved.

Main declarations: `PairEnv.Yik_norm_le`, `yrows_kdiff_le`, `yrows_mean_le`, `yrows_spatial_le`,
`yrows_bernstein_union`, `yrows_p_le`, `yrows_two_mul_le_exp`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric
open scoped ENNReal

/-! ### Exponent arithmetic -/

/-- `e ≤ 153/10 + 12κ` for `β ∈ [1/2, 14/25]` (rev3 L605-606). -/
theorem yrows_eExp_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    eExp β κ ≤ 153 / 10 + 12 * κ := by
  unfold eExp eZero aStar yExp
  have := max_le (a := 21 - 3 * ((42 + 4 * (42 * β - 21)) / 11) / 2)
    (b := (21 + 3 * (42 * β - 21)) / 2) (c := 153 / 10) (by linarith [hβ.1]) (by linarith [hβ.2])
  linarith

/-- `p ≤ N m²`, i.e. `p/(N m²) = L^{a + 2e - 42} ≤ 1` (rev3 L1102-1103: `p/(N m²) ≪ 1`). -/
theorem yrows_p_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    pLong β κ N ≤ (N : ℝ) * mLong β κ N ^ 2 := by
  have hL := lScale_one_le hN
  have hL0 : 0 < lScale N := by linarith
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := (pairtotal_scales β κ hN).2.2.1
  have hm2 : mLong β κ N ^ 2 = lScale N ^ (-(2 * eExp β κ)) := by
    unfold mLong
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    push_cast
    ring
  rw [hNL, hm2, ← Real.rpow_add hL0]
  unfold pLong
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  have h1 := (aZero_bounds hβ).2
  have h2 := yrows_eExp_le (κ := κ) hβ
  unfold aExp
  linarith [hκ.2]

/-- `2N ≤ e^p` for large `N` (`p ≥ N^{1/11}`), so that a union over `2N` rows and columns costs
one unit of the parameter `A`. -/
theorem yrows_two_mul_le_exp {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 ≤ κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 * (N : ℝ) ≤ Real.exp (pLong β κ N) := by
  refine ⟨2 * Nat.factorial 22 + 1, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNr : (1 : ℝ) ≤ N := by
    have := Nat.factorial_pos 22
    exact_mod_cast (by omega : 1 ≤ N)
  have hp : (N : ℝ) ^ (1 / 11 : ℝ) ≤ pLong β κ N := by
    unfold pLong lScale
    rw [← Real.rpow_mul hN0]
    refine Real.rpow_le_rpow_of_exponent_le hNr ?_
    have := (aZero_bounds hβ).1
    unfold aExp
    linarith
  have hx0 : 0 ≤ (N : ℝ) ^ (1 / 11 : ℝ) := Real.rpow_nonneg hN0 _
  have h22 := Real.pow_div_factorial_le_exp _ hx0 22
  have hpow : ((N : ℝ) ^ (1 / 11 : ℝ)) ^ 22 = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_mul_natCast hN0, ← Real.rpow_natCast]
    norm_num
  rw [hpow] at h22
  have hF : (0 : ℝ) < (Nat.factorial 22 : ℝ) := by exact_mod_cast Nat.factorial_pos 22
  have hNF : 2 * (Nat.factorial 22 : ℝ) ≤ N := by
    exact_mod_cast (by omega : 2 * Nat.factorial 22 ≤ N)
  have : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 / (Nat.factorial 22 : ℝ) := by
    rw [le_div_iff₀ hF]
    nlinarith
  exact this.trans (h22.trans (Real.exp_le_exp.2 hp))

/-! ### Deterministic bounds -/

/-- `‖Y_{ik}‖ ≤ N⁻¹ |K_ε - K^m|(x_i - x_k) + |E_t(x_i)|/(N - 1)` (rev3 L1083-1084), `N ≥ 2`. -/
theorem PairEnv.Yik_norm_le (e : PairEnv) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (Zn : Config N)
    (i k : Fin N) :
    ‖e.Yik N t Zn i k‖ ≤
      (N : ℝ)⁻¹ * ‖e.Kε ((Zn i).1 - (Zn k).1) - e.Kmid N ((Zn i).1 - (Zn k).1)‖ +
        ((N : ℝ) - 1)⁻¹ * ‖selfField e.ω e.f t (Zn i).1‖ := by
  unfold PairEnv.Yik
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN0,
    abs_of_nonneg hN1]

/-- `|K_ε - K^m|(y) ≤ |y|^{-2}` and `≤ m^{-2}` for `ε ≤ m` (`eq:core`: `K_ε = K` off `B_ε`;
`K - K^m = (1 - χ(|·|/m)) K` vanishes on `B_m`). -/
theorem yrows_kdiff_le {ω ε C₀ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {m : ℝ}
    (hm : 0 < m) (hεm : ε ≤ m) (y : Pos) :
    ‖Kε y - kernelCut χ Kε m y‖ ≤ ‖y‖ ^ (-(2 : ℝ)) ∧
      ‖Kε y - kernelCut χ Kε m y‖ ≤ (m ^ 2)⁻¹ := by
  have hrw : Kε y - kernelCut χ Kε m y = (1 - χ (‖y‖ / m)) • Kε y := by
    unfold kernelCut
    rw [sub_smul, one_smul]
  rw [hrw]
  by_cases hy : ‖y‖ ≤ m
  · rw [hχ.eq_one _ ((div_le_one hm).2 hy), sub_self, zero_smul, norm_zero]
    exact ⟨Real.rpow_nonneg (norm_nonneg _) _, by positivity⟩
  · push Not at hy
    have hKy : Kε y = coulombKernel ω y := hK.eq_outside y (hεm.trans hy.le)
    have hω1 : |ω| = 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
      rcases hω with rfl | rfl <;> norm_num
    have hnK : ‖Kε y‖ = ‖y‖ ^ (-(2 : ℝ)) := by
      rw [hKy, norm_coulombKernel_eq, hω1, one_mul]
    have h01 : |1 - χ (‖y‖ / m)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hχ.zero_le (‖y‖ / m), hχ.le_one (‖y‖ / m)]
    have h1 : ‖(1 - χ (‖y‖ / m)) • Kε y‖ ≤ ‖y‖ ^ (-(2 : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs, hnK]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) h01
    refine ⟨h1, h1.trans ?_⟩
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le hy.le 2)

/-! ### The mean of a row -/

/-- Peetre's inequality `⟨w⟩^{-n} ≤ (2 + 2D²)^{n/2} ⟨v⟩^{-n}` for `|v - w| ≤ D`, `n ≥ 0` (copy of
`angleBr_rpow_le` of `S5Paths/FarFieldAux.lean`, which is downstream of this module). -/
theorem yrows_angleBr_rpow_le {n : ℝ} (hn : 0 ≤ n) {D : ℝ} (v w : Pos) (h : ‖v - w‖ ≤ D) :
    angleBr w ^ (-n) ≤ Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans h
  set s := Real.sqrt (2 + 2 * D ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hw0 : 0 < angleBr w := Real.sqrt_pos.2 (by positivity)
  have hv0 : 0 < angleBr v := Real.sqrt_pos.2 (by positivity)
  have key : angleBr v ≤ s * angleBr w := by
    unfold angleBr
    rw [hs, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h1 : ‖v‖ ≤ ‖w‖ + D := by
      have := norm_le_norm_add_norm_sub' v w
      linarith
    have h2 : ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * D ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg v) h1 2
      nlinarith [sq_nonneg (‖w‖ - D)]
    nlinarith [sq_nonneg ‖w‖, sq_nonneg D, mul_nonneg (sq_nonneg D) (sq_nonneg ‖w‖)]
  have h3 : angleBr v / s ≤ angleBr w := by rw [div_le_iff₀ hs0]; linarith
  calc angleBr w ^ (-n) ≤ (angleBr v / s) ^ (-n) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
    _ = s ^ n * angleBr v ^ (-n) := by
        rw [Real.div_rpow hv0.le hs0.le, Real.rpow_neg hv0.le, Real.rpow_neg hs0.le]
        field_simp

/-- **Spatial density of `g_t`**: on `[0, T]`, uniformly in `f, φ, N, K_ε`,
`∫ g_t(x, v) dv ≤ R` (as a lower Lebesgue integral, so that no integrability is needed).
Proof (rev3 R3.2.2, L514-540; the route of `farAux_density_le`): `g_t ≤ C W_t = C W ∘ φ_{0,t}`
(`referenceDensity_bounds`); the field is bounded on `[-1, T+1]` (`vp_bounds_long`), so
`|(φ_{0,t} z)_v - v| ≤ D` (`vpLong_char_free_dist_le`); `W ≤ C_W ⟨v⟩^{-n}` and Peetre give
`g_t(x, v) ≤ C' ⟨v⟩^{-n}`, integrable for `n > 3`. -/
theorem yrows_spatial_le :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
      ∀ Kε : Pos → Pos, ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos,
        ∫⁻ v : Pos, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (x, v)) ≤
          ENNReal.ofReal R := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP
  obtain ⟨Cb, α, hCb⟩ := vp_bounds_long ω hP.ω_mem T hP.T_pos W n fin hP.datum
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hP.ω_mem hP.T_pos hP.datum hP.mollifier
    hP.moll_const
  obtain ⟨CW, hCW⟩ := hP.datum.W_decay
  have hn0 : 0 ≤ n := by linarith [hP.datum.n_gt]
  have hT := hP.T_pos
  set Cb' := |Cb| with hCb'
  set D : ℝ := Cb' * (T + 1 - -1) * T with hD
  set I : ℝ := ∫ v : Pos, angleBr v ^ (-n) with hI
  have hint := vpLong_integrable_angleBr_rpow_neg hP.datum.n_gt
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  refine ⟨|Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * I)), by positivity, ?_⟩
  intro f φ N Kε ob hS t ht x
  have hB := hCb f hS.sol hS.init φ hS.char
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  obtain ⟨-, hpos, -, -, -, -, hb, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdisp : ∀ v : Pos, ‖v - (φ 0 t (x, v)).2‖ ≤ D := by
    intro v
    have hE : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ y, ‖selfField ω f τ y‖ ≤ Cb' := fun τ hτ y =>
      (hB.field_le τ hτ y).trans (le_abs_self _)
    have h := vpLong_char_free_dist_le hS.char hE (abs_nonneg _) (by linarith)
      (a := -1) (b := T + 1) (t := t) ⟨by linarith, by linarith⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (x, v)
    have h2 : ‖(φ 0 t (x, v)).2 - v‖ ≤ ‖φ 0 t (x, v) - (x - t • v, v)‖ := by
      have := norm_snd_le (φ 0 t (x, v) - (x - t • v, v))
      simpa using this
    rw [norm_sub_rev]
    refine h2.trans (h.trans ?_)
    rw [hD]
    have : |t| ≤ T := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    exact mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg _) (by linarith))
  have hle : ∀ v : Pos, referenceDensity ϕ Cg W fin φ N t (x, v) ≤
      |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n))) := by
    intro v
    have h1 := hb (x, v)
    have h2 : ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) (x, v)‖ +
        referenceDensity ϕ Cg W fin φ N t (x, v) *
          ‖score (referenceDensity ϕ Cg W fin φ N) t (x, v)‖ ^ 2 ≥ 0 := by
      have := hpos (x, v); positivity
    have h3 : referenceDensity ϕ Cg W fin φ N t (x, v) ≤
        Cr * transportedWeight W φ t (x, v) := by linarith
    have hW := hCW (φ 0 t (x, v))
    have hpe := yrows_angleBr_rpow_le hn0 v (φ 0 t (x, v)).2 (hdisp v)
    have hWn : transportedWeight W φ t (x, v) ≤
        |CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)) := by
      unfold transportedWeight
      refine hW.trans ?_
      have : Real.sqrt (1 + ‖(φ 0 t (x, v)).2‖ ^ 2) ^ (-n) = angleBr (φ 0 t (x, v)).2 ^ (-n) := rfl
      rw [this]
      calc CW * angleBr (φ 0 t (x, v)).2 ^ (-n) ≤ |CW| * angleBr (φ 0 t (x, v)).2 ^ (-n) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpe (abs_nonneg _)
    calc _ ≤ Cr * transportedWeight W φ t (x, v) := h3
      _ ≤ |Cr| * transportedWeight W φ t (x, v) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hP.datum.W_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hWn (abs_nonneg _)
  have hmaj : Integrable fun v : Pos =>
      |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n))) :=
    ((hint.const_mul _).const_mul _).const_mul _
  calc ∫⁻ v : Pos, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (x, v))
      ≤ ∫⁻ v : Pos, ENNReal.ofReal
          (|Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)))) :=
        lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hle v)
    _ = ENNReal.ofReal (∫ v : Pos,
          |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)))) :=
        (ofReal_integral_eq_lintegral_ofReal hmaj (ae_of_all _ fun v => by
          have : 0 ≤ angleBr v ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
          positivity)).symm
    _ = _ := by rw [integral_const_mul, integral_const_mul, integral_const_mul]

/-- **The mean of a row of `|K_ε - K^m|`**: for a probability density `g` with spatial density
`≤ R` and `0 ≤ G ≤ |·|^{-2}`, `∫ G(x - x') g(x', v') dx' dv' ≤ 4π R + 1` (split
`G ≤ 1_{B_1} |·|^{-2} + 1`; Tonelli; `∫_{B_1} |y|^{-2} dy = 4π`). -/
theorem yrows_mean_le {g : Phase → ℝ} (hgm : Measurable g) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (g (x, v)) ≤ ENNReal.ofReal R)
    (hprob : IsProbabilityMeasure (volume.withDensity fun z => ENNReal.ofReal (g z)))
    {G : Pos → ℝ} (hGm : Measurable G) (hG0 : ∀ y, 0 ≤ G y)
    (hG : ∀ y, G y ≤ ‖y‖ ^ (-(2 : ℝ))) (x : Pos) :
    ∫ z', G (x - z'.1) ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
      4 * Real.pi * R + 1 := by
  set μ : Measure Phase := volume.withDensity fun z => ENNReal.ofReal (g z) with hμ
  set Γ : Pos → ℝ := (ball (0 : Pos) 1).indicator (fun y => ‖y‖ ^ (-(2 : ℝ))) with hΓdef
  have hΓint : Integrable Γ :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_rpow_norm_ball (s := 2) (by norm_num) one_pos)
  have hΓval : ∫ y, Γ y = 4 * Real.pi := by
    rw [hΓdef, integral_indicator measurableSet_ball,
      integral_rpow_norm_ball (s := 2) (by norm_num) one_pos]
    norm_num
  have hΓ0 : ∀ y, 0 ≤ Γ y := fun y => by
    rw [hΓdef]
    exact Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) y
  have hΓm : Measurable Γ :=
    ((measurable_norm.pow_const _).indicator measurableSet_ball)
  have hGΓ : ∀ y, G y ≤ Γ y + 1 := by
    intro y
    by_cases hy : ‖y‖ < 1
    · have : Γ y = ‖y‖ ^ (-(2 : ℝ)) := by
        rw [hΓdef, Set.indicator_of_mem (by simpa using hy)]
      rw [this]
      linarith [hG y]
    · push Not at hy
      have h1 : ‖y‖ ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
      linarith [hG y, hΓ0 y]
  have hgm' : Measurable fun z : Phase => ENNReal.ofReal (g z) := ENNReal.measurable_ofReal.comp hgm
  have hΓxm : Measurable fun z : Phase => ENNReal.ofReal (Γ (x - z.1)) :=
    ENNReal.measurable_ofReal.comp (hΓm.comp (measurable_const.sub measurable_fst))
  -- the near part
  have h1 : ∫⁻ z', ENNReal.ofReal (Γ (x - z'.1)) ∂μ ≤
      ENNReal.ofReal R * ENNReal.ofReal (4 * Real.pi) := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hgm' hΓxm, Measure.volume_eq_prod,
      lintegral_prod _ (hgm'.mul hΓxm).aemeasurable]
    have hinner : ∀ x' : Pos, ∫⁻ v' : Pos, ((fun z : Phase => ENNReal.ofReal (g z)) *
        fun z : Phase => ENNReal.ofReal (Γ (x - z.1))) (x', v') =
        (∫⁻ v' : Pos, ENNReal.ofReal (g (x', v'))) * ENNReal.ofReal (Γ (x - x')) := by
      intro x'
      simp only [Pi.mul_apply]
      exact lintegral_mul_const _
        (ENNReal.measurable_ofReal.comp (hgm.comp measurable_prodMk_left))
    simp_rw [hinner]
    calc ∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (g (x', v'))) * ENNReal.ofReal (Γ (x - x'))
        ≤ ∫⁻ x' : Pos, ENNReal.ofReal R * ENNReal.ofReal (Γ (x - x')) :=
          lintegral_mono fun x' => mul_le_mul_left (hR x') _
      _ = ENNReal.ofReal R * ∫⁻ x' : Pos, ENNReal.ofReal (Γ (x - x')) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (hΓm.comp (measurable_const.sub measurable_id)))
      _ = ENNReal.ofReal R * ENNReal.ofReal (4 * Real.pi) := by
          rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (Γ y)) x,
            ← ofReal_integral_eq_lintegral_ofReal hΓint (ae_of_all _ hΓ0), hΓval]
  -- the whole
  have h2 : ∫⁻ z', ENNReal.ofReal (G (x - z'.1)) ∂μ ≤
      ENNReal.ofReal R * ENNReal.ofReal (4 * Real.pi) + 1 := by
    calc ∫⁻ z', ENNReal.ofReal (G (x - z'.1)) ∂μ
        ≤ ∫⁻ z', (ENNReal.ofReal (Γ (x - z'.1)) + 1) ∂μ := by
          refine lintegral_mono fun z' => ?_
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (hΓ0 _) zero_le_one]
          exact ENNReal.ofReal_le_ofReal (hGΓ _)
      _ = ∫⁻ z', ENNReal.ofReal (Γ (x - z'.1)) ∂μ + μ Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]
      _ ≤ _ := by rw [measure_univ]; gcongr
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun z' : Phase => G (x - z'.1))
    (ae_of_all _ fun z' => hG0 _)
    (hGm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable]
  have hne : ENNReal.ofReal R * ENNReal.ofReal (4 * Real.pi) + 1 ≠ ∞ := by
    simp [ENNReal.mul_eq_top]
  refine (ENNReal.toReal_mono hne h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hR0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ### Absolute row Bernstein with a union over the centres -/

/-- **Absolute row Bernstein, all rows** (rev3 L804-809; `bernstein_row_conditional`, A.I6.2):
for `0 ≤ h ≤ b` with row means `≤ M₀`, the probability that some row sum
`∑_{j≠i} h(z_i, z_j)` reaches `2((N-1) M₀ + s b)` is at most `N e^{-s}`. -/
theorem yrows_bernstein_union {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (h : Phase → Phase → ℝ) {b : ℝ} (hb : 0 < b) (hh : Measurable (Function.uncurry h))
    (h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) b) {M₀ : ℝ} (hM : ∀ z, ∫ z', h z z' ∂μ ≤ M₀)
    {s : ℝ} (hs : 0 ≤ s) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ i, 2 * (((N - 1 : ℕ) : ℝ) * M₀ + s * b) ≤
          ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)} ≤
      ENNReal.ofReal (N * Real.exp (-s)) := by
  have hset : {Z : Fin N → Phase | ∃ i, 2 * (((N - 1 : ℕ) : ℝ) * M₀ + s * b) ≤
        ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)} ⊆
      ⋃ i, {Z : Fin N → Phase | 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', h (Z i) z' ∂μ + s * b) ≤
        ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)} := by
    rintro Z ⟨i, hi⟩
    refine Set.mem_iUnion.2 ⟨i, le_trans ?_ hi⟩
    have := hM (Z i)
    have h0' : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine (measure_mono hset).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ i : Fin N, Measure.pi (fun _ : Fin N => μ)
        {Z : Fin N → Phase | 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', h (Z i) z' ∂μ + s * b) ≤
          ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)}
      ≤ ∑ _i : Fin N, ENNReal.ofReal (Real.exp (-s)) :=
        Finset.sum_le_sum fun i _ => bernstein_row_conditional μ i h b hb hh h0 s hs
    _ = ENNReal.ofReal (N * Real.exp (-s)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end CoulombCutoff
