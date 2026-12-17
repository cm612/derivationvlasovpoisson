module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.ParametersAux
public import CoulombCutoff.Long.S2Law.OccupationAux

/-!
# The exponent inequalities `eq:largecost` and the occupation condition (rev3 §2.2)

Realises the parameter inequalities of rev3 §2.2 (`eq:largecost` and the displayed consequences,
L615-644; node B.2.11, R3.2.5) and the validity of the occupation condition `eq:occ` for the
independent characteristics (L656-663; D8, R3.2.6).

* `largecost_inequalities`: with `L = N^{1/42}`, `p = L^a`, `τ = L^{-γ}`, `m = L^{-e}`,
  `M = L^{2y}`, `M_1 = L^{max(a_*, 2y)}`, `A_* = L^{max(0, 9y/10-21/10) + 7κ}`, `ε = N^{-β}`,
  `η = (N ε)^{-1/2}`, for `β ∈ [1/2, 14/25]` and `0 < κ < 10^{-5}`:
  `N τ² m² A_* ≪ p`, `τ³ M/m ≪ p`, `m² M_1/ε ≪ 1`, `τ M A_* ≪ 1`,
  `(N² m³ ε² A_*⁴)⁻¹ ≪ p`, and `m M_1 ≪ η`, `m η ≪ ε`, `N m³ ≪ 1`, `m³/ε² ≪ p`, `p ≤ L^{5.2082}`.
  `A ≪ B` means `A ≲ L^{-c} B` for some `c > 0` (L624-625); since both sides are pure powers of
  `L ≥ 1`, the implicit constant is `1` and the statement holds for all `N ≥ 1`;
  `c` depends on `β, κ` (the paper: "strict inequalities between powers once `κ` is fixed",
  the margin is proportional to `κ`). The exponents are affine on each side of
  `y = 7/3` (L641-643), so the proof is a finite endpoint check (Q12);
* `occupation_prob_le`: for every ball factor `C₁ > 0` and `D > 0` there are `C₂` and `C_D` such
  that the independent characteristics `Z̄_i(t) = φ_{t,0}(Z_i(0))` satisfy `eq:occ`
  (`OccupationCondition β C₁ C₂`) simultaneously for all `t ∈ [0, T]` except on a set of
  `initialLaw`-(outer) measure `≤ C_D N^{-D}`.

Differs from the paper: for `occupation_prob_le` the paper's "we allow any fixed enlargements" is
read as the freedom of `C₁` (any fixed ball factor), with the implicit constant `C₂` depending on
`C₁` and `D`, and failure probability `C_D N^{-D}` for `N ≥ 2` (D6); the set is bounded as an
outer measure (D3); the dyadic `r ∈ [L^{-5}, 2]` of the paper is every real `r` in that range and
the centres are all `(x, v)` (`OccupationCondition`, B.1.12).

Main declarations: `largecost_inequalities`, `occupation_prob_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:largecost` and its consequences** (rev3 L627-644, R3.2.5; B.2.11): see the module
docstring; `≪` is `≤ L^{-c} ·` with a common `c > 0`. -/
theorem largecost_inequalities {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * tauLong β κ N ^ 2 * mLong β κ N ^ 2 * AStarLong β κ N ≤
          lScale N ^ (-c) * pLong β κ N ∧
      tauLong β κ N ^ 3 * MLong β N / mLong β κ N ≤ lScale N ^ (-c) * pLong β κ N ∧
      mLong β κ N ^ 2 * M1Long β N / cutoffScale β N ≤ lScale N ^ (-c) ∧
      tauLong β κ N * MLong β N * AStarLong β κ N ≤ lScale N ^ (-c) ∧
      ((N : ℝ) ^ 2 * mLong β κ N ^ 3 * cutoffScale β N ^ 2 * AStarLong β κ N ^ 4)⁻¹ ≤
          lScale N ^ (-c) * pLong β κ N ∧
      mLong β κ N * M1Long β N ≤ lScale N ^ (-c) * etaScale β N ∧
      mLong β κ N * etaScale β N ≤ lScale N ^ (-c) * cutoffScale β N ∧
      (N : ℝ) * mLong β κ N ^ 3 ≤ lScale N ^ (-c) ∧
      mLong β κ N ^ 3 / cutoffScale β N ^ 2 ≤ lScale N ^ (-c) * pLong β κ N ∧
      pLong β κ N ≤ lScale N ^ (5.2082 : ℝ) := by
  refine ⟨κ / 10, by linarith [hκ.1], fun N hN => ?_⟩
  obtain ⟨hx, hx1, hlN, hlε, hlη, hlM, hlp, hlτ, hlm, hlM1, hlA⟩ := largecost_logs β κ hN
  have H := largecost_exponents hβ hκ
  dsimp only at H
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := H
  set ℓ := Real.log (lScale N) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hεp : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hηp : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hNp hεp) _
  have hMp : 0 < MLong β N := by unfold MLong; positivity
  have hpp : 0 < pLong β κ N := Real.rpow_pos_of_pos hx _
  have htp : 0 < tauLong β κ N := Real.rpow_pos_of_pos hx _
  have hmp : 0 < mLong β κ N := Real.rpow_pos_of_pos hx _
  have hM1p : 0 < M1Long β N := Real.rpow_pos_of_pos hx _
  have hAp : 0 < AStarLong β κ N := Real.rpow_pos_of_pos hx _
  have hcp : 0 < lScale N ^ (-(κ / 10)) := Real.rpow_pos_of_pos hx _
  have hlc : Real.log (lScale N ^ (-(κ / 10))) = -(κ / 10) * ℓ := Real.log_rpow hx _
  have P := fun (E : ℝ) (h : 0 ≤ E) => mul_nonneg h hℓ0
  have hne : ∀ {A : ℝ}, 0 < A → A ≠ 0 := fun h => h.ne'
  have hNe := hNp.ne'
  have hεe := hεp.ne'; have hηe := hηp.ne'; have hMe := hMp.ne'; have hpe := hpp.ne'
  have hte := htp.ne'; have hme := hmp.ne'; have hM1e := hM1p.ne'; have hAe := hAp.ne'
  have hce := hcp.ne'
  have S : ∀ (A B : ℝ), 0 < A → 0 < B → Real.log A ≤ Real.log B → A ≤ B :=
    fun A B hA hB h => (Real.log_le_log_iff hA hB).1 h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine S _ _ (by positivity) (by positivity) ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv, ne_eq, pow_eq_zero_iff,
      mul_eq_zero, inv_eq_zero, hNe, hεe, hηe, hMe, hpe, hte, hme, hM1e, hAe, hce, false_and,
      or_self, not_false_eq_true, OfNat.ofNat_ne_zero, hlc, hlN, hlε, hlη, hlM, hlp, hlτ, hlm,
      hlM1, hlA]
    push_cast
    linarith [P _ (sub_nonneg.2 e1)]
  · refine S _ _ (by positivity) (by positivity) ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv, ne_eq, pow_eq_zero_iff,
      mul_eq_zero, inv_eq_zero, hNe, hεe, hηe, hMe, hpe, hte, hme, hM1e, hAe, hce, false_and,
      or_self, not_false_eq_true, OfNat.ofNat_ne_zero, hlc, hlN, hlε, hlη, hlM, hlp, hlτ, hlm,
      hlM1, hlA]
    push_cast
    linarith [P _ (sub_nonneg.2 e2)]
  · refine S _ _ (by positivity) (by positivity) ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv, ne_eq, pow_eq_zero_iff,
      mul_eq_zero, inv_eq_zero, hNe, hεe, hηe, hMe, hpe, hte, hme, hM1e, hAe, hce, false_and,
      or_self, not_false_eq_true, OfNat.ofNat_ne_zero, hlc, hlN, hlε, hlη, hlM, hlp, hlτ, hlm,
      hlM1, hlA]
    push_cast
    linarith [P _ (sub_nonneg.2 e3)]
  · refine S _ _ (by positivity) (by positivity) ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv, ne_eq, pow_eq_zero_iff,
      mul_eq_zero, inv_eq_zero, hNe, hεe, hηe, hMe, hpe, hte, hme, hM1e, hAe, hce, false_and,
      or_self, not_false_eq_true, OfNat.ofNat_ne_zero, hlc, hlN, hlε, hlη, hlM, hlp, hlτ, hlm,
      hlM1, hlA]
    push_cast
    linarith [P _ (sub_nonneg.2 e4)]
  · refine S _ _ (by positivity) (by positivity) ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv, ne_eq, pow_eq_zero_iff,
      mul_eq_zero, inv_eq_zero, hNe, hεe, hηe, hMe, hpe, hte, hme, hM1e, hAe, hce, false_and,
      or_self, not_false_eq_true, OfNat.ofNat_ne_zero, hlc, hlN, hlε, hlη, hlM, hlp, hlτ, hlm,
      hlM1, hlA]
    push_cast
    linarith [P _ (sub_nonneg.2 e5)]
  · refine S _ _ (by positivity) (by positivity) ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv, ne_eq, pow_eq_zero_iff,
      mul_eq_zero, inv_eq_zero, hNe, hεe, hηe, hMe, hpe, hte, hme, hM1e, hAe, hce, false_and,
      or_self, not_false_eq_true, OfNat.ofNat_ne_zero, hlc, hlN, hlε, hlη, hlM, hlp, hlτ, hlm,
      hlM1, hlA]
    push_cast
    linarith [P _ (sub_nonneg.2 e6)]
  · refine S _ _ (by positivity) (by positivity) ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv, ne_eq, pow_eq_zero_iff,
      mul_eq_zero, inv_eq_zero, hNe, hεe, hηe, hMe, hpe, hte, hme, hM1e, hAe, hce, false_and,
      or_self, not_false_eq_true, OfNat.ofNat_ne_zero, hlc, hlN, hlε, hlη, hlM, hlp, hlτ, hlm,
      hlM1, hlA]
    push_cast
    linarith [P _ (sub_nonneg.2 e7)]
  · refine S _ _ (by positivity) (by positivity) ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv, ne_eq, pow_eq_zero_iff,
      mul_eq_zero, inv_eq_zero, hNe, hεe, hηe, hMe, hpe, hte, hme, hM1e, hAe, hce, false_and,
      or_self, not_false_eq_true, OfNat.ofNat_ne_zero, hlc, hlN, hlε, hlη, hlM, hlp, hlτ, hlm,
      hlM1, hlA]
    push_cast
    linarith [P _ (sub_nonneg.2 e8)]
  · refine S _ _ (by positivity) (by positivity) ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, Real.log_inv, ne_eq, pow_eq_zero_iff,
      mul_eq_zero, inv_eq_zero, hNe, hεe, hηe, hMe, hpe, hte, hme, hM1e, hAe, hce, false_and,
      or_self, not_false_eq_true, OfNat.ofNat_ne_zero, hlc, hlN, hlε, hlη, hlM, hlp, hlτ, hlm,
      hlM1, hlA]
    push_cast
    linarith [P _ (sub_nonneg.2 e9)]
  · rw [lScale] at *
    have := Real.rpow_le_rpow_of_exponent_le hx1 e10
    exact this

/-- **Validity of `eq:occ` for the independent characteristics** (rev3 L656-663, R3.2.6; B.2.11,
D8): for every `C₁, D > 0` there are `C₂, C_D` such that, outside an `initialLaw`-set of outer
measure `≤ C_D N^{-D}`, the points `φ_{t,0}(Z_i(0))` satisfy `OccupationCondition β C₁ C₂` for
all `t ∈ [0, T]` simultaneously. -/
theorem occupation_prob_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25),
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
    ∀ C₁ D : ℝ, 0 < C₁ → 0 < D → ∃ C₂ : ℝ, ∃ CD : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ N : ℕ, 2 ≤ N →
      initialLaw fin N {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T,
          ¬ OccupationCondition β C₁ C₂ (fun i => φ t 0 (Z₀ i))} ≤
        ENNReal.ofReal (CD * (N : ℝ) ^ (-D)) := by
  intro ω hω T hT β hβ W n fin hD C₁ D hC₁ hDpos
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨C, α, hC⟩ := vp_bounds_long ω hω T hT W n fin hD
  -- `f_in ≤ C_f W ≤ C_f |C_W|`
  obtain ⟨Cf, hCf0, hCf⟩ := hD.vpLong_fin_le
  obtain ⟨CW, hCW⟩ := hD.W_decay
  have hWle : ∀ z, W z ≤ |CW| := fun z => by
    have h1 : 1 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) :=
      Real.one_le_sqrt.2 (by nlinarith [norm_nonneg z.2])
    have hs0 : 0 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hs1 : Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [hD.n_gt])
    calc W z ≤ CW * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := hCW z
      _ ≤ |CW| * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      _ ≤ |CW| := mul_le_of_le_one_right (abs_nonneg _) hs1
  have hF : ∀ z, fin z ≤ Cf * |CW| := fun z =>
    (hCf z).trans (mul_le_mul_of_nonneg_left (hWle z) hCf0)
  have : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hD.integrable
        (Filter.Eventually.of_forall fun z => hD.nonneg z), hD.integral_eq_one]
    simp
  obtain ⟨C₂, CD, hmain⟩ := occupation_prob_le_of_bounds hω' hT
    (by linarith [hβ.1] : (0 : ℝ) ≤ β) (by positivity : 0 ≤ Cf * |CW|) hF
    (le_max_right C 0) hC₁ hDpos
  refine ⟨C₂, CD, fun f hf hf0 φ hφ N hN => ?_⟩
  have hB := hC f hf hf0 φ hφ
  have hsub : ∀ τ ∈ Set.Icc 0 T, τ ∈ Set.Icc (-1 : ℝ) (T + 1) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine hmain f hf (fun τ hτ x => (hB.field_le τ (hsub τ hτ) x).trans (le_max_left _ _))
    (Real.toNNReal C) (fun τ hτ => ?_) φ hφ N hN
  apply lipschitzWith_of_nnNorm_fderiv_le
    ((hB.field_contDiff τ (hsub τ hτ)).differentiable (by norm_num))
  intro x
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hB.fderiv_field_le τ (hsub τ hτ) x).trans (Real.le_coe_toNNReal C)

end CoulombCutoff
