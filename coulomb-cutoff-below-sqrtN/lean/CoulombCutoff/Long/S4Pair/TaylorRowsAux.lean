module

public import CoulombCutoff.Long.S4Pair.YRowsAux
public import CoulombCutoff.Long.S4Pair.RowgAux
public import CoulombCutoff.Long.S2Law.LogDerivative
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Long.S3Shift.QuadrowsAux
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# rev3 §4.4: the rows of the split `Y` (pieces of node B.4.11)

Auxiliary to `yfar_row_bound` and `mid_sq_rows` (`TaylorBoundsAux.lean`; rev3 L1293-1305, with
`r = L^{-10}`); no numbered statement is realised here.

* Radial majorants: `trowsNear ρ = 1_{|y| < ρ} |y|^{-2}` (`∫ = 4π ρ`) and
  `trowsFar ρ = 1_{|y| > ρ} |y|^{-4}` (`∫ = 4π/ρ`, polar coordinates `integral_fun_norm_addHaar`);
  `trows_integral_le`: for a spatial density bounded by `R`, `∫ G(x - x') dμ(z') ≤ R ∫ Γ` when
  `0 ≤ G ≤ Γ` (Tonelli, as `yrows_mean_le`).
* Kernel bounds: `|K^r| ≤ (1 + C₀) trowsNear(2r)`, `|K_ε - K^r|² ≤ trowsFar r`,
  `|K^r - K^m| ≤ trowsNear(2r)`, `|K^r - K^m|² ≤ trowsFar m` (`K^r - K^m` vanishes off
  `m < |y| < 2r`, where `K_ε = K`).
* `trows_mean_eq_field`: `∫ Q(x - x') dμ_t(z') = ∫ ρ_{g_t}(y) Q(x - y) dy` (Fubini).
* `trows_signed_union`: signed vector Bernstein for all rows (`row_bernstein_signed_vector`,
  union over the `N` centres).
* `yfar_rows_core` (the body of `YFarStatement`): conditional Bernstein for the centred kernel
  `N⁻¹ ((K_ε - K^r)(x - x') - E^{K_ε - K^r}(x))` (bound `≲ (N r²)⁻¹`, variance `≲ (N² r)⁻¹`)
  at `s = (A + 3) p`, `6N e^{-s} ≤ e^{-Ap}`; `p ≤ N r³` gives a fluctuation `≲_A r`; the mean is
  handled by `field_bias_bound` (`|E_t - (1 - 1/N) E^{K_ε}| ≲ N⁻¹ + ε² ≤ 2r`) and
  `|E^{K^r}| ≤ R (1 + C₀) 8π r`.
* `mid_rows_core` (the body of `MidSqStatement`): `qr_sq_rows_event` for
  `k(z, z') = N⁻¹ |K^r - K^m|(x - x')` with `N³ ‖k‖²_{row,1} ≤ N (8π R r)²`,
  `N² ‖k‖²_{row,2} ≤ 4π R/m`, level `u = L^{1/4} (N r² + 1/m)`; the row sums are `O_A(1)` by
  absolute row Bernstein (`yrows_bernstein_union`, `p ≤ N m²`) at parameter `A + 2`.

Differs from the paper: none in substance; the field comparison is `field_bias_bound`
(rev3 L588-594) and the union over the centres costs `6N ≤ e^{2p}`.

Main declarations: `trowsNear`, `trowsFar`, `trows_integral_le`, `trows_mean_eq_field`,
`trows_signed_union`, `yfar_rows_core`, `mid_rows_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric
open scoped ENNReal

/-! ### Radial majorants -/

/-- `1_{|y| < ρ} |y|^{-2}`. -/
noncomputable def trowsNear (ρ : ℝ) (y : Pos) : ℝ :=
  (ball (0 : Pos) ρ).indicator (fun y => ‖y‖ ^ (-(2 : ℝ))) y

/-- `1_{|y| > ρ} |y|^{-4}`. -/
noncomputable def trowsFar (ρ : ℝ) (y : Pos) : ℝ :=
  (Set.Ioi ρ).indicator (fun s : ℝ => s ^ (-(4 : ℝ))) ‖y‖

theorem trowsNear_nonneg (ρ : ℝ) (y : Pos) : 0 ≤ trowsNear ρ y :=
  Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) y

theorem trowsNear_measurable (ρ : ℝ) : Measurable (trowsNear ρ) :=
  (measurable_norm.pow_const _).indicator measurableSet_ball

theorem trowsNear_integrable {ρ : ℝ} (hρ : 0 < ρ) : Integrable (trowsNear ρ) :=
  (integrable_indicator_iff measurableSet_ball).2
    (integrableOn_rpow_norm_ball (s := 2) (by norm_num) hρ)

/-- `∫ 1_{|y| < ρ} |y|^{-2} dy = 4π ρ`. -/
theorem trowsNear_integral {ρ : ℝ} (hρ : 0 < ρ) : ∫ y, trowsNear ρ y = 4 * Real.pi * ρ := by
  unfold trowsNear
  rw [integral_indicator measurableSet_ball, integral_rpow_norm_ball (s := 2) (by norm_num) hρ]
  norm_num

/-- The value of `trowsNear` inside the ball. -/
theorem trowsNear_of_lt {ρ : ℝ} {y : Pos} (hy : ‖y‖ < ρ) : trowsNear ρ y = ‖y‖ ^ (-(2 : ℝ)) := by
  unfold trowsNear
  rw [Set.indicator_of_mem (by simpa using hy)]

theorem trowsFar_nonneg (ρ : ℝ) (y : Pos) : 0 ≤ trowsFar ρ y := by
  unfold trowsFar
  by_cases h : ‖y‖ ∈ Set.Ioi ρ
  · rw [Set.indicator_of_mem h]; exact Real.rpow_nonneg (norm_nonneg _) _
  · rw [Set.indicator_of_notMem h]

theorem trowsFar_measurable (ρ : ℝ) : Measurable (trowsFar ρ) :=
  ((measurable_id.pow_const _).indicator measurableSet_Ioi).comp measurable_norm

/-- The value of `trowsFar` outside the ball. -/
theorem trowsFar_of_lt {ρ : ℝ} {y : Pos} (hy : ρ < ‖y‖) : trowsFar ρ y = ‖y‖ ^ (-(4 : ℝ)) := by
  unfold trowsFar
  rw [Set.indicator_of_mem (show ‖y‖ ∈ Set.Ioi ρ from hy)]

/-- The radial profile of `trowsFar`: `s² 1_{s > ρ} s^{-4} = 1_{s > ρ} s^{-2}` for `s > 0`. -/
theorem trowsFar_radial {ρ : ℝ} :
    Set.EqOn (fun s : ℝ => s ^ (Module.finrank ℝ Pos - 1) •
        (Set.Ioi ρ).indicator (fun s : ℝ => s ^ (-(4 : ℝ))) s)
      ((Set.Ioi ρ).indicator fun s : ℝ => s ^ (-(2 : ℝ))) (Set.Ioi 0) := by
  intro s hs
  have hs0 : 0 < s := hs
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  by_cases h : s ∈ Set.Ioi ρ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← Real.rpow_natCast,
      ← Real.rpow_add hs0]
    norm_num
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

theorem trowsFar_integrable {ρ : ℝ} (hρ : 0 < ρ) : Integrable (trowsFar ρ) := by
  unfold trowsFar
  refine (integrable_fun_norm_addHaar (volume : Measure Pos)
    (f := (Set.Ioi ρ).indicator fun s : ℝ => s ^ (-(4 : ℝ)))).2 ?_
  refine IntegrableOn.congr_fun ?_ trowsFar_radial.symm measurableSet_Ioi
  have h1 : IntegrableOn (fun s : ℝ => s ^ (-(2 : ℝ))) (Set.Ioi ρ) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hρ
  exact ((integrable_indicator_iff measurableSet_Ioi).2 h1).integrableOn

/-- `∫ 1_{|y| > ρ} |y|^{-4} dy = 4π/ρ` (polar coordinates). -/
theorem trowsFar_integral {ρ : ℝ} (hρ : 0 < ρ) : ∫ y, trowsFar ρ y = 4 * Real.pi * ρ⁻¹ := by
  unfold trowsFar
  have h4 : (volume : Measure Pos).real (ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  rw [integral_fun_norm_addHaar (volume : Measure Pos)
      ((Set.Ioi ρ).indicator fun s : ℝ => s ^ (-(4 : ℝ))),
    setIntegral_congr_fun measurableSet_Ioi trowsFar_radial,
    setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.2 hρ.le,
    integral_Ioi_rpow_of_lt (by norm_num) hρ, h4, finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul]
  norm_num [Real.rpow_neg_one]
  ring

/-! ### Transfer to the spatial density -/

/-- For a phase-space density whose spatial density is bounded by `R` and an integrable
nonnegative `Γ`: `∫⁻ Γ(x - x') dμ(z') ≤ R ∫ Γ` (Tonelli; the near part of `yrows_mean_le`). -/
theorem trows_lintegral_le {g : Phase → ℝ} (hgm : Measurable g) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (g (x, v)) ≤ ENNReal.ofReal R)
    {Γ : Pos → ℝ} (hΓm : Measurable Γ) (hΓ0 : ∀ y, 0 ≤ Γ y) (hΓi : Integrable Γ) (x : Pos) :
    ∫⁻ z', ENNReal.ofReal (Γ (x - z'.1)) ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal (R * ∫ y, Γ y) := by
  have hgm' : Measurable fun z : Phase => ENNReal.ofReal (g z) := ENNReal.measurable_ofReal.comp hgm
  have hΓxm : Measurable fun z : Phase => ENNReal.ofReal (Γ (x - z.1)) :=
    ENNReal.measurable_ofReal.comp (hΓm.comp (measurable_const.sub measurable_fst))
  rw [lintegral_withDensity_eq_lintegral_mul _ hgm' hΓxm, Measure.volume_eq_prod,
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
    _ = ENNReal.ofReal (R * ∫ y, Γ y) := by
        rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (Γ y)) x,
          ← ofReal_integral_eq_lintegral_ofReal hΓi (ae_of_all _ hΓ0),
          ← ENNReal.ofReal_mul hR0]

/-- Real form of `trows_lintegral_le` for `0 ≤ G ≤ Γ`. -/
theorem trows_integral_le {g : Phase → ℝ} (hgm : Measurable g) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (g (x, v)) ≤ ENNReal.ofReal R)
    {Γ : Pos → ℝ} (hΓm : Measurable Γ) (hΓ0 : ∀ y, 0 ≤ Γ y) (hΓi : Integrable Γ)
    {G : Pos → ℝ} (hGm : Measurable G) (hG0 : ∀ y, 0 ≤ G y) (hG : ∀ y, G y ≤ Γ y) (x : Pos) :
    ∫ z', G (x - z'.1) ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤
      R * ∫ y, Γ y := by
  have hGxm : Measurable fun z' : Phase => G (x - z'.1) :=
    hGm.comp (measurable_const.sub measurable_fst)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z' => hG0 _) hGxm.aestronglyMeasurable]
  have hle : ∫⁻ z', ENNReal.ofReal (G (x - z'.1))
      ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) ≤ ENNReal.ofReal (R * ∫ y, Γ y) :=
    (lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (hG _)).trans
      (trows_lintegral_le hgm hR0 hR hΓm hΓ0 hΓi x)
  have hI0 : 0 ≤ R * ∫ y, Γ y := mul_nonneg hR0 (integral_nonneg hΓ0)
  calc _ ≤ (ENNReal.ofReal (R * ∫ y, Γ y)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = _ := ENNReal.toReal_ofReal hI0

/-- **Fubini for a bounded kernel**: `∫ Q(x - x') dμ_t(z') = ∫ ρ_{g_t}(y) Q(x - y) dy`. -/
theorem trows_mean_eq_field {g : ℝ → Phase → ℝ} {t B : ℝ} (hb : GoodRef g t B) {Q : Pos → Pos}
    (hQm : Measurable Q) {CQ : ℝ} (hCQ : ∀ x, ‖Q x‖ ≤ CQ) (x : Pos) :
    ∫ z', Q (x - z'.1) ∂(vlasovMeasure g t) = ∫ y, spatialDensity g t y • Q (x - y) := by
  rw [hb.integral_vlasovMeasure]
  have hI : Integrable (fun z : Phase => g t z • Q (x - z.1)) := by
    refine Integrable.mono' (hb.integrable.mul_const CQ)
      (hb.continuous_g.measurable.aestronglyMeasurable.smul
        (hQm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hb.pos z)]
    exact mul_le_mul_of_nonneg_left (hCQ _) (hb.pos z).le
  rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hI)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [spatialDensity]
  rw [integral_smul_const]

/-! ### Kernel bounds -/

/-- `K^r(-y) = -K^r(y)`. -/
theorem trows_kernelCut_neg {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    (χ : ℝ → ℝ) (r : ℝ) (y : Pos) : kernelCut χ Kε r (-y) = -kernelCut χ Kε r y := by
  unfold kernelCut; rw [norm_neg, hK.odd, smul_neg]

/-- `|K^r(y)| ≤ (1 + C₀⁺) 1_{|y| < 2r} |y|^{-2}`. -/
theorem trows_cut_norm_le {ω ε C₀ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {r : ℝ}
    (hr : 0 < r) (y : Pos) :
    ‖kernelCut χ Kε r y‖ ≤ (1 + max C₀ 0) * trowsNear (2 * r) y := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> norm_num
  have hK' : IsCutoffKernel ω ε (max C₀ 0) Kε :=
    ⟨hK.odd, hK.eq_outside, fun x y =>
      (hK.lipschitz x y).trans (by gcongr; exact le_max_left _ _)⟩
  have hC : 0 ≤ 1 + max C₀ 0 := by have := le_max_right C₀ 0; linarith
  unfold kernelCut
  by_cases hy : ‖y‖ < 2 * r
  · rw [trowsNear_of_lt hy, norm_smul, Real.norm_eq_abs]
    have h1 := cutoffKernel_norm_le_coulomb hω1 hε (le_max_right _ _) hK' y
    rw [norm_coulombKernel_eq, abs_one, one_mul] at h1
    have h01 : |χ (‖y‖ / r)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hχ.zero_le (‖y‖ / r), hχ.le_one (‖y‖ / r)]
    calc |χ (‖y‖ / r)| * ‖Kε y‖ ≤ 1 * ‖Kε y‖ :=
          mul_le_mul_of_nonneg_right h01 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1
  · push Not at hy
    rw [hχ.eq_zero _ (by rw [le_div_iff₀ hr]; linarith), zero_smul, norm_zero]
    exact mul_nonneg hC (trowsNear_nonneg _ _)

/-- `(|y|^{-2})² = |y|^{-4}`. -/
theorem trows_rpow_sq (y : Pos) : (‖y‖ ^ (-(2 : ℝ))) ^ 2 = ‖y‖ ^ (-(4 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- `|K_ε - K^r|² ≤ 1_{|y| > r} |y|^{-4}` (`K_ε - K^r = (1 - χ(|·|/r)) K_ε` vanishes on `B_r`,
`yrows_kdiff_le` outside). -/
theorem trows_far_sq_le {ω ε C₀ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {r : ℝ} (hr : 0 < r)
    (hεr : ε ≤ r) (y : Pos) :
    ‖Kε y - kernelCut χ Kε r y‖ ^ 2 ≤ trowsFar r y := by
  by_cases hy : ‖y‖ ≤ r
  · have : Kε y - kernelCut χ Kε r y = 0 := by
      unfold kernelCut
      rw [hχ.eq_one _ ((div_le_one hr).2 hy), one_smul, sub_self]
    rw [this, norm_zero]; norm_num; exact trowsFar_nonneg _ _
  · push Not at hy
    rw [trowsFar_of_lt hy, ← trows_rpow_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (yrows_kdiff_le hω hK hχ hr hεr y).1 2

/-- `K^r - K^m` vanishes off `m < |y| < 2r`, where it is bounded by `|y|^{-2}`:
`|K^r - K^m| ≤ 1_{|y| < 2r} |y|^{-2}`, `|K^r - K^m|² ≤ 1_{|y| > m} |y|^{-4}` and
`|K^r - K^m| ≤ m^{-2}`. -/
theorem trows_mid_le {ω ε C₀ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {m r : ℝ} (hm : 0 < m)
    (hεm : ε ≤ m) (hmr : m ≤ r) (y : Pos) :
    ‖kernelCut χ Kε r y - kernelCut χ Kε m y‖ ≤ trowsNear (2 * r) y ∧
      ‖kernelCut χ Kε r y - kernelCut χ Kε m y‖ ^ 2 ≤ trowsFar m y ∧
      ‖kernelCut χ Kε r y - kernelCut χ Kε m y‖ ≤ (m ^ 2)⁻¹ := by
  have hr : 0 < r := hm.trans_le hmr
  have hrw : kernelCut χ Kε r y - kernelCut χ Kε m y =
      (χ (‖y‖ / r) - χ (‖y‖ / m)) • Kε y := by
    unfold kernelCut; rw [sub_smul]
  rw [hrw]
  by_cases h1 : ‖y‖ ≤ m
  · rw [hχ.eq_one _ ((div_le_one hr).2 (h1.trans hmr)), hχ.eq_one _ ((div_le_one hm).2 h1),
      sub_self, zero_smul, norm_zero]
    exact ⟨trowsNear_nonneg _ _, by norm_num; exact trowsFar_nonneg _ _, by positivity⟩
  push Not at h1
  by_cases h2 : 2 * r ≤ ‖y‖
  · have hr2 : 2 ≤ ‖y‖ / r := by rw [le_div_iff₀ hr]; linarith
    have hm2 : 2 ≤ ‖y‖ / m := by
      rw [le_div_iff₀ hm]; nlinarith
    rw [hχ.eq_zero _ hr2, hχ.eq_zero _ hm2, sub_self, zero_smul, norm_zero]
    exact ⟨trowsNear_nonneg _ _, by norm_num; exact trowsFar_nonneg _ _, by positivity⟩
  push Not at h2
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> norm_num
  have hKy : ‖Kε y‖ = ‖y‖ ^ (-(2 : ℝ)) := by
    rw [hK.eq_outside y (hεm.trans h1.le), norm_coulombKernel_eq, hω1, one_mul]
  have h01 : |χ (‖y‖ / r) - χ (‖y‖ / m)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hχ.zero_le (‖y‖ / r), hχ.le_one (‖y‖ / r),
      hχ.zero_le (‖y‖ / m), hχ.le_one (‖y‖ / m)]
  have hb : ‖(χ (‖y‖ / r) - χ (‖y‖ / m)) • Kε y‖ ≤ ‖y‖ ^ (-(2 : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, hKy]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) h01
  refine ⟨by rw [trowsNear_of_lt h2]; exact hb, ?_, hb.trans ?_⟩
  · rw [trowsFar_of_lt h1, ← trows_rpow_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  · rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le h1.le 2)

/-! ### Signed Bernstein for all rows -/

/-- **Signed vector Bernstein, all rows** (`row_bernstein_signed_vector` with a union over the
`N` centres): for a centred kernel with coordinates bounded by `b` and variance `≤ v`, some row
sum reaches `√3 (√(2 N v s) + 2bs/3)` with probability `≤ 6N e^{-s}`. -/
theorem trows_signed_union {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (Y : Phase → Phase → Pos) (hY : Measurable (Function.uncurry Y)) {b v : ℝ} (hb : 0 < b)
    (hv : 0 ≤ v) (hcent : ∀ z (j : Fin 3), ∫ z', (Y z z') j ∂μ = 0)
    (hbd : ∀ z z' (j : Fin 3), |(Y z z') j| ≤ b)
    (hvar : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i, Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * b * s) ≤
        ‖∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k)‖} ≤
      ENNReal.ofReal (6 * N * Real.exp (-s)) := by
  have hset : {Z : Fin N → Phase | ∃ i, Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) +
        2 / 3 * b * s) ≤ ‖∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k)‖} ⊆
      ⋃ i, {Z : Fin N → Phase | Real.sqrt 3 * (Real.sqrt (2 * ((Finset.univ.erase i).card * v)
        * s) + 2 / 3 * b * s) ≤ ‖∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k)‖} := by
    rintro Z ⟨i, hi⟩
    refine Set.mem_iUnion.2 ⟨i, le_trans ?_ hi⟩
    have hc : (((Finset.univ.erase i).card : ℕ) : ℝ) ≤ N := by
      have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : 2 * (((Finset.univ.erase i).card : ℕ) * v) * s ≤ 2 * (N * v) * s := by
      have := mul_le_mul_of_nonneg_right hc hv
      have := mul_le_mul_of_nonneg_right this hs
      nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    nlinarith
  refine (measure_mono hset).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ i : Fin N, Measure.pi (fun _ : Fin N => μ)
        {Z : Fin N → Phase | Real.sqrt 3 * (Real.sqrt (2 * ((Finset.univ.erase i).card * v)
          * s) + 2 / 3 * b * s) ≤ ‖∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k)‖}
      ≤ ∑ _i : Fin N, ENNReal.ofReal (6 * Real.exp (-s)) :=
        Finset.sum_le_sum fun i _ => row_bernstein_signed_vector μ i _
          (Finset.notMem_erase i _) Y hY b v hb hv hcent hbd hvar s hs
    _ = ENNReal.ofReal (6 * N * Real.exp (-s)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

/-! ### The far rows: fluctuation -/

/-- **Fluctuation of the far rows** (conditional signed Bernstein, all centres): for a continuous
`Q` with `|Q(y)| ≤ min(|y|^{-2}, r^{-2})` and `|Q|² ≤ 1_{|y| > r} |y|^{-4}`, a probability density
with spatial density `≤ R`, `b ≥ N⁻¹ (r^{-2} + 4πR + 1)` and
`v ≥ 2 N⁻² (R · 4π/r + (4πR + 1)²)`: some centred row
`∑_{k≠i} N⁻¹ (Q(x_i - x_k) - ∫ Q(x_i - x') dμ(z'))` reaches the Bernstein level with probability
`≤ 6N e^{-s}`. The mean is bounded by `4πR + 1` (`yrows_mean_le`), the second moment of `Q` by
`R ∫ 1_{|y|>r} |y|^{-4} = 4πR/r` (`trows_integral_le`). -/
theorem trows_far_fluct {g : Phase → ℝ} (hgm : Measurable g) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (g (x, v)) ≤ ENNReal.ofReal R)
    (hprob : IsProbabilityMeasure (volume.withDensity fun z => ENNReal.ofReal (g z)))
    {Q : Pos → Pos} (hQc : Continuous Q) {r : ℝ} (hr : 0 < r)
    (hQ2 : ∀ y, ‖Q y‖ ≤ ‖y‖ ^ (-(2 : ℝ))) (hQr : ∀ y, ‖Q y‖ ≤ (r ^ 2)⁻¹)
    (hQf : ∀ y, ‖Q y‖ ^ 2 ≤ trowsFar r y) {N : ℕ} (hN : 1 ≤ N) {b v : ℝ}
    (hb : (N : ℝ)⁻¹ * ((r ^ 2)⁻¹ + (4 * Real.pi * R + 1)) ≤ b)
    (hv : 2 * ((N : ℝ)⁻¹) ^ 2 * (R * (4 * Real.pi * r⁻¹) + (4 * Real.pi * R + 1) ^ 2) ≤ v)
    {s : ℝ} (hs : 0 ≤ s) :
    Measure.pi (fun _ : Fin N => volume.withDensity fun z => ENNReal.ofReal (g z))
      {Z | ∃ i, Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * b * s) ≤
        ‖∑ k ∈ Finset.univ.erase i, (N : ℝ)⁻¹ • (Q ((Z i).1 - (Z k).1) -
          ∫ z', Q ((Z i).1 - z'.1) ∂(volume.withDensity fun z => ENNReal.ofReal (g z)))‖} ≤
      ENNReal.ofReal (6 * N * Real.exp (-s)) := by
  set μ : Measure Phase := volume.withDensity fun z => ENNReal.ofReal (g z) with hμ
  set M₀ : ℝ := 4 * Real.pi * R + 1 with hM₀
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hN0.le
  have hM₀0 : 0 ≤ M₀ := by positivity
  set M : Pos → Pos := fun x => ∫ z', Q (x - z'.1) ∂μ with hMdef
  have hQm : Measurable Q := hQc.measurable
  have hMm : Measurable M := by
    have hm : Measurable (fun q : Pos × Phase => Q (q.1 - q.2.1)) :=
      hQm.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hQxm : ∀ x : Pos, Measurable fun z' : Phase => Q (x - z'.1) := fun x =>
    hQm.comp (measurable_const.sub measurable_fst)
  have hQint : ∀ x : Pos, Integrable (fun z' : Phase => Q (x - z'.1)) μ := fun x =>
    Integrable.of_bound (hQxm x).aestronglyMeasurable ((r ^ 2)⁻¹)
      (Filter.Eventually.of_forall fun z' => hQr _)
  have hMb : ∀ x, ‖M x‖ ≤ M₀ := by
    intro x
    refine (norm_integral_le_integral_norm _).trans ?_
    exact yrows_mean_le hgm hR0 hR hprob hQc.norm.measurable (fun y => norm_nonneg _) hQ2 x
  set Y : Phase → Phase → Pos := fun z z' => (N : ℝ)⁻¹ • (Q (z.1 - z'.1) - M z.1) with hY
  have hYm : Measurable (Function.uncurry Y) := by
    have h1 : Measurable (fun q : Phase × Phase => Q (q.1.1 - q.2.1)) :=
      hQm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    have h2 : Measurable (fun q : Phase × Phase => M q.1.1) :=
      hMm.comp (measurable_fst.comp measurable_fst)
    exact (h1.sub h2).const_smul ((N : ℝ)⁻¹)
  have hYn : ∀ z z', ‖Y z z'‖ ≤ (N : ℝ)⁻¹ * ((r ^ 2)⁻¹ + M₀) := by
    intro z z'
    simp only [hY]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv0]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hQr _) (hMb _)))
      hNinv0
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have hcent : ∀ z (j : Fin 3), ∫ z', (Y z z') j ∂μ = 0 := by
    intro z j
    have hint2 : Integrable (fun z' : Phase => Y z z') μ :=
      ((hQint z.1).sub (integrable_const _)).smul (N : ℝ)⁻¹
    have this : ∫ z', (Y z z') j ∂μ = (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ z', Y z z' ∂μ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint2
    rw [this]
    have h0 : ∫ z', Y z z' ∂μ = 0 := by
      show ∫ z', (N : ℝ)⁻¹ • (Q (z.1 - z'.1) - M z.1) ∂μ = 0
      rw [integral_smul, integral_sub (hQint z.1) (integrable_const _), integral_const]
      simp [hMdef]
    rw [h0]; simp
  have hbd : ∀ z z' (j : Fin 3), |(Y z z') j| ≤ b := by
    intro z z' j
    have := PiLp.norm_apply_le (Y z z') j
    rw [Real.norm_eq_abs] at this
    exact this.trans ((hYn z z').trans hb)
  have hvar : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ v := by
    intro z
    have hQ2m : Measurable fun y => ‖Q y‖ ^ 2 := hQc.norm.measurable.pow_const 2
    have hk2 : ∫ z', ‖Q (z.1 - z'.1)‖ ^ 2 ∂μ ≤ R * (4 * Real.pi * r⁻¹) := by
      have := trows_integral_le hgm hR0 hR (trowsFar_measurable r) (trowsFar_nonneg r)
        (trowsFar_integrable hr) hQ2m (fun y => sq_nonneg _) hQf z.1
      rwa [trowsFar_integral hr] at this
    have hintk : Integrable (fun z' : Phase => ‖Q (z.1 - z'.1)‖ ^ 2) μ :=
      Integrable.of_bound (hQ2m.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
        (((r ^ 2)⁻¹) ^ 2) (Filter.Eventually.of_forall fun z' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hQr _) 2)
    have hpt : ∀ z', ‖Y z z'‖ ^ 2 ≤ 2 * ((N : ℝ)⁻¹) ^ 2 * (‖Q (z.1 - z'.1)‖ ^ 2 + M₀ ^ 2) := by
      intro z'
      simp only [hY]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv0, mul_pow]
      have h1 : ‖Q (z.1 - z'.1) - M z.1‖ ≤ ‖Q (z.1 - z'.1)‖ + M₀ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (hMb _))
      have h2 : ‖Q (z.1 - z'.1) - M z.1‖ ^ 2 ≤ (‖Q (z.1 - z'.1)‖ + M₀) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖Q (z.1 - z'.1)‖ + M₀) ^ 2 ≤ 2 * (‖Q (z.1 - z'.1)‖ ^ 2 + M₀ ^ 2) := by
        nlinarith [sq_nonneg (‖Q (z.1 - z'.1)‖ - M₀)]
      have : 0 ≤ ((N : ℝ)⁻¹) ^ 2 := by positivity
      calc ((N : ℝ)⁻¹) ^ 2 * ‖Q (z.1 - z'.1) - M z.1‖ ^ 2
          ≤ ((N : ℝ)⁻¹) ^ 2 * (2 * (‖Q (z.1 - z'.1)‖ ^ 2 + M₀ ^ 2)) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) this
        _ = _ := by ring
    have hint3 : Integrable (fun z' : Phase => 2 * ((N : ℝ)⁻¹) ^ 2 *
        (‖Q (z.1 - z'.1)‖ ^ 2 + M₀ ^ 2)) μ :=
      (hintk.add (integrable_const _)).const_mul _
    calc ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ ∫ z', 2 * ((N : ℝ)⁻¹) ^ 2 *
          (‖Q (z.1 - z'.1)‖ ^ 2 + M₀ ^ 2) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun z' => sq_nonneg ‖Y z z'‖))
          hint3 (Filter.Eventually.of_forall hpt)
      _ = 2 * ((N : ℝ)⁻¹) ^ 2 * (∫ z', ‖Q (z.1 - z'.1)‖ ^ 2 ∂μ + M₀ ^ 2) := by
        rw [integral_const_mul, integral_add hintk (integrable_const _)]
        simp
      _ ≤ 2 * ((N : ℝ)⁻¹) ^ 2 * (R * (4 * Real.pi * r⁻¹) + M₀ ^ 2) := by gcongr
      _ ≤ v := hv
  exact trows_signed_union Y hYm hb0 hv0 hcent hbd hvar hs

/-! ### Exponents -/

/-- The scales at `r = L^{-10}`: `0 < r ≤ 1`, `1 ≤ p`, `p ≤ N r³` (`L^{a} ≤ L^{12}`),
`p ≤ N r²`, `ε ≤ m ≤ r` (`e ≥ 21/2`), `N⁻¹ ≤ r`. -/
theorem trows_scales {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    0 < lScale N ^ (-10 : ℝ) ∧ lScale N ^ (-10 : ℝ) ≤ 1 ∧ 1 ≤ pLong β κ N ∧
    pLong β κ N ≤ (N : ℝ) * (lScale N ^ (-10 : ℝ)) ^ 3 ∧
    pLong β κ N ≤ (N : ℝ) * (lScale N ^ (-10 : ℝ)) ^ 2 ∧
    cutoffScale β N ≤ mLong β κ N ∧ mLong β κ N ≤ lScale N ^ (-10 : ℝ) ∧
    (N : ℝ)⁻¹ ≤ lScale N ^ (-10 : ℝ) := by
  have hL := lScale_one_le hN
  have hL0 : 0 < lScale N := by linarith
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := (pairtotal_scales β κ hN).2.2.1
  have ha := aZero_bounds hβ
  have hr3 : (lScale N ^ (-10 : ℝ)) ^ 3 = lScale N ^ (-30 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hr2 : (lScale N ^ (-10 : ℝ)) ^ 2 = lScale N ^ (-20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hpa : pLong β κ N ≤ lScale N ^ (12 : ℝ) := by
    unfold pLong
    exact Real.rpow_le_rpow_of_exponent_le hL (by unfold aExp; linarith [hκ.2])
  refine ⟨Real.rpow_pos_of_pos hL0 _, Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num),
    Real.one_le_rpow hL (by unfold aExp; linarith [hκ.1]), ?_, ?_,
    cutoffScale_le_mLong hβ hκ hN, ?_, ?_⟩
  · rw [hNL, hr3, ← Real.rpow_add hL0, show (42 : ℝ) + -30 = 12 by norm_num]
    exact hpa
  · rw [hNL, hr2, ← Real.rpow_add hL0]
    exact hpa.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  · unfold mLong
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    unfold eExp eZero yExp
    have := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * (42 * β - 21)) / 2)
    linarith [hβ.1, hκ.1]
  · rw [hNL, ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

/-! ### The far rows (`YFarStatement`) -/

/-- **The far rows** (the body of `YFarStatement` with `r = L^{-10}` written out; rev3 L1294-1295,
B.4.11). With `Q = K_ε - K^r` and `M(x) = ∫ Q(x - x') dμ_t(z')`,
`N⁻¹ ∑_{k≠i} Q(x_i - x_k) = ∑_{k≠i} N⁻¹ (Q(x_i - x_k) - M(x_i)) + (1 - 1/N) M(x_i)`.
The first sum is `≤ C_f r` outside probability `6N e^{-(A+3)p} ≤ e^{-Ap}` (`trows_far_fluct` with
`b = (1 + 4πR + 1)/(N r²)`, `v = 2(4πR + (4πR+1)²)/(N² r)`, `s = (A+3)p`, and `p ≤ N r³`,
`trows_scales`). `M = ∫ ρ_t K_ε(x - ·) - ∫ K^r(x - x') dμ_t` (`trows_mean_eq_field`), with
`|E_t - (1 - 1/N) ∫ ρ_t K_ε(x - ·)| ≤ C (N⁻¹ + ε²) ≤ 2|C| r` (`field_bias_bound`) and
`|∫ K^r(x - x') dμ_t| ≤ R (1 + C₀⁺) ∫ 1_{|y|<2r} |y|^{-2} = 8π R (1 + C₀⁺) r`
(`trows_cut_norm_le`, `trows_integral_le`). -/
theorem yfar_rows_core : PairFixedTimeShift fun N _ _ _ _ _ CA e t Zn =>
    ∀ i, ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
        (e.Kε ((Zn i).1 - (Zn k).1) - e.Kcut (lScale N ^ (-10 : ℝ)) ((Zn i).1 - (Zn k).1)) -
        selfField e.ω e.f t (Zn i).1‖ ≤ CA * lScale N ^ (-10 : ℝ) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨R, hR0, hR⟩ := yrows_spatial_le ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Cbias, hbias⟩ := field_bias_bound hLD C₀
  obtain ⟨Cs, Cd, Cρ, Lρ, hset⟩ := refDensity_setup hLD
  obtain ⟨N₁, hN₁⟩ := yrows_two_mul_le_exp hD.β_mem hD.κ_mem.1.le
  refine ⟨1, one_pos, fun Cb _ σ _ => ⟨0, fun A hA C₁ C₂ _ => ?_⟩⟩
  set M₀ : ℝ := 4 * Real.pi * R + 1 with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set V₀ : ℝ := 2 * (R * (4 * Real.pi) + M₀ ^ 2) with hV₀
  have hV₀0 : 0 ≤ V₀ := by positivity
  set C₀' : ℝ := max C₀ 0 with hC₀'
  have hC₀'0 : 0 ≤ 1 + C₀' := by have := le_max_right C₀ 0; linarith
  set Cf : ℝ := Real.sqrt 3 * (Real.sqrt (2 * V₀ * (A + 3)) + 2 / 3 * (1 + M₀) * (A + 3))
    with hCf
  refine ⟨Cf + 2 * |Cbias| + R * (1 + C₀') * (8 * Real.pi), max N₁ 2,
    fun f φ N Kε ob hS hN t ht => ?_⟩
  have hN1' : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hNpos.le
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  set g := referenceDensity ϕ Cg W fin φ N with hg
  have hGR := (hset f φ hLS N hN2 t ht).1
  have hprob : IsProbabilityMeasure (vlasovMeasure g t) := hGR.isProbabilityMeasure
  have hgm : Measurable (g t) := hGR.continuous_g.measurable
  have hRt := hR f φ N Kε ob hS t ht
  obtain ⟨hr0, hr1, hp1, hpr3, -, hεm, hmr, hNr'⟩ := trows_scales hD.β_mem hD.κ_mem hN1
  set r := lScale N ^ (-10 : ℝ) with hr
  set p := pLong β κ N with hp
  set ε := cutoffScale β N with hε
  have hε0 : 0 < ε := cutoffScale_pos' β hN1
  have hεr : ε ≤ r := hεm.trans hmr
  have hχ := hD.profile
  have hK := hS.kernel
  have hω1 : |ω| = 1 := by
    have := hD.ω_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl <;> norm_num
  obtain ⟨hKm, B, hKB⟩ := cutoffKernel_measurable_bdd hω1 hε0 hK
  set Kr : Pos → Pos := kernelCut χ Kε r with hKr
  set Q : Pos → Pos := fun y => Kε y - Kr y with hQ
  have hKc := hK.continuous
  have hKrc : Continuous Kr :=
    (hχ.contDiff.continuous.comp (continuous_norm.div_const r)).smul hKc
  have hQc : Continuous Q := hKc.sub hKrc
  have hQb := fun y => yrows_kdiff_le hD.ω_mem hK hχ hr0 hεr y
  -- Bernstein
  set s : ℝ := (A + 3) * p with hs
  have hA3 : 0 ≤ A + 3 := by linarith
  have hs0 : 0 ≤ s := mul_nonneg hA3 (by linarith)
  set b : ℝ := (N : ℝ)⁻¹ * (r ^ 2)⁻¹ * (1 + M₀) with hb
  set v : ℝ := ((N : ℝ)⁻¹) ^ 2 * r⁻¹ * V₀ with hv
  have hr2 : 1 ≤ (r ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hr0.le hr1)
  have hri : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 hr1
  have hbb : (N : ℝ)⁻¹ * ((r ^ 2)⁻¹ + (4 * Real.pi * R + 1)) ≤ b := by
    calc (N : ℝ)⁻¹ * ((r ^ 2)⁻¹ + (4 * Real.pi * R + 1))
        ≤ (N : ℝ)⁻¹ * ((r ^ 2)⁻¹ * (1 + M₀)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hNinv0
      _ = b := by rw [hb]; ring
  have hvv : 2 * ((N : ℝ)⁻¹) ^ 2 * (R * (4 * Real.pi * r⁻¹) + (4 * Real.pi * R + 1) ^ 2) ≤ v := by
    have h1 : M₀ ^ 2 ≤ r⁻¹ * M₀ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hri
    have h2 : R * (4 * Real.pi * r⁻¹) + M₀ ^ 2 ≤ r⁻¹ * (R * (4 * Real.pi) + M₀ ^ 2) := by
      nlinarith
    have h3 : 0 ≤ 2 * ((N : ℝ)⁻¹) ^ 2 := by positivity
    calc 2 * ((N : ℝ)⁻¹) ^ 2 * (R * (4 * Real.pi * r⁻¹) + (4 * Real.pi * R + 1) ^ 2)
        ≤ 2 * ((N : ℝ)⁻¹) ^ 2 * (r⁻¹ * (R * (4 * Real.pi) + M₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = v := by rw [hv, hV₀]; ring
  have hEv := trows_far_fluct hgm hR0 hRt hprob hQc hr0 (fun y => (hQb y).1)
    (fun y => (hQb y).2) (trows_far_sq_le hD.ω_mem hK hχ hr0 hεr) hN1 hbb hvv hs0
  -- the Bernstein level is `≤ C_f r`
  have hpN : p * (N : ℝ)⁻¹ ≤ r ^ 3 := by
    rw [mul_inv_le_iff₀ hNpos]; linarith
  have hthr : Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * b * s) ≤ Cf * r := by
    have hr0' : r ≠ 0 := hr0.ne'
    have hN0' : (N : ℝ) ≠ 0 := hNpos.ne'
    have e1 : 2 * (N * v) * s = (2 * V₀ * (A + 3) * r⁻¹) * (p * (N : ℝ)⁻¹) := by
      rw [hv, hs]; field_simp
    have h1 : 2 * (N * v) * s ≤ 2 * V₀ * (A + 3) * r ^ 2 := by
      rw [e1]
      calc (2 * V₀ * (A + 3) * r⁻¹) * (p * (N : ℝ)⁻¹) ≤ (2 * V₀ * (A + 3) * r⁻¹) * r ^ 3 :=
            mul_le_mul_of_nonneg_left hpN (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
              hV₀0) hA3) (inv_nonneg.2 hr0.le))
        _ = 2 * V₀ * (A + 3) * r ^ 2 := by field_simp
    have h2 : Real.sqrt (2 * (N * v) * s) ≤ Real.sqrt (2 * V₀ * (A + 3)) * r := by
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) hV₀0) hA3), Real.sqrt_sq hr0.le]
    have e3 : b * s = ((1 + M₀) * (A + 3) * (r ^ 2)⁻¹) * (p * (N : ℝ)⁻¹) := by
      rw [hb, hs]; ring
    have h3 : b * s ≤ (1 + M₀) * (A + 3) * r := by
      rw [e3]
      calc ((1 + M₀) * (A + 3) * (r ^ 2)⁻¹) * (p * (N : ℝ)⁻¹)
          ≤ ((1 + M₀) * (A + 3) * (r ^ 2)⁻¹) * r ^ 3 :=
            mul_le_mul_of_nonneg_left hpN (mul_nonneg (mul_nonneg (by linarith) hA3)
              (inv_nonneg.2 (by positivity)))
        _ = (1 + M₀) * (A + 3) * r := by field_simp
    have h3' : 2 / 3 * b * s ≤ 2 / 3 * ((1 + M₀) * (A + 3) * r) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    calc Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * b * s)
        ≤ Real.sqrt 3 * (Real.sqrt (2 * V₀ * (A + 3)) * r + 2 / 3 * ((1 + M₀) * (A + 3) * r)) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 h3') hs3
      _ = Cf * r := by rw [hCf]; ring
  -- the probability
  have hprobb : ENNReal.ofReal (6 * N * Real.exp (-s)) ≤
      ENNReal.ofReal (Real.exp (-(A * p))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-s) = Real.exp (-p) * Real.exp (-((A + 2) * p)) := by
      rw [← Real.exp_add]; congr 1; rw [hs]; ring
    have e2 : 2 * (N : ℝ) * Real.exp (-p) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact hN₁ N hN1'
    have h5 := qr_five_exp_le (A := A) hp1
    have h0 := Real.exp_pos (-((A + 2) * p))
    calc 6 * (N : ℝ) * Real.exp (-s)
        = 3 * (2 * (N : ℝ) * Real.exp (-p)) * Real.exp (-((A + 2) * p)) := by rw [e1]; ring
      _ ≤ 3 * 1 * Real.exp (-((A + 2) * p)) := by gcongr
      _ ≤ Real.exp (-(A * p)) := by linarith
  -- integrals of the kernels
  have hKrB : ∀ y, ‖Kr y‖ ≤ B := by
    intro y
    simp only [hKr, kernelCut]
    rw [norm_smul, Real.norm_eq_abs]
    have h01 : |χ (‖y‖ / r)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hχ.zero_le (‖y‖ / r), hχ.le_one (‖y‖ / r)]
    exact (mul_le_of_le_one_left (norm_nonneg _) h01).trans (hKB y)
  have hKint : ∀ x : Pos, Integrable (fun z' : Phase => Kε (x - z'.1)) (vlasovMeasure g t) :=
    fun x => Integrable.of_bound (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun z' => hKB _)
  have hKrint : ∀ x : Pos, Integrable (fun z' : Phase => Kr (x - z'.1)) (vlasovMeasure g t) :=
    fun x => Integrable.of_bound
      (hKrc.measurable.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun z' => hKrB _)
  have hKrI : ∀ x : Pos, ‖∫ z', Kr (x - z'.1) ∂(vlasovMeasure g t)‖ ≤
      R * (1 + C₀') * (8 * Real.pi) * r := by
    intro x
    refine (norm_integral_le_integral_norm _).trans ?_
    have hΓm : Measurable fun y => (1 + C₀') * trowsNear (2 * r) y :=
      measurable_const.mul (trowsNear_measurable _)
    have h := trows_integral_le hgm hR0 hRt hΓm
      (fun y => mul_nonneg hC₀'0 (trowsNear_nonneg _ _))
      ((trowsNear_integrable (by positivity)).const_mul (1 + C₀')) hKrc.norm.measurable
      (fun y => norm_nonneg _) (trows_cut_norm_le hD.ω_mem hK hε0 hχ hr0) x
    rw [integral_const_mul, trowsNear_integral (by positivity)] at h
    refine h.trans (le_of_eq ?_)
    ring
  have hεsq : (N : ℝ)⁻¹ + ε ^ 2 ≤ 2 * r := by
    have : ε ^ 2 ≤ r := by
      have hε1 : ε ≤ 1 := hεr.trans hr1
      nlinarith
    linarith
  -- the deterministic consequence
  unfold ParamExcLong
  refine le_trans (measure_mono ?_) (hEv.trans hprobb)
  rintro Z ⟨-, hnot⟩
  by_contra hcon
  apply hnot
  intro i
  set x := (Z i).1 with hx
  set Mx : Pos := ∫ z', Q (x - z'.1) ∂(vlasovMeasure g t) with hMx
  have hlt : ‖∑ k ∈ Finset.univ.erase i, (N : ℝ)⁻¹ • (Q (x - (Z k).1) - Mx)‖ <
      Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * b * s) :=
    not_le.1 fun h => hcon ⟨i, h⟩
  have hF : (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, Q (x - (Z k).1) =
      ∑ k ∈ Finset.univ.erase i, (N : ℝ)⁻¹ • (Q (x - (Z k).1) - Mx) +
        (1 - (N : ℝ)⁻¹) • Mx := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_sub hN1, Nat.cast_one]
    have : ((N : ℝ) - 1) * (N : ℝ)⁻¹ = 1 - (N : ℝ)⁻¹ := by field_simp
    rw [this]; abel
  have hM : Mx = ∫ z', Kε (x - z'.1) ∂(vlasovMeasure g t) -
      ∫ z', Kr (x - z'.1) ∂(vlasovMeasure g t) := integral_sub (hKint x) (hKrint x)
  have hIK : ∫ z', Kε (x - z'.1) ∂(vlasovMeasure g t) = ∫ y, spatialDensity g t y • Kε (x - y) :=
    trows_mean_eq_field hGR hKm hKB x
  have hb' := hbias f φ hLS N hN2 Kε hK t ht x
  have hbias2 : ‖selfField ω f t x - (1 - (N : ℝ)⁻¹) • ∫ y, spatialDensity g t y • Kε (x - y)‖ ≤
      |Cbias| * (2 * r) :=
    hb'.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hεsq (abs_nonneg _)))
  have hN1le : 0 ≤ 1 - (N : ℝ)⁻¹ := by
    have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hKr2 : ‖(1 - (N : ℝ)⁻¹) • ∫ z', Kr (x - z'.1) ∂(vlasovMeasure g t)‖ ≤
      R * (1 + C₀') * (8 * Real.pi) * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hN1le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hNinv0])).trans (hKrI x)
  show ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, Q (x - (Z k).1) - selfField ω f t x‖ ≤
    (Cf + 2 * |Cbias| + R * (1 + C₀') * (8 * Real.pi)) * r
  rw [hF]
  set F := ∑ k ∈ Finset.univ.erase i, (N : ℝ)⁻¹ • (Q (x - (Z k).1) - Mx) with hFd
  rw [hM, hIK, smul_sub]
  set IK := ∫ y, spatialDensity g t y • Kε (x - y) with hIKd
  set IKr := ∫ z', Kr (x - z'.1) ∂(vlasovMeasure g t) with hIKrd
  have hsplit : F + ((1 - (N : ℝ)⁻¹) • IK - (1 - (N : ℝ)⁻¹) • IKr) - selfField ω f t x =
      F - (selfField ω f t x - (1 - (N : ℝ)⁻¹) • IK) - (1 - (N : ℝ)⁻¹) • IKr := by abel
  rw [hsplit]
  calc ‖F - (selfField ω f t x - (1 - (N : ℝ)⁻¹) • IK) - (1 - (N : ℝ)⁻¹) • IKr‖
      ≤ ‖F‖ + ‖selfField ω f t x - (1 - (N : ℝ)⁻¹) • IK‖ + ‖(1 - (N : ℝ)⁻¹) • IKr‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ Cf * r + |Cbias| * (2 * r) + R * (1 + C₀') * (8 * Real.pi) * r :=
        add_le_add (add_le_add (hlt.le.trans hthr) hbias2) hKr2
    _ = (Cf + 2 * |Cbias| + R * (1 + C₀') * (8 * Real.pi)) * r := by ring

/-! ### The middle rows (`MidSqStatement`) -/

/-- `1_{|y| < ρ} |y|^{-2} ≤ |y|^{-2}`. -/
theorem trowsNear_le (ρ : ℝ) (y : Pos) : trowsNear ρ y ≤ ‖y‖ ^ (-(2 : ℝ)) := by
  unfold trowsNear
  exact Set.indicator_le_self' (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) y

/-- `(N + 2) e^{-(A+2)p} ≤ e^{-Ap}` when `2N ≤ e^p`, `N ≥ 2`, `p ≥ 0`. -/
theorem trows_exp_le {A p N : ℝ} (hp : 0 ≤ p) (hN : 2 ≤ N) (h2N : 2 * N ≤ Real.exp p) :
    (N + 2) * Real.exp (-((A + 2) * p)) ≤ Real.exp (-(A * p)) := by
  have e : Real.exp (-(A * p)) = Real.exp (2 * p) * Real.exp (-((A + 2) * p)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp p ≤ Real.exp (2 * p) := Real.exp_le_exp.2 (by linarith)
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **The middle rows** (the body of `MidSqStatement` with `r = L^{-10}` and the middle row written
out; rev3 L1298-1305, B.4.11). `qr_sq_rows_event` for the symmetric kernel
`k(z, z') = N⁻¹ |K^r - K^m|(x - x')` (`trows_mid_le`, `trows_kernelCut_neg`):
`N ‖k‖_{row,1} ≤ R ∫ 1_{|y|<2r} |y|^{-2} = 8π R r` and
`N² ‖k‖²_{row,2} ≤ R ∫ 1_{|y|>m} |y|^{-4} = 4π R/m` (`trows_lintegral_le`), so
`E = (64π²R² + 4πR)(N r² + 1/m)`; level `u = q⁴ (N r² + 1/m)`, `q = L^{1/16}`. The row sums are
`≤ 2(4πR + 1 + A + 2)` outside probability `N e^{-(A+2)p}` (`yrows_bernstein_union`,
`b = 1/(N m²)`, `p ≤ N m²`), and `18 ⌈(A+2)p⌉ R² ≤ q p ≤ q⁴ N r²` (`p ≤ N r²`). -/
theorem mid_rows_core : PairFixedTimeShift fun N _ _ _ _ _ CA e _ Zn =>
    ∑ i, ((N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
      ‖e.Kcut (lScale N ^ (-10 : ℝ)) ((Zn i).1 - (Zn k).1) - e.Kmid N ((Zn i).1 - (Zn k).1)‖) ^ 2 ≤
      CA * (lScale N ^ (1 / 16 : ℝ)) ^ 4 *
        ((N : ℝ) * (lScale N ^ (-10 : ℝ)) ^ 2 + (mLong e.β e.κ N)⁻¹) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨R, hR0, hR⟩ := yrows_spatial_le ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Cs, Cd, Cρ, Lρ, hset⟩ := refDensity_setup hLD
  obtain ⟨N₁, hN₁⟩ := yrows_two_mul_le_exp hD.β_mem hD.κ_mem.1.le
  set c₀ : ℝ := 1 / 16 with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; norm_num
  refine ⟨1, one_pos, fun Cb _ σ _ => ⟨0, fun A hA C₁ C₂ _ => ?_⟩⟩
  set M₀ : ℝ := 4 * Real.pi * R + 1 with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set Rrow : ℝ := 2 * (M₀ + (A + 2)) with hRrow
  have hRrow0 : 0 ≤ Rrow := by rw [hRrow]; linarith
  set K1 : ℝ := 64 * Real.pi ^ 2 * R ^ 2 + 4 * Real.pi * R with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set Kbig : ℝ := 2 * Real.exp 1 * K1 + 18 * (A + 3) * Rrow ^ 2 + 1 with hKbig
  obtain ⟨Nq, hNq⟩ := eventually_le_lScale_rpow Kbig hc₀0
  refine ⟨2, max (max N₁ Nq) 2, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1', hNq'⟩, -⟩ := hN
  have hN2 : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hNpos.le
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  set g := referenceDensity ϕ Cg W fin φ N with hg
  have hGR := (hset f φ hLS N hN2 t ht).1
  have hprob : IsProbabilityMeasure (vlasovMeasure g t) := hGR.isProbabilityMeasure
  have hgm : Measurable (g t) := hGR.continuous_g.measurable
  have hRt := hR f φ N Kε ob hS t ht
  obtain ⟨hr0, hr1, hp1, -, hpr2, hεm, hmr, -⟩ := trows_scales hD.β_mem hD.κ_mem hN1
  have hpm : pLong β κ N ≤ N * mLong β κ N ^ 2 := yrows_p_le hD.β_mem hD.κ_mem hN1
  have hKq := hNq N hNq'
  set μ := vlasovMeasure g t with hμ
  set r := lScale N ^ (-10 : ℝ) with hr
  set p := pLong β κ N with hp
  set m := mLong β κ N with hm
  set ε := cutoffScale β N with hε
  set L := lScale N with hLd
  set q := L ^ c₀ with hq
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hq1 : 1 ≤ q := Real.one_le_rpow hL1 hc₀0.le
  have hq0 : 0 < q := by linarith
  have hq4 : q ≤ q ^ 4 := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
  have hm0 : 0 < m := mLong_pos' β κ hN1
  have hp0 : 0 ≤ p := by linarith
  have hχ := hD.profile
  have hK := hS.kernel
  have hKc := hK.continuous
  set Kr : Pos → Pos := kernelCut χ Kε r with hKr
  set Km : Pos → Pos := kernelCut χ Kε m with hKm
  have hKrc : Continuous Kr :=
    (hχ.contDiff.continuous.comp (continuous_norm.div_const r)).smul hKc
  have hKmc : Continuous Km :=
    (hχ.contDiff.continuous.comp (continuous_norm.div_const m)).smul hKc
  set G : Pos → ℝ := fun y => ‖Kr y - Km y‖ with hG
  have hGc : Continuous G := (hKrc.sub hKmc).norm
  have hGb := fun y => trows_mid_le hD.ω_mem hK hχ hm0 hεm hmr y
  have hGe : ∀ y, G (-y) = G y := by
    intro y
    simp only [hG, hKr, hKm, trows_kernelCut_neg hK]
    rw [← norm_neg]; congr 1; abel
  -- the kernel `k`
  set Lf : Phase → Phase → ℝ := fun z z' => (N : ℝ)⁻¹ * G (z.1 - z'.1) with hLf
  have hLfm : Measurable (Function.uncurry Lf) :=
    (continuous_const.mul (hGc.comp ((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd)))).measurable
  have hLf0 : ∀ z z', 0 ≤ Lf z z' := fun z z' => mul_nonneg hNinv0 (norm_nonneg _)
  have hLfs : ∀ z z', Lf z z' = Lf z' z := by
    intro z z'
    simp only [hLf]
    rw [← neg_sub z'.1 z.1, hGe]
  -- expectations
  have hrow1 : rowNormOne μ Lf ≤ ENNReal.ofReal (R * ((N : ℝ)⁻¹ * (4 * Real.pi * (2 * r)))) := by
    unfold rowNormOne
    refine iSup_le fun z => ?_
    have hΓm : Measurable fun y => (N : ℝ)⁻¹ * trowsNear (2 * r) y :=
      measurable_const.mul (trowsNear_measurable _)
    have h := trows_lintegral_le hgm hR0 hRt hΓm
      (fun y => mul_nonneg hNinv0 (trowsNear_nonneg _ _))
      ((trowsNear_integrable (by positivity)).const_mul _) z.1
    rw [integral_const_mul, trowsNear_integral (by positivity)] at h
    refine le_trans (lintegral_mono fun z' => ?_) h
    rw [Real.eNorm_of_nonneg (hLf0 z z')]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hGb _).1 hNinv0)
  have hX1 : (N : ℝ≥0∞) * rowNormOne μ Lf ≤ ENNReal.ofReal (8 * Real.pi * R * r) := by
    calc (N : ℝ≥0∞) * rowNormOne μ Lf
        ≤ (N : ℝ≥0∞) * ENNReal.ofReal (R * ((N : ℝ)⁻¹ * (4 * Real.pi * (2 * r)))) := by
          gcongr
      _ = ENNReal.ofReal (8 * Real.pi * R * r) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          field_simp
          ring
  have hrow2 : rowNorm μ Lf ^ 2 ≤
      ENNReal.ofReal (R * (((N : ℝ)⁻¹) ^ 2 * (4 * Real.pi * m⁻¹))) := by
    unfold rowNorm
    rw [ENNReal.iSup_pow]
    refine iSup_le fun z => ?_
    have hΓm : Measurable fun y => ((N : ℝ)⁻¹) ^ 2 * trowsFar m y :=
      measurable_const.mul (trowsFar_measurable _)
    have h := trows_lintegral_le hgm hR0 hRt hΓm
      (fun y => mul_nonneg (by positivity) (trowsFar_nonneg _ _))
      ((trowsFar_integrable hm0).const_mul _) z.1
    rw [integral_const_mul, trowsFar_integral hm0] at h
    have hfm : Measurable fun z' : Phase => Lf z z' :=
      (continuous_const.mul (hGc.comp (continuous_const.sub continuous_fst))).measurable
    refine (eLpNorm_two_sq_le_lintegral_maj (f := fun z' => Lf z z') (M := fun z' => Lf z z')
      hfm.aestronglyMeasurable (fun z' => (abs_of_nonneg (hLf0 z z')).le)).trans
      (le_trans (lintegral_mono fun z' => ?_) h)
    refine ENNReal.ofReal_le_ofReal ?_
    show ((N : ℝ)⁻¹ * G (z.1 - z'.1)) ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 * trowsFar m (z.1 - z'.1)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hGb _).2.1 (by positivity)
  set E : ℝ := K1 * ((N : ℝ) * r ^ 2 + m⁻¹) with hE
  have hE3 : (N : ℝ≥0∞) ^ 3 * rowNormOne μ Lf ^ 2 ≤ ENNReal.ofReal E := by
    refine (qr_cube_le hX1 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ K1 * m⁻¹ := by positivity
    have e : (N : ℝ) * (8 * Real.pi * R * r) ^ 2 = 64 * Real.pi ^ 2 * R ^ 2 * ((N : ℝ) * r ^ 2) := by
      ring
    have h4 : 0 ≤ 4 * Real.pi * R * ((N : ℝ) * r ^ 2) := by positivity
    rw [e, hE, hK1]
    nlinarith
  have hE2 : (N : ℝ≥0∞) ^ 2 * rowNorm μ Lf ^ 2 ≤ ENNReal.ofReal E := by
    calc (N : ℝ≥0∞) ^ 2 * rowNorm μ Lf ^ 2
        ≤ (N : ℝ≥0∞) ^ 2 * ENNReal.ofReal (R * (((N : ℝ)⁻¹) ^ 2 * (4 * Real.pi * m⁻¹))) := by
          gcongr
      _ = ENNReal.ofReal (4 * Real.pi * R * m⁻¹) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal E := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 ≤ 64 * Real.pi ^ 2 * R ^ 2 * m⁻¹ := by positivity
          have h2 : 0 ≤ K1 * ((N : ℝ) * r ^ 2) := by positivity
          rw [hE, hK1]
          nlinarith
  -- the level `u`
  set u : ℝ := q ^ 4 * ((N : ℝ) * r ^ 2 + m⁻¹) with hu
  have hX0 : 0 < (N : ℝ) * r ^ 2 + m⁻¹ := by positivity
  have hu0 : 0 < u := by positivity
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hKe : Kbig = 2 * Real.exp 1 * K1 + 18 * (A + 3) * Rrow ^ 2 + 1 := hKbig
  have hA3 : 0 ≤ 18 * (A + 3) * Rrow ^ 2 := by
    have : 0 ≤ A + 3 := by linarith
    positivity
  have hK1q : 2 * Real.exp 1 * K1 ≤ q := le_trans (by rw [hKe]; linarith) hKq
  have hKrq : 18 * (A + 3) * Rrow ^ 2 ≤ q := le_trans (by rw [hKe]; nlinarith) hKq
  have hrat : 2 * E ≤ Real.exp (-1) * u := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ he1]
    calc 2 * E * Real.exp 1 = (2 * Real.exp 1 * K1) * ((N : ℝ) * r ^ 2 + m⁻¹) := by
          rw [hE]; ring
      _ ≤ q ^ 4 * ((N : ℝ) * r ^ 2 + m⁻¹) :=
          mul_le_mul_of_nonneg_right (hK1q.trans hq4) hX0.le
  set nn : ℕ := ⌈(A + 2) * p⌉₊ with hnn
  have hn_ge : (A + 2) * p ≤ nn := Nat.le_ceil _
  have hn_le : (nn : ℝ) ≤ (A + 3) * p := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (A + 2) * p by
      exact mul_nonneg (by linarith) hp0)
    linarith
  have hn1 : 1 ≤ nn := by
    have hAp := mul_nonneg (show (0 : ℝ) ≤ A by linarith) hp0
    have : (1 : ℝ) ≤ nn := by linarith
    exact_mod_cast this
  have hRb : 18 * (nn : ℝ) * Rrow ^ 2 ≤ u := by
    have hR2 : 0 ≤ Rrow ^ 2 := sq_nonneg _
    calc 18 * (nn : ℝ) * Rrow ^ 2 ≤ 18 * ((A + 3) * p) * Rrow ^ 2 := by gcongr
      _ = (18 * (A + 3) * Rrow ^ 2) * p := by ring
      _ ≤ q * ((N : ℝ) * r ^ 2) := mul_le_mul hKrq hpr2 hp0 hq0.le
      _ ≤ q ^ 4 * ((N : ℝ) * r ^ 2) := mul_le_mul_of_nonneg_right hq4 (by positivity)
      _ ≤ u := by
          rw [hu]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
            (by positivity)
  have Ev := qr_sq_rows_event μ Lf hLfm hLf0 hLfs nn hn1 u hu0 E hE3 hE2 hrat Rrow hRrow0 hRb
  -- the row sums
  set b : ℝ := (N : ℝ)⁻¹ * (m ^ 2)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  set s : ℝ := (A + 2) * p with hs
  have hs0 : 0 ≤ s := mul_nonneg (by linarith) hp0
  have hthr : 2 * (((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * M₀) + s * b) ≤ Rrow := by
    have h1 : ((N - 1 : ℕ) : ℝ) * ((N : ℝ)⁻¹ * M₀) ≤ M₀ := by
      rw [Nat.cast_sub hN1, Nat.cast_one, ← mul_assoc, sub_mul, mul_inv_cancel₀ hNpos.ne',
        one_mul]
      have : 0 ≤ (N : ℝ)⁻¹ * M₀ := by positivity
      linarith
    have h2 : s * b ≤ A + 2 := by
      rw [hs, hb]
      have hNm : 0 < (N : ℝ) * m ^ 2 := by positivity
      calc (A + 2) * p * ((N : ℝ)⁻¹ * (m ^ 2)⁻¹) = (A + 2) * (p / (N * m ^ 2)) := by
            field_simp
        _ ≤ (A + 2) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [div_le_one hNm]; exact hpm
        _ = A + 2 := mul_one _
    rw [hRrow]
    linarith
  have hRowEv := yrows_bernstein_union (μ := μ) (N := N) Lf hb0 hLfm
    (fun z z' => ⟨hLf0 z z', mul_le_mul_of_nonneg_left (hGb _).2.2 hNinv0⟩)
    (M₀ := (N : ℝ)⁻¹ * M₀) (fun z => by
      show ∫ z', (N : ℝ)⁻¹ * G (z.1 - z'.1) ∂μ ≤ (N : ℝ)⁻¹ * M₀
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (yrows_mean_le hgm hR0 hRt hprob hGc.measurable
        (fun y => norm_nonneg _) (fun y => (hGb y).1.trans (trowsNear_le _ _)) z.1) hNinv0)
    hs0
  -- the exceptional set
  unfold ParamExcLong
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hRowEv Ev).trans ?_))
  · rintro Z ⟨-, hnot⟩
    by_cases hrows : ∀ a, ∑ b ∈ Finset.univ.erase a, Lf (Z a) (Z b) ≤ Rrow
    · right
      refine ⟨hrows, ?_⟩
      by_contra hsm
      push Not at hsm
      apply hnot
      have hrw : ∀ i, (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
          ‖Kr ((Z i).1 - (Z k).1) - Km ((Z i).1 - (Z k).1)‖ =
          ∑ k ∈ Finset.univ.erase i, Lf (Z i) (Z k) := fun i => by
        rw [Finset.mul_sum]
      show ∑ i, ((N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
          ‖Kr ((Z i).1 - (Z k).1) - Km ((Z i).1 - (Z k).1)‖) ^ 2 ≤
        2 * q ^ 4 * ((N : ℝ) * r ^ 2 + m⁻¹)
      simp only [hrw]
      calc ∑ i, (∑ k ∈ Finset.univ.erase i, Lf (Z i) (Z k)) ^ 2 ≤ 2 * u := hsm
        _ = 2 * q ^ 4 * ((N : ℝ) * r ^ 2 + m⁻¹) := by rw [hu]; ring
    · left
      push Not at hrows
      obtain ⟨a, ha⟩ := hrows
      exact ⟨a, hthr.trans ha.le⟩
  · have hnexp : ENNReal.ofReal (Real.exp (-(nn : ℝ))) ≤ ENNReal.ofReal (Real.exp (-s)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by rw [hs]; linarith))
    have hfin := trows_exp_le (A := A) hp0 hNr (hN₁ N hN1')
    calc ENNReal.ofReal (N * Real.exp (-s)) + 2 * ENNReal.ofReal (Real.exp (-(nn : ℝ)))
        ≤ ENNReal.ofReal (N * Real.exp (-s)) + 2 * ENNReal.ofReal (Real.exp (-s)) := by gcongr
      _ = ENNReal.ofReal ((N + 2) * Real.exp (-s)) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (Real.exp (-(A * p))) := ENNReal.ofReal_le_ofReal hfin

end CoulombCutoff
