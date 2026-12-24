module

public import VPFPChaos.Remark3.MomentRest

/-! # Integral inequality for the truncated tenth moment (Remark 3, L307-308)

Proof of `mR_integral_ineq`: spatial cut-offs, smooth approximation of the test functions, and the
limits `n → ∞` (approximation) and `k → ∞` (cut-off removal). Statements are copied verbatim from
`harness/blueprint/lean/Remark3.lean`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open CoulombCutoff
open scoped NNReal ENNReal

namespace VPFPChaos.Remark3


/-- The one-dimensional bump: `1` on `[-1,1]`, `0` outside `(-4,4)`. -/
noncomputable def cutBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

/-- Spatial cut-off `χ_L(x) = cutBump(‖x‖² / L²)`: `1` for `‖x‖ ≤ L`, `0` for `‖x‖ ≥ 2L`. -/
noncomputable def cutFn (L : ℝ) (x : Pos) : ℝ := cutBump (‖x‖ ^ 2 / L ^ 2)

/-- Auxiliary lemma `cutFn_contDiff` for the proof of `mR_integral_ineq`. -/
lemma cutFn_contDiff (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutFn L) := by
  unfold cutFn
  exact (cutBump.contDiff (n := ⊤)).comp (((contDiff_norm_sq ℝ).div_const (L ^ 2)))

/-- Auxiliary lemma `cutFn_nonneg` for the proof of `mR_integral_ineq`. -/
lemma cutFn_nonneg (L : ℝ) (x : Pos) : 0 ≤ cutFn L x := cutBump.nonneg

/-- Auxiliary lemma `cutFn_le_one` for the proof of `mR_integral_ineq`. -/
lemma cutFn_le_one (L : ℝ) (x : Pos) : cutFn L x ≤ 1 := cutBump.le_one

/-- Auxiliary lemma `cutFn_one` for the proof of `mR_integral_ineq`. -/
lemma cutFn_one {L : ℝ} (hL : 0 < L) {x : Pos} (hx : ‖x‖ ≤ L) : cutFn L x = 1 := by
  unfold cutFn
  apply cutBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖x‖ ^ 2 ≤ L ^ 2 := by nlinarith [norm_nonneg x]
  rw [div_le_iff₀ (by positivity)]
  simpa [cutBump] using (show ‖x‖ ^ 2 ≤ 1 * L ^ 2 by linarith)

/-- Auxiliary lemma `cutFn_eventually_zero` for the proof of `mR_integral_ineq`. -/
lemma cutFn_eventually_zero {L : ℝ} (hL : 0 < L) {x : Pos} (hx : 2 * L < ‖x‖) :
    ∀ᶠ w in 𝓝 x, cutFn L w = 0 := by
  have hc : Continuous fun w : Pos => ‖w‖ ^ 2 / L ^ 2 := by fun_prop
  have h4 : (4 : ℝ) < ‖x‖ ^ 2 / L ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg x]
  filter_upwards [hc.continuousAt.tendsto.eventually_const_lt h4] with w hw
  unfold cutFn
  apply cutBump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hw.le

/-- Auxiliary lemma `cutFn_zero_of` for the proof of `mR_integral_ineq`. -/
lemma cutFn_zero_of {L : ℝ} (hL : 0 < L) {x : Pos} (hx : 2 * L ≤ ‖x‖) : cutFn L x = 0 := by
  unfold cutFn
  apply cutBump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hr : cutBump.rOut = 4 := rfl
  rw [le_div_iff₀ (by positivity), hr]
  nlinarith [norm_nonneg x]


/-- Gradient bound for the cut-off: `‖∇χ_L(x)‖ ≤ 4K/L` when `|cutBump'| ≤ K`. -/
lemma cutFn_grad_norm {L : ℝ} (hL : 0 < L) {K : ℝ} (hK : ∀ s, |deriv cutBump s| ≤ K) (x : Pos) :
    ‖gradient (cutFn L) x‖ ≤ 4 * K / L := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  by_cases hx : 2 * L < ‖x‖
  · rw [gradient_zero_of_eventually (cutFn L) x (cutFn_eventually_zero hL hx), norm_zero]
    positivity
  push_neg at hx
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  have hd : Differentiable ℝ cutBump := cutBump.contDiff (n := 1) |>.differentiable (by norm_num)
  have hfun : cutFn L = cutBump ∘ (fun y : Pos => (L ^ 2)⁻¹ * ‖y‖ ^ 2) := by
    funext y
    simp only [Function.comp, cutFn, div_eq_inv_mul]
  have h0 := (hasFDerivAt_id x).norm_sq
  have h1 := h0.const_mul ((L ^ 2)⁻¹)
  have h2 := (hd.differentiableAt (x := (L ^ 2)⁻¹ * ‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x h1
  have h3 : fderiv ℝ (cutBump ∘ fun y : Pos => (L ^ 2)⁻¹ * ‖y‖ ^ 2) x = _ := h2.fderiv
  rw [hfun, h3]
  have hB : ‖(innerSL ℝ (id x)).comp (ContinuousLinearMap.id ℝ Pos)‖ ≤ ‖x‖ := by
    calc _ ≤ ‖innerSL ℝ (id x)‖ * ‖ContinuousLinearMap.id ℝ Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖x‖ := by simp [innerSL_apply_norm]
  have hc := hK ((L ^ 2)⁻¹ * ‖x‖ ^ 2)
  have hnormA : ‖(L ^ 2)⁻¹ • ((2 : ℕ) • (innerSL ℝ (id x)).comp (ContinuousLinearMap.id ℝ Pos))‖
      ≤ (L ^ 2)⁻¹ * (2 * ‖x‖) := by
    rw [norm_smul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (L ^ 2)⁻¹)]
    have h2 : ‖((2 : ℕ) : ℝ)‖ = 2 := by norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)
  rw [norm_smul, Real.norm_eq_abs]
  have hL2 : 0 ≤ (L ^ 2)⁻¹ * (2 * ‖x‖) := by positivity
  calc |deriv cutBump ((L ^ 2)⁻¹ * ‖x‖ ^ 2)| * _ ≤ K * ((L ^ 2)⁻¹ * (2 * ‖x‖)) :=
        mul_le_mul hc hnormA (norm_nonneg _) hK0
    _ ≤ K * ((L ^ 2)⁻¹ * (2 * (2 * L))) := by gcongr
    _ = 4 * K / L := by field_simp; ring

/-- The derivative of the bump is bounded. -/
lemma cutBump_deriv_bdd : ∃ K : ℝ, ∀ s, |deriv cutBump s| ≤ K := by
  have hcont : Continuous (deriv cutBump) :=
    (cutBump.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv cutBump) := cutBump.hasCompactSupport.deriv
  obtain ⟨K, hK⟩ := hcont.bounded_above_of_compact_support hsupp
  exact ⟨K, fun s => by simpa [Real.norm_eq_abs] using hK s⟩

/-- Uniform gradient bound for the cut-off `χ_L`: `‖∇χ_L(x)‖ ≤ C / L` for `L > 0`. -/
lemma cutFn_grad_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ x : Pos, ‖gradient (cutFn L) x‖ ≤ C / L := by
  obtain ⟨K, hK⟩ := cutBump_deriv_bdd
  refine ⟨4 * max K 0, by positivity, fun L hL x => ?_⟩
  exact cutFn_grad_norm hL (K := max K 0) (fun s => (hK s).trans (le_max_left _ _)) x

/-- The torus cell lies in the ball of radius `2`. -/
lemma torus_cell_norm_le {x : Pos} (hx : x ∈ Geometry.cell Geometry.torus) : ‖x‖ ≤ 2 := by
  have hx' : ∀ i, 0 ≤ x i ∧ x i < 1 := hx
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  rw [Fin.sum_univ_three]
  have h : ∀ i, ‖x i‖ ^ 2 ≤ 1 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hx' i]
  nlinarith [h 0, h 1, h 2]

/-- `c(v) = R^10 - ‖v‖^10` is smooth. -/
lemma contDiff_cVel (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => R ^ 10 - ‖v‖ ^ 10) := by
  refine contDiff_const.sub ?_
  have e : (fun x : Pos => ‖x‖ ^ 10) = fun x => (‖x‖ ^ 2) ^ 5 := funext norm10_eq
  rw [e]
  exact ((contDiff_norm_sq ℝ).pow 5)

/-- The test `Φ(R^10 - ‖v‖^10)` vanishes for `‖v‖ > R` (with `0 ≤ R`). -/
lemma phiTest_zero_of_gt {Φ : ℝ → ℝ} (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0) {R : ℝ} (hR : 0 ≤ R) {v : Pos}
    (hv : R < ‖v‖) : Φ (R ^ 10 - ‖v‖ ^ 10) = 0 := by
  apply hΦ0
  have : R ^ 10 ≤ ‖v‖ ^ 10 := pow_le_pow_left₀ hR hv.le 10
  linarith

/-- The whole-space test `χ_L(x) Φ(R^10 - ‖v‖^10)` is a phase test. -/
lemma isPhaseTest_cut {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0)
    {L : ℝ} (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R) :
    IsPhaseTest Geometry.whole (fun z : Phase => cutFn L z.1 * Φ (R ^ 10 - ‖z.2‖ ^ 10)) := by
  refine ⟨?_, ?_, ⟨R, fun z hz => ?_⟩, fun _ => ⟨2 * L, fun z hz => ?_⟩⟩
  · exact ((cutFn_contDiff L).comp contDiff_fst).mul
      (hΦc.comp (contDiff_cVel R |>.comp contDiff_snd))
  · intro z y hy
    have : y = 0 := hy
    subst this
    simp
  · simp only
    rw [phiTest_zero_of_gt hΦ0 hR hz, mul_zero]
  · simp only
    rw [cutFn_zero_of hL (by linarith), zero_mul]

/-- The torus test `Φ(R^10 - ‖v‖^10)` (no spatial cut-off) is a phase test. -/
lemma isPhaseTest_torus {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0)
    {R : ℝ} (hR : 0 ≤ R) :
    IsPhaseTest Geometry.torus (fun z : Phase => Φ (R ^ 10 - ‖z.2‖ ^ 10)) := by
  refine ⟨?_, ?_, ⟨R, fun z hz => ?_⟩, fun h => by cases h⟩
  · exact hΦc.comp ((contDiff_cVel R).comp contDiff_snd)
  · intro z y _
    rfl
  · exact phiTest_zero_of_gt hΦ0 hR hz

/-- `pdeOp` vanishes at points where the whole-space test is locally zero in `x`. -/
lemma pdeOp_cut_zero {I : Interaction} {Φ : ℝ → ℝ} {L R : ℝ} (hL : 0 < L) (E : Pos → Pos)
    (z : Phase) (hx : 2 * L < ‖z.1‖) :
    pdeOp I E (fun w : Phase => cutFn L w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z = 0 := by
  unfold pdeOp
  have h1 : gradient (fun x => cutFn L x * Φ (R ^ 10 - ‖z.2‖ ^ 10)) z.1 = 0 := by
    apply gradient_zero_of_eventually
    filter_upwards [cutFn_eventually_zero hL hx] with w hw
    simp [hw]
  have h2 : (fun v : Pos => cutFn L z.1 * Φ (R ^ 10 - ‖v‖ ^ 10)) = fun _ => 0 := by
    funext v
    rw [cutFn_zero_of hL (by linarith), zero_mul]
  have h3 : gradient (fun v => cutFn L z.1 * Φ (R ^ 10 - ‖v‖ ^ 10)) z.2 = 0 := by
    rw [h2]
    apply gradient_zero_of_eventually
    exact Filter.Eventually.of_forall fun _ => rfl
  have h4 : Laplacian.laplacian (fun v : Pos => cutFn L z.1 * Φ (R ^ 10 - ‖v‖ ^ 10)) z.2 = 0 := by
    rw [h2]
    apply laplacian_zero_of_eventually
    exact Filter.Eventually.of_forall fun _ => rfl
  simp only [h1, h3, h4, inner_zero_right, mul_zero, add_zero, zero_add]

/-- Uniform cell bound for the field: `∫_cell |E_τ| j ≤ C J + C ∫_cell j` for `0 ≤ j ≤ J` and a density of mass `≤ 1`. -/
lemma field_cell_bound (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ → Phase → ℝ) (τ : ℝ),
    Measurable (h τ) → (∀ z, 0 ≤ h τ z) → ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 →
    ∀ J : ℝ, 0 ≤ J → ∀ j : Pos → ℝ≥0∞, Measurable j → (∀ x, j x ≤ ENNReal.ofReal J) →
    ∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ * j x ≤
      ENNReal.ofReal (C * J) + ENNReal.ofReal C * ∫⁻ x in I.geom.cell, j x := by
  obtain ⟨CK, hCK0, hCK⟩ := kernel_test_bound I
  refine ⟨4 * CK, by linarith, fun h τ hq hq0 hmass J hJ j hj hjJ => ?_⟩
  have hρm : Measurable (rhoOf (h τ)) := measurable_rhoOf hq
  have hρ0 : ∀ y, 0 ≤ rhoOf (h τ) y := fun y => integral_nonneg fun v => hq0 _
  have hM : ∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf (h τ) y) ≤ 1 := by
    calc ∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf (h τ) y)
        ≤ ∫⁻ y in I.geom.cell, ∫⁻ v, ENNReal.ofReal (h τ (y, v)) :=
          lintegral_mono fun y => ofReal_integral_le_lintegral_nonneg (fun v => h τ (y, v)) (fun v => hq0 _)
      _ = ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) :=
          (lintegral_prod_cell I.geom.cell _ (ENNReal.measurable_ofReal.comp hq)).symm
      _ ≤ 1 := hmass
  have e1 : ENNReal.ofReal (CK * (1 / 2) * J) ≤ ENNReal.ofReal (4 * CK * J) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have e2 : ENNReal.ofReal (CK * ((1 / 2 : ℝ)⁻¹) ^ 2) = ENNReal.ofReal (4 * CK) := by
    congr 1
    norm_num
    ring
  calc ∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ * j x
      = ∫⁻ x in I.geom.cell, ‖kconv I (rhoOf (h τ)) x‖ₑ * j x := rfl
    _ ≤ ∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf (h τ) y) *
          ∫⁻ x in I.geom.cell, ‖I.K (x - y)‖ₑ * j x :=
        field_tonelli I (rhoOf (h τ)) hρm hρ0 j hj
    _ ≤ ∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf (h τ) y) *
          (ENNReal.ofReal (CK * (1 / 2) * J) + ENNReal.ofReal (CK * ((1 / 2 : ℝ)⁻¹) ^ 2) *
            ∫⁻ x in I.geom.cell, j x) :=
        lintegral_mono fun y => by gcongr; exact hCK (1 / 2) (by norm_num) le_rfl j hj J hJ hjJ y
    _ = (∫⁻ y in I.geom.cell, ENNReal.ofReal (rhoOf (h τ) y)) *
          (ENNReal.ofReal (CK * (1 / 2) * J) + ENNReal.ofReal (CK * ((1 / 2 : ℝ)⁻¹) ^ 2) *
            ∫⁻ x in I.geom.cell, j x) :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hρm)
    _ ≤ 1 * (ENNReal.ofReal (CK * (1 / 2) * J) + ENNReal.ofReal (CK * ((1 / 2 : ℝ)⁻¹) ^ 2) *
            ∫⁻ x in I.geom.cell, j x) := by gcongr
    _ = ENNReal.ofReal (CK * (1 / 2) * J) + ENNReal.ofReal (4 * CK) * ∫⁻ x in I.geom.cell, j x := by
        rw [one_mul, e2]
    _ ≤ ENNReal.ofReal (4 * CK * J) + ENNReal.ofReal (4 * CK) * ∫⁻ x in I.geom.cell, j x := by
        gcongr

/-- Pointwise weighted lower bound for `pdeOp` of the cut-off test, with `Θv ≥ 0`. -/
lemma pdeOp_weighted_lb (I : Interaction) {R : ℝ} (hR : 0 ≤ R) {Φ : ℝ → ℝ} (E : Pos → Pos)
    {χ : Pos → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0)
    (hΦ1 : ∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1) (hΦ2 : ∀ s, 0 ≤ iteratedDeriv 2 Φ s)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    {g ρ : ℝ} (hg : ∀ x, ‖gradient χ x‖ ≤ g)
    (hρ : ∀ z : Phase, z ∈ I.geom.domain → ρ < ‖z.1‖ →
      pdeOp I E (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z = 0)
    (z : Phase) (hzD : z ∈ I.geom.domain) {Θv : ℝ} (hΘv : 0 ≤ Θv) :
    -((if ‖z.1‖ ≤ ρ then (if ‖z.2‖ < R then R ^ 11 * g + 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8
        else 0) else 0) * Θv)
      ≤ pdeOp I E (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z * Θv := by
  by_cases hz1 : ‖z.1‖ ≤ ρ
  · have hp := pdeOp_lower I R hR Φ E χ hΦ hΦ0 hΦ1 hΦ2 hχ hχ0 hχ1 z
    have key : -((if ‖z.2‖ < R then R ^ 11 * g + 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8
        else 0)) ≤ pdeOp I E (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z := by
      refine le_trans ?_ hp
      have hgr : ‖gradient χ z.1‖ ≤ g := hg z.1
      split_ifs with hv
      · have hR11 : 0 ≤ R ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_left hgr hR11
        linarith
      · exact le_rfl
    rw [if_pos hz1, ← neg_mul]
    exact mul_le_mul_of_nonneg_right key hΘv
  · rw [if_neg hz1, hρ z hzD (lt_of_not_ge hz1)]
    simp

/-- `pdeOp` of the test `χ(x) Φ(R^10 - ‖v‖^10)` vanishes for `‖v‖ > R`. -/
lemma pdeOp_zero_of_gt_R (I : Interaction) {Φ : ℝ → ℝ} (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0) {R : ℝ} (hR : 0 ≤ R)
    (χ : Pos → ℝ) (E : Pos → Pos) (z : Phase) (hv : R < ‖z.2‖) :
    pdeOp I E (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z = 0 := by
  have hΦz : Φ (R ^ 10 - ‖z.2‖ ^ 10) = 0 := phiTest_zero_of_gt hΦ0 hR hv
  have hx : gradient (fun x : Pos => χ x * Φ (R ^ 10 - ‖z.2‖ ^ 10)) z.1 = 0 := by
    have hfun : (fun x : Pos => χ x * Φ (R ^ 10 - ‖z.2‖ ^ 10)) = fun _ => 0 := by
      funext x
      rw [hΦz, mul_zero]
    rw [hfun]
    exact gradient_zero_of_eventually _ _ (Filter.Eventually.of_forall fun _ => rfl)
  have hvev : ∀ᶠ v in 𝓝 z.2, (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) (z.1, v) = 0 := by
    filter_upwards [(continuous_norm.tendsto z.2).eventually (lt_mem_nhds hv)] with v hvv
    rw [phiTest_zero_of_gt hΦ0 hR hvv, mul_zero]
  have hgv : gradient (fun v : Pos => (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) (z.1, v)) z.2 = 0 :=
    gradient_zero_of_eventually _ _ hvev
  have hlv : Laplacian.laplacian (fun v : Pos => (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) (z.1, v))
      z.2 = 0 :=
    laplacian_zero_of_eventually _ _ hvev
  unfold pdeOp
  simp only [hx, hgv, hlv, inner_zero_right, mul_zero, add_zero]

/-- Continuity of the `x`-gradient of a smooth phase function (swap of `continuous_gradient_partial_v`). -/
lemma continuous_gradient_partial_x (b : Phase → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    Continuous fun z : Phase => gradient (fun x : Pos => b (x, z.2)) z.1 := by
  have hb' : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase => b (p.2, p.1)) :=
    hb.comp (contDiff_snd.prodMk contDiff_fst)
  have h := (continuous_gradient_partial_v _ hb').comp (continuous_snd.prodMk continuous_fst)
  exact h

/-- Continuity of the `v`-Laplacian of `χ(x) Φ(R^10 - |v|^10)`, in `z = (x,v)`. -/
lemma continuous_lap_cut {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ (⊤ : ℕ∞) Φ) {χ : Pos → ℝ} (hχ : Continuous χ)
    (R : ℝ) :
    Continuous fun z : Phase => Laplacian.laplacian (fun v : Pos => χ z.1 * Φ (R ^ 10 - ‖v‖ ^ 10)) z.2 := by
  have hc := contDiff_cVel R
  have hD1 : ContDiff ℝ (⊤ : ℕ∞) (deriv Φ) := (contDiff_infty_iff_deriv.1 hΦc).2
  have hD2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv Φ)) := (contDiff_infty_iff_deriv.1 hD1).2
  have hfc : ∀ i : Fin (Module.finrank ℝ Pos), Continuous fun v : Pos =>
      fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) v (stdOrthonormalBasis ℝ Pos i) := fun i =>
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have e : (fun z : Phase => Laplacian.laplacian (fun v : Pos => χ z.1 * Φ (R ^ 10 - ‖v‖ ^ 10)) z.2)
      = fun z : Phase => χ z.1 * (deriv (deriv Φ) (R ^ 10 - ‖z.2‖ ^ 10)
          * ∑ i, (fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) z.2 (stdOrthonormalBasis ℝ Pos i)) ^ 2
        + deriv Φ (R ^ 10 - ‖z.2‖ ^ 10) * (-110 * ‖z.2‖ ^ 8)) := by
    funext z
    exact laplacian_chain_c Φ hΦc (χ z.1) R z.2
  rw [e]
  have hcv : Continuous fun z : Phase => R ^ 10 - ‖z.2‖ ^ 10 :=
    continuous_const.sub (continuous_norm.comp continuous_snd |>.pow 10)
  have hS : Continuous fun z : Phase =>
      ∑ i, (fderiv ℝ (fun x : Pos => R ^ 10 - ‖x‖ ^ 10) z.2 (stdOrthonormalBasis ℝ Pos i)) ^ 2 :=
    continuous_finsetSum _ fun i _ => ((hfc i).comp continuous_snd).pow 2
  refine (hχ.comp continuous_fst).mul ?_
  exact Continuous.add (Continuous.mul ((hD2.continuous).comp hcv) hS)
    (Continuous.mul ((hD1.continuous).comp hcv) (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 8)))

/-- `pdeOp` of the cut-off test times a continuous function is integrable on the box `B_ρ × B_ρ`. -/
lemma pdeOp_cut_box_integrable (I : Interaction) {E : Pos → Pos} (hE : LocallyIntegrable E volume)
    {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ (⊤ : ℕ∞) Φ) {χ : Pos → ℝ} (hχc : ContDiff ℝ (⊤ : ℕ∞) χ) (R : ℝ)
    {Θh : Phase → ℝ} (hΘh : Continuous Θh) (ρ : ℝ) :
    IntegrableOn (fun z : Phase => pdeOp I E (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z * Θh z)
      (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) := by
  set Ψ : Phase → ℝ := fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10) with hΨdef
  have hΨc : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (hχc.comp contDiff_fst).mul (hΦc.comp ((contDiff_cVel R).comp contDiff_snd))
  have hgx := continuous_gradient_partial_x Ψ hΨc
  have hgv := continuous_gradient_partial_v Ψ hΨc
  have hlap : Continuous fun z : Phase => Laplacian.laplacian (fun v : Pos => Ψ (z.1, v)) z.2 :=
    continuous_lap_cut hΦc hχc.continuous R
  have hK : IsCompact (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have t1 : IntegrableOn (fun z : Phase => inner ℝ z.2 (gradient (fun x : Pos => Ψ (x, z.2)) z.1) * Θh z)
      (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) :=
    ((continuous_snd.inner hgx).mul hΘh).continuousOn.integrableOn_compact hK
  have t2 : IntegrableOn (fun z : Phase => inner ℝ (E z.1) (Θh z • gradient (fun v : Pos => Ψ (z.1, v)) z.2))
      (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) :=
    integrableOn_box_E E hE ρ _ (hΘh.smul hgv)
  have t3 : IntegrableOn (fun z : Phase => I.σ * Laplacian.laplacian (fun v : Pos => Ψ (z.1, v)) z.2 * Θh z)
      (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) :=
    ((continuous_const.mul hlap).mul hΘh).continuousOn.integrableOn_compact hK
  have heq : (fun z : Phase => pdeOp I E Ψ z * Θh z) = fun z : Phase =>
      inner ℝ z.2 (gradient (fun x : Pos => Ψ (x, z.2)) z.1) * Θh z
        + inner ℝ (E z.1) (Θh z • gradient (fun v : Pos => Ψ (z.1, v)) z.2)
        + I.σ * Laplacian.laplacian (fun v : Pos => Ψ (z.1, v)) z.2 * Θh z := by
    funext z
    unfold pdeOp
    rw [real_inner_smul_right]
    ring
  rw [heq]
  exact (t1.add t2).add t3

/-- The weight of the pointwise lower bound: `Lb(z) = 1_{‖x‖≤ρ} 1_{‖v‖<R} (R^11 g + 10‖E(x)‖‖v‖^9 + 110σ‖v‖^8)`. -/
noncomputable def cutLb (σ g R ρ : ℝ) (E : Pos → Pos) (z : Phase) : ℝ :=
  if ‖z.1‖ ≤ ρ then (if ‖z.2‖ < R then R ^ 11 * g + 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * σ * ‖z.2‖ ^ 8 else 0)
  else 0

/-- `‖E(x)‖` is integrable on `B_ρ × B_ρ` when `E` is locally integrable. -/
lemma integrableOn_norm_box_E (E : Pos → Pos) (hE : LocallyIntegrable E volume) (ρ : ℝ) :
    IntegrableOn (fun z : Phase => ‖E z.1‖) (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) := by
  have hSc : IsCompact (Metric.closedBall (0 : Pos) ρ) := isCompact_closedBall _ _
  have hEi : IntegrableOn E (Metric.closedBall (0 : Pos) ρ) := hE.integrableOn_isCompact hSc
  have hEn : Integrable (fun x => ‖E x‖) (volume.restrict (Metric.closedBall (0 : Pos) ρ)) := hEi.norm
  have hone : Integrable (fun _ : Pos => (1 : ℝ)) (volume.restrict (Metric.closedBall (0 : Pos) ρ)) :=
    integrableOn_const (measure_closedBall_lt_top (μ := (volume : Measure Pos)) (x := (0 : Pos)) (r := ρ)).ne
  have hbd : Integrable (fun z : Phase => ‖E z.1‖ * 1)
      ((volume.prod volume).restrict (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ)) := by
    rw [← Measure.prod_restrict]
    exact Integrable.mul_prod hEn hone
  simp only [mul_one] at hbd
  exact hbd

/-- Pointwise bound of the weight by `G = |R^11 g| + 110σR^8 + 10R^9‖E(x)‖` on `‖v‖ < R`. -/
lemma cutLb_abs_le {σ g R ρ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) (E : Pos → Pos) (z : Phase) :
    |cutLb σ g R ρ E z| ≤ |R ^ 11 * g| + 110 * σ * R ^ 8 + 10 * R ^ 9 * ‖E z.1‖ := by
  unfold cutLb
  split_ifs with h1 h2
  · have hv : 0 ≤ ‖z.2‖ := norm_nonneg _
    have h9 : ‖z.2‖ ^ 9 ≤ R ^ 9 := pow_le_pow_left₀ hv h2.le 9
    have h8 : ‖z.2‖ ^ 8 ≤ R ^ 8 := pow_le_pow_left₀ hv h2.le 8
    have hA : 0 ≤ ‖E z.1‖ := norm_nonneg _
    have hB : 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 ≤ 10 * R ^ 9 * ‖E z.1‖ := by
      have := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 10 * ‖E z.1‖)
      nlinarith
    have hC : 110 * σ * ‖z.2‖ ^ 8 ≤ 110 * σ * R ^ 8 :=
      mul_le_mul_of_nonneg_left h8 (by linarith)
    have hD : 0 ≤ 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 := by positivity
    have hE0 : 0 ≤ 110 * σ * ‖z.2‖ ^ 8 := by positivity
    rw [abs_le]
    constructor
    · have := neg_abs_le (R ^ 11 * g)
      linarith
    · have := le_abs_self (R ^ 11 * g)
      linarith
  · simp only [abs_zero]
    positivity
  · simp only [abs_zero]
    positivity

/-- `cutLb · Θ` is integrable on the domain, for a bounded continuous weight `Θ`. -/
lemma integrableOn_cutLb_domain (I : Interaction) {E : Pos → Pos} (hE : LocallyIntegrable E volume)
    (hEm : Measurable E) {R g ρ0 : ℝ} (hR : 0 ≤ R) {Θh : Phase → ℝ} (hΘh : Continuous Θh) {M : ℝ}
    (hM : ∀ z, |Θh z| ≤ M) :
    IntegrableOn (fun z : Phase => cutLb I.σ g R ρ0 E z * Θh z) I.geom.domain := by
  have hσ := I.σ_pos
  have hρb2 : (2 : ℝ) ≤ max (max ρ0 R) 2 := le_max_right _ _
  have hRb : R ≤ max (max ρ0 R) 2 := (le_max_right ρ0 R).trans (le_max_left _ _)
  have hMeas : Measurable (cutLb I.σ g R ρ0 E) := by
    have hEz : Measurable fun z : Phase => ‖E z.1‖ := hEm.norm.comp measurable_fst
    have hn2 : Measurable fun z : Phase => ‖z.2‖ := measurable_norm.comp measurable_snd
    unfold cutLb
    refine Measurable.ite (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const) ?_
      measurable_const
    refine Measurable.ite (measurableSet_lt hn2 measurable_const) ?_ measurable_const
    exact (measurable_const.add ((measurable_const.mul hEz).mul (hn2.pow_const 9))).add
      (measurable_const.mul (hn2.pow_const 8))
  have hbox_fin : volume (Metric.closedBall (0 : Pos) (max (max ρ0 R) 2) ×ˢ
      Metric.closedBall (0 : Pos) (max (max ρ0 R) 2)) < ⊤ :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).measure_lt_top
  have hG : IntegrableOn (fun z : Phase => (|R ^ 11 * g| + 110 * I.σ * R ^ 8 + 10 * R ^ 9 * ‖E z.1‖) * M)
      (Metric.closedBall (0 : Pos) (max (max ρ0 R) 2) ×ˢ Metric.closedBall (0 : Pos) (max (max ρ0 R) 2)) := by
    have hA : IntegrableOn (fun _ : Phase => |R ^ 11 * g| + 110 * I.σ * R ^ 8)
        (Metric.closedBall (0 : Pos) (max (max ρ0 R) 2) ×ˢ Metric.closedBall (0 : Pos) (max (max ρ0 R) 2)) :=
      integrableOn_const hbox_fin.ne
    exact ((hA.add ((integrableOn_norm_box_E E hE _).const_mul (10 * R ^ 9))).mul_const M)
  have hF : IntegrableOn (fun z : Phase => cutLb I.σ g R ρ0 E z * Θh z)
      (Metric.closedBall (0 : Pos) (max (max ρ0 R) 2) ×ˢ Metric.closedBall (0 : Pos) (max (max ρ0 R) 2)) := by
    have hK : MeasurableSet (Metric.closedBall (0 : Pos) (max (max ρ0 R) 2) ×ˢ
        Metric.closedBall (0 : Pos) (max (max ρ0 R) 2)) :=
      measurableSet_closedBall.prod measurableSet_closedBall
    refine Integrable.mono' hG ((hMeas.mul hΘh.measurable).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hK).2 (ae_of_all _ fun z _ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h8 := pow_nonneg hR 8
    have h9 := pow_nonneg hR 9
    have hGnn : 0 ≤ |R ^ 11 * g| + 110 * I.σ * R ^ 8 + 10 * R ^ 9 * ‖E z.1‖ :=
      add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hσ.le) h8))
        (mul_nonneg (mul_nonneg (by norm_num) h9) (norm_nonneg _))
    exact mul_le_mul (cutLb_abs_le hσ hR E z) (hM z) (abs_nonneg _) hGnn
  have hv : ∀ z : Phase, max (max ρ0 R) 2 < ‖z.2‖ → cutLb I.σ g R ρ0 E z * Θh z = 0 := by
    intro z hz
    have hRv : ¬ ‖z.2‖ < R := not_lt.2 (by linarith)
    simp [cutLb, hRv]
  have hx : I.geom = .whole → ∀ z : Phase, max (max ρ0 R) 2 < ‖z.1‖ → cutLb I.σ g R ρ0 E z * Θh z = 0 := by
    intro _ z hz
    have hO : ¬ ‖z.1‖ ≤ ρ0 := by
      have : ρ0 ≤ max (max ρ0 R) 2 := (le_max_left ρ0 R).trans (le_max_left _ _)
      linarith
    simp [cutLb, hO]
  exact integrableOn_domain_of_box I.geom _ _ hρb2 hF hv hx

/-- `pdeOp` of the cut-off test times a continuous weight is integrable on the domain. -/
lemma pdeOp_cut_integrableOn_domain (I : Interaction) {E : Pos → Pos} (hE : LocallyIntegrable E volume)
    {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0)
    {χ : Pos → ℝ} (hχc : ContDiff ℝ (⊤ : ℕ∞) χ) {R : ℝ} (hR : 0 ≤ R) {ρ0 : ℝ}
    (hρ0 : ∀ z : Phase, z ∈ I.geom.domain → ρ0 < ‖z.1‖ →
      pdeOp I E (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z = 0)
    {Θh : Phase → ℝ} (hΘh : Continuous Θh) :
    IntegrableOn (fun z : Phase => pdeOp I E (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z * Θh z)
      I.geom.domain := by
  have hρb2 : (2 : ℝ) ≤ max (max ρ0 R) 2 := le_max_right _ _
  have hRb : R ≤ max (max ρ0 R) 2 := (le_max_right ρ0 R).trans (le_max_left _ _)
  refine integrableOn_domain_of_box I.geom _ (max (max ρ0 R) 2) hρb2
    (pdeOp_cut_box_integrable I hE hΦc hχc R hΘh _) ?_ ?_
  · intro z hz
    rw [pdeOp_zero_of_gt_R I hΦ0 hR χ E z (by linarith), zero_mul]
  · intro hG z hz
    have hzD : z ∈ I.geom.domain := by
      rw [hG]
      simp [Geometry.domain, Geometry.cell]
    have hρ0z : ρ0 < ‖z.1‖ := by
      have : ρ0 ≤ max (max ρ0 R) 2 := (le_max_left ρ0 R).trans (le_max_left _ _)
      linarith
    rw [hρ0 z hzD hρ0z, zero_mul]

/-- Core inequality for the cut-off test: the time-integrated weak form plus the pointwise lower bound. -/
theorem cut_core (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Φ : ℝ → ℝ} (hΦc : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0) (hΦ1 : ∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1)
    (hΦ2 : ∀ s, 0 ≤ iteratedDeriv 2 Φ s)
    {χ : Pos → ℝ} (hχc : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) {g ρ0 : ℝ} (hg : ∀ x, ‖gradient χ x‖ ≤ g)
    (hρ0 : ∀ (E : Pos → Pos) (z : Phase), z ∈ I.geom.domain → ρ0 < ‖z.1‖ →
      pdeOp I E (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z = 0)
    (hΨ : IsPhaseTest I.geom (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)))
    {Θ : ℝ → ℝ} (hΘc : ContDiff ℝ (⊤ : ℕ∞) Θ) (hconc : ∀ r, iteratedDeriv 2 Θ r ≤ 0)
    (hΘnn : ∀ r, 0 ≤ r → 0 ≤ Θ r) {M : ℝ} (hΘM : ∀ r, 0 ≤ r → |Θ r| ≤ M)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T)
    (hKint : IntervalIntegrable
      (fun τ => ∫ z in I.geom.domain, cutLb I.σ g R ρ0 (fieldOf I h τ) z * Θ (h τ z)) volume s t) :
    -(∫ τ in s..t, ∫ z in I.geom.domain, cutLb I.σ g R ρ0 (fieldOf I h τ) z * Θ (h τ z))
      ≤ (∫ z in I.geom.domain, χ z.1 * Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (h t z))
        - ∫ z in I.geom.domain, χ z.1 * Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (h s z) := by
  have hΦnn : ∀ r, 0 ≤ Φ r := by
    intro r
    by_cases hr : r ≤ 0
    · rw [hΦ0 r hr]
    · exact (Phi_bounds Φ hΦc hΦ0 hΦ1 r (not_le.1 hr).le).1
  have hΨ0 : ∀ z : Phase, 0 ≤ (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z :=
    fun z => mul_nonneg (hχ0 _) (hΦnn _)
  obtain ⟨hWi, hwk⟩ := weak_super_time hS Θ hΘc hconc _ hΨ hΨ0 hs hst ht
  have hpt : ∀ τ ∈ Icc s t,
      -(∫ z in I.geom.domain, cutLb I.σ g R ρ0 (fieldOf I h τ) z * Θ (h τ z))
        ≤ ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z
            * Θ (h τ z) := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hs hτ.1
    have hτT : τ < T := lt_of_le_of_lt hτ.2 ht
    have hτI : τ ∈ Ioo (0 : ℝ) T := ⟨hτ0, hτT⟩
    have hcont : Continuous (fun z : Phase => Θ (h τ z)) :=
      hΘc.continuous.comp (slice_contDiff hS hτI).continuous
    have hLE : LocallyIntegrable (fieldOf I h τ) volume := (field_basic hS).1 τ hτI
    have hEm : Measurable (fieldOf I h τ) := by
      have hm := (field_basic hS).2
      have e : fieldOf I h τ = fun x => Efield I T h τ x := by
        funext x
        unfold Efield
        rw [if_pos hτI]
      rw [e]
      exact hm.comp (measurable_const.prodMk measurable_id)
    have hI1 := pdeOp_cut_integrableOn_domain I hLE hΦc hΦ0 hχc hR
      (fun z hz hzρ => hρ0 (fieldOf I h τ) z hz hzρ) hcont
    have hI2 := integrableOn_cutLb_domain I hLE hEm (g := g) (ρ0 := ρ0) hR hcont
      (fun z => hΘM _ ((hS.nonneg τ hτI) z))
    have hmono : ∫ z in I.geom.domain, -(cutLb I.σ g R ρ0 (fieldOf I h τ) z * Θ (h τ z))
        ≤ ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z
            * Θ (h τ z) := by
      refine setIntegral_mono_on hI2.neg hI1 (measurableSet_domain' I.geom) ?_
      intro z hz
      exact pdeOp_weighted_lb I hR (fieldOf I h τ) hΦc hΦ0 hΦ1 hΦ2 hχc hχ0 hχ1 hg
        (fun z' hz' hz'' => hρ0 (fieldOf I h τ) z' hz' hz'') z hz (hΘnn _ ((hS.nonneg τ hτI) z))
    rw [integral_neg] at hmono
    linarith
  have hK : ∫ τ in s..t, -(∫ z in I.geom.domain, cutLb I.σ g R ρ0 (fieldOf I h τ) z * Θ (h τ z))
      ≤ ∫ τ in s..t, ∫ z in I.geom.domain,
          pdeOp I (fieldOf I h τ) (fun w : Phase => χ w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z * Θ (h τ z) :=
    intervalIntegral.integral_mono_on hst.le hKint.neg hWi hpt
  rw [intervalIntegral.integral_neg] at hK
  linarith

/-- Indicator of the ball `‖x‖ ≤ ρ` as an extended real. -/
noncomputable def ballInd (ρ : ℝ) (x : Pos) : ℝ≥0∞ := if ‖x‖ ≤ ρ then 1 else 0

/-- Indicator of the open ball `‖v‖ < R` as an extended real. -/
noncomputable def ltInd (R : ℝ) (v : Pos) : ℝ≥0∞ := if ‖v‖ < R then 1 else 0

/-- Auxiliary lemma `measurable_ballInd` for the proof of `mR_integral_ineq`. -/
lemma measurable_ballInd (ρ : ℝ) : Measurable (ballInd ρ) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const

/-- Auxiliary lemma `measurable_ltInd` for the proof of `mR_integral_ineq`. -/
lemma measurable_ltInd (R : ℝ) : Measurable (ltInd R) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_const measurable_const

/-- Pointwise: `‖cutLb‖ₑ ≤ (c0 + 10R^9 ‖E(x)‖ₑ) · 1_{‖x‖≤ρ} · 1_{‖v‖<R}`. -/
lemma enorm_cutLb_le {σ g R ρ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) (E : Pos → Pos) (z : Phase) :
    ‖cutLb σ g R ρ E z‖ₑ ≤ (ENNReal.ofReal (|R ^ 11 * g| + 110 * σ * R ^ 8)
        + ENNReal.ofReal (10 * R ^ 9) * ‖E z.1‖ₑ) * (ballInd ρ z.1 * ltInd R z.2) := by
  unfold cutLb ballInd ltInd
  by_cases h1 : ‖z.1‖ ≤ ρ
  · by_cases h2 : ‖z.2‖ < R
    · simp only [h1, h2, if_true, mul_one]
      have hb := cutLb_abs_le (E := E) (z := z) (ρ := ρ) (g := g) hσ hR
      unfold cutLb at hb
      simp only [h1, h2, if_true] at hb
      have h9 : (0 : ℝ) ≤ 10 * R ^ 9 := by positivity
      have hc0 : 0 ≤ |R ^ 11 * g| + 110 * σ * R ^ 8 := by positivity
      calc ‖R ^ 11 * g + 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * σ * ‖z.2‖ ^ 8‖ₑ
          = ENNReal.ofReal |R ^ 11 * g + 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * σ * ‖z.2‖ ^ 8| :=
            (Real.enorm_eq_ofReal_abs _)
        _ ≤ ENNReal.ofReal (|R ^ 11 * g| + 110 * σ * R ^ 8 + 10 * R ^ 9 * ‖E z.1‖) :=
            ENNReal.ofReal_le_ofReal (le_trans hb (le_of_eq (by ring)))
        _ = ENNReal.ofReal (|R ^ 11 * g| + 110 * σ * R ^ 8)
            + ENNReal.ofReal (10 * R ^ 9) * ‖E z.1‖ₑ := by
            rw [ENNReal.ofReal_add hc0 (by positivity), ENNReal.ofReal_mul h9, ofReal_norm]
    · simp [h1, h2]
  · simp [h1]

/-- Pointwise: `cutLb · m ≤ flux + gradient term` for `0 ≤ m`, where the flux is the
`x`-unrestricted `(10‖E‖‖v‖^9 + 110σ‖v‖^8) 1_{‖v‖<R} m`. -/
lemma cutLb_mul_le {σ g R ρ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) (hg : 0 ≤ g) (E : Pos → Pos)
    (z : Phase) {m : ℝ} (hm : 0 ≤ m) :
    cutLb σ g R ρ E z * m ≤
      (10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * σ * ‖z.2‖ ^ 8) * (if ‖z.2‖ < R then m else 0)
        + R ^ 11 * g * (if ‖z.2‖ < R then m else 0) := by
  unfold cutLb
  have hE : 0 ≤ 10 * ‖E z.1‖ * ‖z.2‖ ^ 9 := by positivity
  have hF : 0 ≤ 110 * σ * ‖z.2‖ ^ 8 := by positivity
  have hG : 0 ≤ R ^ 11 * g := by positivity
  by_cases h1 : ‖z.1‖ ≤ ρ
  · by_cases h2 : ‖z.2‖ < R
    · simp only [h1, h2, if_true]
      nlinarith [mul_nonneg hG hm, mul_nonneg (add_nonneg hE hF) hm]
    · simp only [h1, h2, if_true, if_false]
      simp
  · simp only [h1, if_false]
    have : 0 ≤ (10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * σ * ‖z.2‖ ^ 8) * (if ‖z.2‖ < R then m else 0)
        + R ^ 11 * g * (if ‖z.2‖ < R then m else 0) := by
      apply add_nonneg <;> apply mul_nonneg <;> first | positivity | (split_ifs <;> positivity)
    simpa using this

/-- Integrability in `v` of `‖v‖^9 · qTr(x, v)` (bounded and supported in the ball of radius `R`). -/
lemma integrable_v9_qTr {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) {h : ℝ → Phase → ℝ} {τ : ℝ}
    (hm : Measurable (h τ)) (hnn : ∀ z, 0 ≤ h τ z) (x : Pos) :
    Integrable (fun v : Pos => ‖v‖ ^ 9 * qTr Λ R h τ (x, v)) := by
  have hqm : Measurable (fun v : Pos => qTr Λ R h τ (x, v)) := by
    unfold qTr
    have hn : Measurable (fun v : Pos => ‖(x, v).2‖) := measurable_norm
    refine Measurable.ite (measurableSet_lt hn measurable_const) ?_ measurable_const
    exact (hm.comp (measurable_const.prodMk measurable_id)).min measurable_const
  have hbd : ∀ v : Pos, ‖‖v‖ ^ 9 * qTr Λ R h τ (x, v)‖ ≤
      (Metric.ball (0 : Pos) R).indicator (fun _ => R ^ 9 * Λ) v := by
    intro v
    unfold qTr
    by_cases hv : ‖v‖ < R
    · have hv' : v ∈ Metric.ball (0 : Pos) R := by simpa [Metric.mem_ball, dist_zero_right] using hv
      rw [Set.indicator_of_mem hv', if_pos hv]
      have hmin : 0 ≤ min (h τ (x, v)) Λ := le_min (hnn _) hΛ
      have hmin' : min (h τ (x, v)) Λ ≤ Λ := min_le_right _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hmin)]
      have hv9 : ‖v‖ ^ 9 ≤ R ^ 9 := pow_le_pow_left₀ (norm_nonneg _) hv.le 9
      nlinarith [mul_le_mul hv9 hmin' hmin (by positivity : (0:ℝ) ≤ R ^ 9)]
    · have hv' : v ∉ Metric.ball (0 : Pos) R := by simpa [Metric.mem_ball, dist_zero_right] using hv
      rw [Set.indicator_of_notMem hv', if_neg hv]
      simp
  have hG : Integrable ((Metric.ball (0 : Pos) R).indicator (fun _ : Pos => R ^ 9 * Λ)) := by
    refine (integrableOn_const (measure_ball_lt_top (μ := (volume : Measure Pos))).ne).integrable_indicator
      measurableSet_ball
  refine hG.mono' ((measurable_norm.pow_const 9).mul hqm).aestronglyMeasurable (ae_of_all _ fun v => hbd v)

/-- The field of a measurable slice is measurable. -/
lemma measurable_fieldOf_slice (I : Interaction) {h : ℝ → Phase → ℝ} {τ : ℝ} (hm : Measurable (h τ)) :
    Measurable (fieldOf I h τ) :=
  measurable_kconv' I (rhoOf (h τ)) (measurable_rhoOf hm)

/-- The volume of the torus cell `[0,1)³` is one. -/
lemma torus_cell_volume : volume (Geometry.cell Geometry.torus) = 1 := by
  have e : Geometry.cell Geometry.torus
      = (WithLp.ofLp : Pos → (Fin 3 → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin 3 => Set.Ico (0:ℝ) 1) := by
    ext x
    simp [Geometry.cell, Set.mem_pi]
  rw [e, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico]

/-- Lower bound for `10 · vol(cell)` in both geometries. -/
lemma one_le_cell_volume (G : Geometry) : 1 ≤ ENNReal.ofReal 10 * volume (Geometry.cell G) := by
  cases G with
  | whole => simp [Geometry.cell]
  | torus =>
    rw [torus_cell_volume, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Exact splitting of the lintegral of the flux integrand. -/
lemma flux_lintegral_eq (I : Interaction) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    {h : ℝ → Phase → ℝ} {τ : ℝ} (hm : Measurable (h τ)) (hnn : ∀ z, 0 ≤ h τ z) :
    ∫⁻ z in I.geom.domain, ENNReal.ofReal ((10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
        + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      = ENNReal.ofReal 10 * (∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x))
        + ENNReal.ofReal (110 * I.σ) * (∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z)) := by
  have hq0 : ∀ z, 0 ≤ qTr Λ R h τ z := by
    intro z
    unfold qTr
    split_ifs
    · exact le_min (hnn z) hΛ
    · exact le_rfl
  have hEm : Measurable (fieldOf I h τ) := measurable_fieldOf_slice I hm
  have hn : Measurable (fun z : Phase => ‖z.2‖) := measurable_norm.comp measurable_snd
  have hqm : Measurable (fun z : Phase => qTr Λ R h τ z) := by
    unfold qTr
    exact Measurable.ite (measurableSet_lt hn measurable_const) (hm.min measurable_const) measurable_const
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  set A : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal 10 * ‖fieldOf I h τ z.1‖ₑ
      * ENNReal.ofReal (‖z.2‖ ^ 9 * qTr Λ R h τ z) with hAdef
  set B : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal (110 * I.σ)
      * ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z) with hBdef
  have m1 : Measurable (fun z : Phase => ‖fieldOf I h τ z.1‖ₑ) :=
    measurable_enorm.comp (hEm.comp measurable_fst)
  have m2 : Measurable (fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 9 * qTr Λ R h τ z)) :=
    ENNReal.measurable_ofReal.comp ((hn.pow_const 9).mul hqm)
  have hAm : Measurable A := (measurable_const.mul m1).mul m2
  have hpt : ∀ z : Phase, ENNReal.ofReal ((10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
      + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) = A z + B z := by
    intro z
    have hq := hq0 z
    have e1 : (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z
        = 10 * ‖fieldOf I h τ z.1‖ * (‖z.2‖ ^ 9 * qTr Λ R h τ z)
          + 110 * I.σ * (‖z.2‖ ^ 8 * qTr Λ R h τ z) := by ring
    have p1 : 0 ≤ 10 * ‖fieldOf I h τ z.1‖ * (‖z.2‖ ^ 9 * qTr Λ R h τ z) := by positivity
    have p2 : 0 ≤ 110 * I.σ * (‖z.2‖ ^ 8 * qTr Λ R h τ z) := by positivity
    have q1 : 0 ≤ ‖z.2‖ ^ 9 * qTr Λ R h τ z := by positivity
    have q2 : 0 ≤ ‖z.2‖ ^ 8 * qTr Λ R h τ z := by positivity
    rw [e1, ENNReal.ofReal_add p1 p2]
    congr 1
    · rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 10 * ‖fieldOf I h τ z.1‖),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10), ofReal_norm]
    · rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 110 * I.σ)]
  have hVx : ∀ x : Pos, ∫⁻ v, A (x, v) = ENNReal.ofReal 10 * ‖fieldOf I h τ x‖ₑ
      * ENNReal.ofReal (jTr Λ R h τ x) := by
    intro x
    have hint := integrable_v9_qTr hΛ hR hm hnn x
    have hc : ENNReal.ofReal 10 * ‖fieldOf I h τ x‖ₑ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top
    have e : ∀ v : Pos, A (x, v) = (ENNReal.ofReal 10 * ‖fieldOf I h τ x‖ₑ)
        * ENNReal.ofReal (‖v‖ ^ 9 * qTr Λ R h τ (x, v)) := fun v => by
      simp only [hAdef]; try ring
    simp only [e]
    rw [lintegral_const_mul' _ _ hc, ← ofReal_integral_eq_lintegral_ofReal hint]
    · rfl
    · exact ae_of_all _ fun v => by have := hq0 (x, v); positivity
  have hD : I.geom.domain = I.geom.cell ×ˢ (Set.univ : Set Pos) := rfl
  have hAint : ∫⁻ z in I.geom.domain, A z = ENNReal.ofReal 10 * ∫⁻ x in I.geom.cell,
      ‖fieldOf I h τ x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x) := by
    rw [hD, lintegral_prod_cell I.geom.cell A hAm,
      ← lintegral_const_mul' (ENNReal.ofReal 10) _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => by rw [hVx x, mul_assoc]
  have hBint : ∫⁻ z in I.geom.domain, B z = ENNReal.ofReal (110 * I.σ) * ∫⁻ z in I.geom.domain,
      ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ∫⁻ z in I.geom.domain, ENNReal.ofReal ((10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
        + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      = ∫⁻ z in I.geom.domain, (A z + B z) := lintegral_congr fun z => hpt z
    _ = (∫⁻ z in I.geom.domain, A z) + ∫⁻ z in I.geom.domain, B z := lintegral_add_left hAm _
    _ = _ := by rw [hAint, hBint]

/-- Auxiliary lemma `enorm_real_eq` for the proof of `mR_integral_ineq`. -/
lemma enorm_real_eq {r : ℝ} (hr : 0 ≤ r) : ‖r‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Real.norm_of_nonneg hr]

/-- Auxiliary lemma `measurable_qTr_slice` for the proof of `mR_integral_ineq`. -/
lemma measurable_qTr_slice {Λ R : ℝ} {h : ℝ → Phase → ℝ} {τ : ℝ} (hm : Measurable (h τ)) :
    Measurable (fun z : Phase => qTr Λ R h τ z) := by
  unfold qTr
  have hn : Measurable (fun z : Phase => ‖z.2‖) := measurable_norm.comp measurable_snd
  exact Measurable.ite (measurableSet_lt hn measurable_const) (hm.min measurable_const) measurable_const

/-- Auxiliary lemma `qTr_nonneg'` for the proof of `mR_integral_ineq`. -/
lemma qTr_nonneg' {Λ R : ℝ} (hΛ : 0 ≤ Λ) {h : ℝ → Phase → ℝ} {τ : ℝ} (hnn : ∀ z, 0 ≤ h τ z)
    (z : Phase) : 0 ≤ qTr Λ R h τ z := by
  unfold qTr
  split_ifs
  · exact le_min (hnn z) hΛ
  · exact le_rfl

/-- Pointwise: `‖v‖^k · qTr ≤ R^k · h`. -/
lemma pow_qTr_le {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (k : ℕ) {h : ℝ → Phase → ℝ} {τ : ℝ}
    (hnn : ∀ z, 0 ≤ h τ z) (z : Phase) :
    ‖z.2‖ ^ k * qTr Λ R h τ z ≤ R ^ k * h τ z := by
  unfold qTr
  by_cases hv : ‖z.2‖ < R
  · rw [if_pos hv]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv.le k) (min_le_left _ _)
      (le_min (hnn z) hΛ) (pow_nonneg hR k)
  · rw [if_neg hv, mul_zero]
    exact mul_nonneg (pow_nonneg hR k) (hnn z)

/-- Lintegral over the domain of the truncated power weight, bounded by the mass. -/
lemma lintegral_pow_qTr_le (I : Interaction) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (k : ℕ)
    {h : ℝ → Phase → ℝ} {τ : ℝ} (hm : Measurable (h τ)) (hnn : ∀ z, 0 ≤ h τ z) :
    ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ k * qTr Λ R h τ z)
      ≤ ENNReal.ofReal (R ^ k) * ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hR k)]
  exact ENNReal.ofReal_le_ofReal (pow_qTr_le hΛ hR k hnn z)

/-- `jTr` is measurable in the position variable. -/
lemma measurable_jTr {Λ R : ℝ} {h : ℝ → Phase → ℝ} {τ : ℝ} (hm : Measurable (h τ)) :
    Measurable (fun x : Pos => jTr Λ R h τ x) := by
  have hf : Measurable (fun p : Phase => ‖p.2‖ ^ 9 * qTr Λ R h τ p) :=
    ((measurable_norm.comp measurable_snd).pow_const 9).mul (measurable_qTr_slice hm)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `ofReal (jTr x)` is bounded uniformly in `x` by `R^9 Λ vol(ball R)`. -/
lemma ofReal_jTr_le {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) {h : ℝ → Phase → ℝ} {τ : ℝ}
    (hm : Measurable (h τ)) (hnn : ∀ z, 0 ≤ h τ z) (x : Pos) :
    ENNReal.ofReal (jTr Λ R h τ x) ≤ ENNReal.ofReal (R ^ 9 * Λ) * volume (Metric.ball (0 : Pos) R) := by
  unfold jTr
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_v9_qTr hΛ hR hm hnn x)
    (ae_of_all _ fun v => mul_nonneg (by positivity) (qTr_nonneg' hΛ hnn (x, v)))]
  rw [← lintegral_indicator_const measurableSet_ball]
  refine lintegral_mono fun v => ?_
  by_cases hv : ‖v‖ < R
  · have hvb : v ∈ Metric.ball (0 : Pos) R := mem_ball_zero_iff.2 hv
    rw [Set.indicator_of_mem hvb]
    unfold qTr
    simp only [show ‖(x, v).2‖ < R from hv, if_true]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmin : 0 ≤ min (h τ (x, v)) Λ := le_min (hnn _) hΛ
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv.le 9) (min_le_right _ _) hmin
      (pow_nonneg hR 9)
  · have hvb : v ∉ Metric.ball (0 : Pos) R := fun hm' => hv (mem_ball_zero_iff.1 hm')
    rw [Set.indicator_of_notMem hvb]
    unfold qTr
    simp only [show ¬ ‖(x, v).2‖ < R from hv, if_false, mul_zero, ENNReal.ofReal_zero]
    simp

/-- The cell integral of `ofReal (jTr)` is bounded by the mass. -/
lemma lintegral_cell_jTr_le (I : Interaction) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    {h : ℝ → Phase → ℝ} {τ : ℝ} (hm : Measurable (h τ)) (hnn : ∀ z, 0 ≤ h τ z) :
    ∫⁻ x in I.geom.cell, ENNReal.ofReal (jTr Λ R h τ x)
      ≤ ENNReal.ofReal (R ^ 9) * ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) := by
  have e : ∀ x : Pos, ENNReal.ofReal (jTr Λ R h τ x)
      = ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 9 * qTr Λ R h τ (x, v)) := fun x =>
    ofReal_integral_eq_lintegral_ofReal (integrable_v9_qTr hΛ hR hm hnn x)
      (ae_of_all _ fun v => mul_nonneg (by positivity) (qTr_nonneg' hΛ hnn (x, v)))
  have hg : Measurable (fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 9 * qTr Λ R h τ z)) :=
    ENNReal.measurable_ofReal.comp (((measurable_norm.comp measurable_snd).pow_const 9).mul
      (measurable_qTr_slice hm))
  calc ∫⁻ x in I.geom.cell, ENNReal.ofReal (jTr Λ R h τ x)
      = ∫⁻ x in I.geom.cell, ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 9 * qTr Λ R h τ (x, v)) :=
        lintegral_congr fun x => e x
    _ = ∫⁻ z in I.geom.cell ×ˢ (Set.univ : Set Pos),
          ENNReal.ofReal (‖z.2‖ ^ 9 * qTr Λ R h τ z) :=
        (lintegral_prod_cell I.geom.cell _ hg).symm
    _ ≤ _ := lintegral_pow_qTr_le I hΛ hR 9 hm hnn

/-- Uniform bound for the flux integral, with the field bound of `field_cell_bound`. -/
lemma lint_E_jTr_le (I : Interaction) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (h : ℝ → Phase → ℝ) (τ : ℝ), Measurable (h τ) → (∀ z, 0 ≤ h τ z) →
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 →
      ∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x) ≤ K := by
  obtain ⟨C, hC0, hC⟩ := field_cell_bound I
  set J : ℝ := R ^ 9 * Λ * (volume (Metric.ball (0 : Pos) R)).toReal with hJdef
  have hJ0 : 0 ≤ J := by
    rw [hJdef]
    exact mul_nonneg (mul_nonneg (pow_nonneg hR 9) hΛ) ENNReal.toReal_nonneg
  have hJe : ENNReal.ofReal J = ENNReal.ofReal (R ^ 9 * Λ) * volume (Metric.ball (0 : Pos) R) := by
    rw [hJdef, ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hR 9) hΛ),
      ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure Pos))).ne]
  refine ⟨ENNReal.ofReal (C * J) + ENNReal.ofReal C * ENNReal.ofReal (R ^ 9),
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩, ?_⟩
  intro h τ hm hnn hmass
  have hj : ∀ x : Pos, ENNReal.ofReal (jTr Λ R h τ x) ≤ ENNReal.ofReal J := fun x => by
    rw [hJe]
    exact ofReal_jTr_le hΛ hR hm hnn x
  have hjm : Measurable (fun x : Pos => ENNReal.ofReal (jTr Λ R h τ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_jTr hm)
  have h1 := hC h τ hm hnn hmass J hJ0 (fun x => ENNReal.ofReal (jTr Λ R h τ x)) hjm hj
  have h2 := lintegral_cell_jTr_le I hΛ hR hm hnn
  have h3 : ENNReal.ofReal (R ^ 9) * ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z)
      ≤ ENNReal.ofReal (R ^ 9) := by
    calc ENNReal.ofReal (R ^ 9) * ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z)
        ≤ ENNReal.ofReal (R ^ 9) * 1 := by gcongr
      _ = ENNReal.ofReal (R ^ 9) := mul_one _
  calc ∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ * ENNReal.ofReal (jTr Λ R h τ x)
      ≤ ENNReal.ofReal (C * J) + ENNReal.ofReal C * ∫⁻ x in I.geom.cell,
          ENNReal.ofReal (jTr Λ R h τ x) := h1
    _ ≤ ENNReal.ofReal (C * J) + ENNReal.ofReal C * ENNReal.ofReal (R ^ 9) := by
        gcongr
        exact h2.trans h3

/-- Uniform bound for the flux integrand `(10‖E‖|v|^9 + 110σ|v|^8) qTr` over the domain. -/
lemma lint_flux_le (I : Interaction) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (h : ℝ → Phase → ℝ) (τ : ℝ), Measurable (h τ) → (∀ z, 0 ≤ h τ z) →
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 →
      ∫⁻ z in I.geom.domain, ‖(10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
          + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z‖ₑ ≤ K := by
  obtain ⟨K1, hK1, hK1b⟩ := lint_E_jTr_le I hΛ hR
  refine ⟨ENNReal.ofReal 10 * K1 + ENNReal.ofReal (110 * I.σ) * ENNReal.ofReal (R ^ 8),
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK1,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩, ?_⟩
  intro h τ hm hnn hmass
  have hnn' : ∀ z : Phase, 0 ≤ (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
      + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z := fun z =>
    mul_nonneg (by have := I.σ_pos; positivity) (qTr_nonneg' hΛ hnn z)
  have h1 := hK1b h τ hm hnn hmass
  have h2 : ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z)
      ≤ ENNReal.ofReal (R ^ 8) := by
    calc _ ≤ ENNReal.ofReal (R ^ 8) * ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) :=
          lintegral_pow_qTr_le I hΛ hR 8 hm hnn
      _ ≤ ENNReal.ofReal (R ^ 8) * 1 := by gcongr
      _ = ENNReal.ofReal (R ^ 8) := mul_one _
  calc ∫⁻ z in I.geom.domain, ‖(10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
          + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z‖ₑ
      = ∫⁻ z in I.geom.domain, ENNReal.ofReal ((10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
          + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) :=
        lintegral_congr fun z => enorm_real_eq (hnn' z)
    _ = ENNReal.ofReal 10 * (∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ
          * ENNReal.ofReal (jTr Λ R h τ x))
        + ENNReal.ofReal (110 * I.σ) * (∫⁻ z in I.geom.domain,
          ENNReal.ofReal (‖z.2‖ ^ 8 * qTr Λ R h τ z)) := flux_lintegral_eq I hΛ hR hm hnn
    _ ≤ ENNReal.ofReal 10 * K1 + ENNReal.ofReal (110 * I.σ) * ENNReal.ofReal (R ^ 8) := by
        gcongr

/-- Tonelli step: the real flux integral is bounded by `mRate`. -/
theorem flux_ofReal_le (I : Interaction) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    {h : ℝ → Phase → ℝ} {τ : ℝ} (hm : Measurable (h τ)) (hnn : ∀ z, 0 ≤ h τ z) :
    ENNReal.ofReal (∫ z in I.geom.domain,
        (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      ≤ mRate I Λ R h τ := by
  have hnn' : ∀ z : Phase, 0 ≤ (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
      + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z := fun z =>
    mul_nonneg (by have := I.σ_pos; positivity) (qTr_nonneg' hΛ hnn z)
  calc ENNReal.ofReal (∫ z in I.geom.domain,
        (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      ≤ ∫⁻ z in I.geom.domain, ENNReal.ofReal ((10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
          + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) :=
        ofReal_integral_le_lintegral_nonneg _ hnn'
    _ = mRate I Λ R h τ := flux_lintegral_eq I hΛ hR hm hnn

/-- Joint measurability of the truncated lower-bound weight with a time-dependent field. -/
lemma measurable_cutLb_joint {E : ℝ → Pos → Pos} (hE : Measurable fun q : ℝ × Pos => E q.1 q.2)
    (σ g R ρ : ℝ) : Measurable fun p : ℝ × Phase => cutLb σ g R ρ (E p.1) p.2 := by
  have hEz : Measurable fun p : ℝ × Phase => ‖E p.1 p.2.1‖ :=
    measurable_norm.comp (hE.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hn2 : Measurable fun p : ℝ × Phase => ‖p.2.2‖ :=
    measurable_norm.comp (measurable_snd.comp measurable_snd)
  unfold cutLb
  refine Measurable.ite (measurableSet_le (measurable_norm.comp (measurable_fst.comp measurable_snd))
    measurable_const) ?_ measurable_const
  refine Measurable.ite (measurableSet_lt hn2 measurable_const) ?_ measurable_const
  exact (measurable_const.add ((measurable_const.mul hEz).mul (hn2.pow_const 9))).add
    (measurable_const.mul (hn2.pow_const 8))

/-- Joint measurability of the flux integrand, with `h` replaced by a jointly measurable extension. -/
lemma measurable_flux_joint {E : ℝ → Pos → Pos} (hE : Measurable fun q : ℝ × Pos => E q.1 q.2)
    (σ R Λ : ℝ) {H : ℝ × Phase → ℝ} (hH : Measurable H) :
    Measurable fun p : ℝ × Phase => (10 * ‖E p.1 p.2.1‖ * ‖p.2.2‖ ^ 9 + 110 * σ * ‖p.2.2‖ ^ 8)
      * qTr Λ R (fun t z => H (t, z)) p.1 p.2 := by
  have hEz : Measurable fun p : ℝ × Phase => ‖E p.1 p.2.1‖ :=
    measurable_norm.comp (hE.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hn2 : Measurable fun p : ℝ × Phase => ‖p.2.2‖ :=
    measurable_norm.comp (measurable_snd.comp measurable_snd)
  have hq : Measurable fun p : ℝ × Phase => qTr Λ R (fun t z => H (t, z)) p.1 p.2 := by
    unfold qTr
    exact Measurable.ite (measurableSet_lt hn2 measurable_const)
      ((hH.comp (measurable_fst.prodMk measurable_snd)).min measurable_const) measurable_const
  exact ((measurable_const.mul hEz).mul (hn2.pow_const 9)
    |>.add ((measurable_const.mul (hn2.pow_const 8)))).mul hq

/-- Indicator bound: the ball-indicator integrates to at most the volume of the closed ball. -/
lemma lintegral_ballInd_le (I : Interaction) (ρ : ℝ) :
    ∫⁻ x in I.geom.cell, ballInd ρ x ≤ volume (Metric.closedBall (0 : Pos) ρ) := by
  calc ∫⁻ x in I.geom.cell, ballInd ρ x ≤ ∫⁻ x in I.geom.cell,
        (Metric.closedBall (0 : Pos) ρ).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : ‖x‖ ≤ ρ
        · have hxb : x ∈ Metric.closedBall (0 : Pos) ρ := by simpa using hx
          simp [ballInd, hx, Set.indicator_of_mem hxb]
        · simp [ballInd, hx]
    _ ≤ ∫⁻ x, (Metric.closedBall (0 : Pos) ρ).indicator (fun _ => (1 : ℝ≥0∞)) x :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = 1 * volume (Metric.closedBall (0 : Pos) ρ) :=
        lintegral_indicator_const measurableSet_closedBall 1
    _ = volume (Metric.closedBall (0 : Pos) ρ) := one_mul _

/-- Uniform bound for the truncated lower-bound integrand over the domain. -/
lemma lint_cutLb_le (I : Interaction) {σ g R ρ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (h : ℝ → Phase → ℝ) (τ : ℝ), Measurable (h τ) → (∀ z, 0 ≤ h τ z) →
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 →
      ∫⁻ z in I.geom.domain, ‖cutLb σ g R ρ (fieldOf I h τ) z‖ₑ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := field_cell_bound I
  set c0 : ℝ≥0∞ := ENNReal.ofReal (|R ^ 11 * g| + 110 * σ * R ^ 8) with hc0
  set d : ℝ≥0∞ := ENNReal.ofReal (10 * R ^ 9) with hd
  set Vr : ℝ≥0∞ := volume (Metric.ball (0 : Pos) R) with hVr
  set Vρ : ℝ≥0∞ := volume (Metric.closedBall (0 : Pos) ρ) with hVρ
  have hVrt : Vr ≠ ⊤ := (measure_ball_lt_top (μ := (volume : Measure Pos))).ne
  have hVρt : Vρ ≠ ⊤ := (measure_closedBall_lt_top (μ := (volume : Measure Pos))).ne
  refine ⟨Vr * (c0 * Vρ + d * (ENNReal.ofReal C + ENNReal.ofReal C * Vρ)),
    ENNReal.mul_ne_top hVrt (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVρt,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVρt⟩)⟩), ?_⟩
  intro h τ hm hnn hmass
  have hE : Measurable (fieldOf I h τ) := measurable_fieldOf_slice I hm
  have hEn : Measurable (fun z : Phase => ‖fieldOf I h τ z.1‖ₑ) :=
    measurable_enorm.comp (hE.comp measurable_fst)
  have hbI : Measurable (fun x : Pos => ballInd ρ x) := measurable_ballInd ρ
  have hD : I.geom.domain = I.geom.cell ×ˢ (Set.univ : Set Pos) := rfl
  have hgm : Measurable (fun z : Phase => (c0 + d * ‖fieldOf I h τ z.1‖ₑ)
      * (ballInd ρ z.1 * ltInd R z.2)) :=
    (measurable_const.add (measurable_const.mul hEn)).mul
      ((hbI.comp measurable_fst).mul ((measurable_ltInd R).comp measurable_snd))
  have hc0t : c0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hEb : ∫⁻ x in I.geom.cell, ‖fieldOf I h τ x‖ₑ * ballInd ρ x
      ≤ ENNReal.ofReal C + ENNReal.ofReal C * Vρ := by
    have hle : ∀ x, ballInd ρ x ≤ ENNReal.ofReal 1 := fun x => by
      unfold ballInd; split_ifs <;> simp
    have h1 := hC h τ hm hnn hmass 1 zero_le_one (ballInd ρ) hbI hle
    refine h1.trans ?_
    rw [mul_one]
    gcongr
    exact lintegral_ballInd_le I ρ
  have hl : ∫⁻ v, ltInd R v ≤ Vr := by
    calc ∫⁻ v, ltInd R v ≤ ∫⁻ v, (Metric.ball (0 : Pos) R).indicator (fun _ => (1 : ℝ≥0∞)) v := by
          refine lintegral_mono fun v => ?_
          by_cases hv : ‖v‖ < R
          · simp [ltInd, hv, Set.indicator_of_mem (mem_ball_zero_iff.2 hv)]
          · simp [ltInd, hv]
      _ = 1 * Vr := lintegral_indicator_const measurableSet_ball 1
      _ = Vr := one_mul _
  rw [hD]
  calc ∫⁻ z in I.geom.cell ×ˢ (Set.univ : Set Pos), ‖cutLb σ g R ρ (fieldOf I h τ) z‖ₑ
      ≤ ∫⁻ z in I.geom.cell ×ˢ (Set.univ : Set Pos),
          (c0 + d * ‖fieldOf I h τ z.1‖ₑ) * (ballInd ρ z.1 * ltInd R z.2) :=
        lintegral_mono fun z => enorm_cutLb_le hσ hR (fieldOf I h τ) z
    _ = ∫⁻ x in I.geom.cell, ∫⁻ v, (c0 + d * ‖fieldOf I h τ x‖ₑ) * (ballInd ρ x * ltInd R v) :=
        lintegral_prod_cell I.geom.cell _ hgm
    _ ≤ ∫⁻ x in I.geom.cell, Vr * (c0 * ballInd ρ x + d * (‖fieldOf I h τ x‖ₑ * ballInd ρ x)) := by
        refine lintegral_mono fun x => ?_
        calc ∫⁻ v, (c0 + d * ‖fieldOf I h τ x‖ₑ) * (ballInd ρ x * ltInd R v)
            = ∫⁻ v, ((c0 + d * ‖fieldOf I h τ x‖ₑ) * ballInd ρ x) * ltInd R v :=
              lintegral_congr fun v => by ring
          _ = ((c0 + d * ‖fieldOf I h τ x‖ₑ) * ballInd ρ x) * ∫⁻ v, ltInd R v :=
              lintegral_const_mul _ (measurable_ltInd R)
          _ ≤ ((c0 + d * ‖fieldOf I h τ x‖ₑ) * ballInd ρ x) * Vr := by gcongr
          _ = Vr * (c0 * ballInd ρ x + d * (‖fieldOf I h τ x‖ₑ * ballInd ρ x)) := by ring
    _ = Vr * ∫⁻ x in I.geom.cell, (c0 * ballInd ρ x + d * (‖fieldOf I h τ x‖ₑ * ballInd ρ x)) :=
        lintegral_const_mul' _ _ hVrt
    _ = Vr * ((∫⁻ x in I.geom.cell, c0 * ballInd ρ x)
          + (∫⁻ x in I.geom.cell, d * (‖fieldOf I h τ x‖ₑ * ballInd ρ x))) := by
        have hm1 : Measurable (fun x : Pos => c0 * ballInd ρ x) := measurable_const.mul hbI
        congr 1
        exact lintegral_add_left hm1 (fun x => d * (‖fieldOf I h τ x‖ₑ * ballInd ρ x))
    _ ≤ Vr * (c0 * Vρ + d * (ENNReal.ofReal C + ENNReal.ofReal C * Vρ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine add_le_add ?_ ?_
        · rw [lintegral_const_mul' _ _ hc0t]
          exact mul_le_mul_of_nonneg_left (lintegral_ballInd_le I ρ) (by positivity)
        · rw [lintegral_const_mul' _ _ hdt]
          exact mul_le_mul_of_nonneg_left hEb (by positivity)

/-- Interval integrability in time of a jointly measurable integrand with a uniform bound. -/
lemma intervalIntegrable_of_joint {D : Set Phase} (hD : MeasurableSet D) {G : ℝ → Phase → ℝ}
    (hG : Measurable fun p : ℝ × Phase => G p.1 p.2) {s t : ℝ} {Kc : ℝ≥0∞} (hKc : Kc ≠ ⊤)
    (hst : s ≤ t)
    (hbd : ∀ τ ∈ Ioc s t, ∫⁻ z in D, ‖G τ z‖ₑ ≤ Kc) :
    IntervalIntegrable (fun τ => ∫ z in D, G τ z) volume s t := by
  have hmeas : Measurable (fun τ => ∫ z in D, G τ z) :=
    (hG.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  haveI : IsFiniteMeasure (volume.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable Kc.toReal ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => ?_
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg ?_)
  rw [ENNReal.ofReal_toReal hKc, show (∫⁻ z in D, ENNReal.ofReal ‖G τ z‖)
      = ∫⁻ z in D, ‖G τ z‖ₑ from lintegral_congr fun z => ofReal_norm _]
  exact hbd τ hτ

/-- Interval integrability of the truncated lower-bound integral against a continuous bounded weight. -/
theorem interval_cutLb (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Θ : ℝ → ℝ} (hΘc : Continuous Θ) {M : ℝ}
    (hM : ∀ r, 0 ≤ r → |Θ r| ≤ M) {σ g R ρ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < T) :
    IntervalIntegrable (fun τ => ∫ z in I.geom.domain, cutLb σ g R ρ (fieldOf I h τ) z * Θ (h τ z))
      volume s t := by
  classical
  obtain ⟨Kc, hKc, hKcb⟩ := lint_cutLb_le I (σ := σ) (g := g) (ρ := ρ) hσ hR
  have hEm := (field_basic hS).2
  set H : ℝ × Phase → ℝ := (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set Phase)).piecewise
    (fun p : ℝ × Phase => h p.1 p.2) (fun _ => (0 : ℝ)) with hHdef
  have hH : Measurable H :=
    ContinuousOn.measurable_piecewise hS.smooth.continuousOn continuousOn_const
      (measurableSet_Ioo.prod MeasurableSet.univ)
  have hHeq : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ z, H (τ, z) = h τ z := fun τ hτ z =>
    Set.piecewise_eq_of_mem _ _ _ (Set.mk_mem_prod hτ (Set.mem_univ z))
  have hEf : ∀ τ ∈ Ioo (0 : ℝ) T, Efield I T h τ = fieldOf I h τ := fun τ hτ => by
    funext x
    unfold Efield
    rw [if_pos hτ]
  have hGm : Measurable fun p : ℝ × Phase =>
      cutLb σ g R ρ (Efield I T h p.1) p.2 * Θ (H (p.1, p.2)) :=
    (measurable_cutLb_joint (E := fun τ => Efield I T h τ) hEm σ g R ρ).mul
      (hΘc.measurable.comp (hH.comp measurable_id))
  have hbd : ∀ τ ∈ Ioc s t, ∫⁻ z in I.geom.domain,
      ‖cutLb σ g R ρ (Efield I T h τ) z * Θ (H (τ, z))‖ₑ ≤ ENNReal.ofReal M * Kc := by
    intro τ hτ
    have hτI : τ ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
    have hnn : ∀ z, 0 ≤ h τ z := fun z => hS.nonneg τ hτI z
    have hmeas : Measurable (h τ) := (slice_contDiff hS hτI).continuous.measurable
    have hmass : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 := (hS.mass τ hτI).le
    calc ∫⁻ z in I.geom.domain, ‖cutLb σ g R ρ (Efield I T h τ) z * Θ (H (τ, z))‖ₑ
        ≤ ∫⁻ z in I.geom.domain, ENNReal.ofReal M * ‖cutLb σ g R ρ (fieldOf I h τ) z‖ₑ := by
          refine lintegral_mono fun z => ?_
          rw [enorm_mul, hHeq τ hτI z, hEf τ hτI, Real.eNorm_eq_ofReal_abs (Θ (h τ z)),
            mul_comm (ENNReal.ofReal M)]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hM _ (hnn z)))
            (by positivity)
      _ ≤ ENNReal.ofReal M * Kc := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_of_nonneg_left (hKcb h τ hmeas hnn hmass) (by positivity)
  have hGint := intervalIntegrable_of_joint (measurableSet_domain' I.geom)
    (G := fun τ z => cutLb σ g R ρ (Efield I T h τ) z * Θ (H (τ, z))) hGm
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc) hst hbd
  refine (intervalIntegrable_congr ?_).1 hGint
  intro τ hτ
  rw [Set.uIoc_of_le hst] at hτ
  have hτI : τ ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
  show ∫ z in I.geom.domain, cutLb σ g R ρ (Efield I T h τ) z * Θ (H (τ, z))
    = ∫ z in I.geom.domain, cutLb σ g R ρ (fieldOf I h τ) z * Θ (h τ z)
  congr 1
  funext z
  rw [hHeq τ hτI z, hEf τ hτI]

/-- Interval integrability of the flux integral over the domain. -/
theorem interval_flux (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < T) :
    IntervalIntegrable (fun τ => ∫ z in I.geom.domain,
      (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) volume s t := by
  classical
  obtain ⟨K1, hK1, hK1b⟩ := lint_flux_le I hΛ hR
  have hEm := (field_basic hS).2
  set H : ℝ × Phase → ℝ := (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set Phase)).piecewise
    (fun p : ℝ × Phase => h p.1 p.2) (fun _ => (0 : ℝ)) with hHdef
  have hH : Measurable H :=
    ContinuousOn.measurable_piecewise hS.smooth.continuousOn continuousOn_const
      (measurableSet_Ioo.prod MeasurableSet.univ)
  have hHeq : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ z, H (τ, z) = h τ z := fun τ hτ z =>
    Set.piecewise_eq_of_mem _ _ _ (Set.mk_mem_prod hτ (Set.mem_univ z))
  have hEf : ∀ τ ∈ Ioo (0 : ℝ) T, Efield I T h τ = fieldOf I h τ := fun τ hτ => by
    funext x
    unfold Efield
    rw [if_pos hτ]
  have hGm : Measurable fun p : ℝ × Phase =>
      (10 * ‖Efield I T h p.1 p.2.1‖ * ‖p.2.2‖ ^ 9 + 110 * I.σ * ‖p.2.2‖ ^ 8)
        * qTr Λ R (fun t z => H (t, z)) p.1 p.2 :=
    measurable_flux_joint (E := fun τ => Efield I T h τ) hEm I.σ R Λ hH
  have hbd : ∀ τ ∈ Ioc s t, ∫⁻ z in I.geom.domain,
      ‖(10 * ‖Efield I T h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8)
        * qTr Λ R (fun t z => H (t, z)) τ z‖ₑ ≤ K1 := by
    intro τ hτ
    have hτI : τ ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
    have hnn : ∀ z, 0 ≤ h τ z := fun z => hS.nonneg τ hτI z
    have hmeas : Measurable (h τ) := (slice_contDiff hS hτI).continuous.measurable
    have hmass : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 := (hS.mass τ hτI).le
    have hq : ∀ z, qTr Λ R (fun t z => H (t, z)) τ z = qTr Λ R h τ z := fun z => by
      simp only [qTr, hHeq τ hτI]
    have := hK1b h τ hmeas hnn hmass
    calc ∫⁻ z in I.geom.domain, ‖(10 * ‖Efield I T h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8)
          * qTr Λ R (fun t z => H (t, z)) τ z‖ₑ
        = ∫⁻ z in I.geom.domain, ‖(10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
            + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z‖ₑ :=
          lintegral_congr fun z => by rw [hq z, hEf τ hτI]
      _ ≤ K1 := this
  have hGint := intervalIntegrable_of_joint (measurableSet_domain' I.geom)
    (G := fun τ z => (10 * ‖Efield I T h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8)
        * qTr Λ R (fun t z => H (t, z)) τ z) hGm hK1 hst hbd
  refine (intervalIntegrable_congr ?_).1 hGint
  intro τ hτ
  rw [Set.uIoc_of_le hst] at hτ
  have hτI : τ ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
  show ∫ z in I.geom.domain, (10 * ‖Efield I T h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8)
        * qTr Λ R (fun t z => H (t, z)) τ z
    = ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8)
        * qTr Λ R h τ z
  congr 1
  funext z
  have hq : qTr Λ R (fun t z => H (t, z)) τ z = qTr Λ R h τ z := by
    simp only [qTr, hHeq τ hτI]
  rw [hq, hEf τ hτI]

/-- Pointwise error between `Φ(c)Θ'(h)` and `max(0,c) min(h,Λ)`, supported in `|v| ≤ R`. -/
lemma phi_theta_err (R Λ ε nv hh : ℝ) (hR : 0 ≤ R) (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hnv : 0 ≤ nv) (hh0 : 0 ≤ hh) {Φ Θ' : ℝ → ℝ} (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0)
    (hΦb : ∀ s, |Φ s - max 0 s| ≤ ε) (hΘb : |Θ' hh - min hh Λ| ≤ 2 * ε) :
    |Φ (R ^ 10 - nv ^ 10) * Θ' hh - max 0 (R ^ 10 - nv ^ 10) * min hh Λ|
      ≤ (2 * (R ^ 10 + 1) + Λ) * ε * (if nv ≤ R then 1 else 0) := by
  by_cases hle : nv ≤ R
  · rw [if_pos hle, mul_one]
    have hR10 : 0 ≤ R ^ 10 := pow_nonneg hR 10
    have hnv10 : 0 ≤ nv ^ 10 := pow_nonneg hnv 10
    have hφ0 : 0 ≤ max 0 (R ^ 10 - nv ^ 10) := le_max_left _ _
    have hφ1 : max 0 (R ^ 10 - nv ^ 10) ≤ R ^ 10 := max_le hR10 (by linarith)
    have hΦe := hΦb (R ^ 10 - nv ^ 10)
    rw [abs_le] at hΦe
    have ha : |Φ (R ^ 10 - nv ^ 10)| ≤ R ^ 10 + 1 := by
      rw [abs_le]
      constructor <;> linarith [hΦe.1, hΦe.2]
    have hm0 : 0 ≤ min hh Λ := le_min hh0 hΛ
    have hmΛ : min hh Λ ≤ Λ := min_le_right _ _
    have hm : |min hh Λ| ≤ Λ := by
      rw [abs_of_nonneg hm0]; exact hmΛ
    have hsplit : Φ (R ^ 10 - nv ^ 10) * Θ' hh - max 0 (R ^ 10 - nv ^ 10) * min hh Λ
        = Φ (R ^ 10 - nv ^ 10) * (Θ' hh - min hh Λ)
          + (Φ (R ^ 10 - nv ^ 10) - max 0 (R ^ 10 - nv ^ 10)) * min hh Λ := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |Φ (R ^ 10 - nv ^ 10)| * |Θ' hh - min hh Λ| ≤ (R ^ 10 + 1) * (2 * ε) :=
      mul_le_mul ha hΘb (abs_nonneg _) (by positivity)
    have t2 : |Φ (R ^ 10 - nv ^ 10) - max 0 (R ^ 10 - nv ^ 10)| * |min hh Λ| ≤ ε * Λ :=
      mul_le_mul (hΦb _) hm (abs_nonneg _) hε
    nlinarith [t1, t2]
  · rw [if_neg hle, mul_zero]
    have hlt : R < nv := lt_of_not_ge hle
    have hR10 : R ^ 10 < nv ^ 10 := pow_lt_pow_left₀ hlt hR (by norm_num)
    have hc : R ^ 10 - nv ^ 10 ≤ 0 := by linarith
    rw [hΦ0 _ hc, max_eq_left hc]
    simp

/-- The truncation `Θ_n` shifted up by `ε = 1/(n+1)`: concave, nonnegative on `[0,∞)`, bounded
there, and within `2ε` of `min(·,Λ)`. -/
theorem approx_theta (Λ : ℝ) (hΛ : 0 ≤ Λ) (n : ℕ) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Θ ∧ (∀ r, iteratedDeriv 2 Θ r ≤ 0) ∧
      (∀ r, 0 ≤ r → 0 ≤ Θ r) ∧ (∀ r, 0 ≤ r → |Θ r| ≤ Λ + 2) ∧
      ∀ r, |Θ r - min r Λ| ≤ 2 * (1 / ((n : ℝ) + 1)) := by
  obtain ⟨Θ0, hc, hconc, hb⟩ := trunc_approx Λ n
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine ⟨fun r => ε + Θ0 r, contDiff_const.add hc, fun r => ?_, fun r hr => ?_,
    fun r hr => ?_, fun r => ?_⟩
  · show iteratedDeriv 2 (fun r => ε + Θ0 r) r ≤ 0
    rw [iteratedDeriv_const_add (by norm_num : (0:ℕ) < 2)]
    exact hconc r
  · show 0 ≤ ε + Θ0 r
    have h1 := hb r
    rw [abs_le] at h1
    have h3 : 0 ≤ min r Λ := le_min hr hΛ
    linarith [h1.1]
  · show |ε + Θ0 r| ≤ Λ + 2
    have h1 := hb r
    rw [abs_le] at h1
    have h2 : min r Λ ≤ Λ := min_le_right _ _
    have h3 : 0 ≤ min r Λ := le_min hr hΛ
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  · show |ε + Θ0 r - min r Λ| ≤ 2 * ε
    have h1 := hb r
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]

/-- Joint measurable extension of a smooth solution (as in `field_basic_aux`). -/
lemma exists_joint_ext {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ} {I : Interaction}
    (hS : IsSmoothProbSolution I T fIn h) :
    ∃ H : ℝ × Phase → ℝ, Measurable H ∧ ∀ τ ∈ Ioo (0 : ℝ) T, ∀ z, H (τ, z) = h τ z := by
  refine ⟨(Ioo (0 : ℝ) T ×ˢ (Set.univ : Set Phase)).piecewise
    (fun p : ℝ × Phase => h p.1 p.2) (fun _ => (0 : ℝ)), ?_, fun τ hτ z => ?_⟩
  · exact ContinuousOn.measurable_piecewise hS.smooth.continuousOn continuousOn_const
      (measurableSet_Ioo.prod MeasurableSet.univ)
  · exact Set.piecewise_eq_of_mem _ _ _ (Set.mk_mem_prod hτ (Set.mem_univ z))

/-- Auxiliary lemma `measurable_qTr_joint` for the proof of `mR_integral_ineq`. -/
lemma measurable_qTr_joint {Λ R : ℝ} {H : ℝ × Phase → ℝ} (hH : Measurable H) :
    Measurable fun p : ℝ × Phase => qTr Λ R (fun t z => H (t, z)) p.1 p.2 := by
  have hn2 : Measurable fun p : ℝ × Phase => ‖p.2.2‖ :=
    measurable_norm.comp (measurable_snd.comp measurable_snd)
  unfold qTr
  exact Measurable.ite (measurableSet_lt hn2 measurable_const)
    ((hH.comp (measurable_fst.prodMk measurable_snd)).min measurable_const) measurable_const

/-- Auxiliary lemma `qTr_le_self` for the proof of `mR_integral_ineq`. -/
lemma qTr_le_self {Λ R : ℝ} {h : ℝ → Phase → ℝ} {τ : ℝ} (hnn : ∀ z, 0 ≤ h τ z) (z : Phase) :
    qTr Λ R h τ z ≤ h τ z := by
  unfold qTr
  split_ifs
  · exact min_le_left _ _
  · exact hnn z

/-- Auxiliary lemma `integrableOn_of_lint` for the proof of `mR_integral_ineq`. -/
lemma integrableOn_of_lint {f : Phase → ℝ} (hf : Measurable f) {D : Set Phase} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) (h : ∫⁻ z in D, ‖f z‖ₑ ≤ K) : IntegrableOn f D :=
  ⟨hf.aestronglyMeasurable, lt_of_le_of_lt h hK.lt_top⟩

/-- A measurable function between `0` and an integrable-in-lintegral bound is integrable on `D`. -/
lemma integrableOn_of_nonneg_le {f g : Phase → ℝ} {D : Set Phase} (hf : Measurable f)
    (hf0 : ∀ z, 0 ≤ f z) (hfg : ∀ z, f z ≤ g z) (hg : ∫⁻ z in D, ENNReal.ofReal (g z) ≤ 1) :
    IntegrableOn f D :=
  integrableOn_of_lint hf ENNReal.one_ne_top (by
    calc ∫⁻ z in D, ‖f z‖ₑ = ∫⁻ z in D, ENNReal.ofReal (f z) :=
          lintegral_congr fun z => enorm_real_eq (hf0 z)
      _ ≤ ∫⁻ z in D, ENNReal.ofReal (g z) := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hfg z)
      _ ≤ 1 := hg)

/-- The real integral of a nonnegative function with lintegral at most one is at most one. -/
lemma integral_le_one_of_lint {f : Phase → ℝ} {D : Set Phase} (hf : Measurable f)
    (hf0 : ∀ z, 0 ≤ f z) (hg : ∫⁻ z in D, ENNReal.ofReal (f z) ≤ 1) :
    ∫ z in D, f z ≤ 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hg)

/-- Auxiliary lemma `measurable_cutLb_slice` for the proof of `mR_integral_ineq`. -/
lemma measurable_cutLb_slice (σ g R ρ : ℝ) {E : Pos → Pos} (hE : Measurable E) :
    Measurable fun z : Phase => cutLb σ g R ρ E z := by
  have hEz : Measurable fun z : Phase => ‖E z.1‖ :=
    measurable_norm.comp (hE.comp measurable_fst)
  have hn2 : Measurable fun z : Phase => ‖z.2‖ := measurable_norm.comp measurable_snd
  unfold cutLb
  refine Measurable.ite (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const)
    ?_ measurable_const
  refine Measurable.ite (measurableSet_lt hn2 measurable_const) ?_ measurable_const
  exact (measurable_const.add ((measurable_const.mul hEz).mul (hn2.pow_const 9))).add
    (measurable_const.mul (hn2.pow_const 8))

/-- Auxiliary lemma `cutLb_nonneg` for the proof of `mR_integral_ineq`. -/
lemma cutLb_nonneg {σ g R ρ : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) (hR : 0 ≤ R) (E : Pos → Pos)
    (z : Phase) : 0 ≤ cutLb σ g R ρ E z := by
  have h0 : 0 ≤ R ^ 11 * g := mul_nonneg (pow_nonneg hR 11) hg
  unfold cutLb
  split_ifs with h1 h2 <;> try exact le_rfl
  exact add_nonneg (add_nonneg h0 (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
    (pow_nonneg (norm_nonneg _) 9))) (mul_nonneg (mul_nonneg (by norm_num) hσ.le)
    (pow_nonneg (norm_nonneg _) 8))

/-- Pointwise: `cutLb · Θ ≤ F + R^11 g q + δ cutLb` when `Θ ≤ min(·,Λ) + δ`. -/
lemma cutLb_theta_le {σ g R ρ Λ δ : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) (hg : 0 ≤ g) (hΛ : 0 ≤ Λ)
    (E : Pos → Pos) (z : Phase) {Θv hv : ℝ} (hhv : 0 ≤ hv) (hΘ : Θv ≤ min hv Λ + δ) :
    cutLb σ g R ρ E z * Θv ≤
      (10 * ‖E z.1‖ * ‖z.2‖ ^ 9 + 110 * σ * ‖z.2‖ ^ 8) * (if ‖z.2‖ < R then min hv Λ else 0)
        + R ^ 11 * g * (if ‖z.2‖ < R then min hv Λ else 0) + δ * cutLb σ g R ρ E z := by
  have hc := cutLb_nonneg (ρ := ρ) hσ hg hR E z
  have h1 : cutLb σ g R ρ E z * Θv ≤ cutLb σ g R ρ E z * (min hv Λ + δ) :=
    mul_le_mul_of_nonneg_left hΘ hc
  have h2 := cutLb_mul_le (ρ := ρ) hσ hR hg E z (le_min hhv hΛ)
  calc cutLb σ g R ρ E z * Θv ≤ cutLb σ g R ρ E z * (min hv Λ + δ) := h1
    _ = cutLb σ g R ρ E z * min hv Λ + δ * cutLb σ g R ρ E z := by ring
    _ ≤ _ := by linarith [h2]

/-- Auxiliary lemma `measurable_F_slice` for the proof of `mR_integral_ineq`. -/
lemma measurable_F_slice (I : Interaction) {Λ R : ℝ} {h : ℝ → Phase → ℝ} {τ : ℝ}
    (hm : Measurable (h τ)) :
    Measurable fun z : Phase => (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
      + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z := by
  have hfz : Measurable fun z : Phase => fieldOf I h τ z.1 :=
    (measurable_fieldOf_slice I hm).comp measurable_fst
  have hE : Measurable fun z : Phase => ‖fieldOf I h τ z.1‖ := measurable_norm.comp hfz
  have hn2 : Measurable fun z : Phase => ‖z.2‖ := measurable_norm.comp measurable_snd
  exact (((measurable_const.mul hE).mul (hn2.pow_const 9)).add
    (measurable_const.mul (hn2.pow_const 8))).mul (measurable_qTr_slice hm)

/-- Per-time bound of the truncated lower-bound integral by the flux, the cut-off mass and `cutLb`. -/
theorem cut_time_bound (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) {g ρ δ M : ℝ}
    (hg : 0 ≤ g) {Θ : ℝ → ℝ} (hΘc : Continuous Θ)
    (hΘup : ∀ r, 0 ≤ r → Θ r ≤ min r Λ + δ) (hΘM : ∀ r, 0 ≤ r → |Θ r| ≤ M)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) T) :
    ∫ z in I.geom.domain, cutLb I.σ g R ρ (fieldOf I h τ) z * Θ (h τ z)
      ≤ (∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
            + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
        + R ^ 11 * g * (∫ z in I.geom.domain, qTr Λ R h τ z)
        + δ * ∫ z in I.geom.domain, cutLb I.σ g R ρ (fieldOf I h τ) z := by
  have hnn : ∀ z, 0 ≤ h τ z := fun z => hS.nonneg τ hτ z
  have hm : Measurable (h τ) := (slice_contDiff hS hτ).continuous.measurable
  have hmass : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 := (hS.mass τ hτ).le
  have hEloc : LocallyIntegrable (fieldOf I h τ) volume := (field_basic hS).1 τ hτ
  have hEm : Measurable (fieldOf I h τ) := measurable_fieldOf_slice I hm
  have hΘh : Continuous fun z => Θ (h τ z) := hΘc.comp (slice_contDiff hS hτ).continuous
  have hC1 : IntegrableOn (fun z => cutLb I.σ g R ρ (fieldOf I h τ) z * Θ (h τ z))
      I.geom.domain :=
    integrableOn_cutLb_domain I hEloc hEm hR hΘh (M := M) fun z => hΘM _ (hnn z)
  have hC2 : IntegrableOn (fun z => (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
      + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) I.geom.domain := by
    obtain ⟨K, hK, hKb⟩ := lint_flux_le I hΛ hR
    exact integrableOn_of_lint (measurable_F_slice I hm) hK (hKb h τ hm hnn hmass)
  have hC3 : IntegrableOn (fun z => qTr Λ R h τ z) I.geom.domain :=
    integrableOn_of_nonneg_le (measurable_qTr_slice hm) (qTr_nonneg' hΛ hnn) (qTr_le_self hnn) hmass
  have hC4 : IntegrableOn (fun z => cutLb I.σ g R ρ (fieldOf I h τ) z) I.geom.domain := by
    obtain ⟨K, hK, hKb⟩ := lint_cutLb_le I (σ := I.σ) (g := g) (ρ := ρ) I.σ_pos hR
    exact integrableOn_of_lint (measurable_cutLb_slice I.σ g R ρ hEm) hK (hKb h τ hm hnn hmass)
  have hD : IntegrableOn (fun z => R ^ 11 * g * qTr Λ R h τ z) I.geom.domain :=
    Integrable.const_mul hC3 _
  have hE' : IntegrableOn (fun z => δ * cutLb I.σ g R ρ (fieldOf I h τ) z) I.geom.domain :=
    Integrable.const_mul hC4 _
  have hpt : ∀ z : Phase, cutLb I.σ g R ρ (fieldOf I h τ) z * Θ (h τ z)
      ≤ (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z
        + R ^ 11 * g * qTr Λ R h τ z + δ * cutLb I.σ g R ρ (fieldOf I h τ) z := by
    intro z
    have hv := cutLb_theta_le (σ := I.σ) (g := g) (R := R) (ρ := ρ) (Λ := Λ) (δ := δ)
      I.σ_pos hR hg hΛ (fieldOf I h τ) z (hhv := hnn z) (hΘ := hΘup (h τ z) (hnn z))
    have e : qTr Λ R h τ z = if ‖z.2‖ < R then min (h τ z) Λ else 0 := rfl
    rw [e]
    exact hv
  have hsum1 : IntegrableOn (fun z : Phase => (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
      + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z + R ^ 11 * g * qTr Λ R h τ z) I.geom.domain :=
    hC2.add hD
  have hsum : IntegrableOn (fun z : Phase => (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
      + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z + R ^ 11 * g * qTr Λ R h τ z
      + δ * cutLb I.σ g R ρ (fieldOf I h τ) z) I.geom.domain :=
    hsum1.add hE'
  calc ∫ z in I.geom.domain, cutLb I.σ g R ρ (fieldOf I h τ) z * Θ (h τ z)
      ≤ ∫ z in I.geom.domain, ((10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
            + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z
          + R ^ 11 * g * qTr Λ R h τ z + δ * cutLb I.σ g R ρ (fieldOf I h τ) z) :=
        integral_mono hC1 hsum hpt
    _ = (∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
            + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
          + R ^ 11 * g * (∫ z in I.geom.domain, qTr Λ R h τ z)
          + δ * ∫ z in I.geom.domain, cutLb I.σ g R ρ (fieldOf I h τ) z := by
        rw [integral_add hsum1 hE', integral_add hC2 hD, integral_const_mul,
          integral_const_mul]

/-- The phase-space box `closedBall ρ ×ˢ closedBall R`, as an indicator with value one. -/
noncomputable def boxInd (ρ R : ℝ) (z : Phase) : ℝ :=
  (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) R).indicator (fun _ => (1 : ℝ)) z

/-- Auxiliary lemma `integrable_boxInd` for the proof of `mR_integral_ineq`. -/
lemma integrable_boxInd (ρ R : ℝ) : Integrable (boxInd ρ R) := by
  have hfin : volume (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) R) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_closedBall_lt_top).ne (measure_closedBall_lt_top).ne
  exact (integrableOn_const hfin (by simp)).integrable_indicator
    (measurableSet_closedBall.prod measurableSet_closedBall)

/-- Localization of a cut-off test integrand: `|χ f| ≤ B · boxInd` when `f` is bounded by `B`
inside the velocity ball, vanishes outside it, and `χ` is supported in `‖x‖ ≤ ρ`. -/
lemma box_bound (G : Geometry) {χ : Pos → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    {ρ R : ℝ} (hsupp : ∀ x ∈ G.cell, ρ < ‖x‖ → χ x = 0)
    {f : Phase → ℝ} {B : ℝ} (hf : ∀ z : Phase, z.1 ∈ G.cell → ‖z.2‖ ≤ R → |f z| ≤ B)
    (hf0 : ∀ z : Phase, R < ‖z.2‖ → f z = 0) (z : Phase) (hz : z.1 ∈ G.cell) :
    |χ z.1 * f z| ≤ B * boxInd ρ R z := by
  unfold boxInd
  by_cases hS : ‖z.1‖ ≤ ρ ∧ ‖z.2‖ ≤ R
  · have hmem : z ∈ Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) R :=
      ⟨by simpa using hS.1, by simpa using hS.2⟩
    rw [Set.indicator_of_mem hmem, mul_one, abs_mul, abs_of_nonneg (hχ0 _)]
    calc χ z.1 * |f z| ≤ 1 * B := mul_le_mul (hχ1 _) (hf z hz hS.2) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  · have hnmem : z ∉ Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) R := by
      intro hm
      exact hS ⟨by simpa using hm.1, by simpa using hm.2⟩
    rw [Set.indicator_of_notMem hnmem, mul_zero]
    by_cases h1 : ‖z.1‖ ≤ ρ
    · have h2 : R < ‖z.2‖ := not_le.1 (fun h2 => hS ⟨h1, h2⟩)
      rw [hf0 z h2, mul_zero, abs_zero]
    · rw [hsupp z.1 hz (not_le.1 h1), zero_mul, abs_zero]

/-- Integrability on the domain of a measurable function dominated by a box indicator. -/
lemma integrableOn_box (G : Geometry) {f : Phase → ℝ} (hf : Measurable f) {B ρ R : ℝ}
    (hbd : ∀ z : Phase, z.1 ∈ G.cell → |f z| ≤ B * boxInd ρ R z) :
    IntegrableOn f G.domain := by
  refine Integrable.mono' ((integrable_boxInd ρ R).const_mul B).restrict
    hf.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (measurableSet_domain' G) fun z hz => ?_
  rw [Real.norm_eq_abs]
  exact hbd z hz.1

/-- Uniform bound: the difference of the cut-off test integrals `χΦ_nΘ̃_n(h)` and `χ φ min(h,Λ)`
at a fixed time is at most `(2(R^10+1)+Λ) ε` times the (n-independent) box mass. -/
theorem Y_diff_bound (G : Geometry) {χ : Pos → ℝ} (hχc : Continuous χ) (hχ0 : ∀ x, 0 ≤ χ x)
    (hχ1 : ∀ x, χ x ≤ 1) {ρ R Λ ε : ℝ} (hR : 0 ≤ R) (hΛ : 0 ≤ Λ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsupp : ∀ x ∈ G.cell, ρ < ‖x‖ → χ x = 0)
    {Φ Θ : ℝ → ℝ} (hΦc : Continuous Φ) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0)
    (hΦb : ∀ s, |Φ s - max 0 s| ≤ ε) (hΘc : Continuous Θ) (hΘb : ∀ r, |Θ r - min r Λ| ≤ 2 * ε)
    {hz : Phase → ℝ} (hzm : Measurable hz) (hnn : ∀ z, 0 ≤ hz z) :
    |(∫ z in G.domain, χ z.1 * Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z))
        - ∫ z in G.domain, χ z.1 * (max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ)|
      ≤ (2 * (R ^ 10 + 1) + Λ) * ε * ∫ z in G.domain, boxInd ρ R z := by
  have hR10 : 0 ≤ R ^ 10 := pow_nonneg hR 10
  have hcont2 : Continuous fun z : Phase => R ^ 10 - ‖z.2‖ ^ 10 :=
    continuous_const.sub ((continuous_norm.comp continuous_snd).pow 10)
  have hΦm : Measurable fun z : Phase => Φ (R ^ 10 - ‖z.2‖ ^ 10) :=
    (hΦc.comp hcont2).measurable
  have hφm : Measurable fun z : Phase => max 0 (R ^ 10 - ‖z.2‖ ^ 10) :=
    (continuous_const.max hcont2).measurable
  have hΘm : Measurable fun z : Phase => Θ (hz z) := hΘc.measurable.comp hzm
  have hminm : Measurable fun z : Phase => min (hz z) Λ := hzm.min measurable_const
  have hχm : Measurable fun z : Phase => χ z.1 := hχc.measurable.comp measurable_fst
  have hdm : Measurable fun z : Phase => Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z)
      - max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ := (hΦm.mul hΘm).sub (hφm.mul hminm)
  have hcneg : ∀ z : Phase, R < ‖z.2‖ → R ^ 10 - ‖z.2‖ ^ 10 < 0 := fun z hlt => by
    have : R ^ 10 < ‖z.2‖ ^ 10 := pow_lt_pow_left₀ hlt hR (by norm_num)
    linarith
  have hbdiff : ∀ z : Phase, z.1 ∈ G.cell → ‖z.2‖ ≤ R →
      |Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z) - max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ|
        ≤ (2 * (R ^ 10 + 1) + Λ) * ε := fun z _ hle => by
    have := phi_theta_err R Λ ε ‖z.2‖ (hz z) hR hΛ hε0 hε1 (norm_nonneg _) (hnn z) hΦ0 hΦb
      (hΘb (hz z))
    rwa [if_pos hle, mul_one] at this
  have hdzero : ∀ z : Phase, R < ‖z.2‖ →
      Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z) - max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ = 0 :=
    fun z hlt => by
      rw [hΦ0 _ (hcneg z hlt).le, max_eq_left (hcneg z hlt).le]
      ring
  have hbmin : ∀ z : Phase,
      |max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ| ≤ R ^ 10 * Λ := fun z => by
    have hmax0 : 0 ≤ max 0 (R ^ 10 - ‖z.2‖ ^ 10) := le_max_left _ _
    have hmax1 : max 0 (R ^ 10 - ‖z.2‖ ^ 10) ≤ R ^ 10 :=
      max_le hR10 (by linarith [pow_nonneg (norm_nonneg z.2) 10])
    have hmin0 : 0 ≤ min (hz z) Λ := le_min (hnn z) hΛ
    have hmin1 : min (hz z) Λ ≤ Λ := min_le_right _ _
    rw [abs_of_nonneg (mul_nonneg hmax0 hmin0)]
    exact mul_le_mul hmax1 hmin1 hmin0 hR10
  have hzeromin : ∀ z : Phase, R < ‖z.2‖ →
      max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ = 0 := fun z hlt => by
    rw [max_eq_left (hcneg z hlt).le, zero_mul]
  have hI1 : IntegrableOn (fun z : Phase => χ z.1 * (Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z)
      - max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ)) G.domain :=
    integrableOn_box G (hχm.mul hdm) (B := (2 * (R ^ 10 + 1) + Λ) * ε) (ρ := ρ) (R := R)
      (fun z hzD => box_bound G hχ0 hχ1 hsupp
        (f := fun z => Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z)
          - max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ)
        (fun z' hz' h2 => hbdiff z' hz' h2) (fun z' h1 => hdzero z' h1) z hzD)
  have hI2 : IntegrableOn (fun z : Phase => χ z.1 * (max 0 (R ^ 10 - ‖z.2‖ ^ 10)
      * min (hz z) Λ)) G.domain :=
    integrableOn_box G (hχm.mul (hφm.mul hminm)) (B := R ^ 10 * Λ) (ρ := ρ) (R := R)
      (fun z hzD => box_bound G hχ0 hχ1 hsupp
        (f := fun z => max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ)
        (fun z' _ _ => hbmin z') (fun z' h1 => hzeromin z' h1) z hzD)
  have hsplit : (fun z : Phase => χ z.1 * Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z))
      = fun z : Phase => χ z.1 * (Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z)
          - max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ)
        + χ z.1 * (max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ) :=
    funext fun z => by ring
  have e : (∫ z in G.domain, χ z.1 * Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z))
      - ∫ z in G.domain, χ z.1 * (max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ)
      = ∫ z in G.domain, χ z.1 * (Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z)
          - max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ) := by
    rw [hsplit, integral_add hI1 hI2, add_sub_cancel_right]
  rw [e]
  have hae : ∀ᵐ z ∂(volume.restrict G.domain),
      ‖χ z.1 * (Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z) - max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ)‖
        ≤ (2 * (R ^ 10 + 1) + Λ) * ε * boxInd ρ R z :=
    ae_restrict_of_forall_mem (measurableSet_domain' G) fun z hzD => by
      rw [Real.norm_eq_abs]
      exact box_bound G hχ0 hχ1 hsupp
        (f := fun z => Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (hz z)
          - max 0 (R ^ 10 - ‖z.2‖ ^ 10) * min (hz z) Λ)
        (fun z' hz' h2 => hbdiff z' hz' h2) (fun z' h1 => hdzero z' h1) z hzD.1
  have hnorm := norm_integral_le_of_norm_le
    ((integrable_boxInd ρ R).const_mul ((2 * (R ^ 10 + 1) + Λ) * ε)).restrict hae
  rw [integral_const_mul, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- Auxiliary theorem `interval_qTr` for the proof of `mR_integral_ineq`. -/
theorem interval_qTr (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Λ R : ℝ} (hΛ : 0 ≤ Λ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < T) :
    IntervalIntegrable (fun τ => ∫ z in I.geom.domain, qTr Λ R h τ z) volume s t := by
  obtain ⟨H, hH, hHeq⟩ := exists_joint_ext hS
  have hGm := measurable_qTr_joint (Λ := Λ) (R := R) hH
  have hbd : ∀ τ ∈ Ioc s t, ∫⁻ z in I.geom.domain, ‖qTr Λ R (fun t z => H (t, z)) τ z‖ₑ ≤ 1 := by
    intro τ hτ
    have hτI : τ ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
    have hnn : ∀ z, 0 ≤ h τ z := fun z => hS.nonneg τ hτI z
    have hm : Measurable (h τ) := (slice_contDiff hS hτI).continuous.measurable
    have hmass : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 := (hS.mass τ hτI).le
    have hq : ∀ z, qTr Λ R (fun t z => H (t, z)) τ z = qTr Λ R h τ z := fun z => by
      simp only [qTr, hHeq τ hτI]
    calc ∫⁻ z in I.geom.domain, ‖qTr Λ R (fun t z => H (t, z)) τ z‖ₑ
        = ∫⁻ z in I.geom.domain, ENNReal.ofReal (qTr Λ R h τ z) :=
          lintegral_congr fun z => by rw [hq z]; exact enorm_real_eq (qTr_nonneg' hΛ hnn z)
      _ ≤ ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (qTr_le_self hnn z)
      _ ≤ 1 := hmass
  have hGint := intervalIntegrable_of_joint (measurableSet_domain' I.geom)
    (G := fun τ z => qTr Λ R (fun t z => H (t, z)) τ z) hGm ENNReal.one_ne_top hst hbd
  refine (intervalIntegrable_congr ?_).1 hGint
  intro τ hτ
  rw [Set.uIoc_of_le hst] at hτ
  have hτI : τ ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
  show ∫ z in I.geom.domain, qTr Λ R (fun t z => H (t, z)) τ z
    = ∫ z in I.geom.domain, qTr Λ R h τ z
  congr 1
  funext z
  simp only [qTr, hHeq τ hτI]

/-- Auxiliary lemma `domain_fst` for the proof of `mR_integral_ineq`. -/
lemma domain_fst {G : Geometry} {z : Phase} (hz : z ∈ G.domain) : z.1 ∈ G.cell := hz.1

/-- A family of spatial cut-offs `χ_k` (radii `ρ_k`, gradient bounds `g_k → 0`) used in the
limit argument for `m_R`. -/
structure CutFamily (I : Interaction) where
  χ : ℕ → Pos → ℝ
  ρ : ℕ → ℝ
  g : ℕ → ℝ
  hχc : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k)
  hχ0 : ∀ k x, 0 ≤ χ k x
  hχ1 : ∀ k x, χ k x ≤ 1
  hg : ∀ k x, ‖gradient (χ k) x‖ ≤ g k
  hg0 : ∀ k, 0 ≤ g k
  hglim : Tendsto g atTop (𝓝 0)
  hsupp : ∀ k x, x ∈ I.geom.cell → ρ k < ‖x‖ → χ k x = 0
  hχlim : ∀ x, ∀ᶠ k in atTop, χ k x = 1
  hpt : ∀ k (Φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) Φ → (∀ s, s ≤ 0 → Φ s = 0) → ∀ R : ℝ, 0 ≤ R →
    ∀ (E : Pos → Pos) (z : Phase), z ∈ I.geom.domain → ρ k < ‖z.1‖ →
      pdeOp I E (fun w : Phase => χ k w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10)) z = 0
  hPT : ∀ k (Φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) Φ → (∀ s, s ≤ 0 → Φ s = 0) → ∀ R : ℝ, 0 ≤ R →
    IsPhaseTest I.geom (fun w : Phase => χ k w.1 * Φ (R ^ 10 - ‖w.2‖ ^ 10))

/-- Auxiliary theorem `cutFamily_exists` for the proof of `mR_integral_ineq`. -/
theorem cutFamily_exists (I : Interaction) : Nonempty (CutFamily I) := by
  have hcases : I.geom = Geometry.whole ∨ I.geom = Geometry.torus := by
    cases hI : I.geom <;> simp
  rcases hcases with hw | hτ
  · obtain ⟨C, hC0, hC⟩ := cutFn_grad_bound
    have hglim : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun k => ?_
      simp [Function.comp_def]
    have hχlim : ∀ x : Pos, ∀ᶠ k : ℕ in atTop, cutFn ((k : ℝ) + 1) x = 1 := fun x => by
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
      apply cutFn_one (by positivity)
      have h1 : (⌈‖x‖⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
      linarith [Nat.le_ceil ‖x‖]
    refine ⟨{ χ := fun k => cutFn ((k : ℝ) + 1)
              ρ := fun k => 2 * ((k : ℝ) + 1)
              g := fun k => C / ((k : ℝ) + 1)
              hχc := fun k => cutFn_contDiff _
              hχ0 := fun k x => cutFn_nonneg _ x
              hχ1 := fun k x => cutFn_le_one _ x
              hg := fun k x => hC _ (by positivity) x
              hg0 := fun k => div_nonneg hC0 (by positivity)
              hglim := hglim
              hsupp := fun k x _ hx => cutFn_zero_of (by positivity) hx.le
              hχlim := hχlim
              hpt := fun k Φ _ _ R _ E z _ hz => pdeOp_cut_zero (I := I) (by positivity) E z hz
              hPT := fun k Φ hΦc hΦ0 R hR => by
                rw [hw]
                exact isPhaseTest_cut hΦc hΦ0 (by positivity) hR }⟩
  · refine ⟨{ χ := fun _ _ => 1
              ρ := fun _ => 2
              g := fun _ => 0
              hχc := fun _ => contDiff_const
              hχ0 := fun _ _ => zero_le_one
              hχ1 := fun _ _ => le_rfl
              hg := fun _ x => by
                have h0 : gradient (fun _ : Pos => (1 : ℝ)) x = 0 := gradient_const x 1
                simp [h0]
              hg0 := fun _ => le_rfl
              hglim := tendsto_const_nhds
              hsupp := fun _ x hx hlt => absurd
                (torus_cell_norm_le (x := x) (by rw [← hτ]; exact hx)) (not_le.2 hlt)
              hχlim := fun _ => Eventually.of_forall fun _ => rfl
              hpt := fun _ Φ _ _ R _ E z hz hlt => absurd
                (torus_cell_norm_le (x := z.1) (by rw [← hτ]; exact domain_fst hz)) (not_le.2 hlt)
              hPT := fun _ Φ hΦc hΦ0 R hR => by
                rw [hτ]
                simpa only [one_mul] using isPhaseTest_torus hΦc hΦ0 hR }⟩

/-- One approximation step: the time-integrated cut-off inequality for a fixed family member
and smooth test data `Φ`, `Θ` (with `|Θ - min(·,Λ)| ≤ δ`). -/
theorem cut_step (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 ≤ R)
    (F : CutFamily I) (k : ℕ) {Φ Θ : ℝ → ℝ} {δ : ℝ}
    (hΦc : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : ∀ s, s ≤ 0 → Φ s = 0)
    (hΦ1 : ∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1) (hΦ2 : ∀ s, 0 ≤ iteratedDeriv 2 Φ s)
    (hΘc : ContDiff ℝ (⊤ : ℕ∞) Θ) (hconc : ∀ r, iteratedDeriv 2 Θ r ≤ 0)
    (hΘnn : ∀ r, 0 ≤ r → 0 ≤ Θ r) (hΘM : ∀ r, 0 ≤ r → |Θ r| ≤ Λ + 2)
    (hΘb : ∀ r, |Θ r - min r Λ| ≤ δ)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    -(∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
          + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      - R ^ 11 * F.g k * (t - s)
      - δ * (∫ τ in s..t, ∫ z in I.geom.domain, cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z)
      ≤ (∫ z in I.geom.domain, F.χ k z.1 * Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (h t z))
        - ∫ z in I.geom.domain, F.χ k z.1 * Φ (R ^ 10 - ‖z.2‖ ^ 10) * Θ (h s z) := by
  have hΛ0 : 0 ≤ Λ := hΛ.le
  have hΘup : ∀ r, 0 ≤ r → Θ r ≤ min r Λ + δ := fun r _ => by
    have := (abs_le.1 (hΘb r)).2
    linarith
  have hKint : IntervalIntegrable
      (fun τ => ∫ z in I.geom.domain, cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z * Θ (h τ z))
      volume s t :=
    interval_cutLb I hS hΘc.continuous hΘM I.σ_pos hR hs hst.le ht
  have hcut := cut_core I hS hΦc hΦ0 hΦ1 hΦ2 (F.hχc k) (F.hχ0 k) (F.hχ1 k) hR (F.hg k)
    (fun E z hz hlt => F.hpt k Φ hΦc hΦ0 R hR E z hz hlt) (F.hPT k Φ hΦc hΦ0 R hR)
    hΘc hconc hΘnn hΘM hs hst ht hKint
  have hG1 := hKint
  have hG2 := interval_flux I hS hΛ0 hR hs hst.le ht
  have hG3 := interval_qTr I hS (R := R) hΛ0 hs hst.le ht
  have hG4 : IntervalIntegrable
      (fun τ => ∫ z in I.geom.domain, cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z) volume s t := by
    have := interval_cutLb I hS (Θ := fun _ => (1 : ℝ)) continuous_const (M := 1)
      (fun r _ => by norm_num) (g := F.g k) (ρ := F.ρ k) I.σ_pos hR hs hst.le ht
    simpa only [mul_one] using this
  have hc0 : 0 ≤ R ^ 11 * F.g k := mul_nonneg (pow_nonneg hR 11) (F.hg0 k)
  have hRHS : IntervalIntegrable (fun τ => (∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
      * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      + R ^ 11 * F.g k * (∫ z in I.geom.domain, qTr Λ R h τ z)
      + δ * ∫ z in I.geom.domain, cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z) volume s t :=
    (hG2.add (hG3.const_mul _)).add (hG4.const_mul _)
  have hmono := intervalIntegral.integral_mono_on hst.le hG1 hRHS (fun τ hτ => by
    have hτI : τ ∈ Ioo (0 : ℝ) T := ⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
    exact cut_time_bound I hS hΛ0 hR (F.hg0 k) hΘc.continuous hΘup hΘM hτI)
  have hsum : (∫ τ in s..t, ((∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
      + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      + R ^ 11 * F.g k * (∫ z in I.geom.domain, qTr Λ R h τ z)
      + δ * ∫ z in I.geom.domain, cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z)) =
      (∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
        + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      + R ^ 11 * F.g k * (∫ τ in s..t, ∫ z in I.geom.domain, qTr Λ R h τ z)
      + δ * ∫ τ in s..t, ∫ z in I.geom.domain, cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z := by
    rw [intervalIntegral.integral_add (hG2.add (hG3.const_mul _)) (hG4.const_mul _),
      intervalIntegral.integral_add hG2 (hG3.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hqle : ∀ τ ∈ Ioo (0 : ℝ) T, ∫ z in I.geom.domain, qTr Λ R h τ z ≤ 1 := by
    intro τ hτI
    have hnn : ∀ z, 0 ≤ h τ z := fun z => hS.nonneg τ hτI z
    have hm : Measurable (h τ) := (slice_contDiff hS hτI).continuous.measurable
    have hmass : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 := (hS.mass τ hτI).le
    exact integral_le_one_of_lint (measurable_qTr_slice hm) (qTr_nonneg' hΛ0 hnn)
      ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal (qTr_le_self hnn z)).trans hmass)
  have hG3le : ∫ τ in s..t, ∫ z in I.geom.domain, qTr Λ R h τ z ≤ t - s := by
    have := intervalIntegral.integral_mono_on hst.le hG3 (intervalIntegrable_const (c := (1:ℝ)))
      (fun τ hτ => hqle τ ⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩)
    simpa using this
  have hbound : ∫ τ in s..t, ∫ z in I.geom.domain, cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z
      * Θ (h τ z) ≤ (∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
        + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      + R ^ 11 * F.g k * (t - s)
      + δ * ∫ τ in s..t, ∫ z in I.geom.domain, cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z := by
    have h3 := mul_le_mul_of_nonneg_left hG3le hc0
    rw [hsum] at hmono
    linarith
  linarith

/-- Auxiliary lemma `inv_succ_nat_le_one` for the proof of `mR_integral_ineq`. -/
lemma inv_succ_nat_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The cut-off inequality with the approximation error removed (`n → ∞`). -/
theorem cut_limit_n (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 ≤ R)
    (F : CutFamily I) (k : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    -(∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
          + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      - R ^ 11 * F.g k * (t - s)
      ≤ (∫ z in I.geom.domain, F.χ k z.1 * (phiR R z * min (h t z) Λ))
        - ∫ z in I.geom.domain, F.χ k z.1 * (phiR R z * min (h s z) Λ) := by
  have hΛ0 : 0 ≤ Λ := hΛ.le
  have htI : t ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs hst, ht⟩
  have hsI : s ∈ Ioo (0 : ℝ) T := ⟨hs, lt_trans hst ht⟩
  have hnnt : ∀ z, 0 ≤ h t z := fun z => hS.nonneg t htI z
  have hnns : ∀ z, 0 ≤ h s z := fun z => hS.nonneg s hsI z
  have hmt : Measurable (h t) := (slice_contDiff hS htI).continuous.measurable
  have hms : Measurable (h s) := (slice_contDiff hS hsI).continuous.measurable
  -- the n-dependent inequality, then the limit n → ∞
  have key : ∀ n : ℕ,
      (-(∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
          + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) - R ^ 11 * F.g k * (t - s))
        - (1 / ((n : ℝ) + 1)) * (2 * (∫ τ in s..t, ∫ z in I.geom.domain,
            cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z)
          + 2 * (2 * (R ^ 10 + 1) + Λ) * ∫ z in I.geom.domain, boxInd (F.ρ k) R z)
      ≤ (∫ z in I.geom.domain, F.χ k z.1 * (phiR R z * min (h t z) Λ))
        - ∫ z in I.geom.domain, F.χ k z.1 * (phiR R z * min (h s z) Λ) := by
    intro n
    obtain ⟨Φ, hΦc, hΦ0, hΦ1, hΦ2, hΦb⟩ := phi_approx n
    obtain ⟨Θ, hΘc, hconc, hΘnn, hΘM, hΘb⟩ := approx_theta Λ hΛ0 n
    have hst1 := cut_step I hS hΛ hR F k hΦc hΦ0 hΦ1 hΦ2 hΘc hconc hΘnn hΘM hΘb hs hst ht
    have hY_t := Y_diff_bound I.geom (F.hχc k).continuous (F.hχ0 k) (F.hχ1 k) hR hΛ0
      (by positivity) (inv_succ_nat_le_one n) (F.hsupp k) hΦc.continuous hΦ0 hΦb
      hΘc.continuous hΘb hmt hnnt
    have hY_s := Y_diff_bound I.geom (F.hχc k).continuous (F.hχ0 k) (F.hχ1 k) hR hΛ0
      (by positivity) (inv_succ_nat_le_one n) (F.hsupp k) hΦc.continuous hΦ0 hΦb
      hΘc.continuous hΘb hms hnns
    have hYt := (abs_le.1 hY_t)
    have hYs := (abs_le.1 hY_s)
    unfold phiR at hYt hYs ⊢
    nlinarith [hst1, hYt.1, hYt.2, hYs.1, hYs.2]
  -- limit in n
  have hlim : Tendsto (fun n : ℕ => (-(∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
          * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) - R ^ 11 * F.g k * (t - s))
        - (1 / ((n : ℝ) + 1)) * (2 * (∫ τ in s..t, ∫ z in I.geom.domain,
            cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z)
          + 2 * (2 * (R ^ 10 + 1) + Λ) * ∫ z in I.geom.domain, boxInd (F.ρ k) R z))
      atTop (𝓝 ((-(∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
          * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) - R ^ 11 * F.g k * (t - s))
        - 0 * (2 * (∫ τ in s..t, ∫ z in I.geom.domain,
            cutLb I.σ (F.g k) R (F.ρ k) (fieldOf I h τ) z)
          + 2 * (2 * (R ^ 10 + 1) + Λ) * ∫ z in I.geom.domain, boxInd (F.ρ k) R z))) :=
    tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _)
  have := le_of_tendsto hlim (Eventually.of_forall key)
  rw [zero_mul, sub_zero] at this
  exact this

/-- Dominated convergence in the cut-off index: `∫ χ_k φ min(h,Λ) → ∫ φ min(h,Λ)`. -/
theorem tendsto_Imin (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    (F : CutFamily I) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) T) :
    Tendsto (fun k => ∫ z in I.geom.domain, F.χ k z.1 * (phiR R z * min (h τ z) Λ)) atTop
      (𝓝 (∫ z in I.geom.domain, phiR R z * min (h τ z) Λ)) := by
  have hnn : ∀ z, 0 ≤ h τ z := fun z => hS.nonneg τ hτ z
  have hm : Measurable (h τ) := (slice_contDiff hS hτ).continuous.measurable
  have hmass : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h τ z) ≤ 1 := (hS.mass τ hτ).le
  have hcont2 : Continuous fun z : Phase => R ^ 10 - ‖z.2‖ ^ 10 :=
    continuous_const.sub ((continuous_norm.comp continuous_snd).pow 10)
  have hφm : Measurable fun z : Phase => phiR R z := by
    unfold phiR
    exact (continuous_const.max hcont2).measurable
  have hminm : Measurable fun z : Phase => min (h τ z) Λ := hm.min measurable_const
  have hχm : ∀ k, Measurable fun z : Phase => F.χ k z.1 := fun k =>
    (F.hχc k).continuous.measurable.comp measurable_fst
  have hR10 : 0 ≤ R ^ 10 := pow_nonneg hR 10
  have hphi0 : ∀ z : Phase, 0 ≤ phiR R z := fun z => by
    unfold phiR
    exact le_max_left _ _
  have hphi1 : ∀ z : Phase, phiR R z ≤ R ^ 10 := fun z => by
    unfold phiR
    exact max_le hR10 (by linarith [pow_nonneg (norm_nonneg z.2) 10])
  have hmin0 : ∀ z : Phase, 0 ≤ min (h τ z) Λ := fun z => le_min (hnn z) hΛ
  have hmin1 : ∀ z : Phase, min (h τ z) Λ ≤ h τ z := fun z => min_le_left _ _
  have hhint : IntegrableOn (fun z => h τ z) I.geom.domain :=
    integrableOn_of_nonneg_le hm hnn (fun z => le_rfl) hmass
  have hdom : IntegrableOn (fun z => R ^ 10 * h τ z) I.geom.domain := hhint.const_mul _
  refine tendsto_integral_filter_of_dominated_convergence (fun z => R ^ 10 * h τ z) ?_ ?_ hdom ?_
  · exact Eventually.of_forall fun k =>
      ((hχm k).mul (hφm.mul hminm)).aestronglyMeasurable
  · refine Eventually.of_forall fun k => ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (F.hχ0 k _)
      (mul_nonneg (hphi0 z) (hmin0 z)))]
    calc F.χ k z.1 * (phiR R z * min (h τ z) Λ) ≤ 1 * (R ^ 10 * h τ z) :=
          mul_le_mul (F.hχ1 k _) (mul_le_mul (hphi1 z) (hmin1 z) (hmin0 z) hR10)
            (mul_nonneg (hphi0 z) (hmin0 z)) zero_le_one
      _ = R ^ 10 * h τ z := one_mul _
  · refine ae_of_all _ fun z => ?_
    exact tendsto_const_nhds.congr' ((F.hχlim z.1).mono fun k hk => by simp [hk])

/-- The real form of the `m_R` inequality: `m_R(t) - m_R(s) ≤ ∫_s^t (flux)`. -/
theorem real_ineq (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Λ R : ℝ} (hΛ : 0 < Λ) (hR : 0 ≤ R)
    (F : CutFamily I) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    -(∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
          + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      ≤ (∫ z in I.geom.domain, phiR R z * min (h t z) Λ)
        - ∫ z in I.geom.domain, phiR R z * min (h s z) Λ := by
  have htI : t ∈ Ioo (0 : ℝ) T := ⟨lt_trans hs hst, ht⟩
  have hsI : s ∈ Ioo (0 : ℝ) T := ⟨hs, lt_trans hst ht⟩
  have hX : ∀ k : ℕ, -(∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
          + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) - R ^ 11 * F.g k * (t - s)
      ≤ (∫ z in I.geom.domain, F.χ k z.1 * (phiR R z * min (h t z) Λ))
        - ∫ z in I.geom.domain, F.χ k z.1 * (phiR R z * min (h s z) Λ) :=
    fun k => cut_limit_n I hS hΛ hR F k hs hst ht
  have hlimX : Tendsto (fun k : ℕ => -(∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
        * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) - R ^ 11 * F.g k * (t - s))
      atTop (𝓝 (-(∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
        * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) - R ^ 11 * 0 * (t - s))) :=
    tendsto_const_nhds.sub ((F.hglim.const_mul (R ^ 11)).mul_const (t - s))
  have hlimD := (tendsto_Imin I hS hΛ.le hR F htI).sub (tendsto_Imin I hS hΛ.le hR F hsI)
  have := le_of_tendsto_of_tendsto hlimX hlimD (Eventually.of_forall hX)
  simpa using this

/-- The integral inequality for `m_R` (R3.15, L307-308): `m_R(t) ≤ m_R(s) + ∫_s^t` flux rate. -/
theorem mR_integral_ineq {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hS : IsSmoothProbSolution I T fIn h) {Λ : ℝ} (hΛ : 0 < Λ) {R : ℝ} (hR : 2 ≤ R)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    ENNReal.ofReal (mR I.geom Λ R h t) ≤ ENNReal.ofReal (mR I.geom Λ R h s) +
      ∫⁻ τ in Ioc s t, mRate I Λ R h τ := by
  obtain ⟨F⟩ := cutFamily_exists I
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hΛ0 : 0 ≤ Λ := hΛ.le
  have hreal := real_ineq I hS hΛ hR0 F hs hst ht
  have hm_of : ∀ τ ∈ Ioo (0 : ℝ) T, Measurable (h τ) := fun τ hτ =>
    (slice_contDiff hS hτ).continuous.measurable
  have hnn_of : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ z, 0 ≤ h τ z := fun τ hτ z => hS.nonneg τ hτ z
  have hIoc : ∀ τ ∈ Ioc s t, τ ∈ Ioo (0 : ℝ) T := fun τ hτ =>
    ⟨lt_trans hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
  have hG2 := interval_flux I hS hΛ0 hR0 hs hst.le ht
  have hGI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).1 hG2
  have hGnn : 0 ≤ᵐ[volume.restrict (Ioc s t)] fun τ =>
      ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖ * ‖z.2‖ ^ 9
        + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z :=
    (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => by
      have hτI := hIoc τ hτ
      exact integral_nonneg fun z => mul_nonneg (by have := I.σ_pos; positivity)
        (qTr_nonneg' hΛ0 (hnn_of τ hτI) z)
  have hofX : ENNReal.ofReal (∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
      * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      = ∫⁻ τ in Ioc s t, ENNReal.ofReal (∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
        * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) := by
    rw [intervalIntegral.integral_of_le hst.le]
    exact ofReal_integral_eq_lintegral_ofReal hGI hGnn
  have hmono : ∫⁻ τ in Ioc s t, ENNReal.ofReal (∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
      * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z)
      ≤ ∫⁻ τ in Ioc s t, mRate I Λ R h τ :=
    lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ =>
      flux_ofReal_le I hΛ0 hR0 (hm_of τ (hIoc τ hτ)) (hnn_of τ (hIoc τ hτ)))
  have hA : ENNReal.ofReal (R ^ 10 - ∫ z in I.geom.domain, phiR R z * min (h t z) Λ)
      ≤ ENNReal.ofReal (R ^ 10 - ∫ z in I.geom.domain, phiR R z * min (h s z) Λ)
        + ENNReal.ofReal (∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
          * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) := by
    refine le_trans (ENNReal.ofReal_le_ofReal (by linarith)) ENNReal.ofReal_add_le
  unfold mR
  calc ENNReal.ofReal (R ^ 10 - ∫ z in I.geom.domain, phiR R z * min (h t z) Λ)
      ≤ ENNReal.ofReal (R ^ 10 - ∫ z in I.geom.domain, phiR R z * min (h s z) Λ)
        + ENNReal.ofReal (∫ τ in s..t, ∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
          * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) := hA
    _ = ENNReal.ofReal (R ^ 10 - ∫ z in I.geom.domain, phiR R z * min (h s z) Λ)
        + ∫⁻ τ in Ioc s t, ENNReal.ofReal (∫ z in I.geom.domain, (10 * ‖fieldOf I h τ z.1‖
          * ‖z.2‖ ^ 9 + 110 * I.σ * ‖z.2‖ ^ 8) * qTr Λ R h τ z) := by rw [hofX]
    _ ≤ _ := add_le_add le_rfl hmono

end VPFPChaos.Remark3
