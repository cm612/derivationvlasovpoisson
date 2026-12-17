module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Short.S4Average.Exponents
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The visit counters `I` and `H`

Realises the definitions at rev4 L576-582 (node A.S4.7; R4.4.7): with `r₀ = (Nτ)^{-1/2}`,
`I := ∫_{-τ log²N}^{τ log²N} e^{-|s|/τ} r₀² (r₀² + |R_s|²)^{-3/2} ds` and
`H := I/(1+I) + (1 + |R_0|²/m²)^{-2}`, and the claim `N ‖H‖_{row,1} ≲ 1` "since
`N τ r₀² = N m³ = 1`".
Lean form: `AvgCtx.Iint`, `AvgCtx.Hvisit`; `Hvisit_row_le` states `0 ≤ H ≤ 2`, the symmetry
`H(z,z') = H(z',z)` (both are hypotheses of Lemma 4, A.S3.8, see Q8) and the row bound
`N ∫ H(z,·) dμ_t ≤ C (log N)^κ` (the `≲` of §3, which allows a power of `log N`).
Differs from the paper: the symmetry and `H ≤ 2` are stated (needed by `OmitStatement`).

Main declarations: `AvgCtx.Iint`, `AvgCtx.Hvisit`, `Hvisit_row_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- `I(z, z') = ∫_{-τ log²N}^{τ log²N} e^{-|s|/τ} r₀² (r₀² + |R_s|²)^{-3/2} ds`
(rev4 L577; A.S4.7). -/
noncomputable def AvgCtx.Iint (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  ∫ s in (-(tauScale N * Real.log N ^ 2))..(tauScale N * Real.log N ^ 2),
    Real.exp (-|s| / tauScale N) * r0Scale N ^ 2 /
      (r0Scale N ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ)

/-- `H := I/(1+I) + (1 + |R_0|²/m²)^{-2}` (rev4 L578; A.S4.7). -/
noncomputable def AvgCtx.Hvisit (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  c.Iint N t z z' / (1 + c.Iint N t z z') + (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ)

/-- `I ≥ 0` (the integrand is nonnegative and the interval is oriented). -/
theorem AvgCtx.Iint_nonneg (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) : 0 ≤ c.Iint N t z z' := by
  unfold AvgCtx.Iint
  have hτ : 0 ≤ tauScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply intervalIntegral.integral_nonneg
  · have : 0 ≤ tauScale N * Real.log N ^ 2 := by positivity
    linarith
  · intro s _
    positivity

/-- `I(z', z) = I(z, z')` (`R_s` changes sign). -/
theorem AvgCtx.Iint_comm (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) :
    c.Iint N t z z' = c.Iint N t z' z := by
  unfold AvgCtx.Iint
  congr 1
  ext s
  simp only [AvgCtx.relPos]
  rw [← norm_neg, neg_sub]

/-- The second term of `H`: `(1 + |R_0|²/m²)^{-2}`, in `[0,1]` and symmetric. -/
theorem Hvisit_second_mem (N : ℕ) (z z' : Phase) :
    0 ≤ (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) ∧
      (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) ≤ 1 := by
  have h0 : 0 ≤ ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)⟩

/-- `I/(1+I) ∈ [0,1)` for `I ≥ 0`. -/
theorem frac_mem {I : ℝ} (hI : 0 ≤ I) : 0 ≤ I / (1 + I) ∧ I / (1 + I) ≤ 1 := by
  refine ⟨div_nonneg hI (by linarith), ?_⟩
  rw [div_le_one (by linarith)]; linarith

/-- Spatial-density comparison: for a nonnegative integrable `g` on `Pos`,
`∫ g(x) dμ_σ(x,v) ≤ |C| (∫ e^{-c'|v|} dv) ∫ g` (from `f_σ ≤ |C| e^{-c'|v|}`, Tonelli). -/
theorem integral_fst_le_of_vpBounds {ω : ℝ} {f : ℝ → Phase → ℝ} {σ c' C : ℝ} (hc' : 0 < c')
    (h : VPBounds ω f σ c' C) {g : Pos → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : Integrable g volume) :
    ∫ w, g w.1 ∂(vlasovMeasure f σ) ≤
      |C| * (∫ v : Pos, Real.exp (-(c' * ‖v‖))) * ∫ y, g y := by
  have hfc : Continuous (f σ) := by
    have : f σ = fun z => Real.exp (Real.log (f σ z)) := by
      funext z; rw [Real.exp_log (h.pos z)]
    rw [this]
    exact Real.continuous_exp.comp h.logContDiff.continuous
  have hE : Integrable (fun v : Pos => |C| * Real.exp (-(c' * ‖v‖))) volume :=
    (integrable_exp_neg_norm_pos hc').const_mul _
  have hG : Integrable (fun w : Phase => g w.1 * (|C| * Real.exp (-(c' * ‖w.2‖)))) volume := by
    have := Integrable.mul_prod (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos)) hg hE
    exact this
  rw [integral_vlasovMeasure hfc (fun z => (h.pos z).le)]
  have hle : ∫ w : Phase, f σ w * g w.1 ≤ ∫ w : Phase, g w.1 * (|C| * Real.exp (-(c' * ‖w.2‖))) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
      mul_nonneg (h.pos w).le (hg0 _)) hG (Filter.Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [mul_comm (f σ w)]
    exact mul_le_mul_of_nonneg_left ((h.decay w).trans (by
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)) (hg0 _)
  refine hle.trans (le_of_eq ?_)
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos)) g
      (fun v : Pos => |C| * Real.exp (-(c' * ‖v‖))), integral_const_mul]
  ring

/-- `(1 + |w|²)^{-2}` is integrable on `ℝ³`. -/
theorem integrable_one_add_sq_rpow : Integrable (fun w : Pos => (1 + ‖w‖ ^ 2) ^ (-2 : ℝ)) volume := by
  have h4 : Integrable (fun w : Pos => (1 + ‖w‖) ^ (-(4 : ℝ))) volume := by
    apply integrable_one_add_norm
    simp only [finrank_euclideanSpace_fin]; norm_num
  refine Integrable.mono' (h4.const_mul 4) ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (Continuous.rpow_const (by fun_prop) (fun w => Or.inl (by positivity))).aestronglyMeasurable
  · have ha := norm_nonneg w
    set a := ‖w‖ with ha'
    have e1 : (1 + a ^ 2) ^ (-2 : ℝ) = ((1 + a ^ 2) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    have e2 : (1 + a) ^ (-(4 : ℝ)) = ((1 + a) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), e1, e2]
    have h1 : (1 + a) ^ 4 ≤ 4 * (1 + a ^ 2) ^ 2 := by
      have : (1 + a) ^ 2 ≤ 2 * (1 + a ^ 2) := by nlinarith [sq_nonneg (1 - a)]
      calc (1 + a) ^ 4 = ((1 + a) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (1 + a ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 4 * (1 + a ^ 2) ^ 2 := by ring
    have h2 := inv_anti₀ (by positivity) h1
    calc ((1 + a ^ 2) ^ 2)⁻¹ = 4 * (4 * (1 + a ^ 2) ^ 2)⁻¹ := by field_simp
      _ ≤ 4 * ((1 + a) ^ 4)⁻¹ := by gcongr

/-- Row bound of the second term of `H` (`N m³ = 1`; `f_t ≤ C e^{-c'|v|}`, Tonelli, scaling of
`∫ (1+|w|²)^{-2} dw`). -/
theorem Hvisit_second_row :
    ∀ c' > 0, ∀ C : ℝ, ∃ C₀ : ℝ, ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
    ∀ N : ℕ, 1 ≤ N → ∀ z : Phase,
      (N : ℝ) * ∫ z', (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) ∂(vlasovMeasure f t) ≤ C₀ := by
  intro c' hc' C
  set J : ℝ := ∫ w : Pos, (1 + ‖w‖ ^ 2) ^ (-2 : ℝ) with hJ
  set Ev : ℝ := ∫ v : Pos, Real.exp (-(c' * ‖v‖)) with hEv
  have hJ0 : 0 ≤ J := integral_nonneg fun w => Real.rpow_nonneg (by positivity) _
  have hEv0 : 0 ≤ Ev := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨|C| * Ev * J, ?_⟩
  intro ω f t h N hN z
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : 0 < mScale N := mScale_pos hN
  set hfun : Pos → ℝ := fun w => (1 + ‖w‖ ^ 2) ^ (-2 : ℝ) with hhf
  set g : Pos → ℝ := fun y => (1 + ‖z.1 - y‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) with hg
  have hgeq : g = fun y => (fun w => hfun ((mScale N)⁻¹ • w)) (z.1 - y) := by
    funext y
    simp only [hg, hhf, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm)]
    congr 2
    field_simp
  have hgi : Integrable g volume := by
    rw [hgeq]
    exact (integrable_one_add_sq_rpow.comp_smul (inv_pos.2 hm).ne').comp_sub_left z.1
  have hg0 : ∀ y, 0 ≤ g y := fun y => Real.rpow_nonneg
    (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _))) _
  have hgint : ∫ y, g y = mScale N ^ 3 * J := by
    rw [hgeq, integral_sub_left_eq_self (fun w => hfun ((mScale N)⁻¹ • w)) volume z.1,
      Measure.integral_comp_smul]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  have key := integral_fst_le_of_vpBounds hc' h hg0 hgi
  have hN3 : (N : ℝ) * mScale N ^ 3 = 1 := (averaging_exponent_inequalities.2.2.2.1 N hN).2
  calc (N : ℝ) * ∫ z', g z'.1 ∂(vlasovMeasure f t) ≤ N * (|C| * Ev * ∫ y, g y) :=
        mul_le_mul_of_nonneg_left key hNpos.le
    _ = |C| * Ev * J * ((N : ℝ) * mScale N ^ 3) := by rw [hgint]; ring
    _ = |C| * Ev * J := by rw [hN3, mul_one]

/-- The radial truncated kernel `1_{s ≤ 1} (r² + s²)^{-3/2}`. -/
noncomputable def ballKer (r s : ℝ) : ℝ := if s ≤ 1 then 1 / (r ^ 2 + s ^ 2) ^ (3 / 2 : ℝ) else 0

/-- Nonnegativity. -/
theorem ballKer_nonneg (r s : ℝ) : 0 ≤ ballKer r s := by
  unfold ballKer; split_ifs <;> positivity

/-- `y² K ≤ 2/(r+y)`. -/
theorem sq_ballKer_le {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    y ^ 2 * ballKer r y ≤ 2 / (r + y) := by
  unfold ballKer
  split_ifs with h
  · set s := Real.sqrt (r ^ 2 + y ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = r ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hs3 : (r ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
      rw [← hs2, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s 3]
      norm_num
    rw [hs3]
    have hys : y ≤ s := by nlinarith
    have hrs : r ≤ s := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : y ^ 2 ≤ s ^ 2 := by nlinarith
    have h2 : r + y ≤ 2 * s := by linarith
    calc y ^ 2 * (r + y) ≤ s ^ 2 * (2 * s) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * s ^ 3 := by ring
  · simp; positivity

/-- Polar-coordinate bound `∫_{B₁} (r²+|y|²)^{-3/2} ≲ 1 + log(1/r)`. -/
theorem integral_ballKer {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫ y : Pos, ballKer r ‖y‖ ≤
      6 * (volume (Metric.ball (0 : Pos) 1)).toReal * (1 + Real.log (1 / r)) := by
  rw [integral_fun_norm_addHaar volume (fun s => ballKer r s)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul, Measure.real]
  have hint : IntegrableOn (fun y : ℝ => 2 / (r + y)) (Ioc 0 1) volume := by
    have : ContinuousOn (fun y : ℝ => 2 / (r + y)) (Icc 0 1) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun y hy => by
        have := hy.1; positivity)
    exact (this.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h1 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) * ballKer r y ≤ ∫ y in Ioi (0 : ℝ), (Ioc 0 1).indicator (fun y : ℝ => 2 / (r + y)) y := by
    refine integral_mono_of_nonneg ?_ ((hint.integrable_indicator measurableSet_Ioc).integrableOn) ?_
    · exact (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
        mul_nonneg (pow_nonneg (le_of_lt hy) _) (ballKer_nonneg r y))
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
      by_cases hy1 : y ≤ 1
      · rw [indicator_of_mem (show y ∈ Ioc 0 1 from ⟨hy, hy1⟩)]
        exact sq_ballKer_le hr hy
      · rw [indicator_of_notMem (show y ∉ Ioc 0 1 from fun h => hy1 h.2)]
        have : ballKer r y = 0 := by unfold ballKer; simp [hy1]
        simp [this]
  have h2 : ∫ y in Ioi (0 : ℝ), (Ioc 0 1).indicator (fun y : ℝ => 2 / (r + y)) y = 2 * (Real.log (1 + r) - Real.log r) := by
    rw [setIntegral_indicator measurableSet_Ioc, show Ioi (0:ℝ) ∩ Ioc 0 1 = Ioc 0 1 by
      ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; tauto,
      ← intervalIntegral.integral_of_le zero_le_one]
    have : ∀ y : ℝ, 2 / (r + y) = 2 * (y + r)⁻¹ := fun y => by rw [add_comm, div_eq_mul_inv]
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right (fun y => y⁻¹),
      integral_inv_of_pos (by linarith) (by linarith)]
    rw [zero_add, Real.log_div (by linarith) hr.ne']
  have hV : 0 ≤ (volume (Metric.ball (0 : Pos) 1)).toReal := ENNReal.toReal_nonneg
  have hl : Real.log (1 + r) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)
    linarith
  have hlog : Real.log (1 / r) = - Real.log r := by rw [one_div, Real.log_inv]
  rw [hlog]
  have h3 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) * ballKer r y ≤ 2 * (1 + - Real.log r) := by
    linarith
  norm_num at h3 ⊢
  have hV' : 0 ≤ (ENNReal.ofReal (Real.pi * 4 / 3)).toReal := ENNReal.toReal_nonneg
  nlinarith [mul_nonneg hV (sub_nonneg.2 h3), mul_nonneg hV' (sub_nonneg.2 h3)]
/-- `ballKer r s ≤ r⁻³`. -/
theorem ballKer_le {r : ℝ} (hr : 0 < r) (s : ℝ) : ballKer r s ≤ 1 / r ^ 3 := by
  unfold ballKer
  split_ifs
  · have h1 : r ^ 3 = (r ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 3]; norm_num
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg s]) (by norm_num))
  · positivity

/-- Measurability. -/
theorem measurable_ballKer (r : ℝ) : Measurable (ballKer r) := by
  unfold ballKer
  exact Measurable.ite (measurableSet_Iic) (by fun_prop) measurable_const

/-- Spatial kernel bound: `sup_x ∫ (r₀² + |x - y|²)^{-3/2} dμ_σ(y, w) ≲ (log N)^κ`, uniformly in
`σ` with `VPBounds`.  Hint: split `1 = 1_{|x-y| ≤ 1} + 1_{|x-y| > 1}`; on `|x-y| > 1` the integrand is
`≤ 1` and `μ_σ` is a probability measure; on the ball use `integral_fst_le_of_vpBounds` with
`g = 1_{B(x,1)} (r₀²+|x-·|²)^{-3/2}` and polar coordinates (`integral_fun_norm_addHaar`):
`∫_{B(0,1)} (r₀²+|y|²)^{-3/2} dy = 3 |B₁| ∫₀¹ y² (r₀²+y²)^{-3/2} dy ≤ 3 |B₁| (1/3 + log(1/r₀))`
(use `y²(r₀²+y²)^{-3/2} ≤ min(y²/r₀³, 1/y)`), and `log(1/r₀) = (13/30) log N`. -/
theorem spatial_kernel_bound :
    ∀ c' > 0, ∀ C : ℝ, ∃ Cb κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C → ∀ x : Pos,
      ∫ w, 1 / (r0Scale N ^ 2 + ‖x - w.1‖ ^ 2) ^ (3 / 2 : ℝ) ∂(vlasovMeasure f σ) ≤
        Cb * Real.log N ^ κ := by
  intro c' hc' C
  set V : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hV
  set Ev : ℝ := ∫ v : Pos, Real.exp (-(c' * ‖v‖)) with hEv
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hEv0 : 0 ≤ Ev := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨12 * |C| * Ev * V + 1, 1, 3, ?_⟩
  intro N hN ω f σ h x
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  set r := r0Scale N with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hNpos _
  have hr1 : r ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hlr : Real.log (1 / r) = 13 / 30 * Real.log N := by
    rw [one_div, Real.log_inv, hr, r0Scale, Real.log_rpow hNpos]; ring
  have hP := vlasovMeasure_isProbability h
  set μ := vlasovMeasure f σ with hμ
  set g : Pos → ℝ := fun y => ballKer r ‖x - y‖ with hg
  have hgm : Measurable g := (measurable_ballKer r).comp (measurable_const.sub measurable_id).norm
  have hg0 : ∀ y, 0 ≤ g y := fun y => ballKer_nonneg r _
  have hgi : Integrable g volume := by
    have hci : Integrable ((Metric.closedBall x 1).indicator (fun _ => 1 / r ^ 3)) volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine hci.mono' hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
    by_cases hy : y ∈ Metric.closedBall x 1
    · rw [indicator_of_mem hy]; exact ballKer_le hr0 _
    · rw [indicator_of_notMem hy]
      have : ballKer r ‖x - y‖ = 0 := by
        unfold ballKer
        have : ¬ ‖x - y‖ ≤ 1 := by
          intro h1; apply hy; rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1
        simp [this]
      simp [hg, this]
  have key := integral_fst_le_of_vpBounds hc' h hg0 hgi
  have hgint : ∫ y, g y = ∫ y : Pos, ballKer r ‖y‖ :=
    integral_sub_left_eq_self (fun y : Pos => ballKer r ‖y‖) volume x
  have hball := integral_ballKer hr0 hr1
  have hgbd : ∀ w : Phase, g w.1 ≤ 1 / r ^ 3 := fun w => ballKer_le hr0 _
  have hrhs : Integrable (fun w : Phase => g w.1 + 1) μ := by
    refine Integrable.add ?_ (integrable_const _)
    exact Integrable.of_bound (hgm.comp measurable_fst).aestronglyMeasurable (1 / r ^ 3)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hgbd w)
  have hle : ∫ w, 1 / (r ^ 2 + ‖x - w.1‖ ^ 2) ^ (3 / 2 : ℝ) ∂μ ≤ ∫ w, (g w.1 + 1) ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => by positivity) hrhs
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [hg, ballKer]
    split_ifs with h1
    · linarith
    · have h1 := not_le.1 h1
      have : (1 : ℝ) ≤ (r ^ 2 + ‖x - w.1‖ ^ 2) ^ (3 / 2 : ℝ) := by
        apply Real.one_le_rpow _ (by norm_num)
        nlinarith [sq_nonneg r]
      rw [div_le_iff₀ (by linarith)]
      linarith
  have hint1 : ∫ w, (g w.1 + 1) ∂μ = ∫ w, g w.1 ∂μ + 1 := by
    rw [integral_add (hrhs.sub (integrable_const (1:ℝ)) |>.congr (Filter.Eventually.of_forall fun w => by simp)) (integrable_const _)]
    simp
  have hmain : ∫ w, g w.1 ∂μ ≤ |C| * Ev * (6 * V * (1 + 13 / 30 * Real.log N)) := by
    refine key.trans ?_
    rw [hgint]
    have : ∫ y : Pos, ballKer r ‖y‖ ≤ 6 * V * (1 + 13 / 30 * Real.log N) := by
      rw [← hlr]; exact hball
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hfin : |C| * Ev * (6 * V * (1 + 13 / 30 * Real.log N)) ≤ 12 * |C| * Ev * V * Real.log N := by
    have h0 : 0 ≤ |C| * Ev * V := by positivity
    nlinarith
  rw [Real.rpow_one]
  linarith

/-- `∫_{-X}^{X} e^{-|s|/τ} ds ≤ 2τ`. -/
theorem exp_abs_integral_le {τ X : ℝ} (hτ : 0 < τ) (hX : 0 ≤ X) :
    ∫ s in Ioc (-X) X, Real.exp (-|s| / τ) ≤ 2 * τ := by
  have hc : Continuous fun s : ℝ => Real.exp (-|s| / τ) := by fun_prop
  have hI : ∫ s in Ioc (-X) X, Real.exp (-|s| / τ) = ∫ s in (-X)..X, Real.exp (-|s| / τ) :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  have hpos : ∫ s in (0:ℝ)..X, Real.exp (-|s| / τ) ≤ τ := by
    rw [intervalIntegral.integral_of_le hX]
    have e1 : ∫ s in Ioc 0 X, Real.exp (-|s| / τ) = ∫ s in Ioc 0 X, Real.exp (-(1/τ) * s) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [abs_of_pos hs.1]; congr 1; ring
    rw [e1]
    have ha : -(1/τ) < 0 := by have : 0 < 1/τ := by positivity
                               linarith
    have h2 : ∫ s in Ioc 0 X, Real.exp (-(1/τ) * s) ≤ ∫ s in Ioi (0:ℝ), Real.exp (-(1/τ) * s) :=
      setIntegral_mono_set (integrableOn_exp_mul_Ioi ha 0)
        (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    refine h2.trans (le_of_eq ?_)
    rw [integral_exp_mul_Ioi ha]
    simp
  have hneg : ∫ s in (-X)..(0:ℝ), Real.exp (-|s| / τ) = ∫ s in (0:ℝ)..X, Real.exp (-|s| / τ) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := X) (fun s : ℝ => Real.exp (-|s| / τ))
    simp only [abs_neg] at this
    rw [this]; simp
  rw [hI, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), hneg]
  linarith

/-- Local-in-time Liouville transport: `map_characteristic_eq` needs a Lipschitz bound of `E_τ`
for all `τ ∈ ℝ`, which `VPBounds` on `[-1, T+1]` does not give; this is the same statement with the
Lipschitz hypothesis on `[a, b] ∋ s, t` (`map_characteristic_eq_of_lipschitzOn`, Infra/VP/Transport). -/
theorem map_characteristic_eq_local {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {K : NNReal} {a b : ℝ}
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (selfField ω f t)) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (vlasovMeasure f t).map (φ s t) = vlasovMeasure f s :=
  map_characteristic_eq_of_lipschitzOn hω hf hLip h hs ht

/-- Tonelli + transport step for `I`: if the spatial kernel integrals are `≤ Bd` at all times
`σ ∈ [-1, T+1]`, then `I(z, ·)` is `μ_t`-integrable with `∫ I dμ_t ≤ 2 τ r₀² Bd`
(`τ log²N ≤ 1`).  Hint: `Iint` is the integral over `s ∈ [-X, X]` of a nonnegative function
continuous in `s`, measurable in `z'` (`φ_{t+s,t}` is measurable by
`measurePreserving_characteristic`; `measurable_uncurry_of_continuous_of_measurable`); Tonelli
(`lintegral_lintegral_swap`/`integral_integral_swap`) puts `∫ dμ_t(z')` inside; for fixed `s` the
characteristic `φ_{t+s,t}` pushes `μ_t` to `μ_{t+s}` (`map_characteristic_eq`, `t + s ∈ [-1, T+1]`
as `|s| ≤ X ≤ 1`), so `∫ (r₀²+|x_s - x'_s|²)^{-3/2} dμ_t(z') = ∫ (r₀²+|x_s - y|²)^{-3/2}
dμ_{t+s}(y,w) ≤ Bd`; finally `∫_{-X}^{X} e^{-|s|/τ} ds ≤ 2τ` (`integral_exp_neg_mul`-type). -/
theorem Iint_row_of_spatial :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 1 ≤ N → tauScale N * Real.log N ^ 2 ≤ 1 → ∀ Bd : ℝ,
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    (∀ σ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x : Pos,
      ∫ w, 1 / (r0Scale N ^ 2 + ‖x - w.1‖ ^ 2) ^ (3 / 2 : ℝ) ∂(vlasovMeasure c.f σ) ≤ Bd) →
    ∀ z : Phase, Integrable (fun z' => c.Iint N t z z') (vlasovMeasure c.f t) ∧
      ∫ z', c.Iint N t z z' ∂(vlasovMeasure c.f t) ≤ 2 * tauScale N * r0Scale N ^ 2 * Bd := by
  intro χ hχ ω hω T hT c' hc' C Ψ N hN hXN Bd c hc t ht hB z
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨-, hcω, adm⟩ := hc
  subst hcω
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set τ := tauScale N with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hNpos _
  set r := r0Scale N with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hNpos _
  set X := τ * Real.log N ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hmem : ∀ s ∈ Ioc (-X) X, t + s ∈ Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hb : ∀ σ ∈ Icc (-1 : ℝ) (T + 1), VPBounds c.ω c.f σ c' C := adm.bounds
  have hP := vlasovMeasure_isProbability (adm.bounds t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set μ := vlasovMeasure c.f t with hμ
  set ν : Measure ℝ := volume.restrict (Ioc (-X) X) with hν
  have hBd0 : 0 ≤ Bd := by
    refine le_trans ?_ (hB 0 ⟨by linarith, by linarith⟩ 0)
    exact integral_nonneg fun w => by positivity
  have hcont : Continuous (fun q : ℝ × ℝ × Phase => c.φ q.1 q.2.1 q.2.2) :=
    IsVlasovCharacteristic.continuous hω' adm.sol adm.char
  let F : Phase → ℝ → ℝ := fun z' s => Real.exp (-|s| / τ) * r ^ 2 /
    (r ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ)
  have hIF : ∀ z', c.Iint N t z z' = ∫ s in Ioc (-X) X, F z' s := by
    intro z'
    unfold AvgCtx.Iint
    rw [intervalIntegral.integral_of_le (by linarith)]
  have hφ1 : Continuous (fun p : Phase × ℝ => c.φ (t + p.2) t p.1) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => ((t + p.2, t, p.1) : ℝ × ℝ × Phase))
  have hφ2 : Continuous (fun p : Phase × ℝ => c.φ (t + p.2) t z) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => ((t + p.2, t, z) : ℝ × ℝ × Phase))
  have hden : ∀ z' s, 0 < (r ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ) := fun z' s =>
    Real.rpow_pos_of_pos (by positivity) _
  have hFcont : Continuous (Function.uncurry F) := by
    have hrel : Continuous (fun p : Phase × ℝ => c.relPos t p.2 z p.1) := by
      unfold AvgCtx.relPos AvgCtx.pathAt
      exact (continuous_fst.comp hφ2).sub (continuous_fst.comp hφ1)
    refine Continuous.div ?_ ?_ (fun p => (hden p.1 p.2).ne')
    · fun_prop
    · exact Continuous.rpow_const (by fun_prop) (fun p => Or.inl (by positivity))
  have hFb : ∀ z' s, ‖F z' s‖ ≤ 1 / r := by
    intro z' s
    have h0 : 0 ≤ F z' s := by
      have := hden z' s
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have h3 : r ^ 3 ≤ (r ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ) := by
      have h1 : r ^ 3 = (r ^ 2) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast r 3]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg ‖c.relPos t s z z'‖])
        (by norm_num)
    have hexp : Real.exp (-|s| / τ) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have := abs_nonneg s
      have : 0 ≤ |s| / τ := by positivity
      rw [neg_div]; linarith
    simp only [F]
    rw [div_le_div_iff₀ (hden z' s) hr0]
    calc Real.exp (-|s| / τ) * r ^ 2 * r ≤ 1 * r ^ 2 * r := by gcongr
      _ = r ^ 3 := by ring
      _ ≤ _ := by rw [one_mul]; exact h3
  have hint : Integrable (Function.uncurry F) (μ.prod ν) := by
    have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; simp⟩
    exact Integrable.of_bound hFcont.aestronglyMeasurable (1 / r)
      (Filter.Eventually.of_forall fun p => hFb p.1 p.2)
  have hLip : ∀ σ ∈ Icc (-1:ℝ) (T+1),
      LipschitzWith (Real.toNNReal C) (selfField c.ω c.f σ) := by
    intro σ hσ
    have hb := adm.bounds σ hσ
    refine lipschitzWith_of_nnNorm_fderiv_le (hb.fieldContDiff.differentiable (by norm_num))
      fun x => ?_
    rw [← NNReal.coe_le_coe]
    simpa using Or.inl (hb.fderiv_field_le x)
  have hslice : ∀ s ∈ Ioc (-X) X, ∫ z', F z' s ∂μ ≤ Real.exp (-|s| / τ) * r ^ 2 * Bd := by
    intro s hs
    have hσ := hmem s hs
    set x := (c.φ (t + s) t z).1 with hx
    have hm : Continuous (c.φ (t + s) t) :=
      hcont.comp (by fun_prop : Continuous fun z' : Phase => ((t + s, t, z') : ℝ × ℝ × Phase))
    have hF : ∀ z', F z' s = (Real.exp (-|s| / τ) * r ^ 2) *
        (fun w : Phase => 1 / (r ^ 2 + ‖x - w.1‖ ^ 2) ^ (3 / 2 : ℝ)) (c.φ (t + s) t z') := by
      intro z'
      simp only [F, AvgCtx.relPos, AvgCtx.pathAt]
      rw [mul_one_div]
    simp_rw [hF]
    rw [integral_const_mul]
    have hmap := map_characteristic_eq_local hω' adm.sol hLip adm.char hσ
      (show t ∈ Icc (-1 : ℝ) (T + 1) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hG : Continuous (fun w : Phase => 1 / (r ^ 2 + ‖x - w.1‖ ^ 2) ^ (3 / 2 : ℝ)) := by
      refine continuous_const.div (Continuous.rpow_const (by fun_prop) (fun w => Or.inl (by positivity))) (fun w => (Real.rpow_pos_of_pos (by positivity) _).ne')
    rw [← integral_map hm.aemeasurable hG.aestronglyMeasurable, hmap]
    exact mul_le_mul_of_nonneg_left (hB (t + s) hσ x) (by positivity)
  have hexpc : Continuous fun s : ℝ => Real.exp (-|s| / τ) * r ^ 2 * Bd := by fun_prop
  constructor
  · exact (hint.integral_prod_left).congr (Filter.Eventually.of_forall fun z' => (hIF z').symm)
  · have h1 : ∫ z', c.Iint N t z z' ∂μ = ∫ z', ∫ s, F z' s ∂ν ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      exact hIF z'
    rw [h1, integral_integral_swap hint]
    calc ∫ s, ∫ z', F z' s ∂μ ∂ν
        ≤ ∫ s, Real.exp (-|s| / τ) * r ^ 2 * Bd ∂ν :=
          integral_mono_ae hint.integral_prod_right
            (hexpc.integrableOn_Ioc) (ae_restrict_of_forall_mem measurableSet_Ioc hslice)
      _ = (∫ s in Ioc (-X) X, Real.exp (-|s| / τ)) * (r ^ 2 * Bd) := by
          rw [hν, ← integral_mul_const]; simp_rw [mul_assoc]
      _ ≤ (2 * τ) * (r ^ 2 * Bd) :=
          mul_le_mul_of_nonneg_right (exp_abs_integral_le hτ0 hX0) (by positivity)
      _ = 2 * τ * r ^ 2 * Bd := by ring

/-- Row bound of `I`, `N ∫ I(z, z') dμ_t(z') ≲ (log N)^κ`, together with integrability
(from `spatial_kernel_bound`, `Iint_row_of_spatial` and `N τ r₀² = 1`). -/
theorem Iint_row_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₇ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      Integrable (fun z' => c.Iint N t z z') (vlasovMeasure c.f t) ∧
      (N : ℝ) * ∫ z', c.Iint N t z z' ∂(vlasovMeasure c.f t) ≤ C₇ * Real.log N ^ κ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cb, κ, Nb, hb⟩ := spatial_kernel_bound c' hc' C
  have hX : Filter.Tendsto (fun N : ℕ => Real.log N ^ (2 : ℝ) * tauScale N) Filter.atTop
      (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 2 / 15)
      (by norm_num)).tendsto_div_nhds_zero
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp, tauScale, div_eq_mul_inv]
    rw [← Real.rpow_neg h0.le]
  obtain ⟨NX, hNX⟩ := Filter.eventually_atTop.1 (hX.eventually (Iic_mem_nhds (zero_lt_one : (0:ℝ) < 1)))
  refine ⟨2 * Cb, κ, max (max Nb NX) 1, ?_⟩
  intro N hN c hc t ht z
  have hNb : Nb ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNX' : NX ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hXN : tauScale N * Real.log N ^ 2 ≤ 1 := by
    have := hNX N hNX'
    rw [Real.rpow_two] at this
    linarith [mul_comm (tauScale N) (Real.log N ^ 2)]
  obtain ⟨hi, hle⟩ := Iint_row_of_spatial χ hχ ω hω T hT c' hc' C Ψ N hN1 hXN
    (Cb * Real.log N ^ κ) c hc t ht (fun σ hσ x => hb N hNb c.ω c.f σ (hc.2.2.bounds σ hσ) x) z
  refine ⟨hi, ?_⟩
  have h1 : (N : ℝ) * (tauScale N * r0Scale N ^ 2) = 1 := by
    have := (averaging_exponent_inequalities.2.2.2.1 N hN1).1
    linarith [mul_assoc (N : ℝ) (tauScale N) (r0Scale N ^ 2)]
  calc (N : ℝ) * ∫ z', c.Iint N t z z' ∂(vlasovMeasure c.f t)
      ≤ N * (2 * tauScale N * r0Scale N ^ 2 * (Cb * Real.log N ^ κ)) :=
        mul_le_mul_of_nonneg_left hle hNpos.le
    _ = 2 * (N * (tauScale N * r0Scale N ^ 2)) * (Cb * Real.log N ^ κ) := by ring
    _ = 2 * Cb * Real.log N ^ κ := by rw [h1]; ring

/-- **`H` is admissible for Lemma 4 and `N ‖H‖_{row,1} ≲ 1`** (A.S4.7; R4.4.7). -/
theorem Hvisit_row_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₇ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z z', 0 ≤ c.Hvisit N t z z' ∧ c.Hvisit N t z z' ≤ 2) ∧
      (∀ z z', c.Hvisit N t z z' = c.Hvisit N t z' z) ∧
      (∀ z, (N : ℝ) * ∫ z', c.Hvisit N t z z' ∂(vlasovMeasure c.f t) ≤
        C₇ * Real.log N ^ κ) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₇, κ, N₀, hI⟩ := Iint_row_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₀, hC₀⟩ := Hvisit_second_row c' hc' C
  refine ⟨|C₇| + |C₀|, max κ 0, max N₀ 3, ?_⟩
  intro N hN c hc t ht
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := hc.2.2.bounds t hmem
  have := vlasovMeasure_isProbability hb
  refine ⟨fun z z' => ?_, fun z z' => ?_, fun z => ?_⟩
  · have h1 := frac_mem (c.Iint_nonneg N t z z')
    have h2 := Hvisit_second_mem N z z'
    unfold AvgCtx.Hvisit
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · unfold AvgCtx.Hvisit
    rw [c.Iint_comm N t z z', norm_sub_rev]
  · obtain ⟨hIi, hIb⟩ := hI N hN0 c hc t ht z
    set μ := vlasovMeasure c.f t with hμ
    have hlog : 1 ≤ Real.log N := by
      have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have hBc : Continuous fun z' : Phase => (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) := by
      refine Continuous.rpow_const (by fun_prop) (fun z' => Or.inl ?_)
      have : 0 ≤ ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hBi : Integrable (fun z' : Phase => (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ)) μ :=
      Integrable.of_bound hBc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z' => by
        have := Hvisit_second_mem N z z'
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
    have hAm : AEStronglyMeasurable (fun z' => c.Iint N t z z' / (1 + c.Iint N t z z')) μ := by
      have hg : Measurable fun x : ℝ => x / (1 + x) :=
        measurable_id.div (measurable_const.add measurable_id)
      exact (hg.comp_aemeasurable hIi.aemeasurable).aestronglyMeasurable
    have hAle : ∀ z', c.Iint N t z z' / (1 + c.Iint N t z z') ≤ c.Iint N t z z' := by
      intro z'
      have h0 := c.Iint_nonneg N t z z'
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hAi : Integrable (fun z' => c.Iint N t z z' / (1 + c.Iint N t z z')) μ :=
      Integrable.mono' hIi hAm (Filter.Eventually.of_forall fun z' => by
        have := frac_mem (c.Iint_nonneg N t z z')
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact hAle z')
    have hsplit : ∫ z', c.Hvisit N t z z' ∂μ = (∫ z', c.Iint N t z z' / (1 + c.Iint N t z z') ∂μ) +
        ∫ z', (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) ∂μ := by
      unfold AvgCtx.Hvisit
      exact integral_add hAi hBi
    have hAI : ∫ z', c.Iint N t z z' / (1 + c.Iint N t z z') ∂μ ≤ ∫ z', c.Iint N t z z' ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' =>
        (frac_mem (c.Iint_nonneg N t z z')).1) hIi (Filter.Eventually.of_forall hAle)
    have hB := hC₀ c.ω c.f t hb N hN1 z
    have hlogκ : Real.log N ^ κ ≤ Real.log N ^ (max κ 0) :=
      Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
    have hlog0 : 1 ≤ Real.log N ^ (max κ 0) := Real.one_le_rpow hlog (le_max_right _ _)
    have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have e1 : C₇ * Real.log N ^ κ ≤ |C₇| * Real.log N ^ (max κ 0) :=
      mul_le_mul (le_abs_self _) hlogκ (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    have e2 : C₀ ≤ |C₀| * Real.log N ^ (max κ 0) := by
      calc C₀ ≤ |C₀| := le_abs_self _
        _ = |C₀| * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog0 (abs_nonneg _)
    rw [hsplit, mul_add]
    have := mul_le_mul_of_nonneg_left hAI hNpos
    nlinarith

end CoulombCutoff
