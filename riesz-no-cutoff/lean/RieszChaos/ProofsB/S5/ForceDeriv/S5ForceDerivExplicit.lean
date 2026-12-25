module
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivTransitionExplicit
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBounds03
public import RieszChaos.ProofsB.S4.S4Defs
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S4.S4Aux
/-!
# Explicit uniform order-one scaled force constants
This file exposes the explicit transition and outer constants for the
order-one derivative of `scaledPredictionQ`, and assembles the explicit
`PredictionScaledForceDerivInput ... 1` structures for both choices
`lval = signB row N` and `lval = signBPrime row N` with one common,
`N`-independent constant.
-/
@[expose] public section
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
namespace RieszChaos
/-! ## Explicit transition bound in scaled coordinates -/
lemma scaledPredictionQ_fderiv_transition_explicit
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {p : Phase}
    (hBY : predictionRadius row N lval ((signBPrime row N / signH row N) • p.2) ≤
      ‖signBPrime row N • p.1‖)
    (hY2B : ‖signBPrime row N • p.1‖ ≤
      2 * predictionRadius row N lval ((signBPrime row N / signH row N) • p.2)) :
    ‖iteratedFDeriv ℝ 1
        (fun q : Phase => scaledPredictionQ α χ row N lval
          (signBPrime row N) (signH row N) q) p‖ ≤
      (2 * lineTransitionMajorant α row χ hχ) * signH row N *
        predictionRadius row N lval ((signBPrime row N / signH row N) • p.2) ^
          (-α - ((1 : ℕ) : ℝ)) := by
  set b : ℝ := signBPrime row N with hbdef
  set h : ℝ := signH row N with hhdef
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hbne : b ≠ 0 := hbpos.ne'
  have hhne : h ≠ 0 := hhpos.ne'
  set Y : Pos := b • p.1 with hYdef
  set W : Pos := (b / h) • p.2 with hWdef
  set B : ℝ := predictionRadius row N lval W with hBdef
  have hBpos : 0 < B := predictionRadius_pos row hN hl W
  have hYne : Y ≠ 0 := by
    have hn : 0 < ‖Y‖ := lt_of_lt_of_le hBpos (by simpa [Y, W, hYdef, hWdef] using hBY)
    exact norm_pos_iff.mp hn
  let Qfun : Phase → Pos := fun z => predictionQ α χ row N lval z.1 z.2
  have hQdiff : DifferentiableAt ℝ Qfun (Y, W) :=
    differentiableAt_predictionQ_of_ne_zero hχ row hN hl Y W hYne
  let A : Phase →L[ℝ] Phase :=
    ((b : ℝ) • ContinuousLinearMap.fst ℝ Pos Pos).prod
      (((b / h : ℝ)) • ContinuousLinearMap.snd ℝ Pos Pos)
  let out : Pos →L[ℝ] Pos := (h / b : ℝ) • ContinuousLinearMap.id ℝ Pos
  have hA_apply : ∀ v : Phase, A v = (b • v.1, (b / h : ℝ) • v.2) := fun v => rfl
  have hAp : A p = (Y, W) := rfl
  have hfun : (fun q : Phase => scaledPredictionQ α χ row N lval b h q) =
      fun q : Phase => out (Qfun (A q)) := by
    funext q
    simp [scaledPredictionQ, Qfun, out, A, b, h]
  have hQdiff' : DifferentiableAt ℝ Qfun (A p) := by
    simpa [hAp] using hQdiff
  have hcomp : HasFDerivAt (fun q : Phase => Qfun (A q))
      ((fderiv ℝ Qfun (A p)).comp A) p := by
    have hA : HasFDerivAt (fun q : Phase => A q) A p := A.hasFDerivAt
    have h := hQdiff'.hasFDerivAt.comp p hA
    simpa [Qfun, Function.comp_def] using h
  have hout : HasFDerivAt (fun q : Phase => out (Qfun (A q)))
      (out.comp ((fderiv ℝ Qfun (A p)).comp A)) p :=
    out.hasFDerivAt.comp p hcomp
  have hexp : -α - ((1 : ℕ) : ℝ) = -(1 + α) := by push_cast; ring
  have hline_of : ∀ v : Phase,
      fderiv ℝ Qfun (A p) (A v) =
        predictionQLineDeriv α χ row N lval Y W (b • v.1) ((b / h : ℝ) • v.2) := by
    intro v
    have hAv : A v = (b • v.1, (b / h : ℝ) • v.2) := hA_apply v
    have hder := fderiv_apply_eq_deriv_line hQdiff (b • v.1, (b / h : ℝ) • v.2)
    rw [show A p = (Y, W) from hAp, hAv, hder]
    have hline := hasDerivAt_predictionQ_line (α := α) hχ row hN hl Y W
      (b • v.1) ((b / h : ℝ) • v.2) hYne
    have hfunline : (fun t : ℝ => Qfun ((Y, W) + t • ((b • v.1), ((b / h : ℝ) • v.2)))) =
        fun t : ℝ => predictionQ α χ row N lval (Y + t • (b • v.1))
          (W + t • ((b / h : ℝ) • v.2)) := by
      funext t
      simp only [Qfun, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    rw [hfunline]
    exact hline.deriv
  have hCtr_nonneg : 0 ≤ lineTransitionMajorant α row χ hχ :=
    lineTransitionMajorant_nonneg hα row hd hχ
  have hmain_bound : ∀ v : Phase,
      ‖(out.comp ((fderiv ℝ Qfun (A p)).comp A)) v‖ ≤
        2 * lineTransitionMajorant α row χ hχ * h *
          B ^ (-α - ((1 : ℕ) : ℝ)) * ‖v‖ := by
    intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hout_norm : ‖out ((fderiv ℝ Qfun (A p)) (A v))‖ =
        (h / b) * ‖(fderiv ℝ Qfun (A p)) (A v)‖ := by
      change ‖((h / b : ℝ) • ((fderiv ℝ Qfun (A p)) (A v)))‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hhpos hbpos)]
    rw [hout_norm, hline_of v]
    have hline_bound := predictionQLineDeriv_norm_le_transition_explicit hα hχ row hd hN hl hlh
      Y W (b • v.1) ((b / h : ℝ) • v.2)
      (by simpa [Y, W, hYdef, hWdef] using hBY)
      (by simpa [Y, W, hYdef, hWdef] using hY2B)
    have hρpos : 0 < predictionRho row N lval W :=
      predictionRho_pos row N lval W (predictionTheta_pos row hN hl)
    have hBρ : B / predictionRho row N lval W ≤ h := by
      simpa [B, h, W, hBdef, hWdef, hhdef] using
        predictionRadius_div_predictionRho_le (row := row) hd hN hl hlh W
    have hBρ' : B * (predictionRho row N lval W)⁻¹ ≤ h := by
      simpa [div_eq_mul_inv] using hBρ
    have hnv1 : ‖b • v.1‖ = b * ‖v.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
    have hnv2 : ‖(b / h : ℝ) • v.2‖ = (b / h) * ‖v.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbpos hhpos)]
    have hstep := mul_le_mul_of_nonneg_left hline_bound (div_nonneg hhpos.le hbpos.le)
    -- Normalize the expression
    have hrewrite : (h / b) *
        (lineTransitionMajorant α row χ hχ * B ^ (-(1 + α)) *
          (‖b • v.1‖ + B * (predictionRho row N lval W)⁻¹ * ‖(b / h : ℝ) • v.2‖)) =
        lineTransitionMajorant α row χ hχ * B ^ (-(1 + α)) *
          (h * ‖v.1‖ + B * (predictionRho row N lval W)⁻¹ * ‖v.2‖) := by
      rw [hnv1, hnv2]
      field_simp [hbpos.ne', hhpos.ne']
    have htail : h * ‖v.1‖ + B * (predictionRho row N lval W)⁻¹ * ‖v.2‖ ≤
        2 * h * ‖v‖ := by
      have hv1 : ‖v.1‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have hv2 : ‖v.2‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      have hterm2 : B * (predictionRho row N lval W)⁻¹ * ‖v.2‖ ≤ h * ‖v‖ := by
        have hnn : 0 ≤ ‖v.2‖ := norm_nonneg v.2
        calc B * (predictionRho row N lval W)⁻¹ * ‖v.2‖
            = (B * (predictionRho row N lval W)⁻¹) * ‖v.2‖ := by ring
          _ ≤ h * ‖v.2‖ := mul_le_mul_of_nonneg_right hBρ' hnn
          _ ≤ h * ‖v‖ := mul_le_mul_of_nonneg_left hv2 hhpos.le
      nlinarith [hhpos, hv1]
    have hcoef_nn : 0 ≤ lineTransitionMajorant α row χ hχ * B ^ (-(1 + α)) :=
      mul_nonneg hCtr_nonneg (Real.rpow_nonneg hBpos.le _)
    calc (h / b) * ‖predictionQLineDeriv α χ row N lval Y W (b • v.1) ((b / h : ℝ) • v.2)‖
        ≤ (h / b) * (lineTransitionMajorant α row χ hχ * B ^ (-(1 + α)) *
            (‖b • v.1‖ + B * (predictionRho row N lval W)⁻¹ * ‖(b / h : ℝ) • v.2‖)) := hstep
      _ = lineTransitionMajorant α row χ hχ * B ^ (-(1 + α)) *
            (h * ‖v.1‖ + B * (predictionRho row N lval W)⁻¹ * ‖v.2‖) := hrewrite
      _ ≤ lineTransitionMajorant α row χ hχ * B ^ (-(1 + α)) * (2 * h * ‖v‖) :=
          mul_le_mul_of_nonneg_left htail hcoef_nn
      _ = 2 * lineTransitionMajorant α row χ hχ * h * B ^ (-(1 + α)) * ‖v‖ := by ring
      _ = 2 * lineTransitionMajorant α row χ hχ * h * B ^ (-α - ((1 : ℕ) : ℝ)) * ‖v‖ := by
          rw [hexp]
  have hnonneg : 0 ≤ 2 * lineTransitionMajorant α row χ hχ * h *
      B ^ (-α - ((1 : ℕ) : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCtr_nonneg) hhpos.le)
      (Real.rpow_nonneg hBpos.le _)
  have hop := ContinuousLinearMap.opNorm_le_bound
    (out.comp ((fderiv ℝ Qfun (A p)).comp A)) hnonneg hmain_bound
  rw [hfun, norm_iteratedFDeriv_one, hout.fderiv]
  simpa [B, h, b, hBdef, hhdef, hbdef] using hop
/-! ## Explicit outer bound in scaled coordinates -/
lemma scaledPredictionQ_fderiv_outer_explicit
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {p : Phase}
    (hOuter : 2 * predictionRadius row N lval
        ((signBPrime row N / signH row N) • p.2) < ‖signBPrime row N • p.1‖) :
    ‖iteratedFDeriv ℝ 1
        (fun q : Phase => scaledPredictionQ α χ row N lval
          (signBPrime row N) (signH row N) q) p‖ ≤
      (2 + α) * signH row N *
        ‖signBPrime row N • p.1‖ ^ (-α - ((1 : ℕ) : ℝ)) := by
  set b : ℝ := signBPrime row N with hbdef
  set h : ℝ := signH row N with hhdef
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hbne : b ≠ 0 := hbpos.ne'
  set Y : Pos := b • p.1 with hYdef
  set W : Pos := (b / h) • p.2 with hWdef
  set B : ℝ := predictionRadius row N lval W with hBdef
  have hBpos : 0 < B := predictionRadius_pos row hN hl W
  have hOuter' : 2 * B < ‖Y‖ := by
    simpa [B, Y, W, b, h, hBdef, hYdef, hWdef] using hOuter
  have hYne : Y ≠ 0 := by
    have hn : 0 < ‖Y‖ := by linarith
    exact norm_pos_iff.mp hn
  let Uset : Set Phase :=
    {q : Phase | 2 * predictionRadius row N lval ((b / h) • q.2) < ‖b • q.1‖}
  have hUopen : IsOpen Uset := by
    have hlin1 : Continuous (fun q : Phase => b • q.1) :=
      ((b • ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos).continuous)
    have hcont1 : Continuous (fun q : Phase => ‖b • q.1‖) :=
      continuous_norm.comp hlin1
    have hlin2 : Continuous (fun q : Phase => (b / h) • q.2) :=
      (((b / h) • ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos).continuous)
    have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
    have hcont2 : Continuous (fun q : Phase =>
        predictionRadius row N lval ((b / h) • q.2)) :=
      (contDiff_predictionRadius row N lval hθpos).continuous.comp hlin2
    exact isOpen_lt (continuous_const.mul hcont2) hcont1
  have hpU : p ∈ Uset := by
    simpa [Uset, Y, W, B, b, h, hYdef, hWdef, hBdef] using hOuter
  have hEqKernel : (fun q : Phase => scaledPredictionQ α χ row N lval b h q)
      =ᶠ[𝓝 p] fun q : Phase => (h / b) • rieszKernel α (b • q.1) :=
    Filter.eventually_of_mem (hUopen.mem_nhds hpU)
      (fun q hq => scaledPredictionQ_eq_kernel_of_two_mul_lt hχ row hN hl q hq)
  have hEqDeriv := eventuallyEq_iteratedFDeriv_eq_of_nhds (k := 1) hEqKernel
  rw [hEqDeriv]
  let K : Pos → Pos := fun Y => rieszKernel α Y
  let L : Phase →L[ℝ] Pos := b • ContinuousLinearMap.fst ℝ Pos Pos
  let out : Pos →L[ℝ] Pos := (h / b : ℝ) • ContinuousLinearMap.id ℝ Pos
  have hLapply : ∀ q : Phase, L q = b • q.1 := fun q => rfl
  have hLp : L p = Y := rfl
  have hKdiff : DifferentiableAt ℝ K Y := by
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (rieszKernel α) Y :=
      contDiffAt_rieszKernel α hYne
    exact hcd.differentiableAt (by simp)
  have hKdiff' : DifferentiableAt ℝ K (L p) := by simpa [hLp] using hKdiff
  have hLfd : HasFDerivAt (fun q : Phase => L q) L p := L.hasFDerivAt
  have hcomp := hKdiff'.hasFDerivAt.comp p hLfd
  have hout := out.hasFDerivAt.comp p hcomp
  have hfun : (fun q : Phase => (h / b) • rieszKernel α (b • q.1)) =
      fun q : Phase => out (K (L q)) := by
    funext q
    simp [K, L, out]
  rw [hfun, norm_iteratedFDeriv_one]
  have hfd_eq : fderiv ℝ (fun q : Phase => out (K (L q))) p =
      out.comp ((fderiv ℝ K (L p)).comp L) := by
    simpa [Function.comp_def] using hout.fderiv
  rw [hfd_eq]
  have hker := RieszChaos.ProofsB.norm_fderiv_rieszKernel_le (α := α) hα.one_lt hYne
  have hexp : -α - ((1 : ℕ) : ℝ) = -(1 + α) := by push_cast; ring
  have hmain : ∀ v : Phase,
      ‖(out.comp ((fderiv ℝ K (L p)).comp L)) v‖ ≤
        (2 + α) * h * ‖Y‖ ^ (-α - ((1 : ℕ) : ℝ)) * ‖v‖ := by
    intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hLv : L v = b • v.1 := hLapply v
    have hout_val : out ((fderiv ℝ K (L p)) (L v)) =
        (h / b : ℝ) • ((fderiv ℝ K (L p)) (L v)) := rfl
    rw [hout_val, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hhpos hbpos)]
    have hop := (fderiv ℝ K (L p)).le_opNorm (L v)
    rw [hLp] at hop
    have hop' : ‖(fderiv ℝ K Y) (L v)‖ ≤
        (2 + α) * ‖Y‖ ^ (-(1 + α)) * ‖L v‖ := by
      refine le_trans hop ?_
      exact mul_le_mul_of_nonneg_right hker (norm_nonneg (L v))
    have hLv_norm : ‖L v‖ = b * ‖v.1‖ := by
      rw [hLv, norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
    have hv1 : ‖v.1‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    calc (h / b) * ‖(fderiv ℝ K (L p)) (L v)‖
        ≤ (h / b) * ((2 + α) * ‖Y‖ ^ (-(1 + α)) * ‖L v‖) :=
          mul_le_mul_of_nonneg_left hop' (div_nonneg hhpos.le hbpos.le)
      _ = (2 + α) * h * ‖Y‖ ^ (-(1 + α)) * ‖v.1‖ := by
          rw [hLv_norm]
          field_simp [hbpos.ne', hhpos.ne']
      _ ≤ (2 + α) * h * ‖Y‖ ^ (-(1 + α)) * ‖v‖ := by
          refine mul_le_mul_of_nonneg_left hv1 ?_
          have ha : 0 ≤ 2 + α := by have := hα.pos; linarith
          positivity
      _ = (2 + α) * h * ‖Y‖ ^ (-α - ((1 : ℕ) : ℝ)) * ‖v‖ := by rw [hexp]
  have hnonneg : 0 ≤ (2 + α) * h * ‖Y‖ ^ (-α - ((1 : ℕ) : ℝ)) := by
    have ha : 0 < 2 + α := by have := hα.pos; linarith
    positivity
  have hop := ContinuousLinearMap.opNorm_le_bound
    (out.comp ((fderiv ℝ K (L p)).comp L)) hnonneg hmain
  simpa [b, h, Y, hbdef, hhdef, hYdef] using hop
/-! ## Common order-one majorant and the actual structures -/
/-- Common explicit `N`-independent majorant for the order-one scaled force
constants, valid for every admissible `lval`. -/
noncomputable def forceOrderOneMajorant (α : ℝ) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) (row : ScalesRow) : ℝ :=
  max ((2 * lineTransitionMajorant α row χ hχ) * 3 ^ (3 - (row.d : ℝ)))
    ((2 + α) * max 1 ((3 / 2 : ℝ) ^ (3 - (row.d : ℝ))))
lemma forceOrderOneMajorant_nonneg {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1) :
    0 ≤ forceOrderOneMajorant α χ hχ row := by
  unfold forceOrderOneMajorant
  refine le_trans ?_ (le_max_left _ _)
  have h1 : 0 ≤ lineTransitionMajorant α row χ hχ :=
    lineTransitionMajorant_nonneg hα row hd hχ
  have h2 : 0 ≤ (3 : ℝ) ^ (3 - (row.d : ℝ)) := Real.rpow_nonneg (by norm_num) _
  exact mul_nonneg (mul_nonneg (by norm_num) h1) h2
/-- Uniform order-one derivative bound with the explicit `N`-independent
constant `forceOrderOneMajorant`. -/
theorem scaledPredictionQ_fderiv_bound_uniform_explicit
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∀ p : Phase,
      ‖iteratedFDeriv ℝ 1
          (fun q : Phase => scaledPredictionQ α χ row N lval
            (signBPrime row N) (signH row N) q) p‖ ≤
        forceOrderOneMajorant α χ hχ row * signH row N *
          predictionMScaled row N lval (signBPrime row N) (signH row N) p := by
  intro p
  set b : ℝ := signBPrime row N with hbdef
  set h : ℝ := signH row N with hhdef
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  set Y : Pos := b • p.1 with hYdef
  set W : Pos := (b / h) • p.2 with hWdef
  set B : ℝ := predictionRadius row N lval W with hBdef
  have hB0 : 0 < B := predictionRadius_pos row hN hl W
  have hM1 : 1 ≤ predictionM row N lval Y W := predictionM_ge_one row hN hl Y W
  have hMnn : 0 ≤ predictionM row N lval Y W := by linarith
  have hMtarget : predictionMScaled row N lval (signBPrime row N) (signH row N) p =
      predictionM row N lval Y W := by
    simp [predictionMScaled, b, h, Y, W, hYdef, hWdef]
  rw [hMtarget]
  have hM_nonneg : 0 ≤ forceOrderOneMajorant α χ hχ row :=
    forceOrderOneMajorant_nonneg hα hχ row hd
  have htarget_nonneg : 0 ≤ forceOrderOneMajorant α χ hχ row * h *
      predictionM row N lval Y W :=
    mul_nonneg (mul_nonneg hM_nonneg hhpos.le) hMnn
  have hCtr_nonneg : 0 ≤ lineTransitionMajorant α row χ hχ :=
    lineTransitionMajorant_nonneg hα row hd hχ
  by_cases hBY : B ≤ ‖Y‖
  · by_cases hY2B : ‖Y‖ ≤ 2 * B
    · -- transition region
      have hBY' : predictionRadius row N lval
            ((signBPrime row N / signH row N) • p.2) ≤ ‖signBPrime row N • p.1‖ := by
        simpa [B, Y, W, b, h, hBdef, hYdef, hWdef] using hBY
      have hY2B' : ‖signBPrime row N • p.1‖ ≤
          2 * predictionRadius row N lval
            ((signBPrime row N / signH row N) • p.2) := by
        simpa [B, Y, W, b, h, hBdef, hYdef, hWdef] using hY2B
      have ht := scaledPredictionQ_fderiv_transition_explicit hα hχ row hd hN hl hlh hBY' hY2B'
      have ht' : ‖iteratedFDeriv ℝ 1
            (fun q : Phase => scaledPredictionQ α χ row N lval
              (signBPrime row N) (signH row N) q) p‖ ≤
          (2 * lineTransitionMajorant α row χ hχ) * h *
            B ^ (-α - ((1 : ℕ) : ℝ)) := by
        simpa [B, h, b, W, hBdef, hhdef, hbdef, hWdef] using ht
      have hscale := predictionRadius_rpow_neg_le_M_transition
        (row := row) hrow hd hα hdα hN hl hlh (Y := Y) (W := W) hY2B 1 (by norm_num)
      have hscale' : B ^ (-α - ((1 : ℕ) : ℝ)) ≤
          3 ^ (3 - (row.d : ℝ)) * predictionM row N lval Y W := by
        simpa [B, hBdef] using hscale
      have hcoef_nn : 0 ≤ (2 * lineTransitionMajorant α row χ hχ) * h :=
        mul_nonneg (mul_nonneg (by norm_num) hCtr_nonneg) hhpos.le
      calc ‖iteratedFDeriv ℝ 1
            (fun q : Phase => scaledPredictionQ α χ row N lval
              (signBPrime row N) (signH row N) q) p‖
          ≤ (2 * lineTransitionMajorant α row χ hχ) * h *
              B ^ (-α - ((1 : ℕ) : ℝ)) := ht'
        _ ≤ (2 * lineTransitionMajorant α row χ hχ) * h *
              (3 ^ (3 - (row.d : ℝ)) * predictionM row N lval Y W) :=
            mul_le_mul_of_nonneg_left hscale' hcoef_nn
        _ = ((2 * lineTransitionMajorant α row χ hχ) * 3 ^ (3 - (row.d : ℝ))) * h *
              predictionM row N lval Y W := by ring
        _ ≤ forceOrderOneMajorant α χ hχ row * h * predictionM row N lval Y W := by
            refine mul_le_mul_of_nonneg_right ?_ hMnn
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hhpos.le
    · -- outer region
      have hYgt : 2 * B < ‖Y‖ := lt_of_not_ge hY2B
      have hOuter' : 2 * predictionRadius row N lval
            ((signBPrime row N / signH row N) • p.2) < ‖signBPrime row N • p.1‖ := by
        simpa [B, Y, W, b, h, hBdef, hYdef, hWdef] using hYgt
      have ho := scaledPredictionQ_fderiv_outer_explicit hα hχ row hN hl hOuter'
      have ho' : ‖iteratedFDeriv ℝ 1
            (fun q : Phase => scaledPredictionQ α χ row N lval
              (signBPrime row N) (signH row N) q) p‖ ≤
          (2 + α) * h * ‖Y‖ ^ (-α - ((1 : ℕ) : ℝ)) := by
        simpa [Y, h, b, hYdef, hhdef, hbdef] using ho
      have hscale := rpow_neg_le_M_outer
        (row := row) hrow hd hα hdα hN hl hlh (Y := Y) (W := W) (le_of_lt hYgt) 1 (by norm_num)
      have hscale' : ‖Y‖ ^ (-α - ((1 : ℕ) : ℝ)) ≤
          max 1 ((3 / 2 : ℝ) ^ (3 - (row.d : ℝ))) * predictionM row N lval Y W := by
        simpa [Y, hYdef] using hscale
      have ha_pos : 0 < 2 + α := by have := hα.pos; linarith
      have hcoef_nn : 0 ≤ (2 + α) * h := mul_nonneg ha_pos.le hhpos.le
      calc ‖iteratedFDeriv ℝ 1
            (fun q : Phase => scaledPredictionQ α χ row N lval
              (signBPrime row N) (signH row N) q) p‖
          ≤ (2 + α) * h * ‖Y‖ ^ (-α - ((1 : ℕ) : ℝ)) := ho'
        _ ≤ (2 + α) * h *
              (max 1 ((3 / 2 : ℝ) ^ (3 - (row.d : ℝ))) * predictionM row N lval Y W) :=
            mul_le_mul_of_nonneg_left hscale' hcoef_nn
        _ = ((2 + α) * max 1 ((3 / 2 : ℝ) ^ (3 - (row.d : ℝ)))) * h *
              predictionM row N lval Y W := by ring
        _ ≤ forceOrderOneMajorant α χ hχ row * h * predictionM row N lval Y W := by
            refine mul_le_mul_of_nonneg_right ?_ hMnn
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) hhpos.le
  · -- inner region
    have hlt : ‖Y‖ < B := lt_of_not_ge hBY
    have hlt' : ‖signBPrime row N • p.1‖ <
        predictionRadius row N lval ((signBPrime row N / signH row N) • p.2) := by
      simpa [B, Y, W, b, h, hBdef, hYdef, hWdef] using hlt
    have hzero := iteratedFDeriv_scaledPredictionQ_eq_zero_of_lt
      (α := α) hχ row hN hl 1 (b := signBPrime row N) (h := signH row N) p hlt'
    rw [hzero]
    simpa using htarget_nonneg
/-- Explicit `PredictionScaledForceDerivInput ... 1` for any admissible
`lval`, with the `N`-independent constant `forceOrderOneMajorant`. -/
noncomputable def orderOneForceDerivInput
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    PredictionScaledForceDerivInput α χ row N lval 1 where
  C := fun k => if k = 1 then forceOrderOneMajorant α χ hχ row else 0
  C_nonneg := fun k => by
    by_cases hk : k = 1
    · simp only [hk, ↓reduceIte]
      exact forceOrderOneMajorant_nonneg hα hχ row hd
    · simp [hk]
  deriv := fun k hk1 hkj p => by
    have hk : k = 1 := by omega
    subst hk
    have h := scaledPredictionQ_fderiv_bound_uniform_explicit
      hα hχ row hrow hd hdα hN hl hlh p
    simpa using h
lemma orderOneForceDerivInput_C_one
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    (orderOneForceDerivInput hα hχ row hrow hd hdα hN hl hlh).C 1 =
      forceOrderOneMajorant α χ hχ row := by
  simp [orderOneForceDerivInput]
/-- The actual order-one structure at `lval = signB row N`. -/
noncomputable def orderOneForceDerivInputSignB
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) :
    PredictionScaledForceDerivInput α χ row N (signB row N) 1 :=
  orderOneForceDerivInput hα hχ row hrow hd hdα hN
    (signB_pos' row hN) (signBPrime_le_signB_le_signH row hrow hN).2
/-- The actual order-one structure at `lval = signBPrime row N`. -/
noncomputable def orderOneForceDerivInputSignBPrime
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) :
    PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1 :=
  orderOneForceDerivInput hα hχ row hrow hd hdα hN
    (signBPrime_pos' row hN)
    (le_trans (signBPrime_le_signB_le_signH row hrow hN).1
      (signBPrime_le_signB_le_signH row hrow hN).2)
theorem orderOneForceDerivInputs_C_one
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) :
    (orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN).C 1 =
        forceOrderOneMajorant α χ hχ row ∧
      (orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hN).C 1 =
        forceOrderOneMajorant α χ hχ row := by
  constructor
  · exact orderOneForceDerivInput_C_one hα hχ row hrow hd hdα hN _ _
  · exact orderOneForceDerivInput_C_one hα hχ row hrow hd hdα hN _ _
end RieszChaos
