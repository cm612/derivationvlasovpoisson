module

public import RieszChaos.ProofsB.S4.S4Step

/-!
# Discharging the S1 derivative input for `j = 1`

The first-derivative case of `PredictionScaledForceDerivInput` is constructed
from the proved S1 estimate `predictionQ_fderiv_le` and the scale lower bound
`predictionRadius ≥ lval`.  Together with `prediction_eq_links_velocity`
this gives the exact first-derivative `eq:links` bound without any open S1
input.
-/

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators

namespace RieszChaos

lemma rpow_neg_one_add_le_predictionM (row : ScalesRow) {α : ℝ} (hα : 0 < α)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} {lval : ℝ} (Y W : Pos)
    (hbase : 0 < predictionRadius row N lval W + ‖Y‖) :
    (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
      predictionM row N lval Y W := by
  unfold predictionM
  have hexp : (-3 + (row.d : ℝ)) ≤ -(1 + α) := by linarith
  have hexpneg : (-3 + (row.d : ℝ)) ≤ 0 := by linarith
  rcases le_or_gt 1 (predictionRadius row N lval W + ‖Y‖) with h1 | h1
  · have hle : (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have hnn : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-3 + (row.d : ℝ)) :=
      Real.rpow_nonneg hbase.le _
    linarith
  · have hle : (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
        (predictionRadius row N lval W + ‖Y‖) ^ (-3 + (row.d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hbase h1.le hexp
    linarith

lemma contDiff_curlSecond' {G : Pos × Pos → Pos} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (curlSecond G) := by
  rw [contDiff_piLp]
  intro i
  have hdf : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => fderiv ℝ G p) :=
    hG.fderiv_right (by simp)
  have h_eval : ∀ k : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos =>
      (fderiv ℝ G p) ((0 : Pos), sureBasis k)) := by
    intro k
    exact hdf.clm_apply contDiff_const
  have h_comp : ∀ (k j : Fin 3), ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos =>
      ((fderiv ℝ G p) ((0 : Pos), sureBasis k)) j) := by
    intro k j
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j).contDiff.comp (h_eval k)
  -- components of curlSecond
  have hcomp_eq : (fun p : Pos × Pos => (curlSecond G p).ofLp i) =
      match i with
      | 0 => fun p => ((fderiv ℝ G p) ((0 : Pos), sureBasis 1)) 2 -
            ((fderiv ℝ G p) ((0 : Pos), sureBasis 2)) 1
      | 1 => fun p => ((fderiv ℝ G p) ((0 : Pos), sureBasis 2)) 0 -
            ((fderiv ℝ G p) ((0 : Pos), sureBasis 0)) 2
      | 2 => fun p => ((fderiv ℝ G p) ((0 : Pos), sureBasis 0)) 1 -
            ((fderiv ℝ G p) ((0 : Pos), sureBasis 1)) 0 := by
    funext p
    fin_cases i <;> simp [curlSecond]
  rw [hcomp_eq]
  fin_cases i
  · exact (h_comp 1 2).sub (h_comp 2 1)
  · exact (h_comp 2 0).sub (h_comp 0 2)
  · exact (h_comp 0 1).sub (h_comp 1 0)

lemma contDiff_predictionQ' {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) := by
  have hG : ContDiff ℝ (⊤ : ℕ∞) (predictionQField α χ row N lval) :=
    contDiff_predictionQField hχ row hN hl
  have hc : ContDiff ℝ (⊤ : ℕ∞) (curlSecond (predictionQField α χ row N lval)) :=
    contDiff_curlSecond' hG
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos =>
      (1 / 2 : ℝ) • curlSecond (predictionQField α χ row N lval) p) :=
    hc.const_smul (1 / 2 : ℝ)
  have heq : (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) =
      fun p : Pos × Pos =>
        (1 / 2 : ℝ) • curlSecond (predictionQField α χ row N lval) p := by
    funext p
    simp [predictionQ, hl, hN]
  rwa [heq]

lemma scaledPredictionQ_fderiv_bound_one
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Phase,
      ‖fderiv ℝ (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) p‖ ≤
        C * signH row N *
          predictionMScaled row N lval (signBPrime row N) (signH row N) p := by
  obtain ⟨CQ, hCQ0, hCQ⟩ := predictionQ_fderiv_le hα hχ row hd hN hl hlh
  set b : ℝ := signBPrime row N
  set hs : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < hs := signH_pos' row hN
  let A : Phase →L[ℝ] Phase :=
    ((b : ℝ) • ContinuousLinearMap.fst ℝ Pos Pos).prod
      (((b / hs : ℝ)) • ContinuousLinearMap.snd ℝ Pos Pos)
  let out : Pos →L[ℝ] Pos := ((hs / b : ℝ)) • ContinuousLinearMap.id ℝ Pos
  have hA_apply : ∀ p : Phase, A p = (b • p.1, (b / hs : ℝ) • p.2) := by
    intro p; rfl
  have hfun : (fun q : Phase =>
      scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) =
      fun q : Phase => out (predictionQ α χ row N lval (A q).1 (A q).2) := by
    funext q
    simp [scaledPredictionQ, out, A, b, hs]
  let Qfun : Phase → Pos := fun q => predictionQ α χ row N lval q.1 q.2
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Qfun := by
    simpa [Qfun] using contDiff_predictionQ' hχ row hN hl
  refine ⟨2 * CQ, by positivity, ?_⟩
  intro p
  rw [hfun]
  have hQdiff : DifferentiableAt ℝ Qfun (A p) :=
    hQcd.differentiable (by simp) (A p)
  have hA : HasFDerivAt (fun q : Phase => A q) A p := A.hasFDerivAt
  have hcomp : HasFDerivAt (fun q : Phase => Qfun (A q))
      ((fderiv ℝ Qfun (A p)).comp A) p := by
    have := hQdiff.hasFDerivAt.comp p hA
    simpa [Qfun, Function.comp_def] using this
  have hout : HasFDerivAt (fun q : Phase => out (Qfun (A q)))
      (out.comp ((fderiv ℝ Qfun (A p)).comp A)) p :=
    out.hasFDerivAt.comp p hcomp
  rw [hout.fderiv]
  have hbase : 0 < predictionRadius row N lval ((b / hs : ℝ) • p.2) + ‖b • p.1‖ :=
    add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hl _) (norm_nonneg _)
  have hM := rpow_neg_one_add_le_predictionM row hα.pos hd hdα (b • p.1) ((b / hs : ℝ) • p.2) hbase
  have hratio : ‖out‖ = hs / b := by
    change ‖((hs / b : ℝ) • ContinuousLinearMap.id ℝ Pos)‖ = hs / b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hhpos hbpos)]
    simp
  have hA_norm : ‖A‖ ≤ max b (b / hs) := by
    refine ContinuousLinearMap.opNorm_le_bound A (le_max_of_le_left hbpos.le) ?_
    intro v
    rw [hA_apply v, Prod.norm_def]
    have h1 : ‖b • v.1‖ = b * ‖v.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
    have h2 : ‖((b / hs : ℝ)) • v.2‖ = (b / hs) * ‖v.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbpos hhpos)]
    rw [h1, h2]
    have hv1 : ‖v.1‖ ≤ max ‖v.1‖ ‖v.2‖ := le_max_left _ _
    have hv2 : ‖v.2‖ ≤ max ‖v.1‖ ‖v.2‖ := le_max_right _ _
    rw [max_le_iff]
    constructor
    · calc b * ‖v.1‖ ≤ b * max ‖v.1‖ ‖v.2‖ :=
            mul_le_mul_of_nonneg_left hv1 hbpos.le
        _ ≤ max b (b / hs) * max ‖v.1‖ ‖v.2‖ := by
            gcongr
            exact le_max_left _ _
    · calc (b / hs) * ‖v.2‖ ≤ (b / hs) * max ‖v.1‖ ‖v.2‖ :=
            mul_le_mul_of_nonneg_left hv2 (div_nonneg hbpos.le hhpos.le)
        _ ≤ max b (b / hs) * max ‖v.1‖ ‖v.2‖ := by
            gcongr
            exact le_max_right _ _
  -- apply the pointwise S1 first-derivative bound
  have hMscaled_nn : 0 ≤ predictionMScaled row N lval (signBPrime row N) (signH row N) p := by
    have h := predictionM_ge_one row hN hl (b • p.1) (((b / hs) : ℝ) • p.2)
    unfold predictionMScaled
    linarith
  have hRHSnn : 0 ≤ 2 * CQ * hs * predictionMScaled row N lval (signBPrime row N) (signH row N) p := by
    have h1 : 0 ≤ CQ := hCQ0
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hRHSnn ?_
  intro v
  set Y := b • p.1
  set W := (b / hs : ℝ) • p.2
  have h1 := hCQ Y W (b • v.1) ((b / hs : ℝ) • v.2)
  have hQn : ‖(fderiv ℝ Qfun (A p)) (A v)‖ ≤
      CQ * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
        (‖b • v.1‖ + predictionRadius row N lval W * (predictionRho row N lval W)⁻¹ *
          ‖((b / hs : ℝ)) • v.2‖) := by
    have hAp : A p = (Y, W) := rfl
    have hAv : A v = (b • v.1, (b / hs : ℝ) • v.2) := hA_apply v
    simpa [Qfun, hAp, hAv] using h1
  -- bound out applied to this
  have hnorm_out : ‖out ((fderiv ℝ Qfun (A p)) (A v))‖ =
      (hs / b) * ‖(fderiv ℝ Qfun (A p)) (A v)‖ := by
    change ‖((hs / b : ℝ) • ((fderiv ℝ Qfun (A p)) (A v)))‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hhpos hbpos)]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hnorm_out]
  have hrho := predictionRadius_div_predictionRho_le (row := row) hd hN hl hlh W
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W (predictionTheta_pos row hN hl)
  have hBr : predictionRadius row N lval W * (predictionRho row N lval W)⁻¹ ≤ hs := by
    simpa [div_eq_mul_inv] using hrho
  have hv1 : ‖b • v.1‖ = b * ‖v.1‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
  have hv2 : ‖((b / hs : ℝ)) • v.2‖ = (b / hs) * ‖v.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbpos hhpos)]
  have hprod_nonneg : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
    Real.rpow_nonneg hbase.le _
  calc (hs / b) * ‖(fderiv ℝ Qfun (A p)) (A v)‖
      ≤ (hs / b) * (CQ * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
          (b * ‖v.1‖ + predictionRadius row N lval W * (predictionRho row N lval W)⁻¹ *
            ((b / hs) * ‖v.2‖))) := by
        have hcoef : 0 ≤ hs / b := div_nonneg hhpos.le hbpos.le
        have hstep := mul_le_mul_of_nonneg_left hQn hcoef
        simpa [hv1, hv2, mul_assoc] using hstep
    _ = CQ * (hs * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) *
          (‖v.1‖ + (predictionRadius row N lval W * (predictionRho row N lval W)⁻¹ / hs) *
            ‖v.2‖) := by
        field_simp [hbpos.ne', hhpos.ne']
    _ ≤ CQ * (hs * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) *
          (‖v.1‖ + 1 * ‖v.2‖) := by
        gcongr
        exact div_le_one_of_le₀ hBr hhpos.le
    _ ≤ 2 * CQ * hs * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
          ‖v‖ := by
        have hv1 : ‖v.1‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        have hv2 : ‖v.2‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        have hCQ0' : 0 ≤ CQ := hCQ0
        nlinarith [hprod_nonneg, hv1, hv2, mul_nonneg hCQ0' (mul_nonneg hhpos.le hprod_nonneg)]
    _ ≤ 2 * CQ * hs * predictionMScaled row N lval (signBPrime row N) (signH row N) p * ‖v‖ := by
        have hM' : (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
            predictionMScaled row N lval (signBPrime row N) (signH row N) p := by
          simpa [predictionMScaled, Y, W, b, hs] using hM
        have hcoef_nonneg : 0 ≤ 2 * CQ * hs := by positivity
        have hstep : (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) * ‖v‖ ≤
            predictionMScaled row N lval (signBPrime row N) (signH row N) p * ‖v‖ :=
          mul_le_mul_of_nonneg_right hM' (norm_nonneg v)
        nlinarith [hstep, hcoef_nonneg, hMscaled_nn, norm_nonneg v]

theorem predictionScaledForceDerivInput_one
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    Nonempty (PredictionScaledForceDerivInput α χ row N lval 1) := by
  obtain ⟨C, hC0, hC⟩ :=
    scaledPredictionQ_fderiv_bound_one hα hχ row hd hdα hN hl hlh
  refine ⟨{ C := fun k => if k = 1 then C else 0
            C_nonneg := fun k => by split_ifs <;> positivity
            deriv := ?_ }⟩
  intro k hk1 hkj p
  have hk : k = 1 := by omega
  subst hk
  rw [norm_iteratedFDeriv_one]
  have hCp := hC p
  simpa [pow_zero, one_mul, mul_assoc] using hCp


/-- `eq:links` for the velocity component at order `1`, with the S1 derivative
input discharged by the proved first-derivative estimate. -/
theorem prediction_eq_links_velocity_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ 1)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ 1)
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    {s u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (w₀ : Phase × Phase)
    (hMcomp : MajorantComparable row N lval (signBPrime row N) (signH row N) K_M
      Φ γ₁ γ₂ s w₀)
    (hMcont : ContinuousOn
      (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) w₀.1)
        (unscalePhase (signBPrime row N) (signH row N) w₀.2))
      (Set.Icc (0 : ℝ) (signH row N)))
    (hQsmooth : ContDiff ℝ (1 : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    (hQmeas : ∀ i, i ≤ 1 → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) (signH row N))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ‖iteratedFDeriv ℝ 1
          (fun w : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ u w) w₀‖ ≤
        C * predictionHAt row N lval Φ s
          (unscalePhase (signBPrime row N) (signH row N) w₀.1)
          (unscalePhase (signBPrime row N) (signH row N) w₀.2) := by
  obtain ⟨hQ⟩ := predictionScaledForceDerivInput_one hα hχ row hd hdα hN
    (by
      rcases hlval with hv | hv <;> rw [hv]
      · exact signB_pos' row hN
      · exact signBPrime_pos' row hN) hlh
  have h := prediction_eq_links_velocity (T := T) (f := f) (j := 1) le_rfl hα hχ hrow
    hd hN hlval hlh hQ h₁ h₂ hKM hu w₀ hMcomp hMcont hQsmooth hQmeas
  refine ⟨K_M * predictionLinkConstant hQ h₁ h₂, ?_, ?_⟩
  · exact mul_nonneg hKM (predictionLinkConstant_nonneg hQ h₁ h₂)
  · simpa [pow_zero, mul_one] using h

/-- `eq:links` for the full phase update at order `1`, with the S1 derivative
input discharged. -/
theorem prediction_eq_links_step_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ 1)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ 1)
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    {s u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (w₀ : Phase × Phase)
    (hMcomp : MajorantComparable row N lval (signBPrime row N) (signH row N) K_M
      Φ γ₁ γ₂ s w₀)
    (hMcont : ContinuousOn
      (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) w₀.1)
        (unscalePhase (signBPrime row N) (signH row N) w₀.2))
      (Set.Icc (0 : ℝ) (signH row N)))
    (hQsmooth : ContDiff ℝ (1 : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    (hQmeas : ∀ i, i ≤ 1 → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hVcontDiff : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (1 : ℕ∞)
      (fun w : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ r w))
    (hVmeas : ∀ i, i ≤ 1 → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w)
        (Set.Icc (0 : ℝ) u)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ‖iteratedFDeriv ℝ 1
          (fun w : Phase × Phase =>
            scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ u w) w₀‖ ≤
        C * predictionHAt row N lval Φ s
          (unscalePhase (signBPrime row N) (signH row N) w₀.1)
          (unscalePhase (signBPrime row N) (signH row N) w₀.2) := by
  obtain ⟨hQ⟩ := predictionScaledForceDerivInput_one hα hχ row hd hdα hN
    (by
      rcases hlval with hv | hv <;> rw [hv]
      · exact signB_pos' row hN
      · exact signBPrime_pos' row hN) hlh
  have h := prediction_eq_links_step (T := T) (f := f) (j := 1) le_rfl hα hχ hrow
    hd hN hlval hlh hQ h₁ h₂ hKM hu w₀ hMcomp hMcont hQsmooth hQmeas hVcontDiff hVmeas
  refine ⟨K_M * predictionLinkConstant hQ h₁ h₂, ?_, ?_⟩
  · exact mul_nonneg hKM (predictionLinkConstant_nonneg hQ h₁ h₂)
  · simpa [pow_zero, mul_one] using h

end RieszChaos
