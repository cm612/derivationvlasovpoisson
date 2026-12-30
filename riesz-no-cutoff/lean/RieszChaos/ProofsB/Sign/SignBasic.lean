module

public import RieszChaos.Estimates.SignDefs
public import RieszChaos.Proofs.VlasovFrame
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Basic measurable, boundedness and integrability facts for the sign blocks
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

/-! ## Elementary smooth-cutoff and scale facts -/

/-- A smooth cutoff takes values in `[0,1]` on the nonnegative half-line. -/
lemma smoothCutoff_nonneg_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ χ r ∧ χ r ≤ 1 := by
  constructor
  · by_cases h2 : 2 ≤ r
    · rw [hχ.eq_zero r h2]
    · have hle : χ 2 ≤ χ r := hχ.antitoneOn (show r ∈ Set.Ici 0 from hr) (show (2 : ℝ) ∈ Set.Ici 0 from by norm_num) (le_of_not_ge h2)
      have h0 : χ 2 = 0 := hχ.eq_zero 2 le_rfl
      linarith
  · exact hχ.le_one hr

/-- For either allowed row and `N ≥ 1`, the inner cutoff `a` is at most the
outer scale `R_*`. -/
lemma signA_le_signRstar {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    signA row N ≤ signRstar row N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hAR : (row.Rstar : ℝ) ≤ (row.a : ℝ) := by
    cases hrow with
    | inl h => subst h; norm_num [scalesRowSubcritical]
    | inr h => subst h; norm_num [scalesRowCoulomb]
  simp only [signA, signRstar, lengthScale]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hAR])

lemma signH_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signH row N :=
  lengthScale_pos (row.h : ℝ) hN

lemma signRstar_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signRstar row N :=
  lengthScale_pos (row.Rstar : ℝ) hN

lemma signA_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signA row N :=
  lengthScale_pos (row.a : ℝ) hN

lemma signW_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signW row N :=
  lengthScale_pos (row.w : ℝ) hN

/-- The velocity score of a strong profile is continuous at every time in
`[0,T+1]`. -/
lemma continuous_velocityScore_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => velocityScore f t z) := by
  obtain ⟨L, hL0, hL⟩ := hf.toBaseProfile.score_boundedLipschitz.lipschitz
  have hdist_le : ∀ z z' : Phase, phaseDist z z' ≤ 2 * dist z z' := by
    intro z z'
    have hprod : dist z z' = max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    rw [hprod]
    unfold phaseDist phaseNorm phaseNormSq
    set a := ‖z.1 - z'.1‖
    set b := ‖z.2 - z'.2‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hsq : a ^ 2 + b ^ 2 ≤ (2 * max a b) ^ 2 := by
      have haM : a ≤ max a b := le_max_left _ _
      have hbM : b ≤ max a b := le_max_right _ _
      have hMnon : 0 ≤ max a b := le_trans ha haM
      nlinarith [sq_nonneg (a - max a b), sq_nonneg (b - max a b)]
    have hsqrt : Real.sqrt (a ^ 2 + b ^ 2) ≤ 2 * max a b := by
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 * max a b)] at h2
    exact hsqrt
  have hLip : LipschitzWith ⟨2 * (L + 1), by positivity⟩ (fun z : Phase => velocityScore f t z) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro z z'
    rw [dist_eq_norm]
    have hscore := hL t ht z z'
    have h1 : phaseDist z z' ≤ 2 * dist z z' := hdist_le z z'
    have h2 : L * phaseDist z z' ≤ L * (2 * dist z z') :=
      mul_le_mul_of_nonneg_left h1 hL0
    have h3 : L * (2 * dist z z') ≤ (2 * (L + 1)) * dist z z' := by
      have hdist0 : 0 ≤ dist z z' := dist_nonneg
      nlinarith
    exact hscore.trans (h2.trans h3)
  exact hLip.continuous

lemma measurable_velocityScore_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => velocityScore f t z) :=
  (continuous_velocityScore_of_strongProfile hf ht).measurable

lemma norm_velocityScore_le_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ‖velocityScore f t z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hf.toBaseProfile.score_boundedLipschitz.bounded
  exact ⟨C, hC0, hC t ht⟩

/-- Measurability of the Riesz kernel at every exponent. -/
lemma measurable_rieszKernel_local (α : ℝ) : Measurable (fun x : Pos => rieszKernel α x) := by
  have h : Measurable (fun x : Pos => (‖x‖ ^ (-(1 + α))) • x) := by
    have h1 : Measurable (fun x : Pos => ‖x‖ ^ (-(1 + α))) := by
      simpa using (measurable_norm (α := Pos)).pow_const (-(1 + α))
    exact h1.smul measurable_id
  have heq : (fun x : Pos => rieszKernel α x) = fun x : Pos =>
      if x = 0 then (0 : Pos) else (‖x‖ ^ (-(1 + α))) • x := by
    funext x
    by_cases hx : x = 0
    · simp [rieszKernel, hx]
    · simp [rieszKernel, hx]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton (0 : Pos)) measurable_const h


/-! ## The predicted force -/

/-- Measurability of `Y ↦ χ (‖Y‖ / R)` for `R > 0`, using the global smooth
extension `smoothExtend χ` on nonnegative arguments. -/
lemma measurable_cutoff_ratio {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    Measurable (fun Y : Pos => χ (‖Y‖ / R)) := by
  have heq : (fun Y : Pos => χ (‖Y‖ / R)) =
      fun Y : Pos => smoothExtend χ (‖Y‖ / R) := by
    funext Y
    exact (smoothExtend_eq_chi_of_nonneg hχ (div_nonneg (norm_nonneg Y) hR.le)).symm
  rw [heq]
  exact (contDiff_smoothExtend hχ).continuous.measurable.comp
    ((measurable_norm (α := Pos)).div_const R)

lemma measurable_predictionForce {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (hN : 1 ≤ N) :
    Measurable (fun Y : Pos => predictionForce α χ row N Y) := by
  have hR : 0 < signRstar row N := signRstar_pos row hN
  have hA : 0 < signA row N := signA_pos row hN
  have h1 : Measurable (fun Y : Pos =>
      χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)) :=
    (measurable_cutoff_ratio hχ hR).sub (measurable_cutoff_ratio hχ hA)
  have h2 : Measurable (fun Y : Pos => rieszKernel α Y) := measurable_rieszKernel_local α
  unfold predictionForce
  exact h1.smul h2

/-- On the support of the force, `‖Y‖ ≥ a`, so the force is bounded by
`a^{-α}`. -/
lemma norm_predictionForce_le {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) (Y : Pos) :
    ‖predictionForce α χ row N Y‖ ≤ (signA row N) ^ (-α) := by
  have hApos : 0 < signA row N := signA_pos row hN
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hAR : signA row N ≤ signRstar row N := signA_le_signRstar hrow hN
  have hcoef : |χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)| ≤ 1 := by
    have h1 := smoothCutoff_nonneg_le_one hχ
      (div_nonneg (norm_nonneg Y) hRpos.le)
    have h2 := smoothCutoff_nonneg_le_one hχ
      (div_nonneg (norm_nonneg Y) hApos.le)
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  by_cases hY : Y = 0
  · rw [predictionForce, hY, rieszKernel_zero, smul_zero, norm_zero]
    exact Real.rpow_nonneg hApos.le _
  have hnormYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  by_cases hlt : ‖Y‖ < signA row N
  · have hq : ‖Y‖ / signA row N < 1 := (div_lt_one hApos).mpr hlt
    have hq0 : 0 ≤ ‖Y‖ / signA row N := div_nonneg (norm_nonneg Y) hApos.le
    have hqR0 : 0 ≤ ‖Y‖ / signRstar row N := div_nonneg (norm_nonneg Y) hRpos.le
    have hqR : ‖Y‖ / signRstar row N < 1 := by
      have hle : ‖Y‖ / signRstar row N ≤ ‖Y‖ / signA row N :=
        div_le_div_of_nonneg_left (norm_nonneg Y) hApos hAR
      linarith
    have hχR : χ (‖Y‖ / signRstar row N) = 1 := hχ.one_of_mem_Icc hqR0 hqR.le
    have hχA : χ (‖Y‖ / signA row N) = 1 := hχ.one_of_mem_Icc hq0 hq.le
    have hzero : χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N) = 0 := by
      rw [hχR, hχA]; ring
    rw [predictionForce, hzero, zero_smul, norm_zero]
    exact le_of_lt (Real.rpow_pos_of_pos hApos _)
  · push Not at hlt
    have hnormK : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) := by
      rw [rieszKernel_of_ne_zero α hY, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg Y) _)]
      have hpow : ‖Y‖ ^ (-(1 + α)) * ‖Y‖ = ‖Y‖ ^ (-α) := by
        calc
          ‖Y‖ ^ (-(1 + α)) * ‖Y‖
              = ‖Y‖ ^ (-(1 + α)) * ‖Y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖Y‖ ^ (-(1 + α) + 1) := by rw [← Real.rpow_add hnormYpos]
          _ = ‖Y‖ ^ (-α) := by
                congr 1
                ring
      exact hpow
    have hnonneg : 0 ≤ ‖Y‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg Y) _
    calc
      ‖predictionForce α χ row N Y‖
          = |χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)| * ‖rieszKernel α Y‖ := by
              rw [predictionForce, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖Y‖ ^ (-α) := by
              rw [hnormK]
              exact mul_le_mul_of_nonneg_right hcoef hnonneg
      _ = ‖Y‖ ^ (-α) := one_mul _
      _ ≤ (signA row N) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos hApos hlt (by linarith [hα.1])


lemma signH_le_one {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signH row N ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh : (0 : ℝ) < (row.h : ℝ) := by
    cases hrow with
    | inl h => subst h; norm_num [scalesRowSubcritical]
    | inr h => subst h; norm_num [scalesRowCoulomb]
  simp only [signH, lengthScale]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

/-! ## Measurability of the predicted paths, multipliers and sign product -/

/-- Evaluation at a fixed offset of the measurable predicted path. -/
lemma measurable_predictedPath_fixed {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j k : Fin N) (u : ℝ) :
    Measurable (fun Z : Config N =>
      predictedPath α χ row flow.Φ n s N i j k u Z) := by
  have h := measurable_predictedPath (α := α) hχ row flow.measurable n s N i j k
  exact h.comp (measurable_const.prodMk measurable_id)

lemma measurable_multiplierApply {N : ℕ} (b : SignBlock N) (hb : b.valid) :
    Measurable (fun Z : Config N => b.multiplierApply Z) := by
  cases b with
  | pair i j hij =>
      simp [SignBlock.multiplierApply]
  | triple i j k hij hik hjk Θ =>
      have hpair : Measurable (fun Z : Config N => (Z i, Z k)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply k)
      have hΘ : Measurable (fun Z : Config N => Θ (Z i) (Z k)) := hb.comp hpair
      simpa [SignBlock.multiplierApply] using hΘ

lemma measurable_predictionL {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (u : ℝ)
    (hscore : Measurable (fun z : Phase => velocityScore f (s + u) z)) :
    Measurable (fun Z : Config N => predictionL row χ flow n s i j u Z) := by
  unfold predictionL
  set Zi : Config N → Phase := fun Z => predictedPath α χ row flow.Φ n s N i j i u Z
  set Zj : Config N → Phase := fun Z => predictedPath α χ row flow.Φ n s N i j j u Z
  have hZi : Measurable Zi := measurable_predictedPath_fixed hχ row flow n s N i j i u
  have hZj : Measurable Zj := measurable_predictedPath_fixed hχ row flow n s N i j j u
  have hpos : Measurable (fun Z : Config N => position (Zi Z) - position (Zj Z)) :=
    (measurable_fst.comp hZi).sub (measurable_fst.comp hZj)
  have hvel : Measurable (fun Z : Config N => velocity (Zi Z) - velocity (Zj Z)) :=
    (measurable_snd.comp hZi).sub (measurable_snd.comp hZj)
  have hforce : Measurable (fun Z : Config N =>
      predictionForce α χ row N (position (Zi Z) - position (Zj Z))) :=
    (measurable_predictionForce hχ row N hN).comp hpos
  have hscorei : Measurable (fun Z : Config N => velocityScore f (s + u) (Zi Z)) :=
    hscore.comp hZi
  have hscorej : Measurable (fun Z : Config N => velocityScore f (s + u) (Zj Z)) :=
    hscore.comp hZj
  have hinner : Measurable (fun Z : Config N =>
      ⟪velocityScore f (s + u) (Zi Z) - velocityScore f (s + u) (Zj Z),
        predictionForce α χ row N (position (Zi Z) - position (Zj Z))⟫_ℝ) :=
    Measurable.inner (hscorei.sub hscorej) hforce
  have hwpos : 0 < signW row N := signW_pos row hN
  have hcutχ : Measurable (fun Z : Config N =>
      χ (‖velocity (Zi Z) - velocity (Zj Z)‖ / signW row N)) := by
    have heq : (fun Z : Config N =>
        χ (‖velocity (Zi Z) - velocity (Zj Z)‖ / signW row N)) =
        fun Z : Config N =>
          smoothExtend χ (‖velocity (Zi Z) - velocity (Zj Z)‖ / signW row N) := by
      funext Z
      exact (smoothExtend_eq_chi_of_nonneg hχ
        (div_nonneg (norm_nonneg _) hwpos.le)).symm
    rw [heq]
    exact (contDiff_smoothExtend hχ).continuous.measurable.comp
      ((measurable_norm.comp hvel).div_const (signW row N))
  have hcut : Measurable (fun Z : Config N =>
      1 - χ (‖velocity (Zi Z) - velocity (Zj Z)‖ / signW row N)) :=
    measurable_const.sub hcutχ
  exact hinner.mul hcut

lemma measurable_signBlock_value {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (b : SignBlock N) (hb : b.valid) (u : ℝ)
    (hscore : Measurable (fun z : Phase => velocityScore f (s + u) z)) :
    Measurable (fun Z : Config N => SignBlock.value row χ flow n b s u Z) := by
  cases b with
  | pair i j hij =>
      simpa [SignBlock.value] using
        measurable_predictionL row hχ flow n s hN i j u hscore
  | triple i j k hij hik hjk Θ =>
      have hΘ : Measurable (fun Z : Config N => Θ (Z i) (Z k)) := by
        have hpair : Measurable (fun Z : Config N => (Z i, Z k)) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply k)
        exact hb.comp hpair
      have hL := measurable_predictionL row hχ flow n s hN i j u hscore
      simp only [SignBlock.value]
      convert hΘ.mul hL using 1


/-! ## Bounds on `predictionL`, the multipliers and the sign product -/

lemma abs_predictionL_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (u : ℝ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hscore : ∀ z : Phase, ‖velocityScore f (s + u) z‖ ≤ Cψ)
    (Z : Config N) :
    |predictionL row χ flow n s i j u Z| ≤
      2 * Cψ * (signA row N) ^ (-α) := by
  unfold predictionL
  set Zi : Phase := predictedPath α χ row flow.Φ n s N i j i u Z
  set Zj : Phase := predictedPath α χ row flow.Φ n s N i j j u Z
  have hdiff : ‖velocityScore f (s + u) Zi - velocityScore f (s + u) Zj‖ ≤ 2 * Cψ := by
    calc
      ‖velocityScore f (s + u) Zi - velocityScore f (s + u) Zj‖
          ≤ ‖velocityScore f (s + u) Zi‖ + ‖velocityScore f (s + u) Zj‖ :=
              norm_sub_le _ _
      _ ≤ Cψ + Cψ := add_le_add (hscore Zi) (hscore Zj)
      _ = 2 * Cψ := by ring
  have hF := norm_predictionForce_le hα hχ hrow hN (position Zi - position Zj)
  have hApos : 0 < signA row N := signA_pos row hN
  have hApow_nonneg : 0 ≤ (signA row N) ^ (-α) := le_of_lt (Real.rpow_pos_of_pos hApos _)
  have hval :
      |⟪velocityScore f (s + u) Zi - velocityScore f (s + u) Zj,
          predictionForce α χ row N (position Zi - position Zj)⟫_ℝ| ≤
        2 * Cψ * (signA row N) ^ (-α) := by
    calc
      |⟪velocityScore f (s + u) Zi - velocityScore f (s + u) Zj,
          predictionForce α χ row N (position Zi - position Zj)⟫_ℝ|
          ≤ ‖velocityScore f (s + u) Zi - velocityScore f (s + u) Zj‖ *
              ‖predictionForce α χ row N (position Zi - position Zj)‖ :=
              abs_real_inner_le_norm _ _
      _ ≤ (2 * Cψ) * (signA row N) ^ (-α) :=
              mul_le_mul hdiff hF (norm_nonneg _) (by positivity)
  have hcut : |1 - χ (‖velocity Zi - velocity Zj‖ / signW row N)| ≤ 1 := by
    have hw : 0 < signW row N := signW_pos row hN
    have hb := smoothCutoff_nonneg_le_one hχ
      (div_nonneg (norm_nonneg (velocity Zi - velocity Zj)) hw.le)
    exact abs_le.mpr ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩
  have hmul := mul_le_mul hval hcut (abs_nonneg _)
    (mul_nonneg (by positivity) hApow_nonneg)
  calc
    |predictionL row χ flow n s i j u Z|
        = |⟪velocityScore f (s + u) Zi - velocityScore f (s + u) Zj,
            predictionForce α χ row N (position Zi - position Zj)⟫_ℝ| *
            |1 - χ (‖velocity Zi - velocity Zj‖ / signW row N)| := by
              rw [predictionL, abs_mul]
    _ ≤ (2 * Cψ * (signA row N) ^ (-α)) * 1 := hmul
    _ = 2 * Cψ * (signA row N) ^ (-α) := mul_one _

lemma abs_multiplierApply_le_of_bound {row : ScalesRow} {N : ℕ}
    (b : SignBlock N) {KΘ : ℝ → ℝ} {NΘ : ℝ → ℕ} (hNΘ : NΘ 1 ≤ N)
    (hb : ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
      |SignBlock.multiplier b zi zk| ≤
        KΘ η' * (N : ℝ) ^ η' *
          (if b.isTriple then switchS row N zi zk else 1))
    (Z : Config N) :
    |b.multiplierApply Z| ≤ max 1 (KΘ 1 * (N : ℝ)) := by
  cases b with
  | pair i j hij =>
      simp [SignBlock.multiplierApply]
  | triple i j k hij hik hjk Θ =>
      have h := hb 1 (by norm_num) hNΘ (Z i) (Z k)
      have hNr : (N : ℝ) ^ (1 : ℝ) = (N : ℝ) := Real.rpow_one _
      simp only [SignBlock.multiplier, SignBlock.isTriple] at h
      rw [hNr] at h
      have hSle : switchS row N (Z i) (Z k) ≤ 1 := by
        unfold switchS; split_ifs <;> norm_num
      have hS0 : 0 ≤ switchS row N (Z i) (Z k) := by
        unfold switchS; split_ifs <;> norm_num
      have hmax0 : 0 ≤ max 1 (KΘ 1 * (N : ℝ)) := le_trans zero_le_one (le_max_left _ _)
      have hmaxr : KΘ 1 * (N : ℝ) ≤ max 1 (KΘ 1 * (N : ℝ)) := le_max_right _ _
      have h1 : KΘ 1 * (N : ℝ) * switchS row N (Z i) (Z k) ≤
          max 1 (KΘ 1 * (N : ℝ)) * switchS row N (Z i) (Z k) :=
        mul_le_mul_of_nonneg_right hmaxr hS0
      have h2 : max 1 (KΘ 1 * (N : ℝ)) * switchS row N (Z i) (Z k) ≤
          max 1 (KΘ 1 * (N : ℝ)) := by
        simpa using mul_le_mul_of_nonneg_left hSle hmax0
      have hfin := h.trans (h1.trans h2)
      simpa [SignBlock.multiplierApply] using hfin

lemma abs_signBlock_value_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (b : SignBlock N) (u : ℝ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hscore : ∀ z : Phase, ‖velocityScore f (s + u) z‖ ≤ Cψ)
    (KΘ : ℝ → ℝ) (NΘ : ℝ → ℕ) (hNΘ : NΘ 1 ≤ N)
    (hb : ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
      |SignBlock.multiplier b zi zk| ≤
        KΘ η' * (N : ℝ) ^ η' *
          (if b.isTriple then switchS row N zi zk else 1))
    (Z : Config N) :
    |SignBlock.value row χ flow n b s u Z| ≤
      max 1 (KΘ 1 * (N : ℝ)) * (2 * Cψ * (signA row N) ^ (-α)) := by
  have hApos : 0 < signA row N := signA_pos row hN
  have hL0 : 0 ≤ 2 * Cψ * (signA row N) ^ (-α) :=
    mul_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hApos _))
  cases b with
  | pair i j hij =>
      simp only [SignBlock.value]
      have hL := abs_predictionL_le hα row hrow hχ flow n s hN i j u hCψ hscore Z
      have hmax1 : 1 ≤ max 1 (KΘ 1 * (N : ℝ)) := le_max_left _ _
      calc
        |predictionL row χ flow n s i j u Z|
            ≤ 2 * Cψ * (signA row N) ^ (-α) := hL
        _ = 1 * (2 * Cψ * (signA row N) ^ (-α)) := (one_mul _).symm
        _ ≤ max 1 (KΘ 1 * (N : ℝ)) * (2 * Cψ * (signA row N) ^ (-α)) :=
              mul_le_mul_of_nonneg_right hmax1 hL0
  | triple i j k hij hik hjk Θ =>
      have hm := abs_multiplierApply_le_of_bound (row := row)
        (SignBlock.triple i j k hij hik hjk Θ) hNΘ hb Z
      have hL := abs_predictionL_le hα row hrow hχ flow n s hN i j u hCψ hscore Z
      have hmax0 : 0 ≤ max 1 (KΘ 1 * (N : ℝ)) := le_trans zero_le_one (le_max_left _ _)
      have hmul := mul_le_mul hm hL (abs_nonneg _) hmax0
      simp only [SignBlock.value]
      rw [abs_mul]
      simpa [SignBlock.multiplierApply] using hmul


lemma measurable_signProduct {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) {N r : ℕ} (hN : 1 ≤ N)
    (blocks : Fin r → SignBlock N) (hvalid : ∀ e, SignBlock.valid (blocks e))
    (u : Fin r → ℝ)
    (hscore : ∀ e : Fin r, Measurable (fun z : Phase => velocityScore f (s + u e) z)) :
    Measurable (fun Z : Config N => signProduct row χ flow n blocks s u Z) := by
  unfold signProduct
  apply Finset.measurable_prod
  intro e _
  exact measurable_signBlock_value row hχ flow n s hN (blocks e) (hvalid e) (u e) (hscore e)

lemma isProbabilityMeasure_productLaw_of_strongProfile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (N : ℕ) :
    IsProbabilityMeasure (productLaw f s N) := by
  obtain ⟨Φ, hframe⟩ := RieszChaos.Proofs.exists_vlasovFrame_proof (α := α) (T := T) (f := f)
    hf.toBaseProfile.toC2 hα
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hf.toBaseProfile.isProbabilityMeasure_vlasovMeasure hframe hs
  have hprob' : IsProbabilityMeasure (oneParticleMeasure (f s)) := by
    simpa [vlasovMeasure, oneParticleMeasure] using hprob
  exact isProbabilityMeasure_productLaw (f := f) (t := s) (N := N) hprob'

/-- The integrability conjunct of `lemma_sign`, under its multiplier bound
and for `N ≥ max 1 (NΘ 1)`. -/
theorem integrable_signProduct {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (n : ℕ) (flow : IndependentVlasovFlow α T f)
    {N r : ℕ} (hN : 1 ≤ N)
    (blocks : Fin r → SignBlock N)
    (hvalid : ∀ e, SignBlock.valid (blocks e))
    (KΘ : ℝ → ℝ) (NΘ : ℝ → ℕ) (hNΘ : NΘ 1 ≤ N)
    (hΘbound : ∀ e : Fin r, ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
      |SignBlock.multiplier (blocks e) zi zk| ≤
        KΘ η' * (N : ℝ) ^ η' *
          (if (blocks e).isTriple then switchS row N zi zk else 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (u : Fin r → ℝ) (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) :
    Integrable (signProduct row χ flow n blocks s u) (productLaw f s N) := by
  have hsprof : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, hf.hT]⟩
  haveI hprob : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw_of_strongProfile hα hf hsprof N
  have htu : ∀ e : Fin r, s + u e ∈ profileTimeInterval T := by
    intro e
    refine ⟨by linarith [(hu e).1, hs.1], ?_⟩
    have hH : signH row N ≤ 1 := signH_le_one hrow hN
    have hue : u e ≤ signH row N := (hu e).2
    linarith [hs.2, hue, hH, hf.hT]
  have hscore_meas : ∀ e : Fin r,
      Measurable (fun z : Phase => velocityScore f (s + u e) z) := fun e =>
    measurable_velocityScore_of_strongProfile hf (htu e)
  have hmeas : Measurable (fun Z : Config N => signProduct row χ flow n blocks s u Z) :=
    measurable_signProduct row hχ flow n s hN blocks hvalid u hscore_meas
  let Cψ : Fin r → ℝ := fun e =>
    Classical.choose (norm_velocityScore_le_of_strongProfile hf (htu e))
  have hCψ0 : ∀ e, 0 ≤ Cψ e := fun e =>
    (Classical.choose_spec (norm_velocityScore_le_of_strongProfile hf (htu e))).1
  have hCψ : ∀ e z, ‖velocityScore f (s + u e) z‖ ≤ Cψ e := fun e =>
    (Classical.choose_spec (norm_velocityScore_le_of_strongProfile hf (htu e))).2
  let Bblock : Fin r → ℝ := fun e =>
    max 1 (KΘ 1 * (N : ℝ)) * (2 * Cψ e * (signA row N) ^ (-α))
  have hBblock_nonneg : ∀ e, 0 ≤ Bblock e := by
    intro e
    have hApos : 0 < signA row N := signA_pos row hN
    have hmax0 : 0 ≤ max 1 (KΘ 1 * (N : ℝ)) := le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg hmax0
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hCψ0 e))
        (le_of_lt (Real.rpow_pos_of_pos hApos _)))
  let B : ℝ := ∏ e : Fin r, Bblock e
  refine Integrable.of_bound hmeas.aestronglyMeasurable B (Filter.Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs]
  have hboundZ : |signProduct row χ flow n blocks s u Z| ≤ B := by
    have hprod : |signProduct row χ flow n blocks s u Z| =
        ∏ e : Fin r, |SignBlock.value row χ flow n (blocks e) s (u e) Z| := by
      have hprod0 := Finset.abs_prod (Finset.univ : Finset (Fin r))
        (fun e : Fin r => SignBlock.value row χ flow n (blocks e) s (u e) Z)
      simpa [signProduct] using hprod0
    rw [hprod]
    calc
      ∏ e : Fin r, |SignBlock.value row χ flow n (blocks e) s (u e) Z|
          ≤ ∏ e : Fin r, Bblock e := by
            apply Finset.prod_le_prod₀ (fun e _ => abs_nonneg _)
            intro e _
            exact abs_signBlock_value_le hα row hrow hχ flow n s hN (blocks e) (u e)
              (hCψ0 e) (hCψ e) KΘ NΘ hNΘ (hΘbound e) Z
      _ = B := rfl
  exact hboundZ

end RieszChaos
