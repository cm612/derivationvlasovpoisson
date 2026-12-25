module

public import RieszChaos.ProofsB.Sign.SignBasic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# The compactly supported radial potential of `predictionForce`

For `0 < a ≤ R`, `q(Y) = (χ(|Y|/R)-χ(|Y|/a)) K(Y)` is the gradient of the
radial potential
`V(Y) = ∫_r^{3R} (χ(s/R)-χ(s/a)) s^{-α} ds`, which vanishes for `|Y| ≥ 2R`
and is bounded in `L¹` by `C R^{4-α}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

noncomputable def signRadialFactor (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (s : ℝ) : ℝ :=
  (χ (s / signRstar row N) - χ (s / signA row N)) * s ^ (-α)

noncomputable def predictionPotential (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Y : Pos) : ℝ :=
  ∫ s in ‖Y‖..(3 * signRstar row N), signRadialFactor α χ row N s

lemma signRadialFactor_nonneg {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ signRadialFactor α χ row N s := by
  have hApos : 0 < signA row N := signA_pos row hN
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hAR : signA row N ≤ signRstar row N := signA_le_signRstar hrow hN
  have h1 : 0 ≤ s / signRstar row N := div_nonneg hs hRpos.le
  have h2 : 0 ≤ s / signA row N := div_nonneg hs hApos.le
  have hle : s / signRstar row N ≤ s / signA row N :=
    div_le_div_of_nonneg_left hs hApos hAR
  have hanti : χ (s / signA row N) ≤ χ (s / signRstar row N) :=
    hχ.antitoneOn (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr h2) hle
  have hpow : 0 ≤ s ^ (-α) := Real.rpow_nonneg hs _
  exact mul_nonneg (sub_nonneg.mpr hanti) hpow

lemma signRadialFactor_le_rpow {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : 0 < s) :
    signRadialFactor α χ row N s ≤ s ^ (-α) := by
  have hApos : 0 < signA row N := signA_pos row hN
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have h1 := smoothCutoff_nonneg_le_one hχ (r := s / signRstar row N)
    (div_nonneg hs.le hRpos.le)
  have h2 := smoothCutoff_nonneg_le_one hχ (r := s / signA row N)
    (div_nonneg hs.le hApos.le)
  have hdiff : χ (s / signRstar row N) - χ (s / signA row N) ≤ 1 := by
    linarith [h1.2, h2.1]
  have hpow : 0 ≤ s ^ (-α) := Real.rpow_nonneg hs.le _
  simpa [signRadialFactor] using mul_le_mul_of_nonneg_right hdiff hpow

lemma signRadialFactor_eq_zero_of_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ signA row N) :
    signRadialFactor α χ row N s = 0 := by
  have hApos : 0 < signA row N := signA_pos row hN
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hAR : signA row N ≤ signRstar row N := signA_le_signRstar hrow hN
  have h1 : s / signA row N ≤ 1 := (div_le_one hApos).mpr hs
  have h2 : s / signRstar row N ≤ 1 := by
    have : s / signRstar row N ≤ s / signA row N := by
      simpa using div_le_div_of_nonneg_left hs0 hApos hAR
    linarith
  have hχa : χ (s / signA row N) = 1 :=
    hχ.one_of_mem_Icc (div_nonneg hs0 hApos.le) h1
  have hχr : χ (s / signRstar row N) = 1 :=
    hχ.one_of_mem_Icc (div_nonneg hs0 hRpos.le) h2
  simp [signRadialFactor, hχa, hχr]

lemma signRadialFactor_eq_zero_of_two_mul_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : 2 * signRstar row N ≤ s) :
    signRadialFactor α χ row N s = 0 := by
  have hApos : 0 < signA row N := signA_pos row hN
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hAR : signA row N ≤ signRstar row N := signA_le_signRstar hrow hN
  have h2R : 2 ≤ s / signRstar row N := by
    rw [le_div_iff₀ hRpos]; linarith
  have h2A : 2 ≤ s / signA row N := by
    rw [le_div_iff₀ hApos]
    have h2a : 2 * signA row N ≤ s := le_trans (by linarith) hs
    linarith
  have hχR : χ (s / signRstar row N) = 0 := hχ.eq_zero _ h2R
  have hχA : χ (s / signA row N) = 0 := hχ.eq_zero _ h2A
  simp [signRadialFactor, hχR, hχA]


lemma continuousAt_smoothCutoff_of_pos {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {x : ℝ} (hx : 0 < x) : ContinuousAt χ x :=
  hχ.contDiffOn.continuousOn.continuousAt
    (mem_of_superset (Ioi_mem_nhds hx) Ioi_subset_Ici_self)

lemma continuousAt_signRadialFactor {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun t : ℝ => signRadialFactor α χ row N t) s := by
  have hApos : 0 < signA row N := signA_pos row hN
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hRratio : ContinuousAt (fun t : ℝ => t / signRstar row N) s :=
    continuousAt_id.div_const _
  have hAratio : ContinuousAt (fun t : ℝ => t / signA row N) s :=
    continuousAt_id.div_const _
  have hRpos' : 0 < s / signRstar row N := div_pos hs hRpos
  have hApos' : 0 < s / signA row N := div_pos hs hApos
  have h1 : ContinuousAt (fun t : ℝ => χ (t / signRstar row N)) s := by
    have hcomp := (continuousAt_smoothCutoff_of_pos hχ hRpos').comp
      (f := fun t : ℝ => t / signRstar row N)
      (continuousAt_id.div_const (signRstar row N))
    simpa [Function.comp_def] using hcomp
  have h2 : ContinuousAt (fun t : ℝ => χ (t / signA row N)) s := by
    have hcomp := (continuousAt_smoothCutoff_of_pos hχ hApos').comp
      (f := fun t : ℝ => t / signA row N)
      (continuousAt_id.div_const (signA row N))
    simpa [Function.comp_def] using hcomp
  have hsub : ContinuousAt (fun t : ℝ =>
      χ (t / signRstar row N) - χ (t / signA row N)) s := h1.sub h2
  have hpow : ContinuousAt (fun t : ℝ => t ^ (-α)) s :=
    Real.continuousAt_rpow_const s (-α) (Or.inl hs.ne')
  have hmul : ContinuousAt (fun t : ℝ =>
      (χ (t / signRstar row N) - χ (t / signA row N)) * t ^ (-α)) s := by
    have h := hsub.mul hpow
    convert h using 1
  simpa [signRadialFactor] using hmul

lemma continuousOn_signRadialFactor_Ioi {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun t : ℝ => signRadialFactor α χ row N t) (Set.Ioi 0) :=
  fun s hs => (continuousAt_signRadialFactor hχ hN hs).continuousWithinAt

lemma intervalIntegrable_signRadialFactor {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => signRadialFactor α χ row N t) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro s hs
  exact (continuousAt_signRadialFactor hχ hN (lt_of_lt_of_le ha hs.1)).continuousWithinAt

lemma hasDerivAt_signRadialIntegral {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ => ∫ s in u..(3 * signRstar row N),
        signRadialFactor α χ row N s)
      (-signRadialFactor α χ row N r) r := by
  have hApos : 0 < signA row N := signA_pos row hN
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hlt : 2 * signRstar row N < 3 * signRstar row N := by linarith
  rcases lt_or_ge r (3 * signRstar row N) with hrb | hrb
  · have hcont : ContinuousAt (fun t : ℝ => signRadialFactor α χ row N t) r :=
      continuousAt_signRadialFactor hχ hN hr
    have hint : IntervalIntegrable (fun t : ℝ => signRadialFactor α χ row N t)
        volume r (3 * signRstar row N) :=
      intervalIntegrable_signRadialFactor hχ hN hr hrb.le
    have hstrong : StronglyMeasurableAtFilter
        (fun t : ℝ => signRadialFactor α χ row N t) (𝓝 r) volume :=
      (continuousOn_signRadialFactor_Ioi hχ hN).stronglyMeasurableAtFilter
        isOpen_Ioi r hr
    exact intervalIntegral.integral_hasDerivAt_left hint hstrong hcont
  · have h2R : 2 * signRstar row N < r := by linarith
    have hzero_near : (fun u : ℝ => ∫ s in u..(3 * signRstar row N),
        signRadialFactor α χ row N s) =ᶠ[𝓝 r] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds h2R] with u hu
      have hzero_on : ∀ s : ℝ, 2 * signRstar row N ≤ s →
          signRadialFactor α χ row N s = 0 := fun s hs =>
        signRadialFactor_eq_zero_of_two_mul_le hχ hrow hN
          (by linarith [hs, hRpos]) hs
      rcases le_total u (3 * signRstar row N) with hle | hle
      · rw [intervalIntegral.integral_of_le hle]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro s hs
        exact hzero_on s (le_of_lt (lt_trans hu hs.1))
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle,
          setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
        intro s hs
        exact hzero_on s (le_of_lt (lt_of_lt_of_le hlt (le_of_lt hs.1)))
    have hg0 : signRadialFactor α χ row N r = 0 :=
      signRadialFactor_eq_zero_of_two_mul_le hχ hrow hN hr.le (by linarith)
    rw [hg0, neg_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hzero_near


lemma hasFDerivAt_norm_of_ne_zero {y : Pos} (hy : y ≠ 0) :
    HasFDerivAt (fun z : Pos => ‖z‖) ((‖y‖⁻¹) • innerSL ℝ y) y := by
  have hsq : HasFDerivAt (fun z : Pos => ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hne : ‖y‖ ^ 2 ≠ 0 := by
    have : 0 < ‖y‖ := norm_pos_iff.mpr hy
    positivity
  have hsqrt := hsq.sqrt hne
  have hfun : (fun z : Pos => Real.sqrt (‖z‖ ^ 2)) = fun z : Pos => ‖z‖ := by
    funext z
    exact Real.sqrt_sq (norm_nonneg z)
  rw [hfun] at hsqrt
  have hcoef : (1 / (2 * Real.sqrt (‖y‖ ^ 2))) • (2 • innerSL ℝ y) =
      (‖y‖⁻¹) • innerSL ℝ y := by
    rw [Real.sqrt_sq (norm_nonneg y)]
    ext v
    change (1 / (2 * ‖y‖)) • (2 • ((innerSL ℝ y : Pos →L[ℝ] ℝ) v)) =
      ‖y‖⁻¹ • ((innerSL ℝ y : Pos →L[ℝ] ℝ) v)
    simp only [innerSL_apply_apply, smul_eq_mul]
    have hnormpos : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    field_simp [hnormpos]
    ring
  rwa [hcoef] at hsqrt

lemma predictionPotential_eq_zero_of_two_mul_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) {Y : Pos}
    (hY : 2 * signRstar row N ≤ ‖Y‖) :
    predictionPotential α χ row N Y = 0 := by
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have h2R3R : 2 * signRstar row N < 3 * signRstar row N := by linarith
  unfold predictionPotential
  have hcongr : (∫ s in ‖Y‖..(3 * signRstar row N),
      signRadialFactor α χ row N s) = ∫ s in ‖Y‖..(3 * signRstar row N), (0 : ℝ) := by
    apply intervalIntegral.integral_congr_uIoo
    intro s hs
    have hmin : 2 * signRstar row N ≤ min ‖Y‖ (3 * signRstar row N) :=
      le_min hY h2R3R.le
    have h2s : 2 * signRstar row N < s := lt_of_le_of_lt hmin hs.1
    exact signRadialFactor_eq_zero_of_two_mul_le hχ hrow hN
      (by linarith [h2s, hRpos]) h2s.le
  rw [hcongr]
  simp

lemma predictionPotential_nonneg {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) (Y : Pos) :
    0 ≤ predictionPotential α χ row N Y := by
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  rcases lt_or_ge (2 * signRstar row N) ‖Y‖ with hlt | hge
  · rw [predictionPotential_eq_zero_of_two_mul_le hχ hrow hN (le_of_lt hlt)]
  · have h2R3R : 2 * signRstar row N < 3 * signRstar row N := by linarith
    have hle : ‖Y‖ ≤ 3 * signRstar row N := le_trans hge h2R3R.le
    unfold predictionPotential
    apply intervalIntegral.integral_nonneg hle
    intro s hs
    exact signRadialFactor_nonneg hχ hrow hN (le_trans (norm_nonneg Y) hs.1)

lemma predictionPotential_le_rpow {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {Y : Pos} (hY : Y ≠ 0) :
    predictionPotential α χ row N Y ≤
      ‖Y‖ ^ (1 - α) / (α - 1) := by
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have h2R3R : 2 * signRstar row N < 3 * signRstar row N := by linarith
  have hα1 : 0 < α - 1 := by linarith [hα.1]
  rcases lt_or_ge (2 * signRstar row N) ‖Y‖ with hlt | hge
  · rw [predictionPotential_eq_zero_of_two_mul_le hχ hrow hN (le_of_lt hlt)]
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hα1.le
  · have hle : ‖Y‖ ≤ 3 * signRstar row N := le_trans hge h2R3R.le
    have hint_g : IntervalIntegrable (fun s : ℝ => signRadialFactor α χ row N s)
        volume ‖Y‖ (3 * signRstar row N) :=
      intervalIntegrable_signRadialFactor hχ hN hYpos hle
    have hint_p : IntervalIntegrable (fun s : ℝ => s ^ (-α))
        volume ‖Y‖ (3 * signRstar row N) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      intro s hs
      exact (Real.continuousAt_rpow_const s (-α)
        (Or.inl (ne_of_gt (lt_of_lt_of_le hYpos hs.1)))).continuousWithinAt
    have hmono : (∫ s in ‖Y‖..(3 * signRstar row N),
        signRadialFactor α χ row N s) ≤
        ∫ s in ‖Y‖..(3 * signRstar row N), s ^ (-α) := by
      apply intervalIntegral.integral_mono_on hle hint_g hint_p
      intro s hs
      exact signRadialFactor_le_rpow hχ hrow hN
        (lt_of_lt_of_le hYpos hs.1)
    have hzero : (0 : ℝ) ∉ Set.uIcc ‖Y‖ (3 * signRstar row N) :=
      notMem_uIcc_of_lt hYpos (by positivity)
    have hpowint : (∫ s in ‖Y‖..(3 * signRstar row N), s ^ (-α)) =
        (((3 * signRstar row N) ^ (-α + 1) - ‖Y‖ ^ (-α + 1)) / (-α + 1)) := by
      rw [integral_rpow]
      right
      exact ⟨by linarith [hα.1], hzero⟩
    have hbound : (∫ s in ‖Y‖..(3 * signRstar row N), s ^ (-α)) ≤
        ‖Y‖ ^ (1 - α) / (α - 1) := by
      rw [hpowint]
      have hpos3R : 0 ≤ (3 * signRstar row N) ^ (1 - α) :=
        Real.rpow_nonneg (by positivity) _
      have hcalc : (((3 * signRstar row N) ^ (-α + 1) - ‖Y‖ ^ (-α + 1)) / (-α + 1))
          = (‖Y‖ ^ (1 - α) - (3 * signRstar row N) ^ (1 - α)) / (α - 1) := by
        have h1 : -α + 1 = -(α - 1) := by ring
        rw [h1]
        rw [show (‖Y‖ : ℝ) ^ (-(α - 1)) = ‖Y‖ ^ (1 - α) by congr 1; ring]
        rw [show ((3 * signRstar row N) : ℝ) ^ (-(α - 1)) =
            (3 * signRstar row N) ^ (1 - α) by congr 1; ring]
        field_simp [ne_of_gt hα1]
        ring
      rw [hcalc]
      rw [div_le_div_iff_of_pos_right hα1]
      linarith
    unfold predictionPotential
    exact hmono.trans hbound


lemma hasFDerivAt_predictionPotential_of_ne_zero {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {Y : Pos} (hY : Y ≠ 0) :
    HasFDerivAt (predictionPotential α χ row N)
      (-(innerSL ℝ (predictionForce α χ row N Y))) Y := by
  have hr : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hF := hasDerivAt_signRadialIntegral (α := α) hχ hrow hN hr
  have hnorm := hasFDerivAt_norm_of_ne_zero hY
  have hcomp := hF.comp_hasFDerivAt Y hnorm
  have hpow : ‖Y‖ ^ (-α) * ‖Y‖⁻¹ = ‖Y‖ ^ (-(1 + α)) := by
    have h : ‖Y‖ ^ (-(1 + α)) = ‖Y‖ ^ ((-α) + (-1)) := by congr 1; ring
    rw [h, Real.rpow_add hr, Real.rpow_neg_one]
  have hderiv : (-signRadialFactor α χ row N ‖Y‖) • ((‖Y‖⁻¹) • innerSL ℝ Y) =
      -(innerSL ℝ (predictionForce α χ row N Y)) := by
    have hforce : predictionForce α χ row N Y =
        ((χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)) *
          ‖Y‖ ^ (-(1 + α))) • Y := by
      unfold predictionForce
      rw [rieszKernel_of_ne_zero α hY, smul_smul]
    have hc : -((χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)) *
          ‖Y‖ ^ (-(1 + α))) =
        (-signRadialFactor α χ row N ‖Y‖) * ‖Y‖⁻¹ := by
      simp only [signRadialFactor]
      rw [← hpow]
      ring
    calc
      (-signRadialFactor α χ row N ‖Y‖) • ((‖Y‖⁻¹) • innerSL ℝ Y)
          = ((-signRadialFactor α χ row N ‖Y‖) * ‖Y‖⁻¹) • innerSL ℝ Y :=
              (smul_smul _ _ _)
      _ = (-((χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)) *
            ‖Y‖ ^ (-(1 + α)))) • innerSL ℝ Y := by rw [hc]
      _ = -(((χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)) *
            ‖Y‖ ^ (-(1 + α))) • innerSL ℝ Y) := by rw [neg_smul]
      _ = -(innerSL ℝ (((χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)) *
            ‖Y‖ ^ (-(1 + α))) • Y)) := by rw [map_smul]
      _ = -(innerSL ℝ (predictionForce α χ row N Y)) := by rw [hforce]
  have hcomp' : HasFDerivAt ((fun u : ℝ => ∫ s in u..(3 * signRstar row N),
      signRadialFactor α χ row N s) ∘ (fun z : Pos => ‖z‖))
      (-(innerSL ℝ (predictionForce α χ row N Y))) Y := by
    convert hcomp using 1
    exact hderiv.symm
  exact hcomp'


lemma predictionPotential_eq_of_norm_lt_signA {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {Y : Pos} (hY : Y ≠ 0) (hYlt : ‖Y‖ < signA row N) :
    predictionPotential α χ row N Y = predictionPotential α χ row N 0 := by
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hAR : signA row N ≤ signRstar row N := signA_le_signRstar hrow hN
  have hle : ‖Y‖ ≤ 3 * signRstar row N := by linarith [hYlt, hAR, hRpos]
  let g : ℝ → ℝ := fun s => signRadialFactor α χ row N s
  have hzero_on : ∀ s ∈ Set.Ioc (0 : ℝ) ‖Y‖, g s = 0 := by
    intro s hs
    exact signRadialFactor_eq_zero_of_le hχ hrow hN (le_of_lt hs.1)
      (by linarith [hs.2, hYlt])
  have h0r : IntervalIntegrable g volume 0 ‖Y‖ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (norm_nonneg Y)]
    exact (integrableOn_zero (μ := volume)).congr_fun (fun s hs => (hzero_on s hs).symm) measurableSet_Ioc
  have hr3 : IntervalIntegrable g volume ‖Y‖ (3 * signRstar row N) :=
    intervalIntegrable_signRadialFactor (α := α) hχ hN hYpos hle
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0r hr3
  have h0int : (∫ s in (0 : ℝ)..‖Y‖, g s) = 0 := by
    rw [intervalIntegral.integral_of_le (norm_nonneg Y)]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero_on
  have hadd' := hadd
  rw [h0int, zero_add] at hadd'
  unfold predictionPotential
  simpa [g] using hadd'

lemma hasFDerivAt_predictionPotential {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) (Y : Pos) :
    HasFDerivAt (predictionPotential α χ row N)
      (-(innerSL ℝ (predictionForce α χ row N Y))) Y := by
  by_cases hY : Y = 0
  · subst hY
    have hApos : 0 < signA row N := signA_pos row hN
    have hev : (fun z : Pos => predictionPotential α χ row N z) =ᶠ[𝓝 0]
        (fun _ : Pos => predictionPotential α χ row N 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Pos) hApos] with z hz
      have hzA : ‖z‖ < signA row N := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      by_cases hz0 : z = 0
      · simp [hz0]
      · exact predictionPotential_eq_of_norm_lt_signA hα hχ hrow hN hz0 hzA
    have hconst := hasFDerivAt_zero_of_eventually_const (𝕜 := ℝ)
      (f := fun z : Pos => predictionPotential α χ row N z) (x := 0)
      (c := predictionPotential α χ row N 0) hev
    have hzero : (-(innerSL ℝ (predictionForce α χ row N 0))) = (0 : Pos →L[ℝ] ℝ) := by
      simp [predictionForce, rieszKernel_zero]
    rw [hzero]
    exact hconst
  · exact hasFDerivAt_predictionPotential_of_ne_zero (α := α) hα hχ hrow hN hY


lemma integrable_abs_predictionPotential {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun Y : Pos => |predictionPotential α χ row N Y|) volume := by
  have hRpos : 0 < signRstar row N := signRstar_pos row hN
  have h2Rpos : 0 < 2 * signRstar row N := by positivity
  have hα1 : 0 < α - 1 := by linarith [hα.1]
  have hα4 : 0 < 4 - α := by linarith [hα.2]
  let u : Pos → ℝ := Set.indicator (Metric.ball (0 : Pos) (2 * signRstar row N))
    (fun Y : Pos => ‖Y‖ ^ (1 - α) / (α - 1))
  have hOn : IntegrableOn (fun Y : Pos => ‖Y‖ ^ (1 - α) / (α - 1))
      (Metric.ball (0 : Pos) (2 * signRstar row N)) volume := by
    have hbase : IntegrableOn (fun Y : Pos => ‖Y‖ ^ (1 - α))
        (Metric.ball (0 : Pos) (2 * signRstar row N)) volume := by
      have h := CoulombCutoff.integrableOn_rpow_norm_ball (s := α - 1)
        (by linarith [hα.2]) h2Rpos
      convert h using 2
      congr 1
      ring
    exact hbase.div_const (α - 1)
  have hu : Integrable u volume := by
    exact (integrable_indicator_iff measurableSet_ball).2 hOn
  have hVcont : Continuous (fun Y : Pos => |predictionPotential α χ row N Y|) := by
    have hdiff : ∀ Y : Pos, DifferentiableAt ℝ (predictionPotential α χ row N) Y :=
      fun Y => (hasFDerivAt_predictionPotential (α := α) hα hχ hrow hN Y).differentiableAt
    have hcont : Continuous (predictionPotential α χ row N) :=
      continuous_iff_continuousAt.mpr fun Y => (hdiff Y).continuousAt
    exact continuous_abs.comp hcont
  have hae : ∀ᵐ Y : Pos ∂volume,
      ‖(|predictionPotential α χ row N Y|)‖ ≤ u Y := by
    filter_upwards [Measure.ae_ne volume (0 : Pos)] with Y hYne
    rw [Real.norm_eq_abs, abs_abs]
    by_cases hY : ‖Y‖ < 2 * signRstar row N
    · have hmem : Y ∈ Metric.ball (0 : Pos) (2 * signRstar row N) := by
        simpa [Metric.mem_ball, dist_zero_right] using hY
      have huval : u Y = ‖Y‖ ^ (1 - α) / (α - 1) := by
        simp [u, Set.indicator_of_mem hmem]
      rw [huval]
      have hVnn : 0 ≤ predictionPotential α χ row N Y :=
        predictionPotential_nonneg hχ hrow hN Y
      rw [abs_of_nonneg hVnn]
      exact predictionPotential_le_rpow hα hχ hrow hN hYne
    · have hge : 2 * signRstar row N ≤ ‖Y‖ := le_of_not_gt hY
      have hVzero : predictionPotential α χ row N Y = 0 :=
        predictionPotential_eq_zero_of_two_mul_le hχ hrow hN hge
      have hnotmem : Y ∉ Metric.ball (0 : Pos) (2 * signRstar row N) := by
        simp [Metric.mem_ball, dist_zero_right, hY]
      have huval : u Y = 0 := by simp [u, Set.indicator_of_notMem hnotmem]
      rw [hVzero, abs_zero, huval]
  exact Integrable.mono' hu hVcont.measurable.aestronglyMeasurable hae

lemma integral_abs_predictionPotential_le {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
      (∫ Y : Pos, |predictionPotential α χ row N Y| ∂volume) ≤
        C * (signRstar row N) ^ (4 - α) := by
  refine ⟨4 * Real.pi * (2 : ℝ) ^ (4 - α) / ((4 - α) * (α - 1)), ?_, ?_⟩
  · have hα1 : 0 < α - 1 := by linarith [hα.1]
    have hα4 : 0 < 4 - α := by linarith [hα.2]
    have hpi : 0 ≤ Real.pi := Real.pi_nonneg
    have h2pow : 0 ≤ (2 : ℝ) ^ (4 - α) := Real.rpow_nonneg (by norm_num) _
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpi) h2pow)
      (mul_nonneg hα4.le hα1.le)
  · intro N hN
    have hRpos : 0 < signRstar row N := signRstar_pos row hN
    have h2Rpos : 0 < 2 * signRstar row N := by positivity
    have hα1 : 0 < α - 1 := by linarith [hα.1]
    have hα4 : 0 < 4 - α := by linarith [hα.2]
    let f : Pos → ℝ := fun Y => ‖Y‖ ^ (1 - α) / (α - 1)
    have hOn : IntegrableOn f (Metric.ball (0 : Pos) (2 * signRstar row N)) volume := by
      have hbase : IntegrableOn (fun Y : Pos => ‖Y‖ ^ (1 - α))
          (Metric.ball (0 : Pos) (2 * signRstar row N)) volume := by
        have h := CoulombCutoff.integrableOn_rpow_norm_ball (s := α - 1)
          (by linarith [hα.2]) h2Rpos
        convert h using 2
        congr 1
        ring
      exact hbase.div_const (α - 1)
    have hVint := integrable_abs_predictionPotential (α := α) hα hχ hrow hN
    have hind : Integrable (Set.indicator (Metric.ball (0 : Pos) (2 * signRstar row N)) f)
        volume := (integrable_indicator_iff measurableSet_ball).2 hOn
    have hae_le : (fun Y : Pos => |predictionPotential α χ row N Y|) ≤ᵐ[volume]
        Set.indicator (Metric.ball (0 : Pos) (2 * signRstar row N)) f := by
      filter_upwards [Measure.ae_ne volume (0 : Pos)] with Y hYne
      by_cases hY : ‖Y‖ < 2 * signRstar row N
      · have hmem : Y ∈ Metric.ball (0 : Pos) (2 * signRstar row N) := by
          simpa [Metric.mem_ball, dist_zero_right] using hY
        have hVnn : 0 ≤ predictionPotential α χ row N Y :=
          predictionPotential_nonneg hχ hrow hN Y
        rw [abs_of_nonneg hVnn, Set.indicator_of_mem hmem]
        exact predictionPotential_le_rpow hα hχ hrow hN hYne
      · have hge : 2 * signRstar row N ≤ ‖Y‖ := le_of_not_gt hY
        have hVzero : predictionPotential α χ row N Y = 0 :=
          predictionPotential_eq_zero_of_two_mul_le hχ hrow hN hge
        have hnotmem : Y ∉ Metric.ball (0 : Pos) (2 * signRstar row N) := by
          simp [Metric.mem_ball, dist_zero_right, hY]
        rw [hVzero, abs_zero, Set.indicator_of_notMem hnotmem]
    have hmono : (∫ Y : Pos, |predictionPotential α χ row N Y| ∂volume) ≤
        ∫ Y : Pos, Set.indicator (Metric.ball (0 : Pos) (2 * signRstar row N)) f Y ∂volume :=
      integral_mono_ae hVint hind hae_le
    have hIntU : (∫ Y : Pos,
        Set.indicator (Metric.ball (0 : Pos) (2 * signRstar row N)) f Y ∂volume) =
        ∫ Y in Metric.ball (0 : Pos) (2 * signRstar row N), f Y ∂volume := by
      rw [integral_indicator measurableSet_ball]
    have hIntEq3 : (∫ Y in Metric.ball (0 : Pos) (2 * signRstar row N), f Y ∂volume) =
        (1 / (α - 1)) * ∫ Y in Metric.ball (0 : Pos) (2 * signRstar row N),
          ‖Y‖ ^ (1 - α) ∂volume := by
      have h1 : f = fun Y : Pos => (1 / (α - 1)) * ‖Y‖ ^ (1 - α) := by
        funext Y
        simp [f, div_eq_mul_inv, mul_comm]
      rw [h1, integral_const_mul]
    have hballint : (∫ Y in Metric.ball (0 : Pos) (2 * signRstar row N),
        ‖Y‖ ^ (1 - α) ∂volume) =
        4 * Real.pi * (2 * signRstar row N) ^ (4 - α) / (4 - α) := by
      have h := CoulombCutoff.integral_rpow_norm_ball (s := α - 1)
        (by linarith [hα.2]) h2Rpos
      have hfun : (fun Y : Pos => ‖Y‖ ^ (1 - α)) =
          fun Y : Pos => ‖Y‖ ^ (-(α - 1)) := by
        funext Y
        congr 1
        ring
      rw [hfun, h]
      have h3 : (3 : ℝ) - (α - 1) = 4 - α := by ring
      rw [h3]
    calc
      (∫ Y : Pos, |predictionPotential α χ row N Y| ∂volume)
          ≤ ∫ Y : Pos,
              Set.indicator (Metric.ball (0 : Pos) (2 * signRstar row N)) f Y ∂volume := hmono
      _ = ∫ Y in Metric.ball (0 : Pos) (2 * signRstar row N), f Y ∂volume := hIntU
      _ = (1 / (α - 1)) *
            ∫ Y in Metric.ball (0 : Pos) (2 * signRstar row N),
              ‖Y‖ ^ (1 - α) ∂volume := hIntEq3
      _ = (1 / (α - 1)) *
            (4 * Real.pi * (2 * signRstar row N) ^ (4 - α) / (4 - α)) := by rw [hballint]
      _ = (4 * Real.pi * (2 : ℝ) ^ (4 - α) / ((4 - α) * (α - 1))) *
            (signRstar row N) ^ (4 - α) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hRpos.le]
            field_simp [ne_of_gt hα4, ne_of_gt hα1]

end RieszChaos
