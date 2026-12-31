module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegA
public import RieszChaos.ProofsB.ZeroSub.Zsp4Force
public import RieszChaos.ProofsB.ZeroSub.Zsp4Score
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.KernelAdjoint

/-! # zsp_5 (a): helpers for the operator bound `‖(T^R - T)‖ ≤ C R^{3-α}` under the law at level `N` -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The short-range radial integral with its exact scaling `δ^{3-α}`. -/
theorem zsp5_ball {α δ : ℝ} (hα : IsRieszExponent α) (hδ : 0 < δ) :
    ∫⁻ u, bkBall α δ u ≤
      ENNReal.ofReal (δ ^ (3 - α)) *
        ∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α)) := by
  have hscale := bk_lintegral_smul hδ (bkBall_measurable α δ)
  have hpos : ENNReal.ofReal ((δ ^ 3)⁻¹) * ENNReal.ofReal (δ ^ 3) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hδ.le 3)), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  have hid : ∫⁻ u, bkBall α δ u = ENNReal.ofReal (δ ^ 3) * ∫⁻ x, bkBall α δ (δ • x) := by
    rw [hscale, ← mul_assoc, mul_comm (ENNReal.ofReal (δ ^ 3)), hpos, one_mul]
  have hpt : ∀ x : Pos, bkBall α δ (δ • x) ≤
      ENNReal.ofReal (δ ^ (-α)) *
        (Metric.ball (0 : Pos) 2).indicator (fun x => ENNReal.ofReal (‖x‖ ^ (-α))) x := by
    intro x
    unfold bkBall
    by_cases hx : ‖x‖ ≤ 1
    · have hmem : δ • x ∈ Metric.closedBall (0 : Pos) δ := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le]
        exact mul_le_of_le_one_right hδ.le hx
      have hmem2 : x ∈ Metric.ball (0 : Pos) 2 := by
        rw [mem_ball_zero_iff]; linarith
      rw [indicator_of_mem hmem, indicator_of_mem hmem2,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), norm_smul, Real.norm_of_nonneg hδ.le,
        Real.mul_rpow hδ.le (norm_nonneg _)]
    · have hmem : δ • x ∉ Metric.closedBall (0 : Pos) δ := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le]
        intro h
        exact hx (le_of_mul_le_mul_left (by simpa using h) hδ)
      rw [indicator_of_notMem hmem]
      exact zero_le
  rw [hid]
  calc ENNReal.ofReal (δ ^ 3) * ∫⁻ x, bkBall α δ (δ • x)
      ≤ ENNReal.ofReal (δ ^ 3) * ∫⁻ x, ENNReal.ofReal (δ ^ (-α)) *
          (Metric.ball (0 : Pos) 2).indicator (fun x => ENNReal.ofReal (‖x‖ ^ (-α))) x :=
        mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
    _ = ENNReal.ofReal (δ ^ 3) * (ENNReal.ofReal (δ ^ (-α)) *
          ∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator measurableSet_ball]
    _ = ENNReal.ofReal (δ ^ (3 - α)) *
          ∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hδ.le 3)]
        congr 2
        rw [sub_eq_add_neg, Real.rpow_add hδ, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]

/-- The kernel cut off by the regularisation is supported in the ball of radius `2R`. -/
theorem zsp5_cut (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (u : Pos) :
    ‖regularisedKernel α χ R u - rieszKernel α u‖ₑ ≤ bkBall α (2 * R) u := by
  rw [regularisedKernel_of_pos hR, sub_smul, one_smul, sub_sub_cancel_left, enorm_neg]
  unfold bkBall
  by_cases hu : ‖u‖ ≤ 2 * R
  · rw [indicator_of_mem (by rwa [mem_closedBall_zero_iff]), ← ofReal_norm, norm_smul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ ‖u‖ / R := div_nonneg (norm_nonneg _) hR.le
    have hχ0 : 0 ≤ χ (‖u‖ / R) := hχ.nonneg h0
    rw [Real.norm_of_nonneg hχ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one h0)).trans (pr_norm_riesz_le hα u)
  · have h2 : 2 ≤ ‖u‖ / R := (le_div_iff₀ hR).2 (not_le.1 hu).le
    rw [hχ.eq_zero _ h2, zero_smul, enorm_zero]
    exact zero_le

/-- Pointwise bounds of the density and of the score weighted density of the family. -/
theorem zsp5_moments (H : ZsbFamily α T f F (rieszField α f)) :
    ∃ Cρ CΨ : ℝ≥0∞, Cρ < ⊤ ∧ CΨ < ⊤ ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T,
      (∀ x : Pos, ∫⁻ v, ENNReal.ofReal (F N s (x, v)) ∂(volume : Measure Pos) ≤
        Cρ * ENNReal.ofReal (bkA x)) ∧
      (∀ x : Pos, ∫⁻ v, ENNReal.ofReal (‖velocityScore (F N) s (x, v)‖ ^ 2 * F N s (x, v))
        ∂(volume : Measure Pos) ≤ CΨ * ENNReal.ofReal (bkA x)) := by
  obtain ⟨A, hA0, hA⟩ := H.decay 16
  obtain ⟨K, hK0, hK⟩ := H.score (1 / 16) (by norm_num) (by norm_num)
  have hI : ∫⁻ v : Pos, ENNReal.ofReal (bkA v) < ⊤ := bkA_integral_lt_top
  have key : ∀ (c : ℝ), 0 ≤ c → ∀ (x : Pos) (g : Pos → ℝ),
      (∀ v, g v ≤ c * (bkA x * bkA v)) →
      ∫⁻ v, ENNReal.ofReal (g v) ≤
        (ENNReal.ofReal c * ∫⁻ v : Pos, ENNReal.ofReal (bkA v)) * ENNReal.ofReal (bkA x) := by
    intro c hc x g hg
    calc ∫⁻ v, ENNReal.ofReal (g v)
        ≤ ∫⁻ v : Pos, (ENNReal.ofReal c * ENNReal.ofReal (bkA x)) * ENNReal.ofReal (bkA v) := by
          refine lintegral_mono fun v => ?_
          refine (ENNReal.ofReal_le_ofReal (hg v)).trans_eq ?_
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (bkA_nonneg x), mul_assoc]
      _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top)]
          ring
  have hsplit : ∀ (p : ℝ), 8 ≤ p → ∀ x v : Pos,
      (1 + ‖((x, v) : Phase)‖) ^ (-p) ≤ bkA x * bkA v := by
    intro p hp x v
    refine le_trans (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg _)) (neg_le_neg hp)) ?_
    exact zsp4_weight_split (p := 8) (a := 4) (b := 4) (by norm_num) (by norm_num) (by norm_num)
      (x, v)
  refine ⟨ENNReal.ofReal A * ∫⁻ v : Pos, ENNReal.ofReal (bkA v),
    ENNReal.ofReal (K ^ 2 * A ^ (7 / 8 : ℝ)) * ∫⁻ v : Pos, ENNReal.ofReal (bkA v),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI,
    fun N hN s hs => ?_⟩
  have hnn : ∀ z, 0 ≤ F N s z := (H.prob N s hs).1
  have hFz : ∀ z : Phase, F N s z ≤ A * (1 + ‖z‖) ^ (-(16 : ℝ)) := by
    intro z
    have hp : (0 : ℝ) < (1 + ‖z‖) ^ (16 : ℕ) := by positivity
    have e : (1 + ‖z‖) ^ (-(16 : ℝ)) = ((1 + ‖z‖) ^ (16 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, Real.rpow_neg (by positivity)]
      norm_num
    rw [e, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact hA N hN s hs z
  refine ⟨fun x => key A hA0 x _ fun v => (hFz (x, v)).trans
    (mul_le_mul_of_nonneg_left (hsplit 16 (by norm_num) x v) hA0), fun x => ?_⟩
  refine key _ (mul_nonneg (sq_nonneg K) (Real.rpow_nonneg hA0 _)) x _ fun v => ?_
  have hpos : 0 < F N s (x, v) := (H.trans N hN).positive s hs (x, v)
  have hψ := (hK N hN s hs).1 (x, v)
  have hF78 : F N s (x, v) ^ (7 / 8 : ℝ) ≤
      A ^ (7 / 8 : ℝ) * (1 + ‖((x, v) : Phase)‖) ^ (-(14 : ℝ)) := by
    calc F N s (x, v) ^ (7 / 8 : ℝ)
        ≤ (A * (1 + ‖((x, v) : Phase)‖) ^ (-(16 : ℝ))) ^ (7 / 8 : ℝ) :=
          Real.rpow_le_rpow hpos.le (hFz _) (by norm_num)
      _ = A ^ (7 / 8 : ℝ) * (1 + ‖((x, v) : Phase)‖) ^ (-(14 : ℝ)) := by
          rw [Real.mul_rpow hA0 (by positivity), ← Real.rpow_mul (by positivity)]
          norm_num
  have hpow : (F N s (x, v) ^ (-(1 / 16 : ℝ))) ^ 2 * F N s (x, v) =
      F N s (x, v) ^ (7 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add_one hpos.ne']
    norm_num
  calc ‖velocityScore (F N) s (x, v)‖ ^ 2 * F N s (x, v)
      ≤ (K * F N s (x, v) ^ (-(1 / 16 : ℝ))) ^ 2 * F N s (x, v) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hψ 2) hpos.le
    _ = K ^ 2 * F N s (x, v) ^ (7 / 8 : ℝ) := by rw [← hpow]; ring
    _ ≤ K ^ 2 * (A ^ (7 / 8 : ℝ) * (bkA x * bkA v)) := by
        refine mul_le_mul_of_nonneg_left (hF78.trans ?_) (sq_nonneg K)
        exact mul_le_mul_of_nonneg_left (hsplit 14 (by norm_num) x v) (Real.rpow_nonneg hA0 _)
    _ = K ^ 2 * A ^ (7 / 8 : ℝ) * (bkA x * bkA v) := by ring

/-- Cauchy–Schwarz with the weight `ψ`. -/
theorem zsp5_cs {X : Type*} [MeasurableSpace X] {μ : Measure X} {ψ : X → ℝ} (hψ : Measurable ψ)
    {k a : X → ℝ≥0∞} (hk : Measurable k) (ha : Measurable a) :
    (∫⁻ w, ENNReal.ofReal (ψ w) * k w * a w ∂μ) ^ 2 ≤
      (∫⁻ w, ENNReal.ofReal (ψ w) ^ 2 * k w ∂μ) * ∫⁻ w, k w * a w ^ 2 ∂μ := by
  have hm1 : Measurable fun w => ENNReal.ofReal (ψ w) ^ 2 * k w :=
    (hψ.ennreal_ofReal.pow_const 2).mul hk
  have hm2 : Measurable fun w => a w / ENNReal.ofReal (ψ w) := ha.div hψ.ennreal_ofReal
  have h := op_lintegral_cs (μ := μ) hm1.aemeasurable hm2.aemeasurable
  have e1 : ∫⁻ w, ENNReal.ofReal (ψ w) ^ 2 * k w * (a w / ENNReal.ofReal (ψ w)) ∂μ =
      ∫⁻ w, ENNReal.ofReal (ψ w) * k w * a w ∂μ := by
    refine lintegral_congr fun w => ?_
    by_cases h0 : ENNReal.ofReal (ψ w) = 0
    · simp [h0]
    calc ENNReal.ofReal (ψ w) ^ 2 * k w * (a w / ENNReal.ofReal (ψ w))
        = ENNReal.ofReal (ψ w) * k w *
            (ENNReal.ofReal (ψ w) * (a w / ENNReal.ofReal (ψ w))) := by ring
      _ = ENNReal.ofReal (ψ w) * k w * a w := by
          rw [ENNReal.mul_div_cancel h0 ENNReal.ofReal_ne_top]
  have e2 : ∫⁻ w, ENNReal.ofReal (ψ w) ^ 2 * k w * (a w / ENNReal.ofReal (ψ w)) ^ 2 ∂μ ≤
      ∫⁻ w, k w * a w ^ 2 ∂μ := by
    refine lintegral_mono fun w => ?_
    calc ENNReal.ofReal (ψ w) ^ 2 * k w * (a w / ENNReal.ofReal (ψ w)) ^ 2
        = k w * (ENNReal.ofReal (ψ w) * (a w / ENNReal.ofReal (ψ w))) ^ 2 := by ring
      _ ≤ k w * a w ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le ENNReal.mul_div_le 2) zero_le
  rw [e1] at h
  exact h.trans (mul_le_mul_right e2 _)

/-- Schur bound for an operator with a kernel `ψ(w) κ(w,y)`. -/
theorem zsp5_schur {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {ψ : X → ℝ} (hψ : Measurable ψ) (hψ0 : ∀ w, 0 ≤ ψ w)
    {κ : X → X → ℝ≥0∞} (hκ : Measurable (Function.uncurry κ)) {a : X → ℝ≥0∞} (ha : Measurable a)
    {cr cc : ℝ≥0∞} (hcc : cc ≠ ⊤)
    (hrow : ∀ w, ∫⁻ y, κ w y ∂μ ≤ cr)
    (hcol : ∀ y, ∫⁻ w, ENNReal.ofReal (ψ w) ^ 2 * κ w y ∂μ ≤ cc) :
    ∫⁻ y, (∫⁻ w, ENNReal.ofReal (ψ w) * κ w y * a w ∂μ) ^ 2 ∂μ ≤
      cc * (cr * ∫⁻ w, a w ^ 2 ∂μ) := by
  have hκy : ∀ y, Measurable fun w => κ w y := fun y =>
    hκ.comp (measurable_id.prodMk measurable_const)
  have hstep : ∀ y, (∫⁻ w, ENNReal.ofReal (ψ w) * κ w y * a w ∂μ) ^ 2 ≤
      cc * ∫⁻ w, κ w y * a w ^ 2 ∂μ := fun y =>
    (zsp5_cs hψ (hκy y) ha).trans (mul_le_mul_left (hcol y) _)
  have hm : Measurable fun p : X × X => κ p.2 p.1 * a p.2 ^ 2 :=
    (hκ.comp measurable_swap).mul ((ha.comp measurable_snd).pow_const 2)
  calc ∫⁻ y, (∫⁻ w, ENNReal.ofReal (ψ w) * κ w y * a w ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ y, cc * ∫⁻ w, κ w y * a w ^ 2 ∂μ ∂μ := lintegral_mono hstep
    _ = cc * ∫⁻ w, ∫⁻ y, κ w y * a w ^ 2 ∂μ ∂μ := by
        rw [lintegral_const_mul' _ _ hcc, lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ cc * ∫⁻ w, cr * a w ^ 2 ∂μ := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono fun w => ?_) zero_le
        have hκw : Measurable fun y => κ w y := hκ.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_mul_const _ hκw]
        exact mul_le_mul_of_nonneg_right (hrow w) zero_le
    _ = cc * (cr * ∫⁻ w, a w ^ 2 ∂μ) := by rw [lintegral_const_mul _ (ha.pow_const 2)]

/-- Integration against the law at level `N` is integration against the density. -/
theorem zsp5_wd {f : ℝ → Phase → ℝ} {s : ℝ} (hFm : Measurable (f s)) (G : Phase → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ w, G w ∂(vlasovMeasure f s) =
      ∫⁻ w, ENNReal.ofReal (f s w) * G w ∂(volume : Measure Phase) := by
  rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hFm.ennreal_ofReal hG]
  rfl

/-- The difference of the regularised and the true field is bounded by `Cρ I`. -/
theorem zsp5_field (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) {f : ℝ → Phase → ℝ} {s : ℝ}
    (hFm : Measurable (f s)) (hf0 : ∀ z, 0 ≤ f s z) {Cρ I : ℝ≥0∞} (hCρ : Cρ < ⊤)
    (hρ : ∀ y : Pos, ∫⁻ v, ENNReal.ofReal (f s (y, v)) ≤ Cρ * ENNReal.ofReal (bkA y))
    {R : ℝ} (hR : 0 < R) (hball : ∫⁻ u, bkBall α (2 * R) u ≤ I) (x : Pos) :
    ‖regularisedRieszField α χ R f s x - rieszField α f s x‖ₑ ≤ Cρ * I := by
  -- the density
  have hρm : Measurable (spatialDensity f s) := by
    have : StronglyMeasurable fun x : Pos => ∫ v : Pos, f s (x, v) :=
      hFm.stronglyMeasurable.integral_prod_right'
    exact this.measurable
  have hρe : ∀ y : Pos, ‖spatialDensity f s y‖ₑ ≤ Cρ * ENNReal.ofReal (bkA y) := by
    intro y
    refine le_trans (enorm_integral_le_lintegral_enorm _) (le_trans (le_of_eq ?_) (hρ y))
    exact lintegral_congr fun v => Real.enorm_eq_ofReal (hf0 _)
  -- the two fields
  have hKm := pr_rieszKernel_measurable α
  have hKRm := pr_regKernel_measurable (α := α) hχ hR
  obtain ⟨Cr, hCr, hrow⟩ := zsp4_riesz_row hα
  have hint : ∀ (G : Pos → Pos), Measurable G → (∀ u, ‖G u‖ ≤ ‖rieszKernel α u‖) → ∀ x : Pos,
      Integrable (fun y : Pos => spatialDensity f s y • G (x - y)) := by
    intro G hGm hG x
    refine ⟨(hρm.smul (hGm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : ∀ y : Pos, ‖spatialDensity f s y • G (x - y)‖ₑ ≤
        Cρ * (ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) := by
      intro y
      rw [enorm_smul]
      have hG' : ‖G (x - y)‖ₑ ≤ ENNReal.ofReal ‖rieszKernel α (x - y)‖ := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hG _)
      refine (mul_le_mul' (hρe y) hG').trans (le_of_eq ?_)
      unfold bkA
      ring
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_const_mul' _ _ hCρ.ne]
    exact ENNReal.mul_lt_top hCρ (lt_of_le_of_lt (hrow x) hCr)
  have hG1 : ∀ u : Pos, ‖regularisedKernel α χ R u‖ ≤ ‖rieszKernel α u‖ := fun u =>
    zsp4_regKernel_le_riesz hχ hR u
  have e : regularisedRieszField α χ R f s x - rieszField α f s x =
      ∫ y : Pos, spatialDensity f s y •
        (regularisedKernel α χ R (x - y) - rieszKernel α (x - y)) := by
    unfold regularisedRieszField rieszField
    rw [← integral_sub (hint _ hKRm hG1 x) (hint _ hKm (fun _ => le_rfl) x)]
    simp only [smul_sub]
  rw [e]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hle : ∀ y : Pos, ‖spatialDensity f s y •
      (regularisedKernel α χ R (x - y) - rieszKernel α (x - y))‖ₑ ≤
      Cρ * bkBall α (2 * R) (x - y) := by
    intro y
    rw [enorm_smul]
    refine mul_le_mul' ((hρe y).trans ?_) (zsp5_cut hα hχ hR _)
    exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 (bkA_le_one y))
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_const_mul' _ _ hCρ.ne,
    lintegral_sub_left_eq_self (μ := (volume : Measure Pos)) (bkBall α (2 * R)) x]
  exact mul_le_mul_of_nonneg_left hball zero_le

/-- Fibre integration of a velocity weight against the cut kernel. -/
theorem zsp5_fib {Cρ I : ℝ≥0∞} (hCρ : Cρ < ⊤) (hIfin : I ≠ ⊤) {R : ℝ}
    (hball : ∫⁻ u, bkBall α (2 * R) u ≤ I) (G : Phase → ℝ≥0∞) (hG : Measurable G) (C : ℝ≥0∞)
    (hC : C ≠ ⊤) (hGb : ∀ x : Pos, ∫⁻ v, G (x, v) ≤ C * ENNReal.ofReal (bkA x)) (x0 : Pos) :
    ∫⁻ w : Phase, G w * (bkBall α (2 * R) (position w - x0) + Cρ * I) ≤
      C * I + Cρ * I * (C * ∫⁻ y : Pos, ENNReal.ofReal (bkA y)) := by
  have hk : Measurable fun x : Pos => bkBall α (2 * R) (x - x0) :=
    (bkBall_measurable α (2 * R)).comp (measurable_id.sub measurable_const)
  have hm : Measurable fun w : Phase => G w * (bkBall α (2 * R) (position w - x0) + Cρ * I) :=
    hG.mul ((hk.comp measurable_fst).add measurable_const)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hin : ∀ x : Pos, ∫⁻ v : Pos, G (x, v) * (bkBall α (2 * R) (position (x, v) - x0) + Cρ * I)
      ≤ C * ENNReal.ofReal (bkA x) * (bkBall α (2 * R) (x - x0) + Cρ * I) := by
    intro x
    change ∫⁻ v : Pos, G (x, v) * (bkBall α (2 * R) (x - x0) + Cρ * I) ≤ _
    rw [lintegral_mul_const _ (show Measurable (fun v : Pos => G (x, v)) from
      hG.comp measurable_prodMk_left)]
    exact mul_le_mul_of_nonneg_right (hGb x) zero_le
  refine (lintegral_mono hin).trans ?_
  have hA : Measurable fun x : Pos => ENNReal.ofReal (bkA x) := by
    unfold bkA
    exact (by fun_prop : Measurable fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))).ennreal_ofReal
  have hle : ∀ x : Pos, C * ENNReal.ofReal (bkA x) * (bkBall α (2 * R) (x - x0) + Cρ * I) ≤
      C * bkBall α (2 * R) (x - x0) + Cρ * I * (C * ENNReal.ofReal (bkA x)) := by
    intro x
    rw [mul_add, mul_comm (C * ENNReal.ofReal (bkA x)) (Cρ * I)]
    refine add_le_add ?_ le_rfl
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 (bkA_le_one x))) zero_le
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_add_left (hk.const_mul C),
    lintegral_const_mul _ hk, lintegral_const_mul' _ _ (ENNReal.mul_ne_top hCρ.ne hIfin),
    lintegral_const_mul' _ _ hC,
    lintegral_sub_right_eq_self (μ := (volume : Measure Pos)) (bkBall α (2 * R)) x0]
  exact add_le_add (mul_le_mul_of_nonneg_left hball zero_le) le_rfl

/-- Row bound of the cut kernel under the law at level `N`. -/
theorem zsp5_row {f : ℝ → Phase → ℝ} {s : ℝ} (hFm : Measurable (f s)) (hf0 : ∀ z, 0 ≤ f s z)
    (hfi : Integrable (f s)) (hf1 : ∫ z, f s z = 1) {Cρ I : ℝ≥0∞} (hCρ : Cρ < ⊤)
    (hρ : ∀ y : Pos, ∫⁻ v, ENNReal.ofReal (f s (y, v)) ≤ Cρ * ENNReal.ofReal (bkA y))
    {R : ℝ} (hball : ∫⁻ u, bkBall α (2 * R) u ≤ I) (w : Phase) :
    ∫⁻ y, (bkBall α (2 * R) (position w - position y) + Cρ * I) ∂(vlasovMeasure f s) ≤
      2 * Cρ * I := by
  have hdm : Measurable fun w : Phase => ENNReal.ofReal (f s w) := hFm.ennreal_ofReal
  have hsym : ∀ y : Phase, bkBall α (2 * R) (position w - position y) =
      bkBall α (2 * R) (position y - position w) := by
    intro y
    have hs : ∀ u : Pos, bkBall α (2 * R) (-u) = bkBall α (2 * R) u := by
      intro u
      unfold bkBall
      by_cases h : ‖u‖ ≤ 2 * R
      · rw [indicator_of_mem (by rwa [mem_closedBall_zero_iff, norm_neg]),
          indicator_of_mem (by rwa [mem_closedBall_zero_iff]), norm_neg]
      · rw [indicator_of_notMem (by rwa [mem_closedBall_zero_iff, norm_neg]),
          indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
    rw [← hs, neg_sub]
  have hm : Measurable fun y : Phase => (bkBall α (2 * R) (position w - position y) + Cρ * I) :=
    ((bkBall_measurable α (2 * R)).comp
      (measurable_const.sub measurable_fst)).add measurable_const
  rw [zsp5_wd hFm _ hm]
  have e : ∫⁻ y : Phase, ENNReal.ofReal (f s y) * (bkBall α (2 * R) (position w - position y) + Cρ * I) =
      ∫⁻ y : Phase, ENNReal.ofReal (f s y) *
        (bkBall α (2 * R) (position y - position w) + Cρ * I) :=
    lintegral_congr fun y => by
      exact congrArg (fun a => ENNReal.ofReal (f s y) * (a + Cρ * I)) (hsym y)
  refine e.trans_le ?_
  have h1 : ∫⁻ y : Phase, ENNReal.ofReal (f s y) *
      (bkBall α (2 * R) (position y - position w) + Cρ * I) ≤ Cρ * I + Cρ * I := by
    have hk : Measurable fun y : Phase => bkBall α (2 * R) (position y - position w) :=
      (bkBall_measurable α (2 * R)).comp (measurable_fst.sub measurable_const)
    simp only [mul_add]
    have hm3 : Measurable fun y : Phase => ENNReal.ofReal (f s y) *
        bkBall α (2 * R) (position y - position w) := hdm.mul hk
    rw [lintegral_add_left hm3, lintegral_mul_const _ hdm]
    refine add_le_add ?_ ?_
    · have hm2 : Measurable fun y : Phase => ENNReal.ofReal (f s y) *
          bkBall α (2 * R) (position y - position w) := hdm.mul hk
      rw [Measure.volume_eq_prod, lintegral_prod _ hm2.aemeasurable]
      have hin : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (x, v)) *
          bkBall α (2 * R) (position (x, v) - position w) ≤
          Cρ * bkBall α (2 * R) (x - position w) := by
        intro x
        change ∫⁻ v : Pos, ENNReal.ofReal (f s (x, v)) *
          bkBall α (2 * R) (x - position w) ≤ _
        rw [lintegral_mul_const _ (show Measurable (fun v : Pos => ENNReal.ofReal (f s (x, v)))
          from hdm.comp measurable_prodMk_left)]
        refine mul_le_mul_of_nonneg_right ((hρ x).trans ?_) zero_le
        exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 (bkA_le_one x))
      refine (lintegral_mono hin).trans ?_
      rw [lintegral_const_mul' _ _ hCρ.ne,
        lintegral_sub_right_eq_self (μ := (volume : Measure Pos)) (bkBall α (2 * R)) (position w)]
      exact mul_le_mul_of_nonneg_left hball zero_le
    · have : ∫⁻ y : Phase, ENNReal.ofReal (f s y) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0), hf1,
          ENNReal.ofReal_one]
      rw [this, one_mul]
  refine h1.trans (le_of_eq ?_)
  ring

/-- Column bound of the cut kernel weighted by the squared score. -/
theorem zsp5_col {f : ℝ → Phase → ℝ} {s : ℝ} (hFm : Measurable (f s)) (hf0 : ∀ z, 0 ≤ f s z)
    {ψ : Phase → Pos} (hψm : Measurable ψ) {Cρ CΨ I : ℝ≥0∞} (hCρ : Cρ < ⊤) (hCΨ : CΨ < ⊤)
    (hIfin : I ≠ ⊤)
    (hΨ : ∀ x : Pos, ∫⁻ v, ENNReal.ofReal (‖ψ (x, v)‖ ^ 2 * f s (x, v)) ≤
      CΨ * ENNReal.ofReal (bkA x))
    {R : ℝ} (hball : ∫⁻ u, bkBall α (2 * R) u ≤ I) (y : Phase) :
    ∫⁻ w, ENNReal.ofReal ‖ψ w‖ ^ 2 * (bkBall α (2 * R) (position w - position y) + Cρ * I)
        ∂(vlasovMeasure f s) ≤
      CΨ * (1 + Cρ * ∫⁻ y : Pos, ENNReal.ofReal (bkA y)) * I := by
  have hdm : Measurable fun w : Phase => ENNReal.ofReal (f s w) := hFm.ennreal_ofReal
  have hψ2 : Measurable fun w : Phase => ENNReal.ofReal ‖ψ w‖ ^ 2 :=
    (hψm.norm.ennreal_ofReal).pow_const 2
  have hm : Measurable fun w : Phase => ENNReal.ofReal ‖ψ w‖ ^ 2 * (bkBall α (2 * R) (position w - position y) + Cρ * I) :=
    hψ2.mul (((bkBall_measurable α (2 * R)).comp
      (measurable_fst.sub measurable_const)).add measurable_const)
  rw [zsp5_wd hFm _ hm]
  have hG : Measurable fun w : Phase =>
      ENNReal.ofReal (f s w) * ENNReal.ofReal ‖ψ w‖ ^ 2 := hdm.mul hψ2
  have e : ∀ w : Phase, ENNReal.ofReal (f s w) *
      (ENNReal.ofReal ‖ψ w‖ ^ 2 * (bkBall α (2 * R) (position w - position y) + Cρ * I)) =
      (ENNReal.ofReal (f s w) * ENNReal.ofReal ‖ψ w‖ ^ 2) *
        (bkBall α (2 * R) (position w - position y) + Cρ * I) := fun w => by
    rw [← mul_assoc]
  simp only [e]
  refine (zsp5_fib hCρ hIfin hball _ hG CΨ hCΨ.ne (fun x => ?_) (position y)).trans
    (le_of_eq (by ring))
  refine le_trans (le_of_eq (lintegral_congr fun v => ?_)) (hΨ x)
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hf0 _), mul_comm]

end RieszChaos.ProofsB
