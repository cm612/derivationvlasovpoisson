module

public import RieszChaos.ProofsB.S1.Scale
public import RieszChaos.ProofsB.S1.SmoothExtend
public import RieszChaos.ProofsB.S1.CrossAux

/-!
# Formula, support and coincidence with `K` for `Q_l` (TeX 1295-1299)
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

lemma fderiv_apply_eq_deriv_line {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (w : E) :
    fderiv ℝ f x w = deriv (fun t : ℝ => f (x + t • w)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const w
      simpa using h
    have h2 := h1.const_add x
    simpa [add_comm] using h2
  have hl : HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ => x + t • w) 0) := by
    simpa using hf.hasFDerivAt
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hl hline
  exact hcomp.deriv.symm

lemma predictionQField_eq_cutoff {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Y W : Pos) :
    predictionQField α χ row N lval (Y, W) =
      (1 - χ (‖Y‖ / predictionRadius row N lval W)) •
        crossPos (rieszKernel α Y) W := by
  have hB : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hnn : 0 ≤ ‖Y‖ / predictionRadius row N lval W := div_nonneg (norm_nonneg _) hB.le
  simp only [predictionQField]
  rw [smoothExtend_eq_chi_of_nonneg hχ hnn]

lemma predictionQ_eq_formula {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval : ℝ) (hN : 1 ≤ N) (hl : 0 < lval) (Y W : Pos) :
    predictionQ α χ row N lval Y W =
      (1 / 2 : ℝ) • curlSecond (predictionQField α χ row N lval) (Y, W) := by
  simp [predictionQ, hN, hl]

lemma predictionQ_eq_curl_formula {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Y W : Pos) :
    predictionQ α χ row N lval Y W =
      (1 / 2 : ℝ) • curlSecond (fun p : Pos × Pos =>
        (1 - χ (‖p.1‖ / predictionRadius row N lval p.2)) •
          crossPos (rieszKernel α p.1) p.2) (Y, W) := by
  rw [predictionQ_eq_formula χ row N lval hN hl Y W]
  congr 2
  funext p
  exact predictionQField_eq_cutoff hχ row hN hl p.1 p.2

/-- `Q_l` vanishes on the open ball `|Y| < B_l(W)`. -/
lemma predictionQ_eq_zero_of_lt {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Y W : Pos) (hY : ‖Y‖ < predictionRadius row N lval W) :
    predictionQ α χ row N lval Y W = 0 := by
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hcontB : ContinuousAt (fun q : Pos × Pos => predictionRadius row N lval q.2) (Y, W) :=
    ((contDiff_predictionRadius row N lval hθ).continuous.continuousAt).comp
      continuous_snd.continuousAt
  have hcont_ratio : ContinuousAt
      (fun q : Pos × Pos => ‖q.1‖ / predictionRadius row N lval q.2) (Y, W) :=
    ((continuous_norm.comp continuous_fst).continuousAt).div hcontB hBpos.ne'
  have hlt : ‖Y‖ / predictionRadius row N lval W < 1 :=
    (div_lt_one hBpos).mpr hY
  have hev : ∀ᶠ q : Pos × Pos in 𝓝 (Y, W),
      ‖q.1‖ / predictionRadius row N lval q.2 < 1 :=
    hcont_ratio.eventually (isOpen_Iio.mem_nhds hlt)
  have hFun : predictionQField α χ row N lval =ᶠ[𝓝 (Y, W)] fun _ => (0 : Pos) := by
    filter_upwards [hev] with q hq
    simp only [predictionQField, smoothExtend_eq_one hχ hq, sub_self, zero_smul]
  have hfd : fderiv ℝ (predictionQField α χ row N lval) (Y, W) = 0 := by
    rw [hFun.fderiv_eq]
    simp
  rw [predictionQ_eq_formula χ row N lval hN hl Y W]
  simp [curlSecond, hfd]

/-- `Q_l` vanishes up to `B_l` (closed ball). -/
lemma predictionQ_eq_zero_of_norm_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Y W : Pos) (hY : ‖Y‖ ≤ predictionRadius row N lval W) :
    predictionQ α χ row N lval Y W = 0 := by
  rcases lt_or_eq_of_le hY with hlt | heq
  · exact predictionQ_eq_zero_of_lt hχ row hN hl Y W hlt
  · have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
    have hYne : Y ≠ 0 := by
      intro h0
      have : ‖Y‖ = 0 := by simp [h0]
      linarith
    have hpath : Tendsto (fun t : ℝ => (((1 - t) • Y), W)) (𝓝[>] (0 : ℝ)) (𝓝 (Y, W)) := by
      have hc : Continuous (fun t : ℝ => (((1 - t) • Y), W)) := by fun_prop
      have h0 : (((1 - (0 : ℝ)) • Y), W) = (Y, W) := by simp
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [h0] using ht
    have hcontQ : Continuous
        (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2) :=
      continuous_predictionQ hχ row N lval
    have hlimQ : Tendsto
        (fun t : ℝ => predictionQ α χ row N lval ((1 - t) • Y) W)
        (𝓝[>] (0 : ℝ)) (𝓝 (predictionQ α χ row N lval Y W)) := by
      have h := (hcontQ.continuousAt (x := (Y, W))).tendsto.comp hpath
      simpa only [Function.comp_def] using h
    have hlim0 : Tendsto
        (fun t : ℝ => predictionQ α χ row N lval ((1 - t) • Y) W)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : Pos)) := by
      refine tendsto_const_nhds.congr' ?_
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hmem] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hlt : ‖(1 - t) • Y‖ < predictionRadius row N lval W := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht1, ← heq]
        nlinarith [norm_pos_iff.mpr hYne]
      exact (predictionQ_eq_zero_of_lt hχ row hN hl ((1 - t) • Y) W hlt).symm
    exact tendsto_nhds_unique hlimQ hlim0

/-- `Q_l` coincides with `K` on the open set `|Y| > 2 B_l(W)`. -/
lemma predictionQ_eq_rieszKernel_of_gt {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Y W : Pos) (hY : 2 * predictionRadius row N lval W < ‖Y‖) :
    predictionQ α χ row N lval Y W = rieszKernel α Y := by
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hYne : Y ≠ 0 := by
    intro h0
    have : ‖Y‖ = 0 := by simp [h0]
    linarith
  have hcontB : ContinuousAt (fun q : Pos × Pos => predictionRadius row N lval q.2) (Y, W) :=
    ((contDiff_predictionRadius row N lval hθ).continuous.continuousAt).comp
      continuous_snd.continuousAt
  have hcont_ratio : ContinuousAt
      (fun q : Pos × Pos => ‖q.1‖ / predictionRadius row N lval q.2) (Y, W) :=
    ((continuous_norm.comp continuous_fst).continuousAt).div hcontB hBpos.ne'
  have hgt : 2 < ‖Y‖ / predictionRadius row N lval W := by
    rw [lt_div_iff₀ hBpos]
    linarith
  have hev : ∀ᶠ q : Pos × Pos in 𝓝 (Y, W),
      2 < ‖q.1‖ / predictionRadius row N lval q.2 :=
    hcont_ratio.eventually (isOpen_Ioi.mem_nhds hgt)
  let G : Pos × Pos → Pos := fun q => crossPos (rieszKernel α q.1) q.2
  have hFun : predictionQField α χ row N lval =ᶠ[𝓝 (Y, W)] G := by
    filter_upwards [hev] with q hq
    have hqpos : 0 < ‖q.1‖ / predictionRadius row N lval q.2 := by linarith
    simp only [predictionQField, G]
    rw [smoothExtend_eq_chi hqpos, hχ.eq_zero _ hq.le, sub_zero, one_smul]
  have hfd : fderiv ℝ (predictionQField α χ row N lval) (Y, W) = fderiv ℝ G (Y, W) :=
    hFun.fderiv_eq
  have hGcont : ContDiffAt ℝ (⊤ : ℕ∞) G (Y, W) := by
    have hK : ContDiffAt ℝ (⊤ : ℕ∞) (rieszKernel α) Y := contDiffAt_rieszKernel α hYne
    have hKcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => rieszKernel α q.1) (Y, W) :=
      hK.comp (Y, W) contDiffAt_fst
    have hpair : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Pos × Pos => (rieszKernel α q.1, q.2)) (Y, W) :=
      hKcomp.prodMk contDiffAt_snd
    exact contDiff_crossPos.contDiffAt.comp (Y, W) hpair
  have hGdiff : DifferentiableAt ℝ G (Y, W) :=
    hGcont.differentiableAt (by simp)
  -- compare the `W`-derivatives of `G` with the constant-first-variable slice
  let H : Pos × Pos → Pos := fun q => crossPos (rieszKernel α Y) q.2
  have hHdiff : DifferentiableAt ℝ H (Y, W) := by
    have hlin : HasFDerivAt H ((crossPosLeftL (rieszKernel α Y)).comp
        (ContinuousLinearMap.snd ℝ Pos Pos)) (Y, W) :=
      (crossPosLeftL (rieszKernel α Y)).hasFDerivAt.comp (Y, W) hasFDerivAt_snd
    exact hlin.differentiableAt
  have hslice : ∀ v : Pos, fderiv ℝ G (Y, W) ((0 : Pos), v) =
      fderiv ℝ H (Y, W) ((0 : Pos), v) := by
    intro v
    rw [fderiv_apply_eq_deriv_line hGdiff ((0 : Pos), v),
      fderiv_apply_eq_deriv_line hHdiff ((0 : Pos), v)]
    congr 1
    funext t
    simp [G, H]
  have hcurl : curlSecond G (Y, W) = (2 : ℝ) • rieszKernel α Y := by
    have hcurlH : curlSecond H (Y, W) = (2 : ℝ) • rieszKernel α Y := by
      simpa [H] using curlSecond_crossPos (rieszKernel α Y) (Y, W)
    rw [← hcurlH]
    unfold curlSecond
    simp only [hslice]
  have hcurl' : curlSecond (predictionQField α χ row N lval) (Y, W) =
      (2 : ℝ) • rieszKernel α Y := by
    unfold curlSecond
    rw [hfd]
    exact hcurl
  rw [predictionQ_eq_formula χ row N lval hN hl Y W, hcurl']
  simp

/-- `Q_l` coincides with the Riesz kernel for `2 B_l(W) ≤ |Y|`. -/
lemma predictionQ_eq_rieszKernel_of_two_mul_le {α : ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (Y W : Pos)
    (hY : 2 * predictionRadius row N lval W ≤ ‖Y‖) :
    predictionQ α χ row N lval Y W = rieszKernel α Y := by
  rcases lt_or_eq_of_le hY with hlt | heq
  · exact predictionQ_eq_rieszKernel_of_gt hχ row hN hl Y W hlt
  · have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
    have hYne : Y ≠ 0 := by
      intro h0
      have : ‖Y‖ = 0 := by simp [h0]
      linarith
    have hpath : Tendsto (fun t : ℝ => (((1 + t) • Y), W)) (𝓝[>] (0 : ℝ)) (𝓝 (Y, W)) := by
      have hc : Continuous (fun t : ℝ => (((1 + t) • Y), W)) := by fun_prop
      have h0 : (((1 + (0 : ℝ)) • Y), W) = (Y, W) := by simp
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [h0] using ht
    have hcontQ : Continuous
        (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2) :=
      continuous_predictionQ hχ row N lval
    have hlimQ : Tendsto
        (fun t : ℝ => predictionQ α χ row N lval ((1 + t) • Y) W)
        (𝓝[>] (0 : ℝ)) (𝓝 (predictionQ α χ row N lval Y W)) := by
      have h := (hcontQ.continuousAt (x := (Y, W))).tendsto.comp hpath
      simpa only [Function.comp_def] using h
    have hKcont : ContinuousAt (rieszKernel α) Y :=
      (contDiffAt_rieszKernel α hYne).continuousAt
    have hpathK : Tendsto (fun t : ℝ => (1 + t) • Y) (𝓝[>] (0 : ℝ)) (𝓝 Y) := by
      have hc : Continuous (fun t : ℝ => (1 + t) • Y) := by fun_prop
      have h0 : (1 + (0 : ℝ)) • Y = Y := by simp
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [h0] using ht
    have hlimK : Tendsto
        (fun t : ℝ => rieszKernel α ((1 + t) • Y))
        (𝓝[>] (0 : ℝ)) (𝓝 (rieszKernel α Y)) :=
      hKcont.tendsto.comp hpathK
    have hlimK' : Tendsto
        (fun t : ℝ => predictionQ α χ row N lval ((1 + t) • Y) W)
        (𝓝[>] (0 : ℝ)) (𝓝 (rieszKernel α Y)) := by
      refine hlimK.congr' ?_
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hmem] with t ht
      have ht0 : 0 < t := ht.1
      have hlt : 2 * predictionRadius row N lval W < ‖(1 + t) • Y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + t), ← heq]
        nlinarith [predictionRadius_pos row hN hl W]
      exact (predictionQ_eq_rieszKernel_of_gt hχ row hN hl ((1 + t) • Y) W hlt).symm
    exact tendsto_nhds_unique hlimQ hlimK'

end RieszChaos
