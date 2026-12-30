module

public import RieszChaos.ProofsB.S5.Local.S5LocalSmallness
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivExplicit
public import RieszChaos.ProofsB.S5.Local.S5IndependentDerivExplicit

/-!
# Quantitative preliminary lemmas for the radius-one neighbourhood

This module supplies the two estimates needed to run the local tested-family
derivative propagation on the *unit* scaled ball:

* `predictionMScaled_le_two_of_close`: with the strengthened threshold
  `b' * ε * (P+1) ≤ l/5`, the majorant changes by at most the factor `2`
  (instead of `9`).  This is used to pass the good row-sum bound from the
  centre to the whole unit scaled ball without losing the additive `+1` in
  `(C+1)`.
* `predictionHAt_le_two_of_mem_ball_one`: consequently, on the unit scaled
  ball around a good configuration, every row entry `H^b` is at most twice its
  centre value, using the explicit uniform independent derivative bound.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.M2RadiusOne

open RieszChaos

/-- Majorant persistence with factor `2` (instead of `9`): if the scaled
relative phases are `ε`-close and `b' * ε * (P+1) ≤ l/5`, then
`M^l(p) ≤ 2 M^l(q)`. -/
lemma predictionMScaled_le_two_of_close
    (row : ScalesRow) (hd : (row.d : ℝ) < 1) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {p q : Phase} {ε : ℝ}
    (hclose : ‖p - q‖ ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 5) :
    predictionMScaled row N lval (signBPrime row N) (signH row N) p ≤
      2 * predictionMScaled row N lval (signBPrime row N) (signH row N) q := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  let Yp : Pos := b • p.1
  let Wp : Pos := (b / h : ℝ) • p.2
  let Yq : Pos := b • q.1
  let Wq : Pos := (b / h : ℝ) • q.2
  have hfst : ‖p.1 - q.1‖ ≤ ‖p - q‖ := by
    have hle := le_max_left ‖(p - q).1‖ ‖(p - q).2‖
    rw [← Prod.norm_def] at hle
    simpa using hle
  have hsnd : ‖p.2 - q.2‖ ≤ ‖p - q‖ := by
    have hle := le_max_right ‖(p - q).1‖ ‖(p - q).2‖
    rw [← Prod.norm_def] at hle
    simpa using hle
  have hYdiff : ‖Yp - Yq‖ ≤ b * ε := by
    have hEq : Yp - Yq = b • (p.1 - q.1) := by simp [Yp, Yq, smul_sub]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
    exact mul_le_mul_of_nonneg_left (hfst.trans hclose) hbpos.le
  have hWdiff : ‖Wp - Wq‖ ≤ (b / h) * ε := by
    have hEq : Wp - Wq = (b / h : ℝ) • (p.2 - q.2) := by simp [Wp, Wq, smul_sub]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbpos hhpos)]
    exact mul_le_mul_of_nonneg_left (hsnd.trans hclose) (div_nonneg hbpos.le hhpos.le)
  have hBdiff : ‖predictionRadius row N lval Wp - predictionRadius row N lval Wq‖ ≤
      predictionP row * b * ε := by
    have h1 := predictionRadius_lipschitz_predictionP row hd hN hl hlh Wp Wq
    calc ‖predictionRadius row N lval Wp - predictionRadius row N lval Wq‖
        ≤ predictionP row * h * ‖Wp - Wq‖ := h1
      _ ≤ predictionP row * h * ((b / h) * ε) := by
          exact mul_le_mul_of_nonneg_left hWdiff (by positivity)
      _ = predictionP row * b * ε := by field_simp [hhpos.ne']
  have hnormdiff : |‖Yp‖ - ‖Yq‖| ≤ ‖Yp - Yq‖ := abs_norm_sub_norm_le Yp Yq
  have hbase_diff : |(predictionRadius row N lval Wp + ‖Yp‖) -
      (predictionRadius row N lval Wq + ‖Yq‖)| ≤
      b * ε * (predictionP row + 1) := by
    calc |(predictionRadius row N lval Wp + ‖Yp‖) -
          (predictionRadius row N lval Wq + ‖Yq‖)|
        = |(predictionRadius row N lval Wp - predictionRadius row N lval Wq) +
            (‖Yp‖ - ‖Yq‖)| := by congr 1; ring
      _ ≤ |predictionRadius row N lval Wp - predictionRadius row N lval Wq| +
            |‖Yp‖ - ‖Yq‖| := abs_add_le _ _
      _ ≤ predictionP row * b * ε + b * ε := by
          refine add_le_add ?_ (hnormdiff.trans hYdiff)
          rw [Real.norm_eq_abs] at hBdiff
          exact hBdiff
      _ = b * ε * (predictionP row + 1) := by ring
  have hbase_diff_le : |(predictionRadius row N lval Wp + ‖Yp‖) -
      (predictionRadius row N lval Wq + ‖Yq‖)| ≤ lval / 5 := by
    refine hbase_diff.trans ?_
    simpa [b] using hε
  have hBq_ge : lval ≤ predictionRadius row N lval Wq :=
    predictionRadius_ge_lval row hd hN hl hlh Wq
  let baseQ : ℝ := predictionRadius row N lval Wq + ‖Yq‖
  let baseP : ℝ := predictionRadius row N lval Wp + ‖Yp‖
  have hbaseQ_pos : 0 < baseQ :=
    add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hl Wq) (norm_nonneg Yq)
  have hbaseP_pos : 0 < baseP :=
    add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hl Wp) (norm_nonneg Yp)
  have hBq_ge' : lval ≤ baseQ := by
    dsimp [baseQ]
    linarith [hBq_ge, norm_nonneg Yq]
  have hbaseP_ge : baseQ / (5 / 4 : ℝ) ≤ baseP := by
    have h1 := (abs_le.mp hbase_diff_le).1
    have h2 : baseQ / (5 / 4 : ℝ) = baseQ - baseQ / 5 := by ring
    have h3 : baseQ / 5 ≥ lval / 5 :=
      div_le_div_of_nonneg_right hBq_ge' (by norm_num : (0 : ℝ) ≤ 5)
    have h4 : baseQ - lval / 5 ≤ baseP := by
      dsimp [baseP, baseQ] at h1 ⊢
      nlinarith
    calc baseQ / (5 / 4 : ℝ) = baseQ - baseQ / 5 := h2
      _ ≤ baseQ - lval / 5 := by linarith
      _ ≤ baseP := h4
  have hexp : (-3 + (row.d : ℝ)) ≤ 0 := by linarith
  have hstep1 : baseP ^ (-3 + (row.d : ℝ)) ≤
      (baseQ / (5 / 4 : ℝ)) ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hbaseP_ge hexp
  have hratio_exp : 3 - (row.d : ℝ) ≤ 3 := by linarith
  have hpow_ratio : (5 / 4 : ℝ) ^ (3 - (row.d : ℝ)) ≤ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 4) hratio_exp
    have h2 : (5 / 4 : ℝ) ^ (3 : ℝ) = (125 / 64 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    norm_num at h1 ⊢
    linarith
  have hdiv_eq : (baseQ / (5 / 4 : ℝ)) ^ (-3 + (row.d : ℝ)) =
      baseQ ^ (-3 + (row.d : ℝ)) * (5 / 4 : ℝ) ^ (3 - (row.d : ℝ)) := by
    calc (baseQ / (5 / 4 : ℝ)) ^ (-3 + (row.d : ℝ))
        = baseQ ^ (-3 + (row.d : ℝ)) / (5 / 4 : ℝ) ^ (-3 + (row.d : ℝ)) :=
          Real.div_rpow hbaseQ_pos.le (by norm_num : (0 : ℝ) ≤ 5 / 4)
            (-3 + (row.d : ℝ))
      _ = baseQ ^ (-3 + (row.d : ℝ)) * ((5 / 4 : ℝ) ^ (-3 + (row.d : ℝ)))⁻¹ := by
          rw [div_eq_mul_inv]
      _ = baseQ ^ (-3 + (row.d : ℝ)) * (5 / 4 : ℝ) ^ (-(-3 + (row.d : ℝ))) := by
          rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      _ = baseQ ^ (-3 + (row.d : ℝ)) * (5 / 4 : ℝ) ^ (3 - (row.d : ℝ)) := by
          have hexp_eq : -(-3 + (row.d : ℝ)) = 3 - (row.d : ℝ) := by ring
          rw [hexp_eq]
  have hbaseQ_pow_nn : 0 ≤ baseQ ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_nonneg hbaseQ_pos.le _
  have hpow : baseP ^ (-3 + (row.d : ℝ)) ≤
      2 * baseQ ^ (-3 + (row.d : ℝ)) := by
    calc baseP ^ (-3 + (row.d : ℝ))
        ≤ (baseQ / (5 / 4 : ℝ)) ^ (-3 + (row.d : ℝ)) := hstep1
      _ = baseQ ^ (-3 + (row.d : ℝ)) * (5 / 4 : ℝ) ^ (3 - (row.d : ℝ)) := hdiv_eq
      _ ≤ baseQ ^ (-3 + (row.d : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hpow_ratio hbaseQ_pow_nn
      _ = 2 * baseQ ^ (-3 + (row.d : ℝ)) := by ring
  have hMI : 1 ≤ predictionM row N lval Yq Wq := predictionM_ge_one row hN hl Yq Wq
  have hMp : predictionM row N lval Yp Wp =
      1 + baseP ^ (-3 + (row.d : ℝ)) := rfl
  have hMq : predictionM row N lval Yq Wq =
      1 + baseQ ^ (-3 + (row.d : ℝ)) := rfl
  have hfinal : predictionM row N lval Yp Wp ≤ 2 * predictionM row N lval Yq Wq := by
    rw [hMp, hMq]
    linarith
  simpa [predictionMScaled, b, h, Yp, Wp, Yq, Wq] using hfinal

/-- Explicit uniform bound for the scaled independent path derivative. -/
noncomputable def m2IndependentDerivBound
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f) : ℝ :=
  independentScaledDerivBoundExplicit (α := α) (T := T) (f := f) hf.toBaseProfile

lemma m2IndependentDerivBound_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f) :
    0 ≤ m2IndependentDerivBound (α := α) (T := T) (f := f) hf :=
  independentScaledDerivBoundExplicit_nonneg (α := α) (T := T) (f := f) hf.toBaseProfile

/-- Mean-value bound between two initial phases for the independent scaled
path, with the explicit uniform constant. -/
lemma norm_scaledPath_independent_sub_le_explicit
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {b h lval q : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (hbh : b ≤ h)
    (hl : 0 < lval) (hq : q ∈ Set.Icc (0 : ℝ) h) (z z₀ : Phase) :
    ‖scaledPath b h (fun r z => independentPath Φ s r z) q z -
      scaledPath b h (fun r z => independentPath Φ s r z) q z₀‖ ≤
      m2IndependentDerivBound (α := α) (T := T) (f := f) hf * ‖z - z₀‖ := by
  let src := scaledPathDerivInput_independent_one (α := α) (T := T) (f := f)
    (Φ := Φ) hf hΦ hs (b := b) (h := h) (lval := lval) hh1
  have hdiff : ∀ w ∈ (Set.univ : Set Phase),
      DifferentiableAt ℝ
        (fun y : Phase => scaledPath b h (fun r z => independentPath Φ s r z) q y) w := by
    intro w _
    simpa using (src.contDiff q hq).differentiable (by simp) w
  have hder : ∀ w ∈ (Set.univ : Set Phase),
      ‖fderiv ℝ
        (fun y : Phase => scaledPath b h (fun r z => independentPath Φ s r z) q y) w‖ ≤
        m2IndependentDerivBound (α := α) (T := T) (f := f) hf := by
    intro w _
    simpa [m2IndependentDerivBound] using
      independentScaledDerivBoundExplicit_spec (α := α) (T := T) (f := f) (Φ := Φ)
        hf.toBaseProfile hΦ hs hT hb hhpos hh1 hbh q hq w
  have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun y : Phase => scaledPath b h (fun r z => independentPath Φ s r z) q y)
    (C := m2IndependentDerivBound (α := α) (T := T) (f := f) hf)
    (s := (Set.univ : Set Phase)) hdiff hder convex_univ
    (Set.mem_univ z₀) (Set.mem_univ z)
  simpa using hmain

/-- A continuous real function bounded by `c` on the open unit ball is
bounded by `c` on the closed unit ball (by density of the open ball). -/
lemma le_closedBall_of_ball
    {g : Phase → ℝ} {z₀ : Phase} {c : ℝ} (hcont : Continuous g)
    (hball : ∀ z ∈ Metric.ball z₀ 1, g z ≤ c) :
    ∀ z ∈ Metric.closedBall z₀ 1, g z ≤ c := by
  have hclosed : IsClosed {z : Phase | g z ≤ c} := isClosed_le hcont continuous_const
  have hcl : closure (Metric.ball z₀ (1 : ℝ)) ⊆ {z : Phase | g z ≤ c} :=
    hclosed.closure_subset_iff.mpr hball
  rw [closure_ball z₀ (by norm_num : (1 : ℝ) ≠ 0)] at hcl
  exact hcl

/-- Variant for the norm of a continuous `fderiv`: a bound on the open unit
ball extends to the closed unit ball. -/
lemma norm_fderiv_le_closedBall_of_ball
    {F : Phase → Phase} {z₀ : Phase} {D : ℝ}
    (hcont : Continuous (fun z : Phase => ‖fderiv ℝ F z‖))
    (hball : ∀ z ∈ Metric.ball z₀ 1, ‖fderiv ℝ F z‖ ≤ D) :
    ∀ z ∈ Metric.closedBall z₀ 1, ‖fderiv ℝ F z‖ ≤ D :=
  le_closedBall_of_ball (g := fun z : Phase => ‖fderiv ℝ F z‖) hcont hball

/-- On the unit scaled ball around a good configuration, every row entry
`H^b` is at most twice its centre value, assuming the strengthened
majorant threshold with the explicit uniform derivative bound. -/
lemma predictionHAt_le_two_of_mem_ball_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {start : Fin N} {z : Phase}
    (hz : z ∈ Metric.closedBall (scalePhase (signBPrime row N) (signH row N) (Z start)) 1)
    (hfac : signBPrime row N * m2IndependentDerivBound (α := α) (T := T) (f := f) hf *
      (predictionP row + 1) ≤ signB row N / 5)
    (k : Fin N) :
    predictionHAt row N (signB row N) flow.Φ s
        (unscalePhase (signBPrime row N) (signH row N) z) (Z k) ≤
      2 * predictionHAt row N (signB row N) flow.Φ s (Z start) (Z k) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := signB row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hbb : b ≤ h := (signBPrime_le_signB_le_signH row hrow hN).1.trans
    (signBPrime_le_signB_le_signH row hrow hN).2
  have hlpos : 0 < lval := signB_pos' row hN
  have hlh : lval ≤ h := (signBPrime_le_signB_le_signH row hrow hN).2
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let z₀ : Phase := scalePhase b h (Z start)
  let w₂ : Phase := scalePhase b h (Z k)
  let zun : Phase := unscalePhase b h z
  have hzun : scalePhase b h zun = z := scalePhase_unscalePhase hbpos.ne' hhpos.ne' z
  have hwun : unscalePhase b h w₂ = Z k := unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z k)
  have hz₀un : unscalePhase b h z₀ = Z start :=
    unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z start)
  have hdist : ‖z - z₀‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm, z₀] using hz
  have hind_dist : ∀ u ∈ Set.Icc (0 : ℝ) h,
      ‖scaledPath b h (fun r z => independentPath flow.Φ s r z) u z -
        scaledPath b h (fun r z => independentPath flow.Φ s r z) u z₀‖ ≤
        m2IndependentDerivBound (α := α) (T := T) (f := f) hf := by
    intro u hu
    have h1 := norm_scaledPath_independent_sub_le_explicit (α := α) (T := T) (f := f)
      (Φ := flow.Φ) hf flow.characteristic hs hT hbpos hhpos hhle hbb hlpos hu z z₀
    have hD0 := m2IndependentDerivBound_nonneg (α := α) (T := T) (f := f) hf
    calc ‖scaledPath b h (fun r z => independentPath flow.Φ s r z) u z -
          scaledPath b h (fun r z => independentPath flow.Φ s r z) u z₀‖
        ≤ m2IndependentDerivBound (α := α) (T := T) (f := f) hf * ‖z - z₀‖ := h1
      _ ≤ m2IndependentDerivBound (α := α) (T := T) (f := f) hf * 1 :=
          mul_le_mul_of_nonneg_left hdist hD0
      _ = m2IndependentDerivBound (α := α) (T := T) (f := f) hf := by ring
  let F : ℝ → ℝ := fun u => predictionMAt row N lval flow.Φ s u zun (Z k)
  let G : ℝ → ℝ := fun u => 2 * predictionMAt row N lval flow.Φ s u (Z start) (Z k)
  have hFG : ∀ u ∈ Set.Icc (0 : ℝ) h, F u ≤ G u := by
    intro u hu
    have hp : predictionMAt row N lval flow.Φ s u zun (Z k) =
        predictionMScaled row N lval b h
          (scaledRelativePath b h
            (fun r z => independentPath flow.Φ s r z)
            (fun r z => independentPath flow.Φ s r z) u (z, w₂)) := by
      have h := predictionMAt_eq_scaled_ind row N lval flow.Φ s u b h hbpos.ne' hhpos.ne'
        (z, w₂)
      simpa [zun, hwun] using h
    have hq : predictionMAt row N lval flow.Φ s u (Z start) (Z k) =
        predictionMScaled row N lval b h
          (scaledRelativePath b h
            (fun r z => independentPath flow.Φ s r z)
            (fun r z => independentPath flow.Φ s r z) u (z₀, w₂)) := by
      have h := predictionMAt_eq_scaled_ind row N lval flow.Φ s u b h hbpos.ne' hhpos.ne'
        (z₀, w₂)
      simpa [hz₀un, hwun] using h
    have hclosep : ‖scaledRelativePath b h
          (fun r z => independentPath flow.Φ s r z)
          (fun r z => independentPath flow.Φ s r z) u (z, w₂) -
        scaledRelativePath b h
          (fun r z => independentPath flow.Φ s r z)
          (fun r z => independentPath flow.Φ s r z) u (z₀, w₂)‖ ≤
        m2IndependentDerivBound (α := α) (T := T) (f := f) hf := by
      have hEq : scaledRelativePath b h
          (fun r z => independentPath flow.Φ s r z)
          (fun r z => independentPath flow.Φ s r z) u (z, w₂) -
        scaledRelativePath b h
          (fun r z => independentPath flow.Φ s r z)
          (fun r z => independentPath flow.Φ s r z) u (z₀, w₂) =
        scaledPath b h (fun r z => independentPath flow.Φ s r z) u z -
          scaledPath b h (fun r z => independentPath flow.Φ s r z) u z₀ := by
        simp [scaledRelativePath]
      rw [hEq]
      exact hind_dist u hu
    have hle := predictionMScaled_le_two_of_close row hd hrow hN hlpos hlh
      hclosep (by simpa [b, lval] using hfac)
    dsimp only [F, G]
    rw [hp, hq]
    exact hle
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) h) :=
    continuousOn_predictionMAt_all flow.characteristic hs hT hhle row N lval hN hlpos
      zun (Z k)
  have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) h) :=
    (continuousOn_predictionMAt_all flow.characteristic hs hT hhle row N lval hN hlpos
      (Z start) (Z k)).const_mul 2
  have hFint : IntervalIntegrable F volume (0 : ℝ) h := by
    have h' : ContinuousOn F (Set.uIcc (0 : ℝ) h) := by
      rw [Set.uIcc_of_le hhpos.le]; exact hFcont
    exact h'.intervalIntegrable
  have hGint : IntervalIntegrable G volume (0 : ℝ) h := by
    have h' : ContinuousOn G (Set.uIcc (0 : ℝ) h) := by
      rw [Set.uIcc_of_le hhpos.le]; exact hGcont
    exact h'.intervalIntegrable
  have hInt : ∫ u in (0 : ℝ)..h, F u ≤ ∫ u in (0 : ℝ)..h, G u :=
    intervalIntegral.integral_mono_on hhpos.le hFint hGint
      (fun u hu => hFG u hu)
  have hG_integral : ∫ u in (0 : ℝ)..h, G u =
      2 * ∫ u in (0 : ℝ)..h, predictionMAt row N lval flow.Φ s u (Z start) (Z k) := by
    simp only [G, intervalIntegral.integral_const_mul]
  have hHAt : predictionHAt row N lval flow.Φ s zun (Z k) =
      (h / (N : ℝ)) * ∫ u in (0 : ℝ)..h, F u := rfl
  have hHAt0 : predictionHAt row N lval flow.Φ s (Z start) (Z k) =
      (h / (N : ℝ)) *
        ∫ u in (0 : ℝ)..h, predictionMAt row N lval flow.Φ s u (Z start) (Z k) := rfl
  rw [hHAt, hHAt0]
  have hcoef : 0 ≤ h / (N : ℝ) := by positivity
  calc (h / (N : ℝ)) * ∫ u in (0 : ℝ)..h, F u
      ≤ (h / (N : ℝ)) * ∫ u in (0 : ℝ)..h, G u := by
        exact mul_le_mul_of_nonneg_left hInt hcoef
    _ = (h / (N : ℝ)) *
          (2 * ∫ u in (0 : ℝ)..h, predictionMAt row N lval flow.Φ s u (Z start) (Z k)) := by
        rw [hG_integral]
    _ = 2 * ((h / (N : ℝ)) *
          ∫ u in (0 : ℝ)..h, predictionMAt row N lval flow.Φ s u (Z start) (Z k)) := by ring

end RieszChaos.ProofsB.M2RadiusOne
