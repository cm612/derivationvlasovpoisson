module

public import RieszChaos.ProofsB.S4.S4Statements
public import RieszChaos.ProofsB.S3.GoodAux
public import RieszChaos.ProofsB.S4.S4Majorant
public import RieszChaos.ProofsB.S4.S4GoodLinks
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# S5 core estimates

Foundational estimates for job S5 of `harness/PLAN-MICRO.md`
(TeX 1377–1455): scaled force differences, the integral form of the
independent Vlasov characteristic, difference lemmas for integrated
updates, and the finite-sum contraction estimate.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-! ## A majorant comparison at arbitrary scaled distance -/

/-- Explicit first-derivative bound of `B_l` with the constant `p = 1/(1-d)`
of `eq:curl`.  This is the proof of `predictionRadius_fderiv_le` with the
existential constant fixed. -/
lemma predictionRadius_fderiv_le_predictionP (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W v : Pos) :
    ‖fderiv ℝ (predictionRadius row N lval) W v‖ ≤
      predictionP row * predictionRadius row N lval W *
        (predictionRho row N lval W)⁻¹ * ‖v‖ := by
  have hp_pos : 0 < predictionP row := predictionP_pos_s1 hd
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθ
  have hinner : |⟪predictionGradRadius row N lval W, v⟫_ℝ| ≤
      ‖predictionGradRadius row N lval W‖ * ‖v‖ :=
    abs_real_inner_le_norm _ _
  have hgrad := predictionGradRadius_norm_le row hd hN hl hlh W
  rw [predictionRadius_fderiv_eq_inner row hN hl W v, Real.norm_eq_abs]
  calc |⟪predictionGradRadius row N lval W, v⟫_ℝ|
      ≤ ‖predictionGradRadius row N lval W‖ * ‖v‖ := hinner
    _ ≤ (predictionP row * predictionRadius row N lval W /
          predictionRho row N lval W) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right hgrad (norm_nonneg v)
    _ = predictionP row * predictionRadius row N lval W *
          (predictionRho row N lval W)⁻¹ * ‖v‖ := by
        rw [div_eq_mul_inv]

/-- The Lipschitz bound for `B_l = predictionRadius` with the explicit
constant `p = predictionP row` (uniform in `N` and `l`). -/
lemma predictionRadius_lipschitz_predictionP (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W W0 : Pos) :
    ‖predictionRadius row N lval W - predictionRadius row N lval W0‖ ≤
      predictionP row * signH row N * ‖W - W0‖ := by
  have hpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (predictionRadius row N lval) :=
    contDiff_predictionRadius row N lval (predictionTheta_pos row hN hl)
  have hdiff : ∀ x : Pos, DifferentiableAt ℝ (predictionRadius row N lval) x :=
    fun x => hcd.differentiable (by simp) x
  have hbound : ∀ x : Pos,
      ‖fderiv ℝ (predictionRadius row N lval) x‖ ≤ predictionP row * signH row N := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hpos.le hhpos.le) ?_
    intro v
    have h1 := predictionRadius_fderiv_le_predictionP row hd hN hl hlh x v
    have hρpos : 0 < predictionRho row N lval x :=
      predictionRho_pos row N lval x (predictionTheta_pos row hN hl)
    have hratio := predictionRadius_div_predictionRho_le (row := row) hd hN hl hlh x
    have h2 : predictionRadius row N lval x * (predictionRho row N lval x)⁻¹ ≤
        signH row N := by
      simpa [div_eq_mul_inv] using hratio
    calc ‖(fderiv ℝ (predictionRadius row N lval) x) v‖
        ≤ predictionP row * predictionRadius row N lval x *
            (predictionRho row N lval x)⁻¹ * ‖v‖ := h1
      _ = predictionP row * (predictionRadius row N lval x *
            (predictionRho row N lval x)⁻¹) * ‖v‖ := by ring
      _ ≤ predictionP row * signH row N * ‖v‖ := by gcongr
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := predictionRadius row N lval) (C := predictionP row * signH row N)
    (s := Set.univ) (fun x _ => hdiff x) (fun x _ => hbound x)
    convex_univ (mem_univ W0) (mem_univ W)
  simpa using h

/-- Majorant persistence at arbitrary scaled distance `ε`: if `p, q` are
scaled phases with `‖p - q‖ ≤ ε` and `b' ε (p+1) ≤ l/2`, then
`M^l(p) ≤ 9 M^l(q)`.  This refines `majorantComparable_of_close`, whose
threshold is the special case `l = b'`; for `l = b` the allowed scaled
distance grows like `b/b' = N^{b'-b}`. -/
lemma predictionMScaled_le_of_close
    (row : ScalesRow) (hd : (row.d : ℝ) < 1) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {p q : Phase} {ε : ℝ}
    (hclose : ‖p - q‖ ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 2) :
    predictionMScaled row N lval (signBPrime row N) (signH row N) p ≤
      9 * predictionMScaled row N lval (signBPrime row N) (signH row N) q := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hp_pos : 0 < predictionP row := predictionP_pos_s1 hd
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
    have hEq : Yp - Yq = b • (p.1 - q.1) := by
      simp [Yp, Yq, smul_sub]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hbpos]
    exact mul_le_mul_of_nonneg_left (hfst.trans hclose) hbpos.le
  have hWdiff : ‖Wp - Wq‖ ≤ (b / h) * ε := by
    have hEq : Wp - Wq = (b / h : ℝ) • (p.2 - q.2) := by
      simp [Wp, Wq, smul_sub]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbpos hhpos)]
    exact mul_le_mul_of_nonneg_left (hsnd.trans hclose) (div_nonneg hbpos.le hhpos.le)
  have hBdiff : ‖predictionRadius row N lval Wp - predictionRadius row N lval Wq‖ ≤
      predictionP row * b * ε := by
    have h1 := predictionRadius_lipschitz_predictionP row hd hN hl hlh Wp Wq
    calc ‖predictionRadius row N lval Wp - predictionRadius row N lval Wq‖
        ≤ predictionP row * h * ‖Wp - Wq‖ := h1
      _ ≤ predictionP row * h * ((b / h) * ε) := by
          gcongr
      _ = predictionP row * b * ε := by
          field_simp [hhpos.ne']
  have hnormdiff : |‖Yp‖ - ‖Yq‖| ≤ ‖Yp - Yq‖ := abs_norm_sub_norm_le Yp Yq
  have hbase_diff : |(predictionRadius row N lval Wp + ‖Yp‖) -
      (predictionRadius row N lval Wq + ‖Yq‖)| ≤ b * ε * (predictionP row + 1) := by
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
      (predictionRadius row N lval Wq + ‖Yq‖)| ≤ lval / 2 := by
    refine hbase_diff.trans ?_
    simpa [b] using hε
  have hBq_ge : lval ≤ predictionRadius row N lval Wq :=
    predictionRadius_ge_lval row hd hN hl hlh Wq
  have hbaseQ_pos : 0 < predictionRadius row N lval Wq + ‖Yq‖ :=
    add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hl Wq) (norm_nonneg Yq)
  have hbaseP_pos : 0 < predictionRadius row N lval Wp + ‖Yp‖ :=
    add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hl Wp) (norm_nonneg Yp)
  have hbaseP_ge : (predictionRadius row N lval Wq + ‖Yq‖) / 2 ≤
      predictionRadius row N lval Wp + ‖Yp‖ := by
    have h1 := (abs_le.mp hbase_diff_le).1
    have h2 : (predictionRadius row N lval Wq + ‖Yq‖) / 2 ≤
        (predictionRadius row N lval Wq + ‖Yq‖) - lval / 2 := by
      nlinarith [hBq_ge, norm_nonneg Yq]
    have h3 : (predictionRadius row N lval Wq + ‖Yq‖) - lval / 2 ≤
        predictionRadius row N lval Wp + ‖Yp‖ := by nlinarith [h1]
    exact h2.trans h3
  have hpow : (predictionRadius row N lval Wp + ‖Yp‖) ^ (-3 + (row.d : ℝ)) ≤
      8 * (predictionRadius row N lval Wq + ‖Yq‖) ^ (-3 + (row.d : ℝ)) := by
    have hexp : (-3 + (row.d : ℝ)) ≤ 0 := by linarith
    have hneg_le : -(-3 + (row.d : ℝ)) ≤ 3 := by linarith
    have hstep1 := Real.rpow_le_rpow_of_nonpos
      (half_pos hbaseQ_pos) hbaseP_ge hexp
    have hdiv : ((predictionRadius row N lval Wq + ‖Yq‖) / 2) ^ (-3 + (row.d : ℝ)) =
        (predictionRadius row N lval Wq + ‖Yq‖) ^ (-3 + (row.d : ℝ)) *
          (2 : ℝ) ^ (-(-3 + (row.d : ℝ))) := by
      rw [Real.div_rpow hbaseQ_pos.le (by norm_num : (0:ℝ) ≤ 2)]
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    have h2pow : (2 : ℝ) ^ (-(-3 + (row.d : ℝ))) ≤ 8 := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hneg_le
      norm_num at hh ⊢
      exact hh
    have hbaseQ_nn : 0 ≤ (predictionRadius row N lval Wq + ‖Yq‖) ^ (-3 + (row.d : ℝ)) :=
      Real.rpow_nonneg hbaseQ_pos.le _
    calc (predictionRadius row N lval Wp + ‖Yp‖) ^ (-3 + (row.d : ℝ))
        ≤ ((predictionRadius row N lval Wq + ‖Yq‖) / 2) ^ (-3 + (row.d : ℝ)) := hstep1
      _ = (predictionRadius row N lval Wq + ‖Yq‖) ^ (-3 + (row.d : ℝ)) *
            (2 : ℝ) ^ (-(-3 + (row.d : ℝ))) := hdiv
      _ ≤ (predictionRadius row N lval Wq + ‖Yq‖) ^ (-3 + (row.d : ℝ)) * 8 :=
          mul_le_mul_of_nonneg_left h2pow hbaseQ_nn
      _ = 8 * (predictionRadius row N lval Wq + ‖Yq‖) ^ (-3 + (row.d : ℝ)) := by ring
  have hMI : 1 ≤ predictionM row N lval Yq Wq := predictionM_ge_one row hN hl Yq Wq
  have hMp : predictionM row N lval Yp Wp =
      1 + (predictionRadius row N lval Wp + ‖Yp‖) ^ (-3 + (row.d : ℝ)) := rfl
  have hMq : predictionM row N lval Yq Wq =
      1 + (predictionRadius row N lval Wq + ‖Yq‖) ^ (-3 + (row.d : ℝ)) := rfl
  have hfinal : predictionM row N lval Yp Wp ≤ 9 * predictionM row N lval Yq Wq := by
    rw [hMp, hMq]
    linarith
  simpa [predictionMScaled, b, h, Yp, Wp, Yq, Wq] using hfinal

/-! ## Pointwise difference of the scaled force along a segment -/

/-- If two scaled relative paths stay within `ε` on `[0,h]` and the majorant
threshold holds, then the scaled regularised force differs pointwise by at
most `9 C_1 h M^l ε`.  This is the `j = 1` content of `eq:links` in the
form needed for the nonlinear one-step estimate. -/
lemma scaledPredictionQ_diff_bound
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    {s : ℝ} {γ₁ γ₂ : ℝ → Phase → Phase} {w₀ : Phase × Phase} {ε : ℝ}
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 2)
    (hclose : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀ -
        scaledRelativePath (signBPrime row N) (signH row N)
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) r w₀‖ ≤ ε) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
            (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀) -
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
            (scaledRelativePath (signBPrime row N) (signH row N)
              (fun r z => independentPath Φ s r z)
              (fun r z => independentPath Φ s r z) r w₀)‖ ≤
      9 * (hQ.C 1) * signH row N *
        predictionMAt row N lval Φ s r
          (unscalePhase (signBPrime row N) (signH row N) w₀.1)
          (unscalePhase (signBPrime row N) (signH row N) w₀.2) * ε := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hlpos : 0 < lval := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  let F : Phase → Pos := fun q => scaledPredictionQ α χ row N lval b h q
  have hQcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) :=
    contDiff_predictionQ' hχ row hN hlpos
  have hlin : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Phase => (b • q.1, (b / h : ℝ) • q.2)) := by fun_prop
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F := by
    unfold F scaledPredictionQ
    exact (hQcd.comp hlin).const_smul (h / b)
  have hFdiff : ∀ q : Phase, DifferentiableAt ℝ F q :=
    fun q => hFcd.differentiable (by simp) q
  have hQ1 : hQ.C 1 * (b / lval) ^ (0 : ℕ) * h = hQ.C 1 * h := by
    rw [pow_zero, mul_one]
  intro r hr
  let ind : ℝ → Phase → Phase := fun r z => independentPath Φ s r z
  let p₀ : Phase := scaledRelativePath b h ind ind r w₀
  let p₁ : Phase := scaledRelativePath b h γ₁ γ₂ r w₀
  have hMp0 : predictionMScaled row N lval b h p₀ =
      predictionMAt row N lval Φ s r
        (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) :=
    (predictionMAt_eq_scaled_ind row N lval Φ s r b h hbpos.ne' hhpos.ne' w₀).symm
  have hMp0_nonneg : 0 ≤ predictionMAt row N lval Φ s r
      (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
    rw [← hMp0]
    unfold predictionMScaled predictionM
    have hbase : 0 < predictionRadius row N lval ((b / h : ℝ) • p₀.2) + ‖b • p₀.1‖ :=
      add_pos_of_pos_of_nonneg
        (predictionRadius_pos row hN hlpos _) (norm_nonneg _)
    have hpow := Real.rpow_nonneg hbase.le (-3 + (row.d : ℝ))
    linarith
  have hseg : segment ℝ p₀ p₁ = (fun θ : ℝ => (1 - θ) • p₀ + θ • p₁) '' Set.Icc (0 : ℝ) 1 :=
    segment_eq_image ℝ p₀ p₁
  have hbound : ∀ x ∈ segment ℝ p₀ p₁, ‖fderiv ℝ F x‖ ≤
      9 * (hQ.C 1) * h *
        predictionMAt row N lval Φ s r
          (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by
    intro x hx
    rw [hseg] at hx
    rcases hx with ⟨θ, hθ, rfl⟩
    have hθ0 : 0 ≤ θ := hθ.1
    have hθ1 : θ ≤ 1 := hθ.2
    have hdiff : ‖((1 - θ) • p₀ + θ • p₁) - p₀‖ ≤ ε := by
      have hEq : ((1 - θ) • p₀ + θ • p₁) - p₀ = θ • (p₁ - p₀) := by
        rw [sub_smul, one_smul]
        simp only [smul_sub, smul_add, neg_smul, smul_smul]
        abel
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
      calc θ * ‖p₁ - p₀‖ ≤ 1 * ‖p₁ - p₀‖ := by gcongr
        _ = ‖p₁ - p₀‖ := one_mul _
        _ ≤ ε := hclose r hr
    have hMx : predictionMScaled row N lval b h ((1 - θ) • p₀ + θ • p₁) ≤
        9 * predictionMScaled row N lval b h p₀ :=
      predictionMScaled_le_of_close row hd hrow hN hlpos hlh hdiff hε
    have hiter := hQ.deriv 1 le_rfl le_rfl ((1 - θ) • p₀ + θ • p₁)
    rw [norm_iteratedFDeriv_one] at hiter
    have hCnonneg : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
    calc ‖fderiv ℝ F ((1 - θ) • p₀ + θ • p₁)‖
        ≤ hQ.C 1 * (b / lval) ^ (0 : ℕ) * h *
            predictionMScaled row N lval b h ((1 - θ) • p₀ + θ • p₁) := hiter
      _ = hQ.C 1 * h *
            predictionMScaled row N lval b h ((1 - θ) • p₀ + θ • p₁) := by rw [hQ1]
      _ ≤ hQ.C 1 * h * (9 * predictionMScaled row N lval b h p₀) := by
          gcongr
      _ = 9 * (hQ.C 1) * h * predictionMScaled row N lval b h p₀ := by ring
      _ = 9 * (hQ.C 1) * h * predictionMAt row N lval Φ s r
            (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) := by rw [hMp0]
  have hCnonneg : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
  have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := F)
    (C := 9 * (hQ.C 1) * h *
      predictionMAt row N lval Φ s r
        (unscalePhase b h w₀.1) (unscalePhase b h w₀.2))
    (s := segment ℝ p₀ p₁)
    (fun x hx => hFdiff x)
    (fun x hx => hbound x hx)
    (convex_segment p₀ p₁)
    (left_mem_segment ℝ p₀ p₁) (right_mem_segment ℝ p₀ p₁)
  have hdiff := hclose r hr
  calc ‖F p₁ - F p₀‖
      ≤ (9 * (hQ.C 1) * h *
          predictionMAt row N lval Φ s r
            (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)) * ‖p₁ - p₀‖ := hmain
    _ ≤ (9 * (hQ.C 1) * h *
          predictionMAt row N lval Φ s r
            (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)) * ε := by
        gcongr
    _ = 9 * (hQ.C 1) * h * predictionMAt row N lval Φ s r
          (unscalePhase b h w₀.1) (unscalePhase b h w₀.2) * ε := by ring


end RieszChaos
