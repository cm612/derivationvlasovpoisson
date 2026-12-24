module
public import RepulsiveChaos.Blocks.Mixed.Defs

/-! Kernel of the mixed-impulse split: scale facts (MS0), the cut-off kernel `G` (MS2-MS4),
pure pair estimates (MS10-MS13). -/

@[expose] public section
namespace RepulsiveChaos.MixedSplit
open MeasureTheory Set
open Classical

/-- (MS0) `ScalesOK δ N`. -/
theorem scalesOK (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (N : ℕ) (hN : 2 ≤ N) : ScalesOK δ N := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hL1 : 1 < logScale N := by
    unfold logScale
    exact (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < 2*N)).2 (by linarith [Real.exp_one_lt_d9])
  have hLle : logScale N ≤ 2*N := by
    unfold logScale
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2*N)
    linarith
  have hsp : spacingD N = (N:ℝ)^(-1/3:ℝ) := rfl
  have hsp0 : 0 ≤ (N:ℝ)^(-1/3:ℝ) := Real.rpow_nonneg hN0.le _
  have hsp1 : (N:ℝ)^(-1/3:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hinv := coreRadius_inv_bounds δ hδ.le hδ' N (by omega)
  have hε : 0 < coreRadius δ N := Real.rpow_pos_of_pos hN0 _
  have hεg : coreRadius δ N ≤ groupRadius N := by
    unfold groupRadius
    rw [hsp]
    have e : coreRadius δ N = (N:ℝ)^(-1/3+δ:ℝ) * (N:ℝ)^(-1/3:ℝ) := by
      unfold coreRadius
      rw [← Real.rpow_add hN0]; congr 1; ring
    have h1 : (N:ℝ)^(-1/3+δ:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hsp0
  have hgR : 2 * groupRadius N ≤ 4 * N := by
    unfold groupRadius
    rw [hsp]
    have : logScale N * (N:ℝ)^(-1/3:ℝ) ≤ logScale N := by
      have := mul_le_mul_of_nonneg_left hsp1 (by linarith : (0:ℝ) ≤ logScale N)
      linarith
    linarith
  have hW0 : 0 < bumpW δ N := Real.rpow_pos_of_pos hN0 _
  have hW1 : bumpW δ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  refine ⟨hε, hεg, hinv.1, ?_, ?_, hW0, hW1, hL1⟩
  · linarith [hinv.2]
  · linarith

/-- (MS1) `Φ_ij = ⟨G x, J v⟩`. -/
theorem mixedTerm_eq_inner {N : ℕ} (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i j : Fin N) :
    mixedTerm χ b es u i j = inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
      (velocityJ (bumpW b.δ N) (relVel b u i j)) := by
  simp only [mixedTerm, cutG, relX, relVel, real_inner_smul_left]

/-! ## The cut-off kernel `G` -/

lemma cutG_apply (χ : ℝ → ℝ) (ε g : ℝ) (x : Pos) :
    cutG χ ε g x = χ (‖x‖/g) • radialLog ε x := rfl

/-- (MS2) `G` is `C¹` (`0 < ε`, `0 < g`). -/
theorem cutG_contDiff (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g : ℝ) (hε : 0 < ε) (hg : 0 < g) :
    ContDiff ℝ 1 (cutG χ ε g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < g
  · have hev : cutG χ ε g =ᶠ[nhds x] radialLog ε := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      rw [cutG_apply, hχ.inner _ (by rw [div_le_one hg]; exact le_of_lt hy), one_smul]
    exact (radialLog_contDiff ε hε).contDiffAt.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      rintro rfl
      apply hx
      simpa using hg
    have hχx : ContDiffAt ℝ 1 χ (‖x‖/g) := hχ.smooth.contDiffAt.of_le (by exact_mod_cast le_top)
    have hn : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖/g) x := (contDiffAt_norm ℝ hx0).div_const g
    have hc : ContDiffAt ℝ 1 (fun y : Pos => χ (‖y‖/g)) x := hχx.comp x hn
    have hr : ContDiffAt ℝ 1 (radialLog ε) x := (rlog_contDiffAt_ne ε hε x hx0).of_le (by norm_num)
    exact hc.smul hr

/-- A derivative vanishing at a point where a smooth function is constant on a half line. -/
lemma deriv_eq_zero_of_const_Iic (f : ℝ → ℝ) (hf : Differentiable ℝ f) (r0 : ℝ)
    (hc : ∀ r ≤ r0, f r = f r0) : deriv f r0 = 0 := by
  have h1 : HasDerivWithinAt f (deriv f r0) (Iic r0) r0 := (hf r0).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Iic r0) r0 :=
    (hasDerivWithinAt_const r0 (Iic r0) (f r0)).congr (fun r hr => hc r hr) rfl
  exact (uniqueDiffWithinAt_Iic r0).eq_deriv _ h1 h2

lemma deriv_eq_zero_of_const_Ici (f : ℝ → ℝ) (hf : Differentiable ℝ f) (r0 : ℝ)
    (hc : ∀ r ≥ r0, f r = f r0) : deriv f r0 = 0 := by
  have h1 : HasDerivWithinAt f (deriv f r0) (Ici r0) r0 := (hf r0).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Ici r0) r0 :=
    (hasDerivWithinAt_const r0 (Ici r0) (f r0)).congr (fun r hr => hc r hr) rfl
  exact (uniqueDiffWithinAt_Ici r0).eq_deriv _ h1 h2

lemma cutoff_hasDerivAt_zero (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {r0 : ℝ}
    (hd : deriv χ r0 = 0) : HasDerivAt χ 0 r0 := by
  rw [← hd]; exact (hχ.smooth.differentiable (by simp)).differentiableAt.hasDerivAt

/-- Chain rule at `x ≠ 0` when the cut-off has zero derivative at `‖x‖/g`. -/
lemma cutG_hasFDerivAt_of_deriv_zero (χ : ℝ → ℝ) (ε g : ℝ) (hε : 0 < ε) (x : Pos) (hx : x ≠ 0)
    (hχd : HasDerivAt χ 0 (‖x‖/g)) :
    HasFDerivAt (cutG χ ε g) (χ (‖x‖/g) • fderiv ℝ (radialLog ε) x) x := by
  have h1 : HasDerivAt (fun r : ℝ => r/g) (1/g) ‖x‖ := (hasDerivAt_id' ‖x‖).div_const g
  have hd : HasDerivAt (fun r : ℝ => χ (r/g)) 0 ‖x‖ := by
    have h2 := hχd.comp ‖x‖ h1
    rw [zero_mul] at h2
    exact h2
  have hc := hd.comp_hasFDerivAt x (norm_hasFDerivAt_ne x hx)
  have hr : HasFDerivAt (radialLog ε) (fderiv ℝ (radialLog ε) x) x :=
    ((rlog_contDiffAt_ne ε hε x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hs := hc.smul hr
  rw [zero_smul, ContinuousLinearMap.zero_smulRight, add_zero] at hs
  have e : cutG χ ε g = fun y : Pos => χ (‖y‖/g) • radialLog ε y := rfl
  rw [e]
  exact hs

/-- (MS3) Plateaux of the derivative: `DG = D radialLog` for `‖x‖ ≤ g` and `DG = 0`, `G = 0` for `‖x‖ ≥ 2g`. -/
theorem cutG_fderiv_plateaux (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g : ℝ) (hε : 0 < ε) (hg : 0 < g) :
    (∀ x : Pos, ‖x‖ ≤ g → fderiv ℝ (cutG χ ε g) x = fderiv ℝ (radialLog ε) x) ∧
    (∀ x : Pos, 2 * g ≤ ‖x‖ → fderiv ℝ (cutG χ ε g) x = 0 ∧ cutG χ ε g x = 0) := by
  constructor
  · intro x hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · have hev : cutG χ ε g =ᶠ[nhds x] radialLog ε := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
        rw [cutG_apply, hχ.inner _ (by rw [div_le_one hg]; exact le_of_lt hy), one_smul]
      exact hev.fderiv_eq
    · have hx0 : x ≠ 0 := by
        rintro rfl
        simp at heq
        linarith
      have hd : deriv χ (‖x‖/g) = 0 := by
        rw [heq, div_self hg.ne']
        exact deriv_eq_zero_of_const_Iic χ (hχ.smooth.differentiable (by simp)) 1
          (fun r hr => by rw [hχ.inner r hr, hχ.inner 1 le_rfl])
      have hH := cutG_hasFDerivAt_of_deriv_zero χ ε g hε x hx0 (cutoff_hasDerivAt_zero χ hχ hd)
      have hχ1 : χ (‖x‖/g) = 1 := by
        rw [heq, div_self hg.ne']
        exact hχ.inner 1 le_rfl
      rw [hH.fderiv, hχ1, one_smul]
  · intro x hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · have hev : cutG χ ε g =ᶠ[nhds x] fun _ => (0:Pos) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
        rw [cutG_apply, hχ.outer _ (by rw [ge_iff_le, le_div_iff₀ hg]; linarith), zero_smul]
      have hval : χ (‖x‖/g) = 0 := hχ.outer _ (by rw [ge_iff_le, le_div_iff₀ hg]; linarith)
      refine ⟨?_, ?_⟩
      · rw [hev.fderiv_eq]; simp
      · rw [cutG_apply, hval, zero_smul]
    · have hval : χ (‖x‖/g) = 0 := by
        rw [← heq, mul_div_assoc, div_self hg.ne', mul_one]
        exact hχ.outer 2 le_rfl
      have hd : deriv χ (‖x‖/g) = 0 := by
        apply deriv_eq_zero_of_const_Ici χ (hχ.smooth.differentiable (by simp)) _ (fun r hr => ?_)
        rw [← heq, mul_div_assoc, div_self hg.ne', mul_one] at hr ⊢
        rw [hχ.outer r hr, hχ.outer 2 le_rfl]
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at heq
        linarith
      have hH := cutG_hasFDerivAt_of_deriv_zero χ ε g hε x hx0 (cutoff_hasDerivAt_zero χ hχ hd)
      refine ⟨?_, ?_⟩
      · rw [hH.fderiv, hval]
        exact zero_smul ℝ (fderiv ℝ (radialLog ε) x)
      · rw [cutG_apply, hval, zero_smul]


lemma rlog_norm_eq (ε : ℝ) (hε : 0 < ε) (z : Pos) :
    ‖radialLog ε z‖ = Real.log (1 + ‖z‖/ε) := by
  have h0 : 0 ≤ rlogCoef ε ‖z‖ :=
    le_trans (one_div_nonneg.2 (by linarith [norm_nonneg z])) (rlogCoef_bounds ε hε ‖z‖ (norm_nonneg z)).1
  rw [rlog_eq_coef, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0, rlogCoef_mul]

lemma log_le_four (ε g N L : ℝ) (hε : 0 < ε) (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N)
    (hN : 2 ≤ N) (hL : L = Real.log (2*N)) (r : ℝ) (hr : 0 ≤ r) (hr2 : r ≤ 2*g) :
    Real.log (1 + r/ε) ≤ 4*L := by
  have hN0 : (0:ℝ) < 2*N := by linarith
  have hg : 0 < g := by linarith
  have hLpos : 0 ≤ L := by linarith
  have hL2 : L ≤ 2*N := by
    rw [hL]
    have := Real.log_le_sub_one_of_pos hN0
    linarith
  have a1 : r/ε ≤ 2*g*ε⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hr2 (inv_nonneg.2 hε.le) |>.trans' (le_of_eq (by ring))
  have a3 : 2*g*ε⁻¹ ≤ 2*L*(4*N) := by
    have e1 : 2*g*ε⁻¹ ≤ 2*L*ε⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hε.le)
    have e2 : 2*L*ε⁻¹ ≤ 2*L*(4*N) := mul_le_mul_of_nonneg_left hεinv (by linarith)
    linarith
  have hN2 : 4 ≤ N^2 := by nlinarith
  have h1 : 1 + r/ε ≤ (2*N)^4 := by
    have b1 : 2*L*(4*N) ≤ 16*N^2 := by nlinarith
    have b2 : (2*N)^4 = 16*(N^2)^2 := by ring
    have b3 : 16*N^2 + 1 ≤ 16*(N^2)^2 := by nlinarith
    linarith
  have hpos : 0 < 1 + r/ε := by have := div_nonneg hr hε.le; linarith
  calc Real.log (1 + r/ε) ≤ Real.log ((2*N)^4) := Real.log_le_log hpos h1
    _ = 4*L := by rw [Real.log_pow, hL]; push_cast; ring

lemma rlog_norm_le_four (ε g N L : ℝ) (hε : 0 < ε) (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N)
    (hN : 2 ≤ N) (hL : L = Real.log (2*N)) (z : Pos) (hz : ‖z‖ ≤ 2*g) :
    ‖radialLog ε z‖ ≤ 4*L := by
  rw [rlog_norm_eq ε hε z]
  exact log_le_four ε g N L hε hεg hgL hεinv hN hL ‖z‖ (norm_nonneg z) hz

/-- Coefficient bound: `rlogCoef ε r * (ε + r) ≤ 8 L` for `0 ≤ r ≤ 2g`. -/
lemma rlogCoef_mul_le (ε g N L : ℝ) (hε : 0 < ε) (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N)
    (hN : 2 ≤ N) (hL : L = Real.log (2*N)) (r : ℝ) (hr : 0 ≤ r) (hr2 : r ≤ 2*g) :
    rlogCoef ε r * (ε + r) ≤ 8*L := by
  have hL1 : 1 ≤ L := by
    rw [hL]
    have h4 : Real.exp 1 ≤ 2*N := by nlinarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4
    rw [Real.log_exp] at this
    exact this
  rcases eq_or_lt_of_le hr with h0 | hpos
  · subst h0
    have hc : rlogCoef ε 0 = ε⁻¹ := by simp [rlogCoef]
    rw [hc]
    have : ε⁻¹ * (ε + 0) = 1 := by field_simp; ring
    rw [this]
    linarith
  · have hr' : rlogCoef ε r = Real.log (1 + r/ε) / r := by
      unfold rlogCoef
      rw [ite_eq_right_iff.2 (fun h => absurd h hpos.ne')]
    have hlog4 := log_le_four ε g N L hε hεg hgL hεinv hN hL r hr hr2
    have hlog0 : 0 ≤ Real.log (1 + r/ε) := Real.log_nonneg (by linarith [div_nonneg hr hε.le])
    rw [hr', div_mul_eq_mul_div, div_le_iff₀ hpos]
    rcases le_total r ε with hre | hre
    · -- r ≤ ε: log(1+r/ε) ≤ r/ε
      have hl : Real.log (1 + r/ε) ≤ r/ε := by
        have := Real.log_le_sub_one_of_pos (by linarith [div_nonneg hr hε.le] : (0:ℝ) < 1 + r/ε)
        linarith
      have h2 : Real.log (1 + r/ε) * (ε + r) ≤ (r/ε) * (ε + r) :=
        mul_le_mul_of_nonneg_right hl (by linarith)
      have h3 : (r/ε) * (ε + r) ≤ 2 * r := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hε]
        nlinarith
      nlinarith
    · have h2 : Real.log (1 + r/ε) * (ε + r) ≤ (4*L) * (2*r) := by
        apply mul_le_mul hlog4 (by linarith) (by linarith) (by linarith)
      nlinarith


/-! ### Bounds for `G` (MS4), part 1: radial pieces -/

lemma one_le_L_aux (N L : ℝ) (hN : 2 ≤ N) (hL : L = Real.log (2*N)) : 1 ≤ L := by
  rw [hL]
  have h4 : Real.exp 1 ≤ 2*N := by nlinarith [Real.exp_one_lt_d9]
  have := Real.log_le_log (Real.exp_pos 1) h4
  rw [Real.log_exp] at this
  exact this

lemma abs_aux (p c a t : ℝ) (ha : 0 < a) (hpc : p ≤ c) :
    |((p - c)/a) * a⁻¹ * t| * a = (c - p) * (|t| * a⁻¹) := by
  rw [abs_mul, abs_mul, abs_div, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hpc), abs_inv,
    abs_of_pos ha]
  field_simp

lemma rlog_fderiv_opnorm (ε g N L : ℝ) (hε : 0 < ε) (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N)
    (hN : 2 ≤ N) (hL : L = Real.log (2*N)) (z : Pos) (hz : ‖z‖ ≤ 2*g) :
    ‖fderiv ℝ (radialLog ε) z‖ ≤ 16*L/(ε+‖z‖) := by
  have hL1 := one_le_L_aux N L hN hL
  have hpos : 0 < ε + ‖z‖ := by linarith [norm_nonneg z]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by linarith) hpos.le) (fun w => ?_)
  by_cases hz0 : z = 0
  · subst hz0
    rw [(rlog_hasFDerivAt_zero ε hε).fderiv]
    have e : (ε⁻¹ • ContinuousLinearMap.id ℝ Pos) w = ε⁻¹ • w := by simp
    rw [e, norm_smul, norm_zero, add_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [div_eq_mul_inv]
    nlinarith [inv_nonneg.2 hε.le]
  · have ha : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [fderiv_rlog_apply_ne ε hε z hz0 w]
    have hc1 := (rlogCoef_bounds ε hε ‖z‖ ha.le).1
    have hc0 : 0 ≤ rlogCoef ε ‖z‖ := le_trans (one_div_nonneg.2 hpos.le) hc1
    have hc2 := rlogCoef_mul_le ε g N L hε hεg hgL hεinv hN hL ‖z‖ ha.le hz
    have hc3 : 2 * rlogCoef ε ‖z‖ ≤ 16*L/(ε+‖z‖) := by
      rw [le_div_iff₀ hpos]; nlinarith
    have hA : ‖(((1/(ε+‖z‖) - rlogCoef ε ‖z‖)/‖z‖) * ‖z‖⁻¹ * inner ℝ z w) • z‖ ≤
        (rlogCoef ε ‖z‖ - 1/(ε+‖z‖)) * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_aux _ _ _ _ ha (by linarith)]
      have ht : |inner ℝ z w| * ‖z‖⁻¹ ≤ ‖w‖ := by
        have := abs_real_inner_le_norm z w
        rw [← div_eq_mul_inv, div_le_iff₀ ha]
        linarith
      have hnn : 0 ≤ rlogCoef ε ‖z‖ - 1/(ε+‖z‖) := by linarith
      exact mul_le_mul_of_nonneg_left ht hnn
    have hB : ‖rlogCoef ε ‖z‖ • w‖ = rlogCoef ε ‖z‖ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    refine le_trans (norm_add_le _ _) ?_
    rw [hB]
    have h3 := mul_le_mul_of_nonneg_right hc3 (norm_nonneg w)
    have hp : 0 ≤ 1/(ε+‖z‖) * ‖w‖ := mul_nonneg (one_div_nonneg.2 hpos.le) (norm_nonneg w)
    nlinarith [hA, h3, hp]

/-- The sup of `|χ'|`. -/
lemma deriv_chi_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r, |deriv χ r| ≤ M := by
  have hc : Continuous (deriv χ) := hχ.smooth.continuous_deriv (by exact_mod_cast le_top)
  have hK : IsCompact (Icc (1:ℝ) 2) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun r => ?_⟩
  by_cases hr : r ∈ Icc (1:ℝ) 2
  · have := hM r hr
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_max_left _ _)
  · have h0 : deriv χ r = 0 := by
      by_cases h1 : r < 1
      · have hev : χ =ᶠ[nhds r] fun _ => (1:ℝ) := by
          filter_upwards [Iio_mem_nhds h1] with y hy
          exact hχ.inner y (le_of_lt hy)
        rw [hev.deriv_eq]; simp
      · have h2 : 2 < r := by
          by_contra h
          push_neg at h
          exact hr ⟨not_lt.1 h1, h⟩
        have hev : χ =ᶠ[nhds r] fun _ => (0:ℝ) := by
          filter_upwards [Ioi_mem_nhds h2] with y hy
          exact hχ.outer y (le_of_lt hy)
        rw [hev.deriv_eq]; simp
    rw [h0, abs_zero]
    exact le_max_right _ _



/-! ### Bounds for `G` (MS4), part 2: the derivative of `G` off the plateaux -/

lemma cutG_fderiv_apply_ne (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g : ℝ) (hε : 0 < ε) (z : Pos)
    (hz : z ≠ 0) (w : Pos) :
    fderiv ℝ (cutG χ ε g) z w = χ (‖z‖/g) • fderiv ℝ (radialLog ε) z w +
      (deriv χ (‖z‖/g) * (1/g) * (‖z‖⁻¹ * inner ℝ z w)) • radialLog ε z := by
  have hd : HasDerivAt χ (deriv χ (‖z‖/g)) (‖z‖/g) :=
    ((hχ.smooth.differentiable (by simp)) _).hasDerivAt
  have h1 : HasDerivAt (fun r : ℝ => r/g) (1/g) ‖z‖ := (hasDerivAt_id' ‖z‖).div_const g
  have h2 : HasDerivAt (fun r => χ (r/g)) (deriv χ (‖z‖/g) * (1/g)) ‖z‖ := hd.comp ‖z‖ h1
  have hc := h2.comp_hasFDerivAt z (norm_hasFDerivAt_ne z hz)
  have hr : HasFDerivAt (radialLog ε) (fderiv ℝ (radialLog ε) z) z :=
    ((rlog_contDiffAt_ne ε hε z hz).differentiableAt (by norm_num)).hasFDerivAt
  have hs := hc.smul hr
  have hs' : HasFDerivAt (cutG χ ε g) _ z := hs
  rw [hs'.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul, mul_assoc]

lemma cutG_coeff_abs_le (χ : ℝ → ℝ) (ε g M : ℝ) (hg : 0 < g) (hM : ∀ r, |deriv χ r| ≤ M)
    (z w : Pos) (hz : z ≠ 0) :
    |deriv χ (‖z‖/g) * (1/g) * (‖z‖⁻¹ * inner ℝ z w)| ≤ M * (1/g) * ‖w‖ := by
  have ha : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hinner : |‖z‖⁻¹ * inner ℝ z w| ≤ ‖w‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 ha)]
    have := abs_real_inner_le_norm z w
    rw [inv_mul_le_iff₀ ha]
    linarith
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hg)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hM _) (one_div_pos.2 hg).le) hinner
    (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) (hM 0)) (one_div_pos.2 hg).le)

lemma cutG_fderiv_opnorm_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g N L M : ℝ) (hε : 0 < ε)
    (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N) (hN : 2 ≤ N) (hL : L = Real.log (2*N))
    (hM : ∀ r, |deriv χ r| ≤ M) (hM0 : 0 ≤ M) (z : Pos) :
    ‖fderiv ℝ (cutG χ ε g) z‖ ≤ (16 + 12*M)*L/(ε+‖z‖) := by
  have hg : 0 < g := by linarith
  have hL1 := one_le_L_aux N L hN hL
  have hL0 : 0 ≤ L := by linarith
  have hpos : 0 < ε + ‖z‖ := by linarith [norm_nonneg z]
  have hB : 0 ≤ (16 + 12*M)*L/(ε+‖z‖) := div_nonneg (mul_nonneg (by linarith) hL0) hpos.le
  by_cases h1 : ‖z‖ ≤ g
  · rw [(cutG_fderiv_plateaux χ hχ ε g hε hg).1 z h1]
    refine le_trans (rlog_fderiv_opnorm ε g N L hε hεg hgL hεinv hN hL z (by linarith)) ?_
    apply div_le_div_of_nonneg_right _ hpos.le
    nlinarith
  · by_cases h2 : 2*g ≤ ‖z‖
    · rw [((cutG_fderiv_plateaux χ hχ ε g hε hg).2 z h2).1, norm_zero]
      exact hB
    · push_neg at h1 h2
      have hz0 : z ≠ 0 := by
        intro h
        subst h
        simp at h1
        linarith
      refine ContinuousLinearMap.opNorm_le_bound _ hB (fun w => ?_)
      rw [cutG_fderiv_apply_ne χ hχ ε g hε z hz0 w]
      have ha : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hχ0 := hχ.range (‖z‖/g)
      have hDw : ‖fderiv ℝ (radialLog ε) z w‖ ≤ 16*L/(ε+‖z‖) * ‖w‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right (rlog_fderiv_opnorm ε g N L hε hεg hgL hεinv hN hL z
            (by linarith)) (norm_nonneg w))
      have hr4 := rlog_norm_le_four ε g N L hε hεg hgL hεinv hN hL z (by linarith)
      have hcq := cutG_coeff_abs_le χ ε g M hg hM z w hz0
      have hg1 : 1/g ≤ 3/(ε+‖z‖) := by
        rw [div_le_div_iff₀ hg hpos]
        linarith
      have e1 : ‖χ (‖z‖/g) • fderiv ℝ (radialLog ε) z w‖ ≤ 16*L/(ε+‖z‖) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ0.1]
        exact le_trans (mul_le_mul_of_nonneg_right hχ0.2 (norm_nonneg _)) (by rw [one_mul]; exact hDw)
      have e2 : ‖(deriv χ (‖z‖/g) * (1/g) * (‖z‖⁻¹ * inner ℝ z w)) • radialLog ε z‖ ≤
          12*M*L/(ε+‖z‖) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hr' : ‖radialLog ε z‖ ≤ 4*L := hr4
        calc |deriv χ (‖z‖/g) * (1/g) * (‖z‖⁻¹ * inner ℝ z w)| * ‖radialLog ε z‖
            ≤ (M * (1/g) * ‖w‖) * (4*L) :=
              mul_le_mul hcq hr' (norm_nonneg _) (by positivity)
          _ ≤ (M * (3/(ε+‖z‖)) * ‖w‖) * (4*L) := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left hg1 hM0
          _ = 12*M*L/(ε+‖z‖) * ‖w‖ := by ring
      have e3 : (16 + 12*M)*L/(ε+‖z‖) * ‖w‖ = 16*L/(ε+‖z‖) * ‖w‖ + 12*M*L/(ε+‖z‖) * ‖w‖ := by
        ring
      calc ‖χ (‖z‖/g) • fderiv ℝ (radialLog ε) z w +
            (deriv χ (‖z‖/g) * (1/g) * (‖z‖⁻¹ * inner ℝ z w)) • radialLog ε z‖
          ≤ ‖χ (‖z‖/g) • fderiv ℝ (radialLog ε) z w‖ +
            ‖(deriv χ (‖z‖/g) * (1/g) * (‖z‖⁻¹ * inner ℝ z w)) • radialLog ε z‖ := norm_add_le _ _
        _ ≤ (16 + 12*M)*L/(ε+‖z‖) * ‖w‖ := by linarith



/-! ### Bounds for `G` (MS4), part 3: pointwise lower bound, defect, Lipschitz -/

lemma cutG_inner_lower (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g N L M : ℝ) (hε : 0 < ε)
    (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N) (hN : 2 ≤ N) (hL : L = Real.log (2*N))
    (hM : ∀ r, |deriv χ r| ≤ M) (hM0 : 0 ≤ M) (z w : Pos) :
    -(4*M*L/g) * ‖w‖^2 ≤ inner ℝ w (fderiv ℝ (cutG χ ε g) z w) := by
  have hg : 0 < g := by linarith
  have hL0 : 0 ≤ L := by linarith [one_le_L_aux N L hN hL]
  have hc0 : 0 ≤ 4*M*L/g := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) hL0) hg.le
  have hcw : 0 ≤ (4*M*L/g) * ‖w‖^2 := mul_nonneg hc0 (sq_nonneg _)
  by_cases h1 : ‖z‖ ≤ g
  · rw [(cutG_fderiv_plateaux χ hχ ε g hε hg).1 z h1]
    have hf := (radialLog_facts ε 1 hε one_pos).2.2.1 z w
    have hnn : 0 ≤ ‖w‖^2/(ε+‖z‖) := div_nonneg (sq_nonneg _) (by linarith [norm_nonneg z])
    linarith
  · by_cases h2 : 2*g ≤ ‖z‖
    · rw [((cutG_fderiv_plateaux χ hχ ε g hε hg).2 z h2).1]
      have hz : inner ℝ w ((0 : Pos →L[ℝ] Pos) w) = 0 := by simp
      rw [hz]
      linarith
    · push_neg at h1 h2
      have hz0 : z ≠ 0 := by
        intro h
        subst h
        simp at h1
        linarith
      rw [cutG_fderiv_apply_ne χ hχ ε g hε z hz0 w, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      have ha : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hχ0 := hχ.range (‖z‖/g)
      have hf := (radialLog_facts ε 1 hε one_pos).2.2.1 z w
      have hnn : 0 ≤ ‖w‖^2/(ε+‖z‖) := div_nonneg (sq_nonneg _) (by linarith [norm_nonneg z])
      have hA : 0 ≤ χ (‖z‖/g) * inner ℝ w (fderiv ℝ (radialLog ε) z w) :=
        mul_nonneg hχ0.1 (le_trans hnn hf)
      have hr4 := rlog_norm_le_four ε g N L hε hεg hgL hεinv hN hL z (by linarith)
      have hin : |inner ℝ w (radialLog ε z)| ≤ ‖w‖ * (4*L) :=
        le_trans (abs_real_inner_le_norm w _) (mul_le_mul_of_nonneg_left hr4 (norm_nonneg w))
      have hcq := cutG_coeff_abs_le χ ε g M hg hM z w hz0
      have hprod : |(deriv χ (‖z‖/g) * (1/g) * (‖z‖⁻¹ * inner ℝ z w)) * inner ℝ w (radialLog ε z)|
          ≤ M * (1/g) * ‖w‖ * (‖w‖ * (4*L)) := by
        rw [abs_mul]
        exact mul_le_mul hcq hin (abs_nonneg _) (by positivity)
      have hid : M * (1/g) * ‖w‖ * (‖w‖ * (4*L)) = (4*M*L/g) * ‖w‖^2 := by
        field_simp
      have hbd := neg_abs_le ((deriv χ (‖z‖/g) * (1/g) * (‖z‖⁻¹ * inner ℝ z w)) *
        inner ℝ w (radialLog ε z))
      linarith [hprod, hid, hbd, hA]

/-- `‖G z‖ ≤ 4L` for all `z`. -/
lemma cutG_norm_le (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g N L : ℝ) (hε : 0 < ε)
    (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N) (hN : 2 ≤ N) (hL : L = Real.log (2*N))
    (z : Pos) : ‖cutG χ ε g z‖ ≤ 4*L := by
  have hg : 0 < g := by linarith
  have hL0 : 0 ≤ L := by linarith [one_le_L_aux N L hN hL]
  rw [cutG_apply, norm_smul, Real.norm_eq_abs]
  by_cases h : ‖z‖ ≤ 2*g
  · have hχ0 := hχ.range (‖z‖/g)
    rw [abs_of_nonneg hχ0.1]
    have hr4 := rlog_norm_le_four ε g N L hε hεg hgL hεinv hN hL z h
    calc χ (‖z‖/g) * ‖radialLog ε z‖ ≤ 1 * (4*L) :=
          mul_le_mul hχ0.2 hr4 (norm_nonneg _) zero_le_one
      _ = 4*L := one_mul _
  · push_neg at h
    have h0 : χ (‖z‖/g) = 0 := hχ.outer _ (by rw [ge_iff_le, le_div_iff₀ hg]; linarith)
    rw [h0]
    simp
    linarith

/-- (defect) `-(4 M L/g) ‖x-y‖² ≤ ⟨x-y, G x - G y⟩`. -/
lemma cutG_defect (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g N L M : ℝ) (hε : 0 < ε)
    (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N) (hN : 2 ≤ N) (hL : L = Real.log (2*N))
    (hM : ∀ r, |deriv χ r| ≤ M) (hM0 : 0 ≤ M) (x y : Pos) :
    -(4*M*L/g) * ‖x - y‖^2 ≤ inner ℝ (x - y) (cutG χ ε g x - cutG χ ε g y) := by
  have hg : 0 < g := by linarith
  set w := x - y with hw
  set c : ℝ := 4*M*L/g * ‖w‖^2 with hc
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add y
  have hGd : Differentiable ℝ (cutG χ ε g) :=
    (cutG_contDiff χ hχ ε g hε hg).differentiable (by simp)
  have hGt : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cutG χ ε g (y + t • w))
      (fderiv ℝ (cutG χ ε g) (y + t • w) w) t := fun t =>
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => y + t • w) t (hGd (y + t • w)).hasFDerivAt (hγ t)
  set φ : ℝ → ℝ := fun t => inner ℝ w (cutG χ ε g (y + t • w)) + c * t with hφ
  have hφd : ∀ t : ℝ, HasDerivAt φ (inner ℝ w (fderiv ℝ (cutG χ ε g) (y + t • w) w) + c) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => inner ℝ w (cutG χ ε g (y + t • w)))
        (inner ℝ w (fderiv ℝ (cutG χ ε g) (y + t • w) w)) t := by
      simpa using HasDerivAt.inner ℝ (hasDerivAt_const t w) (hGt t)
    have h2 : HasDerivAt (fun t : ℝ => c * t) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact h1.add h2
  have hmono : MonotoneOn φ (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (f' := fun t =>
      inner ℝ w (fderiv ℝ (cutG χ ε g) (y + t • w) w) + c)
    · exact fun t _ => (hφd t).continuousAt.continuousWithinAt
    · intro t _
      exact (hφd t).hasDerivWithinAt
    · intro t _
      have := cutG_inner_lower χ hχ ε g N L M hε hεg hgL hεinv hN hL hM hM0 (y + t • w) w
      linarith
  have h01 : φ 0 ≤ φ 1 := hmono (by norm_num) (by norm_num) zero_le_one
  have e0 : φ 0 = inner ℝ w (cutG χ ε g y) := by simp [hφ]
  have e1 : φ 1 = inner ℝ w (cutG χ ε g x) + c := by
    simp only [hφ, one_smul, hw, add_sub_cancel, mul_one]
  rw [e0, e1] at h01
  rw [inner_sub_right]
  have hc' : c = (4*M*L/g) * ‖w‖^2 := rfl
  linarith



/-! ### Bounds for `G` (MS4), part 4: Lipschitz and assembly -/

lemma cutG_lipschitz (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g N L M : ℝ) (hε : 0 < ε)
    (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N) (hN : 2 ≤ N) (hL : L = Real.log (2*N))
    (hM : ∀ r, |deriv χ r| ≤ M) (hM0 : 0 ≤ M) (x y : Pos) :
    ‖cutG χ ε g x - cutG χ ε g y‖ ≤ 2*(16+12*M)*L*‖x - y‖/(ε+‖x‖) := by
  have hg : 0 < g := by linarith
  have hL0 : 0 ≤ L := by linarith [one_le_L_aux N L hN hL]
  have hpos : 0 < ε + ‖x‖ := by linarith [norm_nonneg x]
  have hGd : Differentiable ℝ (cutG χ ε g) := (cutG_contDiff χ hχ ε g hε hg).differentiable (by simp)
  set ρ : ℝ := (ε + ‖x‖)/2 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  by_cases hxy : ‖y - x‖ < ρ
  · have hsub : ∀ z ∈ Metric.ball x ρ,
        ‖fderiv ℝ (cutG χ ε g) z‖ ≤ 2*(16+12*M)*L/(ε+‖x‖) := by
      intro z hz
      have hzx : ‖z - x‖ < ρ := by rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz
      have hzn : ρ ≤ ε + ‖z‖ := by
        have h1 : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
        rw [norm_sub_rev x z] at h1
        rw [hρdef] at hzx ⊢
        linarith
      have hD := cutG_fderiv_opnorm_bound χ hχ ε g N L M hε hεg hgL hεinv hN hL hM hM0 z
      have hB : 0 ≤ (16+12*M)*L := mul_nonneg (by linarith) hL0
      calc ‖fderiv ℝ (cutG χ ε g) z‖ ≤ (16+12*M)*L/(ε+‖z‖) := hD
        _ ≤ (16+12*M)*L/ρ := div_le_div_of_nonneg_left hB hρ hzn
        _ = 2*(16+12*M)*L/(ε+‖x‖) := by rw [hρdef]; field_simp
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hGd z) hsub
      (convex_ball x ρ) (Metric.mem_ball_self hρ)
      (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hxy))
    rw [norm_sub_rev (cutG χ ε g x), norm_sub_rev x y]
    calc ‖cutG χ ε g y - cutG χ ε g x‖ ≤ 2*(16+12*M)*L/(ε+‖x‖) * ‖y - x‖ := hmv
      _ = 2*(16+12*M)*L*‖y - x‖/(ε+‖x‖) := by ring
  · push_neg at hxy
    have h1 := cutG_norm_le χ hχ ε g N L hε hεg hgL hεinv hN hL x
    have h2 := cutG_norm_le χ hχ ε g N L hε hεg hgL hεinv hN hL y
    have h3 : ‖cutG χ ε g x - cutG χ ε g y‖ ≤ 8*L := by
      have := norm_sub_le (cutG χ ε g x) (cutG χ ε g y)
      linarith
    have hxy' : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    rw [le_div_iff₀ hpos]
    have hBL : 0 ≤ (16+12*M)*L := mul_nonneg (by linarith) hL0
    have hρ' : ε + ‖x‖ ≤ 2*‖y - x‖ := by
      have : ρ = (ε+‖x‖)/2 := rfl
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hρ' hBL, mul_nonneg hL0 hpos.le]

/-- (MS4) Size bounds with `K` depending on `χ` only. -/
theorem cutG_bounds (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (δ : ℝ) (N : ℕ), 0 < δ → δ ≤ 1/100 → 2 ≤ N → ∀ x y : Pos,
      ‖cutG χ (coreRadius δ N) (groupRadius N) x‖ ≤ K * logScale N ∧
      ‖fderiv ℝ (cutG χ (coreRadius δ N) (groupRadius N)) x‖ ≤ K * logScale N / (coreRadius δ N + ‖x‖) ∧
      ‖cutG χ (coreRadius δ N) (groupRadius N) x - cutG χ (coreRadius δ N) (groupRadius N) y‖ ≤
        K * logScale N * ‖x - y‖ / (coreRadius δ N + ‖x‖) ∧
      -(K * logScale N * ‖x - y‖ ^ 2 / groupRadius N) ≤
        inner ℝ (x - y) (cutG χ (coreRadius δ N) (groupRadius N) x - cutG χ (coreRadius δ N) (groupRadius N) y) := by
  obtain ⟨M, hM0, hM⟩ := deriv_chi_bound χ hχ
  refine ⟨100*(1+M), by nlinarith, fun δ N hδ hδ' hN x y => ?_⟩
  obtain ⟨hε, hεg, -, hεinv, -, -, -, hL1⟩ := scalesOK δ hδ hδ' N hN
  have hL : logScale N = Real.log (2*N) := rfl
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 ≤ logScale N := by linarith
  have hgL : groupRadius N ≤ logScale N := by
    unfold groupRadius
    have := spacingD_le_one' N (by omega)
    exact mul_le_of_le_one_right hL0 this
  have hεpos : 0 ≤ coreRadius δ N + ‖x‖ := by linarith [norm_nonneg x]
  have hpos : 0 < coreRadius δ N + ‖x‖ := by linarith [norm_nonneg x]
  have hg : 0 < groupRadius N := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := cutG_norm_le χ hχ _ _ _ _ hε hεg hgL hεinv hN2 hL x
    have h4 : 4 ≤ 100*(1+M) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hL0]
  · have := cutG_fderiv_opnorm_bound χ hχ _ _ _ _ _ hε hεg hgL hεinv hN2 hL hM hM0 x
    refine le_trans this ?_
    apply div_le_div_of_nonneg_right _ hpos.le
    nlinarith [mul_le_mul_of_nonneg_right (show 16 + 12*M ≤ 100*(1+M) by linarith) hL0]
  · have := cutG_lipschitz χ hχ _ _ _ _ _ hε hεg hgL hεinv hN2 hL hM hM0 x y
    refine le_trans this ?_
    apply div_le_div_of_nonneg_right _ hpos.le
    have h5 : 2*(16+12*M)*logScale N ≤ 100*(1+M)*logScale N :=
      mul_le_mul_of_nonneg_right (by linarith) hL0
    have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg (x - y))
    nlinarith [h6]
  · have hd := cutG_defect χ hχ _ _ _ _ _ hε hεg hgL hεinv hN2 hL hM hM0 x y
    have hK : 4*M ≤ 100*(1+M) := by linarith
    have e : 100*(1+M)*logScale N*‖x - y‖^2/groupRadius N - 4*M*logScale N/groupRadius N*‖x - y‖^2
        = (100*(1+M) - 4*M)*logScale N*‖x - y‖^2/groupRadius N := by ring
    have hnn : 0 ≤ (100*(1+M) - 4*M)*logScale N*‖x - y‖^2/groupRadius N :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hL0) (sq_nonneg _)) hg.le
    linarith



/-! ### MS10: radial part of one pair -/

lemma groupRadius_le_logScale (N : ℕ) (hN : 2 ≤ N) : groupRadius N ≤ logScale N := by
  have hN1 : 1 ≤ N := by omega
  have hL0 : 0 ≤ logScale N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    unfold logScale
    exact Real.log_nonneg (by linarith)
  unfold groupRadius
  exact mul_le_of_le_one_right hL0 (spacingD_le_one' N hN1)

lemma velocityJ_norm_eq (W : ℝ) (hW : 0 < W) (v : Pos) :
    ‖velocityJ W v‖ = ‖v‖/(W^2+‖v‖^2) := by
  have hp : 0 < W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖, pow_pos hW 2]
  unfold velocityJ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), div_eq_inv_mul]

lemma velJ_inner_lower (ε W : ℝ) (hε : 0 < ε) (hW : 0 < W) (z v : Pos) :
    ‖v‖^2/((ε+‖z‖)*(W^2+‖v‖^2)) ≤ inner ℝ (fderiv ℝ (radialLog ε) z v) (velocityJ W v) := by
  have hf := (radialLog_facts ε W hε hW).2.2.1 z v
  have hp : 0 < W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖, pow_pos hW 2]
  unfold velocityJ
  rw [real_inner_smul_right, real_inner_comm v (fderiv ℝ (radialLog ε) z v)]
  have e : ‖v‖^2/((ε+‖z‖)*(W^2+‖v‖^2)) = (W^2+‖v‖^2)⁻¹ * (‖v‖^2/(ε+‖z‖)) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hf (inv_nonneg.2 hp.le)

lemma correction_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε W g N L : ℝ) (hε : 0 < ε) (hW : 0 < W)
    (hεg : ε ≤ g) (hgL : g ≤ L) (hεinv : ε⁻¹ ≤ 4*N) (hN : 2 ≤ N) (hL : L = Real.log (2*N))
    (z : Pos) (hz : ‖z‖ ≤ 2*g) (δv v : Pos) :
    |inner ℝ (fderiv ℝ (radialLog ε) z δv) (velocityJ W v)| ≤
      16*L/(ε+‖z‖) * ‖δv‖ * (‖v‖/(W^2+‖v‖^2)) := by
  have hD := le_trans (ContinuousLinearMap.le_opNorm _ _)
    (mul_le_mul_of_nonneg_right (rlog_fderiv_opnorm ε g N L hε hεg hgL hεinv hN hL z hz) (norm_nonneg δv))
  have := abs_real_inner_le_norm (fderiv ℝ (radialLog ε) z δv) (velocityJ W v)
  rw [velocityJ_norm_eq W hW v] at this
  calc |inner ℝ (fderiv ℝ (radialLog ε) z δv) (velocityJ W v)|
      ≤ ‖fderiv ℝ (radialLog ε) z δv‖ * (‖v‖/(W^2+‖v‖^2)) := this
    _ ≤ 16*L/(ε+‖z‖) * ‖δv‖ * (‖v‖/(W^2+‖v‖^2)) :=
        mul_le_mul_of_nonneg_right hD (div_nonneg (norm_nonneg _) (by nlinarith [sq_nonneg ‖v‖, pow_pos hW 2]))

/-- (MS10) Radial part of the derivative of one pair. -/
theorem pair_radial_lower (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (δ : ℝ) (N : ℕ), 0 < δ → δ ≤ 1/100 → 2 ≤ N → ∀ (d0 : ℝ), 0 ≤ d0 →
      4 * K * logScale N * d0 ≤ bumpW δ N → ∀ x v δv : Pos,
      (‖x‖ ≤ groupRadius N → δv = 0 ∨ bumpW δ N / 2 ≤ ‖v‖) → ‖δv‖ ≤ d0 →
      (1/2) * pairGain (coreRadius δ N) (groupRadius N) (bumpW δ N) x v -
          (if groupRadius N < ‖x‖ ∧ ‖x‖ ≤ 2 * groupRadius N then 2 * K * logScale N / groupRadius N else 0) ≤
        inner ℝ (fderiv ℝ (cutG χ (coreRadius δ N) (groupRadius N)) x (v - δv)) (velocityJ (bumpW δ N) v) := by
  obtain ⟨K0, hK0, hK⟩ := cutG_bounds χ hχ
  refine ⟨max 16 K0, le_trans (by norm_num) (le_max_left _ _), fun δ N hδ hδ' hN d0 hd0 hsmall x v δv hsupp hδv => ?_⟩
  obtain ⟨hε, hεg, -, hεinv, -, hW0, hW1, hL1⟩ := scalesOK δ hδ hδ' N hN
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL : logScale N = Real.log (2*N) := rfl
  have hgL : groupRadius N ≤ logScale N := groupRadius_le_logScale N hN
  have hL0 : 0 ≤ logScale N := by linarith
  have hK16 : 16 ≤ max 16 K0 := le_max_left _ _
  have hKK0 : K0 ≤ max 16 K0 := le_max_right _ _
  have hg : 0 < groupRadius N := by linarith
  have hL1' : 1 ≤ logScale N := by linarith
  set K := max 16 K0 with hKdef
  set ε := coreRadius δ N with hεdef
  set g := groupRadius N with hgdef
  set W := bumpW δ N with hWdef
  set L := logScale N with hLdef
  -- 64 d0 ≤ W and 64 L d0 ≤ W
  have hKL : 16 ≤ K*L := by nlinarith
  have hd64 : 64*L*d0 ≤ W := by nlinarith
  by_cases hr1 : ‖x‖ ≤ g
  · -- radial case
    have hif : (if g < ‖x‖ ∧ ‖x‖ ≤ 2 * g then 2 * K * L / g else 0) = 0 :=
      if_neg (fun h => absurd h.1 (not_lt.2 hr1))
    rw [hif, sub_zero]
    unfold pairGain
    rw [if_pos hr1]
    rw [((cutG_fderiv_plateaux χ hχ ε g hε hg).1 x hr1), map_sub, inner_sub_left]
    have hP := velJ_inner_lower ε W hε hW0 x v
    have hcorr : |inner ℝ (fderiv ℝ (radialLog ε) x δv) (velocityJ W v)| ≤
        (1/2) * (‖v‖^2/((ε+‖x‖)*(W^2+‖v‖^2))) := by
      by_cases hδ0 : δv = 0
      · rw [hδ0, map_zero, inner_zero_left, abs_zero]
        have : 0 ≤ ‖v‖^2/((ε+‖x‖)*(W^2+‖v‖^2)) := by
          apply div_nonneg (sq_nonneg _)
          exact mul_nonneg (by linarith [norm_nonneg x]) (by nlinarith [sq_nonneg ‖v‖, pow_pos hW0 2])
        linarith
      · have hv : W/2 ≤ ‖v‖ := (hsupp hr1).resolve_left hδ0
        have hc := correction_bound χ hχ ε W g N L hε hW0 hεg hgL hεinv hN2 hL x (by linarith) δv v
        have hvpos : 0 < ‖v‖ := by linarith
        have h32 : 32*L*d0 ≤ ‖v‖ := by nlinarith
        have hden : 0 < (ε+‖x‖)*(W^2+‖v‖^2) := by
          have : 0 < W^2+‖v‖^2 := by nlinarith [sq_nonneg ‖v‖, pow_pos hW0 2]
          exact mul_pos (by linarith [norm_nonneg x]) this
        have hkey : 16*L/(ε+‖x‖) * ‖δv‖ * (‖v‖/(W^2+‖v‖^2)) ≤ (1/2) * (‖v‖^2/((ε+‖x‖)*(W^2+‖v‖^2))) := by
          have hδn : ‖δv‖ ≤ d0 := hδv
          have e : 16*L/(ε+‖x‖) * ‖δv‖ * (‖v‖/(W^2+‖v‖^2)) =
              16*L*‖δv‖*‖v‖/((ε+‖x‖)*(W^2+‖v‖^2)) := by
            field_simp
          rw [e, ← sub_nonneg]
          have : (1/2) * (‖v‖^2/((ε+‖x‖)*(W^2+‖v‖^2))) - 16*L*‖δv‖*‖v‖/((ε+‖x‖)*(W^2+‖v‖^2)) =
              ‖v‖ * (‖v‖ - 32*L*‖δv‖) / (2*((ε+‖x‖)*(W^2+‖v‖^2))) := by
            field_simp
            ring
          rw [this]
          apply div_nonneg _ (by positivity)
          apply mul_nonneg hvpos.le
          nlinarith [norm_nonneg δv, mul_nonneg hL0 (norm_nonneg δv)]
        exact le_trans hc hkey
    have hC := le_abs_self (inner ℝ (fderiv ℝ (radialLog ε) x δv) (velocityJ W v))
    linarith
  · have hgt : g < ‖x‖ := not_le.1 hr1
    have hpg : pairGain ε g W x v = 0 := by
      unfold pairGain
      rw [if_neg hr1]
    by_cases hr2 : ‖x‖ ≤ 2*g
    · have hif : (if g < ‖x‖ ∧ ‖x‖ ≤ 2 * g then 2 * K * L / g else 0) = 2*K*L/g :=
        if_pos ⟨hgt, hr2⟩
      rw [hif, hpg]
      have hDG : ‖fderiv ℝ (cutG χ ε g) x‖ ≤ K*L/(ε+‖x‖) := by
        have h := (hK δ N hδ hδ' hN x x).2.1
        refine le_trans h ?_
        apply div_le_div_of_nonneg_right _ (by linarith [norm_nonneg x])
        exact mul_le_mul_of_nonneg_right hKK0 hL0
      have hp : 0 < W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖, pow_pos hW0 2]
      have hd1 : d0 ≤ W := by nlinarith
      have hw : ‖v - δv‖ ≤ ‖v‖ + W := by
        have := norm_sub_le v δv
        linarith
      have hq : ‖v - δv‖ * ‖v‖ / (W^2+‖v‖^2) ≤ 2 := by
        rw [div_le_iff₀ hp]
        nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg v), sq_nonneg (W - ‖v‖), sq_nonneg ‖v‖]
      have h1 : |inner ℝ (fderiv ℝ (cutG χ ε g) x (v - δv)) (velocityJ W v)| ≤ (K*L/(ε+‖x‖)) * 2 := by
        have hA := abs_real_inner_le_norm (fderiv ℝ (cutG χ ε g) x (v - δv)) (velocityJ W v)
        have hB : ‖fderiv ℝ (cutG χ ε g) x (v - δv)‖ ≤ K*L/(ε+‖x‖) * ‖v - δv‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hDG (norm_nonneg _))
        rw [velocityJ_norm_eq W hW0 v] at hA
        have hKL0 : 0 ≤ K*L/(ε+‖x‖) := div_nonneg (mul_nonneg (by linarith) hL0) (by linarith [norm_nonneg x])
        calc |inner ℝ (fderiv ℝ (cutG χ ε g) x (v - δv)) (velocityJ W v)|
            ≤ ‖fderiv ℝ (cutG χ ε g) x (v - δv)‖ * (‖v‖/(W^2+‖v‖^2)) := hA
          _ ≤ (K*L/(ε+‖x‖) * ‖v - δv‖) * (‖v‖/(W^2+‖v‖^2)) :=
              mul_le_mul_of_nonneg_right hB (div_nonneg (norm_nonneg _) hp.le)
          _ = K*L/(ε+‖x‖) * (‖v - δv‖ * ‖v‖ / (W^2+‖v‖^2)) := by ring
          _ ≤ K*L/(ε+‖x‖) * 2 := mul_le_mul_of_nonneg_left hq hKL0
      have h2 : K*L/(ε+‖x‖) * 2 ≤ 2*K*L/g := by
        have : K*L/(ε+‖x‖) ≤ K*L/g :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith) hL0) hg (by linarith [norm_nonneg x])
        have e : 2*K*L/g = (K*L/g) * 2 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right this (by norm_num)
      have hC := neg_abs_le (inner ℝ (fderiv ℝ (cutG χ ε g) x (v - δv)) (velocityJ W v))
      linarith
    · have hif : (if g < ‖x‖ ∧ ‖x‖ ≤ 2 * g then 2 * K * L / g else 0) = 0 :=
        if_neg (fun h => hr2 h.2)
      rw [hif, hpg, ((cutG_fderiv_plateaux χ hχ ε g hε hg).2 x (not_le.1 hr2).le).1]
      simp



/-! ### MS11: pair force bounds -/

lemma coulomb_kernel_one_eq (x : Pos) : CoulombCutoff.coulombKernel 1 x = (‖x‖^3)⁻¹ • x := by
  simp [CoulombCutoff.coulombKernel]

lemma core_small_bound (ε σ : ℝ) (hε : 0 < ε) (hσ : σ ≤ 1) (x : Pos) (hx : x ≠ 0)
    (hεr : ‖x‖ < ε) : ‖coreForce ε σ x‖ ≤ (ε^2)⁻¹ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set r := ‖x‖ with hrdef
  set q := r/ε with hqdef
  have hq0 : 0 < q := div_pos hr hε
  have hq1 : q ≤ 1 := by rw [hqdef, div_le_one hε]; exact hεr.le
  have hF : coreForce ε σ x = (ε^(-3:ℝ) * q^(-σ)) • x := by
    unfold coreForce
    rw [if_neg hx, if_neg (not_le.2 hεr)]
  have hn : ‖coreForce ε σ x‖ = ε^(-3:ℝ) * q^(-σ) * r := by
    rw [hF, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _)
      (Real.rpow_nonneg hq0.le _))]
  have hrq : r = q * ε := by rw [hqdef]; field_simp
  have e1 : ε^((-3:ℝ)+1) = ε^(-3:ℝ) * ε := Real.rpow_add_one hε.ne' _
  have e2 : ε^(-2:ℝ) = (ε^2)⁻¹ := by
    rw [show (-2:ℝ) = -(2:ℝ) from by norm_num, Real.rpow_neg hε.le, Real.rpow_two]
  have e3 : q^(-σ) * q = q^(-σ+1) := (Real.rpow_add_one hq0.ne' _).symm
  have hle : q^(-σ+1) ≤ 1 := Real.rpow_le_one hq0.le hq1 (by linarith)
  rw [hn]
  have hnorm3 : (-3:ℝ)+1 = -2 := by norm_num
  rw [hnorm3] at e1
  rw [e2] at e1
  calc ε^(-3:ℝ) * q^(-σ) * r = ε^(-3:ℝ) * ε * (q^(-σ) * q) := by rw [hrq]; ring
    _ = (ε^2)⁻¹ * (q^(-σ) * q) := by rw [← e1]
    _ = (ε^2)⁻¹ * q^(-σ+1) := by rw [e3]
    _ ≤ (ε^2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (ε^2)⁻¹ := mul_one _

/-- (MS11) Pair force bounds for `σ ≤ 1` (`ε > 0`). -/
theorem core_force_bounds (ε σ : ℝ) (hε : 0 < ε) (hσ : σ ≤ 1) (x : Pos) :
    ‖coreForce ε σ x‖ ≤ 2 / (ε * (ε + ‖x‖)) ∧ ‖coreForce ε σ x‖ * ‖x‖ ≤ ε⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    have h0 : coreForce ε σ 0 = 0 := by unfold coreForce; simp
    rw [h0, norm_zero, zero_mul]
    have hpos' : (0:ℝ) ≤ ε * (ε + 0) := mul_nonneg hε.le (by linarith)
    exact ⟨div_nonneg (by norm_num) hpos', (inv_pos.2 hε).le⟩
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    by_cases hεr : ‖x‖ < ε
    · have hsm := core_small_bound ε σ hε hσ x hx hεr
      have hb1 : (ε^2)⁻¹ ≤ 2/(ε*(ε+‖x‖)) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hε 2) (mul_pos hε (by linarith))]
        nlinarith
      refine ⟨le_trans hsm hb1, ?_⟩
      have h1 : (ε^2)⁻¹ * ‖x‖ ≤ (ε^2)⁻¹ * ε :=
        mul_le_mul_of_nonneg_left hεr.le (inv_nonneg.2 (sq_nonneg _))
      have e : (ε^2)⁻¹ * ε = ε⁻¹ := by field_simp
      calc ‖coreForce ε σ x‖ * ‖x‖ ≤ (ε^2)⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right hsm hr.le
        _ ≤ (ε^2)⁻¹ * ε := h1
        _ = ε⁻¹ := e
    · push_neg at hεr
      have hF : coreForce ε σ x = (‖x‖^3)⁻¹ • x := by
        unfold coreForce
        rw [if_neg hx, if_pos hεr, coulomb_kernel_one_eq]
      have hn : ‖coreForce ε σ x‖ = (‖x‖^2)⁻¹ := by
        rw [hF, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos hr 3))]
        field_simp
      rw [hn]
      refine ⟨?_, ?_⟩
      · rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hr 2) (mul_pos hε (by linarith))]
        nlinarith
      · have e : (‖x‖^2)⁻¹ * ‖x‖ = ‖x‖⁻¹ := by field_simp
        rw [e]
        exact inv_anti₀ hε hεr

/-- (MS11b) The gain form of MS11. -/
theorem pair_force_le_gain (δ σ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : σ ≤ 1) (x v : Pos)
    (hx : ‖x‖ ≤ groupRadius N) (hv : bumpW δ N / 2 ≤ ‖v‖) :
    charge N * ‖coreForce (coreRadius δ N) σ x‖ ≤
      10 * scatterS δ N ^ 2 * pairGain (coreRadius δ N) (groupRadius N) (bumpW δ N) x v := by
  obtain ⟨hε, -, -, -, -, hW0, -, -⟩ := scalesOK δ hδ hδ' N hN
  have hN0 : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc : 0 < charge N := inv_pos.2 hN0
  have hs2 : scatterS δ N ^ 2 = charge N / coreRadius δ N := by
    unfold scatterS
    rw [Real.sq_sqrt (div_nonneg hc.le hε.le)]
  rw [hs2]
  unfold pairGain
  rw [if_pos hx]
  set ε := coreRadius δ N with hεdef
  set W := bumpW δ N with hWdef
  set r := ‖x‖ with hrdef
  have hF := (core_force_bounds ε σ hε hσ x).1
  have hp : 0 < W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖, pow_pos hW0 2]
  have hratio : 1/5 ≤ ‖v‖^2/(W^2+‖v‖^2) := by
    rw [le_div_iff₀ hp]
    nlinarith
  have hE : charge N * ‖coreForce ε σ x‖ ≤ 2*charge N/(ε*(ε+r)) := by
    calc charge N * ‖coreForce ε σ x‖ ≤ charge N * (2/(ε*(ε+r))) :=
          mul_le_mul_of_nonneg_left hF hc.le
      _ = 2*charge N/(ε*(ε+r)) := by ring
  have hpos : 0 ≤ 10*charge N/(ε*(ε+r)) :=
    div_nonneg (by linarith) (mul_nonneg hε.le (by linarith [norm_nonneg x]))
  have hR : 10 * (charge N/ε) * (‖v‖^2/((ε+r)*(W^2+‖v‖^2))) =
      (10*charge N/(ε*(ε+r))) * (‖v‖^2/(W^2+‖v‖^2)) := by
    have : ε + r ≠ 0 := by linarith [norm_nonneg x]
    field_simp
  have hL := mul_le_mul_of_nonneg_left hratio hpos
  have e5 : (10*charge N/(ε*(ε+r))) * (1/5) = 2*charge N/(ε*(ε+r)) := by ring
  rw [hR]
  linarith


/-! ### MS13: symmetrisation (pure algebra) -/

lemma sum_erase_split {ι : Type*} [LinearOrder ι] (B : Finset ι) (f : ι → ι → ℝ) :
    ∑ i ∈ B, ∑ l ∈ B.erase i, f i l = ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), (f i l + f l i) := by
  have key : ∀ i ∈ B, ∑ l ∈ B.erase i, f i l =
      ∑ l ∈ B.filter (fun l => i < l), f i l + ∑ l ∈ B.filter (fun l => l < i), f i l := by
    intro i _
    rw [← Finset.sum_filter_add_sum_filter_not (B.erase i) (fun l => i < l)]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext l
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩; exact ⟨⟨ne_of_gt h3, h2⟩, h3⟩
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext l
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, h2⟩, h3⟩
        exact ⟨h2, lt_of_le_of_ne (not_lt.1 h3) hne⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨ne_of_lt h3, h2⟩, not_lt.2 h3.le⟩
  have hswap : ∑ i ∈ B, ∑ l ∈ B.filter (fun l => l < i), f i l =
      ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), f l i := by
    apply Finset.sum_comm'
    intro x y
    simp only [Finset.mem_filter]
    tauto
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_add_distrib]
  rw [hswap]

theorem internal_symmetrize {ι : Type*} [LinearOrder ι] (B : Finset ι) (c : ι → Pos) (D : ι → Pos →L[ℝ] Pos)
    (hD : ∀ i (x y : Pos), inner ℝ (D i x) y = inner ℝ x (D i y)) (F : ι → ι → ℝ) (hF : ∀ i l, F i l = F l i)
    (n : ι → ι → Pos) (hn : ∀ i l, n l i = -n i l) :
    ∑ i ∈ B, inner ℝ (c i) (D i (∑ l ∈ B.erase i, F i l • n i l)) =
      ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), F i l * inner ℝ (n i l) (D i (c i) - D l (c l)) := by
  have step1 : ∀ i, inner ℝ (c i) (D i (∑ l ∈ B.erase i, F i l • n i l)) =
      ∑ l ∈ B.erase i, F i l * inner ℝ (n i l) (D i (c i)) := by
    intro i
    rw [map_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul, inner_smul_right, ← hD i (c i) (n i l), real_inner_comm]
  simp only [step1]
  rw [sum_erase_split B (fun i l => F i l * inner ℝ (n i l) (D i (c i)))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l hl
  have hil : i < l := (Finset.mem_filter.1 hl).2
  have hlt : F l i * inner ℝ (n l i) (D l (c l)) = -(F i l * inner ℝ (n i l) (D l (c l))) := by
    rw [hF l i, hn i l, inner_neg_left]
    ring
  rw [hlt, inner_sub_right]
  ring



/-! ### MS12: one internal pair of labels against one source -/

lemma cutG_eq_zero_of_far (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g : ℝ) (hg : 0 < g) (x : Pos)
    (hx : 2 * g ≤ ‖x‖) : cutG χ ε g x = 0 := by
  unfold cutG
  rw [hχ.outer _ ((le_div_iff₀ hg).2 (by linarith)), zero_smul]

/-- The derivative of the velocity map is `4/W³`-Lipschitz. -/
lemma velJ_fderiv_lip (W : ℝ) (hW : 0 < W) (v v' : Pos) :
    ‖fderiv ℝ (velocityJ W) v - fderiv ℝ (velocityJ W) v'‖ ≤ 4 / W ^ 3 * ‖v - v'‖ := by
  have hd : Differentiable ℝ (fderiv ℝ (velocityJ W)) :=
    ((velocityJ_contDiff W hW).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (velocityJ W)) (C := 4 / W ^ 3)
    (s := Set.univ) (fun x _ => hd x) (fun x _ => velocityJ_second_opNorm_le W hW x)
    (Set.mem_univ v') (Set.mem_univ v)

theorem internal_pair_lower (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (δ : ℝ) (N : ℕ), 0 < δ → δ ≤ 1/100 → 2 ≤ N → ∀ (x y v v' : Pos) (F : ℝ), 0 ≤ F → x ≠ y →
      F * ‖x - y‖ ≤ scatterS δ N ^ 2 →
      -(K * logScale N * (F * ‖v - v'‖ / bumpW δ N ^ 3 * (if ‖y‖ < 2 * groupRadius N then 1 else 0) +
          scatterS δ N ^ 2 / bumpW δ N ^ 2 * (pairGain (coreRadius δ N) (groupRadius N) (bumpW δ N) x v +
            (if ‖x‖ < 2 * groupRadius N ∨ ‖y‖ < 2 * groupRadius N then 1 else 0) / groupRadius N))) ≤
        F * inner ℝ (‖x - y‖⁻¹ • (x - y))
          (fderiv ℝ (velocityJ (bumpW δ N)) v (cutG χ (coreRadius δ N) (groupRadius N) x) -
            fderiv ℝ (velocityJ (bumpW δ N)) v' (cutG χ (coreRadius δ N) (groupRadius N) y)) := by
  obtain ⟨K, hK1, hK⟩ := cutG_bounds χ hχ
  refine ⟨4 * K, by linarith, fun δ N hδ hδ' hN x y v v' F hF hxy hFr => ?_⟩
  obtain ⟨hε, hεg, -, -, -, hW0, -, hL1⟩ := scalesOK δ hδ hδ' N hN
  have hcb := hK δ N hδ hδ' hN
  have hgR : 0 < groupRadius N := lt_of_lt_of_le hε hεg
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hL0 : 0 ≤ logScale N := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hn1 : ‖‖x - y‖⁻¹ • (x - y)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
  set ε := coreRadius δ N with hεdef
  set g := groupRadius N with hgdef
  set W := bumpW δ N with hWdef
  set L := logScale N with hLdef
  set s2 := scatterS δ N ^ 2 with hs2def
  set G := cutG χ ε g with hGdef
  have hs2nn : 0 ≤ s2 := by rw [hs2def]; exact sq_nonneg _
  have hFr' : F * ‖x - y‖ ≤ s2 := hFr
  have hsubapp : ∀ (A B : Pos →L[ℝ] Pos) (z : Pos), (A - B) z = A z - B z := fun A B z => rfl
  have hPpos : 0 < W ^ 2 + ‖v‖ ^ 2 := by nlinarith [pow_pos hW0 2, sq_nonneg ‖v‖]
  have hPW : W ^ 2 ≤ W ^ 2 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hinvP : (W ^ 2 + ‖v‖ ^ 2)⁻¹ ≤ (W ^ 2)⁻¹ := inv_anti₀ (pow_pos hW0 2) hPW
  by_cases hI : ‖x‖ < 2 * g ∨ ‖y‖ < 2 * g
  swap
  · -- both points are outside the support: everything vanishes
    have hx' : 2 * g ≤ ‖x‖ := not_lt.1 (fun h => hI (Or.inl h))
    have hy' : 2 * g ≤ ‖y‖ := not_lt.1 (fun h => hI (Or.inr h))
    have h0x : G x = 0 := cutG_eq_zero_of_far χ hχ ε g hgR x hx'
    have h0y : G y = 0 := cutG_eq_zero_of_far χ hχ ε g hgR y hy'
    have hpg : pairGain ε g W x v = 0 := by
      unfold pairGain; rw [if_neg (by linarith)]
    rw [if_neg hI, if_neg (not_lt.2 hy'), hpg, h0x, h0y]
    simp
  -- main case
  rw [if_pos hI]
  have hdec : fderiv ℝ (velocityJ W) v (G x) - fderiv ℝ (velocityJ W) v' (G y) =
      fderiv ℝ (velocityJ W) v (G x - G y) + (fderiv ℝ (velocityJ W) v - fderiv ℝ (velocityJ W) v') (G y) := by
    rw [map_sub, hsubapp]; abel
  rw [hdec, inner_add_right, mul_add]
  -- the term with the velocity difference
  have hT2 : -(F * (4 / W ^ 3 * ‖v - v'‖ * (K * L) * (if ‖y‖ < 2 * g then 1 else 0))) ≤
      F * inner ℝ (‖x - y‖⁻¹ • (x - y)) ((fderiv ℝ (velocityJ W) v - fderiv ℝ (velocityJ W) v') (G y)) := by
    by_cases hy : ‖y‖ < 2 * g
    · rw [if_pos hy, mul_one]
      have hw : ‖(fderiv ℝ (velocityJ W) v - fderiv ℝ (velocityJ W) v') (G y)‖ ≤
          4 / W ^ 3 * ‖v - v'‖ * (K * L) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (velJ_fderiv_lip W hW0 v v') (hcb y 0).1
          (norm_nonneg _) (mul_nonneg (div_nonneg (by norm_num) (pow_pos hW0 3).le) (norm_nonneg _)))
      have hi := abs_real_inner_le_norm (‖x - y‖⁻¹ • (x - y))
        ((fderiv ℝ (velocityJ W) v - fderiv ℝ (velocityJ W) v') (G y))
      rw [hn1, one_mul] at hi
      have h3 := (abs_le.1 (hi.trans hw)).1
      have h4 : -(4 / W ^ 3 * ‖v - v'‖ * (K * L)) ≤ inner ℝ (‖x - y‖⁻¹ • (x - y))
          ((fderiv ℝ (velocityJ W) v - fderiv ℝ (velocityJ W) v') (G y)) := h3
      have := mul_le_mul_of_nonneg_left h4 hF
      linarith
    · rw [if_neg hy]
      have h0 : G y = 0 := cutG_eq_zero_of_far χ hχ ε g hgR y (not_lt.1 hy)
      simp [h0]
  have hT1 : inner ℝ (‖x - y‖⁻¹ • (x - y)) (fderiv ℝ (velocityJ W) v (G x - G y)) =
      (W ^ 2 + ‖v‖ ^ 2)⁻¹ * inner ℝ (‖x - y‖⁻¹ • (x - y)) (G x - G y) -
        (2 * inner ℝ v (G x - G y) / (W ^ 2 + ‖v‖ ^ 2) ^ 2) * inner ℝ (‖x - y‖⁻¹ • (x - y)) v := by
    rw [velocityJ_fderiv W hW0 v (G x - G y)]
    simp only [inner_sub_right, real_inner_smul_right]
  have hXd : -(K * L * ‖x - y‖ / g) ≤ inner ℝ (‖x - y‖⁻¹ • (x - y)) (G x - G y) := by
    have h4 := (hcb x y).2.2.2
    rw [real_inner_smul_left]
    have h5 : ‖x - y‖⁻¹ * (-(K * L * ‖x - y‖ ^ 2 / g)) = -(K * L * ‖x - y‖ / g) := by
      field_simp
    calc -(K * L * ‖x - y‖ / g) = ‖x - y‖⁻¹ * (-(K * L * ‖x - y‖ ^ 2 / g)) := h5.symm
      _ ≤ ‖x - y‖⁻¹ * inner ℝ (x - y) (G x - G y) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hr.le)
  have hvd : |inner ℝ v (G x - G y)| ≤ ‖v‖ * (K * L * ‖x - y‖ / (ε + ‖x‖)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hcb x y).2.2.1 (norm_nonneg _))
  have hvn : |inner ℝ (‖x - y‖⁻¹ • (x - y)) v| ≤ ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (le_of_eq (by rw [hn1, one_mul]))
  have hQ : |2 * inner ℝ v (G x - G y) / (W ^ 2 + ‖v‖ ^ 2) ^ 2| ≤
      2 * (‖v‖ * (K * L * ‖x - y‖ / (ε + ‖x‖))) / (W ^ 2 + ‖v‖ ^ 2) ^ 2 := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos (pow_pos hPpos 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvd (by norm_num)) (pow_pos hPpos 2).le
  have hBnn : 0 ≤ 2 * (‖v‖ * (K * L * ‖x - y‖ / (ε + ‖x‖))) / (W ^ 2 + ‖v‖ ^ 2) ^ 2 := by
    apply div_nonneg _ (pow_pos hPpos 2).le
    apply mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (div_nonneg _ (by linarith [norm_nonneg x])))
    exact mul_nonneg (mul_nonneg hK0 hL0) (norm_nonneg _)
  have hQY : F * (2 * inner ℝ v (G x - G y) / (W ^ 2 + ‖v‖ ^ 2) ^ 2 * inner ℝ (‖x - y‖⁻¹ • (x - y)) v) ≤
      F * (2 * (‖v‖ * (K * L * ‖x - y‖ / (ε + ‖x‖))) / (W ^ 2 + ‖v‖ ^ 2) ^ 2 * ‖v‖) := by
    apply mul_le_mul_of_nonneg_left _ hF
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hQ hvn (abs_nonneg _) hBnn
  have hPi : 0 ≤ (W ^ 2 + ‖v‖ ^ 2)⁻¹ := inv_nonneg.2 hPpos.le
  have hF1 : -(s2 * ((W ^ 2)⁻¹ * (K * L / g))) ≤
      F * ((W ^ 2 + ‖v‖ ^ 2)⁻¹ * inner ℝ (‖x - y‖⁻¹ • (x - y)) (G x - G y)) := by
    have hKLg : 0 ≤ K * L / g := div_nonneg (mul_nonneg hK0 hL0) hgR.le
    have hY : (W ^ 2 + ‖v‖ ^ 2)⁻¹ * (K * L / g) ≤ (W ^ 2)⁻¹ * (K * L / g) :=
      mul_le_mul_of_nonneg_right hinvP hKLg
    have hfr : F * ‖x - y‖ * ((W ^ 2 + ‖v‖ ^ 2)⁻¹ * (K * L / g)) ≤ s2 * ((W ^ 2)⁻¹ * (K * L / g)) :=
      mul_le_mul hFr' hY (mul_nonneg hPi hKLg) hs2nn
    have h1 : F * ((W ^ 2 + ‖v‖ ^ 2)⁻¹ * (-(K * L * ‖x - y‖ / g))) ≤
        F * ((W ^ 2 + ‖v‖ ^ 2)⁻¹ * inner ℝ (‖x - y‖⁻¹ • (x - y)) (G x - G y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXd hPi) hF
    have e : F * ((W ^ 2 + ‖v‖ ^ 2)⁻¹ * (-(K * L * ‖x - y‖ / g))) =
        -(F * ‖x - y‖ * ((W ^ 2 + ‖v‖ ^ 2)⁻¹ * (K * L / g))) := by
      ring
    linarith
  -- the rank-one part, split according to `‖x‖ ≤ g`
  have hB : F * (2 * (‖v‖ * (K * L * ‖x - y‖ / (ε + ‖x‖))) / (W ^ 2 + ‖v‖ ^ 2) ^ 2 * ‖v‖) ≤
      2 * K * L * (s2 / W ^ 2) * (pairGain ε g W x v + 1 / g) := by
    have hc1 : 0 ≤ 2 * K * L := mul_nonneg (mul_nonneg (by norm_num) hK0) hL0
    have hc2 : 2 * K * L * (F * ‖x - y‖) ≤ 2 * K * L * s2 := mul_le_mul_of_nonneg_left hFr' hc1
    have hεx : 0 < ε + ‖x‖ := by linarith [norm_nonneg x]
    by_cases hxg : ‖x‖ ≤ g
    · have hpg : pairGain ε g W x v = ‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2)) := by
        unfold pairGain; rw [if_pos hxg]
      rw [hpg]
      have hA0 : 0 ≤ ‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg hεx.le hPpos.le)
      have eqB : F * (2 * (‖v‖ * (K * L * ‖x - y‖ / (ε + ‖x‖))) / (W ^ 2 + ‖v‖ ^ 2) ^ 2 * ‖v‖) =
          2 * K * L * (F * ‖x - y‖) * (‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2))) * (W ^ 2 + ‖v‖ ^ 2)⁻¹ := by
        field_simp
      rw [eqB]
      have hstep : 2 * K * L * (F * ‖x - y‖) * (‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2))) ≤
          2 * K * L * s2 * (‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2))) :=
        mul_le_mul_of_nonneg_right hc2 hA0
      have hchain := mul_le_mul hstep hinvP hPi (mul_nonneg (mul_nonneg hc1 hs2nn) hA0)
      have hfin : 2 * K * L * s2 * (‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2))) * (W ^ 2)⁻¹ =
          2 * K * L * (s2 / W ^ 2) * (‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2))) := by ring
      have hm : 0 ≤ 2 * K * L * (s2 / W ^ 2) :=
        mul_nonneg hc1 (div_nonneg hs2nn (sq_nonneg _))
      have hA1 : 2 * K * L * (s2 / W ^ 2) * (‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2))) ≤
          2 * K * L * (s2 / W ^ 2) * (‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2)) + 1 / g) :=
        mul_le_mul_of_nonneg_left (by linarith [one_div_nonneg.2 hgR.le]) hm
      linarith
    · have hpg : pairGain ε g W x v = 0 := by
        unfold pairGain; rw [if_neg hxg]
      rw [hpg, zero_add]
      have hgx : g < ‖x‖ := not_le.1 hxg
      have hq : ‖v‖ ^ 2 * (W ^ 2 + ‖v‖ ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hPpos]
        linarith [pow_pos hW0 2]
      have hq0 : 0 ≤ ‖v‖ ^ 2 * (W ^ 2 + ‖v‖ ^ 2)⁻¹ := mul_nonneg (sq_nonneg _) hPi
      have hinvg : (ε + ‖x‖)⁻¹ ≤ g⁻¹ := inv_anti₀ hgR (by linarith [norm_nonneg x])
      have ht2 : 0 ≤ (ε + ‖x‖)⁻¹ := inv_nonneg.2 hεx.le
      have eqB : F * (2 * (‖v‖ * (K * L * ‖x - y‖ / (ε + ‖x‖))) / (W ^ 2 + ‖v‖ ^ 2) ^ 2 * ‖v‖) =
          2 * K * L * (F * ‖x - y‖) * (‖v‖ ^ 2 * (W ^ 2 + ‖v‖ ^ 2)⁻¹) * (W ^ 2 + ‖v‖ ^ 2)⁻¹ * (ε + ‖x‖)⁻¹ := by
        field_simp
      rw [eqB]
      have s1 : 2 * K * L * (F * ‖x - y‖) * (‖v‖ ^ 2 * (W ^ 2 + ‖v‖ ^ 2)⁻¹) ≤ 2 * K * L * s2 * 1 :=
        mul_le_mul hc2 hq hq0 (mul_nonneg hc1 hs2nn)
      have s2' := mul_le_mul s1 hinvP hPi (mul_nonneg (mul_nonneg hc1 hs2nn) zero_le_one)
      have s3 := mul_le_mul s2' hinvg ht2 (mul_nonneg (mul_nonneg (mul_nonneg hc1 hs2nn) zero_le_one)
        (inv_nonneg.2 (pow_pos hW0 2).le))
      have hfin : 2 * K * L * s2 * 1 * (W ^ 2)⁻¹ * g⁻¹ = 2 * K * L * (s2 / W ^ 2) * (1 / g) := by
        field_simp
      linarith
  have hpg0 : 0 ≤ pairGain ε g W x v := by
    unfold pairGain
    split_ifs
    · exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith [norm_nonneg x]) hPpos.le)
    · exact le_rfl
  have hextra : s2 * (W ^ 2)⁻¹ * (K * L / g) ≤ 2 * K * L * (s2 / W ^ 2) * (pairGain ε g W x v + 1 / g) := by
    have hA1 : 0 ≤ K * L * (s2 / W ^ 2) * (1 / g) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK0 hL0) (div_nonneg hs2nn (sq_nonneg _))) (one_div_nonneg.2 hgR.le)
    have hA2 : 0 ≤ 2 * K * L * (s2 / W ^ 2) * pairGain ε g W x v :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hL0) (div_nonneg hs2nn (sq_nonneg _))) hpg0
    have e1 : s2 * (W ^ 2)⁻¹ * (K * L / g) = K * L * (s2 / W ^ 2) * (1 / g) := by
      field_simp
    have e2 : 2 * K * L * (s2 / W ^ 2) * (pairGain ε g W x v + 1 / g) =
        2 * K * L * (s2 / W ^ 2) * pairGain ε g W x v + 2 * K * L * (s2 / W ^ 2) * (1 / g) := by ring
    linarith
  rw [hT1]
  simp only [mul_add, mul_sub]
  ring_nf at hF1 hQY hB hT2 hextra ⊢
  linarith [hF1, hQY, hB, hT2, hextra]


end RepulsiveChaos.MixedSplit
