module

public import ChaosF.Section3.Proofs.MxPermC2
public import ChaosF.Section3.Proofs.MxPermA
public import ChaosF.Section3.Proofs.MxPermA3
public import ChaosF.Section3.Proofs.MxPermS
public import ChaosF.Section3.Proofs.MxBalC
public import ChaosF.Section3.Proofs.MxPermB
public import ChaosF.Section3.Proofs.MxPermB1
public import ChaosF.Section3.Proofs.MxG1F

/-! # Part F, Section 3: pointwise bounds for the material derivative of the box bound (FILE MxPermC4, prefix `mxc_d_`)

Helpers of `mxc_DHg_bound` (file MxPermC3):
* `mxc_d_kH2`, `mxc_d_clm`: the velocity Hessian as the second derivative, and derivatives of its evaluations;
* `mxc_d_pw_cont`, `mxc_d_kH_zero`, `mxc_d_x_zero`: vanishing of the `x`-derivative outside the support;
* `mxc_d_xbd`: the `x`-derivative term; `mxc_d_norm3`, `mxc_d_vbd`: the velocity-derivative term. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- The velocity Hessian of `w ↦ k(a,w)` is the second Fréchet derivative, evaluated at `![a', b']`. -/
lemma mxc_d_kH2 (k : Phase → ℝ) (a v a' b' : Pos) :
    mx_kH k a v a' b' = iteratedFDeriv ℝ 2 (fun w : Pos => k (a, w)) v ![a', b'] := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  rfl

/-- Derivative of an evaluation of a bilinear-valued map. -/
lemma mxc_d_clm {T : Pos → Pos →L[ℝ] Pos →L[ℝ] ℝ} {x : Pos} (hT : DifferentiableAt ℝ T x) (k l y : Pos) :
    fderiv ℝ (fun x' => T x' k l) x y = fderiv ℝ T x y k l := by
  have key : ∀ Λ : (Pos →L[ℝ] Pos →L[ℝ] ℝ) →L[ℝ] ℝ,
      fderiv ℝ (fun x' => Λ (T x')) x y = Λ (fderiv ℝ T x y) := by
    intro Λ
    have h := ((Λ.hasFDerivAt).comp x hT.hasFDerivAt).fderiv
    rw [show (fun x' => Λ (T x')) = Λ ∘ T from rfl, h]
    rfl
  exact key ((ContinuousLinearMap.apply ℝ ℝ l).comp (ContinuousLinearMap.apply ℝ (Pos →L[ℝ] ℝ) k))

/-- Continuity of the scale `pw` in the velocity. -/
lemma mxc_d_pw_cont (hh A0 bb W : ℝ) (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W) :
    Continuous (fun v : Pos => mx_pw hh A0 bb W v) := by
  unfold mx_pw
  have hX : ∀ w : Pos, 0 < (1 + ‖w‖ ^ 2) / (W ^ 2 + ‖w‖ ^ 2) := fun w => by positivity
  have hR : ∀ w : Pos, 0 < A0 + bb * ((1 + ‖w‖ ^ 2) / (W ^ 2 + ‖w‖ ^ 2)) ^ ((3 : ℝ) / 4) := fun w => by
    have := Real.rpow_pos_of_pos (hX w) ((3 : ℝ) / 4)
    positivity
  have hB : ∀ w : Pos, 0 < hh⁻¹ ^ 2 + (A0 + bb * ((1 + ‖w‖ ^ 2) / (W ^ 2 + ‖w‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹ ^ 2 :=
    fun w => by have := hR w; positivity
  have hXc : Continuous (fun w : Pos => (1 + ‖w‖ ^ 2) / (W ^ 2 + ‖w‖ ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun w => by positivity)
  have hRc : Continuous (fun w : Pos => ((1 + ‖w‖ ^ 2) / (W ^ 2 + ‖w‖ ^ 2)) ^ ((3 : ℝ) / 4)) :=
    hXc.rpow_const (fun _ => Or.inr (by norm_num))
  have hIc : Continuous (fun w : Pos => (A0 + bb * ((1 + ‖w‖ ^ 2) / (W ^ 2 + ‖w‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹) :=
    Continuous.inv₀ (continuous_const.add (continuous_const.mul hRc)) (fun w => (hR w).ne')
  have hBc : Continuous (fun w : Pos => hh⁻¹ ^ 2 + (A0 + bb * ((1 + ‖w‖ ^ 2) / (W ^ 2 + ‖w‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹ ^ 2) :=
    continuous_const.add (hIc.pow 2)
  exact continuous_const.mul (hBc.rpow_const (fun w => Or.inl (hB w).ne'))

/-- The velocity Hessian vanishes when the test function vanishes near the velocity. -/
lemma mxc_d_kH_zero (k : Phase → ℝ) (a v : Pos) (h : ∀ᶠ w in 𝓝 v, k (a, w) = 0) :
    mx_kH k a v = 0 := by
  have h1 : ∀ᶠ w in 𝓝 v, mx_kA k a w = 0 := h.eventually_nhds.mono fun w hw => by
    have e : (fun z => k (a, z)) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := hw
    unfold mx_kA
    rw [e.fderiv_eq]
    simp
  unfold mx_kH
  have e2 : (fun w => mx_kA k a w) =ᶠ[𝓝 v] fun _ => (0 : Pos →L[ℝ] ℝ) := h1
  rw [e2.fderiv_eq]
  simp

/-- The `x`-derivative of the velocity Hessian vanishes outside the support. -/
lemma mxc_d_x_zero (k : Phase → ℝ) (P : Pos → ℝ) (hP : Continuous P) (x v : Pos)
    (hz : ∀ x' w : Pos, 2 * P w ≤ ‖x'‖ → k (x', w) = 0) (hxv : 2 * P v < ‖x‖) :
    fderiv ℝ (fun x' => mx_kH k x' v) x = 0 := by
  have hx1 : ∀ᶠ x' in 𝓝 x, 2 * P v < ‖x'‖ :=
    (continuous_const.continuousAt.eventually_lt continuous_norm.continuousAt hxv)
  have hx2 : ∀ᶠ x' in 𝓝 x, mx_kH k x' v = 0 := by
    refine hx1.mono fun x' hx' => mxc_d_kH_zero k x' v ?_
    have hc : ContinuousAt (fun w => 2 * P w) v := (continuous_const.mul hP).continuousAt
    have hlt : ∀ᶠ w in 𝓝 v, 2 * P w < ‖x'‖ :=
      hc.eventually_lt continuous_const.continuousAt hx'
    exact hlt.mono fun w hw => hz x' w hw.le
  have e : (fun x' => mx_kH k x' v) =ᶠ[𝓝 x] fun _ => (0 : Pos →L[ℝ] Pos →L[ℝ] ℝ) := hx2
  rw [e.fderiv_eq]
  simp

/-- The velocity derivative of the Hessian, as the third derivative (value identity). -/
lemma mxc_d_v3 (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (a b V' k' l' : Pos) :
    fderiv ℝ (fun w => mx_kH k a w) b V' k' l' = iteratedFDeriv ℝ 3 (fun w : Pos => k (a, w)) b ![V', k', l'] := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun w : Pos => k (a, w)) := hk.comp (contDiff_const.prodMk contDiff_id)
  have hD : Differentiable ℝ (iteratedFDeriv ℝ 2 (fun w : Pos => k (a, w))) :=
    hf.differentiable_iteratedFDeriv (m := 2) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  have hT : DifferentiableAt ℝ (fun w => mx_kH k a w) b :=
    (((mx_kH_cd hk).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) b
  have hfun : (fun w => mx_kH k a w k' l') = fun w => iteratedFDeriv ℝ 2 (fun w' : Pos => k (a, w')) w ![k', l'] :=
    funext fun w => mxc_d_kH2 k a w k' l'
  rw [← mxc_d_clm hT k' l' V', hfun]
  have key : ∀ Λ : (Pos [×2]→L[ℝ] ℝ) →L[ℝ] ℝ, fderiv ℝ (fun w => Λ (iteratedFDeriv ℝ 2 (fun w' : Pos => k (a, w')) w)) b V' =
      Λ (fderiv ℝ (iteratedFDeriv ℝ 2 (fun w' : Pos => k (a, w'))) b V') := by
    intro Λ
    have h := ((Λ.hasFDerivAt).comp b (hD b).hasFDerivAt).fderiv
    rw [show (fun w => Λ (iteratedFDeriv ℝ 2 (fun w' : Pos => k (a, w')) w)) = Λ ∘ iteratedFDeriv ℝ 2 (fun w' : Pos => k (a, w')) from rfl, h]
    rfl
  exact key (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Pos) ℝ ![k', l'])

/-- The `x`-derivative of the velocity Hessian, bounded by `mx_gs_a4` (operator norm). -/
lemma mxc_d_xbd (M : ℕ) : ∃ C4 : ℝ, ∀ (vs W hh A0 bb ε s2 : ℝ) (x v y : Pos), 0 < W → W ≤ 1 → 0 ≤ vs →
    0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 → (‖x‖ ≤ 2 * mx_pw hh A0 bb W v → ‖y‖ ≤ 2 * ‖v‖) →
    ‖fderiv ℝ (fun x' => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x' v) x y‖ ≤
      C4 * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v *
        ((‖v‖ ^ 2 * mx_c W v / W ^ 2 / (ε + ‖x‖)) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) +
          mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) := by
  obtain ⟨C, hC⟩ := mx_gs_a4 M
  refine ⟨|C|, fun vs W hh A0 bb ε s2 x v y hW hW1 hvs hA hb hh0 hε hs2 hy => ?_⟩
  have hpw : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 8 * hh / ε by
      have : 0 ≤ 8 * hh / ε := by positivity
      linarith)
    linarith
  have hG0 : 0 ≤ mx_Gam vs W M v := (mx_Gam_pos hW hvs M v).le
  have hc0 : 0 ≤ mx_c W v := by unfold mx_c; positivity
  have hbr : 0 ≤ (‖v‖ ^ 2 * mx_c W v / W ^ 2 / (ε + ‖x‖)) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) +
      mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
    refine add_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
      (mul_nonneg (div_nonneg hc0 hpw.le) (by split_ifs <;> norm_num))
  set Y := (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v *
    ((‖v‖ ^ 2 * mx_c W v / W ^ 2 / (ε + ‖x‖)) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) +
      mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) with hYdef
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg (mul_nonneg hLg0 hs2) hG0) hbr
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) :=
    mx_gs_contDiff vs W M hh A0 bb ε s2 hW hW1 hvs hA hb hh0 hε
  have hT : DifferentiableAt ℝ (fun x' => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x' v) x :=
    (((mx_kH_cd hk).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
  have hCY : 0 ≤ |C| * Y := mul_nonneg (abs_nonneg C) hY0
  have hop : ∀ a b : Pos, ‖fderiv ℝ (fun x' => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x' v) x y a b‖
      ≤ |C| * Y * ‖a‖ * ‖b‖ := by
    intro a b
    by_cases hx : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
    · have hval : fderiv ℝ (fun x' => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x' v) x y a b =
          fderiv ℝ (fun x' => iteratedFDeriv ℝ 2 (fun w => mx_gs vs W M hh A0 bb ε s2 x' w) v ![a, b]) x y := by
        have hfun : (fun x' => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x' v a b) =
            fun x' => iteratedFDeriv ℝ 2 (fun w => mx_gs vs W M hh A0 bb ε s2 x' w) v ![a, b] :=
          funext fun x' => mxc_d_kH2 (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x' v a b
        rw [← mxc_d_clm hT a b y, hfun]
      have h4 := hC vs W hh A0 bb ε s2 x v y a b hW hW1 hvs hA hb hh0 hε hs2 (hy hx)
      rw [hval, Real.norm_eq_abs]
      have hnn : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * (ε) * 0 + Y * ‖a‖ * ‖b‖ :=
        by positivity
      calc |fderiv ℝ (fun x' => iteratedFDeriv ℝ 2 (fun w => mx_gs vs W M hh A0 bb ε s2 x' w) v ![a, b]) x y|
          ≤ C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v *
            ((‖v‖ ^ 2 * mx_c W v / W ^ 2 / (ε + ‖x‖)) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) +
              mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) * ‖a‖ * ‖b‖ := h4
        _ = C * Y * ‖a‖ * ‖b‖ := by rw [hYdef]; ring
        _ ≤ |C| * Y * ‖a‖ * ‖b‖ := by
          have := mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hY0 (mul_nonneg (norm_nonneg a) (norm_nonneg b)))
          linarith
    · have hxv : 2 * mx_pw hh A0 bb W v < ‖x‖ := not_le.mp hx
      have hz : ∀ x' w : Pos, 2 * mx_pw hh A0 bb W w ≤ ‖x'‖ →
          mx_gs vs W M hh A0 bb ε s2 x' w = 0 := fun x' w h =>
        mx_gs_zero vs W M hh A0 bb ε s2 hW hA hb hh0 x' w h
      have hzero := mxc_d_x_zero (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2)
        (fun w => mx_pw hh A0 bb W w) (mxc_d_pw_cont hh A0 bb W hh0 hA hb hW) x v (fun x' w h => hz x' w h) hxv
      have h0 : fderiv ℝ (fun x' => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x' v) x y a b = 0 := by
        rw [hzero]
        simp
      rw [h0, norm_zero]
      exact mul_nonneg (mul_nonneg hCY (norm_nonneg a)) (norm_nonneg b)
  exact (ContinuousLinearMap.opNorm_le_bound₂ _ hCY hop).trans_eq (by rw [hYdef]; ring)

/-- The velocity derivative of the Hessian, bounded by `mx_gs_a1` with `m = 3`. -/
lemma mxc_d_vbd (M : ℕ) : ∃ C5 : ℝ, ∀ (vs W hh A0 bb ε s2 : ℝ) (a b V' k l : Pos), 0 < W → W ≤ 1 → 0 ≤ vs →
    0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    |fderiv ℝ (fun w => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) a w) b V' k l| ≤
      C5 * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M b * (mx_c W b) ^ 2 *
        (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then 1 else 0) * ‖V'‖ * ‖k‖ * ‖l‖ := by
  obtain ⟨G, hG⟩ := mx_gs_a1 M
  refine ⟨|G|, fun vs W hh A0 bb ε s2 a b V' k l hW hW1 hvs hA hb hh0 hε hs2 => ?_⟩
  have hK : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) :=
    mx_gs_contDiff vs W M hh A0 bb ε s2 hW hW1 hvs hA hb hh0 hε
  rw [mxc_d_v3 _ hK a b V' k l]
  have hc0 : 0 ≤ mx_c W b := by unfold mx_c; positivity
  have h3 := hG vs W hh A0 bb ε s2 a b 3 hW hW1 hvs hA hb hh0 hε hs2 (by norm_num)
  rw [show (3 : ℕ) + 1 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc0] at h3
  set X := (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M b * (mx_c W b) ^ 2 *
    (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then 1 else 0) with hX
  have hX0 : 0 ≤ X := by
    have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 8 * hh / ε by
        have : 0 ≤ 8 * hh / ε := by positivity
        linarith)
      linarith
    rw [hX]
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLg0 hs2) (mx_Gam_pos hW hvs M b).le)
      (by positivity)) ?_
    split_ifs <;> norm_num
  have hG' : ‖iteratedFDeriv ℝ 3 (fun w : Pos => mx_gs vs W M hh A0 bb ε s2 a w) b‖ ≤ |G| * X := by
    refine h3.trans ?_
    have e : G * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M b * (mx_c W b) ^ 2 *
        (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then 1 else 0) = G * X := by rw [hX]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_abs_self G) hX0
  have hmul : ‖iteratedFDeriv ℝ 3 (fun w : Pos => mx_gs vs W M hh A0 bb ε s2 a w) b ![V', k, l]‖ ≤
      ‖iteratedFDeriv ℝ 3 (fun w : Pos => mx_gs vs W M hh A0 bb ε s2 a w) b‖ * (‖V'‖ * ‖k‖ * ‖l‖) := by
    have := (iteratedFDeriv ℝ 3 (fun w : Pos => mx_gs vs W M hh A0 bb ε s2 a w) b).le_opNorm ![V', k, l]
    simpa [Fin.prod_univ_three, mul_assoc] using this
  rw [← Real.norm_eq_abs]
  calc ‖iteratedFDeriv ℝ 3 (fun w : Pos => mx_gs vs W M hh A0 bb ε s2 a w) b ![V', k, l]‖
      ≤ ‖iteratedFDeriv ℝ 3 (fun w : Pos => mx_gs vs W M hh A0 bb ε s2 a w) b‖ * (‖V'‖ * ‖k‖ * ‖l‖) := hmul
    _ ≤ (|G| * X) * (‖V'‖ * ‖k‖ * ‖l‖) :=
        mul_le_mul_of_nonneg_right hG' (by positivity)
    _ = |G| * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M b * (mx_c W b) ^ 2 *
        (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then 1 else 0) * ‖V'‖ * ‖k‖ * ‖l‖ := by rw [hX]; ring

/-- One source: the material derivative term of `mx_fam`, bounded by the weighted quantities `qs/W²` and `s²/(hh W²)`. -/
lemma mxc_d_src (M : ℕ) (CE : ℝ) (hCE : 0 ≤ CE) : ∃ K0 : ℝ, 0 ≤ K0 ∧
    ∀ (vs W hh A0 bb ε s2 L : ℝ) (xr vr e V' : Pos), 0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh →
      0 < ε → 0 ≤ s2 → hh ≤ W ^ 2 → 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb →
      1 + Real.log (1 + 8 * hh / ε) ≤ L → ‖V'‖ ≤ CE → (‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr → ‖e‖ ≤ ‖vr‖) →
      ‖fderiv ℝ (fun x => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x vr) xr (vr - e) -
        fderiv ℝ (fun v => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) xr v) vr V'‖ ≤
      K0 * L * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2 +
        s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) := by
  obtain ⟨C4, hC4⟩ := mxc_d_xbd M
  obtain ⟨C5, hC5⟩ := mxc_d_vbd M
  refine ⟨|C4| + |C5| * CE, add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hCE),
    fun vs W hh A0 bb ε s2 L xr vr e V' hW hW1 hvs hA hb hh0 hε hs2 hhW hbb hL hV' hpre => ?_⟩
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 8 * hh / ε by
      have : 0 ≤ 8 * hh / ε := by positivity
      linarith)
    linarith
  have hL0 : 0 ≤ L := le_trans hLg0 hL
  have hpw : 0 < mx_pw hh A0 bb W vr := mx_pw_pos hh A0 bb W hh0 hA hb hW vr
  have hc0 : 0 ≤ mx_c W vr := by unfold mx_c; positivity
  have hG0 : 0 ≤ mx_Gam vs W M vr := (mx_Gam_pos hW hvs M vr).le
  have hcW : mx_c W vr ≤ 1 / W ^ 2 := by
    unfold mx_c
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith [sq_nonneg ‖vr‖])
  have hc2 : (mx_c W vr) ^ 2 ≤ 1 / (hh * W ^ 2) := by
    have h1 : (mx_c W vr) ^ 2 ≤ (1 / W ^ 2) ^ 2 := pow_le_pow_left₀ hc0 hcW 2
    have h2 : (1 / W ^ 2) ^ 2 ≤ 1 / (hh * W ^ 2) := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hhW (sq_nonneg W)]
    exact h1.trans h2
  have hcpw : mx_c W vr / mx_pw hh A0 bb W vr ≤ 1 / (hh * W ^ 2) :=
    mxb_cpw hh A0 bb W hh0 hW hA hb hbb vr
  have hw : C4 * (1 + Real.log (1 + 8 * hh / ε)) ≤ |C4| * L :=
    (mul_le_mul_of_nonneg_right (le_abs_self C4) hLg0).trans (mul_le_mul_of_nonneg_left hL (abs_nonneg C4))
  have hw0 : 0 ≤ |C4| * L := mul_nonneg (abs_nonneg C4) hL0
  have hind1 : (0 : ℝ) ≤ (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) := by split_ifs <;> norm_num
  have hind2 : (0 : ℝ) ≤ (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) := by split_ifs <;> norm_num
  -- the first term
  have hy : ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr → ‖vr - e‖ ≤ 2 * ‖vr‖ := fun h => by
    have h1 := hpre h
    have h2 := norm_sub_le vr e
    linarith
  have hT1 := hC4 vs W hh A0 bb ε s2 xr vr (vr - e) hW hW1 hvs hA hb hh0 hε hs2 hy
  -- the second term
  have hZ0 : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * (mx_c W vr) ^ 2 *
      (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) * ‖V'‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLg0 hs2) hG0) (sq_nonneg _)) hind2) (norm_nonneg _)
  have hT2 : ‖fderiv ℝ (fun v => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) xr v) vr V'‖ ≤
      |C5| * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * (mx_c W vr) ^ 2 *
        (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) * ‖V'‖) := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg (abs_nonneg _) hZ0) (fun k l => ?_)
    have hv := hC5 vs W hh A0 bb ε s2 xr vr V' k l hW hW1 hvs hA hb hh0 hε hs2
    rw [Real.norm_eq_abs]
    calc _ ≤ C5 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * (mx_c W vr) ^ 2 *
          (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) * ‖V'‖) * ‖k‖ * ‖l‖ := by
          refine hv.trans (le_of_eq ?_)
          ring
      _ ≤ |C5| * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * (mx_c W vr) ^ 2 *
          (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) * ‖V'‖) * ‖k‖ * ‖l‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg k)) (norm_nonneg l)
          exact mul_le_mul_of_nonneg_right (le_abs_self C5) hZ0
      _ = _ := by ring
  -- bound of the second term by the counts
  have hQ0 : 0 ≤ s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) :=
    mul_nonneg (mul_nonneg hs2 hG0) hind2
  have hZb : (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * (mx_c W vr) ^ 2 *
      (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) * ‖V'‖ ≤
      L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) *
        (1 / (hh * W ^ 2)) * CE := by
    have a1 : (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) ≤
        L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) :=
      mul_le_mul_of_nonneg_right hL hQ0
    have a2 : (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) *
        (mx_c W vr) ^ 2 ≤ L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) *
        (1 / (hh * W ^ 2)) :=
      mul_le_mul a1 hc2 (sq_nonneg _) (mul_nonneg hL0 hQ0)
    have a3 := mul_le_mul_of_nonneg_right a2 (norm_nonneg V')
    calc _ = (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) *
          (mx_c W vr) ^ 2 * ‖V'‖ := by ring
      _ ≤ L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) *
          (1 / (hh * W ^ 2)) * ‖V'‖ := a3
      _ ≤ _ := mul_le_mul_of_nonneg_left hV' (mul_nonneg (mul_nonneg hL0 hQ0) (by positivity))
  -- assembly
  have hn := norm_sub_le (fderiv ℝ (fun x => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x vr) xr (vr - e))
    (fderiv ℝ (fun v => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) xr v) vr V')
  have hP1n : 0 ≤ s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
      (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2 :=
    div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs2 hG0) (sq_nonneg _)) hc0)
      (by positivity)) (by split_ifs <;> norm_num)) (sq_nonneg W)
  have hP2n : 0 ≤ s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2) :=
    div_nonneg hQ0 (by positivity)
  -- the first term: split the bracket
  have hT1b : ‖fderiv ℝ (fun x => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) x vr) xr (vr - e)‖ ≤
      |C4| * L * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2) +
        |C4| * L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) := by
    have e1 : C4 * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr *
        ((‖vr‖ ^ 2 * mx_c W vr / W ^ 2 / (ε + ‖xr‖)) * (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) +
          mx_c W vr / mx_pw hh A0 bb W vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) =
        C4 * (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2) +
        C4 * (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr *
          (mx_c W vr / mx_pw hh A0 bb W vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0))) := by ring
    have hX2 : 0 ≤ s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) := hQ0
    have hB : s2 * mx_Gam vs W M vr * (mx_c W vr / mx_pw hh A0 bb W vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) ≤
        s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2) := by
      have := mul_le_mul_of_nonneg_left hcpw hX2
      calc _ = (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) *
            (mx_c W vr / mx_pw hh A0 bb W vr) := by ring
        _ ≤ (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) * (1 / (hh * W ^ 2)) := this
        _ = _ := by ring
    have hBn : 0 ≤ s2 * mx_Gam vs W M vr * (mx_c W vr / mx_pw hh A0 bb W vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) :=
      mul_nonneg (mul_nonneg hs2 hG0) (mul_nonneg (div_nonneg hc0 hpw.le) hind2)
    have hCa : C4 * (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2) ≤
        |C4| * L * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2) :=
      mul_le_mul_of_nonneg_right hw hP1n
    have hCb : C4 * (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr *
          (mx_c W vr / mx_pw hh A0 bb W vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0))) ≤
        |C4| * L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) :=
      (mul_le_mul_of_nonneg_right hw hBn).trans (mul_le_mul_of_nonneg_left hB hw0)
    have hT1' := hT1
    rw [e1] at hT1'
    linarith
  -- the second term
  have hT2b : ‖fderiv ℝ (fun v => mx_kH (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) xr v) vr V'‖ ≤
      |C5| * (L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) * CE) := by
    refine hT2.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C5))
    refine hZb.trans (le_of_eq ?_)
    ring
  have hL1 : 0 ≤ |C4| * L := hw0
  have hfin : |C4| * L * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2) +
        |C4| * L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) +
      |C5| * (L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) * CE) ≤
      (|C4| + |C5| * CE) * L * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2 +
        s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) := by
    have hx : 0 ≤ |C5| * CE * (L * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2)) :=
      mul_nonneg (mul_nonneg (abs_nonneg C5) hCE) (mul_nonneg hL0 hP1n)
    have e2 : (|C4| + |C5| * CE) * L * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2 +
        s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) =
        |C4| * L * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2) +
        |C4| * L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) +
        |C5| * (L * (s2 * mx_Gam vs W M vr * (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) / (hh * W ^ 2)) * CE) +
        |C5| * CE * (L * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
          (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / W ^ 2)) := by ring
    rw [e2]
    linarith
  linarith [hn, hT1b, hT2b, hfin]

end ChaosF.Proofs
