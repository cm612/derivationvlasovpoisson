module
public import RepulsiveChaos.Blocks.Scaling.Score.Regularity
public import RepulsiveChaos.Blocks.Scaling.Gradient

@[expose] public section
namespace RepulsiveChaos.ScoreSplit
open MeasureTheory Set

/-- (SC15) The scales for `N ≥ 1`, `0 ≤ δ ≤ 1/100`: `0 < c`, `0 < W`, `W ≤ 1`, `c/W ≤ 1`, `blockH N ≤ 1`. -/
theorem scales_le_one (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/100) (N : ℕ) (hN : 1 ≤ N) :
    0 < coreRadius δ N ∧ 0 < bumpW δ N ∧ bumpW δ N ≤ 1 ∧ coreRadius δ N / bumpW δ N ≤ 1 ∧ blockH N ≤ 1 := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hc : 0 < coreRadius δ N := Real.rpow_pos_of_pos hN0 _
  have hW : 0 < bumpW δ N := Real.rpow_pos_of_pos hN0 _
  have hW1 : bumpW δ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hcW : coreRadius δ N / bumpW δ N ≤ 1 := by
    unfold coreRadius bumpW
    rw [← Real.rpow_sub hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hH : blockH N ≤ 1 := by
    unfold blockH spacingD
    exact Real.sqrt_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num))
  exact ⟨hc, hW, hW1, hcW, hH⟩

/-- (SC7) `velGrad g₀ u z = W⁻¹ • s(τ u, physPt z)`, for `τ u` in the padded window. -/
theorem velGrad_g0 {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) {c W t₀ : ℝ} (hW : 0 < W)
    {u : ℝ} (hu : tau c W t₀ u ∈ paddedWindow T pad) (z : Phase) :
    velGrad (g0 c W t₀ f) u z = W⁻¹ • score f (tau c W t₀ u) (physPt c W z) := by
  set φ : Pos → ℝ := fun w => Real.log (f (tau c W t₀ u) (c • z.1, w)) with hφ
  have hW0 : W ≠ 0 := hW.ne'
  have A : gradient (fun v : Pos => -(W^2)⁻¹ * φ (W • v)) z.2
      = -(W^2)⁻¹ • gradient (fun v : Pos => φ (W • v)) z.2 :=
    rs_grad_const_mul _ (fun w => φ (W • w)) _
  have B : gradient (fun v : Pos => φ (W • v)) z.2 = W • gradient φ (W • z.2) :=
    rs_grad_comp_smul φ W hW0 z.2
  have hS : score f (tau c W t₀ u) (physPt c W z) = -gradient φ (W • z.2) := rfl
  show gradient (fun v : Pos => -(W^2)⁻¹ * φ (W • v)) z.2 = _
  rw [A, B, hS, smul_smul, show -(W^2)⁻¹ * W = -W⁻¹ by field_simp, neg_smul, smul_neg]

/-- The phase-slice of the score is `C³` for `t` in the padded window. -/
theorem score_contDiff_slice {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : ContDiff ℝ 3 (score f t) := by
  have h := outer_score_smooth hf
  have hc : ContDiff ℝ 3 (fun y : Phase => ((t, y) : ℝ × Phase)) := contDiff_const.prodMk contDiff_id
  have hm : ContDiffOn ℝ 3 (fun y : Phase => score f t y) univ :=
    h.comp hc.contDiffOn (fun y _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp hm

/-- (SC8)(i) `velHess g₀ u z = scoreHess f (τ u, physPt z)`. -/
theorem velHess_g0_eq {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) {c W t₀ : ℝ}
    (hW : 0 < W) {u : ℝ} (hu : tau c W t₀ u ∈ paddedWindow T pad) (z : Phase) :
    velHess (g0 c W t₀ f) u z = scoreHess f (tau c W t₀ u, physPt c W z) := by
  have hS := score_contDiff_slice hf hu
  have hW0 : W ≠ 0 := hW.ne'
  have hD := ((hS.differentiable (by norm_num)) (physPt c W z)).hasFDerivAt
  have hL : HasFDerivAt (fun v : Pos => ((c • z.1, W • v) : Phase))
      ((0 : Pos →L[ℝ] Pos).prod (W • ContinuousLinearMap.id ℝ Pos)) z.2 :=
    (hasFDerivAt_const (c • z.1) z.2).prodMk ((hasFDerivAt_id z.2).const_smul W)
  have hC := hD.comp z.2 hL
  have hG : HasFDerivAt (fun v : Pos => W⁻¹ • score f (tau c W t₀ u) (c • z.1, W • v))
      (W⁻¹ • (fderiv ℝ (score f (tau c W t₀ u)) (physPt c W z)).comp
        ((0 : Pos →L[ℝ] Pos).prod (W • ContinuousLinearMap.id ℝ Pos))) z.2 := hC.const_smul W⁻¹
  have hfun : (fun v : Pos => velGrad (g0 c W t₀ f) u (z.1, v))
      = fun v : Pos => W⁻¹ • score f (tau c W t₀ u) (c • z.1, W • v) :=
    funext fun v => velGrad_g0 hf hW hu (z.1, v)
  have hk : ∀ (D : Phase →L[ℝ] Pos) (h : Pos), W⁻¹ • D ((0 : Pos), W • h) = D ((0 : Pos), h) := by
    intro D h
    rw [show ((0 : Pos), W • h) = W • ((0 : Pos), h) by simp, map_smul, smul_smul,
      inv_mul_cancel₀ hW0, one_smul]
  unfold velHess
  rw [hfun, hG.fderiv]
  refine ContinuousLinearMap.ext fun h => ?_
  simpa [scoreHess] using hk (fderiv ℝ (score f (tau c W t₀ u)) (physPt c W z)) h

/-- (SC8)(ii) The `v`-derivative of `velHess g₀`. -/
theorem velHess_g0_dv {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) {c W t₀ : ℝ}
    (hW : 0 < W) {u : ℝ} (hu : tau c W t₀ u ∈ paddedWindow T pad) (z : Phase) :
    fderiv ℝ (fun v => velHess (g0 c W t₀ f) u (z.1, v)) z.2 =
      W • fderiv ℝ (fun w : Pos => scoreHess f (tau c W t₀ u, ((physPt c W z).1, w))) (physPt c W z).2 := by
  have hS := score_contDiff_slice hf hu
  set G : Pos → (Pos →L[ℝ] Pos) := fun w => scoreHess f (tau c W t₀ u, (c • z.1, w)) with hGdef
  have hD2 : ContDiff ℝ 2 (fderiv ℝ (score f (tau c W t₀ u))) := hS.fderiv_right (m := 2) (by norm_num)
  have hA : ContDiff ℝ 2 (fun w : Pos => fderiv ℝ (score f (tau c W t₀ u)) (c • z.1, w)) :=
    hD2.comp (contDiff_const.prodMk contDiff_id)
  have hGc : ContDiff ℝ 2 G :=
    hA.clm_comp (contDiff_const (c := (ContinuousLinearMap.inr ℝ Pos Pos)))
  have hGd : Differentiable ℝ G := hGc.differentiable (by norm_num)
  have hfun : (fun v : Pos => velHess (g0 c W t₀ f) u (z.1, v)) = fun v => G (W • v) := by
    funext v
    rw [velHess_g0_eq hf hW hu]
    rfl
  have hL2 : HasFDerivAt (fun v : Pos => W • v) (W • ContinuousLinearMap.id ℝ Pos) z.2 :=
    (hasFDerivAt_id z.2).const_smul W
  have hC2 : HasFDerivAt (fun v : Pos => G (W • v))
      ((fderiv ℝ G (W • z.2)).comp (W • ContinuousLinearMap.id ℝ Pos)) z.2 :=
    ((hGd (W • z.2)).hasFDerivAt).comp z.2 hL2
  rw [hfun, hC2.fderiv]
  refine ContinuousLinearMap.ext fun h => ?_
  simp [map_smul]
  rfl

/-- (SC8)(iii) The `x`-derivative of `velGrad g₀`. -/
theorem velGrad_g0_dx {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) {c W t₀ : ℝ}
    (hW : 0 < W) {u : ℝ} (hu : tau c W t₀ u ∈ paddedWindow T pad) (z : Phase) :
    fderiv ℝ (fun x => velGrad (g0 c W t₀ f) u (x, z.2)) z.1 =
      (c / W) • fderiv ℝ (fun x : Pos => score f (tau c W t₀ u) (x, (physPt c W z).2)) (physPt c W z).1 := by
  have hS := score_contDiff_slice hf hu
  set H : Pos → Pos := fun w => score f (tau c W t₀ u) (w, W • z.2) with hHdef
  have hHc : ContDiff ℝ 3 H := hS.comp (contDiff_id.prodMk contDiff_const)
  have hHd : Differentiable ℝ H := hHc.differentiable (by norm_num)
  have hfun : (fun x => velGrad (g0 c W t₀ f) u (x, z.2)) = fun x => W⁻¹ • H (c • x) := by
    funext x
    rw [velGrad_g0 hf hW hu (x, z.2)]
    rfl
  have hcs : HasFDerivAt (fun x : Pos => c • x) (c • ContinuousLinearMap.id ℝ Pos) z.1 :=
    (hasFDerivAt_id z.1).const_smul c
  have hC := ((hHd (c • z.1)).hasFDerivAt).comp z.1 hcs
  have hG : HasFDerivAt (fun x : Pos => W⁻¹ • H (c • x))
      (W⁻¹ • (fderiv ℝ H (c • z.1)).comp (c • ContinuousLinearMap.id ℝ Pos)) z.1 := hC.const_smul W⁻¹
  have hk : ∀ (D : Pos →L[ℝ] Pos) (h : Pos), W⁻¹ • D (c • h) = (c / W) • D h := by
    intro D h
    rw [map_smul, smul_smul]
    congr 1
    ring
  rw [hfun, hG.fderiv]
  refine ContinuousLinearMap.ext fun h => ?_
  exact hk (fderiv ℝ H (c • z.1)) h

/-- (SC8)(iv) The `(t,z)`-derivative of `velHess g₀` along `(1,(z.2,0))`. -/
theorem velHess_g0_dt {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f) {c W t₀ : ℝ}
    (hc : 0 < c) (hW : 0 < W) {u : ℝ} (hu : tau c W t₀ u ∈ paddedWindow T pad) (z : Phase) :
    fderiv ℝ (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) (u, z) (1, (z.2, 0)) =
      (c / W) • fderiv ℝ (scoreHess f) (tau c W t₀ u, physPt c W z) (1, ((physPt c W z).2, 0)) := by
  have hW0 : W ≠ 0 := hW.ne'
  set U : Set (ℝ × Phase) := paddedWindow T pad ×ˢ (univ : Set Phase) with hUdef
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hSj : ContDiffOn ℝ 3 (fun p : ℝ × Phase => score f p.1 p.2) U := outer_score_smooth hf
  set Sj : ℝ × Phase → Pos := fun p => score f p.1 p.2 with hSjdef
  have hDsj : ∀ q ∈ U, DifferentiableAt ℝ (fderiv ℝ Sj) q := fun q hq =>
    ((hSj.contDiffAt (hUo.mem_nhds hq)).fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)
  set K : Pos →L[ℝ] (ℝ × Phase) :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos) with hKdef
  have hSH : ∀ q ∈ U, scoreHess f q = (fderiv ℝ Sj q).comp K := by
    intro q hq
    obtain ⟨t, y⟩ := q
    have hline : HasFDerivAt (fun w : Phase => ((t, w) : ℝ × Phase))
        (ContinuousLinearMap.inr ℝ ℝ Phase) y := by
      refine ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)).congr_fderiv ?_
      ext w <;> simp
    have hSjd : DifferentiableAt ℝ Sj (t, y) :=
      (hSj.contDiffAt (hUo.mem_nhds hq)).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (score f t) ((fderiv ℝ Sj (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)) y :=
      (hSjd.hasFDerivAt).comp y hline
    show (fderiv ℝ (score f t) y).comp (ContinuousLinearMap.inr ℝ Pos Pos) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_assoc]
  -- the family of second-order operators
  set F : ℝ × Phase → (Pos →L[ℝ] Pos) := fun q => (fderiv ℝ Sj q).comp K with hFdef
  have hFd : ∀ q ∈ U, HasFDerivAt F
      (((ContinuousLinearMap.compL ℝ Pos (ℝ × Phase) Pos).flip K).comp (fderiv ℝ (fderiv ℝ Sj) q)) q := by
    intro q hq
    have h1 := (hDsj q hq).hasFDerivAt.clm_comp (hasFDerivAt_const K q)
    convert h1 using 1
    simp
  -- the affine change of variables
  have hτd : HasDerivAt (fun s : ℝ => t₀ + c * s / W) (c / W) u := by
    have h : HasDerivAt (fun s : ℝ => c * s / W) (c / W) u := by
      have := ((hasDerivAt_id' u).const_mul c).div_const W
      simpa using this
    exact h.const_add t₀
  have hτ : HasFDerivAt (fun y : ℝ × Phase => tau c W t₀ y.1)
      ((c / W) • ContinuousLinearMap.fst ℝ ℝ (Phase)) (u, z) := by
    have h := hτd.hasFDerivAt.comp (u, z) (ContinuousLinearMap.fst ℝ ℝ Phase).hasFDerivAt
    refine h.congr_fderiv ?_
    ext d <;> simp
  have hs : HasFDerivAt (fun y : ℝ × Phase => y.2) (ContinuousLinearMap.snd ℝ ℝ Phase) (u, z) :=
    hasFDerivAt_snd
  set Lℓ : ℝ × Phase →L[ℝ] (ℝ × Phase) :=
    ((c / W) • ContinuousLinearMap.fst ℝ ℝ Phase).prod
      ((c • (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ ℝ Phase)).prod
        (W • (ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ ℝ Phase))) with hLdef
  have hℓ : HasFDerivAt (fun y : ℝ × Phase => (tau c W t₀ y.1, physPt c W y.2)) Lℓ (u, z) :=
    hτ.prodMk (((hs.fst).const_smul c).prodMk (hs.snd.const_smul W))
  have hcW : c / W * W = c := div_mul_cancel₀ c hW0
  have hLd : Lℓ (1, (z.2, 0)) = (c / W) • (1, ((physPt c W z).2, 0)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [hLdef]
    · simp [hLdef, physPt, smul_smul, hcW]
    · simp [hLdef, physPt]
  have hV : IsOpen {y : ℝ × Phase | tau c W t₀ y.1 ∈ paddedWindow T pad} :=
    isOpen_Ioo.preimage (by unfold tau; fun_prop)
  have hUq : (tau c W t₀ u, physPt c W z) ∈ U := ⟨hu, mem_univ _⟩
  have hEq : (fun y : ℝ × Phase => velHess (g0 c W t₀ f) y.1 y.2) =ᶠ[nhds (u, z)]
      (fun y : ℝ × Phase => F (tau c W t₀ y.1, physPt c W y.2)) := by
    filter_upwards [hV.mem_nhds hu] with y hy
    rw [velHess_g0_eq hf hW hy]
    exact hSH _ ⟨hy, mem_univ _⟩
  have hSHeq : scoreHess f =ᶠ[nhds (tau c W t₀ u, physPt c W z)] F := by
    filter_upwards [hUo.mem_nhds hUq] with q hq
    exact hSH q hq
  rw [hEq.fderiv_eq]
  show fderiv ℝ (F ∘ fun y : ℝ × Phase => (tau c W t₀ y.1, physPt c W y.2)) (u, z) (1, (z.2, 0)) = _
  rw [((hFd _ hUq).comp (u, z) hℓ).fderiv, hSHeq.fderiv_eq, (hFd _ hUq).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  rw [hLd, map_smul, ContinuousLinearMap.smul_comp]

/-- (SC9) Bounds from `field_score_derivatives` (`j = 0,1,2`). -/
theorem score_derivative_bounds {T pad C c' : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c' f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Phase) :
    ‖E f t y.1‖ ≤ C ∧ ‖scoreHess f (t, y)‖ ≤ C ∧
    ‖fderiv ℝ (fun x : Pos => score f t (x, y.2)) y.1‖ ≤ C ∧
    ‖fderiv ℝ (fun w : Pos => scoreHess f (t, (y.1, w))) y.2‖ ≤ C := by
  have hS := score_contDiff_slice hf ht
  have hC0 : 0 ≤ C := hf.C_pos.le
  have d0 := hf.field_score_derivatives t ht y 0 (by norm_num)
  have d1 := hf.field_score_derivatives t ht y 1 (by norm_num)
  have d2 := hf.field_score_derivatives t ht y 2 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at d0
  have hE : ‖E f t y.1‖ ≤ C := by linarith [norm_nonneg (score f t y)]
  have hS1 : ‖iteratedFDeriv ℝ 1 (score f t) y‖ ≤ C := by
    linarith [norm_nonneg (iteratedFDeriv ℝ 1 (E f t) y.1)]
  have hS2 : ‖iteratedFDeriv ℝ 2 (score f t) y‖ ≤ C := by
    linarith [norm_nonneg (iteratedFDeriv ℝ 2 (E f t) y.1)]
  have hd1 : ‖fderiv ℝ (score f t) y‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one]; exact hS1
  have hd2 : ‖fderiv ℝ (fderiv ℝ (score f t)) y‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hS2
  refine ⟨hE, ?_, ?_, ?_⟩
  · -- ‖scoreHess f (t,y)‖ ≤ ‖fderiv score y‖
    show ‖(fderiv ℝ (score f t) y).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤ C
    calc ‖(fderiv ℝ (score f t) y).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (score f t) y‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (score f t) y‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos) (norm_nonneg _)
      _ ≤ C := by rw [mul_one]; exact hd1
  · -- x-slice derivative
    have hL : HasFDerivAt (fun x : Pos => ((x, y.2) : Phase)) (ContinuousLinearMap.inl ℝ Pos Pos) y.1 := by
      refine ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)).congr_fderiv ?_
      ext v <;> simp
    have hSd : HasFDerivAt (score f t) (fderiv ℝ (score f t) y)
        ((fun x : Pos => ((x, y.2) : Phase)) y.1) :=
      (hS.differentiable (by norm_num) y).hasFDerivAt
    have hcomp : HasFDerivAt (score f t ∘ fun x : Pos => ((x, y.2) : Phase))
        ((fderiv ℝ (score f t) y).comp (ContinuousLinearMap.inl ℝ Pos Pos)) y.1 :=
      HasFDerivAt.comp (f := fun x : Pos => ((x, y.2) : Phase)) y.1 hSd hL
    rw [show (fun x : Pos => score f t (x, y.2)) = score f t ∘ fun x : Pos => ((x, y.2) : Phase) from rfl,
      hcomp.fderiv]
    calc ‖(fderiv ℝ (score f t) y).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (score f t) y‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (score f t) y‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos) (norm_nonneg _)
      _ ≤ C := by rw [mul_one]; exact hd1
  · -- w-slice derivative of scoreHess
    have hpair : HasFDerivAt (fun w : Pos => ((y.1, w) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) y.2 := by
      refine ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id y.2)).congr_fderiv ?_
      ext v <;> simp
    have hD2 : DifferentiableAt ℝ (fderiv ℝ (score f t)) y :=
      ((hS.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) y
    have hHd : HasFDerivAt (fun w : Pos => fderiv ℝ (score f t) (y.1, w))
        ((fderiv ℝ (fderiv ℝ (score f t)) y).comp (ContinuousLinearMap.inr ℝ Pos Pos)) y.2 :=
      hD2.hasFDerivAt.comp y.2 hpair
    have hG := hHd.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ Pos Pos) y.2)
    have hfun : (fun w : Pos => scoreHess f (t, (y.1, w)))
        = fun w => (fderiv ℝ (score f t) (y.1, w)).comp (ContinuousLinearMap.inr ℝ Pos Pos) := rfl
    rw [hfun, hG.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hC0 (fun h => ?_)
    simp
    have hnorm0 : ‖((0 : Pos), h)‖ ≤ ‖h‖ := by
      simpa using ((ContinuousLinearMap.inr ℝ Pos Pos).le_opNorm h).trans
        (mul_le_of_le_one_left (norm_nonneg h) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos))
    calc ‖(fderiv ℝ (fderiv ℝ (score f t)) y) (0, h) ∘SL ContinuousLinearMap.inr ℝ Pos Pos‖
        ≤ ‖(fderiv ℝ (fderiv ℝ (score f t)) y) (0, h)‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(fderiv ℝ (fderiv ℝ (score f t)) y) (0, h)‖ := mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)
      _ ≤ ‖fderiv ℝ (fderiv ℝ (score f t)) y‖ * ‖((0 : Pos), h)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖h‖ := mul_le_mul hd2 hnorm0 (norm_nonneg _) hC0

end RepulsiveChaos.ScoreSplit
