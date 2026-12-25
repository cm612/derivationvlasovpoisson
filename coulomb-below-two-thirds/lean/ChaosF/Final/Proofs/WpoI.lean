module

public import ChaosF.Final.Proofs.WpoH

/-! # Job WPO, step W3e (E6, free clause and `wpo_pot`).

The derivative of the velocity gradient in the direction of the transport, read as a bilinear form. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open scoped ContDiff
open ChaosF
open InnerProductSpace (toDual)

/-- The Riesz map of the velocity space, as a continuous linear map. -/
noncomputable def wpoDualL : (Pos →L[ℝ] ℝ) →L[ℝ] Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem wpoDualL_apply (f : Pos →L[ℝ] ℝ) : wpoDualL f = (InnerProductSpace.toDual ℝ Pos).symm f := rfl

theorem wpoDualL_norm (f : Pos →L[ℝ] ℝ) : ‖wpoDualL f‖ = ‖f‖ := by
  rw [wpoDualL_apply]
  exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map f

/-- Bilinear forms on `Pos` as maps `Pos → Pos →L ℝ`, isometrically. -/
noncomputable def wpoCurry2 : (Pos [×2]→L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] Pos →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Pos (Pos [×1]→L[ℝ] ℝ) (Pos →L[ℝ] ℝ)
    (continuousMultilinearCurryFin1 ℝ Pos ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Pos) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem wpoCurry2_apply (M : Pos [×2]→L[ℝ] ℝ) (a b : Pos) : wpoCurry2 M a b = M ![a, b] := by
  simp [wpoCurry2]

theorem wpoCurry2_norm_le (M : Pos [×2]→L[ℝ] ℝ) (a : Pos) : ‖wpoCurry2 M a‖ ≤ ‖M‖ * ‖a‖ := by
  have h : wpoCurry2 M a = continuousMultilinearCurryFin1 ℝ Pos ℝ (M.curryLeft a) := rfl
  rw [h, LinearIsometryEquiv.norm_map]
  calc ‖M.curryLeft a‖ ≤ ‖M.curryLeft‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖M‖ * ‖a‖ := by rw [ContinuousMultilinearMap.curryLeft_norm]

/-- Hessian `M` to the map `a ↦ (Riesz)(M a ·)`. -/
noncomputable def wpoDualCurry : (Pos [×2]→L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] Pos) :=
  (ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] ℝ) Pos wpoDualL).comp wpoCurry2

theorem wpoDualCurry_apply (M : Pos [×2]→L[ℝ] ℝ) (a : Pos) :
    wpoDualCurry M a = wpoDualL (wpoCurry2 M a) := rfl

theorem wpoDualCurry_norm_le (M : Pos [×2]→L[ℝ] ℝ) : ‖wpoDualCurry M‖ ≤ ‖M‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => by
    rw [wpoDualCurry_apply, wpoDualL_norm]
    exact wpoCurry2_norm_le M a

theorem fderiv_grad_eq (f : Pos → ℝ) (hf : ContDiff ℝ 2 f) (v : Pos) :
    fderiv ℝ (fun w : Pos => gradient f w) v = wpoDualCurry (iteratedFDeriv ℝ 2 f v) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) v :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) v
  have h1 : HasFDerivAt (fun w => wpoDualL (fderiv ℝ f w)) (wpoDualL.comp (fderiv ℝ (fderiv ℝ f) v)) v :=
    (wpoDualL.hasFDerivAt).comp v hD.hasFDerivAt
  have h2 : (fun w : Pos => gradient f w) = fun w => wpoDualL (fderiv ℝ f w) := rfl
  rw [h2, h1.fderiv]
  refine ContinuousLinearMap.ext fun a => ?_
  rw [ContinuousLinearMap.comp_apply, wpoDualCurry_apply]
  congr 1
  refine ContinuousLinearMap.ext fun b => ?_
  rw [wpoCurry2_apply, iteratedFDeriv_two_apply]
  simp

/-- Spatial derivative of the velocity Hessian of a test: `‖D_z D_v² φ w‖ ≤ ‖restriction‖ K ‖w‖`. -/
theorem wpo_fderiv_space {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z w : Phase) :
    ‖fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (t, z) (0, w)‖ ≤ ‖wpoRestrH‖ * (K * ‖w‖) := by
  have hφ4 : ContDiff ℝ 4 (φ t) := hT.smooth_phase t ht
  have hφ2 : ContDiff ℝ 2 (φ t) := hφ4.of_le (by norm_num)
  have hWU : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hgd : DifferentiableAt ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (t, z) :=
    (hT.hessian_time_C1.differentiableOn (by norm_num)).differentiableAt
      (hWU.mem_nhds ⟨ht, mem_univ _⟩)
  have hc : HasFDerivAt (fun z'' : Phase => ((t, z'') : ℝ × Phase)) (ContinuousLinearMap.inr ℝ ℝ Phase) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have hG : HasFDerivAt (fun z'' : Phase => velocityHessian φ t z'')
      ((fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase)) z :=
    hgd.hasFDerivAt.comp z hc
  have heq : (fun z'' : Phase => velocityHessian φ t z'') =
      fun z'' => wpoRestrH (iteratedFDeriv ℝ 2 (φ t) z'') :=
    funext fun z'' => wpo_velHess_restr hφ2 z''
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (φ t)) z :=
    (hφ4.differentiable_iteratedFDeriv (m := 2) (by exact_mod_cast (show (2 : ℕ) < 4 by norm_num))) z
  have hH : HasFDerivAt (fun z'' : Phase => velocityHessian φ t z'')
      (wpoRestrH.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z)) z := by
    rw [heq]
    exact wpoRestrH.hasFDerivAt.comp z hdiff.hasFDerivAt
  have hu := HasFDerivAt.unique hG hH
  have hw := congrArg (fun L : Phase →L[ℝ] (Pos [×2]→L[ℝ] ℝ) => L w) hu
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hw
  have hfw : fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (t, z) (0, w) =
      wpoRestrH (fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z w) := hw
  rw [hfw]
  have hdb : ‖fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z‖ = ‖iteratedFDeriv ℝ 3 (φ t) z‖ :=
    norm_fderiv_iteratedFDeriv (𝕜 := ℝ) (n := 2)
  have hK' : ‖fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z‖ ≤ K := by
    rw [hdb]
    exact hT.bounded t ht z 3 (by norm_num)
  calc ‖wpoRestrH (fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z w)‖
      ≤ ‖wpoRestrH‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖wpoRestrH‖ * (‖fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg wpoRestrH)
    _ ≤ ‖wpoRestrH‖ * (K * ‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK' (norm_nonneg _)) (norm_nonneg wpoRestrH)

/-- Splitting the transport direction `(1, (z.2 + a, 0))` into the Dₒ direction and a spatial one. -/
theorem wpo_split_bound {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) (a : Pos) :
    ‖fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (t, z) (1, (z.2 + a, 0))‖ ≤
      K + ‖wpoRestrH‖ * (K * ‖a‖) := by
  have hd : ((1 : ℝ), (z.2 + a, (0 : Pos))) = (1, (z.2, 0)) + (0, (a, 0)) := by
    simp
  rw [hd, map_add]
  refine (norm_add_le _ _).trans (add_le_add (hT.D0_hessian_bound t ht z) ?_)
  refine (wpo_fderiv_space hT ht z (a, 0)).trans ?_
  have h1 : ‖((a, 0) : Phase)‖ ≤ ‖a‖ := by simp [Prod.norm_def]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hT.K_pos.le) (norm_nonneg wpoRestrH)

/-- The joint derivative of the mollified velocity Hessian, as the mollification of the derivative. -/
theorem wpo_VHJ_deriv {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {η : Phase → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) {p0 : ℝ × Phase}
    (hp0 : p0.1 ∈ paddedWindow T pad) :
    ∃ L : (ℝ × Phase) →L[ℝ] (Pos [×2]→L[ℝ] ℝ),
      HasFDerivAt (fun p : ℝ × Phase => velocityHessian (fun s => wpo_mol (φ s) η) p.1 p.2) L p0 ∧
      ∀ d : ℝ × Phase, L d = ∫ y : Phase,
        η y • fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (p0.1, p0.2 - y) d := by
  have hW : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hWU : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := hW.prod isOpen_univ
  have hg := hT.hessian_time_C1
  set B : (Pos [×2]→L[ℝ] ℝ) →L[ℝ] ℝ →L[ℝ] (Pos [×2]→L[ℝ] ℝ) := (wpoSmul (Pos [×2]→L[ℝ] ℝ)).flip with hB
  have hBa : ∀ (c : ℝ) (a : Pos [×2]→L[ℝ] ℝ), B a c = c • a := fun c a => by
    simp [hB, wpoSmul_apply']
  have hBf : ∀ c : ℝ, B.flip c = wpoSmul (Pos [×2]→L[ℝ] ℝ) c := fun c => by
    simp [hB]
  obtain ⟨r, hr, hball⟩ := wpo_param_hasFDerivAt hW hg B hη.continuous hηc p0 hp0
  refine ⟨∫ y : Phase, (B.flip (η y)).comp
    (fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (p0.1, p0.2 - y)), ?_, ?_⟩
  · have hF := hball p0 (Metric.mem_ball_self hr)
    have hev : (fun p : ℝ × Phase => velocityHessian (fun s => wpo_mol (φ s) η) p.1 p.2) =ᶠ[𝓝 p0]
        (fun q : ℝ × Phase => ∫ y : Phase, B (velocityHessian φ q.1 (q.2 - y)) (η y)) := by
      filter_upwards [hWU.mem_nhds ⟨hp0, mem_univ _⟩] with p hp
      rw [wpo_VH_mol hη hηc p.1 (hT.smooth_phase p.1 hp.1) (fun j hj w => hT.bounded p.1 hp.1 w j hj) p.2]
      congr 1
    exact hF.congr_of_eventuallyEq hev
  · intro d
    have hcont := wpo_param_cont_y hW hg B hη.continuous p0 hp0
    have hcs : HasCompactSupport (fun y : Phase =>
        (B.flip (η y)).comp (fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (p0.1, p0.2 - y))) := by
      refine HasCompactSupport.intro hηc.isCompact (fun y hy => ?_)
      rw [image_eq_zero_of_notMem_tsupport hy, hBf, map_zero, ContinuousLinearMap.zero_comp]
    rw [ContinuousLinearMap.integral_apply (hcont.integrable_of_hasCompactSupport hcs) d]
    congr 1

/-- The `free` clause for the mollified velocity gradient. -/
theorem wpo_free_bound {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {η : Phase → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hη0 : ∀ y, 0 ≤ η y)
    (hint : ∫ y : Phase, η y = 1) {δ : ℝ} (hδ1 : δ ≤ 1) (hsupp : ∀ y : Phase, δ < ‖y‖ → η y = 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (x v : Pos) :
    ‖deriv (fun τ : ℝ => fderiv ℝ (fun w : Pos =>
        velocityGrad (fun s => wpo_mol (φ s) η) (t + τ) (x + τ • v, w)) v) 0‖ ≤ K + ‖wpoRestrH‖ * K := by
  have hW : IsOpen (paddedWindow T pad) := isOpen_Ioo
  obtain ⟨L, hJ, hLd⟩ := wpo_VHJ_deriv hT hη hηc (p0 := (t, (x, v))) ht
  set γ : ℝ → ℝ × Phase := fun τ => (t + τ, (x + τ • v, v)) with hγ
  have hγd : HasDerivAt γ (1, (v, 0)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => t + τ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have h2 : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact h1.prodMk (h2.prodMk (hasDerivAt_const (0 : ℝ) v))
  have hγ0 : γ 0 = (t, (x, v)) := by simp [hγ]
  have hJ' : HasFDerivAt (fun p : ℝ × Phase => velocityHessian (fun s => wpo_mol (φ s) η) p.1 p.2) L (γ 0) := by
    rw [hγ0]
    exact hJ
  have hM : HasDerivAt (fun τ : ℝ => velocityHessian (fun s => wpo_mol (φ s) η) (t + τ) (x + τ • v, v))
      (L (1, (v, 0))) 0 := hJ'.comp_hasDerivAt 0 hγd
  have hev : (fun τ : ℝ => fderiv ℝ (fun w : Pos =>
        velocityGrad (fun s => wpo_mol (φ s) η) (t + τ) (x + τ • v, w)) v) =ᶠ[𝓝 0]
      (fun τ : ℝ => wpoDualCurry (velocityHessian (fun s => wpo_mol (φ s) η) (t + τ) (x + τ • v, v))) := by
    have hopen : IsOpen {τ : ℝ | t + τ ∈ paddedWindow T pad} :=
      isOpen_Ioo.preimage (continuous_const.add continuous_id)
    have h0 : (0 : ℝ) ∈ {τ : ℝ | t + τ ∈ paddedWindow T pad} := by simpa using ht
    filter_upwards [hopen.mem_nhds h0] with τ hτ
    have hφ4 : ContDiff ℝ 4 (φ (t + τ)) := hT.smooth_phase (t + τ) hτ
    have hsm := wpo_mol_contDiff hη hηc hφ4.continuous
    have hc2 : ContDiff ℝ ((2 : ℕ) : ℕ∞) (fun u : Pos => wpo_mol (φ (t + τ)) η (x + τ • v, u)) :=
      (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast le_top)
    have hc2' : ContDiff ℝ 2 (fun u : Pos => wpo_mol (φ (t + τ)) η (x + τ • v, u)) := by
      exact_mod_cast hc2
    exact fderiv_grad_eq _ hc2' v
  have hDeriv : HasDerivAt (fun τ : ℝ => wpoDualCurry (velocityHessian (fun s => wpo_mol (φ s) η) (t + τ) (x + τ • v, v)))
      (wpoDualCurry (L (1, (v, 0)))) 0 :=
    wpoDualCurry.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hM
  rw [hev.deriv_eq, hDeriv.deriv]
  refine (wpoDualCurry_norm_le _).trans ?_
  rw [hLd]
  have hpt : ∀ y : Phase, ‖η y • fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2)
      (t, (x, v) - y) (1, (v, 0))‖ ≤ η y * (K + ‖wpoRestrH‖ * K) := by
    intro y
    by_cases hy : ‖y‖ ≤ 1
    · rw [norm_smul, Real.norm_of_nonneg (hη0 y)]
      apply mul_le_mul_of_nonneg_left _ (hη0 y)
      have e : ((1 : ℝ), ((v : Pos), (0 : Pos))) =
          (1, ((((x, v) - y : Phase)).2 + y.2, (0 : Pos))) := by
        simp
      rw [e]
      have hy2 : ‖y.2‖ ≤ 1 := (norm_snd_le y).trans hy
      have hK := hT.K_pos.le
      have h3 : K * ‖y.2‖ ≤ K := mul_le_of_le_one_right hK hy2
      exact (wpo_split_bound hT ht _ y.2).trans (by
        nlinarith [norm_nonneg wpoRestrH, norm_nonneg y.2])
    · have hyη : η y = 0 := hsupp y (hδ1.trans_lt (not_le.mp hy))
      simp [hyη]
  have hint2 := norm_integral_le_of_norm_le
    (μ := (volume : Measure Phase)) (g := fun y : Phase => η y * (K + ‖wpoRestrH‖ * K))
    ((hη.continuous.mul continuous_const).integrable_of_hasCompactSupport hηc.mul_right)
    (ae_of_all _ hpt)
  rw [integral_mul_const, hint, one_mul] at hint2
  exact hint2

/-- Job WPO, the potential bound: the mollified test satisfies `PotData` with a constant independent of `δ` and `η`. -/
theorem wpo_pot (T pad K : ℝ) (hK : 0 < K) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ η : Phase → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → (∀ y, 0 ≤ η y) →
        (∫ y : Phase, η y = 1) → (∀ y : Phase, δ < ‖y‖ → η y = 0) →
        PotData T pad Cs (fun t => wpo_mol (φ t) η) (velocityGrad (fun t => wpo_mol (φ t) η)) := by
  refine ⟨(1 + ‖wpoRestrH‖ + ‖wpoRestrL‖) * K, by positivity, fun φ hT δ _hδ hδ1 η hη hη0 hint hsupp => ?_⟩
  have hηc : HasCompactSupport η :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Phase) δ) (fun y hy => hsupp y (by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy))
  have hC1 : ‖wpoRestrL‖ * K ≤ (1 + ‖wpoRestrH‖ + ‖wpoRestrL‖) * K := by
    nlinarith [norm_nonneg wpoRestrH, norm_nonneg wpoRestrL]
  have hC2 : K + ‖wpoRestrH‖ * K ≤ (1 + ‖wpoRestrH‖ + ‖wpoRestrL‖) * K := by
    nlinarith [norm_nonneg wpoRestrH, norm_nonneg wpoRestrL]
  exact
    { cont := wpo_velGrad_cont hT hη hηc
      slice := fun t ht => wpo_slice_clause hT hη hηc ht
      jets := fun t ht z j hj => by
        have hdiff : Differentiable ℝ (wpo_mol (φ t) η) :=
          (wpo_mol_contDiff hη hηc (hT.smooth_phase t ht).continuous).differentiable (by simp)
        have hsfun : velocityGrad (fun s => wpo_mol (φ s) η) t =
            fun z : Phase => (InnerProductSpace.toDual ℝ Pos).symm
              (wpoRestrL (fderiv ℝ (wpo_mol (φ t) η) z)) :=
          funext fun z => wpo_velGrad_eq _ hdiff z
        rw [hsfun]
        exact (wpo_jets hT hη hηc hη0 hint ht z j hj).trans hC1
      grad := fun t _ z => rfl
      smooth := fun t ht => wpo_mol_contDiff hη hηc (hT.smooth_phase t ht).continuous
      time := fun i _ => wpo_time_clause hT hη hηc i
      free := fun t ht x v => (wpo_free_bound hT hη hηc hη0 hint hδ1 hsupp ht x v).trans hC2 }

end ChaosF.Proofs
