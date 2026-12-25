module

public import RieszChaos.ProofsB.E4Free.E4FreeTimeModulus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
/-- Time-linear pointwise first-variable gradient bound for the canonical
difference kernel `qKernel N s t Tau = P_{s,Tau} - P_{s,t}`. -/
theorem qKernel_gradNorm_time_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ s t Tau : ℝ, s ∈ softTimeInterval T0 → t ∈ softTimeInterval T0 →
        Tau ∈ softTimeInterval T0 → s ≤ t → t ≤ Tau →
        ∀ z z' : Phase,
          gradNormKernel (qKernel hb hΦ N s t Tau) z z' ≤
            C * (Tau - t) / (softCutoffScale σ N) ^ 3 := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦf : SoftVlasovFrameFields T0 f Φ := M6.m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨Cval, hCval0, hCval⟩ := qKernel_value_time_le hb hΦ
  obtain ⟨Csup, hCsup0, hCsup⟩ := M6.m4_Kx_bound hf hΦf hT0 hχ
  obtain ⟨CP, hCP0, hCP⟩ := SoftGrad.canonP_uniform_bound hb hΦ
  obtain ⟨Df, hDf0, hDf⟩ := M6.m4_family_fderiv_bound_exp hf hΦf hT0 hχ
  obtain ⟨DP, hDP0, hDP⟩ := M6.m2_canonP_fderiv_all hb hΦ
  obtain ⟨CR, hCR0, hRC⟩ := M6.m4_Kx_rowcol hf hΦf hT0 hχ
  obtain ⟨CL, hCL0, hCL⟩ := M6.m2_kpDsecL_lintegral_bound hf hΦ hT0 hχ
  obtain ⟨Db, hDb0, hDb⟩ := gradNorm_bSource_timeIntegral_le_len hb hΦ
  let Cbd : ℝ := Db + CP * CL + DP * CR + Cval * CL * T0
  have hCbd0 : 0 ≤ Cbd := by dsimp [Cbd]; positivity
  let C : ℝ := Cbd * Real.exp (CR * T0)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, fun N hN s t Tau hs ht hTau hst htTau z z' => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hd1le : softCutoffScale σ N ≤ 1 := softCutoffScale_le_one hb.hσ0 hN1
  let d : ℝ := softCutoffScale σ N
  let μ : Measure Phase := vlasovMeasure f 0
  let K : ℝ → Phase → Phase → ℝ := fun u => Kglob T0 χ d f Φ u
  let P : ℝ → Phase → Phase → ℝ := fun u => Pglob hb hΦ N Tau u
  let Pt : ℝ → Phase → Phase → ℝ := fun u => Pglob hb hΦ N t u
  let Qf : ℝ → Phase → Phase → ℝ := fun u z z' => P u z z' - Pt u z z'
  let Delta : ℝ := Tau - t
  have hDelta0 : 0 ≤ Delta := sub_nonneg.mpr htTau
  -- basic bounds
  have hKb : ∀ (u : ℝ) (a b : Phase), |K u a b| ≤ Csup / d ^ 2 := by
    intro u a b
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
    exact hCsup d hd0 hd1le (kpProj 0 T0 u) hmem a b
  have hKD : ∀ (u : ℝ) (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ Df / d ^ 3 := by
    intro u p
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
    exact hDf d hd0 hd1le (kpProj 0 T0 u) hmem p
  have hPsup : ∀ (u : ℝ) (a b : Phase), |P u a b| ≤ CP / d := by
    intro u a b
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
    simpa only [P, Pglob, d, μ] using hCP N hN1 (kpProj 0 T0 u) hmem Tau hTau a b
  have hPtsup : ∀ (u : ℝ) (a b : Phase), |Pt u a b| ≤ CP / d := by
    intro u a b
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
    simpa only [Pt, Pglob, d, μ] using hCP N hN1 (kpProj 0 T0 u) hmem t ht a b
  have hPfull : ∀ (u : ℝ) (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => P u q.1 q.2) p‖ ≤ DP / d ^ 3 := by
    intro u p
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
    simpa only [P, Pglob, d] using hDP N hN1 (kpProj 0 T0 u) hmem Tau hTau p.1 p.2
  have hPtfull : ∀ (u : ℝ) (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Pt u q.1 q.2) p‖ ≤ DP / d ^ 3 := by
    intro u p
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
    simpa only [Pt, Pglob, d] using hDP N hN1 (kpProj 0 T0 u) hmem t ht p.1 p.2
  have hKc : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2) :=
    Kglob_continuous hb hΦ hd0
  have hPc : Continuous (fun q : ℝ × (Phase × Phase) => P q.1 q.2.1 q.2.2) :=
    Pglob_continuous hb hΦ hN1 Tau
  have hPtc : Continuous (fun q : ℝ × (Phase × Phase) => Pt q.1 q.2.1 q.2.2) :=
    Pglob_continuous hb hΦ hN1 t
  have hQfc : Continuous (fun q : ℝ × (Phase × Phase) => Qf q.1 q.2.1 q.2.2) := by
    have h := hPc.sub hPtc
    have h' : Continuous (fun q : ℝ × (Phase × Phase) =>
        P q.1 q.2.1 q.2.2 - Pt q.1 q.2.1 q.2.2) := by
      rw [show (fun q : ℝ × (Phase × Phase) =>
            P q.1 q.2.1 q.2.2 - Pt q.1 q.2.1 q.2.2) =
          (fun q : ℝ × (Phase × Phase) => P q.1 q.2.1 q.2.2) -
            (fun q : ℝ × (Phase × Phase) => Pt q.1 q.2.1 q.2.2) from by
        funext q; rfl]
      exact h
    simpa [Qf] using h'
  have hKd : ∀ (u : ℝ), ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2) :=
    fun u => Kglob_contDiff_phase hb hΦ hd0 u
  have hPd : ∀ (u : ℝ), ContDiff ℝ 1 (fun p : Phase × Phase => P u p.1 p.2) :=
    fun u => Pglob_contDiff_phase hb hΦ hN1 Tau u
  have hPtd : ∀ (u : ℝ), ContDiff ℝ 1 (fun p : Phase × Phase => Pt u p.1 p.2) :=
    fun u => Pglob_contDiff_phase hb hΦ hN1 t u
  have hQfd : ∀ (u : ℝ), ContDiff ℝ 1 (fun p : Phase × Phase => Qf u p.1 p.2) := by
    intro u
    have h := (hPd u).sub (hPtd u)
    simpa [Qf, Pi.sub_apply] using h
  have hQsup : ∀ (u : ℝ) (a b : Phase), |Qf u a b| ≤ 2 * CP / d := by
    intro u a b
    have h1 := hPsup u a b
    have h2 := hPtsup u a b
    have hQd : Qf u a b = P u a b - Pt u a b := rfl
    rw [hQd]
    calc |P u a b - Pt u a b| ≤ |P u a b| + |Pt u a b| := abs_sub _ _
      _ ≤ CP / d + CP / d := add_le_add h1 h2
      _ = 2 * CP / d := by ring
  have hKcol : ∀ (u : ℝ) (b : Phase), ∫ w : Phase, |K u w b| ∂μ ≤ CR :=
    fun u b => Kglob_col_integral_le hb hΦ hN1 hCR0 hRC u b
  have hKsec : ∀ (u : ℝ) (b : Phase),
      ∫ w : Phase, ‖secDeriv (K u) w b‖ ∂μ ≤ CL / d :=
    fun u b => Kglob_secDeriv_integral_le hb hΦ hN1 hCL0 hCL u b
  have hQmax0 : 0 ≤ 2 * CP / d := by positivity
  -- value bound for Qf on [0,t]
  have hQval : ∀ u : ℝ, 0 ≤ u → u ≤ t → ∀ a b : Phase,
      |Qf u a b| ≤ Cval * Delta / d ^ 2 := by
    intro u hu0 hut a b
    have huS : u ∈ softTimeInterval T0 := ⟨hu0, le_trans hut ht.2⟩
    have hq := hCval N hN u t Tau huS ht hTau hut htTau a b
    have hPeq : P u a b = M6.m6CanonP hb hΦ N u Tau a b := by
      simpa only [P, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) huS a b
    have hPteq : Pt u a b = M6.m6CanonP hb hΦ N u t a b := by
      simpa only [Pt, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := t) huS a b
    have hQeq : Qf u a b = qKernel hb hΦ N u t Tau a b := by
      simp only [Qf, qKernel, hPeq, hPteq]
    rw [hQeq]
    simpa only [Delta, d] using hq
  have hQval_nonneg : 0 ≤ Cval * Delta / d ^ 2 := by positivity
  -- uniform fstDeriv bound of Qf
  have hQfst : ∀ (u : ℝ) (a b : Phase), ‖fstDeriv (Qf u) a b‖ ≤ 2 * DP / d ^ 3 := by
    intro u a b
    have hsub := gradNormKernel_sub_le (hPd u) (hPtd u) a b
    have h1 : gradNormKernel (P u) a b ≤ DP / d ^ 3 := by
      rw [gradNormKernel_eq_norm_fstDeriv (hPd u) a b]
      exact (fstDeriv_norm_le a b).trans (hPfull u (a, b))
    have h2 : gradNormKernel (Pt u) a b ≤ DP / d ^ 3 := by
      rw [gradNormKernel_eq_norm_fstDeriv (hPtd u) a b]
      exact (fstDeriv_norm_le a b).trans (hPtfull u (a, b))
    rw [← gradNormKernel_eq_norm_fstDeriv (hQfd u) a b]
    have hQeq : Qf u = fun x y => P u x y - Pt u x y := rfl
    rw [hQeq]
    calc gradNormKernel (fun x y => P u x y - Pt u x y) a b
        ≤ gradNormKernel (P u) a b + gradNormKernel (Pt u) a b := hsub
      _ ≤ DP / d ^ 3 + DP / d ^ 3 := add_le_add h1 h2
      _ = 2 * DP / d ^ 3 := by ring
  have hQfull : ∀ (u : ℝ) (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Qf u q.1 q.2) p‖ ≤ 2 * DP / d ^ 3 := by
    intro u p
    have h1d := (hPd u).differentiable one_ne_zero p
    have h2d := (hPtd u).differentiable one_ne_zero p
    have hsub := h1d.hasFDerivAt.sub h2d.hasFDerivAt
    have hfun : (fun q : Phase × Phase => Qf u q.1 q.2) =
        (fun q : Phase × Phase => P u q.1 q.2) -
          (fun q : Phase × Phase => Pt u q.1 q.2) := by
      funext q; rfl
    have hfd : fderiv ℝ (fun q : Phase × Phase => Qf u q.1 q.2) p =
        fderiv ℝ (fun q : Phase × Phase => P u q.1 q.2) p -
          fderiv ℝ (fun q : Phase × Phase => Pt u q.1 q.2) p := by
      rw [hfun]
      exact hsub.fderiv
    rw [hfd]
    calc ‖fderiv ℝ (fun q : Phase × Phase => P u q.1 q.2) p -
          fderiv ℝ (fun q : Phase × Phase => Pt u q.1 q.2) p‖
        ≤ ‖fderiv ℝ (fun q : Phase × Phase => P u q.1 q.2) p‖ +
            ‖fderiv ℝ (fun q : Phase × Phase => Pt u q.1 q.2) p‖ := norm_sub_le _ _
      _ ≤ DP / d ^ 3 + DP / d ^ 3 := add_le_add (hPfull u p) (hPtfull u p)
      _ = 2 * DP / d ^ 3 := by ring
  -- boundary
  let bd : Phase × Phase → ℝ := fun p =>
    (∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v p.1 p.2) -
      timeIntegratedKernel (compKernel μ K P) t Tau p.1 p.2
  have hQdecomp : ∀ u : ℝ, 0 ≤ u → u ≤ t → ∀ p : Phase × Phase,
      Qf u p.1 p.2 = bd p - timeIntegratedKernel (compKernel μ K Qf) u t p.1 p.2 := by
    intro u hu0 hut p
    have huS : u ∈ softTimeInterval T0 := ⟨hu0, le_trans hut ht.2⟩
    have hcan := canonP_diff_eq_sub_comp hb hΦ hN1 hTau hu0 hut htTau p.1 p.2
    have hPeq : P u p.1 p.2 = M6.m6CanonP hb hΦ N u Tau p.1 p.2 := by
      simpa only [P, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) huS p.1 p.2
    have hPteq : Pt u p.1 p.2 = M6.m6CanonP hb hΦ N u t p.1 p.2 := by
      simpa only [Pt, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := t) huS p.1 p.2
    have hQeq : Qf u p.1 p.2 =
        M6.m6CanonP hb hΦ N u Tau p.1 p.2 - M6.m6CanonP hb hΦ N u t p.1 p.2 := by
      simp only [Qf, hPeq, hPteq]
    rw [hQeq, hcan]
  -- boundary gradient bound
  let LA : Phase × Phase → (Phase →L[ℝ] ℝ) := fun p =>
    ∫ v in t..Tau,
      fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1
  let LB : Phase × Phase → (Phase →L[ℝ] ℝ) := fun p =>
    ∫ v in t..Tau, compDerivExpr μ K P v p.1 p.2
  have hd1 : d < 1 := by
    have := softCutoffScale_lt_one hb.hσ0 (by omega : 1 < N)
    simpa only [d] using this
  have hA_deriv : ∀ a b : Phase,
      HasFDerivAt (fun w : Phase =>
        ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v w b) (LA (a, b)) a := by
    intro a b
    simpa only [LA, d] using
      bSource_timeIntegral_hasFDerivAt hb hΦ hd0 hd1 ht.1 hTau.2 htTau a b
  have hB_deriv : ∀ a b : Phase,
      HasFDerivAt (fun w : Phase =>
        timeIntegratedKernel (compKernel μ K P) t Tau w b) (LB (a, b)) a := by
    intro a b
    exact hasFDerivAt_timeIntegrated_comp (μ := μ) (K := K) (Q := P)
      (CK := Csup / d ^ 2) (CQ := CP / d) (DK := Df / d ^ 3) (DQ := DP / d ^ 3)
      (by positivity) (by positivity) (by positivity) (by positivity)
      hKc hPc hKd hPd hKb hPsup hKD hPfull htTau a b
  have hbd_has : ∀ a b : Phase,
      HasFDerivAt (fun w : Phase => bd (w, b))
        (LA (a, b) - LB (a, b)) a := by
    intro a b
    have hsub := (hA_deriv a b).sub (hB_deriv a b)
    have hfun : (fun w : Phase => bd (w, b)) =
        (fun w : Phase => ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v w b) -
          (fun w : Phase => timeIntegratedKernel (compKernel μ K P) t Tau w b) := by
      funext w; rfl
    rw [hfun]
    exact hsub
  have hcompP_bound : ∀ (v : ℝ) (a b : Phase),
      ‖compDerivExpr μ K P v a b‖ ≤ (CP / d) * (CL / d) + (DP / d ^ 3) * CR := by
    intro v a b
    have hKc_v : Continuous (fun q : Phase × Phase => K v q.1 q.2) :=
      hKc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
    have hPc_v : Continuous (fun q : Phase × Phase => P v q.1 q.2) :=
      hPc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
    have hQDb : ∀ x y : Phase, ‖fstDeriv (P v) x y‖ ≤ DP / d ^ 3 :=
      fun x y => (fstDeriv_norm_le x y).trans (hPfull v (x, y))
    have h := compDerivExpr_norm_le_rowL1 (μ := μ) (K := K v) (Q := P v)
      (CK := Csup / d ^ 2) (CQ := CP / d) (DK := Df / d ^ 3) (DQ := DP / d ^ 3)
      (CL := CL / d) (CR := CR)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (div_nonneg hCL0 hd0.le) hCR0
      hKc_v hPc_v (hKd v) (hPd v) (fun x y => hKb v x y) (fun x y => hPsup v x y)
      (fun q => hKD v q) hQDb (hKcol v) (hKsec v) a b
    have heq : compDerivExpr μ (fun _ => K v) (fun _ => P v) 0 a b =
        compDerivExpr μ K P v a b := by simp only [compDerivExpr]
    rw [← heq]
    exact h
  have hbd_grad_bound : ∀ a b : Phase,
      gradNormKernel (fun x y => bd (x, y)) a b ≤
        (Db + CP * CL + DP * CR) * Delta / d ^ 3 := by
    intro a b
    have hLB_norm : ‖LB (a, b)‖ ≤ (CP * CL + DP * CR) * Delta / d ^ 3 := by
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t) (b := Tau) (C := (CP / d) * (CL / d) + (DP / d ^ 3) * CR)
        (f := fun v => compDerivExpr μ K P v a b)
        (fun v _ => by simpa only [Real.norm_eq_abs] using hcompP_bound v a b)
      have hmajor : (CP / d) * (CL / d) + (DP / d ^ 3) * CR ≤
          (CP * CL + DP * CR) / d ^ 3 := by
        have h1 : (CP / d) * (CL / d) = CP * CL / d ^ 2 := by ring
        have h2 : (DP / d ^ 3) * CR = DP * CR / d ^ 3 := by ring
        rw [h1, h2]
        have hd2 : CP * CL / d ^ 2 ≤ CP * CL / d ^ 3 := by
          have hnn : 0 ≤ CP * CL := mul_nonneg hCP0 hCL0
          have hle : 1 / d ^ 2 ≤ 1 / d ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hd0, hd1le, pow_pos hd0 3]
          calc CP * CL / d ^ 2 = (CP * CL) * (1 / d ^ 2) := by ring
            _ ≤ (CP * CL) * (1 / d ^ 3) := mul_le_mul_of_nonneg_left hle hnn
            _ = CP * CL / d ^ 3 := by ring
        calc CP * CL / d ^ 2 + DP * CR / d ^ 3
            ≤ CP * CL / d ^ 3 + DP * CR / d ^ 3 := by linarith
          _ = (CP * CL + DP * CR) / d ^ 3 := by ring
      have h := hint
      rw [abs_of_nonneg hDelta0] at h
      refine h.trans ?_
      calc ((CP / d) * (CL / d) + (DP / d ^ 3) * CR) * Delta
          ≤ ((CP * CL + DP * CR) / d ^ 3) * Delta :=
            mul_le_mul_of_nonneg_right hmajor hDelta0
        _ = (CP * CL + DP * CR) * Delta / d ^ 3 := by ring
    have hLA_norm : ‖LA (a, b)‖ ≤ Db * Delta / d ^ 3 := by
      have hAn := hDb d hd0 hd1 t Tau ht.1 hTau.2 htTau a b
      have hLAeq : ‖LA (a, b)‖ =
          gradNormKernel (fun x y =>
            ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v x y) a b := by
        have hfuneq : (fun w : Phase =>
            ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v w b) =
            fun w => (fun x y =>
              ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v x y) w b := rfl
        unfold LA gradNormKernel
        rw [hfuneq, (hA_deriv a b).fderiv]
      rw [hLAeq]
      have hAneq : (Db / d ^ 3) * (Tau - t) = Db * Delta / d ^ 3 := by
        dsimp [Delta]; ring
      rwa [hAneq] at hAn
    have hsub := gradNormKernel_sub_le_of_hasFDeriv
      (A := fun x y => ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v x y)
      (B := fun x y => timeIntegratedKernel (compKernel μ K P) t Tau x y)
      (DA := LA (a, b)) (DB := LB (a, b)) (z := a) (z' := b)
      (hA_deriv a b) (hB_deriv a b)
    have hfun_bd : (fun x y =>
        (fun x y => ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v x y) x y -
          timeIntegratedKernel (compKernel μ K P) t Tau x y) =
        fun x y => bd (x, y) := by
      funext x y; rfl
    rw [hfun_bd] at hsub
    refine hsub.trans ?_
    calc ‖LA (a, b)‖ + ‖LB (a, b)‖
        ≤ Db * Delta / d ^ 3 + (CP * CL + DP * CR) * Delta / d ^ 3 :=
          add_le_add hLA_norm hLB_norm
      _ = (Db + CP * CL + DP * CR) * Delta / d ^ 3 := by ring
  -- majorant `H` of gradients of `Qf`
  let H : ℝ → ℝ := fun u =>
    sSup (Set.range (fun p : Phase × Phase => gradNormKernel (Qf u) p.1 p.2))
  have hH_bdd : ∀ u, BddAbove (Set.range (fun p : Phase × Phase => gradNormKernel (Qf u) p.1 p.2)) := by
    intro u
    refine ⟨2 * DP / d ^ 3, ?_⟩
    rintro _ ⟨p, rfl⟩
    change gradNormKernel (Qf u) p.1 p.2 ≤ 2 * DP / d ^ 3
    rw [gradNormKernel_eq_norm_fstDeriv (hQfd u) p.1 p.2]
    exact hQfst u p.1 p.2
  have hH_nonneg : ∀ u, 0 ≤ H u := by
    intro u
    exact le_trans (norm_nonneg _) (le_csSup (hH_bdd u) ⟨((0 : Phase), (0 : Phase)), rfl⟩)
  have hH_ge : ∀ u (p : Phase × Phase), gradNormKernel (Qf u) p.1 p.2 ≤ H u := by
    intro u p
    exact le_csSup (hH_bdd u) ⟨p, rfl⟩
  have hH_ub : ∀ u, H u ≤ 2 * DP / d ^ 3 := by
    intro u
    refine csSup_le ⟨gradNormKernel (Qf u) 0 0, ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    change gradNormKernel (Qf u) p.1 p.2 ≤ 2 * DP / d ^ 3
    rw [gradNormKernel_eq_norm_fstDeriv (hQfd u) p.1 p.2]
    exact hQfst u p.1 p.2
  -- difference identity
  have hQdiff_fun : ∀ u1 u2 : ℝ, 0 ≤ u1 → u2 ≤ t → u1 ≤ u2 → ∀ a b : Phase,
      Qf u2 a b - Qf u1 a b =
        timeIntegratedKernel (compKernel μ K Qf) u1 u2 a b := by
    intro u1 u2 hu10 hu2t hu12 a b
    have hu1t : u1 ≤ t := le_trans hu12 hu2t
    have hc1 := hQdecomp u1 hu10 hu1t (a, b)
    have hc2 := hQdecomp u2 (le_trans hu10 hu12) hu2t (a, b)
    let F : ℝ → ℝ := fun v => compKernel μ K Qf v a b
    have hT : ∀ c : ℝ, timeIntegratedKernel (compKernel μ K Qf) c t a b =
        ∫ v in c..t, F v := fun c => rfl
    rw [hc2, hc1, hT u2, hT u1]
    have hcontF : Continuous F := by
      have h := compKernel_continuous (μ := μ) hKc hQfc
        (by positivity : 0 ≤ Csup / d ^ 2) hQmax0
        (fun u a b => hKb u a b) (fun u a b => hQsup u a b)
      exact h.comp (f := fun v : ℝ => ((v, (a, b)) : ℝ × (Phase × Phase))) (by fun_prop)
    have hint1 : IntervalIntegrable F volume u1 u2 :=
      hcontF.continuousOn.intervalIntegrable_of_Icc hu12
    have hint2 : IntervalIntegrable F volume u2 t :=
      hcontF.continuousOn.intervalIntegrable_of_Icc hu2t
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have h1 : (∫ v in u1..t, F v) = (∫ v in u2..t, F v) + (∫ v in u1..u2, F v) := by
      calc ∫ v in u1..t, F v = (∫ v in u1..u2, F v) + (∫ v in u2..t, F v) := hadd.symm
        _ = (∫ v in u2..t, F v) + (∫ v in u1..u2, F v) :=
            add_comm (∫ v in u1..u2, F v) (∫ v in u2..t, F v)
    have hgoal : (∫ v in u1..t, F v) - (∫ v in u2..t, F v) =
        timeIntegratedKernel (compKernel μ K Qf) u1 u2 a b := by
      have hEq : (∫ v in u1..t, F v) - (∫ v in u2..t, F v) = ∫ v in u1..u2, F v := by
        linarith
      rw [hEq]
      rfl
    have hgoal' : (bd (a, b) - ∫ v in u2..t, F v) -
        (bd (a, b) - ∫ v in u1..t, F v) =
        timeIntegratedKernel (compKernel μ K Qf) u1 u2 a b := by
      rw [show (bd (a, b) - ∫ v in u2..t, F v) -
          (bd (a, b) - ∫ v in u1..t, F v) =
        (∫ v in u1..t, F v) - (∫ v in u2..t, F v) by ring]
      exact hgoal
    simpa only [F] using hgoal'
  -- Lipschitz constant for the gradient majorant
  let Lh : ℝ := (Cval * CL * Delta + 2 * DP * CR) / d ^ 3
  have hLh0 : 0 ≤ Lh := by dsimp [Lh]; positivity
  have hQdiff_le : ∀ u1 u2 : ℝ, 0 ≤ u1 → u2 ≤ t → u1 ≤ u2 → ∀ a b : Phase,
      |gradNormKernel (Qf u2) a b - gradNormKernel (Qf u1) a b| ≤ Lh * (u2 - u1) := by
    intro u1 u2 hu10 hu2t hu12 a b
    have hu1t : u1 ≤ t := le_trans hu12 hu2t
    let F : ℝ → (Phase →L[ℝ] ℝ) := fun v => compDerivExpr μ K Qf v a b
    let V : Phase → Phase → ℝ := fun x y => timeIntegratedKernel (compKernel μ K Qf) u1 u2 x y
    have hV_has : HasFDerivAt (fun w : Phase => V w b) (∫ v in u1..u2, F v) a := by
      have h := hasFDerivAt_timeIntegrated_comp (μ := μ) (K := K) (Q := Qf)
        (CK := Csup / d ^ 2) (CQ := 2 * CP / d) (DK := Df / d ^ 3) (DQ := 2 * DP / d ^ 3)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hKc hQfc hKd hQfd hKb hQsup hKD hQfull hu12 a b
      simpa only [V, F] using h
    have hdiff_fun : (fun w : Phase => (fun x y => Qf u2 x y - Qf u1 x y) w b) =
        (fun w : Phase => V w b) := by
      funext w
      exact hQdiff_fun u1 u2 hu10 hu2t hu12 w b
    have hdiff_has : HasFDerivAt (fun w : Phase => (fun x y => Qf u2 x y - Qf u1 x y) w b)
        (∫ v in u1..u2, F v) a := by
      rw [hdiff_fun]; exact hV_has
    have hslice_eq : fderiv ℝ (fun w : Phase => Qf u2 w b) a -
        fderiv ℝ (fun w : Phase => Qf u1 w b) a = ∫ v in u1..u2, F v := by
      have hd2 : DifferentiableAt ℝ (fun w : Phase => Qf u2 w b) a := by
        have hp : DifferentiableAt ℝ (fun w : Phase => ((w, b) : Phase × Phase)) a :=
          differentiableAt_id.prodMk (differentiableAt_const b)
        exact ((hQfd u2).differentiable one_ne_zero (a, b)).comp a hp
      have hd1 : DifferentiableAt ℝ (fun w : Phase => Qf u1 w b) a := by
        have hp : DifferentiableAt ℝ (fun w : Phase => ((w, b) : Phase × Phase)) a :=
          differentiableAt_id.prodMk (differentiableAt_const b)
        exact ((hQfd u1).differentiable one_ne_zero (a, b)).comp a hp
      have hfder := (fderiv_sub hd2 hd1).symm
      rw [hfder]
      have hsub_eq : ((fun w : Phase => Qf u2 w b) - (fun w : Phase => Qf u1 w b)) =
          (fun w : Phase => (fun x y => Qf u2 x y - Qf u1 x y) w b) := by
        funext w; rfl
      rw [hsub_eq]
      exact hdiff_has.fderiv
    have hF_bound : ∀ v ∈ Set.uIoc u1 u2, ‖F v‖ ≤ Lh := by
      intro v hv
      have hv' := Set.uIoc_of_le hu12 ▸ hv
      have hv0 : 0 ≤ v := le_trans hu10 (le_of_lt hv'.1)
      have hvt : v ≤ t := le_trans hv'.2 hu2t
      have hKc_v : Continuous (fun q : Phase × Phase => K v q.1 q.2) :=
        hKc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
      have hQc_v : Continuous (fun q : Phase × Phase => Qf v q.1 q.2) :=
        hQfc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
      have hQb_v : ∀ x y : Phase, |Qf v x y| ≤ Cval * Delta / d ^ 2 :=
        fun x y => hQval v hv0 hvt x y
      have hQD_v : ∀ x y : Phase, ‖fstDeriv (Qf v) x y‖ ≤ 2 * DP / d ^ 3 :=
        fun x y => hQfst v x y
      have h := compDerivExpr_norm_le_rowL1 (μ := μ) (K := K v) (Q := Qf v)
        (CK := Csup / d ^ 2) (CQ := Cval * Delta / d ^ 2)
        (DK := Df / d ^ 3) (DQ := 2 * DP / d ^ 3)
        (CL := CL / d) (CR := CR)
        (by positivity) hQval_nonneg (by positivity) (by positivity)
        (div_nonneg hCL0 hd0.le) hCR0
        hKc_v hQc_v (hKd v) (hQfd v) (fun x y => hKb v x y) hQb_v
        (fun p => hKD v p) hQD_v (hKcol v) (hKsec v) a b
      have heq : compDerivExpr μ (fun _ => K v) (fun _ => Qf v) 0 a b =
          F v := by simp only [F, compDerivExpr]
      rw [← heq]
      refine h.trans_eq ?_
      have h1 : (Cval * Delta / d ^ 2) * (CL / d) = Cval * CL * Delta / d ^ 3 := by ring
      have h2 : (2 * DP / d ^ 3) * CR = 2 * DP * CR / d ^ 3 := by ring
      dsimp [Lh]
      rw [h1, h2]
      ring
    have hF_norm_le : ‖∫ v in u1..u2, F v‖ ≤ Lh * (u2 - u1) := by
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := u1) (b := u2) (C := Lh) (f := F)
        (fun v hv => hF_bound v hv)
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu12)] using hint
    calc |gradNormKernel (Qf u2) a b - gradNormKernel (Qf u1) a b|
        = |‖fderiv ℝ (fun w : Phase => Qf u2 w b) a‖ -
            ‖fderiv ℝ (fun w : Phase => Qf u1 w b) a‖| := rfl
      _ ≤ ‖fderiv ℝ (fun w : Phase => Qf u2 w b) a -
              fderiv ℝ (fun w : Phase => Qf u1 w b) a‖ := abs_norm_sub_norm_le _ _
      _ = ‖∫ v in u1..u2, F v‖ := by rw [hslice_eq]
      _ ≤ Lh * (u2 - u1) := hF_norm_le
  have hH_lip : ∀ u1 ∈ Set.Icc (0 : ℝ) t, ∀ u2 ∈ Set.Icc (0 : ℝ) t,
      |H u2 - H u1| ≤ Lh * |u2 - u1| := by
    intro u1 hu1 u2 hu2
    have hdiff_all : ∀ p : Phase × Phase,
        |gradNormKernel (Qf u2) p.1 p.2 - gradNormKernel (Qf u1) p.1 p.2| ≤
          Lh * |u2 - u1| := by
      intro p
      rcases le_total u1 u2 with hle | hle
      · have h := hQdiff_le u1 u2 hu1.1 hu2.2 hle p.1 p.2
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h
      · have h := hQdiff_le u2 u1 hu2.1 hu1.2 hle p.1 p.2
        rw [abs_sub_comm (gradNormKernel (Qf u2) p.1 p.2) (gradNormKernel (Qf u1) p.1 p.2)]
        rw [abs_sub_comm u2 u1]
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h
    have h2 : H u2 ≤ H u1 + Lh * |u2 - u1| := by
      refine csSup_le ⟨gradNormKernel (Qf u2) 0 0, ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      change gradNormKernel (Qf u2) p.1 p.2 ≤ _
      have hle := le_abs_self (gradNormKernel (Qf u2) p.1 p.2 -
        gradNormKernel (Qf u1) p.1 p.2)
      have htri : gradNormKernel (Qf u2) p.1 p.2 ≤
          gradNormKernel (Qf u1) p.1 p.2 +
            |gradNormKernel (Qf u2) p.1 p.2 - gradNormKernel (Qf u1) p.1 p.2| := by
        linarith
      exact htri.trans (add_le_add (hH_ge u1 p) (hdiff_all p))
    have h3 : H u1 ≤ H u2 + Lh * |u2 - u1| := by
      refine csSup_le ⟨gradNormKernel (Qf u1) 0 0, ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      change gradNormKernel (Qf u1) p.1 p.2 ≤ _
      have hle := neg_le_abs (gradNormKernel (Qf u2) p.1 p.2 -
        gradNormKernel (Qf u1) p.1 p.2)
      have htri : gradNormKernel (Qf u1) p.1 p.2 ≤
          gradNormKernel (Qf u2) p.1 p.2 +
            |gradNormKernel (Qf u2) p.1 p.2 - gradNormKernel (Qf u1) p.1 p.2| := by
        linarith
      exact htri.trans (add_le_add (hH_ge u2 p) (hdiff_all p))
    rw [abs_le]
    constructor <;> linarith
  have hHcont : ContinuousOn H (Set.Icc (0 : ℝ) t) := by
    have hLipOn : LipschitzOnWith (Real.toNNReal Lh) H (Set.Icc (0 : ℝ) t) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      intro u1 hu1 u2 hu2
      rw [Real.coe_toNNReal _ hLh0, dist_eq_norm, dist_eq_norm]
      simpa [Real.norm_eq_abs, abs_sub_comm] using hH_lip u1 hu1 u2 hu2
    exact hLipOn.continuousOn
  -- Volterra inequality for `H`
  let A_H : ℝ := Cbd * Delta / d ^ 3
  have hA_H0 : 0 ≤ A_H := by
    dsimp [A_H]; exact div_nonneg (mul_nonneg hCbd0 hDelta0) (by positivity)
  have hboundH : ∀ u ∈ Set.Icc (0 : ℝ) t,
      H u ≤ A_H + CR * ∫ v in u..t, H v := by
    intro u hu
    refine csSup_le ⟨gradNormKernel (Qf u) 0 0, ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    rcases p with ⟨a, b⟩
    let V : Phase → Phase → ℝ := fun x y => timeIntegratedKernel (compKernel μ K Qf) u t x y
    let LV : Phase →L[ℝ] ℝ := ∫ v in u..t, compDerivExpr μ K Qf v a b
    have hV_has : HasFDerivAt (fun w : Phase => V w b) LV a := by
      have h := hasFDerivAt_timeIntegrated_comp (μ := μ) (K := K) (Q := Qf)
        (CK := Csup / d ^ 2) (CQ := 2 * CP / d) (DK := Df / d ^ 3) (DQ := 2 * DP / d ^ 3)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hKc hQfc hKd hQfd hKb hQsup hKD hQfull hu.2 a b
      simpa only [V, LV] using h
    have hV_norm : ‖LV‖ ≤ Cval * CL * T0 * Delta / d ^ 3 + CR * ∫ v in u..t, H v := by
      let Cmax : ℝ := Cval * CL * Delta / d ^ 3 + CR * (2 * DP / d ^ 3)
      have hCmax0 : 0 ≤ Cmax := by dsimp [Cmax]; positivity
      have hpt : ∀ v ∈ Set.Icc u t, ‖compDerivExpr μ K Qf v a b‖ ≤
          (Cval * CL * Delta) / d ^ 3 + CR * H v := by
        intro v hv
        have hv0 : 0 ≤ v := le_trans hu.1 hv.1
        have hvt : v ≤ t := hv.2
        have hKc_v : Continuous (fun q : Phase × Phase => K v q.1 q.2) :=
          hKc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
        have hQc_v : Continuous (fun q : Phase × Phase => Qf v q.1 q.2) :=
          hQfc.comp (f := fun q : Phase × Phase => (v, q)) (by fun_prop)
        have hQb_v : ∀ x y : Phase, |Qf v x y| ≤ Cval * Delta / d ^ 2 :=
          fun x y => hQval v hv0 hvt x y
        have hQD_v : ∀ x y : Phase, ‖fstDeriv (Qf v) x y‖ ≤ H v := by
          intro x y
          rw [← gradNormKernel_eq_norm_fstDeriv (hQfd v) x y]
          exact hH_ge v (x, y)
        have h := compDerivExpr_norm_le_rowL1 (μ := μ) (K := K v) (Q := Qf v)
          (CK := Csup / d ^ 2) (CQ := Cval * Delta / d ^ 2)
          (DK := Df / d ^ 3) (DQ := H v) (CL := CL / d) (CR := CR)
          (by positivity) hQval_nonneg (by positivity) (hH_nonneg v)
          (div_nonneg hCL0 hd0.le) hCR0
          hKc_v hQc_v (hKd v) (hQfd v) (fun x y => hKb v x y) hQb_v
          (fun p => hKD v p) hQD_v (hKcol v) (hKsec v) a b
        have heq : compDerivExpr μ (fun _ => K v) (fun _ => Qf v) 0 a b =
            compDerivExpr μ K Qf v a b := by simp only [compDerivExpr]
        rw [← heq]
        refine h.trans_eq ?_
        have h1 : (Cval * Delta / d ^ 2) * (CL / d) = Cval * CL * Delta / d ^ 3 := by ring
        rw [h1]
        ring
      have hF_meas : AEStronglyMeasurable
          (fun v : ℝ => ‖compDerivExpr μ K Qf v a b‖) (volume.restrict (Set.uIoc u t)) := by
        let Fn : ℝ × (Phase × Phase) → (Phase →L[ℝ] ℝ) := fun q =>
          compDerivExpr μ K Qf q.1 q.2.1 q.2.2
        have hsmF : StronglyMeasurable Fn :=
          compDerivExpr_stronglyMeasurable (μ := μ) hKc hQfc
        have hpath : Measurable (fun v : ℝ => ((v, (a, b)) : ℝ × (Phase × Phase))) :=
          measurable_id.prodMk measurable_const
        have hcomp_sm : StronglyMeasurable (Fn ∘ fun v : ℝ => ((v, (a, b)) : ℝ × (Phase × Phase))) :=
          hsmF.comp_measurable hpath
        have hc : StronglyMeasurable (fun v : ℝ => compDerivExpr μ K Qf v a b) := by
          simpa only [Fn, Function.comp_def] using hcomp_sm
        exact hc.norm.aestronglyMeasurable
      have hF_int : IntervalIntegrable (fun v : ℝ => ‖compDerivExpr μ K Qf v a b‖)
          volume u t := by
        refine intervalIntegrable_of_aestronglyMeasurable_bound hu.2 hCmax0 hF_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
        have hv' := Set.uIoc_of_le hu.2 ▸ hv
        have hmem : v ∈ Set.Icc u t := ⟨le_of_lt hv'.1, hv'.2⟩
        calc |‖compDerivExpr μ K Qf v a b‖|
            = ‖compDerivExpr μ K Qf v a b‖ := abs_of_nonneg (norm_nonneg _)
          _ ≤ (Cval * CL * Delta) / d ^ 3 + CR * H v := hpt v hmem
          _ ≤ Cmax := by
              dsimp [Cmax]
              have h1 : CR * H v ≤ CR * (2 * DP / d ^ 3) :=
                mul_le_mul_of_nonneg_left (hH_ub v) hCR0
              linarith
      have hHcont_sub : ContinuousOn H (Set.Icc u t) :=
        hHcont.mono (Set.Icc_subset_Icc hu.1 le_rfl)
      have hH_int : IntervalIntegrable (fun v : ℝ => CR * H v) volume u t :=
        (hHcont_sub.intervalIntegrable_of_Icc hu.2).const_mul CR
      have hmajor_int : IntervalIntegrable
          (fun v : ℝ => Cval * CL * Delta / d ^ 3 + CR * H v) volume u t :=
        intervalIntegrable_const.add hH_int
      have hmono := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hu.2
        (f := fun v => compDerivExpr μ K Qf v a b)
      have hcomp_le : (∫ v in u..t, ‖compDerivExpr μ K Qf v a b‖) ≤
          ∫ v in u..t, (Cval * CL * Delta / d ^ 3 + CR * H v) := by
        refine intervalIntegral.integral_mono_on hu.2 hF_int hmajor_int ?_
        intro v hv
        exact hpt v hv
      have hInt_val : (∫ v in u..t, (Cval * CL * Delta / d ^ 3 + CR * H v)) =
          (Cval * CL * Delta / d ^ 3) * (t - u) + CR * ∫ v in u..t, H v := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hH_int,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        ring
      have hlen_le : (Cval * CL * Delta / d ^ 3) * (t - u) ≤
          Cval * CL * T0 * Delta / d ^ 3 := by
        have hnn : 0 ≤ Cval * CL * Delta / d ^ 3 := by positivity
        have hu_le : t - u ≤ T0 := by linarith [hu.1, ht.2]
        calc (Cval * CL * Delta / d ^ 3) * (t - u)
            ≤ (Cval * CL * Delta / d ^ 3) * T0 := mul_le_mul_of_nonneg_left hu_le hnn
          _ = Cval * CL * T0 * Delta / d ^ 3 := by ring
      calc ‖LV‖ = ‖∫ v in u..t, compDerivExpr μ K Qf v a b‖ := rfl
        _ ≤ ∫ v in u..t, ‖compDerivExpr μ K Qf v a b‖ := hmono
        _ ≤ ∫ v in u..t, (Cval * CL * Delta / d ^ 3 + CR * H v) := hcomp_le
        _ = (Cval * CL * Delta / d ^ 3) * (t - u) + CR * ∫ v in u..t, H v := hInt_val
        _ ≤ Cval * CL * T0 * Delta / d ^ 3 + CR * ∫ v in u..t, H v := by
            -- note integral over u..t equals ∫ r in u..t
            linarith
    have hV_bound : gradNormKernel (fun x y => V x y) a b ≤
        Cval * CL * T0 * Delta / d ^ 3 + CR * ∫ v in u..t, H v := by
      have hfd : fderiv ℝ (fun w : Phase => V w b) a = LV := hV_has.fderiv
      unfold gradNormKernel
      rw [hfd]
      exact hV_norm
    have hQeq_fun : Qf u = fun x y => bd (x, y) - V x y := by
      funext x y
      exact hQdecomp u hu.1 hu.2 (x, y)
    have hsub_bd : gradNormKernel (Qf u) a b ≤
        gradNormKernel (fun x y => bd (x, y)) a b +
          gradNormKernel (fun x y => V x y) a b := by
      have hbd := hbd_has a b
      have hV := hV_has
      have h := gradNormKernel_sub_le_of_hasFDeriv
        (A := fun x y => bd (x, y)) (B := fun x y => V x y)
        (DA := LA (a, b) - LB (a, b)) (DB := LV) (z := a) (z' := b)
        hbd hV
      have hnorm_bd : ‖LA (a, b) - LB (a, b)‖ = gradNormKernel (fun x y => bd (x, y)) a b := by
        unfold gradNormKernel
        rw [hbd.fderiv]
      have hnorm_V : ‖LV‖ = gradNormKernel (fun x y => V x y) a b := by
        unfold gradNormKernel
        rw [hV.fderiv]
      rw [hnorm_bd, hnorm_V] at h
      have hQfun : (fun x y => (fun x y => bd (x, y)) x y - (fun x y => V x y) x y) =
          (fun x y => bd (x, y) - V x y) := rfl
      have hq : gradNormKernel (Qf u) a b =
          gradNormKernel (fun x y => (fun x y => bd (x, y)) x y - (fun x y => V x y) x y) a b := by
        rw [hQfun, hQeq_fun]
      rw [hq]
      exact h
    refine hsub_bd.trans ?_
    have h1 := hbd_grad_bound a b
    have h2 := hV_bound
    calc gradNormKernel (fun x y => bd (x, y)) a b +
          gradNormKernel (fun x y => V x y) a b
        ≤ (Db + CP * CL + DP * CR) * Delta / d ^ 3 +
            (Cval * CL * T0 * Delta / d ^ 3 + CR * ∫ v in u..t, H v) :=
          add_le_add h1 h2
      _ = A_H + CR * ∫ v in u..t, H v := by
          dsimp [A_H, Cbd]
          ring
  have hH_gron := backward_gronwall (g := H) (a := (0 : ℝ)) (b := t)
    (A := A_H) (K := CR) ht.1 hCR0 hHcont (fun r _ => hH_nonneg r) hboundH
  have hsIcc : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1, hst⟩
  have hHs := hH_gron s hsIcc
  have hexp_le : Real.exp (CR * (t - 0)) ≤ Real.exp (CR * T0) := by
    apply Real.exp_le_exp.mpr
    have := ht.2
    nlinarith [hCR0, ht.2]
  have hQeq_s : gradNormKernel (qKernel hb hΦ N s t Tau) z z' =
      gradNormKernel (Qf s) z z' := by
    have hPeq : P s z z' = M6.m6CanonP hb hΦ N s Tau z z' := by
      simpa only [P, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) hs z z'
    have hPteq : Pt s z z' = M6.m6CanonP hb hΦ N s t z z' := by
      simpa only [Pt, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := t) hs z z'
    have hfun : qKernel hb hΦ N s t Tau = Qf s := by
      funext a b
      have hPeq' : P s a b = M6.m6CanonP hb hΦ N s Tau a b := by
        simpa only [P, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) hs a b
      have hPteq' : Pt s a b = M6.m6CanonP hb hΦ N s t a b := by
        simpa only [Pt, Pglob] using Pglob_eq_on_soft hb hΦ (N := N) (Tau := t) hs a b
      simp only [qKernel, Qf, hPeq', hPteq']
    rw [hfun]
  rw [hQeq_s]
  refine (hH_ge s (z, z')).trans (hHs.trans ?_)
  calc A_H * Real.exp (CR * (t - 0))
      ≤ A_H * Real.exp (CR * T0) := mul_le_mul_of_nonneg_left hexp_le hA_H0
    _ = C * Delta / d ^ 3 := by
        dsimp [A_H, C, Cbd]
        field_simp [ne_of_gt hd0]

end RieszChaos.ProofsB.E4Inc
