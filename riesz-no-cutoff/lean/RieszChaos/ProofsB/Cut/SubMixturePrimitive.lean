module

public import RieszChaos.ProofsB.Cut.MixJetShellField
public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Cut.MixScoreBasic
public import RieszChaos.ProofsB.Cut.SubMixtureLaw
public import RieszChaos.ProofsB.Cut.SubMixtureShellReg
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MovingRaw

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped InnerProductSpace

/-- Joint continuity, differentiability and continuity of the derivative of a parametric integral
against a probability measure, for bounded integrands with bounded derivatives. -/
theorem sub_mix_param_integral {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure Phase} [IsFiniteMeasure μ] (H : ℝ → X → Phase → ℝ)
    (L : ℝ → X → Phase → (X →L[ℝ] ℝ)) {B Bd : ℝ}
    (hH : Continuous (fun p : ℝ × X × Phase => H p.1 p.2.1 p.2.2))
    (hL : Continuous (fun p : ℝ × X × Phase => L p.1 p.2.1 p.2.2))
    (hHd : ∀ t x w, HasFDerivAt (fun y => H t y w) (L t x w) x)
    (hB : ∀ t x w, ‖H t x w‖ ≤ B) (hLB : ∀ t x w, ‖L t x w‖ ≤ Bd) :
    CutParam (fun t x => ∫ w, H t x w ∂μ) := by
  have hHc (t : ℝ) (x : X) : Continuous fun w => H t x w :=
    hH.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hLc (t : ℝ) (x : X) : Continuous fun w => L t x w :=
    hL.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hHx (w : Phase) : Continuous fun p : ℝ × X => H p.1 p.2 w :=
    hH.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hLx (w : Phase) : Continuous fun p : ℝ × X => L p.1 p.2 w :=
    hL.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hF : Continuous fun p : ℝ × X => ∫ w, H p.1 p.2 w ∂μ :=
    continuous_of_dominated (bound := fun _ => B) (fun p => (hHc p.1 p.2).aestronglyMeasurable)
      (fun p => ae_of_all _ fun w => hB _ _ _) (integrable_const _) (ae_of_all _ hHx)
  have hFd (t : ℝ) (x : X) : HasFDerivAt (fun y => ∫ w, H t y w ∂μ) (∫ w, L t x w ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y w => H t y w)
      (F' := fun y w => L t y w) (s := univ) (bound := fun _ => Bd) (μ := μ) Filter.univ_mem
      (Filter.Eventually.of_forall fun y => (hHc t y).aestronglyMeasurable)
      ((integrable_const B).mono' (hHc t x).aestronglyMeasurable (ae_of_all _ fun w => hB _ _ _))
      (hLc t x).aestronglyMeasurable (ae_of_all _ fun w y _ => hLB t y w) (integrable_const _)
      (ae_of_all _ fun w y _ => hHd t y w)
  have hLF : Continuous fun p : ℝ × X => ∫ w, L p.1 p.2 w ∂μ :=
    continuous_of_dominated (bound := fun _ => Bd) (fun p => (hLc p.1 p.2).aestronglyMeasurable)
      (fun p => ae_of_all _ fun w => hLB _ _ _) (integrable_const _) (ae_of_all _ hLx)
  exact ⟨hF, fun t x => (hFd t x).differentiableAt, hLF.congr fun p => (hFd p.1 p.2).fderiv.symm⟩

/-- The shifted characteristic at time `t` of the law at time `0`. -/
noncomputable def subPsi (D : CutTrial) (t : ℝ) (w : Phase) : Phase :=
  D.flow.Φ (micClamp D.T t) 0 w

theorem subPsi_continuous (D : CutTrial) : Continuous fun q : ℝ × Phase => subPsi D q.1 q.2 := by
  have hmap : Continuous (fun q : ℝ × Phase => (micClamp D.T q.1, q.2)) :=
    ((micClamp_continuous D.T).comp continuous_fst).prodMk continuous_snd
  change Continuous ((fun q : ℝ × Phase => D.flow.Φ q.1 0 q.2) ∘
    (fun q : ℝ × Phase => (micClamp D.T q.1, q.2)))
  exact D.frame.characteristics.contDiffOn.continuousOn.comp_continuous hmap
    (fun q => ⟨micClamp_mem D.hT _, mem_univ _⟩)

theorem subPsi_continuous_pair (D : CutTrial) :
    Continuous fun p : ℝ × Pos × Phase => subPsi D p.1 p.2.2 :=
  (subPsi_continuous D).comp (continuous_fst.prodMk continuous_snd.snd)

/-- Transport of a continuous integrand from the mixture law at time `micClamp t` to the
fixed law at time `0`. -/
theorem sub_mix_transport (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ}
    (hN : 1 ≤ N) {t : ℝ} (f : Phase → ℝ) (hf : Continuous f) :
    ∫ w, f w ∂vlasovMeasure (D.F N) (micClamp D.T t) =
      ∫ w, f (subPsi D t w) ∂vlasovMeasure (D.F N) 0 := by
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [D.hT]⟩
  have hmp := cut_sub_mix_law_transport D hm hN h0 (micClamp_mem D.hT t)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The shell field term of the symbol, as a parametric integral over the fixed law. -/
noncomputable def subGH (D : CutTrial) (r : ℝ) (N : ℕ) (t : ℝ) (x : Pos) (w : Phase) : ℝ :=
  ⟪D.a N (micClamp D.T t) (subPsi D t w),
    shellRieszKernel D.α D.χ r (position (subPsi D t w) - x)⟫_ℝ

noncomputable def subGL (D : CutTrial) (r : ℝ) (N : ℕ) (t : ℝ) (x : Pos) (w : Phase) :
    Pos →L[ℝ] ℝ :=
  (innerSL ℝ (D.a N (micClamp D.T t) (subPsi D t w))).comp
    ((fderiv ℝ (shellRieszKernel D.α D.χ r) (position (subPsi D t w) - x)).comp
      (-ContinuousLinearMap.id ℝ Pos))

set_option maxHeartbeats 500000 in
theorem sub_mix_G_param (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    {S : ℝ} (hA : Continuous (fun q : ℝ × Phase => D.a N (micClamp D.T q.1) q.2))
    (hS : ∀ t z, ‖D.a N (micClamp D.T t) z‖ ≤ S) :
    CutParam (fun t (x : Pos) => cut_mix_G D r N (micClamp D.T t) x) := by
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [D.hT]⟩
  have : IsProbabilityMeasure (vlasovMeasure (D.F N) 0) := D.prob N hN 0 h0
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0)
  have hKm : ContDiff ℝ 1 (shellRieszKernel D.α D.χ r) :=
    (mthree_kernel_smooth (α := D.α) D.hχ hr).of_le (by norm_cast)
  have hKc : Continuous (shellRieszKernel D.α D.χ r) := hKm.continuous
  have hKd : Continuous (fderiv ℝ (shellRieszKernel D.α D.χ r)) :=
    hKm.continuous_fderiv (by norm_num)
  obtain ⟨C, hC, HC⟩ := mthree_kernel_jet_bounds (α := D.α) D.hχ 1
  have hCr : ∀ s : ℝ, 0 ≤ C * r ^ s := fun s => mul_nonneg hC (Real.rpow_nonneg hr.le _)
  have hK0 (y : Pos) : ‖shellRieszKernel D.α D.χ r y‖ ≤ C * r ^ (-D.α) := by
    have h := HC r hr 0 (Nat.zero_le _) y
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h
    refine h.trans ?_
    split_ifs <;> simp [hCr]
  have hK1 (y : Pos) : ‖fderiv ℝ (shellRieszKernel D.α D.χ r) y‖ ≤ C * r ^ (-D.α - 1) := by
    have h := HC r hr 1 le_rfl y
    rw [norm_iteratedFDeriv_one] at h
    simp only [Nat.cast_one] at h
    refine h.trans ?_
    split_ifs <;> simp [hCr]
  have hPsi' := subPsi_continuous_pair D
  have hAc : Continuous fun p : ℝ × Pos × Phase => D.a N (micClamp D.T p.1) (subPsi D p.1 p.2.2) :=
    hA.comp (continuous_fst.prodMk hPsi')
  have hQc : Continuous fun p : ℝ × Pos × Phase => position (subPsi D p.1 p.2.2) - p.2.1 :=
    (continuous_fst.comp hPsi').sub (continuous_fst.comp continuous_snd)
  have hHc : Continuous fun p : ℝ × Pos × Phase => subGH D r N p.1 p.2.1 p.2.2 :=
    hAc.inner (hKc.comp hQc)
  have hLc : Continuous fun p : ℝ × Pos × Phase => subGL D r N p.1 p.2.1 p.2.2 :=
    ((innerSL ℝ).continuous.comp hAc).clm_comp ((hKd.comp hQc).clm_comp continuous_const)
  have hHd (t : ℝ) (x : Pos) (w : Phase) :
      HasFDerivAt (fun y => subGH D r N t y w) (subGL D r N t x w) x := by
    have h1 : HasFDerivAt (fun y : Pos => position (subPsi D t w) - y)
        (-ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).const_sub _
    have h2 : HasFDerivAt (shellRieszKernel D.α D.χ r)
        (fderiv ℝ (shellRieszKernel D.α D.χ r) (position (subPsi D t w) - x))
        (position (subPsi D t w) - x) :=
      (hKm.differentiable (by norm_num) _).hasFDerivAt
    exact (innerSL ℝ (D.a N (micClamp D.T t) (subPsi D t w))).hasFDerivAt.comp x
      (h2.comp x h1)
  have hB (t : ℝ) (x : Pos) (w : Phase) : ‖subGH D r N t x w‖ ≤ S * (C * r ^ (-D.α)) := by
    unfold subGH
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hS t _) (hK0 _) (norm_nonneg _) hS0)
  have hM (y : Pos) :
      ‖(fderiv ℝ (shellRieszKernel D.α D.χ r) y).comp (-ContinuousLinearMap.id ℝ Pos)‖ ≤
        C * r ^ (-D.α - 1) := by
    have h1 : ‖-ContinuousLinearMap.id ℝ Pos‖ ≤ 1 := by
      rw [norm_neg]
      exact ContinuousLinearMap.norm_id_le
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ (shellRieszKernel D.α D.χ r) y‖ * ‖-ContinuousLinearMap.id ℝ Pos‖
        ≤ (C * r ^ (-D.α - 1)) * 1 := mul_le_mul (hK1 y) h1 (norm_nonneg _) (hCr _)
      _ = C * r ^ (-D.α - 1) := mul_one _
  have hLB (t : ℝ) (x : Pos) (w : Phase) :
      ‖subGL D r N t x w‖ ≤ S * (C * r ^ (-D.α - 1)) := by
    unfold subGL
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ (hM _) (norm_nonneg _) hS0)
    rw [innerSL_apply_norm]
    exact hS t _
  have key := sub_mix_param_integral (μ := vlasovMeasure (D.F N) 0) (subGH D r N)
    (subGL D r N) (B := S * (C * r ^ (-D.α))) (Bd := S * (C * r ^ (-D.α - 1)))
    hHc hLc hHd hB hLB
  have hG (t : ℝ) (x : Pos) :
      cut_mix_G D r N (micClamp D.T t) x =
        ∫ w, subGH D r N t x w ∂vlasovMeasure (D.F N) 0 := by
    have hf : Continuous fun w : Phase =>
        ⟪D.a N (micClamp D.T t) w, shellRieszKernel D.α D.χ r (position w - x)⟫_ℝ :=
      (hA.comp (continuous_const.prodMk continuous_id)).inner
        (hKc.comp (continuous_fst.sub continuous_const))
    unfold cut_mix_G
    exact sub_mix_transport D hm hN _ hf
  have he : (fun t (x : Pos) => cut_mix_G D r N (micClamp D.T t) x) =
      fun t x => ∫ w, subGH D r N t x w ∂vlasovMeasure (D.F N) 0 :=
    funext fun t => funext fun x => hG t x
  rw [he]
  exact key

/-- The field term `c` of the mixture, as a parametric integral over the fixed law. -/
noncomputable def subCH (D : CutTrial) (r : ℝ) (N : ℕ) (t : ℝ) (w : Phase) : ℝ :=
  ⟪D.a N (micClamp D.T t) (subPsi D t w),
    shellRieszField D.α D.χ r (D.F N) (micClamp D.T t) (position (subPsi D t w))⟫_ℝ

set_option maxHeartbeats 500000 in
theorem sub_mix_c_param (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r)
    {S : ℝ} (hA : Continuous (fun q : ℝ × Phase => D.a N (micClamp D.T q.1) q.2))
    (hS : ∀ t z, ‖D.a N (micClamp D.T t) z‖ ≤ S)
    (hE : CutParam (fun t (z : Phase) => shellRieszField D.α D.χ r (D.F N)
      (micClamp D.T t) (position z))) :
    CutParam (fun t (_ : Pos) => cut_mix_c D r N (micClamp D.T t)) := by
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [D.hT]⟩
  have : IsProbabilityMeasure (vlasovMeasure (D.F N) 0) := D.prob N hN 0 h0
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 0)
  obtain ⟨CE, hCE, HE⟩ := cut_mix_shell_field_jets D hm
  have hEb (t : ℝ) (x : Pos) :
      ‖shellRieszField D.α D.χ r (D.F N) (micClamp D.T t) x‖ ≤ CE * r ^ (3 - D.α) := by
    have h := (HE N hN r hr (micClamp D.T t) (micClamp_mem D.hT t)).2 0 (by norm_num) x
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] using h
  have hPsi' := subPsi_continuous_pair D
  have hAc : Continuous fun p : ℝ × Pos × Phase => D.a N (micClamp D.T p.1) (subPsi D p.1 p.2.2) :=
    hA.comp (continuous_fst.prodMk hPsi')
  have hEc : Continuous fun p : ℝ × Pos × Phase =>
      shellRieszField D.α D.χ r (D.F N) (micClamp D.T p.1) (position (subPsi D p.1 p.2.2)) :=
    hE.cont.comp (continuous_fst.prodMk hPsi')
  have hHc : Continuous fun p : ℝ × Pos × Phase => subCH D r N p.1 p.2.2 :=
    hAc.inner hEc
  have hB (t : ℝ) (w : Phase) : ‖subCH D r N t w‖ ≤ S * (CE * r ^ (3 - D.α)) := by
    unfold subCH
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hS t _) (hEb t _) (norm_nonneg _) hS0)
  have key := sub_mix_param_integral (μ := vlasovMeasure (D.F N) 0) (X := Pos)
    (fun t _ w => subCH D r N t w) (fun _ _ _ => (0 : Pos →L[ℝ] ℝ))
    (B := S * (CE * r ^ (3 - D.α))) (Bd := 0) hHc continuous_const
    (fun t x w => hasFDerivAt_const (subCH D r N t w) x) (fun t _ w => hB t w)
    (fun t x w => by simp)
  have hGc (t : ℝ) :
      cut_mix_c D r N (micClamp D.T t) =
        ∫ w, subCH D r N t w ∂vlasovMeasure (D.F N) 0 := by
    have hf : Continuous fun w : Phase =>
        ⟪D.a N (micClamp D.T t) w,
          shellRieszField D.α D.χ r (D.F N) (micClamp D.T t) (position w)⟫_ℝ :=
      (hA.comp (continuous_const.prodMk continuous_id)).inner
        (hE.cont.comp (continuous_const.prodMk continuous_id))
    unfold cut_mix_c
    exact sub_mix_transport D hm hN _ hf
  have he : (fun t (_ : Pos) => cut_mix_c D r N (micClamp D.T t)) =
      fun t (_ : Pos) => ∫ w, subCH D r N t w ∂vlasovMeasure (D.F N) 0 :=
    funext fun t => funext fun _ => hGc t
  rw [he]
  exact key

/-- Uniform in time log-derivative bounds of the mixture law, for fixed particle number. -/
theorem sub_mix_ratio_uniform (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 2 (D.F N t) ∧ (∀ z, 0 < D.F N t z) ∧
      (∀ z, ‖fderiv ℝ (D.F N t) z‖ ≤ A * D.F N t z) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 (D.F N t) z‖ ≤ A * D.F N t z) := by
  let hf := cut_mix_flat D hm
  obtain ⟨G, hG, hF⟩ := cut_mix_canonical D hm
  obtain ⟨A₁, hA₁, hD₁⟩ := zlg_deriv D.hα hf hG (n := 1) one_pos
    (show 0 < (1:ℝ)/8 by norm_num) (by norm_num)
  obtain ⟨A₂, hA₂, hD₂⟩ := zlg_deriv D.hα hf hG (n := 2) two_pos
    (show 0 < (1:ℝ)/8 by norm_num) (by norm_num)
  let η := cut_mix_rate N
  let F := zlgF D.hα hf G η
  have hη := cut_mix_rate_mem hN
  let U := η ^ (-(2*((1:ℝ)/8)))
  have hU : 0 ≤ U := Real.rpow_nonneg hη.1.le _
  refine ⟨(A₁ + A₂) * U, by positivity, fun t ht => ?_⟩
  have hp (z : Phase) : 0 < F t z :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (hη.2.trans (by norm_num))) (hf.nonnegative t ht z))
      (mul_pos hη.1 (zlgG_pos D.hα hf hG t z))
  have hg : ContDiff ℝ 2 (D.g t) := (hf.schwartz.contDiff t ht).of_le (by norm_num)
  have hGc : ContDiff ℝ 2 (zlgG D.hα hf G t) :=
    (zlgG_contDiff D.hα hf hG ht).of_le (by norm_num)
  have hcd : ContDiff ℝ 2 (F t) := by
    unfold F zlgF
    exact (contDiff_const.mul hg).add (contDiff_const.mul hGc)
  rw [hF N t ht]
  refine ⟨hcd, hp, fun z => ?_, fun z => ?_⟩
  · rw [← norm_iteratedFDeriv_one]
    refine (hD₁ η hη t ht z).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hU) (hp z).le
  · refine (hD₂ η hη t ht z).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hU) (hp z).le

theorem sub_mix_score_sup (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) :
    ∃ S : ℝ, ∀ t ∈ profileTimeInterval D.T, ∀ z, ‖velocityScore (D.F N) t z‖ ≤ S := by
  obtain ⟨A, hA, H⟩ := sub_mix_ratio_uniform D hm hN
  refine ⟨A, fun t ht z => ?_⟩
  obtain ⟨hcd, hpos, h₁, h₂⟩ := H t ht
  exact (cut_mix_score_from_ratios (f := D.F N) (t := t) hcd hpos hA h₁ h₂).1 z

/-- The symbol of a mixture trial is bounded uniformly in time, for fixed particle number. -/
theorem sub_mix_symbol_sup (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : cut_mix_symbol D) {N : ℕ} (hN : 1 ≤ N) :
    ∃ S : ℝ, ∀ t ∈ profileTimeInterval D.T, ∀ z, ‖D.a N t z‖ ≤ S := by
  rcases ha with ha | ⟨_, ha⟩
  · obtain ⟨S, hS⟩ := sub_mix_score_sup D hm hN
    exact ⟨S, fun t ht z => by rw [ha N]; exact hS t ht z⟩
  · obtain ⟨C, _, H⟩ := ha.jets 0 one_pos
    refine ⟨C * (N:ℝ) ^ (1:ℝ), fun t ht z => ?_⟩
    have h := (H N hN t ht).2 0 le_rfl z
    simpa only [norm_iteratedFDeriv_zero] using h

set_option maxHeartbeats 710000 in
/-- The actual shell kernel has continuous time dependence and continuous
phase derivatives under the mixture law. No time derivative of the score enters. -/
theorem cut_sub_mix_shell_param (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : cut_mix_symbol D)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    CutParam (fun t (q : Phase × Phase) => cut_mix_q D r N
      (micClamp D.T t) q.1 q.2) := by
  obtain ⟨S, hS⟩ := sub_mix_symbol_sup D hm ha hN
  have hS' : ∀ t z, ‖D.a N (micClamp D.T t) z‖ ≤ S :=
    fun t z => hS _ (micClamp_mem D.hT t) z
  have hA : CutParam (fun t (z : Phase) => D.a N (micClamp D.T t) z) := by
    have h := cut_path_symbol_all D N hN
    unfold cut_moving_symbol at h
    have hcl (t : ℝ) : micClamp D.T t = flowClamp D.T t := by
      unfold micClamp flowClamp
      rw [min_comm]
    simpa only [hcl] using h
  have hE := cut_sub_mix_shell_field_param D hm hN hr
  have hG := sub_mix_G_param D hm hN hr hA.cont hS'
  have hC := sub_mix_c_param D hm hN hr hA.cont hS' hE
  have hK : ContDiff ℝ 1 (fun q : Phase × Phase =>
      shellRieszKernel D.α D.χ r (position q.1 - position q.2)) :=
    ((mthree_kernel_smooth (α := D.α) D.hχ hr).of_le (by norm_cast)).comp
      (contDiff_fst.fst.sub contDiff_snd.fst)
  have hq1 : CutParam (fun (_ : ℝ) (q : Phase × Phase) => q.1) :=
    cut_param_smooth contDiff_snd.fst
  have hpos1 : CutParam (fun (_ : ℝ) (q : Phase × Phase) => position q.1) :=
    cut_param_smooth contDiff_snd.fst.fst
  have hpos2 : CutParam (fun (_ : ℝ) (q : Phase × Phase) => position q.2) :=
    cut_param_smooth contDiff_snd.snd.fst
  have hswap : CutParam (fun (_ : ℝ) (q : Phase × Phase) => (q.2, q.1)) :=
    cut_param_smooth (contDiff_snd.snd.prodMk contDiff_snd.fst)
  have hKq : CutParam (fun (_ : ℝ) (q : Phase × Phase) =>
      shellRieszKernel D.α D.χ r (position q.1 - position q.2)) :=
    cut_param_smooth (hK.comp contDiff_snd)
  have hlin : CutParam (fun t (q : Phase × Phase) => ⟪D.a N (micClamp D.T t) q.1,
      shellRieszKernel D.α D.χ r (position q.1 - position q.2) -
        shellRieszField D.α D.χ r (D.F N) (micClamp D.T t) (position q.1)⟫_ℝ) :=
    cut_param_inner (cut_param_comp (f := fun (_ : ℝ) (q : Phase × Phase) => q.1) hq1 hA)
      (cut_param_sub hKq
        (cut_param_comp (f := fun (_ : ℝ) (q : Phase × Phase) => q.1) hq1 hE))
  have hlin' := cut_param_comp hswap hlin
  have hGz := cut_param_comp hpos1 hG
  have hGw := cut_param_comp hpos2 hG
  have hcq := cut_param_comp hpos1 hC
  have hnest := cut_param_pair
    (cut_param_pair (cut_param_pair (cut_param_pair hlin hlin') hGz) hGw) hcq
  have hg : ContDiff ℝ 1 (fun p : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      (p.1.1.1.1 + p.1.1.1.2) - (p.1.1.2 + p.1.2) + 2 * p.2) := by
    fun_prop
  exact cut_param_map hnest hg

theorem cut_sub_mix_primitive_smooth (D : CutTrial) (hΦ : cut_flow_smooth D)
    {N : ℕ} {r h : ℝ}
    (hβ : CutParam (fun t (q : Phase × Phase) => cut_mix_q D r N
      (micClamp D.T t) q.1 q.2)) :
    ContDiff ℝ 1 (fun q : ℝ × Phase × Phase => cut_mix_p D h r N q.1 q.2.1 q.2.2) := by
  let β (t : ℝ) (q : Phase × Phase) := cut_mix_q D r N
      (micClamp D.T t) q.1 q.2
  have he (q : ℝ × Phase × Phase) : (∫ u in (0:ℝ)..h, (1-u/h) •
      β (micClamp D.T (q.1+u))
        (D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.1,
          D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.2)) =
      cut_mix_p D h r N q.1 q.2.1 q.2.2 := by
    unfold β cut_mix_p micTriKernel
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [micClamp_of_mem (micClamp_mem D.hT _),smul_eq_mul]
  have H' := cut_sub_triangular_smooth D hΦ β hβ h
  simpa only [he] using H'

end RieszChaos.ProofsB
