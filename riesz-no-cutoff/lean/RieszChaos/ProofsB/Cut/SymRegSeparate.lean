module
public import RieszChaos.ProofsB.Cut.SymRegPrimitive
public import RieszChaos.ProofsB.Cut.MarkAddTransport
public import RieszChaos.ProofsB.Mid.MidDriftCenterOfKernel
@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem cut_sym_center_of_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    (F : Phase → Phase → ℝ) (hm : Measurable (Function.uncurry F))
    (hcomm : ∀ z w, F z w = F w z) {B : ℝ} (hB : ∀ z w, ‖F z w‖ ≤ B) :
    Measurable (Function.uncurry (separatelyCentredKernel μ F)) ∧
    IsSeparatelyCentred μ (separatelyCentredKernel μ F) := by
  have hi (z : Phase) : Integrable (F z) μ :=
    (integrable_const B).mono'
      (hm.comp (measurable_prodMk_left (x := z))).aestronglyMeasurable
      (ae_of_all _ (hB z))
  have hI : Integrable (Function.uncurry F) (μ.prod μ) :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun q => hB q.1 q.2)
  obtain ⟨h₁,_,h₃⟩ := cut_symbol_center (K := F) hcomm hm hi hI
  exact ⟨h₁,h₃⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem cut_sym_Q_center (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) (N : ℕ)
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ profileTimeInterval D.T) :
    Measurable (Function.uncurry (cut_sym_Q D R N r t)) ∧
    IsSeparatelyCentred (vlasovMeasure D.g t) (cut_sym_Q D R N r t) := by
  let μ := vlasovMeasure D.g t
  let _ : IsProbabilityMeasure μ := h.base.isProbabilityMeasure_vlasovMeasure h.frame ht
  let S := cut_sym_pre_kernel D R N r
  let F (z w : Phase) := S t (z,w)
  obtain ⟨hS,B,C,hB,hC,HB⟩ := cut_sym_pre_reg D R h N hr
  have hs : CutParam S := hS
  have ho (z w : Phase) : F z w = F w z := by
    unfold F S cut_sym_pre_kernel
    exact mthree_raw_symbol_shell_comm 2 D.χ r
      (mthree_truncated_symbol D.χ (R N) (D.a 0) (micClamp D.T t)) z w
  have hc (z w : Phase) : ‖F z w‖ ≤ B := by
    change ‖S t (z,w)‖ ≤ B
    exact (HB t (z,w)).1
  have hmap : Continuous (fun q : Phase×Phase => (t,q)) := continuous_const.prodMk continuous_id
  have hC : Continuous (Function.uncurry F) := by
    change Continuous (Function.uncurry S ∘ (fun q : Phase×Phase => (t,q)))
    exact hs.cont.comp hmap
  have he : cut_sym_Q D R N r t = separatelyCentredKernel μ F := by
    unfold cut_sym_Q cut_mid_Q F S cut_sym_pre_kernel mthree_raw_symbol_shell
    rw [micClamp_of_mem ht]
  rw [he]
  exact cut_sym_center_of_bound (μ:=μ) F hC.measurable ho hc

set_option maxHeartbeats 610000 in
theorem cut_sym_p_center (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) (N : ℕ)
    {r l s : ℝ} (hr : 0 < r) (hl : 0 < l) (hs : s ∈ profileTimeInterval D.T) :
    IsSeparatelyCentred (vlasovMeasure D.g s) (cut_sym_p D R N r l s) := by
  let μ := vlasovMeasure D.g s
  let _ : IsProbabilityMeasure μ := h.base.isProbabilityMeasure_vlasovMeasure h.frame hs
  obtain ⟨hQ,B,C,hB,hC,HB⟩ := cut_sym_Q_reg D R h N hr
  let β := cut_sym_Q D R N r
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  have hpres (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      MeasurePreserving (D.flow.Φ t s) μ (vlasovMeasure D.g t) := by
    have H := (h.frame.pushes_measure t ht).comp (h.frame.pushes_measure_backward s hs)
    have he : (D.flow.Φ t 0) ∘ (D.flow.Φ 0 s) = D.flow.Φ t s :=
      funext fun x => h.frame.characteristics.composition t ht 0 h0 s hs x
    rwa [he] at H
  refine cut_mark_primitive_center D.hT hl hs hpres
    (fun t ht => (cut_sym_Q_center D R h N hr ht).2)
    (fun t ht => (cut_sym_Q_center D R h N hr ht).1)
    (fun t _ => cut_sym_Q_comm D R N r t) ?_
  intro z
  let τ := (volume : Measure ℝ).restrict (Ioc 0 l)
  let _ : IsFiniteMeasure τ := ⟨by dsimp [τ]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let t (p : Phase×ℝ) := micClamp D.T (s+p.2)
  let F (p : Phase×ℝ) := (1-p.2/l) *
    β (t p) (D.flow.Φ (t p) s z) (D.flow.Φ (t p) s p.1)
  have ht : Continuous t := (micClamp_continuous D.T).comp (continuous_const.add continuous_snd)
  have hΦ := cut_path_flow_all D
  have h₁ : Continuous (fun p : Phase×ℝ => D.flow.Φ (t p) s z) :=
    hΦ.continuous.comp (ht.prodMk (continuous_const (y := (s,z))))
  have h₂ : Continuous (fun p : Phase×ℝ => D.flow.Φ (t p) s p.1) :=
    hΦ.continuous.comp (ht.prodMk (continuous_const.prodMk continuous_fst))
  have hF : Continuous F := by
    have H := hQ.cont.comp ( (continuous_const.add continuous_snd : Continuous (fun p : Phase×ℝ => s+p.2)).prodMk (h₁.prodMk h₂))
    exact (continuous_const.sub (continuous_snd.div_const _)).mul H
  refine (integrable_const B).mono' hF.aestronglyMeasurable ?_
  have ha : ∀ᵐ p : Phase×ℝ ∂(μ.prod τ), p.2 ∈ Ioc 0 l :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ha] with p hp
  have hw : |1-p.2/l| ≤ 1 := by
    rw [abs_le]
    exact ⟨by have := (div_le_one hl).mpr hp.2; linarith,
      by have := div_nonneg hp.1.le hl.le; linarith⟩
  change ‖F p‖ ≤ B
  unfold F
  rw [norm_mul,Real.norm_eq_abs (1-p.2/l)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans
    (HB (s+p.2) (D.flow.Φ (t p) s z,D.flow.Φ (t p) s p.1)).1

theorem cut_sym_drift_center (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) (N : ℕ)
    {r l s : ℝ} (hr : 0 < r) (hl : 0 < l) (hs : s ∈ Icc 0 D.T) (i : Phase) :
    (∫ j,micTriDrift D.T l (cut_sym_Q D R N r) D.flow.Φ s i j ∂vlasovMeasure D.g s) = 0 := by
  obtain ⟨_,B,C,hB,_,HB⟩ := cut_sym_Q_reg D R h N hr
  refine mid_drift_center_of_kernel h.base h.frame _ (cut_sym_Q_continuousOn D R h N hr)
    hB (fun t ht i j => ?_) (fun t ht => (cut_sym_Q_center D R h N hr ht).2.1) hl
    (profileTimeInterval_subset hs) i
  simpa only [micClamp_of_mem ht,Real.norm_eq_abs] using (HB t (i,j)).1

end RieszChaos.ProofsB
