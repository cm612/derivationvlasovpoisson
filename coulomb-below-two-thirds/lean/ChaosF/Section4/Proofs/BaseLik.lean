module

public import ChaosF.Section4.Proofs.FrameSliceTransfer
public import ChaosF.Gen.DensBasicF
public import ChaosF.Section2.Proofs.LikStopTimeFacts

/-! # Base-data copies of the Section 2 likelihood chain (prefix `bl_`), for use below `TestedProb`.

Copies of `lk_sp_cont`, `lk_ld_likelihood_eq`, `likelihood_derivative_proof`, `stopTime_facts_proof`,
`likelihood_transfer_proof` with `ChaosData` replaced by `BaseData` (only the score-derivative clauses are
not needed: `log f` is differentiated by `bl_logf`, the copy of `gcl_logf_hasDerivAt`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos
open ChaosF ChaosF.BarrierProofs

lemma bl_dens_fderiv {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {u0 : ℝ} (hu0 : u0 ∈ paddedWindow T pad) (z : Phase) :
    HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u0, z)) (u0, z) := by
  have hW : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hopen : paddedWindow T pad ×ˢ (univ : Set Phase) ∈ nhds (u0, z) :=
    (hW.prod isOpen_univ).mem_nhds ⟨hu0, mem_univ _⟩
  have hca : ContDiffAt ℝ 4 (fun p : ℝ × Phase => f p.1 p.2) (u0, z) :=
    hf.toDensData.smooth4.contDiffAt hopen
  exact (hca.differentiableAt (by norm_num)).hasFDerivAt

lemma bl_logf {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {u0 : ℝ} (hu0 : u0 ∈ paddedWindow T pad) (p : ℝ → Phase) (F : Pos)
    (hp : HasDerivAt p ((p u0).2, F) u0) :
    HasDerivAt (fun u => Real.log (f u (p u)))
      (-inner ℝ (score f u0 (p u0)) (F - E f u0 (p u0).1)) u0 := by
  have hD := bl_dens_fderiv hf hu0 (p u0)
  have hΦ : HasDerivAt (fun u : ℝ => (u, p u)) ((1:ℝ), ((p u0).2, F)) u0 :=
    (hasDerivAt_id' u0).prodMk hp
  have hcomp := hD.comp_hasDerivAt u0 hΦ
  have hne : f u0 (p u0) ≠ 0 := (hf.positive u0 hu0 (p u0)).ne'
  have hlog := hcomp.log hne
  have hEq := hf.equation u0 hu0 (p u0)
  have hsplit : ((1:ℝ), ((p u0).2, F)) = ((1:ℝ), ((p u0).2, E f u0 (p u0).1)) +
      ((0:ℝ), ((0:Pos), F - E f u0 (p u0).1)) := by
    ext <;> simp
  have hD1 : fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u0, p u0) ((1:ℝ), ((p u0).2, F)) =
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u0, p u0)
        ((0:ℝ), ((0:Pos), F - E f u0 (p u0).1)) := by
    rw [hsplit, map_add, hEq, zero_add]
  have hL : HasFDerivAt (fun y : Pos => ((u0, ((p u0).1, y)) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ Pos Pos)) (p u0).2 :=
    (hasFDerivAt_const u0 (p u0).2).prodMk (hasFDerivAt_prodMk_right (p u0).1 (p u0).2)
  have hh := hD.comp (p u0).2 hL
  have hG : HasFDerivAt (fun y : Pos => Real.log (f u0 ((p u0).1, y)))
      ((f u0 (p u0))⁻¹ • ((fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (u0, p u0)).comp
        ((0 : Pos →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ Pos Pos)))) (p u0).2 :=
    hh.log hne
  have hval : fderiv ℝ (fun y : Pos => Real.log (f u0 ((p u0).1, y))) (p u0).2 (F - E f u0 (p u0).1) =
      (f u0 (p u0))⁻¹ * fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (u0, p u0)
        ((0:ℝ), ((0:Pos), F - E f u0 (p u0).1)) := by
    rw [hG.fderiv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.inr_apply, smul_eq_mul]
  have hscore : -inner ℝ (score f u0 (p u0)) (F - E f u0 (p u0).1) =
      fderiv ℝ (fun y : Pos => Real.log (f u0 ((p u0).1, y))) (p u0).2 (F - E f u0 (p u0).1) := by
    unfold score gradient
    rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    simp
  refine hlog.congr_deriv ?_
  rw [hD1, div_eq_inv_mul]
  exact hval.symm.trans hscore.symm

lemma bl_ld_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {N : ℕ}
    {K : Pos → Pos} (hgrp : ∀ s t (Z : Config N), General.flow K s (General.flow K t Z) = General.flow K (s + t) Z)
    {Z : Config N} (hZ : Z ∈ General.goodInitial K) {u : ℝ} (hu : u ∈ paddedWindow T pad) :
    General.likelihood K f u Z =
      Real.log (∏ i, f 0 (Z i)) - ∑ i, Real.log (f u (General.flow K u Z i)) := by
  classical
  have hprod : Real.log (∏ i, f u (General.flow K u Z i)) =
      ∑ i, Real.log (f u (General.flow K u Z i)) :=
    Real.log_prod (fun i _ => (hf.positive u hu _).ne')
  unfold General.likelihood
  rw [if_pos hZ, lk_ld_density_flow hgrp hZ u, RepulsiveChaos.referenceDensity, hprod]

theorem bl_ld_derivative {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {N : ℕ} (hN : 1 ≤ N) :
    (∀ Z : Config N, General.likelihood K f 0 Z = 0) ∧
    ∀ Z : Config N, Z ∈ General.goodInitial K → ∀ t ∈ Icc 0 T,
      HasDerivAt (fun u => General.likelihood K f u Z) (General.likelihoodRate K f t (General.flow K t Z)) t := by
  have hgrp := (bf_flow_general K hK N hN).2.2.2.2.1
  refine ⟨fun Z => lk_ld_zero hgrp Z, fun Z hZ t ht => ?_⟩
  have hpad : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hsum : HasDerivAt (fun u => ∑ i, Real.log (f u (General.flow K u Z i)))
      (∑ i, -inner ℝ (score f t (General.flow K t Z i))
        (CoulombCutoff.particleForce K (General.flow K t Z) i - E f t (General.flow K t Z i).1)) t := by
    have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin N)))
      (A := fun i u => Real.log (f u (General.flow K u Z i)))
      (A' := fun i => -inner ℝ (score f t (General.flow K t Z i))
        (CoulombCutoff.particleForce K (General.flow K t Z) i - E f t (General.flow K t Z i).1))
      (fun i _ => bl_logf hf hpad (fun u => General.flow K u Z i)
        (CoulombCutoff.particleForce K (General.flow K t Z) i) (lk_ld_flow_hasDerivAt hZ t i))
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  have hev : (fun u => General.likelihood K f u Z) =ᶠ[nhds t]
      (fun u => Real.log (∏ i, f 0 (Z i)) - ∑ i, Real.log (f u (General.flow K u Z i))) := by
    filter_upwards [(show IsOpen (paddedWindow T pad) from isOpen_Ioo).mem_nhds hpad] with u hu
    exact bl_ld_eq hf hgrp hZ hu
  have hfin := ((hasDerivAt_const t (Real.log (∏ i, f 0 (Z i)))).sub hsum).congr_of_eventuallyEq hev
  convert hfin using 1
  unfold General.likelihoodRate
  simp [Finset.sum_neg_distrib]

lemma bl_lk_cont {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    ContinuousOn (fun u => General.likelihood K f u Z) (Icc 0 T) := by
  by_cases hZ : Z ∈ General.goodInitial K
  · intro t ht
    exact ((bl_ld_derivative hK hf hN).2 Z hZ t ht).continuousAt.continuousWithinAt
  · have hconst : (fun u => General.likelihood K f u Z) = fun _ => 0 := by
      funext u
      unfold General.likelihood
      rw [if_neg hZ]
    rw [hconst]
    exact continuousOn_const

theorem bl_stop_facts {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c H : ℝ} (hH : 0 < H) {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (General.stopTime (N := N) K f T H) ∧
    (∀ Z : Config N, General.stopTime K f T H Z ∈ Icc 0 T) ∧
    (∀ Z : Config N, ∀ t ∈ Icc 0 (General.stopTime K f T H Z), General.likelihood K f t Z ≤ H) ∧
    (∀ Z : Config N, General.stopTime K f T H Z < T → General.likelihood K f (General.stopTime K f T H Z) Z = H) := by
  have hh : ∀ Z : Config N, _ := fun Z =>
    RepulsiveChaos.compact_hit_facts hf.T_pos.le (bl_lk_cont hK hf hN Z)
      (by rw [lk_sp_zero hK hN Z]; exact hH)
  have hmemI : ∀ Z : Config N, General.stopTime K f T H Z ∈ Icc 0 T := fun Z => (hh Z).2.1
  refine ⟨?_, hmemI, fun Z => (hh Z).2.2.1, fun Z => (hh Z).2.2.2⟩
  apply measurable_of_Iic
  intro r
  by_cases hrT : T ≤ r
  · convert MeasurableSet.univ (α := Config N) using 1
    ext Z
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    exact (hmemI Z).2.trans hrT
  by_cases hr0 : r < 0
  · convert MeasurableSet.empty (α := Config N) using 1
    ext Z
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
    exact not_le.mpr (hr0.trans_le (hmemI Z).1)
  have hr : r ∈ Icc 0 T := ⟨le_of_not_gt hr0, (lt_of_not_ge hrT).le⟩
  let Q : Config N → EReal := fun Z =>
    ⨆ u : Icc (0:ℝ) r, ((General.likelihood K f u.val Z : ℝ) : EReal)
  have hQ : Measurable Q := by
    have hm (u : Icc (0:ℝ) r) : Measurable (fun Z : Config N => ((General.likelihood K f u.val Z : ℝ) : EReal)) :=
      continuous_coe_real_ereal.measurable.comp
        (fst_lk_meas hf hK hN (u := u.val)
          ⟨by linarith [u.property.1, hf.pad_pos], by linarith [u.property.2, hr.2, hf.pad_pos]⟩)
    have hco (Z : Config N) : Continuous (fun u : Icc (0:ℝ) r => ((General.likelihood K f u.val Z : ℝ) : EReal)) := by
      have hC := (bl_lk_cont hK hf hN Z).mono (Icc_subset_Icc_right hr.2)
      have hb : Continuous (fun u : Icc (0:ℝ) r => General.likelihood K f u.val Z) :=
        continuousOn_iff_continuous_domRestrict.mp hC
      exact continuous_coe_real_ereal.comp hb
    have h := measurable_iSup_of_lowerSemicontinuous hm (fun Z => (hco Z).lowerSemicontinuous)
    convert h using 1
    funext Z
    simp only [Q, iSup_apply]
  have he : (General.stopTime (N := N) K f T H) ⁻¹' Iic r = {Z | ((H : ℝ) : EReal) ≤ Q Z} := by
    ext Z
    simp only [mem_preimage, mem_Iic, mem_setOf_eq]
    constructor
    · intro hz
      have ht : General.stopTime K f T H Z < T := hz.trans_lt (lt_of_not_ge hrT)
      have heq : General.likelihood K f (General.stopTime K f T H Z) Z = H := (hh Z).2.2.2 ht
      have hts : General.stopTime K f T H Z ∈ Icc 0 T := hmemI Z
      let u : Icc (0:ℝ) r := ⟨General.stopTime K f T H Z, hts.1, hz⟩
      have hle := le_iSup (fun v : Icc (0:ℝ) r => ((General.likelihood K f v.val Z : ℝ) : EReal)) u
      change ((General.likelihood K f (General.stopTime K f T H Z) Z : ℝ) : EReal) ≤ Q Z at hle
      rw [heq] at hle
      exact hle
    · intro hq
      obtain ⟨u, hu, humax⟩ := isCompact_Icc.exists_isMaxOn
        (show (Icc (0:ℝ) r).Nonempty from ⟨0, le_rfl, hr.1⟩)
        ((bl_lk_cont hK hf hN Z).mono (Icc_subset_Icc_right hr.2))
      have hle : Q Z ≤ ((General.likelihood K f u Z : ℝ) : EReal) := by
        refine iSup_le fun v => ?_
        rw [EReal.coe_le_coe_iff]
        exact humax v.property
      have hhit : H ≤ General.likelihood K f u Z := EReal.coe_le_coe_iff.mp (hq.trans hle)
      have hsbd : BddBelow ({T} ∪ {t ∈ Icc 0 T | H ≤ General.likelihood K f t Z}) :=
        ⟨0, fun t ht => by
          rcases ht with ht | ht
          · rw [mem_singleton_iff.mp ht]; exact hf.T_pos.le
          · exact ht.1.1⟩
      exact (csInf_le hsbd (Or.inr ⟨⟨hu.1, hu.2.trans hr.2⟩, hhit⟩)).trans hu.2
  rw [he]
  exact measurableSet_le measurable_const hQ

theorem bl_lt {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c H : ℝ} (hH : 0 < H) {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) (A : Set (Config N)) :
    productLaw f 0 N {Z | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A} ≤
      ENNReal.ofReal (Real.exp H) * productLaw f t N A := by
  have hfl := bf_flow_general K hK N hN
  have hgm : MeasurableSet (General.goodInitial (N := N) K) := hfl.1
  have hnull : volume (General.goodInitial (N := N) K)ᶜ = 0 := hfl.2.1
  have hgrp := hfl.2.2.2.2.1
  have hpres := hfl.2.2.2.2.2
  have hσm := (bl_stop_facts hK hH hf hN).1
  have hσb := (bl_stop_facts hK hH hf hN).2.2.1
  have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have htP : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hm0 : Measurable (f 0) := (dns_slice_cont hf hmem0).measurable
  have hmt : Measurable (f t) := (dns_slice_cont hf htP).measurable
  have hP0 : productLaw f 0 N = volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
    CoulombCutoff.initialLaw_eq_withDensity hm0
  have hPt : productLaw f t N = volume.withDensity (fun Y : Config N => ∏ i, ENNReal.ofReal (f t (Y i))) :=
    CoulombCutoff.initialLaw_eq_withDensity hmt
  -- the measurable enlargement of `A`
  set A' := toMeasurable (productLaw f t N) A with hA'def
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable _ _
  have hAA' : productLaw f t N A = productLaw f t N A' := (measure_toMeasurable A).symm
  have hmeasS : MeasurableSet {Z : Config N | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A'} :=
    (measurableSet_le measurable_const hσm).inter ((lk_sp_flow_meas hK hN t) hA'm)
  have hsub : {Z : Config N | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A} ⊆
      {Z : Config N | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A'} :=
    fun Z hZ => ⟨hZ.1, subset_toMeasurable _ _ hZ.2⟩
  set g0 : Config N → ENNReal := fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i)) with hg0
  set S' := {Z : Config N | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A'} with hS'
  have hg0m : Measurable g0 :=
    Finset.measurable_prod _ fun i _ => (ENNReal.measurable_ofReal.comp hm0).comp (measurable_pi_apply i)
  have hFm : Measurable (S'.indicator g0) := hg0m.indicator hmeasS
  -- change of variables
  have hcov : productLaw f 0 N S' = ∫⁻ Y, S'.indicator g0 (General.flow K (-t) Y) ∂volume := by
    rw [hP0, withDensity_apply _ hmeasS, ← lintegral_indicator hmeasS,
      ← (hpres (-t)).lintegral_comp hFm]
  -- pointwise bound, almost everywhere
  have hae : ∀ᵐ Y ∂(volume : Measure (Config N)),
      S'.indicator g0 (General.flow K (-t) Y) ≤
        A'.indicator (fun Y => ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))) Y := by
    have hgood : ∀ᵐ Y ∂(volume : Measure (Config N)), Y ∈ General.goodInitial K := ae_iff.mpr hnull
    filter_upwards [hgood] with Y hY
    by_cases hc : t ≤ General.stopTime K f T H (General.flow K (-t) Y) ∧
        General.flow K t (General.flow K (-t) Y) ∈ A'
    · have hfl : General.flow K t (General.flow K (-t) Y) = Y := by
        rw [hgrp, add_neg_cancel, bf_flow_zero]
      have hYA : Y ∈ A' := hfl ▸ hc.2
      have hmemS : General.flow K (-t) Y ∈ S' := hc
      rw [indicator_of_mem hmemS, indicator_of_mem hYA]
      have hΛ : General.likelihood K f t (General.flow K (-t) Y) ≤ H := hσb _ t ⟨ht.1, hc.1⟩
      have hb := fst_density_bound hf hgrp htP hY hΛ
      have e1 : ∏ i, ENNReal.ofReal (f 0 (General.flow K (-t) Y i)) =
          ENNReal.ofReal (∏ i, f 0 (General.flow K (-t) Y i)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ => (hf.positive 0 hmem0 _).le).symm
      have e2 : ∏ i, ENNReal.ofReal (f t (Y i)) = ENNReal.ofReal (∏ i, f t (Y i)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ => (hf.positive t htP _).le).symm
      show ∏ i, ENNReal.ofReal (f 0 (General.flow K (-t) Y i)) ≤
        ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))
      rw [e1, e2, ← ENNReal.ofReal_mul (Real.exp_pos H).le]
      exact ENNReal.ofReal_le_ofReal hb
    · have hmemS : General.flow K (-t) Y ∉ S' := hc
      rw [indicator_of_notMem hmemS]
      exact zero_le
  calc productLaw f 0 N {Z | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A}
      ≤ productLaw f 0 N S' := measure_mono hsub
    _ = ∫⁻ Y, S'.indicator g0 (General.flow K (-t) Y) ∂volume := hcov
    _ ≤ ∫⁻ Y, A'.indicator (fun Y => ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))) Y ∂volume :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (Real.exp H) * productLaw f t N A := by
        have hgtm : Measurable (fun Y : Config N => ∏ i, ENNReal.ofReal (f t (Y i))) :=
          Finset.measurable_prod _ fun i _ => (ENNReal.measurable_ofReal.comp hmt).comp (measurable_pi_apply i)
        rw [hAA', lintegral_indicator hA'm, lintegral_const_mul _ hgtm, hPt, withDensity_apply _ hA'm]

end ChaosF.Proofs
