module

public import ChaosF.Final.Proofs.ThcLik
public import ChaosF.Section2.Proofs.LikStopTimeFacts

/-! # Thermal part, item (4): change of density before the stopping time for thermal data.

The kernel is `K = coreForce zeta eps` (`eps = coreRadius beta N`), the data are `ThermalData`.  The copies below are of
`stopTime_facts_proof` (LikStopTimeFacts) and `likelihood_transfer_proof` (LikLikelihoodTransfer), with two changes:
* the time continuity of the likelihood comes from `thc_likelihood_derivative` (thermal data);
* only the density clauses of `ThermalData` (positivity, smoothness, `T`, `pad`) are used.
The flow group law, measurability of the flow, and the change of variables are general (`bf_flow_general`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set
open ChaosF.Proofs ChaosF.BarrierProofs

/-- Time slices of thermal densities are continuous on the padded window. -/
lemma thc_tr_slice_cont {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hc : Continuous (fun z : Phase => ((t, z) : ℝ × Phase)) := continuous_const.prodMk continuous_id
  exact h.comp_continuous hc (fun z => ⟨ht, mem_univ z⟩)

/-- Time continuity of `u |-> Lambda_u(Z)` on `[0,T]` for every `Z` (thermal data, kernel `coreForce zeta eps`). -/
lemma thc_tr_cont {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    ContinuousOn (fun u => General.likelihood (coreForce ζ ε) f u Z) (Icc 0 T) := by
  by_cases hZ : Z ∈ General.goodInitial (coreForce ζ ε)
  · intro t ht
    exact ((thc_likelihood_derivative hf hζ hε hN).2 Z hZ t ht).continuousAt.continuousWithinAt
  · have hconst : (fun u => General.likelihood (coreForce ζ ε) f u Z) = fun _ => 0 := by
      funext u
      unfold General.likelihood
      rw [if_neg hZ]
    rw [hconst]
    exact continuousOn_const

/-- The numerator density is measurable in the configuration, at a fixed time. -/
lemma thc_tr_pd_meas {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u ∈ paddedWindow T pad) :
    Measurable (fun Y : Config N => General.particleDensity (coreForce ζ ε) f u Y) := by
  have hm := (bf_flow_general (coreForce ζ ε) (tested_core_flowKernel ζ hζ hε) N hN).1
  have hf0 : Measurable (f 0) := (thc_tr_slice_cont hf (t := 0)
    ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩).measurable
  unfold General.particleDensity
  refine Measurable.ite hm ?_ measurable_const
  exact Finset.measurable_prod _ fun i _ =>
    hf0.comp ((measurable_pi_apply i).comp (lk_sp_flow_meas (tested_core_flowKernel ζ hζ hε) hN (-u)))

/-- Fixed-time measurability of the likelihood in the configuration (thermal data). -/
lemma thc_tr_meas {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u ∈ paddedWindow T pad) :
    Measurable (fun Z : Config N => General.likelihood (coreForce ζ ε) f u Z) := by
  have hK := tested_core_flowKernel ζ hζ hε
  have hm := (bf_flow_general (coreForce ζ ε) hK N hN).1
  have hfu : Measurable (f u) := (thc_tr_slice_cont hf hu).measurable
  have hfl := lk_sp_flow_meas hK hN u
  unfold General.likelihood
  refine Measurable.ite hm ?_ measurable_const
  refine Measurable.sub ?_ ?_
  · exact Real.measurable_log.comp ((thc_tr_pd_meas hf hζ hε hN hu).comp hfl)
  · exact Real.measurable_log.comp
      (Finset.measurable_prod _ fun i _ => hfu.comp ((measurable_pi_apply i).comp hfl))

/-- The stopping time for thermal data: measurable, in `[0,T]`, `Lambda <= H` before it, and `Lambda = H` at it if it is
`< T`. -/
theorem thc_tr_stop {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {H : ℝ} (hH : 0 < H) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (General.stopTime (N := N) (coreForce ζ ε) f T H) ∧
    (∀ Z : Config N, General.stopTime (coreForce ζ ε) f T H Z ∈ Icc 0 T) ∧
    (∀ Z : Config N, ∀ t ∈ Icc 0 (General.stopTime (coreForce ζ ε) f T H Z),
      General.likelihood (coreForce ζ ε) f t Z ≤ H) ∧
    (∀ Z : Config N, General.stopTime (coreForce ζ ε) f T H Z < T →
      General.likelihood (coreForce ζ ε) f (General.stopTime (coreForce ζ ε) f T H Z) Z = H) := by
  have hK := tested_core_flowKernel ζ hζ hε
  have hh : ∀ Z : Config N, _ := fun Z =>
    RepulsiveChaos.compact_hit_facts hf.T_pos.le (thc_tr_cont hf hζ hε hN Z)
      (by rw [(thc_likelihood_derivative hf hζ hε hN).1 Z]; exact hH)
  have hmemI : ∀ Z : Config N, General.stopTime (coreForce ζ ε) f T H Z ∈ Icc 0 T := fun Z => (hh Z).2.1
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
    ⨆ u : Icc (0:ℝ) r, ((General.likelihood (coreForce ζ ε) f u.val Z : ℝ) : EReal)
  have hQ : Measurable Q := by
    have hm (u : Icc (0:ℝ) r) : Measurable (fun Z : Config N => ((General.likelihood (coreForce ζ ε) f u.val Z : ℝ) : EReal)) :=
      continuous_coe_real_ereal.measurable.comp
        (thc_tr_meas hf hζ hε hN (u := u.val)
          ⟨by linarith [u.property.1, hf.pad_pos], by linarith [u.property.2, hr.2, hf.pad_pos]⟩)
    have hco (Z : Config N) : Continuous (fun u : Icc (0:ℝ) r => ((General.likelihood (coreForce ζ ε) f u.val Z : ℝ) : EReal)) := by
      have hC := (thc_tr_cont hf hζ hε hN Z).mono (Icc_subset_Icc_right hr.2)
      have hb : Continuous (fun u : Icc (0:ℝ) r => General.likelihood (coreForce ζ ε) f u.val Z) :=
        continuousOn_iff_continuous_domRestrict.mp hC
      exact continuous_coe_real_ereal.comp hb
    have h := measurable_iSup_of_lowerSemicontinuous hm (fun Z => (hco Z).lowerSemicontinuous)
    convert h using 1
    funext Z
    simp only [Q, iSup_apply]
  have he : (General.stopTime (N := N) (coreForce ζ ε) f T H) ⁻¹' Iic r = {Z | ((H : ℝ) : EReal) ≤ Q Z} := by
    ext Z
    simp only [mem_preimage, mem_Iic, mem_setOf_eq]
    constructor
    · intro hz
      have ht : General.stopTime (coreForce ζ ε) f T H Z < T := hz.trans_lt (lt_of_not_ge hrT)
      have heq : General.likelihood (coreForce ζ ε) f (General.stopTime (coreForce ζ ε) f T H Z) Z = H :=
        (hh Z).2.2.2 ht
      have hts : General.stopTime (coreForce ζ ε) f T H Z ∈ Icc 0 T := hmemI Z
      let u : Icc (0:ℝ) r := ⟨General.stopTime (coreForce ζ ε) f T H Z, hts.1, hz⟩
      have hle := le_iSup (fun v : Icc (0:ℝ) r => ((General.likelihood (coreForce ζ ε) f v.val Z : ℝ) : EReal)) u
      change ((General.likelihood (coreForce ζ ε) f (General.stopTime (coreForce ζ ε) f T H Z) Z : ℝ) : EReal) ≤ Q Z at hle
      rw [heq] at hle
      exact hle
    · intro hq
      obtain ⟨u, hu, humax⟩ := isCompact_Icc.exists_isMaxOn
        (show (Icc (0:ℝ) r).Nonempty from ⟨0, le_rfl, hr.1⟩)
        ((thc_tr_cont hf hζ hε hN Z).mono (Icc_subset_Icc_right hr.2))
      have hle : Q Z ≤ ((General.likelihood (coreForce ζ ε) f u Z : ℝ) : EReal) := by
        refine iSup_le fun v => ?_
        rw [EReal.coe_le_coe_iff]
        exact humax v.property
      have hhit : H ≤ General.likelihood (coreForce ζ ε) f u Z := EReal.coe_le_coe_iff.mp (hq.trans hle)
      have hsbd : BddBelow ({T} ∪ {t ∈ Icc 0 T | H ≤ General.likelihood (coreForce ζ ε) f t Z}) :=
        ⟨0, fun t ht => by
          rcases ht with ht | ht
          · rw [mem_singleton_iff.mp ht]; exact hf.T_pos.le
          · exact ht.1.1⟩
      exact (csInf_le hsbd (Or.inr ⟨⟨hu.1, hu.2.trans hr.2⟩, hhit⟩)).trans hu.2
  rw [he]
  exact measurableSet_le measurable_const hQ

/-- The pointwise density bound on good configurations (thermal data). -/
lemma thc_tr_density_bound {γ T pad C c H : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {K : Pos → Pos} {N : ℕ} (hgrp : ∀ s t (Z : Config N), General.flow K s (General.flow K t Z) = General.flow K (s + t) Z)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {Y : Config N} (hY : Y ∈ General.goodInitial K)
    (hΛ : General.likelihood K f t (General.flow K (-t) Y) ≤ H) :
    ∏ i, f 0 (General.flow K (-t) Y i) ≤ Real.exp H * ∏ i, f t (Y i) := by
  have hZ : General.flow K (-t) Y ∈ General.goodInitial K := bf_flow_good hY (-t)
  have hfl : General.flow K t (General.flow K (-t) Y) = Y := by
    rw [hgrp, add_neg_cancel, bf_flow_zero]
  have hL : General.likelihood K f t (General.flow K (-t) Y) =
      Real.log (∏ i, f 0 (General.flow K (-t) Y i)) - Real.log (∏ i, f t (Y i)) := by
    unfold General.likelihood
    rw [if_pos hZ, hfl]
    unfold General.particleDensity
    rw [if_pos hY]
    rfl
  have ha : 0 < ∏ i, f 0 (General.flow K (-t) Y i) :=
    Finset.prod_pos fun i _ => hf.positive 0 ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩ _
  have hb : 0 < ∏ i, f t (Y i) :=
    Finset.prod_pos fun i _ => hf.positive t ht _
  have hlog : Real.log (∏ i, f 0 (General.flow K (-t) Y i)) ≤ Real.log (Real.exp H * ∏ i, f t (Y i)) := by
    rw [Real.log_mul (Real.exp_pos H).ne' hb.ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff ha (mul_pos (Real.exp_pos H) hb)).mp hlog

/-- **Item (4)**, change of density at a fixed time for thermal data: the event `{t <= sigma, Z(t) in A}` has initial
probability at most `e^H` times the probability of `A` under `f_t^{(x)N}`. -/
theorem thc_likelihood_transfer {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {H : ℝ} (hH : 0 < H) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (A : Set (Config N)) :
    productLaw f 0 N {Z | t ≤ General.stopTime (coreForce ζ ε) f T H Z ∧
        General.flow (coreForce ζ ε) t Z ∈ A} ≤
      ENNReal.ofReal (Real.exp H) * productLaw f t N A := by
  have hK := tested_core_flowKernel ζ hζ hε
  have hfl := bf_flow_general (coreForce ζ ε) hK N hN
  have hgm : MeasurableSet (General.goodInitial (N := N) (coreForce ζ ε)) := hfl.1
  have hnull : volume (General.goodInitial (N := N) (coreForce ζ ε))ᶜ = 0 := hfl.2.1
  have hgrp := hfl.2.2.2.2.1
  have hpres := hfl.2.2.2.2.2
  have hσm := (thc_tr_stop hf hζ hε hH hN).1
  have hσb := (thc_tr_stop hf hζ hε hH hN).2.2.1
  have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have htP : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hm0 : Measurable (f 0) := (thc_tr_slice_cont hf hmem0).measurable
  have hmt : Measurable (f t) := (thc_tr_slice_cont hf htP).measurable
  have hP0 : productLaw f 0 N = volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
    CoulombCutoff.initialLaw_eq_withDensity hm0
  have hPt : productLaw f t N = volume.withDensity (fun Y : Config N => ∏ i, ENNReal.ofReal (f t (Y i))) :=
    CoulombCutoff.initialLaw_eq_withDensity hmt
  set A' := toMeasurable (productLaw f t N) A with hA'def
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable _ _
  have hAA' : productLaw f t N A = productLaw f t N A' := (measure_toMeasurable A).symm
  have hmeasS : MeasurableSet {Z : Config N | t ≤ General.stopTime (coreForce ζ ε) f T H Z ∧
      General.flow (coreForce ζ ε) t Z ∈ A'} :=
    (measurableSet_le measurable_const hσm).inter ((lk_sp_flow_meas hK hN t) hA'm)
  have hsub : {Z : Config N | t ≤ General.stopTime (coreForce ζ ε) f T H Z ∧ General.flow (coreForce ζ ε) t Z ∈ A} ⊆
      {Z : Config N | t ≤ General.stopTime (coreForce ζ ε) f T H Z ∧ General.flow (coreForce ζ ε) t Z ∈ A'} :=
    fun Z hZ => ⟨hZ.1, subset_toMeasurable _ _ hZ.2⟩
  set g0 : Config N → ENNReal := fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i)) with hg0
  set S' := {Z : Config N | t ≤ General.stopTime (coreForce ζ ε) f T H Z ∧
    General.flow (coreForce ζ ε) t Z ∈ A'} with hS'
  have hg0m : Measurable g0 :=
    Finset.measurable_prod _ fun i _ => (ENNReal.measurable_ofReal.comp hm0).comp (measurable_pi_apply i)
  have hFm : Measurable (S'.indicator g0) := hg0m.indicator hmeasS
  have hcov : productLaw f 0 N S' = ∫⁻ Y, S'.indicator g0 (General.flow (coreForce ζ ε) (-t) Y) ∂volume := by
    rw [hP0, withDensity_apply _ hmeasS, ← lintegral_indicator hmeasS,
      ← (hpres (-t)).lintegral_comp hFm]
  have hae : ∀ᵐ Y ∂(volume : Measure (Config N)),
      S'.indicator g0 (General.flow (coreForce ζ ε) (-t) Y) ≤
        A'.indicator (fun Y => ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))) Y := by
    have hgood : ∀ᵐ Y ∂(volume : Measure (Config N)), Y ∈ General.goodInitial (coreForce ζ ε) :=
      ae_iff.mpr hnull
    filter_upwards [hgood] with Y hY
    by_cases hc : t ≤ General.stopTime (coreForce ζ ε) f T H (General.flow (coreForce ζ ε) (-t) Y) ∧
        General.flow (coreForce ζ ε) t (General.flow (coreForce ζ ε) (-t) Y) ∈ A'
    · have hfl' : General.flow (coreForce ζ ε) t (General.flow (coreForce ζ ε) (-t) Y) = Y := by
        rw [hgrp, add_neg_cancel, bf_flow_zero]
      have hYA : Y ∈ A' := hfl' ▸ hc.2
      have hmemS : General.flow (coreForce ζ ε) (-t) Y ∈ S' := hc
      rw [indicator_of_mem hmemS, indicator_of_mem hYA]
      have hΛ : General.likelihood (coreForce ζ ε) f t (General.flow (coreForce ζ ε) (-t) Y) ≤ H :=
        hσb _ t ⟨ht.1, hc.1⟩
      have hb := thc_tr_density_bound hf hgrp htP hY hΛ
      have e1 : ∏ i, ENNReal.ofReal (f 0 (General.flow (coreForce ζ ε) (-t) Y i)) =
          ENNReal.ofReal (∏ i, f 0 (General.flow (coreForce ζ ε) (-t) Y i)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ => (hf.positive 0 hmem0 _).le).symm
      have e2 : ∏ i, ENNReal.ofReal (f t (Y i)) = ENNReal.ofReal (∏ i, f t (Y i)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ => (hf.positive t htP _).le).symm
      show ∏ i, ENNReal.ofReal (f 0 (General.flow (coreForce ζ ε) (-t) Y i)) ≤
        ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))
      rw [e1, e2, ← ENNReal.ofReal_mul (Real.exp_pos H).le]
      exact ENNReal.ofReal_le_ofReal hb
    · have hmemS : General.flow (coreForce ζ ε) (-t) Y ∉ S' := hc
      rw [indicator_of_notMem hmemS]
      exact zero_le
  calc productLaw f 0 N {Z | t ≤ General.stopTime (coreForce ζ ε) f T H Z ∧ General.flow (coreForce ζ ε) t Z ∈ A}
      ≤ productLaw f 0 N S' := measure_mono hsub
    _ = ∫⁻ Y, S'.indicator g0 (General.flow (coreForce ζ ε) (-t) Y) ∂volume := hcov
    _ ≤ ∫⁻ Y, A'.indicator (fun Y => ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))) Y ∂volume :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (Real.exp H) * productLaw f t N A := by
        have hgtm : Measurable (fun Y : Config N => ∏ i, ENNReal.ofReal (f t (Y i))) :=
          Finset.measurable_prod _ fun i _ => (ENNReal.measurable_ofReal.comp hmt).comp (measurable_pi_apply i)
        rw [hAA', lintegral_indicator hA'm, lintegral_const_mul _ hgtm, hPt, withDensity_apply _ hA'm]

end ChaosF
