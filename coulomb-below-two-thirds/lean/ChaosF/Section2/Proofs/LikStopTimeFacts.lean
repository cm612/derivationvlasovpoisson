module

public import ChaosF.Section2.Proofs.LikLikelihoodDerivative
public import RepulsiveChaos.Likelihood.Stop

/-! # Part F, Section 2: the stopping time (`Coulomb-739.tex` L418-427, node F-L3)

Proof of `stopTime_facts` for a general force `K`.  The analysis (first hit of a continuous function on `[0,T]`) is
Part D's `RepulsiveChaos.compact_hit_facts`; the continuity in time is `likelihood_derivative_proof`; the measurability
is Part D's argument with the fixed-time measurability of `Z ↦ Λ_u(Z)` (from the joint measurability of the flow of
`bf_flow_general`).  Helper prefix `lk_sp_`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open ChaosF.BarrierProofs

/-- `Λ_0 = 0` for every configuration. -/
lemma lk_sp_zero {K : Pos → Pos} (hK : General.FlowKernel K) {f : ℝ → Phase → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (Z : Config N) : General.likelihood K f 0 Z = 0 :=
  lk_ld_zero (bf_flow_general K hK N hN).2.2.2.2.1 Z

/-- Time-continuity of `u ↦ Λ_u(Z)` on `[0,T]`, for every `Z` (it is `0` off the good set). -/
lemma lk_sp_cont {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    ContinuousOn (fun u => General.likelihood K f u Z) (Icc 0 T) := by
  by_cases hZ : Z ∈ General.goodInitial K
  · intro t ht
    exact ((likelihood_derivative_proof hK hf hN).2 Z hZ t ht).continuousAt.continuousWithinAt
  · have hconst : (fun u => General.likelihood K f u Z) = fun _ => 0 := by
      funext u
      unfold General.likelihood
      rw [if_neg hZ]
    rw [hconst]
    exact continuousOn_const

/-- The flow at a fixed time is measurable in the initial configuration. -/
lemma lk_sp_flow_meas {K : Pos → Pos} (hK : General.FlowKernel K) {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    Measurable (fun Z : Config N => General.flow K u Z) :=
  (bf_flow_general K hK N hN).2.2.2.1.comp (measurable_const.prodMk measurable_id)

/-- Each time slice of the density is continuous, on the padded window. -/
lemma lk_sp_slice_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hc : Continuous (fun z : Phase => ((t, z) : ℝ × Phase)) := continuous_const.prodMk continuous_id
  exact h.comp_continuous hc (fun z => ⟨ht, mem_univ z⟩)

/-- The numerator density is measurable in the configuration, at a fixed time. -/
lemma lk_sp_pd_meas {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {K : Pos → Pos}
    (hK : General.FlowKernel K) {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u ∈ paddedWindow T pad) :
    Measurable (fun Y : Config N => General.particleDensity K f u Y) := by
  have hm := (bf_flow_general K hK N hN).1
  have hf0 : Measurable (f 0) := (lk_sp_slice_cont hf (t := 0) ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩).measurable
  unfold General.particleDensity
  refine Measurable.ite hm ?_ measurable_const
  exact Finset.measurable_prod _ fun i _ =>
    hf0.comp ((measurable_pi_apply i).comp (lk_sp_flow_meas hK hN (-u)))

/-- Fixed-time measurability of the likelihood in the configuration. -/
lemma lk_sp_meas {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {K : Pos → Pos}
    (hK : General.FlowKernel K) {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : u ∈ paddedWindow T pad) :
    Measurable (fun Z : Config N => General.likelihood K f u Z) := by
  have hm := (bf_flow_general K hK N hN).1
  have hfu : Measurable (f u) := (lk_sp_slice_cont hf hu).measurable
  have hfl := lk_sp_flow_meas hK hN u
  unfold General.likelihood
  refine Measurable.ite hm ?_ measurable_const
  refine Measurable.sub ?_ ?_
  · exact Real.measurable_log.comp ((lk_sp_pd_meas hf hK hN hu).comp hfl)
  · exact Real.measurable_log.comp
      (Finset.measurable_prod _ fun i _ => hfu.comp ((measurable_pi_apply i).comp hfl))

/-- **F-L3**: the stopping time is measurable, before it `Λ ≤ H`, and `Λ = H` there if it is `< T`. -/
theorem stopTime_facts_proof {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c H : ℝ} (hH : 0 < H) {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (General.stopTime (N := N) K f T H) ∧
    (∀ Z : Config N, General.stopTime K f T H Z ∈ Icc 0 T) ∧
    (∀ Z : Config N, ∀ t ∈ Icc 0 (General.stopTime K f T H Z), General.likelihood K f t Z ≤ H) ∧
    (∀ Z : Config N, General.stopTime K f T H Z < T → General.likelihood K f (General.stopTime K f T H Z) Z = H) := by
  have hh : ∀ Z : Config N, _ := fun Z =>
    RepulsiveChaos.compact_hit_facts hf.T_pos.le (lk_sp_cont hK hf hN Z)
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
        (lk_sp_meas hf hK hN (u := u.val)
          ⟨by linarith [u.property.1, hf.pad_pos], by linarith [u.property.2, hr.2, hf.pad_pos]⟩)
    have hco (Z : Config N) : Continuous (fun u : Icc (0:ℝ) r => ((General.likelihood K f u.val Z : ℝ) : EReal)) := by
      have hC := (lk_sp_cont hK hf hN Z).mono (Icc_subset_Icc_right hr.2)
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
        ((lk_sp_cont hK hf hN Z).mono (Icc_subset_Icc_right hr.2))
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

end ChaosF.Proofs
