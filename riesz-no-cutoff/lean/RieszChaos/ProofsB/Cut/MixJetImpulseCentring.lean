module

public import RieszChaos.ProofsB.Cut.MixJetImpulseDerivative
public import RieszChaos.ProofsB.Mid.MidImpulseCenterExact

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval

set_option maxHeartbeats 710000 in
theorem cut_mix_impulse_center_exact (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {s L c B ν : ℝ} (hs : s∈Icc 0 D.T)
    (hL : 0<L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (w : ℝ→ℝ) (hw : Measurable w) (hwb : ∀ u∈Icc 0 L,|w u|≤1) (i : Phase) :
    (∫ j,(∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i j) ∂(vlasovMeasure (D.F N) s))=0 := by
  let μ := vlasovMeasure (D.F N) s
  let τ := volume.restrict (Ioc (0:ℝ) L)
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs'
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let F (q : ℝ×Phase) := w q.1 • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+clamp01 L q.1) s i q.2
  have hm := cut_mix_centered_time_measurable (f := D.F N) D.hα.one_lt D.frame D.hχ hs hL.le hL1 hc hcB hν
  have hmap : Measurable (fun q : ℝ×Phase=>(q.1,i,q.2)) :=
    measurable_fst.prodMk ((measurable_const : Measurable (fun _ : ℝ×Phase=>i)).prodMk measurable_snd)
  have hcomp : Measurable ((fun q : ℝ×Phase×Phase=>centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+clamp01 L q.1) s q.2.1 q.2.2) ∘ (fun q : ℝ×Phase=>(q.1,i,q.2))) := hm.comp hmap
  have hFm : Measurable F := (hw.comp measurable_fst).smul hcomp
  have hFb (u : ℝ) (hu : u∈Ioc 0 L) (j : Phase) : ‖F (u,j)‖≤2*c^(-D.α) := by
    have ht : s+u∈profileTimeInterval D.T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    unfold F
    rw [clamp01_eq_of_mem_Ioc hu,norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans ?_
    have hb := norm_rawKernel_le_cpow D.hα.pos D.hχ (hc.trans_le hcB) hc hν hcB D.flow.Φ (s+u) s i
    have hmean : ‖centring D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i‖ ≤ c^(-D.α) :=
      (norm_integral_le_integral_norm _).trans (by
        simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ (fun _ => norm_nonneg _))
          (integrable_const _) (ae_of_all _ hb))
    exact (norm_sub_le _ _).trans ((add_le_add (hb j) hmean).trans_eq (by ring))
  have hFI : Integrable F (τ.prod μ) := by
    refine (integrable_const (2*c^(-D.α))).mono' hFm.aestronglyMeasurable ?_
    have ha : ∀ᵐ q ∂(τ.prod μ),q.1∈Ioc 0 L := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ha] with q hq
    exact hFb q.1 hq q.2
  have hcenter (u : ℝ) (hu : u∈Ioc 0 L) : (∫ j,F (u,j) ∂μ)=0 := by
    have ht : s+u∈profileTimeInterval D.T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    have hraw := measurable_rawKernel_fixed D.frame ht hs' D.hχ (hc.trans_le hcB) hc hν
    have hmap : Measurable (fun j : Phase=>(i,j)) := measurable_const.prodMk measurable_id
    have hrawm : Measurable (fun j=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s i j) := by
      have H : Measurable ((fun q : Phase×Phase=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s q.1 q.2) ∘ (fun j : Phase=>(i,j))) := hraw.comp hmap
      exact H
    have hrawI : Integrable (fun j=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s i j) μ :=
      (integrable_const (c^(-D.α))).mono' hrawm.aestronglyMeasurable
        (ae_of_all _ fun j=>norm_rawKernel_le_cpow D.hα.pos D.hχ (hc.trans_le hcB) hc hν hcB D.flow.Φ _ _ _ _)
    unfold F
    change (∫ j,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+clamp01 L u) s i j ∂μ)=0
    rw [clamp01_eq_of_mem_Ioc hu,integral_smul]
    unfold centredKernel centring
    rw [integral_sub hrawI (integrable_const _),integral_const]
    simp [μ]
  have he (j : Phase) : (∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i j)=∫ u,F (u,j) ∂τ := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    unfold F
    simp only [clamp01_eq_of_mem_Ioc hu]
  simp_rw [he]
  change (∫ j,∫ u,F (u,j) ∂τ ∂μ)=0
  rw [←integral_prod_symm _ hFI,integral_prod _ hFI]
  exact (integral_congr_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hcenter u hu)).trans (by simp)

end RieszChaos.ProofsB
