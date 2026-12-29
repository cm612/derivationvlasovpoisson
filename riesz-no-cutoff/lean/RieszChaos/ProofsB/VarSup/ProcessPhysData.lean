module

public import RieszChaos.ProofsB.ExactCoulombIdentityDiagonal
public import RieszChaos.Proofs.BeInitial

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R s t u : ℝ}

theorem varSup_process_p_diag (hf : BaseProfile α T f) (D : RegularisedBackwardData α T f χ R)
    (hs : s ∈ profileTimeInterval T) (x y : Phase) :
    backwardQuadraticKernel D s s x y = 0 := by
  let := isProbabilityMeasure_vlasovMeasure_zero hf
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  let := be_openPos_of_pos ((hf.schwartz.contDiff 0 h0).continuous.measurable) (hf.positive 0 h0)
  have hdiag : P_R D.UR s s = 0 := by
    unfold P_R
    rw [D.regularisedPropagator.identity s hs]
    ext z
    simp
  obtain ⟨C, hC, hb⟩ := D.bounded
  have hrep := D.represents_Pkernel s hs s hs
  rw [hdiag] at hrep
  have hself := continuous_bounded_kernel_eq_zero_of_represents_zero hC
    (D.phase_contDiff s hs s hs).continuous (hb s hs s hs) hrep
  simp [backwardQuadraticKernel, backwardPhysicalKernel, kernelComposition, hself]

theorem varSup_process_p_meas (D : RegularisedBackwardData α T f χ R)
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (backwardPhysicalKernel D s t)) := by
  have hΦ := (D.base.frame.pushes_measure_backward s hs).measurable
  exact (D.phase_contDiff s hs t ht).continuous.measurable.comp
    ((hΦ.comp measurable_fst).prodMk (hΦ.comp measurable_snd))

theorem varSup_process_p_center (D : RegularisedBackwardData α T f χ R)
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentred (vlasovMeasure f s) (backwardPhysicalKernel D s t) := by
  have hΦ := D.base.frame.pushes_measure_backward s hs
  have hP := (D.phase_contDiff s hs t ht).continuous
  constructor
  · intro x
    have hm : AEStronglyMeasurable (D.Pkernel s t (D.base.Φ 0 s x))
        ((vlasovMeasure f s).map (D.base.Φ 0 s)) :=
      (hP.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    unfold backwardPhysicalKernel
    rw [← integral_map hΦ.measurable.aemeasurable hm, hΦ.map_eq]
    exact (D.centred s hs t ht).1 _
  · intro y
    have hm : AEStronglyMeasurable (fun x => D.Pkernel s t x (D.base.Φ 0 s y))
        ((vlasovMeasure f s).map (D.base.Φ 0 s)) :=
      (hP.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    unfold backwardPhysicalKernel
    rw [← integral_map hΦ.measurable.aemeasurable hm, hΦ.map_eq]
    exact (D.centred s hs t ht).2 _

theorem varSup_process_p_diff_center (D : RegularisedBackwardData α T f χ R)
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (hu : u ∈ profileTimeInterval T) :
    IsSeparatelyCentred (vlasovMeasure f s)
      (fun x y => backwardPhysicalKernel D s t x y - backwardPhysicalKernel D s u x y) := by
  let := D.base.finiteMeasure
  let : IsFiniteMeasure (vlasovMeasure f s) := ⟨by
    have heq := (D.base.frame.pushes_measure_backward s hs).measure_preimage
      (MeasurableSet.univ.nullMeasurableSet)
    rw [preimage_univ] at heq
    rw [heq]
    exact measure_lt_top _ _⟩
  obtain ⟨C, _, hb⟩ := D.bounded
  have hr (v : ℝ) (hv : v ∈ profileTimeInterval T) (x : Phase) :
      Integrable (backwardPhysicalKernel D s v x) (vlasovMeasure f s) :=
    Integrable.of_bound
      ((varSup_process_p_meas D hs hv).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (ae_of_all _ fun y => by simpa [Real.norm_eq_abs, backwardPhysicalKernel] using hb s hs v hv _ _)
  have hc (v : ℝ) (hv : v ∈ profileTimeInterval T) (y : Phase) :
      Integrable (fun x => backwardPhysicalKernel D s v x y) (vlasovMeasure f s) :=
    Integrable.of_bound
      ((varSup_process_p_meas D hs hv).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      C (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, backwardPhysicalKernel] using hb s hs v hv _ _)
  obtain ⟨hrt, hct⟩ := varSup_process_p_center D hs ht
  obtain ⟨hru, hcu⟩ := varSup_process_p_center D hs hu
  constructor
  · intro x
    rw [integral_sub (hr t ht x) (hr u hu x), hrt x, hru x, sub_zero]
  · intro y
    rw [integral_sub (hc t ht y) (hc u hu y), hct y, hcu y, sub_zero]

end RieszChaos.ProofsB
