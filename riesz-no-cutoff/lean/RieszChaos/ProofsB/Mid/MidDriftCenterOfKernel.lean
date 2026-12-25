module

public import RieszChaos.ProofsB.MshLag
public import RieszChaos.ProofsB.ShlDefs

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Exact second-mark centering of the actual independent drift F of
the shell primitive. Both plain averaged shell and instantaneous
shell are centered under the original launch law by transport. -/
theorem mid_drift_center_of_kernel {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (β : ℝ→Phase→Phase→ℝ)
    (hβc : ContinuousOn (fun w : ℝ×Phase×Phase=>β w.1 w.2.1 w.2.2) (profileTimeInterval T×ˢ (univ : Set (Phase×Phase))))
    {C : ℝ} (hC : 0≤C) (HC : ∀ t∈profileTimeInterval T,∀ i j,|β t i j|≤C)
    (hcent : ∀ t∈profileTimeInterval T,∀ i,∫ j,β t i j ∂(vlasovMeasure f t)=0)
    {h s : ℝ} (hh : 0<h)
    (hs : s∈profileTimeInterval T) (i : Phase) :
    (∫ j,micTriDrift T h β Φ s i j ∂(vlasovMeasure f s))=0 := by
  let μ := vlasovMeasure f s
  let τ := volume.restrict (Ioc (0:ℝ) h)
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let F (q : Phase×ℝ) := β (micClamp T (s+q.2)) (Φ (micClamp T (s+q.2)) s i) (Φ (micClamp T (s+q.2)) s q.1)
  have hu : Continuous (fun q : Phase×ℝ=>micClamp T (s+q.2)) :=
    (micClamp_continuous T).comp (continuous_const.add continuous_snd)
  have hΦ := msh_Phi_continuousOn hframe hs
  have hP1 : ContinuousOn (fun q : Phase×ℝ=>Φ (micClamp T (s+q.2)) s i) univ :=
    hΦ.comp (hu.prodMk continuous_const).continuousOn (fun q _=>⟨micClamp_mem hbase.hT _,mem_univ _⟩)
  have hP2 : ContinuousOn (fun q : Phase×ℝ=>Φ (micClamp T (s+q.2)) s q.1) univ :=
    hΦ.comp (hu.prodMk continuous_fst).continuousOn (fun q _=>⟨micClamp_mem hbase.hT _,mem_univ _⟩)
  have hmap : ContinuousOn (fun q : Phase×ℝ=>((micClamp T (s+q.2),Φ (micClamp T (s+q.2)) s i,Φ (micClamp T (s+q.2)) s q.1) : ℝ×Phase×Phase)) univ :=
    hu.continuousOn.prodMk (hP1.prodMk hP2)
  have hFc : Continuous F := continuousOn_univ.mp (hβc.comp hmap (fun q _=>⟨micClamp_mem hbase.hT _,mem_univ _⟩))
  have hFI : Integrable F (μ.prod τ) := (integrable_const C).mono' hFc.measurable.aestronglyMeasurable
    (ae_of_all _ fun q=>by rw [Real.norm_eq_abs]; exact HC (micClamp T (s+q.2)) (micClamp_mem hbase.hT _) _ _)
  have h0 : (0:ℝ)∈profileTimeInterval T := ⟨le_rfl,by linarith [hbase.hT]⟩
  have hpres (t : ℝ) (ht : t∈profileTimeInterval T) : MeasurePreserving (Φ t s) μ (vlasovMeasure f t) := by
    have H := (hframe.pushes_measure t ht).comp (hframe.pushes_measure_backward s hs)
    have he : (Φ t 0) ∘ (Φ 0 s)=Φ t s := funext fun x=>hframe.characteristics.composition t ht 0 h0 s hs x
    rwa [he] at H
  have hcenter (u : ℝ) : (∫ j,F (j,u) ∂μ)=0 := by
    let t := micClamp T (s+u)
    have ht : t∈profileTimeInterval T := micClamp_mem hbase.hT _
    let G (j : Phase) := β t (Φ t s i) j
    have hG : Continuous G := by
      have H := hβc.comp (f:=fun j : Phase=>(t,Φ t s i,j)) (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (s:=univ) (fun _ _=>⟨ht,mem_univ _⟩)
      exact continuousOn_univ.mp H
    change (∫ j,G (Φ t s j) ∂μ)=0
    rw [←integral_map (hpres t ht).measurable.aemeasurable hG.measurable.aestronglyMeasurable,(hpres t ht).map_eq]
    exact hcent t ht _
  have hFint : (∫ j,(∫ u in (0:ℝ)..h,F (j,u)) ∂μ)=0 := by
    simp only [intervalIntegral.integral_of_le hh.le]
    change (∫ j,∫ u,F (j,u) ∂τ ∂μ)=0
    rw [integral_integral_swap hFI]
    simp_rw [hcenter]
    simp
  have hβI : Integrable (β s i) μ := by
    have hG : Continuous (β s i) := by
      have H := hβc.comp (f:=fun j : Phase=>(s,i,j)) (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (s:=univ) (fun _ _=>⟨hs,mem_univ _⟩)
      exact continuousOn_univ.mp H
    exact (integrable_const C).mono' hG.measurable.aestronglyMeasurable (ae_of_all _ fun j=>by rw [Real.norm_eq_abs]; exact HC s hs i j)
  unfold micTriDrift
  change (∫ j,h⁻¹*(∫ u in (0:ℝ)..h,F (j,u))-β s i j ∂μ)=0
  have hInt : Integrable (fun j=>∫ u in (0:ℝ)..h,F (j,u)) μ := by
    simp only [intervalIntegral.integral_of_le hh.le]
    exact hFI.integral_prod_left
  rw [integral_sub (hInt.const_mul _) hβI,integral_const_mul]
  change h⁻¹*(∫ j,(∫ u in (0:ℝ)..h,F (j,u)) ∂μ)-(∫ j,β s i j ∂μ)=0
  rw [hFint,hcent s hs i,mul_zero,sub_zero]

end RieszChaos.ProofsB
