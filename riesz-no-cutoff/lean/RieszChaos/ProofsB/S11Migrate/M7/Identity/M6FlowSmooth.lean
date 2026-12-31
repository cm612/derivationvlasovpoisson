module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6SmoothBridge
public import RieszChaos.ProofsB.IndependentFlowSupport
public import RieszChaos.Estimates.SignDefsPart2

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11Migrate.M7.M6Smooth

private lemma m6_clamped_field_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : SgcSmooth α T f) :
    Continuous (fun p : ℝ × Pos => flowClampedRieszField α T f p.1 p.2) := by
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hbase := M6Smooth.rieszField_continuousOn (f := f) hα h
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszField α f q.1 q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (univ : Set Pos))
    (s := (univ : Set (ℝ × Pos))) hbase hmap.continuousOn
    (fun p _ => ⟨flowClamp_mem h.hT p.1, mem_univ _⟩)
  simpa [flowClampedRieszField, Function.comp_def] using (continuousOn_univ.mp hcomp)

private lemma m6_clamped_field_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : SgcSmooth α T f) (t : ℝ) (x : Pos) :
    HasFDerivAt (fun x' : Pos => flowClampedRieszField α T f t x')
      (rieszFieldDeriv α f (flowClamp T t) x) x :=
  M6Smooth.rieszField_hasFDerivAt (f := f) hα h (flowClamp_mem h.hT t) x

private lemma m6_clamped_field_fderiv_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : SgcSmooth α T f) :
    Continuous (fun p : ℝ × Pos => fderiv ℝ (flowClampedRieszField α T f p.1) p.2) := by
  have hfun : (fun p : ℝ × Pos => fderiv ℝ (flowClampedRieszField α T f p.1) p.2) =
      fun p : ℝ × Pos => rieszFieldDeriv α f (flowClamp T p.1) p.2 := by
    funext p
    exact (m6_clamped_field_hasFDerivAt (f := f) hα h p.1 p.2).fderiv
  rw [hfun]
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hbase := M6Smooth.rieszFieldDeriv_continuousOn (f := f) hα h
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszFieldDeriv α f q.1 q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (univ : Set Pos))
    (s := (univ : Set (ℝ × Pos))) hbase hmap.continuousOn
    (fun p _ => ⟨flowClamp_mem h.hT p.1, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

private lemma m6_clamped_field_fderiv_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : SgcSmooth α T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (x : Pos),
      ‖fderiv ℝ (flowClampedRieszField α T f t) x‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := M6Smooth.exists_rieszFieldDeriv_bound (f := f) hα h
  refine ⟨K, hK0, fun t x => ?_⟩
  rw [(m6_clamped_field_hasFDerivAt (f := f) hα h t x).fderiv]
  exact hK (flowClamp T t) (flowClamp_mem h.hT t) x

/-- **Global `C¹` smoothness of the clamped characteristic flow.**  Under the
nonnegative classical Schwartz data of `SgcPath` and the clamped-flow
hypothesis, the two-time flow is jointly `C¹` in both time variables and the
initial phase on all of `ℝ × ℝ × Phase`. -/
theorem m6_flow_contDiff
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : SgcSmooth α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => flow.Φ p.1 p.2.1 p.2.2) := by
  let G := flowClampedRieszField α T f
  let F : ℝ → Phase → Phase := CoulombCutoff.vlasovField G
  have hGcont : Continuous (fun p : ℝ × Pos => G p.1 p.2) :=
    m6_clamped_field_continuous (f := f) hα h
  have hGdiff : ∀ t, Differentiable ℝ (G t) := fun t x =>
    (m6_clamped_field_hasFDerivAt (f := f) hα h t x).differentiableAt
  have hGfderiv_cont : Continuous (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) :=
    m6_clamped_field_fderiv_continuous (f := f) hα h
  obtain ⟨K, hK0, hK⟩ := m6_clamped_field_fderiv_bound (f := f) hα h
  have hFc : Continuous (Function.uncurry F) :=
    continuous_uncurry_vlasovField (G := G) hGcont
  have hFd : ∀ t, Differentiable ℝ (F t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := G) (hGdiff t z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous (fun p : ℝ × Phase => fderiv ℝ (F p.1) p.2) :=
    continuous_fderiv_vlasovField (G := G) hGdiff hGfderiv_cont
  let Knn : NNReal := ⟨1 + K, by linarith⟩
  have hKb : ∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F t) z‖ ≤ (Knn : ℝ) := by
    intro t z
    have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := G) (hGdiff t) z
    have h2 := hK t z.1
    have h3 : (Knn : ℝ) = 1 + K := rfl
    rw [h3]
    linarith
  have hf := RieszChaos.ProofsB.contDiff_timedepFlow_final hFc hFd hDF hKb hclamped 0
  have hb := (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hclamped 0).1
  have hLip := CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb
  have he : (fun p : ℝ × ℝ × Phase => flow.Φ p.1 p.2.1 p.2.2) =
      fun p => flow.Φ p.1 0 (flow.Φ 0 p.2.1 p.2.2) := by
    funext p
    exact CoulombCutoff.timedepFlow_comp hFc hLip hclamped _ _ _ _
  rw [he]
  exact hf.comp (contDiff_fst.prodMk (hb.comp contDiff_snd))

end RieszChaos.ProofsB.S11Migrate.M7
