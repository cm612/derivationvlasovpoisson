module

public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.Idn1C
public import RieszChaos.ProofsB.IndependentFlowSupport
public import RieszChaos.Estimates.SignDefsPart2

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos RieszChaos.FlatM4

namespace RieszChaos.ProofsB

/-- Regularity of the clamped Riesz field under the path hypotheses `SgcPath`:
continuity, differentiability in space, joint continuity of the spatial derivative and
a uniform bound on it. -/
theorem idna_field_regular {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hp : SgcPath α T f) :
    Continuous (fun p : ℝ × Pos => flowClampedRieszField α T f p.1 p.2) ∧
    (∀ t, Differentiable ℝ (flowClampedRieszField α T f t)) ∧
    Continuous (fun p : ℝ × Pos => fderiv ℝ (flowClampedRieszField α T f p.1) p.2) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t x, ‖fderiv ℝ (flowClampedRieszField α T f t) x‖ ≤ K := by
  have hmem : ∀ t, flowClamp T t ∈ profileTimeInterval T := fun t => flowClamp_mem hp.hT t
  have hclip : Continuous (flowClamp T) := continuous_flowClamp T
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    (hclip.comp continuous_fst).prodMk continuous_snd
  have hGcont : Continuous (fun p : ℝ × Pos => flowClampedRieszField α T f p.1 p.2) := by
    have hcomp := ContinuousOn.comp
      (g := fun q : ℝ × Pos => rieszField α f q.1 q.2)
      (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
      (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
      (idna_rieszField_continuousOn hα hp) hmap.continuousOn
      (fun p _ => ⟨hmem p.1, mem_univ _⟩)
    simpa [flowClampedRieszField, Function.comp_def] using (continuousOn_univ.mp hcomp)
  have hGderiv : ∀ (t : ℝ) (x : Pos),
      HasFDerivAt (flowClampedRieszField α T f t) (rieszFieldDeriv α f (flowClamp T t) x) x :=
    fun t x => idna_rieszField_hasFDerivAt hα hp (hmem t) x
  have hGdiff : ∀ t, Differentiable ℝ (flowClampedRieszField α T f t) :=
    fun t x => (hGderiv t x).differentiableAt
  have hGfd : Continuous (fun p : ℝ × Pos => fderiv ℝ (flowClampedRieszField α T f p.1) p.2) := by
    have hfun : (fun p : ℝ × Pos => fderiv ℝ (flowClampedRieszField α T f p.1) p.2) =
        fun p : ℝ × Pos => rieszFieldDeriv α f (flowClamp T p.1) p.2 := by
      funext p
      exact (hGderiv p.1 p.2).fderiv
    rw [hfun]
    have hcomp := ContinuousOn.comp
      (g := fun q : ℝ × Pos => rieszFieldDeriv α f q.1 q.2)
      (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
      (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
      (idna_rieszFieldDeriv_continuousOn hα hp) hmap.continuousOn
      (fun p _ => ⟨hmem p.1, mem_univ _⟩)
    simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)
  obtain ⟨K, hK0, hK⟩ := idna_exists_rieszFieldDeriv_bound hα hp
  refine ⟨hGcont, hGdiff, hGfd, K, hK0, ?_⟩
  intro t x
  rw [(hGderiv t x).fderiv]
  exact hK (flowClamp T t) (hmem t) x

/-- The characteristic flow of the clamped Riesz Vlasov field is jointly `C¹` in
(final time, initial time, initial point). -/
theorem idna_flow_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hp : SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    (hcl : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (flowClampedRieszField α T f))
      flow.Φ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => flow.Φ p.1 p.2.1 p.2.2) := by
  obtain ⟨hGcont, hGdiff, hGfd, K, hK0, hGbound⟩ := idna_field_regular hα hp
  obtain ⟨Knn, hKnn⟩ : ∃ Knn : NNReal, (Knn : ℝ) = 1 + K :=
    ⟨⟨1 + K, by linarith⟩, rfl⟩
  have hFc : Continuous (Function.uncurry (CoulombCutoff.vlasovField (flowClampedRieszField α T f))) :=
    continuous_uncurry_vlasovField (G := flowClampedRieszField α T f) hGcont
  have hFd : ∀ t, Differentiable ℝ (CoulombCutoff.vlasovField (flowClampedRieszField α T f) t) :=
    fun t z => (CoulombCutoff.hasFDerivAt_vlasovField (G := flowClampedRieszField α T f)
      (hGdiff t z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous fun p : ℝ × Phase =>
      fderiv ℝ (CoulombCutoff.vlasovField (flowClampedRieszField α T f) p.1) p.2 :=
    continuous_fderiv_vlasovField (G := flowClampedRieszField α T f) hGdiff hGfd
  have hKb : ∀ (t : ℝ) (z : Phase),
      ‖fderiv ℝ (CoulombCutoff.vlasovField (flowClampedRieszField α T f) t) z‖ ≤ (Knn : ℝ) := by
    intro t z
    have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := flowClampedRieszField α T f)
      (hGdiff t) z
    have h2 := hGbound t z.1
    rw [hKnn]
    linarith
  have hLip := CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb
  have hf := contDiff_timedepFlow_final hFc hFd hDF hKb hcl 0
  have hb := (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hcl 0).1
  have he : (fun p : ℝ × ℝ × Phase => flow.Φ p.1 p.2.1 p.2.2) =
      fun p => flow.Φ p.1 0 (flow.Φ 0 p.2.1 p.2.2) := by
    funext p
    exact CoulombCutoff.timedepFlow_comp hFc hLip hcl _ _ _ _
  rw [he]
  exact hf.comp (contDiff_fst.prodMk (hb.comp contDiff_snd))

/-- The independent characteristic family `independentPath Φ s u z = Φ (s+u) s z` is jointly
`C¹` in (u, s, z). -/
theorem idna_independent_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hp : SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    (hcl : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (flowClampedRieszField α T f))
      flow.Φ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2) := by
  have h := idna_flow_contDiff hα hp flow hcl
  exact h.comp ((contDiff_fst.add contDiff_snd.fst).prodMk (contDiff_fst.prodMk contDiff_snd.snd))

end RieszChaos.ProofsB
