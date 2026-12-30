module

public import RieszChaos.ProofsB.Cut.MovingBase

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped NNReal

theorem cut_flow_smooth_of_field (D : CutTrial) :
    let G := flowClampedRieszField D.α D.T D.g
    Continuous (fun p : ℝ × Pos => G p.1 p.2) →
    (∀ t, Differentiable ℝ (G t)) →
    Continuous (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) →
    ∀ K : ℝ, 0 ≤ K → (∀ t x, ‖fderiv ℝ (G t) x‖ ≤ K) → cut_flow_smooth D := by
  intro G hGcont hGdiff hGfderiv_cont K hK0 hGfderiv_bound
  let F : ℝ → Phase → Phase := CoulombCutoff.vlasovField G
  have hFc : Continuous (Function.uncurry F) :=
    continuous_uncurry_vlasovField (G := G) hGcont
  have hFd : ∀ t, Differentiable ℝ (F t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := G) (hGdiff t z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous fun p : ℝ × Phase => fderiv ℝ (F p.1) p.2 :=
    continuous_fderiv_vlasovField (G := G) hGdiff hGfderiv_cont
  let Knn : NNReal := ⟨1 + K, by linarith⟩
  have hKb : ∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F t) z‖ ≤ (Knn : ℝ) := by
    intro t z
    have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := G) (hGdiff t) z
    have h2 := hGfderiv_bound t z.1
    have h3 : (Knn : ℝ) = 1 + K := rfl
    rw [h3]
    linarith
  have hf := contDiff_timedepFlow_final hFc hFd hDF hKb D.clamped 0
  have hb := (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb D.clamped 0).1
  have hLip := CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb
  have he : (fun p : ℝ × ℝ × Phase => D.flow.Φ p.1 p.2.1 p.2.2) =
      fun p => D.flow.Φ p.1 0 (D.flow.Φ 0 p.2.1 p.2.2) := by
    funext p
    exact CoulombCutoff.timedepFlow_comp hFc hLip D.clamped _ _ _ _
  unfold cut_flow_smooth
  rw [he]
  exact hf.comp (contDiff_fst.prodMk (hb.comp contDiff_snd))

theorem cut_flow_smooth_base (D : CutTrial) (hf : BaseProfile D.α D.T D.g) :
    cut_flow_smooth D := by
  let T := D.T
  let α := D.α
  let f := D.g
  have hα := D.hα
  let B : C2Profile α T f := hf.toC2
  let clampT : ℝ → ℝ := flowClamp T
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (clampT t) x
  have hclamp_mem : ∀ t, clampT t ∈ profileTimeInterval T :=
    fun t => flowClamp_mem hf.hT t
  have hclamp_eq : ∀ t ∈ profileTimeInterval T, clampT t = t :=
    fun t ht => flowClamp_eq_of_mem ht
  have hGcont : Continuous (fun p : ℝ × Pos => G p.1 p.2) := by
    have hbase := rieszField_continuousOn hα B
    have hclip : Continuous clampT := continuous_flowClamp T
    have hmap : Continuous (fun p : ℝ × Pos => (clampT p.1, p.2)) :=
      (hclip.comp continuous_fst).prodMk continuous_snd
    have hcomp := ContinuousOn.comp
      (g := fun q : ℝ × Pos => rieszField α f q.1 q.2)
      (f := fun p : ℝ × Pos => (clampT p.1, p.2))
      (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
      hbase hmap.continuousOn (fun p _ => ⟨hclamp_mem p.1, mem_univ _⟩)
    simpa [G, Function.comp_def] using (continuousOn_univ.mp hcomp)
  have hGderiv : ∀ (t : ℝ) (x : Pos), HasFDerivAt (G t) (rieszFieldDeriv α f (clampT t) x) x :=
    fun t x => rieszField_hasFDerivAt hα B (hclamp_mem t) x
  have hGdiff : ∀ t, Differentiable ℝ (G t) := fun t x => (hGderiv t x).differentiableAt
  have hGfderiv_cont : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2 := by
    have hfun : (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) =
        fun p : ℝ × Pos => rieszFieldDeriv α f (clampT p.1) p.2 := by
      funext p
      exact (hGderiv p.1 p.2).fderiv
    rw [hfun]
    have hbase := rieszFieldDeriv_continuousOn hα B
    have hclip : Continuous clampT := continuous_flowClamp T
    have hmap : Continuous (fun p : ℝ × Pos => (clampT p.1, p.2)) :=
      (hclip.comp continuous_fst).prodMk continuous_snd
    have hcomp := ContinuousOn.comp
      (g := fun q : ℝ × Pos => rieszFieldDeriv α f q.1 q.2)
      (f := fun p : ℝ × Pos => (clampT p.1, p.2))
      (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
      hbase hmap.continuousOn (fun p _ => ⟨hclamp_mem p.1, mem_univ _⟩)
    simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)
  obtain ⟨K, hK0, hK⟩ := exists_rieszFieldDeriv_bound hα B
  have hGfderiv_bound : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (G t) x‖ ≤ K := by
    intro t x
    rw [(hGderiv t x).fderiv]
    exact hK (clampT t) (hclamp_mem t) x
  exact cut_flow_smooth_of_field D hGcont hGdiff hGfderiv_cont K hK0 hGfderiv_bound

end RieszChaos.ProofsB
