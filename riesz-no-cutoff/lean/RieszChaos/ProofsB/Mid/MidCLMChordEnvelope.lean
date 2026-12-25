module

public import RieszChaos.ProofsB.Mid.MidCLMChord
public import RieszChaos.ProofsB.Mid.MidTranslatedDerivativeFull

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- Physical velocity chord envelope at any measurable offset, with
the j-second row M of the true Hessian norm. No smallness of the
translation is required. -/
theorem mid_clm_chord_envelope {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ] ℝ)) (δ : Phase→Phase→Pos)
    (hgd : ∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))
    (hgm : Measurable (Function.uncurry g)) (hδ : Measurable (Function.uncurry δ))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    {C M : ℝ} (hC : 0≤C) (hM : 0≤M)
    (hDb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤C)
    (hDr : ∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M^2) :
    let D (i j k : Phase) := ∫ l in (0:ℝ)..1,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) (i.2+l•δ i k)‖
    Measurable (fun q : Phase×Phase×Phase=>D q.1 q.2.1 q.2.2) ∧
    (∀ i j k,0≤D i j k ∧ D i j k≤C) ∧
    (∀ i k,∫ j,D i j k^2 ∂μ≤M^2) ∧
    (∀ i j k,‖g (i.1,i.2+δ i k) j-g i j‖≤‖δ i k‖*D i j k) := by
  intro D
  let τ := volume.restrict (Ioc (0:ℝ) 1)
  haveI : IsProbabilityMeasure τ := ⟨by unfold τ; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; norm_num⟩
  let Q (q : (Phase×Phase×Phase)×ℝ) := ‖fderiv ℝ (fun v : Pos=>g (q.1.1.1,v) q.1.2.1) (q.1.1.2+q.2•δ q.1.1 q.1.2.2)‖
  have hmap : Measurable (fun q : (Phase×Phase×Phase)×ℝ=>(q.1.1.1,q.1.1.2+q.2•δ q.1.1 q.1.2.2)) :=
    measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.add (measurable_snd.smul (hδ.comp (measurable_fst.fst.prodMk measurable_fst.snd.snd))))
  have hQm : Measurable Q := (hDgm.comp (hmap.prodMk measurable_fst.snd.fst)).norm
  have hDm : Measurable (fun q : Phase×Phase×Phase=>D q.1 q.2.1 q.2.2) := by
    simp only [D,intervalIntegral.integral_of_le zero_le_one]
    exact hQm.stronglyMeasurable.integral_prod_right'.measurable
  have hQb (q : (Phase×Phase×Phase)×ℝ) : 0≤Q q ∧ Q q≤C :=
    ⟨by unfold Q; exact norm_nonneg (fderiv ℝ (fun v : Pos=>g (q.1.1.1,v) q.1.2.1) (q.1.1.2+q.2•δ q.1.1 q.1.2.2)),hDb (q.1.1.1,q.1.1.2+q.2•δ q.1.1 q.1.2.2) q.1.2.1⟩
  have hD0 (i j k : Phase) : 0≤D i j k ∧ D i j k≤C := by
    unfold D
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine ⟨integral_nonneg (fun l=>(hQb ((i,j,k),l)).1),?_⟩
    have H := integral_mono_of_nonneg (μ:=τ) (ae_of_all _ fun l=>(hQb ((i,j,k),l)).1) (integrable_const C)
      (ae_of_all _ fun l=>(hQb ((i,j,k),l)).2)
    simpa using H
  have hrow (i k : Phase) : (∫ j,D i j k^2 ∂μ)≤M^2 := by
    let F (l : ℝ) (j : Phase) := Q ((i,j,k),l)
    have hm : Measurable (Function.uncurry F) := by
      have hmap : Measurable (fun q : ℝ×Phase=>((i,q.2,k),q.1)) :=
        ((measurable_const : Measurable (fun _ : ℝ×Phase=>i)).prodMk (measurable_snd.prodMk measurable_const)).prodMk measurable_fst
      exact hQm.comp hmap
    have h := mid_unit_chord_row (ν:=μ) F hm hC hM (fun l j=>by rw [abs_of_nonneg (hQb ((i,j,k),l)).1]; exact (hQb ((i,j,k),l)).2)
      (fun l=>hDr (i.1,i.2+l•δ i k))
    exact h
  exact ⟨hDm,hD0,hrow,fun i j k=>mid_clm_chord_norm_le (fun v=>g (i.1,v) j) (hgd i.1 j) i.2 (δ i k)⟩

end RieszChaos.ProofsB
