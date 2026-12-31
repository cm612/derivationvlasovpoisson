module

public import RieszChaos.ProofsB.Cut.TrpSection

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped InnerProductSpace

/-- A jointly C¹ positive density has a continuous velocity score. -/
theorem cut_triple_score_continuousOn {T : ℝ} {f : ℝ → Phase → ℝ} (hT : 0 < T)
    (hposF : ∀ t ∈ profileTimeInterval T, ∀ z, 0 < f t z)
    (hF : ContDiffOn ℝ 1 (Function.uncurry f) (profileTimeInterval T ×ˢ (univ : Set Phase))) :
    ContinuousOn (Function.uncurry (velocityScore f))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  set S := profileTimeInterval T ×ˢ (univ : Set Phase) with hS
  have hSdiff : UniqueDiffOn ℝ S := by
    apply UniqueDiffOn.prod
    · exact uniqueDiffOn_Icc (by linarith [hT])
    · exact uniqueDiffOn_univ
  let J : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  let D : ℝ × Phase → (Pos →L[ℝ] ℝ) := fun p =>
    (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S p).comp J
  have hD : ContinuousOn D S :=
    (hF.continuousOn_fderivWithin hSdiff (by norm_num)).clm_comp continuousOn_const
  have hkey : ∀ p ∈ S, velocityScore f p.1 p.2 =
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p) := by
    rintro ⟨t, z⟩ hp
    have ht : t ∈ profileTimeInterval T := hp.1
    have hpos : 0 < f t z := hposF t ht z
    have hQ : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) J z.2 := by
      have h1 : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase))
          ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)))
          z.2 :=
        (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
      convert h1 using 1
      refine ContinuousLinearMap.ext fun w => ?_
      simp [J]
    have hQS : ∀ w : Pos, ((t, (z.1, w)) : ℝ × Phase) ∈ S := fun w => ⟨ht, mem_univ _⟩
    have hFd : HasFDerivWithinAt (fun q : ℝ × Phase => f q.1 q.2)
        (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)) S (t, z) :=
      (hF.differentiableOn (by norm_num) (t, z) hp).hasFDerivWithinAt
    have hcomp : HasFDerivWithinAt ((fun q : ℝ × Phase => f q.1 q.2) ∘
        (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) univ z.2 :=
      HasFDerivWithinAt.comp z.2 hFd hQ.hasFDerivWithinAt (fun w _ => hQS w)
    have hG : HasFDerivAt (fun w : Pos => f t (z.1, w))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) z.2 :=
      hasFDerivWithinAt_univ.1 hcomp
    have hlog := hG.log (show f t (z.1, z.2) ≠ 0 from hpos.ne')
    rw [velocityScore_of_pos f t z hpos]
    unfold gradient
    have hfd : fderiv ℝ (fun w : Pos => Real.log (f t (z.1, w))) z.2 =
        (f t z)⁻¹ • (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J :=
      hlog.fderiv
    rw [hfd, map_smul]
  have hcont : ContinuousOn (fun p : ℝ × Phase =>
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p)) S :=
    ((hF.continuousOn.inv₀ (fun p hp => (hposF p.1 hp.1 p.2).ne')).smul
      ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hD))
  exact hcont.congr (fun p hp => hkey p hp)

/-- In the mixture regime, the transported positive component supplies
positivity and joint C¹ regularity of the density on the profile interval. -/
theorem cut_triple_symbol_of_mixture (D : CutTrial) (N : ℕ) (hN : 1 ≤ N)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : D.a N = velocityScore (D.F N)) :
    Continuous (Function.uncurry (fun t => D.a N (flowClamp D.T t))) := by
  obtain ⟨G, hGpos, hGdiff, _, _, _, _, _, hF⟩ := hm.mixture
  let η := min (1/2 : ℝ) ((N : ℝ)^(-2 : ℝ))
  have hη : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  apply cut_triple_symbol_clamp_continuous
  rw [ha]
  apply cut_triple_score_continuousOn D.hT
  · intro t ht z
    rw [hF N t z ht]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hη1) (hm.nonnegative t ht z))
      (mul_pos hη (hGpos _))
  · let P := profileTimeInterval D.T ×ˢ (univ : Set Phase)
    have hback : ContDiffOn ℝ 1 (fun p : ℝ × Phase => D.flow.Φ 0 p.1 p.2) P :=
      D.flow.characteristic.contDiffOn_backward
    have hcomp : ContDiffOn ℝ 1 (fun p : ℝ × Phase => G (D.flow.Φ 0 p.1 p.2)) P :=
      (hGdiff.of_le (by norm_num)).comp_contDiffOn hback
    apply ((contDiffOn_const.mul hm.classical.contDiffOn).add (contDiffOn_const.mul hcomp)).congr
    intro q hq
    exact hF N q.1 q.2 hq.1

theorem cut_triple_symbol_continuous (D : CutTrial) (N : ℕ) (hN : 1 ≤ N) :
    Continuous (Function.uncurry (fun t => D.a N (flowClamp D.T t))) := by
  rcases D.regime with ⟨_, hb, hc | hc⟩ | ⟨hm, ha⟩
  · exact cut_triple_symbol_of_base D N hb (Or.inl (hc.2 N))
  · obtain ⟨_, _, a, ha, he⟩ := hc
    apply cut_triple_symbol_of_base D N hb (Or.inr ?_)
    rw [he N]
    exact ha
  · rcases ha with ha | ⟨_, ha⟩
    · exact cut_triple_symbol_of_mixture D N hN hm (ha N)
    · exact ha.cont N hN

/-- The symbol of a trial is measurable at each time. -/
theorem cut_mix_trial_score_meas (D : CutTrial) (N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval D.T) : Measurable (D.a N s) := by
  have hh := (cut_triple_symbol_continuous D N hN).comp
    ((continuous_const : Continuous (fun _ : Phase => s)).prodMk continuous_id)
  change Continuous (D.a N (flowClamp D.T s)) at hh
  rw [flowClamp_eq_of_mem hs] at hh
  exact hh.measurable

end RieszChaos.ProofsB
