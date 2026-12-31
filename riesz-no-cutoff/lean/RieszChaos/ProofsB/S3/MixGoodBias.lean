module

public import RieszChaos.ProofsB.S3.MixGoodBiasAux
public import RieszChaos.ProofsB.S3.GoodBias
public import RieszChaos.ProofsB.S3.MixGoodLawMeasure

/-!
# The bias bound for the flat profile, without positivity
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.ProofsB.MixAdapters

lemma profileRieszField_eq_of_mem {α T : ℝ} {f : ℝ → Phase → ℝ} {p : ℝ × Pos}
    (hp : p.1 ∈ profileTimeInterval T) :
    profileRieszField α T f p = rieszField α f p.1 p.2 := by
  unfold profileRieszField
  simp [hp]

/-- Representation of the field integral along an independent path as a
time integral of the Riesz kernel mean, via `be_E_eq`. -/
lemma flat_predictionFieldIntegral_eq_time_integral' {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hflat : FlatProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (z : Phase) :
    predictionFieldIntegral α T f flow.Φ s u z =
      ∫ r in (0 : ℝ)..u,
        ∫ y : Phase, rieszKernel α
          (position (independentPath flow.Φ s r z) - position y)
          ∂(vlasovMeasure f (s + r)) := by
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hu.1] at hr
  have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
  have hsu : s + r ∈ profileTimeInterval T :=
    s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
  dsimp only
  rw [profileRieszField_eq_of_mem (p := (s + r, position (independentPath flow.Φ s r z))) hsu]
  rw [← MixAdapters.flat_be_E_eq hflat hsu (position (independentPath flow.Φ s r z))]
  rfl

set_option maxHeartbeats 600000 in
/-- Bias bound: the conditional mean row of the integrated force differs
from the field integral by at most `C_close h l^{1+d} + (3/N) C_cap l^{-1+d}`. -/
lemma mix_predictionForceBias_g_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T f)
    (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q Cclose Ccap : ℝ} (hCQ : 0 ≤ C_Q) (hCclose : 0 ≤ Cclose) (hCcap : 0 ≤ Ccap)
    (hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    (hclose : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, ‖predictionQ α χ row N lval (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure f t) ≤
        Cclose * lval ^ (1 + (row.d : ℝ)))
    (hcap : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      Ccap * lval ^ (-1 + (row.d : ℝ)))
    (i j k : Fin N) (z : Phase) :
    ‖((predictionOmitIndex (N := N) i j k).card : ℝ) •
        predictionForcePairMean α χ row N lval flow.Φ s u (vlasovMeasure f s) z
      - predictionFieldIntegral α T f flow.Φ s u z‖ ≤
      Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ) := by
  have hhpos : 0 < signH row N := signH_pos row hN
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hframe.isProbabilityMeasure_vlasovMeasure
      (FlatProfile.isProbabilityMeasure_vlasovMeasure_zero hflat) hsprof
  haveI hfin : IsFiniteMeasure (vlasovMeasure f s) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let ψ : ℝ → Phase := fun r => independentPath flow.Φ s r z
  let innerQ : ℝ → Pos := fun r =>
    ∫ y : Phase, predictionQ α χ row N lval
      (position (ψ r - y)) (velocity (ψ r - y)) ∂(vlasovMeasure f (s + r))
  let innerK : ℝ → Pos := fun r =>
    ∫ y : Phase, rieszKernel α (position (ψ r) - position y)
      ∂(vlasovMeasure f (s + r))
  have hmean_rep : predictionForcePairMean α χ row N lval flow.Φ s u (vlasovMeasure f s) z =
      (1 / (N : ℝ)) • ∫ r in (0 : ℝ)..u, innerQ r := by
    rw [flat_predictionForcePairMean_eq_time_integral hflat flow hframe hχ row hrow hN hl hs hu
      (C_Q := C_Q) hCQ hQb z]
    rfl
  have hfield_rep : predictionFieldIntegral α T f flow.Φ s u z =
      ∫ r in (0 : ℝ)..u, innerK r := by
    simpa [innerK, ψ] using flat_predictionFieldIntegral_eq_time_integral' hflat flow hframe
      row hrow hN hs hu z
  -- the fixed-measure representation of `innerQ` gives measurability and
  -- integrability in `r`
  let Qrel : ℝ → Phase → Pos := fun r z' =>
    predictionQ α χ row N lval
      (position (independentRel flow.Φ s r z z'))
      (velocity (independentRel flow.Φ s r z z'))
  have hQmeas : Measurable (fun p : ℝ × Phase => Qrel p.1 p.2) := by
    simpa [Qrel] using measurable_predictionQ_relative_phase α hχ row N lval flow s z
  have hQrel_eq : ∀ r ∈ Set.Icc (0 : ℝ) u,
      (∫ z' : Phase, Qrel r z' ∂(vlasovMeasure f s)) = innerQ r := by
    intro r hr
    have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
    have hsu : s + r ∈ profileTimeInterval T := s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
    let g : Phase → Pos := fun y =>
      predictionQ α χ row N lval (position (ψ r - y)) (velocity (ψ r - y))
    have hgmeas : AEStronglyMeasurable g (vlasovMeasure f (s + r)) := by
      have hcont : Continuous g := by
        have hy : Continuous (fun y : Phase => ψ r - y) := continuous_const.sub continuous_id
        have hpair : Continuous (fun y : Phase =>
            (position (ψ r - y), velocity (ψ r - y))) :=
          (continuous_fst.comp hy).prodMk (continuous_snd.comp hy)
        exact (continuous_predictionQ (α := α) hχ row N lval).comp hpair
      exact hcont.measurable.aestronglyMeasurable
    have hcomp' : (∫ z' : Phase, g (flow.Φ (s + r) s z') ∂(vlasovMeasure f s)) =
        ∫ y : Phase, g y ∂(vlasovMeasure f (s + r)) := by
      have hmp := measurePreserving_flow_ts hframe hflat.hT hsprof hsu
      rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm
    calc (∫ z' : Phase, Qrel r z' ∂(vlasovMeasure f s))
        = ∫ z' : Phase, g (flow.Φ (s + r) s z') ∂(vlasovMeasure f s) := by
          apply integral_congr_ae
          filter_upwards with z'
          simp [Qrel, g, ψ, independentRel, independentPath]
      _ = ∫ y : Phase, g y ∂(vlasovMeasure f (s + r)) := hcomp'
      _ = innerQ r := rfl
  let G : ℝ → Pos := fun r => ∫ z' : Phase, Qrel r z' ∂(vlasovMeasure f s)
  have hGmeas : Measurable G := by
    exact (StronglyMeasurable.integral_prod_right'
      (f := Function.uncurry Qrel) (ν := vlasovMeasure f s)
      hQmeas.stronglyMeasurable).measurable
  have hGint : IntervalIntegrable G volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
    haveI hvol : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) u)) :=
      Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) u
    refine Integrable.of_bound ?_ (C_Q * lval ^ (-2 : ℝ)) ?_
    · exact hGmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      calc ‖G r‖ ≤ ∫ z' : Phase, ‖Qrel r z'‖ ∂(vlasovMeasure f s) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Phase, (C_Q * lval ^ (-2 : ℝ)) ∂(vlasovMeasure f s) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun z' => hQb _ _)
        _ = C_Q * lval ^ (-2 : ℝ) := by simp [measure_univ]
  have hintQ : IntervalIntegrable innerQ volume (0 : ℝ) u := by
    have hEq : Set.EqOn G innerQ (Set.uIoc (0 : ℝ) u) := by
      intro r hr
      rw [Set.uIoc_of_le hu.1] at hr
      exact hQrel_eq r ⟨le_of_lt hr.1, hr.2⟩
    exact (intervalIntegrable_congr hEq).mp hGint
  have hfield_cont : ContinuousOn innerK (Set.Icc (0 : ℝ) u) := by
    have hsub : Set.Icc (0 : ℝ) u ⊆ (fun r : ℝ => s + r) ⁻¹' profileTimeInterval T := by
      intro r hr
      have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
      exact s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
    have hpath := (continuousOn_independentPath_u flow.characteristic hflat.hT hsprof z).mono hsub
    have hpos : ContinuousOn (fun r : ℝ => (s + r, position (ψ r))) (Set.Icc (0 : ℝ) u) := by
      have h1 : ContinuousOn (fun r : ℝ => s + r) (Set.Icc (0 : ℝ) u) :=
        (continuous_const.add continuous_id).continuousOn
      have h2 : ContinuousOn (fun r : ℝ => position (ψ r)) (Set.Icc (0 : ℝ) u) :=
        continuous_fst.comp_continuousOn hpath
      exact h1.prodMk h2
    have hcont : ContinuousOn (fun r : ℝ => rieszField α f (s + r) (position (ψ r)))
        (Set.Icc (0 : ℝ) u) :=
      (FlatM4.rieszField_continuousOn hα hflat).comp hpos
        (fun r hr => ⟨hsub hr, Set.mem_univ _⟩)
    refine hcont.congr (fun r hr => ?_)
    have hsubmem : s + r ∈ profileTimeInterval T :=
      s_add_mem_profileTimeInterval hs ⟨hr.1, le_trans (le_trans hr.2 hu.2) hh1⟩
    have hbe := MixAdapters.flat_be_E_eq hflat hsubmem (position (ψ r))
    simpa [innerK, position] using hbe
  have hintK : IntervalIntegrable innerK volume (0 : ℝ) u :=
    hfield_cont.intervalIntegrable_of_Icc hu.1
  have hinnerQ_eqG : ∀ r ∈ Set.Ioc (0 : ℝ) u, innerQ r = G r := by
    intro r hr
    exact (hQrel_eq r ⟨le_of_lt hr.1, hr.2⟩).symm
  -- pointwise bound for the difference of the two inner integrals
  have hdiff_point : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖innerQ r - innerK r‖ ≤ Cclose * lval ^ (1 + (row.d : ℝ)) := by
    intro r hr
    have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
    have hsu : s + r ∈ profileTimeInterval T := s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
    haveI hprob2 : IsProbabilityMeasure (vlasovMeasure f (s + r)) :=
      hframe.isProbabilityMeasure_vlasovMeasure
        (FlatProfile.isProbabilityMeasure_vlasovMeasure_zero hflat) hsu
    let Qfun : Phase → Pos := fun y =>
      predictionQ α χ row N lval (position (ψ r - y)) (velocity (ψ r - y))
    let Kfun : Phase → Pos := fun y => rieszKernel α (position (ψ r) - position y)
    have hQint : Integrable Qfun (vlasovMeasure f (s + r)) := by
      have hcont : Continuous Qfun := by
        have hy : Continuous (fun y : Phase => ψ r - y) := continuous_const.sub continuous_id
        have hpair : Continuous (fun y : Phase =>
            (position (ψ r - y), velocity (ψ r - y))) :=
          (continuous_fst.comp hy).prodMk (continuous_snd.comp hy)
        exact (continuous_predictionQ (α := α) hχ row N lval).comp hpair
      refine Integrable.of_bound hcont.measurable.aestronglyMeasurable
        (C_Q * lval ^ (-2 : ℝ)) (Filter.Eventually.of_forall fun y => ?_)
      exact hQb _ _
    have hKint : Integrable Kfun (vlasovMeasure f (s + r)) := by
      have h := flat_rieszKernel_integrable (α := α) hflat hα hsu (position (ψ r))
      simpa [Kfun, position] using h
    have hdiff_eq : innerQ r - innerK r =
        ∫ y : Phase, (Qfun y - Kfun y) ∂(vlasovMeasure f (s + r)) := by
      have h1 : innerQ r = ∫ y : Phase, Qfun y ∂(vlasovMeasure f (s + r)) := rfl
      have h2 : innerK r = ∫ y : Phase, Kfun y ∂(vlasovMeasure f (s + r)) := rfl
      rw [h1, h2, integral_sub hQint hKint]
    rw [hdiff_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hclose_r := hclose (s + r) hsu (ψ r)
    simpa [Qfun, Kfun, position, velocity] using hclose_r
  -- integrability of the norms of the pointwise differences
  have hnorm_diff_int : IntervalIntegrable (fun r => ‖innerQ r - innerK r‖) volume (0 : ℝ) u := by
    have hsubint : IntervalIntegrable (fun r => innerQ r - innerK r) volume (0 : ℝ) u :=
      hintQ.sub hintK
    exact ⟨hsubint.1.norm, hsubint.2.norm⟩
  have hdiff_integral_le : ∫ r in (0 : ℝ)..u, ‖innerQ r - innerK r‖ ≤
      Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) := by
    have hle : (∫ r in (0 : ℝ)..u, ‖innerQ r - innerK r‖) ≤
        ∫ _ in (0 : ℝ)..u, (Cclose * lval ^ (1 + (row.d : ℝ))) :=
      intervalIntegral.integral_mono_on hu.1 hnorm_diff_int
        (intervalIntegrable_const (c := Cclose * lval ^ (1 + (row.d : ℝ))))
        hdiff_point
    have hconst : (∫ _ in (0 : ℝ)..u, (Cclose * lval ^ (1 + (row.d : ℝ)))) =
        (Cclose * lval ^ (1 + (row.d : ℝ))) * u := by
      rw [intervalIntegral.integral_const]
      simp [sub_eq_add_neg, mul_comm]
    rw [hconst] at hle
    have hu_le_h : u ≤ signH row N := hu.2
    have hpownn : 0 ≤ Cclose * lval ^ (1 + (row.d : ℝ)) :=
      mul_nonneg hCclose (Real.rpow_nonneg hl.le _)
    calc (∫ r in (0 : ℝ)..u, ‖innerQ r - innerK r‖)
        ≤ (Cclose * lval ^ (1 + (row.d : ℝ))) * u := hle
      _ ≤ (Cclose * lval ^ (1 + (row.d : ℝ))) * signH row N := by gcongr
      _ = Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) := by ring
  have hintQ_norm : IntervalIntegrable (fun r => ‖innerQ r‖) volume (0 : ℝ) u :=
    ⟨hintQ.1.norm, hintQ.2.norm⟩
  -- bound of the `L¹` norm of `innerQ`
  have hinnerQ_L1 : ∫ r in (0 : ℝ)..u, ‖innerQ r‖ ≤
      Ccap * lval ^ (-1 + (row.d : ℝ)) := by
    let Gn : ℝ → ℝ := fun r => ∫ z' : Phase, ‖Qrel r z'‖ ∂(vlasovMeasure f s)
    have hnormQmeas : Measurable (fun p : ℝ × Phase => ‖Qrel p.1 p.2‖) := hQmeas.norm
    have hGn_meas : Measurable Gn := by
      exact (StronglyMeasurable.integral_prod_right'
        (f := fun q : ℝ × Phase => ‖Qrel q.1 q.2‖) (ν := vlasovMeasure f s)
        hnormQmeas.stronglyMeasurable).measurable
    have hGn_int : IntervalIntegrable Gn volume (0 : ℝ) u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
      haveI hvol : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) u)) :=
        Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) u
      refine Integrable.of_bound (hGn_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
        (C_Q * lval ^ (-2 : ℝ)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      calc Gn r = ∫ z' : Phase, ‖Qrel r z'‖ ∂(vlasovMeasure f s) := rfl
        _ ≤ ∫ _ : Phase, (C_Q * lval ^ (-2 : ℝ)) ∂(vlasovMeasure f s) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun z' => hQb _ _)
        _ = C_Q * lval ^ (-2 : ℝ) := by simp [measure_univ]
    have hle_r : ∀ r ∈ Set.Icc (0 : ℝ) u, ‖innerQ r‖ ≤ Gn r := by
      intro r hr
      have hEq := (hQrel_eq r hr).symm
      rw [hEq]
      exact norm_integral_le_integral_norm _
    have hle1 : (∫ r in (0 : ℝ)..u, ‖innerQ r‖) ≤ ∫ r in (0 : ℝ)..u, Gn r :=
      intervalIntegral.integral_mono_on hu.1 hintQ_norm hGn_int hle_r
    -- swap the integral over `r` and `z'`
    have hInt : Integrable (Function.uncurry (fun (r : ℝ) (z' : Phase) => ‖Qrel r z'‖))
        ((volume.restrict (Set.uIoc (0 : ℝ) u)).prod (vlasovMeasure f s)) := by
      have hvol : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) u)) := by
        rw [Set.uIoc_of_le hu.1]
        exact Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) u
      haveI hprod : IsFiniteMeasure
          ((volume.restrict (Set.uIoc (0 : ℝ) u)).prod (vlasovMeasure f s)) := by
        infer_instance
      refine Integrable.of_bound hnormQmeas.aestronglyMeasurable (C_Q * lval ^ (-2 : ℝ)) ?_
      filter_upwards with q
      change ‖‖Qrel q.1 q.2‖‖ ≤ C_Q * lval ^ (-2 : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hQb _ _
    have hswap_norm := intervalIntegral_integral_swap (f := fun (r : ℝ) (z' : Phase) => ‖Qrel r z'‖) hInt
    have hle2 : (∫ r in (0 : ℝ)..u, Gn r) =
        ∫ z' : Phase, (∫ r in (0 : ℝ)..u, ‖Qrel r z'‖) ∂(vlasovMeasure f s) := by
      simpa [Gn] using hswap_norm
    have hpoint_cap : ∀ z' : Phase,
        (∫ r in (0 : ℝ)..u, ‖Qrel r z'‖) ≤ Ccap * lval ^ (-1 + (row.d : ℝ)) := by
      intro z'
      have hfi := intervalIntegrable_norm_of (intervalIntegrable_forceSummand hχ row N lval
        flow hflat.hT hs ⟨hhpos.le, le_rfl⟩ hrow hN z z')
      calc (∫ r in (0 : ℝ)..u, ‖Qrel r z'‖)
          ≤ ∫ r in (0 : ℝ)..(signH row N), ‖Qrel r z'‖ :=
            intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hu.1 hu.2
              (Filter.Eventually.of_forall fun _ => norm_nonneg _) hfi
        _ ≤ Ccap * lval ^ (-1 + (row.d : ℝ)) := hcap z z'
    have hcap_nn : 0 ≤ Ccap * lval ^ (-1 + (row.d : ℝ)) :=
      mul_nonneg hCcap (Real.rpow_nonneg hl.le _)
    have h2 : (∫ z' : Phase, (∫ r in (0 : ℝ)..u, ‖Qrel r z'‖) ∂(vlasovMeasure f s))
        ≤ Ccap * lval ^ (-1 + (row.d : ℝ)) := by
      calc (∫ z' : Phase, (∫ r in (0 : ℝ)..u, ‖Qrel r z'‖) ∂(vlasovMeasure f s))
          ≤ ∫ _ : Phase, (Ccap * lval ^ (-1 + (row.d : ℝ))) ∂(vlasovMeasure f s) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' =>
                intervalIntegral.integral_nonneg hu.1 (fun _ _ => norm_nonneg _))
              (integrable_const _) (Filter.Eventually.of_forall hpoint_cap)
        _ = Ccap * lval ^ (-1 + (row.d : ℝ)) := by simp [measure_univ]
    rw [hle2] at hle1
    exact hle1.trans h2
  -- assemble the bias bound
  set c : ℝ := ((predictionOmitIndex (N := N) i j k).card : ℝ) with hc
  have hcombine : c • predictionForcePairMean α χ row N lval flow.Φ s u (vlasovMeasure f s) z
      - predictionFieldIntegral α T f flow.Φ s u z =
      ∫ r in (0 : ℝ)..u, ((c / (N : ℝ)) • innerQ r - innerK r) := by
    rw [hmean_rep, hfield_rep]
    have hc1 : c • ((1 / (N : ℝ)) • ∫ r in (0 : ℝ)..u, innerQ r) =
        (c / (N : ℝ)) • ∫ r in (0 : ℝ)..u, innerQ r := by
      simp [smul_smul, one_div, div_eq_mul_inv]
    have hintSmul : IntervalIntegrable (fun r : ℝ => (c / (N : ℝ)) • innerQ r)
        volume (0 : ℝ) u := hintQ.smul (c / (N : ℝ))
    have hsm : (∫ r in (0 : ℝ)..u, (c / (N : ℝ)) • innerQ r) =
        (c / (N : ℝ)) • ∫ r in (0 : ℝ)..u, innerQ r :=
      intervalIntegral.integral_smul _ _
    rw [hc1, ← hsm]
    exact (intervalIntegral.integral_sub hintSmul hintK).symm
  rw [hcombine]
  have hnorm_bound : ‖∫ r in (0 : ℝ)..u, ((c / (N : ℝ)) • innerQ r - innerK r)‖ ≤
      ∫ r in (0 : ℝ)..u, ‖(c / (N : ℝ)) • innerQ r - innerK r‖ :=
    intervalIntegral.norm_integral_le_integral_norm hu.1
  have hnorm_int : IntervalIntegrable
      (fun r => ‖(c / (N : ℝ)) • innerQ r - innerK r‖) volume (0 : ℝ) u := by
    have hsubint : IntervalIntegrable (fun r => (c / (N : ℝ)) • innerQ r - innerK r)
        volume (0 : ℝ) u := (hintQ.smul (c / (N : ℝ))).sub hintK
    exact ⟨hsubint.1.norm, hsubint.2.norm⟩
  have hpoint_split : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖(c / (N : ℝ)) • innerQ r - innerK r‖ ≤
        |c / (N : ℝ) - 1| * ‖innerQ r‖ + ‖innerQ r - innerK r‖ := by
    intro r hr
    have halg : (c / (N : ℝ)) • innerQ r - innerK r =
        ((c / (N : ℝ) - 1) • innerQ r) + (innerQ r - innerK r) := by
      rw [sub_smul, one_smul]
      abel
    rw [halg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  have hlin_int : IntervalIntegrable
      (fun r => |c / (N : ℝ) - 1| * ‖innerQ r‖ + ‖innerQ r - innerK r‖)
      volume (0 : ℝ) u :=
    (hintQ_norm.const_mul _).add hnorm_diff_int
  have hsplit_le : (∫ r in (0 : ℝ)..u, ‖(c / (N : ℝ)) • innerQ r - innerK r‖) ≤
      ∫ r in (0 : ℝ)..u, (|c / (N : ℝ) - 1| * ‖innerQ r‖ + ‖innerQ r - innerK r‖) :=
    intervalIntegral.integral_mono_on hu.1 hnorm_int hlin_int hpoint_split
  have hlin_eq : (∫ r in (0 : ℝ)..u,
        (|c / (N : ℝ) - 1| * ‖innerQ r‖ + ‖innerQ r - innerK r‖)) =
      |c / (N : ℝ) - 1| * (∫ r in (0 : ℝ)..u, ‖innerQ r‖) +
        ∫ r in (0 : ℝ)..u, ‖innerQ r - innerK r‖ := by
    rw [intervalIntegral.integral_add (hintQ_norm.const_mul _) hnorm_diff_int,
      intervalIntegral.integral_const_mul]
  have hcoeff := predictionOmitIndex_coeff_abs_le (N := N) i j k hN
  have hinner_nn : 0 ≤ ∫ r in (0 : ℝ)..u, ‖innerQ r‖ :=
    intervalIntegral.integral_nonneg hu.1 (fun r _ => norm_nonneg _)
  have hright1_nn : 0 ≤ 3 / (N : ℝ) := by positivity
  have hcap_nn : 0 ≤ Ccap * lval ^ (-1 + (row.d : ℝ)) :=
    mul_nonneg hCcap (Real.rpow_nonneg hl.le _)
  have hterm1 : |c / (N : ℝ) - 1| * (∫ r in (0 : ℝ)..u, ‖innerQ r‖) ≤
      (3 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))) :=
    mul_le_mul hcoeff hinnerQ_L1 hinner_nn hright1_nn
  calc ‖∫ r in (0 : ℝ)..u, ((c / (N : ℝ)) • innerQ r - innerK r)‖
      ≤ ∫ r in (0 : ℝ)..u, ‖(c / (N : ℝ)) • innerQ r - innerK r‖ := hnorm_bound
    _ ≤ ∫ r in (0 : ℝ)..u,
        (|c / (N : ℝ) - 1| * ‖innerQ r‖ + ‖innerQ r - innerK r‖) := hsplit_le
    _ = |c / (N : ℝ) - 1| * (∫ r in (0 : ℝ)..u, ‖innerQ r‖) +
        ∫ r in (0 : ℝ)..u, ‖innerQ r - innerK r‖ := hlin_eq
    _ ≤ (3 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))) +
        Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) :=
        add_le_add hterm1 hdiff_integral_le
    _ = Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ) := by ring


end RieszChaos.ProofsB
