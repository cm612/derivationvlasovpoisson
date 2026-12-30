module

public import RieszChaos.ProofsB.N2.N2Fubini
public import RieszChaos.ProofsB.ShellTime

/-!
# N2: joint measurability and double-time bounds for the visit sets

The double time integral of the two-visit probability for a fixed mark and a
fixed spatial radius `a` is bounded by `3 C L a^4`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma continuous_flow_clamped {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    Continuous (fun q : ℝ × Phase => Φ (s + clamp01 L q.1) s q.2) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hjoint := continuousOn_joint_flow_shifted hframe hsprof
  have htime : Continuous (fun q : ℝ × Phase => s + clamp01 L q.1) :=
    continuous_const.add ((continuous_clamp01 L).comp continuous_fst)
  have hinner : Continuous (fun q : ℝ × Phase => (s + clamp01 L q.1, q.2)) :=
    htime.prodMk continuous_snd
  have hmaps : ∀ q : ℝ × Phase,
      (s + clamp01 L q.1, q.2) ∈ profileTimeInterval T ×ˢ (Set.univ : Set Phase) := by
    intro q
    have hcl := clamp01_mem hL0 q.1
    exact ⟨⟨by linarith [hs.1, hcl.1], by linarith [hs.2, hcl.2, hL1]⟩, mem_univ _⟩
  exact hjoint.comp_continuous hinner hmaps

lemma measurableSet_visit_clamped_joint {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (p : Phase) (a : ℝ) :
    MeasurableSet {q : ℝ × Phase |
      ‖relPos Φ (s + clamp01 L q.1) s q.2 p‖ ≤ a} := by
  have hflow := continuous_flow_clamped (f := f) hframe hs hL0 hL1
  have hcont : Continuous (fun q : ℝ × Phase =>
      ‖relPos Φ (s + clamp01 L q.1) s q.2 p‖) := by
    unfold relPos
    refine continuous_norm.comp ?_
    have h1 : Continuous (fun q : ℝ × Phase =>
        position (Φ (s + clamp01 L q.1) s q.2)) :=
      continuous_fst.comp hflow
    have h2 : Continuous (fun q : ℝ × Phase =>
        position (Φ (s + clamp01 L q.1) s p)) := by
      have hcomp : Continuous (fun q : ℝ × Phase => (q.1, p)) :=
        continuous_fst.prodMk continuous_const
      exact (continuous_fst.comp hflow).comp hcomp
    exact h1.sub h2
  exact hcont.measurable measurableSet_Iic

/-- Double time integral bound for the two-visit set with fixed mark `p` and
fixed radius `a`. -/
lemma doubleTime_relPos_pair_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ s ∈ Set.Icc 0 T, ∀ L : ℝ, 0 < L → L ≤ u₀ →
        ∀ p : Phase, ∀ a : ℝ, 0 < a → a ≤ 1 →
          ∫ u in (0:ℝ)..L, ∫ u' in (0:ℝ)..L,
              (vlasovMeasure f s).real {x : Phase |
                ‖relPos Φ (s + u) s x p‖ ≤ a ∧
                  ‖relPos Φ (s + u') s x p‖ ≤ a} ∂volume ∂volume
            ≤ 3 * C * L * a ^ 4 := by
  obtain ⟨C, hC0, u₀, hu₀pos, hu₀le1, hvisit⟩ := visit_two_time_shifted_real hbase hframe
  refine ⟨C, hC0, u₀, hu₀pos, hu₀le1, ?_⟩
  intro s hs L hLpos hLu₀ p a ha ha1
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let E : ℝ → Set Phase := fun u =>
    {x : Phase | ‖relPos Φ (s + clamp01 L u) s x p‖ ≤ a}
  have hL1 : L ≤ 1 := le_trans hLu₀ hu₀le1
  have hEjoint : MeasurableSet {q : ℝ × Phase | q.2 ∈ E q.1} :=
    measurableSet_visit_clamped_joint (f := f) hframe hs hLpos.le hL1 p a
  have hEmeas : ∀ u, MeasurableSet (E u) := by
    intro u
    have hpre : Measurable (fun x : Phase => (u, x)) :=
      measurable_const.prodMk measurable_id
    have := hEjoint.preimage hpre
    simpa [E, Set.mem_preimage] using this
  -- the actual two-time probability function
  let pfun : ℝ → ℝ → ℝ := fun u u' => (vlasovMeasure f s).real {x : Phase |
      ‖relPos Φ (s + u) s x p‖ ≤ a ∧ ‖relPos Φ (s + u') s x p‖ ≤ a}
  have hp_nonneg : ∀ u u', 0 ≤ pfun u u' := fun _ _ => measureReal_nonneg
  -- a.e. equality with the clamped function on `(Ioc 0 L) × (Ioc 0 L)`
  have hpcongr : ∀ᵐ q ∂((volume.restrict (Set.Ioc 0 L)).prod
      (volume.restrict (Set.Ioc 0 L))),
      pfun q.1 q.2 = (vlasovMeasure f s).real (E q.1 ∩ E q.2) := by
    have hmem1 : ∀ᵐ q ∂((volume.restrict (Set.Ioc (0:ℝ) L)).prod
        (volume.restrict (Set.Ioc (0:ℝ) L))),
        q.1 ∈ Set.Ioc (0:ℝ) L := by
      have hEq : (volume.restrict (Set.Ioc (0:ℝ) L)).prod
            (volume.restrict (Set.Ioc (0:ℝ) L)) =
          (volume.prod (volume.restrict (Set.Ioc (0:ℝ) L))).restrict
            (Set.Ioc 0 L ×ˢ Set.univ) := by
        rw [← Measure.prod_restrict (μ := volume)
          (ν := volume.restrict (Set.Ioc (0:ℝ) L)) (s := Set.Ioc 0 L) (t := Set.univ)]
        simp
      rw [hEq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
      exact hq.1
    have hmem2 : ∀ᵐ q ∂((volume.restrict (Set.Ioc (0:ℝ) L)).prod
        (volume.restrict (Set.Ioc (0:ℝ) L))),
        q.2 ∈ Set.Ioc (0:ℝ) L := by
      have hEq : (volume.restrict (Set.Ioc (0:ℝ) L)).prod
            (volume.restrict (Set.Ioc (0:ℝ) L)) =
          ((volume.restrict (Set.Ioc (0:ℝ) L)).prod volume).restrict
            (Set.univ ×ˢ Set.Ioc 0 L) := by
        rw [← Measure.prod_restrict (μ := volume.restrict (Set.Ioc (0:ℝ) L))
          (ν := volume) (s := Set.univ) (t := Set.Ioc 0 L)]
        simp
      rw [hEq]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with q hq
      exact hq.2
    filter_upwards [hmem1, hmem2] with q hq1 hq2
    have hc1 : clamp01 L q.1 = q.1 := clamp01_eq_of_mem_Ioc hq1
    have hc2 : clamp01 L q.2 = q.2 := clamp01_eq_of_mem_Ioc hq2
    have hset : {x : Phase | ‖relPos Φ (s + q.1) s x p‖ ≤ a ∧
        ‖relPos Φ (s + q.2) s x p‖ ≤ a} = E q.1 ∩ E q.2 := by
      ext x
      simp [E, hc1, hc2]
    simp only [pfun]
    rw [hset]
  have hmeas_clamp : Measurable (fun q : ℝ × ℝ =>
      (vlasovMeasure f s).real (E q.1 ∩ E q.2)) :=
    (measurable_measure_inter_of_joint (ν := vlasovMeasure f s) hEjoint).ennreal_toReal
  have hp_ae : AEStronglyMeasurable (Function.uncurry pfun)
      ((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))) := by
    have hclamp_ae : AEStronglyMeasurable (Function.uncurry pfun)
        ((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (Set.Ioc 0 L))) := by
      -- from measurable clamped
      have h := hmeas_clamp.aestronglyMeasurable (μ := (volume.restrict (Set.Ioc 0 L)).prod
        (volume.restrict (Set.Ioc 0 L)))
      refine h.congr ?_
      filter_upwards [hpcongr] with q hq
      simpa [Function.uncurry] using hq.symm
    exact hclamp_ae
  -- cube and ratio bounds on `Ioc 0 L`
  have hprof_mem : ∀ u ∈ Set.Ioc (0:ℝ) L, s + u ∈ profileTimeInterval T := by
    intro u hu
    exact ⟨by linarith [hs.1, hu.1.le],
      by linarith [hs.2, hu.2, hLu₀, hu₀le1]⟩
  have hp_cube : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ u' ∈ Set.Ioc (0:ℝ) L,
      pfun u u' ≤ C * a ^ 3 := by
    intro u hu u' hu'
    have hu'' : s + u ∈ profileTimeInterval T := hprof_mem u hu
    have hu''' : s + u' ∈ profileTimeInterval T := hprof_mem u' hu'
    have hdiff : |(s + u') - (s + u)| ≤ u₀ := by
      rw [show (s + u') - (s + u) = u' - u by ring]
      calc |u' - u| ≤ L := by
            rw [abs_le]
            constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2, hLpos.le]
        _ ≤ u₀ := hLu₀
    have h := hvisit s hsprof (s + u) hu'' (s + u') hu''' hdiff a ha ha1 p
    have hset : {x : Phase |
          ‖position (Φ (s + u) s x) - position (Φ (s + u) s p)‖ ≤ a ∧
            ‖position (Φ (s + u') s x) - position (Φ (s + u') s p)‖ ≤ a} =
        {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ a ∧
            ‖relPos Φ (s + u') s x p‖ ≤ a} := by
      ext x; rfl
    rw [hset] at h
    calc pfun u u' ≤ C * visitBound a |(s + u') - (s + u)| := h
      _ ≤ C * a ^ 3 := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          exact visitBound_le_cube ha.le (abs_nonneg _)
  have hp_ratio : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ u' ∈ Set.Ioc (0:ℝ) L, u ≠ u' →
      pfun u u' ≤ C * (a ^ 6 / |u - u'| ^ 3) := by
    intro u hu u' hu' hne
    have hu'' : s + u ∈ profileTimeInterval T := hprof_mem u hu
    have hu''' : s + u' ∈ profileTimeInterval T := hprof_mem u' hu'
    have hdiff : |(s + u') - (s + u)| ≤ u₀ := by
      rw [show (s + u') - (s + u) = u' - u by ring]
      calc |u' - u| ≤ L := by
            rw [abs_le]
            constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2, hLpos.le]
        _ ≤ u₀ := hLu₀
    have h := hvisit s hsprof (s + u) hu'' (s + u') hu''' hdiff a ha ha1 p
    have hset : {x : Phase |
          ‖position (Φ (s + u) s x) - position (Φ (s + u) s p)‖ ≤ a ∧
            ‖position (Φ (s + u') s x) - position (Φ (s + u') s p)‖ ≤ a} =
        {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ a ∧
            ‖relPos Φ (s + u') s x p‖ ≤ a} := by
      ext x; rfl
    rw [hset] at h
    have hne_diff : (s + u') - (s + u) ≠ 0 := by
      rw [show (s + u') - (s + u) = u' - u by ring]
      exact sub_ne_zero.mpr (Ne.symm hne)
    have hratio := visitBound_le_ratio ha.le (abs_pos.mpr hne_diff)
    have hdiffeq : |(s + u') - (s + u)| = |u' - u| := by
      rw [show (s + u') - (s + u) = u' - u by ring]
    calc pfun u u' ≤ C * visitBound a |(s + u') - (s + u)| := h
      _ ≤ C * (a ^ 6 / |(s + u') - (s + u)| ^ 3) :=
          mul_le_mul_of_nonneg_left hratio hC0
      _ = C * (a ^ 6 / |u - u'| ^ 3) := by
          rw [hdiffeq, abs_sub_comm]
  have hpair := integral_timePair_le_of_min_bound_gen
    (p := pfun) (a := a) (a0 := 0) (b0 := L) (C := C) ha hLpos.le hC0
    hp_ae hp_nonneg hp_cube hp_ratio
  have h3 : 3 * C * (L - 0) * a ^ 4 = 3 * C * L * a ^ 4 := by ring
  rwa [h3] at hpair

end RieszChaos.N2
