module

public import RieszChaos.ProofsB.S3.MixGoodSetup
public import RieszChaos.ProofsB.S3.GoodBiasCore

/-!
# Representation of the conditional force mean as a time integral

Parameterized by an arbitrary sampling law `law` transported by the profile
flow from time `s` to later times.  No positivity is used.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

set_option maxHeartbeats 600000 in
lemma mix_predictionForcePairMean_eq_time_integral
    {α T : ℝ} {g : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T g)
    (hT : 0 < T) {law : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hprob : IsProbabilityMeasure (vlasovMeasure law s))
    (hmp : ∀ r ∈ Set.Icc (0 : ℝ) u,
      MeasurePreserving (flow.Φ (s + r) s) (vlasovMeasure law s)
        (vlasovMeasure law (s + r)))
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    (hQb : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    (z : Phase) :
    predictionForcePairMean α χ row N lval flow.Φ s u (vlasovMeasure law s) z =
      (1 / (N : ℝ)) • ∫ r in (0 : ℝ)..u,
        ∫ y : Phase, predictionQ α χ row N lval
          (position (independentPath flow.Φ s r z) - position y)
          (velocity (independentPath flow.Φ s r z) - velocity y)
          ∂(vlasovMeasure law (s + r)) := by
  haveI hprobI := hprob
  have hhpos : 0 < signH row N := signH_pos row hN
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hfin : IsFiniteMeasure (vlasovMeasure law s) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let Qrel : ℝ → Phase → Pos := fun r z' =>
    predictionQ α χ row N lval
      (position (independentRel flow.Φ s r z z'))
      (velocity (independentRel flow.Φ s r z z'))
  have hQmeas : Measurable (fun p : ℝ × Phase => Qrel p.1 p.2) := by
    simpa [Qrel] using measurable_predictionQ_relative_phase α hχ row N lval flow s z
  have hInt : Integrable (Function.uncurry Qrel)
      ((volume.restrict (Set.uIoc (0 : ℝ) u)).prod (vlasovMeasure law s)) := by
    have hvol : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) u)) := by
      rw [Set.uIoc_of_le hu.1]
      exact Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) u
    haveI hprod : IsFiniteMeasure
        ((volume.restrict (Set.uIoc (0 : ℝ) u)).prod (vlasovMeasure law s)) := by
      infer_instance
    refine Integrable.of_bound hQmeas.aestronglyMeasurable (C_Q * lval ^ (-2 : ℝ)) ?_
    filter_upwards with q
    change ‖Qrel q.1 q.2‖ ≤ C_Q * lval ^ (-2 : ℝ)
    exact hQb _ _
  have hswap := intervalIntegral_integral_swap (f := Qrel) hInt
  have hpull : predictionForcePairMean α χ row N lval flow.Φ s u
        (vlasovMeasure law s) z =
      (1 / (N : ℝ)) • ∫ z' : Phase,
        (∫ r in (0 : ℝ)..u, Qrel r z') ∂(vlasovMeasure law s) := by
    unfold predictionForcePairMean predictionForcePair
    rw [integral_smul]
  rw [hpull, ← hswap]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hu.1] at hr
  have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
  have hsu : s + r ∈ profileTimeInterval T :=
    s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
  let ψ : Phase := independentPath flow.Φ s r z
  have hψ : ψ = flow.Φ (s + r) s z := rfl
  let g : Phase → Pos := fun y =>
    predictionQ α χ row N lval
      (position (ψ - y)) (velocity (ψ - y))
  have hgmeas : AEStronglyMeasurable g (vlasovMeasure law (s + r)) := by
    have hcont : Continuous g := by
      have hy : Continuous (fun y : Phase => ψ - y) := continuous_const.sub continuous_id
      have hpair : Continuous (fun y : Phase =>
          (position (ψ - y), velocity (ψ - y))) :=
        (continuous_fst.comp hy).prodMk (continuous_snd.comp hy)
      exact (continuous_predictionQ (α := α) hχ row N lval).comp hpair
    exact hcont.measurable.aestronglyMeasurable
  have hrew : (∫ z' : Phase, Qrel r z' ∂(vlasovMeasure law s)) =
      ∫ y : Phase, predictionQ α χ row N lval
        (position (independentPath flow.Φ s r z) - position y)
        (velocity (independentPath flow.Φ s r z) - velocity y)
        ∂(vlasovMeasure law (s + r)) := by
    have hcomp' : (∫ z' : Phase, g (flow.Φ (s + r) s z')
          ∂(vlasovMeasure law s)) =
        ∫ y : Phase, g y ∂(vlasovMeasure law (s + r)) := by
      have hmp_r := hmp r hr
      rw [← hmp_r.map_eq]
      exact (integral_map hmp_r.measurable.aemeasurable
        (by rwa [hmp_r.map_eq])).symm
    calc (∫ z' : Phase, Qrel r z' ∂(vlasovMeasure law s))
        = ∫ z' : Phase, g (flow.Φ (s + r) s z') ∂(vlasovMeasure law s) := by
          apply integral_congr_ae
          filter_upwards with z'
          simp [Qrel, g, ψ, independentRel, independentPath]
      _ = ∫ y : Phase, g y ∂(vlasovMeasure law (s + r)) := hcomp'
      _ = _ := rfl
  exact hrew

end RieszChaos.ProofsB
