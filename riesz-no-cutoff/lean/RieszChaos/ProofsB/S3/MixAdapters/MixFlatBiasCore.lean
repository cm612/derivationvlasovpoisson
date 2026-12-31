module

public import RieszChaos.ProofsB.S3.MixAdapters.MixLawProps

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Flat-profile integrability of the Riesz kernel in its second variable. -/
lemma flat_be_K_row_int {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hflat : FlatProfile α T g) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun y : Phase => rieszKernel α (x - y.1)) (vlasovMeasure g t) := by
  rw [RieszChaos.ProofsB.m2_flat_vlasov_integrable hflat ht]
  simpa using RieszChaos.ProofsB.m2_flat_riesz_integrable hflat ht x

set_option maxHeartbeats 600000 in
/-- Flat-profile representation of the conditional mean of one integrated
force summand as a time integral of the spatial conditional mean. -/
lemma flat_predictionForcePairMean_eq_time_integral {α T : ℝ}
    {g : ℝ → Phase → ℝ} (hflat : FlatProfile α T g)
    (flow : IndependentVlasovFlow α T g)
    (hframe : IsVlasovFrame α T g flow.Φ) (hT : 0 < T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    (hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    (z : Phase) :
    predictionForcePairMean α χ row N lval flow.Φ s u (vlasovMeasure g s) z =
      (1 / (N : ℝ)) • ∫ r in (0 : ℝ)..u,
        ∫ y : Phase, predictionQ α χ row N lval
          (position (independentPath flow.Φ s r z) - position y)
          (velocity (independentPath flow.Φ s r z) - velocity y)
          ∂(vlasovMeasure g (s + r)) := by
  have hhpos : 0 < signH row N := signH_pos row hN
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure g s) :=
    flat_vlasovMeasure_prob hflat hframe hsprof
  haveI hfin : IsFiniteMeasure (vlasovMeasure g s) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let Qrel : ℝ → Phase → Pos := fun r z' =>
    predictionQ α χ row N lval
      (position (independentRel flow.Φ s r z z'))
      (velocity (independentRel flow.Φ s r z z'))
  have hQmeas : Measurable (fun p : ℝ × Phase => Qrel p.1 p.2) := by
    simpa [Qrel] using measurable_predictionQ_relative_phase α hχ row N lval flow s z
  have hInt : Integrable (Function.uncurry Qrel)
      ((volume.restrict (Set.uIoc (0 : ℝ) u)).prod (vlasovMeasure g s)) := by
    have hvol : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) u)) := by
      rw [Set.uIoc_of_le hu.1]
      exact Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) u
    haveI hprod : IsFiniteMeasure
        ((volume.restrict (Set.uIoc (0 : ℝ) u)).prod (vlasovMeasure g s)) := by
      infer_instance
    refine Integrable.of_bound hQmeas.aestronglyMeasurable (C_Q * lval ^ (-2 : ℝ)) ?_
    filter_upwards with q
    change ‖Qrel q.1 q.2‖ ≤ C_Q * lval ^ (-2 : ℝ)
    exact hQb _ _
  have hswap := intervalIntegral_integral_swap (f := Qrel) hInt
  have hpull : predictionForcePairMean α χ row N lval flow.Φ s u
      (vlasovMeasure g s) z =
      (1 / (N : ℝ)) • ∫ z' : Phase,
        (∫ r in (0 : ℝ)..u, Qrel r z') ∂(vlasovMeasure g s) := by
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
  let hfun : Phase → Pos := fun y =>
    predictionQ α χ row N lval
      (position (ψ - y)) (velocity (ψ - y))
  have hhmeas : AEStronglyMeasurable hfun (vlasovMeasure g (s + r)) := by
    have hcont : Continuous hfun := by
      have hy : Continuous (fun y : Phase => ψ - y) := continuous_const.sub continuous_id
      have hpair : Continuous (fun y : Phase =>
          (position (ψ - y), velocity (ψ - y))) :=
        (continuous_fst.comp hy).prodMk (continuous_snd.comp hy)
      exact (continuous_predictionQ (α := α) hχ row N lval).comp hpair
    exact hcont.measurable.aestronglyMeasurable
  have hcomp := integral_comp_flow_ts hframe hT hsprof hsu hhmeas
  have hrew : (∫ z' : Phase, Qrel r z' ∂(vlasovMeasure g s)) =
      ∫ y : Phase, predictionQ α χ row N lval
        (position (independentPath flow.Φ s r z) - position y)
        (velocity (independentPath flow.Φ s r z) - velocity y)
        ∂(vlasovMeasure g (s + r)) := by
    have hcomp' : (∫ z' : Phase, hfun (flow.Φ (s + r) s z') ∂(vlasovMeasure g s)) =
        ∫ y : Phase, hfun y ∂(vlasovMeasure g (s + r)) := hcomp
    calc (∫ z' : Phase, Qrel r z' ∂(vlasovMeasure g s))
        = ∫ z' : Phase, hfun (flow.Φ (s + r) s z') ∂(vlasovMeasure g s) := by
          apply integral_congr_ae
          filter_upwards with z'
          simp [Qrel, hfun, ψ, independentRel, independentPath]
      _ = ∫ y : Phase, hfun y ∂(vlasovMeasure g (s + r)) := hcomp'
      _ = _ := rfl
  exact hrew

end RieszChaos.ProofsB.MixAdapters
