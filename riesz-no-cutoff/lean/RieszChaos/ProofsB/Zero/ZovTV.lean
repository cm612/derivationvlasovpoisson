module

public import RieszChaos.ProofsB.Zero.ZovLik
public import RieszChaos.ProofsB.VarSup.OverlapSteps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- The shifted particle law and the final product law differ in total variation by at most
the mean absolute change of the reference weights (copy of `varSup_overlap_tv`). -/
theorem zov_overlap_tv {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZovLevel T F E) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    [IsProbabilityMeasure (productLaw F s N)] [IsProbabilityMeasure (productLaw F t N)] :
    tvDistPaper (particleLaw S (F s) (t - s)) (productLaw F t N) ≤
      ∫ z, |varSupOverlapWeight F S t z - varSupOverlapWeight F S s z|
        ∂initialProductLaw (F 0) N := by
  let μ := initialProductLaw (F 0) N
  let L := varSupOverlapWeight F S
  let G (r : ℝ) := μ.withDensity (fun z => ENNReal.ofReal (L r z))
  have hL (r : ℝ) (hr : r ∈ profileTimeInterval T) : Measurable (L r) :=
    zov_weight_measurable hF hS hr
  have hpos (r : ℝ) (z : Config N) : 0 ≤ L r z := (Real.exp_pos _).le
  have hmap (r : ℝ) (hr : r ∈ profileTimeInterval T) :
      (G r).map (S r) = productLaw F r N :=
    zov_likelihood_law hF hS hr
  have hmass (r : ℝ) (hr : r ∈ profileTimeInterval T)
      (hp : IsProbabilityMeasure (productLaw F r N)) :
      Integrable (L r) μ := by
    have hu := congrArg (fun M : Measure (Config N) => M univ) (hmap r hr)
    rw [Measure.map_apply (hS.measurable r) MeasurableSet.univ, preimage_univ,
      hp.measure_univ] at hu
    change (μ.withDensity (fun z => ENNReal.ofReal (L r z))) univ = 1 at hu
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hu
    exact (lintegral_ofReal_ne_top_iff_integrable (hL r hr).aestronglyMeasurable
      (Eventually.of_forall (hpos r))).mp (by rw [hu]; exact ENNReal.one_ne_top)
  have hpush : (G s).map (S t) = particleLaw S (F s) (t - s) := by
    have h := zov_projection_flow_map hF hS hs t N (le_refl N)
    have hproj : (fun Z : Config N => fun i : Fin N => Z (Fin.castLE (le_refl N) i)) = id := by
      funext Z i
      simp
    have he : (fun z : Config N => fun i : Fin N => S t z (Fin.castLE (le_refl N) i)) =
        S t := by
      funext z i
      simp
    simpa only [marginalLaw, firstKMarginal, he, hproj, Measure.map_id, G, L, μ,
      varSupOverlapWeight] using h
  let _ : IsProbabilityMeasure (particleLaw S (F s) (t - s)) := by
    constructor
    change ((productLaw F s N).map (S (t - s))) univ = 1
    rw [Measure.map_apply (hS.measurable (t - s)) MeasurableSet.univ, preimage_univ, measure_univ]
  obtain ⟨A, hA, hTV⟩ := exists_measurableSet_abs_measureReal_sub_eq_tvDistPaper
    (particleLaw S (F s) (t - s)) (productLaw F t N)
  let B := S t ⁻¹' A
  have hB : MeasurableSet B := hS.measurable t hA
  have hreal (r : ℝ) (hr : r ∈ profileTimeInterval T) :
      (G r).real B = ∫ z in B, L r z ∂μ := by
    change (μ.withDensity (fun z => ENNReal.ofReal (L r z))).real B = _
    rw [measureReal_def, withDensity_apply _ hB,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hpos r)) (hL r hr).aestronglyMeasurable]
  have his := hmass s hs inferInstance
  have hit := hmass t ht inferInstance
  have hdiff := hit.sub his
  rw [← hTV, ← hpush, ← hmap t ht,
    map_measureReal_apply (hS.measurable t) hA, map_measureReal_apply (hS.measurable t) hA]
  change |(G s).real B - (G t).real B| ≤ ∫ z, |L t z - L s z| ∂μ
  rw [hreal s hs, hreal t ht, abs_sub_comm, ← integral_sub hit.integrableOn his.integrableOn]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral hdiff.abs (Eventually.of_forall fun _ => abs_nonneg _))

end RieszChaos.ProofsB
