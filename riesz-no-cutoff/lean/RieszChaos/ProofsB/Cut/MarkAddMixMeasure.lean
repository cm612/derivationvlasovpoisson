module

public import RieszChaos.ProofsB.Cut.MixTrialCore
public import RieszChaos.ProofsB.FlatVlasovFrame

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- The relative characteristic preserves phase volume when the backward
characteristics do. This uses only the flow composition law. -/
theorem cut_mark_mix_volume {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    (hback : ∀ t ∈ profileTimeInterval T, MeasurePreserving (Φ 0 t) (volume : Measure Phase) volume)
    (hzero : (0:ℝ) ∈ profileTimeInterval T)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (Φ t s) (volume : Measure Phase) volume := by
  have ht' := hback t ht
  have h₁ : MeasurePreserving (Φ t 0) (volume : Measure Phase) volume := by
    have hm := (hframe.pushes_measure t ht).measurable
    refine ⟨hm,?_⟩
    have he : Φ t 0 ∘ Φ 0 t = id := by
      funext z
      change Φ t 0 (Φ 0 t z) = z
      rw [hframe.characteristics.composition t ht 0 hzero t ht,
        hframe.characteristics.identity t ht]
    calc
      volume.map (Φ t 0) = (volume.map (Φ 0 t)).map (Φ t 0) := by rw [ht'.map_eq]
      _ = volume := by rw [Measure.map_map hm ht'.measurable,he,Measure.map_id]
  have he : Φ t 0 ∘ Φ 0 s = Φ t s := funext
    (hframe.characteristics.composition t ht 0 hzero s hs)
  rw [← he]
  exact h₁.comp (hback s hs)

set_option maxHeartbeats 700000 in
/-- The mixture sampling law is transported by the generating field's
relative characteristic, even though the sampling density is different. -/
theorem cut_mark_mix_preserving {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hmix : CutMixture α T g Φ F) (hframe : IsVlasovFrame α T g Φ)
    (hback : ∀ t ∈ profileTimeInterval T, MeasurePreserving (Φ 0 t) (volume : Measure Phase) volume)
    (hzero : (0:ℝ) ∈ profileTimeInterval T)
    (N : ℕ) {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (Φ t s) (vlasovMeasure (F N) s) (vlasovMeasure (F N) t) := by
  obtain ⟨G,hG0,hG,_,_,_,_,_,hF⟩ := hmix.mixture
  let η := min (1/2:ℝ) ((N:ℝ)^(-2:ℝ))
  let Gt (u : ℝ) (z : Phase) := G (Φ 0 u z)
  let ν (u : ℝ) := volume.withDensity (fun z : Phase => ENNReal.ofReal (Gt u z))
  have hη : 0 ≤ η := le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hη' : 0 ≤ 1-η := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
  have hGm (u : ℝ) (hu : u ∈ profileTimeInterval T) : Measurable (Gt u) :=
    hG.continuous.measurable.comp (hback u hu).measurable
  have hdecomp (u : ℝ) (hu : u ∈ profileTimeInterval T) :
      vlasovMeasure (F N) u = ENNReal.ofReal (1-η) • vlasovMeasure g u + ENNReal.ofReal η • ν u := by
    have hg : Measurable (fun z => ENNReal.ofReal (g u z)) :=
      ENNReal.measurable_ofReal.comp (hmix.schwartz.contDiff u hu).continuous.measurable
    have hGt : Measurable (fun z => ENNReal.ofReal (Gt u z)) :=
      ENNReal.measurable_ofReal.comp (hGm u hu)
    have he : (fun z => ENNReal.ofReal (F N u z)) =
        (ENNReal.ofReal (1-η) • (fun z => ENNReal.ofReal (g u z))) +
          ENNReal.ofReal η • (fun z => ENNReal.ofReal (Gt u z)) := by
      funext z
      change ENNReal.ofReal (F N u z) =
        ENNReal.ofReal (1-η)*ENNReal.ofReal (g u z)+ENNReal.ofReal η*ENNReal.ofReal (Gt u z)
      rw [hF N u z hu]
      change ENNReal.ofReal ((1-η)*g u z+η*Gt u z) = _
      rw [ENNReal.ofReal_add (mul_nonneg hη' (hmix.nonnegative u hu z))
        (mul_nonneg hη (hG0 _).le), ENNReal.ofReal_mul hη',ENNReal.ofReal_mul hη]
    have hgm : Measurable (ENNReal.ofReal (1-η) • (fun z => ENNReal.ofReal (g u z))) := by
      change Measurable (fun z => ENNReal.ofReal (1-η)*ENNReal.ofReal (g u z))
      exact hg.const_mul _
    unfold vlasovMeasure ν
    rw [he,withDensity_add_left hgm,withDensity_smul _ hg,withDensity_smul _ hGt]
  have hV := cut_mark_mix_volume hframe hback hzero hs ht
  have hGpres : MeasurePreserving (Φ t s) (ν s) (ν t) := by
    exact RieszChaos.FlatM4.pr_mp_withDensity hV (ENNReal.measurable_ofReal.comp (hGm t ht)) (fun z => by
      unfold Gt
      rw [hframe.characteristics.composition 0 hzero t ht s hs])
  have hgpres : MeasurePreserving (Φ t s) (vlasovMeasure g s) (vlasovMeasure g t) := by
    have he : Φ t 0 ∘ Φ 0 s = Φ t s :=
      funext (hframe.characteristics.composition t ht 0 hzero s hs)
    rw [← he]
    exact (hframe.pushes_measure t ht).comp (hframe.pushes_measure_backward s hs)
  refine ⟨hV.measurable,?_⟩
  rw [hdecomp s hs,hdecomp t ht,Measure.map_add _ _ hV.measurable,
    Measure.map_smul _ hV.measurable.aemeasurable,
    Measure.map_smul _ hV.measurable.aemeasurable,hgpres.map_eq,hGpres.map_eq]

end RieszChaos.ProofsB
