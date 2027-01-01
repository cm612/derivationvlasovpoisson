module

public import VPFPChaos.Tracking.H2.Support

/-!
# H2 disintegration of the weighted marginal

Integration against the weighted marginal `trkH2_hk` is integration over the canonical
sample space against the exponential weight, provided the weighted density and its
push-forward are measurable.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface

/-- Integral formula for the weighted marginal `trkH2_hk`. -/
lemma trkH2_integral_hk (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (hmeas_density : Measurable (fun ω : Config n × Noise n =>
        ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)))
    (hmeas_push : AEMeasurable
        (fun ω : Config n × Noise n => fun i : Fin k => Z ω s (Fin.castLE hk i))
        ((sampleLaw n fIn W).withDensity (fun ω : Config n × Noise n =>
          ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))))
    {f : (Fin k → Phase) → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)
      = ∫ ω, trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
          f (fun i : Fin k => Z ω s (Fin.castLE hk i)) ∂(sampleLaw n fIn W) := by
  unfold trkH2_hk
  rw [integral_map hmeas_push hf.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_density.aemeasurable
    (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (trkH2_weight_nonneg φ m N b M0 T E k hk α u Gfun mfun Z t s ω)]
  simp [smul_eq_mul]

/-- Integral formula for a bounded continuous test obtained from `trkH2_integral_hk`. -/
lemma trkH2_integral_hk_of_continuous (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (hmeas_density : Measurable (fun ω : Config n × Noise n =>
        ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)))
    (hmeas_push : AEMeasurable
        (fun ω : Config n × Noise n => fun i : Fin k => Z ω s (Fin.castLE hk i))
        ((sampleLaw n fIn W).withDensity (fun ω : Config n × Noise n =>
          ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))))
    {f : (Fin k → Phase) → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)
      = ∫ ω, trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
          f (fun i : Fin k => Z ω s (Fin.castLE hk i)) ∂(sampleLaw n fIn W) :=
  trkH2_integral_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
    hmeas_density hmeas_push hf.measurable

/-- Timeline upgrade: the weighted marginal is a finite measure when the push-forward is
a.e. measurable and the weight is bounded by `C`. -/
lemma trkH2_hk_univ_le_of_weight_le (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ ω : Config n × Noise n,
      |trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω| ≤ C)
    (hmeas_push : AEMeasurable
        (fun ω : Config n × Noise n => fun i : Fin k => Z ω s (Fin.castLE hk i))
        ((sampleLaw n fIn W).withDensity (fun ω : Config n × Noise n =>
          ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)))) :
    (trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) Set.univ
      ≤ ENNReal.ofReal C * (sampleLaw n fIn W) Set.univ := by
  unfold trkH2_hk
  rw [Measure.map_apply_of_aemeasurable hmeas_push MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc (∫⁻ ω, ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        ∂(sampleLaw n fIn W))
      ≤ ∫⁻ _ω, ENNReal.ofReal C ∂(sampleLaw n fIn W) := by
        refine lintegral_mono fun ω => ?_
        exact ENNReal.ofReal_le_ofReal ((abs_le.mp (hbound ω)).2)
    _ = ENNReal.ofReal C * (sampleLaw n fIn W) Set.univ := by
        rw [lintegral_const]

end VPFPChaos.Tracking.H2
