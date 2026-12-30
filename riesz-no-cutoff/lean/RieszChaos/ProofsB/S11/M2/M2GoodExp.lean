module

public import RieszChaos.ProofsB.S11.M2.M2Poly
public import RieszChaos.ProofsB.S10.OneRow.M1GoodRowAux

/-!
# m2: good/bad event estimates for the deterministic row sums
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Generic good/bad-event integral bound on the one-row good event:
if `h ≥ 0` is bounded by `H` everywhere and by `Cg` on
`PredictionGoodRow`, and the bad event has probability at most `N^{-D}`
with `H N^{-D} ≤ 1`, then `∫ h ≤ Cg + 1`. -/
lemma m2_good_bad_integral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 1 ≤ N)
    {h : Config N → ℝ} (hmeas : Measurable h) (hnn : ∀ Z, 0 ≤ h Z)
    {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ Z, h Z ≤ H)
    {Cg : ℝ} (hCg0 : 0 ≤ Cg)
    (hgood : ∀ Z, PredictionGoodRow 1 α T f χ row flow s N Z → h Z ≤ Cg)
    {D : ℝ}
    (hprob : (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ≤
          (N : ℝ) ^ (-D))
    (hbad : H * (N : ℝ) ^ (-D) ≤ 1) :
    Integrable h (productLaw f s N) ∧
      (∫ Z : Config N, h Z ∂(productLaw f s N)) ≤ Cg + 1 := by
  classical
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_oneParticleMeasure_of_base hbase hframe hs
  have hprobμ : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]; infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprobμ
  have hInt : Integrable h (productLaw f s N) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable H (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn Z)]
    exact hH Z
  have hGmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    RieszChaos.ProofsB.S10.M1.measurableSet_PredictionGoodRow 1 hα hbase.toC2 hχ
      row hrow flow hs hN
  let Grow : Config N → Prop := fun Z => PredictionGoodRow 1 α T f χ row flow s N Z
  let Gind : Config N → ℝ := fun Z => if Grow Z then (1 : ℝ) else 0
  have hGind_meas : Measurable Gind :=
    Measurable.ite hGmeas measurable_const measurable_const
  have hGind_nn : ∀ Z, 0 ≤ Gind Z := fun Z => by
    dsimp [Gind]; split_ifs <;> norm_num
  have hGind_le : ∀ Z, Gind Z ≤ 1 := fun Z => by
    dsimp [Gind]; split_ifs <;> norm_num
  have hGoodInt : Integrable (fun Z => Gind Z * h Z) (productLaw f s N) := by
    have hmeas' : Measurable (fun Z => Gind Z * h Z) := hGind_meas.mul hmeas
    refine Integrable.of_bound hmeas'.aestronglyMeasurable H (Eventually.of_forall fun Z => ?_)
    have h1 : 0 ≤ Gind Z := hGind_nn Z
    have h2 : Gind Z ≤ 1 := hGind_le Z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (hnn Z))]
    calc Gind Z * h Z ≤ 1 * H := mul_le_mul h2 (hH Z) (hnn Z) zero_le_one
      _ = H := one_mul H
  have hBadInt : Integrable (fun Z => (1 - Gind Z) * h Z) (productLaw f s N) := by
    have : (fun Z => (1 - Gind Z) * h Z) = fun Z => h Z - Gind Z * h Z := by
      funext Z; ring
    rw [this]
    exact hInt.sub hGoodInt
  have hsplit : (∫ Z : Config N, h Z ∂(productLaw f s N)) =
      (∫ Z : Config N, Gind Z * h Z ∂(productLaw f s N)) +
        (∫ Z : Config N, (1 - Gind Z) * h Z ∂(productLaw f s N)) := by
    rw [← integral_add hGoodInt hBadInt]
    congr 1
    funext Z; ring
  -- good part
  have hCconst_int : Integrable (fun Z : Config N => Cg * Gind Z) (productLaw f s N) := by
    refine Integrable.of_bound (measurable_const.mul hGind_meas).aestronglyMeasurable Cg
      (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCg0 (hGind_nn Z))]
    calc Cg * Gind Z ≤ Cg * 1 := mul_le_mul_of_nonneg_left (hGind_le Z) hCg0
      _ = Cg := mul_one Cg
  have hgood_mono : (fun Z : Config N => Gind Z * h Z) ≤ᵐ[productLaw f s N]
      fun Z => Cg * Gind Z := by
    filter_upwards with Z
    by_cases hZ : Grow Z
    · have hG1 : Gind Z = 1 := by simp [Gind, hZ]
      rw [hG1, one_mul, mul_one]
      exact hgood Z hZ
    · have hG0 : Gind Z = 0 := by simp [Gind, hZ]
      rw [hG0, zero_mul, mul_zero]
  have hGoodBd : (∫ Z : Config N, Gind Z * h Z ∂(productLaw f s N)) ≤ Cg := by
    have h1 := integral_mono_ae hGoodInt hCconst_int hgood_mono
    have h2 : (∫ Z : Config N, Cg * Gind Z ∂(productLaw f s N)) =
        Cg * ∫ Z : Config N, Gind Z ∂(productLaw f s N) :=
      integral_const_mul Cg Gind
    rw [h2] at h1
    have hGint : Integrable Gind (productLaw f s N) := by
      refine Integrable.of_bound hGind_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun Z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hGind_nn Z)]
      exact hGind_le Z
    have hconst : Integrable (fun _ : Config N => (1 : ℝ)) (productLaw f s N) :=
      integrable_const 1
    have hmono : Gind ≤ᵐ[productLaw f s N] fun _ : Config N => (1 : ℝ) := by
      filter_upwards with Z
      exact hGind_le Z
    have hle1 := integral_mono_ae hGint hconst hmono
    have hle1' : (∫ Z : Config N, Gind Z ∂(productLaw f s N)) ≤ 1 := by
      simpa using hle1
    calc ∫ Z : Config N, Gind Z * h Z ∂(productLaw f s N)
        ≤ Cg * ∫ Z : Config N, Gind Z ∂(productLaw f s N) := h1
      _ ≤ Cg * 1 := mul_le_mul_of_nonneg_left hle1' hCg0
      _ = Cg := mul_one Cg
  -- bad part
  have hbad_mono : (fun Z : Config N => (1 - Gind Z) * h Z) ≤ᵐ[productLaw f s N]
      fun Z => H * (1 - Gind Z) := by
    filter_upwards with Z
    have h1 : 0 ≤ 1 - Gind Z := by linarith [hGind_le Z]
    calc (1 - Gind Z) * h Z = h Z * (1 - Gind Z) := by ring
      _ ≤ H * (1 - Gind Z) := mul_le_mul_of_nonneg_right (hH Z) h1
  have hHconst_int : Integrable (fun Z : Config N => H * (1 - Gind Z))
      (productLaw f s N) := by
    refine Integrable.of_bound
      (measurable_const.mul (measurable_const.sub hGind_meas)).aestronglyMeasurable H
      (Eventually.of_forall fun Z => ?_)
    have h1 : 0 ≤ 1 - Gind Z := by linarith [hGind_le Z]
    have h2 : 1 - Gind Z ≤ 1 := by linarith [hGind_nn Z]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hH0 h1)]
    calc H * (1 - Gind Z) ≤ H * 1 := mul_le_mul_of_nonneg_left h2 hH0
      _ = H := mul_one H
  have hBadBd : (∫ Z : Config N, (1 - Gind Z) * h Z ∂(productLaw f s N)) ≤ 1 := by
    have h1 := integral_mono_ae hBadInt hHconst_int hbad_mono
    rw [integral_const_mul] at h1
    have hbadInt : (∫ Z : Config N, (1 - Gind Z) ∂(productLaw f s N)) =
        (productLaw f s N).real
          {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} := by
      have hind : (fun Z : Config N => 1 - Gind Z) =
          {Z : Config N | ¬ Grow Z}.indicator (fun _ => (1 : ℝ)) := by
        funext Z
        by_cases hZ : Grow Z
        · have hG1 : Gind Z = 1 := by simp [Gind, hZ]
          have hnot : Z ∉ {Z : Config N | ¬ Grow Z} := by simp [hZ]
          rw [hG1, sub_self, Set.indicator_of_notMem hnot]
        · have hG0 : Gind Z = 0 := by simp [Gind, hZ]
          have hmem : Z ∈ {Z : Config N | ¬ Grow Z} := hZ
          rw [hG0, sub_zero, Set.indicator_of_mem hmem]
      rw [hind, integral_indicator_const (1 : ℝ)
        (show MeasurableSet {Z : Config N | ¬ Grow Z} from hGmeas.compl)]
      simp [Grow]
    calc (∫ Z : Config N, (1 - Gind Z) * h Z ∂(productLaw f s N))
        ≤ H * (∫ Z : Config N, (1 - Gind Z) ∂(productLaw f s N)) := h1
      _ = H * (productLaw f s N).real
            {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} := by
          rw [hbadInt]
      _ ≤ H * (N : ℝ) ^ (-D) := by
          refine mul_le_mul_of_nonneg_left ?_ hH0
          exact hprob
      _ ≤ 1 := hbad
  constructor
  · exact hInt
  · rw [hsplit]
    linarith [hGoodBd, hBadBd]

end RieszChaos.ProofsB.S11.M2
