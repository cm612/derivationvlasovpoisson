module

public import RieszChaos.ProofsB.ShellTime
public import RieszChaos.ProofsB.ShellVisits
public import RieszChaos.ProofsB.ShellNormFar

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

set_option maxHeartbeats 650000 in
/-- The occupation time of a ball about a fixed characteristic has squared
(L^2) norm of order (a^4), uniformly in the fixed characteristic. -/
theorem varSup_loss_visits
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x : Phase,
      (∫⁻ y, (∫⁻ s in Icc 0 T,
        ENNReal.ofReal (if ‖position (Φ s 0 y) - position (Φ s 0 x)‖ ≤ a
          then (1 : ℝ) else 0)) ^ 2 ∂vlasovMeasure f 0) ≤ ENNReal.ofReal (C * a ^ 4) := by
  classical
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨CV, hCV, u, hu, _, hshort⟩ := visit_bound_short_visitBound hbase hframe
  let L := Real.sqrt (3 * CV) * Real.sqrt (T / u + 1) * Real.sqrt T
  refine ⟨L ^ 2, sq_nonneg L, fun a ha ha1 x => ?_⟩
  have hT : 0 ≤ T := hbase.hT.le
  have htime : Icc (0 : ℝ) T ⊆ profileTimeInterval T :=
    fun _ hs => ⟨hs.1, hs.2.trans (by linarith)⟩
  let S : Set (ℝ × Phase) := Icc (0 : ℝ) T ×ˢ univ
  let d₀ : ℝ × Phase → ℝ := fun q => relDistance Φ q.1 (q.2, x)
  let d := S.piecewise d₀ (fun _ => a + 1)
  have hd₀ : ContinuousOn d₀ S := by
    have hm : MapsTo (fun q : ℝ × Phase => (q.1, (q.2, x))) S
        (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      fun _ hq => ⟨htime hq.1, mem_univ _⟩
    have hc : Continuous (fun q : ℝ × Phase => (q.1, (q.2, x))) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    change ContinuousOn ((fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2) ∘
      (fun q : ℝ × Phase => (q.1, (q.2, x)))) S
    exact (continuousOn_relDistance hframe).comp hc.continuousOn hm
  have hd : Measurable d :=
    hd₀.measurable_piecewise continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
  have hd_eq {s : ℝ} (hs : s ∈ Icc 0 T) (y : Phase) :
      d (s, y) = ‖position (Φ s 0 y) - position (Φ s 0 x)‖ :=
    Set.piecewise_eq_of_mem S d₀ (fun _ => a + 1) ⟨hs, mem_univ _⟩
  let B (s : ℝ) : Set Phase := {y | d (s, y) ≤ a}
  let E (s : ℝ) : Set (Phase × Phase) := B s ×ˢ univ
  let K (s : ℝ) (y _ : Phase) : ℝ := (B s).indicator (fun _ => (1 : ℝ)) y
  have hB (s : ℝ) : MeasurableSet (B s) :=
    (hd.comp (measurable_const.prodMk measurable_id)) measurableSet_Iic
  have hE (s : ℝ) : MeasurableSet (E s) := (hB s).prod MeasurableSet.univ
  have hEjoint : MeasurableSet {q : ℝ × (Phase × Phase) | q.2 ∈ E q.1} := by
    have hm := hd.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
      Measurable (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)))
    have hpre : MeasurableSet ((fun q : ℝ × (Phase × Phase) => d (q.1, q.2.1)) ⁻¹'
        Iic a) := hm measurableSet_Iic
    convert hpre using 1
    ext q
    simp [E, B]
  have hKjoint : Measurable (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2) := by
    convert (measurable_const : Measurable (fun _ : ℝ × (Phase × Phase) => (1 : ℝ))).indicator
      hEjoint using 1
    funext q
    simp [K, E, B, indicator]
  have hK (s : ℝ) : Measurable (Function.uncurry (K s)) :=
    ((measurable_const : Measurable (fun _ : Phase => (1 : ℝ))).indicator (hB s)).comp
      measurable_fst
  have hdom (s : ℝ) (_ : s ∈ Icc 0 T) (p : Phase × Phase) :
      |K s p.1 p.2| ≤ 1 * (E s).indicator (1 : Phase × Phase → ℝ) p := by
    by_cases hp : p.1 ∈ B s <;> simp [K, E, indicator, hp]
  have hvisit (s : ℝ) (hs : s ∈ Icc 0 T) (s' : ℝ) (hs' : s' ∈ Icc 0 T)
      (hss' : |s' - s| ≤ u) :
      (μ.prod μ) (E s ∩ E s') ≤ ENNReal.ofReal (CV * visitBound a |s' - s|) := by
    have hprod : E s ∩ E s' = (B s ∩ B s') ×ˢ (univ : Set Phase) := by
      ext p
      simp [E]
    rw [hprod, Measure.prod_prod, measure_univ, mul_one]
    change μ {y | d (s, y) ≤ a ∧ d (s', y) ≤ a} ≤ _
    simpa only [hd_eq hs, hd_eq hs'] using hshort s (htime hs) s' (htime hs') hss' a ha ha1 x
  obtain ⟨hHS, hnorm⟩ :=
    kernelHSNorm_timeIntegratedKernel_le_of_short_visitBound_ae
      (μ := μ) (K := K) (E := E) hT hu zero_le_one ha ha1 hCV
      (fun s _ => hE s) hEjoint hdom (fun s _ => (hK s).aestronglyMeasurable)
      hKjoint.aestronglyMeasurable hvisit T ⟨hT, le_rfl⟩
  let k (y : Phase) : ℝ := ∫ s in (0 : ℝ)..T, K s y x
  have hk (y z : Phase) : timeIntegratedKernel K 0 T y z = k y := rfl
  have hsq : Integrable (fun p : Phase × Phase => (k p.1) ^ 2) (μ.prod μ) := by
    simpa only [Function.uncurry, hk] using hHS.integrable_sq
  have hsqRow : Integrable (fun y : Phase => (k y) ^ 2) μ := by
    exact hsq.of_comp_fst (IsProbabilityMeasure.ne_zero μ)
  have hk_eq (y : Phase) :
      (∫⁻ s in Icc 0 T, ENNReal.ofReal
        (if ‖position (Φ s 0 y) - position (Φ s 0 x)‖ ≤ a then (1 : ℝ) else 0)) =
        ENNReal.ofReal (k y) := by
    change _ = ENNReal.ofReal (∫ s in (0 : ℝ)..T, K s y x)
    rw [← restrict_Ioc_eq_restrict_Icc, intervalIntegral.integral_of_le hT]
    let A : Set ℝ := {s | y ∈ B s}
    have hA : MeasurableSet A :=
      (hd.comp (measurable_id.prodMk measurable_const)) measurableSet_Iic
    have hi : Integrable (fun s => K s y x) (volume.restrict (Ioc 0 T)) := by
      convert (integrable_const (1 : ℝ) :
        Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 T))).indicator hA using 1
      funext s
      simp [K, A, indicator]
    rw [ofReal_integral_eq_lintegral_ofReal hi]
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
      simp [K, B, indicator, hd_eq hs']
    · exact ae_of_all _ fun s => by
        by_cases hs : y ∈ B s <;> simp [K, indicator, hs]
  have hk_nonneg (y : Phase) : 0 ≤ k y := by
    change 0 ≤ ∫ s in (0 : ℝ)..T, K s y x
    rw [intervalIntegral.integral_of_le hT]
    exact integral_nonneg fun s => by
      by_cases hs : y ∈ B s <;> simp [K, indicator, hs]
  have hsq_le : kernelHSNormSq μ (timeIntegratedKernel K 0 T) ≤ L ^ 2 * a ^ 4 := by
    have hh := pow_le_pow_left₀ (kernelHSNorm_nonneg μ (timeIntegratedKernel K 0 T)) hnorm 2
    rw [kernelHSNorm_sq] at hh
    refine hh.trans_eq ?_
    dsimp [L]
    ring
  calc
    _ = ∫⁻ y, ENNReal.ofReal ((k y) ^ 2) ∂μ := by
      apply lintegral_congr
      intro y
      rw [hk_eq, ENNReal.ofReal_pow (hk_nonneg y)]
    _ = ENNReal.ofReal (∫ y, (k y) ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hsqRow (ae_of_all _ fun y => sq_nonneg (k y))).symm
    _ = ENNReal.ofReal (kernelHSNormSq μ (timeIntegratedKernel K 0 T)) := by
      rw [kernelHSNormSq_eq_iterated _ hHS]
      simp only [hk, integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ ENNReal.ofReal (L ^ 2 * a ^ 4) := ENNReal.ofReal_le_ofReal hsq_le

end RieszChaos.ProofsB
