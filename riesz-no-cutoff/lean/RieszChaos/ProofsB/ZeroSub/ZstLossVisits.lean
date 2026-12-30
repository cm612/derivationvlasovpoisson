module

public import RieszChaos.ProofsB.ShellTime
public import RieszChaos.ProofsB.ZeroSub.ZstVisit
public import RieszChaos.ProofsB.ShellNormFar

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

set_option maxHeartbeats 650000 in
/-- The occupation time of a ball about a fixed characteristic has squared
(L^2) norm of order (a^4), uniformly in the fixed characteristic. -/
theorem zst_loss_visits
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : FlatProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ l ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T, l ≤ r →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x : Phase,
      (∫⁻ y, (∫⁻ s in Icc l r,
        ENNReal.ofReal (if ‖position (Φ s 0 y) - position (Φ s 0 x)‖ ≤ a
          then (1 : ℝ) else 0)) ^ 2 ∂vlasovMeasure f 0) ≤ ENNReal.ofReal (C * (r - l) * a ^ 4) := by
  classical
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure_zero
  obtain ⟨CV, hCV, u, hu, _, hshort⟩ := zst_visit_bound_short hα hbase hframe
  let L := Real.sqrt (3 * CV) * Real.sqrt ((T+1) / u + 1)
  refine ⟨L ^ 2, sq_nonneg L, fun l hl r hr hlr a ha ha1 x => ?_⟩
  let U := r - l
  have hU : 0 ≤ U := sub_nonneg.mpr hlr
  have hUle : U ≤ T + 1 := by dsimp [U]; linarith [hl.1, hr.2]
  have htime {s : ℝ} (hs : s ∈ Icc (0 : ℝ) U) : s + l ∈ profileTimeInterval T :=
    ⟨by linarith [hl.1, hs.1], by have hh := hs.2; dsimp [U] at hh; linarith [hr.2]⟩
  let S : Set (ℝ × Phase) := Icc (0 : ℝ) U ×ˢ univ
  let d₀ : ℝ × Phase → ℝ := fun q => relDistance Φ (q.1 + l) (q.2, x)
  let d := S.piecewise d₀ (fun _ => a + 1)
  have hd₀ : ContinuousOn d₀ S := by
    have hm : MapsTo (fun q : ℝ × Phase => (q.1 + l, (q.2, x))) S
        (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      fun _ hq => ⟨htime hq.1, mem_univ _⟩
    have hc : Continuous (fun q : ℝ × Phase => (q.1 + l, (q.2, x))) :=
      (continuous_fst.add continuous_const).prodMk (continuous_snd.prodMk continuous_const)
    change ContinuousOn ((fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2) ∘
      (fun q : ℝ × Phase => (q.1 + l, (q.2, x)))) S
    exact (continuousOn_relDistance hframe).comp hc.continuousOn hm
  have hd : Measurable d :=
    hd₀.measurable_piecewise continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
  have hd_eq {s : ℝ} (hs : s ∈ Icc 0 U) (y : Phase) :
      d (s, y) = ‖position (Φ (s+l) 0 y) - position (Φ (s+l) 0 x)‖ :=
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
  have hdom (s : ℝ) (_ : s ∈ Icc 0 U) (p : Phase × Phase) :
      |K s p.1 p.2| ≤ 1 * (E s).indicator (1 : Phase × Phase → ℝ) p := by
    by_cases hp : p.1 ∈ B s <;> simp [K, E, indicator, hp]
  have hvisit (s : ℝ) (hs : s ∈ Icc 0 U) (s' : ℝ) (hs' : s' ∈ Icc 0 U)
      (hss' : |s' - s| ≤ u) :
      (μ.prod μ) (E s ∩ E s') ≤ ENNReal.ofReal (CV * visitBound a |s' - s|) := by
    have hprod : E s ∩ E s' = (B s ∩ B s') ×ˢ (univ : Set Phase) := by
      ext p
      simp [E]
    rw [hprod, Measure.prod_prod, measure_univ, mul_one]
    change μ {y | d (s, y) ≤ a ∧ d (s', y) ≤ a} ≤ _
    simpa only [hd_eq hs, hd_eq hs', add_sub_add_right_eq_sub] using hshort (s+l) (htime hs) (s'+l) (htime hs')
      (by simpa only [add_sub_add_right_eq_sub] using hss') a ha ha1 x
  obtain ⟨hHS, hnorm⟩ :=
    kernelHSNorm_timeIntegratedKernel_le_of_short_visitBound_ae
      (μ := μ) (K := K) (E := E) hU hu zero_le_one ha ha1 hCV
      (fun s _ => hE s) hEjoint hdom (fun s _ => (hK s).aestronglyMeasurable)
      hKjoint.aestronglyMeasurable hvisit U ⟨hU, le_rfl⟩
  let k (y : Phase) : ℝ := ∫ s in (0 : ℝ)..U, K s y x
  have hk (y z : Phase) : timeIntegratedKernel K 0 U y z = k y := rfl
  have hsq : Integrable (fun p : Phase × Phase => (k p.1) ^ 2) (μ.prod μ) := by
    simpa only [Function.uncurry, hk] using hHS.integrable_sq
  have hsqRow : Integrable (fun y : Phase => (k y) ^ 2) μ := by
    exact hsq.of_comp_fst (IsProbabilityMeasure.ne_zero μ)
  have hk_eq (y : Phase) :
      (∫⁻ s in Icc l r, ENNReal.ofReal
        (if ‖position (Φ s 0 y) - position (Φ s 0 x)‖ ≤ a then (1 : ℝ) else 0)) =
        ENNReal.ofReal (k y) := by
    have hk_shift : k y = ∫ s in l..r, K (s-l) y x := by
      have hh := intervalIntegral.integral_comp_add_right
        (a := 0) (b := U) (fun s => K (s-l) y x) l
      simpa only [k, add_sub_cancel_right, zero_add, U, sub_add_cancel] using hh
    rw [hk_shift, ← restrict_Ioc_eq_restrict_Icc, intervalIntegral.integral_of_le hlr]
    let A : Set ℝ := {s | y ∈ B (s-l)}
    have hA : MeasurableSet A :=
      (hd.comp ((measurable_id.sub_const l).prodMk measurable_const)) measurableSet_Iic
    have hi : Integrable (fun s => K (s-l) y x) (volume.restrict (Ioc l r)) := by
      convert (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Ioc l r))).indicator hA using 1
      funext s
      simp [K, A, indicator]
    rw [ofReal_integral_eq_lintegral_ofReal hi]
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s-l ∈ Icc 0 U := ⟨sub_nonneg.mpr hs.1.le, sub_le_sub_right hs.2 _⟩
      simp [K, B, indicator, hd_eq hs', sub_add_cancel]
    · exact ae_of_all _ fun s => by
        by_cases hs : y ∈ B (s-l) <;> simp [K, indicator, hs]
  have hk_nonneg (y : Phase) : 0 ≤ k y := by
    change 0 ≤ ∫ s in (0 : ℝ)..U, K s y x
    rw [intervalIntegral.integral_of_le hU]
    exact integral_nonneg fun s => by
      by_cases hs : y ∈ B s <;> simp [K, indicator, hs]
  have hnorm' : kernelHSNorm μ (timeIntegratedKernel K 0 U) ≤ a ^ 2 * L * Real.sqrt U := by
    refine hnorm.trans ?_
    rw [one_mul]
    have hratio : Real.sqrt (U / u + 1) ≤ Real.sqrt ((T + 1) / u + 1) :=
      Real.sqrt_le_sqrt (add_le_add (div_le_div_of_nonneg_right hUle hu.le) le_rfl)
    calc
      _ ≤ a ^ 2 * Real.sqrt (3 * CV) * Real.sqrt ((T + 1) / u + 1) * Real.sqrt U :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (by positivity)) (Real.sqrt_nonneg U)
      _ = _ := by dsimp [L]; ring
  have hsq_le : kernelHSNormSq μ (timeIntegratedKernel K 0 U) ≤ L ^ 2 * U * a ^ 4 := by
    have hh := pow_le_pow_left₀ (kernelHSNorm_nonneg μ (timeIntegratedKernel K 0 U)) hnorm' 2
    rw [kernelHSNorm_sq] at hh
    refine hh.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hU]
    ring
  calc
    _ = ∫⁻ y, ENNReal.ofReal ((k y) ^ 2) ∂μ := by
      apply lintegral_congr
      intro y
      rw [hk_eq, ENNReal.ofReal_pow (hk_nonneg y)]
    _ = ENNReal.ofReal (∫ y, (k y) ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hsqRow (ae_of_all _ fun y => sq_nonneg (k y))).symm
    _ = ENNReal.ofReal (kernelHSNormSq μ (timeIntegratedKernel K 0 U)) := by
      rw [kernelHSNormSq_eq_iterated _ hHS]
      simp only [hk, integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ ENNReal.ofReal (L ^ 2 * U * a ^ 4) := ENNReal.ofReal_le_ofReal hsq_le

#print axioms zst_loss_visits

end RieszChaos.ProofsB
