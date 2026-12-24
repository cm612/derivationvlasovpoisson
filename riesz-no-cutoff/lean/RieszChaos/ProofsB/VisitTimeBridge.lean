module

public import RieszChaos.ProofsB.ShellVisits
public import RieszChaos.ProofsB.KernelHSNormFubini
public import RieszChaos.ProofsB.ShellTime
public import RieszChaos.ProofsB.ShellNorm

/-!
# From the two-time visit bounds to `ShellVisitTimeBound`

This bridges the pair-law visit estimates (`ShellVisits`) to the
`ShellVisitTimeBound` interface consumed by `ShellNorm`, using the
time-partition lemma of `ShellTime` and the Fubini expansion of
`KernelHSNormFubini`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- The visit-indicator kernel `K_a(t, z, z') = 1_{|X_t z - X_t z'| ≤ a}`. -/
noncomputable def visitIndicatorKernel (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ) :
    ℝ → Phase → Phase → ℝ :=
  fun t z z' => visitIndicator Φ a t (z, z')

lemma ballVisitSet_eq_pairSet (Φ : ℝ → ℝ → Phase → Phase) (a r r' : ℝ) :
    ballVisitSet Φ a r r' =
      {p : Phase × Phase |
        ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
        ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} := by
  ext p
  simp [ballVisitSet, relDistance, relPosition]

lemma lintegral_eNorm_visitIndicator_mul
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {t t' : ℝ} (ht : t ∈ profileTimeInterval T) (ht' : t' ∈ profileTimeInterval T) (a : ℝ) :
    ∫⁻ p : Phase × Phase,
        ‖visitIndicator Φ a t p * visitIndicator Φ a t' p‖ₑ
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      = ENNReal.ofReal
          (((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real
            (ballVisitSet Φ a t t')) := by
  let μp : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  haveI : IsProbabilityMeasure μp := by
    haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
      isProbabilityMeasure_vlasovMeasure_zero hbase
    infer_instance
  set S : Set (Phase × Phase) := ballVisitSet Φ a t t' with hSdef
  have hmeasS : MeasurableSet S :=
    measurableSet_ballVisitSet (f := f) (T := T) (α := α) hframe ht ht' a
  have hprod_eq : (fun p : Phase × Phase =>
      visitIndicator Φ a t p * visitIndicator Φ a t' p) =
      Set.indicator S (fun _ => (1 : ℝ)) := by
    funext p
    by_cases h : p ∈ S
    · rw [Set.indicator_of_mem h]
      have h1 : p ∈ ballSet Φ a t := h.1
      have h2 : p ∈ ballSet Φ a t' := h.2
      simp [visitIndicator, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h]
      have h1 : p ∉ ballSet Φ a t ∨ p ∉ ballSet Φ a t' := by
        by_contra hcon
        push_neg at hcon
        exact h ⟨hcon.1, hcon.2⟩
      rcases h1 with h1 | h1 <;>
        simp [visitIndicator, Set.indicator_of_notMem h1]
  have hnonneg : ∀ p : Phase × Phase,
      0 ≤ visitIndicator Φ a t p * visitIndicator Φ a t' p :=
    fun p => mul_nonneg (visitIndicator_nonneg Φ a t p) (visitIndicator_nonneg Φ a t' p)
  have hint : Integrable (fun p : Phase × Phase =>
      visitIndicator Φ a t p * visitIndicator Φ a t' p) μp := by
    have hmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
        visitIndicator Φ a t p * visitIndicator Φ a t' p) μp := by
      rw [hprod_eq]
      exact ((measurable_const : Measurable fun _ : Phase × Phase => (1 : ℝ)).indicator
        hmeasS).aestronglyMeasurable
    refine Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall fun p => ?_)
    have hp := congrFun hprod_eq p
    rw [hp]
    by_cases h : p ∈ S
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs]; simp
    · rw [Set.indicator_of_notMem h, Real.norm_eq_abs]; simp
  have h1 : ∫⁻ p : Phase × Phase,
        ‖visitIndicator Φ a t p * visitIndicator Φ a t' p‖ₑ ∂μp =
      ∫⁻ p : Phase × Phase,
        ENNReal.ofReal (visitIndicator Φ a t p * visitIndicator Φ a t' p) ∂μp := by
    apply lintegral_congr
    intro p
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg p)]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)]
  rw [integral_visitIndicator_mul_eq_measureReal (f := f) (T := T) (α := α) hframe ht ht' a]



theorem visitIndicator_short_hs_bound
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {C1 Ccube u₀ : ℝ} (hC10 : 0 ≤ C1) (hCcube0 : 0 ≤ Ccube) (hu₀ : 0 < u₀)
    (hshort : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        |r' - r| ≤ u₀ → ∀ a : ℝ, 0 < a → a ≤ 1 →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} ≤
            ENNReal.ofReal (C1 * visitBound a |r' - r|))
    (hcube : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        ∀ a : ℝ, 0 < a →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} ≤
            Ccube * a ^ 3) :
    ∃ Cbase : ℝ, 0 ≤ Cbase ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        ∀ a0 b0 : ℝ, 0 ≤ a0 → a0 ≤ b0 → b0 ≤ T + 1 → b0 - a0 ≤ u₀ →
          IsHilbertSchmidtKernel (vlasovMeasure f 0)
              (timeIntegratedKernel (visitIndicatorKernel Φ a) a0 b0) ∧
            kernelHSNorm (vlasovMeasure f 0)
                (timeIntegratedKernel (visitIndicatorKernel Φ a) a0 b0) ≤
              Cbase * Real.sqrt (b0 - a0) * a ^ 2 := by
  let Cmax : ℝ := max C1 Ccube
  have hCmax0 : 0 ≤ Cmax := le_trans hC10 (le_max_left _ _)
  have hC1le : C1 ≤ Cmax := le_max_left _ _
  have hCcubele : Ccube ≤ Cmax := le_max_right _ _
  refine ⟨Real.sqrt (3 * Cmax), Real.sqrt_nonneg _, fun a ha0 ha1 a0 b0 ha0_nn hab hb0S hδu => ?_⟩
  have hb0I : b0 ∈ profileTimeInterval T := ⟨le_trans ha0_nn hab, hb0S⟩
  have ha0I : a0 ∈ profileTimeInterval T := ⟨ha0_nn, le_trans hab hb0S⟩
  let μ := vlasovMeasure f 0
  let μp := μ.prod μ
  let K : ℝ → Phase → Phase → ℝ := visitIndicatorKernel Φ a
  let G : ℝ × ℝ → ℝ := fun s =>
    if |s.1 - s.2| ≤ a then Cmax * a ^ 3
    else Cmax * a ^ 6 * |s.1 - s.2| ^ (-3 : ℝ)
  have hG0 : ∀ s : ℝ × ℝ, 0 ≤ G s := by
    intro s; dsimp [G]
    split_ifs
    · positivity
    · positivity
  have hG_bound : ∀ s : ℝ × ℝ, G s ≤ Cmax * a ^ 3 := by
    intro s; dsimp [G]
    split_ifs with hle
    · exact le_rfl
    · have hlt : a < |s.1 - s.2| := lt_of_not_ge hle
      have hu_pos : 0 < |s.1 - s.2| := lt_trans ha0 hlt
      have hred : |s.1 - s.2| ^ (-3 : ℝ) = (|s.1 - s.2| ^ 3)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
          Real.rpow_natCast]
      rw [hred, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity : (0 : ℝ) < |s.1 - s.2| ^ 3)]
      have hcube' : a ^ 3 ≤ |s.1 - s.2| ^ 3 :=
        pow_le_pow_left₀ ha0.le hlt.le 3
      calc Cmax * a ^ 6 = Cmax * (a ^ 3 * a ^ 3) := by ring
        _ = (Cmax * a ^ 3) * a ^ 3 := by ring
        _ ≤ (Cmax * a ^ 3) * |s.1 - s.2| ^ 3 :=
            mul_le_mul_of_nonneg_left hcube' (by positivity)
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc a0 b0)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Real.volume_uIoc]
    exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure ((volume.restrict (Set.uIoc a0 b0)).prod
      (volume.restrict (Set.uIoc a0 b0))) := inferInstance
  have hGmeas : AEStronglyMeasurable G
      ((volume.restrict (Set.uIoc a0 b0)).prod (volume.restrict (Set.uIoc a0 b0))) := by
    refine Measurable.aestronglyMeasurable ?_
    have hmeas_abs : Measurable (fun s : ℝ × ℝ => |s.1 - s.2|) :=
      continuous_abs.measurable.comp
        (by fun_prop : Continuous fun s : ℝ × ℝ => s.1 - s.2).measurable
    have hpow : Measurable (fun s : ℝ × ℝ => |s.1 - s.2| ^ (-3 : ℝ)) := by fun_prop
    exact Measurable.ite (measurableSet_le hmeas_abs measurable_const) measurable_const
      (measurable_const.mul hpow)
  have hGint : Integrable G
      ((volume.restrict (Set.uIoc a0 b0)).prod (volume.restrict (Set.uIoc a0 b0))) :=
    Integrable.of_bound hGmeas (Cmax * a ^ 3)
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 s)]
        exact hG_bound s)
  have hKmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a0 b0)).prod μp) := by
    have hbase_meas := aeStronglyMeasurable_visitIndicator (f := f) (T := T) (α := α)
      hframe (a := a) (s := b0) hb0I
    have hsub : Set.Ioc a0 b0 ⊆ Set.Ioc (0 : ℝ) b0 := by
      intro x hx; exact ⟨lt_of_le_of_lt ha0_nn hx.1, hx.2⟩
    have hle_meas : (volume.restrict (Set.uIoc a0 b0)).prod μp ≤
        (volume.restrict (Set.Ioc (0 : ℝ) b0)).prod μp := by
      rw [Set.uIoc_of_le hab]
      exact Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
    refine (hbase_meas.mono_measure hle_meas).congr ?_
    filter_upwards with q
    rfl
  have hbound_ae : ∀ᵐ s ∂((volume.restrict (Set.uIoc a0 b0)).prod
        (volume.restrict (Set.uIoc a0 b0))),
      ∫⁻ p : Phase × Phase, ‖K s.1 p.1 p.2 * K s.2 p.1 p.2‖ₑ ∂μp ≤
        ENNReal.ofReal (G s) := by
    have hmem : ∀ᵐ s ∂((volume.restrict (Set.uIoc a0 b0)).prod
        (volume.restrict (Set.uIoc a0 b0))),
        s ∈ Set.uIoc a0 b0 ×ˢ Set.uIoc a0 b0 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)
    filter_upwards [hmem] with s hs
    rw [Set.uIoc_of_le hab] at hs
    have hs1I : s.1 ∈ profileTimeInterval T :=
      ⟨le_trans ha0_nn (le_of_lt hs.1.1), le_trans hs.1.2 hb0S⟩
    have hs2I : s.2 ∈ profileTimeInterval T :=
      ⟨le_trans ha0_nn (le_of_lt hs.2.1), le_trans hs.2.2 hb0S⟩
    have hlin := lintegral_eNorm_visitIndicator_mul (f := f) (T := T) (α := α)
      hbase hframe (a := a) hs1I hs2I
    have hLHS : ∫⁻ p : Phase × Phase, ‖K s.1 p.1 p.2 * K s.2 p.1 p.2‖ₑ ∂μp =
        ∫⁻ p : Phase × Phase,
          ‖visitIndicator Φ a s.1 p * visitIndicator Φ a s.2 p‖ₑ ∂μp := by
      apply lintegral_congr; intro p; rfl
    rw [hLHS, hlin]
    apply ENNReal.ofReal_le_ofReal
    have hsubabs : |s.2 - s.1| ≤ u₀ := by
      rw [abs_le]
      constructor <;> linarith [hs.1.1, hs.1.2, hs.2.1, hs.2.2, hδu]
    have hset_eq : ballVisitSet Φ a s.1 s.2 =
        {p : Phase × Phase |
          ‖position (Φ s.1 0 p.1) - position (Φ s.1 0 p.2)‖ ≤ a ∧
          ‖position (Φ s.2 0 p.1) - position (Φ s.2 0 p.2)‖ ≤ a} :=
      ballVisitSet_eq_pairSet Φ a s.1 s.2
    by_cases hle : |s.1 - s.2| ≤ a
    · dsimp [G]
      rw [if_pos hle]
      have hc := hcube s.1 hs1I s.2 hs2I a ha0
      rw [← hset_eq] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right hCcubele (by positivity))
    · have hlt : a < |s.1 - s.2| := lt_of_not_ge hle
      have hu_pos : 0 < |s.2 - s.1| := by
        rw [abs_sub_comm]; exact lt_trans ha0 hlt
      have hne : s.1 ≠ s.2 := by
        intro heq; rw [heq, sub_self, abs_zero] at hlt; linarith
      dsimp [G]
      rw [if_neg hle]
      have hsb := hshort s.1 hs1I s.2 hs2I hsubabs a ha0 ha1
      rw [← hset_eq] at hsb
      have hreal : μp.real (ballVisitSet Φ a s.1 s.2) ≤
          C1 * visitBound a |s.1 - s.2| := by
        have h := measure_real_le_of_le_ofReal
          (mul_nonneg hC10 (visitBound_nonneg ha0.le (abs_nonneg _))) hsb
        simpa [abs_sub_comm] using h
      have hrat := visitBound_le_ratio ha0.le (lt_trans ha0 hlt)
      have h1 : μp.real (ballVisitSet Φ a s.1 s.2) ≤
          Cmax * (a ^ 6 / |s.1 - s.2| ^ 3) := by
        calc μp.real (ballVisitSet Φ a s.1 s.2)
            ≤ C1 * visitBound a |s.1 - s.2| := hreal
          _ ≤ C1 * (a ^ 6 / |s.1 - s.2| ^ 3) :=
              mul_le_mul_of_nonneg_left hrat hC10
          _ ≤ Cmax * (a ^ 6 / |s.1 - s.2| ^ 3) :=
              mul_le_mul_of_nonneg_right hC1le (by positivity)
      refine h1.trans_eq ?_
      have hred : |s.1 - s.2| ^ (-3 : ℝ) = (|s.1 - s.2| ^ 3)⁻¹ := by
        have hu' : 0 < |s.1 - s.2| := lt_trans ha0 hlt
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu'.le,
          Real.rpow_natCast]
      rw [hred, ← div_eq_mul_inv]
      ring
  have hmain := kernelHSNormSq_timeIntegratedKernel_le_of_lintegral_majorant
    (μ := μ) (a := a0) (b := b0) hab (K := K) hKmeas (g := G) hG0 hGint hbound_ae
  -- lintegral majorant bound from the scalar visit integral
  have hcubeG : ∀ r ∈ Set.Ioc a0 b0, ∀ r' ∈ Set.Ioc a0 b0,
      G (r, r') ≤ Cmax * a ^ 3 := by
    intro r hr r' hr'
    dsimp [G]
    by_cases h : |r - r'| ≤ a
    · rw [if_pos h]
    · rw [if_neg h]
      have hlt : a < |r - r'| := lt_of_not_ge h
      have hu_pos : 0 < |r - r'| := lt_trans ha0 hlt
      have hred : |r - r'| ^ (-3 : ℝ) = (|r - r'| ^ 3)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
          Real.rpow_natCast]
      rw [hred, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity : (0 : ℝ) < |r - r'| ^ 3)]
      have hcube' : a ^ 3 ≤ |r - r'| ^ 3 := pow_le_pow_left₀ ha0.le hlt.le 3
      calc Cmax * a ^ 6 = Cmax * (a ^ 3 * a ^ 3) := by ring
        _ = (Cmax * a ^ 3) * a ^ 3 := by ring
        _ ≤ (Cmax * a ^ 3) * |r - r'| ^ 3 :=
            mul_le_mul_of_nonneg_left hcube' (by positivity)
  have hratioG : ∀ r ∈ Set.Ioc a0 b0, ∀ r' ∈ Set.Ioc a0 b0, r ≠ r' →
      G (r, r') ≤ Cmax * (a ^ 6 / |r - r'| ^ 3) := by
    intro r hr r' hr' hne
    dsimp [G]
    by_cases h : |r - r'| ≤ a
    · rw [if_pos h]
      have hu_pos : 0 < |r - r'| := by
        rw [abs_pos]; exact sub_ne_zero.mpr hne
      have hu_le : |r - r'| ≤ a := h
      have hpowle : |r - r'| ^ 3 ≤ a ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hu_le 3
      have hmul : a ^ 3 * |r - r'| ^ 3 ≤ a ^ 6 := by
        calc a ^ 3 * |r - r'| ^ 3 ≤ a ^ 3 * a ^ 3 :=
              mul_le_mul_of_nonneg_left hpowle (by positivity)
          _ = a ^ 6 := by ring
      have hdiv : a ^ 3 ≤ a ^ 6 / |r - r'| ^ 3 :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < |r - r'| ^ 3)).mpr hmul
      exact mul_le_mul_of_nonneg_left hdiv hCmax0
    · rw [if_neg h]
      have hred : |r - r'| ^ (-3 : ℝ) = (|r - r'| ^ 3)⁻¹ := by
        have hu_pos : 0 < |r - r'| := by rw [abs_pos]; exact sub_ne_zero.mpr hne
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
          Real.rpow_natCast]
      rw [hred, ← div_eq_mul_inv]
      rw [mul_div_assoc]
  have hGmajor' := lintegral_timePair_le_of_min_bound_gen (ha := ha0) (hab := hab)
    (hC := hCmax0) (p := fun r r' => G (r, r')) (a := a) (a0 := a0) (b0 := b0)
    (C := Cmax) (fun r r' => hG0 (r, r')) hcubeG hratioG
  have hGmajor : ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (G q)
      ∂((volume.restrict (Set.Ioc a0 b0)).prod (volume.restrict (Set.Ioc a0 b0)))
      ≤ ENNReal.ofReal (3 * Cmax * (b0 - a0) * a ^ 4) := by
    simpa only using hGmajor'
  have hGint_Ioc : Integrable G
      ((volume.restrict (Set.Ioc a0 b0)).prod (volume.restrict (Set.Ioc a0 b0))) := by
    rw [← Set.uIoc_of_le hab]
    exact hGint
  have hGint_eq : ENNReal.ofReal
        (∫ q : ℝ × ℝ, G q
          ∂((volume.restrict (Set.Ioc a0 b0)).prod (volume.restrict (Set.Ioc a0 b0)))) =
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (G q)
        ∂((volume.restrict (Set.Ioc a0 b0)).prod (volume.restrict (Set.Ioc a0 b0))) :=
    ofReal_integral_eq_lintegral_ofReal hGint_Ioc
      (Filter.Eventually.of_forall fun q => hG0 q)
  have hreal_major : ∫ q : ℝ × ℝ, G q
      ∂((volume.restrict (Set.Ioc a0 b0)).prod (volume.restrict (Set.Ioc a0 b0)))
      ≤ 3 * Cmax * (b0 - a0) * a ^ 4 := by
    rw [← hGint_eq] at hGmajor
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hGmajor
  have hprod_int_eq : ∫ q : ℝ × ℝ, G q
      ∂((volume.restrict (Set.Ioc a0 b0)).prod (volume.restrict (Set.Ioc a0 b0)))
      = ∫ r in a0..b0, ∫ r' in a0..b0, G (r, r') := by
    rw [MeasureTheory.integral_prod G hGint_Ioc]
    have hconv : ∀ (g : ℝ → ℝ),
        ∫ x : ℝ, g x ∂(volume.restrict (Set.Ioc a0 b0)) = ∫ x in a0..b0, g x := by
      intro g
      exact (intervalIntegral.integral_of_le hab).symm
    simp_rw [hconv]
  have hnormSq_le : kernelHSNormSq μ (timeIntegratedKernel K a0 b0)
      ≤ 3 * Cmax * (b0 - a0) * a ^ 4 := by
    refine hmain.2.trans ?_
    rw [← hprod_int_eq]
    exact hreal_major
  refine ⟨hmain.1, ?_⟩
  have hnorm_nonneg : 0 ≤ kernelHSNorm μ (timeIntegratedKernel K a0 b0) :=
    kernelHSNorm_nonneg μ _
  have hdelta_nonneg : 0 ≤ b0 - a0 := sub_nonneg.mpr hab
  have hrhs_nonneg : 0 ≤ Real.sqrt (3 * Cmax) * Real.sqrt (b0 - a0) * a ^ 2 := by
    have h1 : 0 ≤ Real.sqrt (3 * Cmax) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (b0 - a0) := Real.sqrt_nonneg _
    positivity
  have hsq : kernelHSNorm μ (timeIntegratedKernel K a0 b0) ^ 2
      ≤ (Real.sqrt (3 * Cmax) * Real.sqrt (b0 - a0) * a ^ 2) ^ 2 := by
    rw [kernelHSNorm_sq]
    refine hnormSq_le.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hdelta_nonneg]
    ring
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hrhs_nonneg hsq



set_option maxHeartbeats 800000 in
/-- The two-time visit integral bound `ShellVisitTimeBound` follows from the
pair-law visit estimates via the short-interval kernel bound and the
`ShellTime` partition lemma. -/
theorem shellVisitTimeBound_of_visits
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ShellVisitTimeBound T f Φ := by
  obtain ⟨C1, hC10, u₀, hu₀pos, hu₀le1, hshort⟩ :=
    visit_bound_pair_short_visitBound (f := f) (T := T) (α := α) hbase hframe
  obtain ⟨Ccube, hCcube0, hcube⟩ :=
    visit_bound_pair_cube_real (f := f) (T := T) (α := α) hbase hframe
  obtain ⟨CB, hCB0, hshort_hs⟩ := visitIndicator_short_hs_bound
    (f := f) (T := T) (α := α) hbase hframe hC10 hCcube0 hu₀pos hshort hcube
  let μ := vlasovMeasure f 0
  let μp := μ.prod μ
  let D : ℝ := (T + 1) / u₀ + 1
  have hD0 : 0 ≤ D := by
    dsimp [D]
    have hS0 : 0 ≤ T + 1 := by linarith [hbase.hT]
    positivity
  let Cfinal : ℝ := CB ^ 2 * D
  have hCfinal0 : 0 ≤ Cfinal := by positivity
  refine ⟨Cfinal, hCfinal0, fun s hs a ha0 ha1 => ?_⟩
  let K : ℝ → Phase → Phase → ℝ := visitIndicatorKernel Φ a
  have hS0 : 0 ≤ T + 1 := by linarith [hbase.hT]
  have hCa0 : 0 ≤ CB * a ^ 2 := mul_nonneg hCB0 (pow_nonneg ha0.le 2)
  have hshort_a : ∀ a0 b0, 0 ≤ a0 → a0 ≤ b0 → b0 ≤ T + 1 → b0 - a0 ≤ u₀ →
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K a0 b0) ∧
      kernelHSNorm μ (timeIntegratedKernel K a0 b0) ≤
        (CB * a ^ 2) * Real.sqrt (b0 - a0) := by
    intro a0 b0 ha0n hab hbS hδu
    obtain ⟨hK, hN⟩ := hshort_hs a ha0 ha1 a0 b0 ha0n hab hbS hδu
    refine ⟨hK, ?_⟩
    calc kernelHSNorm μ (timeIntegratedKernel K a0 b0)
        ≤ CB * Real.sqrt (b0 - a0) * a ^ 2 := hN
      _ = (CB * a ^ 2) * Real.sqrt (b0 - a0) := by ring
  have hint : ∀ a0 b0 c0, 0 ≤ a0 → a0 ≤ b0 → b0 ≤ c0 → c0 ≤ T + 1 →
      ∀ z z' : Phase, IntervalIntegrable (fun t => K t z z') volume a0 c0 := by
    intro a0 b0 c0 ha0n hab hbc hcS z z'
    have hac : a0 ≤ c0 := le_trans hab hbc
    have hfun_eq : (fun t : ℝ => K t z z') =
        fun t => if relDistance Φ t (z, z') ≤ a then (1 : ℝ) else 0 := by
      funext t
      by_cases h : relDistance Φ t (z, z') ≤ a
      · have hmem : (z, z') ∈ ballSet Φ a t := h
        simp [K, visitIndicatorKernel, visitIndicator, hmem, h]
      · have hmem : (z, z') ∉ ballSet Φ a t := h
        simp [K, visitIndicatorKernel, visitIndicator, hmem, h]
    rw [hfun_eq]
    have hjoint : ContinuousOn (fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2)
        (profileTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))) :=
      continuousOn_relDistance (f := f) (T := T) (α := α) hframe
    have hmap : ContinuousOn (fun t : ℝ => (t, (z, z'))) (profileTimeInterval T) :=
      continuousOn_id.prodMk continuousOn_const
    have hmap_mem : MapsTo (fun t : ℝ => (t, (z, z'))) (profileTimeInterval T)
        (profileTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun t ht => ⟨ht, mem_univ _⟩
    have hcomp : ContinuousOn
        ((fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2) ∘
          (fun t : ℝ => (t, (z, z')))) (profileTimeInterval T) :=
      hjoint.comp hmap hmap_mem
    have hcurve : ContinuousOn (fun t : ℝ => relDistance Φ t (z, z'))
        (profileTimeInterval T) := by
      simpa only [Function.comp_def] using hcomp
    have hsub : Icc a0 c0 ⊆ profileTimeInterval T :=
      fun t ht => ⟨le_trans ha0n ht.1, le_trans ht.2 hcS⟩
    have hcurveIcc : ContinuousOn (fun t : ℝ => relDistance Φ t (z, z')) (Icc a0 c0) :=
      hcurve.mono hsub
    have hae_rel : AEStronglyMeasurable (fun t : ℝ => relDistance Φ t (z, z'))
        (volume.restrict (Icc a0 c0)) :=
      hcurveIcc.aestronglyMeasurable measurableSet_Icc
    have hreal_meas : Measurable (fun r : ℝ => if r ≤ a then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hae_ind : AEStronglyMeasurable
        (fun t : ℝ => if relDistance Φ t (z, z') ≤ a then (1 : ℝ) else 0)
        (volume.restrict (Icc a0 c0)) :=
      (hreal_meas.comp_aemeasurable hae_rel.aemeasurable).aestronglyMeasurable
    have hIcc_fin : volume (Icc a0 c0) < ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hIntOn : IntegrableOn
        (fun t : ℝ => if relDistance Φ t (z, z') ≤ a then (1 : ℝ) else 0)
        (Icc a0 c0) volume := by
      refine IntegrableOn.of_bound hIcc_fin hae_ind 1 (Filter.Eventually.of_forall fun t => ?_)
      split_ifs <;> simp
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr hIntOn
  have hpart := kernelHSNorm_timeIntegratedKernel_le_of_short
    (μ := μ) (K := K) (u := u₀) (S := T + 1) (C := CB * a ^ 2)
    hu₀pos hS0 hCa0 hshort_a hint
  have hsI : s ∈ profileTimeInterval T := hs
  have hpart_s := hpart s hs.1 hs.2
  have hsq_le : kernelHSNormSq μ (timeIntegratedKernel K 0 s)
      ≤ (CB * a ^ 2) ^ 2 * D * s := by
    rw [← kernelHSNorm_sq]
    have hnorm_le : kernelHSNorm μ (timeIntegratedKernel K 0 s)
        ≤ CB * a ^ 2 * Real.sqrt (D * s) := by
      have hN := hpart_s.2
      have hD_eq : Real.sqrt (D) * Real.sqrt s = Real.sqrt (D * s) :=
        (Real.sqrt_mul hD0 s).symm
      calc kernelHSNorm μ (timeIntegratedKernel K 0 s)
          ≤ (CB * a ^ 2) * Real.sqrt (D) * Real.sqrt s := hN
        _ = CB * a ^ 2 * (Real.sqrt D * Real.sqrt s) := by ring
        _ = CB * a ^ 2 * Real.sqrt (D * s) := by rw [hD_eq]
    have h1 := pow_le_pow_left₀ (kernelHSNorm_nonneg μ (timeIntegratedKernel K 0 s))
      hnorm_le 2
    have hrhs_eq : (CB * a ^ 2 * Real.sqrt (D * s)) ^ 2 = (CB * a ^ 2) ^ 2 * D * s := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hD0 hs.1)]
      ring
    exact h1.trans_eq hrhs_eq
  have heq := integral_sq_visitIndicator_eq (f := f) (T := T) (α := α)
    hbase hframe (a := a) (s := s) hsI
  have hsq_eq : (∫ t in (0 : ℝ)..s, ∫ t' in (0 : ℝ)..s,
        μp.real (ballVisitSet Φ a t t'))
      = kernelHSNormSq μ (timeIntegratedKernel K 0 s) := by
    rw [← heq]
    rfl
  rw [hsq_eq]
  calc kernelHSNormSq μ (timeIntegratedKernel K 0 s)
      ≤ (CB * a ^ 2) ^ 2 * D * s := hsq_le
    _ = Cfinal * s * a ^ 4 := by
        dsimp [Cfinal]
        ring

end RieszChaos.ProofsB
