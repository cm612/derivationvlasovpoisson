module

public import RieszChaos.ProofsB.T2Kernel
public import RieszChaos.ProofsB.Target1
public import RieszChaos.ProofsB.TailLocalization
public import RieszChaos.ProofsB.Target2
public import RieszChaos.ProofsB.LpArithmetic
public import RieszChaos.ProofsB.ScalingArithmetic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section

lemma m16T2_abs_four_sub_le (A B C D : ℝ) :
    |(A - B) - C + D| ≤ |A| + |B| + |C| + |D| := by
  calc |(A - B) - C + D| ≤ |(A - B) - C| + |D| := abs_add_le _ _
    _ ≤ |A - B| + |C| + |D| := by
        have h : |(A - B) - C| ≤ |A - B| + |C| := abs_sub _ _
        linarith
    _ ≤ |A| + |B| + |C| + |D| := by
        have h : |A - B| ≤ |A| + |B| := abs_sub _ _
        linarith


lemma m16T2_m4HRc_uncurry_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A) (r0 : ℝ)
    {q : Phase → ℝ} (hq : Measurable q) [IsProbabilityMeasure (oneParticleMeasure q)] :
    Measurable (Function.uncurry (m4HRc f Φ r0 s a q)) := by
  let μ := oneParticleMeasure q
  have hHRmeas : Measurable (Function.uncurry (m2HR f Φ r0 s a)) :=
    m2HR_uncurry_measurable hbase hframe hs hA r0
  have hHRmeas' : Measurable (fun p : Phase × Phase => m2HR f Φ r0 s a p.1 p.2) := hHRmeas
  have hrow : Measurable (fun z : Phase => ∫ w : Phase, m2HR f Φ r0 s a z w ∂μ) :=
    (hHRmeas.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hcol : Measurable (fun z' : Phase => ∫ w : Phase, m2HR f Φ r0 s a w z' ∂μ) :=
    (hHRmeas.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hbar : Measurable (fun _ : Phase =>
      ∫ w : Phase, (∫ v : Phase, m2HR f Φ r0 s a w v ∂μ) ∂μ) := measurable_const
  have hEq : Function.uncurry (m4HRc f Φ r0 s a q) = fun p : Phase × Phase =>
      (m2HR f Φ r0 s a p.1 p.2 - (∫ w : Phase, m2HR f Φ r0 s a p.1 w ∂μ)) -
        (∫ w : Phase, m2HR f Φ r0 s a w p.2 ∂μ) +
        (∫ w : Phase, (∫ v : Phase, m2HR f Φ r0 s a w v ∂μ) ∂μ) := by
    funext p
    rfl
  rw [hEq]
  exact ((hHRmeas'.sub (hrow.comp measurable_fst)).sub
    (hcol.comp measurable_snd)).add measurable_const


lemma m16T2_m4HRc_sections {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A)
    {r0 M B : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hM0 : 0 ≤ M) (hB0 : 0 ≤ B)
    {q : Phase → ℝ} (hq : Measurable q) [IsProbabilityMeasure (oneParticleMeasure q)]
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (hmean2 : ∀ z : Phase, |∫ w : Phase, m2HR f Φ r0 s a z w
        ∂(oneParticleMeasure q)| ≤ B)
    (hmean1 : ∀ z' : Phase, |∫ w : Phase, m2HR f Φ r0 s a w z'
        ∂(oneParticleMeasure q)| ≤ B)
    (hbar : |∫ w : Phase, (∫ v : Phase, m2HR f Φ r0 s a w v
        ∂(oneParticleMeasure q)) ∂(oneParticleMeasure q)| ≤ B) :
    (∀ z : Phase, Integrable (fun z' : Phase =>
        |m4HRc f Φ r0 s a q z z'| ^ ((3 : ℝ) / 2)) (oneParticleMeasure q)) ∧
    (∀ z' : Phase, Integrable (fun z : Phase =>
        |m4HRc f Φ r0 s a q z z'| ^ ((3 : ℝ) / 2)) (oneParticleMeasure q)) := by
  let p : ℝ := (3 : ℝ) / 2
  have hp1 : 1 ≤ p := by dsimp [p]; norm_num
  have hp0 : 0 < p := by dsimp [p]; norm_num
  let rho2 : ℝ := (2 : ℝ) ^ (p - 1)
  have hrho20 : 0 ≤ rho2 := Real.rpow_nonneg (by norm_num) _
  let μ := oneParticleMeasure q
  haveI : IsProbabilityMeasure μ := inferInstance
  obtain ⟨Cabs, hCabs0, hCabs⟩ := m2HR_abs_bound_Ktr hbase hframe
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  have hHRmeas : Measurable (Function.uncurry (m2HR f Φ r0 s a)) :=
    m2HR_uncurry_measurable hbase hframe hs hA r0
  have hHRpow_meas : ∀ z : Phase, Measurable (fun z' : Phase =>
      |m2HR f Φ r0 s a z z'| ^ p) := by
    intro z
    have hpair : Measurable (fun z' : Phase => (z, z')) :=
      (measurable_const (a := z)).prodMk measurable_id
    have hm : Measurable (fun z' : Phase => m2HR f Φ r0 s a z z') := by
      have h := hHRmeas.comp hpair
      simpa [Function.comp_def, Function.uncurry] using h
    exact (Real.continuous_rpow_const hp0.le).measurable.comp
      (continuous_abs.measurable.comp hm)
  have hHRc_meas : ∀ z : Phase, Measurable (fun z' : Phase =>
      |m4HRc f Φ r0 s a q z z'| ^ p) := by
    intro z
    have hpair : Measurable (fun z' : Phase => (z, z')) :=
      (measurable_const (a := z)).prodMk measurable_id
    have hm : Measurable (fun z' : Phase => m4HRc f Φ r0 s a q z z') := by
      have h := (m16T2_m4HRc_uncurry_measurable hbase hframe hs hA r0 hq).comp hpair
      simpa [Function.comp_def, Function.uncurry] using h
    exact (Real.continuous_rpow_const hp0.le).measurable.comp
      (continuous_abs.measurable.comp hm)
  constructor
  · intro z
    have hKint : Integrable (fun z' : Phase =>
        ‖m2Ktr r0 (position z - position z')‖ ^ p) μ := by
      simpa [p, μ] using (integrable_m2Ktr_pow32_oneParticle_le
        (q := q) hq hχ hr0 hr01 hM0 hmarg (position z)).1
    have hHRpow_int : Integrable (fun z' : Phase =>
        |m2HR f Φ r0 s a z z'| ^ p) μ := by
      have hCA0 : 0 ≤ Cabs * A := mul_nonneg hCabs0 hA.1
      have hC0 : 0 ≤ rho2 * (Cabs * A) ^ p :=
        mul_nonneg hrho20 (Real.rpow_nonneg hCA0 _)
      have hmajor_int : Integrable (fun z' : Phase =>
          rho2 * (Cabs * A) ^ p * (1 + ‖m2Ktr r0 (position z - position z')‖ ^ p)) μ :=
        ((integrable_const (μ := μ) (1 : ℝ)).add hKint).const_mul _
      refine Integrable.mono' hmajor_int (hHRpow_meas z).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have h1 := Real.rpow_le_rpow (abs_nonneg _)
        (hCabs s hs a A hA r0 z z') hp0.le
      have h2 := abs_add_rpow_le_two (p := p) hp1 (1 : ℝ)
        ‖m2Ktr r0 (position z - position z')‖
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), Real.one_rpow,
        abs_norm, abs_of_nonneg (by positivity : (0 : ℝ) ≤
          1 + ‖m2Ktr r0 (position z - position z')‖)] at h2
      calc |m2HR f Φ r0 s a z z'| ^ p
          ≤ (Cabs * A * (1 + ‖m2Ktr r0 (position z - position z')‖)) ^ p := h1
        _ = (Cabs * A) ^ p * (1 + ‖m2Ktr r0 (position z - position z')‖) ^ p := by
            rw [Real.mul_rpow hCA0 (by positivity)]
        _ ≤ (Cabs * A) ^ p * (rho2 *
              (1 + ‖m2Ktr r0 (position z - position z')‖ ^ p)) := by
            refine mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hCA0 _)
        _ = rho2 * (Cabs * A) ^ p *
              (1 + ‖m2Ktr r0 (position z - position z')‖ ^ p) := by ring
    have hpt : ∀ z' : Phase,
        |m4HRc f Φ r0 s a q z z'| ^ p ≤
          rho2 * (|m2HR f Φ r0 s a z z'| ^ p + (3 * B) ^ p) := by
      intro z'
      have hcdef : m4HRc f Φ r0 s a q z z' =
          (m2HR f Φ r0 s a z z' -
              (∫ w : Phase, m2HR f Φ r0 s a z w ∂μ)) -
            (∫ w : Phase, m2HR f Φ r0 s a w z' ∂μ) +
            (∫ w : Phase, (∫ v : Phase, m2HR f Φ r0 s a w v ∂μ) ∂μ) := rfl
      have htri : |m4HRc f Φ r0 s a q z z'| ≤
          |m2HR f Φ r0 s a z z'| + 3 * B := by
        rw [hcdef]
        have h1 := m16T2_abs_four_sub_le
          (m2HR f Φ r0 s a z z')
          (∫ w : Phase, m2HR f Φ r0 s a z w ∂μ)
          (∫ w : Phase, m2HR f Φ r0 s a w z' ∂μ)
          (∫ w : Phase, (∫ v : Phase, m2HR f Φ r0 s a w v ∂μ) ∂μ)
        have h2 := hmean2 z
        have h3 := hmean1 z'
        have h4 := hbar
        linarith
      have hb := Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
      have habs := abs_add_rpow_le_two (p := p) hp1
        |m2HR f Φ r0 s a z z'| (3 * B)
      have habs2 : (|m2HR f Φ r0 s a z z'| + 3 * B) ^ p ≤
          rho2 * (|m2HR f Φ r0 s a z z'| ^ p + (3 * B) ^ p) := by
        simpa [rho2, abs_of_nonneg hB0, abs_of_nonneg (by positivity : (0 : ℝ) ≤
          |m2HR f Φ r0 s a z z'| + 3 * B)] using habs
      exact hb.trans habs2
    have hmajor_int : Integrable (fun z' : Phase =>
        rho2 * (|m2HR f Φ r0 s a z z'| ^ p + (3 * B) ^ p)) μ :=
      (hHRpow_int.add (integrable_const (μ := μ) _)).const_mul _
    exact Integrable.mono' hmajor_int (hHRc_meas z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpt z')
  · intro z'
    have hKint : Integrable (fun z : Phase =>
        ‖m2Ktr r0 (position z' - position z)‖ ^ p) μ := by
      simpa [p, μ] using (integrable_m2Ktr_pow32_oneParticle_le
        (q := q) hq hχ hr0 hr01 hM0 hmarg (position z')).1
    have hKint' : Integrable (fun z : Phase =>
        ‖m2Ktr r0 (position z - position z')‖ ^ p) μ := by
      refine hKint.congr (Filter.Eventually.of_forall fun z => ?_)
      exact congrArg (fun t : ℝ => t ^ p)
        (m2Ktr_norm_symm r0 (position z') (position z))
    have hHRpow_int : Integrable (fun z : Phase =>
        |m2HR f Φ r0 s a z z'| ^ p) μ := by
      have hCA0 : 0 ≤ Cabs * A := mul_nonneg hCabs0 hA.1
      have hC0 : 0 ≤ rho2 * (Cabs * A) ^ p :=
        mul_nonneg hrho20 (Real.rpow_nonneg hCA0 _)
      have hmajor_int : Integrable (fun z : Phase =>
          rho2 * (Cabs * A) ^ p * (1 + ‖m2Ktr r0 (position z - position z')‖ ^ p)) μ :=
        ((integrable_const (μ := μ) (1 : ℝ)).add hKint').const_mul _
      have hmeas_col : Measurable (fun z : Phase =>
          |m2HR f Φ r0 s a z z'| ^ p) := by
        have hpair : Measurable (fun z : Phase => (z, z')) :=
          measurable_id.prodMk (measurable_const (a := z'))
        have hm : Measurable (fun z : Phase => m2HR f Φ r0 s a z z') := by
          have h := hHRmeas.comp hpair
          simpa [Function.comp_def, Function.uncurry] using h
        exact (Real.continuous_rpow_const hp0.le).measurable.comp
          (continuous_abs.measurable.comp hm)
      refine Integrable.mono' hmajor_int hmeas_col.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have h1 := Real.rpow_le_rpow (abs_nonneg _)
        (hCabs s hs a A hA r0 z z') hp0.le
      have h2 := abs_add_rpow_le_two (p := p) hp1 (1 : ℝ)
        ‖m2Ktr r0 (position z - position z')‖
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), Real.one_rpow,
        abs_norm, abs_of_nonneg (by positivity : (0 : ℝ) ≤
          1 + ‖m2Ktr r0 (position z - position z')‖)] at h2
      calc |m2HR f Φ r0 s a z z'| ^ p
          ≤ (Cabs * A * (1 + ‖m2Ktr r0 (position z - position z')‖)) ^ p := h1
        _ = (Cabs * A) ^ p * (1 + ‖m2Ktr r0 (position z - position z')‖) ^ p := by
            rw [Real.mul_rpow hCA0 (by positivity)]
        _ ≤ (Cabs * A) ^ p * (rho2 *
              (1 + ‖m2Ktr r0 (position z - position z')‖ ^ p)) := by
            refine mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hCA0 _)
        _ = rho2 * (Cabs * A) ^ p *
              (1 + ‖m2Ktr r0 (position z - position z')‖ ^ p) := by ring
    have hmeas_col : Measurable (fun z : Phase =>
        |m4HRc f Φ r0 s a q z z'| ^ p) := by
      have hpair : Measurable (fun z : Phase => (z, z')) :=
        measurable_id.prodMk (measurable_const (a := z'))
      have hm : Measurable (fun z : Phase => m4HRc f Φ r0 s a q z z') := by
        have h := (m16T2_m4HRc_uncurry_measurable hbase hframe hs hA r0 hq).comp hpair
        simpa [Function.comp_def, Function.uncurry] using h
      exact (Real.continuous_rpow_const hp0.le).measurable.comp
        (continuous_abs.measurable.comp hm)
    have hpt : ∀ z : Phase,
        |m4HRc f Φ r0 s a q z z'| ^ p ≤
          rho2 * (|m2HR f Φ r0 s a z z'| ^ p + (3 * B) ^ p) := by
      intro z
      have hcdef : m4HRc f Φ r0 s a q z z' =
          (m2HR f Φ r0 s a z z' -
              (∫ w : Phase, m2HR f Φ r0 s a z w ∂μ)) -
            (∫ w : Phase, m2HR f Φ r0 s a w z' ∂μ) +
            (∫ w : Phase, (∫ v : Phase, m2HR f Φ r0 s a w v ∂μ) ∂μ) := rfl
      have htri : |m4HRc f Φ r0 s a q z z'| ≤
          |m2HR f Φ r0 s a z z'| + 3 * B := by
        rw [hcdef]
        have h1 := m16T2_abs_four_sub_le
          (m2HR f Φ r0 s a z z')
          (∫ w : Phase, m2HR f Φ r0 s a z w ∂μ)
          (∫ w : Phase, m2HR f Φ r0 s a w z' ∂μ)
          (∫ w : Phase, (∫ v : Phase, m2HR f Φ r0 s a w v ∂μ) ∂μ)
        have h2 := hmean2 z
        have h3 := hmean1 z'
        have h4 := hbar
        linarith
      have hb := Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
      have habs := abs_add_rpow_le_two (p := p) hp1
        |m2HR f Φ r0 s a z z'| (3 * B)
      have habs2 : (|m2HR f Φ r0 s a z z'| + 3 * B) ^ p ≤
          rho2 * (|m2HR f Φ r0 s a z z'| ^ p + (3 * B) ^ p) := by
        simpa [rho2, abs_of_nonneg hB0, abs_of_nonneg (by positivity : (0 : ℝ) ≤
          |m2HR f Φ r0 s a z z'| + 3 * B)] using habs
      exact hb.trans habs2
    have hmajor_int : Integrable (fun z : Phase =>
        rho2 * (|m2HR f Φ r0 s a z z'| ^ p + (3 * B) ^ p)) μ :=
      (hHRpow_int.add (integrable_const (μ := μ) _)).const_mul _
    exact Integrable.mono' hmajor_int hmeas_col.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpt z)


lemma m16T2_truncated_eq_indicator {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a) {A : ℝ}
    (hA : IsCbOneBound (a s) A) {W : Phase → ℝ} {ref : PathLossReference} :
    let q : Phase → ℝ := referenceOneParticleDensity f W N ref s
    let r0 : ℝ := (N : ℝ) ^ (-(3 : ℝ))
    let μ : Measure Phase := oneParticleMeasure q
    let row : Phase → ℝ := fun z => ∫ w : Phase, m2HR f Φ r0 s a z w ∂μ
    let col : Phase → ℝ := fun z' => ∫ w : Phase, m2HR f Φ r0 s a w z' ∂μ
    let bar : ℝ := ∫ w : Phase, row w ∂μ
    let E : Phase → Phase → ℝ := fun z z' => row z + col z' - bar
    truncatedTransportFormula (N := N) f Φ a s =
      (by
        classical
        exact fun Z : Config N =>
          if minSeparationAtLeast r0 Z then
            (N : ℝ) ^ (-(3 / 2 : ℝ)) * offdiagPairSum (X := Phase) (n := N)
                  (m4HRc f Φ r0 s a q) Z +
              (N : ℝ) ^ (-(3 / 2 : ℝ)) * offdiagPairSum (X := Phase) (n := N) E Z +
              (N : ℝ) ^ (-(3 / 2 : ℝ)) *
                (∑ i : Fin N, plcSingleR f Φ s a (Z i))
          else 0) := by
  intro q r0 μ row col bar E
  classical
  funext Z
  change truncatedTransportFormula (N := N) f Φ a s Z =
    (if minSeparationAtLeast r0 Z then
      (N : ℝ) ^ (-(3 / 2 : ℝ)) * offdiagPairSum (X := Phase) (n := N)
            (m4HRc f Φ r0 s a q) Z +
        (N : ℝ) ^ (-(3 / 2 : ℝ)) * offdiagPairSum (X := Phase) (n := N) E Z +
        (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          (∑ i : Fin N, plcSingleR f Φ s a (Z i))
    else 0)
  by_cases hsep : minSeparationAtLeast r0 Z
  · have hN1 : 1 ≤ N := by omega
    have hr0pos : 0 < r0 := by
      dsimp [r0]
      exact Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (N : ℝ)) _
    have hZcf : IsCollisionFree Z := isCollisionFree_of_minSeparation hr0pos hsep
    have hformula := transportDerivativeFormula_eq_pair_plus_single
      hbase hframe hN1 hS hs ha hA hZcf
    have hEqPair : ∀ i j : Fin N, i ≠ j →
        plcPairH f Φ s a (Z i) (Z j) =
          m4HRc f Φ r0 s a q (Z i) (Z j) + E (Z i) (Z j) := by
      intro i j hij
      have hm10 : plcPairH f Φ s a (Z i) (Z j) = m10H f Φ s a (Z i) (Z j) :=
        congrFun (congrFun (plcPairH_eq_m10H (T := T) (f := f) (Φ := Φ)
          (s := s) a) (Z i)) (Z j)
      have hsep' : r0 ≤ ‖position (Z i) - position (Z j)‖ := hsep i j hij
      have hm2 : m2HR f Φ r0 s a (Z i) (Z j) = m10H f Φ s a (Z i) (Z j) :=
        m2HR_eq_m10H (f := f) (Φ := Φ) (r0 := r0) (s := s) (a := a)
          (z := Z i) (z' := Z j) hsep'
      have hc : m4HRc f Φ r0 s a q (Z i) (Z j) =
          m2HR f Φ r0 s a (Z i) (Z j) - row (Z i) - col (Z j) + bar := rfl
      rw [hm10, ← hm2, hc]
      dsimp [E]
      ring
    have hoffeq : offdiagPairSum (X := Phase) (n := N) (plcPairH f Φ s a) Z =
        offdiagPairSum (X := Phase) (n := N) (m4HRc f Φ r0 s a q) Z +
          offdiagPairSum (X := Phase) (n := N) E Z := by
      unfold offdiagPairSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · simp [hij, hEqPair i j hij]
      · simp [hij]
    unfold truncatedTransportFormula
    rw [if_pos hsep, hformula, hoffeq]
    simp only [if_pos hsep]
    ring
  · unfold truncatedTransportFormula
    rw [if_neg hsep]
    simp only [if_neg hsep]



lemma m16T2_measurableSet_minSeparationAtLeast {N : ℕ} (r : ℝ) :
    MeasurableSet {Z : Config N | minSeparationAtLeast r Z} := by
  have hset : {Z : Config N | minSeparationAtLeast r Z} =
      (⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j),
        {Z : Config N | ‖position (Z i) - position (Z j)‖ < r})ᶜ := by
    ext Z
    simp [minSeparationAtLeast]
  rw [hset]
  refine MeasurableSet.compl ?_
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => ?_
  have hcont : Continuous (fun Z : Config N =>
      ‖position (Z i) - position (Z j)‖) := by
    have h1 : Continuous (fun Z : Config N => position (Z i)) :=
      (ContinuousLinearMap.fst ℝ Pos Pos).continuous.comp
        ((continuous_apply i).comp continuous_id)
    have h2 : Continuous (fun Z : Config N => position (Z j)) :=
      (ContinuousLinearMap.fst ℝ Pos Pos).continuous.comp
        ((continuous_apply j).comp continuous_id)
    exact (h1.sub h2).norm
  exact hcont.measurable measurableSet_Iio



lemma m16T2_log_half_le {N : ℝ} (hN : 2 ≤ N) :
    (1 : ℝ) / 2 ≤ Real.log N := by
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num1 at this ⊢
    linarith
  have hmono : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  linarith

lemma m16T2_one_add_log_rpow_le {N : ℝ} (hN : 2 ≤ N) :
    (1 + Real.log N) ^ ((2 : ℝ) / 3) ≤
      (3 : ℝ) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  have hloghalf := m16T2_log_half_le hN
  have hlog0 : 0 ≤ Real.log N := by linarith
  have h1 : 1 + Real.log N ≤ 3 * Real.log N := by linarith
  have h20 : 0 ≤ 1 + Real.log N := by linarith
  calc (1 + Real.log N) ^ ((2 : ℝ) / 3)
      ≤ (3 * Real.log N) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow h20 h1 (by norm_num)
    _ = (3 : ℝ) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) hlog0

lemma m16T2_pair_scalar_bound {N C A : ℝ} (hN : 2 ≤ N)
    (hC : 0 ≤ C) (hA : 0 ≤ A) :
    N ^ (-(3 / 2 : ℝ)) *
        (4 * N ^ 2 * C * A ^ ((3 : ℝ) / 2) * (1 + Real.log N)) ^ (1 / ((3 : ℝ) / 2))
      ≤ (4 * C) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) *
          A * N ^ (-(1 / 6 : ℝ)) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  have hNpos : 0 < N := by linarith
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)
  have hLhalf := m16T2_log_half_le hN
  have h4C0 : 0 ≤ 4 * C := by positivity
  have hN20 : 0 ≤ N ^ 2 := sq_nonneg N
  have hAp0 : 0 ≤ A ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hA _
  have h1L : 0 ≤ 1 + Real.log N := by linarith
  have hp_eq : (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 := by norm_num
  rw [hp_eq]
  have hprod : (4 * N ^ 2 * C * A ^ ((3 : ℝ) / 2) * (1 + Real.log N)) ^ ((2 : ℝ) / 3)
      = (4 * C) ^ ((2 : ℝ) / 3) * N ^ ((4 : ℝ) / 3) *
          A * (1 + Real.log N) ^ ((2 : ℝ) / 3) := by
    rw [show 4 * N ^ 2 * C * A ^ ((3 : ℝ) / 2) * (1 + Real.log N) =
      (4 * C) * N ^ 2 * A ^ ((3 : ℝ) / 2) * (1 + Real.log N) by ring]
    rw [Real.mul_rpow (by positivity : 0 ≤ (4 * C) * N ^ 2 * A ^ ((3 : ℝ) / 2)) h1L]
    rw [Real.mul_rpow (by positivity : 0 ≤ (4 * C) * N ^ 2) hAp0]
    rw [Real.mul_rpow h4C0 hN20]
    rw [show N ^ 2 = N ^ ((2 : ℕ) : ℝ) from (Real.rpow_natCast N 2).symm]
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
    rw [← Real.rpow_mul hNpos.le (2 : ℝ) ((2 : ℝ) / 3)]
    rw [show (2 : ℝ) * ((2 : ℝ) / 3) = (4 : ℝ) / 3 by norm_num]
    rw [← Real.rpow_mul hA ((3 : ℝ) / 2) ((2 : ℝ) / 3)]
    rw [show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = (1 : ℝ) by norm_num]
    rw [Real.rpow_one]
  rw [hprod]
  have hLstep := m16T2_one_add_log_rpow_le hN
  have hNstep : N ^ (-(3 / 2 : ℝ)) * N ^ ((4 : ℝ) / 3) = N ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    norm_num
  calc N ^ (-(3 / 2 : ℝ)) *
        ((4 * C) ^ ((2 : ℝ) / 3) * N ^ ((4 : ℝ) / 3) *
          A * (1 + Real.log N) ^ ((2 : ℝ) / 3))
      = (4 * C) ^ ((2 : ℝ) / 3) * A *
          (N ^ (-(3 / 2 : ℝ)) * N ^ ((4 : ℝ) / 3)) *
          (1 + Real.log N) ^ ((2 : ℝ) / 3) := by ring
    _ ≤ (4 * C) ^ ((2 : ℝ) / 3) * A *
          (N ^ (-(3 / 2 : ℝ)) * N ^ ((4 : ℝ) / 3)) *
          ((3 : ℝ) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3)) := by
        refine mul_le_mul_of_nonneg_left hLstep ?_
        positivity
    _ = (4 * C) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) *
          A * N ^ (-(1 / 6 : ℝ)) * (Real.log N) ^ ((2 : ℝ) / 3) := by
        rw [hNstep]
        ring



lemma m16T2_rpow_half_log_le_critical {N : ℝ} (hN : 2 ≤ N) :
    N ^ (-(1 / 2 : ℝ)) * Real.log N ≤
      N ^ ((-(1 : ℝ) / 6)) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  have hNpos : 0 < N := by linarith
  have hLhalf := m16T2_log_half_le hN
  have hL0 : 0 ≤ Real.log N := by linarith
  have hLpos : 0 < Real.log N := by linarith
  have hLleN : Real.log N ≤ N := by
    have := Real.log_le_sub_one_of_pos hNpos
    linarith
  have hcube : (Real.log N) ^ ((1 : ℝ) / 3) ≤ N ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hL0 hLleN (by norm_num)
  have hLsplit : Real.log N =
      (Real.log N) ^ ((1 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3) := by
    have h := Real.rpow_add hLpos ((1 : ℝ) / 3) ((2 : ℝ) / 3)
    have harg : (1 : ℝ) / 3 + (2 : ℝ) / 3 = 1 := by norm_num
    rw [harg, Real.rpow_one] at h
    exact h
  have hNneg : 0 ≤ N ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hNpos) _
  calc N ^ (-(1 / 2 : ℝ)) * Real.log N
      = N ^ (-(1 / 2 : ℝ)) *
          ((Real.log N) ^ ((1 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3)) := by
        conv_lhs => rw [hLsplit]
    _ ≤ N ^ (-(1 / 2 : ℝ)) *
          (N ^ ((1 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcube (Real.rpow_nonneg hL0 _)) hNneg
    _ = (N ^ (-(1 / 2 : ℝ)) * N ^ ((1 : ℝ) / 3)) *
          (Real.log N) ^ ((2 : ℝ) / 3) := by ring
    _ = N ^ ((-(1 : ℝ) / 6)) * (Real.log N) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hNpos]
        congr 2
        norm_num

lemma m16T2_row_scalar_bound {N Cm M A : ℝ} (hN : 2 ≤ N)
    (hCm : 0 ≤ Cm) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    let r0 : ℝ := N ^ (-(3 : ℝ))
    let B : ℝ := Cm * A * (r0 + (1 + M * Real.log (2 / r0)) / N)
    3 * N ^ ((1 : ℝ) / 2) * B ≤
      3 * Cm * (3 + 5 * M) * A * N ^ ((-(1 : ℝ) / 6)) *
        (Real.log N) ^ ((2 : ℝ) / 3) := by
  intro r0 B
  have hNpos : 0 < N := by linarith
  have hLhalf := m16T2_log_half_le hN
  have hL0 : 0 ≤ Real.log N := by linarith
  have hlogN0 : 0 < Real.log N := by linarith
  have hr0pos : 0 < r0 := by
    dsimp [r0]; exact Real.rpow_pos_of_pos hNpos _
  have hlog2r0_nonneg : 0 ≤ Real.log (2 / r0) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hr0pos]
    have hr01 : r0 ≤ 1 := by
      dsimp [r0]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    linarith
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have h1 : 0 ≤ 1 + M * Real.log (2 / r0) := by positivity
    have h2 : 0 ≤ (1 + M * Real.log (2 / r0)) / N := div_nonneg h1 (by linarith)
    positivity
  have hlog2r0_le : Real.log (2 / r0) ≤ 5 * Real.log N := by
    have h2 : Real.log (2 / r0) = Real.log 2 + 3 * Real.log N := by
      dsimp [r0]
      rw [show (2 : ℝ) / N ^ (-(3 : ℝ)) = 2 * N ^ (3 : ℝ) by
        rw [Real.rpow_neg (le_of_lt hNpos)]
        norm_num]
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hNpos _).ne']
      rw [Real.log_rpow hNpos]
    have hlog2 : Real.log 2 ≤ 2 * Real.log N := by
      have hlt1 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      linarith
    linarith
  have h1M : 1 + M * Real.log (2 / r0) ≤ (2 + 5 * M) * Real.log N := by
    have hlog2 : 1 ≤ 2 * Real.log N := by linarith
    have hmul : M * Real.log (2 / r0) ≤ M * (5 * Real.log N) :=
      mul_le_mul_of_nonneg_left hlog2r0_le hM
    nlinarith
  have hrow_pow : N ^ ((1 : ℝ) / 2) * r0 = N ^ (-(5 : ℝ) / 2) := by
    dsimp [r0]
    rw [← Real.rpow_add hNpos]
    congr 1
    norm_num
  have hrow1 : N ^ ((1 : ℝ) / 2) * r0 ≤
      N ^ ((-(1 : ℝ) / 6)) * (Real.log N) ^ ((2 : ℝ) / 3) := by
    rw [hrow_pow]
    exact RieszChaos.M15.row_error_le_critical_rate hN
  have hrow2 : N ^ ((1 : ℝ) / 2) *
      ((1 + M * Real.log (2 / r0)) / N) ≤
        (2 + 5 * M) * (N ^ ((-(1 : ℝ) / 6)) * (Real.log N) ^ ((2 : ℝ) / 3)) := by
    have hNinv : N ^ ((1 : ℝ) / 2) / N = N ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv]
      rw [show N⁻¹ = N ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one]]
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    calc N ^ ((1 : ℝ) / 2) * ((1 + M * Real.log (2 / r0)) / N)
        = (N ^ ((1 : ℝ) / 2) / N) * (1 + M * Real.log (2 / r0)) := by ring
      _ = N ^ (-(1 / 2 : ℝ)) * (1 + M * Real.log (2 / r0)) := by rw [hNinv]
      _ ≤ N ^ (-(1 / 2 : ℝ)) * ((2 + 5 * M) * Real.log N) := by
          exact mul_le_mul_of_nonneg_left h1M (Real.rpow_nonneg (le_of_lt hNpos) _)
      _ = (2 + 5 * M) * (N ^ (-(1 / 2 : ℝ)) * Real.log N) := by ring
      _ ≤ (2 + 5 * M) *
            (N ^ ((-(1 : ℝ) / 6)) * (Real.log N) ^ ((2 : ℝ) / 3)) := by
          exact mul_le_mul_of_nonneg_left (m16T2_rpow_half_log_le_critical hN)
            (by positivity)
  have hBexp : B = Cm * A *
      (r0 + (1 + M * Real.log (2 / r0)) / N) := rfl
  calc 3 * N ^ ((1 : ℝ) / 2) * B
      = 3 * Cm * A * (N ^ ((1 : ℝ) / 2) *
          (r0 + (1 + M * Real.log (2 / r0)) / N)) := by
        rw [hBexp]; ring
    _ = 3 * Cm * A * (N ^ ((1 : ℝ) / 2) * r0 +
          N ^ ((1 : ℝ) / 2) * ((1 + M * Real.log (2 / r0)) / N)) := by ring
    _ ≤ 3 * Cm * A * (N ^ ((-(1 : ℝ) / 6)) * (Real.log N) ^ ((2 : ℝ) / 3) +
          (2 + 5 * M) * (N ^ ((-(1 : ℝ) / 6)) * (Real.log N) ^ ((2 : ℝ) / 3))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hrow1 hrow2) ?_
        positivity
    _ = 3 * Cm * (3 + 5 * M) * A * N ^ ((-(1 : ℝ) / 6)) *
          (Real.log N) ^ ((2 : ℝ) / 3) := by ring


end

end RieszChaos.ProofsB
