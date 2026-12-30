module

public import RieszChaos.ProofsB.S10.R0.S10RowsR0Aux

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma predictionJKernel_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} (s : ℝ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (z z' : Phase) :
    0 ≤ predictionJKernel row N lval flow.Φ s z z' := by
  rw [predictionJKernel_eq_s9]
  refine intervalIntegral.integral_nonneg (signH_pos' row hN).le ?_
  intro u hu
  exact predictionJBracket_nonneg hN hl flow.Φ s z z' hu.1 hu.2

lemma predictionJKernelOffDiag_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} (s : ℝ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (z z' : Phase) :
    0 ≤ predictionJKernelOffDiag row N lval flow.Φ s z z' := by
  unfold predictionJKernelOffDiag
  by_cases h : z' = z
  · simp [h]
  · simp [h, predictionJKernel_nonneg s row hN hl z z']

lemma predictionJKernel_le_const {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hframe : IsVlasovFrame α T f flow.Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval) (z z' : Phase) :
    predictionJKernel row N lval flow.Φ s z z' ≤
      65 * (N : ℝ) * ((signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ))))) := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hker : predictionJKernel row N lval flow.Φ s z z' =
      (N : ℝ) * RieszChaos.predictionJAt 1 row N lval flow.Φ s z z' := by
    unfold RieszChaos.predictionJAt
    rw [predictionJKernel_eq_s9]
    field_simp [hNne]
  rw [hker]
  have hle := predictionJAt_le_predictionHAt flow hframe hrow hN (C := 1)
    (by norm_num) hlval s hs z z'
  have hle' : RieszChaos.predictionJAt 1 row N lval flow.Φ s z z' ≤
      65 * predictionHAt row N lval flow.Φ s z z' := by simpa using hle
  have hH := predictionHPair_le_Mbar row hrow hN hlpos hlh flow.Φ s z z'
  have hHAt : predictionHAt row N lval flow.Φ s z z' =
      predictionHPair row N lval flow.Φ s z z' := rfl
  calc (N : ℝ) * RieszChaos.predictionJAt 1 row N lval flow.Φ s z z'
      ≤ (N : ℝ) * (65 * predictionHAt row N lval flow.Φ s z z') :=
        mul_le_mul_of_nonneg_left hle' hNpos.le
    _ = 65 * (N : ℝ) * predictionHPair row N lval flow.Φ s z z' := by
        rw [hHAt]; ring
    _ ≤ 65 * (N : ℝ) * ((signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ))))) :=
        mul_le_mul_of_nonneg_left hH (by positivity)

lemma predictionJKernelOffDiag_le_const {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} (hframe : IsVlasovFrame α T f flow.Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval) (z z' : Phase) :
    predictionJKernelOffDiag row N lval flow.Φ s z z' ≤
      65 * (N : ℝ) * ((signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ))))) := by
  unfold predictionJKernelOffDiag
  by_cases h : z' = z
  · simp only [h, ite_true]
    have hlpos : 0 < lval := by
      rcases hlval with hl | hl <;> rw [hl]
      · exact signB_pos' row hN
      · exact signBPrime_pos' row hN
    have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hp : 0 ≤ (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
      have hpow : 0 ≤ lval ^ (-3 + (row.d : ℝ)) := Real.rpow_nonneg hlpos.le _
      have hdiv : 0 ≤ signH row N / (N : ℝ) := div_nonneg hh0 hN0
      positivity
    positivity
  · simp only [h, ite_false]
    exact predictionJKernel_le_const hframe hs row hrow hN hlval z z'

lemma measurable_predictionJKernelOffDiag_phasepair {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (row : ScalesRow) (N : ℕ)
    {lval : ℝ} (hN : 1 ≤ N) (hl : 0 < lval) :
    Measurable (fun q : Phase × Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s q.1 q.2) := by
  have hker := measurable_predictionJKernel_phasepair (flow := flow) (s := s)
    (row := row) (N := N) hN hl
  have hset : MeasurableSet {q : Phase × Phase | q.2 = q.1} :=
    measurableSet_eq_fun measurable_snd measurable_fst
  unfold predictionJKernelOffDiag
  exact Measurable.ite hset measurable_const hker

/-- Conversion of an integrable nonnegative integral bound to a `lintegral`
bound. -/
lemma lintegral_ofReal_le_of_integral_le {μ : Measure Phase} {g : Phase → ℝ}
    (hint : Integrable g μ) (hnn : ∀ x, 0 ≤ g x) {C : ℝ}
    (hC : ∫ x, g x ∂μ ≤ C) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal C := by
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  exact ENNReal.ofReal_le_ofReal hC

lemma measurable_predictionQ_sub_kernel_phasepair {α : ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    Measurable (fun q : Phase × Phase =>
      ‖rieszKernel α (position q.1 - position q.2) -
        predictionQ α χ row N lval
          (position q.1 - position q.2) (velocity q.1 - velocity q.2)‖) := by
  have hK : Measurable (fun q : Phase × Phase =>
      rieszKernel α (position q.1 - position q.2)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp continuous_position_prod.measurable
  have hQ : Measurable (fun q : Phase × Phase =>
      predictionQ α χ row N lval
        (position q.1 - position q.2) (velocity q.1 - velocity q.2)) := by
    have hcont : Continuous (fun q : Phase × Phase =>
        (position q.1 - position q.2, velocity q.1 - velocity q.2)) :=
      continuous_position_prod.prodMk continuous_velocity_prod
    exact ((continuous_predictionQ hχ row N lval).comp hcont).measurable
  exact (hK.sub hQ).norm

lemma measurable_predictionJKernel_fixed_first {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (row : ScalesRow) (N : ℕ)
    {lval : ℝ} (hN : 1 ≤ N) (hl : 0 < lval) (z : Phase) :
    Measurable (fun z' : Phase => predictionJKernel row N lval flow.Φ s z z') := by
  have hjoint := measurable_predictionJBracket_snd (flow := flow) (s := s)
    (row := row) (N := N) hN hl z
  have hint := measurable_intervalIntegral_zero
    (f := fun (u : ℝ) (z' : Phase) =>
      predictionJBracket row N lval flow.Φ s z z' u) hjoint
  have hmap : Measurable (fun z' : Phase => (signH row N, z')) :=
    measurable_const.prodMk measurable_id
  have hcomp := hint.comp hmap
  simpa only [Function.comp_def, predictionJKernel_eq_s9] using hcomp

lemma measurable_predictionJKernelOffDiag_fixed_first {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (row : ScalesRow) (N : ℕ)
    {lval : ℝ} (hN : 1 ≤ N) (hl : 0 < lval) (z : Phase) :
    Measurable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z') := by
  have hker := measurable_predictionJKernel_fixed_first flow s row N hN hl z
  have hset : MeasurableSet {z' : Phase | z' = z} :=
    measurableSet_eq_fun measurable_id measurable_const
  unfold predictionJKernelOffDiag
  exact Measurable.ite hset measurable_const hker

lemma integrable_predictionQ_sub_kernel_vlasov {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (ξ : Phase) :
    Integrable (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
        rieszKernel α (ξ.1 - z.1)‖) (vlasovMeasure f s) := by
  have hd1 : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  obtain ⟨Cd, hCd0, hCd⟩ :=
    predictionQ_sub_rieszKernel_le hα hχ row hd1 hN hl hlh
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hKint : Integrable (fun z : Phase =>
      ‖rieszKernel α (position z - position ξ)‖) (vlasovMeasure f s) :=
    (hKr s hsprof (position ξ)).1
  have hDmeas : Measurable (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
        rieszKernel α (ξ.1 - z.1)‖) := by
    have hpos : Continuous (fun z : Phase => ξ.1 - z.1) :=
      continuous_const.sub continuous_fst
    have hvel : Continuous (fun z : Phase => ξ.2 - z.2) :=
      continuous_const.sub continuous_snd
    have hpair : Continuous (fun z : Phase =>
        (ξ.1 - z.1, ξ.2 - z.2)) := hpos.prodMk hvel
    have hQ : Measurable (fun z : Phase =>
        predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)) :=
      ((continuous_predictionQ hχ row N lval).comp hpair).measurable
    have hK : Measurable (fun z : Phase =>
        rieszKernel α (ξ.1 - z.1)) :=
      (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos.measurable
    exact (hQ.sub hK).norm
  refine Integrable.mono' (hKint.const_mul Cd) hDmeas.aestronglyMeasurable ?_
  filter_upwards with z
  have hle : ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
        rieszKernel α (ξ.1 - z.1)‖ ≤
      Cd * ‖rieszKernel α (position ξ - position z)‖ := hCd (position ξ - position z) (velocity ξ - velocity z)
  rw [RieszChaos.Proofs.be_K_norm_comm α (position ξ) (position z)] at hle
  calc ‖‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
        rieszKernel α (ξ.1 - z.1)‖‖
      = ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
          rieszKernel α (ξ.1 - z.1)‖ := by rw [norm_norm]
    _ ≤ Cd * ‖rieszKernel α (position z - position ξ)‖ := hle

lemma lintegral_predictionQ_sub_kernel_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (ξ : Phase) {C : ℝ}
    (hC : ∫ z : Phase,
        ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
          rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f s) ≤ C) :
    ∫⁻ z : Phase, ENNReal.ofReal
        ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
          rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f s) ≤ ENNReal.ofReal C :=
  lintegral_ofReal_le_of_integral_le
    (integrable_predictionQ_sub_kernel_vlasov hbase hχ hrow hα hs hN hl hlh ξ)
    (fun z => norm_nonneg _) hC

lemma integrable_predictionJKernelOffDiag_vlasov {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (hframe : IsVlasovFrame α T f flow.Φ) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (z : Phase) :
    Integrable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z') (vlasovMeasure f s) := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  let Cker : ℝ := 65 * (N : ℝ) * ((signH row N / (N : ℝ)) *
      (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))))
  have hCker0 : 0 ≤ Cker := by
    have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hp : 0 ≤ lval ^ (-3 + (row.d : ℝ)) := Real.rpow_nonneg hlpos.le _
    have hdiv : 0 ≤ signH row N / (N : ℝ) := div_nonneg hh0 hN0
    have hinner : 0 ≤ (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by positivity
    positivity
  have hbound : ∀ z' : Phase,
      ‖predictionJKernelOffDiag row N lval flow.Φ s z z'‖ ≤ Cker := by
    intro z'
    rw [Real.norm_eq_abs,
      abs_of_nonneg (predictionJKernelOffDiag_nonneg s row hN hlpos z z')]
    exact predictionJKernelOffDiag_le_const hframe hs row hrow hN hlval z z'
  have hmeas : Measurable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z') :=
    measurable_predictionJKernelOffDiag_fixed_first flow s row N hN hlpos z
  exact Integrable.of_bound hmeas.aestronglyMeasurable Cker (Eventually.of_forall hbound)

lemma lintegral_kernelOffDiag_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (hframe : IsVlasovFrame α T f flow.Φ) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (z : Phase) {Kf : ℝ}
    (hbound : ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z'
          ∂(vlasovMeasure f s) ≤ Kf) :
    ∫⁻ z' : Phase, ENNReal.ofReal
        (predictionJKernelOffDiag row N lval flow.Φ s z z')
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kf := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  exact lintegral_ofReal_le_of_integral_le
    (integrable_predictionJKernelOffDiag_vlasov hframe hs row hrow hN hlval z)
    (fun z' => predictionJKernelOffDiag_nonneg s row hN hlpos z z') hbound

lemma integrable_predictionJKernelOffDiag_mul_kernel_vlasov {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (z : Phase) (ζ : Pos) :
    Integrable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure f s) := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  let Cker : ℝ := 65 * (N : ℝ) * ((signH row N / (N : ℝ)) *
      (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))))
  have hCker0 : 0 ≤ Cker := by
    have hh0 : 0 ≤ signH row N := (signH_pos' row hN).le
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hp : 0 ≤ lval ^ (-3 + (row.d : ℝ)) := Real.rpow_nonneg hlpos.le _
    have hdiv : 0 ≤ signH row N / (N : ℝ) := div_nonneg hh0 hN0
    have hinner : 0 ≤ (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by positivity
    positivity
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hKint : Integrable (fun z' : Phase =>
      ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure f s) :=
    (hKr s hsprof ζ).1
  have hmeas1 : Measurable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z') :=
    measurable_predictionJKernelOffDiag_fixed_first flow s row N hN hlpos z
  have hmeas2 : Measurable (fun z' : Phase =>
      ‖rieszKernel α (position z' - ζ)‖) := by
    have hcont : Continuous (fun z' : Phase => position z' - ζ) :=
      continuous_position_phase.sub continuous_const
    exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hcont.measurable).norm
  refine Integrable.mono' (hKint.const_mul Cker) (hmeas1.mul hmeas2).aestronglyMeasurable ?_
  filter_upwards with z'
  have hc0 : 0 ≤ predictionJKernelOffDiag row N lval flow.Φ s z z' :=
    predictionJKernelOffDiag_nonneg s row hN hlpos z z'
  have hcle : predictionJKernelOffDiag row N lval flow.Φ s z z' ≤ Cker := by
    have hle := predictionJKernelOffDiag_le_const hframe hs row hrow hN hlval z z'
    simpa [Cker] using hle
  have hk0 : 0 ≤ ‖rieszKernel α (position z' - ζ)‖ := norm_nonneg _
  have hnormf : ‖predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖‖ =
      predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hk0]
  calc ‖predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖‖
      = predictionJKernelOffDiag row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖ := hnormf
    _ ≤ Cker * ‖rieszKernel α (position z' - ζ)‖ :=
        mul_le_mul_of_nonneg_right hcle hk0

lemma lintegral_kernelOffDiag_mul_kernel_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (z : Phase) (ζ : Pos) {Kw : ℝ}
    (hbound : ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) ≤ Kw) :
    ∫⁻ z' : Phase, ENNReal.ofReal
        (predictionJKernelOffDiag row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kw := by
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  exact lintegral_ofReal_le_of_integral_le
    (integrable_predictionJKernelOffDiag_mul_kernel_vlasov hbase hframe hα hs row hrow hN hlval z ζ)
    (fun z' => mul_nonneg (predictionJKernelOffDiag_nonneg s row hN hlpos z z') (norm_nonneg _))
    hbound

end RieszChaos.ProofsB.S10
