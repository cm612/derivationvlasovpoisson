module

public import RieszChaos.ProofsB.S11.GoodComplement.Crude4

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma hasDerivAt_integralUpdate
    {rhs : ℝ → Pos} {z0 : Phase} {u : ℝ}
    (hint : IntervalIntegrable rhs volume (0 : ℝ) u)
    (hintG : IntervalIntegrable
      (fun q => velocity z0 + ∫ r in (0 : ℝ)..q, rhs r) volume (0 : ℝ) u)
    (hrhs_cont : ContinuousAt rhs u)
    (hG_cont : ContinuousAt
      (fun q => velocity z0 + ∫ r in (0 : ℝ)..q, rhs r) u)
    (hmeas_rhs : StronglyMeasurableAtFilter rhs (𝓝 u) volume)
    (hmeas_G : StronglyMeasurableAtFilter
      (fun q => velocity z0 + ∫ r in (0 : ℝ)..q, rhs r) (𝓝 u) volume) :
    HasDerivAt (fun v => integralUpdate rhs z0 v)
      (velocity (integralUpdate rhs z0 u), rhs u) u := by
  have hvel : HasDerivAt (fun v => velocity z0 + ∫ r in (0 : ℝ)..v, rhs r) (rhs u) u :=
    (intervalIntegral.integral_hasDerivAt_right hint hmeas_rhs hrhs_cont).const_add (velocity z0)
  have hpos : HasDerivAt (fun v => position z0 + ∫ r in (0 : ℝ)..v,
        (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q))
      (velocity z0 + ∫ r in (0 : ℝ)..u, rhs r) u :=
    (intervalIntegral.integral_hasDerivAt_right hintG hmeas_G hG_cont).const_add (position z0)
  have hpair := hpos.prodMk hvel
  simpa [integralUpdate, position, velocity] using hpair

lemma hasDerivAt_testedPath_succ
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (t : ℕ) (Z : Config N) {u : ℝ}
    (hu0 : 0 < u) (huH : u < signH row N) :
    HasDerivAt (fun r => testedPath α χ row Φ n s N i j start (t + 1) r Z)
      (velocity (testedPath α χ row Φ n s N i j start (t + 1) u Z),
        testedRhs α χ row Φ n s N i j start t Z u) u := by
  have hsH0 : 0 < signH row N := signH_pos'' row hN
  have hcont : ContinuousOn (testedRhs α χ row Φ n s N i j start t Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_testedRhs (α := α) (T := T) (f := f) hΦ hχ hrow hN hs hbase.hT.le
      n i j start t Z ⟨hsH0.le, le_rfl⟩
  have hrhs_cont : ContinuousAt (testedRhs α χ row Φ n s N i j start t Z) u :=
    hcont.continuousAt (Icc_mem_nhds hu0 huH)
  have hint : IntervalIntegrable (testedRhs α χ row Φ n s N i j start t Z)
      volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu0.le]
    have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) (signH row N) :=
      Set.Icc_subset_Icc_right huH.le
    exact (hcont.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hGcontOn : ContinuousOn
      (fun q : ℝ => velocity (Z start) +
        ∫ r in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z r)
      (Set.Icc (0 : ℝ) (signH row N)) := by
    have hInt : IntegrableOn (testedRhs α χ row Φ n s N i j start t Z)
        (Set.uIcc (0 : ℝ) (signH row N)) volume := by
      rw [Set.uIcc_of_le hsH0.le]
      exact hcont.integrableOn_Icc
    have hprim : ContinuousOn
        (fun q : ℝ => ∫ r in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z r)
        (Set.Icc (0 : ℝ) (signH row N)) := by
      have h := intervalIntegral.continuousOn_primitive_interval hInt
      rwa [Set.uIcc_of_le hsH0.le] at h
    exact continuousOn_const.add hprim
  have hG_cont : ContinuousAt
      (fun q : ℝ => velocity (Z start) +
        ∫ r in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z r) u :=
    hGcontOn.continuousAt (Icc_mem_nhds hu0 huH)
  have hintG : IntervalIntegrable
      (fun q => velocity (Z start) +
        ∫ r in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z r) volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu0.le]
    have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) (signH row N) :=
      Set.Icc_subset_Icc_right huH.le
    exact (hGcontOn.mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmeas_rhs : StronglyMeasurableAtFilter
      (testedRhs α χ row Φ n s N i j start t Z) (𝓝 u) volume :=
    (hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u ⟨hu0, huH⟩
  have hGcontIoo : ContinuousOn
      (fun q : ℝ => velocity (Z start) +
        ∫ r in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z r)
      (Set.Ioo (0 : ℝ) (signH row N)) :=
    hGcontOn.mono Set.Ioo_subset_Icc_self
  have hmeas_G : StronglyMeasurableAtFilter
      (fun q : ℝ => velocity (Z start) +
        ∫ r in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z r)
      (𝓝 u) volume :=
    hGcontIoo.stronglyMeasurableAtFilter isOpen_Ioo u ⟨hu0, huH⟩
  have hder := hasDerivAt_integralUpdate (rhs := testedRhs α χ row Φ n s N i j start t Z)
    (z0 := Z start) hint hintG hrhs_cont hG_cont hmeas_rhs hmeas_G
  have hder' : HasDerivAt (fun v => integralUpdate
      (testedRhs α χ row Φ n s N i j start t Z) (Z start) v)
      (velocity (integralUpdate (testedRhs α χ row Φ n s N i j start t Z) (Z start) u),
        testedRhs α χ row Φ n s N i j start t Z u) u := hder
  change HasDerivAt (fun v => integralUpdate
      (testedRhs α χ row Φ n s N i j start t Z) (Z start) v)
      (velocity (integralUpdate (testedRhs α χ row Φ n s N i j start t Z) (Z start) u),
        testedRhs α χ row Φ n s N i j start t Z u) u
  exact hder'

lemma norm_testedRhs_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hN : 1 ≤ N) (i j start : Fin N) (t : ℕ) (Z : Config N)
    (n : ℕ) (s : ℝ) (q : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) (signH row N)) :
    ‖testedRhs α χ row Φ n s N i j start t Z q‖ ≤
      qValBound α hα hχ row N := by
  classical
  let Qb : ℝ := qValBound α hα hχ row N
  have hQb0 : 0 ≤ Qb := qValBound_nonneg α hα hχ row N
  have hterm : ∀ k ∈ predictionIndexSet i j,
      ‖predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n s N i j start t q Z -
            backgroundPath α χ row Φ n s N i j n k q Z))
          (velocity (testedPath α χ row Φ n s N i j start t q Z -
            backgroundPath α χ row Φ n s N i j n k q Z))‖ ≤ Qb := by
    intro k hk
    exact norm_predictionQ_le_qValBound α hα hχ hrow hN _ _
  have hsum : ‖∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n s N i j start t q Z -
            backgroundPath α χ row Φ n s N i j n k q Z))
          (velocity (testedPath α χ row Φ n s N i j start t q Z -
            backgroundPath α χ row Φ n s N i j n k q Z))‖ ≤ (N : ℝ) * Qb := by
    calc _ ≤ ∑ k ∈ predictionIndexSet i j, Qb :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = ((predictionIndexSet i j).card : ℝ) * Qb := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Qb := by
          refine mul_le_mul_of_nonneg_right ?_ hQb0
          exact_mod_cast (by simpa using Finset.card_le_univ (predictionIndexSet i j))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
  unfold testedRhs
  rw [Finset.smul_sum]
  have hnorm_sum : ‖∑ k ∈ predictionIndexSet i j, ((N : ℝ)⁻¹) •
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n s N i j start t q Z -
            backgroundPath α χ row Φ n s N i j n k q Z))
          (velocity (testedPath α χ row Φ n s N i j start t q Z -
            backgroundPath α χ row Φ n s N i j n k q Z))‖ ≤
      (N : ℝ) * ((N : ℝ)⁻¹ * Qb) := by
    calc _ ≤ ∑ k ∈ predictionIndexSet i j, (N : ℝ)⁻¹ * Qb := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv0]
          exact mul_le_mul_of_nonneg_left (hterm k hk) hNinv0
      _ = ((predictionIndexSet i j).card : ℝ) * ((N : ℝ)⁻¹ * Qb) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * Qb) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by simpa using Finset.card_le_univ (predictionIndexSet i j))
  calc ‖∑ k ∈ predictionIndexSet i j, ((N : ℝ)⁻¹) • _‖
      ≤ (N : ℝ) * ((N : ℝ)⁻¹ * Qb) := hnorm_sum
    _ = Qb := by field_simp [hNpos.ne']

end RieszChaos.ProofsB.S11
