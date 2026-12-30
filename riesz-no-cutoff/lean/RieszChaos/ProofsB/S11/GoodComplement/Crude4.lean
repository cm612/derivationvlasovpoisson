module

public import RieszChaos.ProofsB.S11.GoodComplement.Crude3
public import RieszChaos.ProofsB.S11.GoodComplement.QVal
public import RieszChaos.ProofsB.S5.S5Independent
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom03

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma continuousOn_rieszField_independent_Icc_base
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hh : h ≤ 1) (z : Phase) :
    ContinuousOn (fun r : ℝ => rieszField α f (s + r)
      (position (independentPath Φ s r z))) (Set.Icc (0 : ℝ) h) := by
  have hF : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) :=
    RieszChaos.ProofsB.rieszField_continuousOn
      (α := α) (T := T) (f := f) hα hbase.toC2
  have hpath : ContinuousOn (fun r : ℝ => independentPath Φ s r z)
      (Set.Icc (0 : ℝ) h) :=
    continuousOn_independentPath hΦ hs hT hh z
  have hpos : ContinuousOn (fun r : ℝ => position (independentPath Φ s r z))
      (Set.Icc (0 : ℝ) h) :=
    ((continuous_fst : Continuous fun q : Phase => q.1).comp_continuousOn hpath)
  have hmap : ContinuousOn (fun r : ℝ => (s + r, position (independentPath Φ s r z)))
      (Set.Icc (0 : ℝ) h) :=
    ((continuous_const.add continuous_id).continuousOn).prodMk hpos
  have hmaps : Set.MapsTo (fun r : ℝ => (s + r, position (independentPath Φ s r z)))
      (Set.Icc (0 : ℝ) h) (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
    intro r hr
    refine ⟨?_, Set.mem_univ _⟩
    unfold profileTimeInterval
    exact ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2, hh]⟩
  simpa [Function.comp_def] using hF.comp hmap hmaps

lemma norm_velocity_independentPath_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (z : Phase) :
    ‖velocity (independentPath Φ s u z)‖ ≤
      ‖velocity z‖ + profileFieldBound hbase := by
  have hEcont := continuousOn_rieszField_independent_Icc_base (α := α) (T := T)
    hα hbase hΦ hs hbase.hT.le hu1 z
  have hvel := independentPath_velocity_eq_integral hΦ hs hbase.hT.le hu0 hu1 z hEcont
  rw [hvel]
  have hCE := profileFieldBound_nonneg hbase
  have hint : ‖∫ r in (0 : ℝ)..u,
        rieszField α f (s + r) (position (independentPath Φ s r z))‖ ≤
      profileFieldBound hbase * |u - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := u) (C := profileFieldBound hbase) ?_
    intro r hr
    have hr' : r ∈ Set.Ioc (0 : ℝ) u := by simpa [Set.uIoc_of_le hu0] using hr
    have hmem : s + r ∈ profileTimeInterval T := by
      unfold profileTimeInterval
      exact ⟨by linarith [hs.1, hr'.1.le], by linarith [hs.2, hr'.2, hu1]⟩
    exact norm_rieszField_le_profileFieldBound hbase hmem _
  have hint' : ‖∫ r in (0 : ℝ)..u,
        rieszField α f (s + r) (position (independentPath Φ s r z))‖ ≤
      profileFieldBound hbase := by
    have h := hint
    rw [sub_zero, abs_of_nonneg hu0] at h
    calc _ ≤ profileFieldBound hbase * u := h
      _ ≤ profileFieldBound hbase * 1 := by gcongr
      _ = profileFieldBound hbase := by ring
  calc ‖velocity z + ∫ r in (0 : ℝ)..u,
        rieszField α f (s + r) (position (independentPath Φ s r z))‖
      ≤ ‖velocity z‖ + ‖∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z))‖ := norm_add_le _ _
    _ ≤ ‖velocity z‖ + profileFieldBound hbase := add_le_add le_rfl hint'

lemma norm_velocity_testedPath_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N) :
    ∀ (start : Fin N) (t : ℕ), ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ Z : Config N,
      ‖velocity (testedPath α χ row Φ n s N i j start t r Z)‖ ≤
        ‖velocity (Z start)‖ +
          max (profileFieldBound hbase)
            (qValBound α hα hχ row N) := by
  classical
  let CE : ℝ := profileFieldBound hbase
  let Qb : ℝ := qValBound α hα hχ row N
  let Cmax : ℝ := max CE Qb
  have hCmax0 : 0 ≤ Cmax := le_trans (profileFieldBound_nonneg hbase) (le_max_left _ _)
  have hCEle : CE ≤ Cmax := le_max_left _ _
  have hQble : Qb ≤ Cmax := le_max_right _ _
  have hQb0 : 0 ≤ Qb := qValBound_nonneg α hα hχ row N
  intro start t
  induction t with
  | zero =>
    intro r hr Z
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := le_trans hr.2 (signH_le_one'' row hrow hN)
    have h := norm_velocity_independentPath_le (α := α) (T := T) hα hbase hΦ hs hr0 hr1 (Z start)
    simpa [testedPath, CE, Cmax] using h.trans (by gcongr)
  | succ t ih =>
    intro r hr Z
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := le_trans hr.2 (signH_le_one'' row hrow hN)
    have hvel : velocity (testedPath α χ row Φ n s N i j start (t + 1) r Z) =
        velocity (Z start) +
          ∫ q in (0 : ℝ)..r, testedRhs α χ row Φ n s N i j start t Z q := by
      simp [testedPath, testedRhs, integralUpdate, velocity]
    rw [hvel]
    have hQbound : ∀ q ∈ Set.Icc (0 : ℝ) r,
        ‖testedRhs α χ row Φ n s N i j start t Z q‖ ≤ Qb := by
      intro q hq
      have hqH : q ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hq.1, le_trans hq.2 hr.2⟩
      have hQbne := qValBound_nonneg α hα hχ row N
      unfold testedRhs
      have hterm : ∀ k ∈ predictionIndexSet i j,
          ‖((N : ℝ)⁻¹) • predictionQ α χ row N (signB row N)
              (position (testedPath α χ row Φ n s N i j start t q Z -
                backgroundPath α χ row Φ n s N i j n k q Z))
              (velocity (testedPath α χ row Φ n s N i j start t q Z -
                backgroundPath α χ row Φ n s N i j n k q Z))‖ ≤ (N : ℝ)⁻¹ * Qb := by
        intro k hk
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        exact mul_le_mul_of_nonneg_left
          (norm_predictionQ_le_qValBound α hα hχ hrow hN _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg N))
      have hsum : ‖∑ k ∈ predictionIndexSet i j, ((N : ℝ)⁻¹) •
            predictionQ α χ row N (signB row N)
              (position (testedPath α χ row Φ n s N i j start t q Z -
                backgroundPath α χ row Φ n s N i j n k q Z))
              (velocity (testedPath α χ row Φ n s N i j start t q Z -
                backgroundPath α χ row Φ n s N i j n k q Z))‖ ≤
          (N : ℝ) * ((N : ℝ)⁻¹ * Qb) := by
        calc _ ≤ ∑ k ∈ predictionIndexSet i j, (N : ℝ)⁻¹ * Qb :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
          _ = ((predictionIndexSet i j).card : ℝ) * ((N : ℝ)⁻¹ * Qb) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * Qb) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (by simpa using Finset.card_le_univ (predictionIndexSet i j))
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
      have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
      rw [Finset.smul_sum]
      calc ‖∑ k ∈ predictionIndexSet i j, ((N : ℝ)⁻¹) •
            predictionQ α χ row N (signB row N)
              (position (testedPath α χ row Φ n s N i j start t q Z -
                backgroundPath α χ row Φ n s N i j n k q Z))
              (velocity (testedPath α χ row Φ n s N i j start t q Z -
                backgroundPath α χ row Φ n s N i j n k q Z))‖
          ≤ (N : ℝ) * ((N : ℝ)⁻¹ * Qb) := hsum
        _ = Qb := by field_simp [hNpos.ne']
    have hint : ‖∫ q in (0 : ℝ)..r,
          testedRhs α χ row Φ n s N i j start t Z q‖ ≤ Qb * r := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := r) (C := Qb) (f := fun q =>
          testedRhs α χ row Φ n s N i j start t Z q)
        (fun q hq => by
          have hq' : q ∈ Set.Ioc (0 : ℝ) r := by simpa [Set.uIoc_of_le hr0] using hq
          exact hQbound q ⟨hq'.1.le, hq'.2⟩)
      rw [sub_zero, abs_of_nonneg hr0] at h
      exact h
    have hint' : ‖∫ q in (0 : ℝ)..r,
          testedRhs α χ row Φ n s N i j start t Z q‖ ≤ Qb := by
      calc _ ≤ Qb * r := hint
        _ ≤ Qb * 1 := mul_le_mul_of_nonneg_left hr1 hQb0
        _ = Qb := by ring
    calc ‖velocity (Z start) + ∫ q in (0 : ℝ)..r,
          testedRhs α χ row Φ n s N i j start t Z q‖
        ≤ ‖velocity (Z start)‖ + ‖∫ q in (0 : ℝ)..r,
            testedRhs α χ row Φ n s N i j start t Z q‖ := norm_add_le _ _
      _ ≤ ‖velocity (Z start)‖ + Cmax := by
          gcongr
          exact le_trans hint' hQble

end RieszChaos.ProofsB.S11
