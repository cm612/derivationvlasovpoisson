module

public import RieszChaos.ProofsB.CutBIII.PB.CrudeVel
public import RieszChaos.ProofsB.S11.GoodComplement.Crude5
public import RieszChaos.ProofsB.S11.GoodComplement.Crude6
public import RieszChaos.ProofsB.S11.GoodComplement.Crude7

/-!
# Crude bounds on tested-path derivatives and on `testedVariation`

Adapted from `S11/GoodComplement/Crude5`, `Crude6`, `Crude7` and the rejected
`CutM4/CrudeVar`: the `BaseProfile` argument is replaced by the explicit
field continuity and bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_hasDerivAt_testedPath_succ
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (t : ℕ) (Z : Config N) {u : ℝ}
    (hu0 : 0 < u) (huH : u < signH row N) :
    HasDerivAt (fun r => testedPath α χ row Φ n s N i j start (t + 1) r Z)
      (velocity (testedPath α χ row Φ n s N i j start (t + 1) u Z),
        testedRhs α χ row Φ n s N i j start t Z u) u := by
  have hsH0 : 0 < signH row N := signH_pos'' row hN
  have hcont : ContinuousOn (testedRhs α χ row Φ n s N i j start t Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_testedRhs (α := α) (T := T) (f := f) hΦ hχ hrow hN hs hT.le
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

lemma m1_norm_deriv_testedPath_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (hT : 0 < T) (hCE : ℝ) (hCE0 : 0 ≤ hCE)
    (hCEbound : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ hCE)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (start : Fin N) (t : ℕ) (Z : Config N) {u : ℝ}
    (hu0 : 0 < u) (huH : u < signH row N) :
    ‖deriv (fun r => testedPath α χ row Φ n s N i j start t r Z) u‖ ≤
      ‖velocity (Z start)‖ +
        max (hCE)
          (qValBound α hα hχ row N) := by
  classical
  let CE : ℝ := hCE
  let Qb : ℝ := qValBound α hα hχ row N
  let Cmax : ℝ := max CE Qb
  have hCE0 : 0 ≤ CE := hCE0
  have hQb0 : 0 ≤ Qb := qValBound_nonneg α hα hχ row N
  have hCEle : CE ≤ Cmax := le_max_left _ _
  have hQble : Qb ≤ Cmax := le_max_right _ _
  have hu1 : u < 1 := lt_of_lt_of_le huH (le_of_lt (signH_lt_one_of_two_le row hrow hN2))
  have hu_le1 : u ≤ 1 := hu1.le
  cases t with
  | zero =>
    have hder0 := independentPath_hasDerivAt (α := α) (T := T) (f := f) (Φ := Φ)
      hΦ hs hT.le hu0 hu1 (Z start)
    have hder : HasDerivAt (fun r => testedPath α χ row Φ n s N i j start 0 r Z)
        (vlasovField α f (s + u) (independentPath Φ s u (Z start))) u := by
      simpa [testedPath] using hder0
    rw [hder.deriv]
    have hvel_ind := m1_norm_velocity_independentPath_le (α := α) (T := T)
      hα hfield hT hCE0 hCEbound hΦ hs hu0.le hu_le1 (Z start)
    have hvel_le : ‖velocity (independentPath Φ s u (Z start))‖ ≤ ‖velocity (Z start)‖ + Cmax := by
      calc ‖velocity (independentPath Φ s u (Z start))‖
          ≤ ‖velocity (Z start)‖ + CE := hvel_ind
        _ ≤ ‖velocity (Z start)‖ + Cmax := by gcongr
    have hmem : s + u ∈ profileTimeInterval T := by
      unfold profileTimeInterval
      exact ⟨by linarith [hs.1, hu0.le], by linarith [hs.2, hu_le1]⟩
    have hfield : ‖rieszField α f (s + u)
        (position (independentPath Φ s u (Z start)))‖ ≤ CE :=
      hCEbound (s + u) hmem _
    have hfield_le : ‖rieszField α f (s + u)
        (position (independentPath Φ s u (Z start)))‖ ≤ ‖velocity (Z start)‖ + Cmax := by
      calc _ ≤ CE := hfield
        _ ≤ Cmax := hCEle
        _ ≤ ‖velocity (Z start)‖ + Cmax := by linarith [norm_nonneg (velocity (Z start))]
    rw [vlasovField, Prod.norm_def]
    exact max_le hvel_le hfield_le
  | succ t =>
    have hder := m1_hasDerivAt_testedPath_succ (α := α) (T := T) (f := f)
      hχ hrow hT hΦ hN hs n i j start t Z hu0 huH
    rw [hder.deriv]
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu0.le, huH.le⟩
    have hvel := m1_norm_velocity_testedPath_le (α := α) (T := T) (f := f)
      hα hχ hrow hfield hT hCE hCE0 hCEbound hΦ hN hs n i j start (t + 1) u huIcc Z
    have hQ := norm_testedRhs_le (α := α) (χ := χ) (row := row) (Φ := Φ)
      hα hχ hrow hN i j start t Z n s u huIcc
    have hvel' : ‖velocity (testedPath α χ row Φ n s N i j start (t + 1) u Z)‖ ≤
        ‖velocity (Z start)‖ + Cmax := by
      simpa [Cmax, CE, Qb] using hvel
    have hQ' : ‖testedRhs α χ row Φ n s N i j start t Z u‖ ≤
        ‖velocity (Z start)‖ + Cmax := by
      calc _ ≤ Qb := hQ
        _ ≤ Cmax := hQble
        _ ≤ ‖velocity (Z start)‖ + Cmax := by linarith [norm_nonneg (velocity (Z start))]
    rw [Prod.norm_def]
    exact max_le hvel' hQ'

lemma m1_norm_phaseNewtonGenerator_testedPath_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (t : ℕ) (Z : Config N) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {Tconst : ℝ} (hT0 : 0 ≤ Tconst)
    (hcoord : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z' : Config N => testedPath α χ row Φ n s N i j start t r Z') Tconst) :
    ‖phaseNewtonGenerator α N Z
        (fun Z' => testedPath α χ row Φ n s N i j start t u Z')‖ ≤
      Tconst * ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) := by
  classical
  have hterm : ∀ k : Fin N,
      ‖fderiv ℝ (fun z : Phase =>
          testedPath α χ row Φ n s N i j start t u (Function.update Z k z)) (Z k)
        (velocity (Z k), newtonAccel α N Z k)‖ ≤
      Tconst * (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) := by
    intro k
    let fk : Phase → Phase := fun z =>
      testedPath α χ row Φ n s N i j start t u (Function.update Z k z)
    have hlip : LipschitzWith (Real.toNNReal Tconst) fk := by
      refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
      rw [Real.coe_toNNReal _ hT0, dist_eq_norm, dist_eq_norm]
      exact hcoord u hu Z k z z'
    have hfd : ‖fderiv ℝ fk (Z k)‖ ≤ Tconst := by
      have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := Z k) hlip
      simpa [Real.coe_toNNReal _ hT0] using h
    have hnormpair : ‖(velocity (Z k), newtonAccel α N Z k)‖ ≤
        ‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    calc ‖fderiv ℝ fk (Z k) (velocity (Z k), newtonAccel α N Z k)‖
        ≤ ‖fderiv ℝ fk (Z k)‖ * ‖(velocity (Z k), newtonAccel α N Z k)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Tconst * (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
          mul_le_mul hfd hnormpair (norm_nonneg _) hT0
  unfold phaseNewtonGenerator
  calc ‖∑ k : Fin N, fderiv ℝ (fun z : Phase =>
          testedPath α χ row Φ n s N i j start t u (Function.update Z k z)) (Z k)
        (velocity (Z k), newtonAccel α N Z k)‖
      ≤ ∑ k : Fin N, ‖fderiv ℝ (fun z : Phase =>
          testedPath α χ row Φ n s N i j start t u (Function.update Z k z)) (Z k)
        (velocity (Z k), newtonAccel α N Z k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin N, Tconst * (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = Tconst * ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) := by
        rw [Finset.mul_sum]

lemma m1_norm_testedVariation_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (hT : 0 < T) (hCE : ℝ) (hCE0 : 0 ≤ hCE)
    (hCEbound : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ hCE)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (start : Fin N) (Z : Config N) {u : ℝ}
    (hu0 : 0 < u) (huH : u < signH row N)
    {Tconst : ℝ} (hT0 : 0 ≤ Tconst)
    (hcoord : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z' : Config N => testedPath α χ row Φ n s N i j start n r Z') Tconst) :
    ‖testedVariation α χ row Φ n s N i j start n u Z‖ ≤
      Tconst * (∑ k : Fin N,
          (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)) +
        (‖velocity (Z start)‖ +
          max (hCE)
            (qValBound α hα hχ row N)) := by
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu0.le, huH.le⟩
  have hpN := m1_norm_phaseNewtonGenerator_testedPath_le (α := α) (T := T) (f := f)
    (χ := χ) (row := row) hrow hΦ hN hs n i j start n Z u huIcc hT0 hcoord
  have hd := m1_norm_deriv_testedPath_le (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hfield hT hCE hCE0 hCEbound hΦ hN hN2 hs n i j start n Z hu0 huH
  unfold testedVariation mathcalT
  calc ‖phaseNewtonGenerator α N Z
        (fun Z' => testedPath α χ row Φ n s N i j start n u Z') -
      deriv (fun r => testedPath α χ row Φ n s N i j start n r Z) u‖
      ≤ ‖phaseNewtonGenerator α N Z
          (fun Z' => testedPath α χ row Φ n s N i j start n u Z')‖ +
        ‖deriv (fun r => testedPath α χ row Φ n s N i j start n r Z) u‖ := norm_sub_le _ _
    _ ≤ Tconst * (∑ k : Fin N,
          (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)) +
        (‖velocity (Z start)‖ +
          max (hCE)
            (qValBound α hα hχ row N)) :=
        add_le_add hpN hd

lemma m1_testedVariationTs_eq_testedVariation_add
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j start : Fin N}
    (t : ℕ) (u : ℝ) (Z : Config N) :
    S10Corrected.testedVariationTs α T χ row Φ n s N i j start t u Z =
      testedVariation α χ row Φ n s N i j start t u Z +
        derivWithin (fun σ : ℝ => testedPath α χ row Φ n σ N i j start t u Z)
          (profileTimeInterval T) s := by
  unfold S10Corrected.testedVariationTs S10Corrected.mathcalTs testedVariation mathcalT
  abel

end RieszChaos.ProofsB.CutBIII.PB
