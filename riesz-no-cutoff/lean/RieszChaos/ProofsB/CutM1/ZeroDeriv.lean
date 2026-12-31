module

public import RieszChaos.ProofsB.CutM1.CrudeVarBounds
public import RieszChaos.ProofsB.S11.GoodComplement.Crude3Core

/-!
# Value and one-sided derivative of the tested paths at offset `u = 0`

At offset zero every tested path sits at its initial configuration point
`Z start`.  Its ambient `deriv` at zero is either the junk value `0` or
agrees with the within-interval derivative, so it is bounded by the crude
majorant.  This covers the closed endpoint `u = 0` of the `m3` fields.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_testedPath_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) :
    ∀ (t : ℕ) (Z : Config N), testedPath α χ row Φ n s N i j start t 0 Z = Z start := by
  intro t
  induction t with
  | zero =>
    intro Z
    have h := hΦ.identity s (profileTimeInterval_subset hs) (Z start)
    simpa [testedPath, independentPath] using h
  | succ t _ih =>
    intro Z
    have h : testedPath α χ row Φ n s N i j start (t + 1) 0 Z =
        integralUpdate (testedRhs α χ row Φ n s N i j start t Z) (Z start) 0 := rfl
    rw [h]
    simp [integralUpdate]
    exact Prod.ext rfl rfl

/-- A function with a right derivative on `[0,b]` at `0` whose ambient
derivative at `0` exists, agrees with it; otherwise the ambient derivative is
the junk value `0`.  Hence its norm is bounded by the right derivative. -/
lemma m1_deriv_bound_of_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {d : E} {b : ℝ} (hb : 0 < b)
    (h : HasDerivWithinAt g d (Set.Icc (0 : ℝ) b) 0) :
    ‖deriv g 0‖ ≤ ‖d‖ := by
  by_cases hd : DifferentiableAt ℝ g 0
  · have h2 : HasDerivAt g (deriv g 0) 0 := hd.hasDerivAt
    have heq : deriv g 0 = d :=
      (eq_of_hasDerivWithinAt_Icc_of_hasDerivAt (E := E) (g := g) (d := d)
        (e := deriv g 0) (b := b) hb h h2).symm
    rw [heq]
  · rw [deriv_zero_of_not_differentiableAt (𝕜 := ℝ) hd]
    simpa using norm_nonneg d

lemma m1_hasDerivWithinAt_testedPath_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (Z : Config N) :
    HasDerivWithinAt (fun r : ℝ => testedPath α χ row Φ n s N i j start 0 r Z)
      (vlasovField α f s (Z start)) (Set.Icc (0 : ℝ) (signH row N)) 0 := by
  have hsP : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hH1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hder := hΦ.deriv s hsP s hsP (Z start)
  have hder' : HasDerivWithinAt (fun r : ℝ => Φ r s (Z start))
      (vlasovField α f s (Z start)) (profileTimeInterval T) s := by
    simpa [hΦ.identity s hsP (Z start)] using hder
  have hshift : HasDerivWithinAt (fun r : ℝ => s + r) 1
      (Set.Icc (0 : ℝ) (signH row N)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add s).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun r : ℝ => s + r) (Set.Icc (0 : ℝ) (signH row N))
      (profileTimeInterval T) := by
    intro r hr
    exact ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2, hH1]⟩
  have hcomp := hder'.scomp_of_eq (0 : ℝ) hshift hmaps (by simp)
  have hfun : ((fun r => Φ r s (Z start)) ∘ fun r => s + r) =
      fun r => testedPath α χ row Φ n s N i j start 0 r Z := by
    funext r
    simp [Function.comp, testedPath, independentPath]
  rw [hfun] at hcomp
  simpa using hcomp

lemma m1_hasDerivWithinAt_testedPath_succ_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (t : ℕ) (Z : Config N) :
    HasDerivWithinAt (fun r : ℝ => testedPath α χ row Φ n s N i j start (t + 1) r Z)
      (velocity (Z start), testedRhs α χ row Φ n s N i j start t Z 0)
      (Set.Icc (0 : ℝ) (signH row N)) 0 := by
  classical
  let H : ℝ := signH row N
  have hH0 : 0 ≤ H := (signH_pos'' row hN).le
  have hcont := continuousOn_testedRhs (α := α) (T := T) (f := f) (Φ := Φ)
    hΦ hχ hrow hN hs hT.le n i j start t Z (u := H) ⟨hH0, le_rfl⟩
  haveI : Fact ((0 : ℝ) ∈ Set.Icc (0 : ℝ) H) := ⟨⟨le_rfl, hH0⟩⟩
  have hFTC : ∀ (g : ℝ → Pos), ContinuousOn g (Set.Icc (0 : ℝ) H) →
      HasDerivWithinAt (fun v : ℝ => ∫ r in (0 : ℝ)..v, g r) (g 0)
        (Set.Icc (0 : ℝ) H) 0 := by
    intro g hg
    have hf : IntervalIntegrable g volume (0 : ℝ) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le_rfl]
      simp
    have hmeas := hg.stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
      measurableSet_Icc (0 : ℝ)
    have hcwa : ContinuousWithinAt g (Set.Icc (0 : ℝ) H) 0 := hg 0 ⟨le_rfl, hH0⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hf hmeas hcwa
  have hGcont : ContinuousOn
      (fun q : ℝ => velocity (Z start) +
        ∫ r in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z r)
      (Set.Icc (0 : ℝ) H) := by
    have hint : IntegrableOn (testedRhs α χ row Φ n s N i j start t Z)
        (Set.uIcc (0 : ℝ) H) volume := by
      rw [Set.uIcc_of_le hH0]
      exact hcont.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    rw [Set.uIcc_of_le hH0] at hprim
    exact continuousOn_const.add hprim
  have hV := hFTC (testedRhs α χ row Φ n s N i j start t Z) hcont
  have hP := hFTC (fun q : ℝ => velocity (Z start) +
    ∫ r in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z r) hGcont
  have hpair := (hP.const_add (position (Z start))).prodMk (hV.const_add (velocity (Z start)))
  have hfun : (fun v : ℝ => integralUpdate (testedRhs α χ row Φ n s N i j start t Z)
      (Z start) v) =
      fun v : ℝ => (position (Z start) +
          ∫ r in (0 : ℝ)..v, (velocity (Z start) +
            ∫ q in (0 : ℝ)..r, testedRhs α χ row Φ n s N i j start t Z q),
        velocity (Z start) + ∫ r in (0 : ℝ)..v,
          testedRhs α χ row Φ n s N i j start t Z r) := by
    funext v
    simp [integralUpdate]
  rw [show (fun r : ℝ => testedPath α χ row Φ n s N i j start (t + 1) r Z) =
      fun v : ℝ => integralUpdate (testedRhs α χ row Φ n s N i j start t Z) (Z start) v
      from rfl]
  rw [hfun]
  simpa [integralUpdate, position, velocity, H] using hpair

lemma m1_norm_deriv_testedPath_zero_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (hT : 0 < T) (hCE : ℝ) (hCE0 : 0 ≤ hCE)
    (hCEbound : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ hCE)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (start : Fin N) (t : ℕ) (Z : Config N) :
    ‖deriv (fun r => testedPath α χ row Φ n s N i j start t r Z) 0‖ ≤
      ‖velocity (Z start)‖ + max hCE (qValBound α hα hχ row N) := by
  cases t with
  | zero =>
    have hder := m1_hasDerivWithinAt_testedPath_zero (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (Φ := Φ) hχ hrow hT hΦ hN hs n i j start Z
    have hbound := m1_deriv_bound_of_hasDerivWithinAt (signH_pos'' row hN) hder
    have hsP : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
    have h1 : ‖rieszField α f s (position (Z start))‖ ≤ hCE :=
      hCEbound s hsP (position (Z start))
    have hvel := norm_nonneg (velocity (Z start))
    have h2 : ‖vlasovField α f s (Z start)‖ ≤
        ‖velocity (Z start)‖ + max hCE (qValBound α hα hχ row N) := by
      rw [vlasovField, Prod.norm_def]
      calc max ‖velocity (Z start)‖ ‖rieszField α f s (position (Z start))‖
          ≤ ‖velocity (Z start)‖ + hCE :=
            max_le (le_add_of_nonneg_right hCE0) (by linarith)
        _ ≤ ‖velocity (Z start)‖ + max hCE (qValBound α hα hχ row N) := by
            linarith [le_max_left hCE (qValBound α hα hχ row N)]
    exact hbound.trans h2
  | succ t =>
    have hder := m1_hasDerivWithinAt_testedPath_succ_zero (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (Φ := Φ) hχ hrow hT hΦ hN hs n i j start t Z
    have hbound := m1_deriv_bound_of_hasDerivWithinAt (signH_pos'' row hN) hder
    have hq : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (signH row N) :=
      ⟨le_rfl, (signH_pos'' row hN).le⟩
    have hrhs := norm_testedRhs_le (α := α) (χ := χ) (row := row) (Φ := Φ)
      hα hχ hrow hN i j start t Z n s 0 hq
    have hfloor := qValBound_nonneg α hα hχ row N
    have hvel := norm_nonneg (velocity (Z start))
    have h2 : ‖(velocity (Z start), testedRhs α χ row Φ n s N i j start t Z 0)‖ ≤
        ‖velocity (Z start)‖ + max hCE (qValBound α hα hχ row N) := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · exact le_add_of_nonneg_right (le_trans hCE0 (le_max_left _ _))
      · calc ‖testedRhs α χ row Φ n s N i j start t Z 0‖
            ≤ qValBound α hα hχ row N := hrhs
          _ ≤ max hCE (qValBound α hα hχ row N) := le_max_right _ _
          _ ≤ ‖velocity (Z start)‖ + max hCE (qValBound α hα hχ row N) :=
              le_add_of_nonneg_left hvel
    exact hbound.trans h2

lemma m1_one_le_crudeH {α : ℝ} {N : ℕ} (Z : Config N) : 1 ≤ crudeH α Z := by
  unfold crudeH
  have hnn : 0 ≤ ∑ k : Fin N, (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
    Finset.sum_nonneg fun k _ => by positivity
  linarith

lemma m1_norm_testedVariation_zero_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (hT : 0 < T) (hCE : ℝ) (hCE0 : 0 ≤ hCE)
    (hCEbound : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ hCE)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (start : Fin N) (Z : Config N) :
    ‖testedVariation α χ row Φ n s N i j start n 0 Z‖ ≤
      2 * crudeH α Z + max hCE (qValBound α hα hχ row N) * crudeH α Z := by
  have hH1 : 1 ≤ crudeH α Z := m1_one_le_crudeH Z
  have hH0 : 0 ≤ crudeH α Z := le_trans zero_le_one hH1
  have hCmax0 : 0 ≤ max hCE (qValBound α hα hχ row N) :=
    le_trans hCE0 (le_max_left _ _)
  have hF0 : (fun Z' : Config N => testedPath α χ row Φ n s N i j start n 0 Z') =
      fun Z' => Z' start := by
    funext Z'
    exact m1_testedPath_zero hΦ hs n i j start n Z'
  have hgen : phaseNewtonGenerator α N Z
      (fun Z' => testedPath α χ row Φ n s N i j start n 0 Z') =
      (velocity (Z start), newtonAccel α N Z start) := by
    rw [hF0]
    have h := phaseNewtonGenerator_single α Z (fun z : Phase => z) start
    simpa using h
  have hgen_le : ‖phaseNewtonGenerator α N Z
      (fun Z' => testedPath α χ row Φ n s N i j start n 0 Z')‖ ≤ crudeH α Z := by
    rw [hgen, Prod.norm_def]
    have hsingle := Finset.single_le_sum
      (f := fun k : Fin N => ‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖)
      (fun k _ => by positivity) (Finset.mem_univ start)
    have hsum := sum_variation_le_crudeH α Z
    calc max ‖velocity (Z start)‖ ‖newtonAccel α N Z start‖
        ≤ ‖velocity (Z start)‖ + ‖newtonAccel α N Z start‖ :=
          max_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_left (norm_nonneg _))
      _ ≤ crudeH α Z := le_trans hsingle hsum
  have hder := m1_norm_deriv_testedPath_zero_le (α := α) (T := T) (f := f)
    (χ := χ) (row := row) hα hχ hrow hfield hT hCE hCE0 hCEbound hΦ hN hs
    n i j start n Z
  have hvel_le : ‖velocity (Z start)‖ ≤ crudeH α Z := by
    have hsingle := Finset.single_le_sum (f := fun k : Fin N => ‖velocity (Z k)‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ start)
    exact le_trans hsingle (sum_velocity_le_crudeH α Z)
  have hder_le : ‖deriv (fun r => testedPath α χ row Φ n s N i j start n r Z) 0‖ ≤
      crudeH α Z + max hCE (qValBound α hα hχ row N) * crudeH α Z := by
    have h2 : max hCE (qValBound α hα hχ row N) ≤
        max hCE (qValBound α hα hχ row N) * crudeH α Z :=
      le_mul_of_one_le_right hCmax0 hH1
    linarith
  unfold testedVariation mathcalT
  calc ‖phaseNewtonGenerator α N Z
        (fun Z' => testedPath α χ row Φ n s N i j start n 0 Z') -
      deriv (fun r => testedPath α χ row Φ n s N i j start n r Z) 0‖
      ≤ ‖phaseNewtonGenerator α N Z
          (fun Z' => testedPath α χ row Φ n s N i j start n 0 Z')‖ +
        ‖deriv (fun r => testedPath α χ row Φ n s N i j start n r Z) 0‖ :=
          norm_sub_le _ _
    _ ≤ crudeH α Z + (crudeH α Z +
          max hCE (qValBound α hα hχ row N) * crudeH α Z) :=
        add_le_add hgen_le hder_le
    _ = 2 * crudeH α Z + max hCE (qValBound α hα hχ row N) * crudeH α Z := by ring

end RieszChaos.ProofsB.CutM1
