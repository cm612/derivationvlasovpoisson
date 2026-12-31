module

public import RieszChaos.ProofsB.CutM1.ZeroDeriv
public import RieszChaos.ProofsB.CutM1.CrudeVel

/-!
# Ambient derivative of the tested paths at the right endpoint `u = signH`

The closed upper endpoint of the `m3` offset interval is handled like the
lower endpoint: the path has a within-interval derivative at `u = signH`,
and the ambient `deriv` either agrees with it or takes the junk value `0`.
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

lemma m1_eq_of_hasDerivWithinAt_Icc_of_hasDerivAt_at_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {d e : E} {b : ℝ} (hb : 0 < b)
    (h1 : HasDerivWithinAt g d (Set.Icc (0 : ℝ) b) b) (h2 : HasDerivAt g e b) :
    d = e := by
  have hmem : Set.Icc (0 : ℝ) b ∈ 𝓝[Set.Iio b] b := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Ioi (0 : ℝ), Ioi_mem_nhds hb, ?_⟩
    rintro x ⟨hx1, hx2⟩
    exact ⟨hx1.le, hx2.le⟩
  have h1' : HasDerivWithinAt g d (Set.Iio b) b := h1.mono_of_mem_nhdsWithin hmem
  have h2' : HasDerivWithinAt g e (Set.Iio b) b := h2.hasDerivWithinAt
  have hu := uniqueDiffWithinAt_Iio b
  rw [← h1'.derivWithin hu, h2'.derivWithin hu]

lemma m1_deriv_bound_of_hasDerivWithinAt_at_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {d : E} {b : ℝ} (hb : 0 < b)
    (h : HasDerivWithinAt g d (Set.Icc (0 : ℝ) b) b) :
    ‖deriv g b‖ ≤ ‖d‖ := by
  by_cases hd : DifferentiableAt ℝ g b
  · have h2 : HasDerivAt g (deriv g b) b := hd.hasDerivAt
    have heq : deriv g b = d :=
      (m1_eq_of_hasDerivWithinAt_Icc_of_hasDerivAt_at_right hb h h2).symm
    rw [heq]
  · rw [deriv_zero_of_not_differentiableAt (𝕜 := ℝ) hd]
    simpa using norm_nonneg d

lemma m1_hasDerivWithinAt_testedPath_H_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (Z : Config N) :
    HasDerivWithinAt (fun r : ℝ => testedPath α χ row Φ n s N i j start 0 r Z)
      (vlasovField α f (s + signH row N) (independentPath Φ s (signH row N) (Z start)))
      (Set.Icc (0 : ℝ) (signH row N)) (signH row N) := by
  let H : ℝ := signH row N
  have hsP : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hH0 : 0 ≤ H := (signH_pos'' row hN).le
  have hH1 : H ≤ 1 := signH_le_one'' row hrow hN
  have hsH : s + H ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hH0], by linarith [hs.2, hH1]⟩
  have hder := hΦ.deriv (s + H) hsH s hsP (Z start)
  have hshift : HasDerivWithinAt (fun r : ℝ => s + r) 1
      (Set.Icc (0 : ℝ) H) H :=
    ((hasDerivAt_id H).const_add s).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun r : ℝ => s + r) (Set.Icc (0 : ℝ) H)
      (profileTimeInterval T) := by
    intro r hr
    exact ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2, hH1]⟩
  have hcomp := hder.scomp_of_eq H hshift hmaps (by simp)
  have hfun : ((fun r => Φ r s (Z start)) ∘ fun r => s + r) =
      fun r => testedPath α χ row Φ n s N i j start 0 r Z := by
    funext r
    simp [Function.comp, testedPath, independentPath]
  rw [hfun] at hcomp
  simpa [H, independentPath] using hcomp

lemma m1_hasDerivWithinAt_testedPath_H_succ
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (t : ℕ) (Z : Config N) :
    HasDerivWithinAt (fun r : ℝ => testedPath α χ row Φ n s N i j start (t + 1) r Z)
      (velocity (testedPath α χ row Φ n s N i j start (t + 1) (signH row N) Z),
        testedRhs α χ row Φ n s N i j start t Z (signH row N))
      (Set.Icc (0 : ℝ) (signH row N)) (signH row N) := by
  classical
  let H : ℝ := signH row N
  have hH0 : 0 ≤ H := (signH_pos'' row hN).le
  have hcont := continuousOn_testedRhs (α := α) (T := T) (f := f) (Φ := Φ)
    hΦ hχ hrow hN hs hT.le n i j start t Z (u := H) ⟨hH0, le_rfl⟩
  have hFTC : ∀ (g : ℝ → Pos), ContinuousOn g (Set.Icc (0 : ℝ) H) →
      HasDerivWithinAt (fun v : ℝ => ∫ r in (0 : ℝ)..v, g r) (g H)
        (Set.Icc (0 : ℝ) H) H := by
    intro g hg
    have hf : IntervalIntegrable g volume (0 : ℝ) H := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hH0]
      exact hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmeas := hg.stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
      measurableSet_Icc H
    have hcwa : ContinuousWithinAt g (Set.Icc (0 : ℝ) H) H := hg H ⟨hH0, le_rfl⟩
    haveI : Fact (H ∈ Set.Icc (0 : ℝ) H) := ⟨⟨hH0, le_rfl⟩⟩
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
  have hdeq : (velocity (Z start) +
        ∫ r in (0 : ℝ)..H, testedRhs α χ row Φ n s N i j start t Z r,
      testedRhs α χ row Φ n s N i j start t Z H) =
      (velocity (testedPath α χ row Φ n s N i j start (t + 1) H Z),
        testedRhs α χ row Φ n s N i j start t Z H) := by
    have hv : velocity (testedPath α χ row Φ n s N i j start (t + 1) H Z) =
        velocity (Z start) + ∫ r in (0 : ℝ)..H,
          testedRhs α χ row Φ n s N i j start t Z r := rfl
    rw [hv]
  rw [hdeq] at hpair
  rw [hfun]
  simpa [H] using hpair

lemma m1_norm_deriv_testedPath_H_le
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
    ‖deriv (fun r => testedPath α χ row Φ n s N i j start t r Z) (signH row N)‖ ≤
      ‖velocity (Z start)‖ + 2 * max hCE (qValBound α hα hχ row N) := by
  let H : ℝ := signH row N
  have hH0 : 0 ≤ H := (signH_pos'' row hN).le
  have hH1 : H ≤ 1 := signH_le_one'' row hrow hN
  have hsP : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hsH : s + H ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hH0], by linarith [hs.2, hH1]⟩
  have hCmax0 : 0 ≤ max hCE (qValBound α hα hχ row N) :=
    le_trans hCE0 (le_max_left _ _)
  have hvel0 : 0 ≤ ‖velocity (Z start)‖ := norm_nonneg _
  cases t with
  | zero =>
    have hder := m1_hasDerivWithinAt_testedPath_H_zero (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (Φ := Φ) hχ hrow hT hΦ hN hs n i j start Z
    have hbound := m1_deriv_bound_of_hasDerivWithinAt_at_right (signH_pos'' row hN) hder
    have hvel := m1_norm_velocity_independentPath_le (α := α) (T := T)
      (f := f) (Φ := Φ) hα hfield hT hCE0 hCEbound hΦ hs hH0 hH1 (Z start)
    have hfield' : ‖rieszField α f (s + H) (position (independentPath Φ s H (Z start)))‖ ≤ hCE :=
      hCEbound (s + H) hsH _
    have h2 : ‖vlasovField α f (s + H) (independentPath Φ s H (Z start))‖ ≤
        ‖velocity (Z start)‖ + 2 * max hCE (qValBound α hα hχ row N) := by
      rw [vlasovField, Prod.norm_def]
      refine max_le ?_ ?_
      · have hC := le_max_left hCE (qValBound α hα hχ row N)
        nlinarith
      · have hC := le_max_left hCE (qValBound α hα hχ row N)
        nlinarith
    exact hbound.trans h2
  | succ t =>
    have hder := m1_hasDerivWithinAt_testedPath_H_succ (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (Φ := Φ) hχ hrow hT hΦ hN hs n i j start t Z
    have hbound := m1_deriv_bound_of_hasDerivWithinAt_at_right (signH_pos'' row hN) hder
    have hhu : H ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hH0, le_rfl⟩
    have hvel := m1_norm_velocity_testedPath_le (α := α) (T := T) (f := f)
      (χ := χ) (row := row) hα hχ hrow hfield hT hCE hCE0 hCEbound hΦ hN hs
      n i j start (t + 1) H hhu Z
    have hrhs := norm_testedRhs_le (α := α) (χ := χ) (row := row) (Φ := Φ)
      hα hχ hrow hN i j start t Z n s H hhu
    have hQb := qValBound_nonneg α hα hχ row N
    have hvel' : ‖velocity (testedPath α χ row Φ n s N i j start (t + 1) H Z)‖ ≤
        ‖velocity (Z start)‖ + max hCE (qValBound α hα hχ row N) := by
      simpa [H] using hvel
    have hrhs' : ‖testedRhs α χ row Φ n s N i j start t Z H‖ ≤
        max hCE (qValBound α hα hχ row N) :=
      le_trans hrhs (le_max_right _ _)
    have h2 : ‖(velocity (testedPath α χ row Φ n s N i j start (t + 1) H Z),
        testedRhs α χ row Φ n s N i j start t Z H)‖ ≤
        ‖velocity (Z start)‖ + 2 * max hCE (qValBound α hα hχ row N) := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith
    exact hbound.trans h2

end RieszChaos.ProofsB.CutM1
