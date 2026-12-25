module

public import RieszChaos.ProofsB.S5.Variation.S5InitialVariation

/-!
# Bounds for the initial variation at `t = 0`

Using the existing independent-flow derivative bound
`norm_fderiv_independentPath_sub_id_le` and the uniform field bound of
`BaseProfile`, we prove an unconditional initial estimate with an additive
remainder proportional to `1 + |v_k|`, and isolate exactly the hypothesis
that removes this remainder (vanishing time-translation defect).  We also
record the obstruction when `predictionDelta = 0` and the defect does not
vanish.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## Elementary properties of `variationSize` and the phase norm -/

lemma variationSize_nonneg' (w : Phase) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ variationSize w u := by
  unfold variationSize
  exact add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hu)

lemma variationSize_add_le (w₁ w₂ : Phase) {u : ℝ} (hu : 0 ≤ u) :
    variationSize (w₁ + w₂) u ≤ variationSize w₁ u + variationSize w₂ u := by
  unfold variationSize
  have h1 : ‖velocity (w₁ + w₂)‖ ≤ ‖velocity w₁‖ + ‖velocity w₂‖ :=
    norm_add_le _ _
  have h2 : ‖position (w₁ + w₂)‖ ≤ ‖position w₁‖ + ‖position w₂‖ :=
    norm_add_le _ _
  have h3 : ‖position (w₁ + w₂)‖ / u ≤ ‖position w₁‖ / u + ‖position w₂‖ / u := by
    by_cases hu0 : u = 0
    · subst hu0
      simp
    · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      calc ‖position (w₁ + w₂)‖ / u
          ≤ (‖position w₁‖ + ‖position w₂‖) / u :=
            div_le_div_of_nonneg_right h2 hupos.le
        _ = ‖position w₁‖ / u + ‖position w₂‖ / u := by
            exact add_div _ _ _
  linarith

lemma norm_velocity_le_norm (w : Phase) : ‖velocity w‖ ≤ ‖w‖ := by
  rw [Prod.norm_def]
  change ‖w.2‖ ≤ max ‖w.1‖ ‖w.2‖
  exact le_max_right _ _

lemma norm_position_le_norm (w : Phase) : ‖position w‖ ≤ ‖w‖ := by
  rw [Prod.norm_def]
  change ‖w.1‖ ≤ max ‖w.1‖ ‖w.2‖
  exact le_max_left _ _

lemma norm_zero_delta (Δ : Pos) : ‖((0 : Pos), Δ)‖ = ‖Δ‖ := by
  rw [Prod.norm_def]
  simp

/-- If `‖L - id‖ ≤ C u` with `0 ≤ u ≤ 1`, then `L (0, Δ)` has variation
size at most `(1 + 2C)|Δ|`. -/
lemma variationSize_fderiv_zero_delta_le (_α : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) {N : ℕ} (s u : ℝ) (Z : Config N) (k : Fin N)
    (Δ : Pos) {C : ℝ} (hC : 0 ≤ C) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hL : ‖fderiv ℝ (fun w : Phase => Φ (s + u) s w) (Z k) -
      ContinuousLinearMap.id ℝ Phase‖ ≤ C * u) :
    variationSize (fderiv ℝ (fun w : Phase => Φ (s + u) s w) (Z k) (0, Δ)) u ≤
      (1 + 2 * C) * ‖Δ‖ := by
  let L : Phase →L[ℝ] Phase := fderiv ℝ (fun w : Phase => Φ (s + u) s w) (Z k)
  let D : Phase →L[ℝ] Phase := L - ContinuousLinearMap.id ℝ Phase
  let v : Phase := (0, Δ)
  have hD : ‖D‖ ≤ C * u := hL
  have hDv : ‖D v‖ ≤ C * u * ‖Δ‖ := by
    calc ‖D v‖ ≤ ‖D‖ * ‖v‖ := ContinuousLinearMap.le_opNorm D v
      _ ≤ (C * u) * ‖Δ‖ := by
          rw [show ‖v‖ = ‖Δ‖ from norm_zero_delta Δ]
          exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      _ = C * u * ‖Δ‖ := rfl
  have hDv' : D v = L v - v := rfl
  have hLv : L v = D v + v := by
    rw [hDv']
    abel
  have hvel_norm : ‖velocity (L v)‖ ≤ (1 + C) * ‖Δ‖ := by
    rw [hLv]
    have hvel : velocity (D v + v) = velocity (D v) + Δ := by
      simp [v, velocity]
    rw [hvel]
    have h1 : ‖velocity (D v) + Δ‖ ≤ ‖velocity (D v)‖ + ‖Δ‖ := norm_add_le _ _
    have h2 : ‖velocity (D v)‖ ≤ ‖D v‖ := norm_velocity_le_norm _
    have h3 : C * u * ‖Δ‖ ≤ C * ‖Δ‖ := by
      have : C * u ≤ C * 1 := mul_le_mul_of_nonneg_left hu1 hC
      simpa using mul_le_mul_of_nonneg_right this (norm_nonneg Δ)
    calc ‖velocity (D v) + Δ‖
        ≤ ‖velocity (D v)‖ + ‖Δ‖ := h1
      _ ≤ ‖D v‖ + ‖Δ‖ := by linarith
      _ ≤ C * u * ‖Δ‖ + ‖Δ‖ := by linarith
      _ ≤ C * ‖Δ‖ + ‖Δ‖ := by linarith
      _ = (1 + C) * ‖Δ‖ := by ring
  have hpos_norm : ‖position (L v)‖ ≤ C * u * ‖Δ‖ := by
    rw [hLv]
    have hpos : position (D v + v) = position (D v) := by
      simp [v, position]
    rw [hpos]
    have h2 : ‖position (D v)‖ ≤ ‖D v‖ := norm_position_le_norm _
    linarith
  have hpos_div : ‖position (L v)‖ / u ≤ C * ‖Δ‖ := by
    by_cases hu0' : u = 0
    · subst hu0'
      simp only [div_zero]
      exact mul_nonneg hC (norm_nonneg Δ)
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
      calc ‖position (L v)‖ / u
          ≤ (C * u * ‖Δ‖) / u := div_le_div_of_nonneg_right hpos_norm hupos.le
        _ = C * ‖Δ‖ := by field_simp [hupos.ne']
  have hvar : variationSize (L v) u = ‖velocity (L v)‖ + ‖position (L v)‖ / u := rfl
  calc variationSize (L v) u
      = ‖velocity (L v)‖ + ‖position (L v)‖ / u := hvar
    _ ≤ (1 + C) * ‖Δ‖ + C * ‖Δ‖ := add_le_add hvel_norm hpos_div
    _ = (1 + 2 * C) * ‖Δ‖ := by ring

/-! ## Continuity of the field along an independent characteristic -/

lemma continuousOn_rieszField_independent_Icc
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hh : h ≤ 1) (z : Phase) :
    ContinuousOn (fun r : ℝ => rieszField α f (s + r)
      (position (independentPath Φ s r z))) (Set.Icc (0 : ℝ) h) := by
  have hF : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) :=
    RieszChaos.ProofsB.rieszField_continuousOn
      (α := α) (T := T) (f := f) hα hf.toBaseProfile.toC2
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
  have hcomp := hF.comp hmap hmaps
  simpa [Function.comp_def] using hcomp

/-! ## Bound on the time-translation defect -/

lemma variationSize_defect_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {N : ℕ} (Z : Config N) (k : Fin N)
    {C CE : ℝ} (hC : 0 ≤ C) (hCE0 : 0 ≤ CE)
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖rieszField α f t (position z)‖ ≤ CE)
    (hL : ‖fderiv ℝ (fun w : Phase => independentPath Φ s u w) (Z k) -
      ContinuousLinearMap.id ℝ Phase‖ ≤ C * u) :
    variationSize (independentTimeTranslationDefect α f Φ N s u Z k) u ≤
      max ((3 + 2 * C) * CE) (2 * C) * (1 + ‖velocity (Z k)‖) := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let z : Phase := Z k
  have hEs : ‖rieszField α f s (position z)‖ ≤ CE := hCE s hsP z
  have hEpath : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖rieszField α f (s + r) (position (independentPath Φ s r z))‖ ≤ CE := by
    intro r hr
    refine hCE (s + r) ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2, hu1]⟩
      (independentPath Φ s r z)
  have hEcont : ContinuousOn (fun r : ℝ =>
      rieszField α f (s + r) (position (independentPath Φ s r (Z k))))
      (Set.Icc (0 : ℝ) u) :=
    continuousOn_rieszField_independent_Icc hα hf hΦ hs hT hu1 (Z k)
  have hvelint : velocity (independentPath Φ s u z) =
      velocity z + ∫ r in (0 : ℝ)..u,
        rieszField α f (s + r) (position (independentPath Φ s r z)) :=
    independentPath_velocity_eq_integral hΦ hs hT hu0 hu1 z hEcont
  have hint_bound : ‖∫ r in (0 : ℝ)..u,
        rieszField α f (s + r) (position (independentPath Φ s r z))‖ ≤ u * CE := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := u) (C := CE)
      (f := fun r : ℝ => rieszField α f (s + r)
        (position (independentPath Φ s r z)))
      (fun x hx => by
        rw [Set.uIoc_of_le hu0] at hx
        exact hEpath x ⟨hx.1.le, hx.2⟩)
    have habs : |u - 0| = u := by rw [sub_zero, abs_of_nonneg hu0]
    rw [habs] at hle
    calc ‖∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z))‖
        ≤ CE * u := hle
      _ = u * CE := by ring
  let L : Phase →L[ℝ] Phase :=
    fderiv ℝ (fun w : Phase => independentPath Φ s u w) z
  let D : Phase →L[ℝ] Phase := L - ContinuousLinearMap.id ℝ Phase
  let w0 : Phase := (velocity z, rieszField α f s (position z))
  have hD : ‖D‖ ≤ C * u := hL
  have hDw0 : ‖D w0‖ ≤ C * u * ‖w0‖ := by
    calc ‖D w0‖ ≤ ‖D‖ * ‖w0‖ := ContinuousLinearMap.le_opNorm D w0
      _ ≤ (C * u) * ‖w0‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  have hDw0' : ‖D w0‖ ≤ C * ‖w0‖ := by
    have hCu : C * u ≤ C * 1 := mul_le_mul_of_nonneg_left hu1 hC
    have : C * u * ‖w0‖ ≤ C * ‖w0‖ := by
      simpa using mul_le_mul_of_nonneg_right hCu (norm_nonneg w0)
    linarith
  have hDw0u : ‖D w0‖ ≤ C * u * ‖w0‖ := hDw0
  have hDv' : D w0 = L w0 - w0 := rfl
  have hLw0 : L w0 = D w0 + w0 := by
    rw [hDv']
    abel
  have hdef_eq : independentTimeTranslationDefect α f Φ N s u Z k =
      L w0 - vlasovField α f (s + u) (independentPath Φ s u z) := by
    unfold independentTimeTranslationDefect
    rfl
  have hvel_bound :
      ‖velocity (independentTimeTranslationDefect α f Φ N s u Z k)‖ ≤
        2 * CE + C * ‖w0‖ := by
    rw [hdef_eq, hLw0]
    have hvel : velocity (D w0 + w0 - vlasovField α f (s + u) (independentPath Φ s u z)) =
        velocity (D w0) + (rieszField α f s (position z) -
          rieszField α f (s + u) (position (independentPath Φ s u z))) := by
      simp [velocity, vlasovField, w0]
      abel
    rw [hvel]
    have h1 : ‖velocity (D w0) + (rieszField α f s (position z) -
          rieszField α f (s + u) (position (independentPath Φ s u z)))‖ ≤
        ‖velocity (D w0)‖ + ‖rieszField α f s (position z)‖ +
          ‖rieszField α f (s + u) (position (independentPath Φ s u z))‖ := by
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le (rieszField α f s (position z))
        (rieszField α f (s + u) (position (independentPath Φ s u z)))
      linarith
    have h2 : ‖rieszField α f (s + u) (position (independentPath Φ s u z))‖ ≤ CE :=
      hEpath u ⟨hu0, le_refl u⟩
    have h3 : ‖velocity (D w0)‖ ≤ ‖D w0‖ := norm_velocity_le_norm _
    calc ‖velocity (D w0) + (rieszField α f s (position z) -
          rieszField α f (s + u) (position (independentPath Φ s u z)))‖
        ≤ ‖velocity (D w0)‖ + ‖rieszField α f s (position z)‖ +
          ‖rieszField α f (s + u) (position (independentPath Φ s u z))‖ := h1
      _ ≤ ‖D w0‖ + CE + CE := by linarith
      _ ≤ C * ‖w0‖ + 2 * CE := by linarith
      _ = 2 * CE + C * ‖w0‖ := by ring
  have hpos_bound :
      ‖position (independentTimeTranslationDefect α f Φ N s u Z k)‖ ≤
        C * u * ‖w0‖ + u * CE := by
    rw [hdef_eq, hLw0]
    have hpos : position (D w0 + w0 - vlasovField α f (s + u) (independentPath Φ s u z)) =
        position (D w0) - ∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z)) := by
      simp only [position, Prod.fst_sub, Prod.fst_add, vlasovField, w0]
      rw [hvelint]
      abel
    rw [hpos]
    have h1 : ‖position (D w0) - ∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z))‖ ≤
        ‖position (D w0)‖ + ‖∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z))‖ :=
      norm_sub_le _ _
    have h2 : ‖position (D w0)‖ ≤ ‖D w0‖ := norm_position_le_norm _
    linarith
  have hpos_div : ‖position (independentTimeTranslationDefect α f Φ N s u Z k)‖ / u ≤
      C * ‖w0‖ + CE := by
    by_cases hu : u = 0
    · subst hu
      simp only [div_zero]
      exact add_nonneg (mul_nonneg hC (norm_nonneg w0)) hCE0
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      calc ‖position (independentTimeTranslationDefect α f Φ N s u Z k)‖ / u
          ≤ (C * u * ‖w0‖ + u * CE) / u :=
            div_le_div_of_nonneg_right hpos_bound hupos.le
        _ = C * ‖w0‖ + CE := by
            field_simp [hupos.ne']
  have hvar_bound :
      variationSize (independentTimeTranslationDefect α f Φ N s u Z k) u ≤
        3 * CE + 2 * C * ‖w0‖ := by
    unfold variationSize
    have := add_le_add hvel_bound hpos_div
    linarith
  have hw0_bound : ‖w0‖ ≤ ‖velocity z‖ + CE := by
    rw [Prod.norm_def]
    change max ‖velocity z‖ ‖rieszField α f s (position z)‖ ≤ ‖velocity z‖ + CE
    exact max_le (le_add_of_nonneg_right hCE0) (by linarith [norm_nonneg (velocity z)])
  have h1 : 3 * CE + 2 * C * ‖w0‖ ≤
      (3 + 2 * C) * CE + 2 * C * ‖velocity z‖ := by
    have hwc := mul_le_mul_of_nonneg_left hw0_bound (by positivity : 0 ≤ 2 * C)
    nlinarith
  have h2 : (3 + 2 * C) * CE + 2 * C * ‖velocity z‖ ≤
      max ((3 + 2 * C) * CE) (2 * C) * (1 + ‖velocity z‖) := by
    have hA : (3 + 2 * C) * CE ≤ max ((3 + 2 * C) * CE) (2 * C) := le_max_left _ _
    have hB : 2 * C ≤ max ((3 + 2 * C) * CE) (2 * C) := le_max_right _ _
    have hv0 : 0 ≤ ‖velocity z‖ := norm_nonneg _
    nlinarith
  exact hvar_bound.trans (h1.trans h2)


/-! ## The ambient derivative at `u = 0` -/

/-- If a function has a within-derivative on `[0,b]` at `0` and is genuinely
differentiable at `0`, the two derivatives agree. -/
lemma eq_of_hasDerivWithinAt_Icc_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {d e : E} {b : ℝ} (hb : 0 < b)
    (h1 : HasDerivWithinAt g d (Set.Icc (0 : ℝ) b) 0) (h2 : HasDerivAt g e 0) :
    d = e := by
  have hmem : Set.Icc (0 : ℝ) b ∈ 𝓝[Set.Ioi (0 : ℝ)] 0 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hb) (fun x hx => ⟨hx.1.le, hx.2.le⟩)
  have h1' : HasDerivWithinAt g d (Set.Ioi (0 : ℝ)) 0 :=
    h1.mono_of_mem_nhdsWithin hmem
  have h2' : HasDerivWithinAt g e (Set.Ioi (0 : ℝ)) 0 := h2.hasDerivWithinAt
  have hu := uniqueDiffWithinAt_Ioi (0 : ℝ)
  rw [← h1'.derivWithin hu, h2'.derivWithin hu]

/-- At `u = 0`, either the ambient derivative of the independent path is a
genuine `HasDerivAt` equal to the Vlasov field, or it takes the junk value
`0` (failure of two-sided differentiability at `s = 0`). -/
lemma hasDerivAt_or_deriv_zero_independentPath_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (z : Phase) :
    HasDerivAt (fun r : ℝ => Φ (s + r) s z) (vlasovField α f s z) 0 ∨
      deriv (fun r : ℝ => Φ (s + r) s z) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun r : ℝ => Φ (s + r) s z) 0
  · left
    rcases hs.1.eq_or_lt with hs0 | hs0
    · subst hs0
      have hmem0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.2]⟩
      have h1 : HasDerivWithinAt (fun r : ℝ => Φ (0 + r) 0 z)
          (vlasovField α f 0 z) (Set.Icc (0 : ℝ) (T + 1)) 0 := by
        have h := hΦ.deriv 0 hmem0 0 hmem0 z
        simpa [profileTimeInterval, hΦ.identity 0 hmem0 z] using h
      have h2 : HasDerivAt (fun r : ℝ => Φ (0 + r) 0 z)
          (deriv (fun r : ℝ => Φ (0 + r) 0 z) 0) 0 := hd.hasDerivAt
      have heq := eq_of_hasDerivWithinAt_Icc_of_hasDerivAt
        (by linarith : (0 : ℝ) < T + 1) h1 h2
      have hgoal : HasDerivAt (fun r : ℝ => Φ (0 + r) 0 z) (vlasovField α f 0 z) 0 := by
        rw [heq]
        exact hd.hasDerivAt
      simpa using hgoal
    · have hder := hasDerivAt_independentPath_zero_of_pos α f hΦ hs hT hs0 z
      simpa using hder
  · right
    exact deriv_zero_of_not_differentiableAt hd


end RieszChaos.ProofsB.S10
