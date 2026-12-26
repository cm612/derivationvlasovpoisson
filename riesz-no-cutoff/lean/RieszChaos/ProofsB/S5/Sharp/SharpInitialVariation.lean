module

public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationBound
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationResults
public import RieszChaos.ProofsB.S5.Sharp.SharpFreeReference

/-!
# Sharpened initial variation estimate

Using the sharpened free-flow derivative comparison
`norm_fderiv_independentPath_sub_freeFlow_le_sharp`, the time-translation
defect at offset `u` is bounded by `C (CE + u |v_k|)` rather than
`C (1 + |v_k|)`.  Consequently the additive initial-variation estimate
improves to `C1 |Delta| + C2 (1 + u |v_k|)`, and in particular the
velocity coefficient carries a factor `u <= signH row N`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma variationSize_defect_le_sharp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {N : ℕ} (Z : Config N) (k : Fin N)
    {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖rieszField α f t (position z)‖ ≤ CE) :
    let K : ℝ := vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile
    variationSize (independentTimeTranslationDefect α f Φ N s u Z k) u ≤
      (2 * (K * Real.exp (1 + K)) + 4) * CE +
        2 * (K * Real.exp (1 + K)) * u * ‖velocity (Z k)‖ := by
  intro K
  have hK1 : 1 ≤ K :=
    vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hf.toBaseProfile
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  let C0 : ℝ := K * Real.exp (1 + K)
  have hC0 : 0 ≤ C0 := mul_nonneg hKpos.le (Real.exp_pos _).le
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let z : Phase := Z k
  let E0 : Pos := rieszField α f s (position z)
  have hE0 : ‖E0‖ ≤ CE := hCE s hsP z
  let w0 : Phase := (velocity z, E0)
  let free0 : Phase := (position w0 + u • velocity w0, velocity w0)
  let L : Phase →L[ℝ] Phase :=
    fderiv ℝ (fun w : Phase => independentPath Φ s u w) z
  have hsharp :=
    RieszChaos.S5Perturb.norm_fderiv_independentPath_sub_freeFlow_le_sharp
      (α := α) (T := T) (f := f) (Φ := Φ) hf.toBaseProfile hΦ hs hT
      ⟨hu0, hu1⟩ z w0
  have hsharp_pos :
      ‖position (L w0 - free0)‖ ≤
        C0 * (u ^ 2 * ‖velocity (Z k)‖ + u ^ 3 * CE) := by
    have h := hsharp.1
    have h' : ‖position ((fderiv ℝ (fun w : Phase => independentPath Φ s u w) z) w0 -
        (position w0 + u • velocity w0, velocity w0))‖ ≤
        C0 * (u ^ 2 * ‖position w0‖ + u ^ 3 * ‖velocity w0‖) := by
      simpa [C0, K] using h
    have hpos : position w0 = velocity (Z k) := rfl
    have hvel : ‖velocity w0‖ = ‖E0‖ := rfl
    have hE0' : ‖velocity w0‖ ≤ CE := by rw [hvel]; exact hE0
    have hpow : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have hstep : u ^ 3 * ‖velocity w0‖ ≤ u ^ 3 * CE :=
      mul_le_mul_of_nonneg_left hE0' hpow
    have hsum : u ^ 2 * ‖position w0‖ + u ^ 3 * ‖velocity w0‖ ≤
        u ^ 2 * ‖velocity (Z k)‖ + u ^ 3 * CE := by
      rw [hpos]
      linarith
    exact h'.trans (mul_le_mul_of_nonneg_left hsum hC0)
  have hsharp_vel :
      ‖velocity (L w0 - free0)‖ ≤
        C0 * (u * ‖velocity (Z k)‖ + u ^ 2 * CE) := by
    have h := hsharp.2
    have h' : ‖velocity ((fderiv ℝ (fun w : Phase => independentPath Φ s u w) z) w0 -
        (position w0 + u • velocity w0, velocity w0))‖ ≤
        C0 * (u * ‖position w0‖ + u ^ 2 * ‖velocity w0‖) := by
      simpa [C0, K] using h
    have hpos : position w0 = velocity (Z k) := rfl
    have hE0' : ‖velocity w0‖ ≤ CE := hE0
    have hstep : u ^ 2 * ‖velocity w0‖ ≤ u ^ 2 * CE :=
      mul_le_mul_of_nonneg_left hE0' (pow_nonneg hu0 2)
    have hsum : u * ‖position w0‖ + u ^ 2 * ‖velocity w0‖ ≤
        u * ‖velocity (Z k)‖ + u ^ 2 * CE := by
      rw [hpos]
      linarith
    exact h'.trans (mul_le_mul_of_nonneg_left hsum hC0)
  have hfirst : variationSize (L w0 - free0) u ≤
      2 * C0 * u * ‖velocity (Z k)‖ + 2 * C0 * u ^ 2 * CE := by
    by_cases hu : u = 0
    · subst hu
      have hvel0 : ‖velocity (L w0 - free0)‖ ≤ 0 := by
        have := hsharp_vel
        simpa using this
      have hvzero : velocity (L w0 - free0) = 0 := norm_eq_zero.mp (le_antisymm hvel0 (norm_nonneg _))
      simp [variationSize, hvzero]
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      have hposdiv : ‖position (L w0 - free0)‖ / u ≤
          C0 * (u * ‖velocity (Z k)‖ + u ^ 2 * CE) := by
        calc ‖position (L w0 - free0)‖ / u
            ≤ (C0 * (u ^ 2 * ‖velocity (Z k)‖ + u ^ 3 * CE)) / u :=
              div_le_div_of_nonneg_right hsharp_pos hupos.le
          _ = C0 * (u * ‖velocity (Z k)‖ + u ^ 2 * CE) := by
              field_simp [hu]
      unfold variationSize
      linarith
  have hsecond : variationSize
      (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) u ≤ 4 * CE := by
    let φ : Phase := independentPath Φ s u z
    have hmem_su : s + u ∈ profileTimeInterval T := by
      unfold profileTimeInterval
      constructor <;> linarith [hs.1, hs.2, hu0, hu1]
    have hEpath_u : ‖rieszField α f (s + u) (position φ)‖ ≤ CE :=
      hCE (s + u) hmem_su φ
    have hEcont : ContinuousOn
        (fun r : ℝ => rieszField α f (s + r) (position (independentPath Φ s r z)))
        (Set.Icc (0 : ℝ) u) :=
      continuousOn_rieszField_independent_Icc hα hf hΦ hs hT hu1 z
    have hvelint : velocity φ =
        velocity z + ∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z)) := by
      simpa [φ] using
        independentPath_velocity_eq_integral hΦ hs hT hu0 hu1 z hEcont
    have hint_bound : ‖∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z))‖ ≤ u * CE := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := u) (C := CE)
        (f := fun r : ℝ => rieszField α f (s + r)
          (position (independentPath Φ s r z)))
        (fun x hx => by
          rw [Set.uIoc_of_le hu0] at hx
          have hxIcc : x ∈ Set.Icc (0 : ℝ) u := ⟨hx.1.le, hx.2⟩
          have hmem : s + x ∈ profileTimeInterval T := by
            unfold profileTimeInterval
            constructor <;> linarith [hs.1, hs.2, hxIcc.1, hxIcc.2, hu1]
          exact hCE (s + x) hmem (independentPath Φ s x z))
      have habs : |u - 0| = u := by rw [sub_zero, abs_of_nonneg hu0]
      rw [habs] at hle
      simpa [mul_comm] using hle
    have hpos_eq : position
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) =
        u • E0 - ∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z)) := by
      have hfree_pos : position free0 = velocity z + u • E0 := rfl
      have hvf_pos : position (vlasovField α f (s + u) φ) = velocity φ := rfl
      rw [show position (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) =
          position free0 - position (vlasovField α f (s + u) φ) from rfl]
      rw [hfree_pos, hvf_pos, hvelint]
      abel
    have hvel_eq : velocity
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) =
        E0 - rieszField α f (s + u) (position (independentPath Φ s u z)) := by
      have hfree_vel : velocity free0 = E0 := rfl
      have hvf_vel : velocity (vlasovField α f (s + u) φ) =
          rieszField α f (s + u) (position φ) := rfl
      rw [show velocity (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) =
          velocity free0 - velocity (vlasovField α f (s + u) φ) from rfl]
      rw [hfree_vel, hvf_vel]
    have hpos_norm : ‖position
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z))‖ ≤ 2 * u * CE := by
      rw [hpos_eq]
      have h1 : ‖u • E0‖ ≤ u * CE := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0]
        exact mul_le_mul_of_nonneg_left hE0 hu0
      have h2 : ‖∫ r in (0 : ℝ)..u,
          rieszField α f (s + r) (position (independentPath Φ s r z))‖ ≤ u * CE := hint_bound
      calc ‖u • E0 - ∫ r in (0 : ℝ)..u,
            rieszField α f (s + r) (position (independentPath Φ s r z))‖
          ≤ ‖u • E0‖ + ‖∫ r in (0 : ℝ)..u,
              rieszField α f (s + r) (position (independentPath Φ s r z))‖ :=
            norm_sub_le _ _
        _ ≤ u * CE + u * CE := add_le_add h1 h2
        _ = 2 * u * CE := by ring
    have hvel_norm : ‖velocity
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z))‖ ≤ 2 * CE := by
      rw [hvel_eq]
      have h1 : ‖E0 - rieszField α f (s + u) (position (independentPath Φ s u z))‖ ≤
          ‖E0‖ + ‖rieszField α f (s + u) (position (independentPath Φ s u z))‖ :=
        norm_sub_le _ _
      have h2 : ‖rieszField α f (s + u) (position (independentPath Φ s u z))‖ ≤ CE := by
        simpa [φ] using hEpath_u
      linarith
    by_cases hu : u = 0
    · subst hu
      have hvel_pos : ‖velocity
          (free0 - vlasovField α f (s + 0) (independentPath Φ s 0 z))‖ ≤ 2 * CE := by
        simpa using hvel_norm
      have : variationSize
          (free0 - vlasovField α f (s + 0) (independentPath Φ s 0 z)) 0 =
          ‖velocity (free0 - vlasovField α f (s + 0) (independentPath Φ s 0 z))‖ := by
        simp [variationSize]
      rw [this]
      linarith
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      have hposdiv : ‖position
          (free0 - vlasovField α f (s + u) (independentPath Φ s u z))‖ / u ≤ 2 * CE := by
        calc ‖position (free0 - vlasovField α f (s + u) (independentPath Φ s u z))‖ / u
            ≤ (2 * u * CE) / u := div_le_div_of_nonneg_right hpos_norm hupos.le
          _ = 2 * CE := by field_simp [hu]
      unfold variationSize
      linarith
  have hdef_eq : independentTimeTranslationDefect α f Φ N s u Z k =
      (L w0 - free0) +
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) := by
    unfold independentTimeTranslationDefect
    dsimp only [L, w0, free0, E0, z]
    rw [sub_add_sub_cancel]
    rfl
  rw [hdef_eq]
  have hadd := variationSize_add_le (L w0 - free0)
    (free0 - vlasovField α f (s + u) (independentPath Φ s u z)) hu0
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu0, hu1]
  have hCEterm : 2 * C0 * u ^ 2 * CE ≤ 2 * C0 * CE := by
    have hcoef : 0 ≤ 2 * C0 * CE := mul_nonneg (by positivity) hCE0
    nlinarith
  calc variationSize ((L w0 - free0) +
        (free0 - vlasovField α f (s + u) (independentPath Φ s u z))) u
      ≤ variationSize (L w0 - free0) u +
          variationSize (free0 - vlasovField α f (s + u)
            (independentPath Φ s u z)) u := hadd
    _ ≤ (2 * C0 * u * ‖velocity (Z k)‖ + 2 * C0 * u ^ 2 * CE) + 4 * CE :=
        add_le_add hfirst hsecond
    _ ≤ 2 * C0 * u * ‖velocity (Z k)‖ + (2 * C0 + 4) * CE := by linarith
    _ = (2 * (K * Real.exp (1 + K)) + 4) * CE +
        2 * (K * Real.exp (1 + K)) * u * ‖velocity (Z k)‖ := by
        dsimp [C0]
        ring

end RieszChaos.ProofsB.S10

namespace RieszChaos.ProofsB.S10

/-! ## Sharpened initial independent variation -/

/-- The initial variation of the independent path satisfies
`|𝒯V| + |𝒯X|/u ≤ C1 |Δ_k| + C2 (1 + u |v_k|)` uniformly in `u ∈ [0,h]`,
improving the production bound `C1 |Δ_k| + C2 (1 + |v_k|)` by a factor `u`
on the velocity term. -/
theorem variationSize_independentVariation_le_sharp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ (N : ℕ) (Z : Config N) (k : Fin N) (u : ℝ),
        0 ≤ u → u < 1 →
        variationSize (independentVariation α Φ N s u Z k) u ≤
          C1 * ‖predictionDelta α f s N Z k‖ +
            C2 * (1 + u * ‖velocity (Z k)‖) := by
  obtain ⟨CE, hCE0, hCE⟩ := hf.toBaseProfile.field_boundedLipschitz.bounded
  obtain ⟨C, hC0, hCspec⟩ := norm_fderiv_independentPath_sub_id_le
    (α := α) (T := T) (f := f) (Φ := Φ) hf.toBaseProfile hΦ hs hT
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
  have hK1 : 1 ≤ vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile :=
    vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hf.toBaseProfile
  have hKpos : 0 < vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile :=
    lt_of_lt_of_le zero_lt_one hK1
  let C0 : ℝ := vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile *
    Real.exp (1 + vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile)
  have hC0nn : 0 ≤ C0 := mul_nonneg hKpos.le (Real.exp_pos _).le
  let C2 : ℝ := max (2 * C0) ((2 * C0 + 4) * CE)
  have hC2nn : 0 ≤ C2 := le_trans (mul_nonneg (by norm_num) hC0nn) (le_max_left _ _)
  have hC2a : 2 * C0 ≤ C2 := le_max_left _ _
  have hC2b : (2 * C0 + 4) * CE ≤ C2 := le_max_right _ _
  have hC2CE : CE ≤ C2 := by
    have hcoef : (1 : ℝ) ≤ 2 * C0 + 4 := by linarith
    have := mul_le_mul_of_nonneg_right hcoef hCE0
    exact le_trans (by simpa using this) hC2b
  have hC1nn : 0 ≤ 1 + 2 * C := by linarith
  refine ⟨1 + 2 * C, C2, hC1nn, hC2nn, ?_⟩
  intro N Z k u hu0 hult1
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hvelz : 0 ≤ ‖velocity (Z k)‖ := norm_nonneg _
  by_cases huz : u = 0
  · subst huz
    rcases hasDerivAt_or_deriv_zero_independentPath_zero (α := α) (f := f) hΦ hs hT (Z k) with hder | hder
    · have hval := independentVariation_zero_of_hasDerivAt α f hΦ hsP Z k hder
      have hvar : variationSize (independentVariation α Φ N s 0 Z k) 0 =
          ‖predictionDelta α f s N Z k‖ := by
        rw [hval]
        simp [variationSize, velocity, position, predictionDelta]
      rw [hvar]
      have h1 : ‖predictionDelta α f s N Z k‖ ≤
          (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ := by
        calc ‖predictionDelta α f s N Z k‖
            = 1 * ‖predictionDelta α f s N Z k‖ := (one_mul _).symm
          _ ≤ (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h2 : 0 ≤ C2 * (1 + 0 * ‖velocity (Z k)‖) :=
        mul_nonneg hC2nn (by positivity)
      linarith
    · have hval : independentVariation α Φ N s 0 Z k =
          (velocity (Z k), newtonAccel α N Z k) :=
        independentVariation_zero_of_deriv_eq_zero α hΦ hsP Z k hder
      have hvar : variationSize (independentVariation α Φ N s 0 Z k) 0 =
          ‖newtonAccel α N Z k‖ := by
        rw [hval]
        simp [variationSize, velocity]
      rw [hvar]
      have hEs : ‖rieszField α f s (position (Z k))‖ ≤ CE := hCE s hsP (Z k)
      have hacc : ‖newtonAccel α N Z k‖ ≤
          ‖predictionDelta α f s N Z k‖ + CE := by
        have hsplit : newtonAccel α N Z k =
            predictionDelta α f s N Z k + rieszField α f s (position (Z k)) := by
          unfold predictionDelta
          abel
        rw [hsplit]
        have h := norm_add_le (predictionDelta α f s N Z k)
          (rieszField α f s (position (Z k)))
        linarith
      have h1 : ‖predictionDelta α f s N Z k‖ ≤
          (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ := by
        calc ‖predictionDelta α f s N Z k‖
            = 1 * ‖predictionDelta α f s N Z k‖ := (one_mul _).symm
          _ ≤ (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h2 : CE ≤ C2 * (1 + 0 * ‖velocity (Z k)‖) := by
        simpa using hC2CE
      linarith
  · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
    rw [independentVariation_eq_defect_add_delta α f hΦ hs hT hupos hult1 Z k]
    have hLu : ‖fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k) -
        ContinuousLinearMap.id ℝ Phase‖ ≤ C * u := by
      have hb := hCspec u ⟨hu0, by linarith⟩ (Z k)
      simpa [independentPath] using hb
    have hLpath : ‖fderiv ℝ (fun w : Phase => independentPath Φ s u w) (Z k) -
        ContinuousLinearMap.id ℝ Phase‖ ≤ C * u := by
      simpa [independentPath] using hLu
    have hbound_def := variationSize_defect_le_sharp
      (α := α) (T := T) (f := f) (Φ := Φ) hα hf hΦ hs hT hu0 (by linarith)
      (N := N) Z k hCE0 hCE
    have hbound_delta := variationSize_fderiv_zero_delta_le α Φ s u Z k
      (predictionDelta α f s N Z k) hC0 hu0 (by linarith) hLu
    have hadd := variationSize_add_le
      (independentTimeTranslationDefect α f Φ N s u Z k)
      (fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
        (0, predictionDelta α f s N Z k)) hu0
    have hdef_bound :
        variationSize (independentTimeTranslationDefect α f Φ N s u Z k) u ≤
          (2 * C0 + 4) * CE + 2 * C0 * u * ‖velocity (Z k)‖ := by
      have h := hbound_def
      have h' : variationSize (independentTimeTranslationDefect α f Φ N s u Z k) u ≤
          (2 * (vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile *
            Real.exp (1 + vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile)) + 4) * CE +
            2 * (vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile *
              Real.exp (1 + vlasovFieldLipConst (α := α) (T := T) (f := f) hf.toBaseProfile)) *
              u * ‖velocity (Z k)‖ := h
      dsimp only [C0] at h' ⊢
      linarith
    have hconst_bound : (2 * C0 + 4) * CE ≤ C2 := hC2b
    have hvel_bound : 2 * C0 * u * ‖velocity (Z k)‖ ≤ C2 * u * ‖velocity (Z k)‖ := by
      have hcoef : 2 * C0 * u ≤ C2 * u := by
        exact mul_le_mul_of_nonneg_right hC2a hu0
      exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    calc variationSize
          (independentTimeTranslationDefect α f Φ N s u Z k +
            fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
              (0, predictionDelta α f s N Z k)) u
        ≤ variationSize (independentTimeTranslationDefect α f Φ N s u Z k) u +
            variationSize (fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
              (0, predictionDelta α f s N Z k)) u := hadd
      _ ≤ ((2 * C0 + 4) * CE + 2 * C0 * u * ‖velocity (Z k)‖) +
            (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ :=
          add_le_add hdef_bound hbound_delta
      _ ≤ (C2 + C2 * u * ‖velocity (Z k)‖) +
            (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ := by
          have hsum : (2 * C0 + 4) * CE + 2 * C0 * u * ‖velocity (Z k)‖ ≤
              C2 + C2 * u * ‖velocity (Z k)‖ := add_le_add hconst_bound hvel_bound
          linarith
      _ = (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ +
            C2 * (1 + u * ‖velocity (Z k)‖) := by ring

/-! ## Sharpened initial bounds for the actual background and tested paths -/

end RieszChaos.ProofsB.S10
