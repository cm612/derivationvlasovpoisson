module

public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationBound

/-!
# S5 initial variation results: explicit bounds, conditional input and obstruction

This file contains the unconditional initial bound for the actual
independent/background/tested paths, the conditional initial input when the
time-translation defect vanishes, and the exact obstruction at
`predictionDelta = 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## Unconditional initial bound with the additive remainder -/

/-- The initial variation of the independent path satisfies
`|𝒯V| + |𝒯X|/u ≤ C1 |Δ_k| + C2 (1 + |v_k|)` uniformly in `u ∈ [0,h]`,
with `C1, C2` independent of `N`, `Z`, `k` and `u` (they depend only on the
profile, `s`, `T` and the horizon bound `h < 1`). -/
theorem variationSize_independentVariation_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h : ℝ} (_hh0 : 0 ≤ h) (hh1 : h < 1) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ (N : ℕ) (Z : Config N) (k : Fin N) (u : ℝ), u ∈ Set.Icc (0 : ℝ) h →
        variationSize (independentVariation α Φ N s u Z k) u ≤
          C1 * ‖predictionDelta α f s N Z k‖ +
            C2 * (1 + ‖velocity (Z k)‖) := by
  obtain ⟨CE, hCE0, hCE⟩ := hf.toBaseProfile.field_boundedLipschitz.bounded
  obtain ⟨C, hC0, hCspec⟩ := norm_fderiv_independentPath_sub_id_le
    (α := α) (T := T) (f := f) (Φ := Φ) hf.toBaseProfile hΦ hs hT
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
  have hC1nn : 0 ≤ 1 + 2 * C := by linarith
  have hKnn : 0 ≤ max ((3 + 2 * C) * CE) (2 * C) := by
    refine le_trans ?_ (le_max_left _ _)
    positivity
  refine ⟨1 + 2 * C, max ((3 + 2 * C) * CE) (2 * C), hC1nn, hKnn, ?_⟩
  intro N Z k u hu
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hu0 : 0 ≤ u := hu.1
  have hvelz : 0 ≤ ‖velocity (Z k)‖ := norm_nonneg _
  have hKCE : CE ≤ max ((3 + 2 * C) * CE) (2 * C) := by
    refine le_trans ?_ (le_max_left _ _)
    have : (0 : ℝ) ≤ 2 + 2 * C := by linarith
    nlinarith
  by_cases huz : u = 0
  · subst huz
    rcases hasDerivAt_or_deriv_zero_independentPath_zero (α := α) (f := f) hΦ hs hT (Z k) with hder | hder
    · have hval := independentVariation_zero_of_hasDerivAt α f hΦ hsP Z k hder
      have hvar : variationSize
          (independentVariation α Φ N s 0 Z k) 0 =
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
      have h2 : 0 ≤ max ((3 + 2 * C) * CE) (2 * C) * (1 + ‖velocity (Z k)‖) :=
        mul_nonneg hKnn (by positivity)
      linarith
    · have hfid : fderiv ℝ (fun z : Phase => Φ (s + 0) s z) (Z k)
          (velocity (Z k), newtonAccel α N Z k) =
          (velocity (Z k), newtonAccel α N Z k) := by
        have hfun : (fun z : Phase => Φ (s + 0) s z) = id := by
          funext z
          simpa using hΦ.identity s hsP z
        rw [hfun, fderiv_id]
        simp
      have hval : independentVariation α Φ N s 0 Z k =
          (velocity (Z k), newtonAccel α N Z k) := by
        unfold independentVariation
        rw [hfid, hder, sub_zero]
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
      have h2 : CE ≤ max ((3 + 2 * C) * CE) (2 * C) * (1 + ‖velocity (Z k)‖) := by
        calc CE ≤ max ((3 + 2 * C) * CE) (2 * C) := hKCE
          _ = max ((3 + 2 * C) * CE) (2 * C) * 1 := (mul_one _).symm
          _ ≤ max ((3 + 2 * C) * CE) (2 * C) * (1 + ‖velocity (Z k)‖) :=
              mul_le_mul_of_nonneg_left (by linarith) hKnn
      linarith
  · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
    have hult1 : u < 1 := lt_of_le_of_lt hu.2 hh1
    rw [independentVariation_eq_defect_add_delta α f hΦ hs hT hupos hult1 Z k]
    have hLu : ‖fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k) -
        ContinuousLinearMap.id ℝ Phase‖ ≤ C * u := by
      have hb := hCspec u ⟨hu0, by linarith⟩ (Z k)
      simpa [independentPath] using hb
    have hLpath : ‖fderiv ℝ (fun w : Phase => independentPath Φ s u w) (Z k) -
        ContinuousLinearMap.id ℝ Phase‖ ≤ C * u := by
      simpa [independentPath] using hLu
    have hbound_def := variationSize_defect_le (α := α) (T := T) (f := f) (Φ := Φ)
      hα hf hΦ hs hT hu0 (by linarith) Z k hC0 hCE0 hCE hLpath
    have hbound_delta := variationSize_fderiv_zero_delta_le α Φ s u Z k
      (predictionDelta α f s N Z k) hC0 hu0 (by linarith) hLu
    have hadd := variationSize_add_le
      (independentTimeTranslationDefect α f Φ N s u Z k)
      (fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
        (0, predictionDelta α f s N Z k)) hu0
    calc variationSize
          (independentTimeTranslationDefect α f Φ N s u Z k +
            fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
              (0, predictionDelta α f s N Z k)) u
        ≤ variationSize (independentTimeTranslationDefect α f Φ N s u Z k) u +
            variationSize (fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)
              (0, predictionDelta α f s N Z k)) u := hadd
      _ ≤ max ((3 + 2 * C) * CE) (2 * C) * (1 + ‖velocity (Z k)‖) +
            (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ :=
          add_le_add hbound_def hbound_delta
      _ = (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ +
            max ((3 + 2 * C) * CE) (2 * C) * (1 + ‖velocity (Z k)‖) := by ring


/-! ## Explicit initial bounds for the actual background and tested paths -/

lemma signH_lt_one_of_two_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 2 ≤ N) : signH row N < 1 := by
  unfold signH lengthScale
  have hN' : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine Real.rpow_lt_one_of_one_lt_of_neg hN' ?_
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- Unconditional initial bounds for the actual background and tested
variations at `t = 0`, with an explicit additive remainder
`C2 (1 + |v_k|)` and constants `C1, C2` independent of `N`, `Z`, `k`, `u`. -/
theorem initialVariationBounds_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (Z : Config N) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
          C1 * ‖predictionDelta α f s N Z k‖ +
            C2 * (1 + ‖velocity (Z k)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j i 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z i‖ +
            C2 * (1 + ‖velocity (Z i)‖)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariation α χ row Φ n s N i j j 0 u Z) u ≤
          C1 * ‖predictionDelta α f s N Z j‖ +
            C2 * (1 + ‖velocity (Z j)‖)) := by
  have hN1 : 1 ≤ N := by omega
  have hHnonneg : 0 ≤ signH row N := (signH_pos'' row hN1).le
  have hHlt : signH row N < 1 := signH_lt_one_of_two_le row hrow hN
  obtain ⟨C1, C2, hC1, hC2, hC⟩ := variationSize_independentVariation_le
    (α := α) (T := T) (f := f) (Φ := Φ) hα hf hΦ hs hT hHnonneg hHlt
  refine ⟨C1, C2, hC1, hC2, ?_, ?_, ?_⟩
  · intro k _ u hu
    rw [backgroundVariation_zero_eq]
    exact hC N Z k u hu
  · intro u hu
    rw [testedVariation_zero_eq]
    exact hC N Z i u hu
  · intro u hu
    rw [testedVariation_zero_eq]
    exact hC N Z j u hu

/-! ## The split initial input (the `delta_zero` / `tau_zero` content) -/

/-- The actual-variation content of the `delta_zero` and `tau_zero` fields of
`S5VariationInput`, with `delta 0 k = C0 |Δ_k|` and
`tau 0 = C0' |Δ_i|`, stated for the actual background and tested paths. -/
def S5InitialVariationInput (α _T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) (C0 C0' : ℝ) : Prop :=
  (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
      C0 * ‖predictionDelta α f s N Z k‖) ∧
  (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    variationSize (testedVariation α χ row Φ n s N i j i 0 u Z) u ≤
      C0' * ‖predictionDelta α f s N Z i‖)

/-- The additive bound gives `S5InitialVariationInput` with `C1 + K` provided
the remainder is dominated by `K |Δ|`. -/
lemma S5InitialVariationInput.of_additive_bounds
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {Z : Config N} {C1 C2 K0 K1 : ℝ}
    (hbg : ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
        C1 * ‖predictionDelta α f s N Z k‖ +
          C2 * (1 + ‖velocity (Z k)‖))
    (htest : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row Φ n s N i j i 0 u Z) u ≤
        C1 * ‖predictionDelta α f s N Z i‖ +
          C2 * (1 + ‖velocity (Z i)‖))
    (hK0 : ∀ k ∈ predictionIndexSet i j,
      C2 * (1 + ‖velocity (Z k)‖) ≤ K0 * ‖predictionDelta α f s N Z k‖)
    (hK1 : C2 * (1 + ‖velocity (Z i)‖) ≤ K1 * ‖predictionDelta α f s N Z i‖) :
    S5InitialVariationInput α T f χ row Φ n s N i j Z (C1 + K0) (C1 + K1) := by
  constructor
  · intro k hk u hu
    have h1 := hbg k hk u hu
    have h2 := hK0 k hk
    calc variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u
        ≤ C1 * ‖predictionDelta α f s N Z k‖ +
            C2 * (1 + ‖velocity (Z k)‖) := h1
      _ ≤ C1 * ‖predictionDelta α f s N Z k‖ +
            K0 * ‖predictionDelta α f s N Z k‖ := by linarith
      _ = (C1 + K0) * ‖predictionDelta α f s N Z k‖ := by ring
  · intro u hu
    have h1 := htest u hu
    calc variationSize (testedVariation α χ row Φ n s N i j i 0 u Z) u
        ≤ C1 * ‖predictionDelta α f s N Z i‖ +
            C2 * (1 + ‖velocity (Z i)‖) := h1
      _ ≤ C1 * ‖predictionDelta α f s N Z i‖ +
            K1 * ‖predictionDelta α f s N Z i‖ := by linarith
      _ = (C1 + K1) * ‖predictionDelta α f s N Z i‖ := by ring

/-- If the time-translation defect vanishes along the flow (the exact
stationarity/compatibility condition missing from `IsVlasovCharacteristicFamily`),
then the pure `C0 |Δ|` initial input holds with explicit `C0 = 1 + 2C`. -/
theorem S5InitialVariationInput.of_defect_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (_hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hs0 : 0 < s) (Z : Config N)
    (hdef : ∀ (k : Fin N) (u : ℝ), u ∈ Set.Ioc (0 : ℝ) (signH row N) →
      independentTimeTranslationDefect α f Φ N s u Z k = 0) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      S5InitialVariationInput α T f χ row Φ n s N i j Z C0 C0 := by
  have hN1 : 1 ≤ N := by omega
  have hHnonneg : 0 ≤ signH row N := (signH_pos'' row hN1).le
  have hHlt : signH row N < 1 := signH_lt_one_of_two_le row hrow hN
  obtain ⟨C, hC0, hCspec⟩ := norm_fderiv_independentPath_sub_id_le
    (α := α) (T := T) (f := f) (Φ := Φ) hf.toBaseProfile hΦ hs hT
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
  have hC0' : 0 ≤ 1 + 2 * C := by linarith
  refine ⟨1 + 2 * C, hC0', ?_⟩
  have hbound : ∀ (k : Fin N) (u : ℝ), u ∈ Set.Icc (0 : ℝ) (signH row N) →
      variationSize (independentVariation α Φ N s u Z k) u ≤
        (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ := by
    intro k u hu
    have hu0 : 0 ≤ u := hu.1
    by_cases huz : u = 0
    · subst huz
      rw [independentVariation_zero_of_pos α f hΦ hs hT hs0 Z k]
      simp [variationSize, velocity, position]
      calc ‖predictionDelta α f s N Z k‖
          = 1 * ‖predictionDelta α f s N Z k‖ := (one_mul _).symm
        _ ≤ (1 + 2 * C) * ‖predictionDelta α f s N Z k‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
      have hult1 : u < 1 := lt_of_le_of_lt hu.2 hHlt
      have hdefu : independentTimeTranslationDefect α f Φ N s u Z k = 0 :=
        hdef k u ⟨hupos, hu.2⟩
      rw [independentVariation_eq_defect_add_delta α f hΦ hs hT hupos hult1 Z k]
      have hLu : ‖fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k) -
          ContinuousLinearMap.id ℝ Phase‖ ≤ C * u := by
        have hb := hCspec u ⟨hu0, by linarith⟩ (Z k)
        simpa [independentPath] using hb
      have hbd := variationSize_fderiv_zero_delta_le α Φ s u Z k
        (predictionDelta α f s N Z k) hC0 hu0 (by linarith) hLu
      rw [hdefu, zero_add]
      exact hbd
  constructor
  · intro k _ u hu
    rw [backgroundVariation_zero_eq]
    exact hbound k u hu
  · intro u hu
    rw [testedVariation_zero_eq]
    exact hbound i u hu

/-! ## The `u = 0` branch with junk ambient derivative -/

/-- If the ambient derivative at `u = 0` is the junk value `0` (the
non-differentiable boundary case at `s = 0`), the initial variation is
`(v_k, 𝔞_k)` rather than `(0, Δ_k)`. -/
lemma independentVariation_zero_of_deriv_eq_zero
    (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hsP : s ∈ profileTimeInterval T) {N : ℕ} (Z : Config N) (k : Fin N)
    (hder : deriv (fun r : ℝ => Φ (s + r) s (Z k)) 0 = 0) :
    independentVariation α Φ N s 0 Z k =
      (velocity (Z k), newtonAccel α N Z k) := by
  unfold independentVariation
  have hfun : (fun z : Phase => Φ (s + 0) s z) = id := by
    funext z
    simpa using hΦ.identity s hsP z
  have hfid : fderiv ℝ (fun z : Phase => Φ (s + 0) s z) (Z k)
      (velocity (Z k), newtonAccel α N Z k) =
      (velocity (Z k), newtonAccel α N Z k) := by
    rw [hfun, fderiv_id]
    simp
  rw [hfid, hder, sub_zero]

lemma variationSize_backgroundVariation_zero_at_zero_of_deriv_eq_zero
    (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) {s : ℝ}
    (hsP : s ∈ profileTimeInterval T) {N : ℕ} (i j : Fin N) (k : Fin N) (Z : Config N)
    (hder : deriv (fun r : ℝ => Φ (s + r) s (Z k)) 0 = 0) :
    variationSize (backgroundVariation α χ row Φ n s N i j 0 k 0 Z) 0 =
      ‖newtonAccel α N Z k‖ := by
  rw [backgroundVariation_zero_eq, independentVariation_zero_of_deriv_eq_zero α hΦ hsP Z k hder]
  simp [variationSize, velocity]

/-! ## The obstruction at `predictionDelta = 0` -/

/-- If `Δ_k = 0` and the initial bound holds at some `u ∈ (0,1)`, then the
time-translation defect must vanish there.  Thus the pure `C0 |Δ|` initial
bound forces the flow-field compatibility at every zero of `Δ`. -/
theorem independentVariation_eq_zero_of_initial_bound_of_delta_eq_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {k : Fin N} {Z : Config N} {C0 : ℝ}
    (hΔ : predictionDelta α f s N Z k = 0)
    (hbound : variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
      C0 * ‖predictionDelta α f s N Z k‖) :
    independentVariation α Φ N s u Z k = 0 ∧
      independentTimeTranslationDefect α f Φ N s u Z k = 0 := by
  have hzeroΔ : ‖predictionDelta α f s N Z k‖ = 0 := by rw [hΔ, norm_zero]
  have hbound0 : variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤ 0 := by
    simpa [hzeroΔ] using hbound
  have hnonneg : 0 ≤ variationSize
      (backgroundVariation α χ row Φ n s N i j 0 k u Z) u :=
    variationSize_nonneg' _ hu0.le
  have hv0 : variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u = 0 :=
    le_antisymm hbound0 hnonneg
  rw [backgroundVariation_zero_eq] at hv0
  have hvel_zero : ‖velocity (independentVariation α Φ N s u Z k)‖ = 0 := by
    unfold variationSize at hv0
    have hposnonneg : 0 ≤ ‖position (independentVariation α Φ N s u Z k)‖ / u :=
      div_nonneg (norm_nonneg _) hu0.le
    have hvelnonneg : 0 ≤ ‖velocity (independentVariation α Φ N s u Z k)‖ := norm_nonneg _
    linarith
  have hpos_div_zero : ‖position (independentVariation α Φ N s u Z k)‖ / u = 0 := by
    unfold variationSize at hv0
    have hvelnonneg : 0 ≤ ‖velocity (independentVariation α Φ N s u Z k)‖ := norm_nonneg _
    linarith
  have hpos_zero : ‖position (independentVariation α Φ N s u Z k)‖ = 0 := by
    have := (div_eq_zero_iff).mp hpos_div_zero
    rcases this with h | h
    · exact h
    · exact absurd h hu0.ne'
  have hvar0 : independentVariation α Φ N s u Z k = 0 := by
    apply Prod.ext
    · exact norm_eq_zero.mp hpos_zero
    · exact norm_eq_zero.mp hvel_zero
  have hdecomp := independentVariation_eq_defect_add_delta α f hΦ hs hT hu0 hu1 Z k
  rw [hvar0, hΔ] at hdecomp
  have hmap0 : fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k) (0, (0 : Pos)) = 0 := by
    have harg : ((0 : Pos), (0 : Pos)) = (0 : Phase) := rfl
    rw [harg, map_zero]
  rw [hmap0, add_zero] at hdecomp
  exact ⟨hvar0, hdecomp.symm⟩

/-- Contrapositive form: if `Δ_k = 0` and the time-translation defect is
nonzero at some `u ∈ (0,1)`, the initial bound fails for every `C0`. -/
theorem not_initial_bound_of_delta_eq_zero_of_defect_ne_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {k : Fin N} {Z : Config N} {C0 : ℝ}
    (hΔ : predictionDelta α f s N Z k = 0)
    (hdef : independentTimeTranslationDefect α f Φ N s u Z k ≠ 0) :
    ¬ variationSize (backgroundVariation α χ row Φ n s N i j 0 k u Z) u ≤
      C0 * ‖predictionDelta α f s N Z k‖ := by
  intro hbound
  exact hdef (independentVariation_eq_zero_of_initial_bound_of_delta_eq_zero
    hΦ hs hT hu0 hu1 hΔ hbound).2


end RieszChaos.ProofsB.S10
